//! Running built executables: `stave run`, `stave test` run tests and `test fn`s.
//!
//! - [`can_run`]: whether this host runs a target's binaries natively: the same architecture
//!   and, for `x86_64-linux-v3`/`-v4` and `aarch64-linux+sve`/`+sve2`, the CPU features of the
//!   level. Anything else needs a `--runner` (otherwise E1001).
//! - [`run`]: runs a binary file, optionally through a runner command (`qemu-aarch64`, `sde64 -icx
//!   --`: split at whitespace, the binary and its arguments appended), with captured or
//!   inherited stdio. A signal-terminated program reports `128 + signal`.
//! - [`Executable`]: a linked program that runs without ever being a file. On x86-64 and AArch64
//!   Linux its ELF image lives in an anonymous memory file (`memfd_create`, close-on-exec). A
//!   native run starts the path `/proc/self/fd/N` (the child's own copy of the descriptor)
//!   with the program's name as `argv[0]`; the descriptor closes in the new program. A runner
//!   gets the path `/dev/fd/N`, and only its child keeps descriptor `N` open across the exec:
//!   the flag is cleared after the fork, so the parent's descriptor stays close-on-exec and no
//!   other child started meanwhile inherits the image. Both ways the child is started and
//!   awaited like a file ([`run`]): same stdio, working directory, environment, and exit
//!   status. A kernel without `memfd_create` (ENOSYS, nothing else) or a system without
//!   `/proc/self/fd` makes this process fall back to a temporary file per program
//!   ([`fallback_note`]); other systems always use the file.
//!   [`Executable::run_within`] adds a time limit: past it the started process (the runner, when
//!   one is given) is killed. Processes that one started are not.
//! - [`test_fns`]: the `test fn`s of the root package, in canonical decl order.

use std::fs::File;
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{self, TryRecvError};
use std::sync::{Arc, Mutex, OnceLock, PoisonError};
use std::time::{Duration, Instant};

use stave_ir::{FuncId, Module};
use stave_sema::{DeclFlags, DeclKind, Program};
use stave_target::{A64Ext, Triple, X86Level};

/// Whether binaries for `t` run natively on this host.
pub fn can_run(t: Triple) -> bool {
    match t {
        #[cfg(all(target_os = "linux", target_arch = "x86_64"))]
        Triple::X86_64(level) => match level {
            X86Level::V2 => std::arch::is_x86_feature_detected!("sse4.2"),
            X86Level::V3 => {
                std::arch::is_x86_feature_detected!("avx2")
                    && std::arch::is_x86_feature_detected!("fma")
                    && std::arch::is_x86_feature_detected!("bmi2")
                    && std::arch::is_x86_feature_detected!("f16c")
            }
            X86Level::V4 => {
                std::arch::is_x86_feature_detected!("avx512f")
                    && std::arch::is_x86_feature_detected!("avx512bw")
                    && std::arch::is_x86_feature_detected!("avx512vl")
                    && std::arch::is_x86_feature_detected!("avx512dq")
                    && std::arch::is_x86_feature_detected!("avx512cd")
            }
        },
        #[cfg(all(target_os = "linux", target_arch = "aarch64"))]
        Triple::Aarch64(ext) => match ext {
            A64Ext::Base => true,
            A64Ext::Sve => std::arch::is_aarch64_feature_detected!("sve"),
            A64Ext::Sve2 => std::arch::is_aarch64_feature_detected!("sve2"),
        },
        _ => {
            let _ = (X86Level::V2, A64Ext::Base);
            false
        }
    }
}

/// What a run produced. Exit status: the program's, or `128 + signal`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Ran {
    pub exit: i32,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

/// What a run under a time limit produced.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Limited {
    /// The exit status and captured output. After a kill, the status is not the program's and
    /// the output is what it wrote until then.
    pub ran: Ran,
    /// The limit, when it passed before the process had exited and closed its captured output:
    /// it was killed.
    pub timed_out: Option<Duration>,
}

/// How to run one binary.
#[derive(Clone, Debug, Default)]
pub struct RunSpec<'a> {
    pub args: &'a [String],
    /// `--runner CMD`: words split at whitespace; the binary and `args` follow.
    pub runner: Option<&'a str>,
    /// Working directory (`None`: inherited).
    pub cwd: Option<&'a Path>,
    /// Inherit stdin/stdout/stderr (`stave run`) instead of capturing them (stdin is then empty).
    pub inherit: bool,
}

/// The exit status of a finished process: its code, or `128 + signal`.
pub fn status_code(s: std::process::ExitStatus) -> i32 {
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        if let Some(sig) = s.signal() {
            return 128 + sig;
        }
    }
    s.code().unwrap_or(1)
}

/// The words of the runner command; none for a native run.
fn runner_words<'a>(spec: &RunSpec<'a>) -> Vec<&'a str> {
    spec.runner.map(|r| r.split_whitespace().collect()).unwrap_or_default()
}

/// The command that runs `bin` under `spec`.
pub fn command(bin: &Path, spec: &RunSpec<'_>) -> io::Result<Command> {
    let mut words = runner_words(spec);
    let mut cmd = if words.is_empty() {
        Command::new(bin)
    } else {
        let mut c = Command::new(words.remove(0));
        c.args(words).arg(bin);
        c
    };
    cmd.args(spec.args);
    if let Some(d) = spec.cwd {
        cmd.current_dir(d);
    }
    Ok(cmd)
}

/// Runs `bin` and waits for it. ETXTBSY (the file was just written by another thread that has
/// not closed it yet in a forked child) is retried.
pub fn run(bin: &Path, spec: &RunSpec<'_>) -> io::Result<Ran> {
    run_command(|| command(bin, spec), spec)
}

/// Hands the command `make` builds to `start`; ETXTBSY is retried with a new command.
fn retry_busy<T>(
    mut make: impl FnMut() -> io::Result<Command>,
    mut start: impl FnMut(&mut Command) -> io::Result<T>,
) -> io::Result<T> {
    let mut tries = 0;
    loop {
        let mut cmd = make()?;
        match start(&mut cmd) {
            Err(e) if e.raw_os_error() == Some(26) && tries < 50 => {
                tries += 1;
                std::thread::sleep(Duration::from_millis(10));
            }
            r => return r,
        }
    }
}

/// Starts the command `make` builds and waits for it, with the stdio of `spec`.
fn run_command(make: impl FnMut() -> io::Result<Command>, spec: &RunSpec<'_>) -> io::Result<Ran> {
    retry_busy(make, |cmd| {
        if spec.inherit {
            cmd.status().map(|s| Ran { exit: status_code(s), ..Ran::default() })
        } else {
            cmd.stdin(Stdio::null()).output().map(|o| Ran {
                exit: status_code(o.status),
                stdout: o.stdout,
                stderr: o.stderr,
            })
        }
    })
}

/// How long a killed process's captured output is still read: a process it started may hold the
/// pipes open for ever.
const KILLED_OUTPUT_WAIT: Duration = Duration::from_secs(1);

/// Collects what `pipe` yields on a thread of its own, so the child never blocks on a full pipe
/// while it is awaited. The thread drops `open` at the end of the pipe.
fn collect(
    pipe: Option<impl Read + Send + 'static>,
    open: mpsc::Sender<()>,
) -> io::Result<Arc<Mutex<Vec<u8>>>> {
    let bytes = Arc::new(Mutex::new(Vec::new()));
    if let Some(mut pipe) = pipe {
        let into = Arc::clone(&bytes);
        let read = move || {
            let _open = open;
            let mut chunk = vec![0u8; 1 << 16];
            loop {
                match pipe.read(&mut chunk) {
                    Ok(0) => break,
                    Ok(n) => {
                        let mut held = into.lock().unwrap_or_else(PoisonError::into_inner);
                        held.extend_from_slice(&chunk[..n]);
                    }
                    Err(e) if e.kind() == io::ErrorKind::Interrupted => {}
                    Err(_) => break,
                }
            }
        };
        // the thread is not joined: the channel tells when it has ended
        let _ = std::thread::Builder::new().name("capture".to_string()).spawn(read)?;
    }
    Ok(bytes)
}

/// What `bytes` holds, leaving it empty.
fn take(bytes: &Mutex<Vec<u8>>) -> Vec<u8> {
    std::mem::take(&mut *bytes.lock().unwrap_or_else(PoisonError::into_inner))
}

/// Waits for `child` and the end of its captured output, at most `limit`; then kills it.
fn await_within(child: &mut Child, limit: Duration) -> io::Result<Limited> {
    let start = Instant::now();
    // every sender is held by a collecting thread: the channel disconnects when all have ended
    let (open, closed) = mpsc::channel::<()>();
    let stdout = collect(child.stdout.take(), open.clone())?;
    let stderr = collect(child.stderr.take(), open)?;
    let mut status = None;
    // std has no wait with a deadline: the child is polled, quickly at first
    let mut pause = Duration::from_micros(50);
    let timed_out = loop {
        if status.is_none() {
            status = child.try_wait()?;
        }
        if status.is_some() && closed.try_recv() == Err(TryRecvError::Disconnected) {
            break None;
        }
        if start.elapsed() >= limit {
            break Some(limit);
        }
        std::thread::sleep(pause);
        pause = (pause * 2).min(Duration::from_millis(5));
    };
    if timed_out.is_some() {
        // no effect on a child that has been waited for
        child.kill()?;
    }
    let status = match status {
        Some(s) => s,
        None => child.wait()?,
    };
    if timed_out.is_some() {
        // returns early when the pipes close
        let _ = closed.recv_timeout(KILLED_OUTPUT_WAIT);
    }
    let ran = Ran { exit: status_code(status), stdout: take(&stdout), stderr: take(&stderr) };
    Ok(Limited { ran, timed_out })
}

/// [`run_command`] under a time limit.
fn run_command_within(
    make: impl FnMut() -> io::Result<Command>,
    spec: &RunSpec<'_>,
    limit: Duration,
) -> io::Result<Limited> {
    let mut child = retry_busy(make, |cmd| {
        if !spec.inherit {
            cmd.stdin(Stdio::null()).stdout(Stdio::piped()).stderr(Stdio::piped());
        }
        cmd.spawn()
    })?;
    let done = await_within(&mut child, limit);
    if done.is_err() {
        // never leave the program running behind an error; the first error is the one to report
        let _ = child.kill();
        let _ = child.wait();
    }
    done
}

/// What this system lacks, once that made this process run programs from temporary files.
static FALLBACK: OnceLock<&'static str> = OnceLock::new();

/// Why programs of this process run from temporary files instead of memory, once that is so.
pub fn fallback_note() -> Option<String> {
    FALLBACK.get().map(|missing| format!("{missing}: programs run from temporary files, not from memory"))
}

/// Where an [`Executable`] holds its ELF image.
enum Image {
    /// An anonymous memory file, close-on-exec.
    Memory(File),
    /// A file (mode 0755) in a private temporary directory.
    OnDisk { path: PathBuf, _dir: TempDir },
}

/// A linked program, ready to run (module docs).
pub struct Executable {
    /// `argv[0]` of a native run from memory, and the file name on disk.
    name: String,
    image: Image,
}

impl Executable {
    /// Takes the ELF image `elf` of the program `name`.
    pub fn new(name: &str, elf: &[u8]) -> io::Result<Executable> {
        let name = name.to_string();
        if sys::IN_MEMORY && FALLBACK.get().is_none() {
            match sys::memory_file(&name, elf) {
                // both ways to start the image name the descriptor by a path
                Ok(f) if sys::fd_path(&f).exists() => {
                    return Ok(Executable { name, image: Image::Memory(f) });
                }
                Ok(_) => {
                    let _ = FALLBACK.set("this system has no `/proc/self/fd`");
                }
                Err(e) if sys::no_such_call(&e) => {
                    let _ = FALLBACK.set("the kernel has no `memfd_create` (ENOSYS)");
                }
                Err(e) => return Err(e),
            }
        }
        let image = on_disk(&name, elf)?;
        Ok(Executable { name, image })
    }

    /// Whether the image is in memory (no file was written for it).
    pub fn in_memory(&self) -> bool {
        matches!(self.image, Image::Memory(_))
    }

    /// Runs the program and waits for it, like [`run`].
    pub fn run(&mut self, spec: &RunSpec<'_>) -> io::Result<Ran> {
        match &self.image {
            Image::OnDisk { path, .. } => run(path, spec),
            Image::Memory(f) => run_command(|| sys::command(f, &self.name, spec), spec),
        }
    }

    /// [`Executable::run`] under a time limit (`None`: no limit).
    pub fn run_within(&mut self, spec: &RunSpec<'_>, limit: Option<Duration>) -> io::Result<Limited> {
        let Some(limit) = limit else {
            return self.run(spec).map(|ran| Limited { ran, timed_out: None });
        };
        match &self.image {
            Image::OnDisk { path, .. } => run_command_within(|| command(path, spec), spec, limit),
            Image::Memory(f) => run_command_within(|| sys::command(f, &self.name, spec), spec, limit),
        }
    }
}

/// Writes `elf` as an executable file named `name` in a fresh private temporary directory.
fn on_disk(name: &str, elf: &[u8]) -> io::Result<Image> {
    let dir = TempDir::new("run")?;
    // one path component, whatever the caller's name is
    let plain = !name.is_empty() && name != "." && name != ".." && !name.contains(['/', '\\', '\0']);
    let path = dir.path().join(if plain { name } else { "program" });
    let mut o = std::fs::OpenOptions::new();
    o.write(true).create_new(true);
    #[cfg(unix)]
    {
        use std::os::unix::fs::OpenOptionsExt;
        o.mode(0o755);
    }
    let mut f = o.open(&path)?;
    f.write_all(elf)?;
    // the creation mode is filtered by the umask
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        f.set_permissions(std::fs::Permissions::from_mode(0o755))?;
    }
    drop(f);
    Ok(Image::OnDisk { path, _dir: dir })
}

/// The Linux system calls behind [`Executable`]. They go through libc's `syscall`: the wrapper
/// `memfd_create` is missing from older C libraries.
#[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
mod sys {
    use std::ffi::{CString, c_long};
    use std::fs::File;
    use std::io::{self, Write};
    use std::os::fd::{AsRawFd, FromRawFd};
    use std::os::unix::process::CommandExt;
    use std::path::{Path, PathBuf};
    use std::process::Command;

    use super::{RunSpec, runner_words};

    pub const IN_MEMORY: bool = true;

    #[cfg(target_arch = "x86_64")]
    mod nr {
        pub const FCNTL: std::ffi::c_long = 72;
        pub const MEMFD_CREATE: std::ffi::c_long = 319;
    }

    #[cfg(target_arch = "aarch64")]
    mod nr {
        pub const FCNTL: std::ffi::c_long = 25;
        pub const MEMFD_CREATE: std::ffi::c_long = 279;
    }

    const EINVAL: i32 = 22;
    const ENOSYS: i32 = 38;
    const MFD_CLOEXEC: c_long = 0x1;
    const MFD_EXEC: c_long = 0x10;
    const F_SETFD: c_long = 2;
    /// The descriptor flags without FD_CLOEXEC.
    const FD_KEEP: c_long = 0;
    /// Bytes of the program name used as the memory file's label (the kernel allows 249).
    const MAX_LABEL: usize = 200;

    unsafe extern "C" {
        fn syscall(num: c_long, ...) -> c_long;
    }

    /// The kernel does not have the system call.
    pub fn no_such_call(e: &io::Error) -> bool {
        e.raw_os_error() == Some(ENOSYS)
    }

    /// An anonymous, close-on-exec memory file holding `elf`. `name` only labels it
    /// (`/proc/<pid>/exe` of the program reads `/memfd:<name> (deleted)`).
    pub fn memory_file(name: &str, elf: &[u8]) -> io::Result<File> {
        let label: Vec<u8> = name.bytes().filter(|&b| b != 0).take(MAX_LABEL).collect();
        let label = CString::new(label).map_err(io::Error::other)?;
        let create = |flags: c_long| {
            // SAFETY: `label` is a NUL-terminated string alive across the call, the only memory
            // the kernel reads for it.
            let fd = unsafe { syscall(nr::MEMFD_CREATE, label.as_ptr(), flags) };
            if fd < 0 {
                return Err(io::Error::last_os_error());
            }
            // SAFETY: the kernel just returned this descriptor, so nothing else owns it.
            Ok(unsafe { File::from_raw_fd(fd as i32) })
        };
        // MFD_EXEC asks for what is otherwise only the default: `vm.memfd_noexec=1` makes a
        // memory file created without it non-executable. Kernels before 6.3 reject the flag.
        let mut f = match create(MFD_CLOEXEC | MFD_EXEC) {
            Err(e) if e.raw_os_error() == Some(EINVAL) => create(MFD_CLOEXEC)?,
            r => r?,
        };
        f.write_all(elf)?;
        Ok(f)
    }

    /// The path that names the descriptor of `file` in this process and, until it runs another
    /// program, in a child.
    pub fn fd_path(file: &File) -> PathBuf {
        PathBuf::from(format!("/proc/self/fd/{}", file.as_raw_fd()))
    }

    /// The command that runs the image in `file` under `spec`. Natively the child starts its
    /// own `/proc/self/fd/N` with `name` as `argv[0]`: no code runs between fork and exec, so
    /// the standard library may spawn without a fork. A runner gets `/dev/fd/N`, with `N` kept
    /// open across its exec.
    pub fn command(file: &File, name: &str, spec: &RunSpec<'_>) -> io::Result<Command> {
        let fd = c_long::from(file.as_raw_fd());
        if !runner_words(spec).is_empty() {
            let mut cmd = super::command(Path::new(&format!("/dev/fd/{fd}")), spec)?;
            let keep_open = move || {
                // SAFETY: one system call on the child's own descriptor table, no memory passed.
                if unsafe { syscall(nr::FCNTL, fd, F_SETFD, FD_KEEP) } < 0 {
                    return Err(io::Error::last_os_error());
                }
                Ok(())
            };
            // SAFETY: the closure runs in the forked child and only makes a system call and
            // reads errno: no allocation, no lock.
            unsafe { cmd.pre_exec(keep_open) };
            return Ok(cmd);
        }
        let mut cmd = super::command(&fd_path(file), spec)?;
        cmd.arg0(name);
        Ok(cmd)
    }
}

#[cfg(not(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64"))))]
mod sys {
    use std::fs::File;
    use std::io;
    use std::path::PathBuf;
    use std::process::Command;

    use super::RunSpec;

    pub const IN_MEMORY: bool = false;

    pub fn no_such_call(_: &io::Error) -> bool {
        false
    }

    pub fn memory_file(_: &str, _: &[u8]) -> io::Result<File> {
        Err(io::ErrorKind::Unsupported.into())
    }

    pub fn fd_path(_: &File) -> PathBuf {
        PathBuf::new()
    }

    pub fn command(_: &File, _: &str, _: &RunSpec<'_>) -> io::Result<Command> {
        Err(io::ErrorKind::Unsupported.into())
    }
}

/// A fresh, empty, private directory under the system temp dir, removed on drop.
///
/// The temp dir is shared with other users, so the name is unpredictable (64 random bits) and
/// the directory is created exclusively with mode 0700: an existing entry of that name (a
/// planted directory or symlink) fails the create and a new name is tried. A pre-existing path
/// is never used or removed.
pub struct TempDir(PathBuf);

/// Names tried before [`TempDir::new`] gives up.
const TEMP_TRIES: u32 = 16;

/// 64 unpredictable bits: `/dev/urandom`, else std's randomly keyed hasher (seeded from the OS)
/// over the pid, the time, and a counter.
fn random_u64() -> u64 {
    use std::hash::{BuildHasher, Hasher};
    let mut b = [0u8; 8];
    if std::fs::File::open("/dev/urandom").and_then(|mut f| f.read_exact(&mut b)).is_ok() {
        return u64::from_le_bytes(b);
    }
    static N: AtomicU64 = AtomicU64::new(0);
    let mut h = std::collections::hash_map::RandomState::new().build_hasher();
    h.write_u32(std::process::id());
    h.write_u64(N.fetch_add(1, Ordering::Relaxed));
    if let Ok(t) = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH) {
        h.write_u128(t.as_nanos());
    }
    h.finish()
}

impl TempDir {
    pub fn new(tag: &str) -> io::Result<TempDir> {
        TempDir::new_in(&std::env::temp_dir(), tag)
    }

    /// A fresh directory `stave-<tag>-<16 hex digits>` in `parent`.
    pub fn new_in(parent: &Path, tag: &str) -> io::Result<TempDir> {
        TempDir::create(parent, tag, random_u64)
    }

    fn create(parent: &Path, tag: &str, mut name: impl FnMut() -> u64) -> io::Result<TempDir> {
        let mut b = std::fs::DirBuilder::new();
        #[cfg(unix)]
        {
            use std::os::unix::fs::DirBuilderExt;
            b.mode(0o700);
        }
        let mut last = None;
        for _ in 0..TEMP_TRIES {
            let d = parent.join(format!("stave-{tag}-{:016x}", name()));
            match b.create(&d) {
                Ok(()) => return Ok(TempDir(d)),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => last = Some(e),
                Err(e) => return Err(e),
            }
        }
        Err(last.unwrap_or_else(|| io::Error::from(io::ErrorKind::AlreadyExists)))
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The `test fn`s of the root package: (checked-IR path, function, decl), in canonical decl
/// order. The module must be lowered with `stave_sema::Mode::Test`.
pub fn test_fns(prog: &Program, m: &Module) -> Vec<(String, FuncId, stave_sema::DeclId)> {
    let mut v = Vec::new();
    for (i, d) in prog.decls.iter().enumerate() {
        if d.kind != DeclKind::Fn || !d.flags.has(DeclFlags::TEST) {
            continue;
        }
        let root = prog.module(d.module).is_some_and(|md| prog.packages[md.package.idx()].is_root);
        if !root {
            continue;
        }
        let d = stave_sema::DeclId(i as u32);
        let path = prog.decl_path(d);
        if let Some(f) = m.find_func(&path).filter(|f| m.func(*f).is_some_and(|x| x.body.is_some())) {
            v.push((path, f, d));
        }
    }
    v
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn runner_words() {
        let args = vec!["a".to_string(), "b c".to_string()];
        let spec = RunSpec { args: &args, runner: Some("qemu-aarch64  -cpu max"), ..RunSpec::default() };
        let c = command(Path::new("/x/bin"), &spec).unwrap();
        assert_eq!(c.get_program(), "qemu-aarch64");
        let a: Vec<_> = c.get_args().map(|s| s.to_string_lossy().into_owned()).collect();
        assert_eq!(a, ["-cpu", "max", "/x/bin", "a", "b c"]);
        let c = command(Path::new("/x/bin"), &RunSpec { args: &args, ..RunSpec::default() }).unwrap();
        assert_eq!(c.get_program(), "/x/bin");
    }

    /// Any ELF serves: the shell, once from its file and once from memory.
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
    #[test]
    fn memory_run_equals_file_run() {
        let sh = Path::new("/bin/sh");
        let Ok(elf) = std::fs::read(sh) else { return };
        let mut x = Executable::new("sh", &elf).unwrap();
        assert!(x.in_memory() && fallback_note().is_none());
        let scripts = [
            "echo out; echo err >&2; exit 7",
            "kill -TERM $$",
            "kill -KILL $$",
            "pwd; echo \"$1-$2-$#\"; echo \"$HOME\"",
            // the shell's own descriptors: the image's is not among them
            "ls /proc/$$/fd",
        ];
        for script in scripts {
            let args = ["-c", script, "sh", "a b", ""].map(String::from);
            let spec = RunSpec { args: &args, cwd: Some(Path::new("/")), ..RunSpec::default() };
            let mem = x.run(&spec).unwrap();
            assert_eq!(mem, run(sh, &spec).unwrap(), "{script}");
            assert!(x.in_memory());
        }
        let args = ["-c", "echo out; exit 7"].map(String::from);
        let spec = RunSpec { args: &args, ..RunSpec::default() };
        assert_eq!(x.run(&spec).unwrap(), Ran { exit: 7, stdout: b"out\n".to_vec(), stderr: Vec::new() });
        // A runner is given `/dev/fd/N` and opens it.
        let spec = RunSpec { args: &args, runner: Some("env -u NO_SUCH_VARIABLE"), ..RunSpec::default() };
        assert_eq!(x.run(&spec).unwrap(), Ran { exit: 7, stdout: b"out\n".to_vec(), stderr: Vec::new() });
        // An argument with a NUL byte is refused, as for a file.
        let bad = ["a\0b".to_string()];
        assert!(x.run(&RunSpec { args: &bad, ..RunSpec::default() }).is_err());
        assert!(run(sh, &RunSpec { args: &bad, ..RunSpec::default() }).is_err());
    }

    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "aarch64")))]
    #[test]
    fn a_run_past_its_limit_is_killed() {
        let Ok(elf) = std::fs::read("/bin/sh") else { return };
        let mut x = Executable::new("sh", &elf).unwrap();
        let args = ["-c", "echo out; echo err >&2; exit 3"].map(String::from);
        let spec = RunSpec { args: &args, ..RunSpec::default() };
        let done = x.run_within(&spec, Some(Duration::from_secs(60))).unwrap();
        assert_eq!((done.timed_out, &done.ran), (None, &x.run(&spec).unwrap()));
        let limit = Duration::from_secs(2);
        // a shell that spins: the kill closes its pipes
        let args = ["-c", "echo out; while :; do :; done"].map(String::from);
        let spec = RunSpec { args: &args, ..RunSpec::default() };
        let killed = x.run_within(&spec, Some(limit)).unwrap();
        assert_eq!(killed.timed_out, Some(limit));
        assert_eq!((killed.ran.exit, killed.ran.stdout.as_slice()), (128 + 9, &b"out\n"[..]));
        // a shell waiting for a process of its own, which keeps the pipes open after the kill
        let args = ["-c", "echo out; sleep 20; echo late"].map(String::from);
        let spec = RunSpec { args: &args, ..RunSpec::default() };
        let start = Instant::now();
        let held = x.run_within(&spec, Some(limit)).unwrap();
        assert_eq!((held.timed_out, held.ran.stdout.as_slice()), (Some(limit), &b"out\n"[..]));
        assert!(start.elapsed() < Duration::from_secs(15), "{:?}", start.elapsed());
    }

    #[test]
    fn on_disk_images_run_and_are_removed() {
        let image = on_disk("../x", b"#!/bin/sh\nexit 5\n").unwrap();
        let Image::OnDisk { path, .. } = &image else { panic!("not a file") };
        let path = path.clone();
        assert_eq!(path.file_name().unwrap(), "program");
        let mut x = Executable { name: "x".to_string(), image };
        assert!(!x.in_memory());
        if cfg!(target_os = "linux") {
            assert_eq!(x.run(&RunSpec::default()).unwrap().exit, 5);
        }
        drop(x);
        assert!(!path.exists());
        let Image::OnDisk { path, .. } = on_disk("prog", b"").unwrap() else { panic!("not a file") };
        assert_eq!(path.file_name().unwrap(), "prog");
    }

    #[test]
    fn host_baseline_runs() {
        if let Some(h) = Triple::host()
            && cfg!(target_os = "linux")
        {
            assert!(can_run(h));
        }
        assert!(!can_run(Triple::GpuSm86));
    }

    #[test]
    fn temp_dirs_are_removed() {
        let d = TempDir::new("t").unwrap();
        let p = d.path().to_path_buf();
        assert!(p.is_dir());
        drop(d);
        assert!(!p.exists());
    }

    #[test]
    fn temp_dirs_are_private_and_unpredictable() {
        let a = TempDir::new("t").unwrap();
        let b = TempDir::new("t").unwrap();
        assert_ne!(a.path(), b.path());
        let name = a.path().file_name().unwrap().to_str().unwrap().to_string();
        let hex = name.strip_prefix("stave-t-").unwrap();
        assert!(hex.len() == 16 && hex.bytes().all(|c| c.is_ascii_hexdigit()), "{name}");
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let mode = std::fs::metadata(a.path()).unwrap().permissions().mode();
            assert_eq!(mode & 0o777, 0o700);
        }
        assert_ne!(random_u64(), random_u64());
    }

    #[test]
    fn existing_temp_paths_are_never_reused() {
        let parent = TempDir::new("parent").unwrap();
        let planted = parent.path().join("planted");
        std::fs::create_dir(&planted).unwrap();
        std::fs::write(planted.join("keep"), b"x").unwrap();
        let taken = parent.path().join(format!("stave-c-{:016x}", 1));
        #[cfg(unix)]
        std::os::unix::fs::symlink(&planted, &taken).unwrap();
        #[cfg(not(unix))]
        std::fs::create_dir(&taken).unwrap();
        // The taken name is skipped (not followed, not removed); the next one is used.
        let mut names = [1u64, 2].into_iter();
        let d = TempDir::create(parent.path(), "c", || names.next().unwrap_or(3)).unwrap();
        assert_eq!(d.path(), parent.path().join(format!("stave-c-{:016x}", 2)));
        assert!(planted.join("keep").is_file() && taken.join("keep").is_file());
        // Every name taken: an error, and nothing is touched.
        let e = TempDir::create(parent.path(), "c", || 1).err().unwrap();
        assert_eq!(e.kind(), io::ErrorKind::AlreadyExists);
        assert!(planted.join("keep").is_file() && taken.join("keep").is_file());
        drop(d);
        assert!(planted.join("keep").is_file());
    }
}

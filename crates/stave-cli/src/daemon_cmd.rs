//! `stave daemon {start,status,evict,stop}` subcommand parsing, help text, and
//! `--compiler auto|cpu|gpu` flag parsing.

use std::fmt::{self, Write as _};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;

use stave_driver::select::{ProbeFailure, SelectError, stage1_image_path};

use crate::args::{Args, DaemonCmd};
use crate::daemon_client::{self, ClientError, CompilerConfig, DaemonClient};
use crate::daemon_proto::{CompilerMode, StatsFrame};
use crate::{BUILD_ID, EXIT_ICE, EXIT_OK, EXIT_USAGE, EXIT_USER};

/// Help text for `stave daemon --help`.
pub const DAEMON_USAGE: &str = "\
usage: stave daemon <subcommand> [args]

subcommands:
  start [PKG_DIR] [--compiler auto|cpu|gpu]
                        start the resident stage1 daemon with [compiler] config
  status                show the resident stage1 daemon status
  evict [PKG_DIR]       drop cached sessions for PKG_DIR (default: .)
  stop                  stop the resident stage1 daemon

options:
  --compiler auto|cpu|gpu   compiler selection (valid with `start`; default: auto)
  -h, --help                print this help
";

/// Subcommands of `stave daemon`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DaemonSubcommand {
    Start,
    Status,
    Evict,
    Stop,
}

impl DaemonSubcommand {
    pub fn parse(s: &str) -> Option<Self> {
        match s {
            "start" => Some(Self::Start),
            "status" => Some(Self::Status),
            "evict" => Some(Self::Evict),
            "stop" => Some(Self::Stop),
            _ => None,
        }
    }

    pub const fn name(self) -> &'static str {
        match self {
            Self::Start => "start",
            Self::Status => "status",
            Self::Evict => "evict",
            Self::Stop => "stop",
        }
    }
}

impl fmt::Display for DaemonSubcommand {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

impl From<DaemonCmd> for DaemonSubcommand {
    fn from(d: DaemonCmd) -> Self {
        match d {
            DaemonCmd::Start => Self::Start,
            DaemonCmd::Status => Self::Status,
            DaemonCmd::Evict => Self::Evict,
            DaemonCmd::Stop => Self::Stop,
        }
    }
}

impl From<DaemonSubcommand> for DaemonCmd {
    fn from(s: DaemonSubcommand) -> Self {
        match s {
            DaemonSubcommand::Start => DaemonCmd::Start,
            DaemonSubcommand::Status => DaemonCmd::Status,
            DaemonSubcommand::Evict => DaemonCmd::Evict,
            DaemonSubcommand::Stop => DaemonCmd::Stop,
        }
    }
}

/// Parsed arguments for `stave daemon <subcommand>`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DaemonArgs {
    pub subcommand: DaemonSubcommand,
    pub pkg_dir: Option<PathBuf>,
    pub compiler: CompilerMode,
}

/// Result of parsing `stave daemon` arguments.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DaemonParsed {
    Help,
    Args(DaemonArgs),
}

/// CLI argument parsing error for `stave daemon` or `--compiler`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DaemonUsageError(pub String);

impl fmt::Display for DaemonUsageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for DaemonUsageError {}

fn usage_err<T>(msg: impl Into<String>) -> Result<T, DaemonUsageError> {
    Err(DaemonUsageError(msg.into()))
}

fn is_known_cli_flag(flag: &str) -> bool {
    matches!(
        flag,
        "--release"
            | "--target"
            | "--features"
            | "-o"
            | "--compiler"
            | "--dump"
            | "--dump-dir"
            | "--diagnostics"
            | "--timings"
            | "--cache"
            | "--runner"
            | "--filter"
            | "--exact"
            | "--input"
            | "--timeout"
            | "--watch"
            | "--alloc-check"
            | "--json"
            | "--dry-run"
            | "--check"
            | "--op"
            | "--help"
            | "--all"
            | "--min-size"
            | "--baseline"
            | "--write-baseline"
            | "--interp"
    )
}

/// Parses `--compiler auto|cpu|gpu` (or `--compiler=...`) across `argv`, stopping at `--`.
pub fn parse_compiler_flag(argv: &[String]) -> Result<Option<CompilerMode>, DaemonUsageError> {
    let mut found: Option<CompilerMode> = None;
    let mut i = 0;
    while i < argv.len() {
        let arg = argv[i].as_str();
        i += 1;
        if arg == "--" {
            break;
        }
        let val = if arg == "--compiler" {
            let Some(v) = argv.get(i) else { return usage_err("--compiler needs a value") };
            i += 1;
            v.as_str()
        } else if let Some(v) = arg.strip_prefix("--compiler=") {
            v
        } else {
            continue;
        };
        if val.is_empty() {
            return usage_err("--compiler needs a non-empty value");
        }
        let mode = CompilerMode::parse(val)
            .ok_or_else(|| DaemonUsageError(format!("--compiler takes auto, cpu, or gpu, not `{val}`")))?;
        if found.is_some() {
            return usage_err("--compiler given twice");
        }
        found = Some(mode);
    }
    Ok(found)
}

/// Parses the arguments after `daemon` (e.g. `["status"]`, `["start", "--compiler", "gpu"]`).
pub fn parse_daemon_args(args: &[String]) -> Result<DaemonParsed, DaemonUsageError> {
    let mut positional: Vec<String> = Vec::new();
    let mut compiler: Option<CompilerMode> = None;
    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        i += 1;
        if arg == "--" {
            return usage_err("`--` is only accepted by `stave run`, not `stave daemon`");
        }
        if arg == "-h" || arg == "--help" {
            return Ok(DaemonParsed::Help);
        }
        if !arg.starts_with('-') || arg == "-" {
            positional.push(arg.to_string());
            continue;
        }
        let (flag, inline) = match arg.split_once('=') {
            Some((f, v)) if f.starts_with("--") => (f, Some(v)),
            _ => (arg, None),
        };
        if !is_known_cli_flag(flag) {
            return usage_err(format!("unknown flag `{flag}`"));
        }
        if flag != "--compiler" {
            return usage_err(format!("`stave daemon` does not take {flag}"));
        }
        let value = match inline {
            Some(v) => v.to_string(),
            None => match args.get(i) {
                Some(v) => {
                    i += 1;
                    v.clone()
                }
                None => return usage_err("--compiler needs a value"),
            },
        };
        if value.is_empty() {
            return usage_err("--compiler needs a non-empty value");
        }
        let parsed = CompilerMode::parse(&value).ok_or_else(|| {
            DaemonUsageError(format!("--compiler takes auto, cpu, or gpu, not `{value}`"))
        })?;
        if compiler.is_some() {
            return usage_err("--compiler given twice");
        }
        compiler = Some(parsed);
    }

    let mut pos = positional.into_iter();
    let Some(sub_str) = pos.next() else {
        return usage_err("`stave daemon` needs start, status, stop, or evict");
    };
    let Some(subcommand) = DaemonSubcommand::parse(&sub_str) else {
        return usage_err(format!("`stave daemon` takes start, status, stop, or evict, not `{sub_str}`"));
    };
    if subcommand != DaemonSubcommand::Start && compiler.is_some() {
        return usage_err(format!("`stave daemon {sub_str}` does not take --compiler"));
    }
    let pkg_dir = if matches!(subcommand, DaemonSubcommand::Start | DaemonSubcommand::Evict) {
        pos.next().map(PathBuf::from)
    } else {
        None
    };
    if let Some(extra) = pos.next() {
        return usage_err(format!("unexpected argument `{extra}`"));
    }

    Ok(DaemonParsed::Args(DaemonArgs { subcommand, pkg_dir, compiler: compiler.unwrap_or_default() }))
}

/// Parses a full argv slice starting with `"daemon"`.
pub fn parse_daemon_argv(argv: &[String]) -> Result<DaemonParsed, DaemonUsageError> {
    if argv.first().map(String::as_str) != Some("daemon") {
        return usage_err("expected `daemon` command");
    }
    parse_daemon_args(&argv[1..])
}

/// Formats `stave daemon status` output matching `contracts/cli-stage1.md`.
pub fn format_status(stats: Option<&StatsFrame>) -> String {
    let Some(s) = stats else {
        return "daemon: not running\n".to_string();
    };
    let mut out = String::new();
    out.push_str("daemon: running\n");
    let _ = writeln!(out, "build id: {}", s.build_id);
    if let Some(pid) = s.pid {
        let _ = writeln!(out, "pid: {pid}");
    }
    let _ = writeln!(out, "device: {} (cc {}.{})", s.device_name, s.cc_major, s.cc_minor);
    let _ = writeln!(out, "heap_max: {} bytes", s.heap.heap_max_bytes);
    let _ = writeln!(out, "heap_used: {} bytes", s.heap.heap_used_bytes);
    let _ = writeln!(out, "sessions: {}", s.sessions);
    let _ = writeln!(out, "idle: {} s", s.idle_secs);
    let _ = writeln!(out, "gpu_mem: {}", s.heap.gpu_mem_spec);
    let _ = writeln!(out, "idle_exit: {}", s.idle_exit_spec);
    let _ = writeln!(out, "socket: {}", s.socket_path);
    let _ = writeln!(out, "log: {}", s.log_path);
    out
}

/// Builds the `stave __stage1-daemon` launcher `Command` with `STAVE_GPU_HEAP_MAX` configured from
/// `[compiler] gpu_mem`.
pub fn launcher_command(exe: &Path, image_path: &Path, config: &CompilerConfig) -> Command {
    let mut cmd = Command::new(exe);
    cmd.arg("__stage1-daemon");
    cmd.env("STAVE_GPU_HEAP_MAX", config.gpu_heap_max_env());
    cmd.env("STAVE_STAGE1_IMAGE", image_path);
    cmd
}

fn resolve_stage1_image(exe: Option<&Path>, build_id: Option<&str>) -> Option<PathBuf> {
    if std::env::var("STAVE_STAGE1_TEST").ok().as_deref() == Some("1")
        && let Ok(p) = std::env::var("STAVE_STAGE1_IMAGE")
        && !p.is_empty()
    {
        let pb = PathBuf::from(p);
        if pb.is_file() {
            return Some(pb);
        }
    }
    let (exe, id) = (exe?, build_id?);
    let p = stage1_image_path(exe, id)?;
    p.is_file().then_some(p)
}

fn emit_image_missing(err: &mut dyn Write) -> i32 {
    let sel_err = SelectError::from_failure(&ProbeFailure::ImageMissing);
    let _ = writeln!(err, "{sel_err}");
    EXIT_USER
}

fn report_client_err(e: &ClientError, err: &mut dyn Write) -> i32 {
    match e {
        ClientError::DaemonDied { .. } | ClientError::Proto(_) => {
            let _ = writeln!(err, "stave: {e}");
            EXIT_ICE
        }
        _ => {
            let _ = writeln!(err, "stave: {e}");
            EXIT_USAGE
        }
    }
}

fn connect_client(socket: &Path, log_path: Option<PathBuf>) -> Result<Option<DaemonClient>, ClientError> {
    match DaemonClient::connect(socket) {
        Ok(c) => Ok(Some(match log_path {
            Some(lp) => c.with_log_path(lp),
            None => c,
        })),
        Err(e) if e.is_not_running_io() => Ok(None),
        Err(e) => Err(e),
    }
}

/// Executes a parsed `stave daemon` subcommand against an explicit optional socket path.
pub fn execute_with_socket(
    args: &DaemonArgs,
    socket: Option<&Path>,
    log_path: Option<PathBuf>,
    build_id: Option<&str>,
    exe: Option<&Path>,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> i32 {
    match args.subcommand {
        DaemonSubcommand::Status => {
            let Some(sock) = socket else {
                let _ = out.write_all(format_status(None).as_bytes());
                return EXIT_OK;
            };
            let mut client = match connect_client(sock, log_path) {
                Ok(Some(c)) => c,
                Ok(None) => {
                    let _ = out.write_all(format_status(None).as_bytes());
                    return EXIT_OK;
                }
                Err(e) => return report_client_err(&e, err),
            };
            if let Some(id) = build_id
                && let Err(e) = client.handshake(id)
            {
                return report_client_err(&e, err);
            }
            match client.status() {
                Ok(stats) => {
                    let _ = out.write_all(format_status(Some(&stats)).as_bytes());
                    EXIT_OK
                }
                Err(e) => report_client_err(&e, err),
            }
        }
        DaemonSubcommand::Stop => {
            let Some(sock) = socket else {
                let _ = writeln!(out, "daemon: not running");
                return EXIT_OK;
            };
            let mut client = match connect_client(sock, log_path) {
                Ok(Some(c)) => c,
                Ok(None) => {
                    let _ = writeln!(out, "daemon: not running");
                    return EXIT_OK;
                }
                Err(e) => return report_client_err(&e, err),
            };
            if let Some(id) = build_id {
                match client.handshake(id) {
                    Ok(_) | Err(ClientError::BuildIdMismatch { .. }) => {}
                    Err(e) => return report_client_err(&e, err),
                }
            }
            match client.shutdown() {
                Ok(Some(done)) if !done.summary.is_empty() => {
                    let _ = writeln!(out, "{}", done.summary);
                    EXIT_OK
                }
                Ok(_) => {
                    let _ = writeln!(out, "daemon: stopped");
                    EXIT_OK
                }
                Err(e) => report_client_err(&e, err),
            }
        }
        DaemonSubcommand::Evict => {
            let pkg = args.pkg_dir.as_deref().unwrap_or_else(|| Path::new("."));
            let root = fs_canonical_or_raw(pkg);
            let Some(sock) = socket else {
                return EXIT_OK;
            };
            let mut client = match connect_client(sock, log_path) {
                Ok(Some(c)) => c,
                Ok(None) => return EXIT_OK,
                Err(e) => return report_client_err(&e, err),
            };
            if let Some(id) = build_id
                && let Err(e) = client.handshake(id)
            {
                return report_client_err(&e, err);
            }
            match client.evict(&root) {
                Ok(done) => {
                    if !done.summary.is_empty() {
                        let _ = writeln!(out, "{}", done.summary);
                    }
                    done.exit_code
                }
                Err(e) => report_client_err(&e, err),
            }
        }
        DaemonSubcommand::Start => {
            if args.compiler == CompilerMode::Cpu {
                let _ = writeln!(
                    err,
                    "stave: `stave daemon start` does not support `--compiler cpu`\n\
                     run `stave --help` for usage"
                );
                return EXIT_USAGE;
            }
            let config = match CompilerConfig::load(args.pkg_dir.as_deref()) {
                Ok(c) => c,
                Err(e) => {
                    let _ = writeln!(err, "stave: {e}");
                    return EXIT_USAGE;
                }
            };
            if let Some(sock) = socket {
                match connect_client(sock, log_path) {
                    Ok(Some(mut client)) => {
                        let handshake = match build_id {
                            Some(id) => client.handshake(id).map(Some),
                            None => Ok(None),
                        };
                        match handshake {
                            Ok(_) => {
                                let _ = writeln!(out, "daemon: already running");
                                return EXIT_OK;
                            }
                            Err(ClientError::BuildIdMismatch { .. }) => {
                                let _ = client.shutdown();
                            }
                            Err(e) => return report_client_err(&e, err),
                        }
                    }
                    Ok(None) => {}
                    Err(e) => return report_client_err(&e, err),
                }
            }
            let Some(image_path) = resolve_stage1_image(exe, build_id) else {
                return emit_image_missing(err);
            };
            let Some(exe_path) = exe else {
                let _ = writeln!(err, "stave: cannot locate `stave` executable to launch daemon");
                return EXIT_USAGE;
            };
            let mut cmd = launcher_command(exe_path, &image_path, &config);
            match cmd.spawn() {
                Ok(_) => {
                    let _ = writeln!(out, "daemon: started");
                    EXIT_OK
                }
                Err(e) => {
                    let _ = writeln!(err, "stave: cannot start stage1 daemon: {e}");
                    EXIT_USAGE
                }
            }
        }
    }
}

fn fs_canonical_or_raw(path: &Path) -> String {
    std::fs::canonicalize(path)
        .unwrap_or_else(|_| path.to_path_buf())
        .display()
        .to_string()
}

fn execute_live(args: &DaemonArgs, out: &mut dyn Write, err: &mut dyn Write) -> i32 {
    let socket = BUILD_ID.and_then(|id| daemon_client::socket_path(id).ok());
    let log_path = BUILD_ID.and_then(|id| daemon_client::log_path(id).ok());
    let exe = std::env::current_exe().ok();
    execute_with_socket(args, socket.as_deref(), log_path, BUILD_ID, exe.as_deref(), out, err)
}

/// Dispatches `Cmd::Daemon` from the parsed [`Args`] struct.
pub(crate) fn run_from_args(
    a: &Args,
    d: DaemonCmd,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> i32 {
    let args = DaemonArgs {
        subcommand: DaemonSubcommand::from(d),
        pkg_dir: a.pkg_dir.clone(),
        compiler: CompilerMode::from(a.compiler),
    };
    execute_live(&args, out, err)
}

/// Intercepts `stave daemon ...` CLI invocations directly from `main.rs` or `run`.
pub fn try_run(argv: &[String], out: &mut dyn Write, err: &mut dyn Write) -> Option<i32> {
    if argv.first().map(String::as_str) != Some("daemon") {
        return None;
    }
    let code = match parse_daemon_args(&argv[1..]) {
        Ok(DaemonParsed::Help) => {
            let _ = out.write_all(DAEMON_USAGE.as_bytes());
            EXIT_OK
        }
        Ok(DaemonParsed::Args(dargs)) => execute_live(&dargs, out, err),
        Err(e) => {
            let _ = writeln!(err, "stave: {e}\nrun `stave --help` for usage");
            EXIT_USAGE
        }
    };
    Some(code)
}

#[cfg(test)]
mod tests {
    use std::os::unix::net::UnixListener;
    use std::thread;

    use crate::daemon_proto::{
        DoneFrame, HeapBudget, PROTOCOL_VERSION, RanOn, Request, Response, read_request,
        write_response,
    };

    use super::*;

    fn svec(items: &[&str]) -> Vec<String> {
        items.iter().map(|s| (*s).to_string()).collect()
    }

    #[test]
    fn daemon_subcommand_parsing_and_help() {
        assert_eq!(parse_daemon_args(&svec(&["--help"])), Ok(DaemonParsed::Help));
        assert_eq!(parse_daemon_args(&svec(&["start", "-h"])), Ok(DaemonParsed::Help));

        assert_eq!(
            parse_daemon_args(&svec(&["start"])),
            Ok(DaemonParsed::Args(DaemonArgs {
                subcommand: DaemonSubcommand::Start,
                pkg_dir: None,
                compiler: CompilerMode::Auto,
            }))
        );
        assert_eq!(
            parse_daemon_args(&svec(&["start", "my_pkg", "--compiler", "gpu"])),
            Ok(DaemonParsed::Args(DaemonArgs {
                subcommand: DaemonSubcommand::Start,
                pkg_dir: Some(PathBuf::from("my_pkg")),
                compiler: CompilerMode::Gpu,
            }))
        );
        assert_eq!(
            parse_daemon_args(&svec(&["start", "--compiler=auto"])),
            Ok(DaemonParsed::Args(DaemonArgs {
                subcommand: DaemonSubcommand::Start,
                pkg_dir: None,
                compiler: CompilerMode::Auto,
            }))
        );
        assert_eq!(
            parse_daemon_args(&svec(&["status"])),
            Ok(DaemonParsed::Args(DaemonArgs {
                subcommand: DaemonSubcommand::Status,
                pkg_dir: None,
                compiler: CompilerMode::Auto,
            }))
        );
        assert_eq!(
            parse_daemon_args(&svec(&["evict", "pkg"])),
            Ok(DaemonParsed::Args(DaemonArgs {
                subcommand: DaemonSubcommand::Evict,
                pkg_dir: Some(PathBuf::from("pkg")),
                compiler: CompilerMode::Auto,
            }))
        );
        assert_eq!(
            parse_daemon_args(&svec(&["stop"])),
            Ok(DaemonParsed::Args(DaemonArgs {
                subcommand: DaemonSubcommand::Stop,
                pkg_dir: None,
                compiler: CompilerMode::Auto,
            }))
        );
        assert_eq!(
            parse_daemon_argv(&svec(&["daemon", "stop"])),
            Ok(DaemonParsed::Args(DaemonArgs {
                subcommand: DaemonSubcommand::Stop,
                pkg_dir: None,
                compiler: CompilerMode::Auto,
            }))
        );
        assert!(DAEMON_USAGE.contains("start") && DAEMON_USAGE.contains("evict"));

        // Usage error parity
        assert!(parse_daemon_args(&[]).unwrap_err().0.contains("status, stop, or evict"));
        assert!(parse_daemon_args(&svec(&["restart"])).unwrap_err().0.contains("status, stop, or evict"));
        assert!(parse_daemon_args(&svec(&["status", "pkg"])).unwrap_err().0.contains("unexpected argument"));
        assert!(parse_daemon_args(&svec(&["status", "--json"])).unwrap_err().0.contains("does not take"));
        assert!(
            parse_daemon_args(&svec(&["status", "--compiler", "gpu"]))
                .unwrap_err()
                .0
                .contains("does not take --compiler")
        );
        assert!(parse_daemon_args(&svec(&["start", "--bogus"])).unwrap_err().0.contains("unknown flag"));
        let dash_err = parse_daemon_args(&svec(&["start", "--"])).unwrap_err().0;
        assert!(dash_err.contains("only accepted by `stave run`"));
    }

    #[test]
    fn compiler_flag_parsing() {
        assert_eq!(parse_compiler_flag(&svec(&["build"])), Ok(None));
        let auto = parse_compiler_flag(&svec(&["build", "--compiler", "auto"]));
        assert_eq!(auto, Ok(Some(CompilerMode::Auto)));
        assert_eq!(parse_compiler_flag(&svec(&["check", "--compiler=cpu"])), Ok(Some(CompilerMode::Cpu)));
        assert_eq!(parse_compiler_flag(&svec(&["build", "--compiler", "gpu"])), Ok(Some(CompilerMode::Gpu)));
        // Arguments after `--` belong to the target program.
        assert_eq!(parse_compiler_flag(&svec(&["run", "--", "--compiler", "bogus"])), Ok(None));

        let missing = parse_compiler_flag(&svec(&["build", "--compiler"])).unwrap_err().0;
        assert!(missing.contains("needs a value"));
        assert!(parse_compiler_flag(&svec(&["build", "--compiler="])).unwrap_err().0.contains("non-empty"));
        assert!(
            parse_compiler_flag(&svec(&["build", "--compiler", "fast"]))
                .unwrap_err()
                .0
                .contains("auto, cpu, or gpu")
        );
        assert!(
            parse_compiler_flag(&svec(&["build", "--compiler", "cpu", "--compiler=gpu"]))
                .unwrap_err()
                .0
                .contains("given twice")
        );
    }

    #[test]
    fn format_status_matches_contract() {
        assert_eq!(format_status(None), "daemon: not running\n");
        let stats = StatsFrame {
            build_id: "3f2a9c0d17e4b852".to_string(),
            device_name: "NVIDIA RTX A6000".to_string(),
            cc_major: 8,
            cc_minor: 6,
            heap: HeapBudget {
                free_device_bytes: 48 * 1024 * 1024 * 1024,
                total_device_bytes: 48 * 1024 * 1024 * 1024,
                heap_max_bytes: 25_769_803_776,
                heap_used_bytes: 1_073_741_824,
                gpu_mem_spec: "50%".to_string(),
            },
            sessions: 2,
            idle_secs: 12,
            idle_exit_secs: 1800,
            idle_exit_spec: "30m".to_string(),
            socket_path: "/run/user/1000/stave/stage1-3f2a9c0d17e4b852.sock".to_string(),
            log_path: "/run/user/1000/stave/stage1-3f2a9c0d17e4b852.log".to_string(),
            pid: Some(41733),
        };
        assert_eq!(
            format_status(Some(&stats)),
            "\
daemon: running
build id: 3f2a9c0d17e4b852
pid: 41733
device: NVIDIA RTX A6000 (cc 8.6)
heap_max: 25769803776 bytes
heap_used: 1073741824 bytes
sessions: 2
idle: 12 s
gpu_mem: 50%
idle_exit: 30m
socket: /run/user/1000/stave/stage1-3f2a9c0d17e4b852.sock
log: /run/user/1000/stave/stage1-3f2a9c0d17e4b852.log
"
        );
    }

    #[test]
    fn launcher_command_sets_heap_env() {
        let cfg = CompilerConfig {
            gpu_mem: crate::daemon_client::GpuMemSpec::Bytes(24 * 1024 * 1024 * 1024),
            ..CompilerConfig::default()
        };
        let cmd = launcher_command(Path::new("/opt/stave/bin/stave"), Path::new("/opt/stage1.img"), &cfg);
        let args: Vec<_> = cmd.get_args().map(|a| a.to_string_lossy().into_owned()).collect();
        assert_eq!(args, ["__stage1-daemon"]);
        let envs: Vec<_> = cmd
            .get_envs()
            .filter_map(|(k, v)| Some((k.to_string_lossy().into_owned(), v?.to_string_lossy().into_owned())))
            .collect();
        assert!(envs.contains(&("STAVE_GPU_HEAP_MAX".to_string(), "24GiB".to_string())));
        assert!(envs.contains(&("STAVE_STAGE1_IMAGE".to_string(), "/opt/stage1.img".to_string())));
    }

    #[test]
    fn daemon_commands_over_real_unix_listener() {
        let dir = std::env::temp_dir().join(format!("stave_daemon_cmd_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let sock_path = dir.join("stage1.sock");
        let build_id = "3f2a9c0d17e4b852";

        // 1. Not running socket yields clean status/stop/evict exit 0.
        for sub in [DaemonSubcommand::Status, DaemonSubcommand::Stop, DaemonSubcommand::Evict] {
            let (mut out, mut err) = (Vec::new(), Vec::new());
            let code = execute_with_socket(
                &DaemonArgs { subcommand: sub, pkg_dir: None, compiler: CompilerMode::Auto },
                Some(&sock_path),
                None,
                Some(build_id),
                None,
                &mut out,
                &mut err,
            );
            assert_eq!(code, EXIT_OK);
            assert!(err.is_empty());
        }

        // 2. Start mock listener serving Status, Evict, and Shutdown.
        let listener = UnixListener::bind(&sock_path).unwrap();
        let srv_sock_str = sock_path.display().to_string();
        let srv = thread::spawn(move || {
            for step in 0..3 {
                let (mut stream, _) = listener.accept().unwrap();
                let hello = read_request(&mut stream).unwrap();
                assert!(matches!(hello, Request::Hello(_)));
                let heap = HeapBudget {
                    free_device_bytes: 48 * 1024 * 1024 * 1024,
                    total_device_bytes: 48 * 1024 * 1024 * 1024,
                    heap_max_bytes: 24 * 1024 * 1024 * 1024,
                    heap_used_bytes: 1024,
                    gpu_mem_spec: "50%".to_string(),
                };
                write_response(
                    &mut stream,
                    &Response::hello_ack(crate::daemon_proto::HelloAckFrame {
                        accepted: true,
                        build_id: build_id.to_string(),
                        protocol_version: PROTOCOL_VERSION,
                        device_name: "NVIDIA RTX A6000".to_string(),
                        cc_major: 8,
                        cc_minor: 6,
                        heap: heap.clone(),
                        mismatch_reason: None,
                    }),
                )
                .unwrap();
                let req = read_request(&mut stream).unwrap();
                match (step, req) {
                    (0, Request::Status) => {
                        write_response(
                            &mut stream,
                            &Response::stats(StatsFrame {
                                build_id: build_id.to_string(),
                                device_name: "NVIDIA RTX A6000".to_string(),
                                cc_major: 8,
                                cc_minor: 6,
                                heap,
                                sessions: 1,
                                idle_secs: 5,
                                idle_exit_secs: 1800,
                                idle_exit_spec: "30m".to_string(),
                                socket_path: srv_sock_str.clone(),
                                log_path: "/tmp/stage1.log".to_string(),
                                pid: Some(999),
                            }),
                        )
                        .unwrap();
                    }
                    (1, Request::Evict(_)) => {
                        write_response(
                            &mut stream,
                            &Response::done(DoneFrame {
                                exit_code: 0,
                                artifact: None,
                                summary: "evicted 2 sessions".to_string(),
                                timings: vec![],
                                ran_on: RanOn::Gpu,
                            }),
                        )
                        .unwrap();
                    }
                    (2, Request::Shutdown) => {
                        write_response(
                            &mut stream,
                            &Response::done(DoneFrame {
                                exit_code: 0,
                                artifact: None,
                                summary: "daemon: stopped".to_string(),
                                timings: vec![],
                                ran_on: RanOn::Gpu,
                            }),
                        )
                        .unwrap();
                    }
                    other => panic!("unexpected request: {other:?}"),
                }
            }
        });

        let (mut out, mut err) = (Vec::new(), Vec::new());
        let c = execute_with_socket(
            &DaemonArgs { subcommand: DaemonSubcommand::Status, pkg_dir: None, compiler: CompilerMode::Auto },
            Some(&sock_path),
            None,
            Some(build_id),
            None,
            &mut out,
            &mut err,
        );
        assert_eq!(c, EXIT_OK);
        let status_text = String::from_utf8(out).unwrap();
        assert!(status_text.contains("daemon: running\n") && status_text.contains("pid: 999\n"));

        let (mut out, mut err) = (Vec::new(), Vec::new());
        let c = execute_with_socket(
            &DaemonArgs {
                subcommand: DaemonSubcommand::Evict,
                pkg_dir: Some(dir.clone()),
                compiler: CompilerMode::Auto,
            },
            Some(&sock_path),
            None,
            Some(build_id),
            None,
            &mut out,
            &mut err,
        );
        assert_eq!(c, EXIT_OK);
        assert_eq!(String::from_utf8(out).unwrap(), "evicted 2 sessions\n");

        let (mut out, mut err) = (Vec::new(), Vec::new());
        let c = execute_with_socket(
            &DaemonArgs { subcommand: DaemonSubcommand::Stop, pkg_dir: None, compiler: CompilerMode::Auto },
            Some(&sock_path),
            None,
            Some(build_id),
            None,
            &mut out,
            &mut err,
        );
        assert_eq!(c, EXIT_OK);
        assert_eq!(String::from_utf8(out).unwrap(), "daemon: stopped\n");

        srv.join().unwrap();
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn daemon_start_rejects_cpu_and_missing_image_and_try_run_help() {
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let code = execute_with_socket(
            &DaemonArgs { subcommand: DaemonSubcommand::Start, pkg_dir: None, compiler: CompilerMode::Cpu },
            None,
            None,
            None,
            None,
            &mut out,
            &mut err,
        );
        assert_eq!(code, EXIT_USAGE);
        assert!(String::from_utf8(err).unwrap().contains("does not support `--compiler cpu`"));

        let (mut out, mut err) = (Vec::new(), Vec::new());
        let code = execute_with_socket(
            &DaemonArgs { subcommand: DaemonSubcommand::Start, pkg_dir: None, compiler: CompilerMode::Gpu },
            None,
            None,
            None,
            None,
            &mut out,
            &mut err,
        );
        assert_eq!(code, EXIT_USER);
        assert!(String::from_utf8(err).unwrap().contains("E1302"));

        let (mut out, mut err) = (Vec::new(), Vec::new());
        assert_eq!(try_run(&svec(&["build"]), &mut out, &mut err), None);
        assert_eq!(try_run(&svec(&["daemon", "--help"]), &mut out, &mut err), Some(EXIT_OK));
        assert_eq!(String::from_utf8(out).unwrap(), DAEMON_USAGE);
        assert!(err.is_empty());
    }
}

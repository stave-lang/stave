//! Runs a lowered program in the stave-ir reference interpreter (the oracle), the
//! way `_start` runs it natively: from `runtime.start.entry(sp)` with an initial process stack
//! (argv, empty envp and auxv), `main_addr` = a stand-in for `__stave_main`
//! ([`stave_sema::lower::interp_main_stub`]), the site table in the contracts/intrinsics.md layout,
//! and an empty PC table. A trap of the interpreter is delivered like the native trap stub does:
//! `runtime.panic.trap(kind, site)` (for `StackOverflow`, the site of the overflowing fn's name
//! token, which is what the native signal path reports through the PC table).
//!
//! Checking mode ([`Limits::check`], default from `STAVE_INTERP_CHECK=1`): a memory error ends
//! the run with an error whose text starts `interp: memory error [<class>]`
//! ([`stave_ir::memcheck::MemReport::render`]).
//!
//! Borrow tracking ([`Limits::borrow`], default from `STAVE_INTERP_CHECK=borrow`, which turns
//! the checking mode on too): a violation of contracts/borrow-model.md ends the run with an
//! error whose text starts `interp: borrow violation [<class>]`; a run without one that has a
//! `from` clause a call did not keep (M24) ends with an error whose text starts `interp: borrow
//! signature [signature]`. It sees the borrows of a module lowered with the borrow side table
//! ([`crate::pipeline::Output::for_interp`]).
//!
//! Files: the in-memory file system of [`stave_ir::BufferHost`] (`files`, relative paths), so a
//! program reading `input.txt` from its working directory gets the same bytes. Output is
//! buffered: [`run`] returns it with the exit status, [`run_keeping_output`] also with a failure.

use stave_ir::interp::{Config, Interp, Outcome, Val};
use stave_ir::memcheck::MemReport;
use stave_ir::text::Level;
use stave_ir::{BufferHost, FuncId, Known, Module, PanicKind, Site, SyscallAbi};
use stave_target::{Arch, Triple};

use crate::exec::Ran;

/// Interpreter limits for one run.
#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub max_steps: u64,
    /// Call depth at which a call traps `StackOverflow`.
    pub max_depth: usize,
    /// The interpreter's checking mode.
    pub check: bool,
    /// Borrow tracking, on top of `check`. It sees the borrows of a module lowered with the
    /// borrow side table ([`crate::pipeline::Output::for_interp`]); on any other module it sees
    /// the ends of allocations only.
    pub borrow: bool,
    /// The IR level of the module, whose verifier rules the run checks it by.
    pub level: Level,
}

/// Whether `STAVE_INTERP_CHECK` is `1` or `borrow`: the default of [`Limits::check`].
pub fn check_from_env() -> bool {
    std::env::var_os("STAVE_INTERP_CHECK").is_some_and(|v| v == "1" || v == "borrow")
}

/// Whether `STAVE_INTERP_CHECK=borrow` is set: the default of [`Limits::borrow`] and of
/// [`crate::pipeline::Options::tracked`].
pub fn borrow_from_env() -> bool {
    std::env::var_os("STAVE_INTERP_CHECK").is_some_and(|v| v == "borrow")
}

impl Default for Limits {
    fn default() -> Limits {
        Limits {
            max_steps: 20_000_000_000,
            max_depth: 20_000,
            check: check_from_env(),
            borrow: borrow_from_env(),
            level: Level::Checked,
        }
    }
}

/// What an interpreted run produced, plus the syscall numbers it made (in order).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Interpreted {
    pub ran: Ran,
    pub syscalls: Vec<u64>,
    pub steps: u64,
    /// Checking mode: the runtime-allocator blocks still live at exit, as (size, where
    /// allocated); not an error (a panic exits without drops, `mem.forget` leaks by design).
    pub leaks: Vec<(u64, String)>,
}

/// A run without an exit status: a report of a checking mode, a program the interpreter cannot
/// run, or a limit.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Stopped {
    /// Why: the text [`run`] fails with.
    pub error: String,
    /// What the program had written to fd 1 and to fd 2.
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

/// An error from before the program started: it wrote nothing.
impl From<String> for Stopped {
    fn from(error: String) -> Stopped {
        Stopped { error, ..Stopped::default() }
    }
}

/// Runs `m` (a module lowered for `target`) with `main_path` as `main`, argv `[prog, args..]`,
/// and `files` (relative path → bytes) readable through `openat`.
pub fn run(
    m: &Module,
    main_path: &str,
    target: Triple,
    args: &[&[u8]],
    files: &[(String, Vec<u8>)],
    limits: Limits,
) -> Result<Interpreted, String> {
    run_keeping_output(m, main_path, target, args, files, limits).map_err(|s| s.error)
}

/// [`run`], whose failure also holds what the program wrote before it.
pub fn run_keeping_output(
    m: &Module,
    main_path: &str,
    target: Triple,
    args: &[&[u8]],
    files: &[(String, Vec<u8>)],
    limits: Limits,
) -> Result<Interpreted, Stopped> {
    let abi = match target.arch() {
        Arch::X86_64 => SyscallAbi::X86_64,
        Arch::Aarch64 => SyscallAbi::Aarch64,
        Arch::Gpu => return Err(format!("no interpreter host for {target}").into()),
    };
    let mut m = m.clone();
    let stub =
        stave_sema::lower::interp_main_stub(&mut m, main_path).ok_or_else(|| format!("no `{main_path}`"))?;
    let find = |k: Known| m.known_func(k).ok_or_else(|| format!("no `{k}` in the module"));
    let entry = find(Known::StartEntry)?;
    let trap = find(Known::Trap)?;
    let mut host = BufferHost::new(abi);
    host.values.insert(stave_ir::intrinsics::Kind::MainAddr, stave_ir::fn_word(stub));
    host.values.insert(stave_ir::intrinsics::Kind::SignalHandlerAddr, 0);
    for (k, v) in files {
        host.files.insert(k.as_bytes().to_vec(), v.clone());
    }
    let cfg = Config {
        max_steps: limits.max_steps,
        max_depth: limits.max_depth,
        check: limits.check || limits.borrow,
        borrow: limits.borrow,
        level: limits.level,
        ..Config::default()
    };
    let mut it = Interp::new(&m, host, cfg).map_err(|e| format!("interp: {e:?}"))?;
    let exit = match to_exit(&mut it, &m, entry, trap, args) {
        Ok(exit) => exit,
        Err(error) => {
            let h = it.into_host();
            return Err(Stopped { error, stdout: h.stdout, stderr: h.stderr });
        }
    };
    let steps = it.steps();
    let leaks = it
        .live_heap_blocks()
        .into_iter()
        .map(|(_, size, at)| (size, MemReport::trace_text(&m, &at)))
        .collect();
    let h = it.into_host();
    Ok(Interpreted {
        ran: Ran { exit, stdout: h.stdout, stderr: h.stderr },
        syscalls: h.log.iter().map(|l| l.0).collect(),
        steps,
        leaks,
    })
}

/// Sets up what `_start` hands the runtime, runs `entry` (and after a trap the handler `trap`),
/// and returns the program's exit status; the error is why the run has none.
fn to_exit(
    it: &mut Interp<'_, BufferHost>,
    m: &Module,
    entry: FuncId,
    trap: FuncId,
    args: &[&[u8]],
) -> Result<i32, String> {
    let n = stave_sema::lower::site_table_bytes(m, 0).len() as u64;
    let st = it.mem.alloc(n.max(8), 8).ok_or("interp: no memory for the site table")?;
    let bytes = stave_sema::lower::site_table_bytes(m, st);
    it.mem.write(st, &bytes).map_err(|e| format!("interp: site table: {e:?}"))?;
    let pc = it.mem.alloc(8, 8).ok_or("interp: no memory for the PC table")?;
    it.host.values.insert(stave_ir::intrinsics::Kind::SiteTable, st);
    it.host.values.insert(stave_ir::intrinsics::Kind::PcTable, pc);
    let mut argv: Vec<&[u8]> = vec![b"prog"];
    argv.extend_from_slice(args);
    let sp = it.process_stack(&argv, &[]).map_err(|e| format!("interp: process stack: {e:?}"))?;
    let mut out = it.run(entry, vec![Val::S(sp)]).map_err(|e| format!("interp: {e:?}"))?;
    if let Outcome::Trap(t) = out {
        let kind = PanicKind::ALL.iter().position(|k| *k == t.kind).unwrap_or(0) as u64;
        let site = if t.kind == PanicKind::StackOverflow {
            m.func(t.func).map_or(Site::NONE, |f| f.name_site)
        } else {
            t.site
        };
        out = it
            .run(trap, vec![Val::S(kind), Val::S(u64::from(site.0))])
            .map_err(|e| format!("interp: in the trap handler: {e:?}"))?;
    }
    let exit = match out {
        Outcome::Exit(c) => c,
        Outcome::MemError(r) => return Err(format!("interp: {}", r.render(m))),
        Outcome::BorrowError(r) => return Err(format!("interp: {}", r.render(m))),
        o => return Err(format!("interp: the program did not exit: {o:?}")),
    };
    // a `from` clause a call did not keep is no violation: the run went on to its end, and
    // the reports are its result
    let signatures = it.signature_reports();
    if let Some(first) = signatures.first() {
        let more = match it.signature_count() {
            0 | 1 => String::new(),
            n => format!("\n  and {} more signature reports", n - 1),
        };
        return Err(format!("interp: {first}{more}"));
    }
    Ok(exit)
}

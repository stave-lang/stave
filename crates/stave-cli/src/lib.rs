//! The `stave` command (contracts/cli.md), as a library so tests can drive it in process.
//!
//! Exit status: 0 success, 1 user error (diagnostics, including E1302/E1303/E1304 from
//! `--compiler gpu`), 2 usage error, 3 internal compiler error (always a bug).
//!
//! Commands whose implementation has not landed print "stave: `<cmd>` is not implemented yet
//! (...)" and exit 2: the request cannot be served, like an unknown command, and exit 3 is
//! reserved for bugs. Exit 2 also keeps CI from mistaking a missing feature for a crash.
//!
//! Compiling commands run the stage0 pipeline with the shipped `std` and `runtime`
//! (located by `stave_driver::shipped`: `STAVE_STD_DIR`, `<exe dir>/../lib/stave`, the repository root)
//! and print the diagnostics in canonical order:
//!
//! - `check`: through type and borrow checking.
//! - `build [-o OUT]`: type and borrow checking, then lowering, code generation, and the link.
//!   The static executable goes to `OUT`, default `./<package name>` (a single `.stv` file:
//!   `./<file stem>`); a name that is not a plain file name ([`output_file_name`]) is refused
//!   (exit 2) unless `-o` is given. A program without `fn main` is E0108 (exit 1). A program stage0
//!   cannot compile yet (vectors, closure captures, ...) exits 2 with the reason; any other
//!   back-end failure on a valid program is exit 3. `kind = "lib"` packages are not built yet.
//! - `run [PKG_DIR [ARGS]] [-- ARGS]`: builds like `build`, keeps the executable in memory
//!   (`stave_driver::exec::Executable`: no file is written), then runs it with ARGS and the
//!   inherited stdio; the exit status is the program's (`128 + signal` if killed). A target the
//!   host cannot run is E1001 (exit 1), checked before building.
//! - `run --interp [PKG_DIR [ARGS]] [-- ARGS]`: checks and lowers, then runs the program in the
//!   reference interpreter with its memory checks and borrow tracking ([`run_interp`]).
//! - `test [DIR]`: the conformance runner over DIR with the stage0 test compiler (builds and runs
//!   run tests, natively or through `--runner`; `--target` applies to tests without `TARGET`);
//!   when DIR is a package, also its `test fn`s (stave_driver::harness). Each test process may
//!   run `--timeout` seconds (default 60, 0: no limit).
//! - `fix [--dry-run]`: `check` in rounds, applying the `exact` fixes between them ([`fix`]).
//! - `lowering --target T [--op OP]`: the lowering table of the target's tier ([`lowering`]).
//! - `explain EXXXX [--json]`: the registry entry of a diagnostic code ([`explain`]).
//! - `ir emit [PKG_DIR] [--release] [--target T] [-o FILE]`: the program's IR text with its
//!   stack section, as a build up to the removal of proven checks (diagnostics, exit codes, and
//!   summary line of `build`).
//! - `ir check|fmt|opt|run|build FILE`: load IR text and check, reprint, optimize, interpret, or
//!   build it ([`ir`]).
//!
//! `--features` beyond the target's baseline and `--cache` are parsed and validated, then refused
//! as not implemented (exit 2): no flag is accepted and ignored.
//!
//! `STAVE_THREADS` sets the worker count; `STAVE_SEMA_SHUFFLE` is stave-sema's test knob (dumps must not
//! change); `STAVE_PROFILE` prints the step profile of a compile on stderr (`stave_driver::prof`).

pub mod args;
pub mod dup;
pub mod effects_report;
pub mod explain;
pub mod fix;
pub mod fmt;
pub mod ir;
pub mod loops_report;
pub mod lowering;
pub mod run_interp;
pub mod unsafe_report;

use std::io::Write;
use std::panic::{self, AssertUnwindSafe};
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use args::{Args, Cmd, DaemonCmd, DiagFormat, IrVerb, Parsed, USAGE};
use stave_driver::build::Failure;
use stave_driver::conformance::{self, Config, stage0};
use stave_driver::dump::{self, DumpError, DumpStage};
use stave_driver::exec::{self, Executable, RunSpec};
use stave_driver::harness::{self, HarnessError};
use stave_driver::package;
use stave_driver::pipeline::{self, Goal, Options, Output, StageTiming};
use stave_driver::prof;
use stave_driver::select::{self, ProbeInput, SelectError, Selection};
use stave_driver::shipped::{self, Library};
use stave_sema::PackageKind;
use stave_target::Triple;

pub const EXIT_OK: i32 = 0;
pub const EXIT_USER: i32 = 1;
pub const EXIT_USAGE: i32 = 2;
pub const EXIT_ICE: i32 = 3;

/// This binary's build id (16 hex digits, resident-protocol.md): `STAVE_BUILD_ID` at build time.
/// Without one no stage1 image matches (probe step 2 fails).
const BUILD_ID: Option<&str> = option_env!("STAVE_BUILD_ID");

/// Largest accepted `STAVE_THREADS`.
const MAX_THREADS: usize = 4096;

/// Run `stave` with `argv` (without the program name). Never panics on bad input; output errors
/// (e.g. a closed pipe) are ignored.
pub fn run(argv: &[String], out: &mut dyn Write, err: &mut dyn Write) -> i32 {
    match args::parse(argv) {
        Err(e) => {
            let _ = writeln!(err, "stave: {e}\nrun `stave --help` for usage");
            EXIT_USAGE
        }
        Ok(Parsed::Help) => {
            let _ = out.write_all(USAGE.as_bytes());
            EXIT_OK
        }
        Ok(Parsed::Version) => {
            let _ = writeln!(out, "stave {} (stage0)", env!("CARGO_PKG_VERSION"));
            EXIT_OK
        }
        Ok(Parsed::Args(a)) => dispatch(&a, out, err),
    }
}

pub(crate) fn not_implemented(what: &str, reason: &str, err: &mut dyn Write) -> i32 {
    let _ = writeln!(err, "stave: `{what}` is not implemented yet ({reason})");
    EXIT_USAGE
}

fn dispatch(a: &Args, out: &mut dyn Write, err: &mut dyn Write) -> i32 {
    if let (Cmd::Ir, Some(verb)) = (a.cmd, a.ir)
        && verb != IrVerb::Emit
    {
        return ir::run(a, verb, out, err);
    }
    if a.interp {
        return run_interp::run(a, out, err);
    }
    if let Some(command) = a.cmd.compile_command() {
        if a.target.features != a.target.triple.baseline() {
            return not_implemented(
                "--features",
                "stage0 builds use the target's baseline features; choose a level with --target",
                err,
            );
        }
        if a.cache.is_some() {
            return not_implemented("--cache", "stage0 has no incremental cache", err);
        }
        let exe = std::env::current_exe().ok();
        let input = ProbeInput {
            command,
            target: a.target.triple,
            // The manifest has no C-link keys (an unknown key is E1002): no package declares
            // C-link inputs.
            links_c: None,
            exe: exe.as_deref(),
            build_id: BUILD_ID,
        };
        return match select::select(a.compiler, &input) {
            Err(e) => emit_select_error(&e, &stave_diag::SourceFiles::default(), a.diagnostics, err),
            // No stage1 image exists yet, so the probe never selects stage1.
            Ok(Selection::Stage1(_)) => not_implemented("--compiler gpu (stage1)", "needs stage1", err),
            Ok(selection) => match threads_from_env(std::env::var("STAVE_THREADS").ok().as_deref()) {
                Err(msg) => {
                    let _ = writeln!(err, "stave: {msg}\nrun `stave --help` for usage");
                    EXIT_USAGE
                }
                Ok(threads) if a.cmd == Cmd::Test => test(a, threads, &selection, out, err),
                Ok(threads) => compile(a, threads, &selection, out, err),
            },
        };
    }
    match (a.cmd, a.daemon) {
        // No stage1 daemon exists yet, so none is running.
        (Cmd::Daemon, Some(DaemonCmd::Status)) => {
            let _ = writeln!(out, "daemon: not running");
            EXIT_OK
        }
        // contracts/cli.md: `daemon stop` with no daemon running prints the status and succeeds.
        (Cmd::Daemon, Some(DaemonCmd::Stop)) => {
            let _ = writeln!(out, "daemon: not running");
            EXIT_OK
        }
        (Cmd::Daemon, _) => not_implemented("daemon evict", "needs the stage1 daemon", err),
        (Cmd::UnsafeReport, _) => unsafe_report::run(a, out, err),
        (Cmd::Effects, _) => effects_report::run(a, out, err),
        (Cmd::Loops, _) => loops_report::run(a, out, err),
        (Cmd::Dup, _) => dup::run(a, out, err),
        (Cmd::Fix, _) => fix::run(a, out, err),
        (Cmd::Fmt, _) => fmt::run(a, out, err),
        (Cmd::Lowering, _) => lowering::run(a, out, err),
        (Cmd::Explain, _) => explain::run(a, out, err),
        (cmd, _) => not_implemented(cmd.name(), "planned", err),
    }
}

/// `STAVE_THREADS`: unset or empty = the default count; otherwise 1..=4096.
pub fn threads_from_env(v: Option<&str>) -> Result<Option<usize>, String> {
    match v.map(str::trim) {
        None | Some("") => Ok(None),
        Some(s) => match s.parse::<usize>() {
            Ok(n) if (1..=MAX_THREADS).contains(&n) => Ok(Some(n)),
            _ => Err(format!("STAVE_THREADS must be a thread count 1..={MAX_THREADS}, not `{s}`")),
        },
    }
}

fn pkg_path(a: &Args) -> PathBuf {
    a.pkg_dir.clone().unwrap_or_else(|| PathBuf::from("."))
}

/// The shipped `std` and `runtime`; not found is a usage error (the installation cannot serve
/// the request).
fn library(err: &mut dyn Write) -> Result<Library, i32> {
    shipped::locate().map_err(|e| {
        let _ = writeln!(err, "stave: {e}");
        EXIT_USAGE
    })
}

/// One diagnostic in the `--diagnostics` format; exit 1.
fn emit_diag(
    d: &stave_diag::Diagnostic,
    files: &stave_diag::SourceFiles,
    format: DiagFormat,
    err: &mut dyn Write,
) -> i32 {
    let text = match format {
        DiagFormat::Human => stave_diag::emit_human(std::slice::from_ref(d), files),
        DiagFormat::Json => stave_diag::emit_json(std::slice::from_ref(d), files),
    };
    match text {
        Ok(t) => {
            let _ = err.write_all(t.as_bytes());
            EXIT_USER
        }
        Err(e) => internal_error(&e.to_string(), err),
    }
}

/// One location-less diagnostic in the `--diagnostics` format; exit 1.
fn emit_unlocated(d: &stave_diag::Diagnostic, format: DiagFormat, err: &mut dyn Write) -> i32 {
    emit_diag(d, &stave_diag::SourceFiles::default(), format, err)
}

/// E1001 (no location) in the `--diagnostics` format: `target` cannot run on this host.
fn emit_e1001(target: Triple, format: DiagFormat, err: &mut dyn Write) -> i32 {
    match stave_diag::Diagnostic::new("E1001", None, &[("target", target.name())], None, &[]) {
        Ok(d) => emit_unlocated(&d, format, err),
        Err(e) => internal_error(&format!("E1001: {e}"), err),
    }
}

/// `name` as the default output file name. It must be one plain path component that is not a
/// flag: not empty, `.`, or `..`, no `/`, `\`, or NUL, no leading `-`. The name comes from the
/// manifest (or the source file name), so anything else would let the input choose where the
/// executable is written (`/usr/local/bin/ls`, `../x`).
pub fn output_file_name(name: &str) -> Result<&str, String> {
    let bad = name.is_empty()
        || name == "."
        || name == ".."
        || name.starts_with('-')
        || name.contains(['/', '\\', '\0']);
    if bad {
        Err(format!(
            "`{}` cannot be the output file name (one path component: no `/`, `\\`, or NUL, not \
             `.` or `..`, no leading `-`)",
            name.escape_debug()
        ))
    } else {
        Ok(name)
    }
}

/// The default executable name: the root package's name, or the stem of a single `.stv` file,
/// checked by [`output_file_name`].
fn default_out_name(output: &Output, root: &Path) -> Result<String, String> {
    let (what, name) = match output.program.packages.iter().find(|p| p.is_root) {
        Some(p) if p.kind != PackageKind::SingleFile => ("package name", p.name.clone()),
        _ => (
            "file stem",
            root.file_stem().map_or_else(|| "a.out".to_string(), |s| s.to_string_lossy().into_owned()),
        ),
    };
    output_file_name(&name).map(str::to_string).map_err(|e| format!("{what} {e}"))
}

/// Where `stave build` writes the executable: `-o OUT`, else the default name in the current
/// directory.
fn artifact_path(a: &Args, output: &Output, root: &Path) -> Result<PathBuf, String> {
    if let Some(o) = &a.out {
        return Ok(o.clone());
    }
    default_out_name(output, root)
        .map(PathBuf::from)
        .map_err(|e| format!("{e}; name the executable with -o OUT"))
}

/// Says on `err`, once per `said`, that programs run from temporary files
/// (`stave_driver::exec::fallback_note`).
fn note_fallback(said: &mut bool, err: &mut dyn Write) {
    if !*said && let Some(note) = exec::fallback_note() {
        let _ = writeln!(err, "stave: {note}");
        *said = true;
    }
}

/// Whether this is `stave run` of a file that starts with a shebang line. Such a run prints no
/// summary line: stderr holds only the diagnostics and what the program writes.
fn runs_shebang_script(a: &Args, root: &Path) -> bool {
    use std::io::Read;
    let mut head = [0u8; 2];
    a.cmd == Cmd::Run
        && std::fs::File::open(root).and_then(|mut f| f.read_exact(&mut head)).is_ok()
        && head == *b"#!"
}

/// `stave check`, `stave build`, `stave run`, and the `STAVE_PROFILE` step profile of the run.
fn compile(
    a: &Args,
    threads: Option<usize>,
    selection: &Selection,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> i32 {
    prof::start();
    let code = compile_steps(a, threads, selection, out, err);
    // the pipeline's output and the worker pool are released by now
    prof::mark("release");
    let _ = err.write_all(prof::report().as_bytes());
    code
}

fn compile_steps(
    a: &Args,
    threads: Option<usize>,
    selection: &Selection,
    stdout: &mut dyn Write,
    err: &mut dyn Write,
) -> i32 {
    let path = pkg_path(a);
    if let Err(e) = package::check_root(&path) {
        let _ = writeln!(err, "stave: {e}");
        return EXIT_USAGE;
    }
    let triple = a.target.triple;
    if a.watch {
        return not_implemented("build --watch", "planned", err);
    }
    if a.cmd == Cmd::Run && triple != Triple::GpuSm86 && !exec::can_run(triple) {
        return emit_e1001(triple, a.diagnostics, err);
    }
    let lib = match library(err) {
        Ok(l) => l,
        Err(code) => return code,
    };
    // `ir emit` is a build that stops after lowering.
    let goal = if matches!(a.cmd, Cmd::Check | Cmd::Ir) { Goal::Check } else { Goal::Build };
    let pool = match pipeline::thread_pool(threads) {
        Ok(p) => p,
        Err(e) => {
            let _ = writeln!(err, "stave: {e}");
            return EXIT_USAGE;
        }
    };
    let start = Instant::now();
    let mut opts = Options::new(goal).threads(threads);
    opts.target = Some(triple);
    opts.release = a.release;
    opts.lower = a.cmd == Cmd::Ir || a.dump.iter().any(|d| matches!(*d, "lir" | "ir" | "opt"));
    opts.keep_lowered = a.dump.contains(&"lir");
    opts.needs_main = a.cmd == Cmd::Ir;
    opts.borrow_dump = a.dump.contains(&"borrow");
    opts.mir_dump = a.dump.contains(&"mir");
    opts.flow_dump = a.dump.contains(&"flow");
    prof::mark("setup");
    let output = pipeline::run_on(&pool, &path, &lib, &opts);

    if let Err(code) = emit_diagnostics(&output, a.diagnostics, err) {
        return code;
    }
    prof::mark("emit-diagnostics");

    let no_lib = (goal == Goal::Build || a.cmd == Cmd::Ir)
        .then_some("building a library (`kind = \"lib\"`) is not implemented yet");
    let mut program: Option<Executable> = None;
    let code = match write_dumps_and_stop(a, &output, no_lib, err, |stages, dir| {
        pool.install(|| dump::write_dumps(&output, stages, dir))
    }) {
        Err(code) => return code,
        Ok(Some(code)) => code,
        Ok(None) => {
            if let Some(img) = &output.image {
                let done = if a.cmd == Cmd::Run {
                    // The program is named like the file `build` would write, and refused the same way.
                    default_out_name(&output, &path).and_then(|name| {
                        let x = Executable::new(&name, img.bytes())
                            .map_err(|e| format!("cannot load the program: {e}"))?;
                        program = Some(x);
                        Ok(())
                    })
                } else {
                    artifact_path(a, &output, &path).and_then(|p| {
                        img.write_file(&p).map_err(|e| format!("cannot write {}: {e}", p.display()))
                    })
                };
                match done {
                    Ok(()) => EXIT_OK,
                    Err(e) => {
                        let _ = writeln!(err, "stave: {e}");
                        EXIT_USAGE
                    }
                }
            } else if a.cmd == Cmd::Ir {
                emit_ir(a, &output, stdout, err)
            } else {
                EXIT_OK
            }
        }
    };
    prof::mark("write");
    let total_ms = start.elapsed().as_secs_f64() * 1000.0;
    if a.timings {
        print_timings(&output, total_ms, a.diagnostics, err);
    }
    if !runs_shebang_script(a, &path) && matches!(a.diagnostics, DiagFormat::Human) {
        for e in output.typeck.iter().flat_map(|t| t.emulated()) {
            let at = match output.files().locate(e.span) {
                Ok(l) => format!("{}:{}:{}", l.path, l.line, l.col),
                Err(_) => "?".to_string(),
            };
            let _ = writeln!(err, "emulated: {at}: {} on {} ({triple})", e.op, e.ty);
        }
        for l in output.stack_lines() {
            let _ = writeln!(err, "{l}");
        }
        let _ = writeln!(err, "{}", select::summary_line(selection, total_ms as u64));
    }
    release(output);
    let Some(mut program) = program else { return code };
    let mut said = false;
    note_fallback(&mut said, err);
    let _ = err.flush();
    let spec = RunSpec { args: &a.run_args, runner: None, cwd: None, inherit: true };
    let ran = program.run(&spec);
    note_fallback(&mut said, err);
    match ran {
        Ok(r) => r.exit,
        Err(e) => {
            let _ = writeln!(err, "stave: cannot run the program: {e}");
            EXIT_USAGE
        }
    }
}

/// The diagnostics of `output` on `err` in `format`. `Err`: the exit status when they cannot be
/// rendered (a compiler bug).
fn emit_diagnostics(output: &Output, format: DiagFormat, err: &mut dyn Write) -> Result<(), i32> {
    let text = match format {
        DiagFormat::Human => stave_diag::emit_human(&output.diagnostics, output.files()),
        DiagFormat::Json => stave_diag::emit_json(&output.diagnostics, output.files()),
    };
    match text {
        Ok(t) => {
            let _ = err.write_all(t.as_bytes());
            Ok(())
        }
        Err(e) => Err(internal_error(&e.to_string(), err)),
    }
}

/// Writes requested `--dump` stages, then checks [`stopped`] precedence before reporting any
/// `NotRun` stage. `Err(code)` means dump I/O or rendering aborted before summary output;
/// `Ok(Some(code))` means the pipeline or a `NotRun` stage stopped the run.
fn write_dumps_and_stop(
    a: &Args,
    output: &Output,
    no_lib: Option<&str>,
    err: &mut dyn Write,
    write: impl FnOnce(&[DumpStage], &Path) -> Result<(), DumpError>,
) -> Result<Option<i32>, i32> {
    let mut dump_not_run = None;
    if let Some(dir) = &a.dump_dir {
        let stages: Vec<DumpStage> = a.dump.iter().filter_map(|s| DumpStage::parse(s)).collect();
        match write(&stages, dir) {
            Ok(()) => {}
            Err(DumpError::Locate(e)) => return Err(internal_error(&e.to_string(), err)),
            Err(DumpError::Internal(e)) => return Err(internal_error(&e, err)),
            Err(DumpError::NotRun(s)) => dump_not_run = Some(DumpError::NotRun(s)),
            Err(e) => {
                let _ = writeln!(err, "stave: {e}");
                return Err(EXIT_USAGE);
            }
        }
    }
    if let Some(code) = stopped(output, no_lib, err) {
        return Ok(Some(code));
    }
    if let Some(e) = dump_not_run {
        let _ = writeln!(err, "stave: {e}");
        return Ok(Some(EXIT_USAGE));
    }
    Ok(None)
}

/// The exit status of a run that ends with the pipeline: on a compiler bug (it wins over error
/// diagnostics: a dropped one may be the only real error), on error diagnostics, on a library
/// root when `no_lib` says why one is refused, and on any other failure. A reason that is no
/// diagnostic goes to `err`. `None`: the output can be used.
pub(crate) fn stopped(output: &Output, no_lib: Option<&str>, err: &mut dyn Write) -> Option<i32> {
    if let Some(f @ Failure::Internal { .. }) = &output.failure {
        return Some(internal_error(&f.to_string(), err));
    }
    if output.has_errors() {
        return Some(EXIT_USER);
    }
    let lib_root = output.program.packages.iter().any(|p| p.is_root && p.kind == PackageKind::Lib);
    let why = match no_lib.filter(|_| lib_root) {
        Some(why) => why.to_string(),
        None => output.failure.as_ref()?.to_string(),
    };
    let _ = writeln!(err, "stave: {why}");
    Some(EXIT_USAGE)
}

/// Emits error diagnostics (in `--json` or human form) and applies [`stopped`] precedence so
/// `Failure::Internal` always wins over `output.has_errors()`.
pub(crate) fn stop_on_failure_or_errors(output: &Output, json: bool, err: &mut dyn Write) -> Option<i32> {
    if output.has_errors() {
        let format = if json { DiagFormat::Json } else { DiagFormat::Human };
        if let Err(code) = emit_diagnostics(output, format, err) {
            return Some(code);
        }
    }
    stopped(output, None, err)
}

/// `stave ir emit`: the IR text of the lowered program, in the emit form, to `-o FILE` or stdout.
fn emit_ir(a: &Args, output: &Output, stdout: &mut dyn Write, err: &mut dyn Write) -> i32 {
    let text = match dump::emit_text(output) {
        Ok(t) => t,
        Err(DumpError::Internal(e)) => return internal_error(&e, err),
        Err(e) => return internal_error(&e.to_string(), err),
    };
    let written = match &a.out {
        Some(p) => {
            std::fs::write(p, text.as_bytes()).map_err(|e| format!("cannot write {}: {e}", p.display()))
        }
        None => stdout.write_all(text.as_bytes()).map_err(|e| format!("cannot write the output: {e}")),
    };
    match written {
        Ok(()) => EXIT_OK,
        Err(e) => {
            let _ = writeln!(err, "stave: {e}");
            EXIT_USAGE
        }
    }
}

/// Frees a finished run's output off the calling thread: the command does not wait for the
/// millions of small frees (the `stave` process exits meanwhile; an in-process caller gets its
/// memory back when the thread is done).
fn release(output: Output) {
    // a thread that cannot start drops the closure, and with it the output, right here
    let _ = std::thread::Builder::new().name("release".to_string()).spawn(move || drop(output));
}

/// The `compiler` field of `--timings` for a stage0 run.
const COMPILER_STAGE0: &str = "cpu (stage0)";

fn print_timings(output: &Output, total_ms: f64, format: DiagFormat, err: &mut dyn Write) {
    let _ = err.write_all(render_timings(&output.timings, total_ms, format).as_bytes());
}

/// `--timings` text: human lines, or one `{"kind":"timings",...}` JSON line
/// (diagnostics.schema.json `$defs/timings`).
pub fn render_timings(timings: &[StageTiming], total_ms: f64, format: DiagFormat) -> String {
    let mut s = String::new();
    match format {
        DiagFormat::Human => {
            s.push_str(&format!("compiler: {COMPILER_STAGE0}\n"));
            for t in timings {
                s.push_str(&format!(
                    "  {:<10} {:>10.3} ms {:>10} {}\n",
                    t.stage.name(),
                    t.ms,
                    t.items,
                    t.stage.unit()
                ));
            }
            s.push_str(&format!("  {:<10} {:>10.3} ms\n", "total", total_ms));
        }
        DiagFormat::Json => {
            s.push_str("{\"kind\":\"timings\",\"stages\":[");
            for (i, t) in timings.iter().enumerate() {
                if i > 0 {
                    s.push(',');
                }
                let ms = if t.ms.is_finite() { t.ms.max(0.0) } else { 0.0 };
                s.push_str(&format!(
                    "{{\"stage\":\"{}\",\"ms\":{ms:.3},\"items\":{}",
                    t.stage.name(),
                    t.items
                ));
                if let Some(r) = t.rounds {
                    s.push_str(&format!(",\"rounds\":{r}"));
                }
                if let Some(f) = t.fallbacks {
                    s.push_str(&format!(",\"fallbacks\":{f}"));
                }
                s.push('}');
            }
            s.push_str(&format!("],\"compiler\":{}}}\n", stave_diag::json_string(COMPILER_STAGE0)));
        }
    }
    s
}

fn exit_rank(code: i32) -> u8 {
    match code {
        EXIT_ICE => 3,
        EXIT_USER => 2,
        EXIT_USAGE => 1,
        _ => 0,
    }
}

fn combine_exit(current: i32, next: i32) -> i32 {
    if exit_rank(next) > exit_rank(current) { next } else { current }
}

fn harness_failure(f: Failure, err: &mut dyn Write) -> i32 {
    match f {
        Failure::Internal { .. } => internal_error(&format!("test fns: {f}"), err),
        Failure::Unsupported { .. } | Failure::NoMain | Failure::Target(_) | Failure::NoHostTarget => {
            let _ = writeln!(err, "stave: test fns: {f}");
            EXIT_USAGE
        }
    }
}

fn handle_harness(
    res: Result<harness::TestFnReport, HarnessError>,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> i32 {
    match res {
        Ok(r) => {
            let _ = out.write_all(r.render().as_bytes());
            if r.failed() == 0 { EXIT_OK } else { EXIT_USER }
        }
        // The conformance run reported the diagnostics already.
        Err(HarnessError::Diagnostics) => EXIT_USER,
        Err(HarnessError::Failure(f)) => harness_failure(f, err),
        Err(HarnessError::Io(e)) => {
            let _ = writeln!(err, "stave: test fns: {e}");
            EXIT_USER
        }
        Err(HarnessError::Selection(e)) => {
            let _ = writeln!(err, "stave: {e}");
            EXIT_USAGE
        }
    }
}

/// `stave test [DIR]`: the conformance runner over DIR (default `.`) with the stage0 compiler.
fn test(
    a: &Args,
    threads: Option<usize>,
    selection: &Selection,
    out: &mut dyn Write,
    err: &mut dyn Write,
) -> i32 {
    let lib = match library(err) {
        Ok(l) => l,
        Err(code) => return code,
    };
    test_with(a, threads, selection, lib, out, err, |root, lib, opts, sel| {
        let pool = pipeline::thread_pool(threads).map_err(|e| e.to_string())?;
        Ok(harness::run(&pool, root, lib, opts, sel))
    })
}

fn test_with(
    a: &Args,
    threads: Option<usize>,
    selection: &Selection,
    lib: Library,
    out: &mut dyn Write,
    err: &mut dyn Write,
    run_harness: impl FnOnce(
        &Path,
        &Library,
        &Options,
        harness::Selection<'_>,
    ) -> Result<Result<harness::TestFnReport, HarnessError>, String>,
) -> i32 {
    let root = pkg_path(a);
    let start = Instant::now();
    let mut compiler = match stage0::Stage0::new(threads, lib.clone()) {
        Ok(c) => c,
        Err(e) => {
            let _ = writeln!(err, "stave: {e}");
            return EXIT_USAGE;
        }
    };
    let target = a.explicit_target.then_some(a.target.triple);
    // `--timeout 0`: no limit
    let timeout = match a.timeout {
        None => Some(harness::DEFAULT_TIMEOUT),
        Some(s) => (s > 0).then(|| Duration::from_secs(s)),
    };
    let cfg = Config {
        filter: a.filter.clone(),
        exact: a.exact,
        runner: a.runner.clone(),
        known_codes: Some(stage0::registry_codes()),
        target,
        timeout,
    };
    let report = match conformance::run_suite(&root, &cfg, &mut compiler) {
        Ok(r) => r,
        Err(e) => {
            let _ = writeln!(err, "stave: {}: {e}", display(&root));
            return EXIT_USAGE;
        }
    };
    let _ = out.write_all(report.render().as_bytes());
    let mut code = if report.is_success() { EXIT_OK } else { EXIT_USER };
    // A package: its `test fn`s too.
    if root.join("stave.toml").is_file() {
        let mut opts = Options::new(Goal::Check).threads(threads);
        opts.target = Some(a.target.triple);
        opts.release = a.release;
        let sel = harness::Selection {
            filter: a.filter.as_deref(),
            exact: a.exact,
            runner: a.runner.as_deref(),
            input: a.input,
            timeout,
        };
        let res = match run_harness(&root, &lib, &opts, sel) {
            Ok(r) => r,
            Err(e) => {
                let _ = writeln!(err, "stave: {e}");
                return EXIT_USAGE;
            }
        };
        let next = handle_harness(res, out, err);
        code = combine_exit(code, next);
    } else if let Some(i) = a.input {
        let _ =
            writeln!(err, "stave: --input {i}: {} is not a package, so it has no test fn", display(&root));
        code = combine_exit(code, EXIT_USAGE);
    }
    note_fallback(&mut false, err);
    let ms = start.elapsed().as_millis() as u64;
    let _ = writeln!(err, "{}", select::summary_line(selection, ms));
    code
}

fn display(p: &Path) -> String {
    p.display().to_string()
}

fn internal_error(msg: &str, err: &mut dyn Write) -> i32 {
    let _ = writeln!(
        err,
        "stave: internal compiler error: {msg}\nnote: this is a bug in Stave (exit status 3), never in your program."
    );
    EXIT_ICE
}

/// E1302/E1303/E1304 in the `--diagnostics` format; exit 1.
fn emit_select_error(
    e: &SelectError,
    files: &stave_diag::SourceFiles,
    format: DiagFormat,
    err: &mut dyn Write,
) -> i32 {
    match e.diagnostic() {
        Ok(d) => emit_diag(&d, files, format, err),
        Err(x) => internal_error(&format!("{}: {x}", e.code), err),
    }
}

fn panic_message(payload: &(dyn std::any::Any + Send)) -> &str {
    if let Some(s) = payload.downcast_ref::<&str>() {
        s
    } else if let Some(s) = payload.downcast_ref::<String>() {
        s
    } else {
        "unknown panic payload"
    }
}

/// Run `f`; any panic becomes exit 3 with a bug-report hint on stderr. Worker threads that
/// cannot be created are a plain error (exit 2): the machine's limits, not a bug.
pub fn guarded(f: impl FnOnce() -> i32) -> i32 {
    panic::set_hook(Box::new(|info| {
        let loc = info.location().map(|l| format!(" at {}:{}", l.file(), l.line())).unwrap_or_default();
        let _ = writeln!(
            std::io::stderr(),
            "stave: internal compiler error: {}{loc}\n\
             note: this is a bug in Stave (exit status 3), never in your program. Please report it with \
             the command line, the `stave --version` output, and the input files.",
            panic_message(info.payload())
        );
    }));
    match panic::catch_unwind(AssertUnwindSafe(f)) {
        Ok(code) => code,
        Err(p) => match p.downcast_ref::<stave_sema::pool::NoThreads>() {
            Some(stave_sema::pool::NoThreads(e)) => {
                let _ = writeln!(std::io::stderr(), "stave: cannot start worker threads: {e}");
                EXIT_USAGE
            }
            None => EXIT_ICE,
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn stave(line: &str) -> (i32, String, String) {
        let argv: Vec<String> = line.split_whitespace().map(String::from).collect();
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let code = run(&argv, &mut out, &mut err);
        (code, String::from_utf8(out).unwrap(), String::from_utf8(err).unwrap())
    }

    #[test]
    fn exit_codes() {
        assert_eq!(stave("").0, EXIT_USAGE);
        let (c, out, _) = stave("--help");
        assert_eq!(c, EXIT_OK);
        assert!(out.starts_with("usage: stave"));
        let (c, _, err) = stave("build --bogus");
        assert_eq!(c, EXIT_USAGE);
        assert_eq!(err, "stave: unknown flag `--bogus`\nrun `stave --help` for usage\n");
        // No package here (the crate directory has no stave.toml): a usage error.
        let (c, _, err) = stave("build /nonexistent/stave-pkg");
        assert_eq!(c, EXIT_USAGE);
        assert!(err.starts_with("stave: /nonexistent/stave-pkg: "), "{err}");
        let (c, _, err) = stave("check .");
        assert_eq!(c, EXIT_USAGE);
        assert!(err.contains("not a package (no stave.toml)"), "{err}");
        let (c, _, err) = stave("test /nonexistent/stave-tests --compiler cpu");
        assert_eq!(c, EXIT_USAGE);
        assert!(err.starts_with("stave: /nonexistent/stave-tests: "), "{err}");
        assert_eq!(stave("explain E0201").0, EXIT_OK);
        assert_eq!(stave("explain E9999").0, EXIT_USAGE);
        assert_eq!(stave("daemon stop"), (EXIT_OK, "daemon: not running\n".to_string(), String::new()));
        assert_eq!(stave("daemon status"), (EXIT_OK, "daemon: not running\n".to_string(), String::new()));
    }

    #[test]
    fn compiler_gpu_reports_e1302() {
        let (c, out, err) = stave("build --compiler gpu");
        assert_eq!(c, EXIT_USER);
        assert!(out.is_empty());
        assert!(
            err.starts_with("error[E1302]: `--compiler gpu`: no usable GPU (stage1 image missing)\n  fix: "),
            "{err}"
        );
        let (c, _, err) = stave("check --compiler gpu --diagnostics json");
        assert_eq!(c, EXIT_USER);
        assert!(
            err.starts_with(r#"{"kind":"diagnostic","code":"E1302","severity":"error","message":"`--compiler gpu`: no usable GPU (stage1 image missing)","case":"","related":[],"fix":{"description":"use `--compiler auto`"#),
            "{err}"
        );
        assert!(err.ends_with("\"edits\":[]}}\n") && err.lines().count() == 1, "{err}");
        // Step 1 comes first for code-generating commands; `check` is not affected.
        let (c, _, err) = stave("build --compiler gpu --target aarch64-linux");
        assert_eq!(c, EXIT_USER);
        assert!(err.starts_with("error[E1303]: "), "{err}");
        assert!(stave("check --compiler gpu --target aarch64-linux").2.starts_with("error[E1302]: "));
        // auto falls back to stage0 (no package in the crate directory: usage error).
        assert_eq!(stave("build --compiler auto").0, EXIT_USAGE);
        // Commands that always run in stage0 ignore --compiler gpu.
        assert_eq!(stave("explain E0201 --compiler gpu").0, EXIT_OK);
    }

    #[test]
    fn emit_select_error_formats_e1304_with_primary_span() {
        let mut files = stave_diag::SourceFiles::new();
        let fid = files.add("app", "stave.toml", b"name = \"app\"\nc_libs = [\"foo\"]\n").unwrap();
        let span = stave_diag::Span::new(fid, 13, 16);
        let input = ProbeInput {
            command: select::CompileCommand::Build,
            target: Triple::parse("x86_64-linux").unwrap(),
            links_c: Some(span),
            exe: None,
            build_id: None,
        };
        let sel_err = select::select(select::CompilerChoice::Gpu, &input).unwrap_err();
        assert_eq!(sel_err.code, "E1304");

        let mut human_err = Vec::new();
        let code = emit_select_error(&sel_err, &files, DiagFormat::Human, &mut human_err);
        let human = String::from_utf8(human_err).unwrap();
        assert_eq!(code, EXIT_USER, "{human}");
        assert!(human.starts_with("stave.toml:2:1: error[E1304]: "), "{human}");
        assert!(human.contains("the package links C objects here"), "{human}");

        let mut json_err = Vec::new();
        let code = emit_select_error(&sel_err, &files, DiagFormat::Json, &mut json_err);
        let json = String::from_utf8(json_err).unwrap();
        assert_eq!(code, EXIT_USER, "{json}");
        assert!(json.contains("\"code\":\"E1304\""), "{json}");
        assert!(json.contains("\"primary\":{\"file\":\"stave.toml\",\"line\":2,\"col\":1"), "{json}");
    }

    #[test]
    fn stave_threads() {
        assert_eq!(threads_from_env(None), Ok(None));
        assert_eq!(threads_from_env(Some("")), Ok(None));
        assert_eq!(threads_from_env(Some("12")), Ok(Some(12)));
        assert!(threads_from_env(Some("0")).is_err());
        assert!(threads_from_env(Some("x")).is_err());
        assert!(threads_from_env(Some("5000")).is_err());
    }

    #[test]
    fn timings_text() {
        use stave_driver::pipeline::Stage;
        let t = [
            StageTiming { stage: Stage::Read, ms: 1.5, items: 10, rounds: None, fallbacks: None },
            StageTiming { stage: Stage::Items, ms: 0.25, items: 3, rounds: Some(2), fallbacks: Some(0) },
        ];
        assert_eq!(
            render_timings(&t, 2.0, DiagFormat::Json),
            "{\"kind\":\"timings\",\"stages\":[{\"stage\":\"read\",\"ms\":1.500,\"items\":10},\
             {\"stage\":\"items\",\"ms\":0.250,\"items\":3,\"rounds\":2,\"fallbacks\":0}],\
             \"compiler\":\"cpu (stage0)\"}\n"
        );
        let h = render_timings(&t, 2.0, DiagFormat::Human);
        assert!(
            h.starts_with("compiler: cpu (stage0)\n  read            1.500 ms         10 lines\n"),
            "{h}"
        );
        assert!(h.ends_with("  total           2.000 ms\n"), "{h}");
    }

    #[test]
    fn output_names() {
        for ok in ["app", "a.out", "my-app", "x_1", ".hidden", "é"] {
            assert_eq!(output_file_name(ok), Ok(ok));
        }
        for bad in ["", ".", "..", "../x", "/opt/bin/ls", "a/b", "a\\b", "a\0b", "-o", "--help"] {
            assert!(output_file_name(bad).is_err(), "{bad:?}");
        }
        assert!(output_file_name("a\0b").unwrap_err().contains("`a\\0b`"));
    }

    #[test]
    fn unimplemented_flags_are_refused() {
        // Refused before the package is looked at (the crate directory has none).
        let feature = if cfg!(target_arch = "aarch64") { "sve" } else { "avx2" };
        for cmd in ["build", "run", "check", "test"] {
            let (c, _, err) = stave(&format!("{cmd} --features {feature}"));
            assert_eq!(c, EXIT_USAGE, "{cmd}: {err}");
            assert!(err.starts_with("stave: `--features` is not implemented yet ("), "{cmd}: {err}");
            let (c, _, err) = stave(&format!("{cmd} --cache c"));
            assert_eq!(c, EXIT_USAGE, "{cmd}: {err}");
            assert!(err.starts_with("stave: `--cache` is not implemented yet ("), "{cmd}: {err}");
        }
    }

    #[test]
    fn panic_is_exit_3() {
        assert_eq!(guarded(|| panic!("boom")), EXIT_ICE);
        assert_eq!(guarded(|| 0), EXIT_OK);
        assert_eq!(guarded(|| 1), EXIT_USER);
    }

    fn parse_args(argv: &[&str]) -> Args {
        let v: Vec<String> = argv.iter().map(|s| (*s).to_string()).collect();
        match args::parse(&v).unwrap() {
            Parsed::Args(a) => *a,
            _ => unreachable!(),
        }
    }

    fn repo() -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
    }

    fn run_pipeline_on(rel: &str, goal: Goal) -> Output {
        let lib = Library::in_dir(&repo());
        let opts = Options::new(goal).threads(Some(1));
        pipeline::run(&repo().join(rel), &lib, &opts).unwrap()
    }

    #[test]
    fn secondary_subcommands_ice_beats_diagnostics() {
        let mut output = run_pipeline_on("tests/conformance/effects/unknown_effect.stv", Goal::Check);
        assert!(output.has_errors());
        assert!(output.typeck.is_some());
        output.failure = Some(pipeline::Stage::Typeck)
            .map(|stage| Failure::Internal { stage, message: "synthetic ice".to_string() });

        for (name, call) in [
            (
                "effects",
                effects_report::handle_output as fn(&Args, &Output, &mut dyn Write, &mut dyn Write) -> i32,
            ),
            ("loops", loops_report::handle_output),
            ("unsafe-report", unsafe_report::handle_output),
        ] {
            for flag in [&[][..], &["--json"][..]] {
                let mut argv = vec![name];
                argv.extend_from_slice(flag);
                let a = parse_args(&argv);
                let (mut out, mut err) = (Vec::new(), Vec::new());
                let code = call(&a, &output, &mut out, &mut err);
                let err_s = String::from_utf8(err).unwrap();
                assert_eq!(code, EXIT_ICE, "{name} {flag:?}: {err_s}");
                assert!(out.is_empty(), "{name} {flag:?} wrote stdout on ICE");
                assert!(err_s.contains("internal compiler error: typeck failed: synthetic ice"), "{err_s}");
            }
        }

        for flag in [&[][..], &["--json"][..]] {
            let mut argv = vec!["dup"];
            argv.extend_from_slice(flag);
            let a = parse_args(&argv);
            let (mut out, mut err) = (Vec::new(), Vec::new());
            let code = dup::handle_output(&a, &output, None, &mut out, &mut err);
            let err_s = String::from_utf8(err).unwrap();
            assert_eq!(code, EXIT_ICE, "dup {flag:?}: {err_s}");
            assert!(out.is_empty());
            assert!(err_s.contains("internal compiler error: typeck failed: synthetic ice"), "{err_s}");
        }
    }

    #[test]
    fn unsafe_report_handles_unsupported_without_panicking() {
        let mut output = run_pipeline_on("tests/conformance/dumps/valid_small/input", Goal::Parse);
        output.diagnostics.clear();
        output.failure = Some(Failure::Unsupported {
            stage: pipeline::Stage::Typeck,
            message: "unimplemented syntax at src/main.stv:1:1".to_string(),
        });
        assert!(output.typeck.is_none());

        let a = parse_args(&["unsafe-report"]);
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let code = unsafe_report::handle_output(&a, &output, &mut out, &mut err);
        let err_s = String::from_utf8(err).unwrap();
        assert_eq!(code, EXIT_USAGE, "{err_s}");
        assert!(out.is_empty());
        assert!(err_s.contains("not implemented yet"), "{err_s}");
        assert!(!err_s.contains("internal compiler error"), "{err_s}");
    }

    #[test]
    fn fix_aborts_before_writing_on_internal_error() {
        let dir = std::env::temp_dir().join(format!("stave_fix_ice_guard_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("main.stv");
        let initial = "struct Marker;\n\nfn main() -> i32 {\n    return 0;\n}\n";
        std::fs::write(&file, initial).unwrap();

        let lib = Library::in_dir(&repo());
        let base_opts = Options::new(Goal::Check).threads(Some(1));
        let path_s = file.display().to_string();

        // Round 0 finds an exact fix (E0026), round 1 hits Failure::Internal + errors: must not write.
        let a = parse_args(&["fix", &path_s]);
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let mut round = 0usize;
        let code = fix::run_with(
            &a,
            &mut out,
            &mut err,
            |opts| {
                round += 1;
                let mut o = pipeline::run(&file, &lib, opts).unwrap();
                if round >= 2 {
                    o.failure = Some(Failure::Internal {
                        stage: pipeline::Stage::Borrowck,
                        message: "round 1 ice".to_string(),
                    });
                }
                o
            },
            base_opts.clone(),
        );
        let err_s = String::from_utf8(err).unwrap();
        assert_eq!(code, EXIT_ICE, "{err_s}");
        assert!(out.is_empty());
        assert!(err_s.contains("internal compiler error: borrowck failed: round 1 ice"), "{err_s}");
        assert_eq!(std::fs::read_to_string(&file).unwrap(), initial);

        // Round 0 hits Failure::Internal alongside the exact fix: must abort before applying or writing.
        let (mut out, mut err) = (Vec::new(), Vec::new());
        let code = fix::run_with(
            &a,
            &mut out,
            &mut err,
            |opts| {
                let mut o = pipeline::run(&file, &lib, opts).unwrap();
                assert!(o.has_errors());
                o.failure = Some(Failure::Internal {
                    stage: pipeline::Stage::Typeck,
                    message: "round 0 ice".to_string(),
                });
                o
            },
            base_opts,
        );
        let err_s = String::from_utf8(err).unwrap();
        assert_eq!(code, EXIT_ICE, "{err_s}");
        assert!(out.is_empty());
        assert!(err_s.contains("internal compiler error: typeck failed: round 0 ice"), "{err_s}");
        assert_eq!(std::fs::read_to_string(&file).unwrap(), initial);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn write_dumps_and_stop_precedence() {
        let pool = pipeline::thread_pool(Some(1)).unwrap();
        let tmp = std::env::temp_dir().join(format!("stave_dump_stop_prec_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);

        // 1. Failure::Internal beats NotRun(Sigs) and has_errors() -> EXIT_ICE (3).
        let mut out_ice = run_pipeline_on("tests/conformance/dumps/unbalanced/input", Goal::Parse);
        assert!(out_ice.has_errors() && out_ice.typeck.is_none());
        out_ice.failure = Some(Failure::Internal {
            stage: pipeline::Stage::Typeck,
            message: "ice with not_run".to_string(),
        });
        let d1 = tmp.join("ice");
        let a1 = parse_args(&["check", "--dump=tokens,sigs,diags", "--dump-dir", &d1.display().to_string()]);
        let mut err = Vec::new();
        let res = write_dumps_and_stop(&a1, &out_ice, None, &mut err, |stages, dir| {
            pool.install(|| dump::write_dumps(&out_ice, stages, dir))
        });
        let err_s = String::from_utf8(err).unwrap();
        assert_eq!(res, Ok(Some(EXIT_ICE)), "{err_s}");
        assert!(err_s.contains("internal compiler error: typeck failed: ice with not_run"), "{err_s}");
        assert!(d1.join("tokens.txt").metadata().unwrap().len() > 0);
        assert!(d1.join("diags.txt").is_file());
        assert!(!d1.join("sigs.txt").exists());

        // 2. has_errors() beats NotRun(Sigs) -> EXIT_USER (1), without reporting NotRun.
        let mut out_err = run_pipeline_on("tests/conformance/dumps/unbalanced/input", Goal::Parse);
        assert!(out_err.has_errors() && out_err.typeck.is_none());
        out_err.failure = None;
        let d2 = tmp.join("err");
        let a2 = parse_args(&["check", "--dump=tokens,sigs,diags", "--dump-dir", &d2.display().to_string()]);
        let mut err = Vec::new();
        let res = write_dumps_and_stop(&a2, &out_err, None, &mut err, |stages, dir| {
            pool.install(|| dump::write_dumps(&out_err, stages, dir))
        });
        let err_s = String::from_utf8(err).unwrap();
        assert_eq!(res, Ok(Some(EXIT_USER)), "{err_s}");
        assert!(err_s.is_empty(), "{err_s}");
        assert!(d2.join("tokens.txt").is_file());
        assert!(d2.join("diags.txt").is_file());
        assert!(!d2.join("sigs.txt").exists());

        // 3. Failure::Unsupported beats NotRun(Sigs) -> EXIT_USAGE (2) with the Unsupported reason.
        let mut out_unsup = run_pipeline_on("tests/conformance/dumps/valid_small/input", Goal::Parse);
        out_unsup.diagnostics.clear();
        out_unsup.failure = Some(Failure::Unsupported {
            stage: pipeline::Stage::Typeck,
            message: "unsupported at main.stv:1:1".to_string(),
        });
        let d3 = tmp.join("unsup");
        let a3 = parse_args(&["check", "--dump=tokens,sigs,diags", "--dump-dir", &d3.display().to_string()]);
        let mut err = Vec::new();
        let res = write_dumps_and_stop(&a3, &out_unsup, None, &mut err, |stages, dir| {
            pool.install(|| dump::write_dumps(&out_unsup, stages, dir))
        });
        let err_s = String::from_utf8(err).unwrap();
        assert_eq!(res, Ok(Some(EXIT_USAGE)), "{err_s}");
        assert!(err_s.contains("not implemented yet"), "{err_s}");
        assert!(!err_s.contains("the run stopped before its stage"), "{err_s}");
        assert!(d3.join("tokens.txt").is_file());
        assert!(d3.join("diags.txt").is_file());
        assert!(!d3.join("sigs.txt").exists());

        // 4. No pipeline failure or error: NotRun(Ir) is reported without leaving 0-byte ir.txt.
        let out_check = run_pipeline_on("tests/conformance/dumps/valid_small/input", Goal::Check);
        assert!(out_check.failure.is_none() && !out_check.has_errors() && out_check.module.is_none());
        let d4 = tmp.join("not_run");
        let a4 = parse_args(&["check", "--dump=tokens,ir", "--dump-dir", &d4.display().to_string()]);
        let mut err = Vec::new();
        let res = write_dumps_and_stop(&a4, &out_check, None, &mut err, |stages, dir| {
            pool.install(|| dump::write_dumps(&out_check, stages, dir))
        });
        let err_s = String::from_utf8(err).unwrap();
        assert_eq!(res, Ok(Some(EXIT_USAGE)), "{err_s}");
        assert!(err_s.contains("dump `ir`: the run stopped before its stage"), "{err_s}");
        assert!(d4.join("tokens.txt").is_file());
        assert!(!d4.join("ir.txt").exists());
        let _ = std::fs::remove_dir_all(&tmp);
    }

    #[test]
    fn test_exit_precedence_with_harness_failures() {
        let tmp = std::env::temp_dir().join(format!("stave_test_prec_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&tmp);

        let pass_pkg = tmp.join("pass");
        std::fs::create_dir_all(pass_pkg.join("src")).unwrap();
        std::fs::write(pass_pkg.join("stave.toml"), "name = \"pass\"\nkind = \"bin\"\n").unwrap();
        std::fs::write(pass_pkg.join("src/main.stv"), "fn main() -> i32 {\n    return 0;\n}\n").unwrap();

        let fail_pkg = tmp.join("fail");
        std::fs::create_dir_all(fail_pkg.join("src")).unwrap();
        std::fs::write(fail_pkg.join("stave.toml"), "name = \"fail\"\nkind = \"bin\"\n").unwrap();
        std::fs::write(fail_pkg.join("src/main.stv"), "//~ EXIT 1\nfn main() -> i32 {\n    return 0;\n}\n")
            .unwrap();

        let lib = Library::in_dir(&repo());
        let sel = Selection::Stage0Forced;

        let run_case = |pkg: &Path, err_to_return: Failure| {
            let a = parse_args(&["test", &pkg.display().to_string()]);
            let (mut out, mut err) = (Vec::new(), Vec::new());
            let code = test_with(&a, Some(1), &sel, lib.clone(), &mut out, &mut err, |_, _, _, _| {
                Ok(Err(HarnessError::Failure(err_to_return)))
            });
            (code, String::from_utf8(err).unwrap())
        };

        // Failure::Internal exits 3 regardless of whether conformance passed or failed.
        let (code, err_s) = run_case(
            &pass_pkg,
            Failure::Internal { stage: pipeline::Stage::Lower, message: "synthetic ice".to_string() },
        );
        assert_eq!(code, EXIT_ICE, "{err_s}");
        assert!(err_s.contains("internal compiler error: test fns: lower failed: synthetic ice"), "{err_s}");

        let (code, err_s) = run_case(
            &fail_pkg,
            Failure::Internal { stage: pipeline::Stage::Typeck, message: "synthetic ice".to_string() },
        );
        assert_eq!(code, EXIT_ICE, "{err_s}");
        assert!(err_s.contains("internal compiler error: test fns: typeck failed: synthetic ice"), "{err_s}");

        // Non-Internal failures exit 2 when conformance passes, and lose to conformance failure (1).
        for f in [
            Failure::Unsupported { stage: pipeline::Stage::Codegen, message: "extern".to_string() },
            Failure::NoMain,
            Failure::Target(Triple::GpuSm86),
            Failure::NoHostTarget,
        ] {
            let (code, err_s) = run_case(&pass_pkg, f.clone());
            assert_eq!(code, EXIT_USAGE, "{f:?}: {err_s}");
            assert!(err_s.contains("stave: test fns:"), "{err_s}");

            let (code, err_s) = run_case(&fail_pkg, f.clone());
            assert_eq!(code, EXIT_USER, "{f:?}: {err_s}");
            assert!(err_s.contains("stave: test fns:"), "{err_s}");
        }

        let _ = std::fs::remove_dir_all(&tmp);
    }
}

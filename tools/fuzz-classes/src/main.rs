//! `fuzz-classes`: runs the programs of `gen_corpus::classes` through the compiler and judges
//! each one.
//!
//! ```text
//! fuzz-classes [--seed N] [--count M] [--class C[,C..]] [--time-budget S] [--jobs J]
//!              [--timeout S] [--release] [--stage1 BIN] [--strict-refusals] [--out DIR] [--repo DIR]
//! fuzz-classes --print --class C --seed N      the program of (C, N)
//! fuzz-classes --exec FILE [--release] [--stage1 BIN] [--strict-refusals] [--timeout S]
//! ```
//!
//! Program `k` of a run is class `k % classes` at seed `N + k / classes`. Each program is
//! compiled and run by a child process of this binary (`--exec`), so a compiler panic, abort, or
//! hang is caught and the run goes on. Findings:
//! - `ice`: the compiler panicked or died, or failed on a program without error diagnostics;
//! - `hang`: no answer within `--timeout`;
//! - `hole`: accepted, but the program must be rejected;
//! - `precision`: rejected with borrow diagnostics only (for `generic-sites`: also bound and
//!   view-kind ones, `classes::RULE_CODES`), but the program is valid;
//! - `generator`: rejected for another reason (the generator wrote invalid Stave), or a bad
//!   program rejected without any expected code;
//! - `mismatch`: accepted, and a native build prints or exits other than the interpreter;
//! - `trap`: accepted, and the run trapped (no generated program traps);
//! - `oracle`: accepted, and the interpreter leg in checking mode reported a memory error, a
//!   borrow violation, or a `from` clause a call did not keep (the report text is the detail).
//!   The mode is `STAVE_INTERP_CHECK` of the environment, `borrow` when unset (memory checks
//!   plus borrow tracking, contracts/borrow-model.md); `1` checks memory only.
//! - `s1-ice`, `s1-verdict`, `s1-output`, `s1-refusal`: differential findings when `--stage1`
//!   (or `STAVE_STAGE1`) is set.
//!
//! Each finding's program is saved under `DIR/findings/<kind>/<class>-<seed>.stv` with the
//! reason in its head comment; `DIR/summary.txt` gets the table printed at the end,
//! `DIR/programs.tsv` one line per program (class, seed, expected and actual verdict, finding,
//! case labels). Exit 1 when
//! a finding other than `precision` was made; precision notes are counted in the summary line.

use std::collections::BTreeMap;
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use gen_corpus::classes::{self, Class, Verdict};
use stave_diag::Severity;
use stave_driver::build::Failure;
use stave_driver::exec::{self, Ran, RunSpec};
use stave_driver::interp::{self, Limits};
use stave_driver::pipeline::{self, Goal, Options, Output, Stage};
use stave_driver::shipped::Library;
use stave_target::Triple;

mod diff;

use diff::{
    RunOutcome, Stage0Verdict, StepBudget, VerdictDiff, compare_run_outputs, compare_verdicts,
    decode_oneline, encode_oneline, normalize_codes, parent_exec_timeout, run_cmd_with_timeout,
    run_stage1_build,
};

const USAGE: &str =
    "usage: fuzz-classes [--seed N] [--count M] [--class C[,C..]] [--time-budget S] [--jobs J]
                    [--timeout S] [--release] [--stage1 BIN] [--strict-refusals] [--out DIR] [--repo DIR]
       fuzz-classes --print --class C --seed N
       fuzz-classes --exec FILE [--release] [--repo DIR] [--stage1 BIN] [--strict-refusals] [--timeout S]";

/// Finding kinds that fail a run.
const FAILING: [&str; 11] = [
    "ice",
    "hang",
    "hole",
    "generator",
    "mismatch",
    "trap",
    "oracle",
    "s1-ice",
    "s1-verdict",
    "s1-output",
    "s1-refusal",
];

struct Args {
    seed: u64,
    count: Option<u64>,
    classes: Vec<Class>,
    budget: Option<Duration>,
    jobs: usize,
    timeout: Duration,
    release: bool,
    stage1: Option<PathBuf>,
    strict_refusals: bool,
    out: PathBuf,
    repo: PathBuf,
    print: bool,
    exec: Option<PathBuf>,
}

fn parse_args_from(
    args: impl IntoIterator<Item = String>,
    env_stage1: Option<&OsStr>,
) -> Result<Args, String> {
    let mut a = Args {
        seed: 0,
        count: None,
        classes: Class::ALL.to_vec(),
        budget: None,
        jobs: 4,
        timeout: Duration::from_secs(60),
        release: false,
        stage1: None,
        strict_refusals: false,
        out: PathBuf::from("fuzz-out"),
        repo: Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."),
        print: false,
        exec: None,
    };
    let mut it = args.into_iter();
    while let Some(arg) = it.next() {
        let mut val = |name: &str| it.next().ok_or_else(|| format!("{name} needs a value"));
        let num = |name: &str, s: String| s.parse::<u64>().map_err(|e| format!("{name}: {e}"));
        match arg.as_str() {
            "--seed" => a.seed = num("--seed", val("--seed")?)?,
            "--count" => a.count = Some(num("--count", val("--count")?)?),
            "--class" => {
                let v = val("--class")?;
                a.classes = if v == "all" {
                    Class::ALL.to_vec()
                } else {
                    v.split(',')
                        .map(|c| Class::parse(c).ok_or_else(|| format!("unknown class {c:?}")))
                        .collect::<Result<_, _>>()?
                };
            }
            "--time-budget" => {
                a.budget = Some(Duration::from_secs(num("--time-budget", val("--time-budget")?)?))
            }
            "--jobs" => a.jobs = num("--jobs", val("--jobs")?)?.max(1) as usize,
            "--timeout" => a.timeout = Duration::from_secs(num("--timeout", val("--timeout")?)?),
            "--release" => a.release = true,
            "--stage1" => a.stage1 = Some(PathBuf::from(val("--stage1")?)),
            "--strict-refusals" => a.strict_refusals = true,
            "--out" | "-o" => a.out = PathBuf::from(val("--out")?),
            "--repo" => a.repo = PathBuf::from(val("--repo")?),
            "--print" => a.print = true,
            "--exec" => a.exec = Some(PathBuf::from(val("--exec")?)),
            "-h" | "--help" => return Err(String::new()),
            _ => return Err(format!("unknown argument {arg:?}")),
        }
    }
    if a.stage1.is_none()
        && let Some(env_bin) = env_stage1
        && !env_bin.is_empty()
    {
        a.stage1 = Some(PathBuf::from(env_bin));
    }
    if a.count.is_none() && a.budget.is_none() && !a.print && a.exec.is_none() {
        a.count = Some(1);
    }
    // A built program runs with its source's directory as the working directory, so its path
    // must not depend on this process's.
    for p in [Some(&mut a.out), Some(&mut a.repo), a.exec.as_mut()].into_iter().flatten() {
        *p = std::path::absolute(&*p).map_err(|e| format!("{}: {e}", p.display()))?;
    }
    if let Some(s1) = a.stage1.as_mut()
        && (s1.components().count() > 1 || s1.exists())
    {
        *s1 = std::path::absolute(&*s1).map_err(|e| format!("{}: {e}", s1.display()))?;
    }
    Ok(a)
}

fn parse_args() -> Result<Args, String> {
    parse_args_from(std::env::args().skip(1), std::env::var_os("STAVE_STAGE1").as_deref())
}

fn main() -> ExitCode {
    let a = match parse_args() {
        Ok(a) => a,
        Err(e) => {
            if !e.is_empty() {
                eprintln!("fuzz-classes: {e}");
            }
            eprintln!("{USAGE}");
            return ExitCode::from(2);
        }
    };
    if let Some(file) = &a.exec {
        return exec_one(file, &a.repo, a.release, a.stage1.as_deref(), a.strict_refusals, a.timeout);
    }
    if a.print {
        for &c in &a.classes {
            print!("{}", classes::generate(c, a.seed).text);
        }
        return ExitCode::SUCCESS;
    }
    run(&a)
}

// ---- child: one program ----

/// The checking mode of `--exec` and of the children when `STAVE_INTERP_CHECK` is unset.
const DEFAULT_CHECK: &str = "borrow";

/// The checking mode of the interpreter leg, `STAVE_INTERP_CHECK` or [`DEFAULT_CHECK`]: (memory
/// checks, borrow tracking).
fn check_mode() -> (bool, bool) {
    let v = std::env::var_os("STAVE_INTERP_CHECK");
    let v = v.as_deref().unwrap_or(OsStr::new(DEFAULT_CHECK));
    (v == "1" || v == "borrow", v == "borrow")
}

/// What the interpreter leg gave.
enum Leg {
    Ran(Ran),
    /// A report of the checking mode: a memory error, a borrow violation, or a `from` clause a
    /// call did not keep.
    Report(String),
    /// Any other interpreter error.
    Error(String),
}

/// The dynamic oracle: the interpreter leg of an accepted program, in the checking mode of
/// [`check_mode`] (the build lowered the borrow side table when it is `borrow`,
/// [`Output::for_interp`]). A program the borrow checker accepted has no report by the
/// language's rules unless its unsafe code breaks them.
fn dynamic_oracle(out: &Output, main: &str, target: Triple) -> Leg {
    let Some(m) = out.for_interp() else { return Leg::Error("no module".to_string()) };
    let (check, borrow) = check_mode();
    let limits = Limits { max_steps: 200_000_000, check, borrow, ..Limits::default() };
    match interp::run(m, main, target, &[], &[], limits) {
        Ok(r) => Leg::Ran(r.ran),
        Err(e) if e.starts_with("interp: memory error") || e.starts_with("interp: borrow ") => Leg::Report(e),
        Err(e) => Leg::Error(e),
    }
}

fn host_target() -> Triple {
    Triple::parse(if cfg!(target_arch = "aarch64") { "aarch64-linux" } else { "x86_64-linux" })
        .expect("stage0 target")
}

fn show(r: &Ran) -> String {
    format!(
        "exit {} stdout {:?} stderr {:?}",
        r.exit,
        String::from_utf8_lossy(&r.stdout),
        String::from_utf8_lossy(&r.stderr)
    )
}

fn to_outcome(r: Ran) -> RunOutcome {
    RunOutcome { exit: r.exit, stdout: r.stdout, stderr: r.stderr }
}

struct Stage0Result {
    verdict: Stage0Verdict,
    debug_ran: Option<Result<RunOutcome, String>>,
    release_built: bool,
    release_ran: Option<Result<RunOutcome, String>>,
}

struct RemoveOnDrop(PathBuf);

impl Drop for RemoveOnDrop {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// Runs stage0 on `file` and prints `rejected CODES`, `unsupported MSG`, `failure MSG`, or
/// `accepted` followed by `interp-error`, `oracle`, `trap`, `mismatch` lines.
fn run_stage0_one(file: &Path, repo: &Path, target: Triple, release: bool) -> Stage0Result {
    let lib = Library::in_dir(repo);
    let build = |release: bool| {
        let mut o = Options::new(Goal::Build).threads(Some(1));
        o.target = Some(target);
        o.release = release;
        o.tracked = check_mode().1;
        pipeline::run(file, &lib, &o)
    };
    let out = match build(false) {
        Ok(o) => o,
        Err(e) => {
            let msg = format!("pipeline: {e:?}");
            println!("failure {msg}");
            return Stage0Result {
                verdict: Stage0Verdict::Failed,
                debug_ran: None,
                release_built: false,
                release_ran: None,
            };
        }
    };
    let mut codes: Vec<&str> =
        out.diagnostics.iter().filter(|d| d.severity() == Severity::Error).map(|d| d.code()).collect();
    codes.dedup();
    if !codes.is_empty() {
        println!("rejected {}", codes.join(" "));
        return Stage0Result {
            verdict: Stage0Verdict::Rejected { codes: normalize_codes(codes) },
            debug_ran: None,
            release_built: false,
            release_ran: None,
        };
    }
    // A failure after the borrow checker comes after its verdict: the program was accepted.
    let checked = out.failure.as_ref().is_none_or(|f| f.stage() > Stage::Borrowck);
    if checked {
        println!("accepted");
    }
    match &out.failure {
        None => {}
        Some(Failure::Unsupported { message, .. }) => {
            println!("unsupported {message:?}");
            return Stage0Result {
                verdict: Stage0Verdict::Unsupported,
                debug_ran: None,
                release_built: false,
                release_ran: None,
            };
        }
        Some(f) => {
            let msg = f.to_string();
            println!("failure {msg:?}");
            return Stage0Result {
                verdict: Stage0Verdict::Failed,
                debug_ran: None,
                release_built: false,
                release_ran: None,
            };
        }
    }
    let (Some(m), Some(main), Some(img)) =
        (&out.module, out.module.as_ref().and_then(|m| m.main), &out.image)
    else {
        let msg = "no module, main, or image without diagnostics".to_string();
        println!("failure {msg:?}");
        return Stage0Result {
            verdict: Stage0Verdict::Failed,
            debug_ran: None,
            release_built: false,
            release_ran: None,
        };
    };
    let main_path = m.func(main).map(|f| f.path.clone()).unwrap_or_default();
    let want = match dynamic_oracle(&out, &main_path, target) {
        Leg::Ran(r) => r,
        // Checking mode ends the run at the first report: a violation, not a crash.
        Leg::Report(e) => {
            println!("oracle {e:?}");
            return Stage0Result {
                verdict: Stage0Verdict::Accepted,
                debug_ran: None,
                release_built: false,
                release_ran: None,
            };
        }
        Leg::Error(e) => {
            println!("interp-error {e:?}");
            return Stage0Result {
                verdict: Stage0Verdict::Accepted,
                debug_ran: None,
                release_built: false,
                release_ran: None,
            };
        }
    };
    if want.exit != 0 {
        println!("trap {:?}", show(&want));
    }
    // The interpreter's status is the full `exit_group` argument; the kernel keeps 8 bits.
    let want = Ran { exit: want.exit & 0xff, ..want };
    let mut debug_ran = None;
    let mut release_built = false;
    let mut release_ran = None;
    if exec::can_run(target) {
        let mut legs = vec![("debug", img.clone())];
        if release {
            match build(true) {
                Ok(o) => match (o.image, o.failure) {
                    (Some(i), None) => {
                        release_built = true;
                        legs.push(("release", i));
                    }
                    (_, f) => println!("failure {:?}", format!("release: {f:?}")),
                },
                Err(e) => println!("failure {:?}", format!("release: {e:?}")),
            }
        }
        for (leg, img) in legs {
            let bin = file.with_extension(format!("{leg}.bin"));
            if let Err(e) = img.write_file(&bin) {
                println!("failure {:?}", format!("{}: {e}", bin.display()));
                continue;
            }
            let spec = RunSpec { args: &[], runner: None, cwd: file.parent(), inherit: false };
            let got = exec::run(&bin, &spec);
            let _ = std::fs::remove_file(&bin);
            let outcome = match got {
                Ok(got) => {
                    if got != want {
                        println!(
                            "mismatch {:?}",
                            format!("{leg}: native {} / interpreter {}", show(&got), show(&want))
                        );
                    }
                    Ok(to_outcome(got))
                }
                Err(e) => {
                    println!("mismatch {:?}", format!("{leg}: native did not run: {e}"));
                    Err(e.to_string())
                }
            };
            if leg == "debug" {
                debug_ran = Some(outcome);
            } else {
                release_ran = Some(outcome);
            }
        }
    } else {
        println!("note {:?}", format!("{target} binaries cannot run here: interpreter only"));
    }
    Stage0Result { verdict: Stage0Verdict::Accepted, debug_ran, release_built, release_ran }
}

fn run_stage1_bin(bin: &Path, cwd: Option<&Path>, timeout: Duration) -> Result<RunOutcome, String> {
    if timeout.is_zero() {
        return Err("timed out after 0 s".to_string());
    }
    let mut cmd = Command::new(bin);
    if let Some(dir) = cwd {
        cmd.current_dir(dir);
    }
    let out = run_cmd_with_timeout(&mut cmd, timeout).map_err(|e| format!("did not run: {e}"))?;
    if out.timed_out {
        return Err(format!("timed out after {} s", timeout.as_secs()));
    }
    Ok(RunOutcome { exit: out.exit, stdout: out.stdout, stderr: out.stderr })
}

fn emit_diff_verdict(prefix: &str, diff: &VerdictDiff) {
    match diff {
        VerdictDiff::AgreedAccepted => {}
        VerdictDiff::AgreedRejected { codes } => println!("s1-agreed-rejected {}", codes.join(" ")),
        VerdictDiff::Refused { stage, reason } => {
            println!("s1-refused {stage} {}", encode_oneline(&format!("{prefix}{reason}")));
        }
        VerdictDiff::StrictRefusal { stage, reason } => {
            println!(
                "s1-strict-refusal {stage} {}",
                encode_oneline(&format!("{prefix}stage1 refused at `{stage}`: {reason}"))
            );
        }
        VerdictDiff::Mismatch { detail } => {
            println!("s1-verdict {}", encode_oneline(&format!("{prefix}{detail}")));
        }
        VerdictDiff::Ice { detail } => println!("s1-ice {}", encode_oneline(&format!("{prefix}{detail}"))),
        VerdictDiff::Stage0Skipped => println!("s1-skipped"),
    }
}

fn step_or_timeout(budget: &StepBudget, kind: &str, label: &str) -> Option<Duration> {
    if let Some(t) = budget.next_step() {
        return Some(t);
    }
    let msg = format!("{label} timed out (budget {} s exhausted)", budget.total().as_secs());
    println!("{kind} {}", encode_oneline(&msg));
    None
}

fn run_stage1_diff(
    file: &Path,
    repo: &Path,
    target: Triple,
    release: bool,
    timeout: Duration,
    stage1: &Path,
    strict_refusals: bool,
    s0: &Stage0Result,
) {
    let budget = StepBudget::new(timeout, if release { 4 } else { 2 });
    let target_str = target.to_string();
    let dbg_bin = file.with_extension("s1.debug.bin");
    let _dbg_guard = RemoveOnDrop(dbg_bin.clone());
    let Some(step_t) = step_or_timeout(&budget, "s1-ice", "stage1") else { return };
    let dbg_build = match run_stage1_build(stage1, repo, file, &dbg_bin, &target_str, false, step_t) {
        Ok(b) => b,
        Err(e) => {
            println!("s1-ice {}", encode_oneline(&e));
            return;
        }
    };
    let dbg_diff = compare_verdicts(&s0.verdict, &dbg_build, strict_refusals);
    match &dbg_diff {
        VerdictDiff::AgreedAccepted => {}
        _ => {
            emit_diff_verdict("", &dbg_diff);
            return;
        }
    }
    if exec::can_run(target) {
        if let Some(Ok(s0_dbg)) = &s0.debug_ran {
            let Some(step_t) = step_or_timeout(&budget, "s1-output", "debug: stage1 binary") else {
                return;
            };
            match run_stage1_bin(&dbg_bin, file.parent(), step_t) {
                Ok(s1_dbg) => {
                    if let Err(detail) = compare_run_outputs("debug", s0_dbg, &s1_dbg) {
                        println!("s1-output {}", encode_oneline(&detail));
                        return;
                    }
                }
                Err(e) => {
                    println!("s1-output {}", encode_oneline(&format!("debug: stage1 binary {e}")));
                    return;
                }
            }
        }
        if release && s0.release_built {
            let rel_bin = file.with_extension("s1.release.bin");
            let _rel_guard = RemoveOnDrop(rel_bin.clone());
            let Some(step_t) = step_or_timeout(&budget, "s1-ice", "release: stage1") else { return };
            let rel_build = match run_stage1_build(stage1, repo, file, &rel_bin, &target_str, true, step_t) {
                Ok(b) => b,
                Err(e) => {
                    println!("s1-ice {}", encode_oneline(&format!("release: {e}")));
                    return;
                }
            };
            let rel_diff = compare_verdicts(&Stage0Verdict::Accepted, &rel_build, strict_refusals);
            match &rel_diff {
                VerdictDiff::AgreedAccepted => {}
                _ => {
                    emit_diff_verdict("release: ", &rel_diff);
                    return;
                }
            }
            if let Some(Ok(s0_rel)) = &s0.release_ran {
                let Some(step_t) = step_or_timeout(&budget, "s1-output", "release: stage1 binary") else {
                    return;
                };
                match run_stage1_bin(&rel_bin, file.parent(), step_t) {
                    Ok(s1_rel) => {
                        if let Err(detail) = compare_run_outputs("release", s0_rel, &s1_rel) {
                            println!("s1-output {}", encode_oneline(&detail));
                            return;
                        }
                    }
                    Err(e) => {
                        println!("s1-output {}", encode_oneline(&format!("release: stage1 binary {e}")));
                        return;
                    }
                }
            }
        }
    }
    println!("s1-agreed-accepted");
}

/// Prints stage0 lines, optional `s1-*` differential lines, then `done`.
fn exec_one(
    file: &Path,
    repo: &Path,
    release: bool,
    stage1: Option<&Path>,
    strict_refusals: bool,
    timeout: Duration,
) -> ExitCode {
    let target = host_target();
    let s0 = run_stage0_one(file, repo, target, release);
    if let Some(s1_bin) = stage1 {
        run_stage1_diff(file, repo, target, release, timeout, s1_bin, strict_refusals, &s0);
    }
    println!("done");
    ExitCode::SUCCESS
}

// ---- parent: the loop ----

struct Judged {
    accepted: Option<bool>,
    /// The error codes of a rejection.
    codes: String,
    unsupported: bool,
    kind: Option<&'static str>,
    detail: String,
    diff_kind: Option<&'static str>,
    diff_detail: String,
    s1_verdict: String,
    s1_refused_stage: Option<String>,
}

/// Runs the child on `file` and judges its answer against the expected verdict.
fn judge(a: &Args, p: &classes::Program, file: &Path) -> Judged {
    let exe = std::env::current_exe().expect("own path");
    let (so, se) = (file.with_extension("out"), file.with_extension("err"));
    let step_timeout = a.timeout.max(Duration::from_secs(1));
    let child_timeout =
        if a.stage1.is_some() { parent_exec_timeout(step_timeout, true, a.release) } else { a.timeout };
    let mut cmd = Command::new(exe);
    cmd.arg("--exec")
        .arg(file)
        .arg("--repo")
        .arg(&a.repo)
        .arg("--timeout")
        .arg(step_timeout.as_secs().to_string());
    if std::env::var_os("STAVE_INTERP_CHECK").is_none() {
        cmd.env("STAVE_INTERP_CHECK", DEFAULT_CHECK);
    }
    if a.release {
        cmd.arg("--release");
    }
    if let Some(s1) = &a.stage1 {
        cmd.arg("--stage1").arg(s1);
    }
    if a.strict_refusals {
        cmd.arg("--strict-refusals");
    }
    let spawn = (|| {
        cmd.stdin(Stdio::null())
            .stdout(std::fs::File::create(&so)?)
            .stderr(std::fs::File::create(&se)?)
            .spawn()
    })();
    let mut child = match spawn {
        Ok(c) => c,
        Err(e) => {
            return Judged {
                accepted: None,
                codes: String::new(),
                unsupported: false,
                kind: Some("ice"),
                detail: format!("spawn: {e}"),
                diff_kind: None,
                diff_detail: String::new(),
                s1_verdict: "-".to_string(),
                s1_refused_stage: None,
            };
        }
    };
    let t0 = Instant::now();
    let status = loop {
        match child.try_wait() {
            Ok(Some(s)) => break Some(s),
            Ok(None) if t0.elapsed() > child_timeout => {
                let _ = child.kill();
                let _ = child.wait();
                break None;
            }
            Ok(None) => std::thread::sleep(Duration::from_millis(5)),
            Err(_) => break None,
        }
    };
    let stdout = std::fs::read_to_string(&so).unwrap_or_default();
    let stderr = std::fs::read_to_string(&se).unwrap_or_default();
    let _ = std::fs::remove_file(&so);
    let _ = std::fs::remove_file(&se);
    let mut j = Judged {
        accepted: None,
        codes: String::new(),
        unsupported: false,
        kind: None,
        detail: String::new(),
        diff_kind: None,
        diff_detail: String::new(),
        s1_verdict: "-".to_string(),
        s1_refused_stage: None,
    };
    let Some(status) = status else {
        j.kind = Some("hang");
        j.detail = format!("no answer within {} s", child_timeout.as_secs());
        return j;
    };
    if !stdout.lines().any(|l| l == "done") {
        let tail: Vec<&str> = stderr.lines().rev().take(12).collect();
        j.kind = Some("ice");
        j.detail =
            format!("compiler child {status}\n{}", tail.into_iter().rev().collect::<Vec<_>>().join("\n"));
        return j;
    }
    fn set(j: &mut Judged, k: &'static str, d: String) {
        if j.kind.is_none() {
            j.kind = Some(k);
            j.detail = d;
        }
    }
    for line in stdout.lines() {
        let (head, rest) = line.split_once(' ').unwrap_or((line, ""));
        match head {
            "rejected" => {
                j.accepted = Some(false);
                j.codes = rest.to_string();
                let codes: Vec<&str> = rest.split_whitespace().collect();
                // The rule codes of the class: a valid program rejected with them is a
                // precision note, with others the generator wrote invalid Stave.
                let borrow_only = codes.iter().all(|c| {
                    c.starts_with("E05")
                        || c.starts_with("E04")
                        || (p.class == Class::GenericSites && classes::RULE_CODES.contains(c))
                });
                match p.expect {
                    Verdict::Accept if borrow_only => {
                        set(&mut j, "precision", format!("valid program rejected: {rest}"))
                    }
                    Verdict::Accept => set(&mut j, "generator", format!("valid program rejected: {rest}")),
                    Verdict::Reject if !codes.iter().any(|c| p.codes.contains(c)) && !borrow_only => set(
                        &mut j,
                        "generator",
                        format!("rejected with {rest}, expected one of {:?}", p.codes),
                    ),
                    Verdict::Reject => {}
                }
            }
            "accepted" => {
                j.accepted = Some(true);
                if p.expect == Verdict::Reject {
                    set(&mut j, "hole", format!("accepted; expected a rejection with one of {:?}", p.codes));
                }
            }
            "unsupported" => j.unsupported = true,
            "failure" | "interp-error" => set(&mut j, "ice", format!("{head} {rest}")),
            "mismatch" => set(&mut j, "mismatch", rest.to_string()),
            "trap" => set(&mut j, "trap", rest.to_string()),
            "oracle" => set(&mut j, "oracle", rest.to_string()),
            "s1-agreed-accepted" => j.s1_verdict = "accepted".to_string(),
            "s1-agreed-rejected" => {
                j.s1_verdict =
                    if rest.is_empty() { "rejected".to_string() } else { format!("rejected {rest}") };
            }
            "s1-refused" => {
                let (stage, _) = rest.split_once(' ').unwrap_or((rest, ""));
                j.s1_verdict = format!("refused {stage}");
                j.s1_refused_stage = Some(stage.to_string());
            }
            "s1-strict-refusal" => {
                let (stage, detail) = rest.split_once(' ').unwrap_or((rest, ""));
                j.s1_verdict = format!("refused {stage}");
                j.s1_refused_stage = Some(stage.to_string());
                j.diff_kind = Some("s1-refusal");
                j.diff_detail = decode_oneline(detail);
            }
            "s1-verdict" => {
                j.s1_verdict = "mismatch".to_string();
                j.diff_kind = Some("s1-verdict");
                j.diff_detail = decode_oneline(rest);
            }
            "s1-output" => {
                j.s1_verdict = "output-mismatch".to_string();
                j.diff_kind = Some("s1-output");
                j.diff_detail = decode_oneline(rest);
            }
            "s1-ice" => {
                j.s1_verdict = "ice".to_string();
                j.diff_kind = Some("s1-ice");
                j.diff_detail = decode_oneline(rest);
            }
            "s1-skipped" => j.s1_verdict = "skipped".to_string(),
            _ => {}
        }
    }
    j
}

#[derive(Default)]
struct Tally {
    programs: u64,
    accepted: u64,
    rejected: u64,
    unsupported: u64,
    expect_accept: u64,
    expect_reject: u64,
    s1_refused: u64,
    diff_mismatches: u64,
    findings: BTreeMap<&'static str, u64>,
}

fn save(out: &Path, p: &classes::Program, kind: &str, detail: &str) -> PathBuf {
    let dir = out.join("findings").join(kind);
    let _ = std::fs::create_dir_all(&dir);
    let path = dir.join(format!("{}-{}.stv", p.class.name(), p.seed));
    let mut head = format!("// {kind}: class {} seed {} expect {:?}\n", p.class.name(), p.seed, p.expect);
    for c in &p.cases {
        let _ = writeln!(head, "// case {c}");
    }
    for l in detail.lines() {
        let _ = writeln!(head, "// {l}");
    }
    let _ = std::fs::write(&path, head + &p.text);
    path
}

fn run(a: &Args) -> ExitCode {
    if let Some(s1) = &a.stage1
        && s1.components().count() > 1
        && !s1.exists()
    {
        eprintln!("fuzz-classes: stage1 binary not found: {}", s1.display());
        return ExitCode::from(2);
    }
    let work = a.out.join("work");
    if let Err(e) = std::fs::create_dir_all(&work) {
        eprintln!("fuzz-classes: {}: {e}", work.display());
        return ExitCode::from(2);
    }
    let nc = a.classes.len() as u64;
    let total = a.count.map(|c| c * nc);
    let next = AtomicU64::new(0);
    let tallies: Mutex<BTreeMap<Class, Tally>> =
        Mutex::new(a.classes.iter().map(|&c| (c, Tally::default())).collect());
    let refusal_stages: Mutex<BTreeMap<String, u64>> = Mutex::new(BTreeMap::new());
    let log = Mutex::new(String::new());
    let t0 = Instant::now();
    std::thread::scope(|s| {
        for _ in 0..a.jobs {
            s.spawn(|| {
                loop {
                    if a.budget.is_some_and(|b| t0.elapsed() >= b) {
                        break;
                    }
                    let k = next.fetch_add(1, Ordering::Relaxed);
                    if total.is_some_and(|t| k >= t) {
                        break;
                    }
                    let class = a.classes[(k % nc) as usize];
                    let p = classes::generate(class, a.seed + k / nc);
                    let file = work.join(format!("{}-{}.stv", class.name(), p.seed));
                    if std::fs::write(&file, &p.text).is_err() {
                        break;
                    }
                    let j = judge(a, &p, &file);
                    let _ = std::fs::remove_file(&file);
                    let got = match j.accepted {
                        Some(true) => "accepted".to_string(),
                        Some(false) => format!("rejected {}", j.codes),
                        None => "-".to_string(),
                    };
                    if a.stage1.is_some() {
                        let _ = writeln!(
                            log.lock().unwrap_or_else(|e| e.into_inner()),
                            "{}\t{}\t{:?}\t{got}\t{}\t{}\t{}\t{}",
                            class.name(),
                            p.seed,
                            p.expect,
                            j.kind.unwrap_or("-"),
                            j.s1_verdict,
                            j.diff_kind.unwrap_or("-"),
                            p.cases.join(" | ")
                        );
                    } else {
                        let _ = writeln!(
                            log.lock().unwrap_or_else(|e| e.into_inner()),
                            "{}\t{}\t{:?}\t{got}\t{}\t{}",
                            class.name(),
                            p.seed,
                            p.expect,
                            j.kind.unwrap_or("-"),
                            p.cases.join(" | ")
                        );
                    }
                    if let Some(stage) = &j.s1_refused_stage {
                        let mut rs = refusal_stages.lock().unwrap_or_else(|e| e.into_inner());
                        *rs.entry(stage.clone()).or_default() += 1;
                    }
                    let mut ts = tallies.lock().unwrap_or_else(|e| e.into_inner());
                    let t = ts.get_mut(&class).expect("class tally");
                    t.programs += 1;
                    match p.expect {
                        Verdict::Accept => t.expect_accept += 1,
                        Verdict::Reject => t.expect_reject += 1,
                    }
                    match j.accepted {
                        Some(true) => t.accepted += 1,
                        Some(false) => t.rejected += 1,
                        None => {}
                    }
                    t.unsupported += u64::from(j.unsupported);
                    if j.s1_refused_stage.is_some() {
                        t.s1_refused += 1;
                    }
                    if let Some(kind) = j.kind {
                        *t.findings.entry(kind).or_default() += 1;
                        let path = save(&a.out, &p, kind, &j.detail);
                        let first = j.detail.lines().next().unwrap_or("");
                        eprintln!("{kind}: {} seed {}: {first} ({})", class.name(), p.seed, path.display());
                    }
                    if let Some(dk) = j.diff_kind {
                        *t.findings.entry(dk).or_default() += 1;
                        t.diff_mismatches += 1;
                        let mut full = j.diff_detail.clone();
                        let _ = write!(
                            full,
                            "\nrepro: fuzz-classes --print --class {} --seed {}",
                            class.name(),
                            p.seed
                        );
                        let path = save(&a.out, &p, dk, &full);
                        let first = j.diff_detail.lines().next().unwrap_or("");
                        eprintln!(
                            "{dk}: {} seed {}: {first} ({}) [repro: fuzz-classes --print --class {} --seed {}]",
                            class.name(),
                            p.seed,
                            path.display(),
                            class.name(),
                            p.seed
                        );
                    }
                }
            });
        }
    });
    let secs = t0.elapsed().as_secs_f64();
    let ts = tallies.into_inner().unwrap_or_else(|e| e.into_inner());
    let rs = refusal_stages.into_inner().unwrap_or_else(|e| e.into_inner());
    let mut rep = String::new();
    if a.stage1.is_some() {
        let _ = writeln!(
            rep,
            "{:<15} {:>8} {:>8} {:>8} {:>6} {:>8} {:>8} {:>8}  findings",
            "class", "programs", "accepted", "rate", "unsup", "exp-acc", "exp-rej", "s1-ref"
        );
    } else {
        let _ = writeln!(
            rep,
            "{:<15} {:>8} {:>8} {:>8} {:>6} {:>8} {:>8}  findings",
            "class", "programs", "accepted", "rate", "unsup", "exp-acc", "exp-rej"
        );
    }
    let mut all = Tally::default();
    for (c, t) in &ts {
        let rate = if t.programs == 0 { 0.0 } else { 100.0 * t.accepted as f64 / t.programs as f64 };
        let f: Vec<String> = t.findings.iter().map(|(k, n)| format!("{k} {n}")).collect();
        if a.stage1.is_some() {
            let _ = writeln!(
                rep,
                "{:<15} {:>8} {:>8} {:>7.1}% {:>6} {:>8} {:>8} {:>8}  {}",
                c.name(),
                t.programs,
                t.accepted,
                rate,
                t.unsupported,
                t.expect_accept,
                t.expect_reject,
                t.s1_refused,
                f.join(", ")
            );
        } else {
            let _ = writeln!(
                rep,
                "{:<15} {:>8} {:>8} {:>7.1}% {:>6} {:>8} {:>8}  {}",
                c.name(),
                t.programs,
                t.accepted,
                rate,
                t.unsupported,
                t.expect_accept,
                t.expect_reject,
                f.join(", ")
            );
        }
        all.programs += t.programs;
        all.accepted += t.accepted;
        all.s1_refused += t.s1_refused;
        all.diff_mismatches += t.diff_mismatches;
        for (k, n) in &t.findings {
            *all.findings.entry(k).or_default() += n;
        }
    }
    let interp_check = std::env::var("STAVE_INTERP_CHECK").unwrap_or_else(|_| DEFAULT_CHECK.to_string());
    if let Some(s1) = &a.stage1 {
        let _ = writeln!(
            rep,
            "{} programs in {secs:.1} s ({:.2}/s, {} jobs, STAVE_INTERP_CHECK={interp_check}, stage1={}), {} accepted, {} precision notes, {} stage1 refused, {} diff mismatches",
            all.programs,
            all.programs as f64 / secs.max(1e-9),
            a.jobs,
            s1.display(),
            all.accepted,
            all.findings.get("precision").copied().unwrap_or(0),
            all.s1_refused,
            all.diff_mismatches
        );
        if !rs.is_empty() {
            let by_stage: Vec<String> = rs.iter().map(|(k, n)| format!("{k} {n}")).collect();
            let _ = writeln!(rep, "stage1 refusals by stage: {}", by_stage.join(", "));
        }
    } else {
        let _ = writeln!(
            rep,
            "{} programs in {secs:.1} s ({:.2}/s, {} jobs, STAVE_INTERP_CHECK={interp_check}), {} accepted, {} precision notes",
            all.programs,
            all.programs as f64 / secs.max(1e-9),
            a.jobs,
            all.accepted,
            all.findings.get("precision").copied().unwrap_or(0)
        );
    }
    print!("{rep}");
    let _ = std::fs::write(a.out.join("summary.txt"), &rep);
    let _ = std::fs::write(a.out.join("programs.tsv"), log.into_inner().unwrap_or_else(|e| e.into_inner()));
    let failing = all.findings.iter().any(|(k, &n)| n > 0 && FAILING.contains(k));
    if failing { ExitCode::from(1) } else { ExitCode::SUCCESS }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_stage1_flag_and_env_precedence() {
        let bare = parse_args_from(["--count", "2"].into_iter().map(String::from), None).unwrap();
        assert!(bare.stage1.is_none());
        assert!(!bare.strict_refusals);

        let empty_env =
            parse_args_from(["--count", "2"].into_iter().map(String::from), Some(OsStr::new(""))).unwrap();
        assert!(empty_env.stage1.is_none());

        let from_env =
            parse_args_from(["--count", "2"].into_iter().map(String::from), Some(OsStr::new("stage1")))
                .unwrap();
        assert_eq!(from_env.stage1, Some(PathBuf::from("stage1")));

        let cli_wins = parse_args_from(
            ["--stage1", "other/stage1", "--strict-refusals"].into_iter().map(String::from),
            Some(OsStr::new("env-stage1")),
        )
        .unwrap();
        assert!(cli_wins.stage1.as_ref().is_some_and(|p| p.ends_with("other/stage1")));
        assert!(cli_wins.strict_refusals);
    }
}

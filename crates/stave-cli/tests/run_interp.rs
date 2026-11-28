//! `stave run --interp` (contracts/cli.md): the program runs in the reference interpreter with the
//! memory checking mode and borrow tracking, so it needs no host for its target and writes no
//! file. A report of either mode ends the run with exit 1, after what the program wrote.

use std::path::{Path, PathBuf};
use std::process::Command;

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn in_repo(path: &str) -> String {
    repo().join(path).display().to_string()
}

fn tmp(name: &str) -> PathBuf {
    let d = Path::new(env!("CARGO_TARGET_TMPDIR")).join("run_interp").join(name);
    let _ = std::fs::remove_dir_all(&d);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// `stave run --interp ARGS` in `dir`, with `STAVE_INTERP_CHECK` as `check` (`None`: unset).
fn interp_in(dir: &Path, check: Option<&str>, args: &[&str]) -> (i32, String, String) {
    let mut c = Command::new(env!("CARGO_BIN_EXE_stave"));
    c.args(["run", "--interp"])
        .args(args)
        .current_dir(dir)
        .env_remove("STAVE_THREADS")
        .env_remove("STAVE_STD_DIR")
        .env_remove("STAVE_SEMA_SHUFFLE")
        .env_remove("STAVE_PROFILE")
        .env_remove("STAVE_INTERP_CHECK");
    if let Some(v) = check {
        c.env("STAVE_INTERP_CHECK", v);
    }
    let o = c.output().unwrap();
    (
        o.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&o.stdout).into(),
        String::from_utf8_lossy(&o.stderr).into(),
    )
}

/// A clean program runs as the built one does, for any CPU target, and stderr holds only what it
/// writes: no summary and no stack line.
#[test]
fn runs_a_program_for_any_cpu_target() {
    let d = tmp("clean");
    let hello = in_repo("tests/conformance/run/hello");
    let cases: [&[&str]; 3] =
        [&[], &["--target", "x86_64-linux-v3"], &["--target", "aarch64-linux", "--release"]];
    for flags in cases {
        let mut args = vec![hello.as_str()];
        args.extend_from_slice(flags);
        let got = interp_in(&d, None, &args);
        assert_eq!(got, (0, "hello\n".to_string(), String::new()), "{flags:?}");
    }
    assert_eq!(std::fs::read_dir(&d).unwrap().count(), 0, "no file is written");
}

#[test]
fn passes_arguments_and_the_exit_status() {
    let d = tmp("args");
    let src = "import std.env;\nimport std.io;\n\nfn main() -> i32 {\n    let n = env.count();\n    \
               io.print(f\"args {n}\\n\");\n    return 7;\n}\n";
    std::fs::write(d.join("args.stv"), src).unwrap();
    let got = interp_in(&d, None, &["args.stv", "one", "--", "-x"]);
    assert_eq!(got, (7, "args 3\n".to_string(), String::new()));
}

#[test]
fn a_panic_is_the_program_panic() {
    let d = tmp("panic");
    let (c, out, err) = interp_in(&d, None, &[&in_repo("tests/conformance/run/overflow_add.stv")]);
    assert_eq!((c, out.as_str()), (101, ""), "{err}");
    assert!(err.contains("panic: Overflow at overflow_add.stv:5:14 in main.add_one (thread 0)"), "{err}");
}

/// Both checking modes are on whatever `STAVE_INTERP_CHECK` says.
#[test]
fn reports_what_the_checking_modes_find() {
    let d = tmp("reports");
    for (program, report) in [
        ("tests/borrowcheck/write_under_shared.stv", "borrow violation [write-under-shared]"),
        ("tests/borrowcheck/signature_cut_param.stv", "borrow signature [signature]"),
        ("tests/memcheck/uninit_read.stv", "memory error [uninit-read]"),
    ] {
        for check in [None, Some("1")] {
            let (c, out, err) = interp_in(&d, check, &[&in_repo(program)]);
            assert_eq!((c, out.as_str()), (1, ""), "{program} {check:?}: {err}");
            assert!(err.starts_with(&format!("stave: interp: {report}")), "{program} {check:?}: {err}");
        }
    }
}

#[test]
fn output_before_a_report_is_printed() {
    let d = tmp("partial");
    let src = "import std.io;\n\nfn main() -> i32 {\n    io.print(\"before\\n\");\n    \
               io.eprint(\"partial\");\n    let mut x: u32 = 1u32;\n    \
               let p = &mut x as *mut u32;\n    let r: &u32 = &x;\n    \
               unsafe(\"deliberate: p points to x, which r borrows\") { *p = 2u32; }\n    \
               if *r == 2u32 { return 1; }\n    return 0;\n}\n";
    std::fs::write(d.join("late.stv"), src).unwrap();
    let (c, out, err) = interp_in(&d, None, &["late.stv"]);
    assert_eq!((c, out.as_str()), (1, "before\n"), "{err}");
    assert!(err.starts_with("partial\nstave: interp: borrow violation [write-under-shared]"), "{err}");
    assert!(err.contains("late.stv:"), "{err}");
}

#[test]
fn what_cannot_run() {
    let d = tmp("refused");
    let input = in_repo("tests/conformance/dumps/dropped_item/input");
    let (c, out, err) = interp_in(&d, None, &[&input]);
    assert_eq!((c, out.as_str()), (1, ""), "{err}");
    assert!(err.starts_with("src/main.stv:8:9: error[E0004]: "), "{err}");

    std::fs::write(d.join("nomain.stv"), "fn f() -> i32 {\n    return 1;\n}\n").unwrap();
    let (c, _, err) = interp_in(&d, None, &["nomain.stv"]);
    assert!(c == 1 && err.contains("E0108"), "{c} {err}");

    std::fs::create_dir_all(d.join("l/src")).unwrap();
    std::fs::write(d.join("l/stave.toml"), "name = \"l\"\nkind = \"lib\"\nversion = \"0.1.0\"\n").unwrap();
    std::fs::write(d.join("l/src/lib.stv"), "pub fn one() -> i32 {\n    return 1;\n}\n").unwrap();
    let (c, _, err) = interp_in(&d, None, &["l"]);
    assert!(c == 2 && err.contains("has no program to run"), "{c} {err}");

    let hello = in_repo("tests/conformance/run/hello");
    let (c, _, err) = interp_in(&d, None, &[&hello, "--target", "gpu-sm86"]);
    assert!(c == 1 && err.starts_with("error[E1001]: "), "{c} {err}");

    let (c, _, err) = interp_in(&d, None, &["missing.stv"]);
    assert!(c == 2 && err.starts_with("stave: missing.stv: "), "{c} {err}");

    let (c, _, err) = interp_in(&d, None, &[&hello, "--compiler", "cpu"]);
    assert!(c == 2 && err.contains("`stave run --interp` does not take --compiler"), "{c} {err}");
}

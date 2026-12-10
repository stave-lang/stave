//! A short run of every class: the generator is deterministic, and a handful of seeds per class
//! compile and run without a compiler crash, a hang, invalid generated Stave, a trap, or a
//! native run that differs from the interpreter. Verdict findings (`hole`, `precision`) are
//! left to the scheduled run.

use gen_corpus::classes::{Class, generate};
use stave_driver::exec::TempDir;
use std::process::Command;

/// Findings of compiler bugs that are not fixed yet: kind, texts the saved program's head
/// comment holds, the bug. An entry is removed with its fix.
const KNOWN: &[(&str, &[&str], &str)] = &[];

#[test]
fn same_seed_same_text() {
    for c in Class::ALL {
        let texts: Vec<String> = (0..16).map(|s| generate(c, s).text).collect();
        for (s, t) in texts.iter().enumerate() {
            assert_eq!(*t, generate(c, s as u64).text, "{} seed {s}", c.name());
        }
        let mut distinct = texts.clone();
        distinct.sort();
        distinct.dedup();
        assert!(distinct.len() > 8, "{}: {} distinct programs of 16", c.name(), distinct.len());
    }
}

#[test]
fn a_few_seeds_per_class() {
    let tmp = TempDir::new("fuzz-classes-smoke").unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_fuzz-classes"))
        .args(["--seed", "0", "--count", "3", "--jobs", "4", "--timeout", "60", "--out"])
        .arg(tmp.path())
        .output()
        .unwrap();
    let summary = String::from_utf8_lossy(&out.stdout);
    let found = String::from_utf8_lossy(&out.stderr);
    assert!(summary.contains(" programs in "), "no summary:\n{summary}\n{found}");
    for kind in ["ice", "hang", "generator", "mismatch", "trap", "oracle"] {
        let dir = tmp.path().join("findings").join(kind);
        let files: Vec<String> = std::fs::read_dir(&dir)
            .map(|d| d.map(|e| e.unwrap().path().display().to_string()).collect())
            .unwrap_or_default();
        let files: Vec<String> = files
            .into_iter()
            .filter(|f| {
                let text = std::fs::read_to_string(f).unwrap_or_default();
                !KNOWN.iter().any(|(k, marks, _)| *k == kind && marks.iter().all(|m| text.contains(m)))
            })
            .collect();
        assert!(files.is_empty(), "{kind}: {files:?}\n{summary}\n{found}");
    }
}

/// `--exec` runs the interpreter leg with borrow tracking when `STAVE_INTERP_CHECK` is unset,
/// as the batch run does: an accepted program whose unsafe code breaks the model gives its
/// `oracle` line.
#[test]
fn exec_defaults_to_borrow_tracking() {
    let repo = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let out = Command::new(env!("CARGO_BIN_EXE_fuzz-classes"))
        .arg("--exec")
        .arg(repo.join("tests/borrowcheck/two_mut.stv"))
        .arg("--repo")
        .arg(&repo)
        .env_remove("STAVE_INTERP_CHECK")
        .output()
        .unwrap();
    let lines = String::from_utf8_lossy(&out.stdout);
    assert!(lines.lines().any(|l| l == "accepted"), "{lines}");
    assert!(
        lines.lines().any(|l| l.starts_with("oracle \"interp: borrow violation [two-exclusive]")),
        "{lines}\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn missing_stage1_binary_exits_two() {
    let tmp = TempDir::new("fuzz-classes-missing-s1").unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_fuzz-classes"))
        .args([
            "--seed",
            "0",
            "--count",
            "1",
            "--class",
            "closure-coerce",
            "--stage1",
            "/no/such/stage1",
            "--out",
        ])
        .arg(tmp.path())
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(2));
}

#[cfg(unix)]
#[test]
fn stage1_refusal_and_mismatch_modes() {
    use std::os::unix::fs::PermissionsExt;

    let tmp = TempDir::new("fuzz-classes-mock-s1").unwrap();
    let refusal_bin = tmp.path().join("mock-refusal.sh");
    std::fs::write(
        &refusal_bin,
        "#!/bin/sh\necho 'stage1: `typeck` is not implemented yet for this program: mock' >&2\nexit 2\n",
    )
    .unwrap();
    std::fs::set_permissions(&refusal_bin, std::fs::Permissions::from_mode(0o755)).unwrap();

    let out_relaxed = tmp.path().join("out-relaxed");
    let run_relaxed = Command::new(env!("CARGO_BIN_EXE_fuzz-classes"))
        .args(["--seed", "0", "--count", "1", "--class", "closure-coerce", "--stage1"])
        .arg(&refusal_bin)
        .arg("--out")
        .arg(&out_relaxed)
        .output()
        .unwrap();
    let summary_relaxed = String::from_utf8_lossy(&run_relaxed.stdout);
    assert!(
        summary_relaxed.contains("1 stage1 refused, 0 diff mismatches"),
        "{summary_relaxed}\n{}",
        String::from_utf8_lossy(&run_relaxed.stderr)
    );
    assert!(summary_relaxed.contains("stage1 refusals by stage: typeck 1"), "{summary_relaxed}");
    assert!(!out_relaxed.join("findings/s1-refusal").exists());
    assert!(!out_relaxed.join("findings/s1-verdict").exists());
    assert!(!out_relaxed.join("findings/s1-ice").exists());

    let out_strict = tmp.path().join("out-strict");
    let run_strict = Command::new(env!("CARGO_BIN_EXE_fuzz-classes"))
        .args(["--seed", "0", "--count", "1", "--class", "closure-coerce", "--strict-refusals", "--stage1"])
        .arg(&refusal_bin)
        .arg("--out")
        .arg(&out_strict)
        .output()
        .unwrap();
    assert_eq!(run_strict.status.code(), Some(1));
    assert!(out_strict.join("findings/s1-refusal/closure-coerce-0.stv").is_file());

    let mismatch_bin = tmp.path().join("mock-mismatch.sh");
    std::fs::write(
        &mismatch_bin,
        "#!/bin/sh\necho '{\"kind\":\"diagnostic\",\"code\":\"E0999\",\"severity\":\"error\",\"message\":\"mock\",\"case\":\"\"}' >&2\nexit 1\n",
    )
    .unwrap();
    std::fs::set_permissions(&mismatch_bin, std::fs::Permissions::from_mode(0o755)).unwrap();

    let out_mismatch = tmp.path().join("out-mismatch");
    let run_mismatch = Command::new(env!("CARGO_BIN_EXE_fuzz-classes"))
        .args(["--seed", "0", "--count", "1", "--class", "closure-coerce", "--stage1"])
        .arg(&mismatch_bin)
        .arg("--out")
        .arg(&out_mismatch)
        .output()
        .unwrap();
    assert_eq!(run_mismatch.status.code(), Some(1));
    let finding_file = out_mismatch.join("findings/s1-verdict/closure-coerce-0.stv");
    assert!(finding_file.is_file());
    let text = std::fs::read_to_string(&finding_file).unwrap();
    assert!(text.contains("repro: fuzz-classes --print --class closure-coerce --seed 0"), "{text}");

    let hang_bin = tmp.path().join("mock-hang.sh");
    std::fs::write(&hang_bin, "#!/bin/sh\nexec sleep 3\n").unwrap();
    std::fs::set_permissions(&hang_bin, std::fs::Permissions::from_mode(0o755)).unwrap();

    let out_hang = tmp.path().join("out-hang");
    let run_hang = Command::new(env!("CARGO_BIN_EXE_fuzz-classes"))
        .args(["--seed", "0", "--count", "1", "--class", "closure-coerce", "--timeout", "1", "--stage1"])
        .arg(&hang_bin)
        .arg("--out")
        .arg(&out_hang)
        .output()
        .unwrap();
    assert_eq!(run_hang.status.code(), Some(1));
    assert!(out_hang.join("findings/s1-ice/closure-coerce-0.stv").is_file());
    assert!(!out_hang.join("findings/hang").exists());
}

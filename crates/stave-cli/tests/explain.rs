//! `stave explain EXXXX [--json]` (contracts/cli.md): every registry entry prints in both forms;
//! an unregistered code is a usage error.

use std::process::Command;

fn stave(args: &[&str]) -> (i32, String, String) {
    let o = Command::new(env!("CARGO_BIN_EXE_stave")).args(args).output().unwrap();
    (
        o.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&o.stdout).into(),
        String::from_utf8_lossy(&o.stderr).into(),
    )
}

#[test]
fn a_code_with_cases() {
    let (c, out, err) = stave(&["explain", "E0210"]);
    assert_eq!((c, err.as_str()), (0, ""));
    assert!(out.starts_with("E0210: error (types)\nrule: "), "{out}");
    assert!(out.contains("\nhole <type>: type\n"), "{out}");
    assert!(out.contains("\nbase shape\n  message: unused value of type `<type>`\n"), "{out}");
    assert!(out.contains("\n  fix (exact): "), "{out}");
    assert!(out.contains("\n  edit at start: \"let _ = \"\n"), "{out}");
    assert!(out.contains("\ncase result\n"), "{out}");
    assert!(out.contains("\n  fix (maybe): "), "{out}");
}

#[test]
fn literal_braces_and_choices() {
    let (c, out, _) = stave(&["explain", "E0014"]);
    assert_eq!(c, 0);
    assert!(out.contains("needs `.{`"), "{out}");
    let (c, out, _) = stave(&["explain", "E0003"]);
    assert_eq!(c, 0);
    let choices = "\nhole <what>: text-literal, one of \"string\", \"f-string\", \"char\"\n";
    assert!(out.contains(choices), "{out}");
}

#[test]
fn retired_and_unregistered_codes() {
    let (c, out, _) = stave(&["explain", "E0411"]);
    assert_eq!(c, 0);
    assert!(out.starts_with("E0411: retired\nrule: "), "{out}");
    assert_eq!(out.lines().count(), 2, "{out}");
    let (c, out, err) = stave(&["explain", "E9999"]);
    assert_eq!((c, out.as_str()), (2, ""));
    assert_eq!(err, "stave: `E9999` is not a registered diagnostic code\n");
}

#[test]
fn every_entry_in_both_forms() {
    for e in stave_diag::entries() {
        let text = stave_cli::explain::human(e).unwrap_or_else(|x| panic!("{}: {x}", e.code));
        assert!(text.starts_with(&format!("{}: ", e.code)), "{text}");
        let json = stave_cli::explain::json(e);
        assert!(json.ends_with("}\n") && json.lines().count() == 1, "{json}");
        let v: serde_json::Value = serde_json::from_str(&json).unwrap_or_else(|x| panic!("{json}: {x}"));
        assert_eq!(v["code"], e.code);
        assert_eq!(v["retired"], e.retired);
        let cases: Vec<&str> = v["shapes"]
            .as_array()
            .map(|a| a.iter().map(|s| s["case"].as_str().unwrap()).collect())
            .unwrap_or_default();
        assert_eq!(cases, e.shapes.iter().map(|s| s.case).collect::<Vec<_>>(), "{}", e.code);
        for case in cases.iter().filter(|c| !c.is_empty()) {
            assert!(text.contains(&format!("\ncase {case}\n")), "{}: {text}", e.code);
        }
    }
    let (c, out, _) = stave(&["explain", "E0210", "--json"]);
    assert_eq!(c, 0);
    let v: serde_json::Value = serde_json::from_str(&out).unwrap();
    assert_eq!(v["shapes"][1]["fix"]["applicability"], "maybe", "{out}");
}

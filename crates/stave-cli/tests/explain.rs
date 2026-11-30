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

type Shapes = Vec<(String, bool)>;

/// Per shape of `code`, in registry order (the base shape first, then the cases by name): its name
/// and whether `stave explain` prints a help line for it, in the human and in the JSON form.
fn help_by_shape(code: &str) -> (Shapes, Shapes) {
    let (c, out, _) = stave(&["explain", code]);
    assert_eq!(c, 0);
    let human = out
        .split("\n\n")
        .filter(|b| b.starts_with("base shape") || b.starts_with("case "))
        .map(|b| (b.lines().next().unwrap().to_string(), b.contains("\n  help: ")))
        .collect();
    let (c, json, _) = stave(&["explain", code, "--json"]);
    assert_eq!(c, 0);
    let v: serde_json::Value = serde_json::from_str(&json).unwrap();
    let shapes = v["shapes"]
        .as_array()
        .unwrap()
        .iter()
        .map(|s| {
            let case = s["case"].as_str().unwrap();
            let name = if case.is_empty() { "base shape".to_string() } else { format!("case {case}") };
            (name, s.get("help").is_some())
        })
        .collect();
    (human, shapes)
}

fn shapes(want: &[(&str, bool)]) -> Shapes {
    want.iter().map(|(n, h)| (n.to_string(), *h)).collect()
}

/// A case the compiler never gives the entry's `help` holes prints no help; the base shape and the
/// case with its own help keep theirs.
#[test]
fn a_case_without_help_prints_none() {
    let (human, json) = help_by_shape("E0208");
    let want = shapes(&[
        ("base shape", true),
        ("case column", false),
        ("case dependency", false),
        ("case missing-field", false),
        ("case pattern-missing-field", false),
        ("case reserved", false),
        ("case scalar-order", true),
    ]);
    assert_eq!(human, want);
    assert_eq!(json, want);
    let (_, out, _) = stave(&["explain", "E0208"]);
    assert!(out.contains("\n  help: `<callee>` is declared `<signature>`\n"), "{out}");
}

/// Of E0201 only the shapes some site gives `callee` and `signature` (a mismatch, an arity error)
/// keep the inherited help.
#[test]
fn a_case_of_e0201_that_names_no_callee_prints_no_help() {
    let (human, json) = help_by_shape("E0201");
    let want = shapes(&[
        ("base shape", true),
        ("case arity", true),
        ("case borrow", true),
        ("case borrow-mut", true),
        ("case cast-marked", true),
        ("case const-arg", false),
        ("case const-param-type", false),
        ("case deref", true),
        ("case fn-arms", false),
        ("case fn-arms-wanted", false),
        ("case no-cast", true),
        ("case not-callable", false),
        ("case not-in-loop", false),
        ("case not-value", false),
        ("case ok", true),
        ("case some", true),
        ("case type-args", false),
        ("case unwrap-option", true),
        ("case unwrap-result", true),
    ]);
    assert_eq!(human, want);
    assert_eq!(json, want);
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
fn help_lines_in_both_forms() {
    let (c, out, err) = stave(&["explain", "E0201"]);
    assert_eq!((c, err.as_str()), (0, ""));
    let base = out.split("\ncase ").next().unwrap_or_default();
    assert!(base.ends_with("\n  help: `<callee>` is declared `<signature>`\n"), "{out}");
    let (c, out, _) = stave(&["explain", "E0208"]);
    assert_eq!(c, 0);
    let order = "\ncase scalar-order\n  message: no method or field `<name>` on type `<type>`\n";
    let at = out.find(order).unwrap_or_else(|| panic!("{out}"));
    let line = "  help: scalars have no `<name>`: write `if a <cmp> b then a else b`, in parentheses";
    assert!(out[at..].lines().any(|l| l.starts_with(line)), "{out}");
    let (c, out, _) = stave(&["explain", "E0208", "--json"]);
    assert_eq!(c, 0);
    let v: serde_json::Value = serde_json::from_str(&out).unwrap();
    let shapes = v["shapes"].as_array().unwrap();
    assert_eq!(shapes[0]["help"], "`{callee}` is declared `{signature}`", "{out}");
    let order = shapes.iter().find(|s| s["case"] == "scalar-order").unwrap();
    assert!(
        order["help"].as_str().unwrap().starts_with("scalars have no `{name}`: write `if a {cmp} b"),
        "{out}"
    );
    let (c, out, _) = stave(&["explain", "E0210", "--json"]);
    assert_eq!(c, 0);
    let v: serde_json::Value = serde_json::from_str(&out).unwrap();
    assert!(v["shapes"].as_array().unwrap().iter().all(|s| s.get("help").is_none()), "{out}");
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

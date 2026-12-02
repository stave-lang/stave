//! Dump goldens: `tests/conformance/dumps/<case>/input` is a package; the expected `tokens.txt
//! items.txt ast.txt strings.txt names.txt sigs.txt kinds.txt types.txt mir.txt flow.txt
//! borrow.txt diags.txt` sit next to it
//! (formats: contracts/stage-gates.md). `stats.txt` must be written and is never compared. Dumps
//! cover the whole program, so the cases build against the pinned stand-in library
//! `tests/conformance/dumps/_lib` (`std/`, an empty `runtime/`; the CLI test uses it through
//! `STAVE_STD_DIR`), the `kinds_`, `mir_`, and `flow_` cases and `ir_drop_flags` against `_lib_kinds` (`_lib` plus
//! the marker traits, `std.cell`, and `std.sync`): the goldens do not move with the shipped std/.
//!
//! IR text goldens (contracts/checked-ir.md): every `ir_<construct>/` case is a package `input`
//! plus the expected `ir.txt` of a debug lowering (`stave check --dump=ir`), its `lir.txt`
//! (`--dump=lir`: the module before the removal of proven checks) and, when present,
//! `ir.release.txt` of a `--release` lowering (instance root sets; the `ir_bounds_*` cases: the
//! bounds checks left in each mode, which must be the same ones) and `opt.release.txt` (its
//! `--dump=opt`). A case whose input has an error diagnostic has none of them, and none may be
//! written for it. Every `ir_` case also has the `sigs.txt`, `kinds.txt`, `mir.txt`, `flow.txt`,
//! and `borrow.txt` of a check.
//!
//! `STAVE_BLESS=1` rewrites the expected files from the current output (review the diff!). No
//! case has a diagnostic pointing into a library file ([`golden_paths`]).
//!
//! `ir_part_stores` is also checked by op count: an assignment to a part of a local writes it in
//! place (no `set`), and the only whole-aggregate `load` is the copy its source writes.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

#[path = "../../../tests/support/checked_ir.rs"]
mod checked_ir;
#[path = "../../../tests/support/golden_paths.rs"]
mod golden_paths;

use stave_driver::dump::{DumpStage, emit_text, render_to_vec, write_dumps};
use stave_driver::pipeline::{self, Goal, Options, Output};
use stave_driver::shipped::Library;

const CASES: [&str; 11] = [
    "valid_small",
    "dropped_item",
    "unbalanced",
    "multi_file",
    "intern_collision",
    "sigs_decls",
    "sigs_errors",
    "kinds_layout",
    "kinds_errors",
    "mir_forms",
    "flow_forms",
];
/// The `ir_` cases that also have a golden of the release lowering.
const RELEASE_CASES: [&str; 3] = ["ir_bounds_kept", "ir_bounds_removed", "ir_roots"];
/// The `ir_` cases that also have the golden of the release passes' output (`opt.release.txt`).
const OPT_CASES: [&str; 5] =
    ["ir_bounds_kept", "ir_bounds_removed", "ir_roots", "ir_for_range", "ir_for_chunk_scalar"];
const COMPARED: [DumpStage; 12] = [
    DumpStage::Tokens,
    DumpStage::Items,
    DumpStage::Ast,
    DumpStage::Strings,
    DumpStage::Names,
    DumpStage::Sigs,
    DumpStage::Kinds,
    DumpStage::Types,
    DumpStage::Mir,
    DumpStage::Flow,
    DumpStage::Borrow,
    DumpStage::Diags,
];

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn dumps_dir(case: &str) -> PathBuf {
    repo().join("tests/conformance/dumps").join(case)
}

/// The pinned library of `case`: `_lib_kinds` for the `kinds_`, `mir_`, and `flow_` cases and for
/// `ir_drop_flags` (their owners need the `Drop` trait), else `_lib`.
fn golden_std(case: &str) -> Library {
    let kinds = ["kinds_", "mir_", "flow_"].iter().any(|p| case.starts_with(p)) || case == "ir_drop_flags";
    let lib = if kinds { "_lib_kinds" } else { "_lib" };
    Library::in_dir(&repo().join("tests/conformance/dumps").join(lib))
}

fn output(case: &str, threads: usize) -> Output {
    let mut opts = Options::new(Goal::Check).threads(Some(threads));
    opts.mir_dump = true;
    opts.flow_dump = true;
    opts.borrow_dump = true;
    pipeline::run(&dumps_dir(case).join("input"), &golden_std(case), &opts).unwrap()
}

/// Writes every dump of `case` into a directory of its own per (`test`, case, threads): tests
/// run in parallel.
fn run_case(test: &str, case: &str, threads: usize) -> PathBuf {
    let out = output(case, threads);
    let dir =
        Path::new(env!("CARGO_TARGET_TMPDIR")).join("dump_goldens").join(format!("{test}_{case}_{threads}"));
    let _ = std::fs::remove_dir_all(&dir);
    let mut stages = COMPARED.to_vec();
    stages.push(DumpStage::Stats);
    write_dumps(&out, &stages, &dir).unwrap();
    dir
}

fn read(p: &Path) -> String {
    std::fs::read_to_string(p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

/// Line discipline of every dump: `\n`-terminated, no trailing spaces, no empty lines.
fn check_lines(name: &str, text: &str) {
    assert!(text.is_empty() || text.ends_with('\n'), "{name}: not newline-terminated");
    for (i, l) in text.lines().enumerate() {
        assert!(!l.is_empty() && !l.ends_with(' '), "{name}:{}: {l:?}", i + 1);
    }
}

#[test]
fn goldens() {
    let bless = std::env::var_os("STAVE_BLESS").is_some();
    let mut failures = Vec::new();
    for case in CASES {
        let dir = run_case("goldens", case, 2);
        let stats = read(&dir.join("stats.txt"));
        let stages: Vec<&str> = stats.lines().map(|l| l.split(' ').next().unwrap_or("")).collect();
        assert_eq!(
            stages,
            ["read", "lex", "items", "parse", "intern", "resolve", "typeck", "borrowck"],
            "{case}: stats.txt"
        );
        for l in stats.lines() {
            assert_eq!(l.split(' ').count(), 6, "{case}: stats line {l:?}");
            assert!(l.ends_with(" - - -"), "{case}: stage0 has no rounds/fallbacks/peak_bytes: {l:?}");
        }
        for s in COMPARED {
            let got = read(&dir.join(s.file_name()));
            check_lines(&format!("{case}/{}", s.file_name()), &got);
            if let Some(why) = golden_paths::host_path(&got, &repo()) {
                failures.push(format!("{case}/{}: {why}", s.file_name()));
                continue;
            }
            let want_path = dumps_dir(case).join(s.file_name());
            if bless {
                std::fs::write(&want_path, &got).unwrap();
                continue;
            }
            match std::fs::read_to_string(&want_path) {
                Ok(want) if want == got => {}
                Ok(want) => failures.push(format!(
                    "{case}/{}: differs from the golden\n--- want\n{want}--- got\n{got}",
                    s.file_name()
                )),
                Err(e) => failures.push(format!("{}: {e}", want_path.display())),
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// No file below `tests/` (goldens, expected outputs, sources) holds a path of the machine the
/// suite runs on ([`golden_paths`]): every reader of a golden compares the same bytes, wherever
/// the tree is.
#[test]
fn no_golden_holds_a_host_path() {
    let mut stack = vec![repo().join("tests")];
    let mut found = Vec::new();
    let mut files = 0;
    while let Some(d) = stack.pop() {
        for e in std::fs::read_dir(&d).unwrap() {
            let p = e.unwrap().path();
            if p.is_dir() {
                stack.push(p);
            } else if let Ok(text) = std::fs::read_to_string(&p) {
                files += 1;
                if let Some(why) = golden_paths::host_path(&text, &repo()) {
                    found.push(format!("{}: {why}", p.display()));
                }
            }
        }
    }
    assert!(files > 1000, "{files} files read below tests/");
    assert!(found.is_empty(), "{}", found.join("\n"));
}

/// Contract properties the goldens must show, checked independently of the golden text.
#[test]
fn golden_properties() {
    // tokens: never EOF; ordered by (F, O).
    for case in CASES {
        let dir = run_case("properties", case, 1);
        let tokens = read(&dir.join("tokens.txt"));
        let keys: Vec<(u32, u32)> = tokens
            .lines()
            .map(|l| {
                let f: Vec<&str> = l.split(' ').collect();
                assert_eq!(f.len(), 3, "{l:?}");
                assert_ne!(f[2], "EOF");
                (f[0].parse().unwrap(), f[1].parse().unwrap())
            })
            .collect();
        assert!(keys.windows(2).all(|w| w[0] < w[1]), "{case}: tokens not in (F, O) order");
        // diags: schema lines in canonical order.
        for l in read(&dir.join("diags.txt")).lines() {
            let v: serde_json::Value = serde_json::from_str(l).unwrap();
            assert_eq!(v["kind"], "diagnostic");
            assert!(v["fix"]["description"].is_string(), "errors carry a fix: {l}");
        }
        // items: I is 0.. in order; ast lines only for ok items.
        let items = read(&dir.join("items.txt"));
        let mut ok = std::collections::BTreeSet::new();
        for (k, l) in items.lines().enumerate() {
            let f: Vec<&str> = l.split(' ').collect();
            assert_eq!(f.len(), 5, "{l:?}");
            assert_eq!(f[0], k.to_string());
            assert!(f[2].parse::<u32>().unwrap() < f[3].parse::<u32>().unwrap());
            if f[4] == "ok" {
                ok.insert(f[0].to_string());
            } else {
                assert_eq!(f[4], "dropped");
            }
        }
        for l in read(&dir.join("ast.txt")).lines() {
            let f: Vec<&str> = l.split(' ').collect();
            assert_eq!(f.len(), 5, "{l:?}");
            assert!(ok.contains(f[0]), "{case}: ast line for a dropped item: {l}");
        }
        match case {
            "unbalanced" => {
                // F 0..3: the stand-in runtime and std; F 4: the package's src/main.stv.
                assert!(items.lines().all(|l| l.split(' ').nth(1) != Some("4")), "E0016: no items");
                assert!(tokens.lines().any(|l| l.starts_with("4 ")), "tokens before the stop are kept");
                assert!(read(&dir.join("diags.txt")).contains("\"code\":\"E0016\""));
            }
            "dropped_item" => assert_eq!(items.lines().filter(|l| l.ends_with(" dropped")).count(), 1),
            "valid_small" | "intern_collision" | "sigs_decls" | "kinds_layout" => {
                assert!(read(&dir.join("diags.txt")).is_empty())
            }
            "mir_forms" => {
                let d = read(&dir.join("diags.txt"));
                for code in ["E0201", "E0503", "E0504", "E0505"] {
                    assert!(d.contains(&format!("\"code\":\"{code}\"")), "{code}: {d}");
                }
            }
            "flow_forms" => {
                let d = read(&dir.join("diags.txt"));
                for code in ["E0501", "E0502"] {
                    assert!(d.contains(&format!("\"code\":\"{code}\"")), "{code}: {d}");
                }
                let b = read(&dir.join("borrow.txt"));
                assert!(b.contains(" E0501 L") && b.contains(" E0502 -"), "{b}");
            }
            "sigs_errors" => {
                let d = read(&dir.join("diags.txt"));
                assert!(d.contains("\"code\":\"E0101\"") && d.contains("\"code\":\"E0203\""), "{d}");
            }
            "kinds_errors" => {
                let d = read(&dir.join("diags.txt"));
                assert!(d.contains("\"code\":\"E0903\"") && d.contains("\"code\":\"E0421\""), "{d}");
            }
            "multi_file" => {
                // F = rank of (package, path): multi_file's src/main.stv, src/util.stv,
                // src/util/math.stv, then runtime's empty.stv (no tokens), std's core.stv, io.stv,
                // string.stv.
                let files: std::collections::BTreeSet<&str> =
                    tokens.lines().filter_map(|l| l.split(' ').next()).collect();
                assert_eq!(files.into_iter().collect::<Vec<_>>(), ["0", "1", "2", "4", "5", "6"]);
                let d = read(&dir.join("diags.txt"));
                assert!(d.contains("\"file\":\"src/util/math.stv\",\"line\":6"), "{d}");
            }
            _ => unreachable!(),
        }
    }
}

/// `strings`, `names`, `types` field rules, checked independently of the golden text.
#[test]
fn semantic_dump_properties() {
    for case in CASES {
        let dir = run_case("semantic", case, 1);
        // strings: S = 0.. in order, ranked by (hash32, bytes), quoted.
        let mut prev: Option<(u32, String)> = None;
        for (k, l) in read(&dir.join("strings.txt")).lines().enumerate() {
            let (s, rest) = l.split_once(' ').unwrap();
            assert_eq!(s, k.to_string(), "{case}: {l}");
            let (h, q) = rest.split_once(' ').unwrap();
            assert_eq!(h.len(), 8, "{l}");
            assert!(q.starts_with('"') && q.ends_with('"') && q.len() >= 2, "{l}");
            let key = (u32::from_str_radix(h, 16).unwrap(), q.to_string());
            if let Some(p) = &prev {
                assert!(p.0 <= key.0, "{case}: strings not ranked by hash: {l}");
            }
            prev = Some(key);
        }
        // names: (I, N) non-decreasing; two forms.
        let mut last = (0u32, 0u32);
        for l in read(&dir.join("names.txt")).lines() {
            let f: Vec<&str> = l.split(' ').collect();
            let key: (u32, u32) = (f[0].parse().unwrap(), f[1].parse().unwrap());
            assert!(key >= last, "{case}: names out of order: {l}");
            last = key;
            match f[3] {
                "decl" => assert_eq!(f.len(), 5, "{l}"),
                "local" => {
                    assert_eq!(f.len(), 6, "{l}");
                    assert_eq!(f[4], f[0], "a local of the same item: {l}");
                }
                _ => panic!("{case}: bad names line {l}"),
            }
            assert_eq!(f[2], "->");
        }
        // types: the table (`t<T> key`, by T) first, then `I N t<T>|-` by (I, N); every T a
        // line names is in the table.
        let types = read(&dir.join("types.txt"));
        let mut table = std::collections::BTreeSet::new();
        let mut in_table = true;
        let mut last_t: Option<u32> = None;
        let mut last_n: Option<(u32, u32)> = None;
        for l in types.lines() {
            if l.starts_with('t') {
                assert!(in_table, "{case}: table line after node lines: {l}");
                let (t, key) = l.split_once(' ').unwrap();
                let t: u32 = t[1..].parse().unwrap();
                assert!(last_t.is_none_or(|p| p < t), "{case}: table not by T: {l}");
                assert!(!key.is_empty());
                last_t = Some(t);
                table.insert(t);
            } else {
                in_table = false;
                let f: Vec<&str> = l.split(' ').collect();
                assert_eq!(f.len(), 3, "{l}");
                let key: (u32, u32) = (f[0].parse().unwrap(), f[1].parse().unwrap());
                assert!(last_n.is_none_or(|p| p < key), "{case}: type lines out of order: {l}");
                last_n = Some(key);
                if f[2] != "-" {
                    let t: u32 = f[2].strip_prefix('t').unwrap().parse().unwrap();
                    assert!(table.contains(&t), "{case}: t{t} not in the table");
                }
            }
        }
        if case == "valid_small" {
            assert!(types.lines().any(|l| l.ends_with(" int s 32")), "{case}: i32 in the table");
            let names = read(&dir.join("names.txt"));
            assert!(names.contains(" -> local "), "{case}: locals resolve");
            assert!(names.contains(" -> decl "), "{case}: items resolve");
        }
    }
}

/// `mir` field rules, checked independently of the golden text: sections by (D, k), a nested
/// section right after its fn's; only an `ok` section has lines after its header; in one, each
/// of `t<j>`, `l<j>`, `L<j>`, `b<j>` is defined once, dense from 0, in its line kind's order, and
/// every one a line names is defined; the blocks are numbered in the preorder of a depth-first
/// walk from `b0` over the printed successors, then by walks from the least-keyed block left; a local a statement names first after the params
/// and captures has the next number.
#[test]
fn mir_dump_properties() {
    let mut cases: Vec<String> = CASES.iter().map(|c| c.to_string()).collect();
    cases.extend(ir_cases());
    let mut ok = 0;
    for case in &cases {
        let out = output(case, 1);
        let text = String::from_utf8(render_to_vec(DumpStage::Mir, &out).unwrap()).unwrap();
        check_lines(&format!("{case}/mir.txt"), &text);
        let mut sections: Vec<(String, Vec<&str>)> = Vec::new();
        for l in text.lines() {
            match l.strip_prefix("body ") {
                Some(h) => sections.push((h.to_string(), Vec::new())),
                None => {
                    sections.last_mut().unwrap_or_else(|| panic!("{case}: line before a header")).1.push(l)
                }
            }
        }
        let mut last: Option<(u32, Option<u32>)> = None;
        let mut top_ok = false;
        for (h, lines) in &sections {
            let f: Vec<&str> = h.splitn(4, ' ').collect();
            assert_eq!(f.len(), 4, "{case}: header {h}");
            let (d, k) = match f[0].strip_prefix('d').unwrap().split_once('.') {
                Some((d, k)) => (d.parse::<u32>().unwrap(), Some(k.parse::<u32>().unwrap())),
                None => (f[0][1..].parse::<u32>().unwrap(), None),
            };
            f[1].parse::<u32>().unwrap();
            f[2].parse::<u32>().unwrap();
            assert!(last.is_none_or(|p| p < (d, k)), "{case}: sections out of order at {h}");
            if k.is_some() {
                assert!(
                    top_ok && last.is_some_and(|p| p.0 == d),
                    "{case}: nested section without its fn: {h}"
                );
            }
            last = Some((d, k));
            let state_ok = f[3] == "ok";
            if k.is_none() {
                top_ok = state_ok;
            }
            assert!(
                state_ok
                    || f[3] == "error"
                    || f[3].starts_with("unsupported \"")
                    || f[3].starts_with("internal \""),
                "{case}: state {h}"
            );
            if !state_ok {
                assert!(lines.is_empty(), "{case}: lines after {h}");
                continue;
            }
            ok += 1;
            check_section(case, h, lines);
        }
    }
    assert!(ok > 100, "{ok} ok sections");
}

/// The number of word `w` that names `<p><n>`, alone or as the root of a place (`l3.f1.*m:t2`),
/// or, for `t`, as the type of a place.
fn mir_ref(w: &str, p: char) -> Option<u32> {
    let w = match (p, w.rsplit_once(":t")) {
        ('t', Some((place, t))) if place.starts_with('l') => &w[w.len() - t.len() - 1..],
        _ => w,
    };
    let rest = w.strip_prefix(p)?;
    let digits = rest.len() - rest.trim_start_matches(|c: char| c.is_ascii_digit()).len();
    let (n, tail) = rest.split_at(digits);
    let place = p == 'l' && (tail.starts_with('.') || tail.starts_with(':'));
    (!n.is_empty() && (tail.is_empty() || place)).then(|| n.parse().unwrap())
}

/// The `<p><n>` a `mir` line names, in order.
fn mir_refs(line: &str, p: char) -> Vec<u32> {
    line.split([' ', '[', ']', ',']).filter_map(|w| mir_ref(w, p)).collect()
}

/// The numbering rules of one `ok` section of `mir_dump_properties`.
fn check_section(case: &str, h: &str, lines: &[&str]) {
    let kinds = ["t", "local", "loan", "block"];
    let mut seen = [0u32; 4];
    let mut phase = 0;
    let mut succs: Vec<Vec<u32>> = Vec::new();
    let mut fixed = 0;
    // per loan: the local of its place and the loan it reborrows whole
    let mut loans: Vec<(u32, Option<u32>)> = Vec::new();
    let mut stmts: Vec<&str> = Vec::new();
    // per block: its statement nodes (`-` sorts last)
    let mut keys: Vec<Vec<u32>> = Vec::new();
    for l in lines {
        let w: Vec<&str> = l.split(' ').collect();
        let k = if l.starts_with("  ") {
            stmts.push(l);
            keys.last_mut().unwrap().push(w[2].parse().unwrap_or(u32::MAX));
            continue;
        } else if mir_ref(w[0], 't').is_some() {
            0
        } else if let Some(k) = kinds.iter().position(|x| *x == w[0]) {
            k
        } else {
            assert!(["loop", "drop", "find", "deep"].contains(&w[0]), "{case} {h}: line {l}");
            4
        };
        assert!(k >= phase, "{case} {h}: line kinds out of order at {l}");
        phase = k;
        if k == 4 {
            continue;
        }
        let id = if k == 0 { w[0] } else { w[1] };
        let n = mir_ref(id, ['t', 'l', 'L', 'b'][k]).unwrap_or_else(|| panic!("{case} {h}: {l}"));
        assert_eq!(n, seen[k], "{case} {h}: {l}");
        seen[k] += 1;
        match k {
            1 if w[2].starts_with("param") || w[2] == "capture" => {
                assert_eq!(fixed, n, "{case} {h}: params and captures come first: {l}");
                fixed += 1;
            }
            2 => loans.push((mir_ref(w[3], 'l').unwrap(), mir_ref(w[4], 'L'))),
            3 => {
                succs.push(mir_refs(l, 'b').into_iter().skip(1).collect());
                keys.push(Vec::new());
            }
            _ => {}
        }
    }
    for l in lines {
        for (p, k) in [('t', 0), ('l', 1), ('L', 2), ('b', 3)] {
            for n in mir_refs(l, p) {
                assert!(n < seen[k], "{case} {h}: {p}{n} undefined in {l}");
            }
        }
    }
    // blocks: preorder of the depth-first walk from b0, then walks from the least-keyed block
    // left, those no block left leads to first
    let n = succs.len();
    let mut order = Vec::new();
    let mut done = vec![false; n];
    let walk = |from: u32, done: &mut Vec<bool>, order: &mut Vec<u32>| {
        let mut stack = vec![from];
        while let Some(b) = stack.pop() {
            if std::mem::replace(&mut done[b as usize], true) {
                continue;
            }
            order.push(b);
            stack.extend(succs[b as usize].iter().rev());
        }
    };
    walk(0, &mut done, &mut order);
    // the expected numbering is the identity, so a numbered block's number is its index
    while order.len() < n {
        let left: Vec<usize> = (0..n).filter(|&b| !done[b]).collect();
        let mut led = vec![false; n];
        for &b in &left {
            for &s in &succs[b] {
                led[s as usize] = true;
            }
        }
        let key = |b: usize| {
            let next: Vec<u32> =
                succs[b].iter().map(|&s| if done[s as usize] { s } else { u32::MAX }).collect();
            (keys[b].clone(), next)
        };
        let roots: Vec<usize> = left.iter().copied().filter(|&b| !led[b]).collect();
        let pool = if roots.is_empty() { &left } else { &roots };
        let start = pool.iter().copied().min_by_key(|&b| key(b)).unwrap();
        walk(start as u32, &mut done, &mut order);
    }
    assert_eq!(order, (0..n as u32).collect::<Vec<_>>(), "{case} {h}: blocks not in the walk order");
    // locals and loans: numbered where the statements first name them, a loan's place right
    // after the loan
    let (mut next_l, mut next_loan) = (fixed, 0u32);
    let local = |n: u32, next_l: &mut u32| {
        assert!(n <= *next_l, "{case} {h}: l{n} named before l{next_l}");
        if n == *next_l {
            *next_l += 1;
        }
    };
    for l in &stmts {
        for w in l.split([' ', '[', ']', ',']) {
            if let Some(n) = mir_ref(w, 'l') {
                local(n, &mut next_l);
            }
            let mut at = mir_ref(w, 'L');
            while let Some(n) = at {
                assert!(n <= next_loan, "{case} {h}: L{n} named before L{next_loan}: {l}");
                if n < next_loan {
                    break;
                }
                next_loan += 1;
                local(loans[n as usize].0, &mut next_l);
                at = loans[n as usize].1;
            }
        }
    }
}

/// A dump's type table (`t<T> key` lines) with every key expanded: each `t<T>` component is
/// replaced by its own expanded key in parentheses, so two tables can be compared modulo their T
/// numbering. The error type (no line) expands to `error`.
fn deep_keys(text: &str) -> Vec<(u32, String)> {
    let table: std::collections::BTreeMap<u32, &str> = text
        .lines()
        .filter_map(|l| {
            let (t, key) = l.split_once(' ')?;
            Some((t.strip_prefix('t')?.parse().ok()?, key))
        })
        .collect();
    fn expand(
        t: u32,
        table: &std::collections::BTreeMap<u32, &str>,
        memo: &mut std::collections::BTreeMap<u32, String>,
    ) -> String {
        if let Some(s) = memo.get(&t) {
            return s.clone();
        }
        let Some(key) = table.get(&t) else { return "error".to_string() };
        let parts: Vec<String> = key
            .split(' ')
            .map(|w| match w.strip_prefix('t').and_then(|n| n.parse::<u32>().ok()) {
                Some(c) => format!("({})", expand(c, table, memo)),
                None => w.to_string(),
            })
            .collect();
        let s = parts.join(" ");
        memo.insert(t, s.clone());
        s
    }
    let mut memo = std::collections::BTreeMap::new();
    table.keys().map(|&t| (t, expand(t, &table, &mut memo))).collect()
}

/// The numbers of the `<prefix><n>` words of a line.
fn refs(line: &str, prefix: char) -> Vec<u32> {
    line.split([' ', '[', ']', ','])
        .filter_map(|w| w.strip_prefix(prefix).and_then(|n| n.parse().ok()))
        .collect()
}

const DECL_KINDS: [&str; 14] = [
    "module",
    "fn",
    "struct",
    "enum",
    "trait",
    "const",
    "static",
    "alias",
    "impl",
    "field",
    "variant",
    "method",
    "trait-method",
    "error",
];

/// `sigs` field rules, and its table against the `types` table of the same build: the `sigs`
/// table is dense from t0, its keys are distinct, and the keys both tables hold are in the same
/// order in both (a renumbering of a subset of one canonical order). Same bytes at 1 and 8
/// threads.
#[test]
fn sigs_table_is_a_renumbered_subset_of_types() {
    let mut cases: Vec<String> = CASES.iter().map(|c| c.to_string()).collect();
    cases.extend(ir_cases());
    for case in &cases {
        let out = output(case, 1);
        let sigs = String::from_utf8(render_to_vec(DumpStage::Sigs, &out).unwrap()).unwrap();
        let types = String::from_utf8(render_to_vec(DumpStage::Types, &out).unwrap()).unwrap();
        let out8 = output(case, 8);
        assert_eq!(sigs.as_bytes(), render_to_vec(DumpStage::Sigs, &out8).unwrap(), "{case}: 1 vs 8 threads");
        check_lines(&format!("{case}/sigs.txt"), &sigs);
        let n_types = sigs.lines().take_while(|l| l.starts_with('t')).count() as u32;
        let decls: Vec<&str> = sigs.lines().skip(n_types as usize).collect();
        for (k, l) in sigs.lines().take(n_types as usize).enumerate() {
            assert!(l.starts_with(&format!("t{k} ")), "{case}: table not dense from t0: {l}");
        }
        assert!(!decls.is_empty(), "{case}: no decl lines");
        for (k, l) in decls.iter().enumerate() {
            let f: Vec<&str> = l.split(' ').collect();
            assert!(f.len() >= 9, "{case}: {l}");
            assert_eq!(f[0], format!("d{k}"), "{case}: decl lines not by D from d0: {l}");
            assert!(DECL_KINDS.contains(&f[1]), "{case}: kind: {l}");
            let sig = match f[1] {
                "fn" | "method" | "trait-method" => Some(" params["),
                "struct" | "enum" | "trait" => Some(" gen["),
                "impl" => Some(" trait "),
                "const" | "static" | "field" => Some(" ty "),
                "alias" => Some(" target "),
                "module" => Some(" path["),
                _ => None,
            };
            if let Some(s) = sig {
                assert!(l.contains(s), "{case}: no `{}` field: {l}", s.trim());
            }
            if f[1] == "error" {
                assert_eq!(f.len(), 9, "{case}: an error decl has no signature: {l}");
            }
            for t in refs(l, 't') {
                assert!(t <= n_types, "{case}: t{t} not in the table: {l}");
            }
            for d in refs(l, 'd') {
                assert!((d as usize) < decls.len(), "{case}: d{d} is no decl: {l}");
            }
        }
        for l in sigs.lines().take(n_types as usize) {
            for t in refs(l.split_once(' ').unwrap().1, 't') {
                assert!(t <= n_types, "{case}: t{t} not in the table: {l}");
            }
        }
        // A `fntype` key does not print the deny clause, so two fn types that differ only there
        // share a text; they are adjacent in the order, and the first of each text stands for it.
        let mut local = deep_keys(&sigs);
        let mut seen = std::collections::BTreeSet::new();
        for (t, k) in &local {
            assert!(seen.insert(k.clone()) || k.contains("fntype"), "{case}: t{t} repeats the key {k}");
        }
        let mut seen = std::collections::BTreeSet::new();
        local.retain(|(_, k)| seen.insert(k.clone()));
        let mut global: std::collections::BTreeMap<String, u32> = std::collections::BTreeMap::new();
        for (t, k) in deep_keys(&types) {
            global.entry(k).or_insert(t);
        }
        let common: Vec<(u32, u32)> =
            local.iter().filter_map(|(t, k)| global.get(k).map(|&g| (*t, g))).collect();
        assert!(
            common.windows(2).all(|w| w[0].1 < w[1].1),
            "{case}: sigs and types disagree on the order: {common:?}"
        );
        if !out.has_errors() {
            assert!(!common.is_empty(), "{case}: no type in both tables");
        }
    }
}

/// The kind flags of `kinds`, in order.
const KIND_FLAGS: [&str; 10] =
    ["copy", "view", "send", "sync", "sized", "flat", "frozen", "drop-impl", "drop", "lock"];

/// `kinds` field rules against `sigs` of the same build, and its layouts against the back end's:
/// one `t<T>` line per `sigs` table type, by T, then `impl` lines (one per impl decl), then
/// `apply` lines by (T, trait); every `t<T>` / `d<D>` named exists; same bytes at 1 and 8
/// threads. On every case without errors that lowers (each `ir_` case and `kinds_layout` must),
/// each type both the `sigs` table and the IR type table hold (same expanded key) has the size,
/// alignment, and field offsets stave-ir's layout gives it, and no layout where stave-ir has
/// none.
#[test]
fn kinds_lines_and_ir_layouts() {
    let mut cases: Vec<String> = CASES.iter().map(|c| c.to_string()).collect();
    cases.extend(ir_cases());
    let mut compared = 0;
    let mut compared_records = 0;
    for case in &cases {
        let out = output(case, 1);
        let kinds = String::from_utf8(render_to_vec(DumpStage::Kinds, &out).unwrap()).unwrap();
        let sigs = String::from_utf8(render_to_vec(DumpStage::Sigs, &out).unwrap()).unwrap();
        let out8 = output(case, 8);
        assert_eq!(
            kinds.as_bytes(),
            render_to_vec(DumpStage::Kinds, &out8).unwrap(),
            "{case}: 1 vs 8 threads"
        );
        check_lines(&format!("{case}/kinds.txt"), &kinds);
        let n_types = sigs.lines().take_while(|l| l.starts_with('t')).count();
        let decls: Vec<&str> = sigs.lines().skip(n_types).collect();
        let impl_decls: std::collections::BTreeSet<String> = decls
            .iter()
            .filter(|l| l.split(' ').nth(1) == Some("impl"))
            .map(|l| l.split(' ').next().unwrap().to_string())
            .collect();
        let tlines: Vec<&str> = kinds.lines().take_while(|l| l.starts_with('t')).collect();
        assert_eq!(tlines.len(), n_types, "{case}: one kinds line per sigs table type");
        let mut sizes: Vec<String> = Vec::new();
        for (k, l) in tlines.iter().enumerate() {
            let f: Vec<&str> = l.split(' ').collect();
            assert_eq!(f[0], format!("t{k}"), "{case}: not by T from t0: {l}");
            if f[1] != "-" {
                let flags: Vec<usize> =
                    f[1].split(',').map(|x| KIND_FLAGS.iter().position(|k| *k == x).expect(l)).collect();
                assert!(flags.windows(2).all(|w| w[0] < w[1]), "{case}: flag order: {l}");
            }
            assert_eq!(f[2], "depth", "{l}");
            assert!(f[3] == "-" || f[3] == "over" || f[3].parse::<u32>().is_ok_and(|d| d >= 1), "{l}");
            assert_eq!(f[4], "size", "{l}");
            let rest = f[5..].join(" ");
            assert!(
                ["param", "unsized", "overflow", "none"].contains(&rest.as_str()) || f[6] == "align",
                "{case}: size form: {l}"
            );
            sizes.push(rest);
        }
        let mut impls_seen = std::collections::BTreeSet::new();
        let mut last_apply: Option<(u32, u32)> = None;
        for l in kinds.lines().skip(n_types) {
            let f: Vec<&str> = l.split(' ').collect();
            match f[0] {
                "impl" => {
                    assert!(last_apply.is_none(), "{case}: impl line after apply lines: {l}");
                    assert_eq!((f[2], f[4], f[6]), ("trait", "head", "gen"), "{l}");
                    assert!(impl_decls.contains(f[1]), "{case}: {} is no impl decl: {l}", f[1]);
                    assert!(impls_seen.insert(f[1].to_string()), "{case}: impl listed twice: {l}");
                }
                "apply" => {
                    let key = (refs(f[1], 't')[0], refs(f[2], 'd')[0]);
                    assert!(last_apply.is_none_or(|p| p < key), "{case}: apply lines not by (T, trait): {l}");
                    last_apply = Some(key);
                    for d in refs(f[3..].join(" ").as_str(), 'd') {
                        assert!(impl_decls.contains(&format!("d{d}")), "{case}: d{d} is no impl: {l}");
                    }
                }
                _ => panic!("{case}: bad kinds line {l}"),
            }
            for t in refs(l, 't') {
                assert!((t as usize) < n_types, "{case}: t{t} not in the sigs table: {l}");
            }
            for d in refs(l, 'd') {
                assert!((d as usize) < decls.len(), "{case}: d{d} is no decl: {l}");
            }
        }
        assert_eq!(impls_seen, impl_decls, "{case}: every impl decl has one impl line");

        if out.has_errors() {
            continue;
        }
        let ir_out = lowered(case, false, 1);
        let Some(m) = ir_out.module.as_ref() else {
            let f = ir_out.failure.as_ref().map(|f| f.to_string());
            assert!(!case.starts_with("ir_") && case != "kinds_layout", "{case}: no module ({f:?})");
            continue;
        };
        let layouts = stave_ir::layout::Layouts::compute(&m.types);
        let ir_table: String = (0..m.types.len())
            .map(|i| format!("t{i} {}\n", m.types.key_text(stave_ir::TypeId(i as u32))))
            .collect();
        let mut ir_of: std::collections::BTreeMap<String, u32> = std::collections::BTreeMap::new();
        for (t, k) in deep_keys(&ir_table) {
            ir_of.entry(k).or_insert(t);
        }
        for (t, k) in deep_keys(&sigs) {
            let Some(&i) = ir_of.get(&k) else { continue };
            let got = &sizes[t as usize];
            let want = match layouts.get_layout(stave_ir::TypeId(i)) {
                Err(_) => {
                    assert!(
                        !got.contains(" align "),
                        "{case}: t{t} ({k}): stave-ir has no layout, kinds: {got}"
                    );
                    continue;
                }
                Ok(l) => {
                    let list = |v: &[(u64, stave_ir::TypeId)]| {
                        v.iter().map(|(o, _)| o.to_string()).collect::<Vec<_>>().join(" ")
                    };
                    let record = k.starts_with("adt ") || k.starts_with("tuple");
                    let shape = match &l.shape {
                        stave_ir::layout::Shape::Fields(fs) if record => format!(" fields[{}]", list(fs)),
                        stave_ir::layout::Shape::Enum(vs) if record => format!(
                            " tag 4 variants[{}]",
                            vs.iter().map(|v| format!("[{}]", list(v))).collect::<Vec<_>>().join(" ")
                        ),
                        _ => String::new(),
                    };
                    if record {
                        compared_records += 1;
                    }
                    format!("{} align {}{shape}", l.size, l.align)
                }
            };
            assert_eq!(got, &want, "{case}: t{t} ({k}): kinds vs stave-ir layout");
            compared += 1;
        }
    }
    assert!(compared > 150 && compared_records > 20, "{compared} types, {compared_records} records compared");
}

/// `sigs.txt`, `kinds.txt`, `mir.txt`, `flow.txt`, and `borrow.txt` of every `ir_` case (a check,
/// the pinned library).
#[test]
fn sigs_kinds_and_mir_goldens_of_ir_cases() {
    let bless = std::env::var_os("STAVE_BLESS").is_some();
    let mut failures = Vec::new();
    for case in ir_cases() {
        let out = output(&case, 2);
        for stage in [DumpStage::Sigs, DumpStage::Kinds, DumpStage::Mir, DumpStage::Flow, DumpStage::Borrow] {
            let got = String::from_utf8(render_to_vec(stage, &out).unwrap()).unwrap();
            let file = stage.file_name();
            let want_path = dumps_dir(&case).join(&file);
            if bless {
                std::fs::write(&want_path, &got).unwrap();
                continue;
            }
            match std::fs::read_to_string(&want_path) {
                Ok(want) if want == got => {}
                Ok(want) => failures
                    .push(format!("{case}/{file}: differs from the golden\n--- want\n{want}--- got\n{got}")),
                Err(e) => failures.push(format!("{}: {e}", want_path.display())),
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn ir_dump_of_a_check_is_refused() {
    let out = output("valid_small", 1);
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("dump_refused");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(out.borrowck.is_some());
    // `ir` needs a lowered module: a plain check has none.
    let e = write_dumps(&out, &[DumpStage::Ir], &dir).unwrap_err();
    assert!(e.to_string().contains("stopped before its stage"), "{e}");
    assert!(!dir.join("ir.txt").exists());
}

/// The `ir_<construct>` cases, in name order.
fn ir_cases() -> Vec<String> {
    let root = repo().join("tests/conformance/dumps");
    let mut v: Vec<String> = std::fs::read_dir(&root)
        .unwrap()
        .filter_map(|e| e.ok())
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|n| n.starts_with("ir_"))
        .collect();
    v.sort();
    v
}

/// `case` lowered in debug or release mode.
fn lowered(case: &str, release: bool, threads: usize) -> Output {
    let mut opts = Options::new(Goal::Check).threads(Some(threads));
    opts.lower = true;
    opts.keep_lowered = true;
    opts.release = release;
    // Fixed target: the dispatch arms dropped for another arch must not depend on the host.
    opts.target = Some(stave_target::Triple::parse("x86_64-linux").unwrap());
    pipeline::run(&dumps_dir(case).join("input"), &golden_std(case), &opts).unwrap()
}

/// Writes `lir.txt`, `ir.txt`, with `--release` `opt.txt` (plus `diags.txt`) of `case` lowered in
/// debug or release mode.
fn run_ir_case(case: &str, release: bool, threads: usize) -> (PathBuf, Output) {
    let out = lowered(case, release, threads);
    // one directory per call: tests run in parallel and lower the same case with equal options
    static CALL: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let call = CALL.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("dump_goldens")
        .join(format!("ir_{case}_{}_{threads}_{call}", if release { "release" } else { "debug" }));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    for stale in ["lir.txt", "ir.txt", "opt.txt"] {
        std::fs::write(dir.join(stale), "stale").unwrap();
    }
    let mut stages = vec![DumpStage::Lir, DumpStage::Ir, DumpStage::Diags];
    if release {
        stages.insert(2, DumpStage::Opt);
    }
    write_dumps(&out, &stages, &dir).unwrap();
    (dir, out)
}

/// The goldens of one run: (file in the case directory, file in the run directory).
fn ir_files(case: &str, release: bool) -> Vec<(&'static str, &'static str)> {
    if release {
        let mut v = Vec::new();
        if RELEASE_CASES.contains(&case) {
            v.push(("ir.release.txt", "ir.txt"));
        }
        if OPT_CASES.contains(&case) {
            v.push(("opt.release.txt", "opt.txt"));
        }
        v
    } else {
        vec![("ir.txt", "ir.txt"), ("lir.txt", "lir.txt")]
    }
}

#[test]
fn ir_goldens() {
    let bless = std::env::var_os("STAVE_BLESS").is_some();
    let cases = ir_cases();
    assert!(cases.len() >= 15, "ir cases: {cases:?}");
    let mut failures = Vec::new();
    for case in &cases {
        for release in [false, true] {
            let files = ir_files(case, release);
            if files.is_empty() {
                continue;
            }
            let (dir, out) = run_ir_case(case, release, 2);
            for (file, made) in files {
                let want_path = dumps_dir(case).join(file);
                let got_path = dir.join(made);
                if out.has_errors() {
                    // No IR for a build with errors: the stale file is removed, none is expected.
                    assert!(!got_path.exists(), "{case}: {made} written for a build with errors");
                    assert!(!want_path.exists(), "{case}: a golden {file} for a build with errors");
                    assert!(!read(&dir.join("diags.txt")).is_empty());
                    continue;
                }
                assert!(
                    out.module.is_some(),
                    "{case}: no module ({:?})",
                    out.failure.as_ref().map(|f| f.to_string())
                );
                let got = read(&got_path);
                check_lines(&format!("{case}/{file}"), &got);
                let level = match made {
                    "lir.txt" => "lowered",
                    "ir.txt" => "checked",
                    _ => "opt",
                };
                let header = format!(
                    "stave.ir 4 \"x86_64-linux-v2\" {} {level}\n",
                    if release { "release" } else { "debug" }
                );
                assert!(got.starts_with(&header), "{case}/{file}: {got}");
                if bless {
                    std::fs::write(&want_path, &got).unwrap();
                    continue;
                }
                match std::fs::read_to_string(&want_path) {
                    Ok(want) if want == got => {}
                    Ok(want) => failures.push(format!(
                        "{case}/{file}: differs from the golden\n--- want\n{want}--- got\n{got}"
                    )),
                    Err(e) => failures.push(format!("{}: {e}", want_path.display())),
                }
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// The `ir` dump does not depend on the thread count; release prints a subset of debug's fns,
/// each with the debug build's ops.
#[test]
fn ir_dump_properties() {
    for case in ir_cases() {
        let (d1, o1) = run_ir_case(&case, false, 1);
        if o1.has_errors() {
            continue;
        }
        let (d8, o8) = run_ir_case(&case, false, 8);
        let a = read(&d1.join("ir.txt"));
        assert_eq!(a, read(&d8.join("ir.txt")), "{case}: ir differs between 1 and 8 threads");
        assert_eq!(
            read(&d1.join("lir.txt")),
            read(&d8.join("lir.txt")),
            "{case}: lir differs between 1 and 8 threads"
        );
        assert_eq!(
            emit_text(&o1).unwrap(),
            emit_text(&o8).unwrap(),
            "{case}: the emit form differs between 1 and 8 threads"
        );
        // type lines dense from t0, before every fn; fns by instance id.
        let mut next_t = 0u32;
        let mut seen_fn = false;
        let mut last_inst: Option<Vec<u32>> = None;
        for l in a.lines() {
            if let Some(rest) = l.strip_prefix("type t") {
                assert!(!seen_fn, "{case}: type line after a fn: {l}");
                let t: u32 = rest.split(' ').next().unwrap().parse().unwrap();
                assert_eq!(t, next_t, "{case}: type ids not dense: {l}");
                next_t += 1;
            } else if let Some(rest) = l.strip_prefix("fn @") {
                seen_fn = true;
                let inst: Vec<u32> =
                    rest.split(' ').next().unwrap().split('.').map(|n| n.parse().unwrap()).collect();
                assert!(last_inst.as_ref().is_none_or(|p| *p < inst), "{case}: fns not by instance id: {l}");
                last_inst = Some(inst);
            }
        }
        let (dr, or) = run_ir_case(&case, true, 1);
        // Every fn the release build lowers has the ops of the debug build's, and so its checks.
        if let (Some(d), Some(r)) = (&o1.module, &or.module) {
            let differ = checked_ir::not_in(r, d);
            assert!(differ.is_empty(), "{case}: release differs from debug in {differ:?}");
            let (kd, kr) = (checked_ir::kept_checks(d), checked_ir::kept_checks(r));
            assert!(kr.iter().all(|(path, n)| kd.get(path) == Some(n)), "{case}: {kr:?} vs {kd:?}");
        }
        let rel = read(&dr.join("ir.txt"));
        let paths = |t: &str| -> std::collections::BTreeSet<String> {
            t.lines()
                .filter_map(|l| l.strip_prefix("fn @"))
                .map(|r| r.split(' ').nth(1).unwrap().split(['(', '<']).next().unwrap().to_string())
                .collect()
        };
        assert!(paths(&rel).is_subset(&paths(&a)), "{case}: release prints a fn debug does not");
    }
}

/// The emit form is the gate form plus the stack section: dropping the stack lines gives the
/// `ir` dump, byte for byte, and the stack lines stand together before the first fn.
#[test]
fn emit_form_is_the_gate_form_plus_the_stack_section() {
    let is_stack = |l: &str| {
        l == "truncated" || ["runstack ", "node ", "edge ", "nodes "].iter().any(|p| l.starts_with(p))
    };
    let mut with_stack = 0;
    for case in ir_cases() {
        let (dir, out) = run_ir_case(&case, false, 2);
        if out.has_errors() {
            assert!(emit_text(&out).is_err(), "{case}: an emit form for a build with errors");
            continue;
        }
        let emit = emit_text(&out).unwrap();
        let gate = read(&dir.join("ir.txt"));
        let filtered: String = emit.lines().filter(|l| !is_stack(l)).flat_map(|l| [l, "\n"]).collect();
        assert_eq!(filtered, gate, "{case}: emit minus the stack lines is not the ir dump");
        let at: Vec<usize> = emit.lines().enumerate().filter(|(_, l)| is_stack(l)).map(|(i, _)| i).collect();
        if let (Some(&first), Some(&last)) = (at.first(), at.last()) {
            with_stack += 1;
            assert_eq!(last - first + 1, at.len(), "{case}: the stack section is not contiguous");
            let after = emit.lines().nth(last + 1).unwrap_or("");
            assert!(after.starts_with("fn @"), "{case}: the stack section is not followed by a fn: {after}");
        }
    }
    assert!(with_stack > 10, "stack sections: {with_stack}");
}

/// `ir_part_stores` in debug and release: no `set` in any fn of the program; per fn the `load`s
/// of a whole array, tuple, or struct (one, in `whole`, for `let b = a;`) and the slots (one per
/// local stored into by part: the repeat in `whole` fills its local's slot, no temporary).
#[test]
fn part_stores_write_in_place() {
    for release in [false, true] {
        let (_, out) = run_ir_case("ir_part_stores", release, 1);
        let m = out.module.as_ref().expect("module");
        let mut counts = BTreeMap::new();
        for f in m.funcs.iter().filter(|f| f.path.starts_with("main.")) {
            let Some(b) = &f.body else { continue };
            let (mut n, mut slots) = (0, 0);
            for (&op, ty) in b.insts.op.iter().zip(&b.insts.ty) {
                if op == stave_ir::Op::Slot {
                    slots += 1;
                }
                assert_ne!(op, stave_ir::Op::Set, "{} (release {release}): a `set`", f.path);
                let whole = matches!(
                    ty.and_then(|t| m.types.key(t)),
                    Some(
                        stave_ir::TypeKey::Array { .. }
                            | stave_ir::TypeKey::Tuple(_)
                            | stave_ir::TypeKey::Adt { .. }
                    )
                );
                if op == stave_ir::Op::Load && whole {
                    n += 1;
                }
            }
            counts.insert(f.path.clone(), (n, slots));
        }
        let want: BTreeMap<String, (usize, usize)> =
            [("main.elems", (0, 1)), ("main.fields", (0, 2)), ("main.main", (0, 0)), ("main.whole", (1, 1))]
                .into_iter()
                .map(|(p, n)| (p.to_string(), n))
                .collect();
        assert_eq!(counts, want, "release {release}");
    }
}

/// Stack of the thread [`deep_types_on_a_small_stack`] renders the dumps on: half the default of
/// the threads `stave build --dump` writes them from.
const SMALL_STACK: usize = 1 << 20;

/// A chain of distinct types this long in each generated family; [`NEAR`]: a type term just
/// under the type height limit (1000).
const CHAIN: usize = 5000;
const NEAR: usize = 990;

/// Shared by every generated program (`_lib_kinds`): the leaves of the chains, and `W` with an
/// impl that recurses through its type argument.
const DEEP_BASE: &str = "struct W<T> { pub a: T }
trait Area {}
impl Area for u8 {}
impl<T: Area> Area for W<T> {}
fn base(a: u8, b: &u8, c: *const u8, d: (u8, u8), e: [u8; 1], f: W<u8>) {}
fn main() -> i32 {
    return 0;
}
";

/// Every compared dump stage of `out`, rendered on a thread of [`SMALL_STACK`] bytes.
fn dumps_on_small_stack(out: &Output) -> Vec<(DumpStage, String)> {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(SMALL_STACK)
            .spawn_scoped(s, || {
                COMPARED
                    .iter()
                    .map(|&st| (st, String::from_utf8(render_to_vec(st, out).unwrap()).unwrap()))
                    .collect()
            })
            .unwrap()
            .join()
            .unwrap()
    })
}

/// `src` after [`DEEP_BASE`], checked against `_lib_kinds`, its dumps rendered on a small stack.
fn deep_program(name: &str, src: &str) -> (Output, Vec<(DumpStage, String)>) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("dump_deep");
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{name}.stv"));
    std::fs::write(&path, format!("{DEEP_BASE}{src}")).unwrap();
    let mut opts = Options::new(Goal::Check).threads(Some(2));
    opts.mir_dump = true;
    opts.flow_dump = true;
    let out = pipeline::run(&path, &golden_std("kinds_"), &opts).unwrap();
    let dumps = dumps_on_small_stack(&out);
    (out, dumps)
}

fn stage(dumps: &[(DumpStage, String)], st: DumpStage) -> &str {
    &dumps.iter().find(|(s, _)| *s == st).unwrap().1
}

/// The `kinds` lines with every `t<T>` and `d<D>` number dropped, counted: the lines of two
/// programs that differ by added decls compare.
fn kinds_shapes(kinds: &str) -> std::collections::BTreeMap<String, i64> {
    let mut m = std::collections::BTreeMap::new();
    for l in kinds.lines() {
        let mut s = String::with_capacity(l.len());
        let mut cut = false;
        let mut prev = ' ';
        for c in l.chars() {
            if cut && c.is_ascii_digit() {
                continue;
            }
            cut = (c == 't' || c == 'd') && (prev == ' ' || prev == '[');
            s.push(c);
            prev = c;
        }
        *m.entry(s).or_insert(0) += 1;
    }
    m
}

/// A chain of [`CHAIN`] structs `{p}0 ..`, each holding the next through `wrap` (`{}` stands
/// for it), the last `u8`.
fn chain(p: &str, view: bool, wrap: &str) -> String {
    let v = if view { "view " } else { "" };
    (0..CHAIN)
        .map(|k| {
            let next = if k + 1 < CHAIN { format!("{p}{}", k + 1) } else { "u8".into() };
            format!("{v}struct {p}{k} {{ pub a: {} }}\n", wrap.replace("{}", &next))
        })
        .collect()
}

/// The dumps of types nested well past the depth limit (by value, through tuple and array
/// elements), of chains as long through references and raw pointers, of a term of type
/// arguments just under the height limit with an impl that recurses through it, and of terms
/// past the height limit, rendered on a 1 MiB stack: every `kinds` line is the contract's answer
/// (the flags by the structural rules; `depth over` and `size none` past the limit). The two
/// conformance programs that walk such types with the shipped std likewise.
#[test]
fn deep_types_on_a_small_stack() {
    let (base_out, base) = deep_program("base", "");
    assert!(!base_out.has_errors(), "{:?}", base_out.diagnostics);
    let base_kinds = kinds_shapes(stage(&base, DumpStage::Kinds));
    let flat = "send,sync,sized,flat,frozen";
    let sized = |d: usize, s: &str| {
        if d > 1000 { "depth over size none".to_string() } else { format!("depth {d} size {s}") }
    };
    // (name, source, the kinds lines it adds to the base program's): the table holds a struct
    // that a field names, so not the first of a chain
    let mut families: Vec<(&str, String, Vec<String>)> = Vec::new();
    let want =
        (1..CHAIN).map(|k| format!("t {flat} {}", sized(CHAIN + 1 - k, "1 align 1 fields[0]"))).collect();
    families.push(("by_value", chain("V", false, "{}"), want));
    let mut want = Vec::new();
    for _ in 1..CHAIN {
        want.push("t view,send,sync,sized,frozen depth 3 size 8 align 8 fields[0]".to_string());
        want.push("t copy,view,send,sync,sized,frozen depth 2 size 8 align 8".to_string());
    }
    families.push(("by_ref", chain("R", true, "&{}"), want));
    let mut want = Vec::new();
    for _ in 1..CHAIN {
        want.push("t sized,frozen depth 3 size 8 align 8 fields[0]".to_string());
        want.push("t copy,sized,frozen depth 2 size 8 align 8".to_string());
    }
    families.push(("by_ptr", chain("P", false, "*const {}"), want));
    let mut want = Vec::new();
    for k in 1..CHAIN {
        let d = 3 + 2 * (CHAIN - 1 - k);
        let s = CHAIN - k + 1;
        want.push(format!("t {flat} {}", sized(d, &format!("{s} align 1 fields[0]"))));
        want.push(format!("t {flat} {}", sized(d + 1, &format!("{} align 1 fields[0 1]", s + 1))));
    }
    families.push(("by_tuple", chain("T", false, "(u8, {})"), want));
    let mut want = Vec::new();
    for k in 1..CHAIN {
        let d = 3 + 2 * (CHAIN - 1 - k);
        want.push(format!("t {flat} {}", sized(d, "1 align 1 fields[0]")));
        want.push(format!("t {flat} {}", sized(d + 1, "1 align 1")));
    }
    families.push(("by_array", chain("A", false, "[{}; 1]"), want));
    // terms just under the height limit: W<..W<u8>..> (with an impl through the argument),
    // &..&u8, [..[u8; 1]..; 1], (u8, (u8, .. u8)); their one-level forms are the base's
    let mut want = Vec::new();
    for k in 2..=NEAR {
        want.push(format!("t {flat} depth {} size 1 align 1 fields[0]", k + 1));
        want.push("apply t d [d]".to_string());
        want.push(format!("t copy,view,send,sync,sized,frozen depth {} size 8 align 8", k + 1));
        want.push(format!("t copy,{flat} depth {} size 1 align 1", k + 1));
        want.push(format!("t copy,{flat} depth {} size {} align 1 fields[0 1]", k + 1, k + 1));
    }
    let src = format!(
        "struct HW {{ pub a: {}u8{} }}\nview struct HR {{ pub a: {}u8 }}\nstruct HA {{ pub a: {}u8{} }}\n\
         struct HT {{ pub a: {}u8{} }}\n",
        "W<".repeat(NEAR),
        ">".repeat(NEAR),
        "&".repeat(NEAR),
        "[".repeat(NEAR),
        "; 1]".repeat(NEAR),
        "(u8, ".repeat(NEAR),
        ")".repeat(NEAR),
    );
    families.push(("near_limit_terms", src, want));

    for (name, src, want) in families {
        let (out, dumps) = deep_program(name, &src);
        let mut got = kinds_shapes(stage(&dumps, DumpStage::Kinds));
        for (l, n) in &base_kinds {
            *got.entry(l.clone()).or_insert(0) -= n;
        }
        for l in want {
            *got.entry(l).or_insert(0) -= 1;
        }
        got.retain(|_, n| *n != 0);
        assert!(
            got.is_empty(),
            "{name}: kinds lines added to the base program's, less the expected: {got:?}"
        );
        let e0005 = out.diagnostics.iter().filter(|d| d.code() == "E0005").count();
        assert_eq!(out.has_errors(), e0005 > 0, "{name}: {:?}", out.diagnostics.first());
        assert!(stage(&dumps, DumpStage::Sigs).lines().count() > NEAR, "{name}: sigs");
    }

    // Terms past the height limit are refused (E0005): the table holds none of them.
    let tall = format!(
        "view struct X {{ pub a: {}u8, pub b: {}u8{}, pub c: {}u8{}, pub d: {}u8{} }}\n",
        "&".repeat(CHAIN),
        "W<".repeat(CHAIN),
        ">".repeat(CHAIN),
        "(u8, ".repeat(CHAIN),
        ")".repeat(CHAIN),
        "[".repeat(CHAIN),
        "; 1]".repeat(CHAIN),
    );
    let (out, dumps) = deep_program("tall_terms", &tall);
    assert!(out.diagnostics.iter().any(|d| d.code() == "E0005"), "tall_terms: {:?}", out.diagnostics.first());
    let types = |m: &std::collections::BTreeMap<String, i64>| -> i64 {
        m.iter().filter(|(l, _)| l.starts_with("t ")).map(|(_, n)| n).sum()
    };
    let added = types(&kinds_shapes(stage(&dumps, DumpStage::Kinds))) - types(&base_kinds);
    assert_eq!(added, 0, "tall_terms: no type added");

    // A cycle of structs as long, each holding the next by value: one E0423 (at the first), no
    // E0005, and every one of them has no depth and no layout.
    let cycle: String =
        (0..CHAIN).map(|k| format!("struct C{k} {{ pub a: C{} }}\n", (k + 1) % CHAIN)).collect();
    let (out, dumps) = deep_program("by_value_cycle", &cycle);
    let codes: Vec<&str> = out.diagnostics.iter().map(|d| d.code()).collect();
    assert_eq!(codes, ["E0423"], "by_value_cycle");
    let none = |d: &[(DumpStage, String)]| {
        stage(d, DumpStage::Kinds).lines().filter(|l| l.ends_with(" depth - size none")).count()
    };
    assert_eq!(none(&dumps) - none(&base), CHAIN, "by_value_cycle: types without depth");
    // The same cycle through raw pointers is a valid program; its trait queries go around the
    // whole cycle.
    let cycle: String =
        (0..CHAIN).map(|k| format!("struct Q{k} {{ pub a: *const Q{} }}\n", (k + 1) % CHAIN)).collect();
    let (out, dumps) = deep_program("by_ptr_cycle", &cycle);
    assert!(!out.has_errors(), "by_ptr_cycle: {:?}", out.diagnostics.first());
    let held = stage(&dumps, DumpStage::Kinds)
        .lines()
        .filter(|l| l.ends_with(" sized,frozen depth 3 size 8 align 8 fields[0]"))
        .count();
    assert!(held >= CHAIN, "by_ptr_cycle: {held} structs, each a raw pointer");

    // The conformance programs that walk such types, with the shipped std: `&P<u32>` of a
    // polymorphic recursion past the height limit (its pointee is in no signature), and
    // `S0 ..= S1101` of a chain of structs `S0 .. S2100` past the depth limit.
    for (f, n_over) in [("neg_polyrec_walks", 0), ("match_search_limit", 1102)] {
        let path = repo().join("tests/conformance/types").join(format!("{f}.stv"));
        let mut opts = Options::new(Goal::Check).threads(Some(2));
        opts.mir_dump = true;
        opts.flow_dump = true;
        let out = pipeline::run(&path, &Library::in_dir(&repo()), &opts).unwrap();
        let dumps = dumps_on_small_stack(&out);
        let kinds = stage(&dumps, DumpStage::Kinds);
        let over: Vec<&str> = kinds.lines().filter(|l| l.contains(" depth over ")).collect();
        assert_eq!(over.len(), n_over, "{f}: types past the depth limit");
        let want = format!(" {flat} depth over size none");
        assert!(over.iter().all(|l| l.ends_with(&want)), "{f}: {:?}", over.first());
    }
}

/// One `ok` section of `mir`, as `flow_dump_properties` reads it: the locals that are params or
/// captures, the number of loans, and the statements per block.
struct MirBody {
    params: Vec<bool>,
    loans: usize,
    stmts: Vec<usize>,
}

/// The `ok` sections of a `mir` dump by header key (`d<D>[.<k>]`), in order.
fn mir_bodies(text: &str) -> Vec<(String, MirBody)> {
    let mut out: Vec<(String, MirBody)> = Vec::new();
    let mut open = false;
    for l in text.lines() {
        if let Some(h) = l.strip_prefix("body ") {
            let f: Vec<&str> = h.splitn(4, ' ').collect();
            open = f[3] == "ok";
            if open {
                out.push((f[0].to_string(), MirBody { params: Vec::new(), loans: 0, stmts: Vec::new() }));
            }
            continue;
        }
        let Some((_, b)) = out.last_mut().filter(|_| open) else { continue };
        if let Some(rest) = l.strip_prefix("local ") {
            let role = rest.split(' ').nth(1).unwrap();
            b.params.push(role.starts_with("param") || role == "capture");
        } else if l.starts_with("loan ") {
            b.loans += 1;
        } else if l.starts_with("block ") {
            b.stmts.push(0);
        } else if l.starts_with("  ") {
            *b.stmts.last_mut().unwrap() += 1;
        }
    }
    out
}

/// The words of a `flow` line: split at the spaces outside a set's braces.
fn flow_words(l: &str) -> Vec<&str> {
    let (mut out, mut start, mut depth) = (Vec::new(), 0, 0);
    for (i, c) in l.char_indices() {
        match c {
            '{' => depth += 1,
            '}' => depth -= 1,
            ' ' if depth == 0 => {
                out.push(&l[start..i]);
                start = i + 1;
            }
            _ => {}
        }
    }
    out.push(&l[start..]);
    out
}

/// The atoms of a printed set `{A A ..}` as (kind, number): `L` 0, `p` 1, `c` 2.
fn flow_set(s: &str) -> Vec<(u8, u32)> {
    let inner = s.strip_prefix('{').and_then(|x| x.strip_suffix('}')).unwrap_or_else(|| panic!("set {s}"));
    inner
        .split(' ')
        .filter(|w| !w.is_empty())
        .map(|w| {
            let kind = match w.as_bytes()[0] {
                b'L' => 0,
                b'p' => 1,
                b'c' => 2,
                _ => panic!("atom {w} in {s}"),
            };
            (kind, w[1..].parse().unwrap())
        })
        .collect()
}

/// `flow` field rules, checked independently of the golden text: one section per `ok` section
/// of `mir`, in its order, with the header key; every id a line names is one of that section; a
/// set lists its loans by number, then per local its `p` before its `c`, and only params and
/// captures have those; `loan` lines first, by number, never empty; then per block in number
/// order its `in` line (locals by number, no item equal to its default) and its statements in
/// order; a change part names a loan at most once, and replaying the changes from the loans the
/// `in` sets hold never starts a live loan nor ends a dead one.
#[test]
fn flow_dump_properties() {
    let mut cases: Vec<String> = CASES.iter().map(|c| c.to_string()).collect();
    cases.extend(ir_cases());
    let (mut sections, mut changes) = (0, 0);
    for case in &cases {
        let out = output(case, 1);
        let mir = String::from_utf8(render_to_vec(DumpStage::Mir, &out).unwrap()).unwrap();
        let flow = String::from_utf8(render_to_vec(DumpStage::Flow, &out).unwrap()).unwrap();
        check_lines(&format!("{case}/flow.txt"), &flow);
        let bodies = mir_bodies(&mir);
        let mut k = 0;
        let mut body: Option<&MirBody> = None;
        // the last (block, statement) of the section, the statement `in` stands before
        let mut at: Option<(u32, i64)> = None;
        let mut live: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
        let mut loans_done = false;
        let mut last_loan: Option<u32> = None;
        for l in flow.lines() {
            let check_set = |b: &MirBody, s: &str| {
                let atoms = flow_set(s);
                let key = |&(kind, n): &(u8, u32)| if kind == 0 { (0, n, 0) } else { (1, n, kind) };
                assert!(atoms.windows(2).all(|w| key(&w[0]) < key(&w[1])), "{case}: set order {l}");
                for &(kind, n) in &atoms {
                    match kind {
                        0 => assert!((n as usize) < b.loans, "{case}: no loan L{n}: {l}"),
                        _ => assert!(b.params.get(n as usize) == Some(&true), "{case}: l{n} no param: {l}"),
                    }
                }
                atoms
            };
            if let Some(h) = l.strip_prefix("flow ") {
                let (key, state) = h.split_once(' ').unwrap();
                assert!(k < bodies.len(), "{case}: flow section {key} without a mir one");
                assert_eq!(key, bodies[k].0, "{case}: flow sections in mir order");
                assert!(state == "ok" || state == "grown", "{case}: {l}");
                body = (state == "ok").then_some(&bodies[k].1);
                k += 1;
                sections += 1;
                (at, loans_done, last_loan) = (None, false, None);
                live.clear();
                continue;
            }
            let b = body.unwrap_or_else(|| panic!("{case}: line outside an ok section: {l}"));
            let mut words = flow_words(l).into_iter();
            let first = words.next().unwrap();
            if first == "loan" {
                assert!(!loans_done, "{case}: loan line after a block line: {l}");
                let n: u32 = words.next().unwrap().strip_prefix('L').unwrap().parse().unwrap();
                assert!(last_loan.is_none_or(|p| p < n) && (n as usize) < b.loans, "{case}: {l}");
                last_loan = Some(n);
                let set = words.next().unwrap();
                assert!(words.next().is_none() && !check_set(b, set).is_empty(), "{case}: {l}");
                continue;
            }
            loans_done = true;
            if first == "in" {
                let j: u32 = words.next().unwrap().strip_prefix('b').unwrap().parse().unwrap();
                assert!((j as usize) < b.stmts.len(), "{case}: {l}");
                assert!(at.is_none_or(|(pj, _)| pj < j), "{case}: blocks out of order at {l}");
                at = Some((j, -1));
                live.clear();
                let mut last: Option<u32> = None;
                let items: Vec<&str> = words.collect();
                assert!(!items.is_empty(), "{case}: {l}");
                for it in items {
                    let (loc, set) = it.split_at(it.find('{').unwrap());
                    let n: u32 = loc.strip_prefix('l').unwrap().parse().unwrap();
                    assert!(last.is_none_or(|p| p < n), "{case}: locals out of order: {l}");
                    last = Some(n);
                    let atoms = check_set(b, set);
                    let param = b.params.get(n as usize) == Some(&true);
                    assert!(
                        if param { atoms != [(1, n)] } else { !atoms.is_empty() },
                        "{case}: default: {l}"
                    );
                    live.extend(atoms.iter().filter(|a| a.0 == 0).map(|a| a.1));
                }
                continue;
            }
            let (bj, i) = first.split_once('.').unwrap_or_else(|| panic!("{case}: {l}"));
            let j: u32 = bj.strip_prefix('b').unwrap().parse().unwrap();
            let i: i64 = i.parse().unwrap();
            assert!((i as usize) < b.stmts[j as usize], "{case}: no statement {first}");
            match at {
                Some((pj, pi)) if pj == j => assert!(pi < i, "{case}: statements out of order at {l}"),
                Some((pj, _)) => {
                    assert!(pj < j, "{case}: blocks out of order at {l}");
                    live.clear();
                }
                None => {}
            }
            at = Some((j, i));
            let mut named = std::collections::BTreeSet::new();
            let mut phase = 0;
            for w in words {
                if let Some(n) = w.strip_prefix("+L") {
                    assert!(phase <= 1, "{case}: {l}");
                    phase = 1;
                    let n: u32 = n.parse().unwrap();
                    assert!(named.insert(n) && live.insert(n), "{case}: +L{n} live already: {l}");
                    changes += 1;
                } else if let Some(n) = w.strip_prefix("-L") {
                    phase = 2;
                    let n: u32 = n.parse().unwrap();
                    assert!(named.insert(n) && live.remove(&n), "{case}: -L{n} not live: {l}");
                    changes += 1;
                } else {
                    assert_eq!(phase, 0, "{case}: set part after a change: {l}");
                    phase = 1;
                    let (loc, set) = w.split_at(w.find('{').unwrap());
                    let n: u32 = loc.strip_prefix('l').unwrap().parse().unwrap();
                    assert!((n as usize) < b.params.len(), "{case}: {l}");
                    check_set(b, set);
                }
            }
        }
        assert_eq!(k, bodies.len(), "{case}: mir sections without a flow one");
    }
    assert!(sections > 100 && changes > 50, "{sections} sections, {changes} changes");
}

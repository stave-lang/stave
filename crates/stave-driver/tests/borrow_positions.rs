//! Every position where an expression reads a place is an access of that place and a use of
//! what the place is reached through: a generated matrix of read positions against the events a
//! read must meet.
//!
//! Per position (a row of `POSITIONS`: a statement with `@` for the place read) one program
//! with a pair of fns per hazard, the first rejected at a known line, the second (its control)
//! accepted:
//!
//! - `m`: the place is a local with a live `&mut` that is written through after the read
//!   (E0501 at the read); the control ends the `&mut` before the read;
//! - `v`: the place is a Copy field of a value moved before the read (E0502 at the read); the
//!   control does not move it;
//! - `e`: the place is `*r` with `r` pointing into a block that has ended (E0501 at the
//!   block's `}`: the read is the use that keeps the loan live); the control points `r` at a
//!   local that is still there.
//!
//! Per position with an operand after it (a row of `LATER`) one more pair: the `&mut` has its
//! last use in that later operand, so the read must be checked where the operand stands, not
//! where the expression is consumed (E0501 at the read); the control uses the `&mut` in an
//! earlier operand or statement.
//!
//! A line that must be reported ends in `// want <code>`; a program must give exactly those
//! diagnostics. Not in the matrix: contract clauses (they read params, not locals; the
//! conformance tests of `requires` / `ensures` / `old` cover their entry and exit points), and
//! the sources of `for` loops over sequences and iterators (borrowed or moved, not read).

use std::path::{Path, PathBuf};

use stave_driver::pipeline::{self, Goal, Options, Output};
use stave_driver::shipped::Library;

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn tmp() -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("borrow_positions");
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn check(root: &Path) -> Output {
    let o = Options::new(Goal::Check).threads(Some(2));
    pipeline::run(root, &Library::in_dir(&repo()), &o).unwrap()
}

const PRELUDE: &str = "import std.vec;

struct D { k: u32 }
struct Hb { f: bool, d: D }
struct Hu { f: u32, d: D }
struct Hz { f: usize, d: D }
struct Ha { f: [u32; 2], d: D }
struct Pair { a: u32, b: u32 }

fn eat_b(h: Hb) {}
fn eat_u(h: Hu) {}
fn eat_z(h: Hz) {}
fn eat_a(h: Ha) {}
fn one(a: u32) -> u32 { return a; }
fn two(a: u32, b: u32) -> u32 { return a +% b; }
fn three(a: u32, b: u32, c: u32) -> u32 { return a +% b +% c; }
fn bump(m: &mut u32) -> u32 { *m = *m +% 1; return *m; }
fn flip(m: &mut bool) -> u32 { *m = !*m; return 1; }
fn swap_fn(m: &mut fn(u32) -> u32) -> u32 { *m = one; return 1; }

fn main() {}
";

/// The read positions, one per line: name, type of the place (`ty`), hazards (`m`, `v`, `e`),
/// `t` when `@` is followed by a postfix step or a cast (`*r` then goes in parentheses) or `-`,
/// and the statements with `@` (once) for the place read (`\n` between lines). The fn of
/// `return` returns `u32`; the fn of `try` returns `Option<u32>`.
const POSITIONS: &str = r#"
let                   u32   mve - let k: u32 = @;
assign                u32   mve - let mut k: u32 = 0;\nk = @;
compound_right        u32   mve - let mut k: u32 = 0;\nk +%= @;
arg_only              u32   mve - let k: u32 = one(@);
arg_first             u32   mve - let k: u32 = three(@, 2, 3);
arg_middle            u32   mve - let k: u32 = three(1, @, 3);
arg_last              u32   mve - let k: u32 = three(1, 2, @);
arg_before_call       u32   mve - let k: u32 = two(@, one(2));
arg_after_call        u32   mve - let k: u32 = two(one(2), @);
method_arg            u32   mve - let mut v = vec.Vec::<u32>.new();\nv.push(@);
select_arg            u32   mve - let k: u32 = c.select(@, 2);
struct_first          u32   mve - let p = Pair.{ a: @, b: 2 };
struct_last           u32   mve - let p = Pair.{ a: 1, b: @ };
tuple_first           u32   mve - let t: (u32, u32) = (@, 2);
tuple_last            u32   mve - let t: (u32, u32) = (1, @);
array_first           u32   mve - let a: [u32; 2] = [@, 2];
array_last            u32   mve - let a: [u32; 2] = [1, @];
array_repeat          u32   mve - let a: [u32; 3] = [@; 3];
variant_payload       u32   mve - let o: Option<u32> = Option.Some(@);
binary_left           u32   mve - let k: u32 = @ +% 1;
binary_right          u32   mve - let k: u32 = 1 +% @;
unary                 u32   mve - let k: u32 = ~@;
cast                  u32   mve t let k: u64 = @ as u64;
compare_left          u32   mve - let b: bool = @ == 1;
compare_right         u32   mve - let b: bool = 1 == @;
range_start           u32   mve - for i in @..9 {\n}
range_end             u32   mve - for i in 0..@ {\n}
match_scrutinee       u32   mve - match @ { 1 => {} _ => {} }
value_match_scrutinee u32   mve - let k: u32 = match @ { 1 => 5, _ => 6 };
value_match_arm       u32   mve - let k: u32 = match n { 1 => @, _ => 2 };
value_if_then         u32   mve - let k: u32 = if c then @ else 2;
value_if_else         u32   mve - let k: u32 = if c then 2 else @;
fstring_hole          u32   mve - let t = f"{@}";
return                u32   ve  - return @;
index                 usize mve - let xs: [u32; 4] = [1, 2, 3, 4];\nlet k: u32 = xs[@];
subslice_start        usize mve - let xs: [u32; 4] = [1, 2, 3, 4];\nlet q: &[u32] = &xs[@..3];
index_base            arr   mve t let k: u32 = @[1];
if_condition          bool  mve - if @ {\n}
else_if_condition     bool  mve - if c {\n} else if @ {\n}
while_condition       bool  mve - while @ {\nbreak;\n}
value_if_condition    bool  mve - let k: u32 = if @ then 1 else 2;
and_left              bool  mve - let b: bool = @ && c;
and_right             bool  mve - let b: bool = c && @;
or_left               bool  mve - let b: bool = @ || c;
or_right              bool  mve - let b: bool = c || @;
guard                 bool  mve - match n { 1 if @ => {} _ => {} }
not                   bool  mve - let b: bool = !@;
receiver              bool  mve t let k: u32 = @.select(1, 2);
callee                fn    m   t let k: u32 = @(1);
try                   opt   m   t let k: u32 = @?;
"#;

/// The positions with an operand after them, one per line: name, type of the place, the
/// statements in which the later operand is the last use of the `&mut` (`m`) of the place read
/// (`@`), then after ` ;; ` the control, in which that use comes before the read.
const LATER: &str = r#"
arg          u32  let k: u32 = two(@, bump(m)); ;; let k: u32 = two(bump(m), @);
arg_of_three u32  let k: u32 = three(@, 2, bump(m)); ;; let k: u32 = three(bump(m), 2, @);
select_arg   u32  let k: u32 = c.select(@, bump(m)); ;; let k: u32 = c.select(bump(m), @);
struct       u32  let p = Pair.{ a: @, b: bump(m) }; ;; let p = Pair.{ a: bump(m), b: @ };
tuple        u32  let t: (u32, u32) = (@, bump(m)); ;; let t: (u32, u32) = (bump(m), @);
array        u32  let a: [u32; 2] = [@, bump(m)]; ;; let a: [u32; 2] = [bump(m), @];
binary       u32  let k: u32 = @ +% bump(m); ;; let k: u32 = bump(m) +% @;
compare      u32  let b: bool = @ == bump(m); ;; let b: bool = bump(m) == @;
range        u32  for i in @..bump(m) {\n} ;; for i in bump(m)..@ {\n}
compound     u32  @ +%= bump(m); ;; let j: u32 = bump(m);\n@ +%= j;
receiver     bool let k: u32 = @.select(flip(m), 2); ;; let j: u32 = flip(m);\nlet k: u32 = @.select(j, 2);
callee       fn   let k: u32 = @(swap_fn(m)); ;; let j: u32 = swap_fn(m);\nlet k: u32 = @(j);
"#;

/// The type of the place read: its name, two values of it, and, for hazard `v`, the struct
/// that holds one in field `f` beside a part that is not Copy, with the fn that takes the
/// struct.
#[derive(Clone, Copy)]
struct Ty {
    name: &'static str,
    v0: &'static str,
    v1: &'static str,
    holder: Option<(&'static str, &'static str)>,
}

fn ty(key: &str) -> Ty {
    let (name, v0, v1, holder) = match key {
        "bool" => ("bool", "true", "false", Some(("Hb", "eat_b"))),
        "u32" => ("u32", "1", "2", Some(("Hu", "eat_u"))),
        "usize" => ("usize", "0", "1", Some(("Hz", "eat_z"))),
        "arr" => ("[u32; 2]", "[1, 2]", "[3, 4]", Some(("Ha", "eat_a"))),
        "fn" => ("fn(u32) -> u32", "one", "one", None),
        "opt" => ("Option<u32>", "Option.Some(1)", "Option.None", None),
        _ => panic!("type {key}"),
    };
    Ty { name, v0, v1, holder }
}

/// One read position.
struct Pos {
    name: String,
    ty: Ty,
    hazards: String,
    tight: bool,
    stmt: String,
    /// The fn's return type, and the statement that returns after `stmt` (empty: `stmt`
    /// returns on every path).
    ret: Option<(&'static str, &'static str)>,
}

/// The first `n` words of `line` and the rest of it.
fn words(line: &str, n: usize) -> (Vec<&str>, &str) {
    let mut rest = line.trim();
    let mut out = Vec::new();
    for _ in 0..n {
        let (word, tail) = rest.split_once(' ').unwrap_or_else(|| panic!("row `{line}`"));
        out.push(word);
        rest = tail.trim_start();
    }
    (out, rest)
}

fn positions() -> Vec<Pos> {
    let mut out = Vec::new();
    for line in POSITIONS.lines().filter(|l| !l.trim().is_empty()) {
        let (w, stmt) = words(line, 4);
        let ret = match w[0] {
            "return" => Some(("u32", "")),
            "try" => Some(("Option<u32>", "return Option.Some(k);")),
            _ => None,
        };
        let (name, hazards) = (w[0].to_string(), w[2].to_string());
        let stmt = stmt.replace("\\n", "\n");
        out.push(Pos { name, ty: ty(w[1]), hazards, tight: w[3] == "t", stmt, ret });
    }
    out
}

/// A position with an operand after it: the rejected statements and the control.
struct Later {
    name: String,
    ty: Ty,
    bad: String,
    ok: String,
}

fn laters() -> Vec<Later> {
    let mut out = Vec::new();
    for line in LATER.lines().filter(|l| !l.trim().is_empty()) {
        let (w, stmts) = words(line, 2);
        let (bad, ok) = stmts.split_once(" ;; ").unwrap_or_else(|| panic!("row `{line}`"));
        let (bad, ok) = (bad.replace("\\n", "\n"), ok.replace("\\n", "\n"));
        out.push(Later { name: w[0].to_string(), ty: ty(w[1]), bad, ok });
    }
    out
}

/// The lines of `stmt` with `place` for `@`; the line of `@` is marked with `want`.
fn stmt_lines(stmt: &str, place: &str, want: Option<&str>) -> Vec<String> {
    assert_eq!(stmt.matches('@').count(), 1, "{stmt}");
    let mut out = Vec::new();
    for l in stmt.lines() {
        let text = l.replace('@', place);
        match want {
            Some(code) if l.contains('@') => out.push(format!("    {text} // want {code}")),
            _ => out.push(format!("    {text}")),
        }
    }
    out
}

/// A fn `name` with body lines `body`, returning as `ret` says.
fn func(name: &str, ret: Option<(&str, &str)>, body: Vec<String>) -> String {
    let sig = match ret {
        Some((t, _)) => format!("fn {name}(c: bool, n: u32) -> {t} {{"),
        None => format!("fn {name}(c: bool, n: u32) {{"),
    };
    let mut out = vec![sig];
    out.extend(body);
    let tail = ret.map_or("", |r| r.1);
    if !tail.is_empty() {
        out.push(format!("    {tail}"));
    }
    out.push("}".to_string());
    out.push(String::new());
    out.join("\n")
}

/// The local `x` of type `t` with a `&mut` (`m`) written through.
fn mut_setup(t: Ty) -> Vec<String> {
    let decl = format!("    let mut x: {} = {};", t.name, t.v0);
    let write = format!("    *m = {};", t.v1);
    vec![decl, "    let m = &mut x;".to_string(), write]
}

/// The fns of position `p`: per hazard the rejected one, then its control.
fn position_fns(p: &Pos) -> String {
    let t = p.ty;
    let mut out = String::new();
    if p.hazards.contains('m') {
        for bad in [true, false] {
            let mut b = mut_setup(t);
            b.extend(stmt_lines(&p.stmt, "x", bad.then_some("E0501")));
            if bad {
                b.push(format!("    *m = {};", t.v0));
            }
            out += &func(if bad { "mut_bad" } else { "mut_ok" }, p.ret, b);
        }
    }
    if p.hazards.contains('v') {
        let (holder, eat) = t.holder.unwrap_or_else(|| panic!("{}: no holder", p.name));
        for bad in [true, false] {
            let mut b = vec![format!("    let s = {holder}.{{ f: {}, d: D.{{ k: 0 }} }};", t.v0)];
            if bad {
                b.push(format!("    {eat}(s);"));
            }
            b.extend(stmt_lines(&p.stmt, "s.f", bad.then_some("E0502")));
            out += &func(if bad { "moved_bad" } else { "moved_ok" }, p.ret, b);
        }
    }
    if p.hazards.contains('e') {
        let place = match (p.name.as_str(), p.tight) {
            ("fstring_hole", _) => "r",
            (_, true) => "(*r)",
            (_, false) => "*r",
        };
        for bad in [true, false] {
            let zero = format!("    let zero: {} = {};", t.name, t.v0);
            let other = format!("    let other: {} = {};", t.name, t.v1);
            let r = format!("    let mut r: &{} = &zero;", t.name);
            let mut b = vec![zero, other, r, "    {".to_string()];
            if bad {
                b.push(format!("        let y: {} = {};", t.name, t.v1));
                b.push("        r = &y;".to_string());
                b.push("    } // want E0501".to_string());
            } else {
                b.push("        r = &other;".to_string());
                b.push("    }".to_string());
            }
            b.extend(stmt_lines(&p.stmt, place, None));
            out += &func(if bad { "ended_bad" } else { "ended_ok" }, p.ret, b);
        }
    }
    out
}

/// The fns of `l`: the rejected one, then its control.
fn later_fns(l: &Later) -> String {
    let mut out = String::new();
    for bad in [true, false] {
        let mut b = mut_setup(l.ty);
        let stmt = if bad { &l.bad } else { &l.ok };
        b.extend(stmt_lines(stmt, "x", bad.then_some("E0501")));
        out += &func(if bad { "later_bad" } else { "later_ok" }, None, b);
    }
    out
}

/// The (line, code) pairs the `// want` marks of `src` ask for.
fn wanted(src: &str) -> Vec<(u32, String)> {
    let mut out = Vec::new();
    for (i, l) in src.lines().enumerate() {
        if let Some((_, code)) = l.split_once("// want ") {
            out.push((i as u32 + 1, code.trim().to_string()));
        }
    }
    out
}

/// Checks program `name` (`fns` after the prelude): `Some(why)` unless its diagnostics are the
/// wanted ones.
fn verdict(name: &str, fns: &str) -> Option<String> {
    let src = format!("{PRELUDE}\n{fns}");
    let file = format!("{name}.stv");
    let path = tmp().join(&file);
    std::fs::write(&path, &src).unwrap();
    let out = check(&path);
    let mut got: Vec<(u32, String)> = Vec::new();
    let mut texts: Vec<String> = Vec::new();
    for d in &out.diagnostics {
        let loc = d.primary().and_then(|s| out.files().locate(s).ok());
        let line = match loc {
            Some(l) if l.path.ends_with(file.as_str()) => l.line,
            _ => 0,
        };
        got.push((line, d.code().to_string()));
        texts.push(format!("    line {line}: {} {}", d.code(), d.message()));
    }
    got.sort();
    let mut want = wanted(&src);
    want.sort();
    if got == want && out.failure.is_none() {
        return None;
    }
    let at = path.display();
    let texts = texts.join("\n");
    let failure = format!("{:?}", out.failure);
    Some(format!("{name} ({at}):\n  want {want:?}\n  got  {got:?}\n{texts}\n  failure: {failure}"))
}

#[test]
fn every_read_position_is_an_access() {
    let (ps, ls) = (positions(), laters());
    let mut bad = Vec::new();
    for p in &ps {
        bad.extend(verdict(&format!("pos_{}", p.name), &position_fns(p)));
    }
    for l in &ls {
        bad.extend(verdict(&format!("later_{}", l.name), &later_fns(l)));
    }
    let n = ps.len() + ls.len();
    eprintln!("{} positions, {} with a later operand", ps.len(), ls.len());
    assert!(bad.is_empty(), "{} of {n} programs:\n{}", bad.len(), bad.join("\n"));
    assert_eq!(stave_borrow::diagnostic_build_failures(), 0);
}

/// Every row gives one rejected fn per hazard it names, and no two rows share a name.
#[test]
fn the_matrix_is_whole() {
    let (ps, ls) = (positions(), laters());
    assert!(ps.len() >= 50 && ls.len() >= 12, "{} positions, {} later", ps.len(), ls.len());
    let mut names: Vec<&str> = ps.iter().map(|p| p.name.as_str()).collect();
    names.sort_unstable();
    names.dedup();
    assert_eq!(names.len(), ps.len(), "two positions share a name");
    for p in &ps {
        let known = p.hazards.chars().all(|h| "mve".contains(h));
        assert!(known && !p.hazards.is_empty(), "{}", p.name);
        assert_eq!(wanted(&position_fns(p)).len(), p.hazards.len(), "{}", p.name);
    }
    for l in &ls {
        assert_eq!(wanted(&later_fns(l)).len(), 1, "{}", l.name);
    }
}

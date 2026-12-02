//! `Builder::may_write` holds resolved place prefixes across f-strings (`FmtLit`) and
//! user-defined operators (`Target::Op`), while built-in primitive operators stay read-only.

use std::path::Path;

use stave_borrow::Options;
use stave_sema::{Config, Program};

fn check_src(name: &str, src: &str) -> Vec<String> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("may_write_holds").join(name);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stave.toml"), "name = \"main\"\nkind = \"bin\"\n").unwrap();
    std::fs::write(dir.join("src/main.stv"), src).unwrap();
    let c = Config::new(&dir).with_shipped(repo.join("std"), repo.join("runtime"));
    let p = Program::load(&c);
    let tc = stave_sema::check(&p);
    let mut codes: Vec<String> = tc.all_diagnostics(&p).iter().map(|d| d.code().to_string()).collect();
    if codes.is_empty() {
        let bc = stave_borrow::check(&p, &tc, Options::default());
        assert!(bc.internal.is_empty(), "{:?}", bc.internal);
        assert!(bc.unsupported.is_empty(), "{:?}", bc.unsupported);
        codes.extend(bc.diagnostics.iter().map(|d| d.code().to_string()));
    }
    codes
}

#[test]
fn fstring_rhs_holds_lhs_vec_against_closure_mutation() {
    let codes = check_src(
        "fstring",
        "import std.string;
import std.vec;

view struct Evil { f: fn() }

impl Display for Evil {
    fn fmt<W: Write>(&self, w: &mut W) {
        let f = self.f;
        f();
        w.write_str(\"x\");
    }
}

fn main() {
    let mut v = vec.Vec::<string.String>.new();
    v.push(string.String.new());
    let e = Evil.{ f: fn() { v.clear(); } };
    v[0] = f\"{e}\";
}
",
    );
    assert_eq!(codes, vec!["E0501"]);
}

#[test]
fn overloaded_operator_rhs_and_index_hold_vec_against_closure_mutation() {
    let codes = check_src(
        "op",
        "import std.vec;

view struct Evil { f: fn(), idx: usize }

impl Copy for Evil {}

fn nop() {}

impl Add for Evil {
    fn add(self, rhs: Self) -> Self {
        let f = self.f;
        f();
        return Evil.{ f: nop, idx: rhs.idx };
    }
}

impl Neg for Evil {
    fn neg(self) -> Self {
        let f = self.f;
        f();
        return Evil.{ f: nop, idx: self.idx };
    }
}

fn add_rhs() {
    let mut v = vec.Vec::<Evil>.new();
    let base = Evil.{ f: fn() {}, idx: 0usize };
    v.push(base);
    let e = Evil.{ f: fn() { v.clear(); }, idx: 0usize };
    v[0] = e + e;
}

fn neg_rhs() {
    let mut v = vec.Vec::<Evil>.new();
    let base = Evil.{ f: fn() {}, idx: 0usize };
    v.push(base);
    let e = Evil.{ f: fn() { v.clear(); }, idx: 0usize };
    v[0] = -e;
}

fn generic_op<T: view + Add + Copy>(v: &mut vec.Vec<T>, x: T) {
    v[0] = x + x;
}

fn generic_caller() {
    let mut v = vec.Vec::<Evil>.new();
    let base = Evil.{ f: fn() {}, idx: 0usize };
    v.push(base);
    let e = Evil.{ f: fn() { v.clear(); }, idx: 0usize };
    generic_op(&mut v, e);
}

fn main() {}
",
    );
    assert_eq!(codes, vec!["E0501", "E0501", "E0501"]);
}

#[test]
fn primitive_operators_still_compile_cleanly() {
    let codes = check_src(
        "prim",
        "import std.vec;

fn prim_ops(v: &mut vec.Vec<u32>, xs: &mut [i32]) {
    v[0] = v[1] + 1u32;
    xs[0] = -xs[1] + (xs[2] * 3i32);
}

fn main() {}
",
    );
    assert!(codes.is_empty(), "{codes:?}");
}

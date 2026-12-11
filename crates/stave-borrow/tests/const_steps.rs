//! A constant that a step of a chain takes (a field, index, method, `?`, or fn-value call step)
//! is a temporary of its own type, named in the drop schedule by the text before the step: the
//! key the lowering gives the same receiver. The value the step makes is another temporary, of
//! the step's type, with a key of its own.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use stave_borrow::Options;
use stave_sema::{Config, DeclId, DeclKind, Program};

const SRC: &str = "struct D { id: u32 }
impl Drop for D { fn drop(&mut self) {} }
struct P { a: u32 }
impl Copy for P {}
impl P { fn mk_d(&self) -> D { return D.{ id: self.a }; } }
struct W { inner: P, ps: [P; 2] }
trait Pk { fn pk(&self) -> u32; }
impl Pk for usize { fn pk(&self) -> u32 { return 1; } }

const KP: P = P.{ a: 1 };
const KW: W = W.{ inner: P.{ a: 2 }, ps: [P.{ a: 3 }, P.{ a: 4 }] };
const KO: Option<u32> = Option.Some(5);

fn inc(x: u32) -> u32 { return x + 1; }
struct Math {}
impl Math { fn triple(x: u32) -> u32 { return x * 3; } }
type MathAlias = Math;
enum BoxOpt<T> { Empty, One(T) }
impl<T> BoxOpt<T> { fn mk_d(&self) -> D { return D.{ id: 9 }; } }
type CopyBoxOpt = BoxOpt<P>;
type DropBoxOpt = BoxOpt<D>;
struct Pair { a: D, b: u32 }
type PairAlias = Pair;
trait Twice { fn twice(&self, x: u32) -> u32; }
impl Twice for fn(u32) -> u32 { fn twice(&self, x: u32) -> u32 { let f = *self; return f(f(x)); } }

fn method() -> u32 { let d = KP.mk_d(); return d.id; }
fn field() -> u32 { let d = KW.inner.mk_d(); return d.id; }
fn index() -> u32 { let d = KW.ps[1].mk_d(); return d.id; }
fn query() -> u32 { return size_of::<u64>().pk(); }
fn try_step() -> Option<u32> { let x = KO?; return Option.Some(x); }
fn fn_value() -> u32 { return (inc)(1); }
fn fn_item_method() -> u32 { return inc.twice(1); }
fn alias_assoc_value() -> fn(u32) -> u32 { let f = MathAlias.triple; return f; }
fn alias_assoc_method() -> u32 { return MathAlias.triple.twice(2); }
fn alias_variant_value() -> BoxOpt<D> { let x = DropBoxOpt.Empty; return x; }
fn alias_variant_method() -> u32 { let d = CopyBoxOpt.Empty.mk_d(); return d.id; }
fn alias_drop_variant_method() -> u32 { let d = DropBoxOpt.Empty.mk_d(); return d.id; }
fn alias_pat_match(p: Pair) -> u32 {
    let PairAlias.{ a, b } = p;
    let c = CopyBoxOpt.One(P.{ a: a.id + b });
    return match c {
        CopyBoxOpt.Empty => 0,
        CopyBoxOpt.One(v) => v.a,
    };
}

fn main() -> i32 { return 0; }
";

fn load() -> Program {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("const_steps");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stave.toml"), "name = \"main\"\nkind = \"bin\"\n").unwrap();
    std::fs::write(dir.join("src/main.stv"), SRC).unwrap();
    let c = Config::new(&dir).with_shipped(repo.join("std"), repo.join("runtime"));
    Program::load(&c)
}

fn root_fn(p: &Program, name: &str) -> DeclId {
    (0..p.decls.len() as u32)
        .map(DeclId)
        .find(|&d| {
            p.decl(d).is_some_and(|x| {
                x.kind == DeclKind::Fn
                    && p.strings.get(x.name) == name
                    && p.module(x.module).is_some_and(|m| p.packages[m.package.idx()].is_root)
            })
        })
        .expect(name)
}

/// A body's temporaries from its `mir` dump, in order: (type text, statement, key).
fn temps(text: &str) -> Vec<(String, String, String)> {
    let mut tys: BTreeMap<&str, String> = BTreeMap::new();
    let mut out = Vec::new();
    for l in text.lines() {
        let w: Vec<&str> = l.split(' ').collect();
        if w.len() > 1 && w[0].starts_with('t') && w[0][1..].parse::<u32>().is_ok() {
            tys.insert(w[0], w[1..].join(" "));
        } else if w.len() >= 8 && w[0] == "local" && w[2] == "temp" {
            let ty = tys.get(w[4]).cloned().unwrap_or_default();
            out.push((ty, w[5].to_string(), w[7].to_string()));
        }
    }
    out
}

#[test]
fn a_constant_a_step_takes_has_its_own_type_and_key() {
    let p = load();
    let tc = stave_sema::check(&p);
    let d = tc.all_diagnostics(&p);
    assert!(d.is_empty(), "{}", stave_diag::emit_human(&d, &p.source_map).unwrap_or_default());
    let bc = stave_borrow::check(&p, &tc, Options { mir: true, ..Options::default() });
    assert!(bc.internal.is_empty(), "{:?}", bc.internal);
    assert!(bc.unsupported.is_empty(), "{:?}", bc.unsupported);
    let mir: BTreeMap<DeclId, String> = bc.mir.expect("mir dump").into_iter().collect();
    // (fn, the type of the constant's temporary, the type of the step's value)
    let cases = [
        ("method", "adt", "adt"),
        ("field", "adt", "adt"),
        ("index", "adt", "adt"),
        ("query", "int u size", "int u 32"),
        ("try_step", "adt", "int u 32"),
        ("fn_value", "fntype", "int u 32"),
        ("fn_item_method", "fntype", "int u 32"),
        ("alias_assoc_method", "fntype", "int u 32"),
        ("alias_variant_method", "adt", "adt"),
        ("alias_drop_variant_method", "adt", "adt"),
    ];
    for name in ["alias_assoc_value", "alias_variant_value", "alias_pat_match"] {
        let v_mir = &mir[&root_fn(&p, name)];
        assert!(v_mir.contains(" ok"), "{name} should lower cleanly:\n{v_mir}");
    }
    for (name, recv, made) in cases {
        let text = &mir[&root_fn(&p, name)];
        let ts = temps(text);
        let (rty, rstmt, rkey) =
            ts.first().cloned().unwrap_or_else(|| panic!("{name}: no temporary\n{text}"));
        assert!(rty.starts_with(recv), "{name}: the constant's temporary has type {rty}\n{text}");
        let step = ts.iter().find(|t| t.1 == rstmt && t.2 != "-" && t.2 != rkey && t.0.starts_with(made));
        assert!(step.is_some(), "{name}: no value of the step's type with a key of its own\n{text}");
        if recv == made {
            // a method of P making a D: the two `adt` types differ
            assert_ne!(Some(&rty), step.map(|t| &t.0), "{name}: the constant typed as its chain\n{text}");
        }
        // the operand `?` holds shares its payload's key: it is moved out on both paths (or is
        // Copy), so it has no row in the drop schedule
        let mut seen = BTreeSet::new();
        for (_, stmt, key) in &ts {
            if key != "-" && name != "try_step" {
                assert!(seen.insert((stmt.clone(), key.clone())), "{name}: two values keyed {key}\n{text}");
            }
        }
    }
}

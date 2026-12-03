//! The borrow CFG builder fails closed: a body whose typed form lacks what a step of its code
//! needs is internal (the run fails), never checked and found fine. A name the builder made no
//! place for is such a gap, never a constant. Constants, whose places have the type the type
//! checker gave them, stay accepted.

use std::path::Path;

use stave_borrow::Options;
use stave_sema::sigs::{DeclSig, ParamOrigin};
use stave_sema::types::ids;
use stave_sema::{BindingRef, Config, DeclId, DeclKind, Program, Res, Target, Typeck, TypedBody};

/// `through_const` reads a field through a binding of a pattern over a field of a const;
/// `moved` and `hole` read locals (`hole` in an f-string); `module_hole` names a const of another
/// module in an f-string; `joined` reaches its fixpoint in its second round.
const SRC: &str = "import std.fmt;

struct Inner { x: u32 }
struct Limits { inner: Inner }
struct Settings { limits: Limits }
view struct Box { r: &u32 }

impl Box {
    fn get(&self) -> &u32 from self { return self.r; }
    fn put(&mut self from v, v: &u32) { self.r = v; }
}

const NAME: &str = \"stave\";
const SETTINGS: Settings = Settings.{ limits: Limits.{ inner: Inner.{ x: 4 } } };

fn field(p: &Inner) -> u32 { return p.x; }

fn element(xs: &[u32]) -> u32 { return xs[0]; }

fn ret_ref() -> &str { return \"ok\"; }

fn call_id(x: u32) -> u32 { return x; }

fn direct_caller(x: u32) -> u32 { return call_id(x); }

fn method_caller(b: &Box) -> u32 { return *b.get(); }

fn fn_val_caller(f: fn(u32) -> u32, x: u32) -> u32 { return f(x); }

fn store_fn(b: &mut Box from v, v: &u32) { b.r = v; }

fn store_caller(b: &mut Box from v, v: &u32) { store_fn(b, v); }

fn try_opt(o: Option<u32>) -> Option<u32> {
    let v = o?;
    return Option.Some(v);
}

fn constants() -> usize { return \"abc\".len() + NAME.len(); }

fn through_const() -> u32 {
    let mut n = 0u32;
    match &SETTINGS.limits {
        Limits.{ inner } => { n = inner.x; }
    }
    return n;
}

fn moved(s: Inner) -> u32 {
    let t = s;
    return t.x;
}

fn hole(s: Inner) -> usize {
    let v = s.x;
    let m = f\"{v}\";
    return m.len();
}

fn module_hole() -> usize {
    let m = f\"{fmt.TEXT_CAP}\";
    return m.len();
}

fn joined(a: &u32, b: &u32, k: bool) -> u32 {
    let mut r = a;
    if k {
        r = b;
    }
    return *r;
}

fn main() -> i32 { return 0; }
";

fn load() -> (Program, Typeck) {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("fail_closed");
    // A load maps the source file, and the tests run in parallel: a write under another test's
    // map truncates it. The package is written once, before any load.
    static WRITTEN: std::sync::Once = std::sync::Once::new();
    WRITTEN.call_once(|| {
        std::fs::create_dir_all(dir.join("src")).unwrap();
        std::fs::write(dir.join("stave.toml"), "name = \"main\"\nkind = \"bin\"\n").unwrap();
        std::fs::write(dir.join("src/main.stv"), SRC).unwrap();
    });
    let c = Config::new(&dir).with_shipped(repo.join("std"), repo.join("runtime"));
    let p = Program::load(&c);
    let tc = stave_sema::check(&p);
    let d = tc.all_diagnostics(&p);
    assert!(d.is_empty(), "{}", stave_diag::emit_human(&d, &p.source_map).unwrap_or_default());
    (p, tc)
}

/// The root package's method `name`.
fn root_method(p: &Program, name: &str) -> DeclId {
    (0..p.decls.len() as u32)
        .map(DeclId)
        .find(|&d| {
            p.decl(d).is_some_and(|x| {
                x.kind == DeclKind::Method
                    && p.strings.get(x.name) == name
                    && p.module(x.module).is_some_and(|m| p.packages[m.package.idx()].is_root)
            })
        })
        .expect(name)
}

/// The root package's fn `name`.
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

/// A change to a typed body that makes it disagree with its code.
type Damage = fn(&mut TypedBody);

#[test]
fn a_body_that_disagrees_with_its_code_is_internal() {
    let (p, mut tc) = load();
    let bc = stave_borrow::check(&p, &tc, Options::default());
    assert!(bc.internal.is_empty(), "{:?}", bc.internal);
    assert!(bc.unsupported.is_empty(), "{:?}", bc.unsupported);
    assert!(bc.diagnostics.is_empty(), "{:?}", bc.diagnostics);

    let cases: [(&str, Damage, &str); 4] = [
        (
            "field",
            |b| b.targets.retain(|(_, t)| !matches!(t, Target::Field { .. })),
            "a field step without a target",
        ),
        (
            "element",
            |b| b.targets.retain(|(_, t)| !matches!(t, Target::Index { .. })),
            "an index step without a target",
        ),
        (
            "field",
            |b| {
                for (_, t) in &mut b.targets {
                    if let Target::Field { derefs, .. } = t {
                        *derefs = 2;
                    }
                }
            },
            "an auto-deref of a value that is not a reference",
        ),
        // the first node of a body is a leaf: it has no block
        ("element", |b| b.node = b.lo, "a fn body without a block"),
    ];
    for (name, damage, why) in cases {
        let d = root_fn(&p, name);
        let i = tc.bodies.iter().position(|b| b.decl == d).expect(name);
        let (targets, node) = (tc.bodies[i].targets.clone(), tc.bodies[i].node);
        damage(&mut tc.bodies[i]);
        let bc = stave_borrow::check(&p, &tc, Options::default());
        assert_eq!(bc.internal, [(d, why)], "{name}: {why}");
        tc.bodies[i].targets = targets;
        tc.bodies[i].node = node;
    }
}

/// A use of a local the builder bound no place for (its resolution names a node that binds
/// nothing) is internal: the local is not taken for a constant, in a path or an f-string hole.
#[test]
fn a_local_without_a_place_is_internal() {
    let (mut p, tc) = load();
    let cases: [(&str, bool, &str); 2] = [
        ("moved", false, "a local the builder made no place for"),
        ("hole", true, "an f-string hole the builder made no place for"),
    ];
    for (name, in_fmt, why) in cases {
        let d = root_fn(&p, name);
        let item = p.decl(d).expect(name).item.idx();
        let saved = p.res[item].uses.clone();
        let mut hit = false;
        for u in &mut p.res[item].uses {
            if matches!(u.res, Res::Local(_)) && u.in_fmt == in_fmt {
                u.res = Res::Local(BindingRef { node: u.node });
                hit = true;
            }
        }
        assert!(hit, "{name}: no local use");
        let bc = stave_borrow::check(&p, &tc, Options::default());
        assert_eq!(bc.internal, [(d, why)], "{name}: {why}");
        p.res[item].uses = saved;
    }
    let bc = stave_borrow::check(&p, &tc, Options::default());
    assert!(bc.internal.is_empty(), "{:?}", bc.internal);
}

/// A use of a local that the resolver recorded no resolution for (the use is missing) is
/// internal, in a path or an f-string hole: the name is not taken for a constant.
#[test]
fn a_name_without_a_resolution_is_internal() {
    let (mut p, tc) = load();
    let cases: [(&str, bool, &str); 2] = [
        ("moved", false, "a name with no resolution, or a type-relative path, as a value"),
        ("hole", true, "an f-string hole with no resolution"),
    ];
    for (name, in_fmt, why) in cases {
        let d = root_fn(&p, name);
        let item = p.decl(d).expect(name).item.idx();
        let saved = p.res[item].uses.clone();
        p.res[item].uses.retain(|u| !(matches!(u.res, Res::Local(_)) && u.in_fmt == in_fmt));
        assert_ne!(p.res[item].uses.len(), saved.len(), "{name}: no local use");
        let bc = stave_borrow::check(&p, &tc, Options::default());
        assert_eq!(bc.internal, [(d, why)], "{name}: {why}");
        p.res[item].uses = saved;
    }
}

/// A hole that names a const through its module reads no local: the item is the segment past
/// the modules, and the body is checked.
#[test]
fn a_hole_naming_a_const_through_its_module_is_checked() {
    let (p, tc) = load();
    let d = root_fn(&p, "module_hole");
    let bc = stave_borrow::check(&p, &tc, Options::default());
    assert!(!bc.internal.iter().any(|(at, _)| *at == d), "{:?}", bc.internal);
}

/// A body whose origin sets reach no fixpoint within the round bound is internal, never checked
/// with the sets of its last round: `joined` still changes an entry state in its first round.
#[test]
fn no_fixpoint_within_the_round_bound_is_internal() {
    let (p, tc) = load();
    let d = root_fn(&p, "joined");
    let bc = stave_borrow::check(&p, &tc, Options { max_rounds: Some(1), ..Options::default() });
    assert!(bc.internal.contains(&(d, stave_borrow::NO_FIXPOINT)), "{:?}", bc.internal);
    let bc = stave_borrow::check(&p, &tc, Options { max_rounds: Some(2), ..Options::default() });
    assert!(bc.internal.iter().all(|x| x.0 != d), "{:?}", bc.internal);
    let bc = stave_borrow::check(&p, &tc, Options::default());
    assert!(bc.internal.is_empty(), "{:?}", bc.internal);
}

#[test]
fn missing_or_unexpected_call_targets_signatures_and_ret_span_fail_closed() {
    let (p, mut tc) = load();
    let d_field = root_fn(&p, "field");
    let d_ret_ref = root_fn(&p, "ret_ref");
    let d_call_id = root_fn(&p, "call_id");
    let d_direct = root_fn(&p, "direct_caller");
    let d_get = root_method(&p, "get");
    let d_method = root_fn(&p, "method_caller");
    let d_fn_val = root_fn(&p, "fn_val_caller");
    let d_store_fn = root_fn(&p, "store_fn");
    let d_store_caller = root_fn(&p, "store_caller");
    let d_try = root_fn(&p, "try_opt");

    // Missing Target::Fn on `call_id(x)`
    {
        let i = tc.bodies.iter().position(|b| b.decl == d_direct).unwrap();
        let saved = tc.bodies[i].targets.clone();
        tc.bodies[i].targets.retain(|(_, t)| !matches!(t, Target::Fn { .. }));
        let bc = stave_borrow::check(&p, &tc, Options::default());
        assert_eq!(bc.internal, [(d_direct, "a call without a target")]);
        tc.bodies[i].targets = saved;
    }

    // Unexpected Target on `call_id(x)`
    {
        let i = tc.bodies.iter().position(|b| b.decl == d_direct).unwrap();
        let saved = tc.bodies[i].targets.clone();
        for (_, t) in &mut tc.bodies[i].targets {
            if matches!(t, Target::Fn { .. }) {
                *t = Target::Global { decl: d_field };
            }
        }
        let bc = stave_borrow::check(&p, &tc, Options::default());
        assert_eq!(bc.internal, [(d_direct, "a call with an unexpected target")]);
        tc.bodies[i].targets = saved;
    }

    // Missing fn_sig in `direct_call`
    {
        let saved = tc.sigs.decls[d_call_id.idx()].clone();
        tc.sigs.decls[d_call_id.idx()] = DeclSig::None;
        let bc = stave_borrow::check(&p, &tc, Options::default());
        assert!(bc.internal.contains(&(d_direct, "a call to a fn without a signature")), "{:?}", bc.internal);
        tc.sigs.decls[d_call_id.idx()] = saved;
    }

    // Out-of-range param index in `sig_stores`
    {
        let saved = tc.sigs.decls[d_store_fn.idx()].clone();
        if let DeclSig::Fn(sig) = &mut tc.sigs.decls[d_store_fn.idx()] {
            sig.param_origins.push(ParamOrigin { target: 99, source: 0, copy: false });
        }
        let bc = stave_borrow::check(&p, &tc, Options::default());
        assert_eq!(bc.internal, [(d_store_caller, "a call store whose parameter index is out of range")]);
        tc.sigs.decls[d_store_fn.idx()] = saved;
    }

    // Missing Target::Method on `b.get()`
    {
        let i = tc.bodies.iter().position(|b| b.decl == d_method).unwrap();
        let saved = tc.bodies[i].targets.clone();
        tc.bodies[i].targets.retain(|(_, t)| !matches!(t, Target::Method { .. }));
        let bc = stave_borrow::check(&p, &tc, Options::default());
        assert_eq!(bc.internal, [(d_method, "a method call without a target")]);
        tc.bodies[i].targets = saved;
    }

    // Unexpected Target on `b.get()`
    {
        let i = tc.bodies.iter().position(|b| b.decl == d_method).unwrap();
        let saved = tc.bodies[i].targets.clone();
        for (_, t) in &mut tc.bodies[i].targets {
            if matches!(t, Target::Method { .. }) {
                *t = Target::Field { decl: d_field, index: 0, derefs: 0 };
            }
        }
        let bc = stave_borrow::check(&p, &tc, Options::default());
        assert_eq!(bc.internal, [(d_method, "a method call with an unexpected target")]);
        tc.bodies[i].targets = saved;
    }

    // Missing method signature in `method_call`
    {
        let saved = tc.sigs.decls[d_get.idx()].clone();
        tc.sigs.decls[d_get.idx()] = DeclSig::None;
        let bc = stave_borrow::check(&p, &tc, Options::default());
        assert!(bc.internal.contains(&(d_method, "a method call without a signature")), "{:?}", bc.internal);
        tc.sigs.decls[d_get.idx()] = saved;
    }

    // Non-fn local type at `Target::FnValue`
    {
        let saved = tc.sigs.decls[d_fn_val.idx()].clone();
        if let DeclSig::Fn(sig) = &mut tc.sigs.decls[d_fn_val.idx()] {
            sig.params[0] = ids::U32;
        }
        let bc = stave_borrow::check(&p, &tc, Options::default());
        assert!(
            bc.internal.contains(&(d_fn_val, "a call through a value of non-fn type")),
            "{:?}",
            bc.internal
        );
        tc.sigs.decls[d_fn_val.idx()] = saved;
    }

    // Ref-like return missing both `from` clause and `ret_span` (`RetCheck`)
    {
        let saved = tc.sigs.decls[d_ret_ref.idx()].clone();
        if let DeclSig::Fn(sig) = &mut tc.sigs.decls[d_ret_ref.idx()] {
            sig.ret_span = None;
        }
        let bc = stave_borrow::check(&p, &tc, Options::default());
        assert_eq!(bc.internal, [(d_ret_ref, "a ref-like return without a span")]);
        tc.sigs.decls[d_ret_ref.idx()] = saved;
    }

    // Unknown `?` ADT type
    {
        let saved_opt = tc.sigs.lang.option;
        tc.sigs.lang.option = DeclId::NONE;
        let bc = stave_borrow::check(&p, &tc, Options::default());
        assert!(
            bc.internal.contains(&(d_try, "`?` over a type that is neither `Option` nor `Result`")),
            "{:?}",
            bc.internal
        );
        tc.sigs.lang.option = saved_opt;
    }
}

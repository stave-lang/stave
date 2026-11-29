//! The borrow CFG builder fails closed: a body whose typed form lacks what a step of its code
//! needs is internal (the run fails), never checked and found fine. Constants, whose places the
//! builder types by their chain, stay accepted.

use std::path::Path;

use stave_borrow::Options;
use stave_sema::{Config, DeclId, DeclKind, Program, Target, Typeck, TypedBody};

/// `through_const` reads a field through a binding of a pattern over a field of a const.
const SRC: &str = "struct Inner { x: u32 }
struct Limits { inner: Inner }
struct Settings { limits: Limits }

const NAME: &str = \"stave\";
const SETTINGS: Settings = Settings.{ limits: Limits.{ inner: Inner.{ x: 4 } } };

fn field(p: &Inner) -> u32 { return p.x; }

fn element(xs: &[u32]) -> u32 { return xs[0]; }

fn constants() -> usize { return \"abc\".len() + NAME.len(); }

fn through_const() -> u32 {
    let mut n = 0u32;
    match &SETTINGS.limits {
        Limits.{ inner } => { n = inner.x; }
    }
    return n;
}

fn main() -> i32 { return 0; }
";

fn load() -> (Program, Typeck) {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("fail_closed");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stave.toml"), "name = \"main\"\nkind = \"bin\"\n").unwrap();
    std::fs::write(dir.join("src/main.stv"), SRC).unwrap();
    let c = Config::new(&dir).with_shipped(repo.join("std"), repo.join("runtime"));
    let p = Program::load(&c);
    let tc = stave_sema::check(&p);
    let d = tc.all_diagnostics(&p);
    assert!(d.is_empty(), "{}", stave_diag::emit_human(&d, &p.source_map).unwrap_or_default());
    (p, tc)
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

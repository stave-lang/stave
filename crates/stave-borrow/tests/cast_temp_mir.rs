//! Casting a fresh temporary `&mut T` to a raw pointer consumes the temporary directly instead
//! of creating a `mut,cast` reborrow loan on it.

use std::collections::BTreeMap;
use std::path::Path;

use stave_borrow::Options;
use stave_sema::{Config, DeclId, DeclKind, Program};

const SRC: &str = "fn id_mut(m: &mut u32) -> &mut u32 from m { return m; }
fn cast_fresh_temp(x: &mut u32) -> *const u32 { return id_mut(x) as *const u32; }
fn cast_writable(m: &mut u32) -> *const u32 { return m as *const u32; }
fn main() -> i32 { return 0; }
";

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

#[test]
fn fresh_temp_cast_has_no_cast_loan() {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("cast_temp_mir");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stave.toml"), "name = \"main\"\nkind = \"bin\"\n").unwrap();
    std::fs::write(dir.join("src/main.stv"), SRC).unwrap();
    let p = Program::load(&Config::new(&dir).with_shipped(repo.join("std"), repo.join("runtime")));
    let tc = stave_sema::check(&p);
    let bc = stave_borrow::check(&p, &tc, Options { mir: true, ..Options::default() });
    let mir: BTreeMap<DeclId, String> = bc.mir.expect("mir dump").into_iter().collect();
    let fresh = &mir[&root_fn(&p, "cast_fresh_temp")];
    assert!(!fresh.contains("mut,cast"), "fresh temp cast should not emit mut,cast:\n{fresh}");
    let writable = &mir[&root_fn(&p, "cast_writable")];
    assert!(writable.contains("mut,cast"), "writable place cast should emit mut,cast:\n{writable}");
}

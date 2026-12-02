//! A returned `MutexGuard` stays held in the return slot across `exit_path` drops and `scope`
//! joins (`return guard;` and `Result.Err(guard)?`, with and without `ensures`), while its own
//! local slot is not dropped at the return.

use std::path::Path;

use stave_borrow::Options;
use stave_sema::{Config, Program};

fn rank_codes(name: &str, src: &str) -> Vec<String> {
    let repo = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("returned_locks").join(name);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(dir.join("stave.toml"), "name = \"main\"\nkind = \"bin\"\n").unwrap();
    std::fs::write(dir.join("src/main.stv"), src).unwrap();
    let c = Config::new(&dir).with_shipped(repo.join("std"), repo.join("runtime"));
    let p = Program::load(&c);
    let tc = stave_sema::check(&p);
    let mut diags = tc.all_diagnostics(&p);
    assert!(diags.is_empty(), "{}", stave_diag::emit_human(&diags, &p.source_map).unwrap_or_default());
    let bc = stave_borrow::check(&p, &tc, Options::default());
    assert!(bc.internal.is_empty(), "{:?}", bc.internal);
    assert!(bc.unsupported.is_empty(), "{:?}", bc.unsupported);
    assert!(bc.diagnostics.is_empty(), "{:?}", bc.diagnostics);
    diags.extend(stave_sema::ranks::check(&p, &tc, &bc.locks, &bc.drops));
    let mut codes: Vec<String> = diags.iter().map(|d| d.code().to_string()).collect();
    codes.sort();
    codes
}

#[test]
fn returned_guard_is_held_across_exit_drops_and_scope_joins() {
    let codes = rank_codes(
        "rejects",
        "import std.sync;

static LO: sync.Mutex<u32, 1> = sync.Mutex::<u32, 1>.new(0u32);
static HI: sync.Mutex<u32, 2> = sync.Mutex::<u32, 2>.new(0u32);

struct Flush { n: u32 }

impl Drop for Flush {
    fn drop(&mut self) {
        let _g = LO.lock();
    }
}

fn ret_local_drop(m: &sync.Mutex<u32, 1>) -> sync.MutexGuard<u32, 1> from m {
    let _f = Flush.{ n: 1u32 };
    let g = m.lock();
    return g;
}

fn ret_temp_drop(m: &sync.Mutex<u32, 2>) -> sync.MutexGuard<u32, 2> from m {
    let _f = Flush.{ n: 1u32 };
    return m.lock();
}

fn ret_try_drop(m: &sync.Mutex<u32, 1>) -> Result<u32, sync.MutexGuard<u32, 1>> from m {
    let _f = Flush.{ n: 1u32 };
    let _x = Result::<u32, sync.MutexGuard<u32, 1>>.Err(m.lock())?;
    loop {}
}

fn ret_ensures_drop(m: &sync.Mutex<u32, 1>) -> sync.MutexGuard<u32, 1> from m ensures(true) {
    let _f = Flush.{ n: 1u32 };
    return m.lock();
}

fn ret_scope_join(m: &sync.Mutex<u32, 1>) -> sync.MutexGuard<u32, 1> from m {
    scope {
        spawn {
            let _g = LO.lock();
        }
        return m.lock();
    }
}

fn ret_try_scope_join(m: &sync.Mutex<u32, 2>) -> Result<u32, sync.MutexGuard<u32, 2>> from m {
    scope {
        spawn {
            let _g = LO.lock();
        }
        let _x = Result::<u32, sync.MutexGuard<u32, 2>>.Err(m.lock())?;
        loop {}
    }
}

fn main() {}
",
    );
    assert_eq!(codes, vec!["E1405", "E1405", "E1405", "E1405", "E1406", "E1406"]);
}

#[test]
fn valid_returned_guards_do_not_self_conflict() {
    let codes = rank_codes(
        "valid",
        "import std.sync;

static LO: sync.Mutex<u32, 1> = sync.Mutex::<u32, 1>.new(0u32);
static HI: sync.Mutex<u32, 2> = sync.Mutex::<u32, 2>.new(0u32);

struct FlushHi { n: u32 }

impl Drop for FlushHi {
    fn drop(&mut self) {
        let _g = HI.lock();
    }
}

view struct Bundle {
    g: sync.MutexGuard<u32, 2>,
    f: FlushHi,
}

fn lock_it(m: &sync.Mutex<u32, 1>) -> sync.MutexGuard<u32, 1> from m {
    return m.lock();
}

fn make_bundle(m: &sync.Mutex<u32, 2>) -> Bundle from m {
    let b = Bundle.{ g: m.lock(), f: FlushHi.{ n: 1u32 } };
    return b;
}

fn ret_lo_drop_hi(m: &sync.Mutex<u32, 1>) -> sync.MutexGuard<u32, 1> from m {
    let _f = FlushHi.{ n: 1u32 };
    return m.lock();
}

fn ret_lo_join_hi(m: &sync.Mutex<u32, 1>) -> sync.MutexGuard<u32, 1> from m {
    scope {
        spawn {
            let _g = HI.lock();
        }
        return m.lock();
    }
}

fn main() {
    let g = lock_it(&LO);
    let _v = *g.get();
}
",
    );
    assert!(codes.is_empty(), "{codes:?}");
}

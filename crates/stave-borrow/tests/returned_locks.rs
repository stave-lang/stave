//! A returned `MutexGuard` stays held in the return slot across `exit_path` drops and `scope`
//! joins (`return guard;` and `Result.Err(guard)?`, with and without `ensures`), while its own
//! local slot is not dropped at the return.

use std::path::Path;

use stave_borrow::Options;
use stave_sema::{Config, Program};

fn rank_codes(name: &str, src: &str) -> Vec<String> {
    rank_report(name, src).0
}

fn rank_report(name: &str, src: &str) -> (Vec<String>, String) {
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
    let human = stave_diag::emit_human(&diags, &p.source_map).unwrap_or_default();
    (codes, human)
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
static MID: sync.Mutex<u32, 2> = sync.Mutex::<u32, 2>.new(0u32);
static HI: sync.Mutex<u32, 3> = sync.Mutex::<u32, 3>.new(0u32);

struct FlushLo { n: u32 }

impl Drop for FlushLo {
    fn drop(&mut self) {
        let _g = LO.lock();
    }
}

struct FlushMid { n: u32 }

impl Drop for FlushMid {
    fn drop(&mut self) {
        let _g = MID.lock();
    }
}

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

fn early_none(ready: bool, m: &sync.Mutex<u32, 2>) -> Option<sync.MutexGuard<u32, 2>> from m {
    if !ready {
        let _f = FlushLo.{ n: 1u32 };
        return Option.None;
    }
    return Option.Some(m.lock());
}

fn early_ok_scope(ready: bool, m: &sync.Mutex<u32, 2>) -> Result<u32, sync.MutexGuard<u32, 2>> from m {
    if !ready {
        scope {
            spawn {
                let _g = LO.lock();
            }
            return Result.Ok(0u32);
        }
    }
    return Result.Err(m.lock());
}

fn early_ok_multi_guard(
    ready: bool,
    m1: &sync.Mutex<u32, 1>,
    m3: &sync.Mutex<u32, 3>,
) -> Result<sync.MutexGuard<u32, 1>, sync.MutexGuard<u32, 3>> from m1 + m3 {
    if !ready {
        let _f = FlushMid.{ n: 1u32 };
        return Result.Ok(m1.lock());
    }
    return Result.Err(m3.lock());
}

fn mut_opt_stays_none(ready: bool, m: &sync.Mutex<u32, 2>) -> Option<sync.MutexGuard<u32, 2>> from m {
    let mut opt: Option<sync.MutexGuard<u32, 2>> = Option.None;
    if !ready {
        let _f = FlushLo.{ n: 1u32 };
        return opt;
    }
    opt = Option.Some(m.lock());
    return opt;
}

fn main() {
    let g = lock_it(&LO);
    let _v = *g.get();
}
",
    );
    assert!(codes.is_empty(), "{codes:?}");
}

#[test]
fn try_precision_does_not_leak_payload_lock_parts() {
    let codes = rank_codes(
        "try_precision",
        "import std.sync;

static LO: sync.Mutex<u32, 1> = sync.Mutex::<u32, 1>.new(0u32);
static MID: sync.Mutex<u32, 2> = sync.Mutex::<u32, 2>.new(0u32);

struct FlushLo { n: u32 }

impl Drop for FlushLo {
    fn drop(&mut self) {
        let _g = LO.lock();
    }
}

struct FlushMid { n: u32 }

impl Drop for FlushMid {
    fn drop(&mut self) {
        let _g = MID.lock();
    }
}

fn opt_guard(opt: Option<sync.MutexGuard<u32, 2>>) -> Option<u32> {
    let _f = FlushLo.{ n: 1u32 };
    let _g = opt?;
    return Option.Some(1u32);
}

fn res_ok_guard(res: Result<sync.MutexGuard<u32, 2>, u32>) -> Result<u32, u32> {
    let _f = FlushLo.{ n: 1u32 };
    let _g = res?;
    return Result.Ok(1u32);
}

fn res_both_guards_ordered(
    res: Result<sync.MutexGuard<u32, 3>, sync.MutexGuard<u32, 1>>,
) -> Result<u32, sync.MutexGuard<u32, 1>> from res {
    let _f = FlushMid.{ n: 1u32 };
    let _g = res?;
    return Result.Ok(1u32);
}

fn res_ok_guard_ensures(res: Result<sync.MutexGuard<u32, 2>, u32>) -> Result<u32, u32> ensures(true) {
    let _f = FlushLo.{ n: 1u32 };
    let _g = res?;
    return Result.Ok(1u32);
}

fn main() {}
",
    );
    assert!(codes.is_empty(), "{codes:?}");
}

#[test]
fn try_err_guard_rejects_inverted_drop_and_ensures() {
    let codes = rank_codes(
        "try_err_rejects",
        "import std.sync;

static MID: sync.Mutex<u32, 2> = sync.Mutex::<u32, 2>.new(0u32);

struct FlushMid { n: u32 }

impl Drop for FlushMid {
    fn drop(&mut self) {
        let _g = MID.lock();
    }
}

fn res_err_higher(
    res: Result<sync.MutexGuard<u32, 1>, sync.MutexGuard<u32, 3>>,
) -> Result<u32, sync.MutexGuard<u32, 3>> from res {
    let _f = FlushMid.{ n: 1u32 };
    let _g = res?;
    return Result.Ok(1u32);
}

fn res_err_ensures(m: &sync.Mutex<u32, 3>) -> Result<u32, sync.MutexGuard<u32, 3>> from m ensures(true) {
    let _f = FlushMid.{ n: 1u32 };
    let _g = Result::<u32, sync.MutexGuard<u32, 3>>.Err(m.lock())?;
    loop {}
}

fn main() {}
",
    );
    assert_eq!(codes, vec!["E1405", "E1405"]);
}

#[test]
fn wrapped_and_reassigned_returned_guards_still_report() {
    let (codes, human) = rank_report(
        "wrapped_rejects",
        "import std.mem;
import std.sync;

static LO: sync.Mutex<u32, 1> = sync.Mutex::<u32, 1>.new(0u32);
static MID: sync.Mutex<u32, 2> = sync.Mutex::<u32, 2>.new(0u32);

struct FlushLo { n: u32 }

impl Drop for FlushLo {
    fn drop(&mut self) {
        let _g = LO.lock();
    }
}

struct FlushMid { n: u32 }

impl Drop for FlushMid {
    fn drop(&mut self) {
        let _g = MID.lock();
    }
}

view struct Holder {
    g: sync.MutexGuard<u32, 2>,
}

fn opt_some_drop(m: &sync.Mutex<u32, 2>) -> Option<sync.MutexGuard<u32, 2>> from m {
    let _f = FlushLo.{ n: 1u32 };
    return Option.Some(m.lock());
}

fn res_ok_drop(m: &sync.Mutex<u32, 2>) -> Result<sync.MutexGuard<u32, 2>, u32> from m {
    let _f = FlushLo.{ n: 1u32 };
    return Result.Ok(m.lock());
}

fn res_err_multi_drop(
    m3: &sync.Mutex<u32, 3>,
) -> Result<sync.MutexGuard<u32, 1>, sync.MutexGuard<u32, 3>> from m3 {
    let _f = FlushMid.{ n: 1u32 };
    return Result.Err(m3.lock());
}

fn tuple_drop(m: &sync.Mutex<u32, 2>) -> (sync.MutexGuard<u32, 2>, u32) from m {
    let _f = FlushLo.{ n: 1u32 };
    return (m.lock(), 1u32);
}

fn holder_drop(m: &sync.Mutex<u32, 2>) -> Holder from m {
    let _f = FlushLo.{ n: 1u32 };
    return Holder.{ g: m.lock() };
}

fn array_drop(m: &sync.Mutex<u32, 2>) -> [sync.MutexGuard<u32, 2>; 1] from m {
    let _f = FlushLo.{ n: 1u32 };
    return [m.lock()];
}

fn generic_view_drop<T: view>(v: T) -> T from v {
    let _f = FlushLo.{ n: 1u32 };
    return v;
}

fn call_generic_drop(m: &sync.Mutex<u32, 2>) -> sync.MutexGuard<u32, 2> from m {
    return generic_view_drop::<sync.MutexGuard<u32, 2>>(m.lock());
}

fn helper_opt(m: &sync.Mutex<u32, 2>) -> Option<sync.MutexGuard<u32, 2>> from m {
    return Option.Some(m.lock());
}

fn mut_opt_some_drop(m: &sync.Mutex<u32, 2>) -> Option<sync.MutexGuard<u32, 2>> from m {
    let mut opt: Option<sync.MutexGuard<u32, 2>> = Option.None;
    opt = Option.Some(m.lock());
    let _f = FlushLo.{ n: 1u32 };
    return opt;
}

fn mut_opt_call_drop(m: &sync.Mutex<u32, 2>) -> Option<sync.MutexGuard<u32, 2>> from m {
    let mut opt: Option<sync.MutexGuard<u32, 2>> = Option.None;
    opt = helper_opt(m);
    let _f = FlushLo.{ n: 1u32 };
    return opt;
}

fn mut_opt_ref_drop(m: &sync.Mutex<u32, 2>) -> Option<sync.MutexGuard<u32, 2>> from m {
    let mut opt: Option<sync.MutexGuard<u32, 2>> = Option.None;
    let g = m.lock();
    {
        let r = &mut opt;
        *r = Option.Some(g);
    }
    let _f = FlushLo.{ n: 1u32 };
    return opt;
}

fn mut_opt_swap_drop(m: &sync.Mutex<u32, 2>) {
    let mut a: Option<sync.MutexGuard<u32, 2>> = Option.Some(m.lock());
    let mut b: Option<sync.MutexGuard<u32, 2>> = Option.None;
    mem.swap(&mut a, &mut b);
    mem.drop(a);
    let _g = LO.lock();
}

fn holder_scope(m: &sync.Mutex<u32, 2>) -> Holder from m {
    scope {
        spawn {
            let _g = LO.lock();
        }
        return Holder.{ g: m.lock() };
    }
}

fn mut_opt_scope(m: &sync.Mutex<u32, 2>) -> Option<sync.MutexGuard<u32, 2>> from m {
    let mut opt: Option<sync.MutexGuard<u32, 2>> = Option.None;
    scope {
        spawn {
            let _g = LO.lock();
        }
        opt = Option.Some(m.lock());
        return opt;
    }
}

fn main() {}
",
    );
    assert_eq!(
        codes,
        vec![
            "E1405", "E1405", "E1405", "E1405", "E1405", "E1405", "E1405", "E1405", "E1405", "E1405",
            "E1405", "E1406", "E1406",
        ],
        "{human}"
    );
}

//! The IR text reader (`stave_ir::text`): hand-written modules of every line kind and op group
//! load and verify; every rejection rule has an input and its message; mutated inputs never
//! panic.

use stave_ir::text::{EdgeKind, ErrorKind, Level, Loaded, Mode, ReadError, read};
use stave_ir::types::{AdtKind, FloatBits, GenericArg, IntBits, Lanes};
use stave_ir::{
    AdtShape, Const, DataRef, DataTarget, DeclId, FuncId, InstanceId, Op, Operand, Site, StrId, Term, TypeId,
    TypeKey, Value,
};
use stave_target::{Feature, FeatureSet, Triple};

fn render(es: &[ReadError]) -> String {
    es.iter().map(|e| e.render("t.ir")).collect::<Vec<_>>().join("\n")
}

fn load(src: &str) -> Loaded {
    match read(src.as_bytes()) {
        Ok(l) => l,
        Err(es) => panic!("rejected:\n{}\n--- input:\n{src}", render(&es)),
    }
}

/// `src` is rejected and the rendered errors contain `want`.
fn rejects(src: &str, want: &str) -> Vec<ReadError> {
    match read(src.as_bytes()) {
        Ok(_) => panic!("accepted, expected {want:?}:\n{src}"),
        Err(es) => {
            let r = render(&es);
            assert!(r.contains(want), "expected {want:?}, got:\n{r}\n--- input:\n{src}");
            es
        }
    }
}

const HEAD: &str = "stave.ir 4 \"x86_64-linux-v2\" debug checked\n";

fn with_head(body: &str) -> String {
    format!("{HEAD}{body}")
}

// ---------------------------------------------------------------------------------------------
// Accepted modules

const MAX: &str = "stave.ir 4 \"x86_64-linux-v2\" debug checked
type t0 int s 32
type t1 bool
site 0 \"src/app.stv\" 1 4 app.max
fn @0 app.max(t0, t0) -> t0 site 0 {
b0(%0: t0, %1: t0):
  %2 = gt t1 %0 %1
  cbr %2 b1() b2()
b1():
  ret %0
b2():
  ret %1
}
";

#[test]
fn the_contract_example_loads() {
    let l = load(MAX);
    assert_eq!(l.header.target, Triple::parse("x86_64-linux-v2").unwrap());
    assert_eq!((l.header.mode, l.header.level), (Mode::Debug, Level::Checked));
    let m = &l.module;
    assert_eq!(m.types.len(), 2);
    assert_eq!(m.types.key(TypeId(0)), Some(&TypeKey::Int { signed: true, bits: IntBits::B32 }));
    assert_eq!(m.sites.len(), 1);
    assert_eq!((m.sites[0].file.as_str(), m.sites[0].line, m.sites[0].col), ("src/app.stv", 1, 4));
    assert_eq!(m.sites[0].func, "app.max");
    let f = &m.funcs[0];
    assert_eq!(f.instance, InstanceId(vec![0]));
    assert_eq!(
        (f.path.as_str(), f.params.as_slice(), f.ret),
        ("app.max", &[TypeId(0), TypeId(0)][..], Some(TypeId(0)))
    );
    assert_eq!(f.name_site, Site(0));
    let b = f.body.as_ref().unwrap();
    assert_eq!(b.blocks.len(), 3);
    assert_eq!(b.values.len(), 3);
    assert_eq!(b.insts.op, vec![Op::Gt]);
    assert_eq!(b.insts.result, vec![Some(Value(2))]);
    assert!(matches!(b.blocks[0].term, Term::Cbr { cond: Operand::Value(Value(2)), .. }));
    assert_eq!(b.blocks[1].term, Term::Ret(Some(Operand::Value(Value(0)))));
    assert!(l.module.main.is_none() && l.stack.is_none());
    // claims are read at `checked`: one row per fn, none stated
    assert_eq!(m.stated.len(), 1);
    assert!(m.stated[0].is_none());
    assert_eq!(l.lines.funcs[0].header, 5);
    assert_eq!(l.lines.funcs[0].insts, vec![7]);
    assert_eq!(l.lines.funcs[0].terms, vec![8, 10, 12]);
}

#[test]
fn every_target_mode_and_level_of_the_header() {
    for t in Triple::ALL {
        for (mode, level) in [
            ("debug", Level::Lowered),
            ("debug", Level::Checked),
            ("release", Level::Lowered),
            ("release", Level::Checked),
            ("release", Level::Opt),
        ] {
            let lv = match level {
                Level::Lowered => "lowered",
                Level::Checked => "checked",
                Level::Opt => "opt",
            };
            let l = load(&format!("stave.ir 4 \"{}\" {mode} {lv}\n", t.name()));
            assert_eq!(l.header.target, t);
            assert_eq!(l.header.level, level);
            assert_eq!(l.header.mode, if mode == "debug" { Mode::Debug } else { Mode::Release });
            if level == Level::Lowered {
                assert!(l.module.stated.is_empty());
            }
        }
    }
}

const KEYS: &str = "stave.ir 4 \"aarch64-linux+sve\" release opt
decl d0 struct main.Point
decl d3 enum \"my-pkg.Opt\"
type t0 int s 32
type t1 int u size
type t2 float b16
type t3 float 64
type t4 bool
type t5 char
type t6 str
type t7 ref mut t0
type t8 ref t6
type t9 ptr const t0
type t10 ptr mut t0
type t11 array t0 16
type t12 slice t0 align 64
type t13 slice t0
type t14 tuple t0 t1
type t15 tuple
type t16 adt d0 t0 3
type t17 fntype t0 t1 -> t15 sve2
type t18 fntype -> t0
type t19 vec t3 4
type t20 vec t3 2
type t21 mask 32 8
type t22 mask 64 2
type t23 adt d3 t0
type t24 float 16
type t25 float 32
shape t16 struct t0 t1
shape t23 enum | | t0
";

#[test]
fn every_type_key_decl_and_shape() {
    let l = load(KEYS);
    let m = &l.module;
    let k = |i: u32| m.types.key(TypeId(i)).cloned().unwrap();
    assert_eq!(k(1), TypeKey::Int { signed: false, bits: IntBits::Size });
    assert_eq!(k(2), TypeKey::Float(FloatBits::B16));
    assert_eq!(k(3), TypeKey::Float(FloatBits::F64));
    assert_eq!(k(24), TypeKey::Float(FloatBits::F16));
    assert_eq!(k(25), TypeKey::Float(FloatBits::F32));
    assert_eq!(k(4), TypeKey::Bool);
    assert_eq!(k(5), TypeKey::Char);
    assert_eq!(k(6), TypeKey::Str);
    assert_eq!(k(7), TypeKey::Ref { mutable: true, inner: TypeId(0) });
    assert_eq!(k(8), TypeKey::Ref { mutable: false, inner: TypeId(6) });
    assert_eq!(k(9), TypeKey::RawPtr { mutable: false, inner: TypeId(0) });
    assert_eq!(k(10), TypeKey::RawPtr { mutable: true, inner: TypeId(0) });
    assert_eq!(k(11), TypeKey::Array { elem: TypeId(0), len: 16 });
    assert_eq!(k(12), TypeKey::Slice { elem: TypeId(0), align: Some(64) });
    assert_eq!(k(13), TypeKey::Slice { elem: TypeId(0), align: None });
    assert_eq!(k(14), TypeKey::Tuple(vec![TypeId(0), TypeId(1)]));
    assert_eq!(k(15), TypeKey::Tuple(vec![]));
    assert_eq!(
        k(16),
        TypeKey::Adt { def: DeclId(0), args: vec![GenericArg::Type(TypeId(0)), GenericArg::Const(3)] }
    );
    assert_eq!(
        k(17),
        TypeKey::FnType {
            params: vec![TypeId(0), TypeId(1)],
            ret: TypeId(15),
            features: FeatureSet::of(Feature::Sve2)
        }
    );
    assert_eq!(k(18), TypeKey::FnType { params: vec![], ret: TypeId(0), features: FeatureSet::EMPTY });
    assert_eq!(k(19), TypeKey::Vec { lane: TypeId(3), n: Lanes(4) });
    assert_eq!(k(20), TypeKey::Vec { lane: TypeId(3), n: Lanes(2) });
    assert_eq!(k(21), TypeKey::Mask { width: 32, n: Lanes(8) });
    assert_eq!(k(22), TypeKey::Mask { width: 64, n: Lanes(2) });
    assert_eq!(m.types.shape(TypeId(16)), Some(&AdtShape::structure(vec![TypeId(0), TypeId(1)])));
    assert_eq!(m.types.shape(TypeId(23)), Some(&AdtShape::enumeration(vec![vec![], vec![TypeId(0)]])));
    assert_eq!(m.decls.len(), 2);
    assert_eq!(
        (m.decls[1].id, m.decls[1].kind, m.decls[1].path.as_str()),
        (DeclId(3), AdtKind::Enum, "my-pkg.Opt")
    );
    assert_eq!(l.header.level, Level::Opt);
}

const DATA: &str = "stave.ir 4 \"x86_64-linux-v2\" debug checked
decl d0 struct std.cell.UnsafeCell
type t0 int u 8
type t1 array t0 100
type t2 int u 64
type t3 array t2 2
str s0 \"hi\\n\\x00\\\"\\\\\"
str s1 \"\"
site 0 \"src/a.stv\" 3 7 app.main
site 1 \"dir with space/b.stv\" 1 1 \"odd-pkg.f\"
static 0 t1 app.BYTES
data 0 0 x01
data 0 64 x02000003
static 1 t3 app.WORDS
ref 1 0 s0 2
ref 1 8 static 0 100
main @0
cell d0
fn @0 app.main() site 1 {
b0():
  ret
}
";

#[test]
fn strings_sites_statics_main_and_cell() {
    let l = load(DATA);
    let m = &l.module;
    assert_eq!(m.strings, vec![b"hi\n\0\"\\".to_vec(), Vec::new()]);
    assert_eq!(m.sites[1].file, "dir with space/b.stv");
    assert_eq!(m.sites[1].func, "odd-pkg.f");
    assert_eq!(m.statics.len(), 2);
    let s0 = &m.statics[0];
    assert_eq!((s0.path.as_str(), s0.ty, s0.init.len()), ("app.BYTES", TypeId(1), 100));
    let mut want = vec![0u8; 100];
    want[0] = 1;
    want[64] = 2;
    want[67] = 3;
    assert_eq!(s0.init, want);
    assert_eq!(m.statics[1].init, vec![0u8; 16]);
    assert_eq!(
        m.statics[1].refs,
        vec![
            DataRef { offset: 0, target: DataTarget::Str(StrId(0)), addend: 2 },
            DataRef { offset: 8, target: DataTarget::Static(0), addend: 100 },
        ]
    );
    assert_eq!(l.module.main, Some(FuncId(0)));
    assert_eq!(m.cell, Some(DeclId(0)));
    assert_eq!(m.funcs[0].name_site, Site(1));
    assert_eq!(l.lines.statics, vec![11, 14]);
}

#[test]
fn the_stack_section_of_the_emit_form() {
    let src = with_head(
        "type t0 int s 32
runstack 8388608
truncated
node 0 rec
node 1
edge 0 1 call
edge 1 0 indirect
edge 1 1 spawn
nodes @0 0 1
fn @0 app.main() {
b0():
  ret
}
fn @1 app.other() {
b0():
  ret
}
",
    );
    let l = load(&src);
    let s = l.stack.unwrap();
    assert_eq!(s.run_stack, Some(8388608));
    assert!(s.truncated);
    assert_eq!(s.nodes, vec![true, false]);
    assert_eq!(
        s.edges.iter().map(|e| (e.from, e.to, e.kind)).collect::<Vec<_>>(),
        vec![(0, 1, EdgeKind::Call), (1, 0, EdgeKind::Indirect), (1, 1, EdgeKind::Spawn)]
    );
    assert_eq!(s.nodes_of_func, vec![vec![0, 1], vec![]]);
}

const ATTRS: &str = "stave.ir 4 \"x86_64-linux-v2\" debug checked
type t0 int s 32
type t1 str
type t2 ref t1
type t3 int u 32
str s0 \"x\"
site 0 \"src/app.stv\" 2 4 app.wide
fn @0.u app.wide<t0,3>(t0) -> t0 needs(avx2) site 0 {
b0(%0: t0):
  ret %0
}
fn @0 app.wide<t0,3>(t0) -> t0 needs(avx2) {
b0(%0: t0):
  %1 = call t0 @1 s0 1 %0 !0
  ret %1
}
fn @1 libc.printf(t2) -> t0 symbol \"printf\" variadic
fn @2 runtime.panic.trap(t3, t3) known altstack
fn @3 app.neon_only() needs(neon) unbuilt
fn @0.0 app.wide() -> t0 {
b0():
  ret 0
}
";

#[test]
fn fn_header_attributes_and_instance_order() {
    let l = load(ATTRS);
    let m = &l.module;
    let ids: Vec<String> = m.funcs.iter().map(|f| f.instance.to_string()).collect();
    assert_eq!(ids, ["0", "0.0", "0.u", "1", "2", "3"]);
    let f0 = &m.funcs[0];
    assert_eq!(f0.type_args, vec![GenericArg::Type(TypeId(0)), GenericArg::Const(3)]);
    assert_eq!(f0.features, FeatureSet::of(Feature::Avx2));
    let printf = &m.funcs[3];
    assert_eq!(
        (printf.symbol.as_deref(), printf.variadic, printf.body.is_none()),
        (Some("printf"), true, true)
    );
    let trap = &m.funcs[4];
    assert_eq!(trap.known, Some(stave_ir::Known::Trap));
    assert!(trap.alt_stack && trap.ret.is_none());
    assert!(m.funcs[5].unbuilt);
    assert_eq!(m.funcs[2].instance, InstanceId(vec![0, InstanceId::UNCHECKED_ENTRY]));
    // the call names @1 by its rank
    let b = m.funcs[0].body.as_ref().unwrap();
    assert_eq!(b.args(0)[0], Operand::Func(FuncId(3)));
    assert_eq!(b.insts.site[0], Site(0));
    // line map follows the sorted fns
    assert_eq!(l.lines.funcs[0].header, 12);
}

#[test]
fn claims_become_the_stated_summary() {
    let src = with_head(
        "type t0 int s 32
type t1 int u size
fn @0 app.get(t0) -> t0 {
b0(%0: t0):
  ret %0
}
claim @0 pre checked p 0 <= zero 10
claim @0 pre zero <= p 0 0
claim @0 post result <= p 0 0
claim @0 post lenresult <= lenp 0 -3
fn @1 app.none() {
b0():
  ret
}
",
    );
    let l = load(&src);
    use stave_ir::witness::{NO_BLOCK, Term as T};
    let st = &l.module.stated;
    assert_eq!(st.len(), 2);
    let s = st[0].as_ref().unwrap();
    assert_eq!(s.pre.len(), 2);
    assert_eq!((s.pre[0].row.a, s.pre[0].row.b, s.pre[0].row.w), (T::Param(0), T::Zero, 10));
    assert_ne!(s.pre[0].entry, NO_BLOCK);
    assert_eq!(s.pre[1].entry, NO_BLOCK);
    assert_eq!(
        s.post.iter().map(|r| (r.a, r.b, r.w)).collect::<Vec<_>>(),
        vec![(T::Result, T::Param(0), 0), (T::LenResult, T::LenParam(0), -3)]
    );
    assert!(st[1].is_none());
}

/// Scalar int and float ops, compares, select and the casts.
const SCALAR: &str = "stave.ir 4 \"x86_64-linux-v2\" debug checked
type t0 int s 32
type t1 bool
type t2 int u 64
type t3 tuple t2 t2
type t4 float 64
type t5 float 32
type t6 int s 64
site 0 \"src/app.stv\" 1 1 app.ints
fn @0 app.ints(t0, t0, t2, t4) -> t0 {
b0(%0: t0, %1: t0, %2: t2, %3: t4):
  %4 = add t0 %0 %1 !0
  %5 = sub t0 %4 1 !0
  %6 = mul t0 %5 -2 !0
  %7 = div t0 %6 3 !0
  %8 = rem t0 %7 5 !0
  %9 = neg t0 %8 !0
  %10 = add.wrap t0 %9 %0
  %11 = sub.wrap t0 %10 %0
  %12 = mul.wrap t0 %11 %0
  %13 = shl.wrap t0 %12 3
  %14 = add.sat t0 %13 %1
  %15 = sub.sat t0 %14 %1
  %16 = mul.sat t0 %15 %1
  %17 = shl t0 %16 1 !0
  %18 = shr t0 %17 1 !0
  %19 = and t0 %18 %0
  %20 = or t0 %19 %0
  %21 = xor t0 %20 %0
  %22 = not t0 %21
  %23 = popcount t0 %22
  %24 = clz t0 %23
  %25 = ctz t0 %24
  %26 = mul.wide t3 %2 %2
  %27 = eq t1 %25 %0
  %28 = ne t1 %25 %0
  %29 = lt t1 %25 %0
  %30 = le t1 %25 %0
  %31 = gt t1 %25 %0
  %32 = ge t1 %25 %0
  %33 = and t1 %27 %28
  %34 = select t0 %33 %25 %0
  %35 = cast t6 %34
  %36 = cast.wrap t2 %34
  %37 = add t4 %3 0x3ff0000000000000 !0
  %38 = cast.sat t0 %37
  %39 = cast.round t5 %37
  %40 = add t5 %39 0x3f800000 !0
  ret %38
}
";

#[test]
fn scalar_ops_and_casts() {
    let l = load(SCALAR);
    let b = l.module.funcs[0].body.as_ref().unwrap();
    assert_eq!(b.insts.len(), 37);
    assert_eq!(b.insts.op[31], Op::Cast(stave_ir::CastKind::Exact));
    // one pool entry per constant operand, in print order
    assert_eq!(b.consts[0], Const::Int(1));
    assert_eq!(b.consts[1], Const::Int(-2));
    assert!(b.consts.contains(&Const::F64(0x3ff0000000000000)));
    assert!(b.consts.contains(&Const::F32(0x3f800000)));
}

/// Aggregates and enums.
const AGG: &str = "stave.ir 4 \"x86_64-linux-v2\" debug checked
decl d0 struct app.P
decl d1 enum app.Opt
type t0 int s 32
type t1 int u 32
type t2 bool
type t3 adt d0
type t4 adt d1 t0
type t5 array t0 4
type t6 tuple t0 t2
type t7 int s 64
shape t3 struct t0 t2
shape t4 enum | | t0
fn @0 app.agg(t0) -> t0 {
b0(%0: t0):
  %1 = make t3 %0 1
  %2 = get t0 %1 0
  %3 = set t3 %1 0 %2
  %4 = make t5 %0 %0 %0 %0
  %5 = get t0 %4 2
  %6 = enum.make t4 1 %5
  %7 = enum.tag t1 %6
  %8 = enum.get t0 %6 1 0
  %9 = make t6 %8 0
  %10 = get t2 %9 1
  %11 = cast t7 %8
  %12 = cast.try t4 %11
  ret %8
}
";

#[test]
fn aggregate_and_enum_ops() {
    let l = load(AGG);
    let b = l.module.funcs[0].body.as_ref().unwrap();
    assert_eq!(b.insts.op[5], Op::EnumMake);
    assert_eq!(b.int_const(b.args(5)[0]), Some(1));
}

/// Memory: slots, loads, stores, addresses, slices, checks, hints.
const MEM: &str = "stave.ir 4 \"x86_64-linux-v2\" debug checked
decl d0 enum app.E
type t0 int s 32
type t1 ref mut t0
type t2 int u size
type t3 slice t0
type t4 ref t3
type t5 ptr const t0
type t6 ref t0
type t7 tuple t0 t0
type t8 ref mut t7
type t9 adt d0
type t10 ref mut t9
shape t9 enum | t0 | t0 t0
site 0 \"src/m.stv\" 1 1 app.mem
fn @0 app.mem(t4, t8, t10, t2) -> t0 {
b0(%0: t4, %1: t8, %2: t10, %99: t2):
  %3 = slot t1
  store () %3 7 !0
  %4 = load t0 %3
  %5 = slice.len t2 %0
  %6 = slice.ptr t5 %0
  check.bounds () %99 %5 !0
  %7 = addr.elem t6 %0 %99
  %8 = load t0 %7
  %9 = addr.field t1 %1 1
  store () %9 %8
  %10 = addr.enum_field t1 %2 1 0
  store () %10 %4
  %11 = slice.make t4 %6 %5
  mem.prefetch_read_l1 () %6 0
  mem.prefetch_read_l2 () %6 0
  mem.prefetch_read_l3 () %6 0
  mem.prefetch_read_nta () %6 0
  mem.prefetch_write_l1 () %6 0
  mem.prefetch_write_l2 () %6 0
  mem.prefetch_write_l3 () %6 0
  mem.prefetch_write_nta () %6 1
  mem.store_stream () %9 %4
  mem.fence_stream ()
  ret %4
}
";

#[test]
fn memory_ops() {
    let l = load(MEM);
    let b = l.module.funcs[0].body.as_ref().unwrap();
    assert_eq!(b.insts.ty[1], None);
    assert_eq!(b.insts.result[1], None);
}

/// Calls of every kind, fn values, intrinsics, string operands.
const CALLS: &str = "stave.ir 4 \"x86_64-linux-v2\" debug checked
type t0 int s 32
type t1 int u size
type t2 int s size
type t3 fntype t0 -> t0
type t4 int u 8
type t5 ptr mut t4
type t6 ptr const t4
type t7 ref mut t0
type t8 str
type t9 ref t8
str s0 \"%d\"
site 0 \"src/c.stv\" 1 1 app.calls
fn @0 app.calls(t0, t5, t6) -> t0 {
b0(%0: t0, %1: t5, %2: t6):
  %3 = slot t7
  store () %3 %0
  %4 = call t0 @1 %0 !0
  %5 = call.ind t0 @1 %4 !0
  %6 = fn.make t3 @0.0 %3
  %7 = call.ind t0 %6 %5 !0
  %8 = intrinsic.syscall1 t2 60 0
  intrinsic.copy_bytes () %1 %2 4
  call () @2 !0
  call.ind () @2 !0
  %9 = call t0 @3 s0 1 %0 !0
  ret %7
}
fn @0.0 app.calls(t0, t7) -> t0 {
b0(%0: t0, %1: t7):
  %2 = load t0 %1
  %3 = add.wrap t0 %0 %2
  ret %3
}
fn @1 app.id(t0) -> t0 {
b0(%0: t0):
  ret %0
}
fn @2 app.ext() symbol \"ext\"
fn @3 libc.printf(t9) -> t0 symbol \"printf\" variadic
";

#[test]
fn calls_fn_values_and_intrinsics() {
    let l = load(CALLS);
    let m = &l.module;
    assert_eq!(m.intrinsics, vec!["copy_bytes".to_string(), "syscall1".to_string()]);
    let b = m.funcs[0].body.as_ref().unwrap();
    assert!(matches!(b.insts.op[6], Op::Intrinsic(i) if i.0 == 1));
    assert!(matches!(b.insts.op[7], Op::Intrinsic(i) if i.0 == 0));
    assert_eq!(b.args(10)[1], Operand::Str(StrId(0)));
}

/// Every panic kind behind a `switch`, then `unreachable`.
const PANICS: &str = "stave.ir 4 \"x86_64-linux-v2\" release checked
type t0 int s 32
fn @0 app.p(t0) {
b0(%0: t0):
  switch %0 0: b1() 1: b2() 2: b3() 3: b4() 4: b5() 5: b6() 6: b7() 7: b8() 8: b9() _: b10()
b1():
  panic.bounds ()
  unreachable
b2():
  panic.overflow ()
  unreachable
b3():
  panic.div_by_zero ()
  unreachable
b4():
  panic.assert ()
  unreachable
b5():
  panic.out_of_memory ()
  unreachable
b6():
  panic.stack_overflow ()
  unreachable
b7():
  panic.unwrap ()
  unreachable
b8():
  panic.unsupported_cpu ()
  unreachable
b9():
  panic.deadlock ()
  unreachable
b10():
  panic.contract ()
  unreachable
}
";

#[test]
fn panic_ops_and_switch() {
    let l = load(PANICS);
    let b = l.module.funcs[0].body.as_ref().unwrap();
    assert_eq!(b.blocks.len(), 11);
    assert_eq!(b.cases.len(), 9);
    assert_eq!(b.cases[8].value, 8);
    assert!(b.insts.op.iter().all(|o| matches!(o, Op::Panic(_))));
}

/// A `switch` whose scrutinee is `scrut`, with cases `cases`, at `level`.
fn switch_module(level: &str, scrut: &str, cases: &str) -> String {
    format!(
        "stave.ir 4 \"x86_64-linux-v2\" release {level}
type t0 int s 32
fn @0 app.s() -> t0 {{
b0():
  switch {scrut} {cases} _:b1()
b1():
  ret 0
}}
"
    )
}

/// At level `opt` the scrutinee may be an int constant, any integer, whose cases are checked for
/// duplicates only; below it, and for any other constant, it must be a value.
#[test]
fn a_constant_switch_scrutinee_only_at_level_opt() {
    for k in ["1", "-1", "18446744073709551617"] {
        load(&switch_module("opt", k, "1:b1() -5:b1() 170141183460469231731687303715884105727:b1()"));
        for level in ["checked", "lowered"] {
            rejects(&switch_module(level, k, "1:b1()"), "t.ir:5: verify: switch scrutinee must be a value");
        }
    }
    rejects(&switch_module("opt", "1", "1:b1() 1:b1()"), "t.ir:5: verify: duplicate switch case 1");
    rejects(
        &switch_module("opt", "0x3f800000", "1:b1()"),
        "t.ir:5: verify: switch scrutinee must be a value",
    );
}

/// Branch targets with arguments, constants of every kind as operands.
const TERMS: &str = "stave.ir 4 \"x86_64-linux-v2\" debug checked
type t0 int s 32
type t1 bool
type t2 float 16
type t3 float b16
type t4 float 32
type t5 float 64
fn @0 app.t(t1) -> t0 {
b0(%0: t1):
  br b1(%0, 0x3c00, bf16 0x3f80, 0x3f800000, 0x3ff0000000000000)
b1(%1: t1, %2: t2, %3: t3, %4: t4, %5: t5):
  cbr %1 b2(5) b2(-5)
b2(%6: t0):
  ret %6
}
";

#[test]
fn terminators_and_constant_operands() {
    let l = load(TERMS);
    let b = l.module.funcs[0].body.as_ref().unwrap();
    assert_eq!(
        b.consts,
        vec![
            Const::F16(0x3c00),
            Const::BF16(0x3f80),
            Const::F32(0x3f800000),
            Const::F64(0x3ff0000000000000),
            Const::Int(5),
            Const::Int(-5),
        ]
    );
}

/// One pool entry per distinct constant (kind and bits), numbered by first use: block params'
/// targets, instructions, then the terminator's condition and targets.
const POOL: &str = "stave.ir 4 \"x86_64-linux-v2\" debug checked
type t0 int s 32
type t1 bool
type t2 float 16
type t3 float b16
type t4 float 32
type t5 float 64
type t6 int u 8
fn @0 app.p(t1) -> t0 {
b0(%0: t1):
  br b1(0, 0, 0x00000000, 0x80000000, 0x7fc00000, 0x7fc00001, 0x3c00, bf16 0x3c00)
b1(%1: t0, %2: t6, %3: t4, %4: t4, %5: t4, %6: t4, %7: t2, %8: t3):
  %9 = add.wrap t0 %1 -1
  %10 = add.wrap t0 %9 0
  %11 = add.wrap t0 %10 -1
  %12 = add.wrap t0 %11 1
  cbr %0 b2(0, 1) b2(1, 0)
b2(%13: t0, %14: t0):
  %15 = add.wrap t0 %13 %14
  ret 0
}
fn @1 app.q(t1) -> t0 {
b0(%0: t1):
  %1 = add.wrap t0 7 7
  ret 7
}
";

#[test]
fn constants_are_one_entry_per_distinct_constant() {
    let l = load(POOL);
    let b = l.module.funcs[0].body.as_ref().unwrap();
    assert_eq!(
        b.consts,
        vec![
            Const::Int(0),
            Const::F32(0),
            Const::F32(0x80000000),
            Const::F32(0x7fc00000),
            Const::F32(0x7fc00001),
            Const::F16(0x3c00),
            Const::BF16(0x3c00),
            Const::Int(-1),
            Const::Int(1),
        ]
    );
    let ids: Vec<u32> =
        b.operands.iter().filter_map(|o| if let Operand::Const(c) = o { Some(c.0) } else { None }).collect();
    assert_eq!(ids, vec![0, 0, 1, 2, 3, 4, 5, 6, 7, 0, 7, 8, 0, 8, 8, 0]);
    let ret = |b: &stave_ir::Body| {
        b.blocks
            .iter()
            .filter_map(|d| if let Term::Ret(Some(o)) = d.term { Some(o) } else { None })
            .collect::<Vec<_>>()
    };
    assert_eq!(ret(b), vec![Operand::Const(stave_ir::ir::ConstId(0))]);
    // The pool is per body.
    let q = l.module.funcs[1].body.as_ref().unwrap();
    assert_eq!(q.consts, vec![Const::Int(7)]);
}

/// A guard and an access with the same constant index are one fact; with different constants
/// the access has no guard.
fn const_index_module(guard: &str, access: &str) -> String {
    with_head(&format!(
        "type t0 int s 32
type t1 slice t0
type t2 ref t1
type t3 ref t0
type t4 int u size
fn @0 a(t2) -> t0 {{
b0(%0: t2):
  %1 = slice.len t4 %0
  check.bounds () {guard} %1
  %2 = addr.elem t3 %0 {access}
  %3 = load t0 %2
  ret %3
}}
"
    ))
}

#[test]
fn the_audit_sees_one_constant_where_the_guard_and_the_access_share_it() {
    let l = load(&const_index_module("0", "0"));
    assert_eq!(l.module.funcs[0].body.as_ref().unwrap().consts, vec![Const::Int(0)]);
    let es = rejects(&const_index_module("0", "1"), "verify: ");
    assert_eq!(es[0].kind, ErrorKind::Audit);
}

/// Intrinsic names: the names the bodies use, each once, sorted by bytes, whatever the order of
/// first use or of the fns.
const INTRINSICS: &str = "stave.ir 4 \"x86_64-linux-v2\" debug checked
type t0 int s 32
type t1 int u size
type t2 int s size
type t3 int u 8
type t4 ptr mut t3
type t5 ptr const t3
fn @1 app.b(t4, t5) -> t2 {
b0(%0: t4, %1: t5):
  %2 = intrinsic.syscall1 t2 60 0
  intrinsic.copy_bytes () %0 %1 4
  ret %2
}
fn @0 app.a(t4, t5) {
b0(%0: t4, %1: t5):
  %2 = intrinsic.syscall0 t2 39
  %3 = intrinsic.syscall1 t2 60 0
  ret
}
";

#[test]
fn the_intrinsic_table_is_sorted_by_bytes_and_every_name_is_used() {
    let l = load(INTRINSICS);
    let m = &l.module;
    let want: Vec<String> = ["copy_bytes", "syscall0", "syscall1"].map(String::from).to_vec();
    assert_eq!(m.intrinsics, want);
    let mut used = vec![false; m.intrinsics.len()];
    for f in &m.funcs {
        let b = f.body.as_ref().unwrap();
        for op in &b.insts.op {
            if let Op::Intrinsic(i) = op {
                used[i.index()] = true;
                assert!(m.intrinsic_name(*i).is_some());
            }
        }
    }
    assert!(used.iter().all(|&u| u), "{used:?}");
    // @0 is app.a: syscall0 = 1, syscall1 = 2; app.b: syscall1 = 2, copy_bytes = 0.
    let a = m.funcs[0].body.as_ref().unwrap();
    assert_eq!(a.insts.op[0], Op::Intrinsic(stave_ir::IntrinsicId(1)));
    assert_eq!(a.insts.op[1], Op::Intrinsic(stave_ir::IntrinsicId(2)));
    let b = m.funcs[1].body.as_ref().unwrap();
    assert_eq!(b.insts.op[1], Op::Intrinsic(stave_ir::IntrinsicId(0)));
}

/// Vector and mask ops, with the guard of a chunk load and store.
const VEC: &str = "stave.ir 4 \"x86_64-linux-v2\" debug checked
type t0 int s 32
type t1 float 32
type t2 int u size
type t3 slice t1
type t4 ref mut t3
type t5 vec t1 4
type t6 mask 32 4
type t7 vec t0 4
type t8 bool
fn @0 app.v(t4, t1, t7, t2) -> t1 {
b0(%0: t4, %1: t1, %2: t7, %99: t2):
  %3 = vec.splat t5 %1
  %4 = vec.add t5 %3 %3
  %5 = vec.sqrt t5 %4
  %6 = vec.fma t5 %4 %5 %3
  %7 = vec.lt t6 %3 %6
  %8 = mask.not t6 %7
  %9 = mask.and t6 %7 %8
  %10 = mask.select t5 %9 %3 %6
  %11 = mask.all t6
  %12 = vec.permute t5 %10 3 2 1 0
  %13 = vec.div_const t7 %2 3
  %14 = vec.add.wrap t7 %13 %2
  %15 = vec.reduce_add_wrap t0 %14
  %16 = slice.len t2 %0
  %17 = sub.sat t2 %16 3
  check.bounds () %99 %17
  %18 = vec.load t5 %0 %99
  vec.store () %0 %99 %18
  %19 = vec.reduce_add t1 %12
  %20 = mask.none t6
  %21 = vec.load_masked t5 %0 %99 %20
  vec.store_masked () %0 %99 %21 %20
  ret %19
}
";

#[test]
fn vector_and_mask_ops() {
    let l = load(VEC);
    let b = l.module.funcs[0].body.as_ref().unwrap();
    assert!(matches!(b.insts.op[0], Op::Vec(_)));
}

#[test]
fn spacing_comments_numbering_and_fn_order_are_free() {
    let src = "# a comment line

stave.ir\t4  \"x86_64-linux-v2\" debug checked   # trailing comment
type t0 int s 32
type t1 bool
site 0 \"src/app.stv\" 1 4 app.max
fn @1 app.other() {
b0():
\tret
}
fn @0 app.max(t0, t0) -> t0 site 0 {
b0(%10: t0, %3: t0):
  %99=gt t1 %10 %3
  cbr %99 b9() b2()
b9():
  ret %10
b2():
  ret %3
}
";
    let a = load(src);
    let b = load(&format!("{MAX}fn @1 app.other() {{\nb0():\n  ret\n}}\n"));
    assert_eq!(a.module.funcs, b.module.funcs);
    assert_eq!(a.lines.header, 3);
}

// ---------------------------------------------------------------------------------------------
// Rejected inputs: one per rule

#[test]
fn lexical_rules() {
    rejects(&with_head("type t0 bool\r\n"), "t.ir:2:13: error: a carriage return is not allowed");
    rejects(&with_head("type t0 array t0 -0\n"), "t.ir:2:18: error: `-0` is not an integer");
    rejects(&with_head("type t0 array t0 01\n"), "t.ir:2:18: error: a number has no leading zero");
    rejects(&with_head("type t05 bool\n"), "t.ir:2:6: error: expected a type `tN`, found `t05`");
    rejects(
        &with_head("fn @0 a() {\nb0():\n  ret 0x3f8\n}\n"),
        "t.ir:4:7: error: a float constant is `0x` and 4, 8 or 16",
    );
    rejects(&with_head("fn @0 a() {\nb0():\n  ret 0x3F80\n}\n"), "t.ir:4:7: error: a float constant");
    rejects(&with_head("str s0 \"\\x41\"\n"), "t.ir:2:9: error: `\\x41` has the shorter form `A`");
    rejects(&with_head("str s0 \"\\x0a\"\n"), "has the shorter form `\\n`");
    rejects(&with_head("str s0 \"\\x5c\"\n"), "has the shorter form `\\\\`");
    rejects(&with_head("str s0 \"\\q\"\n"), "t.ir:2:9: error: unknown escape");
    rejects(&with_head("str s0 \"abc\n"), "t.ir:2:8: error: unterminated string");
    rejects(&with_head("str s0 \"\u{e9}\"\n"), "t.ir:2:9: error: byte 0xc3 in a string is written `\\xc3`");
    rejects(&with_head("type t0 bool \u{e9}\n"), "t.ir:2:14: error: unexpected byte 0xc3");
    rejects(
        &with_head("fn @0 a() {\nb0():\n  %1a = slot t0\n}\n"),
        "t.ir:4:5: error: `%1` must be followed by a space",
    );
    rejects(&with_head("main @1.u2\n"), "t.ir:2:10: error: `@1.u` must be followed");
    rejects(&with_head("type t0 bool $\n"), "t.ir:2:14: error: unexpected `$`");
    rejects(&with_head("data 0 0 x0\n"), "error: expected bytes `x..`, found `x0`");
}

#[test]
fn syntax_rules() {
    rejects(&with_head("frob 1 2\n"), "t.ir:2:1: error: unknown line kind `frob`");
    rejects(&with_head("fn @0 a() {\nb0():\n  %0 = frob t0\n"), "t.ir:4:8: error: unknown op `frob`");
    rejects(
        &with_head("fn @0 a() {\nb0():\n  %0 = intrinsic.vec.add t0\n"),
        "unknown op `intrinsic.vec.add`",
    );
    rejects(
        &with_head("fn @0 a() {\nb0():\n  %2 = add t0 %0\n"),
        "t.ir:4:17: error: wrong arity: `add` takes 2 operands, found the end of the line",
    );
    rejects(
        &with_head("fn @0 a() {\nb0():\n  %2 = add t0 %0 %1 %1\n"),
        "t.ir:4:21: error: wrong arity: `add` takes 2 operands, found `%1`",
    );
    rejects(
        &with_head("fn @0 a() {\nb0():\n  %2 = neg t0 %0 !3 4\n"),
        "unexpected `4` after a complete line",
    );
    rejects(&with_head("fn @0 a() {\nb0():\n  store () %0\n"), "wrong arity: `store` takes 2 operands");
    rejects(
        &with_head("fn @0 a() {\nb0():\n  %1 = slot t0 %0\n"),
        "wrong arity: `slot` takes 0 operands, found `%0`",
    );
    rejects(
        &with_head("fn @0 a() {\nb0():\n  %1 = addr.field t0 %0 %1\n"),
        "t.ir:4:25: error: expected an integer, found `%1`",
    );
    rejects(&with_head("fn @0 a() {\nb0():\n  %1 = add %0 %0\n"), "expected a type `tN`, found `%0`");
    rejects(&with_head("fn @0 a() {\nb0():\n  store t0 %0 %1\n"), "expected `(`, found `t0`");
    rejects(&with_head("fn @0 a() {\nb0():\n  %1 = store () %0 %1\n"), "unknown op `store`");
    rejects(&with_head("main @0 @1\n"), "t.ir:2:9: error: unexpected `@1` after a complete line");
    rejects(&with_head("decl d0 struct 5\n"), "t.ir:2:16: error: expected a path, found `5`");
    rejects(&with_head("type t0 ref mut foo\n"), "expected a type `tN`, found `foo`");
}

#[test]
fn header_rules() {
    rejects(
        "stave.ir 3 \"x86_64-linux-v2\" debug checked\n",
        "t.ir:1:10: error: IR text version 3 is not read here",
    );
    rejects(
        "stave.ir 4 \"x86_64-linux\" debug checked\n",
        "t.ir:1:12: error: target `x86_64-linux` is written by its canonical name `x86_64-linux-v2`",
    );
    rejects("stave.ir 4 \"riscv\" debug checked\n", "unknown target `riscv`");
    rejects(
        "stave.ir 4 \"x86_64-linux-v2\" debug opt\n",
        "t.ir:1:36: error: level `opt` exists only with mode `release`",
    );
}

#[test]
fn canonical_spelling_rules() {
    rejects(
        &with_head("decl d0 struct \"app.P\"\n"),
        "t.ir:2:16: error: path `app.P` has the Word shape: it is written bare",
    );
    rejects(
        &with_head("fn @0 a() needs(sse42, avx2)\n"),
        "t.ir:2:17: error: feature list is not canonical (implied members left out, in feature order): write `avx2`",
    );
    rejects(&with_head("fn @0 a() needs(fma, avx2)\n"), "feature list is not canonical");
    rejects(&with_head("type t0 fntype -> t0 avx2 avx2\n"), "write `avx2`");
    rejects(&with_head("type t0 int s 7\n"), "t.ir:2:15: error: an int width is 8, 16, 32, 64 or `size`");
    rejects(&with_head("type t0 float b32\n"), "t.ir:2:15: error: a float width is 16, 32, 64 or `b16`");
    rejects(&with_head("type t0 float 8\n"), "a float width is");
    rejects(
        &with_head("fn @0 a() {\nb0():\n  ret bf16 0x3f800000\n"),
        "t.ir:4:12: error: a `bf16` constant has 4 hex digits",
    );
    rejects(
        &with_head("type t0 bool\nstatic 0 t0 a.S\ndata 0 60 x0102030405\n"),
        "t.ir:4:8: error: a `data` line lies within one 64-byte block",
    );
    rejects(
        &with_head("type t0 bool\nstatic 0 t0 a.S\ndata 0 0 x0001\n"),
        "a `data` line begins and ends with a nonzero byte",
    );
    rejects(
        &with_head("main @1.4294967295\n"),
        "t.ir:2:6: error: `@1.4294967295`: the number 4294967295 is spelled `u`",
    );
    rejects(
        &with_head("type t0 array t0 99999999999999999999999999999999999999999\n"),
        "error: integer `99999999999999999999999999999999999999999` is out of range",
    );
    rejects(
        &with_head("site 4294967296 \"f\" 1 1 a\n"),
        "t.ir:2:6: error: a site row `4294967296` is out of range 0..=4294967295",
    );
    rejects(
        &with_head("type t0 bool\nstatic 0 t0 a.S\nref 0 0 static 0 -1\n"),
        "an addend `-1` is out of range",
    );
    rejects(&with_head("type t99999999999 bool\n"), "`t99999999999` is out of range");
    rejects(&with_head("type t0 mask 300 4\n"), "a mask width `300` is out of range 0..=255");
    rejects(&with_head("nodes @0 1 1\n"), "the nodes of a fn are listed ascending");
    rejects(&with_head("site 0 \"\\xff\" 1 1 a\n"), "a site file is not UTF-8");
}

#[test]
fn section_rules() {
    rejects("", "t.ir:1:1: error: the file is empty");
    rejects("type t0 bool\n", "t.ir:1:1: error: the file begins with the `stave.ir` header line");
    rejects(&with_head(HEAD), "t.ir:2:1: error: duplicate `stave.ir` header line");
    rejects(
        &with_head("str s0 \"a\"\ntype t0 bool\n"),
        "t.ir:3:1: error: `type` line out of section order: `type` lines come before `str` lines",
    );
    rejects(
        &with_head("type t1 bool\n"),
        "t.ir:2:1: error: type t1 out of order: type lines are t0, t1, ... (expected t0)",
    );
    rejects(&with_head("str s0 \"a\"\nstr s0 \"b\"\n"), "t.ir:3:1: error: str s0 out of order");
    rejects(&with_head("site 1 \"f\" 1 1 a\n"), "site 1 out of order");
    rejects(&with_head("type t0 bool\nstatic 1 t0 a.S\n"), "static 1 out of order");
    rejects(&with_head("decl d2 struct a.A\ndecl d1 struct a.B\n"), "t.ir:3:1: error: decl d1 out of order");
    rejects(&with_head("decl d2 struct a.A\ndecl d2 struct a.B\n"), "decl d2 out of order");
    rejects(
        &with_head(
            "decl d0 struct a.A\ntype t0 adt d0\ntype t1 adt d0 t0\nshape t1 struct\nshape t0 struct\n",
        ),
        "t.ir:6:1: error: shape of t0 out of order",
    );
    rejects(&with_head("fn @0 a()\nmain @0\nmain @0\n"), "`main` line out of section order");
    rejects(&with_head("main @0\nmain @0\n"), "t.ir:3:1: error: duplicate `main` line");
    rejects(&with_head("decl d0 struct a.C\ncell d0\ncell d0\n"), "duplicate `cell` line");
    rejects(&with_head("runstack 1\nruntack 2\n"), "unknown line kind `runtack`");
    rejects(
        &with_head("runstack 1\nruntack 2\n".replace("runtack", "runstack").as_str()),
        "duplicate `runstack` line",
    );
    rejects(&with_head("truncated\ntruncated\n"), "duplicate `truncated` line");
    rejects(
        &with_head("truncated\nruntack 2\n".replace("runtack", "runstack").as_str()),
        "`runstack` line out of section order",
    );
    rejects(&with_head("node 1\n"), "node 1 out of order");
    rejects(
        &with_head("node 0\nnode 1\nedge 1 0 call\nedge 0 1 call\n"),
        "t.ir:5:1: error: `edge` lines ascend by (from, to)",
    );
    rejects(
        &with_head("node 0\nnodes @1 0\nnodes @0 0\nfn @0 a()\nfn @1 b()\n"),
        "t.ir:4:1: error: `nodes` lines ascend by instance id",
    );
}

#[test]
fn static_rules() {
    rejects(
        &with_head("type t0 bool\nstatic 0 t0 a.S\ndata 1 0 x01\n"),
        "t.ir:4:1: error: `data` line of static 1 outside the lines of static 1",
    );
    rejects(
        &with_head("type t0 bool\nstatic 0 t0 a.S\nref 0 0 s0 0\ndata 0 0 x01\n"),
        "`data` line of static 0 after its `ref` lines",
    );
    rejects(
        &with_head("type t0 int u 8\ntype t1 array t0 200\nstatic 0 t1 a.S\ndata 0 64 x01\ndata 0 70 x01\n"),
        "t.ir:6:1: error: `data` lines of static 0 ascend by offset, one per 64-byte block",
    );
    rejects(
        &with_head(
            "type t0 int u 64\ntype t1 array t0 4\nstr s0 \"a\"\nstatic 0 t1 a.S\nref 0 8 s0 0\nref 0 0 s0 0\n",
        ),
        "t.ir:7:1: error: `ref` lines of static 0 ascend by offset",
    );
    rejects(
        &with_head("type t0 int u 8\ntype t1 array t0 4\nstatic 0 t1 a.S\ndata 0 2 x0102030405\n"),
        "t.ir:5: verify: static 0: `data` bytes at 2..7 lie past its size 4",
    );
    rejects(
        &with_head("type t0 int u 8\ntype t1 array t0 16\nstr s0 \"a\"\nstatic 0 t1 a.S\nref 0 0 s0 0\n"),
        "t.ir:5: verify: static 0: address words in a type aligned to 1",
    );
}

#[test]
fn id_rules() {
    rejects(&with_head("type t0 ref t9\n"), "t.ir:2:13: error: t9 names no type line");
    rejects(
        &with_head("type t0 int u 64\ntype t1 array t0 1\nstatic 0 t1 a.S\nref 0 0 s3 0\n"),
        "t.ir:5:9: error: s3 names no str line",
    );
    rejects(&with_head("fn @0 a() site 2\n"), "t.ir:2:16: error: site row 2 names no site line");
    rejects(
        &with_head("type t0 int u 64\ntype t1 array t0 1\nstatic 0 t1 a.S\nref 0 0 static 4 0\n"),
        "t.ir:5:16: error: static 4 names no static line",
    );
    rejects(&with_head("type t0 adt d5\n"), "t.ir:2:13: error: d5 names no decl line");
    rejects(&with_head("cell d1\n"), "d1 names no decl line");
    rejects(&with_head("node 0\nedge 0 3 call\n"), "t.ir:3:8: error: node 3 names no node line");
    rejects(&with_head("main @4\n"), "t.ir:2:6: error: `main` names @4, which heads no fn");
    rejects(
        &with_head("nodes @4 0\nfn @0 a()\n".replace("nodes", "node 0\nnodes").as_str()),
        "`nodes` names @4, which heads no fn",
    );
    rejects(&with_head("fn @0 a() {\nb0():\n  call () @7\n  ret\n}\n"), "t.ir:4:11: error: @7 heads no fn");
    rejects(
        &with_head("type t0 bool\nfn @0 a() {\nb0():\n  ret %3\n}\n"),
        "t.ir:5:7: error: %3 is not a value of fn @0",
    );
    rejects(&with_head("fn @0 a() {\nb0():\n  br b4()\n}\n"), "t.ir:4:6: error: b4 is not a block of fn @0");
    rejects(
        &with_head("fn @0 a() {\nb0():\n  br b1()\nb1():\n  br b1()\nb1():\n  ret\n}\n"),
        "t.ir:7:1: error: block b1 is defined twice in fn @0",
    );
    rejects(
        &with_head("type t0 bool\nfn @0 a(t0) {\nb0(%0: t0):\n  %0 = not t0 %0\n  ret\n}\n"),
        "t.ir:5:3: error: value %0 is defined twice in fn @0",
    );
    rejects(
        &with_head("decl d0 struct a.A\n"),
        "t.ir:2:1: error: decl d0 is named by no `adt` type and no `cell` line",
    );
    rejects(&with_head("type t0 bool\ntype t1 bool\n"), "t.ir:3:1: error: type t1 has the key of t0");
    rejects(
        &with_head("type t0 bool\nshape t0 struct t0\n"),
        "t.ir:3:1: error: shape of t0, which is not an `adt` type",
    );
    rejects(
        &with_head("decl d0 enum a.E\ntype t0 adt d0\nshape t0 struct\n"),
        "t.ir:4:1: error: shape of t0 is a struct, its decl d0 a enum",
    );
    rejects(
        &with_head("fn @0 a()\nfn @0 b()\n"),
        "t.ir:3:1: error: fn @0 is defined twice (first at line 2)",
    );
    rejects(
        &with_head("fn @0 app.f() known\n"),
        "t.ir:2:15: error: `known`: `app.f` is the path of no compiler-known item",
    );
}

#[test]
fn body_rules() {
    rejects(
        &with_head("fn @0 a() {\nb1():\n  ret\n}\n"),
        "t.ir:3:1: error: the body of fn @0 begins with block b0, not b1",
    );
    rejects(&with_head("fn @0 a() {\n}\n"), "t.ir:3:1: error: the body of fn @0 has no block");
    rejects(
        &with_head("fn @0 a() {\nb0():\n  ret\nb1():\n}\n"),
        "t.ir:6:1: error: `}` before the terminator of the last block",
    );
    rejects(
        &with_head("fn @0 a() {\nb0():\nb1():\n  ret\n}\n"),
        "t.ir:4:1: error: block b1 begins before block b0 has its terminator",
    );
    rejects(&with_head("fn @0 a() {\nb0():\n  ret\n  ret\n}\n"), "t.ir:5:3: error: a second terminator");
    rejects(
        &with_head("fn @0 a() {\nb0():\n  ret\n  panic.bounds ()\n}\n"),
        "t.ir:5:3: error: instruction after the terminator of its block",
    );
    rejects(&with_head("fn @0 a() {\n  ret\n"), "t.ir:3:3: error: terminator before the first block header");
    rejects(&with_head("fn @0 a() {\n  panic.bounds ()\n"), "instruction before the first block header");
    rejects(&with_head("fn @0 a()\nb0():\n"), "t.ir:3:1: error: block header outside a fn body");
    rejects(&with_head("  panic.bounds ()\n"), "t.ir:2:3: error: instruction outside a fn body");
    rejects(&with_head("  ret\n"), "terminator outside a fn body");
    rejects(&with_head("}\n"), "t.ir:2:1: error: `}` outside a fn body");
    rejects(
        &with_head("fn @0 a() {\nb0():\n  ret\n"),
        "t.ir:2:1: error: the body of fn @0 is not closed by `}`",
    );
    rejects(
        &with_head("fn @0 a() {\nb0():\n  ret\nfn @1 b()\n"),
        "t.ir:5:1: error: `fn` line inside the body of fn @0",
    );
    rejects(
        &with_head("fn @0 a() {\nb0():\n  ret\nb1():\n  ret\n}\n"),
        "t.ir:5:1: error: block b1 of fn @0 is unreachable from b0",
    );
}

/// The witness checker makes unchecked entries: a `lowered` text holds none, a `checked` one may.
#[test]
fn an_unchecked_entry_is_held_only_above_level_lowered() {
    let fns = "type t0 bool\nfn @0 a() {\nb0():\n  ret\n}\nfn @0.u a() {\nb0():\n  ret\n}\n";
    rejects(
        &format!("stave.ir 4 \"x86_64-linux-v2\" debug lowered\n{fns}"),
        "t.ir:7:1: error: fn @0.u is an unchecked entry, which a `lowered` module does not hold",
    );
    let l = load(&format!("stave.ir 4 \"x86_64-linux-v2\" debug checked\n{fns}"));
    assert_eq!(l.module.funcs[1].instance, InstanceId(vec![0, InstanceId::UNCHECKED_ENTRY]));
}

#[test]
fn claim_rules() {
    let f = "fn @0 a() {\nb0():\n  ret\n}\n";
    rejects(
        &format!("stave.ir 4 \"x86_64-linux-v2\" debug lowered\n{f}claim @0 post zero <= zero 0\n"),
        "t.ir:6:1: error: no `claim` line at level `lowered`",
    );
    rejects(
        &with_head(&format!("{f}claim @1 post zero <= zero 0\n")),
        "t.ir:6:7: error: claim of @1 after fn @0",
    );
    rejects(
        &with_head("fn @0 a()\nclaim @0 post zero <= zero 0\n"),
        "t.ir:3:1: error: claim of fn @0, which has no body",
    );
    rejects(
        &with_head(&format!("{f}claim @0 post zero <= zero 0\nclaim @0 pre zero <= zero 0\n")),
        "t.ir:7:1: error: a `pre` claim after a `post` claim",
    );
    rejects(
        &with_head("claim @0 post zero <= zero 0\n"),
        "t.ir:2:1: error: `claim` line before the first fn",
    );
    rejects(
        &with_head("fn @0 a() {\nb0():\nclaim @0 post zero <= zero 0\n"),
        "t.ir:4:1: error: `claim` line inside the body of fn @0",
    );
    // a row names a param of its fn, in either term and either kind
    let g = "type t0 int u size\nfn @0 a(t0) -> t0 {\nb0(%0: t0):\n  ret %0\n}\n";
    for row in ["post result <= p 0 0", "pre zero <= p 0 3", "pre checked p 0 <= zero 9"] {
        load(&with_head(&format!("{g}claim @0 {row}\n")));
    }
    for row in ["post result <= p 1 0", "pre zero <= lenp 7 0", "pre checked p 4294967295 <= zero 9"] {
        rejects(&with_head(&format!("{g}claim @0 {row}\n")), "t.ir:3: verify: claim names param ");
    }
}

#[test]
fn verifier_errors_name_the_line_they_are_about() {
    // an instruction
    let src = with_head(
        "type t0 int s 32\ntype t1 bool\nfn @0 a(t0) {\nb0(%0: t0):\n  %1 = add t1 %0 %0\n  ret\n}\n",
    );
    let es = rejects(&src, "t.ir:6: verify: ");
    assert!(es.iter().all(|e| e.kind == ErrorKind::Verify));
    // a terminator
    rejects(
        &with_head("type t0 int s 32\ntype t1 bool\nfn @0 a(t1) -> t0 {\nb0(%0: t1):\n  ret %0\n}\n"),
        "t.ir:6: verify: ",
    );
    // the entry block's params
    rejects(
        &with_head("type t0 int s 32\nfn @0 a(t0) {\nb0():\n  ret\n}\n"),
        "t.ir:4: verify: b0 params do not match the fn params",
    );
    // a type
    rejects(
        &with_head("type t0 bool\ntype t1 ref t2\ntype t2 tuple t1\n"),
        "t.ir:3: verify: t1: the type is a component of itself",
    );
}

#[test]
fn the_audit_names_the_unguarded_access() {
    let src = with_head(
        "type t0 int s 32
type t1 slice t0
type t2 ref t1
type t3 ref t0
fn @0 a(t2) -> t0 {
b0(%0: t2):
  %1 = addr.elem t3 %0 5
  %2 = load t0 %1
  ret %2
}
",
    );
    let es = rejects(&src, "t.ir:8: verify: ");
    assert_eq!(es[0].kind, ErrorKind::Audit);
    assert!(es[0].msg.contains("access without a bounds check or proof"), "{}", es[0].msg);
}

/// `body` after a release header of `level` and the types of the element pointer cases: `t3` a
/// `&[u64]`, `t4` its element pointer `*const u64`, `t5` a `&u64`. The fn header is line 8.
fn elem_ptr_module(level: &str, body: &str) -> String {
    format!(
        "stave.ir 4 \"x86_64-linux-v2\" release {level}
type t0 int u size
type t1 int u 64
type t2 slice t1
type t3 ref t2
type t4 ptr const t1
type t5 ref t1
{body}"
    )
}

const LEVELS: [&str; 3] = ["lowered", "checked", "opt"];

/// The levels at which loading runs the audit; at `opt` a body it refuses loads.
const AUDITED: [&str; 2] = ["lowered", "checked"];

const ELEM_PTR_MISUSE: &str = "ElemPtr access: a slice.ptr result must point to the slice's element type";

/// An element access through a slice's element pointer (`slice.ptr`) is an access of the slice:
/// without a check it is refused where the audit runs, with one it loads at every level.
#[test]
fn an_access_through_a_slice_element_pointer_needs_a_check() {
    let unchecked = "fn @0 main.get(t3, t0) -> t1 {
b0(%0: t3, %1: t0):
  %2 = slice.ptr t4 %0
  %3 = addr.elem t5 %2 %1
  %4 = load t1 %3
  ret %4
}
";
    let checked = "fn @0 main.get(t3, t0) -> t1 {
b0(%0: t3, %1: t0):
  %2 = slice.len t0 %0
  check.bounds () %1 %2
  %3 = slice.ptr t4 %0
  %4 = addr.elem t5 %3 %1
  %5 = load t1 %4
  ret %5
}
";
    let vec_unchecked = "type t6 vec t1 4
fn @0 main.get(t3, t0) -> t6 {
b0(%0: t3, %1: t0):
  %2 = slice.ptr t4 %0
  %3 = vec.load t6 %2 %1
  ret %3
}
";
    let vec_checked = "type t6 vec t1 4
fn @0 main.get(t3, t0) -> t6 {
b0(%0: t3, %1: t0):
  %2 = slice.len t0 %0
  %3 = sub.sat t0 %2 3
  check.bounds () %1 %3
  %4 = slice.ptr t4 %0
  %5 = vec.load t6 %4 %1
  ret %5
}
";
    for level in AUDITED {
        let es = rejects(
            &elem_ptr_module(level, unchecked),
            "t.ir:11: verify: Elem access without a bounds check or proof",
        );
        assert_eq!(es[0].kind, ErrorKind::Audit);
        rejects(
            &elem_ptr_module(level, vec_unchecked),
            "t.ir:12: verify: Vector access without a bounds check or proof",
        );
    }
    for level in LEVELS {
        load(&elem_ptr_module(level, checked));
        load(&elem_ptr_module(level, vec_checked));
    }
    load(&elem_ptr_module("opt", unchecked));
    load(&elem_ptr_module("opt", vec_unchecked));
}

/// A slice's element pointer goes nowhere the audit cannot follow it: every use other than an
/// element access of the slice, a prefetch, `slice.make` with the slice's length, or a cast to an
/// int is refused at the `slice.ptr` (line 10), and so is one typed as a pointer to another type.
#[test]
fn a_slice_element_pointer_used_otherwise_is_refused() {
    let cases = [
        (
            "a block argument",
            "fn @0 main.get(t3, t0) -> t1 {
b0(%0: t3, %1: t0):
  %2 = slice.ptr t4 %0
  br b1(%2)
b1(%3: t4):
  %4 = addr.elem t5 %3 %1
  %5 = load t1 %4
  ret %5
}
",
        ),
        (
            "stored and loaded back",
            "type t6 ref mut t4
fn @0 main.get(t3, t0) -> t1 {
b0(%0: t3, %1: t0):
  %2 = slot t6
  %3 = slice.ptr t4 %0
  store () %2 %3
  %4 = load t4 %2
  %5 = addr.elem t5 %4 %1
  %6 = load t1 %5
  ret %6
}
",
        ),
        (
            "a call argument",
            "fn @0 main.get(t3, t0) -> t1 {
b0(%0: t3, %1: t0):
  %2 = slice.ptr t4 %0
  %3 = call t1 @1 %2 %1
  ret %3
}
fn @1 main.at(t4, t0) -> t1 {
b0(%0: t4, %1: t0):
  %2 = addr.elem t5 %0 %1
  %3 = load t1 %2
  ret %3
}
",
        ),
        (
            "a cast to a pointer to an array",
            "type t6 array t1 1000
type t7 ref t6
fn @0 main.get(t3) -> t1 {
b0(%0: t3):
  %1 = slice.ptr t5 %0
  %2 = cast t7 %1
  %3 = addr.elem t5 %2 999
  %4 = load t1 %3
  ret %4
}
",
        ),
        (
            "a load",
            "fn @0 main.get(t3) -> t1 {
b0(%0: t3):
  %1 = slice.ptr t4 %0
  %2 = load t1 %1
  ret %2
}
",
        ),
        (
            "a store",
            "type t6 ref mut t2
type t7 ptr mut t1
fn @0 main.put(t6, t1) {
b0(%0: t6, %1: t1):
  %2 = slice.ptr t7 %0
  store () %2 %1
  ret
}
",
        ),
        (
            "slice.make with another length",
            "fn @0 main.get(t3, t0) -> t1 {
b0(%0: t3, %1: t0):
  %2 = slice.ptr t5 %0
  %3 = slice.make t3 %2 1000
  %4 = slice.len t0 %3
  check.bounds () %1 %4
  %5 = addr.elem t5 %3 %1
  %6 = load t1 %5
  ret %6
}
",
        ),
        (
            "a select",
            "type t6 bool
fn @0 main.get(t3, t6, t4) -> t1 {
b0(%0: t3, %1: t6, %2: t4):
  %3 = slice.ptr t4 %0
  %4 = select t4 %1 %3 %2
  %5 = addr.elem t5 %4 5
  %6 = load t1 %5
  ret %6
}
",
        ),
        (
            "a return",
            "fn @0 main.get(t3) -> t4 {
b0(%0: t3):
  %1 = slice.ptr t4 %0
  ret %1
}
",
        ),
        (
            "a pointer to another element type",
            "type t6 int u 8
type t7 slice t6
type t8 ref t7
fn @0 main.get(t8, t0) -> t1 {
b0(%0: t8, %1: t0):
  %2 = slice.len t0 %0
  check.bounds () %1 %2
  %3 = slice.ptr t4 %0
  %4 = addr.elem t5 %3 %1
  %5 = load t1 %4
  ret %5
}
",
        ),
    ];
    for (what, body) in cases {
        for level in AUDITED {
            let src = elem_ptr_module(level, body);
            let line = src.lines().position(|l| l.contains("= slice.ptr")).unwrap() + 1;
            let es = rejects(&src, &format!("t.ir:{line}: verify: {ELEM_PTR_MISUSE}"));
            assert_eq!(es[0].kind, ErrorKind::Audit, "{what} at {level}");
        }
        load(&elem_ptr_module("opt", body));
    }
    let field = "stave.ir 4 \"x86_64-linux-v2\" release lowered
type t0 int u 64
type t1 tuple t0 t0
type t2 slice t1
type t3 ref t2
type t4 ptr const t1
type t5 ref t0
fn @0 main.get(t3) -> t0 {
b0(%0: t3):
  %1 = slice.ptr t4 %0
  %2 = addr.field t5 %1 1
  %3 = load t0 %2
  ret %3
}
";
    rejects(field, &format!("t.ir:10: verify: {ELEM_PTR_MISUSE}"));
}

/// The uses of a slice's element pointer that read no element load at every level.
#[test]
fn a_slice_element_pointer_that_reads_no_element_loads() {
    let body = "fn @0 main.parts(t3, t0) -> t3 {
b0(%0: t3, %1: t0):
  %2 = slice.ptr t5 %0
  %3 = slice.len t0 %0
  %4 = slice.make t3 %2 %3
  mem.prefetch_read_l1 () %2 %1
  %5 = cast t0 %2
  ret %4
}
";
    for level in LEVELS {
        load(&elem_ptr_module(level, body));
    }
}

/// `addr.elem` on a raw pointer to an array is an access of the array like one on a reference.
#[test]
fn an_access_through_a_raw_pointer_to_an_array_needs_a_check() {
    let access = |guard: &str, index: &str| {
        elem_ptr_module(
            "lowered",
            &format!(
                "type t6 array t1 4
type t7 ref t6
type t8 ptr mut t6
fn @0 main.get(t7, t0) -> t1 {{
b0(%0: t7, %1: t0):
  %2 = cast t8 %0
{guard}  %3 = addr.elem t5 %2 {index}
  %4 = load t1 %3
  ret %4
}}
"
            ),
        )
    };
    rejects(&access("", "7"), "t.ir:14: verify: Elem access without a bounds check or proof");
    rejects(&access("", "%1"), "t.ir:14: verify: Elem access without a bounds check or proof");
    load(&access("", "3"));
    load(&access("  check.bounds () %1 4\n", "%1"));
}

/// `addr.elem` through a reference rejects signed values and negative constants at every level;
/// through a raw pointer to an array or `slice.ptr`, the audit rejects negative constants and
/// signed values without a `0 <= idx` proof.
#[test]
fn an_elem_access_rejects_signed_reference_indices_and_negative_bounds() {
    let ref_bad = [
        "type t6 int s 64\nfn @0 main.get(t3, t6) -> t1 {\nb0(%0: t3, %1: t6):\n  %2 = addr.elem t5 %0 %1\n  %3 = load t1 %2\n  ret %3\n}\n",
        "fn @0 main.get(t3) -> t1 {\nb0(%0: t3):\n  %1 = addr.elem t5 %0 -1\n  %2 = load t1 %1\n  ret %2\n}\n",
    ];
    for body in ref_bad {
        for level in LEVELS {
            let src = elem_ptr_module(level, body);
            let line = line_of(&src, "addr.elem");
            let es = rejects(
                &src,
                &format!(
                    "t.ir:{line}: verify: element index of a reference must be an unsigned int (a constant below 2^64)"
                ),
            );
            assert_eq!(es[0].kind, ErrorKind::Verify, "{level}");
        }
    }

    // Raw pointer to `[u64; 200]`: `-1` and unproved `i8` fail the audit; `i8` with `i < 0 -> trap`
    // loads everywhere.
    let raw_neg = "type t6 array t1 200
type t7 ref t6
type t8 ptr const t6
fn @0 main.get(t7) -> t1 {
b0(%0: t7):
  %1 = cast t8 %0
  %2 = addr.elem t4 %1 -1
  %3 = load t1 %2
  ret %3
}
";
    let raw_i8_unguarded = "type t6 array t1 200
type t7 ref t6
type t8 ptr const t6
type t9 int s 8
fn @0 main.get(t7, t9) -> t1 {
b0(%0: t7, %1: t9):
  %2 = cast t8 %0
  %3 = addr.elem t4 %2 %1
  %4 = load t1 %3
  ret %4
}
";
    let raw_i8_guarded = "type t6 array t1 200
type t7 ref t6
type t8 ptr const t6
type t9 int s 8
type t10 bool
fn @0 main.get(t7, t9) -> t1 {
b0(%0: t7, %1: t9):
  %2 = lt t10 %1 0
  cbr %2 b1() b2()
b1():
  panic.bounds ()
  unreachable
b2():
  %3 = cast t8 %0
  %4 = addr.elem t4 %3 %1
  %5 = load t1 %4
  ret %5
}
";
    refused_where_audited(raw_neg, "addr.elem", ELEM_UNGUARDED);
    refused_where_audited(raw_i8_unguarded, "addr.elem", ELEM_UNGUARDED);
    loads_everywhere(raw_i8_guarded);
}

/// The line number (from 1) of the first line of `src` containing `needle`.
fn line_of(src: &str, needle: &str) -> usize {
    src.lines().position(|l| l.contains(needle)).unwrap_or_else(|| panic!("no {needle:?} in:\n{src}")) + 1
}

/// `body` loads at every level.
fn loads_everywhere(body: &str) {
    for level in LEVELS {
        load(&elem_ptr_module(level, body));
    }
}

/// `body` is refused by the audit at the first line containing `at`, with `msg`, at every level
/// that runs it, and loads at `opt`.
fn refused_where_audited(body: &str, at: &str, msg: &str) {
    for level in AUDITED {
        let src = elem_ptr_module(level, body);
        let es = rejects(&src, &format!("t.ir:{}: verify: {msg}", line_of(&src, at)));
        assert_eq!(es[0].kind, ErrorKind::Audit, "{level}");
    }
    load(&elem_ptr_module("opt", body));
}

/// Level `opt` is trusted as the release passes' output: loading it runs no audit. The same
/// body is refused at the levels below.
#[test]
fn level_opt_loads_without_the_audit() {
    let body = "type t0 int s 32
type t1 slice t0
type t2 ref t1
type t3 ref t0
fn @0 a(t2) -> t0 {
b0(%0: t2):
  %1 = addr.elem t3 %0 5
  %2 = load t0 %1
  ret %2
}
";
    let head = |level: &str| format!("stave.ir 4 \"x86_64-linux-v2\" release {level}\n{body}");
    assert_eq!(load(&head("opt")).header.level, Level::Opt);
    for level in ["checked", "lowered"] {
        let es = rejects(&head(level), "t.ir:8: verify: ");
        assert_eq!(es[0].kind, ErrorKind::Audit, "{level}");
    }
}

const ELEM_UNGUARDED: &str = "Elem access without a bounds check or proof";

/// A slice of arrays `s: &[[u64; 4]]`: an index through its element pointer would count the
/// `u64`s of `s[0]`, which need not exist, so every access through it is refused, whatever the
/// index or check; `s[i][3]` (an access of `s`, then one of the array it yields) loads.
#[test]
fn an_access_through_the_element_pointer_of_a_slice_of_arrays_is_refused() {
    let types = "type t6 array t1 4
type t7 slice t6
type t8 ref t7
type t9 ptr const t6
type t10 ref t6
type t11 vec t1 4
";
    refused_where_audited(
        &format!(
            "{types}fn @0 main.get(t8) -> t1 {{
b0(%0: t8):
  %1 = slice.ptr t9 %0
  %2 = addr.elem t5 %1 3
  %3 = load t1 %2
  ret %3
}}
"
        ),
        "addr.elem",
        ELEM_UNGUARDED,
    );
    refused_where_audited(
        &format!(
            "{types}fn @0 main.get(t8, t0) -> t1 {{
b0(%0: t8, %1: t0):
  check.bounds () %1 4
  %2 = slice.ptr t9 %0
  %3 = addr.elem t5 %2 %1
  %4 = load t1 %3
  ret %4
}}
"
        ),
        "addr.elem",
        ELEM_UNGUARDED,
    );
    refused_where_audited(
        &format!(
            "{types}fn @0 main.get(t8) -> t11 {{
b0(%0: t8):
  %1 = slice.ptr t9 %0
  %2 = vec.load t11 %1 0
  ret %2
}}
"
        ),
        "vec.load",
        "Vector access without a bounds check or proof",
    );
    loads_everywhere(&format!(
        "{types}fn @0 main.get(t8, t0) -> t1 {{
b0(%0: t8, %1: t0):
  %2 = slice.len t0 %0
  check.bounds () %1 %2
  %3 = addr.elem t10 %0 %1
  %4 = addr.elem t5 %3 3
  %5 = load t1 %4
  ret %5
}}
"
    ));
}

/// The result of an element access points to one element: an `addr.elem` on it, as on any
/// pointer to one element the function derived itself or was passed, is an access with nothing
/// to check against. Only a raw pointer read from memory or returned by a call (through
/// pointer-to-pointer casts) is unsafe pointer arithmetic, no access.
#[test]
fn pointer_arithmetic_on_a_pointer_to_one_element_is_refused_unless_it_comes_from_memory_or_a_call() {
    let refused = [
        // a checked access through the element pointer, moved on by a second `addr.elem`
        "fn @0 main.get(t3, t0) -> t1 {
b0(%0: t3, %1: t0):
  %2 = slice.len t0 %0
  check.bounds () %1 %2
  %3 = slice.ptr t4 %0
  %4 = addr.elem t4 %3 %1
  %5 = addr.elem t5 %4 1000
  %6 = load t1 %5
  ret %6
}
",
        // the same straight on the slice
        "fn @0 main.get(t3, t0) -> t1 {
b0(%0: t3, %1: t0):
  %2 = slice.len t0 %0
  check.bounds () %1 %2
  %3 = addr.elem t4 %0 %1
  %4 = addr.elem t5 %3 3
  %5 = load t1 %4
  ret %5
}
",
        // a raw parameter
        "fn @0 main.get(t4, t0) -> t1 {
b0(%0: t4, %1: t0):
  %2 = addr.elem t5 %0 %1
  %3 = load t1 %2
  ret %3
}
",
        // a reference cast to a raw pointer
        "type t6 array t1 4
type t7 ref t6
fn @0 main.get(t7) -> t1 {
b0(%0: t7):
  %1 = cast t4 %0
  %2 = addr.elem t5 %1 1000
  %3 = load t1 %2
  ret %3
}
",
        // a pointer read from memory, passed through a block parameter
        "type t6 ref t4
fn @0 main.get(t6, t0) -> t1 {
b0(%0: t6, %1: t0):
  %2 = load t4 %0
  br b1(%2)
b1(%3: t4):
  %4 = addr.elem t5 %3 %1
  %5 = load t1 %4
  ret %5
}
",
    ];
    for body in refused {
        let at = body.lines().find(|l| l.contains("addr.elem t5")).unwrap().trim();
        refused_where_audited(body, at, ELEM_UNGUARDED);
    }
    let unsafe_arith = [
        // read from memory
        "type t6 ref t4
fn @0 main.get(t6, t0) -> t1 {
b0(%0: t6, %1: t0):
  %2 = load t4 %0
  %3 = addr.elem t5 %2 %1
  %4 = load t1 %3
  ret %4
}
",
        // read from memory, then cast
        "type t6 int u 8
type t7 ptr mut t6
type t8 ref t7
fn @0 main.get(t8, t0) -> t1 {
b0(%0: t8, %1: t0):
  %2 = load t7 %0
  %3 = cast t4 %2
  %4 = addr.elem t5 %3 %1
  %5 = load t1 %4
  ret %5
}
",
        // returned by a call
        "fn @0 main.get(t0) -> t1 {
b0(%0: t0):
  %1 = call t4 @1
  %2 = addr.elem t5 %1 %0
  %3 = load t1 %2
  ret %3
}
fn @1 main.base() -> t4 symbol \"base\"
",
    ];
    for body in unsafe_arith {
        loads_everywhere(body);
    }
}

/// `slice.make` of a slice's element pointer and length keeps the slice's type up to dropped
/// mutability or alignment; a raised alignment only as the `Some` of `align_to`'s `select` on
/// the address.
#[test]
fn a_slice_rebuilt_from_its_parts_keeps_its_type() {
    let module = |level: &str, extra_types: &str, body: &str| {
        format!(
            "stave.ir 4 \"x86_64-linux-v2\" release {level}
decl d0 enum std.core.Option
type t0 int u size
type t1 float 32
type t2 slice t1
type t3 slice t1 align 16
type t4 ref t2
type t5 ref t3
type t6 ref t1
type t7 bool
type t8 adt d0 t5
type t9 ref mut t2
type t10 ref mut t1
type t11 ref mut t3
{extra_types}shape t8 enum | | t5
{body}"
        )
    };
    let rebuild = |from: &str, to: &str| {
        format!(
            "fn @0 main.re({from}) -> {to} {{
b0(%0: {from}):
  %1 = slice.ptr t6 %0
  %2 = slice.len t0 %0
  %3 = slice.make {to} %1 %2
  ret %3
}}
"
        )
    };
    let align_to = |cond: &str, yes: &str, no: &str| {
        format!(
            "fn @0 main.aligned(t4) -> t8 {{
b0(%0: t4):
  %1 = slice.ptr t6 %0
  %2 = cast t0 %1
  %3 = rem t0 %2 {cond}
  %4 = eq t7 %3 0
  %5 = slice.ptr t6 %0
  %6 = slice.len t0 %0
  %7 = slice.make t5 %5 %6
  %8 = enum.make t8 1 %7
  %9 = enum.make t8 0
  %10 = select t8 %4 {yes} {no}
  ret %10
}}
"
        )
    };
    // a mutable slice from a shared one's element pointer: the verifier's mutability rule, at
    // every level
    for to in ["t11", "t9"] {
        let body = rebuild("t4", to);
        for level in LEVELS {
            let src = module(level, "", &body);
            let line = line_of(&src, "slice.make");
            rejects(&src, &format!("t.ir:{line}: verify: mutable pointer from a shared pointer operand"));
        }
    }
    let refused = [rebuild("t4", "t5"), align_to("8", "%8", "%9"), align_to("16", "%9", "%8")];
    for body in &refused {
        load(&module("opt", "", body));
        for level in AUDITED {
            let src = module(level, "", body);
            // the `slice.ptr` the `slice.make` reads
            let line = line_of(
                &src,
                if body.contains("%5 = slice.ptr") { "%5 = slice.ptr" } else { "%1 = slice.ptr" },
            );
            let es = rejects(&src, &format!("t.ir:{line}: verify: {ELEM_PTR_MISUSE}"));
            assert_eq!(es[0].kind, ErrorKind::Audit, "{level}");
        }
    }
    let accepted =
        [rebuild("t4", "t4"), rebuild("t5", "t4"), rebuild("t9", "t4"), align_to("16", "%8", "%9")];
    for body in &accepted {
        for level in LEVELS {
            load(&module(level, "", body));
        }
    }

    // `align_to_form` requires an exact cast to `usize`/`u64` and a power-of-two divisor.
    let bad_cast_u8 = "fn @0 main.aligned(t4) -> t8 {
b0(%0: t4):
  %1 = slice.ptr t6 %0
  %2 = cast.wrap t12 %1
  %3 = rem t12 %2 16
  %4 = eq t7 %3 0
  %5 = slice.ptr t6 %0
  %6 = slice.len t0 %0
  %7 = slice.make t5 %5 %6
  %8 = enum.make t8 1 %7
  %9 = enum.make t8 0
  %10 = select t8 %4 %8 %9
  ret %10
}
";
    let bad_cast_wrap_usize = align_to("16", "%8", "%9").replace("cast t0 %1", "cast.wrap t0 %1");
    for (extra, bad_body) in [("type t12 int u 8\n", bad_cast_u8), ("", &bad_cast_wrap_usize)] {
        for level in AUDITED {
            let src = module(level, extra, bad_body);
            let line = line_of(&src, "%5 = slice.ptr");
            rejects(&src, &format!("t.ir:{line}: verify: {ELEM_PTR_MISUSE}"));
        }
    }
    let align_to_u64 = "fn @0 main.aligned(t4) -> t8 {
b0(%0: t4):
  %1 = slice.ptr t6 %0
  %2 = cast t12 %1
  %3 = rem t12 %2 16
  %4 = eq t7 %3 0
  %5 = slice.ptr t6 %0
  %6 = slice.len t0 %0
  %7 = slice.make t5 %5 %6
  %8 = enum.make t8 1 %7
  %9 = enum.make t8 0
  %10 = select t8 %4 %8 %9
  ret %10
}
";
    for level in LEVELS {
        load(&module(level, "type t12 int u 64\n", align_to_u64));
    }

    // Raw fat pointer mutability upgrade (`*const [T] -> *mut [T]`): exact cast to `*mut` elem
    // whose sole use is `slice.make` with `slice.len` and matching alignment passes, while `ref`
    // sources, raised alignment, and escaping `*mut` casts remain refused.
    let raw_upgrade_extra =
        "type t12 ptr const t2\ntype t13 ptr mut t2\ntype t14 ptr mut t1\ntype t15 ptr mut t3\n";
    let raw_upgrade_ok = "fn @0 main.raw_mut(t12) -> t13 {
b0(%0: t12):
  %1 = slice.ptr t6 %0
  %2 = cast t14 %1
  %3 = slice.len t0 %0
  %4 = slice.make t13 %2 %3
  ret %4
}
";
    for level in LEVELS {
        load(&module(level, raw_upgrade_extra, raw_upgrade_ok));
    }
    let raw_upgrade_bad_cases = [
        raw_upgrade_ok.replace("t12", "t4"),
        raw_upgrade_ok.replace("-> t13", "-> t15").replace("slice.make t13", "slice.make t15"),
        "fn @0 main.raw_escape(t12, t0) -> t1 {
b0(%0: t12, %1: t0):
  %2 = slice.ptr t6 %0
  %3 = cast t14 %2
  %4 = slice.len t0 %0
  %5 = slice.make t13 %3 %4
  %6 = addr.elem t10 %3 %1
  %7 = load t1 %6
  ret %7
}
"
        .to_string(),
    ];
    for bad_body in &raw_upgrade_bad_cases {
        for level in AUDITED {
            let src = module(level, raw_upgrade_extra, bad_body);
            let line = line_of(&src, "slice.ptr");
            rejects(&src, &format!("t.ir:{line}: verify: {ELEM_PTR_MISUSE}"));
        }
    }

    // String operands (`s0` = `&str`) rebuild `*const str` cleanly, while `*mut str` fails audit.
    let str_extra = "type t12 str\ntype t13 ptr const t12\ntype t14 ptr mut t12\ntype t15 int u 8\ntype t16 ref t15\ntype t17 ptr mut t15\n";
    let str_ok = "str s0 \"hi\"
fn @0 main.s() -> t13 {
b0():
  %0 = slice.ptr t16 s0
  %1 = slice.len t0 s0
  %2 = slice.make t13 %0 %1
  ret %2
}
";
    let str_bad = "str s0 \"hi\"
fn @0 main.s() -> t14 {
b0():
  %0 = slice.ptr t16 s0
  %1 = cast t17 %0
  %2 = slice.len t0 s0
  %3 = slice.make t14 %1 %2
  ret %3
}
";
    for level in LEVELS {
        load(&module(level, str_extra, str_ok));
    }
    for level in AUDITED {
        let src = module(level, str_extra, str_bad);
        let line = line_of(&src, "slice.ptr");
        rejects(&src, &format!("t.ir:{line}: verify: {ELEM_PTR_MISUSE}"));
    }
}

#[test]
fn one_error_per_bad_line_at_most_one_hundred() {
    let mut src = String::from(HEAD);
    for _ in 0..150 {
        src.push_str("type t0 int s 7 \"\\q\"\n");
    }
    let es = read(src.as_bytes()).unwrap_err();
    assert_eq!(es.len(), 100);
    assert!(es.windows(2).all(|w| w[0].line < w[1].line));
}

// ---------------------------------------------------------------------------------------------
// Fuzz: no input panics

const CORPUS: &[&str] = &[MAX, KEYS, DATA, SCALAR, AGG, MEM, CALLS, PANICS, TERMS, VEC, ATTRS];

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n.max(1) as u64) as usize
    }
}

/// Bytes the IR text is made of, for insertions that make plausible tokens.
const ALPHABET: &[u8] = b" \t\n%@#\"\\-0123456789abtsdxu.(),:=!|{}<>_";

fn mutate(r: &mut Rng, src: &[u8]) -> Vec<u8> {
    let mut v = src.to_vec();
    for _ in 0..1 + r.below(4) {
        let at = r.below(v.len() + 1);
        match r.below(6) {
            0 if !v.is_empty() => {
                v.remove(at.min(v.len() - 1));
            }
            1 if !v.is_empty() => {
                let i = at.min(v.len() - 1);
                v[i] = r.next() as u8;
            }
            2 => v.insert(at, ALPHABET[r.below(ALPHABET.len())]),
            3 if !v.is_empty() => {
                // duplicate a line
                let lines: Vec<&[u8]> = src.split(|&c| c == b'\n').collect();
                let l = lines[r.below(lines.len())].to_vec();
                let mut nl = l;
                nl.push(b'\n');
                let pos = v
                    .iter()
                    .enumerate()
                    .filter(|(_, c)| **c == b'\n')
                    .map(|(i, _)| i + 1)
                    .nth(r.below(8))
                    .unwrap_or(0);
                v.splice(pos..pos, nl);
            }
            4 if !v.is_empty() => {
                let i = at.min(v.len() - 1);
                if v[i].is_ascii_digit() {
                    v[i] = b'0' + (r.next() % 10) as u8;
                } else {
                    v.insert(i, b'1');
                }
            }
            _ => {
                let i = at.min(v.len());
                v.truncate(i);
            }
        }
    }
    v
}

#[test]
fn mutated_inputs_never_panic() {
    let mut r = Rng(0x9e37_79b9_7f4a_7c15);
    let mut accepted = 0usize;
    for round in 0..20000 {
        let base = CORPUS[round % CORPUS.len()].as_bytes();
        let input = mutate(&mut r, base);
        let got = std::panic::catch_unwind(|| read(&input).is_ok());
        match got {
            Ok(ok) => accepted += ok as usize,
            Err(_) => panic!("panic on input:\n{}", String::from_utf8_lossy(&input)),
        }
    }
    assert!(accepted > 0, "no mutation kept a valid module");
}

#[test]
fn the_line_map_holds_block_lines() {
    let l = load(DATA);
    assert_eq!(l.module.funcs[0].body.as_ref().unwrap().blocks[0].term, Term::Ret(None));
    assert_eq!(l.lines.funcs[0].blocks, vec![20]);
}

#[test]
fn a_type_chain_deeper_than_the_limit_is_an_error() {
    let mut src = String::from(HEAD);
    for i in 0..1500 {
        src.push_str(&format!("type t{i} ref t{}\n", i + 1));
    }
    src.push_str("type t1500 bool\n");
    rejects(&src, "verify: t");
    rejects(&src, ": nested deeper than 1000");
}

/// A text whose header names `target` and whose fns use `xgetbv` (x86-64 only) and
/// `set_thread_block` (aarch64 only).
fn arch_text(target: &str) -> String {
    format!(
        "stave.ir 4 \"{target}\" debug checked
type t0 int u 32
type t1 int u 64
type t2 int u size
fn @0 app.x(t0) -> t1 {{
b0(%0: t0):
  %1 = intrinsic.xgetbv t1 %0
  ret %1
}}
fn @1 app.a(t2) {{
b0(%0: t2):
  intrinsic.set_thread_block () %0
  ret
}}
"
    )
}

#[test]
fn an_intrinsic_of_another_arch_is_an_error_on_x86_64() {
    let want = "t.ir:12: verify: `intrinsic.set_thread_block` is not built for the target arch x86-64";
    let es = rejects(&arch_text("x86_64-linux-v2"), want);
    assert_eq!(es.len(), 1, "{}", render(&es));
}

#[test]
fn an_intrinsic_of_another_arch_is_an_error_on_aarch64() {
    let want = "t.ir:7: verify: `intrinsic.xgetbv` is not built for the target arch AArch64";
    let es = rejects(&arch_text("aarch64-linux"), want);
    assert_eq!(es.len(), 1, "{}", render(&es));
}

#[test]
fn ptx_and_dl_intrinsics_respect_target_arch_and_signatures() {
    let ptx = |target: &str| {
        format!(
            "stave.ir 4 \"{target}\" debug checked
type t0 int u 32
fn @0 app.p() -> t0 {{
b0():
  %0 = intrinsic.tid_x t0
  ret %0
}}
"
        )
    };
    let es = rejects(
        &ptx("x86_64-linux-v2"),
        "t.ir:5: verify: `intrinsic.tid_x` is not built for the target arch x86-64",
    );
    assert_eq!(es.len(), 1, "{}", render(&es));
    let es = rejects(
        &ptx("aarch64-linux"),
        "t.ir:5: verify: `intrinsic.tid_x` is not built for the target arch AArch64",
    );
    assert_eq!(es.len(), 1, "{}", render(&es));
    let _ = load(&ptx("gpu-sm86"));
    let bad_sig = "stave.ir 4 \"gpu-sm86\" debug checked
type t0 int u 64
type t1 int u 32
fn @0 app.p() -> t0 {
b0():
  %0 = intrinsic.tid_x t0
  ret %0
}
";
    let es = rejects(bad_sig, "t.ir:6: verify: intrinsic.tid_x: wrong result type");
    assert_eq!(es.len(), 1, "{}", render(&es));
    let dl = |target: &str| {
        format!(
            "stave.ir 4 \"{target}\" debug checked
type t0 int u size
fn @0 app.d(t0, t0) -> t0 {{
b0(%0: t0, %1: t0):
  %2 = intrinsic.dl_open t0 %0 %1
  %3 = intrinsic.link_dynamic t0
  ret %3
}}
"
        )
    };
    let _ = load(&dl("x86_64-linux-v2"));
    let es = rejects(
        &dl("aarch64-linux"),
        "t.ir:5: verify: `intrinsic.dl_open` is not built for the target arch AArch64",
    );
    assert_eq!(es.len(), 1, "{}", render(&es));
}

// ---------------------------------------------------------------------------------------------
// Mutability (checked-ir.md "Mutability")

/// `body` after a release header of `level` and pointer types of both mutabilities: `t3`/`t4`
/// `&[u32; 4]`/`&mut [u32; 4]`, `t6`/`t7` `&[u32]`/`&mut [u32]`, `t8`/`t9` `*const u32`/`*mut u32`,
/// `t10`/`t11` `&u32`/`&mut u32`, `t13`/`t14` `&str`/`&mut str`, `t16`/`t17` `*const u8`/`*mut u8`,
/// `t18`/`t19`/`t20` a `&mut u32` behind `&mut`/`&`/`*const`, `t22`/`t23`
/// `&(u32, u32)`/`&mut (u32, u32)`, `t25` `&mut [u8]`.
fn mut_module(level: &str, body: &str) -> String {
    format!(
        "stave.ir 4 \"x86_64-linux-v2\" release {level}
type t0 int u size
type t1 int u 32
type t2 array t1 4
type t3 ref t2
type t4 ref mut t2
type t5 slice t1
type t6 ref t5
type t7 ref mut t5
type t8 ptr const t1
type t9 ptr mut t1
type t10 ref t1
type t11 ref mut t1
type t12 str
type t13 ref t12
type t14 ref mut t12
type t15 int u 8
type t16 ptr const t15
type t17 ptr mut t15
type t18 ref mut t11
type t19 ref t11
type t20 ptr const t11
type t21 tuple t1 t1
type t22 ref t21
type t23 ref mut t21
type t24 slice t15
type t25 ref mut t24
str s0 \"abc\"
{body}"
    )
}

const SHARED_SOURCE: &str = "mutable pointer from a shared pointer operand";

/// Refused at every level, at the first line containing `at`, with `msg`.
fn refused_for_mutability(body: &str, at: &str, msg: &str) {
    for level in LEVELS {
        let src = mut_module(level, body);
        let es = rejects(&src, &format!("t.ir:{}: verify: {msg}", line_of(&src, at)));
        assert_eq!(es[0].kind, ErrorKind::Verify, "{level}");
    }
}

/// A write through a shared pointer, and a mutable pointer made from a shared one by an address,
/// slice, cast, or load instruction, are refused at every level.
#[test]
fn a_write_needs_a_mutable_pointer() {
    let cases: [(&str, &str, &str); 11] = [
        (
            "fn @0 m.f(t10) {\nb0(%0: t10):\n  store () %0 7\n  ret\n}\n",
            "store",
            "store through a shared pointer",
        ),
        (
            "fn @0 m.f(t8) {\nb0(%0: t8):\n  store () %0 7\n  ret\n}\n",
            "store",
            "store through a shared pointer",
        ),
        (
            "fn @0 m.f(t10) {\nb0(%0: t10):\n  mem.store_stream () %0 7\n  ret\n}\n",
            "mem.store_stream",
            "mem.store_stream through a shared pointer",
        ),
        // a `static`'s `&T`, made `&mut` by its element address
        (
            "fn @0 m.f(t3) {\nb0(%0: t3):\n  %1 = addr.elem t11 %0 1\n  store () %1 9\n  ret\n}\n",
            "addr.elem",
            SHARED_SOURCE,
        ),
        (
            "fn @0 m.f(t22) {\nb0(%0: t22):\n  %1 = addr.field t11 %0 0\n  store () %1 9\n  ret\n}\n",
            "addr.field",
            SHARED_SOURCE,
        ),
        // the element pointer of a shared slice, stored through
        (
            "fn @0 m.f(t6, t0) {\nb0(%0: t6, %1: t0):\n  %2 = slice.len t0 %0\n  check.bounds () %1 %2\n  \
             %3 = slice.ptr t9 %0\n  %4 = addr.elem t9 %3 %1\n  store () %4 7\n  ret\n}\n",
            "slice.ptr",
            SHARED_SOURCE,
        ),
        // a `&mut [u8]` made from a `&str`
        (
            "fn @0 m.f(t13) -> t25 {\nb0(%0: t13):\n  %1 = slice.ptr t16 %0\n  %2 = slice.len t0 %0\n  \
             %3 = slice.make t25 %1 %2\n  ret %3\n}\n",
            "slice.make",
            SHARED_SOURCE,
        ),
        ("fn @0 m.f() -> t17 {\nb0():\n  %0 = slice.ptr t17 s0\n  ret %0\n}\n", "slice.ptr", SHARED_SOURCE),
        (
            "fn @0 m.f(t10) {\nb0(%0: t10):\n  %1 = cast t11 %0\n  store () %1 7\n  ret\n}\n",
            "cast",
            SHARED_SOURCE,
        ),
        (
            "fn @0 m.f() -> t14 {\nb0():\n  %0 = cast t14 s0\n  ret %0\n}\n",
            "cast",
            "cast to t14 (ref mut t12)",
        ),
        (
            "fn @0 m.f(t8) {\nb0(%0: t8):\n  %1 = addr.elem t9 %0 0\n  store () %1 7\n  ret\n}\n",
            "addr.elem",
            SHARED_SOURCE,
        ),
    ];
    for (body, at, msg) in cases {
        refused_for_mutability(body, at, msg);
    }
    // a string operand is a shared pointer: no `&mut str` argument
    let body = "fn @1 m.g(t14)\nfn @0 m.f() {\nb0():\n  call () @1 s0\n  ret\n}\n";
    refused_for_mutability(body, "call", "argument 0: string operand cannot have type t14 (ref mut t12)");
}

/// Mutability comes from a slot, a mutable param, a call result, or a raw pointer; addresses and
/// slices keep or drop it, and the casts `unsafe` code writes are trusted.
#[test]
fn a_mutable_pointer_comes_from_a_mutable_source() {
    let bodies = [
        "fn @0 m.f() -> t1 {\nb0():\n  %0 = slot t11\n  store () %0 7\n  %1 = load t1 %0\n  ret %1\n}\n",
        "fn @0 m.f(t4) {\nb0(%0: t4):\n  %1 = addr.elem t11 %0 1\n  store () %1 9\n  ret\n}\n",
        "fn @0 m.f(t4) -> t1 {\nb0(%0: t4):\n  %1 = addr.elem t10 %0 1\n  %2 = load t1 %1\n  ret %2\n}\n",
        "fn @0 m.f(t23) {\nb0(%0: t23):\n  %1 = addr.field t11 %0 1\n  store () %1 9\n  ret\n}\n",
        "fn @0 m.f(t6, t0) -> t1 {\nb0(%0: t6, %1: t0):\n  %2 = slice.len t0 %0\n  check.bounds () %1 %2\n  \
         %3 = slice.ptr t8 %0\n  %4 = addr.elem t10 %3 %1\n  %5 = load t1 %4\n  ret %5\n}\n",
        "fn @0 m.f(t7, t0) {\nb0(%0: t7, %1: t0):\n  %2 = slice.len t0 %0\n  check.bounds () %1 %2\n  \
         %3 = slice.ptr t9 %0\n  %4 = addr.elem t11 %3 %1\n  store () %4 7\n  ret\n}\n",
        "fn @0 m.f(t7) -> t6 {\nb0(%0: t7):\n  %1 = slice.ptr t9 %0\n  %2 = slice.len t0 %0\n  \
         %3 = slice.make t6 %1 %2\n  ret %3\n}\n",
        // `self as *const UnsafeCell<T> as *mut T`, `&mut *p`, an int cast to a pointer
        "fn @0 m.f(t10) {\nb0(%0: t10):\n  %1 = cast t8 %0\n  %2 = cast t9 %1\n  store () %2 7\n  ret\n}\n",
        "fn @0 m.f(t9) {\nb0(%0: t9):\n  %1 = cast t11 %0\n  store () %1 7\n  ret\n}\n",
        "fn @0 m.f(t0) {\nb0(%0: t0):\n  %1 = cast t9 %0\n  store () %1 7\n  ret\n}\n",
        // a load reads a stored pointer: a `&mut` behind a `&` keeps its type
        "fn @0 m.f(t19) {\nb0(%0: t19):\n  %1 = load t11 %0\n  store () %1 7\n  ret\n}\n",
        "fn @0 m.f(t18) {\nb0(%0: t18):\n  %1 = load t11 %0\n  store () %1 7\n  ret\n}\n",
        "fn @0 m.f(t20) {\nb0(%0: t20):\n  %1 = load t11 %0\n  store () %1 7\n  ret\n}\n",
        "fn @1 m.g(t10) -> t11\nfn @0 m.f(t10) {\nb0(%0: t10):\n  %1 = call t11 @1 %0\n  store () %1 7\n  ret\n}\n",
        "fn @1 m.g(t13)\nfn @0 m.f() {\nb0():\n  call () @1 s0\n  ret\n}\n",
        "fn @0 m.f(t11) -> t1 {\nb0(%0: t11):\n  %1 = cast t10 %0\n  %2 = load t1 %1\n  ret %2\n}\n",
        "fn @0 m.f(t11) {\nb0(%0: t11):\n  mem.store_stream () %0 7\n  ret\n}\n",
    ];
    for body in bodies {
        for level in LEVELS {
            load(&mut_module(level, body));
        }
    }
}

/// A field read of an enum variant other than the one the value holds is a reinterpretation the
/// mutability rule does not see (checked-ir.md "Mutability", its third residual): a `ref` made
/// as variant 0 of `enum E { R(&u32), W(&mut u32) }` is read as variant 1's `ref mut` and
/// written, by value (`enum.get`) or through memory (`addr.enum_field`, `load`). Both load at
/// every level; the stage1 verifier pins the same verdict (`stage1/ir/src/test_ir.stv`).
#[test]
fn a_variant_pun_is_not_seen_by_the_mutability_rule() {
    let types = "decl d0 enum app.E
type t0 int u 32
type t1 ref t0
type t2 ref mut t0
type t3 adt d0
type t4 ref mut t3
type t5 ref mut t2
shape t3 enum | t1 | t2
";
    let bodies = [
        "fn @0 app.f(t1) {\nb0(%0: t1):\n  %1 = enum.make t3 0 %0\n  %2 = enum.get t2 %1 1 0\n  store () %2 7\n  ret\n}\n",
        "fn @0 app.f(t1) {\nb0(%0: t1):\n  %1 = slot t4\n  %2 = enum.make t3 0 %0\n  store () %1 %2\n  \
         %3 = addr.enum_field t5 %1 1 0\n  %4 = load t2 %3\n  store () %4 7\n  ret\n}\n",
    ];
    for body in bodies {
        for level in LEVELS {
            load(&format!("stave.ir 4 \"x86_64-linux-v2\" release {level}\n{types}{body}"));
        }
    }
}

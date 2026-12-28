import IrWf.Kind
set_option autoImplicit false

namespace Ir.Wf

def digits : FltW → Nat | .f16 => 11 | .bf16 => 8 | .f32 => 24 | .f64 => 53

def addressed (T : Types) : Key → Bool | .ref _ u | .ptr _ u => !T.wide u | _ => false

def exactly (T : Types) (a b : Key) : Bool :=
  let wide := fun (k : Key) => match k with | .int _ w => w.bits == 64 | _ => false
  a == b && (a.isInt || isFlt a || a.isPtr) || match a, b with
    | .int s v, .int t w => if s == t then decide (v.bits ≤ w.bits) else !s && decide (v.bits < w.bits)
    | .bool, .int _ _ => true
    | .char, .int s w => w.bits == 64 || (!s && w.bits == 32)
    | .int false .w8, .char => true
    | .int s v, .float w => decide (v.bits - (if s then 1 else 0) ≤ digits w)
    | .float v, .float w => v != .f64 && w == .f64 || (v == .f16 || v == .bf16) && w == .f32
    | a, b => (addressed T a && (addressed T b || wide b)) || (addressed T b && wide a) || (a.isPtr && !addressed T a && b.isPtr && !addressed T b)

def castOk (T : Types) (c : Cast) (a b : Key) : Bool :=
  match c with
  | .exact => exactly T a b
  | .wrap => (isInt a || a == .bool || a == .char || addressed T a) && isInt b
  | .sat => (isInt a || a == .char || isFlt a) && isInt b
  | .round => (isInt a || isFlt a) && isFlt b
  | .try => (isInt a || a == .char || isFlt a) && isInt b || isInt a && (b == .char || isFlt b) || isFlt a && isFlt b

def payload (T : Types) (t : Ty) : Option Ty :=
  match T.key t with
  | .adt _ _ => match T.shape t with
    | .enum [[], [u]] | .enum [[u], []] => some u
    | _ => none
  | _ => none

def vecOf (T : Types) (t : Ty) : Option (Ty × Key × Nat) :=
  match T.key t with
  | .vec e n => match T.key e with
    | .int _ .size => none
    | .int _ _ | .float _ => some (e, T.key e, n)
    | _ => none
  | _ => none

def laneBits : Key → Nat | .int _ w => w.bits | .float w => 8 * w.bytes | _ => 0

def wider : Key → Option Key
  | .int s .w8 => some (.int s .w16)
  | .int s .w16 => some (.int s .w32)
  | .int s .w32 => some (.int s .w64)
  | .float .f16 | .float .bf16 => some (.float .f32)
  | .float .f32 => some (.float .f64)
  | _ => none

def holding (n : Nat) : IntW := if n ≤ 8 then .w8 else if n ≤ 16 then .w16 else if n ≤ 32 then .w32 else .w64

def constant : Opnd → Bool | .int _ _ => true | _ => false
def below (n : Nat) : Opnd → Bool | .int z _ => decide (0 ≤ z) && decide (z < n) | _ => false

def counted (T : Types) (args : List Opnd) (tys : List (Option Ty)) (k : Nat) : Bool :=
  (tys.getD k none).any fun u => usize T u || args[k]?.any constant && word T u

def laneShape (T : Types) (o : LaneOp) (t : Ty) (tys : List (Option Ty)) (args : List Opnd) : Bool :=
  let a := (tys.getD 0 none).getD T.keys.size
  let b := (tys.getD 1 none).getD T.keys.size
  let all := fun u => tys.all (· == some u)
  let v := vecOf T t
  let ints := v.any (isInt ·.2.1) && all t
  let flts := v.any (isFlt ·.2.1) && all t
  let pair := fun (p : Ty × Key × Nat → Ty × Key × Nat → Bool) => (vecOf T a).any fun x => v.any (p x)
  let lane := fun (p : Key → Bool) => (vecOf T a).any fun x => x.1 == t && p x.2.1
  let to := fun (c : Cast) (u : Option Ty) => (vecOf T a).any fun x => (u.bind (vecOf T)).any fun y => x.2.2 == y.2.2 && castOk T c x.2.1 y.2.1
  match o with
  | .vecSplat => v.any fun x => tys == [some x.1]
  | .vecAdd | .vecSub | .vecMul | .vecDiv | .vecCopysign | .vecMinNum | .vecMaxNum | .vecMinX86 | .vecMaxX86 | .vecNeg | .vecAbs
  | .vecSqrt | .vecFloor | .vecCeil | .vecRound | .vecTrunc | .vecScanAdd | .vecFma => flts
  | .vecMin | .vecMax => v.isSome && all t
  | .vecAddWrap | .vecSubWrap | .vecMulWrap | .vecAddSat | .vecSubSat | .vecMulSat | .vecMulHi | .vecDivLanes | .vecAnd | .vecOr
  | .vecXor | .vecAndnot | .vecPopcount | .vecClz | .vecNot | .vecScanAddWrap | .vecBswap | .vecReverseBits | .vecRotl | .vecRotr => ints
  | .vecAbsWrap => ints && v.any fun x => !x.2.1.unsigned
  | .vecCheckedAdd | .vecCheckedSub | .vecCheckedMul => (payload T t).any fun u => (vecOf T u).any (isInt ·.2.1) && all u
  | .vecDivConst => v.any (isInt ·.2.1) && a == t && args[1]?.any constant
  | .vecShl | .vecShr | .vecShlWrap | .vecShrWrap => v.any (isInt ·.2.1) && a == t && (b == t || isInt (T.key b))
  | .vecEq | .vecNe | .vecLt | .vecLe | .vecGt | .vecGe => all a && (vecOf T a).any fun x => T.key t == .mask (laneBits x.2.1) x.2.2
  | .vecReduceMin | .vecReduceMax => lane fun _ => true
  | .vecReduceAnd | .vecReduceOr | .vecReduceAddWrap => lane isInt
  | .vecReduceAdd => lane isFlt
  | .vecReduceAddOrdered => lane isFlt && b == t
  | .vecCast => to .exact (some t)
  | .vecCastWrap => to .wrap (some t)
  | .vecCastSat => to .sat (some t)
  | .vecCastRound => to .round (some t)
  | .vecCastTry => to .try (payload T t)
  | .vecBitcast => pair fun x y => laneBits x.2.1 * x.2.2 == laneBits y.2.1 * y.2.2
  | .vecSplit => (vecOf T a).any fun x => decide (4 ≤ x.2.2) && match T.key t with
    | .tuple [h, l] => h == l && T.key h == .vec x.1 (x.2.2 / 2)
    | _ => false
  | .vecJoin => all a && pair fun x y => x.1 == y.1 && x.2.2 * 2 == y.2.2
  | .vecWidenLo | .vecWidenHi => pair fun x y => wider x.2.1 == some y.2.1 && y.2.2 * 2 == x.2.2
  | .vecMulWideLo | .vecMulWideHi | .vecAddPairs => all a && pair fun x y => isInt x.2.1 && wider x.2.1 == some y.2.1 && y.2.2 * 2 == x.2.2
  | .vecDotPairsWrap => all a && pair fun x y => x.2.1 == .int true .w16 && y.2.1 == .int true .w32 && y.2.2 * 2 == x.2.2
  | .vecNarrowWrap | .vecNarrowSat => all a && pair fun x y => isInt y.2.1 && wider y.2.1 == some x.2.1 && x.2.2 * 2 == y.2.2
  | .vecPermute => pair fun x y => x.1 == y.1 && args.length == y.2.2 + 1 && (args.drop 1).all (below x.2.2)
  | .vecLookup16 => ints && v.any fun x => laneBits x.2.1 == 8 && x.2.2 % 16 == 0
  | .vecLookup => a == t && v.any fun x => (vecOf T b).any fun y => isInt y.2.1 && x.2.2 == y.2.2
  | .vecExtract => (lane fun k => k != .float .f16 && k != .float .bf16) && (vecOf T a).any fun x => (args.drop 1).all (below x.2.2)
  | .vecCompress | .vecExpand => a == t && v.any fun x => T.key b == .mask (laneBits x.2.1) x.2.2
  | .maskAnd | .maskOr | .maskXor | .maskNot => isMask T t && all t
  | .maskSelect => tys.drop 1 == [some t, some t] && match T.key a, v with
    | .mask w n, some x => w == laneBits x.2.1 && n == x.2.2
    | .mask w n, none => T.key t == .mask w n
    | _, _ => false
  | .maskToBits => match T.key a with | .mask _ n => T.key t == .int false (holding n) | _ => false
  | .maskToVec => v.any fun x => isInt x.2.1 && T.key a == .mask (laneBits x.2.1) x.2.2
  | .maskFirstN => isMask T t && counted T args tys 0
  | .maskRewiden => match T.key a, T.key t with | .mask _ m, .mask _ n => m == n | _, _ => false
  | .maskAll | .maskNone => isMask T t

def lined (T : Types) (o : VecMem) (t : Ty) (tys : List (Option Ty)) (args : List Opnd) : Bool :=
  let at_ := fun k => (tys.getD k none).getD T.keys.size
  (vecOf T (if o.loads then t else at_ 2)).any fun (e, k, n) =>
    let slices := fun (p : Option Nat → Bool) => match T.key (at_ 0) with
      | .ref _ u | .ptr _ u => match T.key u with
        | .slice f al => f == e && p al
        | .array f _ => f == e && p none
        | _ => false
      | _ => false
    let single := match T.key (at_ 0) with | .ptr _ u => u == e | _ => false
    let mask := fun k' => T.key (at_ k') == .mask (laneBits k) n
    match o with
    | .load | .store => counted T args tys 1 && (single || slices fun _ => true)
    | .loadAligned | .storeAligned | .storeStream => counted T args tys 1 && slices fun al => al.any fun x => decide (laneBits k / 8 * n ≤ x)
    | .loadMasked => counted T args tys 1 && mask 2 && slices fun _ => true
    | .storeMasked => counted T args tys 1 && mask 3 && slices fun _ => true
    | .gather | .scatter => (slices fun _ => true) && (vecOf T (at_ 1)).any fun x => x.2.1.unsigned && x.2.2 == n

def raw (T : Types) (w : Bool) (t : Option Ty) : Bool :=
  t.any fun t => match T.key t with | .ptr v u => v == w && T.key u == .int false .w8 | _ => false

def passed (T : Types) (t : Option Ty) : Bool :=
  t.any fun t => match T.key t with
    | .int _ w => w.bits == 32 || w.bits == 64
    | .float w => w == .f64
    | .ptr _ u => !T.wide u
    | _ => false

def turned (T : Types) (c : Cast) (z : Int) (t : Ty) : Bool :=
  match c, T.key t with
  | .exact, .int _ _ | .exact, .bool | .exact, .char => T.holds t z
  | .exact, k => isFlt k || k.isPtr
  | c, k => castOk T c (.int (decide (z < 0)) .w64) k

def suits (T : Types) (p : Ty) (t : Option Ty) : Bool :=
  some p == t || match T.key p, t.map T.key with
    | .fn ps r _, some (.fn qs s _) => ps == qs && r == s
    | _, _ => false

def built (target : String) (op : Op) : Bool :=
  let wasm := target.startsWith "wasm32"
  let gpu := target == "gpu-sm86"
  match op with
  | .sys .wasmHeapBase | .sys .wasmMemoryGrow | .sys .wasmMemorySize | .sys .wasmUnreachable => wasm
  | .sys .cpuid | .sys .xgetbv | .sys .libAbort | .sys .libRegion
  | .sys .libRelocated | .sys .libResume | .sys .callOnHost => target.startsWith "x86_64"
  | .setThreadBlock => target.startsWith "aarch64"
  | .sys .cpuBaseline => !wasm
  | .sys o => if o.isPtx then gpu else if o.isHal then target.startsWith "aarch64" else !wasm && !gpu
  | .cpuInit | .callOnStack | .threadBlock => !wasm && !gpu
  | .table t => !wasm && !gpu || t == .site || t == .pc || gpu && t == .mainAddr
  | .axis _ => gpu
  | .flt .clmul | .flt .clmulHi => !gpu
  | _ => true

def strict (M : Module) (i : Inst) : Bool :=
  let T := M.tab.types
  let t := i.ty.getD 0
  let k := T.key t
  let a := (i.tys.getD 0 none).getD T.keys.size
  let k0 := T.key a
  let alike := (i.tys.getD 1 none).all fun u => isFlt (T.key u) == isFlt k0
  match i.op with
  | .arith o => match k with
    | .int s _ => o != .neg || s
    | .float _ => o != .shl && o != .shr
    | _ => false
  | .total .eq | .total .ne => alike && i.tys.all fun u => u.all fun u => match T.key u with
    | .float _ | .fn _ _ _ => true
    | k => k.isInt || k.isPtr
  | .total .lt | .total .le | .total .gt | .total .ge => alike && (k0.isInt || isFlt k0)
  | .total .and | .total .or | .total .xor | .total .not => k == .bool || isInt k
  | .total .mulWide | .total .checkedAdd | .total .checkedSub | .total .checkedMul => true
  | .total _ => isInt k
  | .flt .clmul | .flt .clmulHi => k == .int false .w64
  | .flt _ => isFlt k
  | .select => k0 == .bool
  | .addrField _ | .addrEnumField _ _ => thin T a
  | .get | .set => match k0 with
    | .array _ _ => (i.tys.getD 1 none).any fun u => (T.key u).unsigned
    | _ => true
  | .staticAddr s => (match k with | .ptr _ _ => true | _ => false) && M.tab.statics[s]?.any fun x => x.ty == T.pointee t
  | .table _ | .threadBlock | .sliceLen => usize T t
  | .axis _ => T.key t == .int false .w32
  | .sliceMake => counted T i.args i.tys 1
  | .addrElem => counted T i.args i.tys 1 && match k0 with
    | .ref _ u => (match T.key u with | .array _ _ | .slice _ _ | .str => true | _ => false)
    | _ => true
  | .callOnStack => usize T t && (List.range 3).all (counted T i.args i.tys)
  | .call f => (M.head? f).any fun h => h.ret == i.ty && (!h.variadic || (i.tys.drop h.params.length).all (passed T))
  | .callInd => match i.args with
    | .fn f :: _ => (M.head? f).any fun h => all2 (suits T) h.params (i.tys.drop 1) && h.ret == i.ty
    | _ => match k0 with
      | .fn ps r _ => all2 (suits T) ps (i.tys.drop 1) && (match i.ty with | some t => t == r | none => T.key r == .tuple [])
      | _ => false
  | .copyBytes => raw T true (i.tys.getD 0 none) && raw T false (i.tys.getD 1 none)
  | .fillBytes => raw T true (i.tys.getD 0 none)
  | .storeStream => (i.tys.getD 1 none).any fun u => match T.key u with
    | .int _ .size => false
    | .int _ _ | .float _ | .vec _ _ => true
    | _ => false
  | .fnMake f => match k, M.head? f with
    | .fn ps r _, some h => h.params == ps ++ (i.tys.getD 0 none).toList && (h.ret.isNone || h.ret == some r)
    | _, _ => false
  | .cast c => (if c == .try then payload T t else some t).any fun u => match i.args with
    | [.int z _] => turned T c z u
    | [.fn _] => castOk T c (.ptr false u) (T.key u) || castOk T c (.int false .size) (T.key u)
    | _ => castOk T c k0 (T.key u)
  | .lane o => laneShape T o t i.tys i.args
  | .vecMem o => lined T o t i.tys i.args
  | _ => true

def access (T : Types) (t : Option Ty) : Option (Bool × Bool) :=
  match t.map T.key with
  | some (.ref w _) => some (w, false)
  | some (.ptr w _) => some (w, true)
  | _ => none

def lent (T : Types) (i : Inst) : Bool :=
  let first := access T (i.tys.getD 0 none)
  let writes := first.any (·.1)
  let made := match access T i.ty with
    | some (true, raw) => some raw
    | _ => none
  match i.op with
  | .store | .storeStream => writes
  | .vecMem o => o.loads || writes
  | .call _ | .callInd | .callOnStack | .load | .sys _ | .staticAddr _ | .table _ | .axis _ | .threadBlock => true
  | .cast _ => made.all fun raw => raw || first.all fun f => f.1 || f.2
  | _ => made.isNone || i.tys.all fun u => (access T u).all (·.1)

end Ir.Wf

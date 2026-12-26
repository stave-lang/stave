import IrText.Ops
set_option autoImplicit false

namespace Ir.Read

structure Base where
  bool : Option Ty
  usize : Option Ty
  u64 : Option Ty
  i64 : Option Ty
  u32 : Option Ty
  u16 : Option Ty
  u8 : Option Ty
  f16 : Option Ty
  bf16 : Option Ty
  f32 : Option Ty
  f64 : Option Ty
  strRef : Option Ty

def Base.keys : List Key :=
  [.bool, .int false .size, .int false .w64, .int true .w64, .int false .w32, .int false .w16, .int false .w8, .float .f16, .float .bf16,
   .float .f32, .float .f64, .str]

structure Look where
  T : Types
  base : Base
  params : Array (List (Option Ty))
  vals : Array (Option Ty)

def Base.float (B : Base) : FltW → Option Ty
  | .f16 => B.f16
  | .bf16 => B.bf16
  | .f32 => B.f32
  | .f64 => B.f64

def Base.abi (B : Base) : Abi → Option Ty
  | .usize => B.usize
  | .u8 => B.u8
  | .u16 => B.u16
  | .u32 => B.u32
  | .u64 => B.u64
  | .constPtrU8 | .constPtrU16 | .constPtrU32 | .constPtrU64
  | .mutPtrU8 | .mutPtrU16 | .mutPtrU32 | .mutPtrU64 => none

def Look.def? (L : Look) : Opnd → Option Ty
  | .val v => L.vals.getD v none
  | _ => none

def Look.fields (L : Look) (t : Ty) : List (Option Ty) :=
  match L.T.key t, L.T.shape t with
  | .tuple ts, _ | .adt _ _, .struct ts => ts.map some
  | _, _ => []

def Look.variant (L : Look) (t : Ty) (v : Nat) : List (Option Ty) :=
  match L.T.shape t with
  | .enum vs => (vs.getD v []).map some
  | .struct _ => []

def Look.payload (L : Look) (t : Ty) : Option Ty :=
  match L.T.shape t with
  | .enum vs => (vs.find? (·.length == 1)).bind (·.head?)
  | .struct _ => none

def Look.elem (L : Look) (t : Ty) : Option Ty :=
  match L.T.key t with
  | .array u _ | .slice u _ | .vec u _ => some u
  | _ => none

def Look.pointee (L : Look) (t : Option Ty) : Option Ty :=
  match t.map L.T.key with
  | some (.ref _ u) | some (.ptr _ u) => some u
  | _ => none

def Look.member (L : Look) (t : Ty) : Option Opnd → Option Ty
  | some (.int (.ofNat i) _) => match L.T.key t with
    | .array u _ => some u
    | _ => (L.fields t).getD i none
  | _ => L.elem t

def Look.callee (L : Look) : Option Opnd → List (Option Ty)
  | some (.fn f) => L.params.getD f []
  | some a => match (L.def? a).map L.T.key with
    | some (.fn ps _ _) => ps.map some
    | _ => []
  | none => []

def Look.places (L : Look) (op : Op) (ty : Option Ty) (args : List Opnd) : List (Option Ty) :=
  let t := ty.getD 0
  let d := fun k => (args[k]?).bind L.def?
  let B := L.base
  match op with
  | .total .eq | .total .ne | .total .lt | .total .le | .total .gt | .total .ge => let u := (d 0).or (d 1); [u, u]
  | .total .mulWide => let u := (L.fields t).headD none; [u, u]
  | .total .checkedAdd | .total .checkedSub | .total .checkedMul => let u := L.payload t; [u, u]
  | .arith _ | .total _ => [ty, ty]
  | .flt _ => [ty, ty, ty]
  | .select => [B.bool, ty, ty]
  | .make => match L.T.key t with
    | .array u _ => let u := some u; args.map fun _ => u
    | _ => L.fields t
  | .get => [none, B.usize]
  | .set => [ty, B.usize, L.member t args[1]?]
  | .enumMake v => L.variant t v
  | .store | .storeStream => [none, L.pointee (d 0)]
  | .vecMem .gather | .vecMem .scatter => []
  | .sliceMake | .vecMem _ | .lane .vecExtract => [none, B.usize]
  | .lane .vecPermute => none :: args.map fun _ => B.usize
  | .lane .vecSplat => [L.elem t]
  | .lane .vecDivConst => [none, L.elem t]
  | .lane .maskFirstN | .setThreadBlock => [B.usize]
  | .fnMake f => [(L.params.getD f []).getLastD none]
  | .call f => L.params.getD f []
  | .callInd => none :: L.callee args.head?
  | .callOnStack => [B.usize, B.usize, B.usize]
  | .copyBytes => [none, none, B.usize]
  | .fillBytes => [none, B.u8, B.usize]
  | .sys o => o.params.map B.abi
  | _ => []

def Look.isStr (L : Look) (t : Ty) : Bool :=
  match L.pointee (some t) with
  | some u => L.T.key u == .str
  | none => false

def Look.arg (L : Look) (place : Option Ty) (a : Opnd) : Except String (Opnd × Option Ty) :=
  match a with
  | .val v =>
    let t := L.vals.getD v none
    if t.isSome then .ok (a, t) else .error s!"%{v} has no definition"
  | .int z _ =>
    let t := place.or (if z < 0 then L.base.i64 else L.base.u64)
    if (t.map fun t => (L.T.key t).isInt) == some true then .ok (.int z t, t) else .error s!"{z} where no number stands"
  | .float w _ => .ok (a, L.base.float w)
  | .str _ =>
    let t := place.or L.base.strRef
    if (t.map L.isStr) == some true then .ok (a, t) else .error "a string where no string stands"
  | .fn _ => .ok (a, place)
  | .ty _ => .error "a type as an operand"

def Look.args (L : Look) : List (Option Ty) → List Opnd → Except String (List Opnd × List (Option Ty))
  | _, [] => .ok ([], [])
  | ps, a :: as =>
    match L.arg (ps.headD none) a with
    | .error e => .error e
    | .ok (a, t) => match L.args ps.tail as with
      | .error e => .error e
      | .ok (as, ts) => .ok (a :: as, t :: ts)

def Opnd.isVal : Opnd → Bool | .val _ => true | _ => false

def Look.inst (L : Look) (i : Inst) : Except String Inst :=
  let ps := if i.args.all Opnd.isVal then [] else L.places i.op i.ty i.args
  match L.args ps i.args with
  | .ok (as, ts) => .ok { i with args := as, tys := ts }
  | .error e => .error s!"{i.op.word}: {e}"

def Look.target (L : Look) (bs : Array Block) (t : Target) : Except String Target :=
  match bs[t.blk]? with
  | none => .error s!"no block b{t.blk}"
  | some b =>
    if b.params.length != t.args.length then .error s!"b{t.blk} takes {b.params.length} values"
    else (L.args (if t.args.all Opnd.isVal then [] else b.params.map fun p => some p.2) t.args).map fun x => ⟨t.blk, x.1⟩

def Look.one (L : Look) (place : Option Ty) (a : Opnd) : Except String Opnd := (L.arg place a).map (·.1)

def Look.cases (L : Look) (bs : Array Block) : List (Int × Target) → Except String (List (Int × Target))
  | [] => .ok []
  | (z, t) :: cs => do return (z, ← L.target bs t) :: (← L.cases bs cs)

def Look.term (L : Look) (bs : Array Block) (ret : Option Ty) : Term → Except String Term
  | .br t => return .br (← L.target bs t)
  | .cbr c t f => return .cbr (← L.one L.base.bool c) (← L.target bs t) (← L.target bs f)
  | .switch c cs d => return .switch (← L.one none c) (← L.cases bs cs) (← L.target bs d)
  | .ret (some a) => return .ret (some (← L.one ret a))
  | .ret none => return .ret none
  | .unreachable => return .unreachable

def Look.insts (L : Look) (is : Array Inst) : Except String (Array Inst) := is.mapM L.inst

def Look.block (L : Look) (bs : Array Block) (ret : Option Ty) (b : Block) : Except String Block := do
  return ⟨b.params, ← L.insts b.insts, ← L.term bs ret b.term⟩

def Look.blocks (L : Look) (ret : Option Ty) (bs : Array Block) : Except String (Array Block) := bs.mapM (L.block bs ret)

end Ir.Read

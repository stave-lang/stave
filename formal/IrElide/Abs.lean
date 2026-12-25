import Ir.Typed
import Checked.Fast
set_option autoImplicit false

namespace Ir.Elide

open Checked (W128)

def IntW.code : IntW → Nat | .w8 => 0 | .w16 => 1 | .w32 => 2 | .w64 | .size => 3

def rows : List Checked.TyRow :=
  [⟨0, 0, 0⟩, ⟨0, 0, 1⟩, ⟨0, 0, 2⟩, ⟨0, 0, 3⟩, ⟨0, 1, 0⟩, ⟨0, 1, 1⟩, ⟨0, 1, 2⟩, ⟨0, 1, 3⟩, ⟨2, 0, 0⟩, ⟨8, 0, 0⟩, ⟨10, 0, 0⟩]

def cls (T : Types) (t : Ty) : Nat :=
  match T.key t with
  | .int s w => (if s then 4 else 0) + IntW.code w
  | .bool => 8
  | .ref _ u | .ptr _ u => if T.wide u then 9 else 10
  | _ => 10

def words (z : Int) : W128 := ⟨UInt64.ofNat ((z / 2 ^ 64) % 2 ^ 64).toNat, UInt64.ofNat (z % 2 ^ 64).toNat⟩

structure Place where
  arg : Nat
  off : Nat
  ty : Ty
deriving DecidableEq, Repr

structure Vow where
  fn : FnId
  ks : List Nat := []
  rows : List Checked.SumRow := []
  gets : Option Place := none
deriving DecidableEq, Repr

structure Sight where
  vt : Array Nat
  cs : List Int
  hints : Checked.Fast.Hints
  roots : List Vid := []
  vows : List Vow := []
  places : List Place := []
  fields : List (Vid × Nat) := []
deriving Repr

def mentions (r : Checked.SumRow) (k : Nat) : Bool :=
  ((r.ak == Checked.TM_PARAM || r.ak == Checked.TM_LENPARAM) && r.ai == k) ||
    ((r.bk == Checked.TM_PARAM || r.bk == Checked.TM_LENPARAM) && r.bi == k)

def Vow.wants (s : Vow) (k : Nat) : Bool := s.ks.contains k || s.rows.any (mentions · k)

def Inst.fresh (i : Inst) : Bool := i.args.all fun o => o.uses.all fun v => i.res != some v

structure Tab extends Sight where
  B : Tables

namespace Tab

variable (B : Tab)

def of (v : Vid) : Nat := B.vt.getD v 10

def constAt (z : Int) : Option Nat := B.cs.findIdx? fun c => c == z && (words c).toInt == c

def intOpnd (c : Nat → Bool) : Opnd → Option Checked.Opnd
  | .val v => if B.of v < 8 && c (B.of v) then some (.val v) else none
  | .int z (some t) =>
    if cls B.B.types t < 8 && c (cls B.B.types t) && (B.B.types.key t).it.fits z then (B.constAt z).map .const else none
  | _ => none

def calm (tys : List (Option Ty)) : Bool := tys.all fun t => match t with | some t => !(B.B.types.key t).opaque | none => true

def two (op : Checked.Op) (c : Nat → Bool) (a b : Opnd) : Option (Checked.Op × List Checked.Opnd) :=
  match B.intOpnd c a, B.intOpnd c b with
  | some a, some b => some (op, [a, b])
  | _, _ => none

def anyInt (_ : Nat) : Bool := true

def callArg (s : Vow) (p : Opnd × Nat) : Option Checked.Opnd :=
  if s.wants p.2 then match p.1 with
    | .val v => some (.val v)
    | .int z (some t) => if cls B.B.types t < 8 then (B.constAt z).map .const else none
    | .str s => some (.str (BitVec.ofNat 64 (B.B.strs.getD s []).length).toNat)
    | _ => none
  else some .type

def callOf (q : FnId) (as : List Opnd) : Option (Checked.Op × List Checked.Opnd) :=
  match B.vows.findIdx? fun s => s.fn == q && s.gets.isNone with
  | none => none
  | some j =>
    let s := (B.vows[j]?).getD ⟨q, [], [], none⟩
    if s.ks.all fun k => match (as[k]? : Option Opnd) with | some (Opnd.val v) => B.of v == 8 | _ => false then
      (as.zipIdx.mapM (B.callArg s)).map fun os => (.call, .func (j + 1) :: os)
    else none

def placeOf (as : List Opnd) (g : Place) : Option Nat :=
  match (as[g.arg]? : Option Opnd) with
  | some (.val p) => (B.roots.findIdx? (· == p)).bind fun i => B.places.findIdx? (· == { g with arg := i })
  | _ => none

def getOf (q : FnId) (as : List Opnd) : Option Nat :=
  (B.vows.find? fun s => s.fn == q && s.gets.isSome).bind fun s => s.gets.bind (B.placeOf as)

def readAt (j : Nat) : Checked.Op × List Checked.Opnd := (.call, [.func (B.vows.length + 1 + j)])

def calling (q : FnId) (as : List Opnd) : Option (Checked.Op × List Checked.Opnd) :=
  match B.getOf q as with
  | some j => some (B.readAt j)
  | none => B.callOf q as

def loading (ty : Option Ty) (a : Vid) : Option (Checked.Op × List Checked.Opnd) :=
  match B.fields.lookup a with
  | some j => if ty.isSome && ty == (B.places[j]?).map (·.ty) then some (B.readAt j) else none
  | none => none

def model (i : Inst) : Option (Checked.Op × List Checked.Opnd) :=
  let t := cls B.B.types (i.ty.getD 0)
  let same := fun c => c == t
  if !B.calm i.tys then none
  else match i.op, i.args with
  | .call q, as => if Inst.fresh i then B.calling q as else none
  | .load, [.val a] => if i.res.isSome then B.loading i.ty a else none
  | .checkBounds, [a, b] => if i.res.isNone then B.two .checkBounds anyInt a b else none
  | .sliceLen, [.val s] => if i.res.isSome && B.of s == 9 then some (.sliceLen, [.val s]) else none
  | .sliceMake, [_, n] => if i.res.isSome then (B.intOpnd anyInt n).map fun n => (.sliceMake, [.type, n]) else none
  | .arith o, [a, b] =>
    if i.res.isSome && t < 8 then match o with
      | .add => B.two .add same a b
      | .sub => B.two .sub same a b
      | .rem => B.two .rem same a b
      | .shr => B.two .shr anyInt a b
      | _ => none
    else none
  | .total .not, [.val v] => if i.res.isSome && B.of v == 8 && t == 8 then some (.not, [.val v]) else none
  | .total o, [a, b] =>
    if i.res.isSome && t < 8 then match o with
      | .subSat => B.two .subSat same a b
      | .and => B.two .and same a b
      | _ => none
    else if i.res.isSome && t == 8 then match o with
      | .lt => B.two .lt anyInt a b
      | .le => B.two .le anyInt a b
      | .gt => B.two .gt anyInt a b
      | .ge => B.two .ge anyInt a b
      | .eq => B.two .eq anyInt a b
      | .ne => B.two .ne anyInt a b
      | _ => none
    else none
  | .cast c, [a] =>
    if i.res.isSome && t < 8 then match c with
      | .exact => (B.intOpnd anyInt a).map fun a => (.cast, [a])
      | .wrap => (B.intOpnd anyInt a).map fun a => (.castWrap, [a])
      | .sat => (B.intOpnd anyInt a).map fun a => (.castSat, [a])
      | _ => none
    else none
  | _, _ => none

def inst (i : Inst) : Checked.Inst :=
  match B.model i with
  | some (op, as) => ⟨op, as, i.res, none⟩
  | none => ⟨.other 0, [], i.res, none⟩

def arg (p : Vid × Ty) (o : Opnd) : Option Checked.Opnd :=
  match o with
  | .val v => some (.val v)
  | .int z (some t) => match B.B.types.key t with
    | .bool => if B.of p.1 == 8 && (z == 0 || z == 1) then (B.constAt z).map .const else none
    | .ref _ _ | .ptr _ _ | .fn _ _ _ => some .type
    | _ => if B.of p.1 == 8 then none else (B.constAt z).map .const
  | .int _ none => none
  | .float _ _ | .fn _ => some .type
  | .str s => some (.str (BitVec.ofNat 64 (B.B.strs.getD s []).length).toNat)
  | .ty _ => none

def args : List (Vid × Ty) → List Opnd → Option (List Checked.Opnd)
  | [], [] => some []
  | p :: ps, o :: os => match B.arg p o, args ps os with
    | some a, some as => some (a :: as)
    | _, _ => none
  | _, _ => none

def target (bs : Array Block) (t : Target) : Option (Nat × List Checked.Opnd) :=
  match bs[t.blk]? with
  | some b => (B.args b.params t.args).map (t.blk, ·)
  | none => none

def term (bs : Array Block) : Term → Option Checked.Term
  | .br t => (B.target bs t).map fun t => .br t.1 t.2
  | .cbr c t f => match B.target bs t, B.target bs f with
    | some t, some f => match c with
      | .val v => if B.of v == 8 then some (.cbr (.val v) t.1 t.2 f.1 f.2) else some (.switch .type [t, f])
      | _ => some (.switch .type [t, f])
    | _, _ => none
  | .switch _ cs d => (((cs.map (·.2)) ++ [d]).mapM (B.target bs)).map (.switch .type)
  | .ret _ => some (.ret none)
  | .unreachable => some .unreachable

def block (bs : Array Block) (b : Block) : Option Checked.Block :=
  (B.term bs b.term).map fun t => ⟨b.params.map (·.1), b.insts.toList.map B.inst, t⟩

def body (bs : Array Block) : Option (List Checked.Block) := bs.toList.mapM (B.block bs)

def fn (bs : List Checked.Block) : Checked.Fn :=
  ⟨[], none, B.vt.toList, B.cs.map fun z => .int (words z), some bs, .none⟩

def mod (bs : List Checked.Block) : Checked.Module :=
  ⟨B.fn bs :: List.replicate (B.vows.length + B.places.length) ⟨[], none, [], [], none, .none⟩, rows, none⟩

end Tab

def Op.quiet : Op → Bool
  | .store | .storeStream | .checkBounds | .cpuInit | .setThreadBlock | .copyBytes | .fillBytes | .fenceStream
  | .prefetch _ => true
  | .vecMem o => !o.loads
  | _ => false

def Inst.plain (i : Inst) : Bool := i.res.isNone || (i.ty.isSome && !Op.quiet i.op)

def Tab.typesOk (B : Tab) (bs : Array Block) : Bool :=
  bs.all fun b => b.defs.all fun p => B.vt[p.1]? == some (cls B.B.types p.2)

end Ir.Elide

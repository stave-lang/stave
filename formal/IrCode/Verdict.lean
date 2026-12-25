import Checked.Check
set_option autoImplicit false

namespace Ir.Code.Verdict

open Checked

abbrev P := StateM (Array Nat × Nat)

def nx : P Nat := modifyGet fun (a, i) => (a.getD i 0, (a, i + 1))

def many {α : Type} (p : P α) : P (List α) := do
  let n ← nx
  let mut r : Array α := #[]
  for _ in [0:n] do r := r.push (← p)
  return r.toList

def optN : P (Option Nat) := do let n ← nx; return if n = 0 then none else some (n - 1)

def nums (b : ByteArray) : Array Nat := Id.run do
  let mut r : Array Nat := #[]
  let mut v := 0
  let mut on := false
  for c in b do
    if 48 ≤ c ∧ c ≤ 57 then
      v := v * 10 + (c.toNat - 48); on := true
    else if on then
      r := r.push v; v := 0; on := false
  if on then r := r.push v
  return r

def opOf : Nat → Op
  | 0 => .add | 1 => .sub | 2 => .subSat | 3 => .and | 4 => .rem | 5 => .shr
  | 6 => .cast | 7 => .castWrap | 8 => .castSat | 9 => .lt | 10 => .ge | 11 => .le | 12 => .gt | 13 => .eq | 14 => .ne
  | 15 => .not | 16 => .sliceLen | 17 => .sliceMake | 18 => .addrField | 19 => .load | 20 => .checkBounds | 21 => .call
  | n => .other n

def opnd : P Opnd := do
  let k ← nx
  let i ← nx
  return match k with | 0 => .val i | 1 => .const i | 2 => .str i | 3 => .func i | _ => .type

def inst : P Inst := do
  let o ← nx
  let r ← optN
  let t ← optN
  let as ← many opnd
  return ⟨opOf o, as, r, t⟩

def block : P Block := do
  let ps ← many nx
  let is ← many inst
  let k ← nx
  let h ← nx
  let t ← if h = 1 then (do return some (← opnd)) else pure none
  let ts ← many (do let b ← nx; let as ← many opnd; return (b, as))
  let term := match k, t, ts with
    | 0, _, [(b, as)] => Term.br b as
    | 1, some c, [(b, as), (d, bs)] => .cbr c b as d bs
    | 2, some c, ts => .switch c ts
    | 3, t, _ => .ret t
    | _, _, _ => .unreachable
  return ⟨ps, is, term⟩

def fn : P Fn := do
  let ps ← many nx
  let r ← optN
  let k ← nx
  let vs ← many nx
  let cs ← many (do if (← nx) = 0 then (do let h ← nx; let l ← nx; return Const.int ⟨UInt64.ofNat h, UInt64.ofNat l⟩) else return .float)
  let has ← nx
  let bs ← many block
  return ⟨ps, r, vs, cs, if has = 1 then some bs else none, match k with | 0 => .none | 1 => .requiresFailed | 2 => .ensuresFailed | _ => .other⟩

def module : P Module := do
  let c ← optN
  let ts ← many (do let t ← nx; let a ← nx; let b ← nx; return (⟨t, a, b⟩ : TyRow))
  let fs ← many fn
  return ⟨fs, ts, c⟩

def cols (n : Nat) : P (List (List Nat)) := do
  let mut r : Array (Array Nat) := #[]
  for _ in [0:n] do r := r.push (← many nx).toArray
  let len := (r.getD 0 #[]).size
  return (List.range len).map fun i => (r.map fun c => c.getD i 0).toList

def g (l : List Nat) (i : Nat) : Nat := l.getD i 0

def w (l : List Nat) (i : Nat) : W128 := ⟨UInt64.ofNat (g l i), UInt64.ofNat (g l (i + 1))⟩

def wit : P FnWitness := do
  let f ← nx
  let dom ← many nx
  let rm := (← cols 6).map fun l => (⟨g l 0, g l 1, g l 2, g l 3, g l 4, g l 5⟩ : CheckRow)
  let rf := (← cols 5).map fun l => (⟨g l 0, g l 1, g l 2, g l 3, g l 4⟩ : RfRow)
  let e := (← cols 12).map fun l => (⟨g l 0, g l 1, g l 2, g l 3, g l 4, g l 5, w l 6, g l 8, g l 9, g l 10, g l 11⟩ : WEdge)
  let pre := (← cols 8).map fun l => (⟨g l 0, g l 1, g l 2, g l 3, w l 4, g l 6, g l 7⟩ : SumRow)
  let ent := (← cols 6).map fun l => (⟨g l 0, g l 1, g l 2, g l 3, g l 4, g l 5⟩ : CheckRow)
  let sf := (← cols 5).map fun l => (⟨g l 0, g l 1, g l 2, g l 3, g l 4⟩ : SfRow)
  let post := (← cols 6).map fun l => (⟨g l 0, g l 1, g l 2, g l 3, w l 4, 0, 0⟩ : SumRow)
  let pa := (← cols 4).map fun l => (⟨g l 0, g l 1, g l 2, g l 3⟩ : PaRow)
  let cp := (← cols 4).map fun l => (⟨g l 0, g l 1, g l 2, g l 3⟩ : CpRow)
  let cg := (← cols 2).map fun l => (⟨g l 0, g l 1⟩ : CgRow)
  let cr := (← cols 5).map fun l => (⟨g l 0, g l 1, g l 2, g l 3, g l 4⟩ : CrRow)
  return ⟨f, dom, rm, rf, e, pre, ent, sf, post, pa, cp, cg, cr⟩

def line (l : List Nat) : String := String.join ((l.length :: l).map fun n => toString n ++ " ")

def rows (l : List SumRow) (entry : Bool) : String :=
  line (l.map (·.ak)) ++ line (l.map (·.ai)) ++ line (l.map (·.bk)) ++ line (l.map (·.bi)) ++
    line (l.map (·.w.hi.toNat)) ++ line (l.map (·.w.lo.toNat)) ++ (if entry then line (l.map (·.entry)) else "")

def beyond (M : Module) (x : FnWitness) (e : Nat) : Bool :=
  let is : Array Inst := match (M.fns[x.func]?).bind (·.body) with
    | some bs => (bs.flatMap (·.insts)).toArray
    | none => #[]
  (e == RJ_SOURCE && x.e.any fun e => [SRC_ASSERT, SRC_GETTER, SRC_ENSURES, SRC_ARG].contains e.sk) ||
    (e == RJ_EDGE && x.e.any fun e => e.sk == SRC_BITS && (is[e.sa]?).any (·.op == .shr))

def entered (M : Module) (x : FnWitness) : Bool :=
  match (M.fns[x.func]?).bind (·.body) with
  | some bs => x.dom.length == bs.length && bs.any fun b => match b.term with
    | .br t _ => t == 0
    | .cbr _ t _ f _ => t == 0 || f == 0
    | .switch _ ts => ts.any (·.1 == 0)
    | _ => false
  | none => false

def verdict (M : Module) (x : FnWitness) : String :=
  if entered M x then s!"no {RJ_ENTRY} " else
  match checkFunc M x with
  | .error e => s!"no {e} " ++ if beyond M x e then "beyond" else ""
  | .ok c => s!"ok {c.func} {if c.hasSum then 1 else 0} " ++ line c.insts ++ line c.jumps ++ line c.refuted ++ line c.entry ++ line c.safe ++
      line c.calls ++ line c.callRefuted ++ rows c.pre true ++ rows c.post false

def verdicts (numbers witnesses : ByteArray) : Array String := Id.run do
  let (M, _) := module.run (nums numbers, 0)
  let (n, s) := nx.run (nums witnesses, 0)
  let mut s := s
  let mut out : Array String := #[]
  for _ in [0:n] do
    let (x, s') := wit.run s
    s := s'
    out := out.push (verdict M x)
  return out

end Ir.Code.Verdict

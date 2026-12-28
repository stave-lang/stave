import WasmLeaf.CallPath
import WasmLeaf.CallOps

set_option autoImplicit false

namespace WasmLeaf.Path

open Wasm (LoadOp Memory Value ValTy)
open Ir (World Mem Val FnId Ty Types Region Vid Dest)

inductive Big | agg (as : List Arg) | enm (k : Nat) (as : List Arg)
deriving Repr, Inhabited

structure Pt where
  blk : Nat
  pos : Nat
  env : VEnv
  big : List (Vid × Big)
deriving Repr, Inhabited

inductive Eff
  | ret (a : Option Arg)
  | trap (k : Ir.TrapKind) (site : Option Nat)
  | store (p : Tm) (t : Ty) (v : Arg)
  | call (g : FnId) (res : Option Vid) (as : List Arg)
  | cut (blk : Nat) (env : VEnv)
  | halt
deriving Repr

inductive Go
  | wrong
  | to (k : Know) (p : Pt)
  | ask (t : Tm)
  | stop
  | eff (e : Eff)
deriving Repr

def Pt.next (p : Pt) (d : Option Vid) (a : Option Arg) : Pt :=
  { p with pos := p.pos + 1, env := match d, a with | some r, some a => (r, a) :: p.env | _, _ => p.env, big := [] }

def Pt.keep (p : Pt) (d : Option Vid) (a : Option Arg) : Pt :=
  { p.next d a with big := match d with | some r => p.big.filter fun e => e.1 != r | none => p.big }

inductive Tip | val (ss : List SV) | trap (k : Ir.TrapKind) | ask (t : Tm) | none

def settle (fs : List Fact) : Plan → Tip
  | .val ss => .val ss
  | .trap k => .trap k
  | .none => .none
  | .ite c p q => match decideT fs c with
    | some true => settle fs p
    | some false => settle fs q
    | none => .ask c

def readOp : Sh → Option LoadOp
  | .int ⟨_, 64⟩ => some .i64
  | .int ⟨_, 32⟩ => some .i32
  | .int ⟨true, 16⟩ => some .s16
  | .int ⟨false, 16⟩ => some .u16
  | .int ⟨true, 8⟩ => some .s8
  | .int ⟨false, 8⟩ => some .u8
  | .ptr => some .i64
  | _ => none

def wide (sh : Sh) : Nat := match sh with | .int it => it.bits / 8 | .bool => 1 | .ptr => 8 | .fat | .code => 16

def readS (k : Know) (sh : Sh) (p : Tm) : Option (List (Tm × Nat) × List SV) :=
  match sh with
  | .bool => some ([(p, 1)], [⟨.i32, mkNot (mkNot (.load .u8 k.ver p))⟩])
  | .fat | .code =>
    let q := mkAdd .i64 p (.const 8)
    some ([(q, 8), (p, 16)], [⟨.i64, .load .i64 k.ver p⟩, ⟨.i64, .load .i64 k.ver q⟩])
  | sh => (readOp sh).map fun op => ([(p, op.bytes)], [⟨loadTy op, .load op k.ver p⟩])

def jumpTo (P : Prog) (M : Ir.Module) (f : FnId) (cuts : List Nat) (k : Know) (p : Pt) (t : Ir.Target) : Go :=
  match M.block? f t.blk, opndsP M.tab.types P.places M.tab.strs p.env t.args with
  | some b, some as =>
    let env := bindP b.params as p.env
    if t.blk ∈ cuts then .eff (.cut t.blk env) else .to k ⟨t.blk, 0, env, p.big.filter fun e => !(b.params.any fun q => q.1 == e.1)⟩
  | _, _ => .stop

def pickS (fs : List Fact) (it : Ir.IT) (x : Tm) : List (Int × Ir.Target) → Ir.Target → Sum Ir.Target (Option Tm)
  | [], d => .inl d
  | (z, t) :: r, d => if it.fits z then
      let c := mkRel (wd it.bits) .eq x (lit it z)
      match decideT fs c with
      | some true => .inl t
      | some false => pickS fs it x r d
      | none => .inr (some c)
    else .inr none

def inst (P : Prog) (M : Ir.Module) (k : Know) (p : Pt) (i : Ir.Inst) : Go :=
  let T := M.tab.types
  match opndsP T P.places M.tab.strs p.env i.args with
  | none => .stop
  | some as =>
    if T.param i.op (i.ty.getD 0) (keysOf T i.tys) then .stop else
    match i.op with
    | .slot => match k.offs[p.pos]? with
      | some o => if o.1 ≤ k.need then .to k (p.keep i.res (some (.ptr, [⟨.i64, frT k.need o.1⟩]))) else .stop
      | none => .stop
    | .callInd => .stop
    | .sys .wasmUnreachable => .eff .halt
    | .table t => match P.tables t, kind T (i.ty.getD 0) with
      | some a, some .ptr => .to k (p.keep i.res (some (.ptr, [⟨.i64, .const (BitVec.ofNat 64 a)⟩])))
      | some a, some (.int ⟨false, 64⟩) => .to k (p.keep i.res (some (.int ⟨false, 64⟩, [⟨.i64, .const (BitVec.ofNat 64 a)⟩])))
      | _, _ => .stop
    | .call g => .eff (.call g i.res as)
    | .load => match as, kind T (i.ty.getD 0) with
      | [a], some sh => match word a.1 a.2 with
        | some t => if (T.lay (i.ty.getD 0)).size ≠ wide sh then .stop else match readS k sh t with
          | some r => .to { k with spans := r.1 ++ k.spans } (p.keep i.res (some (sh, r.2)))
          | none => .stop
        | none => .stop
      | _, _ => .stop
    | .store => match as with
      | [a, v] => match word a.1 a.2 with
        | some t => .eff (.store t (T.pointee ((i.tys.getD 0 none).getD 0)) v)
        | none => .stop
      | _ => .stop
    | op => match opQ T P.places op i.ty i.tys as with
      | none => .stop
      | some r => match settle k.facts r.2 with
        | .val ss => .to k (p.keep i.res (r.1.map fun sh => (sh, ss)))
        | .trap q => .eff (.trap q i.site)
        | .ask t => .ask t
        | .none => .stop

def term (P : Prog) (M : Ir.Module) (f : FnId) (cuts : List Nat) (k : Know) (p : Pt) : Ir.Term → Go
  | .br t => jumpTo P M f cuts k p t
  | .cbr c t e => match opndP M.tab.types P.places M.tab.strs p.env c with
    | some a => match cond a.1 a.2 with
      | some x => match decideT k.facts x with
        | some true => jumpTo P M f cuts k p t
        | some false => jumpTo P M f cuts k p e
        | none => .ask x
      | none => .stop
    | none => .stop
  | .switch c cs d => match opndP M.tab.types P.places M.tab.strs p.env c with
    | some a => match scal a.1 a.2 with
      | some (it, x) => match pickS k.facts it x cs d with
        | .inl t => jumpTo P M f cuts k p t
        | .inr (some c) => .ask c
        | .inr none => .stop
      | none => .stop
    | none => .stop
  | .ret none => .eff (.ret none)
  | .ret (some o) => match opndP M.tab.types P.places M.tab.strs p.env o with
    | some a => .eff (.ret (some a))
    | none => .stop
  | .unreachable => .wrong

def inext (P : Prog) (M : Ir.Module) (f : FnId) (cuts : List Nat) (k : Know) (p : Pt) : Go :=
  match M.block? f p.blk with
  | none => .stop
  | some b => match b.insts[p.pos]? with
    | some i => inst P M k p i
    | none => term P M f cuts k p b.term

def slotsAt (θ : Env) (need : Nat) (offs : List (Nat × Nat)) : List Region :=
  offs.map fun o => ⟨BitVec.ofNat 64 ((θ.atom 0).toNat - need + o.1), o.2, .slot⟩

def IsBig (θ : Env) : Big → Val → Prop
  | .agg as, x => ∃ xs, x = .agg xs ∧ Ars θ as xs
  | .enm k as, x => ∃ xs, x = .enm k xs ∧ Ars θ as xs

def BigOk (θ : Env) (bs : List (Vid × Big)) (r : Ir.Env) : Prop := ∀ e ∈ bs, ∃ x, r[e.1]? = some x ∧ IsBig θ e.2 x

theorem bigNone {θ : Env} {r : Ir.Env} : BigOk θ [] r := fun _ h => nomatch h

theorem BigOk.drop {θ : Env} {bs : List (Vid × Big)} {r : Ir.Env} (h : BigOk θ bs r) (d : Vid) (x : Val) :
    BigOk θ (bs.filter fun e => e.1 != d) (r.insert d x) := by
  intro e he
  obtain ⟨h1, h2⟩ := List.mem_filter.mp he
  obtain ⟨y, h3, h4⟩ := h e h1
  refine ⟨y, ?_, h4⟩
  rw [Std.TreeMap.getElem?_insert, ite_eq_right (by simpa using fun e => (by simpa using h2 : _ ≠ _) e.symm)]
  exact h3

theorem BigOk.bind {θ : Env} {bs : List (Vid × Big)} : ∀ (ps : List (Vid × Ty)) (xs : List Val) {r : Ir.Env}, BigOk θ bs r →
    BigOk θ (bs.filter fun e => !(ps.any fun q => q.1 == e.1)) (Ir.bind ps xs r)
  | [], _, r, h => fun e he => h e (List.mem_filter.mp he).1
  | _ :: _, [], r, h => fun e he => h e (List.mem_filter.mp he).1
  | p :: ps, x :: xs, r, h => by
    have h1 := BigOk.bind ps xs (h.drop p.1 x)
    intro e he
    obtain ⟨h2, h3⟩ := List.mem_filter.mp he
    rw [List.any_cons, Bool.not_or, Bool.and_eq_true] at h3
    refine h1 e (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨h2, ?_⟩, h3.2⟩)
    have h4 := h3.1
    simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h4
    simpa using fun e => h4 e.symm

structure Here (f : FnId) (own : List Region) (θ : Env) (p : Pt) (fi : Ir.Frame) : Prop where
  fn : fi.fn = f
  blk : fi.blk = p.blk
  pos : fi.pos = p.pos
  slots : fi.slots = own
  env : EnvOk θ p.env fi.env
  big : BigOk θ p.big fi.env

theorem settle_ok {θ : Env} {fs : List Fact} (hf : Holds θ fs) {A : List SV → Prop} {Q : Ir.TrapKind → Prop} {p : Plan} (h : Got A Q θ p) :
    (∀ ss, settle fs p = .val ss → A ss) ∧ ∀ k, settle fs p = .trap k → Q k := by
  induction h with
  | val h => exact ⟨fun ss e => by cases e; exact h, fun k e => (nomatch e)⟩
  | trap h => exact ⟨fun ss e => (nomatch e), fun k e => by cases e; exact h⟩
  | yes h _ ih =>
    unfold settle
    split
    · exact ih
    · rename_i hd
      exact absurd ((decideT_eval hf hd).mp h) (by decide)
    · exact ⟨fun ss e => (nomatch e), fun k e => (nomatch e)⟩
  | no h _ ih =>
    unfold settle
    split
    · rename_i hd
      exact absurd h ((decideT_eval hf hd).mpr rfl)
    · exact ih
    · exact ⟨fun ss e => (nomatch e), fun k e => (nomatch e)⟩

section Ir

variable {W : World} {M : Ir.Module} {fi : Ir.Frame} {rest : List Ir.Frame} {m : Mem} {b : Ir.Block} {i : Ir.Inst}

theorem at_inst (hb : M.block? fi.fn fi.blk = some b) (hi : b.insts[fi.pos]? = some i) (ho : i.op ≠ .slot) (c : Ir.Choice) :
    Ir.step W.toFixed M c ⟨fi :: rest, m⟩ = Ir.stepAct M c fi rest m i
      (Ir.act W.toFixed M.tab m c.fill i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed M.tab fi.env))) := by
  unfold Ir.step
  dsimp only
  rw [hb]
  dsimp only
  rw [hi]
  dsimp only
  unfold Ir.stepInst
  rw [ite_eq_right ho]

theorem at_term (hb : M.block? fi.fn fi.blk = some b) (hi : b.insts[fi.pos]? = none) (c : Ir.Choice) :
    Ir.step W.toFixed M c ⟨fi :: rest, m⟩ = Ir.stepTerm W.toFixed M fi rest m b.term := by
  unfold Ir.step
  dsimp only
  rw [hb]
  dsimp only
  rw [hi]

def filled (r : Ir.Raw) : Ir.Choice := ⟨false, [], r⟩

theorem runs_inst (hb : M.block? fi.fn fi.blk = some b) (hi : b.insts[fi.pos]? = some i) (ho : i.op ≠ .slot) {r : Ir.Raw}
    {v : Option Val} {m' : Mem}
    (h : Ir.act W.toFixed M.tab m r i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed M.tab fi.env)) = .val v m') :
    Ir.Runs W M ⟨fi :: rest, m⟩ [] ⟨fi.after i.res v :: rest, m'⟩ :=
  .one (.silent (c := filled r) (by rw [at_inst hb hi ho]; show Ir.stepAct _ _ _ _ _ _ (Ir.act _ _ _ r _ _ _ _) = _; rw [h]; rfl))

theorem ends_inst (hb : M.block? fi.fn fi.blk = some b) (hi : b.insts[fi.pos]? = some i) (ho : i.op ≠ .slot) {r : Ir.Raw} {q : Ir.TrapKind}
    (h : Ir.act W.toFixed M.tab m r i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed M.tab fi.env)) = .trap q) :
    Ir.Ends W M ⟨fi :: rest, m⟩ [] (.trap q i.site m) :=
  ⟨_, filled r, .here _, by rw [at_inst hb hi ho]; show Ir.stepAct _ _ _ _ _ _ (Ir.act _ _ _ r _ _ _ _) = _; rw [h]; rfl⟩

theorem wrong_inst (hb : M.block? fi.fn fi.blk = some b) (hi : b.insts[fi.pos]? = some i) (ho : i.op ≠ .slot) {r : Ir.Raw} {q : Ir.Wrong}
    (h : Ir.act W.toFixed M.tab m r i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed M.tab fi.env)) = .wrong q) :
    Ir.Ends W M ⟨fi :: rest, m⟩ [] (.wrong q) :=
  ⟨_, filled r, .here _, by rw [at_inst hb hi ho]; show Ir.stepAct _ _ _ _ _ _ (Ir.act _ _ _ r _ _ _ _) = _; rw [h]; rfl⟩

end Ir

theorem Here.next {f : FnId} {own : List Region} {θ : Env} {p : Pt} {fi : Ir.Frame} (h : Here f own θ p fi) {d : Option Vid}
    {a : Option Arg} {v : Option Val} (hv : match a, v with | some a, some x => Is θ a.1 x a.2 | none, none => True | _, _ => False) :
    Here f own θ (p.next d a) (fi.after d v) := by
  refine ⟨h.fn, h.blk, by show fi.pos + 1 = p.pos + 1; rw [h.pos], h.slots, ?_, bigNone⟩
  unfold Pt.next Ir.Frame.after Ir.Env.set
  cases d with
  | none => exact h.env
  | some r =>
    cases a with
    | none => cases v with
      | none => exact h.env
      | some x => exact hv.elim
    | some a => cases v with
      | none => exact hv.elim
      | some x => exact h.env.insert hv

theorem Here.keep {f : FnId} {own : List Region} {θ : Env} {p : Pt} {fi : Ir.Frame} (h : Here f own θ p fi) {d : Option Vid}
    {a : Option Arg} {v : Option Val} (hv : match a, v with | some a, some x => Is θ a.1 x a.2 | none, none => True | _, _ => False) :
    Here f own θ (p.keep d a) (fi.after d v) := by
  have H := h.next (d := d) hv
  refine ⟨H.fn, H.blk, H.pos, H.slots, H.env, ?_⟩
  unfold Pt.keep Ir.Frame.after Ir.Env.set
  cases d with
  | none => exact h.big
  | some r => cases v with
    | none => exact fun e he => h.big e (List.mem_filter.mp he).1
    | some x => exact h.big.drop r x

end WasmLeaf.Path

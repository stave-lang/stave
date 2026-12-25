import IrKit.Stack
set_option autoImplicit false

namespace Ir

section
variable {F : Fixed} {T : Tables} {m : Mem} {fill : Raw} {ty : Option Ty} {tys : List (Option Ty)} {as : List Val}

theorem act_callInd : act F T m fill .callInd ty tys as = match as.getD 0 (.int 0) with
    | .code f e => match F.fnAt f with
      | some g => .call g (as.drop 1 ++ [.addr e]) false
      | none => .wrong .badFn
    | _ => .wrong .stuck := rfl

theorem act_cpuInit : act F T m fill .cpuInit ty tys as = match T.init with
    | some f => .call f [] false
    | none => .val none m := rfl

theorem act_callOnStack : act F T m fill .callOnStack ty tys as =
    if (as.getD 0 (.int 0)).word = F.table .mainAddr then match T.main with
      | some f => .call f [] true
      | none => .wrong .badFn
    else match F.fnAt (as.getD 0 (.int 0)).word with
      | some f => .call f [as.getD 1 (.int 0)] false
      | none => .wrong .badFn := rfl

theorem act_call {op : Op} {q : FnId} {bs : List Val} {st : Bool} (h : act F T m fill op ty tys as = .call q bs st) :
    (∀ m' fill', act F T m' fill' op ty tys as = .call q bs st) ∧
      (op = .call q ∨ (∃ w, F.fnAt w = some q) ∨ T.init = some q ∨ T.main = some q) := by
  cases op
  case callInd =>
    simp only [act_callInd] at h ⊢
    refine ⟨fun _ _ => h, ?_⟩
    split at h
    · split at h
      · rename_i hf; cases h; exact .inr (.inl ⟨_, hf⟩)
      · cases h
    · cases h
  case cpuInit =>
    simp only [act_cpuInit] at h ⊢
    split at h
    · rename_i hf; cases h; exact ⟨fun _ _ => rfl, .inr (.inr (.inl hf))⟩
    · cases h
  case callOnStack =>
    simp only [act_callOnStack] at h ⊢
    refine ⟨fun _ _ => h, ?_⟩
    split at h
    · split at h
      · rename_i hf; cases h; exact .inr (.inr (.inr hf))
      · cases h
    · split at h
      · rename_i hf; cases h; exact .inr (.inl ⟨_, hf⟩)
      · cases h
  case call f => cases h; exact ⟨fun _ _ => rfl, .inl rfl⟩
  all_goals
    exfalso
    unfold act at h
    dsimp only at h
    split at h
    · unfold Fixed.lanes at h
      dsimp only at h
      split at h <;> cases h
  case load => unfold loadAt at h; split at h <;> cases h
  case threadBlock => split at h <;> first | (unfold loadAt at h; split at h <;> cases h; done) | cases h
  case store => unfold storeAt at h; split at h <;> cases h
  case storeStream => unfold storeAt at h; split at h <;> cases h
  case vecMem o =>
    unfold vecMem at h
    split at h
    · cases h
    · split at h
      · unfold runLoad at h; split at h <;> cases h
      · unfold runStore at h; split at h <;> cases h
  all_goals
    try dsimp only at h
    repeat' split at h
    all_goals cases h

end

theorem step_none {F : Fixed} {M : Module} {c : Choice} {f : Frame} {ss : List Frame} {n : Mem}
    (h : M.code f = none) : step F M c ⟨f :: ss, n⟩ = .fin (.wrong .stuck) := by
  unfold Module.code at h
  unfold step
  dsimp only
  cases hb : M.block? f.fn f.blk with
  | none => rfl
  | some b => rw [hb] at h; cases h

def Term.pick (F : Fixed) (T : Tables) (e : Env) : Term → Option Target
  | .br t => some t
  | .cbr c t f => some (if (opnd F T e c).isTrue then t else f)
  | .switch c cs d => some (((cs.find? (·.1 == (opnd F T e c).toInt)).map (·.2)).getD d)
  | _ => none

theorem stepTerm_pick {F : Fixed} {M : Module} {f : Frame} {ss : List Frame} {n : Mem} {e : Term} {t : Target}
    (h : e.pick F M.tab f.env = some t) : stepTerm F M f ss n e = jump F M f ss n t := by
  cases e <;> cases h <;> rfl

def Frame.goto (F : Fixed) (T : Tables) (f : Frame) (t : Target) (b : Block) : Frame :=
  { f with blk := t.blk, pos := 0, env := bind b.params (t.args.map (opnd F T f.env)) f.env }

theorem bottom_goto (F : Fixed) (T : Tables) (f : Frame) (fs : List Frame) (t : Target) (b : Block) :
    bottom (f.goto F T t b :: fs) = bottom (f :: fs) := bottom_same rfl

theorem jump_some {F : Fixed} {M : Module} {f : Frame} {ss : List Frame} {n : Mem} {t : Target} {b : Block}
    (h : M.block? f.fn t.blk = some b) : jump F M f ss n t = .next ⟨f.goto F M.tab t b :: ss, n⟩ := by
  unfold jump; rw [h]; rfl

theorem jump_none {F : Fixed} {M : Module} {f : Frame} {ss : List Frame} {n : Mem} {t : Target}
    (h : M.block? f.fn t.blk = none) : jump F M f ss n t = .fin (.wrong .stuck) := by
  unfold jump; rw [h]

namespace Duo

variable {K : Duo} {fs : List Frame} {f g : Frame} {n m : Mem} {k : Nat} {i o : Bool}

def quietly : Choice := ⟨false, [], fun _ => 0⟩

theorem Goal.jumpIn {e : Term} {t : Target} (he : K.A.code f = some (.inr e))
    (hp : e.pick K.W.toFixed K.A.tab f.env = some t)
    (next : ∀ b, K.A.block? f.fn t.blk = some b → K.Goal k true o (f.goto K.W.toFixed K.A.tab t b :: fs) g n m) :
    K.Goal (k + 1) i o (f :: fs) g n m := by
  cases hb : K.A.block? f.fn t.blk with
  | none =>
    refine Goal.wrong (w := .stuck) (c := quietly) fun ss => ?_
    rw [List.cons_append, step_term he, stepTerm_pick hp, jump_none hb]
  | some b =>
    refine Goal.input (c := quietly) (fun ss => ?_) (bottom_goto _ _ f fs t b) id (fun _ h => h) (next b hb)
    rw [List.cons_append, step_term he, stepTerm_pick hp, jump_some hb]; rfl

theorem Goal.jumpOut {e : Term} {t : Target} {b : Block} (he : K.B.code g = some (.inr e))
    (hp : e.pick K.W.toFixed K.B.tab g.env = some t) (hb : K.B.block? g.fn t.blk = some b)
    (next : K.Goal k i true fs (g.goto K.W.toFixed K.B.tab t b) n m) : K.Goal (k + 1) i o fs g n m := by
  refine Goal.output (g' := fun _ => g.goto K.W.toFixed K.B.tab t b) (m' := fun _ => m) (fun c ts => ?_) (fun _ => rfl)
    (fun _ => id) (fun _ _ h => h) fun _ => next
  rw [step_term he, stepTerm_pick hp, jump_some hb]

theorem Goal.slotIn {a : Inst} (ha : K.A.code f = some (.inl a)) (sa : a.op = .slot)
    (next : ∀ r, f.slots[f.pos]? = some r → K.Goal k true o (f.after a.res (some (.addr r.base)) :: fs) g n m) :
    K.Goal (k + 1) i o (f :: fs) g n m := by
  cases hr : f.slots[f.pos]? with
  | none =>
    refine Goal.wrong (w := .stuck) (c := quietly) fun ss => ?_
    rw [List.cons_append, step_inst ha]; unfold stepInst; rw [ite_eq_left sa, hr]
  | some r =>
    refine Goal.input (c := quietly) (fun ss => ?_) (bottom_after f fs _ _) id (fun _ h => h) (next r hr)
    rw [List.cons_append, step_inst ha]; unfold stepInst; rw [ite_eq_left sa, hr]; rfl

theorem Goal.slotOut {b : Inst} {r : Region} (hb : K.B.code g = some (.inl b)) (sb : b.op = .slot)
    (hr : g.slots[g.pos]? = some r) (next : K.Goal k i true fs (g.after b.res (some (.addr r.base))) n m) :
    K.Goal (k + 1) i o fs g n m := by
  refine Goal.output (g' := fun _ => g.after b.res (some (.addr r.base))) (m' := fun _ => m) (fun c ts => ?_)
    (fun _ => rfl) (fun _ => id) (fun _ _ h => h) fun _ => next
  rw [step_inst hb]; unfold stepInst; rw [ite_eq_left sb, hr]

theorem Goal.stuckIn (h : K.A.code f = none) : K.Goal (k + 1) i o (f :: fs) g n m :=
  Goal.wrong (w := .stuck) (c := quietly) fun ss => by rw [List.cons_append, step_none h]

theorem Goal.dead (h : K.A.code f = some (.inr .unreachable)) : K.Goal (k + 1) i o (f :: fs) g n m :=
  Goal.wrong (w := .unreachable) (c := quietly) fun ss => by rw [List.cons_append, step_term h]; rfl

end Duo

structure Pass where
  W : World
  A : Module
  B : Module
  pairs : FnId → FnId → Prop
  rel : List Frame → Frame → Mem → Mem → Prop

namespace Pass

open Duo (inputs enter_owns)

variable (P : Pass)

def Closed (bs : Array Block) : Prop := ∀ (b : Nat) (k : Block) (p : Nat) (i : Inst) (f : FnId),
  bs[b]? = some k → k.insts[p]? = some i → i.op = .call f → P.pairs f f

inductive Twin : List Frame → Frame → Prop
  | mk {g : Frame} {bs : Array Block} (d : Dest) : P.A.body? g.fn = some bs → P.B.body? g.fn = some bs → P.Closed bs →
      Twin [{ g with dest := d }] g

def duo : Duo := ⟨P.W, P.A, P.B, fun fs g n m => P.Twin fs g ∨ P.rel fs g n m⟩

inductive Pair (a b : FnId) : Prop
  | gone : P.A.fn? a = none → Pair a b
  | outside {x y : Fn} : a = b → P.A.fn? a = some x → x.body = none → P.B.fn? b = some y → y.body = none → Pair a b
  | same {bs : Array Block} : a = b → P.A.body? a = some bs → P.B.body? b = some bs → P.Closed bs →
      P.A.sig a = P.B.sig b → Pair a b
  | changed {x y : Array Block} : P.A.body? a = some x → P.B.body? b = some y → P.A.sig a = P.B.sig b →
      P.duo.Enters a b → Pair a b

structure Ok : Prop where
  sane : P.duo.Sane
  dyn : ∀ w f, P.W.fnAt w = some f → P.pairs f f
  boot : ∀ f, P.A.tab.init = some f ∨ P.A.tab.main = some f → P.pairs f f
  pair : ∀ a b, P.pairs a b → P.Pair a b
  walk : ∃ N, ∀ fs g n m, P.rel fs g n m → P.duo.Goal N false false fs g n m

variable {P}

theorem body_fn {M : Module} {f : FnId} {bs : Array Block} (h : M.body? f = some bs) :
    ∃ x, M.fn? f = some x ∧ x.body = some bs := Option.bind_eq_some_iff.mp h

theorem body_block {M N : Module} {f : FnId} {bs : Array Block} (h : M.body? f = some bs) (k : N.body? f = some bs)
    (b : Bid) : M.block? f b = N.block? f b := by simp only [Module.block?, h, k]

theorem twin_enters (tab : P.A.tab = P.B.tab) {a : FnId} {bs : Array Block} (h1 : P.A.body? a = some bs)
    (h2 : P.B.body? a = some bs) (h3 : P.Closed bs) : P.duo.Enters a a where
  takes x := by
    show P.A.takes a x ↔ P.B.takes a x
    simp only [Module.takes, body_block h1 h2]
  go {c as d e n m g m'} hl hn hm he := by
    obtain ⟨b, e1, e2, e3, e4, rfl⟩ := enter_go he
    change P.B.block? a 0 = some b at e1
    change place (slotLays P.B.tab.types b) c.slots m.live = some g.slots at e3
    rw [← body_block h1 h2] at e1
    rw [← tab] at e3
    refine ⟨c.slots, _, enter_of (M := P.A) (c := ⟨false, c.slots, c.fill⟩) d e1 e2 (place_sub e3 hl.2.1), Mem.open_same hl _, .inl ?_⟩
    have := Twin.mk (P := P) (g := g) d (by rw [e4]; exact h1) (by rw [e4]; exact h2) h3
    rwa [show ({ g with dest := d } : Frame) = ⟨a, 0, 0, bind b.params as ∅, g.slots, d⟩ by rw [e4]] at this

theorem link (tab : P.A.tab = P.B.tab) {a b : FnId} (h : P.Pair a b) : P.duo.Link a b := by
  cases h with
  | gone h => exact .gone h
  | outside h1 h2 h3 h4 h5 => exact .outside h1 h2 h3 h4 h5
  | same h1 h2 h3 h4 h5 =>
    subst h1
    obtain ⟨x, x1, x2⟩ := body_fn h2
    obtain ⟨y, y1, y2⟩ := body_fn h3
    exact .inside x1 (by rw [x2]; rfl) y1 (by rw [y2]; rfl) h5 (twin_enters tab h2 h3 h4)
  | changed h1 h2 h4 h3 =>
    obtain ⟨x, x1, x2⟩ := body_fn h1
    obtain ⟨y, y1, y2⟩ := body_fn h2
    exact .inside x1 (by rw [x2]; rfl) y1 (by rw [y2]; rfl) h4 h3

end Pass
end Ir

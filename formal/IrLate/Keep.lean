import IrLate.Hold
set_option autoImplicit false

namespace Ir.Late

open Elide

def clear : Op → Bool
  | .arith _ | .total _ | .cast _ | .select | .sliceLen | .sliceMake => true
  | _ => false

theorem clear_val {F : Fixed} {T : Tables} {m : Mem} {fill : Raw} {op : Op} {ty : Option Ty} {tys : List (Option Ty)} {as : List Val}
    (h : clear op = true) : (∃ k, act F T m fill op ty tys as = .trap k) ∨ (∃ w, act F T m fill op ty tys as = .wrong w) ∨
      ∃ v, act F T m fill op ty tys as = .val (some v) m := by
  unfold act
  dsimp only
  split
  · unfold Fixed.lanes
    dsimp only
    split
    · exact .inl ⟨_, rfl⟩
    · exact .inr (.inr ⟨_, rfl⟩)
  · cases op <;> first | (cases h; done) | skip
    · dsimp only
      split
      · exact .inr (.inr ⟨_, rfl⟩)
      · exact .inl ⟨_, rfl⟩
    · exact .inr (.inr ⟨_, rfl⟩)
    · exact .inr (.inr ⟨_, rfl⟩)
    · exact .inr (.inr ⟨_, rfl⟩)
    · exact .inr (.inr ⟨_, rfl⟩)
    · dsimp only
      split
      · exact .inr (.inr ⟨_, rfl⟩)
      · exact .inr (.inl ⟨_, rfl⟩)

def Passed (F : Fixed) (T : Tables) (i : Inst) (e : Env) : Prop :=
  ∀ a b, i.op = .checkBounds → i.args = [a, b] → (opnd F T e a).toInt < (opnd F T e b).toInt

theorem passed_act {F : Fixed} {T : Tables} {i : Inst} {e : Env} {m m' : Mem} {fill : Raw} {v : Option Val}
    (h : act F T m fill i.op i.ty i.tys (i.args.map (opnd F T e)) = .val v m') : Passed F T i e := by
  intro a b ho ha
  rw [ho, ha] at h
  have h : (if (opnd F T e a).toInt < (opnd F T e b).toInt then Act.val none m else .trap .bounds) = .val v m' := h
  split at h
  · assumption
  · cases h

theorem passed_ask {F : Fixed} {T : Tables} {i : Inst} {e : Env} {m : Mem} {fill : Raw} {o : Ask} {as : List Val}
    (h : act F T m fill i.op i.ty i.tys (i.args.map (opnd F T e)) = .ask o as) : Passed F T i e := by
  intro a b ho ha
  rw [ho, ha] at h
  have h : (if (opnd F T e a).toInt < (opnd F T e b).toInt then Act.val none m else .trap .bounds) = .ask o as := h
  split at h <;> cases h

theorem passed_call {F : Fixed} {T : Tables} {i : Inst} {e : Env} {m : Mem} {fill : Raw} {f : FnId} {as : List Val} {t : Bool}
    (h : act F T m fill i.op i.ty i.tys (i.args.map (opnd F T e)) = .call f as t) : Passed F T i e := by
  intro a b ho ha
  rw [ho, ha] at h
  have h : (if (opnd F T e a).toInt < (opnd F T e b).toInt then Act.val none m else .trap .bounds) = .call f as t := h
  split at h <;> cases h

inductive Became (F : Fixed) (T : Tables) (i : Inst) (e : Env) : Env → Prop
  | rest : i.res = none → Passed F T i e → Became F T i e e
  | wait : clear i.op = false → Passed F T i e → Became F T i e e
  | put {r : Vid} {v : Val} : i.res = some r → (clear i.op = false ∨ ∃ m fill m', act F T m fill i.op i.ty i.tys (i.args.map (opnd F T e)) = .val (some v) m') →
      Became F T i e (e.insert r v)

structure Keeps (W : World) (A : Module) (g : FnId) (bs : Array Block) (P : Frame → Prop) : Prop where
  first : ∀ b, bs[0]? = some b → ∀ as sl d, P ⟨g, 0, 0, bind b.params as ∅, sl, d⟩
  next : ∀ f b i e, f.fn = g → P f → f.Fine A → bs[f.blk]? = some b → b.insts[f.pos]? = some i → Became W.toFixed A.tab i f.env e →
    P { f with pos := f.pos + 1, env := e }
  jump : ∀ f b u d, f.fn = g → P f → f.Fine A → bs[f.blk]? = some b → b.insts[f.pos]? = none → b.term.pick W.toFixed A.tab f.env = some u →
    bs[u.blk]? = some d → P (f.goto W.toFixed A.tab u d)

inductive Standing (g : FnId) (P : Frame → Prop) : List Frame → Prop
  | nil : Standing g P []
  | cons {f : Frame} {rest : List Frame} : (f.fn = g → P f) → (∀ w, rest.head? = some w → w.fn = g → ∀ v, P { w with env := give w.env f.dest v }) →
      Standing g P rest → Standing g P (f :: rest)

section
variable {Z : Starts} {W : World} {A : Module} {bs : Array Block} {P : Frame → Prop}

theorem Standing.top {g : FnId} {f f' : Frame} {rest : List Frame} (h : Standing g P (f :: rest)) (hf : f'.fn = f.fn) (hd : f'.dest = f.dest)
    (hb : f.fn = g → P f') : Standing g P (f' :: rest) := by
  cases h with
  | cons h1 h2 h3 => exact .cons (fun e => hb (hf ▸ e)) (by rw [hd]; exact h2) h3

theorem keep_step {g : FnId} (hx : A.body? g = some bs) (K : Keeps W A g bs P) {s t : State} {tr : List Event}
    (hA : Fine W A) (hW : Reached W A s) (h : Standing g P s.frames) (st : Step W A s tr t) : Standing g P t.frames := by
  have fine := (hA.at hW).2
  obtain ⟨fs, n⟩ := s
  have key : ∃ c, step W.toFixed A c ⟨fs, n⟩ = .next t ∨ ∃ o as k r m, step W.toFixed A c ⟨fs, n⟩ = .ask o as k ∧ t = k r m := by
    cases st with
    | silent h => exact ⟨_, .inl h⟩
    | outside h _ => exact ⟨_, .inr ⟨_, _, _, _, _, h, rfl⟩⟩
  clear st
  obtain ⟨ch, key⟩ := key
  cases fs with
  | nil => unfold step at key; rcases key with key | ⟨_, _, _, _, _, key, _⟩ <;> cases key
  | cons f rest =>
  have fine := fine f rfl
  have whole := h
  cases h with
  | cons h1 h2 h3 =>
  cases hb : A.block? f.fn f.blk with
  | none =>
    have : step W.toFixed A ch ⟨f :: rest, n⟩ = .fin (.wrong .stuck) := by unfold step; simp only [hb]
    rw [this] at key
    rcases key with key | ⟨_, _, _, _, _, key, _⟩ <;> cases key
  | some b =>
  have cd := code_split hb
  have own : f.fn = g → bs[f.blk]? = some b := fun e => by
    have : A.body? f.fn = some bs := e ▸ hx
    simpa only [Module.block?, this, Option.bind_some] using hb
  cases hi : b.insts[f.pos]? with
  | some i =>
    rw [hi] at cd
    have go : ∀ e, Became W.toFixed A.tab i f.env e → Standing g P ({ f with pos := f.pos + 1, env := e } :: rest) := fun e k =>
      whole.top rfl rfl fun own' => K.next f b i e own' (h1 own') fine (own own') hi k
    have wide : ∀ v, clear i.op = false → Passed W.toFixed A.tab i f.env → Became W.toFixed A.tab i f.env (f.env.set i.res v) := by
      intro v hs hq
      cases hr : i.res with
      | none => exact .rest hr hq
      | some r => cases v with
        | none => exact .wait hs hq
        | some v => exact .put hr (.inl hs)
    by_cases hs : i.op = .slot
    · rw [step_inst cd] at key
      unfold stepInst at key
      rw [ite_eq_left hs] at key
      split at key <;> rcases key with key | ⟨_, _, _, _, _, key, _⟩ <;> cases key
      exact go _ (wide _ (by rw [hs]; rfl) fun _ _ h => by rw [hs] at h; cases h)
    · rw [step_act cd hs] at key
      cases ha : act W.toFixed A.tab n ch.fill i.op i.ty i.tys (i.args.map (opnd W.toFixed A.tab f.env)) with
      | trap q => rw [ha] at key; rcases key with key | ⟨_, _, _, _, _, key, _⟩ <;> cases key
      | wrong q => rw [ha] at key; rcases key with key | ⟨_, _, _, _, _, key, _⟩ <;> cases key
      | val v m' =>
        rw [ha] at key
        rcases key with key | ⟨_, _, _, _, _, key, _⟩ <;> cases key
        refine go _ ?_
        cases hsc : clear i.op with
        | false => exact wide v hsc (passed_act ha)
        | true =>
          rcases clear_val (F := W.toFixed) (T := A.tab) (m := n) (fill := ch.fill) (ty := i.ty) (tys := i.tys) (as := i.args.map (opnd W.toFixed A.tab f.env)) hsc
            with ⟨q, k⟩ | ⟨w, k⟩ | ⟨w, k⟩ <;> rw [ha] at k <;> cases k
          cases hr : i.res with
          | none => exact .rest hr (passed_act ha)
          | some r => exact .put hr (.inr ⟨_, _, _, ha⟩)
      | ask o' as' =>
        have hsc : clear i.op = false := by
          refine Classical.byContradiction fun no => ?_
          rcases clear_val (F := W.toFixed) (T := A.tab) (m := n) (fill := ch.fill) (ty := i.ty) (tys := i.tys) (as := i.args.map (opnd W.toFixed A.tab f.env))
            (by simpa using no) with ⟨q, k⟩ | ⟨w, k⟩ | ⟨w, k⟩ <;> rw [ha] at k <;> cases k
        rw [ha] at key
        rcases key with key | ⟨_, _, _, _, _, key, rfl⟩ <;> cases key
        exact go _ (wide _ hsc (passed_ask ha))
      | call q as sta =>
        have hsc : clear i.op = false := by
          refine Classical.byContradiction fun no => ?_
          rcases clear_val (F := W.toFixed) (T := A.tab) (m := n) (fill := ch.fill) (ty := i.ty) (tys := i.tys) (as := i.args.map (opnd W.toFixed A.tab f.env))
            (by simpa using no) with ⟨q, k⟩ | ⟨w, k⟩ | ⟨w, k⟩ <;> rw [ha] at k <;> cases k
        rw [ha] at key
        simp only [stepAct] at key
        split at key
        · rcases key with key | ⟨_, _, _, _, _, key, _⟩ <;> cases key
        split at key
        · rcases key with key | ⟨_, _, _, _, _, key, _⟩ <;> cases key
        split at key
        · rcases key with key | ⟨_, _, _, _, _, key, rfl⟩ <;> cases key
          exact go _ (wide _ hsc (passed_call ha))
        · split at key
          · split at key
            · rename_i fr m' he
              rcases key with key | ⟨_, _, _, _, _, key, _⟩ <;> cases key
              obtain ⟨b0, e1, e2, _, e4, _⟩ := enter_go he
              refine .cons (fun e => ?_) (fun w hw e v => ?_) (go _ (.wait hsc (passed_call ha)))
              · rw [e4] at e ⊢
                have e : q = g := e
                subst e
                simp only [Module.block?, hx, Option.bind_some] at e1
                exact K.first b0 e1 _ _ _
              · cases hw
                rw [e4]
                refine K.next f b i _ e (h1 e) fine (own e) hi ?_
                show Became _ _ i f.env (give f.env (dest i.res sta) v)
                cases hr : i.res with
                | none => exact .rest hr (passed_call ha)
                | some r => cases sta <;> exact .put hr (.inl hsc)
            · rcases key with key | ⟨_, _, _, _, _, key, _⟩ <;> cases key
            · rcases key with key | ⟨_, _, _, _, _, key, _⟩ <;> cases key
          · rcases key with key | ⟨_, _, _, _, _, key, _⟩ <;> cases key
  | none =>
    rw [hi] at cd
    rw [step_term cd] at key
    cases hp : b.term.pick W.toFixed A.tab f.env with
    | some u =>
      rw [stepTerm_pick hp] at key
      cases hc : A.block? f.fn u.blk with
      | none =>
        rw [jump_none hc] at key
        rcases key with key | ⟨_, _, _, _, _, key, _⟩ <;> cases key
      | some d =>
        rw [jump_some hc] at key
        rcases key with key | ⟨_, _, _, _, _, key, _⟩ <;> cases key
        refine whole.top rfl rfl fun e => K.jump f b u d e (h1 e) fine (own e) hi hp ?_
        have : A.body? f.fn = some bs := e ▸ hx
        simpa only [Module.block?, this, Option.bind_some] using hc
    | none =>
      cases hr : b.term with
      | br => rw [hr] at hp; cases hp
      | cbr => rw [hr] at hp; cases hp
      | switch => rw [hr] at hp; cases hp
      | unreachable =>
        rw [hr] at key
        rcases key with key | ⟨_, _, _, _, _, key, _⟩ <;> cases key
      | ret o =>
        rw [hr] at key
        cases rest with
        | nil => rcases key with key | ⟨_, _, _, _, _, key, _⟩ <;> cases key
        | cons w rest =>
          rcases key with key | ⟨_, _, _, _, _, key, _⟩ <;> cases key
          exact h3.top rfl rfl fun e => h2 w rfl e _

theorem keep_from {g : FnId} (hx : A.body? g = some bs) (K : Keeps W A g bs P) (hA : Fine W A) {s : State}
    (h : From Z W A s) {f : Frame} (hs : s.frames.head? = some f) (hf : f.fn = g) : P f := by
  obtain ⟨G, hW⟩ := h.watched
  have : Standing g P s.frames := by
    clear hs h
    induction hW with
    | step h st ih => exact keep_step hx K hA h.from_.reached ih st
    | start z a b c' =>
      unfold start at c'
      split at c'
      · rename_i fr m' he
        cases c'
        obtain ⟨b0, e1, e2, _, e4, _⟩ := enter_go he
        refine .cons (fun e => ?_) (fun w hw => by cases hw) .nil
        rw [e4] at e ⊢
        have e : _ = g := e
        subst e
        simp only [Module.block?, hx, Option.bind_some] at e1
        exact K.first b0 e1 _ _ _
      · cases c'
  cases hfs : s.frames with
  | nil => rw [hfs] at hs; cases hs
  | cons a l =>
    rw [hfs] at hs this
    cases hs
    cases this with
    | cons h1 _ _ => exact h1 hf

end

end Ir.Late

import Leaf.AggRun
import A64Leaf.Footprint

set_option autoImplicit false

namespace Leaf.Agg

open A64Leaf (isScalarTy scalarByteWidth IrEndsInit IrRunsInit IrRunsInitN IrStepInit IrForeverInit AllLoadedBytesInit
  initLeafIrState)

theorem raw_at {r r' : Ir.Raw} {n o k : Nat} (h : ∀ j, j < n → r j = r' j) (hk : o + k ≤ n) : r.at o k = r'.at o k := by
  unfold Ir.Raw.at
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  exact h _ (by omega)

theorem load_same {T : Ir.Types} {t : Ir.Ty} (h : loadsWell T t = true) {r r' : Ir.Raw}
    (hr : ∀ j, j < (T.lay t).size → r j = r' j) : T.load t r = T.load t r' := by
  unfold loadsWell at h
  split at h
  · rename_i hs
    rw [beq_iff_eq] at h
    unfold isScalarTy at hs
    unfold scalarByteWidth at h
    unfold Ir.Types.load Ir.Types.depth Ir.Types.decode
    split at hs
    · rename_i s w hk
      simp only [hk, Option.some.injEq] at h ⊢
      unfold Ir.Raw.nat
      rw [raw_at hr (by omega)]
    · rename_i hk
      simp only [hk, Option.some.injEq] at h ⊢
      rw [hr 0 (by omega)]
    · rename_i hk
      simp only [hk, Option.some.injEq] at h ⊢
      unfold Ir.Raw.nat
      rw [raw_at hr (by omega)]
    · rename_i s u hk
      simp only [Bool.not_eq_true'] at hs
      simp only [hk, hs, Bool.not_false, ite_true, Option.some.injEq] at h ⊢
      simp only [Bool.false_eq_true, ite_false]
      unfold Ir.Raw.word Ir.Raw.nat
      rw [raw_at hr (by omega)]
    · rename_i s u hk
      simp only [Bool.not_eq_true'] at hs
      simp only [hk, hs, Bool.not_false, ite_true, Option.some.injEq] at h ⊢
      simp only [Bool.false_eq_true, ite_false]
      unfold Ir.Raw.word Ir.Raw.nat
      rw [raw_at hr (by omega)]
    · cases hs
  · unfold Ir.Types.load Ir.Types.depth Ir.Types.decode
    split at h
    all_goals first
      | (rename_i s u hk
         simp only [Bool.and_eq_true, beq_iff_eq] at h
         simp only [hk, h.1, ite_true]
         unfold Ir.Raw.word Ir.Raw.nat
         rw [raw_at hr (by omega), raw_at hr (by omega)])
      | cases h

def Steady (T : Ir.Types) (t : Ir.Ty) : Prop :=
  ∀ r r' : Ir.Raw, (∀ j, j < (T.lay t).size → r j = r' j) → T.load t r = T.load t r'

theorem calm_acts {F : Ir.Fixed} {B : Ir.Tables} {m : Ir.Mem} {fill : Ir.Raw} {op : Ir.Op} {ty : Option Ir.Ty}
    {tys : List (Option Ir.Ty)} {as : List Ir.Val} (h : calm op = true) :
    (∀ g xs st, Ir.act F B m fill op ty tys as ≠ .call g xs st) ∧ (∀ o xs, Ir.act F B m fill op ty tys as ≠ .ask o xs) ∧
      op ≠ .slot := by
  by_cases hg : gives op = true ∨ quiet op = true
  · exact ⟨(act_calm hg).1, (act_calm hg).2, gives_slot hg⟩
  · cases op <;> simp only [calm, gives, quiet, Bool.or_self, Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_eq_true,
      or_self, or_true, true_or, not_true_eq_false, not_false_eq_true] at h hg
    all_goals
      refine ⟨fun g xs st e => ?_, fun o xs e => ?_, nofun⟩ <;>
        (unfold Ir.act at e
         dsimp only at e
         split at e
         · unfold Ir.Fixed.lanes at e
           dsimp only at e
           split at e <;> cases e
         · first
            | cases e
            | (split at e <;> first | cases e | (split at e <;> first | cases e | (split at e <;> cases e))))

theorem tame_ops {T : Ir.Types} {i : Ir.Inst} (h : tame T i = true) : calm i.op = true := by
  unfold tame at h
  split at h
  · rename_i ho; rw [ho]; rfl
  · rename_i ho; rw [ho]; rfl
  · exact h

structure Over (n0 m0 : Ir.Mem) : Prop where
  live : ∀ r ∈ n0.live, r.size ≠ 0 → r ∈ m0.live
  same : ∀ (a : Ir.Word), (∃ r ∈ n0.live, r.has a 1 = true) → m0.byte a = n0.byte a
  thread : m0.thread = n0.thread

structure Side (n0 m0 n m : Ir.Mem) : Prop where
  over : Over n0 m0
  live : n.live = n0.live
  live' : m.live = m0.live
  ok : n.Ok
  thread : n.thread = n0.thread
  thread' : m.thread = m0.thread
  same : ∀ (a : Ir.Word), (∃ r ∈ n0.live, r.has a 1 = true) → m.byte a = n.byte a
  rest : ∀ (a : Ir.Word), (∀ r ∈ n0.live, r.has a 1 = false) → m.byte a = m0.byte a

theorem Over.side {n0 m0 : Ir.Mem} (h : Over n0 m0) (hk : n0.Ok) : Side n0 m0 n0 m0 :=
  ⟨h, rfl, rfl, hk, rfl, rfl, h.same, fun _ _ => rfl⟩

section Memory

variable {n0 m0 n m : Ir.Mem}

theorem reach_in {a : Ir.Word} {k : Nat} {w : Bool} (hr : n.reach a k w = none) (hf : ∀ r ∈ n.live, r.base.toNat + r.size ≤ 2 ^ 64)
    {j : Nat} (hj : j < k) : ∃ r ∈ n.live, r.has (a + BitVec.ofNat 64 j) 1 = true := by
  unfold Ir.Mem.reach at hr
  rw [ite_eq_right (by omega)] at hr
  split at hr
  · rename_i h
    obtain ⟨r, hm, hh⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at hh
    have h1 := hh.1
    have h2 := hf r hm
    unfold Ir.Region.has at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    refine ⟨r, hm, ?_⟩
    unfold Ir.Region.has
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · split at hr <;> cases hr

theorem Side.reach (H : Side n0 m0 n m) {a : Ir.Word} {k : Nat} {w : Bool} (hr : n.reach a k w = none) :
    m.reach a k w = none := by
  unfold Ir.Mem.reach at hr ⊢
  split
  · rfl
  · rename_i hk
    rw [ite_eq_right hk] at hr
    split at hr
    · rename_i h
      obtain ⟨r, hm, hh⟩ := List.any_eq_true.mp h
      rw [ite_eq_left ?_]
      refine List.any_eq_true.mpr ⟨r, ?_, hh⟩
      rw [H.live'.trans rfl]
      refine H.over.live r (H.live ▸ hm) fun hz => ?_
      simp only [Bool.and_eq_true] at hh
      have h1 := hh.1
      unfold Ir.Region.has at h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      omega
    · split at hr <;> cases hr

theorem write_byte (x : Ir.Word) (cs : Ir.Cells) : ∀ (n m : Ir.Mem) (a : Ir.Word), m.byte x = n.byte x →
    (m.write a cs).byte x = (n.write a cs).byte x := by
  induction cs with
  | nil => intro n m a h; exact h
  | cons c cs ih =>
    intro n m a h
    exact ih _ _ _ (by rw [Ir.Mem.poke_byte, Ir.Mem.poke_byte, h])

theorem Side.write (H : Side n0 m0 n m) {a : Ir.Word} {cs : Ir.Cells} (hr : n.reach a cs.length true = none) :
    Side n0 m0 (n.write a cs) (m.write a cs) := by
  refine ⟨H.over, (Ir.Mem.write_live ..).trans H.live, (Ir.Mem.write_live ..).trans H.live', A64Leaf.mem_ok_write H.ok hr, (write_thread ..).trans H.thread, (write_thread ..).trans H.thread',
    fun x hx => write_byte x cs n m a (H.same x hx), fun x hx => ?_⟩
  rw [A64Leaf.mem_byte_write_other]
  · exact H.rest x hx
  · intro j hj he
    obtain ⟨r, h1, h2⟩ := reach_in hr H.ok.fits hj
    rw [← he, hx r (H.live ▸ h1)] at h2
    cases h2

end Memory

theorem act_grow {n0 m0 n m : Ir.Mem} (h : Side n0 m0 n m) {F : Ir.Fixed} {B : Ir.Tables} {fill : Ir.Raw} {op : Ir.Op}
    {ty : Option Ir.Ty} {tys : List (Option Ir.Ty)} {as : List Ir.Val} (hl : calm op = true)
    (hty : op = .load ∨ op = .threadBlock → Steady B.types (ty.getD 0)) :
    (∀ v n', Ir.act F B n fill op ty tys as = .val v n' → ∃ m', Ir.act F B m fill op ty tys as = .val v m' ∧ Side n0 m0 n' m') ∧
      ∀ k, Ir.act F B n fill op ty tys as = .trap k → Ir.act F B m fill op ty tys as = .trap k := by
  unfold Ir.act
  dsimp only
  split
  · unfold Ir.Fixed.lanes
    dsimp only
    split
    · exact ⟨fun _ _ e => (by cases e), fun _ e => e⟩
    · refine ⟨fun v n' e => ?_, fun _ e => (by cases e)⟩
      cases e
      exact ⟨m, rfl, h⟩
  · cases op <;> try (cases hl; done)
    case load =>
      dsimp only
      unfold Ir.loadAt
      split
      · exact ⟨fun _ _ e => (by cases e), fun _ e => (by cases e)⟩
      · rename_i hr
        refine ⟨fun v n' e => ?_, fun _ e => (by cases e)⟩
        cases e
        refine ⟨m, ?_, h⟩
        rw [h.reach hr]
        dsimp only
        rw [hty (.inl rfl) _ (n.raw (as.getD 0 (.int 0)).word fill) fun j hj => ?_]
        unfold Ir.Mem.raw
        rw [h.same _ (h.live ▸ reach_in hr h.ok.fits hj)]
    case threadBlock =>
      dsimp only
      have ht : m.thread = n.thread := by rw [h.thread', h.over.thread, h.thread]
      split
      · unfold Ir.loadAt
        split
        · exact ⟨fun _ _ e => (by cases e), fun _ e => (by cases e)⟩
        · rename_i hr
          refine ⟨fun v n' e => ?_, fun _ e => (by cases e)⟩
          cases e
          refine ⟨m, ?_, h⟩
          rw [ht, h.reach hr]
          dsimp only
          rw [hty (.inr rfl) _ (n.raw n.thread fill) fun j hj => ?_]
          unfold Ir.Mem.raw
          rw [h.same _ (h.live ▸ reach_in hr h.ok.fits hj)]
      · refine ⟨fun v n' e => ?_, fun _ e => (by cases e)⟩
        cases e
        exact ⟨m, by rw [ht], h⟩
    case store =>
      dsimp only
      unfold Ir.storeAt
      split
      · exact ⟨fun _ _ e => (by cases e), fun _ e => (by cases e)⟩
      · rename_i hr
        refine ⟨fun v n' e => ?_, fun _ e => (by cases e)⟩
        cases e
        refine ⟨_, by rw [h.reach hr], h.write ?_⟩
        rw [Ir.store_length]
        exact hr
    all_goals
      dsimp only
      first
        | (refine ⟨fun v n' e => ?_, fun _ e => (by cases e)⟩
           cases e
           exact ⟨m, rfl, h⟩)
        | (repeat' split
           all_goals first
            | exact ⟨fun _ _ e => (by cases e), fun _ e => e⟩
            | (refine ⟨fun v n' e => ?_, fun _ e => (by cases e)⟩
               cases e
               exact ⟨m, rfl, h⟩))

theorem tame_load {T : Ir.Types} {i : Ir.Inst} (h : tame T i = true) (hop : i.op = .load ∨ i.op = .threadBlock) :
    loadsWell T (i.ty.getD 0) = true := by
  unfold tame at h
  rcases hop with hop | hop <;> rw [hop] at h <;> exact h

def allTame (M : Ir.Module) (f : Ir.FnId) : Prop :=
  ∀ k b, M.block? f k = some b → ∀ i ∈ b.insts.toList, calm i.op = true ∧
    (i.op = .load ∨ i.op = .threadBlock → Steady M.tab.types (i.ty.getD 0))

theorem tame_fn {M : Ir.Module} {f : Ir.FnId} (h : tameFn M f = true) : allTame M f := by
  intro k b hb i hi
  unfold tameFn at h
  unfold Ir.Module.block? at hb
  cases hd : M.body? f with
  | none => rw [hd] at hb; cases hb
  | some bs =>
    rw [hd] at h hb
    have hb : bs[k]? = some b := hb
    rw [← Array.getElem?_toList] at hb
    have := List.all_eq_true.mp (List.all_eq_true.mp h b (List.mem_of_getElem? hb)) i hi
    exact ⟨tame_ops this, fun h1 _ _ hr => load_same (tame_load this h1) hr⟩

theorem load_up {B : Ir.Tables} {i : Ir.Inst} {e : Ir.Env} {n0 m0 n m : Ir.Mem} (h : Side n0 m0 n m) (hl : LoadOk B i e n) :
    LoadOk B i e m := by
  have up : ∀ a, (n.byte a).isSome = true → (m.byte a).isSome = true := by
    intro a h1
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h1
    rw [h.same _ (h.live ▸ h.ok.tidy _ b hb)]
    exact h1
  refine ⟨fun hop j hj => up _ (hl.1 hop j hj), fun hop hs j hj => ?_⟩
  rw [h.thread', h.over.thread, ← h.thread]
  exact up _ (hl.2 hop hs j hj)

theorem jump_grow {F : Ir.Fixed} {M : Ir.Module} {f k pos : Nat} {e : Ir.Env} (n m : Ir.Mem) (t : Ir.Target) :
    (∃ w, Ir.jump F M ⟨f, k, pos, e, [], .none⟩ [] n t = .fin (.wrong w)) ∨
      ∃ k' e', Ir.jump F M ⟨f, k, pos, e, [], .none⟩ [] n t = .next (one f k' 0 e' n) ∧
        Ir.jump F M ⟨f, k, pos, e, [], .none⟩ [] m t = .next (one f k' 0 e' m) := by
  unfold Ir.jump
  dsimp only
  cases M.block? f t.blk with
  | none => exact .inl ⟨_, rfl⟩
  | some b => exact .inr ⟨_, _, rfl, rfl⟩

theorem term_grow {F : Ir.Fixed} {M : Ir.Module} {f k pos : Nat} {e : Ir.Env} {n m : Ir.Mem} (t : Ir.Term) :
    (∃ w, Ir.stepTerm F M ⟨f, k, pos, e, [], .none⟩ [] n t = .fin (.wrong w)) ∨
      (∃ k' e', Ir.stepTerm F M ⟨f, k, pos, e, [], .none⟩ [] n t = .next (one f k' 0 e' n) ∧
        Ir.stepTerm F M ⟨f, k, pos, e, [], .none⟩ [] m t = .next (one f k' 0 e' m)) ∨
      ∃ v, Ir.stepTerm F M ⟨f, k, pos, e, [], .none⟩ [] n t = .fin (.ret v n) ∧
        Ir.stepTerm F M ⟨f, k, pos, e, [], .none⟩ [] m t = .fin (.ret v m) := by
  cases t with
  | br t => exact (jump_grow n m t).imp_right .inl
  | cbr c a b => exact (jump_grow n m _).imp_right .inl
  | switch c cs d => exact (jump_grow n m _).imp_right .inl
  | ret o =>
    refine .inr (.inr ⟨o.map (Ir.opnd F M.tab e), ?_, ?_⟩)
    · change Ir.Out.fin (.ret _ (n.close [])) = _
      rw [A64Leaf.mem_close_nil]
    · change Ir.Out.fin (.ret _ (m.close [])) = _
      rw [A64Leaf.mem_close_nil]
  | unreachable => exact .inl ⟨_, rfl⟩

inductive Grown (f : Ir.FnId) (n0 m0 : Ir.Mem) : Ir.State → Ir.State → Prop where
  | mk {k pos : Nat} {e : Ir.Env} {n m : Ir.Mem} : Side n0 m0 n m →
      Grown f n0 m0 (one f k pos e n) (one f k pos e m)

def EndGrown (n0 m0 : Ir.Mem) : Ir.End → Ir.End → Prop
  | .ret v n, x => ∃ m, x = .ret v m ∧ Side n0 m0 n m
  | .trap k st n, x => ∃ m, x = .trap k st m ∧ Side n0 m0 n m
  | .wrong _, _ => False

section Runs

variable {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {n0 m0 : Ir.Mem}

theorem grow_step (T : allTame M f) {s t s' : Ir.State} (H : Grown f n0 m0 s s') (h : IrStepInit W M s t) :
    ∃ t', IrStepInit W M s' t' ∧ Grown f n0 m0 t t' := by
  obtain ⟨hl, c, hst⟩ := h
  cases H with
  | @mk k pos e n m H =>
    cases hb : M.block? f k with
    | none =>
      unfold Ir.step at hst
      dsimp only at hst
      rw [hb] at hst
      cases hst
    | some b =>
      cases hi : b.insts[pos]? with
      | none =>
        rw [step_end hb hi] at hst
        rcases term_grow (F := W.toFixed) (M := M) (f := f) (k := k) (pos := pos) (e := e) (n := n) (m := m) b.term with
          ⟨w, h⟩ | ⟨k', e', h1, h2⟩ | ⟨v, h, _⟩
        · rw [h] at hst; cases hst
        · rw [h1] at hst
          cases hst
          exact ⟨_, ⟨loaded_end hb hi, c, by rw [step_end hb hi]; exact h2⟩, .mk H⟩
        · rw [h] at hst; cases hst
      | some i =>
        have ht := T k b hb i (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hi))
        have hlo := (loaded_at hb hi).mp hl
        have hop := (calm_acts (F := W.toFixed) (B := M.tab) (m := n) (fill := c.fill) (ty := i.ty) (tys := i.tys)
          (as := i.args.map (Ir.opnd W.toFixed M.tab e)) ht.1).2.2
        obtain ⟨ha, hk⟩ := act_grow (F := W.toFixed) (B := M.tab) (fill := c.fill) (op := i.op) (ty := i.ty) (tys := i.tys)
          (as := i.args.map (Ir.opnd W.toFixed M.tab e)) H ht.1 ht.2
        rw [step_at hb hi hop] at hst
        cases h1 : Ir.act W.toFixed M.tab n c.fill i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed M.tab e)) with
        | val v n1 =>
          rw [h1] at hst
          cases hst
          obtain ⟨m1, h2, H1⟩ := ha v n1 h1
          exact ⟨one f k (pos + 1) (e.set i.res v) m1, ⟨(loaded_at hb hi).mpr (load_up H hlo), c, by
            rw [step_at hb hi hop, h2]; rfl⟩, .mk H1⟩
        | trap => rw [h1] at hst; cases hst
        | wrong => rw [h1] at hst; cases hst
        | call g as st => exact absurd h1 ((calm_acts ht.1).1 g as st)
        | ask o as => exact absurd h1 ((calm_acts ht.1).2.1 o as)

theorem grow_end (T : allTame M f) {s s' : Ir.State} {c : Ir.Choice} {x : Ir.End} (H : Grown f n0 m0 s s')
    (hl : AllLoadedBytesInit M s) (hst : Ir.step W.toFixed M c s = .fin x) (hw : ∀ w, x ≠ .wrong w) :
    ∃ x', AllLoadedBytesInit M s' ∧ Ir.step W.toFixed M c s' = .fin x' ∧ EndGrown n0 m0 x x' := by
  cases H with
  | @mk k pos e n m H =>
    cases hb : M.block? f k with
    | none =>
      unfold Ir.step at hst
      dsimp only at hst
      rw [hb] at hst
      cases hst
      exact absurd rfl (hw _)
    | some b =>
      cases hi : b.insts[pos]? with
      | none =>
        rw [step_end hb hi] at hst
        rcases term_grow (F := W.toFixed) (M := M) (f := f) (k := k) (pos := pos) (e := e) (n := n) (m := m) b.term with
          ⟨w, h⟩ | ⟨k', e', h1, h2⟩ | ⟨v, h, h2⟩
        · rw [h] at hst; cases hst; exact absurd rfl (hw _)
        · rw [h1] at hst; cases hst
        · rw [h] at hst
          cases hst
          exact ⟨_, loaded_end hb hi, by rw [step_end hb hi]; exact h2, m, rfl, H⟩
      | some i =>
        have ht := T k b hb i (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hi))
        have hlo := (loaded_at hb hi).mp hl
        have hop := (calm_acts (F := W.toFixed) (B := M.tab) (m := n) (fill := c.fill) (ty := i.ty) (tys := i.tys)
          (as := i.args.map (Ir.opnd W.toFixed M.tab e)) ht.1).2.2
        obtain ⟨ha, hk⟩ := act_grow (F := W.toFixed) (B := M.tab) (fill := c.fill) (op := i.op) (ty := i.ty) (tys := i.tys)
          (as := i.args.map (Ir.opnd W.toFixed M.tab e)) H ht.1 ht.2
        rw [step_at hb hi hop] at hst
        cases h1 : Ir.act W.toFixed M.tab n c.fill i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed M.tab e)) with
        | val => rw [h1] at hst; cases hst
        | trap q =>
          rw [h1] at hst
          cases hst
          refine ⟨_, (loaded_at hb hi).mpr (load_up H hlo), ?_, m, rfl, H⟩
          rw [step_at hb hi hop, hk q h1]; rfl
        | wrong => rw [h1] at hst; cases hst; exact absurd rfl (hw _)
        | call g as st => exact absurd h1 ((calm_acts ht.1).1 g as st)
        | ask o as => exact absurd h1 ((calm_acts ht.1).2.1 o as)

theorem grow_ends (T : allTame M f) {s s' : Ir.State} {x : Ir.End} (H : Grown f n0 m0 s s') (h : IrEndsInit W M s x)
    (hw : ∀ w, x ≠ .wrong w) : ∃ x', IrEndsInit W M s' x' ∧ EndGrown n0 m0 x x' := by
  obtain ⟨t, c, hr, hl, hst⟩ := h
  induction hr generalizing s' with
  | here s =>
    obtain ⟨x', h1, h2, h3⟩ := grow_end T H hl hst hw
    exact ⟨x', ⟨s', c, .here _, h1, h2⟩, h3⟩
  | more hs _ ih =>
    obtain ⟨t', h1, h2⟩ := grow_step T H hs
    obtain ⟨x', ⟨u, c', h3, h4, h5⟩, h6⟩ := ih h2 hl hst
    exact ⟨x', ⟨u, c', .more h1 h3, h4, h5⟩, h6⟩

theorem grow_forever (T : allTame M f) {s s' : Ir.State} (H : Grown f n0 m0 s s') (h : IrForeverInit W M s) :
    IrForeverInit W M s' :=
  forever_n (P := fun s' => ∃ s, Grown f n0 m0 s s' ∧ IrForeverInit W M s)
    (fun _ ⟨_, H, h⟩ => by
      obtain ⟨t, h1, h2⟩ := A64Leaf.irForeverInit_tail h
      obtain ⟨t', h3, h4⟩ := grow_step T H h1
      exact ⟨1, t', Nat.one_pos, .succ h3 (.zero _), t, h4, h2⟩) ⟨s, H, h⟩

end Runs

end Leaf.Agg

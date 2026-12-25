import IrKit.Real
set_option autoImplicit false

namespace Ir

def Block.before (b : Block) (k : Nat) : List Vid := b.params.map (·.1) ++ (b.insts.toList.take k).filterMap (·.res)

def Inst.shaped (defs : List (Vid × Ty)) (i : Inst) : Bool :=
  i.op != .slot && decide (i.args.map (fun a => match a with | .val v => defs.lookup v | _ => none) = i.tys) &&
    match i.res with | some r => i.ty.isSome && defs.lookup r == i.ty | none => true

def Block.shaped (b : Block) (ps : List Ty) : Bool :=
  decide (b.params.map (·.2) = ps) && b.params.all (fun p => b.defs.lookup p.1 == some p.2) &&
    b.insts.toList.all (Inst.shaped b.defs) &&
    (List.range (b.insts.size + 1)).all (fun k => (b.usesAt k).all fun v => (b.before k).contains v) &&
    match b.term with | .ret _ => true | _ => false

def Safe (T : Tables) (i : Inst) : Prop :=
  ∀ (F : Fixed) (m : Mem) (fill : Raw) (vs : List Val), Typed T i.tys vs → vs.length = i.args.length →
    (∃ k, act F T m fill i.op i.ty i.tys vs = .trap k) ∨ (∃ w, act F T m fill i.op i.ty i.tys vs = .wrong w) ∨
      ∃ v, act F T m fill i.op i.ty i.tys vs = .val v m ∧ (i.res.isSome → ∃ w t, v = some w ∧ i.ty = some t ∧ T.types.ok t w)

structure InLine (M : Module) (b : Block) (s : State) : Prop where
  shape : ∃ f, s.frames = [f] ∧ f.fn = 0 ∧ f.blk = 0 ∧
    (∀ v x t, f.env[v]? = some x → b.defs.lookup v = some t → M.tab.types.ok t x) ∧ ∀ v ∈ b.before f.pos, (f.env[v]?).isSome
  ok : s.mem.Ok

section
variable {W : World} {T : Tables} {l : Level} {h : Head} {cl : List Claim} {b : Block}

theorem bind_typed {defs : List (Vid × Ty)} : ∀ {ps : List (Vid × Ty)} {as : List Val} {e : Env},
    (∀ p ∈ ps, defs.lookup p.1 = some p.2) → (∀ (k : Nat) (t : Ty) (v : Val), (ps.map (·.2))[k]? = some t → as[k]? = some v → T.types.ok t v) →
    ps.length ≤ as.length → (∀ v x t, e[v]? = some x → defs.lookup v = some t → T.types.ok t x) →
    (∀ v x t, (bind ps as e)[v]? = some x → defs.lookup v = some t → T.types.ok t x) ∧
      (∀ v, (v ∈ ps.map (·.1) ∨ (e[v]?).isSome) → ((bind ps as e)[v]?).isSome)
  | [], _, _, _, _, _, he => ⟨he, fun v hv => by simpa [bind] using hv⟩
  | p :: ps, [], _, _, _, hl, _ => by simp at hl
  | p :: ps, a :: as, e, hd, ha, hl, he => by
    have := bind_typed (ps := ps) (as := as) (e := e.insert p.1 a) (fun q hq => hd q (by simp [hq]))
      (fun k t v h1 h2 => ha (k + 1) t v (by simpa using h1) (by simpa using h2)) (by simpa using hl) (fun v x t h1 h2 => by
        rw [Env.get_insert] at h1
        split at h1
        · rename_i e'; subst e'; cases h1
          rw [hd p (by simp)] at h2; cases h2
          exact ha 0 p.2 a (by simp) (by simp)
        · exact he v x t h1 h2)
    refine ⟨this.1, fun v hv => this.2 v ?_⟩
    rw [Env.get_insert]
    by_cases e' : p.1 = v
    · exact .inr (by rw [ite_eq_left e']; rfl)
    · rw [ite_eq_right e']
      rcases hv with hv | hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact absurd rfl e'
        · exact .inl hv
      · exact .inr hv

theorem line_step (hs : b.shaped h.params = true) (safe : ∀ i ∈ b.insts.toList, Safe T i) {s s' : State} {tr : List Event}
    (st : Step W ⟨T, l, #[some ⟨h, cl, some #[b]⟩]⟩ s tr s') (inv : InLine ⟨T, l, #[some ⟨h, cl, some #[b]⟩]⟩ b s) :
    InLine ⟨T, l, #[some ⟨h, cl, some #[b]⟩]⟩ b s' := by
  obtain ⟨⟨f, h1, h2, h3, h4, h5⟩, ok⟩ := inv
  obtain ⟨frames, mem⟩ := s
  dsimp only at h1; subst h1
  simp only [Block.shaped, Bool.and_eq_true, List.all_eq_true] at hs
  obtain ⟨⟨⟨⟨_, _⟩, s3⟩, s4⟩, s5⟩ := hs
  have hb : Module.block? ⟨T, l, #[some ⟨h, cl, some #[b]⟩]⟩ f.fn f.blk = some b := by
    rw [h2, h3]; rfl
  have run : ∀ c, step W.toFixed ⟨T, l, #[some ⟨h, cl, some #[b]⟩]⟩ c ⟨[f], mem⟩ = match b.insts[f.pos]? with
      | some i => stepInst W.toFixed ⟨T, l, #[some ⟨h, cl, some #[b]⟩]⟩ c f [] mem i
      | none => stepTerm W.toFixed ⟨T, l, #[some ⟨h, cl, some #[b]⟩]⟩ f [] mem b.term := by
    intro c; unfold step; dsimp only; rw [hb]; rfl
  cases hi : b.insts[f.pos]? with
  | none =>
    rw [hi] at run
    split at s5
    · rename_i r hr
      cases st with
      | silent e => rw [run, hr] at e; cases e
      | outside e _ => rw [run, hr] at e; cases e
    · cases s5
  | some i =>
    rw [hi] at run
    have mem_i : i ∈ b.insts.toList := by
      obtain ⟨u, v⟩ := Array.getElem?_eq_some_iff.mp hi
      exact v ▸ Array.getElem_mem_toList u
    have hsh := s3 i mem_i
    simp only [Inst.shaped, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hsh
    obtain ⟨⟨n1, n2⟩, n3⟩ := hsh
    have uses : ∀ v ∈ i.args.flatMap Opnd.uses, v ∈ b.before f.pos := by
      intro v hv
      have hp : f.pos < b.insts.size + 1 := by have := (Array.getElem?_eq_some_iff.mp hi).1; omega
      have := s4 f.pos (List.mem_range.mpr hp) v (by simp only [Block.usesAt, hi]; exact hv)
      simpa using this
    have ty : Typed T i.tys (i.args.map (opnd W.toFixed T f.env)) := by
      intro k t v k1 k2
      rw [← n2, List.getElem?_map] at k1
      rw [List.getElem?_map] at k2
      cases ha : i.args[k]? with
      | none => rw [ha] at k1; cases k1
      | some a =>
        rw [ha] at k1 k2
        simp only [Option.map_some, Option.some.injEq] at k1 k2
        split at k1
        · rename_i x
          have hx := h5 x (uses x (List.mem_flatMap.mpr ⟨.val x, List.mem_of_getElem? ha, by simp [Opnd.uses]⟩))
          obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hx
          have : v = y := by
            rw [← k2]; simp only [opnd, Env.val, Std.TreeMap.getD_eq_getD_getElem?, hy, Option.getD_some]
          rw [this]; exact h4 x y t hy k1
        · cases k1
    have st1 : ∀ c, step W.toFixed ⟨T, l, #[some ⟨h, cl, some #[b]⟩]⟩ c ⟨[f], mem⟩ =
        stepAct ⟨T, l, #[some ⟨h, cl, some #[b]⟩]⟩ c f [] mem i
          (act W.toFixed T mem c.fill i.op i.ty i.tys (i.args.map (opnd W.toFixed T f.env))) := by
      intro c; rw [run]; dsimp only; unfold stepInst; rw [ite_eq_right n1]
    have sa := fun fill => safe i mem_i W.toFixed mem fill _ ty (by simp)
    cases st with
    | @outside c _ _ _ _ _ _ _ e _ =>
      rw [st1] at e
      rcases sa c.fill with ⟨k, hk⟩ | ⟨w, hw⟩ | ⟨v, hv, _⟩
      · rw [hk] at e; cases e
      · rw [hw] at e; cases e
      · rw [hv] at e; cases e
    | @silent c _ _ e =>
      rw [st1] at e
      rcases sa c.fill with ⟨k, hk⟩ | ⟨w, hw⟩ | ⟨v, hv, hr⟩
      · rw [hk] at e; cases e
      · rw [hw] at e; cases e
      · rw [hv] at e
        cases e
        refine ⟨⟨f.after i.res v, rfl, h2, h3, ?_, ?_⟩, ok⟩
        · intro u x t q1 q2
          cases res : i.res with
          | none => rw [res] at q1; exact h4 u x t q1 q2
          | some r =>
            obtain ⟨w, t', v1, v2, v3⟩ := hr (by rw [res]; rfl)
            subst v1
            rw [res] at q1 n3
            simp only [Frame.after, Env.set, Env.get_insert] at q1
            split at q1
            · rename_i e'; subst e'; cases q1
              simp only [Bool.and_eq_true, beq_iff_eq] at n3
              rw [n3.2, v2] at q2; cases q2; exact v3
            · exact h4 u x t q1 q2
        · intro u hu
          have hu : u ∈ b.before (f.pos + 1) := hu
          have : u ∈ b.before f.pos ∨ i.res = some u := by
            simp only [Block.before, List.mem_append] at hu ⊢
            rcases hu with hu | hu
            · exact .inl (.inl hu)
            · rw [List.take_add_one] at hu
              simp only [List.filterMap_append, List.mem_append] at hu
              rcases hu with hu | hu
              · exact .inl (.inr hu)
              · rw [Array.getElem?_toList, hi] at hu
                simp only [Option.toList_some, List.filterMap_cons, List.filterMap_nil] at hu
                split at hu
                · cases hu
                · rename_i z hz; simp only [List.mem_singleton] at hu; subst hu; exact .inr hz
          cases res : i.res with
          | none =>
            rw [res] at this
            rcases this with this | this
            · exact h5 u this
            · cases this
          | some r =>
            obtain ⟨w, t', v1, _, _⟩ := hr (by rw [res]; rfl)
            subst v1
            show (((f.env.insert r w))[u]?).isSome
            rw [Env.get_insert]
            split
            · rfl
            · rename_i ne
              rw [res] at this
              rcases this with this | this
              · exact h5 u this
              · cases this; exact absurd rfl ne

theorem line_fine (hs : b.shaped h.params = true) (safe : ∀ i ∈ b.insts.toList, Safe T i) :
    Fine W ⟨T, l, #[some ⟨h, cl, some #[b]⟩]⟩ := by
  intro f as m c t tr t' ha hm hstart hr
  have hs' := hs
  simp only [Block.shaped, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hs'
  obtain ⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩ := hs'
  have start : InLine ⟨T, l, #[some ⟨h, cl, some #[b]⟩]⟩ b t := by
    obtain ⟨hd, a1, a2, a3⟩ := ha
    cases f with
    | succ f => simp [Module.head?, Module.fn?] at a1
    | zero =>
      have : hd = h := by simpa [Module.head?, Module.fn?] using a1.symm
      subst this
      unfold Ir.start at hstart
      split at hstart
      · rename_i fr m' he
        cases hstart
        obtain ⟨b', e1, e2, e3, e4, rfl⟩ := enter_go he
        have : b' = b := by
          have : Module.block? ⟨T, l, #[some ⟨hd, cl, some #[b]⟩]⟩ 0 0 = some b := rfl
          rw [this] at e1; cases e1; rfl
        subst this
        have noSlots : slotLays T.types b' = [] := by
          unfold slotLays
          have : b'.insts.toList.takeWhile (·.op == .slot) = [] := by
            cases hi : b'.insts.toList with
            | nil => rfl
            | cons i is =>
              have := s3 i (by rw [hi]; simp)
              simp only [Inst.shaped, Bool.and_eq_true, bne_iff_ne, ne_eq] at this
              rw [List.takeWhile_cons, ite_eq_right (by simpa using this.1.1)]
          rw [this]; rfl
        have rs : fr.slots = [] := by
          change place (slotLays T.types b') c.slots m.live = some fr.slots at e3
          rw [noSlots] at e3
          exact List.length_eq_zero_iff.mp (place_some e3).1.get.1.symm
        have typed := bind_typed (T := T) (defs := b'.defs) (ps := b'.params) (as := as) (e := ∅) s2 (by rw [s1]; exact a3) e2
          (fun v x t h1 => by simp at h1)
        refine ⟨⟨fr, rfl, by rw [e4], by rw [e4], ?_, ?_⟩, by rw [rs]; exact hm⟩
        · rw [e4]; exact typed.1
        · rw [e4]; intro v hv
          exact typed.2 v (.inl (by simpa [Block.before] using hv))
      · cases hstart
  have inv : InLine ⟨T, l, #[some ⟨h, cl, some #[b]⟩]⟩ b t' := by
    clear hstart
    induction hr with
    | here => exact start
    | more st _ ih => exact ih (line_step hs safe st start)
  obtain ⟨⟨g, g1, g2, g3, g4, g5⟩, ok⟩ := inv
  refine ⟨ok, fun fr hfr => ?_⟩
  rw [g1] at hfr
  cases hfr
  refine ⟨fun v x t h1 h2 => g4 v x t h1 ?_, fun b' v h1 h2 => ?_⟩
  · rw [g2] at h2
    simpa [Module.tyOf, Module.body?, Module.fn?] using h2
  · rw [g2, g3] at h1
    have : b' = b := by
      have e : Module.block? ⟨T, l, #[some ⟨h, cl, some #[b]⟩]⟩ 0 0 = some b := rfl
      rw [e] at h1; cases h1; rfl
    subst this
    refine g5 v ?_
    by_cases hp : g.pos < b'.insts.size + 1
    · simpa using s4 g.pos (List.mem_range.mpr hp) v h2
    · have h3 : b'.insts[g.pos]? = none := Array.getElem?_eq_none (by omega)
      have h4 : b'.insts[b'.insts.size]? = none := Array.getElem?_eq_none (Nat.le_refl _)
      have := s4 b'.insts.size (List.mem_range.mpr (by omega)) v (by
        simp only [Block.usesAt, h3] at h2; simp only [Block.usesAt, h4]; exact h2)
      have : v ∈ b'.before b'.insts.size := by simpa using this
      simp only [Block.before] at this ⊢
      rw [List.take_of_length_le (by simp)] at this
      rw [List.take_of_length_le (by simp; omega)]
      exact this

end

theorem wrap_fits (z : Int) : (IT.mk false 64).fits ((IT.mk false 64).wrap z) = true := by
  have h1 : 0 ≤ z % (2 ^ 64 : Nat) := Int.emod_nonneg _ (by decide)
  have h2 : z % (2 ^ 64 : Nat) < (2 ^ 64 : Nat) := Int.emod_lt_of_pos _ (by decide)
  simp only [IT.wrap, IT.rep, IT.fits, IT.lo, IT.hi, Bool.false_eq_true, false_and, ite_false, Bool.and_eq_true, decide_eq_true_eq]
  omega

section
variable {r a i : Vid} {t : Ty}

theorem safe_len : Safe tabRow (lenOf r a) := by
  intro F m fill vs ty hl
  obtain ⟨v, rfl⟩ : ∃ v, vs = [v] := List.length_eq_one_iff.mp hl
  obtain ⟨x, k, rfl⟩ := ok_fat (ty 0 4 v rfl rfl) (by decide)
  refine .inr (.inr ⟨some (.int k.toNat), rfl, fun _ => ⟨_, 1, rfl, rfl, ?_⟩⟩)
  have := k.isLt
  show (IT.mk false 64).fits (k.toNat : Int) = true
  simp only [IT.fits, IT.lo, IT.hi, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem safe_below {s : Nat} : Safe tabRow (below i a s) := by
  intro F m fill vs _ _
  show _ ∨ _ ∨ ∃ v, (if (vs.getD 0 (.int 0)).toInt < (vs.getD 1 (.int 0)).toInt then Act.val none m else .trap .bounds) = _ ∧ _
  by_cases h : (vs.getD 0 (.int 0)).toInt < (vs.getD 1 (.int 0)).toInt
  · exact .inr (.inr ⟨none, by rw [ite_eq_left h], fun h => by cases h⟩)
  · refine .inl ⟨.bounds, ?_⟩
    show (if _ then Act.val none m else .trap .bounds) = _
    rw [ite_eq_right h]

theorem safe_elem : Safe tabRow (elemOf r a i t) := fun _ _ _ _ _ _ =>
  .inr (.inr ⟨_, rfl, fun _ => ⟨_, 2, rfl, rfl, rfl⟩⟩)

theorem safe_ptr : Safe tabRow (ptrOf r a) := fun _ _ _ _ _ _ =>
  .inr (.inr ⟨_, rfl, fun _ => ⟨_, 6, rfl, rfl, rfl⟩⟩)

theorem safe_load : Safe tabRow (loadOf r a) := by
  intro F m fill vs _ _
  have e : act F tabRow m fill .load (some 0) [some 2] vs = loadAt tyRow m fill (vs.getD 0 (.int 0)).word 0 := rfl
  show (∃ k, act F tabRow m fill .load (some 0) [some 2] vs = _) ∨ (∃ w, act F tabRow m fill .load (some 0) [some 2] vs = _) ∨
    ∃ v, act F tabRow m fill .load (some 0) [some 2] vs = _ ∧ _
  rw [e]
  unfold loadAt
  cases m.reach (vs.getD 0 (.int 0)).word (tyRow.lay 0).size false with
  | some w => exact .inr (.inl ⟨w, rfl⟩)
  | none => exact .inr (.inr ⟨_, rfl, fun _ => ⟨_, 0, rfl, rfl, wrap_fits _⟩⟩)

theorem safe_make {b : Vid} : Safe tabRow (makeOf r a b) := by
  intro F m fill vs ty hl
  obtain ⟨u, v, rfl⟩ : ∃ u v, vs = [u, v] := by
    match vs, hl with
    | [u, v], _ => exact ⟨u, v, rfl⟩
  obtain ⟨y, rfl, hy⟩ := ok_int (ty 0 0 u rfl rfl) (s := false) (w := .w64) rfl
  obtain ⟨z, rfl, hz⟩ := ok_int (ty 1 0 v rfl rfl) (s := false) (w := .w64) rfl
  refine .inr (.inr ⟨some (.agg [.int y, .int z]), rfl, fun _ => ⟨_, 5, rfl, rfl, ?_⟩⟩)
  show ((IT.mk false 64).fits y && ((IT.mk false 64).fits z && true)) = true
  rw [show (IT.mk false 64).fits y = true from hy, show (IT.mk false 64).fits z = true from hz]; rfl

end

theorem rowClean_fine (W : World) : Fine W (modRow rowClean) := by
  refine line_fine (by decide +kernel) fun i hi => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact safe_len | exact safe_below | exact safe_elem | exact safe_load | exact safe_make

theorem rowOpt_fine (W : World) : Fine W (modRow rowOpt) := by
  refine line_fine (by decide +kernel) fun i hi => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact safe_len | exact safe_below | exact safe_elem | exact safe_ptr | exact safe_load | exact safe_make

theorem row_proved (W : World) : Refines W (modRow rowClean) (modRow rowOpt) := row_refines (rowClean_fine W) (rowOpt_fine W)

end Ir

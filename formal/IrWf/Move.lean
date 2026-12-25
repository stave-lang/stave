import IrWf.Frame
set_option autoImplicit false

namespace Ir.Wf

variable {M : Module} {r : Array Nat} {fr : Frame}

theorem inst_result {N : Names} {i : Inst} (h : Wf.inst M r N i = .ok ()) :
    (arity i.op).all (· == i.args.length) = true ∧ result M.tab.types r i = .ok () := by
  unfold Wf.inst at h
  simp only [say_bind, need_ok] at h
  exact ⟨h.2.2.1, h.2.2.2.1⟩

theorem result_cases {T : Types} {i : Inst} (h : result T r i = .ok ()) :
    (∃ t, i.ty = some t ∧ solid r t = true ∧
      (T.param i.op t (T.keysOf i.tys) = true ∨ T.param i.op t (T.keysOf i.tys) = false ∧ value T i.op t i.tys i.args = .ok ())) ∨
    (i.ty = none ∧ i.res = none ∧ effect T i.op i.tys i.args = .ok ()) := by
  unfold result at h
  split at h
  · rename_i t ht
    split at h
    · rename_i hs
      refine .inl ⟨t, ht, hs, ?_⟩
      split at h
      · rename_i hp; exact .inl hp
      · rename_i hp; exact .inr ⟨by simpa using hp, h⟩
    · cases need_ok.mp h
  · rename_i ht
    split at h
    · rename_i hr; exact .inr ⟨ht, by simpa using hr, h⟩
    · cases need_ok.mp h

theorem act_fair (C : Checked M r) (I : In M r fr .none none) {F : Fixed} {fill : Raw} {m : Mem} {i : Inst}
    (hi : I.k.insts[fr.pos]? = some i) (hs : i.op ≠ .slot) :
    Fair M.tab.types i.ty (act F M.tab m fill i.op i.ty i.tys (i.args.map (Ir.opnd F M.tab fr.env))) := by
  obtain ⟨h1, h2, _⟩ := I.inst hi
  obtain ⟨h3, h4⟩ := inst_result h2
  have G := I.given (F := F) h2 (I.has rfl h1)
  rcases result_cases h4 with ⟨t, ht, h5, h6 | ⟨h6, h7⟩⟩ | ⟨ht, _, h5⟩
  · rw [ht, act_param (by exact h6)]
    exact lanes_fair C.sane h5 _ m
  · rw [ht]
    exact act_value C.sane G h5 h6 h3 h7 hs
  · rw [ht]
    exact act_effect G h5

theorem res_ty (I : In M r fr .none none) {i : Inst} {v : Vid} (hi : I.k.insts[fr.pos]? = some i) (hv : i.res = some v) :
    ∃ t, i.ty = some t ∧ solid r t = true ∧ I.H.N.ty v = some t := by
  obtain ⟨_, h2, _⟩ := I.inst hi
  obtain ⟨_, h4⟩ := inst_result h2
  have := (Names.block_inst (I.H.names _ _ I.hk).1 hi hv).2.1
  rcases result_cases h4 with ⟨t, ht, h5, _⟩ | ⟨_, h5, _⟩
  · exact ⟨t, ht, h5, this.trans ht⟩
  · rw [hv] at h5; cases h5

theorem pos_lt {k : Block} {p : Nat} {i : Inst} (h : k.insts[p]? = some i) : p + 1 ≤ k.insts.size :=
  (Array.getElem?_eq_some_iff.mp h).1

theorem In.after (I : In M r fr .none none) {i : Inst} (hi : I.k.insts[fr.pos]? = some i) {v : Option Val}
    (hv : ∀ t, i.ty = some t → ∃ x, v = some x ∧ M.tab.types.ok t x) : Nonempty (In M r (fr.after i.res v) .none none) := by
  refine ⟨⟨I.H, I.k, I.live, I.hk, pos_lt hi, I.slots, fun w x t hx ht => ?_, fun w hw _ => ?_, trivial⟩⟩
  · dsimp only [Frame.after] at hx
    cases hr : i.res with
    | none => rw [hr] at hx; exact I.typed w x t (by cases v <;> exact hx) ht
    | some d =>
      obtain ⟨u, h1, _, h2⟩ := res_ty I hi hr
      obtain ⟨y, rfl, hy⟩ := hv u h1
      rw [hr] at hx
      dsimp only [Env.set] at hx
      rw [Env.get_insert] at hx
      split at hx
      · rename_i e
        subst e
        cases hx
        have ht : I.H.N.ty d = some t := ht
        rw [h2] at ht
        cases ht
        exact hy
      · exact I.typed w x t hx ht
  · show ((fr.env.set i.res v)[w]?).isSome = true
    rcases Seen.next I.hk hi hw with h | h
    · have old := I.bound w h (by simp [owed])
      cases hr : i.res with
      | none => cases v <;> exact old
      | some d => cases v with
        | none => exact old
        | some y =>
          dsimp only [Env.set]
          rw [Env.get_insert]
          split
          · rfl
          · exact old
    · obtain ⟨u, h1, _, _⟩ := res_ty I hi h
      obtain ⟨y, rfl, _⟩ := hv u h1
      rw [h]
      dsimp only [Env.set]
      rw [Env.get_insert]
      simp

theorem In.wait (I : In M r fr .none none) {i : Inst} (hi : I.k.insts[fr.pos]? = some i) {st : Bool} {ret : Option Ty}
    (hs : st = true → ∀ t, i.ty = some t → word M.tab.types t = true) (hw : ∀ t, wants i st = some t → ret = some t) :
    Nonempty (In M r (fr.after none none) (dest i.res st) ret) := by
  refine ⟨⟨I.H, I.k, I.live, I.hk, pos_lt hi, I.slots, fun w x t hx ht => I.typed w x t hx ht, fun w hw hd => ?_, ?_⟩⟩
  · rcases Seen.next I.hk hi hw with h | h
    · exact I.bound w h (by simp [owed])
    · refine absurd ?_ hd
      rw [h]
      cases st <;> rfl
  · cases hr : i.res with
    | none => trivial
    | some v =>
      obtain ⟨t, h1, _, h2⟩ := res_ty I hi hr
      cases st with
      | true => exact ⟨t, h2, hs rfl t h1⟩
      | false => exact ⟨t, h2, hw t h1⟩

theorem In.gave {d : Dest} {ret : Option Ty} (I : In M r fr d ret) {v : Option Val}
    (hv : ∀ t, ret = some t → ∃ x, v = some x ∧ M.tab.types.ok t x) :
    Nonempty (In M r { fr with env := give fr.env d v } .none none) := by
  refine ⟨⟨I.H, I.k, I.live, I.hk, I.le, I.slots, fun w x t hx ht => ?_, fun w hw _ => ?_, trivial⟩⟩
  · have hw := I.waits
    have ht : I.H.N.ty w = some t := ht
    cases d with
    | none => exact I.typed w x t hx ht
    | reg q =>
      obtain ⟨u, h1, h2⟩ := hw
      obtain ⟨y, rfl, hy⟩ := hv u h2
      dsimp only [give] at hx
      rw [Env.get_insert] at hx
      split at hx
      · rename_i e; subst e; cases hx; rw [h1] at ht; cases ht; exact hy
      · exact I.typed w x t hx ht
    | status q =>
      obtain ⟨u, h1, h2⟩ := hw
      dsimp only [give] at hx
      rw [Env.get_insert] at hx
      split at hx
      · rename_i e
        subst e
        rw [h1] at ht
        cases ht
        cases v with
        | none => cases hx; exact word_nat h2 0
        | some y => cases hx; exact word_ok h2 _
      · exact I.typed w x t hx ht
  · have old := I.bound w hw
    cases d with
    | none => exact old (by simp [owed])
    | reg q | status q =>
      dsimp only [give]
      rw [Env.get_insert]
      split
      · rfl
      · rename_i e; exact old (by simpa [owed] using e)

theorem In.start {f : FnId} (H : Home M r f) {b : Block} (hb : M.block? f 0 = some b) {as : List Val} {rs : List Region}
    {d : Dest} (hl : b.params.length ≤ as.length) (hr : rs.length = (slotLays M.tab.types b).length)
    (ha : ∀ (i : Nat) t v, H.h.params[i]? = some t → as[i]? = some v → M.tab.types.ok t v) :
    Nonempty (In M r ⟨f, 0, 0, Ir.bind b.params as ∅, rs, d⟩ .none none) := by
  rw [H.block] at hb
  refine ⟨⟨H, b, by have := H.dom.root; show H.D.depth 0 ≠ 0; omega, hb, Nat.zero_le _, fun k hk => ?_, fun v x t hx ht => ?_,
    fun v hv _ => ?_, trivial⟩⟩
  · rw [hb] at hk; cases hk; exact hr
  · rcases bind_get hx with ⟨i, u, h1, h2⟩ | h
    · have h3 := (Names.block_param (H.names 0 b hb).1 h1).1
      have ht : H.N.ty v = some t := ht
      rw [h3] at ht
      cases ht
      refine ha i t x ?_ h2
      rw [← H.first b hb, List.getElem?_map, h1]
      rfl
    · simp at h
  · rcases Seen.first hb hv with ⟨i, t, h1⟩ | ⟨h1, h2⟩
    · exact bind_has h1 hl
    · refine absurd ?_ h1
      generalize H.N.at_ v = a at h2
      cases h2 with
      | refl => rfl
      | up h0 _ => exact absurd rfl h0

theorem In.goto (I : In M r fr .none none) {F : Fixed} {g : Target} (he : g.blk ∈ I.k.term.succs)
    (hg : target M.tab.types I.H.N I.H.bs g = true) (hp : fr.pos = I.k.insts.size) (hu : ∀ v ∈ g.uses, (fr.env[v]?).isSome = true) :
    ∃ b, M.block? fr.fn g.blk = some b ∧ Nonempty (In M r
      { fr with blk := g.blk, pos := 0, env := Ir.bind b.params (g.args.map (Ir.opnd F M.tab fr.env)) fr.env } .none none) := by
  unfold target at hg
  cases hb : I.H.bs[g.blk]? with
  | none => rw [hb] at hg; cases hg
  | some b =>
    rw [hb] at hg
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hg
    obtain ⟨_, h1⟩ := hg
    rw [all2_iff] at h1
    have hd := I.H.dom.step (x := 0) ⟨I.k, I.hk, he⟩ I.live
    refine ⟨b, by rw [I.H.block]; exact hb, ⟨⟨I.H, b, hd.1, hb, Nat.zero_le _, I.slots, fun v x t hx ht => ?_, fun v hv _ => ?_, trivial⟩⟩⟩
    · rcases bind_get hx with ⟨i, u, h2, h3⟩ | h
      · have h4 := (Names.block_param (I.H.names _ b hb).1 h2).1
        have ht : I.H.N.ty v = some t := ht
        rw [h4] at ht
        cases ht
        rw [List.getElem?_map] at h3
        obtain ⟨o, h5, rfl⟩ := Option.map_eq_some_iff.mp h3
        exact opnd_ok I (h1.2 i _ o h2 h5) fun w hw => hu w (List.mem_flatMap.mpr ⟨o, List.mem_of_getElem? h5, hw⟩)
      · exact I.typed v x t h ht
    · rcases Seen.first hb hv with ⟨i, t, h2⟩ | ⟨h2, h3⟩
      · exact bind_has h2 (by simp [h1.1])
      · refine bind_keep (I.bound v ?_ (by simp [owed]))
        have := (I.H.dom.step ⟨I.k, I.hk, he⟩ I.live).2 h3
        rw [hp]
        exact Seen.last I.hk hv.1 (this.resolve_left h2)

end Ir.Wf

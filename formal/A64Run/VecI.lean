import A64Run.Block

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

theorem putAll_pc (a : BitVec 64) (vs : List (BitVec 64)) (s : State) : (putAll s a vs).pc = s.pc := by
  induction vs generalizing s a with
  | nil => rfl
  | cons v vs ih =>
    unfold putAll
    rw [ih, writeMem_pc]

seal writeMem in
theorem putAll_cons (s : State) (a v : BitVec 64) (vs : List (BitVec 64)) :
    putAll s a (v :: vs) = putAll (writeMem s (mwOf .x) a v) (a + BitVec.ofNat 64 8) vs := by
  conv => lhs; unfold putAll
  rfl

theorem halves_ok (q : Bool) (n : Nat) : halves q (BitVec.ofNat 128 n) = (halvesI q n).map (BitVec.ofNat 64) := by
  have h1 : (BitVec.ofNat 128 n).setWidth 64 = BitVec.ofNat 64 (n % 2 ^ 64) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [nat_mod_ofNat 128 64 (by decide), BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow]
    simp only [hi, decide_true, Bool.true_and]
  have h2 : (BitVec.ofNat 128 n >>> 64).setWidth 64 = BitVec.ofNat 64 (n / 2 ^ 64 % 2 ^ 64) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow,
      Nat.testBit_div_two_pow, Nat.add_comm 64 i]
    simp only [hi, show i + 64 < 128 by omega, decide_true, Bool.true_and]
  cases q <;> simp only [halves, halvesI, h1, h2, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_nil]

theorem wordsI_ok {st : St} {s : State} {ρ : Env} {s0 : State} (hv : VecOk ρ s0 st.regs s) {q : Bool} {rs : List Reg} {ns : List Nat}
    (h : wordsI st q rs = some ns) : (rs.flatMap fun r => halves q (vreg s r)) = ns.map (BitVec.ofNat 64) := by
  induction rs generalizing ns with
  | nil => cases h; rfl
  | cons r rs ih =>
    unfold wordsI at h
    split at h
    · rename_i n hn
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨ns', h1, rfl⟩ := h
      have h2 := hv r
      rw [hn] at h2
      rw [List.flatMap_cons, ih h1, show vreg s r = BitVec.ofNat 128 n from h2, halves_ok, List.map_append]
    · cases h

theorem putCells_ok {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {k : St → Res} {bad : Stop} (ns : List Nat) :
    ∀ {p : Prog} {st : St} {m : Mem} {s : State} {o : Nat}, putCells u.zone st o ns k bad = .ok p → Rel u s0 ρ st m s →
    (∃ st' p' m', k st' = .ok p' ∧
      Rel u s0 ρ st' m' (putAll s (bot u s0 + BitVec.ofNat 64 o) (ns.map (BitVec.ofNat 64))) ∧
      (∀ i, i < 8 * ns.length → InStack s0.sp u.sig.depth (bot u s0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) ∧
      ∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = p'.run C F st'.n ρ m') ∨ NoneAt u ρ st.n m p := by
  induction ns with
  | nil =>
    intro p st m s o h hr
    exact .inl ⟨st, p, m, h, hr, fun i hi => by simp at hi, fun _ _ => rfl⟩
  | cons n ns ih =>
    intro p st m s o h hr
    unfold putCells at h
    have hv (ρ' : Env) : RVok ρ' s0 (bot u s0) (.full (.lit n)) (BitVec.ofNat 64 n) := ⟨rfl, of64_lit .w n⟩
    rcases putCell_ok (x := BitVec.ofNat 64 n) (eff := bot u s0 + BitVec.ofNat 64 o) hw h hr (fun ρ' _ => hv ρ')
      (fun _ _ => rfl) with ⟨st2, p2, m2, h1, h2, h3, h4, h5⟩ | h1
    · rcases ih h1 h2 with ⟨st3, p3, m3, g1, g2, g3, g4⟩ | g1
      · left
        refine ⟨st3, p3, m3, g1, ?_, fun i hi => ?_, fun C F => (h5 C F).trans (g4 C F)⟩
        · rw [List.map_cons, putAll_cons, add_off]
          exact g2
        · rcases Nat.lt_or_ge i 8 with hi8 | hi8
          · exact h3 i hi8
          · have := g3 (i - 8) (by simp only [List.length_cons] at hi; omega)
            rw [add_off] at this ⊢
            rwa [show o + 8 + (i - 8) = o + i by omega] at this
      · right
        exact ⟨fun C F => (h5 C F).trans (g1.1 C F), g1.2⟩
    · exact .inr h1

theorem vecI_ok {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st : St} {m : Mem} {s : State} {v : V} {pc : Nat}
    {w : BitVec 32} {k : St → Res} {p : Prog} (h : vecI u.zone pc w st k v = .ok p) (hr : Rel u s0 ρ st m s) :
    (∃ s', execV s v = some (advance s') ∧ s'.pc = s.pc ∧ ∃ st' p' m', k st' = .ok p' ∧ Rel u s0 ρ st' m' s' ∧
      ∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = p'.run C F st'.n ρ m') ∨ NoneAt u ρ st.n m p := by
  cases v with
  | imm rd v =>
    left
    refine ⟨_, rfl, rfl, _, p, m, h, ⟨fun ρ' hρ => ?_, hr.zone.of_mem rfl⟩, fun _ _ => rfl⟩
    have hcore := hr.core ρ' hρ
    refine hcore.of_same (fun r hr31 => ?_) hcore.fl (hcore.vec.set rd (fun r => rfl) ?_) hcore.sp hcore.spLe rfl rfl
    · show RVok _ _ _ (getR (putR st.regs (vkey rd) _) r) _
      rw [getR_put, ite_eq_right (by unfold vkey; omega)]
      exact hcore.regs r hr31
    · show v = BitVec.ofNat 128 v.toNat
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  | st rs q rn off =>
    simp only [vecI] at h
    split at h
    · rename_i ns o hns ho
      split at h
      · rename_i hs
        simp only [Option.bind_eq_some_iff] at ho
        obtain ⟨b, hb, ho⟩ := ho
        have hcore := hr.core ρ (Agree.refl _ _)
        obtain ⟨h1, h2⟩ := move_ok ho (bot u s0)
        have hwords := wordsI_ok hcore.vec hns
        have hal := sp_aligned hw hcore hs rn true
        rcases putCells_ok hw ns h hr with ⟨st', p', m', g1, g2, g3, g4⟩ | g1
        · left
          refine ⟨_, ?_, putAll_pc (bot u s0 + BitVec.ofNat 64 o) (ns.map (BitVec.ofNat 64)) s, st', p', m', g1, g2, g4⟩
          unfold execV
          dsimp only
          rw [show (rn == Reg.sp && !isAligned (s.readGprSp rn .x) 16) = false from hal, hwords, base_ok hcore hb, h1,
            List.length_map]
          have hm : checkMapped s (bot u s0 + BitVec.ofNat 64 o) (8 * ns.length) = true :=
            mapped_ok s _ _ fun i hi => hcore.mapped _ (hw.stack _ (g3 i hi))
          rw [hm]
          rfl
        · exact .inr g1
      · cases h
    · cases h

theorem next1_vec {s s' : State} {w : BitVec 32} {v : V} (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w)
    (hd : decode w = none) (hm : decodeDM w = none) (hv : decodeV w = some v) (hs : execV s v = some s') : runN 1 s = some s' := by
  have : isAligned s.pc 4 = true := by
    unfold isAligned
    rw [beq_iff_eq]
    exact ha
  have h1 : step s = .unmodeled w s := by
    simp only [step, this, Bool.not_true, Bool.false_eq_true, ite_false, hw, hd]
  simp only [runN, next1, h1, execX, hm, hv, Option.bind_some, hs]

end A64Run

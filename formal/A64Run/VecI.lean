import A64Run.Block

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

theorem lit128 {ρ : Env} {s0 : State} (v : BitVec 128) : VOk ρ s0 (.full (.lit v.toNat)) v := by
  show v = BitVec.ofNat 128 v.toNat
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem lane_quad (a b c d : BitVec 32) :
    lane (quad a b c d) 0 = a ∧ lane (quad a b c d) 1 = b ∧ lane (quad a b c d) 2 = c ∧ lane (quad a b c d) 3 = d := by
  unfold lane quad
  refine ⟨?_, ?_, ?_, ?_⟩ <;> refine BitVec.eq_of_getLsbD_eq fun i hi => ?_ <;>
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  · rw [show 32 * 0 + i = i by omega, ite_eq_left hi]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), show 32 * 1 + i - 32 = i by omega]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show 32 * 2 + i - 32 - 32 = i by omega]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), show 32 * 3 + i - 32 - 32 - 32 = i by omega]

theorem lane_not (v : BitVec 128) {i : Nat} (hi : i < 4) : lane (~~~v) i = ~~~lane v i := by
  unfold lane
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_not, hj, show 32 * i + j < 128 by omega, decide_true, Bool.true_and]

theorem mark_eq {v c : BitVec 128} (h : Mark 0 v) (hs : splits c = true) : Mark 1 (VPair.eq4.ev v c) := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨l0, l1, l2, l3⟩ := lane_quad x x x x
  simp only [splits, Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
  have one {a b : BitVec 32} (hn : ¬a = b) : (if x = a then BitVec.allOnes 32 else 0#32) = 0#32 ∨ (if x = b then BitVec.allOnes 32 else 0#32) = 0#32 := by
    by_cases h1 : x = a
    · exact .inr (ite_eq_right fun h2 => hn (h1.symm.trans h2))
    · exact .inl (ite_eq_right h1)
  simp only [VPair.ev, l0, l1, l2, l3]
  obtain ⟨m0, m1, m2, m3⟩ := lane_quad (if x = lane c 0 then BitVec.allOnes 32 else 0#32) (if x = lane c 1 then BitVec.allOnes 32 else 0#32)
    (if x = lane c 2 then BitVec.allOnes 32 else 0#32) (if x = lane c 3 then BitVec.allOnes 32 else 0#32)
  refine ⟨?_, ?_⟩
  · rw [m0, m1]; exact one hs.1
  · rw [m2, m3]; exact one hs.2

theorem mark_not {v : BitVec 128} (h : Mark 1 v) : Mark 2 (~~~v) := by
  refine ⟨h.1.imp ?_ ?_, h.2.imp ?_ ?_⟩ <;> intro h <;> rw [lane_not v (by decide), h] <;> decide

theorem umax_ones {a b : BitVec 32} (h : a = BitVec.allOnes 32 ∨ b = BitVec.allOnes 32) : umax a b = BitVec.allOnes 32 := by
  unfold umax BitVec.ult
  have ha := a.isLt
  have hb := b.isLt
  have ho : (BitVec.allOnes 32).toNat = 2 ^ 32 - 1 := by decide
  split
  · rename_i hc
    rw [decide_eq_true_eq] at hc
    rcases h with rfl | h
    · omega
    · exact h
  · rename_i hc
    rw [decide_eq_true_eq] at hc
    refine BitVec.eq_of_toNat_eq ?_
    rcases h with rfl | rfl
    · rfl
    · omega

theorem mark_max {v : BitVec 128} (h : Mark 2 v) : VPair.maxp4.ev v v = BitVec.allOnes 128 := by
  simp only [VPair.ev, umax_ones h.1, umax_ones h.2]
  decide

theorem getR_skip {a k : Nat} {v : RV} {rs : List (Nat × RV)} (h : a ≠ k) : getR ((a, v) :: rs) k = getR rs k := ite_eq_right h

theorem marked_ok {rbase : Nat → BitVec 64} {u : Fn} {ρ : Env} {s0 : State} {st : St} {s : State} (hc : Core u ρ s0 st s rbase) (rd : Reg) {k : Nat} {v : BitVec 128}
    (hm : Mark k v) : Core u ρ s0 (marked st rd k) (putQ s rd v) rbase := by
  have hrd := rd.isLt
  have h1 := regs_vec (rv := .junk) (s' := putQ s rd v) hc.regs rd fun _ => rfl
  have h2 := hc.vec.set rd (s' := putQ s rd v) (rv := .junk) (v := v) (fun _ => rfl) trivial
  refine hc.of_same (fun r hr => ?_) hc.fl (fun r => ?_) hc.sp hc.spLe rfl rfl
  · unfold marked
    rw [getR_skip (by unfold vkey; omega), getR_skip (by unfold vkey; omega), getR_skip (by unfold vkey; omega)]
    exact h1 r hr
  · have := r.isLt
    unfold marked
    rw [getR_skip (by unfold vkey; omega), getR_skip (by unfold vkey; omega)]
    refine ⟨(h2 r).1, (h2 r).2.1, fun j hj => ?_⟩
    by_cases he : rd = r
    · subst he
      rw [show getR ((vkey rd + 256, RV.low (.lit k)) :: putR st.regs (vkey rd) .junk) (vkey rd + 256) = .low (.lit k) from ite_eq_left rfl] at hj
      cases hj
      rw [show vreg (putQ s rd v) rd = v from ite_eq_left rfl]
      exact hm
    · rw [getR_skip (by have : rd.toNat ≠ r.toNat := fun h => he (BitVec.eq_of_toNat_eq h); unfold vkey; omega)] at hj
      exact (h2 r).2.2 j hj

theorem markOf_ok {rbase : Nat → BitVec 64} {u : Fn} {ρ : Env} {s0 : State} {st : St} {s : State} (hc : Core u ρ s0 st s rbase) {r : Reg} {k : Nat} (h : markOf st r = some k) :
    Mark k (vreg s r) := by
  unfold markOf at h
  split at h
  · rename_i j hj
    cases h
    exact (hc.vec r).2.2 _ hj
  · cases h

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
      have h2 := (hv r).1
      rw [hn] at h2
      rw [List.flatMap_cons, ih h1, show vreg s r = BitVec.ofNat 128 n from h2, halves_ok, List.map_append]
    · cases h

theorem putCells_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {k : St → Res} {bad : Stop} (ns : List Nat) :
    ∀ {p : Prog} {st : St} {m : Mem} {s : State} {o : Nat}, putCells u.zone st o ns k bad = .ok p → Rel u s0 ρ st m s rbase →
    (∃ st' p' m', k st' = .ok p' ∧
      Rel u s0 ρ st' m' (putAll s (bot u s0 + BitVec.ofNat 64 o) (ns.map (BitVec.ofNat 64))) rbase ∧
      (∀ i, i < 8 * ns.length → InStack s0.sp u.sig.depth (bot u s0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) ∧
      ∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = p'.run C F st'.n ρ m') ∨ NoneAt u ρ st.n m p := by
  induction ns with
  | nil =>
    intro p st m s o h hr
    exact .inl ⟨st, p, m, h, hr, fun i hi => by simp at hi, fun _ _ => rfl⟩
  | cons n ns ih =>
    intro p st m s o h hr
    unfold putCells at h
    have hv (ρ' : Env) : RVok ρ' s0 (bot u s0) (.full (.lit n)) (BitVec.ofNat 64 n) rbase := ⟨rfl, of64_lit .w n⟩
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

theorem vecI_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st : St} {m : Mem} {s : State} {v : V} {pc : Nat}
    {w : BitVec 32} {k : St → Res} {p : Prog} (h : vecI u.zone pc w st k v = .ok p) (hr : Rel u s0 ρ st m s rbase) :
    (∃ s', execV s v = some (advance s') ∧ s'.pc = s.pc ∧ ∃ st' p' m', k st' = .ok p' ∧ Rel u s0 ρ st' m' s' rbase ∧
      ∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = p'.run C F st'.n ρ m') ∨ NoneAt u ρ st.n m p := by
  cases v with
  | imm rd v =>
    left
    refine ⟨_, rfl, rfl, _, p, m, h, ⟨fun ρ' hρ => ?_, hr.zone.of_mem rfl⟩, fun _ _ => rfl⟩
    have hcore := hr.core ρ' hρ
    refine hcore.of_same (regs_vec hcore.regs rd fun _ => rfl) hcore.fl (hcore.vec.set rd (fun r => rfl) ?_) hcore.sp hcore.spLe rfl rfl
    show v = BitVec.ofNat 128 v.toNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  | fold op rd rn =>
    simp only [vecI] at h
    split at h
    · rename_i n hn
      left
      refine ⟨putQ s rd (op.ev (vreg s rn)), rfl, rfl, _, p, m, h, ⟨fun ρ' hρ => ?_, hr.zone.of_mem rfl⟩, fun _ _ => rfl⟩
      have hcore := hr.core ρ' hρ
      have h1 := (hcore.vec rn).1
      rw [hn] at h1
      refine hcore.of_same (regs_vec hcore.regs rd fun _ => rfl) hcore.fl (hcore.vec.set rd (fun r => rfl) ?_) hcore.sp hcore.spLe rfl rfl
      rw [show vreg s rn = BitVec.ofNat 128 n from h1]
      exact lit128 _
    · split at h
      · rename_i hc
        obtain ⟨rfl, hm⟩ := hc
        left
        exact ⟨putQ s rd (~~~(vreg s rn)), rfl, rfl, _, p, m, h, ⟨fun ρ' hρ => marked_ok (hr.core ρ' hρ) rd (mark_not (markOf_ok (hr.core ρ' hρ) hm)),
          hr.zone.of_mem rfl⟩, fun _ _ => rfl⟩
      · cases h
  | dup4 rd rn =>
    left
    exact ⟨putQ s rd _, rfl, rfl, _, p, m, h, ⟨fun ρ' hρ => marked_ok (hr.core ρ' hρ) rd ⟨_, rfl⟩, hr.zone.of_mem rfl⟩, fun _ _ => rfl⟩
  | pair op rd rn rm =>
    cases op with
    | eq4 =>
      simp only [vecI] at h
      split at h
      · rename_i c hc
        split at h
        · rename_i hm
          left
          refine ⟨putQ s rd (VPair.eq4.ev (vreg s rn) (vreg s rm)), rfl, rfl, _, p, m, h, ⟨fun ρ' hρ => ?_, hr.zone.of_mem rfl⟩, fun _ _ => rfl⟩
          have hcore := hr.core ρ' hρ
          have h1 := (hcore.vec rm).1
          rw [hc] at h1
          refine marked_ok hcore rd (mark_eq (markOf_ok hcore hm.1) ?_)
          rw [show vreg s rm = BitVec.ofNat 128 c from h1]
          exact hm.2
        · cases h
      · cases h
    | maxp4 =>
      simp only [vecI] at h
      split at h
      · rename_i hc
        obtain ⟨rfl, hm⟩ := hc
        left
        refine ⟨putQ s rd (VPair.maxp4.ev (vreg s rn) (vreg s rn)), rfl, rfl, _, p, m, h, ⟨fun ρ' hρ => ?_, hr.zone.of_mem rfl⟩, fun _ _ => rfl⟩
        have hcore := hr.core ρ' hρ
        refine hcore.of_same (regs_vec hcore.regs rd fun _ => rfl) hcore.fl (hcore.vec.set rd (fun r => rfl) ?_) hcore.sp hcore.spLe rfl rfl
        rw [mark_max (markOf_ok hcore hm)]
        exact lit128 _
      · cases h
  | fix rd rn k => cases h
  | mask gt rd rn rm => cases h
  | ldq rt rn off => cases h
  | mem m => cases h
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
  simp only [runN, next1, h1, execY, execX, hm, hv, Option.bind_some, hs]

end A64Run

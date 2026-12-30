import A64Run.PtrI

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

theorem low_up (x : BitVec 64) : (x.setWidth 128).setWidth 64 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, show i < 128 by omega, decide_true, Bool.true_and]

theorem dRV_ok {ρ : Env} {s0 : State} {e : E} {x : BitVec 64} (h : x = e.ev ρ .x) : VOk ρ s0 (dRV e) (x.setWidth 128) := by
  subst h
  cases e with
  | lit n =>
    unfold dRV
    dsimp only
    split
    · rename_i hn
      show (BitVec.ofNat 64 n).setWidth 128 = BitVec.ofNat 128 n
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    · exact low_up _
  | _ => exact low_up _

theorem dreg_write {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} {ρ : Env} {st : St} {s : State} (h : Core u ρ s0 st s rbase) {rv : RV} {v : BitVec 64}
    (r : Reg) (hv : VOk ρ s0 rv (v.setWidth 128)) (n : Nat) :
    Core u ρ s0 { st with n := n, regs := putR st.regs (vkey r) rv } (putD s r v) rbase := by
  exact h.of_same (regs_vec h.regs r fun _ => rfl) h.fl (h.vec.set r (fun r' => rfl) hv) h.sp h.spLe rfl rfl

theorem dRead_ok {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hv : VecOk ρ s0 st.regs s) (r : Reg) :
    RVok ρ s0 bt (dRead st r) (getD64 s r) rbase := by
  have h := (hv r).1
  unfold dRead getD64
  split
  · rename_i e he
    rw [he] at h
    split
    · rename_i ha
      show (vreg s r).setWidth 64 = _ ∧ ((vreg s r).setWidth 64).setWidth 32 = _
      rw [show (vreg s r).setWidth 64 = e.ev ρ .x from h]
      exact atom_ev ha _ rfl
    · trivial
  · rename_i n he
    rw [he] at h
    have h1 : (vreg s r).setWidth 64 = BitVec.ofNat 64 (n % 2 ^ 64) := by
      rw [show vreg s r = BitVec.ofNat 128 n from h, nat_mod_ofNat 128 64 (by decide)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]
    rw [h1]
    exact ⟨rfl, of64_lit .w _⟩
  · rename_i k he
    rw [he] at h
    split
    · rename_i hk
      show (vreg s r).setWidth 64 = keyReg s0 k
      rw [keyReg_ge s0 hk]
      exact h
    · trivial
  · trivial

theorem toD_ok {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {rv : RV} {v : BitVec 64} (h : RVok ρ s0 bt rv v rbase) :
    VOk ρ s0 (toD rv) (v.setWidth 128) := by
  cases rv with
  | full e => exact dRV_ok h.1
  | init k =>
    unfold toD
    dsimp only
    split
    · rename_i hk
      show (v.setWidth 128).setWidth 64 = low64 s0 (k - 64)
      rw [low_up, ← keyReg_ge s0 hk]
      exact h
    · trivial
  | _ => trivial

theorem getCellD_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} {ρ : Env} {st : St} {m : Mem} {s : State}
    {a : Where} {r : Reg} {k : St → Res} {bad : Stop} {p : Prog} {eff : BitVec 64}
    (h : getCellD u.zone st a r k bad = .ok p) (hr : Rel u s0 ρ st m s rbase)
    (heff : ∀ ρ', Agree st.n ρ' ρ → eff = whereA u s0 ρ' a) :
    (∃ v st' ρ' p', readMem s .x eff = some v ∧ k st' = .ok p' ∧ Rel u s0 ρ' st' m (putD s r v) rbase ∧ (Agree st.n ρ' ρ ∧ st.n ≤ st'.n) ∧
      ∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = p'.run C F st'.n ρ' m) ∨
    ((∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = none) ∧ u.size ≠ 0) := by
  have hrr := Agree.refl st.n ρ
  have load (off : E) (hoff : eff = bot u s0 + BitVec.ofNat 64 u.lo + ev64 ρ off) (hz : u.size ≠ 0)
      (h : (k (fromZoneD st r)).map (.load .x off) = .ok p) :
      (∃ v st' ρ' p', readMem s .x eff = some v ∧ k st' = .ok p' ∧ Rel u s0 ρ' st' m (putD s r v) rbase ∧ (Agree st.n ρ' ρ ∧ st.n ≤ st'.n) ∧
        ∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = p'.run C F st'.n ρ' m) ∨
      ((∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = none) ∧ u.size ≠ 0) := by
    obtain ⟨q, hq, rfl⟩ := map_ok h
    cases hs : ldW m (off.ev ρ .x) .x with
    | none =>
      right
      refine ⟨fun C F => ?_, hz⟩
      simp only [Prog.run, hs, Option.bind_none]
    | some v =>
      left
      refine ⟨v, _, ρ.set st.n (Val.mk .x v), q, ?_, hq, ⟨fun ρ' hρ => ?_, ?_⟩, ⟨Agree.put _ _ _, Nat.le_succ _⟩, fun C F => ?_⟩
      · rw [hoff]
        exact zone_read (w := .x) hr.zone hs
      · obtain ⟨h1, h2⟩ := Agree.set hρ
        refine dreg_write (hr.core ρ' h1) r ?_ _
        show (BitVec.setWidth 128 v).setWidth 64 = (ρ' st.n).at64
        refine (low_up v).trans ?_
        rw [h2]
        rfl
      · exact hr.zone.of_mem rfl
      · simp only [Prog.run, hs, Option.bind_some]
        rfl
  unfold getCellD at h
  split at h
  · rename_i o
    have heff' : eff = bot u s0 + BitVec.ofNat 64 o := heff ρ hrr
    split at h
    · split at h
      · rename_i v hf
        have hin := findCell_mem hf
        left
        obtain ⟨x, h1, h2⟩ := cell_read ((hr.core ρ hrr).cells _ hin)
        refine ⟨x, _, ρ, p, by rw [heff']; exact h2, h, ⟨fun ρ' hρ => ?_, hr.zone.of_mem rfl⟩, ⟨Agree.refl _ _, Nat.le_refl _⟩, fun _ _ => rfl⟩
        have hcore := hr.core ρ' hρ
        obtain ⟨x', h1', h2'⟩ := cell_read (hcore.cells _ hin)
        have : x' = x := Option.some.inj (h2'.symm.trans h2)
        subst this
        exact dreg_write hcore r (toD_ok h1') st.n
      · cases h
    · split at h
      · rename_i hz
        refine load (.lit (o - u.lo)) ?_ hz.2 h
        rw [heff']
        exact (zoneOff hz.1).symm
      · cases h
  · rename_i b i
    split at h
    · rename_i hz
      refine load (E.trim (.bin .add (.lit (fromLo b u.lo)) i)) ?_ hz h
      rw [heff ρ hrr]
      exact (dynOff ρ b u.lo i _).symm
    · cases h

structure DAddr (u : Fn) (s0 : State) (ρ : Env) (st st1 : St) (m : Mem) (s : State) (a : Where)
    (r : Except FaultKind (BitVec 64 × Option (Reg × BitVec 64))) (eff : BitVec 64) (wb : Option (Reg × BitVec 64))
    (rbase : Nat → BitVec 64 := fun _ => 0#64) : Prop where
  eq : r = .ok (eff, wb)
  addr : ∀ ρ', Agree st1.n ρ' ρ → eff = whereA u s0 ρ' a
  rel : Rel u s0 ρ st1 m (applyWb s wb) rbase
  n : st1.n = st.n

theorem dAddr_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st st1 : St} {m : Mem} {s : State} {addr : AddrMode} {a : Where}
    (h : dAddr u.sig.depth st addr = some (a, st1)) (hr : Rel u s0 ρ st m s rbase) :
    ∃ eff wb, DAddr u s0 ρ st st1 m s a (evalAddr s .x addr) eff wb rbase := by
  unfold dAddr at h
  split at h
  · rename_i q hq
    cases h
    split at hq
    · rename_i hs
      obtain ⟨eff, wb, hok⟩ := addrI_ok hw hq hr hs
      exact ⟨eff, wb, hok.eq, hok.addr, hok.rel, st1n hq⟩
    · cases hq
  · obtain ⟨eff, wb, hok⟩ := ptrAddr_ok h hr
    exact ⟨eff, wb, hok.eq, hok.addr, hok.rel, hok.n⟩

theorem dPair_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st st1 : St} {m : Mem} {s : State} {addr : PairAddrMode} {a b : Where}
    (h : dPair u.sig.depth st addr = some (a, b, st1)) (hr : Rel u s0 ρ st m s rbase) :
    ∃ eff wb, DAddr u s0 ρ st st1 m s a (evalPairAddr s .x addr) eff wb rbase ∧
      ∀ ρ', Agree st1.n ρ' ρ → eff + 8#64 = whereA u s0 ρ' b := by
  unfold dPair at h
  split at h
  · rename_i o st2 hq
    cases h
    split at hq
    · rename_i hs
      obtain ⟨eff, wb, hok⟩ := pairI_ok hw hq hr hs
      exact ⟨eff, wb, ⟨hok.eq, hok.addr, hok.rel, st1np hq⟩, fun ρ' _ => by rw [hok.addr ρ (Agree.refl _ _)]; exact next_at .x⟩
    · cases hq
  · obtain ⟨eff, wb, hok, _, h3⟩ := ptrPair_ok h hr
    exact ⟨eff, wb, ⟨hok.eq, hok.addr, hok.rel, hok.n⟩, h3⟩

theorem dmI_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st : St} {m : Mem} {s : State} {d : DM} {pc : Nat}
    {w : BitVec 32} {k : St → Res} {p : Prog} (h : dmI u.zone pc w st k d = .ok p) (hr : Rel u s0 ρ st m s rbase) :
    (∃ s', execDM s d = some (advance s') ∧ s'.pc = s.pc ∧ Goes u s0 k ρ st m p s' rbase) ∨ NoneAt u ρ st.n m p := by
  have hcore := hr.core ρ (Agree.refl _ _)
  cases d with
  | str r addr =>
    simp only [dmI] at h
    split at h
    · cases h
    · rename_i a st1 ha
      obtain ⟨eff, wb, he, hd, hrel, hn⟩ := dAddr_ok hw ha hr
      rcases putCell_ok (x := getD64 s r) (eff := eff) hw h hrel
        (fun ρ' hρ => dRead_ok (hr.core ρ' (by rwa [hn] at hρ)).vec r) hd with
        ⟨st', p', m', h1, h2, h3, h4, h5⟩ | h1
      · left
        have hm : checkMapped s eff 8 = true := frame_mapped hw hcore h3
        refine ⟨writeMem (applyWb s wb) .x eff (getD64 s r), ?_, by rw [writeMem_pc, applyWb_pc], st', ρ, p', m', h1, h2,
          fun C F => by rw [← hn]; exact h5 C F⟩
        simp only [execDM, he, hm, ite_true]
      · right
        rw [hn] at h1
        exact h1
  | ldr r addr =>
    simp only [dmI] at h
    split at h
    · cases h
    · rename_i a st1 ha
      obtain ⟨eff, wb, he, hd, hrel, hn⟩ := dAddr_ok hw ha hr
      rcases getCellD_ok (eff := eff) h hrel hd with ⟨v, st', ρ', p', h1, h2, h3, _, h4⟩ | h1
      · left
        rw [readMem_congr (applyWb_mem s wb)] at h1
        refine ⟨putD (applyWb s wb) r v, ?_, applyWb_pc s wb, st', ρ', p', m, h2, h3, fun C F => by rw [← hn]; exact h4 C F⟩
        simp only [execDM, he, h1, Option.map_some]
      · right
        rw [hn] at h1
        exact h1
  | stp r1 r2 addr =>
    simp only [dmI] at h
    split at h
    · cases h
    · rename_i a b st1 ha
      obtain ⟨eff, wb, ⟨he, hd, hrel, hn⟩, hd2⟩ := dPair_ok hw ha hr
      rcases putCell_ok (x := getD64 s r1) (eff := eff) hw h hrel
        (fun ρ' hρ => dRead_ok (hr.core ρ' (by rwa [hn] at hρ)).vec r1) hd with
        ⟨st2, p2, m2, h1, h2, h3, h4, h5⟩ | h1
      · rcases putCell_ok (x := getD64 s r2) (eff := eff + 8#64) hw h1 h2
          (fun ρ' hρ => dRead_ok (hr.core ρ' (by rwa [h4, hn] at hρ)).vec r2)
          (fun ρ' hρ => hd2 ρ' (by rwa [h4] at hρ)) with
          ⟨st3, p3, m3, g1, g2, g3, g4, g5⟩ | g1
        · left
          have hm : checkMapped s eff 8 = true := frame_mapped hw hcore h3
          have hm2 : checkMapped s (eff + 8#64) 8 = true := frame_mapped hw hcore g3
          refine ⟨writeMem (writeMem (applyWb s wb) .x eff (getD64 s r1)) .x (eff + 8#64) (getD64 s r2), ?_,
            by rw [writeMem_pc, writeMem_pc, applyWb_pc], st3, ρ, p3, m3, g1, g2, fun C F => by rw [← hn, h5 C F, g5 C F]⟩
          simp only [execDM, he, hm, hm2, Bool.and_self, ite_true]
        · right
          exact ⟨fun C F => by rw [← hn, h5 C F, g1.1 C F], g1.2⟩
      · right
        rw [hn] at h1
        exact h1
  | ldp r1 r2 addr =>
    simp only [dmI] at h
    split at h
    · cases h
    · rename_i a b st1 ha
      split at h
      · rename_i hne
        obtain ⟨eff, wb, ⟨he, hd, hrel, hn⟩, hd2⟩ := dPair_ok hw ha hr
        rcases getCellD_ok (eff := eff) h hrel hd with ⟨v1, st2, ρ2, p2, h1, h2, h3, ⟨hag, hle⟩, h4⟩ | h1
        · rcases getCellD_ok (eff := eff + 8#64) h2 h3
            (fun ρ' hρ => hd2 ρ' fun i hi => (hρ i (Nat.lt_of_lt_of_le hi hle)).trans (hag i hi)) with
            ⟨v2, st3, ρ3, p3, g1, g2, g3, _, g4⟩ | g1
          · left
            rw [readMem_congr (applyWb_mem s wb)] at h1
            rw [readMem_congr (s' := putD (applyWb s wb) r1 v1) (s := s) (applyWb_mem s wb)] at g1
            refine ⟨putD (putD (applyWb s wb) r1 v1) r2 v2, ?_, applyWb_pc s wb, st3, ρ3, p3, m, g2, g3,
              fun C F => by rw [← hn, h4 C F, g4 C F]⟩
            simp only [execDM, hne, he, h1, g1, ite_false, Option.bind_some, Option.map_some]
          · right
            exact ⟨fun C F => by rw [← hn, h4 C F, g1.1 C F], g1.2⟩
        · right
          rw [hn] at h1
          exact h1
      · cases h

theorem next1_dm {s s' : State} {w : BitVec 32} {d : DM} (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w)
    (hd : decode w = none) (hv : decodeDM w = some d) (hs : execDM s d = some s') : runN 1 s = some s' := by
  have : isAligned s.pc 4 = true := by
    unfold isAligned
    rw [beq_iff_eq]
    exact ha
  have h1 : step s = .unmodeled w s := by
    simp only [step, this, Bool.not_true, Bool.false_eq_true, ite_false, hw, hd]
  simp only [runN, next1, h1, execY, execX, hv, Option.bind_some, hs]

end A64Run

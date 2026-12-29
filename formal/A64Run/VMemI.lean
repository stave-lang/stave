import A64Run.FloatMem
import A64Run.VecI

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

theorem hi_append (a b : BitVec 64) : ((b ++ a : BitVec 128) >>> 64).setWidth 64 = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  simp only [hi, decide_true, Bool.true_and, show ¬ 64 + i < 64 by omega, ite_false, show 64 + i - 64 = i by omega]

theorem lo_append (a b : BitVec 64) : (b ++ a : BitVec 128).setWidth 64 = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  simp only [hi, decide_true, Bool.true_and, ite_true]

theorem lit_lo (n : Nat) : (BitVec.ofNat 128 n).setWidth 64 = BitVec.ofNat 64 (n % 2 ^ 64) := by
  rw [nat_mod_ofNat 128 64 (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]

theorem lit_hi (n : Nat) : (BitVec.ofNat 128 n >>> 64).setWidth 64 = BitVec.ofNat 64 (n / 2 ^ 64 % 2 ^ 64) := by
  have h := halves_ok true n
  simp only [halves, halvesI, ite_true, List.map_cons, List.map_nil] at h
  injection h with _ h
  injection h

theorem chunkRV_ok {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hv : VecOk ρ s0 st.regs s) (c : Chunk) :
    RVok ρ s0 bt (chunkRV st c) (getC s c) rbase := by
  have h := (hv c.r).1
  unfold chunkRV getC
  cases c.hi with
  | true =>
    rw [ite_eq_left rfl, ite_eq_left rfl]
    split
    · rename_i n he
      rw [he] at h
      rw [show vreg s c.r = BitVec.ofNat 128 n from h, lit_hi]
      exact ⟨rfl, of64_lit .w _⟩
    · rename_i a b he
      rw [he] at h
      split
      · rename_i ha
        rw [show (vreg s c.r >>> 64).setWidth 64 = b.ev ρ .x from h.2]
        exact ⟨rfl, (atom_ev ha _ rfl).2⟩
      · trivial
    · trivial
  | false =>
    rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    split
    · rename_i a b he
      rw [he] at h
      split
      · rename_i ha
        rw [show (vreg s c.r).setWidth 64 = a.ev ρ .x from h.1]
        exact ⟨rfl, (atom_ev ha _ rfl).2⟩
      · trivial
    · exact dRead_ok hv c.r

theorem chunkTo_ok {ρ : Env} {s0 : State} {old : RV} {q : BitVec 128} (h : VOk ρ s0 old q) {hi : Bool} {e : Option E} {v : BitVec 64}
    (hv : ∀ e', e = some e' → v = e'.ev ρ .x) :
    VOk ρ s0 (chunkTo old hi e) (if hi then v ++ q.setWidth 64 else v.setWidth 128) := by
  cases e with
  | none => cases hi <;> trivial
  | some e =>
    have hv := hv e rfl
    cases hi with
    | false => exact (low_up v).trans hv
    | true =>
      unfold chunkTo
      rw [ite_eq_left rfl]
      dsimp only
      split
      · exact ⟨(lo_append _ _).trans h, (hi_append _ _).trans hv⟩
      · rename_i n
        refine ⟨(lo_append _ _).trans ?_, (hi_append _ _).trans hv⟩
        rw [show q = BitVec.ofNat 128 n from h]
        exact lit_lo n
      · trivial

theorem setChunk_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} {ρ : Env} {st : St} {s : State} (h : Core u ρ s0 st s rbase) (n : Nat) (c : Chunk) {e : Option E}
    {v : BitVec 64} (hv : ∀ e', e = some e' → v = e'.ev ρ .x) : Core u ρ s0 (setChunk st n c e) (putC s c v) rbase :=
  h.of_same (regs_vec h.regs c.r fun _ => rfl) h.fl (h.vec.set c.r (fun _ => rfl) (chunkTo_ok (h.vec c.r).1 hv)) h.sp h.spLe rfl rfl

theorem whereAdd_ok (u : Fn) (s0 : State) (ρ : Env) (a : Where) (d : Nat) :
    whereA u s0 ρ (whereAdd a d) = whereA u s0 ρ a + BitVec.ofNat 64 d := by
  rcases a with o | ⟨b, i⟩
  · exact (add_off _ _ _).symm
  · show bot u s0 + BitVec.ofNat 64 (b + d) + ev64 ρ i = bot u s0 + BitVec.ofNat 64 b + ev64 ρ i + BitVec.ofNat 64 d
    rw [← add_off, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 d)]
    simp only [BitVec.add_assoc]

theorem read32_some {s : State} {a : BitVec 64} (h : ∀ i, i < 4 → (s.mem (a + BitVec.ofNat 64 i)).isSome = true) :
    ∃ v, s.readU32 a = some v := by
  obtain ⟨b0, h0⟩ := Option.isSome_iff_exists.1 (h 0 (by decide))
  obtain ⟨b1, h1⟩ := Option.isSome_iff_exists.1 (h 1 (by decide))
  obtain ⟨b2, h2⟩ := Option.isSome_iff_exists.1 (h 2 (by decide))
  obtain ⟨b3, h3⟩ := Option.isSome_iff_exists.1 (h 3 (by decide))
  rw [show a + BitVec.ofNat 64 0 = a by simp] at h0
  have h1 : s.mem (a + 1#64) = some b1 := h1
  have h2 : s.mem (a + 2#64) = some b2 := h2
  have h3 : s.mem (a + 3#64) = some b3 := h3
  refine Option.isSome_iff_exists.1 ?_
  unfold State.readU32
  rw [h0, h1, h2, h3]
  rfl

theorem readMem_some {s : State} {mw : MemWidth} {a : BitVec 64} (h : ∀ i, i < mw.bytes → (s.mem (a + BitVec.ofNat 64 i)).isSome = true) :
    ∃ v, readMem s mw a = some v := by
  cases mw with
  | b =>
    obtain ⟨b0, h0⟩ := Option.isSome_iff_exists.1 (h 0 (by decide))
    rw [show a + BitVec.ofNat 64 0 = a by simp] at h0
    exact ⟨_, by show (s.mem a).map _ = _; rw [h0]; rfl⟩
  | h =>
    obtain ⟨b0, h0⟩ := Option.isSome_iff_exists.1 (h 0 (by decide))
    obtain ⟨b1, h1⟩ := Option.isSome_iff_exists.1 (h 1 (by decide))
    rw [show a + BitVec.ofNat 64 0 = a by simp] at h0
    have h1 : s.mem (a + 1#64) = some b1 := h1
    refine Option.isSome_iff_exists.1 ?_
    show ((s.readU16 a).map _).isSome = true
    unfold State.readU16
    rw [h0, h1]
    rfl
  | w =>
    obtain ⟨v, hv⟩ := read32_some h
    exact ⟨_, by show (s.readU32 a).map _ = _; rw [hv]; rfl⟩
  | x =>
    obtain ⟨v, hv⟩ := read32_some fun i hi => h i (Nat.lt_trans hi (by decide))
    obtain ⟨v', hv'⟩ := read32_some (s := s) (a := a + 4#64) fun i hi => by
      rw [show a + 4#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (4 + i) from add_off a 4 i]
      exact h (4 + i) (by show 4 + i < 8; omega)
    refine Option.isSome_iff_exists.1 ?_
    show (s.readU64 a).isSome = true
    unfold State.readU64
    rw [hv, hv']
    rfl

theorem cellE_ok {rbase : Nat → BitVec 64} {u : Fn} {ρ : Env} {s0 s : State} {mw : MemWidth} {o : Nat} {cs : List Cell} {e : Option E} (h : cellE mw o cs = some e)
    (hc : ∀ c, c ∈ cs → CellOk u ρ s0 s c rbase)
    (hm : ∀ i, i < mw.bytes → (s.mem (bot u s0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome = true) :
    ∃ v, readMem s mw (bot u s0 + BitVec.ofNat 64 o) = some v ∧ ∀ e', e = some e' → v = e'.ev ρ .x := by
  have low {rv : RV} {e' : E} (hin : (⟨o, .w, rv⟩ : Cell) ∈ cs) (hv : ∀ v : BitVec 64, RVok ρ s0 (bot u s0) rv v rbase → v.setWidth 32 = e'.ev ρ .w) :
      ∃ v, readMem s .w (bot u s0 + BitVec.ofNat 64 o) = some v ∧ ∀ e'', some e'.mkLow = some e'' → v = e''.ev ρ .x := by
    obtain ⟨v, h1, h2⟩ := cell_low (hc _ hin) .w (Nat.le_refl _) (Nat.le_refl _)
    refine ⟨_, h2, fun e'' he => ?_⟩
    cases he
    rw [Nat.sub_self, Nat.mul_zero, BitVec.ushiftRight_zero, mkLow_ev, ← hv v h1]
    exact lowN_w v
  unfold cellE at h
  split at h
  · rename_i e' hf
    cases h
    obtain ⟨v, h1, h2⟩ := cell_read (hc _ (findCell_mem hf))
    exact ⟨v, h2, fun e'' he => by cases he; exact h1.1⟩
  · rename_i e' hf
    cases h
    exact low (findCell_mem hf) fun v hv => hv.2
  · rename_i e' hf
    cases h
    exact low (findCell_mem hf) fun v hv => hv
  · split at h
    · cases h
      obtain ⟨v, hv⟩ := readMem_some hm
      exact ⟨v, hv, fun _ he => by cases he⟩
    · cases h

theorem getChunk_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st : St} {m : Mem} {s : State}
    {a : Where} {c : Chunk} {k : St → Res} {bad : Stop} {p : Prog} {eff : BitVec 64}
    (h : getChunk u.zone st a c k bad = .ok p) (hr : Rel u s0 ρ st m s rbase)
    (heff : ∀ ρ', Agree st.n ρ' ρ → eff = whereA u s0 ρ' a) :
    (∃ v st' ρ' p', readMem s c.mw eff = some v ∧ k st' = .ok p' ∧ Rel u s0 ρ' st' m (putC s c v) rbase ∧ (Agree st.n ρ' ρ ∧ st.n ≤ st'.n) ∧
      ∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = p'.run C F st'.n ρ' m) ∨ NoneAt u ρ st.n m p := by
  have hrr := Agree.refl st.n ρ
  have load (off : E) (hoff : eff = bot u s0 + BitVec.ofNat 64 u.lo + ev64 ρ off) (hz : u.size ≠ 0)
      (h : (k (setChunk st (st.n + 1) c (some (.var c.mw.toWidth st.n)))).map (loadAt c.mw off) = .ok p) :
      (∃ v st' ρ' p', readMem s c.mw eff = some v ∧ k st' = .ok p' ∧ Rel u s0 ρ' st' m (putC s c v) rbase ∧ (Agree st.n ρ' ρ ∧ st.n ≤ st'.n) ∧
        ∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = p'.run C F st'.n ρ' m) ∨ NoneAt u ρ st.n m p := by
    obtain ⟨q, hq, rfl⟩ := map_ok h
    cases hs : ldM m (off.ev ρ .x) c.mw with
    | none =>
      right
      refine ⟨fun C F => ?_, hz⟩
      rw [run_loadAt, hs]
      rfl
    | some v =>
      left
      refine ⟨zx c.mw.toWidth v, _, ρ.set st.n (Val.mk c.mw.toWidth v), q, ?_, hq, ⟨fun ρ' hρ => ?_, hr.zone.of_mem rfl⟩,
        ⟨Agree.put _ _ _, Nat.le_succ _⟩, fun C F => ?_⟩
      · rw [hoff]
        exact zone_read hr.zone hs
      · obtain ⟨h1, h2⟩ := Agree.set hρ
        exact setChunk_ok (hr.core ρ' h1) _ c fun e he => by cases he; exact (var_ev h2).1
      · rw [run_loadAt, hs]
        rfl
  unfold getChunk at h
  split at h
  · rename_i o
    have heff' : eff = bot u s0 + BitVec.ofNat 64 o := heff ρ hrr
    split at h
    · split at h
      · rename_i hd
        split at h
        · rename_i e he
          left
          have hm (i : Nat) (hi : i < c.mw.bytes) : (s.mem (bot u s0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i)).isSome = true :=
            (hr.core ρ hrr).mapped _ (hw.stack _ (frame_at hw hd i hi))
          obtain ⟨v, h1, h2⟩ := cellE_ok he (hr.core ρ hrr).cells hm
          refine ⟨v, _, ρ, p, by rw [heff']; exact h1, h, ⟨fun ρ' hρ => ?_, hr.zone.of_mem rfl⟩, ⟨hrr, Nat.le_refl _⟩, fun _ _ => rfl⟩
          have hcore := hr.core ρ' hρ
          obtain ⟨v', h1', h2'⟩ := cellE_ok he hcore.cells hm
          cases Option.some.inj (h1'.symm.trans h1)
          exact setChunk_ok hcore _ c h2'
        · cases h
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

theorem loadsI_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} (hw : World u s0) {k : St → Res} {bad : Stop} (cs : List Chunk) :
    ∀ {p : Prog} {ρ : Env} {st : St} {m : Mem} {s : State} {a : Where} {eff : BitVec 64}, loadsI u.zone st a cs k bad = .ok p →
    Rel u s0 ρ st m s rbase → (∀ ρ', Agree st.n ρ' ρ → eff = whereA u s0 ρ' a) →
    (∃ s', loadC s eff cs = some s' ∧ s'.pc = s.pc ∧ Goes u s0 k ρ st m p s' rbase) ∨ NoneAt u ρ st.n m p := by
  induction cs with
  | nil => exact fun h hr _ => .inl ⟨_, rfl, rfl, _, _, _, _, h, hr, fun _ _ => rfl⟩
  | cons c cs ih =>
    intro p ρ st m s a eff h hr he
    unfold loadsI at h
    rcases getChunk_ok hw h hr he with ⟨v, st2, ρ2, p2, h1, h2, h3, ⟨hag, hle⟩, h4⟩ | h1
    · rcases ih h2 h3 (eff := eff + BitVec.ofNat 64 c.mw.bytes) (fun ρ' hρ => by
        rw [whereAdd_ok, ← he ρ' fun i hi => (hρ i (Nat.lt_of_lt_of_le hi hle)).trans (hag i hi)]) with ⟨s', g1, g2, st3, ρ3, p3, m3, g3, g4, g5⟩ | g1
      · refine .inl ⟨s', ?_, g2, st3, ρ3, p3, m3, g3, g4, fun C F => (h4 C F).trans (g5 C F)⟩
        unfold loadC
        rw [h1]
        exact g1
      · exact .inr ⟨fun C F => (h4 C F).trans (g1.1 C F), g1.2⟩
    · exact .inr h1

theorem storesI_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} (hw : World u s0) {k : St → Res} {bad : Stop} (cs : List Chunk) :
    ∀ {p : Prog} {ρ : Env} {st : St} {m : Mem} {s : State} {a : Where} {eff : BitVec 64}, storesI u.zone st a cs k bad = .ok p →
    Rel u s0 ρ st m s rbase → (∀ ρ', Agree st.n ρ' ρ → eff = whereA u s0 ρ' a) →
    (∃ s', storeC s eff cs = some s' ∧ s'.pc = s.pc ∧ Goes u s0 k ρ st m p s' rbase) ∨ NoneAt u ρ st.n m p := by
  induction cs with
  | nil => exact fun h hr _ => .inl ⟨_, rfl, rfl, _, _, _, _, h, hr, fun _ _ => rfl⟩
  | cons c cs ih =>
    intro p ρ st m s a eff h hr he
    unfold storesI at h
    rcases putCell_ok (x := getC s c) (eff := eff) hw h hr (fun ρ' hρ => chunkRV_ok (hr.core ρ' hρ).vec c) he with
      ⟨st2, p2, m2, h1, h2, h3, h4, h5⟩ | h1
    · rcases ih h1 h2 (eff := eff + BitVec.ofNat 64 c.mw.bytes) (fun ρ' hρ => by
        rw [whereAdd_ok, ← he ρ' (by rwa [h4] at hρ)]) with ⟨s', g1, g2, st3, ρ3, p3, m3, g3, g4, g5⟩ | g1
      · refine .inl ⟨s', ?_, g2.trans (writeMem_pc _ _ _ _), st3, ρ3, p3, m3, g3, g4, fun C F => (h5 C F).trans (g5 C F)⟩
        unfold storeC
        rw [ite_eq_left (frame_mapped hw (hr.core ρ (Agree.refl _ _)) h3)]
        exact g1
      · exact .inr ⟨fun C F => (h5 C F).trans (g1.1 C F), g1.2⟩
    · exact .inr h1

structure VOkA (u : Fn) (s0 : State) (ρ : Env) (st st1 : St) (m : Mem) (s : State) (a : Where)
    (r : Option (BitVec 64 × Option (Reg × BitVec 64))) (eff : BitVec 64) (wb : Option (Reg × BitVec 64))
    (rbase : Nat → BitVec 64 := fun _ => 0#64) : Prop where
  eq : r = some (eff, wb)
  addr : ∀ ρ', Agree st1.n ρ' ρ → eff = whereA u s0 ρ' a
  rel : Rel u s0 ρ st1 m (applyWb s wb) rbase
  n : st1.n = st.n

theorem vAddr_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st st1 : St} {m : Mem} {s : State} {addr : VAddr} {a : Where}
    (h : vAddr u.sig.depth st addr = some (a, st1)) (hr : Rel u s0 ρ st m s rbase) :
    ∃ eff wb, VOkA u s0 ρ st st1 m s a (addr.eval s) eff wb rbase := by
  have h0 := hr.core ρ (Agree.refl _ _)
  have sp (hs : st.sp % 16 = 0) : baseOf s 31#5 = some (bot u s0 + BitVec.ofNat 64 st.sp) := by
    have h1 := sp_aligned hw h0 hs 31#5 true
    simp only [Bool.true_and] at h1
    unfold baseOf
    dsimp only
    rw [h1, ite_eq_right Bool.false_ne_true, base_ok h0 (k := st.sp) (ite_eq_left rfl)]
  have ptr {b : Reg} {p : Nat × Nat × E} (hb : ptrOf st b = some p) : baseOf s b = some (s.readGpr b .x) := by
    have h1 := (ptrOf_ok h0 hb).1
    unfold baseOf
    dsimp only
    rw [show (b == Reg.sp) = false from beq_eq_false_iff_ne.2 h1, Bool.false_and, ite_eq_right Bool.false_ne_true, readGprSp_eq _ _ _ h1]
  have wb_ok {p : Nat × Nat × E} (d : BitVec 64) {b : Reg} (hb : ptrOf st b = some p) :
      Rel u s0 ρ { st with regs := putR st.regs b.toNat (mkPtr (ptrAdd p d) p.2.1 p.2.2) } m
        (applyWb s (some (b, s.readGpr b .x + d))) rbase := by
    have h1 := (ptrOf_ok h0 hb).1
    show Rel _ _ _ _ _ (s.writeGprSp b .x _) rbase
    rw [writeGprSp_eq _ _ _ _ h1]
    refine putReg_ok hr b fun ρ' hρ => ?_
    rw [(ptrOf_ok (hr.core ρ' hρ) hb).2]
    exact mkPtr_add _ _ _ _ _
  have at_ok {p : Nat × Nat × E} (d : BitVec 64) {b : Reg} (hb : ptrOf st b = some p) (ρ' : Env) (hρ : Agree st.n ρ' ρ) :
      s.readGpr b .x + d = whereA u s0 ρ' (ptrWhere (ptrAdd p d) p.2.1 p.2.2) := by
    rw [(ptrOf_ok (hr.core ρ' hρ) hb).2, ← ptrAdd_eq]
    exact ptrWhere_ok _ _ _ _ _ _
  cases addr with
  | imm b off =>
    simp only [vAddr] at h
    split at h
    · rename_i hb
      subst hb
      split at h
      · rename_i hs
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨o, ho, h⟩ := h
        cases h
        refine ⟨bot u s0 + BitVec.ofNat 64 o, none, ?_, fun _ _ => rfl, hr, rfl⟩
        unfold VAddr.eval
        dsimp only
        rw [sp hs, Option.map_some, (move_ok ho (bot u s0)).1]
      · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨p, hp, h⟩ := h
      cases h
      refine ⟨_, none, ?_, at_ok off hp, hr, rfl⟩
      unfold VAddr.eval
      dsimp only
      rw [ptr hp]
      rfl
  | pre b off =>
    simp only [vAddr] at h
    split at h
    · rename_i hb
      subst hb
      split at h
      · rename_i hs
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨o, ho, h⟩ := h
        cases h
        obtain ⟨h1, h2⟩ := move_ok ho (bot u s0)
        refine ⟨bot u s0 + BitVec.ofNat 64 o, some (31#5, bot u s0 + BitVec.ofNat 64 o), ?_, fun _ _ => rfl,
          writeBase hr 31#5 h2, rfl⟩
        unfold VAddr.eval
        dsimp only
        rw [sp hs, Option.map_some, h1]
      · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨p, hp, h⟩ := h
      cases h
      refine ⟨_, some (b, s.readGpr b .x + off), ?_, at_ok off hp, wb_ok off hp, rfl⟩
      unfold VAddr.eval
      dsimp only
      rw [ptr hp]
      rfl
  | post b off =>
    simp only [vAddr] at h
    split at h
    · rename_i hb
      subst hb
      split at h
      · rename_i hs
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨o, ho, h⟩ := h
        cases h
        obtain ⟨h1, h2⟩ := move_ok ho (bot u s0)
        refine ⟨bot u s0 + BitVec.ofNat 64 st.sp, some (31#5, bot u s0 + BitVec.ofNat 64 o), ?_, fun _ _ => rfl,
          writeBase hr 31#5 h2, rfl⟩
        unfold VAddr.eval
        dsimp only
        rw [sp hs, Option.map_some, h1]
      · cases h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨p, hp, h⟩ := h
      cases h
      refine ⟨s.readGpr b .x, some (b, s.readGpr b .x + off), ?_, fun ρ' hρ => ?_, wb_ok off hp, rfl⟩
      · unfold VAddr.eval
        dsimp only
        rw [ptr hp]
        rfl
      · rw [(ptrOf_ok (hr.core ρ' hρ) hp).2]
        exact ptrWhere_ok _ _ _ _ _ _
  | reg b i ext k =>
    simp only [vAddr] at h
    split at h
    · rename_i hb
      subst hb
      split at h
      · rename_i hs
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨e, he, h⟩ := h
        cases h
        refine ⟨bot u s0 + BitVec.ofNat 64 st.sp + (priv_step% applyExtend) (s.readGpr i .x) ext k, none, ?_, fun ρ' hρ => ?_, hr, rfl⟩
        · unfold VAddr.eval
          dsimp only
          rw [sp hs]
          rfl
        · exact congrArg (fun x => bot u s0 + BitVec.ofNat 64 st.sp + x) (ext_ok (hr.core ρ' hρ).regs he)
      · cases h
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨p, hp, e, he, h⟩ := h
      cases h
      refine ⟨s.readGpr b .x + (priv_step% applyExtend) (s.readGpr i .x) ext k, none, ?_, fun ρ' hρ => ?_, hr, rfl⟩
      · unfold VAddr.eval
        dsimp only
        rw [ptr hp]
        rfl
      · have hc := hr.core ρ' hρ
        have he' := ext_ok hc.regs he
        rw [he', (ptrOf_ok hc hp).2]
        show _ = bot u s0 + BitVec.ofNat 64 p.1 + ev64 ρ' (E.trim (.bin .add (shlE p.2.2 p.2.1) e))
        rw [show ev64 ρ' (E.trim (.bin .add (shlE p.2.2 p.2.1) e)) = ev64 ρ' (shlE p.2.2 p.2.1) + ev64 ρ' e from trim_ev ρ' _ .x,
          shlE_x]
        unfold ptrV
        exact BitVec.add_assoc _ _ _

theorem vmI_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st : St} {m : Mem} {s : State} {v : VM} {pc : Nat}
    {w : BitVec 32} {k : St → Res} {p : Prog} (h : vmI u.zone pc w st k v = .ok p) (hr : Rel u s0 ρ st m s rbase) :
    (∃ s', execVM s v = some (advance s') ∧ s'.pc = s.pc ∧ Goes u s0 k ρ st m p s' rbase) ∨ NoneAt u ρ st.n m p := by
  unfold vmI at h
  split at h
  · cases h
  · rename_i a st1 ha
    obtain ⟨eff, wb, he, hd, hrel, hn⟩ := vAddr_ok hw ha hr
    unfold execVM
    rw [he, Option.bind_some]
    dsimp only
    have fin {f : Option State} (hh : (∃ s', f = some s' ∧ s'.pc = (applyWb s wb).pc ∧ Goes u s0 k ρ st1 m p s' rbase) ∨ NoneAt u ρ st1.n m p) :
        (∃ s', f.map advance = some (advance s') ∧ s'.pc = s.pc ∧ Goes u s0 k ρ st m p s' rbase) ∨ NoneAt u ρ st.n m p := by
      unfold Goes at hh ⊢
      rw [hn] at hh
      refine hh.imp ?_ id
      rintro ⟨s', h1, h2, h3⟩
      exact ⟨s', by rw [h1]; rfl, h2.trans (applyWb_pc _ _), h3⟩
    split at h
    · rename_i hst
      rw [ite_eq_left hst]
      exact fin (storesI_ok hw v.cs h hrel hd)
    · rename_i hst
      rw [ite_eq_right hst]
      exact fin (loadsI_ok hw v.cs h hrel hd)

theorem mapped_get (s : State) (n : Nat) : ∀ (a : BitVec 64), checkMapped s a n = true → ∀ i, i < n → (s.mem (a + BitVec.ofNat 64 i)).isSome = true := by
  induction n with
  | zero => exact fun _ _ i hi => absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro a h i hi
    unfold checkMapped at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero =>
      rw [show a + BitVec.ofNat 64 0 = a by simp]
      exact h.1
    | succ i =>
      rw [show i + 1 = 1 + i from Nat.add_comm i 1, ← add_off]
      exact ih _ h.2 i (Nat.lt_of_succ_lt_succ hi)

theorem write_mapped {s : State} {mw : MemWidth} {a v x : BitVec 64} (h : checkMapped s a mw.bytes = true)
    (hx : ((writeMem s mw a v).mem x).isSome = true) : (s.mem x).isSome = true := by
  rw [writeMem_all] at hx
  unfold wr at hx
  split at hx
  · rename_i hlt
    have := mapped_get s _ a h _ hlt
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  · exact hx

theorem getC_write (s : State) (mw : MemWidth) (a v : BitVec 64) : getC (writeMem s mw a v) = getC s := by
  funext c
  unfold getC vreg
  rw [(same_writeMem s mw a v).vregs]

theorem storeC_all (cs : List Chunk) (hx : ∀ c, c ∈ cs → c.mw = .x) : ∀ (s s' : State) (a : BitVec 64), storeC s a cs = some s' →
    s' = putAll s a (cs.map (getC s)) ∧ ∀ i, i < 8 * cs.length → (s.mem (a + BitVec.ofNat 64 i)).isSome = true := by
  induction cs with
  | nil =>
    intro s s' a h
    cases h
    exact ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | cons c cs ih =>
    intro s s' a h
    unfold storeC at h
    rw [hx c (.head _)] at h
    split at h
    · rename_i hm
      obtain ⟨h1, h2⟩ := ih (fun c' hc => hx c' (.tail _ hc)) _ _ _ h
      rw [getC_write] at h1
      refine ⟨by rw [List.map_cons, putAll_cons]; exact h1, fun i hi => ?_⟩
      rcases Nat.lt_or_ge i 8 with h8 | h8
      · exact mapped_get s _ a hm i h8
      · have h3 := write_mapped hm (h2 (i - 8) (by simp only [List.length_cons] at hi; omega))
        rwa [add_off, show MemWidth.x.bytes + (i - 8) = i by show 8 + (i - 8) = i; omega] at h3
    · cases h

theorem putQ_twice (s : State) (r : Reg) (a b : BitVec 128) : putQ (putQ s r a) r b = putQ s r b := by
  unfold putQ
  congr 1
  funext i
  dsimp only
  split <;> rfl

theorem execVM_imm {s s' : State} {b : Bool} {cs : List Chunk} {rn : Reg} {off : BitVec 64} (h : execVM s ⟨b, cs, .imm rn off⟩ = some s') :
    (rn == Reg.sp && !isAligned (s.readGprSp rn .x) 16) = false ∧
      ((if b then storeC s (s.readGprSp rn .x + off) cs else loadC s (s.readGprSp rn .x + off) cs).map advance) = some s' := by
  unfold execVM VAddr.eval baseOf at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hs
    exact ⟨Bool.eq_false_iff.2 hs, h⟩

theorem vmAll_ok {s s' : State} {v : V} {m : VM} (h : vmAll v = some m) (he : execVM s m = some s') : execV s v = some s' := by
  unfold vmAll at h
  split at h
  · cases h
    exact he
  · rename_i rt rn off
    cases h
    obtain ⟨h1, h2⟩ := execVM_imm he
    rw [ite_eq_right Bool.false_ne_true] at h2
    unfold execV
    dsimp only
    rw [h1, ite_eq_right Bool.false_ne_true]
    simp only [VSz.chunks, loadC, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h2 ⊢
    obtain ⟨t, ⟨lo, h3, hi, h4, h5⟩, rfl⟩ := h2
    cases h5
    refine ⟨lo, h3, hi, h4, congrArg advance ?_⟩
    show _ = putQ (putQ s rt (lo.setWidth 128)) rt (hi ++ (vreg (putQ s rt (lo.setWidth 128)) rt).setWidth 64)
    rw [putQ_twice, show vreg (putQ s rt (lo.setWidth 128)) rt = lo.setWidth 128 from ite_eq_left rfl, low_up]
  · rename_i rs q rn off
    cases h
    obtain ⟨h1, h2⟩ := execVM_imm he
    rw [ite_eq_left rfl] at h2
    have hs (l : List Reg) : (∀ c, c ∈ (l.flatMap fun r => (if q then VSz.q else .d).chunks r) → c.mw = .x) ∧
        (l.flatMap fun r => (if q then VSz.q else .d).chunks r).map (getC s) = l.flatMap fun r => halves q (vreg s r) := by
      induction l with
      | nil => exact ⟨nofun, rfl⟩
      | cons r l ih =>
        rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ih.2]
        refine ⟨fun c hc => ?_, ?_⟩
        · rcases List.mem_append.1 hc with hc | hc
          · cases q <;> simp only [VSz.chunks, ite_true, ite_false, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hc
            · rw [hc]
            · rcases hc with rfl | rfl <;> rfl
          · exact ih.1 c hc
        · cases q <;> rfl
    obtain ⟨t, h3, h4⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨h5, h6⟩ := storeC_all _ (hs rs).1 _ _ _ h3
    unfold execV
    dsimp only
    rw [h1, ite_eq_right Bool.false_ne_true, ← (hs rs).2, List.length_map, ite_eq_left (mapped_ok s _ _ h6), ← h5, h4]
  · cases h

theorem vmOf_ok {st : St} {s s' : State} {v : V} {m : VM} (h : vmOf st v = some m) (he : execVM s m = some s') : execV s v = some s' := by
  unfold vmOf at h
  split at h
  · cases h
  · exact vmAll_ok h he

theorem vecJ_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st : St} {m : Mem} {s : State} {v : V} {pc : Nat}
    {w : BitVec 32} {k : St → Res} {p : Prog} (h : vecJ u.zone pc w st k v = .ok p) (hr : Rel u s0 ρ st m s rbase) :
    (∃ s', execV s v = some (advance s') ∧ s'.pc = s.pc ∧ Goes u s0 k ρ st m p s' rbase) ∨ NoneAt u ρ st.n m p := by
  unfold vecJ at h
  split at h
  · rename_i vm hv
    rcases vmI_ok hw h hr with ⟨s', h1, h2⟩ | h1
    · exact .inl ⟨s', vmOf_ok hv h1, h2⟩
    · exact .inr h1
  · rcases vecI_ok hw h hr with ⟨s', h1, h2, st', p', m', h3, h4, h5⟩ | h1
    · exact .inl ⟨s', h1, h2, st', ρ, p', m', h3, h4, h5⟩
    · exact .inr h1

end A64Run

import A64Run.MemI

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

theorem mw_bytes (w : Width) : (mwOf w).bytes = bytesOf w := by cases w <;> rfl

theorem mw_width (w : Width) : (mwOf w).toWidth = w := by cases w <;> rfl

theorem bytes_pos (w : Width) : 0 < bytesOf w ∧ bytesOf w ≤ 8 := by cases w <;> decide

def Frame (u : Fn) (s0 : State) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → InStack s0.sp u.sig.depth (a + BitVec.ofNat 64 i)

theorem frame_at {u : Fn} {s0 : State} (hw : World u s0) {o n : Nat} (h : o + n ≤ u.sig.depth) :
    Frame u s0 (bot u s0 + BitVec.ofNat 64 o) n := by
  intro i hi
  rw [add_off]
  exact inStack hw (by omega)

theorem frame_mapped {rbase : Nat → BitVec 64} {u : Fn} {ρ : Env} {s0 : State} {st : St} {s : State} (hw : World u s0) (h : Core u ρ s0 st s rbase)
    {a : BitVec 64} {n : Nat} (hf : Frame u s0 a n) : checkMapped s a n = true :=
  mapped_ok s a n fun i hi => h.mapped _ (hw.stack _ (hf i hi))

theorem wr_out {m : Mem} {a : BitVec 64} {n : Nat} {v x : BitVec 64} (h : ∀ i, i < n → x ≠ a + BitVec.ofNat 64 i) :
    wr m a n v x = m x := by
  unfold wr
  rw [ite_eq_right]
  intro hlt
  exact h _ hlt (add_of_sub x a)

theorem at_ne {u : Fn} {s0 : State} {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) (h : i ≠ j) :
    bot u s0 + BitVec.ofNat 64 i ≠ bot u s0 + BitVec.ofNat 64 j := by
  intro c
  have h1 := depth_wrap (u := u) (s0 := s0) hi
  rw [c, depth_wrap hj] at h1
  exact h h1.symm

theorem apart_spec {a n b m i j : Nat} (h : apart a n b m = true) (hi : i < n) (hj : j < m) : a + i ≠ b + j := by
  unfold apart at h
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  omega

structure SameRest (s s' : State) : Prop where
  gpr : ∀ r, gpr s' r = gpr s r
  nzcv : s'.nzcv = s.nzcv
  vregs : s'.vregs = s.vregs
  sp : s'.sp = s.sp

theorem core_write {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st : St} {s s' : State} (h : Core u ρ s0 st s rbase)
    (hs : SameRest s s') {o n : Nat} {x : BitVec 64} (ho : o + n ≤ u.sig.depth)
    (hm : s'.mem = wr s.mem (bot u s0 + BitVec.ofNat 64 o) n x) (cells : List Cell)
    (hc : ∀ c, c ∈ cells → CellOk u ρ s0 s' c rbase) : Core u ρ s0 { st with cells := cells } s' rbase where
  regs := fun r hr => by rw [hs.gpr]; exact h.regs r hr
  fl := fun c g hk => by rw [hs.nzcv]; exact h.fl c g hk
  vec := h.vec.keep hs.vregs fun _ => ⟨rfl, id, fun _ => id⟩
  sp := by rw [hs.sp]; exact h.sp
  spLe := h.spLe
  cells := hc
  out := by
    intro a ha
    rw [hm, wr_out, h.out a ha]
    rintro i hi rfl
    exact ha (frame_at hw ho i hi)
  mapped := fun a ha => by rw [hm]; exact isSome_wr _ _ _ _ _ (h.mapped a ha)

theorem cell_keep {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {s s' : State} {c : Cell} (hc : CellOk u ρ s0 s c rbase)
    {o n : Nat} {x : BitVec 64} (ho : o + n ≤ u.sig.depth) (hm : s'.mem = wr s.mem (bot u s0 + BitVec.ofNat 64 o) n x)
    (ha : ∀ i j, i < n → j < c.wd.bytes → o + i ≠ c.off + j) : CellOk u ρ s0 s' c rbase := by
  obtain ⟨⟨v, h1, h2⟩, h3, h4⟩ := hc
  refine ⟨⟨v, h1, fun j hj => ?_⟩, h3, h4⟩
  have hd := hw.depthLt
  rw [hm, wr_out, h2 j hj]
  intro i hi
  rw [add_off]
  exact at_ne (by omega) (by omega) (fun e => ha i j hi hj e.symm)

theorem rvOf_ok {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase) (r : Reg)
    (w : Width) : RVok ρ s0 bt (rvOf st r w) (s.readGpr r w) rbase := by
  have hx : s.readGpr r .x = gpr s r.toNat := readGpr_eq s r .x
  have hlo : (s.readGpr r .w).setWidth 32 = (gpr s r.toNat).setWidth 32 := by
    rw [readGpr_eq]
    exact of64_zx .w _
  unfold rvOf
  split
  · rename_i h31
    subst h31
    cases w
    · rfl
    · exact ⟨rfl, rfl⟩
  · rename_i h31
    have hv := (hr r.toNat (toNat_lt h31)).1
    cases hg : getR st.regs r.toNat with
    | full e =>
      rw [hg] at hv
      cases w
      · exact hlo.trans hv.2
      · show s.readGpr r .x = _ ∧ _
        rw [hx]
        exact hv
    | low e =>
      rw [hg] at hv
      cases w
      · exact hlo.trans hv
      · trivial
    | init k =>
      rw [hg] at hv
      cases w
      · trivial
      · exact hx.trans hv
    | frame k =>
      rw [hg] at hv
      cases w
      · trivial
      · exact hx.trans hv
    | ptr k p e =>
      rw [hg] at hv
      cases w
      · trivial
      · exact hx.trans hv
    | page i => cases w <;> trivial
    | roPage _ _ _ => cases w <;> trivial
    | ro _ _ => cases w <;> trivial
    | gpage _ _ => cases w <;> trivial
    | quad _ _ => cases w <;> trivial
    | spot _ =>
      rw [hg] at hv
      cases w
      · trivial
      · exact hx.trans hv
    | junk => cases w <;> trivial

theorem rvE_ok {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {w : Width} {rv : RV} {e : E} {x : BitVec 64}
    (h : rvE w rv = some e) (hv : RVok ρ s0 bt rv x rbase) : of64 w x = e.ev ρ w := by
  cases rv with
  | full e' =>
    cases h
    cases w
    · exact hv.2
    · exact hv.1
  | low e' =>
    cases w
    · cases h; exact hv
    · cases h
  | _ => cases h

theorem byteOf_zx (w : Width) (x : BitVec 64) (i : Nat) (h : i < bytesOf w) : byteOf (zx w (of64 w x)) i = byteOf x i := by
  cases w
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have h : i < 4 := h
    rw [getLsbD_byteOf _ _ _ hj, getLsbD_byteOf _ _ _ hj]
    show ((x.setWidth 32).setWidth 64).getLsbD _ = _
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, decide_eq_true (by omega : 8 * i + j < 64),
      decide_eq_true (by omega : 8 * i + j < 32), Bool.true_and, Bool.true_and]
  · rfl

theorem zoneOff {u : Fn} {s0 : State} {o : Nat} (h : u.lo ≤ o) :
    bot u s0 + BitVec.ofNat 64 u.lo + BitVec.ofNat 64 (o - u.lo) = bot u s0 + BitVec.ofNat 64 o := by
  rw [add_off, show u.lo + (o - u.lo) = o by omega]

theorem fromLo_eq (b lo : Nat) : BitVec.ofNat 64 lo + BitVec.ofNat 64 (fromLo b lo) = BitVec.ofNat 64 b := by
  unfold fromLo
  apply BitVec.eq_of_toNat_eq
  split <;> simp only [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

theorem dynOff (ρ : Env) (b lo : Nat) (i : E) (d : BitVec 64) :
    d + BitVec.ofNat 64 lo + ev64 ρ (E.trim (.bin .add (.lit (fromLo b lo)) i)) =
      d + BitVec.ofNat 64 b + ev64 ρ i := by
  have h1 : ev64 ρ (E.trim (.bin .add (.lit (fromLo b lo)) i)) = BitVec.ofNat 64 (fromLo b lo) + ev64 ρ i := trim_ev ρ _ .x
  rw [h1, ← BitVec.add_assoc, BitVec.add_assoc d, fromLo_eq]

theorem zone_write {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st : St} {m m' : Mem} {s s' : State} {w : MemWidth}
    {off v : BitVec 64} {x : BitVec w.toWidth.bits} (hr : Rel u s0 ρ st m s rbase) (hs : SameRest s s')
    (hst : stM u.size m off w x = some m') (hx : of64 w.toWidth v = x)
    (hm : s'.mem = wr s.mem (bot u s0 + BitVec.ofNat 64 u.lo + off) w.bytes v) :
    Rel u s0 ρ st m' s' rbase ∧ Frame u s0 (bot u s0 + BitVec.ofNat 64 u.lo + off) w.bytes := by
  obtain ⟨h1, h2⟩ := stM_wr w u.size m m' off x hst
  have hz := hw.zoneLe
  have hd := hw.depthLt
  have hb := mwb_le w
  have hoff : off = BitVec.ofNat 64 off.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have heff : bot u s0 + BitVec.ofNat 64 u.lo + off = bot u s0 + BitVec.ofNat 64 (u.lo + off.toNat) := by
    rw [hoff, add_off, ← hoff]
  have hle : u.lo + off.toNat + w.bytes ≤ u.sig.depth := by omega
  refine ⟨⟨fun ρ' hρ => ?_, ?_⟩, by rw [heff]; exact frame_at hw hle⟩
  · have hcore := hr.core ρ' hρ
    rw [heff] at hm
    refine core_write hw hcore hs hle hm st.cells fun c hc => ?_
    have hck := hcore.cells c hc
    refine cell_keep hw hck hle hm fun i j hi hj e => ?_
    exact apart_spec hck.2.2 hj (show off.toNat + i < u.size by omega) (by omega)
  · intro o b ho
    rw [h2] at ho
    unfold wr at ho
    split at ho
    · rename_i hlt
      have ho' := add_of_sub o off
      generalize (o - off).toNat = d at hlt ho ho'
      cases ho
      subst ho'
      refine ⟨?_, ?_⟩
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · rw [hm, ← BitVec.add_assoc]
        unfold wr
        rw [sub_self_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left hlt, ← hx, byteOf_zx w.toWidth v d (Nat.lt_of_lt_of_le hlt (mwb_pos w).2)]
    · rename_i hlt
      obtain ⟨h3, h4⟩ := hr.zone o b ho
      refine ⟨h3, ?_⟩
      rw [hm, ← h4]
      unfold wr
      rw [ite_eq_right]
      rw [show bot u s0 + BitVec.ofNat 64 u.lo + o - (bot u s0 + BitVec.ofNat 64 u.lo + off) = o - off by
        rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg o off]
        generalize bot u s0 + BitVec.ofNat 64 u.lo = q
        rw [BitVec.sub_eq_add_neg, BitVec.add_comm q o, BitVec.add_assoc, ← BitVec.add_assoc q, ← BitVec.sub_eq_add_neg q q,
          BitVec.sub_self, BitVec.zero_add]]
      exact hlt

theorem same_writeMem (s : State) (mw : MemWidth) (a v : BitVec 64) : SameRest s (writeMem s mw a v) := by
  obtain ⟨_, h2, h3, h4⟩ := writeMem_rest s mw a v
  refine ⟨h4, h3, ?_, h2⟩
  cases mw <;> simp [writeMem, State.writeU8, State.writeU16, State.writeU32, State.writeU64, State.writeByte]

theorem putCell_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st : St} {m : Mem} {s : State} {w : MemWidth}
    {a : Where} {rv : RV} {k : St → Res} {bad : Stop} {p : Prog} {x eff : BitVec 64}
    (h : putCell u.zone st w a rv k bad = .ok p) (hr : Rel u s0 ρ st m s rbase)
    (hv : ∀ ρ', Agree st.n ρ' ρ → RVok ρ' s0 (bot u s0) rv x rbase)
    (heff : ∀ ρ', Agree st.n ρ' ρ → eff = whereA u s0 ρ' a) :
    (∃ st' p' m', k st' = .ok p' ∧ Rel u s0 ρ st' m' (writeMem s w eff x) rbase ∧ Frame u s0 eff w.bytes ∧
      st'.n = st.n ∧ ∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = p'.run C F st'.n ρ m') ∨
    ((∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = none) ∧ u.size ≠ 0) := by
  have hrr := Agree.refl st.n ρ
  have hmem := writeMem_all s w eff x
  have hsame := same_writeMem s w eff x
  have store (off : E) (e : E) (hoff : eff = bot u s0 + BitVec.ofNat 64 u.lo + ev64 ρ off)
      (he : rvE w.toWidth rv = some e) (hz : u.size ≠ 0) (h : (k st).map (storeAt w u.size off e) = .ok p) :
      (∃ st' p' m', k st' = .ok p' ∧ Rel u s0 ρ st' m' (writeMem s w eff x) rbase ∧ Frame u s0 eff w.bytes ∧
        st'.n = st.n ∧ ∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = p'.run C F st'.n ρ m') ∨
      ((∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = none) ∧ u.size ≠ 0) := by
    obtain ⟨q, hq, rfl⟩ := map_ok h
    cases hs : stM u.size m (off.ev ρ .x) w (e.ev ρ w.toWidth) with
    | none =>
      right
      refine ⟨fun C F => ?_, hz⟩
      rw [run_storeAt, hs]
      rfl
    | some m' =>
      left
      have hmem := hmem.trans (congrArg (fun a => wr s.mem a w.bytes x) hoff)
      obtain ⟨h1, h2⟩ := zone_write hw hr hsame hs (rvE_ok he (hv ρ hrr)) hmem
      refine ⟨st, q, m', hq, h1, by rw [hoff]; exact h2, rfl, fun C F => ?_⟩
      rw [run_storeAt, hs]
      rfl
  unfold putCell at h
  split at h
  · rename_i o
    have heff' : eff = bot u s0 + BitVec.ofNat 64 o := heff ρ hrr
    split at h
    · rename_i hap
      split at h
      · rename_i hle
        left
        have hle : o + w.bytes ≤ u.sig.depth := hle
        have hmem := hmem.trans (congrArg (fun a => wr s.mem a w.bytes x) heff')
        refine ⟨_, p, m, h, ⟨fun ρ' hρ => ?_, ?_⟩, by rw [heff']; exact frame_at hw hle, rfl, fun _ _ => rfl⟩
        · have hcore := hr.core ρ' hρ
          refine core_write hw hcore hsame hle hmem _ fun c hc => ?_
          rw [List.mem_cons] at hc
          rcases hc with rfl | hc
          · refine ⟨⟨x, hv ρ' hρ, fun i hi => ?_⟩, hle, hap⟩
            have hi : i < w.bytes := hi
            have := mwb_le w
            rw [hmem, ← add_off]
            unfold wr
            rw [sub_self_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left hi]
          · rw [List.mem_filter] at hc
            exact cell_keep hw (hcore.cells c hc.1) hle hmem fun i j hi hj => apart_spec hc.2 hi hj
        · intro o' b ho
          obtain ⟨h1, h2⟩ := hr.zone o' b ho
          refine ⟨h1, ?_⟩
          rw [hmem, wr_out, h2]
          intro i hi e
          have hz := hw.zoneLe
          have hd := hw.depthLt
          have h3 : o' = BitVec.ofNat 64 o'.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
          rw [h3, add_off, add_off] at e
          exact at_ne (by omega) (by omega) (fun e' => apart_spec (show apart o w.bytes u.lo u.size = true from hap) hi h1 e') e.symm
      · cases h
    · split at h
      · rename_i e he
        split at h
        · rename_i hz
          refine store (.lit (o - u.lo)) e ?_ he hz.2 h
          rw [heff']
          exact (zoneOff hz.1).symm
        · cases h
      · cases h
  · rename_i b i
    split at h
    · rename_i e he
      split at h
      · rename_i hz
        refine store (E.trim (.bin .add (.lit (fromLo b u.lo)) i)) e ?_ he hz h
        rw [heff ρ hrr]
        exact (dynOff ρ b u.lo i _).symm
      · cases h
    · cases h

theorem cell_low {rbase : Nat → BitVec 64} {u : Fn} {ρ : Env} {s0 s : State} {c : Cell} (h : CellOk u ρ s0 s c rbase) {o : Nat} (w : MemWidth)
    (hl : c.off ≤ o) (hr : o + w.bytes ≤ c.off + c.wd.bytes) :
    ∃ v : BitVec 64, RVok ρ s0 (bot u s0) c.rv v rbase ∧
      readMem s w (bot u s0 + BitVec.ofNat 64 o) = some (lowN w.bytes (v >>> (8 * (o - c.off)))) := by
  obtain ⟨⟨v, h1, h2⟩, _, _⟩ := h
  refine ⟨v, h1, readMem_low s w _ _ fun i hi => ?_⟩
  rw [add_off, byteOf_shr, ← h2 (o - c.off + i) (by omega)]
  congr 3
  omega

theorem cell_read {rbase : Nat → BitVec 64} {u : Fn} {ρ : Env} {s0 s : State} {o : Nat} {rv : RV} (h : CellOk u ρ s0 s ⟨o, .x, rv⟩ rbase) :
    ∃ v : BitVec 64, RVok ρ s0 (bot u s0) rv v rbase ∧ readMem s .x (bot u s0 + BitVec.ofNat 64 o) = some v := by
  obtain ⟨⟨v, h1, h2⟩, _, _⟩ := h
  exact ⟨v, h1, read64 s _ v fun i hi => by rw [add_off]; exact h2 i hi⟩

theorem zone_read {u : Fn} {s0 : State} {m : Mem} {s : State} (h : ZoneOk u s0 m s) {w : MemWidth} {off : BitVec 64}
    {v : BitVec w.toWidth.bits} (hl : ldM m off w = some v) :
    readMem s w (bot u s0 + BitVec.ofNat 64 u.lo + off) = some (zx w.toWidth v) :=
  ldM_shift w m s _ off v hl fun x b hx => (h x b hx).2

theorem findCell_mem {o : Nat} {w : MemWidth} {cs : List Cell} {v : RV} (h : findCell o w cs = some v) :
    ⟨o, w, v⟩ ∈ cs := by
  induction cs with
  | nil => cases h
  | cons c t ih =>
    unfold findCell at h
    split at h
    · rename_i hc
      cases h
      obtain ⟨rfl, rfl⟩ := hc
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem coverCell_mem {o n : Nat} {cs : List Cell} {c : Cell} (h : coverCell o n cs = some c) :
    c ∈ cs ∧ c.off ≤ o ∧ o + n ≤ c.off + c.wd.bytes := by
  induction cs with
  | nil => cases h
  | cons d t ih =>
    unfold coverCell at h
    split at h
    · rename_i hc
      cases h
      exact ⟨List.mem_cons_self, hc⟩
    · obtain ⟨h1, h2⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

theorem trimE_ok {ρ : Env} {w : MemWidth} (hw : w ≠ .x) {e : E} {x : BitVec 64} (h : x.setWidth 32 = e.ev ρ .w) :
    lowN w.bytes x = zx .w ((trimE w e).ev ρ .w) := by
  have key (n : Nat) (hn : 0 + n ≤ 4) := lowN_and32 x _ h 0 n hn
  simp only [Nat.mul_zero, BitVec.ushiftRight_zero] at key
  cases w with
  | b => exact key 1 (by decide)
  | h => exact key 2 (by decide)
  | w => show zx .w (x.setWidth 32) = _; rw [h]; rfl
  | x => exact absurd rfl hw

theorem cutCell_ok {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {rt : Reg} {w : MemWidth} (hw : w ≠ .x) {d : Nat} {rv : RV} {v : VI} {x : BitVec 64}
    (h : cutCell rt w d rv = some v) (hv : RVok ρ s0 bt rv x rbase) :
    v.rd = rt ∧ v.fl = .keep ∧ lowN w.bytes (x >>> (8 * d)) = zx v.w (v.r.ev ρ v.w) := by
  unfold cutCell at h
  split at h
  · rename_i e
    split at h
    · rename_i h0
      cases h
      subst h0
      exact ⟨rfl, rfl, (congrArg (lowN w.bytes) (show x >>> 0 = x by simp)).trans (trimE_ok hw hv.2)⟩
    · cases h
      refine ⟨rfl, rfl, ?_⟩
      rw [lowN_and, hv.1]
      rfl
  · rename_i e
    split at h
    · rename_i h0
      cases h
      subst h0
      exact ⟨rfl, rfl, (congrArg (lowN w.bytes) (show x >>> 0 = x by simp)).trans (trimE_ok hw hv)⟩
    · split at h
      · rename_i hle
        cases h
        exact ⟨rfl, rfl, lowN_and32 x _ hv d _ hle⟩
      · cases h
  · cases h

theorem lowN_mask (w : MemWidth) (x : BitVec 64) : State.maskWidth w.toWidth (lowN w.bytes x) = lowN w.bytes x := by
  have key (n : Nat) (hn : n ≤ 4) : State.maskWidth .w (lowN n x) = lowN n x := by
    rw [maskWidth_eq]
    show ((lowN n x).setWidth 32).setWidth 64 = _
    unfold lowN
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h : i < 8 * n
    · simp [h, show i < 32 by omega, hi]
    · simp [h]
  cases w with
  | b => exact key 1 (by decide)
  | h => exact key 2 (by decide)
  | w => exact key 4 (by decide)
  | x => rfl

theorem write_eq (s : State) (rt : Reg) (w w' : Width) (v : BitVec 64) (h : State.maskWidth w v = v) (h' : State.maskWidth w' v = v) :
    s.writeGpr rt w v = s.writeGpr rt w' v := by
  rw [← write_mask s rt w, ← write_mask s rt w', h, h']
  unfold State.writeGpr
  rw [maskWidth_eq, maskWidth_eq] at *
  rw [h, h']

theorem joinCell_ok {rbase : Nat → BitVec 64} {u : Fn} {ρ : Env} {s0 : State} {st : St} {s : State} {o : Nat} {rt : Reg} {v : VI} (h : joinCell rt o st.cells = some v)
    (hc : Core u ρ s0 st s rbase) : v.rd = rt ∧ v.w = .x ∧ v.fl = .keep ∧
      readMem s .x (bot u s0 + BitVec.ofNat 64 o) = some (zx v.w (v.r.ev ρ v.w)) := by
  have half {o : Nat} {e : E} (he : (findCell o .w st.cells).bind valOf = some e) :
      ∃ x : BitVec 64, x.setWidth 32 = e.ev ρ .w ∧ ∀ i, i < 4 → s.mem (bot u s0 + BitVec.ofNat 64 (o + i)) = some (byteOf x i) := by
    rw [Option.bind_eq_some_iff] at he
    obtain ⟨rv, h1, h2⟩ := he
    obtain ⟨⟨x, h3, h4⟩, _, _⟩ := hc.cells _ (findCell_mem h1)
    refine ⟨x, ?_, h4⟩
    cases rv with
    | full e' => cases h2; exact h3.2
    | low e' => cases h2; exact h3
    | _ => cases h2
  unfold joinCell at h
  split at h
  · rename_i a b ha hb
    cases h
    refine ⟨rfl, rfl, rfl, ?_⟩
    obtain ⟨x, hx, hx'⟩ := half ha
    obtain ⟨y, hy, hy'⟩ := half hb
    have r1 := read32 s (bot u s0 + BitVec.ofNat 64 o) x fun i hi => by rw [add_off]; exact hx' i hi
    have r2 := read32 s (bot u s0 + BitVec.ofNat 64 o + 4#64) y fun i hi => by
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, add_off, add_off, ← Nat.add_assoc]; exact hy' i hi
    show s.readU64 _ = _
    unfold State.readU64
    rw [r1, r2, hx, hy]
    show some _ = some (E.ev ρ (.bin .or a.mkLow (.shi .lsl b.mkLow 32)) .x)
    show some _ = some (a.mkLow.ev ρ .x ||| (b.mkLow.ev ρ .x) <<< 32)
    rw [mkLow_ev, mkLow_ev, BitVec.or_comm]
    rfl
  · cases h

theorem var_ev {ρ : Env} {n : Nat} {w : Width} {x : BitVec w.bits} (h : ρ n = Val.mk w x) :
    zx w x = (E.var w n).ev ρ .x ∧ (zx w x).setWidth 32 = (E.var w n).ev ρ .w := by
  have hv : x = (E.var w n).ev ρ w := by
    cases w <;> simp only [E.ev, h, Val.mk, Val.at32, Val.at64, of32, of64]
  refine atom_ev ?_ x hv
  cases w <;> simp [E.atom]

theorem reg_write {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} {ρ : Env} {st : St} {s : State} {rt : Reg} {w : Width} {v : BitVec 64} {rv : RV}
    (h : Core u ρ s0 st s rbase) (hv : RVok ρ s0 (bot u s0) rv (State.maskWidth w v) rbase) (n : Nat) :
    Core u ρ s0 { st with n := n, regs := putR st.regs rt.toNat rv } (s.writeGpr rt w v) rbase := by
  refine h.of_same ?_ ?_ (h.vec.put (write_vregs _ _ _ _) _ _) ?_ h.spLe (write_mem _ _ _ _) rfl
  · exact regs_put h.regs (fun _ => hv) (fun k => gpr_write s rt w v k)
  · intro c g hk
    rw [write_nzcv]
    exact h.fl c g hk
  · rw [write_sp]
    exact h.sp

theorem getCell_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} {ρ : Env} {st : St} {m : Mem} {s : State} {w : MemWidth}
    {a : Where} {rt : Reg} {k : St → Res} {bad : Stop} {p : Prog} {eff : BitVec 64}
    (h : getCell u.zone st w a rt k bad = .ok p) (hr : Rel u s0 ρ st m s rbase)
    (heff : ∀ ρ', Agree st.n ρ' ρ → eff = whereA u s0 ρ' a) :
    (∃ v st' ρ' p', readMem s w eff = some v ∧ k st' = .ok p' ∧ Rel u s0 ρ' st' m (s.writeGpr rt w.toWidth v) rbase ∧ (Agree st.n ρ' ρ ∧ st.n ≤ st'.n) ∧
      ∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = p'.run C F st'.n ρ' m) ∨
    ((∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = none) ∧ u.size ≠ 0) := by
  have hrr := Agree.refl st.n ρ
  have load (off : E) (hoff : eff = bot u s0 + BitVec.ofNat 64 u.lo + ev64 ρ off) (hz : u.size ≠ 0)
      (h : (k (fromZone st w.toWidth rt)).map (loadAt w off) = .ok p) :
      (∃ v st' ρ' p', readMem s w eff = some v ∧ k st' = .ok p' ∧ Rel u s0 ρ' st' m (s.writeGpr rt w.toWidth v) rbase ∧ (Agree st.n ρ' ρ ∧ st.n ≤ st'.n) ∧
        ∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = p'.run C F st'.n ρ' m) ∨
      ((∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = none) ∧ u.size ≠ 0) := by
    obtain ⟨q, hq, rfl⟩ := map_ok h
    cases hs : ldM m (off.ev ρ .x) w with
    | none =>
      right
      refine ⟨fun C F => ?_, hz⟩
      rw [run_loadAt, hs]
      rfl
    | some v =>
      left
      refine ⟨zx w.toWidth v, _, ρ.set st.n (Val.mk w.toWidth v), q, ?_, hq, ⟨fun ρ' hρ => ?_, ?_⟩, ⟨Agree.put _ _ _, Nat.le_succ _⟩, fun C F => ?_⟩
      · rw [hoff]
        exact zone_read hr.zone hs
      · obtain ⟨h1, h2⟩ := Agree.set hρ
        refine reg_write (hr.core ρ' h1) ?_ _
        rw [mask_zx]
        exact var_ev h2
      · exact hr.zone.of_mem (write_mem _ _ _ _)
      · rw [run_loadAt, hs]
        rfl
  unfold getCell at h
  split at h
  · rename_i o
    have heff' : eff = bot u s0 + BitVec.ofNat 64 o := heff ρ hrr
    split at h
    · have fin (V : BitVec 64) (v : VI) (h' : commit st v k = .ok p) (hd : v.rd = rt) (hf : v.fl = .keep)
          (h2 : readMem s w eff = some V) (hm : State.maskWidth w.toWidth V = V)
          (hv : ∀ ρ', Agree st.n ρ' ρ → V = zx v.w (v.r.ev ρ' v.w)) :
          ∃ v st' ρ' p', readMem s w eff = some v ∧ k st' = .ok p' ∧ Rel u s0 ρ' st' m (s.writeGpr rt w.toWidth v) rbase ∧ (Agree st.n ρ' ρ ∧ st.n ≤ st'.n) ∧
            ∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = p'.run C F st'.n ρ' m := by
        obtain ⟨rd, vw, r, fl⟩ := v
        cases hd
        cases hf
        obtain ⟨st', ρ', p', h3, h4, h6, h5⟩ := commit_grow (s' := s.writeGpr rd w.toWidth V) h' hr fun ρ' hρ => by
          have hv' := hv ρ' hρ
          refine ⟨s.nzcv, ?_, rfl⟩
          have hm' : State.maskWidth vw V = V := by
            rw [hv']
            exact mask_zx _ _
          rw [write_eq s rd w.toWidth vw V hm hm']
          exact wrt_keep s rd vw _ _ _ (hm'.trans hv')
        exact ⟨V, st', ρ', p', h2, h3, h4, h6, fun C F => h5 C F m⟩
      split at h
      · rename_i c hf
        obtain ⟨hin, hl, hle⟩ := coverCell_mem hf
        obtain ⟨x, h1, h2⟩ := cell_low ((hr.core ρ hrr).cells _ hin) w hl hle
        rw [← heff'] at h2
        have hsame : ∀ ρ', Agree st.n ρ' ρ → ∃ x', RVok ρ' s0 (bot u s0) c.rv x' rbase ∧
            lowN w.bytes (x' >>> (8 * (o - c.off))) = lowN w.bytes (x >>> (8 * (o - c.off))) := by
          intro ρ' hρ
          obtain ⟨x', h1', h2'⟩ := cell_low ((hr.core ρ' hρ).cells _ hin) w hl hle
          rw [← heff'] at h2'
          exact ⟨x', h1', Option.some.inj (h2'.symm.trans h2)⟩
        unfold readCell at h
        split at h
        · rename_i hx
          subst hx
          left
          have h0 : o - c.off = 0 := by
            have := mwb_le c.wd
            have : o + 8 ≤ c.off + c.wd.bytes := hle
            omega
          have full (y : BitVec 64) : lowN MemWidth.x.bytes (y >>> (8 * (o - c.off))) = y := by
            rw [h0]
            show (((y >>> 0).setWidth 64).setWidth 64) = y
            simp
          refine ⟨x, _, ρ, p, by rw [h2, full], h, ⟨fun ρ' hρ => ?_, hr.zone.of_mem (write_mem _ _ _ _)⟩, ⟨Agree.refl _ _, Nat.le_refl _⟩, fun _ _ => rfl⟩
          obtain ⟨x', h1', h3⟩ := hsame ρ' hρ
          rw [full, full] at h3
          subst h3
          exact reg_write (hr.core ρ' hρ) h1' st.n
        · rename_i hx
          split at h
          · rename_i v hv
            left
            obtain ⟨h3, h4, _⟩ := cutCell_ok hx hv h1
            refine fin _ v h h3 h4 h2 (lowN_mask w _) fun ρ' hρ => ?_
            obtain ⟨x', h1', h5⟩ := hsame ρ' hρ
            rw [← h5]
            exact (cutCell_ok hx hv h1').2.2
          · cases h
      · clear load
        cases w with
        | b => cases h
        | h => cases h
        | w => cases h
        | x =>
          cases hv : joinCell rt o st.cells with
          | none => rw [hv] at h; cases h
          | some v =>
          rw [hv] at h
          left
          obtain ⟨h3, h4, h5, h6⟩ := joinCell_ok hv (hr.core ρ hrr)
          rw [← heff'] at h6
          refine fin _ v h h3 h5 h6 rfl fun ρ' hρ => ?_
          have h7 := (joinCell_ok hv (hr.core ρ' hρ)).2.2.2
          rw [← heff'] at h7
          exact Option.some.inj (h6.symm.trans h7)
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

end A64Run

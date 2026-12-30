import A64Run.Forms

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

def evS {n : Nat} (a : BitVec n) (r s : Nat) : BitVec n :=
  (a <<< (n - 1 - s)).sshiftRight (signShift n r s)

theorem evS_bits {n : Nat} (a : BitVec n) (r s i : Nat) (hr : r < n) (hs : s < n) (hi : i < n) :
    (evS a r s).getLsbD i =
      if i < topLen n r s then
        (if r ≤ s then decide (i + r ≤ s) && a.getLsbD (i + r)
          else decide (n - r ≤ i ∧ i ≤ n - r + s) && a.getLsbD (i - (n - r)))
      else a.getLsbD s := by
  have hm : (a <<< (n - 1 - s)).msb = a.getLsbD s := by
    rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft, show n - 1 - (n - 1 - s) = s by omega,
      decide_eq_true (show n - 1 < n by omega), decide_eq_false (show ¬ n - 1 < n - 1 - s by omega)]
    rfl
  unfold evS
  rw [BitVec.getLsbD_sshiftRight, hm, BitVec.getLsbD_shiftLeft, decide_eq_false (show ¬ n ≤ i by omega)]
  unfold topLen signShift
  by_cases h : r ≤ s
  · simp only [h, ite_true, Bool.not_false, Bool.true_and]
    by_cases h1 : i < s - r + 1
    · rw [ite_eq_left h1, ite_eq_left (show n - 1 - s + r + i < n by omega), decide_eq_true (show n - 1 - s + r + i < n by omega),
        decide_eq_false (show ¬ n - 1 - s + r + i < n - 1 - s by omega), decide_eq_true (show i + r ≤ s by omega),
        show n - 1 - s + r + i - (n - 1 - s) = i + r by omega]
      rfl
    · rw [ite_eq_right h1, ite_eq_right (show ¬ n - 1 - s + r + i < n by omega)]
  · simp only [h, ite_false, Bool.not_false, Bool.true_and]
    by_cases h1 : i < n - r + s + 1
    · rw [ite_eq_left h1, ite_eq_left (show r - s - 1 + i < n by omega), decide_eq_true (show r - s - 1 + i < n by omega),
        Bool.true_and]
      by_cases h2 : n - r ≤ i
      · rw [decide_eq_false (show ¬ r - s - 1 + i < n - 1 - s by omega), decide_eq_true (show n - r ≤ i ∧ i ≤ n - r + s by omega),
          show r - s - 1 + i - (n - 1 - s) = i - (n - r) by omega]
        rfl
      · rw [decide_eq_true (show r - s - 1 + i < n - 1 - s by omega), decide_eq_false (show ¬ (n - r ≤ i ∧ i ≤ n - r + s) by omega)]
        rfl
    · rw [ite_eq_right h1, ite_eq_right (show ¬ r - s - 1 + i < n by omega)]

theorem evS_low (a b : BitVec 64) (r s : Nat) (hr : r < 64) (hs : s < 32)
    (h : ∀ i, i < 32 → a.getLsbD i = b.getLsbD i) : evS a r s = evS b r s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [evS_bits a r s i hr (by omega) hi, evS_bits b r s i hr (by omega) hi, h s hs]
  split
  · split
    · by_cases h1 : i + r ≤ s
      · rw [h (i + r) (by omega)]
      · rw [decide_eq_false h1, Bool.false_and, Bool.false_and]
    · by_cases h1 : 64 - r ≤ i ∧ i ≤ 64 - r + s
      · rw [h (i - (64 - r)) (by omega)]
      · rw [decide_eq_false h1, Bool.false_and, Bool.false_and]
  · rfl

def allBits (n : Nat) (b : Bool) : BitVec n := if b = true then BitVec.allOnes n else 0#n

theorem allBits_bit (n : Nat) (b : Bool) (i : Nat) (hi : i < n) : (allBits n b).getLsbD i = b := by
  cases b
  · simp [allBits]
  · simp [allBits, hi]

theorem sbfm_val {n : Nat} (a : BitVec n) (r s : Nat) (hr : r < n) (hs : s < n) :
    ((allBits n (a.getLsbD s) &&& ~~~(BitVec.ofNat n (2 ^ topLen n r s - 1))) |||
      (rorr a r &&& BitVec.ofNat n (bfMask n r s))) = evS a r s := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, bf_bits a r s i hr hs hi, evS_bits a r s i hr hs hi, BitVec.getLsbD_and, allBits_bit _ _ _ hi,
    BitVec.getLsbD_not, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_and, Bool.true_and]
  by_cases h : i < topLen n r s
  · rw [decide_eq_true h, ite_eq_left h, Bool.not_true, Bool.and_false, Bool.false_or]
  · rw [decide_eq_false h, ite_eq_right h, Bool.not_false, Bool.and_true]
    unfold topLen at h
    split at h
    · rename_i h1
      rw [ite_eq_left h1, decide_eq_false (show ¬ i + r ≤ s by omega), Bool.false_and, Bool.or_false]
    · rename_i h1
      rw [ite_eq_right h1, decide_eq_false (show ¬ (n - r ≤ i ∧ i ≤ n - r + s) by omega), Bool.false_and, Bool.or_false]

theorem someShift_ev (ρ : Env) (w : Width) (o : ShiftKind) (e : E) (k : Nat) :
    (someShift o e k).ev ρ w = if k = 0 then e.ev ρ w else evShi o (e.ev ρ w) k := by
  unfold someShift
  split <;> rfl

theorem sbfmE_ev (ρ : Env) (w : Width) (e : E) (r s : Nat) : (sbfmE w e r s).ev ρ w = evS (e.ev ρ w) r s := by
  unfold sbfmE evS
  rw [someShift_ev, someShift_ev]
  split <;> split <;> simp [evShi, *]

theorem sxwE_ev (ρ : Env) (e : E) (r : Nat) (hr : r < 64) (src : BitVec 64) (h : of64 .w src = e.ev ρ .w) :
    (sxwE e r).ev ρ .x = evS src r 31 := by
  have hb (i : Nat) (hi : i < 32) : (e.ev ρ .w).getLsbD i = src.getLsbD i := by
    rw [← h]
    show (src.setWidth 32).getLsbD i = _
    rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and]
  have hx (i : Nat) (hi : i < 64) : ((e.ev ρ .w).signExtend 64).getLsbD i = if i < 32 then src.getLsbD i else src.getLsbD 31 := by
    rw [BitVec.getLsbD_signExtend, decide_eq_true hi, Bool.true_and]
    by_cases h1 : i < 32
    · rw [ite_eq_left h1]
      exact (ite_eq_left h1).trans (hb i h1)
    · rw [ite_eq_right h1]
      refine (ite_eq_right h1).trans ?_
      rw [BitVec.msb_eq_getLsbD_last]
      exact hb 31 (by decide)
  have hsx : (E.sx e).ev ρ .x = (e.ev ρ .w).signExtend 64 := rfl
  refine BitVec.eq_of_getLsbD_eq (w := 64) fun i hi => ?_
  rw [evS_bits src r 31 i hr (by decide) hi]
  unfold sxwE topLen
  split
  · rename_i h1
    have e1 : ((someShift .asr (.sx e) r).ev ρ .x) = ((e.ev ρ .w).signExtend 64).sshiftRight r := by
      rw [someShift_ev, hsx]
      by_cases h2 : r = 0
      · subst h2
        exact (ite_eq_left rfl).trans (BitVec.sshiftRight_zero ..).symm
      · exact ite_eq_right h2
    rw [e1, BitVec.getLsbD_sshiftRight, decide_eq_false (show ¬ 64 ≤ i by omega), Bool.not_false, Bool.true_and]
    simp only [show r ≤ 31 by omega, ite_true]
    by_cases h2 : i < 31 - r + 1
    · rw [ite_eq_left h2, ite_eq_left (show r + i < 64 by omega), hx _ (by omega), ite_eq_left (show r + i < 32 by omega),
        decide_eq_true (show i + r ≤ 31 by omega), Bool.true_and, Nat.add_comm]
    · rw [ite_eq_right h2]
      split
      · rw [hx _ (by omega), ite_eq_right (show ¬ r + i < 32 by omega)]
      · rw [BitVec.msb_eq_getLsbD_last, hx _ (by decide)]
        rfl
  · rename_i h1
    have e1 : ((someShift .lsl (.sx e) (64 - r)).ev ρ .x) = ((e.ev ρ .w).signExtend 64) <<< (64 - r) := by
      rw [someShift_ev, hsx]
      exact ite_eq_right (show ¬ 64 - r = 0 by omega)
    rw [e1, BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and]
    simp only [show ¬ r ≤ 31 by omega, ite_false]
    by_cases h2 : 64 - r ≤ i
    · rw [decide_eq_false (show ¬ i < 64 - r by omega), Bool.not_false, Bool.true_and, hx _ (by omega)]
      by_cases h3 : i < 64 - r + 31 + 1
      · rw [ite_eq_left h3, ite_eq_left (show i - (64 - r) < 32 by omega), decide_eq_true (show 64 - r ≤ i ∧ i ≤ 64 - r + 31 by omega),
          Bool.true_and]
      · rw [ite_eq_right h3, ite_eq_right (show ¬ i - (64 - r) < 32 by omega)]
    · rw [decide_eq_true (show i < 64 - r by omega), ite_eq_left (show i < 64 - r + 31 + 1 by omega),
        decide_eq_false (show ¬ (64 - r ≤ i ∧ i ≤ 64 - r + 31) by omega)]
      rfl

theorem fieldMask_eq (n r s : Nat) : fieldMask n r s = bfMask n r s := rfl

theorem masks_inv {w : Width} {r s : Nat} {m t : BitVec 64} (h : masksOk w r s m t = true) :
    r < w.bits ∧ s < w.bits ∧ of64 w (m &&& t) = BitVec.ofNat w.bits (bfMask w.bits r s) ∧
      of64 w t = BitVec.ofNat w.bits (2 ^ topLen w.bits r s - 1) := by
  simp only [masksOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [← of64_lit, ← fieldMask_eq, ← h3, maskWidth_eq, of64_zx]
  · rw [← of64_lit, ← h4, maskWidth_eq, of64_zx]

theorem ror_eq (w : Width) (a : BitVec w.bits) (r : Nat) : applyShift w .ror (zx w a) r = zx w (rorr a r) := by
  rw [shift_eq]
  rfl

def srcBit (w : Width) (src : BitVec 64) (s : Nat) : Bool :=
  match w with
  | .w => (src.setWidth 32).getLsbD s
  | .x => src.getLsbD s

theorem top_eq (w : Width) (src : BitVec 64) (s : Nat) :
    of64 w (if srcBit w src s = true then State.maskWidth w (~~~0#64) else 0#64) = allBits w.bits ((of64 w src).getLsbD s) := by
  have h : srcBit w src s = (of64 w src).getLsbD s := by cases w <;> rfl
  rw [h]
  generalize (of64 w src).getLsbD s = b
  cases w <;> cases b <;> rfl

theorem sbfm_exec {w : Width} {r s : Nat} {m t : BitVec 64} (h : masksOk w r s m t = true) (src : BitVec 64)
    (hs : src = zx w (of64 w src)) :
    of64 w ((((if srcBit w src s = true then State.maskWidth w (~~~0#64) else 0#64) &&& ~~~t) |||
        (((0#64 &&& ~~~m) ||| (applyShift w .ror src r &&& m)) &&& t))) = evS (of64 w src) r s := by
  obtain ⟨h1, h2, h3, h4⟩ := masks_inv h
  have hr : of64 w (applyShift w .ror src r) = rorr (of64 w src) r := by
    conv => lhs; rw [hs]
    rw [ror_eq, of64_zx]
  rw [BitVec.zero_and, BitVec.zero_or, BitVec.and_assoc, of64_or, of64_and, of64_and, of64_not, top_eq, hr, h3, h4,
    sbfm_val _ _ _ h1 h2]

theorem mix_eq (d m t x : BitVec 64) :
    ((d &&& ~~~t) ||| (((d &&& ~~~m) ||| (x &&& m)) &&& t)) = (d &&& ~~~(m &&& t)) ||| (x &&& (m &&& t)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases d.getLsbD i <;> cases m.getLsbD i <;> cases t.getLsbD i <;> cases x.getLsbD i <;> rfl

theorem and_low (x y k : BitVec 64) (hk : k.toNat < 2 ^ 32) (h : ∀ i, i < 32 → x.getLsbD i = y.getLsbD i) :
    x &&& k = y &&& k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_and]
  by_cases h5 : i < 32
  · rw [h i h5]
  · have h6 : k.getLsbD i = false := by
      have := getLsbD_big (n := 64) k.toNat hk i (by omega)
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
    rw [h6, Bool.and_false, Bool.and_false]

theorem extr_val {n N : Nat} (hN : N = n + n) (a b : BitVec n) (k : Nat) (hk : k < n) :
    ((((a.setWidth N) <<< n) ||| b.setWidth N) >>> k).setWidth n = if k = 0 then b else (b >>> k) ||| (a <<< (n - k)) := by
  subst hN
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_setWidth, decide_eq_true hi, Bool.true_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, decide_eq_true (show k + i < n + n by omega),
    Bool.true_and, Bool.true_and]
  by_cases h0 : k = 0
  · subst h0
    rw [ite_eq_left rfl, Nat.zero_add, decide_eq_true hi]
    simp
  · rw [ite_eq_right h0, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, decide_eq_true hi, Bool.true_and]
    by_cases h1 : k + i < n
    · rw [decide_eq_true h1, decide_eq_true (show i < n - k by omega)]
      simp
    · rw [decide_eq_false h1, decide_eq_false (show ¬ i < n - k by omega), BitVec.getLsbD_of_ge b (k + i) (by omega),
        decide_eq_true (show k + i - n < n + n by omega), show k + i - n = i - (n - k) by omega]
      simp

theorem extr_eq (w : Width) (a b : BitVec w.bits) (l : Nat) :
    evalExtr w (zx w a) (zx w b) l = zx w (if l % w.bits = 0 then b else (b >>> (l % w.bits)) ||| (a <<< (w.bits - l % w.bits))) := by
  cases w
  · show State.maskWidth .w (((((zx .w a).setWidth 32).setWidth 64 <<< 32) ||| ((zx .w b).setWidth 32).setWidth 64) >>> (l % 32)) = _
    rw [show (zx .w a).setWidth 32 = a from of64_zx .w a, show (zx .w b).setWidth 32 = b from of64_zx .w b, maskWidth_eq]
    exact congrArg (zx .w) (extr_val (n := 32) (N := 64) rfl a b (l % 32) (Nat.mod_lt _ (by decide)))
  · exact extr_val (n := 64) (N := 128) rfl a b (l % 64) (Nat.mod_lt _ (by decide))

theorem extrE_ev (ρ : Env) (w : Width) (same : Bool) (a b : E) (k : Nat) (h : same = true → a.ev ρ w = b.ev ρ w) :
    (extrE w same a b k).ev ρ w =
      if k = 0 then b.ev ρ w else (b.ev ρ w >>> k) ||| (a.ev ρ w <<< (w.bits - k)) := by
  unfold extrE
  split
  · rfl
  · split
    · rename_i h1
      rw [h h1]
      rfl
    · rfl

theorem mask_twice (w : Width) (y : BitVec 64) : State.maskWidth w (State.maskWidth w y) = zx w (of64 w y) := by
  rw [maskWidth_eq, maskWidth_eq, of64_zx]

def ofSI (v : Reg × Width × E) : VI := ⟨v.1, v.2.1, .val v.2.2, .keep⟩

theorem read_zx (s : State) (r : Reg) (w : Width) : s.readGpr r w = zx w (of64 w (s.readGpr r w)) := by
  rw [readGpr_eq, of64_zx]

theorem read_w (s : State) (r : Reg) : of64 .w (s.readGpr r .x) = of64 .w (s.readGpr r .w) := by
  rw [readGpr_eq, readGpr_eq, of64_zx]
  rfl

theorem signI_bitfield {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    {op : BitfieldOp} {w : Width} {rd rn : Reg} {n : BitVec 1} {immr imms : BitVec 6} {v : Reg × Width × E}
    (h : signI (rdE st) (lowE st) ubfmE (.bitfield op w rd rn n immr imms) = some v) :
    ValOk ρ s (.bitfield op w rd rn n immr imms) (ofSI v) := by
  simp only [signI] at h
  split at h
  · cases h
  · rename_i hc
    split at h
    · cases h
    · rename_i m t hm
      split at h
      · rename_i hk
        obtain ⟨k1, k2, k3, k4⟩ := masks_inv hk
        cases op with
        | ubfm => cases h
        | sbfm =>
          have hx := sbfm_exec hk (s.readGpr rn w) (read_zx s rn w)
          have run (raw : BitVec 32) : execInstr s raw (.bitfield .sbfm w rd rn n immr imms) =
              .next (advance (s.writeGpr rd w (State.maskWidth w (((if srcBit w (s.readGpr rn w) imms.toNat = true then
                State.maskWidth w (~~~0#64) else 0#64) &&& ~~~t) |||
                  (((0#64 &&& ~~~m) ||| (applyShift w .ror (s.readGpr rn w) immr.toNat &&& m)) &&& t))))) := by
            show (if (w == .w && (immr.getLsbD 5 || imms.getLsbD 5)) = true then _ else
              (match decodeBitMasks n imms immr false w with
                | none => _
                | some (wmask, tmask) => _)) = _
            rw [ite_eq_right hc, hm]
            rfl
          have fin (e : E) (he : e.ev ρ w = evS (of64 w (s.readGpr rn w)) immr.toNat imms.toNat) :
              ValOk ρ s (.bitfield .sbfm w rd rn n immr imms) ⟨rd, w, .val e, .keep⟩ := by
            refine valOk_keep _ run ?_
            rw [mask_twice, hx, ← he]
            rfl
          dsimp only at h
          split at h
          · rename_i hw
            obtain ⟨rfl, h31⟩ := hw
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨a, ha, rfl⟩ := h
            refine fin _ ?_
            rw [h31]
            refine sxwE_ev ρ a _ k1 _ ?_
            rw [show of64 .x (s.readGpr rn .x) = s.readGpr rn .x from rfl, read_w, rdE_ok hr ha, of64_zx]
          · simp only [Option.map_eq_some_iff] at h
            obtain ⟨a, ha, rfl⟩ := h
            refine fin _ ?_
            rw [sbfmE_ev]
            rcases lowE_ok hr ha with h1 | ⟨h1, h2, h3⟩
            · rw [h1, of64_zx]
            · subst h2
              simp only [decide_eq_true_eq] at h1
              exact (evS_low _ _ _ _ k1 h1 h3).symm
        | bfm =>
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
          obtain ⟨a, ha, b, hb, rfl⟩ := h
          have run (raw : BitVec 32) : execInstr s raw (.bitfield .bfm w rd rn n immr imms) =
              .next (advance (s.writeGpr rd w (State.maskWidth w ((s.readGpr rd w &&& ~~~t) |||
                (((s.readGpr rd w &&& ~~~m) ||| (applyShift w .ror (s.readGpr rn w) immr.toNat &&& m)) &&& t))))) := by
            show (if (w == .w && (immr.getLsbD 5 || imms.getLsbD 5)) = true then _ else
              (match decodeBitMasks n imms immr false w with
                | none => _
                | some (wmask, tmask) => _)) = _
            rw [ite_eq_right hc, hm]
          refine valOk_keep _ run ?_
          refine (mask_twice w _).trans (congrArg (zx w) ?_)
          show of64 w _ = (b.ev ρ w &&& BitVec.ofNat w.bits _) ||| (ubfmE w a immr.toNat imms.toNat).ev ρ w
          rw [mix_eq, of64_or, lit_mask, ubfmE_ev ρ w a _ _ k1 k2, ← k3]
          congr 1
          · rw [of64_and]
            rcases lowE_ok hr hb with h1 | ⟨h1, h2, h3⟩
            · rw [h1, of64_zx]
            · subst h2
              simp only [decide_eq_true_eq] at h1
              exact and_low _ _ _ h1 h3
          · have hq : of64 w (applyShift w .ror (s.readGpr rn w) immr.toNat) = rorr (of64 w (s.readGpr rn w)) immr.toNat := by
              conv => lhs; rw [read_zx s rn w]
              rw [ror_eq, of64_zx]
            rw [of64_and, hq]
            rcases lowE_ok hr ha with h1 | ⟨h1, h2, h3⟩
            · rw [h1, of64_zx]
            · subst h2
              simp only [decide_eq_true_eq] at h1
              rw [k3]
              exact bf_low _ _ _ _ k1 h1 h3
      · cases h

theorem shl_low (x y : BitVec 64) (k : Nat) (hk : 32 ≤ k) (h : ∀ i, i < 32 → x.getLsbD i = y.getLsbD i) : x <<< k = y <<< k := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
  by_cases h1 : i < k
  · rw [decide_eq_true h1, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_and]
  · rw [h (i - k) (by omega)]

theorem highE_inv {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    {d rn rm : Reg} {o : Bin} {k : BitVec 6} {v : Reg × Width × E} (h : highE d rn rm o k.toNat (rdE st) (lowE st) = some v) :
    ∃ a e, v = (d, .x, .bin o a e) ∧ s.readGpr rn .x = zx .x (a.ev ρ .x) ∧
      applyShift .x .lsl (s.readGpr rm .x) k.toNat = zx .x (e.ev ρ .x) := by
  unfold highE at h
  split at h
  · rename_i hk
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    refine ⟨a, _, rfl, rdE_ok hr ha, ?_⟩
    show (s.readGpr rm .x) <<< (k.toNat % 64) = (b.ev ρ .x) <<< k.toNat
    rw [Nat.mod_eq_of_lt k.isLt]
    rcases lowE_ok hr hb with h1 | ⟨_, _, h3⟩
    · rw [h1]; rfl
    · exact shl_low _ _ _ hk h3
  · cases h

theorem signI_ok {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    {i : Instr} {v : Reg × Width × E} (h : signI (rdE st) (lowE st) ubfmE i = some v) : ValOk ρ s i (ofSI v) := by
  cases i with
  | bitfield op w rd rn n immr imms => exact signI_bitfield hr h
  | smaddl rd rn rm ra =>
    simp only [signI, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
    refine valOk_keep _ (fun _ => rfl) ?_
    rw [rdE_ok hr ha, rdE_ok hr hb, rdE_ok hr hc]
    show zx .x (c.ev ρ .x) + ((of64 .w (zx .w (a.ev ρ .w))).signExtend 64) * ((of64 .w (zx .w (b.ev ρ .w))).signExtend 64) = _
    rw [of64_zx, of64_zx]
    rfl
  | smsubl rd rn rm ra =>
    simp only [signI, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, c, hc, rfl⟩ := h
    refine valOk_keep _ (fun _ => rfl) ?_
    rw [rdE_ok hr ha, rdE_ok hr hb, rdE_ok hr hc]
    show zx .x (c.ev ρ .x) - ((of64 .w (zx .w (a.ev ρ .w))).signExtend 64) * ((of64 .w (zx .w (b.ev ρ .w))).signExtend 64) = _
    rw [of64_zx, of64_zx]
    rfl
  | logicReg op w rd rn rm sh k =>
    cases w <;> cases sh <;> cases op <;> first | cases h | skip
    · obtain ⟨a, e, rfl, h1, h2⟩ := highE_inv hr h
      intro raw
      obtain ⟨nz, h3, h4⟩ := logic_ok (ρ := ρ) (s := s) .orr .x (s.readGpr rn .x) (applyShift .x .lsl (s.readGpr rm .x) k.toNat)
        (.bin .or a e) (by rw [h1, h2]; rfl) rd
      exact ⟨nz, Eq.trans rfl (congrArg StepOut.next h3), h4⟩
    · obtain ⟨a, e, rfl, h1, h2⟩ := highE_inv hr h
      intro raw
      obtain ⟨nz, h3, h4⟩ := logic_ok (ρ := ρ) (s := s) .eor .x (s.readGpr rn .x) (applyShift .x .lsl (s.readGpr rm .x) k.toNat)
        (.bin .xor a e) (by rw [h1, h2]; rfl) rd
      exact ⟨nz, Eq.trans rfl (congrArg StepOut.next h3), h4⟩
  | addSubReg op w rd rn rm sh k =>
    cases w <;> cases sh <;> cases op <;> first | cases h | skip
    · obtain ⟨a, e, rfl, h1, h2⟩ := highE_inv hr h
      intro raw
      obtain ⟨nz, h3, h4⟩ := addSub_ok (ρ := ρ) (s := s) .add .x _ _ a e h1 h2 rd
      exact ⟨nz, Eq.trans rfl (congrArg StepOut.next h3), h4⟩
    · obtain ⟨a, e, rfl, h1, h2⟩ := highE_inv hr h
      intro raw
      obtain ⟨nz, h3, h4⟩ := addSub_ok (ρ := ρ) (s := s) .sub .x _ _ a e h1 h2 rd
      exact ⟨nz, Eq.trans rfl (congrArg StepOut.next h3), h4⟩
  | extr w rd rn rm n imms =>
    simp only [signI, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, b, hb, rfl⟩ := h
    refine valOk_keep _ (fun _ => rfl) ?_
    rw [rdE_ok hr ha, rdE_ok hr hb, extr_eq, mask_zx]
    refine congrArg (zx w) (extrE_ev ρ w _ a b _ fun hs => ?_).symm
    rw [beq_iff_eq] at hs
    subst hs
    rw [ha] at hb
    cases hb
    rfl
  | _ => cases h

theorem valX_sound {rbase : Nat → BitVec 64} {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase)
    (hf : FlagsOk ρ st.fl s) {i : Instr} {v : VI} (h : valX st i = some v) : ValOk ρ s i v := by
  unfold valX at h
  split at h
  · rename_i hv
    cases h
    exact valF_sound hr hf hv
  · simp only [Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    exact signI_ok hr ha

end A64Run

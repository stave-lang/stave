import A64Leaf.A64Sound

set_option autoImplicit false

namespace A64Leaf

def emptyFixed : Ir.Fixed where
  fnAddr := fun _ => 0#64
  fnAt := fun _ => none
  strAddr := fun _ => 0#64
  staticAddr := fun _ => 0#64
  table := fun _ => 0#64
  pure := fun _ _ _ _ => 0
  trap := fun _ _ _ => none
  other := fun _ _ _ _ => 0

theorem opnd_val_eq (F : Ir.Fixed) (B : Ir.Tables) (env : Ir.Env) (v : Ir.Vid) :
    Ir.opnd F B env (.val v) = env.val v := rfl

theorem opnd_int_none_eq (F : Ir.Fixed) (B : Ir.Tables) (env : Ir.Env) (z : Int) :
    Ir.opnd F B env (.int z none) = .int z := rfl

theorem opnd_no_fixed (F1 F2 : Ir.Fixed) (B : Ir.Tables) (env : Ir.Env) (o : Ir.Opnd)
    (h : match o with | .val _ | .int _ _ => True | _ => False) :
    Ir.opnd F1 B env o = Ir.opnd F2 B env o := by
  cases o <;> simp_all [Ir.opnd]

private theorem bmod_eq_self_of_bounds (z : Int) (m : Nat) (hm : m = 2 * (m / 2)) (hpos : 0 < m / 2)
    (hlo : -(m / 2 : Int) ≤ z) (hhi : z < (m / 2 : Int)) :
    z.bmod m = z := by
  have hdiv : ((m : Int) + 1) / 2 = (m / 2 : Int) := by omega
  unfold Int.bmod
  by_cases hneg : z < 0
  · have hm1 : z % (m : Int) = z + m := by
      have hz : z = (z + m) + (-1) * (m : Int) := by omega
      calc z % (m : Int) = ((z + m) + (-1) * (m : Int)) % (m : Int) := by rw [← hz]
        _ = (z + m) % (m : Int) := Int.add_mul_emod_self_right _ _ _
        _ = z + m := Int.emod_eq_of_lt (by omega) (by omega)
    dsimp only
    rw [hm1, hdiv]
    split <;> omega
  · have hm1 : z % (m : Int) = z := Int.emod_eq_of_lt (by omega) (by omega)
    dsimp only
    rw [hm1, hdiv]
    split <;> omega

theorem ValRep_toInt_i32 (z : Int) (h : (Ir.IT.mk true 32).fits z = true) :
    ((BitVec.ofInt 64 z).setWidth 32).toInt = z := by
  unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, ite_true] at h
  have hlo : -2147483648 ≤ z := h.1
  have hhi : z ≤ 2147483647 := h.2
  have h1 : (BitVec.ofInt 64 z).setWidth 32 = BitVec.ofInt 32 z := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
    change (z % (2^64 : Int)).toNat % 2^32 = (z % (2^32 : Int)).toNat
    omega
  rw [h1, BitVec.toInt_ofInt]
  exact bmod_eq_self_of_bounds z (2^32) (by decide) (by decide) (by omega) (by omega)

theorem ValRep_toNat_u32 (z : Int) (h : (Ir.IT.mk false 32).fits z = true) :
    ((BitVec.ofInt 64 z).setWidth 32).toNat = z.toNat := by
  unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at h
  have hlo : 0 ≤ z := h.1
  have hhi : z ≤ 4294967295 := h.2
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  change (z % (2^64 : Int)).toNat % 2^32 = z.toNat
  omega

theorem ValRep_toInt_i64 (z : Int) (h : (Ir.IT.mk true 64).fits z = true) :
    (BitVec.ofInt 64 z).toInt = z := by
  unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, ite_true] at h
  have hlo : -(2^63 : Int) ≤ z := by simpa using h.1
  have hhi : z ≤ 2^63 - 1 := by simpa using h.2
  rw [BitVec.toInt_ofInt]
  exact bmod_eq_self_of_bounds z (2^64) (by decide) (by decide) (by omega) (by omega)

theorem ValRep_toNat_u64 (z : Int) (h : (Ir.IT.mk false 64).fits z = true) :
    (BitVec.ofInt 64 z).toNat = z.toNat := by
  unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at h
  have hlo : (0 : Int) ≤ z := by simpa using h.1
  have hhi : z ≤ 2^64 - 1 := by simpa using h.2
  rw [BitVec.toNat_ofInt]
  omega

theorem ValRep_isTrue_iff (T : Ir.Types) (t : Ir.Ty) (v : Ir.Val) (w : BitVec 64)
    (h : ValRep T t v w) : v.isTrue = (w != 0#64) := by
  unfold ValRep at h
  cases hk : T.key t <;> cases v <;> simp only [hk] at h
  · rename_i s bw z
    obtain ⟨hfit, rfl⟩ := h
    simp only [Ir.Val.isTrue, Ir.Val.toInt]
    unfold Ir.IT.fits at hfit
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit
    have hlow : (Ir.IT.mk s bw.bits).lo ≤ z := hfit.1
    have hhigh : z ≤ (Ir.IT.mk s bw.bits).hi := hfit.2
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne]
    constructor
    · intro hne heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofInt] at ht
      change (z % (2^64 : Int)).toNat = 0 at ht
      cases s <;> cases bw <;> simp only [Ir.IT.lo, Ir.IT.hi, Ir.IntW.bits, ite_true, Bool.false_eq_true, ite_false] at hlow hhigh <;> omega
    · intro hne hz
      subst hz; exact hne rfl
  · rename_i b; subst h; cases b <;> decide
  · rename_i z
    obtain ⟨h0, h32, rfl⟩ := h
    simp only [Ir.Val.isTrue, Ir.Val.toInt]
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne]
    constructor
    · intro hne heq
      have ht := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofInt] at ht
      change (z % (2^64 : Int)).toNat = 0 at ht
      omega
    · intro hne hz; subst hz; exact hne rfl
  · rename_i a
    obtain ⟨_, rfl⟩ := h
    simp only [Ir.Val.isTrue, Ir.Val.toInt]
    rw [Bool.eq_iff_iff]; simp only [bne_iff_ne]
    constructor
    · intro hne heq; exact hne (by simp [heq])
    · intro hne hz
      exact hne (BitVec.eq_of_toNat_eq (by change w.toNat = 0; omega))
  · rename_i a
    obtain ⟨_, rfl⟩ := h
    simp only [Ir.Val.isTrue, Ir.Val.toInt]
    rw [Bool.eq_iff_iff]; simp only [bne_iff_ne]
    constructor
    · intro hne heq; exact hne (by simp [heq])
    · intro hne hz
      exact hne (BitVec.eq_of_toNat_eq (by change w.toNat = 0; omega))
  all_goals exact h.elim

theorem ValRep_nonNeg (T : Ir.Types) (t : Ir.Ty) (v : Ir.Val) (w : BitVec 64)
    (h : ValRep T t v w)
    (hnn : match T.key t with | .int false bw => bw.bits < 64 | .bool | .char => True | _ => False) :
    0 ≤ w.toInt ∧ w.toInt = v.toInt := by
  unfold ValRep at h
  cases hk : T.key t <;> cases v <;> simp only [hk] at h hnn
  · rename_i s bw z
    cases s
    · obtain ⟨hfit, rfl⟩ := h
      unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at hfit
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at hfit
      have hbw : bw.bits < 64 := hnn
      have hlt63 : z < 2^63 := by
        cases bw <;> simp only [Ir.IntW.bits] at hbw hfit <;> omega
      have hti : (BitVec.ofInt 64 z).toInt = z := by
        rw [BitVec.toInt_ofInt]
        exact bmod_eq_self_of_bounds z (2^64) (by decide) (by decide) (by omega) (by omega)
      exact ⟨by omega, hti⟩
    · exact hnn.elim
  · rename_i b; subst h; cases b <;> decide
  · rename_i z
    obtain ⟨h0, h32, rfl⟩ := h
    have hti : (BitVec.ofInt 64 z).toInt = z := by
      rw [BitVec.toInt_ofInt]
      exact bmod_eq_self_of_bounds z (2^64) (by decide) (by decide) (by omega) (by omega)
    exact ⟨by omega, hti⟩
  all_goals first | exact h.elim | exact hnn.elim

theorem poke_some_mem_byte (m : Ir.Mem) (addr : BitVec 64) (b : UInt8) (a : BitVec 64) :
    (m.poke addr (some b)).byte a = if a = addr then some b else m.byte a := by
  unfold Ir.Mem.poke Ir.Mem.byte
  dsimp only
  rw [Ir.Bytes.getElem?_insert]
  by_cases h : a = addr
  · subst h; simp
  · have hn : addr.toNat ≠ a.toNat := fun he => h (BitVec.eq_of_toNat_eq he.symm)
    simp [h, hn]

theorem poke_preserves_live (m : Ir.Mem) (addr : BitVec 64) (c : Option UInt8) :
    (m.poke addr c).live = m.live := by
  cases c <;> rfl

theorem write_preserves_live (m : Ir.Mem) (addr : BitVec 64) (cs : Ir.Cells) :
    (m.write addr cs).live = m.live := by
  induction cs generalizing m addr with
  | nil => rfl
  | cons c cs ih => rw [Ir.Mem.write, ih, poke_preserves_live]

theorem write_byte_other (m : Ir.Mem) (addr : BitVec 64) (cs : Ir.Cells) (a : BitVec 64)
    (h : ∀ i : Nat, i < cs.length → a ≠ addr + BitVec.ofNat 64 i) :
    (m.write addr cs).byte a = m.byte a := by
  induction cs generalizing m addr with
  | nil => rfl
  | cons c cs ih =>
    rw [Ir.Mem.write]
    have hrest : ∀ i : Nat, i < cs.length → a ≠ (addr + 1) + BitVec.ofNat 64 i := by
      intro i hi
      have heq : (addr + 1) + BitVec.ofNat 64 i = addr + BitVec.ofNat 64 (i + 1) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [heq]
      exact h (i + 1) (Nat.succ_lt_succ hi)
    rw [ih _ _ hrest]
    have h0 : a ≠ addr := by simpa using h 0 (Nat.zero_lt_succ _)
    cases c with
    | none =>
      unfold Ir.Mem.poke Ir.Mem.byte
      dsimp only
      rw [Ir.Bytes.getElem?_erase]
      have hn : addr.toNat ≠ a.toNat := fun he => h0 (BitVec.eq_of_toNat_eq he.symm)
      simp [hn]
    | some b =>
      rw [poke_some_mem_byte, ite_eq_right h0]

theorem span_disjoint_ne_addr {r : Ir.Region} {a : BitVec 64} {n : Nat}
    (hr : r.has a n = true) (hfitsR : r.base.toNat + r.size ≤ 2^64)
    (sp : Span) (hd : (regionSpan r).disjoint sp = true) (hfitsS : sp.fits64 = true)
    (j : Nat) (hj : j < n) (k : Nat) (hk : k < sp.size)
    (hh : sp.holes.apart sp.base.toNat (sp.base.toNat + k) 1 = true) :
    sp.base + BitVec.ofNat 64 k ≠ a + BitVec.ofNat 64 j := by
  unfold Ir.Region.has at hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
  unfold Span.disjoint regionSpan at hd
  unfold Span.fits64 at hfitsS
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hd hfitsS
  intro heq
  have htn := congrArg BitVec.toNat heq
  have h1 : (sp.base + BitVec.ofNat 64 k).toNat = sp.base.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h2 : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [h1, h2] at htn
  rcases hd with ((h0 | h0) | hle) | hle | hle <;> first | omega | exact Holes.within_not_apart hle (by omega) (by omega) hh

theorem region_apart_ne_addr {r1 r2 : Ir.Region} {a : BitVec 64} {n : Nat}
    (ha : r1.apart r2 = true) (hf1 : r1.base.toNat + r1.size ≤ 2^64) (hf2 : r2.base.toNat + r2.size ≤ 2^64)
    (hr1 : r1.has a n = true) (j : Nat) (hj : j < n) (k : Nat) (hk : k < r2.size) :
    r2.base + BitVec.ofNat 64 k ≠ a + BitVec.ofNat 64 j := by
  unfold Ir.Region.apart at ha
  unfold Ir.Region.has at hr1
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at ha hr1
  intro heq
  have htn := congrArg BitVec.toNat heq
  have h1 : (r2.base + BitVec.ofNat 64 k).toNat = r2.base.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have h2 : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [h1, h2] at htn
  rcases ha.2 with hle | hle <;> omega

theorem memAgree_preserves_frame_write (L : Layout) (c : Code) (m : Ir.Mem) (a : A64.State)
    (hLOk : L.Ok c) (hdisj : DisjointMem L m)
    (hMOk : m.Ok) (hAgree : MemAgree m a)
    (mw : A64.MemWidth) (addr val : BitVec 64)
    (hin : L.localsSpan.contains addr mw.bytes = true) :
    MemAgree m (A64.writeMem a mw addr val) := by
  intro r hr i hi
  have hrf := (hdisj r hr).1
  have hloc_le : L.frameMode.locals ≤ L.frameSpan.size := by
    have hfm := hLOk.2.2.2.2.2.2.2.2.2.2
    cases h : L.frameMode with
    | frameless => simp [FrameMode.locals]
    | leafFrame l hls =>
      rw [h] at hfm
      simp only [FrameMode.locals]
      omega
  unfold Span.contains Layout.localsSpan at hin
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
  have hno : ∀ j : Nat, j < mw.bytes → r.base + BitVec.ofNat 64 i ≠ addr + BitVec.ofNat 64 j := by
    intro j hj heq
    have htn := congrArg BitVec.toNat heq
    have h1 : (r.base + BitVec.ofNat 64 i).toNat = r.base.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := hMOk.fits r hr; omega
    have h2 : (addr + BitVec.ofNat 64 j).toNat = addr.toNat + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [h1, h2] at htn
    unfold Span.disjoint regionSpan at hrf
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hrf
    rcases hrf with ((h0 | h0) | hle) | hle | hle <;> first
      | omega
      | exact Holes.within_not_apart (y := addr.toNat + j) hle (by omega) (by omega) (Holes.apart_part hin.2.2 (by omega) (by omega))
  have heq := writeMem_mem_other a.mem mw addr val (r.base + BitVec.ofNat 64 i) hno
  dsimp only
  rw [writeMem_mem_eq, heq]
  exact hAgree r hr i hi

end A64Leaf

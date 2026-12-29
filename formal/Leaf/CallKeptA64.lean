import Leaf.CallSegA64
import Leaf.SlotA64

set_option autoImplicit false

namespace Leaf.A

open Ir (World Module Mem Val FnId Region)
open A64Leaf (Code Layout FrameMode DisjointMem readReg calleeSavedNoLr CodeMatchesText)
open A64Leaf.Agg (MemHolds)
open X64Leaf (CodeLoaded MemAgree)
open Leaf.X (Inside in_iff loaded_at loaded_of read_some overlap agree_byte)

structure Kept (P : Prog A64.Reg) (M : Module) (f : FnId) (m0 : Mem) (a0 : A64.State) (m : Mem) (a : A64.State) : Prop where
  mem : MemOk P (P.edge f a0.sp.toNat) m a.mem
  live : Fresh m0 a0.mem m
  slots : ∀ r ∈ m0.live, r.kind = .slot → r ∈ m.live
  maps : Maps m0 a0.mem a.mem
  kept : ∀ (x : BitVec 64) (b : BitVec 8), a0.mem x = some b → ¬ Below P (P.edge f a0.sp.toNat) x →
    (∀ r ∈ m0.live, r.has x 1 = false) → ¬ InOut P M f a0 x → a.mem x = some b
  sys : SysSame M a a0
  thread : m.thread = m0.thread

structure KeptSlots (P : Prog A64.Reg) (M : Module) (f : FnId) (rs : List Region) (m0 : Mem) (a0 : A64.State) (m : Mem)
    (a : A64.State) : Prop where
  shut : Kept P M f m0 a0 (m.close rs) a
  slots : Slots P (P.edge f a0.sp.toNat) rs m0 m a.mem

section Kept

variable {P : Prog A64.Reg} {M : Module} {f g : FnId} {args : List Val} {rs : List Region} {m0 m m' : Mem}
  {a0 a a' b b' : A64.State} {fm : FrameMode} {c : Code}

theorem Kept.start (E : Enter P M f args m0 a0) : Kept P M f m0 a0 m0 a0 :=
  ⟨E.mem, fun _ h => .inl h, fun _ h _ => h, fun _ b h _ => ⟨b, h⟩, fun _ _ h _ _ _ => h, fun _ => rfl, rfl⟩

theorem InFrame.toKept {sv : List (A64.Reg × Nat)} (F : InFrame P M f sv m0 a0 m a) : Kept P M f m0 a0 m a :=
  ⟨F.mem, F.live, F.slots, F.maps, F.kept, F.sys, F.thread⟩

theorem SlotFrame.toKept {sv : List (A64.Reg × Nat)} (F : SlotFrame P M f sv rs m0 a0 m a) : KeptSlots P M f rs m0 a0 m a :=
  ⟨F.shut.toKept, F.slots⟩

theorem KeptSlots.nil (K : Kept P M f m0 a0 m a) : KeptSlots P M f [] m0 a0 m a := ⟨by rw [close_none]; exact K, .nil K.mem⟩

theorem KeptSlots.bare (K : KeptSlots P M f [] m0 a0 m a) : Kept P M f m0 a0 m a := by
  have h := K.shut
  rwa [close_none] at h

theorem KeptSlots.call {v : Option Val} (F : KeptSlots P M f rs m0 a0 m a) (hhi : P.edge f a0.sp.toNat ≤ P.hi)
    (L : Leave P M g m a v m' a') (ho : (P.abi g).out = none) (hd : P.edge g a.sp.toNat ≤ P.edge f a0.sp.toNat) :
    KeptSlots P M f rs m0 a0 m' a' := by
  have S := F.slots.call hhi L.mem L.live L.slots
  have hfree : ∀ x : BitVec 64, (∀ r ∈ m0.live, r.has x 1 = false) → (∃ b : BitVec 8, a0.mem x = some b) → ∀ r ∈ m.live, r ∉ rs →
      r.has x 1 = false := by
    intro x hn hb r hr h3
    cases hz : r.has x 1 with
    | false => rfl
    | true =>
      obtain ⟨b, hb⟩ := hb
      rcases F.shut.live r (close_live.mpr ⟨hr, h3⟩) with h1 | h1
      · rw [hn r h1] at hz; cases hz
      · rcases h1 x (.inl hz) with h2 | ⟨q, hq, h2⟩
        · rw [hb] at h2; cases h2
        · rw [hn q hq] at h2; cases h2
  refine ⟨⟨S.shut, ?_, ?_, ?_, ?_, L.sys.trans F.shut.sys, L.thread.trans F.shut.thread⟩, S⟩
  · intro r hr
    obtain ⟨hr1, hr2⟩ := close_live.mp hr
    rcases F.slots.fresh L.mem.ok L.live L.slots hr1 hr2 with h1 | h1
    · exact F.shut.live r h1
    · refine .inr fun x hx => ?_
      rcases h1 x hx with h2 | ⟨q, hq, h2⟩
      · cases hc : a0.mem x with
        | none => exact .inl rfl
        | some b =>
          refine .inr (Classical.byContradiction fun hn => ?_)
          obtain ⟨c, hc'⟩ := F.shut.maps x b hc fun q hq => by
            cases hz : q.has x 1 with
            | false => rfl
            | true => exact absurd ⟨q, hq, hz⟩ hn
          rw [h2] at hc'
          cases hc'
      · rcases F.shut.live q hq with h3 | h3
        · exact .inr ⟨q, h3, h2⟩
        · exact h3 x (.inl h2)
  · intro r hr hk
    obtain ⟨h1, h2⟩ := close_live.mp (F.shut.slots r hr hk)
    exact close_live.mpr ⟨L.slots r h1 hk, h2⟩
  · intro x b hb hn
    by_cases h1 : ∃ r ∈ rs, r.has x 1 = true
    · obtain ⟨r, hr, h2⟩ := h1
      exact L.mem.live_mapped (S.held r hr).1 h2
    · obtain ⟨c, hc⟩ := F.shut.maps x b hb hn
      refine L.maps x c hc fun r hr => ?_
      by_cases h2 : r ∈ rs
      · cases hz : r.has x 1 with
        | false => rfl
        | true => exact absurd ⟨r, h2, hz⟩ h1
      · exact hfree x hn ⟨b, hb⟩ r hr h2
  · intro x b hb h1 h2 h3
    refine L.kept x b (F.shut.kept x b hb h1 h2 h3) (fun h4 => h1 ⟨h4.1, Nat.lt_of_lt_of_le h4.2 hd⟩) (fun r hr => ?_) (fun h4 => ?_)
    · by_cases h4 : r ∈ rs
      · cases hz : r.has x 1 with
        | false => rfl
        | true =>
          have h5 := has_one.mp hz
          have h6 := F.slots.inside r h4
          exact absurd ⟨by omega, by omega⟩ h1
      · exact hfree x h2 ⟨b, hb⟩ r hr h4
    · obtain ⟨r, hr, _⟩ := h4
      rw [ho] at hr
      cases hr

theorem close_at {s own t : Nat} {g' : X64.MemFn} (hP : P.Ok) (ho : P.lo + own + 16 ≤ s + P.guard)
    (hm : MemOk P t m a.mem) (hs : ∀ x, ¬ Lack P s own x → a.mem x = g' x) :
    Cut P.InGuard (Lack P s own) a { a with mem := g' } := by
  have hl := hP.low
  refine ⟨_, rfl, hm.guard, hs, fun x hx => ?_, fun x i hi hx => ?_⟩
  · unfold Lack at hx; unfold Prog.InGuard; omega
  · unfold Lack at hx
    unfold Prog.InGuard
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hx
    have := x.isLt
    omega

abbrev lay (M : Module) (P : Prog A64.Reg) (f : FnId) (fm : FrameMode) (m0 : Mem) (a0 : A64.State) : Layout :=
  layoutOf (P.body f) a0.sp fm m0.thread M.tab.target

theorem solid_has {x : BitVec 64} {th : BitVec 64} {t : String} (hs : fm.totalSize ≤ a0.sp.toNat)
    (h : (layoutOf c a0.sp fm th t).frameSpan.solid.contains x 1 = true) : a0.sp.toNat ≤ x.toNat + fm.totalSize ∧ x.toNat < a0.sp.toNat := by
  have hb : (a0.sp - BitVec.ofNat 64 fm.totalSize).toNat = a0.sp.toNat - fm.totalSize := Leaf.X.sub_toNat hs
  unfold layoutOf A64Leaf.Span.solid A64Leaf.Span.contains at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, _⟩ := h
  omega

theorem span_has {x : BitVec 64} {th : BitVec 64} {t : String} (hs : fm.totalSize ≤ a0.sp.toNat)
    (h : (layoutOf c a0.sp fm th t).frameSpan.contains x 1 = true) : a0.sp.toNat ≤ x.toNat + fm.totalSize ∧ x.toNat < a0.sp.toNat :=
  solid_has hs (A64Leaf.Span.contains_solid h)

theorem frame_byte {th x : BitVec 64} {t : String} (hs : fm.totalSize ≤ a0.sp.toNat) (H : A64Leaf.FrameMapped (layoutOf c a0.sp fm th t) b)
    (h : a0.sp.toNat ≤ x.toNat + fm.totalSize ∧ x.toNat < a0.sp.toNat) : ∃ d : BitVec 8, b.mem x = some d := by
  have hb : (a0.sp - BitVec.ofNat 64 fm.totalSize).toNat = a0.sp.toNat - fm.totalSize := Leaf.X.sub_toNat hs
  obtain ⟨d, h2⟩ := H (x.toNat - (a0.sp.toNat - fm.totalSize)) (by show _ < fm.totalSize; omega)
  have e : (layoutOf c a0.sp fm th t).frameSpan.base + BitVec.ofNat 64 (x.toNat - (a0.sp.toNat - fm.totalSize)) = x := by
    show a0.sp - BitVec.ofNat 64 fm.totalSize + _ = x
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hb]
    have := x.isLt
    omega
  rw [e] at h2
  exact ⟨d, h2⟩

theorem seg_code {O : BitVec 64 → Prop} (hP : P.Ok) (hhi : P.edge f a0.sp.toNat ≤ P.hi)
    (ho : P.lo + fm.totalSize + 16 ≤ a0.sp.toNat + P.guard) (K : Kept P M f m0 a0 m a)
    (h1 : Cut P.InGuard (Lack P a0.sp.toNat fm.totalSize) a a') (F : Keeps m m')
    (far : ∀ (p : BitVec 64) (b : BitVec 8), a'.mem p = some b → (lay M P f fm m0 a0).frameSpan.contains p 1 = false →
      (∀ r ∈ m.live, r.has p 1 = false) → ¬ O p → b'.mem p = some b)
    (hO : ∀ x, O x → P.code.inBounds x 1 = false) (H : MemAgree m' b'.mem)
    (h2 : Cut P.InGuard (Lack P a0.sp.toNat fm.totalSize) b b') :
    (∀ (x : BitVec 64) (d : BitVec 8), a.mem x = some d → ¬ Below P (P.edge f a0.sp.toNat) x →
      (∀ r ∈ m.live, r.has x 1 = false) → ¬ O x → b.mem x = some d) ∧ MemAgree m' b.mem ∧ CodeLoaded P.code b.mem := by
  have hh := hP.hi
  have hgl := hP.low
  have hfit := hP.fits
  have hap := hP.apart
  have ht : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have hos : fm.totalSize ≤ a0.sp.toNat := by omega
  obtain ⟨_, _, _, _, _, e4⟩ := cut_facts h1
  obtain ⟨_, _, _, e5, e3, e6⟩ := cut_facts h2
  have hB : ∀ x : BitVec 64, ¬ Below P (P.edge f a0.sp.toNat) x →
      (lay M P f fm m0 a0).frameSpan.contains x 1 = false ∧ ¬ Lack P a0.sp.toNat fm.totalSize x := by
    intro x hx
    unfold Below at hx
    refine ⟨Bool.eq_false_iff.mpr fun h => ?_, by unfold Lack; omega⟩
    have := span_has hos h
    omega
  have hfar : ∀ (x : BitVec 64) (d : BitVec 8), a.mem x = some d → ¬ Below P (P.edge f a0.sp.toNat) x →
      (∀ r ∈ m.live, r.has x 1 = false) → ¬ O x → b.mem x = some d := by
    intro x d h3 h4 h5 h0
    obtain ⟨h6, h7⟩ := hB x h4
    rw [e6 x h7]
    exact far x d (by rw [← e4 x h7]; exact h3) h6 h5 h0
  have hagree : MemAgree m' b.mem := by
    intro r hr i hi
    have hr0 : r ∈ m.live := F.live ▸ hr
    have h3 := (K.mem.off r hr0 _ (has_byte K.mem.ok hr0 hi)).1
    dsimp only
    rw [e6 _ (hB _ h3).2]
    exact H r hr i hi
  refine ⟨hfar, hagree, loaded_of hfit fun x hx => ?_⟩
  have h3 := (in_iff hfit).mp hx
  have h4 : ¬ Below P (P.edge f a0.sp.toNat) x := by unfold Below; omega
  obtain ⟨d, h5⟩ := read_some hx
  by_cases h6 : ∃ r ∈ m.live, r.has x 1 = true
  · obtain ⟨r, hr, h7⟩ := h6
    have hk : r.kind = .text := by
      cases hk : r.kind with
      | text => rfl
      | _ =>
        have h8 := (K.mem.off r hr x h7).2 (by rw [hk]; exact fun e => by cases e)
        rw [hx] at h8
        cases h8
    have h8 := has_one.mp h7
    have e : r.base + BitVec.ofNat 64 (x.toNat - r.base.toNat) = x := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := x.isLt
      omega
    have h9 := K.mem.text r hr hk (x.toNat - r.base.toNat) (by omega)
    have h10 := (hagree r (F.live ▸ hr) (x.toNat - r.base.toNat) (by omega)).2
    dsimp only at h9 h10
    rw [e] at h9 h10
    have h11 := h9 hx
    rw [h5] at h11
    rw [h10 (UInt8.ofNat d.toNat) (by rw [F.text r hr hk x h7, h11]; rfl), h5, A64Leaf.u8ToBv_ofNat]
  · rw [h5]
    exact hfar x d (by rw [loaded_at K.mem.code hx, h5]) h4 (fun r hr => Bool.eq_false_iff.mpr fun h => h6 ⟨r, hr, h⟩)
      fun h => by rw [hO x h] at hx; cases hx

theorem Kept.seg_but {O : BitVec 64 → Prop} (hP : P.Ok) (hhi : P.edge f a0.sp.toNat ≤ P.hi)
    (ho : P.lo + fm.totalSize + 16 ≤ a0.sp.toNat + P.guard) (K : Kept P M f m0 a0 m a)
    (h1 : Cut P.InGuard (Lack P a0.sp.toNat fm.totalSize) a a') (F : Keeps m m')
    (far : ∀ (p : BitVec 64) (b : BitVec 8), a'.mem p = some b → (lay M P f fm m0 a0).frameSpan.contains p 1 = false →
      (∀ r ∈ m.live, r.has p 1 = false) → ¬ O p → b'.mem p = some b)
    (hO : ∀ x, O x → P.code.inBounds x 1 = false ∧ (∃ d : BitVec 8, b'.mem x = some d) ∧ InOut P M f a0 x)
    (H : MemHolds (lay M P f fm m0 a0) (P.body f) m' b') (h2 : Cut P.InGuard (Lack P a0.sp.toNat fm.totalSize) b b')
    (hblk : Block M m0 a0) : Kept P M f m0 a0 m' b := by
  have hh := hP.hi
  have hgl := hP.low
  have ht : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have hos : fm.totalSize ≤ a0.sp.toNat := by omega
  obtain ⟨hfar, hagree, hcode⟩ := seg_code hP hhi ho K h1 F far (fun x hx => (hO x hx).1) H.agree h2
  obtain ⟨_, _, _, _, _, e4⟩ := cut_facts h1
  obtain ⟨_, _, _, e5, e3, e6⟩ := cut_facts h2
  have hmap : ∀ x : BitVec 64, P.lo ≤ x.toNat → (∃ d : BitVec 8, a.mem x = some d) → ∃ d : BitVec 8, b.mem x = some d := by
    intro x h3 h4
    have h5 : ¬ Lack P a0.sp.toNat fm.totalSize x := by unfold Lack; omega
    by_cases h6 : ∃ r ∈ m.live, r.has x 1 = true
    · obtain ⟨r, hr, h7⟩ := h6
      exact agree_byte hagree (F.live ▸ hr) h7
    have h6 : ∀ r ∈ m.live, r.has x 1 = false := fun r hr => Bool.eq_false_iff.mpr fun h => h6 ⟨r, hr, h⟩
    rw [e6 x h5]
    by_cases h7 : (lay M P f fm m0 a0).frameSpan.contains x 1 = true
    · exact frame_byte hos H.frame (span_has hos h7)
    · by_cases h8 : O x
      · exact (hO x h8).2.1
      · obtain ⟨d, h4⟩ := h4
        exact ⟨d, far x d (by rw [← e4 x h5]; exact h4) (Bool.eq_false_iff.mpr h7) h6 h8⟩
  refine ⟨⟨H.ok, hcode, fun r hr hk i hi hin => ?_, hagree, fun x h3 h4 => hmap x h3 (K.mem.stack x h3 h4), e3,
    fun r hr => K.mem.off r (F.live ▸ hr), fun r hr => K.mem.bare r (F.live ▸ hr)⟩, fun r hr => K.live r (F.live ▸ hr),
    fun r hr hk => F.live ▸ K.slots r hr hk, fun x d h3 h4 => ?_, fun x d h3 h4 h5 h6 => ?_, ?_, H.disjoint.thread.trans lay_home⟩
  · have hr0 : r ∈ m.live := F.live ▸ hr
    rw [F.text r hr0 hk _ (has_byte K.mem.ok hr0 hi)]
    exact K.mem.text r hr0 hk i hi hin
  · obtain ⟨d', h5⟩ := K.maps x d h3 h4
    by_cases h6 : P.lo ≤ x.toNat
    · exact hmap x h6 ⟨d', h5⟩
    · have h7 : ¬ Below P (P.edge f a0.sp.toNat) x := by
        intro h7
        rw [K.mem.guard x ⟨h7.1, by omega⟩] at h5
        cases h5
      by_cases h8 : ∃ r ∈ m.live, r.has x 1 = true
      · obtain ⟨r, hr, h9⟩ := h8
        exact agree_byte hagree (F.live ▸ hr) h9
      · by_cases h9 : O x
        · rw [e6 x (by unfold Lack; unfold Below at h7; omega)]
          exact (hO x h9).2.1
        · exact ⟨d', hfar x d' h5 h7 (fun r hr => Bool.eq_false_iff.mpr fun h => h8 ⟨r, hr, h⟩) h9⟩
  · refine hfar x d (K.kept x d h3 h4 h5 h6) h4 (fun r hr => ?_) fun h => h6 (hO x h).2.2
    cases hz : r.has x 1 with
    | false => rfl
    | true =>
      rcases K.live r hr with h7 | h7
      · rw [h5 r h7] at hz; cases hz
      · rcases h7 x (.inl hz) with h8 | ⟨q, hq, h8⟩
        · rw [h3] at h8; cases h8
        · rw [h5 q hq] at h8; cases h8
  · intro ht
    rw [e5]
    exact (H.frame.block (lay_x28 ht)).trans (hblk.sys ht).symm

theorem Kept.seg (hP : P.Ok) (hhi : P.edge f a0.sp.toNat ≤ P.hi) (ho : P.lo + fm.totalSize + 16 ≤ a0.sp.toNat + P.guard)
    (K : Kept P M f m0 a0 m a) (h1 : Cut P.InGuard (Lack P a0.sp.toNat fm.totalSize) a a')
    (F : Foot (lay M P f fm m0 a0) m a'.mem m' b'.mem) (H : MemHolds (lay M P f fm m0 a0) (P.body f) m' b')
    (h2 : Cut P.InGuard (Lack P a0.sp.toNat fm.totalSize) b b') (hblk : Block M m0 a0) : Kept P M f m0 a0 m' b :=
  Kept.seg_but (O := fun _ => False) hP hhi ho K h1 F.keeps (fun p b h3 h4 h5 _ => F.far p b h3 h4 h5) (fun _ h => h.elim) H h2 hblk

theorem holds_of (hP : P.Ok) (hhi : P.edge f a0.sp.toNat ≤ P.hi) (ho : P.lo + fm.totalSize + 16 ≤ a0.sp.toNat + P.guard)
    (hin : Inside (P.body f) P.code) (hm : MemOk P (P.edge f a0.sp.toNat) m a.mem) (hth : m.thread = m0.thread)
    (hsys : A64Leaf.inX28 M.tab.target = false → a'.sysregs .tpidr_el0 = m0.thread) (hs : ∀ x, ¬ Lack P a0.sp.toNat fm.totalSize x → a.mem x = a'.mem x)
    (hf : ∀ x, Lack P a0.sp.toNat fm.totalSize x → ∃ d : BitVec 8, a'.mem x = some d) :
    MemHolds (lay M P f fm m0 a0) (P.body f) m a' := by
  have hh := hP.hi
  have hgl := hP.low
  have hfit := hP.fits
  have hap := hP.apart
  have hi1 := hin.low
  have hi2 := hin.high
  have ht : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have hcf : (P.body f).base.toNat + (P.body f).size ≤ 2 ^ 64 := by omega
  have hz : ∀ s : A64Leaf.Span, s.disjoint ⟨0#64, 0, []⟩ = true := by
    intro s; unfold A64Leaf.Span.disjoint; simp
  have hb : (a0.sp - BitVec.ofNat 64 fm.totalSize).toNat = a0.sp.toNat - fm.totalSize := Leaf.X.sub_toNat (by omega)
  have hB : ∀ x : BitVec 64, a0.sp.toNat ≤ x.toNat + fm.totalSize → x.toNat < a0.sp.toNat → Below P (P.edge f a0.sp.toNat) x := by
    intro x h3 h4
    unfold Below
    omega
  have hC : ∀ x, (P.body f).inBounds x 1 = true → P.code.inBounds x 1 = true ∧ ¬ Lack P a0.sp.toNat fm.totalSize x := by
    intro x hx
    have h3 := (in_iff hcf).mp hx
    refine ⟨(in_iff hfit).mpr (by omega), ?_⟩
    unfold Lack
    omega
  refine ⟨hm.ok, ⟨hth.trans lay_home.symm, fun r hr => ?_⟩, ?_, ?_, ⟨?_, fun h => hsys (lay_linux h)⟩, ?_⟩
  · refine ⟨overlap (hm.ok.fits r hr) ?_ fun x hx h3 h4 => ?_, hz _, fun hk => overlap (hm.ok.fits r hr) hcf fun x hx h3 h4 => ?_⟩
    · show (a0.sp - BitVec.ofNat 64 fm.totalSize).toNat + fm.totalSize ≤ 2 ^ 64
      omega
    · have h3 : (a0.sp - BitVec.ofNat 64 fm.totalSize).toNat ≤ x.toNat := h3
      have h4 : x.toNat < (a0.sp - BitVec.ofNat 64 fm.totalSize).toNat + fm.totalSize := h4
      exact (hm.off r hr x hx).1 (hB x (by omega) (by omega))
    · have h5 := (hm.off r hr x hx).2 hk
      rw [(hC x ((in_iff hcf).mpr ⟨h3, h4⟩)).1] at h5
      cases h5
  · show CodeLoaded (P.body f) a'.mem
    refine loaded_of hcf fun x hx => ?_
    obtain ⟨h3, h4⟩ := hC x hx
    rw [← hs x h4, loaded_at hm.code h3, hin.same x hx]
  · intro r hr hk i hi x hx
    rw [hm.text r hr hk i hi (hC x hx).1, hin.same x hx]
  · intro i hi
    have hi : i < fm.totalSize := hi
    show ∃ b, a'.mem (a0.sp - BitVec.ofNat 64 fm.totalSize + BitVec.ofNat 64 i) = some b
    have h3 : (a0.sp - BitVec.ofNat 64 fm.totalSize + BitVec.ofNat 64 i).toNat = a0.sp.toNat - fm.totalSize + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, hb]
      have := a0.sp.isLt
      omega
    revert h3
    generalize a0.sp - BitVec.ofNat 64 fm.totalSize + BitVec.ofNat 64 i = x
    intro h3
    by_cases h4 : Lack P a0.sp.toNat fm.totalSize x
    · exact hf x h4
    · rw [← hs x h4]
      unfold Lack at h4
      exact hm.stack x (by omega) (by omega)
  · intro r hr i hi
    have h3 := has_byte hm.ok hr hi
    dsimp only
    have h4 : ¬ Lack P a0.sp.toNat fm.totalSize (r.base + BitVec.ofNat 64 i) := by
      intro h4
      unfold Lack at h4
      exact (hm.off r hr _ h3).1 (hB _ h4.1 (by omega))
    rw [← hs _ h4]
    exact hm.agree r hr i hi

theorem frame_same {v : Option Val} (hP : P.Ok) (hhi : P.edge f a0.sp.toNat ≤ P.hi) (K : MemOk P (P.edge f a0.sp.toNat) m a.mem)
    (L : Leave P M g m a v m' b) (ho : (P.abi g).out = none) {x : BitVec 64} (h1 : P.lo ≤ x.toNat) (h2 : P.edge g a.sp.toNat ≤ x.toNat)
    (h3 : x.toNat < P.edge f a0.sp.toNat) : b.mem x = a.mem x := by
  obtain ⟨d, h4⟩ := K.stack x h1 (by omega)
  have hl := hP.low
  rw [h4]
  refine L.kept x d h4 (fun h => by have := h.2; omega) (fun r hr => ?_) fun h => ?_
  · cases hz : r.has x 1 with
    | false => rfl
    | true => exact absurd ⟨by omega, h3⟩ (K.off r hr x hz).1
  · obtain ⟨r, hr, _⟩ := h
    rw [ho] at hr
    cases hr

theorem enter_callee {as : List Val} (hP : P.Ok) (hhi : P.edge f a0.sp.toNat ≤ P.hi) (F : KeptSlots P M f rs m0 a0 m a)
    (hcode : ∃ w imm, P.code.decodeAt a.pc = some (w, .bl imm) ∧ a.pc + (imm.signExtend 64 <<< 2) = (P.body g).base)
    (h4 : a.pc.toNat % 4 = 0) (hi : P.code.inBounds a.pc 4 = true) (hal : a.sp.toNat % 16 = 0)
    (hd : P.edge g a.sp.toNat ≤ P.edge f a0.sp.toNat) (hnear : P.lo ≤ a.sp.toNat + P.guard / 2)
    (hback : P.loops g = false → (P.body g).inBounds (a.pc + 4#64) 1 = false) (hu : ∀ r ∈ rs, P.edge g a.sp.toNat ≤ r.base.toNat)
    (hq : Places (P.abi g)) (ho : (P.abi g).out = none) (A : Takes M (P.abi g) g as a) (hb : Block M m0 a0)
    (hseat : A64Leaf.inX28 M.tab.target = true → readReg a 28#5 = readReg a0 28#5) :
    ∃ b, A64.step a = .next b ∧ Enter P M g as m b ∧ b.sp = a.sp ∧ b.mem = a.mem ∧ readReg b A64.Reg.lr = a.pc + 4#64 ∧
      b.sysregs = a.sysregs ∧ ∀ r, r ≠ A64.Reg.lr → readReg b r = readReg a r := by
  obtain ⟨w, imm, hdec, htgt⟩ := hcode
  have hs := A64Leaf.code_step_eq_execInstr (a := a) F.shut.mem.code h4 hi hdec
  obtain ⟨w1, w2⟩ := write_same (a := a) (r := A64.Reg.lr) (v := a.pc + 4#64)
  let b : A64.State := (a.writeGpr A64.Reg.lr .x (a.pc + 4#64)).setPc (a.pc + (imm.signExtend 64 <<< 2))
  have b1 : b.sp = a.sp := w1
  have b2 : b.mem = a.mem := w2
  have b3 : ∀ r, r ≠ A64.Reg.lr → readReg b r = readReg a r := fun r hr => reg_write hr
  have b4 : readReg b A64.Reg.lr = a.pc + 4#64 := reg_same (a := a) (by decide)
  have b5 : b.sysregs = a.sysregs := write_sys (a := a) (r := A64.Reg.lr) (v := a.pc + 4#64)
  have hsent : ∀ q ∈ (P.abi g).args, ∀ p ∈ q, place a p = place b p := by
    intro q hq1 p hp
    cases p with
    | reg r =>
      show some (readReg a r) = some (readReg b r)
      rw [b3 r]
      rintro rfl
      exact hq.regs q hq1 hp
    | mem off =>
      show X64.load64 a.mem (a.sp + _) = X64.load64 b.mem (b.sp + _)
      rw [b1, b2]
  obtain ⟨h, b0, h1, h2, h3, h5, h6, h7⟩ := A.head
  refine ⟨b, hs, ⟨⟨h, b0, h1, h2, h3, h5, h6, args_congr h7 hsent⟩, A.typed, htgt, by rw [b1]; exact hal, by rw [b1]; exact hnear,
    by rw [b1]; exact Nat.le_trans hd hhi, by rw [b1, b2]; exact F.slots.below hP hhi hd hu, fun hq1 => by rw [b4]; exact hback hq1,
    ⟨fun r hr => (by rw [ho] at hr; cases hr), fun x hx => ?_⟩, ?_⟩, b1, b2, b4, b5, b3⟩
  · obtain ⟨r, hr, _⟩ := hx
    rw [ho] at hr
    cases hr
  · exact hb.keep ((SysSame.of b5).trans F.shut.sys) (fun t => (b3 _ (by decide)).trans (hseat t)) F.shut.thread

end Kept

end Leaf.A

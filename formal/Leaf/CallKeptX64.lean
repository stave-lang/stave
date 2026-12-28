import Leaf.CallLeaf
import Leaf.CallSegX64
import Leaf.SlotX64

set_option autoImplicit false

namespace Leaf.X

open Ir (World Module Mem Val FnId Region)
open A64Leaf (Code)
open X64Leaf (CodeLoaded MemAgree Layout MemRel calleeSaved savable decodeAt)
open X64Leaf.Sim (quietLayout)

structure Kept (P : Prog X64.Reg) (M : Module) (f : FnId) (m0 : Mem) (a0 : X64.State) (m : Mem) (a : X64.State) : Prop where
  mem : MemOk P (P.top f (sp a0).toNat) m a.mem
  live : Fresh m0 a0.mem m
  slots : ∀ r ∈ m0.live, r.kind = .slot → r ∈ m.live
  maps : Maps m0 a0.mem a.mem
  kept : ∀ (x : BitVec 64) (b : BitVec 8), a0.mem x = some b → ¬ Below P (P.top f (sp a0).toNat) x →
    (∀ r ∈ m0.live, r.has x 1 = false) → ¬ InOut P M f a0 x → a.mem x = some b
  fs : a.fs = a0.fs
  thread : m.thread = m0.thread

def ownOf (fr : X64Leaf.Frame) : Nat := 24 + fr.locals

section Kept

variable {P : Prog X64.Reg} {M : Module} {f : FnId} {args : List Val} {m0 m m' : Mem} {a0 a a' b b' : X64.State}
  {fr : X64Leaf.Frame} {c : Code}

theorem Kept.start (E : Enter P M f args m0 a0) : Kept P M f m0 a0 m0 a0 :=
  ⟨E.mem, fun _ h => .inl h, fun _ h _ => h, fun _ b h _ => ⟨b, h⟩, fun _ _ h _ _ _ => h, rfl, rfl⟩

theorem InFrame.toKept {sv : List (X64.Reg × Nat)} (F : InFrame P M f sv m0 a0 m a) : Kept P M f m0 a0 m a :=
  ⟨F.mem, F.live, F.slots, F.maps, F.kept, F.fs, F.thread⟩

theorem fill_at {s own t : Nat} {g : X64.MemFn} (hP : P.Ok) (ho : P.lo + own + 16 ≤ s + P.guard) (hs : P.lo ≤ s)
    (hm : MemOk P t m g) : Part P.InGuard (Lack P s own) g (fill P s own g) := by
  have hl := hP.low
  refine ⟨hm.guard, fun x hx => (ite_eq_right hx).symm, fun x hx => ?_, fun x i hi hx => ?_⟩
  · unfold Lack at hx; unfold Prog.InGuard; omega
  · unfold Lack at hx
    unfold Prog.InGuard
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hx
    have := x.isLt
    omega

theorem solid_has {x : BitVec 64} (hs : ownOf fr ≤ (sp a0).toNat)
    (h : (quietLayout c (sp a0) fr a0.fs).frameSpan.solid.contains x 1 = true) :
    (sp a0).toNat ≤ x.toNat + ownOf fr ∧ x.toNat < (sp a0).toNat + 8 + fr.inn := by
  unfold ownOf at hs ⊢
  have hb : (sp a0 - BitVec.ofNat 64 (24 + fr.locals)).toNat = (sp a0).toNat - (24 + fr.locals) := sub_toNat hs
  have hsize : fr.bytes = 32 + fr.locals + fr.inn := rfl
  unfold quietLayout A64Leaf.Span.solid A64Leaf.Span.contains at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, _⟩ := h
  omega

theorem span_has {x : BitVec 64} (hs : ownOf fr ≤ (sp a0).toNat)
    (h : (quietLayout c (sp a0) fr a0.fs).frameSpan.contains x 1 = true) :
    (sp a0).toNat ≤ x.toNat + ownOf fr ∧ x.toNat < (sp a0).toNat + 8 + fr.inn := solid_has hs (A64Leaf.Span.contains_solid h)

theorem frame_byte {g : X64.MemFn} {x : BitVec 64} (hs : ownOf fr ≤ (sp a0).toNat)
    (H : X64Leaf.FrameMapped (quietLayout c (sp a0) fr a0.fs) g)
    (h : (quietLayout c (sp a0) fr a0.fs).frameSpan.contains x 1 = true) : ∃ b : BitVec 8, g x = some b := by
  have h1 := span_has hs h
  unfold ownOf at hs h1
  have hb : (sp a0 - BitVec.ofNat 64 (24 + fr.locals)).toNat = (sp a0).toNat - (24 + fr.locals) := sub_toNat hs
  obtain ⟨b, h2⟩ := H (x.toNat - ((sp a0).toNat - (24 + fr.locals))) (by show _ < 32 + fr.locals + fr.inn; omega)
  have e : (quietLayout c (sp a0) fr a0.fs).frameSpan.base + BitVec.ofNat 64 (x.toNat - ((sp a0).toNat - (24 + fr.locals))) = x := by
    show sp a0 - BitVec.ofNat 64 (24 + fr.locals) + _ = x
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hb]
    have := x.isLt
    omega
  rw [e] at h2
  exact ⟨b, h2⟩

theorem seg_code {O : BitVec 64 → Prop} (hP : P.Ok) (hinn : fr.inn ≤ (P.abi f).stack) (hlow : P.lo ≤ (sp a0).toNat) (hhi : P.top f (sp a0).toNat ≤ P.hi)
    (ho : P.lo + ownOf fr + 16 ≤ (sp a0).toNat + P.guard) (K : Kept P M f m0 a0 m a)
    (h1 : Cut P.InGuard (Lack P (sp a0).toNat (ownOf fr)) a a') (F : Keeps m m')
    (far : ∀ (p : BitVec 64) (b : BitVec 8), a'.mem p = some b → (quietLayout c (sp a0) fr a0.fs).frameSpan.contains p 1 = false →
      (∀ r ∈ m.live, r.has p 1 = false) → ¬ O p → b'.mem p = some b)
    (hO : ∀ x, O x → P.code.inBounds x 1 = false) (H : MemAgree m' b'.mem)
    (h2 : Cut P.InGuard (Lack P (sp a0).toNat (ownOf fr)) b b') :
    (∀ (x : BitVec 64) (d : BitVec 8), a.mem x = some d → ¬ Below P (P.top f (sp a0).toNat) x →
      (∀ r ∈ m.live, r.has x 1 = false) → ¬ O x → b.mem x = some d) ∧ MemAgree m' b.mem ∧ CodeLoaded P.code b.mem := by
  have hh := hP.hi
  have hgl := hP.low
  have hfit := hP.fits
  have hap := hP.apart
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  have hos : ownOf fr ≤ (sp a0).toNat := by omega
  obtain ⟨_, _, ⟨_, _⟩, e4⟩ := cut_same h1
  obtain ⟨_, _, ⟨e5, e3⟩, e6⟩ := cut_same h2
  have hB : ∀ x : BitVec 64, ¬ Below P (P.top f (sp a0).toNat) x →
      (quietLayout c (sp a0) fr a0.fs).frameSpan.contains x 1 = false ∧ ¬ Lack P (sp a0).toNat (ownOf fr) x := by
    intro x hx
    unfold Below at hx
    refine ⟨Bool.eq_false_iff.mpr fun h => ?_, by unfold Lack; omega⟩
    have := span_has hos h
    omega
  have hfar : ∀ (x : BitVec 64) (d : BitVec 8), a.mem x = some d → ¬ Below P (P.top f (sp a0).toNat) x →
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
  have h4 : ¬ Below P (P.top f (sp a0).toNat) x := by unfold Below; omega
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

theorem Kept.seg_but {O : BitVec 64 → Prop} (hP : P.Ok) (hinn : fr.inn ≤ (P.abi f).stack) (hlow : P.lo ≤ (sp a0).toNat)
    (hhi : P.top f (sp a0).toNat ≤ P.hi) (ho : P.lo + ownOf fr + 16 ≤ (sp a0).toNat + P.guard) (K : Kept P M f m0 a0 m a)
    (h1 : Cut P.InGuard (Lack P (sp a0).toNat (ownOf fr)) a a') (F : Keeps m m')
    (far : ∀ (p : BitVec 64) (b : BitVec 8), a'.mem p = some b → (quietLayout c (sp a0) fr a0.fs).frameSpan.contains p 1 = false →
      (∀ r ∈ m.live, r.has p 1 = false) → ¬ O p → b'.mem p = some b)
    (hO : ∀ x, O x → P.code.inBounds x 1 = false ∧ (∃ d : BitVec 8, b'.mem x = some d) ∧ InOut P M f a0 x)
    (H : MemRel (quietLayout c (sp a0) fr a0.fs) c m' b'.mem)
    (h2 : Cut P.InGuard (Lack P (sp a0).toNat (ownOf fr)) b b') (hfs : b'.fs = a0.fs)
    (hblk : a0.fs = m0.thread) : Kept P M f m0 a0 m' b := by
  have hh := hP.hi
  have hgl := hP.low
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  have hos : ownOf fr ≤ (sp a0).toNat := by omega
  obtain ⟨hfar, hagree, hcode⟩ := seg_code hP hinn hlow hhi ho K h1 F far (fun x hx => (hO x hx).1) H.agree h2
  obtain ⟨_, _, ⟨_, _⟩, e4⟩ := cut_same h1
  obtain ⟨_, _, ⟨e5, e3⟩, e6⟩ := cut_same h2
  have hmap : ∀ x : BitVec 64, P.lo ≤ x.toNat → (∃ d : BitVec 8, a.mem x = some d) → ∃ d : BitVec 8, b.mem x = some d := by
    intro x h3 h4
    have h5 : ¬ Lack P (sp a0).toNat (ownOf fr) x := by unfold Lack; omega
    by_cases h6 : ∃ r ∈ m.live, r.has x 1 = true
    · obtain ⟨r, hr, h7⟩ := h6
      exact agree_byte hagree (F.live ▸ hr) h7
    have h6 : ∀ r ∈ m.live, r.has x 1 = false := fun r hr => Bool.eq_false_iff.mpr fun h => h6 ⟨r, hr, h⟩
    rw [e6 x h5]
    by_cases h7 : (quietLayout c (sp a0) fr a0.fs).frameSpan.contains x 1 = true
    · exact frame_byte hos H.frame h7
    · by_cases h8 : O x
      · exact (hO x h8).2.1
      · obtain ⟨d, h4⟩ := h4
        exact ⟨d, far x d (by rw [← e4 x h5]; exact h4) (Bool.eq_false_iff.mpr h7) h6 h8⟩
  refine ⟨⟨H.ok, hcode, fun r hr hk i hi hin => ?_, hagree, fun x h3 h4 => hmap x h3 (K.mem.stack x h3 h4), e3,
    fun r hr => K.mem.off r (F.live ▸ hr), fun r hr => K.mem.bare r (F.live ▸ hr)⟩, fun r hr => K.live r (F.live ▸ hr),
    fun r hr hk => F.live ▸ K.slots r hr hk, fun x d h3 h4 => ?_, fun x d h3 h4 h5 h6 => ?_, e5.trans hfs, H.thread.trans hblk⟩
  · have hr0 : r ∈ m.live := F.live ▸ hr
    rw [F.text r hr0 hk _ (has_byte K.mem.ok hr0 hi)]
    exact K.mem.text r hr0 hk i hi hin
  · obtain ⟨d', h5⟩ := K.maps x d h3 h4
    by_cases h6 : P.lo ≤ x.toNat
    · exact hmap x h6 ⟨d', h5⟩
    · have h7 : ¬ Below P (P.top f (sp a0).toNat) x := by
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

theorem Kept.seg (hP : P.Ok) (hinn : fr.inn ≤ (P.abi f).stack) (hlow : P.lo ≤ (sp a0).toNat) (hhi : P.top f (sp a0).toNat ≤ P.hi)
    (ho : P.lo + ownOf fr + 16 ≤ (sp a0).toNat + P.guard) (K : Kept P M f m0 a0 m a)
    (h1 : Cut P.InGuard (Lack P (sp a0).toNat (ownOf fr)) a a')
    (F : Foot (quietLayout c (sp a0) fr a0.fs) m a'.mem m' b'.mem) (H : MemRel (quietLayout c (sp a0) fr a0.fs) c m' b'.mem)
    (h2 : Cut P.InGuard (Lack P (sp a0).toNat (ownOf fr)) b b') (hfs : b'.fs = a0.fs)
    (hblk : a0.fs = m0.thread) : Kept P M f m0 a0 m' b :=
  Kept.seg_but (O := fun _ => False) hP hinn hlow hhi ho K h1 F.keeps (fun p b h3 h4 h5 _ => F.far p b h3 h4 h5) (fun _ h => h.elim) H h2 hfs hblk

theorem layout_ok (hP : P.Ok) (hinn : fr.inn ≤ (P.abi f).stack) (hlow : P.lo ≤ (sp a0).toNat) (hhi : P.top f (sp a0).toNat ≤ P.hi)
    (ho : P.lo + ownOf fr + 16 ≤ (sp a0).toNat + P.guard) (hin : Inside c P.code) (h16 : c.base.toNat % 16 = 0)
    (hal : (sp a0).toNat % 16 = 8) (hfr : fr.ok = true) : (quietLayout c (sp a0) fr a0.fs).Ok c := by
  have hh := hP.hi
  have hgl := hP.low
  have hfit := hP.fits
  have hap := hP.apart
  have hi1 := hin.low
  have hi2 := hin.high
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  unfold ownOf at ho
  have hz : ∀ s : A64Leaf.Span, s.disjoint ⟨0#64, 0, []⟩ = true := by
    intro s; unfold A64Leaf.Span.disjoint; simp
  have hb : (sp a0 - BitVec.ofNat 64 (24 + fr.locals)).toNat = (sp a0).toNat - (24 + fr.locals) := sub_toNat (by omega)
  have hsize : fr.bytes = 32 + fr.locals + fr.inn := rfl
  refine ⟨rfl, h16, decide_eq_true (by show c.base.toNat + c.size ≤ _; omega), decide_eq_true ?_, rfl, ?_, hz _, hz _, hal, hfr, rfl, rfl, ?_,
    by show (sp a0).toNat + 8 + fr.inn < 2 ^ 64; omega⟩
  · show (sp a0 - BitVec.ofNat 64 (24 + fr.locals)).toNat + (32 + fr.locals + fr.inn) ≤ 2 ^ 64
    omega
  · unfold quietLayout A64Leaf.Span.disjoint
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  · show (sp a0 - BitVec.ofNat 64 (24 + fr.locals)).toNat + 24 + fr.locals = (sp a0).toNat
    omega

theorem Kept.rel (hP : P.Ok) (hinn : fr.inn ≤ (P.abi f).stack) (hlow : P.lo ≤ (sp a0).toNat) (hhi : P.top f (sp a0).toNat ≤ P.hi)
    (ho : P.lo + ownOf fr + 16 ≤ (sp a0).toNat + P.guard) (hin : Inside c P.code) (hblk : a0.fs = m0.thread)
    (K : Kept P M f m0 a0 m a) :
    MemRel (quietLayout c (sp a0) fr a0.fs) c m (fill P (sp a0).toNat (ownOf fr) a.mem) := by
  have hh := hP.hi
  have hgl := hP.low
  have hfit := hP.fits
  have hap := hP.apart
  have hi1 := hin.low
  have hi2 := hin.high
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  unfold ownOf at ho ⊢
  have hcf : c.base.toNat + c.size ≤ 2 ^ 64 := by omega
  have hz : ∀ s : A64Leaf.Span, s.disjoint ⟨0#64, 0, []⟩ = true := by
    intro s; unfold A64Leaf.Span.disjoint; simp
  have hb : (sp a0 - BitVec.ofNat 64 (24 + fr.locals)).toNat = (sp a0).toNat - (24 + fr.locals) := sub_toNat (by omega)
  have hsize : fr.bytes = 32 + fr.locals + fr.inn := rfl
  have hB : ∀ x : BitVec 64, (sp a0).toNat ≤ x.toNat + (24 + fr.locals) → x.toNat < (sp a0).toNat + 8 + fr.inn →
      Below P (P.top f (sp a0).toNat) x := by
    intro x h3 h4
    unfold Below
    omega
  have hC : ∀ x, c.inBounds x 1 = true → P.code.inBounds x 1 = true ∧ ¬ Lack P (sp a0).toNat (24 + fr.locals) x := by
    intro x hx
    have h3 := (in_iff hcf).mp hx
    refine ⟨(in_iff hfit).mpr (by omega), ?_⟩
    unfold Lack
    omega
  refine ⟨K.mem.ok, ?_, ?_, ?_, ?_, ?_, K.thread.trans hblk.symm⟩
  · intro r hr
    refine ⟨overlap (K.mem.ok.fits r hr) ?_ fun x hx h3 h4 => ?_, hz _, fun hk => overlap (K.mem.ok.fits r hr) hcf fun x hx h3 h4 => ?_⟩
    · show (sp a0 - BitVec.ofNat 64 (24 + fr.locals)).toNat + (32 + fr.locals + fr.inn) ≤ 2 ^ 64
      omega
    · have h3 : (sp a0 - BitVec.ofNat 64 (24 + fr.locals)).toNat ≤ x.toNat := h3
      have h4 : x.toNat < (sp a0 - BitVec.ofNat 64 (24 + fr.locals)).toNat + (32 + fr.locals + fr.inn) := h4
      exact (K.mem.off r hr x hx).1 (hB x (by omega) (by omega))
    · have h5 := (K.mem.off r hr x hx).2 hk
      rw [(hC x ((in_iff hcf).mpr ⟨h3, h4⟩)).1] at h5
      cases h5
  · refine loaded_of hcf fun x hx => ?_
    obtain ⟨h3, h4⟩ := hC x hx
    unfold fill
    rw [ite_eq_right h4, loaded_at K.mem.code h3, hin.same x hx]
  · intro r hr hk i hi x hx
    rw [K.mem.text r hr hk i hi (hC x hx).1, hin.same x hx]
  · intro i hi
    have hi : i < 32 + fr.locals + fr.inn := hi
    show ∃ b, fill P _ _ a.mem (sp a0 - BitVec.ofNat 64 (24 + fr.locals) + BitVec.ofNat 64 i) = some b
    have h3 : (sp a0 - BitVec.ofNat 64 (24 + fr.locals) + BitVec.ofNat 64 i).toNat = (sp a0).toNat - (24 + fr.locals) + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, hb]
      omega
    revert h3
    generalize sp a0 - BitVec.ofNat 64 (24 + fr.locals) + BitVec.ofNat 64 i = x
    intro h3
    unfold fill
    by_cases h4 : Lack P (sp a0).toNat (24 + fr.locals) x
    · rw [ite_eq_left h4]; exact ⟨_, rfl⟩
    · rw [ite_eq_right h4]
      unfold Lack at h4
      exact K.mem.stack x (by omega) (by omega)
  · intro r hr i hi
    have h3 := has_byte K.mem.ok hr hi
    dsimp only
    have h4 : ¬ Lack P (sp a0).toNat (24 + fr.locals) (r.base + BitVec.ofNat 64 i) := by
      intro h4
      unfold Lack at h4
      exact (K.mem.off r hr _ h3).1 (hB _ h4.1 (by omega))
    show (∃ b, fill P _ _ a.mem _ = some b) ∧ ∀ b : UInt8, _ → fill P _ _ a.mem _ = _
    unfold fill
    rw [ite_eq_right h4]
    exact K.mem.agree r hr i hi

theorem lack_load {s own : Nat} {g g' : X64.MemFn} (h : ∀ x, ¬ Lack P s own x → g x = g' x) {x : BitVec 64} (h1 : P.lo ≤ x.toNat)
    (h2 : x.toNat + 8 ≤ 2 ^ 64) : X64.load64 g x = X64.load64 g' x := by
  refine load64_congr fun j hj => h _ ?_
  have := off_add h2 hj
  unfold Lack
  omega

theorem at_eq {L : Layout} (hL : L.Ok c) {k : Nat} (h : k ≤ 24 + L.frame.locals) : L.at (-((k : Nat) : Int)) = L.entrySp - BitVec.ofNat 64 k := by
  have hb := hL.base
  have h1 := X64Leaf.Sim.Cut.at_toNat hL (rel := -((k : Nat) : Int)) (by show -((24 + L.frame.locals : Nat) : Int) ≤ _; omega) (by show _ ≤ ((8 + L.frame.inn : Nat) : Int); omega)
  apply BitVec.eq_of_toNat_eq
  rw [sub_toNat (s := L.entrySp) (k := k) (by omega)]
  omega

theorem ret_of (hP : P.Ok) (E : Enter P M f args m0 a0) {own : Nat} :
    ∃ r, X64.load64 a0.mem (sp a0) = some r ∧
      X64Leaf.retAddr (quietLayout c (sp a0) fr a0.fs) { a0 with mem := fill P (sp a0).toNat own a0.mem } = r := by
  have hh := hP.hi
  have hhi := E.high
  have hlow := E.low
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  obtain ⟨r, hr⟩ := load64_some (E.mem.mapped (a := sp a0) hlow (by omega) hh)
  refine ⟨r, hr, ?_⟩
  show (X64.load64 (fill P (sp a0).toNat own a0.mem) (sp a0)).getD 0#64 = r
  rw [← lack_load (P := P) (s := (sp a0).toNat) (own := own) (g := a0.mem) (g' := fill P (sp a0).toNat own a0.mem)
    (fun x hx => (ite_eq_right hx).symm) hlow (by omega), hr]
  rfl

theorem saved_frame (hP : P.Ok) (E : Enter P M f args m0 a0)
    (hL : (quietLayout c (sp a0) fr a0.fs).Ok c) (hr : P.lo + 16 + fr.locals ≤ (sp a0).toNat) (K : Kept P M f m0 a0 m a)
    (h1 : Cut P.InGuard (Lack P (sp a0).toNat (ownOf fr)) a a')
    (S : X64Leaf.SavedOk (quietLayout c (sp a0) fr a0.fs) { a0 with mem := fill P (sp a0).toNat (ownOf fr) a0.mem } a') :
    InFrame P M f fr.saved m0 a0 m a := by
  have hh := hP.hi
  have hhi := E.high
  have hlow := E.low
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  obtain ⟨e1, _, _, e4⟩ := cut_same h1
  have h8 : (sp a0 - BitVec.ofNat 64 8).toNat = (sp a0).toNat - 8 := sub_toNat (by omega)
  have ha8 : (quietLayout c (sp a0) fr a0.fs).at (-8) = sp a0 - BitVec.ofNat 64 8 := at_eq hL (k := 8) (by omega)
  refine ⟨?_, ?_, ?_, fun p hp => ?_, fun r h3 h4 => ?_, K.mem, K.live, K.slots, K.maps, K.kept, K.fs, K.thread⟩
  · rw [e1]; exact S.rbp.trans ha8
  · rw [lack_load e4 (by show _ ≤ (sp a0 - BitVec.ofNat 64 8).toNat; omega) (by show (sp a0 - BitVec.ofNat 64 8).toNat + 8 ≤ _; omega)]
    exact (congrArg _ ha8.symm).trans S.rbpSlot
  · rw [lack_load e4 hlow (by omega), show X64.load64 a'.mem (sp a0) = _ from S.ret]
    obtain ⟨r, h3, h4⟩ := ret_of (fr := fr) (c := c) (own := ownOf fr) hP E
    rw [h3, h4]
  · have h6 : p.2 ≤ fr.locals := ((X64Leaf.Sim.Pair.frame_ok_parts hL.frame).2 p hp).2.2
    have h7 : (sp a0 - BitVec.ofNat 64 (8 + p.2)).toNat = (sp a0).toNat - (8 + p.2) := sub_toNat (by omega)
    rw [lack_load e4 (by omega) (by omega)]
    have h9 := S.saved p hp
    rw [show X64Leaf.Frame.slot p.2 = -((8 + p.2 : Nat) : Int) from rfl, at_eq hL (by show _ ≤ 24 + fr.locals; omega)] at h9
    exact h9
  · rw [e1]; exact S.kept r h3 h4

theorem frame_saved (hP : P.Ok) (E : Enter P M f args m0 a0) (hL : (quietLayout c (sp a0) fr a0.fs).Ok c)
    (hr : P.lo + 16 + fr.locals ≤ (sp a0).toNat) (F : InFrame P M f fr.saved m0 a0 m a)
    (h1 : Cut P.InGuard (Lack P (sp a0).toNat (ownOf fr)) a a') :
    X64Leaf.SavedOk (quietLayout c (sp a0) fr a0.fs) { a0 with mem := fill P (sp a0).toNat (ownOf fr) a0.mem } a' := by
  have hh := hP.hi
  have hhi := E.high
  have hlow := E.low
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  obtain ⟨e1, _, _, e4⟩ := cut_same h1
  have h8 : (sp a0 - BitVec.ofNat 64 8).toNat = (sp a0).toNat - 8 := sub_toNat (by omega)
  have ha8 : (quietLayout c (sp a0) fr a0.fs).at (-8) = sp a0 - BitVec.ofNat 64 8 := at_eq hL (k := 8) (by omega)
  refine ⟨?_, ?_, ?_, fun p hp => ?_, fun r h3 h4 => ?_⟩
  · obtain ⟨r, h3, h4⟩ := ret_of (fr := fr) (c := c) (own := ownOf fr) hP E
    rw [h4]
    show X64.load64 a'.mem (sp a0) = some r
    rw [← lack_load e4 hlow (by omega), F.ret, h3]
  · rw [ha8, ← lack_load e4 (by omega) (by omega)]
    exact F.old
  · rw [ha8, ← e1]; exact F.rbp
  · have h6 : p.2 ≤ fr.locals := ((X64Leaf.Sim.Pair.frame_ok_parts hL.frame).2 p hp).2.2
    have h7 : (sp a0 - BitVec.ofNat 64 (8 + p.2)).toNat = (sp a0).toNat - (8 + p.2) := sub_toNat (by omega)
    rw [show X64Leaf.Frame.slot p.2 = -((8 + p.2 : Nat) : Int) from rfl, at_eq hL (by show _ ≤ 24 + fr.locals; omega)]
    show X64.load64 a'.mem (sp a0 - BitVec.ofNat 64 (8 + p.2)) = _
    rw [← lack_load e4 (by omega) (by omega)]
    exact F.saved p hp
  · rw [← e1]; exact F.regs r h3 h4

theorem fetch_pre {c d : Code} (h : Inside c d) (hf : c.base.toNat + c.size ≤ 2 ^ 64) : ∀ (n : Nat) (x : BitVec 64), ∃ more, X64.fetch d.readU8 x n = X64.fetch c.readU8 x n ++ more
  | 0, x => ⟨[], rfl⟩
  | n + 1, x => by
    obtain ⟨more, ih⟩ := fetch_pre h hf n (x + 1#64)
    cases hc : c.readU8 x with
    | none =>
      refine ⟨X64.fetch d.readU8 x (n + 1), ?_⟩
      show _ = (match c.readU8 x with | some b => b :: X64.fetch c.readU8 (x + 1#64) n | none => []) ++ _
      rw [hc]
      rfl
    | some b =>
      have h1 : c.inBounds x 1 = true := (in_iff hf).mpr (read_in hc)
      refine ⟨more, ?_⟩
      show (match d.readU8 x with | some b => b :: X64.fetch d.readU8 (x + 1#64) n | none => []) =
        (match c.readU8 x with | some b => b :: X64.fetch c.readU8 (x + 1#64) n | none => []) ++ more
      rw [← h.same x h1, hc]
      dsimp only
      rw [ih]
      rfl

theorem Inside.decode {c d : Code} (h : Inside c d) (hf : c.base.toNat + c.size ≤ 2 ^ 64) {pc : BitVec 64} {i : X64.Instr} {n : Nat} (hd : decodeAt c pc = some (i, n)) :
    decodeAt d pc = some (i, n) := by
  obtain ⟨more, h1⟩ := fetch_pre h hf X64.maxLen pc
  unfold decodeAt at hd ⊢
  rw [h1]
  exact (X64Leaf.Sim.decodeGoal _ more _ _ hd).2.2.2

theorem load_from {g g' : X64.MemFn} {x v : BitVec 64} (h : X64.load64 g x = some v) (h' : X64.load64 g' x = some v)
    (wd : X64.Width) : X64.load g wd x = X64.load g' wd x := by
  obtain ⟨h1, h2⟩ := X64Leaf.Sim.Cut.load64_words h
  obtain ⟨h1', h2'⟩ := X64Leaf.Sim.Cut.load64_words h'
  obtain ⟨p0, p1, p2, p3⟩ := X64Leaf.Sim.Cut.load32_bytes h1
  obtain ⟨p4, p5, p6, p7⟩ := X64Leaf.Sim.Cut.load32_bytes h2
  obtain ⟨q0, q1, q2, q3⟩ := X64Leaf.Sim.Cut.load32_bytes h1'
  obtain ⟨q4, q5, q6, q7⟩ := X64Leaf.Sim.Cut.load32_bytes h2'
  obtain ⟨e5, e6, e7⟩ := X64Leaf.Sim.Cut.add4 x
  rw [e5] at p5 q5
  rw [e6] at p6 q6
  rw [e7] at p7 q7
  refine X64Leaf.load_congr fun j hj => ?_
  have hj8 : j < 8 := Nat.lt_of_lt_of_le hj (X64Leaf.bytes_le wd)
  match j, hj8 with
  | 0, _ => rw [BitVec.add_zero]; exact p0.trans q0.symm
  | 1, _ => exact p1.trans q1.symm
  | 2, _ => exact p2.trans q2.symm
  | 3, _ => exact p3.trans q3.symm
  | 4, _ => exact p4.trans q4.symm
  | 5, _ => exact p5.trans q5.symm
  | 6, _ => exact p6.trans q6.symm
  | 7, _ => exact p7.trans q7.symm

theorem rep_ok {T : Ir.Types} {t : Ir.Ty} {v : Val} {w : BitVec 64} (h : A64Leaf.ValRep T t v w) : T.ok t v := by
  unfold Ir.Types.ok Ir.Types.depth Ir.Types.has
  unfold A64Leaf.ValRep at h
  split at h <;> simp_all

end Kept

end Leaf.X

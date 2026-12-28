import Leaf.AggGrow

set_option autoImplicit false

namespace Leaf.Agg

open A64Leaf (IrEndsInit IrForeverInit initLeafIrState extraMem Span regionSpan)

theorem has_iff {r : Ir.Region} {x : BitVec 64} : r.has x 1 = true ↔ r.base.toNat ≤ x.toNat ∧ x.toNat < r.base.toNat + r.size := by
  unfold Ir.Region.has
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem nonzero_of_has {r : Ir.Region} {x : BitVec 64} (h : r.has x 1 = true) : (r.size != 0) = true := by
  have := has_iff.mp h
  simp only [bne_iff_ne]
  omega

theorem point_in {A : BitVec 64} {n i : Nat} (hf : A.toNat + n ≤ 2 ^ 64) (hi : i < n) :
    (A + BitVec.ofNat 64 i).toNat = A.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem apart_of {A : BitVec 64} {n b k : Nat} (hf : A.toNat + n ≤ 2 ^ 64) (hn : 0 < n) (hk : 0 < k)
    (h : ∀ i, i < n → ¬ (b ≤ (A + BitVec.ofNat 64 i).toNat ∧ (A + BitVec.ofNat 64 i).toNat < b + k)) :
    A.toNat + n ≤ b ∨ b + k ≤ A.toNat := by
  by_cases h1 : A.toNat ≤ b
  · by_cases h2 : b < A.toNat + n
    · have := h (b - A.toNat) (by omega)
      rw [point_in hf (by omega)] at this
      omega
    · omega
  · have := h 0 hn
    rw [point_in hf hn] at this
    omega

structure Away (m0 : Ir.Mem) (A : BitVec 64) (n : Nat) : Prop where
  fits : A.toNat + n ≤ 2 ^ 64
  pos : 0 < n
  away : ∀ r ∈ m0.live, ∀ i : Nat, i < n → r.has (A + BitVec.ofNat 64 i) 1 = false

def roomMem (m0 : Ir.Mem) (A : BitVec 64) (n : Nat) : Ir.Mem :=
  { m0 with live := ⟨A, n, .slot⟩ :: m0.live.filter (·.size != 0) }

section Room

variable {m0 : Ir.Mem} {A : BitVec 64} {n : Nat}

theorem room_ok (H : Away m0 A n) (hk : m0.Ok) : (roomMem m0 A n).Ok where
  apart := by
    refine List.pairwise_cons.mpr ⟨fun r hr => ?_, hk.apart.filter _⟩
    obtain ⟨hr, hs⟩ := List.mem_filter.mp hr
    have hs : r.size ≠ 0 := by simpa using hs
    have h := apart_of (b := r.base.toNat) (k := r.size) H.fits H.pos (by omega) fun i hi h => by
      have := H.away r hr i hi
      rw [has_iff.mpr h] at this
      cases this
    have hp := H.pos
    unfold Ir.Region.apart
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨fun he => ?_, h⟩
    rw [he] at h
    omega
  fits := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact H.fits
    · exact hk.fits r (List.mem_filter.mp hr).1
  tidy := by
    intro a b hb
    obtain ⟨r, h1, h2⟩ := hk.tidy a b hb
    exact ⟨r, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h1, nonzero_of_has h2⟩), h2⟩

theorem room_over : Over m0 (roomMem m0 A n) :=
  ⟨fun r hr hz => List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hr, by simpa using hz⟩), fun _ _ => rfl, rfl⟩

theorem room_room (H : Away m0 A n) (hk : m0.Ok) : Room A n (roomMem m0 A n) :=
  ⟨(room_ok H hk).fits, ⟨A, n, .slot⟩, List.mem_cons_self, rfl, Nat.le_refl _, nofun⟩

theorem extra_over {p : BitVec 64} {x : UInt8} (hp : ∀ r ∈ m0.live, r.has p 1 = false) : Over m0 (extraMem m0 p x) := by
  refine ⟨fun r hr hz => List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hr, by simpa using hz⟩), fun a ha => ?_, rfl⟩
  rw [A64Leaf.extraMem_byte, ite_eq_right]
  intro he
  obtain ⟨r, h1, h2⟩ := ha
  rw [← he, hp r h1] at h2
  cases h2

theorem out_same (H : Away m0 A n) {m m' : Ir.Mem} (h : Outside A n m m') {a : BitVec 64}
    (ha : ∃ r ∈ m0.live, r.has a 1 = true) : m'.byte a = m.byte a := by
  obtain ⟨r, h1, h2⟩ := ha
  refine h a fun j hj he => ?_
  rw [he, H.away r h1 j hj] at h2
  cases h2

end Room

section Whole

variable {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {n0 m0 : Ir.Mem} {args : List Ir.Val} {b : Ir.Block}

theorem grow_run (T : allTame M f) (hb : M.block? f 0 = some b) (ho : Over n0 m0) (hk : n0.Ok) {x : Ir.End}
    (h : IrEndsInit W M (initLeafIrState M f args n0) x) (hw : ∀ w, x ≠ .wrong w) :
    ∃ x', IrEndsInit W M (initLeafIrState M f args m0) x' ∧ EndGrown n0 m0 x x' := by
  rw [init_one hb] at h ⊢
  exact grow_ends T (.mk (ho.side hk)) h hw

theorem grow_run_forever (T : allTame M f) (hb : M.block? f 0 = some b) (ho : Over n0 m0) (hk : n0.Ok)
    (h : IrForeverInit W M (initLeafIrState M f args n0)) : IrForeverInit W M (initLeafIrState M f args m0) := by
  rw [init_one hb] at h ⊢
  exact grow_forever T (.mk (ho.side hk)) h

end Whole

end Leaf.Agg

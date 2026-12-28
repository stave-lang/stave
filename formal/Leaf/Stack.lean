import Leaf.Close
import Leaf.Value
import X64Leaf.Sim.MemBase
import X64Leaf.Sim.Flow

set_option autoImplicit false

namespace Leaf

open Ir (World Module Mem Val FnId)
open A64Leaf (Code TrapEnv CodeMatchesText)
open X64Leaf (CodeLoaded MemAgree)

structure Prog (Reg : Type) where
  code : Code
  body : FnId → Code
  tenv : TrapEnv
  lo : Nat
  hi : Nat
  guard : Nat
  size : FnId → Nat
  own : FnId → Nat
  abi : FnId → Abi Reg
  loops : FnId → Bool

variable {Reg : Type}

def Prog.InGuard (P : Prog Reg) (x : BitVec 64) : Prop := P.lo ≤ x.toNat + P.guard ∧ x.toNat < P.lo

structure Prog.Ok (P : Prog Reg) : Prop where
  fits : P.code.base.toNat + P.code.size ≤ 2 ^ 64
  hi : P.hi < 2 ^ 64
  guard : 4096 ≤ P.guard
  low : P.guard ≤ P.lo
  apart : P.code.base.toNat + P.code.size + P.guard ≤ P.lo ∨ P.hi ≤ P.code.base.toNat
  named : ∀ pc, P.tenv.siteAt pc ≠ some (Ir.TrapKind.stackOverflow, none)

def Below (P : Prog Reg) (top : Nat) (x : BitVec 64) : Prop := P.lo ≤ x.toNat + P.guard ∧ x.toNat < top

def Low (P : Prog Reg) (top : Nat) (x : BitVec 64) : Prop :=
  P.lo ≤ x.toNat + P.guard ∧ (x.toNat < P.lo ∨ x.toNat < top)

def Touch (r : Ir.Region) (x : BitVec 64) : Prop := r.has x 1 = true ∨ (r.size = 0 ∧ x = r.base)

structure MemOk (P : Prog Reg) (top : Nat) (m : Mem) (g : X64.MemFn) : Prop where
  ok : m.Ok
  code : CodeLoaded P.code g
  text : CodeMatchesText P.code m
  agree : MemAgree m g
  stack : ∀ x : BitVec 64, P.lo ≤ x.toNat → x.toNat < P.hi → ∃ b : BitVec 8, g x = some b
  guard : ∀ x : BitVec 64, P.InGuard x → g x = none
  off : ∀ r ∈ m.live, ∀ x : BitVec 64, r.has x 1 = true →
    ¬ Below P top x ∧ (r.kind ≠ .text → P.code.inBounds x 1 = false)
  bare : ∀ r ∈ m.live, r.size = 0 → ¬ Low P top r.base

def outSize (M : Module) (f : FnId) : Nat := (((M.head? f).bind (·.ret)).map fun t => (M.tab.types.lay t).size).getD 0

def Fresh (m0 : Mem) (g0 : X64.MemFn) (m : Mem) : Prop :=
  ∀ r ∈ m.live, r ∈ m0.live ∨ ∀ x : BitVec 64, Touch r x → g0 x = none ∨ ∃ q ∈ m0.live, q.has x 1 = true

def Maps (m0 : Mem) (g0 g : X64.MemFn) : Prop :=
  ∀ (x : BitVec 64) (b : BitVec 8), g0 x = some b → (∀ r ∈ m0.live, r.has x 1 = false) → ∃ c : BitVec 8, g x = some c

theorem MemOk.less {P : Prog Reg} {t u : Nat} {m : Mem} {g : X64.MemFn} (h : MemOk P t m g) (k : u ≤ t) : MemOk P u m g :=
  { h with
    off := fun r hr x hx => ⟨fun hb => (h.off r hr x hx).1 ⟨hb.1, Nat.lt_of_lt_of_le hb.2 k⟩, (h.off r hr x hx).2⟩
    bare := fun r hr hz hb => h.bare r hr hz ⟨hb.1, hb.2.imp_right fun h1 => Nat.lt_of_lt_of_le h1 k⟩ }

theorem has_byte {m : Mem} (h : m.Ok) {r : Ir.Region} (hr : r ∈ m.live) {i : Nat} (hi : i < r.size) :
    r.has (r.base + BitVec.ofNat 64 i) 1 = true := by
  have := h.fits r hr
  unfold Ir.Region.has
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem MemOk.live_mapped {P : Prog Reg} {t : Nat} {m : Mem} {g : X64.MemFn} (h : MemOk P t m g) {r : Ir.Region}
    (hr : r ∈ m.live) {x : BitVec 64} (hx : r.has x 1 = true) : ∃ b : BitVec 8, g x = some b := by
  unfold Ir.Region.has at hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
  have h1 := (h.agree r hr (x.toNat - r.base.toNat) (by omega)).1
  have e : r.base + BitVec.ofNat 64 (x.toNat - r.base.toNat) = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := x.isLt
    omega
  rw [e] at h1
  exact h1

theorem MemOk.fresh {P : Prog Reg} {t : Nat} {m0 m : Mem} {g0 g : X64.MemFn} {u : Nat}
    (h : MemOk P t m0 g0) (ht : t ≤ P.hi) (k : MemOk P u m g) (hf : Fresh m0 g0 m) : MemOk P t m g := by
  refine { k with off := fun r hr x hx => ⟨fun hb => ?_, (k.off r hr x hx).2⟩, bare := fun r hr hz hb => ?_ }
  rotate_left
  · rcases hf r hr with h1 | h1
    · exact h.bare r h1 hz hb
    · by_cases h3 : P.lo ≤ r.base.toNat
      · have hb2 : r.base.toNat < t := by have := hb.2; omega
        rcases h1 _ (.inr ⟨hz, rfl⟩) with h4 | ⟨q, hq, h4⟩
        · obtain ⟨c, hc⟩ := h.stack _ h3 (Nat.lt_of_lt_of_le hb2 ht)
          rw [h4] at hc
          cases hc
        · exact (h.off q hq _ h4).1 ⟨hb.1, hb2⟩
      · exact k.bare r hr hz ⟨hb.1, .inl (by omega)⟩
  rcases hf r hr with h1 | h1
  · exact (h.off r h1 x hx).1 hb
  · have h2 := (k.off r hr x hx).1
    have h3 : P.lo ≤ x.toNat := by
      by_cases h3 : P.lo ≤ x.toNat
      · exact h3
      · obtain ⟨c, hc⟩ := k.live_mapped hr hx
        rw [k.guard x ⟨hb.1, by omega⟩] at hc
        cases hc
    rcases h1 x (.inl hx) with h4 | ⟨q, hq, h4⟩
    · obtain ⟨c, hc⟩ := h.stack x h3 (Nat.lt_of_lt_of_le hb.2 ht)
      rw [h4] at hc
      cases hc
    · exact (h.off q hq x h4).1 hb

theorem load64_same (g : X64.MemFn) (a v : BitVec 64) : X64.load64 (X64.storeRaw g .q a v) a = some v := by
  have h := X64Leaf.load_write_same g .q a v
  rw [← X64Leaf.storeRaw_eq] at h
  exact h

theorem store_other (g : X64.MemFn) (a v x : BitVec 64) (h : ∀ j : Nat, j < 8 → x ≠ a + BitVec.ofNat 64 j) :
    X64.storeRaw g .q a v x = g x := by
  rw [X64Leaf.storeRaw_eq]
  exact A64Leaf.applyMemWrite_byte_other _ _ _ _ _ h

theorem store_some (g : X64.MemFn) (a v x : BitVec 64) (h : ∃ b : BitVec 8, g x = some b) :
    ∃ b : BitVec 8, X64.storeRaw g .q a v x = some b := by
  rw [X64Leaf.storeRaw_eq]
  exact X64Leaf.apply_mapped _ _ _ h

theorem load64_congr {g g' : X64.MemFn} {a : BitVec 64}
    (h : ∀ j : Nat, j < 8 → g (a + BitVec.ofNat 64 j) = g' (a + BitVec.ofNat 64 j)) : X64.load64 g a = X64.load64 g' a :=
  X64Leaf.load_congr (wd := .q) h

theorem load64_some {g : X64.MemFn} {a : BitVec 64} (h : ∀ j : Nat, j < 8 → ∃ b : BitVec 8, g (a + BitVec.ofNat 64 j) = some b) :
    ∃ v, X64.load64 g a = some v := by
  obtain ⟨v, hv, _⟩ := X64Leaf.load_some (wd := .q) h
  exact ⟨v, hv⟩

theorem load64_none {g : X64.MemFn} {a : BitVec 64} (h : g a = none) : X64.load64 g a = none := by
  unfold X64.load64 X64.load32
  rw [h]
  rfl

theorem MemOk.load_low {P : Prog Reg} {t : Nat} {m : Mem} {g : X64.MemFn} (h : MemOk P t m g) {a v : BitVec 64}
    (hl : X64.load64 g a = some v) (h1 : P.lo ≤ a.toNat + P.guard) : P.lo ≤ a.toNat := by
  by_cases h2 : P.lo ≤ a.toNat
  · exact h2
  · rw [load64_none (h.guard a ⟨h1, by omega⟩)] at hl
    cases hl

theorem ne_of_far {a x : BitVec 64} (h : x.toNat + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ x.toNat) (hx : x.toNat + 8 ≤ 2 ^ 64)
    (ha : a.toNat + 8 ≤ 2 ^ 64) {i j : Nat} (hi : i < 8) (hj : j < 8) :
    x + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
  intro e
  have e := congrArg BitVec.toNat e
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e
  omega

theorem load64_other {g : X64.MemFn} {a v x : BitVec 64} (h : x.toNat + 8 ≤ a.toNat ∨ a.toNat + 8 ≤ x.toNat)
    (hx : x.toNat + 8 ≤ 2 ^ 64) (ha : a.toNat + 8 ≤ 2 ^ 64) :
    X64.load64 (X64.storeRaw g .q a v) x = X64.load64 g x :=
  load64_congr fun _ hj => store_other _ _ _ _ fun _ hk => ne_of_far h hx ha hj hk

theorem code_addr {P : Prog Reg} (hP : P.Ok) {i : Nat} (hi : i < P.code.size) :
    (P.code.base + BitVec.ofNat 64 i).toNat = P.code.base.toNat + i := by
  have := hP.fits
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem off_add {a : BitVec 64} (h : a.toNat + 8 ≤ 2 ^ 64) {j : Nat} (hj : j < 8) :
    (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem MemOk.store {P : Prog Reg} (hP : P.Ok) {t : Nat} {m : Mem} {g : X64.MemFn} (h : MemOk P t m g) (ht : t ≤ P.hi)
    {a v : BitVec 64} (h1 : P.lo ≤ a.toNat) (h2 : a.toNat + 8 ≤ t) : MemOk P t m (X64.storeRaw g .q a v) := by
  have hh := hP.hi
  have hf : a.toNat + 8 ≤ 2 ^ 64 := by omega
  have hin : ∀ j : Nat, j < 8 → Below P t (a + BitVec.ofNat 64 j) := by
    intro j hj
    unfold Below
    rw [off_add hf hj]
    omega
  refine ⟨h.ok, ?_, h.text, ?_, ?_, ?_, h.off, h.bare⟩
  · intro i hi
    rw [store_other _ _ _ _ ?_]
    · exact h.code i hi
    · intro j hj e
      have e := congrArg BitVec.toNat e
      rw [code_addr hP hi, off_add hf hj] at e
      rcases hP.apart with h3 | h3 <;> omega
  · intro r hr i hi
    have h3 := has_byte h.ok hr hi
    dsimp only
    rw [store_other _ _ _ _ fun j hj e => (h.off r hr _ h3).1 (by rw [e]; exact hin j hj)]
    exact h.agree r hr i hi
  · exact fun x h3 h4 => store_some _ _ _ _ (h.stack x h3 h4)
  · intro x hx
    rw [store_other _ _ _ _ ?_]
    · exact h.guard x hx
    · intro j hj e
      have h3 := hx.2
      rw [e, off_add hf hj] at h3
      omega

theorem MemOk.mapped {P : Prog Reg} {t : Nat} {m : Mem} {g : X64.MemFn} (h : MemOk P t m g) {a : BitVec 64}
    (h1 : P.lo ≤ a.toNat) (h2 : a.toNat + 8 ≤ P.hi) (hh : P.hi < 2 ^ 64) :
    ∀ j : Nat, j < 8 → ∃ b : BitVec 8, g (a + BitVec.ofNat 64 j) = some b := by
  intro j hj
  have e := off_add (a := a) (by omega) hj
  exact h.stack _ (by omega) (by omega)

theorem MemOk.unmapped {P : Prog Reg} {t : Nat} {m : Mem} {g : X64.MemFn} (h : MemOk P t m g) {a : BitVec 64}
    (h1 : P.lo ≤ a.toNat + P.guard) (h2 : a.toNat < P.lo) : X64.mapped g a 8 = false := by
  cases hm : X64.mapped g a 8 with
  | false => rfl
  | true =>
    obtain ⟨b, hb⟩ := X64Leaf.mapped_iff.mp hm 0 (by decide)
    rw [BitVec.add_zero, h.guard a ⟨h1, h2⟩] at hb
    cases hb

end Leaf

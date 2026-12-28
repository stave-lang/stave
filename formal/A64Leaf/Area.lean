import A64Leaf.AggOut
import Leaf.LowerRef

set_option autoImplicit false

namespace A64Leaf.Low

open Leaf.Agg (Over roomMem room_over nonzero_of_has)
open Leaf.Lower (Shown)
open A64Leaf.Agg (Space MemHolds mem_room)

def asU8 (b : Option (BitVec 8)) : UInt8 := UInt8.ofNat (b.getD 0#8).toNat

def fill (g : BitVec 64 → Option (BitVec 8)) (A : BitVec 64) (m : Ir.Mem) : Nat → Ir.Mem
  | 0 => m
  | i + 1 => (fill g A m i).poke (A + BitVec.ofNat 64 i) (some (asU8 (g (A + BitVec.ofNat 64 i))))

theorem fill_live (g : BitVec 64 → Option (BitVec 8)) (A : BitVec 64) (m : Ir.Mem) : ∀ n, (fill g A m n).live = m.live
  | 0 => rfl
  | n + 1 => (Ir.Mem.poke_live _ _ _).trans (fill_live g A m n)

theorem fill_thread (g : BitVec 64 → Option (BitVec 8)) (A : BitVec 64) (m : Ir.Mem) : ∀ n, (fill g A m n).thread = m.thread
  | 0 => rfl
  | n + 1 => (Ir.Mem.poke_thread _ _ _).trans (fill_thread g A m n)

theorem fill_other {g : BitVec 64 → Option (BitVec 8)} {A : BitVec 64} {m : Ir.Mem} {a : BitVec 64} : ∀ {n : Nat},
    (∀ i, i < n → a ≠ A + BitVec.ofNat 64 i) → (fill g A m n).byte a = m.byte a
  | 0, _ => rfl
  | n + 1, h => by
    unfold fill
    rw [Ir.Mem.poke_byte, ite_eq_right fun he => h n (Nat.lt_succ_self n) he.symm]
    exact fill_other fun i hi => h i (Nat.lt_succ_of_lt hi)

theorem fill_at {g : BitVec 64 → Option (BitVec 8)} {A : BitVec 64} {m : Ir.Mem} : ∀ {n : Nat} {i : Nat}, i < n →
    (fill g A m n).byte (A + BitVec.ofNat 64 i) = some (asU8 (g (A + BitVec.ofNat 64 i)))
  | n + 1, i, hi => by
    unfold fill
    rw [Ir.Mem.poke_byte]
    split
    · rename_i he; rw [he]
    · rename_i hne
      have : i ≠ n := fun h => hne (by rw [h])
      exact fill_at (by omega)

def areaMem (g : BitVec 64 → Option (BitVec 8)) (m : Ir.Mem) (a : BitVec 64 × Nat) : Ir.Mem := fill g a.1 (roomMem m a.1 a.2) a.2

theorem u8_same (b : BitVec 8) : u8ToBv (UInt8.ofNat b.toNat) = b := by
  apply BitVec.eq_of_toNat_eq
  unfold u8ToBv
  have := b.isLt
  simp [UInt8.toNat_ofNat]

theorem over_trans {a b c : Ir.Mem} (h : Over a b) (k : Over b c) : Over a c where
  live r hr hz := k.live r (h.live r hr hz) hz
  same x hx := by
    obtain ⟨r, h1, h2⟩ := hx
    have hz : r.size ≠ 0 := by simpa using nonzero_of_has h2
    exact (k.same x ⟨r, h.live r h1 hz, h2⟩).trans (h.same x ⟨r, h1, h2⟩)
  thread := k.thread.trans h.thread

theorem over_refl (m : Ir.Mem) : Over m m := ⟨fun _ h _ => h, fun _ _ => rfl, rfl⟩

section Area

variable {L : Layout} {c : Code} {m : Ir.Mem} {s : A64.State} {a : BitVec 64 × Nat}

theorem area_over (S : Space L c m s a.1 a.2) : Over m (areaMem s.mem m a) where
  live r hr hz := by unfold areaMem; rw [fill_live]; exact room_over.live r hr hz
  same x hx := by
    unfold areaMem
    rw [fill_other fun i hi he => ?_]
    · exact room_over.same x hx
    · obtain ⟨r, h1, h2⟩ := hx
      rw [he, (S.free i hi).2.2.2.2 r h1] at h2
      cases h2
  thread := by unfold areaMem; rw [fill_thread]; rfl

theorem area_holds (hL : L.Ok c) (H : MemHolds L c m s) (S : Space L c m s a.1 a.2) : MemHolds L c (areaMem s.mem m a) s := by
  have R := mem_room hL H S
  have hlive : (areaMem s.mem m a).live = (roomMem m a.1 a.2).live := fill_live _ _ _ _
  have hr0 : (⟨a.1, a.2, .slot⟩ : Ir.Region) ∈ (roomMem m a.1 a.2).live := List.mem_cons_self
  have inn : ∀ i, i < a.2 → (⟨a.1, a.2, .slot⟩ : Ir.Region).has (a.1 + BitVec.ofNat 64 i) 1 = true := fun i hi =>
    A64Leaf.has_of_byte S.fits hi
  refine ⟨⟨by rw [hlive]; exact R.ok.apart, by rw [hlive]; exact R.ok.fits, fun x b hb => ?_⟩,
    ⟨by unfold areaMem; rw [fill_thread]; exact R.disjoint.thread, fun r hr => R.disjoint.apart r (by rw [← hlive]; exact hr)⟩, R.code,
    fun r hr hk i hi => ?_, R.frame, fun r hr i hi => ?_⟩
  · rw [hlive]
    by_cases hx : ∃ i, i < a.2 ∧ x = a.1 + BitVec.ofNat 64 i
    · obtain ⟨i, hi, rfl⟩ := hx
      exact ⟨_, hr0, inn i hi⟩
    · unfold areaMem at hb
      rw [fill_other fun i hi he => hx ⟨i, hi, he⟩] at hb
      exact R.ok.tidy x b hb
  · rw [hlive] at hr
    have h3 := R.text r hr hk i hi
    dsimp only at h3 ⊢
    have hb : (areaMem s.mem m a).byte (r.base + BitVec.ofNat 64 i) = (roomMem m a.1 a.2).byte (r.base + BitVec.ofNat 64 i) := by
      unfold areaMem
      refine fill_other fun j hj he => ?_
      rcases List.mem_cons.mp hr with rfl | hr
      · cases hk
      · have hr1 := (List.mem_filter.mp hr).1
        have := (S.free j hj).2.2.2.2 r hr1
        rw [← he, A64Leaf.has_of_byte (H.ok.fits r hr1) hi] at this
        cases this
    rw [hb]
    exact h3
  · rw [hlive] at hr
    obtain ⟨h1, h2⟩ := R.agree r hr i hi
    refine ⟨h1, fun b hb => ?_⟩
    by_cases hx : ∃ j, j < a.2 ∧ r.base + BitVec.ofNat 64 i = a.1 + BitVec.ofNat 64 j
    · obtain ⟨j, hj, he⟩ := hx
      rw [he] at hb h1 ⊢
      unfold areaMem at hb
      rw [fill_at hj] at hb
      cases hb
      obtain ⟨x, hx⟩ := h1
      rw [hx]
      exact congrArg some (u8_same x).symm
    · unfold areaMem at hb
      rw [fill_other fun j hj he => hx ⟨j, hj, he⟩] at hb
      exact h2 b hb

theorem area_shown (S : Space L c m s a.1 a.2) : Shown (areaMem s.mem m a) s.mem a where
  reach := by
    unfold Ir.Mem.reach
    split
    · rfl
    · rw [ite_eq_left]
      unfold areaMem
      rw [fill_live]
      refine List.any_eq_true.mpr ⟨⟨a.1, a.2, .slot⟩, List.mem_cons_self, ?_⟩
      unfold Ir.Region.has
      simp
  same j hj := by
    obtain ⟨b, hb⟩ := (S.free j hj).1
    refine ⟨_, fill_at hj, ?_⟩
    rw [hb]
    exact congrArg some (u8_same b).symm

end Area

theorem shown_over {m n : Ir.Mem} {g : BitVec 64 → Option (BitVec 8)} {a : BitVec 64 × Nat} (H : Shown m g a) (hk : m.Ok) (h : Over m n) : Shown n g a where
  reach := by
    have h1 := H.reach
    unfold Ir.Mem.reach at h1 ⊢
    split at h1
    · rename_i hz; rw [ite_eq_left hz]
    · rename_i hz
      rw [ite_eq_right hz]
      split at h1
      · rename_i ha
        obtain ⟨r, h2, h3⟩ := List.any_eq_true.mp ha
        rw [ite_eq_left]
        refine List.any_eq_true.mpr ⟨r, h.live r h2 fun h0 => ?_, h3⟩
        unfold Ir.Region.has at h3
        simp only [Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h3
        omega
      · split at h1 <;> cases h1
  same j hj := by
    obtain ⟨b, h1, h2⟩ := H.same j hj
    exact ⟨b, (h.same _ (hk.tidy _ b h1)).trans h1, h2⟩

def areasMem (g : BitVec 64 → Option (BitVec 8)) : Ir.Mem → List (BitVec 64 × Nat) → Ir.Mem
  | m, [] => m
  | m, a :: as => areasMem g (areaMem g m a) as

def Clear (L : Layout) (c : Code) (s : A64.State) : Ir.Mem → List (BitVec 64 × Nat) → Prop
  | _, [] => True
  | m, a :: as => Space L c m s a.1 a.2 ∧ Clear L c s (areaMem s.mem m a) as

theorem areas_ok {L : Layout} {c : Code} {s : A64.State} (hL : L.Ok c) : ∀ {as : List (BitVec 64 × Nat)} {m : Ir.Mem}, MemHolds L c m s → Clear L c s m as →
    MemHolds L c (areasMem s.mem m as) s ∧ Over m (areasMem s.mem m as) ∧ ∀ a ∈ as, Shown (areasMem s.mem m as) s.mem a
  | [], m, H, _ => ⟨H, over_refl m, nofun⟩
  | a :: as, m, H, h => by
    have H1 := area_holds hL H h.1
    obtain ⟨h1, h2, h3⟩ := areas_ok hL H1 h.2
    refine ⟨h1, over_trans (area_over h.1) h2, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · exact shown_over (area_shown h.1) H1.ok h2
    · exact h3 b hb

end A64Leaf.Low

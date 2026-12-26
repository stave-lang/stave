import IrCode.Eval
import IrCode.Wcheck
set_option autoImplicit false

namespace Ir.Code

theorem dist (x a : Word) : (x - a).toNat = (2 ^ 64 - a.toNat + x.toNat) % 2 ^ 64 := BitVec.toNat_sub _ _

theorem past (a : Word) (k : Nat) : (a + BitVec.ofNat 64 k).toNat = (a.toNat + k) % 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem dist_next {x a : Word} (e : a ≠ x) : (x - a).toNat = (x - (a + 1)).toNat + 1 := by
  have h := mt BitVec.eq_of_toNat_eq e
  have h1 := x.isLt
  have h2 := a.isLt
  have := past a 1
  rw [show a + BitVec.ofNat 64 1 = a + 1 from rfl] at this
  rw [dist, dist, this]
  omega

theorem dist_last (a : Word) : (a - (a + 1)).toNat = 2 ^ 64 - 1 := by
  have h2 := a.isLt
  have := past a 1
  rw [show a + BitVec.ofNat 64 1 = a + 1 from rfl] at this
  rw [dist, this]
  omega

theorem write_byte : ∀ (cs : Cells) (m : Mem) (a x : Word), cs.length ≤ 2 ^ 64 →
    (m.write a cs).byte x = if (x - a).toNat < cs.length then (cs.getD (x - a).toNat none) else m.byte x
  | [], m, a, x, _ => by simp [Mem.write]
  | c :: cs, m, a, x, h => by
    simp only [List.length_cons] at h
    rw [Mem.write, write_byte cs _ _ _ (by omega), Mem.poke_byte]
    by_cases e : a = x
    · subst e
      have h2 : (a - a).toNat = 0 := by simp
      rw [dist_last, ite_eq_right (by omega), ite_eq_left rfl, h2, ite_eq_left (by simp)]
      rfl
    · rw [dist_next e, List.length_cons]
      by_cases h2 : (x - (a + 1)).toNat < cs.length
      · rw [ite_eq_left h2, ite_eq_left (by omega)]; rfl
      · rw [ite_eq_right h2, ite_eq_right e, ite_eq_right (by omega)]

theorem write_thread (cs : Cells) : ∀ (m : Mem) (a : Word), (m.write a cs).thread = m.thread := by
  induction cs with
  | nil => intro _ _; rfl
  | cons c cs ih => intro m a; exact (ih _ _).trans (Mem.poke_thread m a c)

structure Room (m : Mem) (a : Word) (n : Nat) : Prop where
  fits : a.toNat + n ≤ 2 ^ 64
  live : ∃ r ∈ m.live, r.kind ≠ .text ∧ r.has a n = true

theorem Room.reach {m : Mem} {a : Word} {n : Nat} (h : Room m a n) (k size : Nat) (hk : k + size ≤ n) (w : Bool) :
    m.reach (a + BitVec.ofNat 64 k) size w = none := by
  obtain ⟨hf, r, hr, ht, hp⟩ := h
  unfold Mem.reach
  by_cases hs : size = 0
  · rw [ite_eq_left hs]
  · rw [ite_eq_right hs, ite_eq_left]
    refine List.any_eq_true.mpr ⟨r, hr, ?_⟩
    have e : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq, e] at hp ⊢
    exact ⟨by omega, by simp [ht]⟩

theorem Room.same {m n : Mem} {a : Word} {k : Nat} (h : Room m a k) (e : n.live = m.live) : Room n a k :=
  ⟨h.fits, by rw [e]; exact h.live⟩

theorem Room.start {m : Mem} {a : Word} {n : Nat} (h : Room m a n) (size : Nat) (hk : size ≤ n) (w : Bool) :
    m.reach a size w = none := by simpa using h.reach 0 size (by omega) w

theorem away {a x : Word} {k l : Nat} (h : ¬ (k ≤ (x - a).toNat ∧ (x - a).toNat < k + l)) (hk : k + l ≤ 2 ^ 64) :
    ¬ (x - (a + BitVec.ofNat 64 k)).toNat < l := by
  have h1 := x.isLt
  have h2 := a.isLt
  rw [dist] at h
  rw [dist, past]
  omega

theorem write_away {m : Mem} {a x : Word} {cs : Cells} {k : Nat} (h : ¬ (k ≤ (x - a).toNat ∧ (x - a).toNat < k + cs.length))
    (hk : k + cs.length ≤ 2 ^ 64) : (m.write (a + BitVec.ofNat 64 k) cs).byte x = m.byte x := by
  rw [write_byte _ _ _ _ (by omega), ite_eq_right (away h hk)]

end Ir.Code

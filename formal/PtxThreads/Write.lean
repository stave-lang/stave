import PtxThreads.Barrier

namespace PtxThreads

variable {n : Nat} {Loc Byte Key W A : Type}

namespace Core

structure Owned (C : Core n Loc Byte Key W A) where
  mine : Fin n → Loc → Prop
  ok : Fin n → C.L → Prop
  apart : ∀ i j x, i ≠ j → mine i x → ¬ mine j x
  writes : ∀ i l x, ok i l → C.writes l x → mine i x
  reads : ∀ i l x, ok i l → C.reads l x → ∀ j, j ≠ i → ¬ mine j x
  step : ∀ i l l' m m', ok i l → C.step l m = some (l', m') → ok i l'
  take : ∀ i l l' w, ok i l → C.take l w = some l' → ok i l'

variable {C : Core n Loc Byte Key W A}

theorem gives_take {f : Fin n → Option C.L} {j : Fin n} {l l' : C.L} (h : f j = some l) (g : C.gives f j = some l') :
    ∃ w, C.take l w = some l' := by
  unfold gives at g
  rw [h, Option.bind_some] at g
  split at g
  · obtain ⟨u, _, hu⟩ := Option.bind_eq_some_iff.1 g
    exact ⟨u, hu⟩
  · cases g

def Owned.All (O : C.Owned) (b : Block C.machine) : Prop := ∀ i l, b.thr i = some l → O.ok i l

theorem Owned.keeps (O : C.Owned) {b b' : Block C.machine} {a : Lab n} (h : O.All b) (s : Step C.machine b a b') :
    O.All b' := by
  intro j l t
  cases s with
  | @own i l0 l' m' t0 s0 o =>
    cases hj : one i j
    · exact h j l ((over_other (g := fun _ => _) hj).symm.trans t)
    · cases one_iff.1 hj
      have e := (over_same (g := fun _ => some l') (t := b.thr) hj).symm.trans t
      cases Option.some.inj e
      exact O.step _ _ _ _ _ (h _ _ t0) o
  | @fin i l0 t0 s0 =>
    cases hj : one i j
    · exact h j l ((over_other (g := fun _ => _) hj).symm.trans t)
    · have e := (over_same (g := fun _ => (none : Option C.L)) (t := b.thr) hj).symm.trans t
      cases e
  | @meet i l0 who c g t0 s0 w r hg =>
    cases hj : alive who b.thr j
    · exact h j l ((over_other hj).symm.trans t)
    · have e : g j = some l := (over_same (t := b.thr) hj).symm.trans t
      have hg' : C.meet who (only who b.thr) = some g := hg
      unfold meet at hg'
      split at hg'
      · cases hg'
        obtain ⟨wj, l1, t1⟩ := alive_iff.1 hj
        have e1 : only who b.thr j = some l1 := (over_same wj).trans t1
        obtain ⟨u, hu⟩ := gives_take e1 e
        exact O.take _ _ _ _ (h j l1 t1) hu
      · cases hg'

theorem Owned.later (O : C.Owned) {i j : Fin n} {l : C.L} {b : Block C.machine} {ls : List (Lab n)}
    (h : Later C.machine i j l b ls) (ho : O.All b) : O.ok j l := by
  induction h with
  | here t => exact ho _ _ t
  | later s _ _ ih => exact ih (O.keeps ho s)

theorem Owned.free (O : C.Owned) {b : Block C.machine} {ls : List (Lab n)} (h : O.All b) : ¬ C.Touch b ls := by
  intro r
  induction r with
  | @here b b' i j l l' ls t s ne la hc _ =>
    have h1 := h i l t
    have h2 := O.later la (O.keeps h s)
    obtain ⟨x, ⟨hw, hr | hr⟩ | ⟨hw, hr | hr⟩⟩ := hc
    · exact O.reads j l' x h2 hr i (Ne.symm ne) (O.writes i l x h1 hw)
    · exact O.apart i j x (Ne.symm ne) (O.writes i l x h1 hw) (O.writes j l' x h2 hr)
    · exact O.reads i l x h1 hr j ne (O.writes j l' x h2 hw)
    · exact O.apart i j x (Ne.symm ne) (O.writes i l x h1 hr) (O.writes j l' x h2 hw)
  | there s _ ih => exact ih (O.keeps h s)

end Core

def Cell (base size idx x : Nat) : Prop := base + idx * size ≤ x ∧ x < base + idx * size + size

theorem cell_apart {base size i j x : Nat} (h : Cell base size i x) (hj : Cell base size j x) : i = j := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := hj
  rcases Nat.lt_trichotomy i j with h | h | h
  · have := Nat.mul_le_mul_right size (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this; omega
  · exact h
  · have := Nat.mul_le_mul_right size (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this; omega

theorem cell_inside {base size len idx x : Nat} (hi : idx < len) (h : Cell base size idx x) :
    base ≤ x ∧ x < base + len * size := by
  obtain ⟨h1, h2⟩ := h
  have := Nat.mul_le_mul_right size (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at this
  omega

theorem pair_inj {k a b a' b' : Nat} (ha : a < k) (ha' : a' < k) (h : b * k + a = b' * k + a') : a = a' ∧ b = b' := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
  have e1 : (b * k + a) % k = a := by rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt ha
  have e2 : (b' * k + a') % k = a' := by rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt ha'
  have e3 : (b * k + a) / k = b := by rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt ha, Nat.add_zero]
  have e4 : (b' * k + a') / k = b' := by rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt ha', Nat.add_zero]
  rw [h] at e1 e3
  exact ⟨e1.symm.trans e2, e3.symm.trans e4⟩

structure Out where
  base : Nat
  size : Nat
  len : Nat

def Out.at1 (y : Out) (g : Nat) : Option Nat := if g < y.len then some g else none

def Out.at2 (y : Out) (nx ny gx gy : Nat) : Option Nat :=
  if gx < nx ∧ gy < ny ∧ gy * nx + gx < y.len then some (gy * nx + gx) else none

theorem at1_inj {y : Out} {g g' e : Nat} (h : y.at1 g = some e) (h' : y.at1 g' = some e) : g = g' := by
  unfold Out.at1 at h h'
  split at h <;> split at h' <;> simp_all

theorem at2_inj {y : Out} {nx ny gx gy gx' gy' e : Nat} (h : y.at2 nx ny gx gy = some e)
    (h' : y.at2 nx ny gx' gy' = some e) : gx = gx' ∧ gy = gy' := by
  unfold Out.at2 at h h'
  split at h <;> split at h' <;> simp only [Option.some.injEq, reduceCtorEq] at h h'
  rename_i h1 h2
  exact pair_inj h1.1 h2.1 (h.trans h'.symm)

theorem at1_slots (y : Out) (i j : Fin n) (e : Nat) (h : y.at1 i = some e) (h' : y.at1 j = some e) : i = j :=
  Fin.ext (at1_inj h h')

theorem global_inj {b k k' c c' : Nat} (h : k < b) (h' : k' < b) (e : c * b + k = c' * b + k') : k = k' ∧ c = c' :=
  pair_inj h h' e

theorem at2_slots {y : Out} {nx ny bx ey : Nat} {cx cy kx ky cx' cy' kx' ky' e : Nat} (hx : kx < bx) (hx' : kx' < bx)
    (hy : ky < ey) (hy' : ky' < ey) (h : y.at2 nx ny (cx * bx + kx) (cy * ey + ky) = some e)
    (h' : y.at2 nx ny (cx' * bx + kx') (cy' * ey + ky') = some e) : (cx, cy, kx, ky) = (cx', cy', kx', ky') := by
  obtain ⟨e1, e2⟩ := at2_inj h h'
  obtain ⟨rfl, rfl⟩ := global_inj hx hx' e1
  obtain ⟨rfl, rfl⟩ := global_inj hy hy' e2
  rfl

namespace Core

variable {Loc Byte Key W A : Type}

structure OutKernel (C : Core n Loc Byte Key W A) where
  y : Out
  glob : Nat → Loc
  bound : Nat
  fits : y.base + y.len * y.size ≤ bound
  globInj : ∀ {a b}, a < bound → b < bound → glob a = glob b → a = b
  slot : Fin n → Option Nat
  distinct : ∀ i j e, slot i = some e → slot j = some e → i = j
  ok : Fin n → C.L → Prop
  writes : ∀ i l x, ok i l → C.writes l x → ∃ e a, slot i = some e ∧ Cell y.base y.size e a ∧ x = glob a
  reads : ∀ i l x, ok i l → C.reads l x → ∀ e a, e < y.len → Cell y.base y.size e a → x ≠ glob a
  inside : ∀ i e, slot i = some e → e < y.len
  step : ∀ i l l' m m', ok i l → C.step l m = some (l', m') → ok i l'
  take : ∀ i l l' w, ok i l → C.take l w = some l' → ok i l'

def OutKernel.owned {C : Core n Loc Byte Key W A} (O : C.OutKernel) : C.Owned where
  mine i x := ∃ e a, O.slot i = some e ∧ Cell O.y.base O.y.size e a ∧ x = O.glob a
  ok := O.ok
  apart := by
    rintro i j x ne ⟨e, a, h1, h2, h3⟩ ⟨e', a', h1', h2', h3'⟩
    have b1 := (cell_inside (O.inside i e h1) h2).2
    have b2 := (cell_inside (O.inside j e' h1') h2').2
    have b3 := O.fits
    cases O.globInj (by omega) (by omega) (h3.symm.trans h3')
    cases cell_apart h2 h2'
    exact ne (O.distinct i j e h1 h1')
  writes := O.writes
  reads := by
    rintro i l x h hr j _ ⟨e, a, h1, h2, h3⟩
    exact O.reads i l x h hr e a (O.inside j e h1) h2 h3
  step := O.step
  take := O.take

theorem out_rule {C : Core n Loc Byte Key W A} (O : C.OutKernel) {b f c : Block C.machine} {ls ks : List (Lab n)}
    (h0 : ∀ i l, b.thr i = some l → O.ok i l) (h : Run C.machine b ls f) (hf : Final f)
    (h' : Run C.machine b ks c) (hc : Final c) : c.mem = f.mem :=
  C.same_memory h hf (O.owned.free h0) h' hc

end Core

end PtxThreads

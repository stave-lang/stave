import A64Run.OutSound

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

structure Stand (img : Mem) (depth : Nat) (V : BitVec 64 → Prop) (s0 t : State) (P : BitVec 64 → Prop) : Prop where
  room : ∃ k, k ≤ depth ∧ k % 16 = 0 ∧ t.sp = s0.sp - BitVec.ofNat 64 k ∧ ∀ a, P a → V a ∨ (a - t.sp).toNat < k
  code : ∀ a b, img a = some b → t.mem a = some b
  mapped : ∀ a, (s0.mem a).isSome = true → (t.mem a).isSome = true

open Classical in
noncomputable def cut (P : BitVec 64 → Prop) (m : Mem) : Mem := fun a => if P a then m a else none

theorem cut_some {P : BitVec 64 → Prop} {m : Mem} {a : BitVec 64} {b : BitVec 8} (h : cut P m a = some b) : P a ∧ m a = some b := by
  unfold cut at h
  split at h
  · exact ⟨by assumption, h⟩
  · cases h

theorem cut_in {P : BitVec 64 → Prop} {m : Mem} {a : BitVec 64} (h : P a) : cut P m a = m a := by
  unfold cut
  exact ite_eq_left h

theorem cut_isSome {P : BitVec 64 → Prop} {m : Mem} {a : BitVec 64} (h : (cut P m a).isSome = true) : P a := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h
  exact (cut_some hb).1

theorem below_in {sp a : BitVec 64} {k d depth below : Nat} (hk : k ≤ depth) (hd : d ≤ below) (hl : depth + below < 2 ^ 64)
    (h : InStack (sp - BitVec.ofNat 64 k) d a) : InStack sp (depth + below) a := by
  unfold InStack bottom at *
  have e1 : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e2 : (BitVec.ofNat 64 d).toNat = d := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e3 : (BitVec.ofNat 64 (depth + below)).toNat = depth + below := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  generalize BitVec.ofNat 64 k = kk at *
  generalize BitVec.ofNat 64 d = dd at *
  generalize BitVec.ofNat 64 (depth + below) = ll at *
  bv_omega

theorem above_in {sp a : BitVec 64} {k depth below : Nat} (hk : k ≤ depth) (hl : depth + below < 2 ^ 64)
    (h : (a - (sp - BitVec.ofNat 64 k)).toNat < k) : InStack sp (depth + below) a := by
  unfold InStack bottom at *
  have e1 : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e3 : (BitVec.ofNat 64 (depth + below)).toNat = depth + below := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  generalize BitVec.ofNat 64 k = kk at *
  generalize BitVec.ofNat 64 (depth + below) = ll at *
  bv_omega

theorem above_out {sp a : BitVec 64} {k d : Nat} (hl : k + d < 2 ^ 64) (h : (a - sp).toNat < k) : ¬ InStack sp d a := by
  unfold InStack bottom
  have e1 : (BitVec.ofNat 64 d).toNat = d := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  generalize BitVec.ofNat 64 d = dd at *
  bv_omega

section

variable {img : Mem} {base entry : BitVec 64} {depth below d : Nat} {V : BitVec 64 → Prop} {s0 t : State} {P : BitVec 64 → Prop}

theorem Stand.pre (h : Stand img depth V s0 t P) (hp : Pre img base (depth + below) s0) (hd : d ≤ below) (hl : depth + below < 2 ^ 64)
    (he : entry.toNat % 4 = 0) (hpc : t.pc = entry) : Pre img entry d t := by
  obtain ⟨k, hk, h16, hsp, _⟩ := h.room
  refine ⟨hpc, he, ?_, h.code, fun a b hb hin => ?_, fun a ha => ?_⟩
  · have := hp.spAligned
    have e1 : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [hsp]
    generalize BitVec.ofNat 64 k = kk at *
    bv_omega
  · rw [hsp] at hin
    exact hp.apart a b hb (below_in hk hd hl hin)
  · rw [hsp] at ha
    exact h.mapped a (hp.stack a (below_in hk hd hl ha))

theorem Stand.lends (h : Stand img depth V s0 t P) (hp : Pre img base (depth + below) s0) (hM : ∀ a, V a → ¬ InStack s0.sp (depth + below) a ∧ img a = none)
    (hd : d ≤ below) (hl : depth + below < 2 ^ 64) : Lends img d t (cut P t.mem) := by
  obtain ⟨k, hk, h16, hsp, hheld⟩ := h.room
  refine ⟨fun a b hb => (cut_some hb).2, fun a ha hin => ?_, fun a ha => ?_⟩
  · rcases hheld a (cut_isSome ha) with h1 | h1
    · rw [hsp] at hin
      exact (hM a h1).1 (below_in hk hd hl hin)
    · exact above_out (by omega) h1 hin
  · rcases hheld a (cut_isSome ha) with h1 | h1
    · exact (hM a h1).2
    · cases hi : img a with
      | none => rfl
      | some b =>
        rw [hsp] at h1
        exact absurd (above_in hk hl h1) (hp.apart a b hi)

end

structure Came (img : Mem) (keep : List Nat) (M M' : Mem) (t u : State) : Prop where
  pc : u.pc = gpr t 30
  sp : u.sp = t.sp
  regs : ∀ r, r ∈ keep → gpr u r = gpr t r
  fregs : ∀ r, r ∈ keep → 64 ≤ r → r < 96 → low64 u (r - 64) = low64 t (r - 64)
  buf : ∀ a b, M' a = some b → u.mem a = some b
  code : ∀ a b, img a = some b → t.mem a = some b → u.mem a = some b
  mapped : ∀ a, (t.mem a).isSome = true → (u.mem a).isSome = true

theorem code_of_rest {img : Mem} {d : Nat} {t u : State} {M : Mem} {entry : BitVec 64} (hp : Pre img entry d t) (hM : Lends img d t M)
    (h : ∀ a, ¬ InStack t.sp d a → M a = none → u.mem a = t.mem a) : ∀ a b, img a = some b → t.mem a = some b → u.mem a = some b := by
  intro a b hb ht
  rw [h a (hp.apart a b hb) (by
    cases hc : M a with
    | none => rfl
    | some c =>
      have := hM.code a (by rw [hc]; rfl)
      rw [this] at hb
      cases hb)]
  exact ht

theorem came_of {img : Mem} {d : Nat} {keep : List Nat} {t u : State} {M M' : Mem} {f : Loose} {W : BitVec 64 → Prop} (h : OPost W d keep f M M' t u) (hf : f.h = false)
    (hc : ∀ a b, img a = some b → t.mem a = some b → u.mem a = some b) : Came img keep M M' t u :=
  ⟨h.pc, h.sp, h.regs, h.fregs, h.buf, hc, fun a => h.mapped a (.inl hf)⟩

theorem Came.same {img : Mem} {keep : List Nat} {t u : State} {P : BitVec 64 → Prop} {M' : Mem} (h : Came img keep (cut P t.mem) M' t u) {a : BitVec 64}
    (ha : P a) (hm : (t.mem a).isSome = true) (hk : M' a = cut P t.mem a) : u.mem a = t.mem a := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 hm
  rw [cut_in ha, hb] at hk
  rw [h.buf a b hk, hb]

end A64Run

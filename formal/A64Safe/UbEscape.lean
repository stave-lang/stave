import A64Safe.UbLive

set_option autoImplicit false

namespace A64Safe.Ub

open A64 A64Run

def NotBanned (W : World) (banned : List Root) (os : List (Root × Int × Int)) (v : BitVec 64) : Prop :=
  ∃ o, o ∈ os ∧ o.1 ∉ banned ∧ From W.R o v

structure NoEscape (W : World) (D : Nat) (banned : List Root) (os : List (Root × Int × Int)) (retSafe : Bool) (t : State) : Prop where
  put : ∀ r, r ∈ keeps t → (∀ x, x ∈ touches t → InOwn W D x) ∨ NotBanned W banned os (gpr t r.toNat)
  give : retSafe = true → returns t = true → NotBanned W banned os (gpr t 0)

def safeA (banned : List Root) (os : List (Root × Int × Int)) (a : AV) : Bool :=
  os.any fun o => decide (o.1 = a.root ∧ o.1 ∉ banned ∧ o.2.1 ≤ a.lo ∧ a.hi ≤ o.2.2)

def escapeChk (c : Cfg) (D : Nat) (banned : List Root) (os : List (Root × Int × Int)) (retSafe : Bool) (i : Nat) (A : St) : Bool :=
  match c.code[i]? with
  | none => false
  | some sl =>
    let l := accs c.al A sl
    ((keepS sl).all fun r => (l.all (inA D)) || safeA banned os (valA A r.toNat)) &&
      (!retSafe || !retS sl || safeA banned os (at_ A.x 0))

theorem safeA_ok {W : World} {banned : List Root} {os : List (Root × Int × Int)} {a : AV} {v : BitVec 64}
    (h : safeA banned os a = true) (ha : a.Has W.R v) : NotBanned W banned os v := by
  obtain ⟨o, h1, h2⟩ := List.any_eq_true.mp h
  obtain ⟨e, n, l, u⟩ := of_decide_eq_true h2
  exact ⟨o, h1, n, from_ok ha e l u⟩

theorem no_arena_escape {c : Cfg} {inv : List (Nat × St)} {chk : Nat → St → Bool} {fuel D : Nat}
    {banned : List Root} {os : List (Root × Int × Int)} {retSafe : Bool}
    (hc : check c inv chk fuel = true)
    (hk : ∀ i A, chk i A = true → escapeChk c D banned os retSafe i A = true)
    {W : World} (h : Starts c W) {t : State} (hg : Goes c W t) :
    NoEscape W D banned os retSafe t := by
  obtain ⟨i, A, f, l, h1, h2, h3, h4, _⟩ := walk_sound hc h hg
  have hs := List.getElem?_eq_getElem (next_len h4)
  have k := hk i A h3
  unfold escapeChk at k
  rw [hs] at k
  simp only [Bool.and_eq_true] at k
  obtain ⟨k1, k2⟩ := k
  obtain ⟨d1, d2, _⟩ := slot_decode (h.placed _ _ hs) h1 (goes_img h hg)
  refine ⟨fun r hr => ?_, fun hp hr => ?_⟩
  · have k := List.all_eq_true.mp k1 r (d1 r hr)
    rw [Bool.or_eq_true] at k
    rcases k with k | k
    · refine Or.inl fun x hx => ?_
      obtain ⟨y, h5, h6⟩ := accs_ok h.ok h2 h1 (h.placed _ _ hs) (goes_img h hg) hx
      have a := of_decide_eq_true (List.all_eq_true.mp k y h5)
      obtain ⟨d, b1, b2, b3⟩ := own_at h6.1 a.1
      have := h6.2.2.1
      exact ⟨d, by omega, by omega, b3⟩
    · refine Or.inr (safeA_ok k ?_)
      unfold valA
      split
      · next hr => exact h2.x _ hr
      · next hr =>
        have : gpr t r.toNat = 0#64 := by unfold gpr; rw [dite_eq_right hr]
        rw [this]
        exact has_lit h.ok.num 0 _ ⟨0, by simp⟩
  · rw [Bool.or_eq_true, Bool.or_eq_true] at k2
    rcases k2 with (k | k) | k
    · rw [hp] at k; cases k
    · rw [d2 hr] at k; cases k
    · exact safeA_ok k (h2.x 0 (by decide))

end A64Safe.Ub

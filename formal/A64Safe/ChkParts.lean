import A64Safe.ChkOnce

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Chk

open A64 A64Run

def madeOf (c : Cfg) (P : List Nat) (z : Nat) (bs : List Blk) (L : List Want) : Option (List Q) := match qsFrom L P z c.base 0 bs with
  | none => none
  | some qs => raiseFrom c 0 qs

def startsOk (c : Cfg) (pre : Ask) : Bool := match c.ps[0]?, c.invs[0]? with
  | some ws, some I => free ws I.bs pre.rs && I.fs.all (fun f => pre.fs.contains f && rankBelow ws.length [(f.w, f.l)]) && decide (I.z = 0 ∧ I.up = [])
  | _, _ => false

def restOk (c : Cfg) (P : List Nat) (z : Nat) (bs : List Blk) (pre : Ask) (L : List Want) : Bool :=
  (madeOf c P z bs L).isSome && decide (0 < c.ps.length) && startsOk c pre && c.cs.isEmpty && (c.cellsAt 0).isEmpty && c.sk.all fun x => decide (numOf x < 3)

def partOk (c : Cfg) (P : List Nat) (z : Nat) (bs : List Blk) (L : List Want) (h : Nat) : Bool := match madeOf c P z bs L with
  | none => false
  | some qs => headOk c h (split c (body (opened c.ps 0 qs) h))

def Parts (c : Cfg) (P : List Nat) (z : Nat) (bs : List Blk) (L : List Want) (a n : Nat) : Prop := ∀ h, a ≤ h → h < n → partOk c P z bs L h = true

theorem parts_nil {c : Cfg} {P : List Nat} {z : Nat} {bs : List Blk} {L : List Want} {n : Nat} : Parts c P z bs L n n :=
  fun _ h1 h2 => absurd h2 (Nat.not_lt.2 h1)

theorem parts_cons {c : Cfg} {P : List Nat} {z : Nat} {bs : List Blk} {L : List Want} {a n : Nat} (h : partOk c P z bs L a = true)
    (t : Parts c P z bs L (a + 1) n) : Parts c P z bs L a n := fun i h1 h2 => by
  rcases Nat.lt_or_eq_of_le h1 with h3 | h3
  · exact t i h3 h2
  · exact h3 ▸ h

theorem clean_parts {c : Cfg} {P : List Nat} {z : Nat} {bs : List Blk} {pre : Ask} {L : List Want} (h0 : restOk c P z bs pre L = true)
    (h1 : Parts c P z bs L 0 c.ps.length) : clean c P z bs pre L = true := by
  unfold restOk at h0
  simp only [Bool.and_eq_true] at h0
  obtain ⟨⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h0
  unfold clean
  unfold Parts partOk at h1
  unfold madeOf at h2 h1
  split at h2
  · cases h2
  · rename_i qs hq
    rw [hq] at h1
    rw [hq]
    dsimp only at h1 ⊢
    cases hr : raiseFrom c 0 qs with
    | none => rw [hr] at h2; cases h2
    | some qs' =>
      rw [hr] at h1
      dsimp only at h1 ⊢
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
      refine ⟨⟨⟨?_, h5⟩, h6⟩, h7⟩
      show (decide (0 < c.ps.length) && (List.range c.ps.length).all (fun h => headOk c h (split c (body (opened c.ps 0 qs') h))) && startsOk c pre) = true
      rw [Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨h3, List.all_eq_true.2 fun h hh => h1 h (Nat.zero_le _) (List.mem_range.1 hh)⟩, h4⟩

end A64Safe.Chk

#print axioms A64Safe.Chk.clean_parts

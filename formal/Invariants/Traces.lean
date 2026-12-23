import Invariants.Compose

open Model
open Checked (upd)

namespace Invariants.Flow

def vecMem : Mem := ⟨[⟨true, [⟨some 7, [([0], .active)]⟩, ⟨some 5, [([0], .active)]⟩, ⟨some 8, [([0], .active)]⟩]⟩], 1⟩

def vecPlace : Place := ⟨⟨0, 0, [1, 0]⟩, 1⟩

def vecArgs : List Arg := [.ref ⟨0, 0, [0]⟩ 3 .reserved]

theorem vecMem_fresh : vecMem.Fresh := by
  intro b o s hs e he n hn
  match b, o with
  | 0, 0 | 0, 1 | 0, 2 =>
    cases hs
    simp only [List.mem_singleton] at he
    subst he
    simp only [List.mem_singleton] at hn
    subst hn
    decide
  | 0, o + 3 => cases hs
  | b + 1, o => cases hs

theorem vecArgs_known : ∀ x ∈ vecArgs, Known vecMem x.ptr.tag := by
  intro x hx
  simp only [vecArgs, List.mem_singleton] at hx
  subst hx
  refine ⟨fun k hk => ?_, by decide⟩
  simp only [Arg.ptr, List.mem_singleton] at hk
  subst hk
  decide

def held (a b c : Nat) (p q : Perm) : Mem :=
  ⟨[⟨true, [⟨some a, [([1, 0], p), ([0], .active)]⟩, ⟨some b, [([1, 0], q), ([0], .active)]⟩,
    ⟨some c, [([1, 0], .reserved), ([0], .active)]⟩]⟩], 2⟩

theorem vec_entered : enter vecMem vecArgs = some ([⟨0, 0, [1, 0]⟩], held 7 5 8 .reserved .reserved) := by decide

def opened (P : Prog) : Conf :=
  ⟨(P[0]?.getD (⟨[], []⟩ : Block)).ops, (P[0]?.getD (⟨[], []⟩ : Block)).next, held 7 5 8 .reserved .reserved,
    arrived [⟨0, 0, [1, 0]⟩],
    fun _ => none, fun _ => False, fun _ => False⟩

def Differs (P : Prog) : Prop := ∃ (d p r : Nat) (rest : List Op) (next : List Nat) (m m' : Mem) (ptrs : Nat → Option Ptr)
    (vals : Nat → Option Nat) (K F : Tag → Prop) (q : Ptr) (v w : Nat),
  Steps P (opened P) ⟨.load d p (some r) :: rest, next, m, ptrs, vals, K, F⟩ ∧ ptrs p = some q ∧
    m.read q = some (w, m') ∧ vals r = some v ∧ w ≠ v

theorem refused_if_it_differs {P : Prog} (h : Differs P) (c : Cert) : accept P c 1 0 [0] false {} = false := by
  cases ha : accept P c 1 0 [0] false {} with
  | false => rfl
  | true =>
    obtain ⟨d, p, r, rest, next, m, m', ptrs, vals, K, F, q, v, w, hs, hq, hr, hv, hne⟩ := h
    have ⟨B, hB⟩ : ∃ B, P[0]? = some B := by
      cases hB : P[0]? with
      | some B => exact ⟨B, rfl⟩
      | none => simp only [accept, acceptAs, hB, Bool.and_false] at ha; cases ha
    simp only [opened, hB, Option.getD_some] at hs
    have := repeated_load_of_param (l := vecPlace) (n := 3) ha hB vecMem_fresh vecArgs_known (fun _ h => h.elim) vec_entered
      rfl rfl (by decide) hs hq hr
    rw [hv] at this
    cases this
    exact absurd rfl hne

theorem own_write_allowed {F O : Tag → Prop} {src : Nat → Option Ptr} {S : List (Nat × Nat)} {m₀ m : Mem} {p : Ptr}
    {v : Nat} (h : Born m₀ m O p.tag) : Allowed F O src S m₀ m (.deed (.access (.write p v))) :=
  ⟨fun _ _ e => (by cases e), fun q hw => .inl (by cases writes_by (.inl rfl) hw; exact h)⟩

def storesWhole : Prog := [⟨[.shift 1 0 1, .load 0 1 none, .store 0 [none, none], .load 1 1 (some 0)], []⟩]

theorem whole_store_differs : Differs storesWhole :=
  ⟨1, 1, 0, [], [], held 0 100 8 .active .active, held 0 100 8 .active .active, _, _, _, _, ⟨0, 1, [1, 0]⟩, 5, 100,
    .tail (.tail (.tail .refl (.shift (q := ⟨0, 0, [1, 0]⟩) rfl)) (.load (q := ⟨0, 1, [1, 0]⟩) (v := 5) rfl rfl))
      (.store (q := ⟨0, 0, [1, 0]⟩) (vs := [0, 100]) rfl
        ⟨rfl, fun i x h => by match i, h with | 0, h => cases h | 1, h => cases h | i + 2, h => simp at h⟩
        (.next (.inl rfl) (by intro _ _ e; cases e) (m₁ := held 0 5 8 .active .reserved) rfl
          (.next (.inl rfl) (by intro _ _ e; cases e) rfl .done))),
    rfl, rfl, rfl, by decide⟩

theorem whole_store_refused (c : Cert) : accept storesWhole c 1 0 [0] false {} = false :=
  refused_if_it_differs whole_store_differs c

def passesNumber : Prog :=
  [⟨[.shift 1 0 1, .load 0 1 none, .number 2 1, .call [] [] none, .load 1 1 (some 0)], []⟩]

theorem number_differs : Differs passesNumber :=
  ⟨1, 1, 0, [], [], held 7 100 8 .reserved .active, held 7 100 8 .reserved .active, _, _,
    fun τ => False ∨ τ = [1, 0], _, ⟨0, 1, [1, 0]⟩, 5, 100,
    .tail (.tail (.tail (.tail .refl (.shift (q := ⟨0, 0, [1, 0]⟩) rfl)) (.load (q := ⟨0, 1, [1, 0]⟩) (v := 5) rfl rfl))
      (.number (q := ⟨0, 1, [1, 0]⟩) (v := 4096) rfl))
      (.call (.move (e := .deed (.access (.write ⟨0, 1, [1, 0]⟩ 100))) (.self (.inl (.inr rfl)))
          (own_write_allowed (.known (.self (.inl (.inr rfl))))) rfl .stop) (fun _ _ h => by cases h)
        (fun τ h => .inl (.self (.inl h))) (fun τ h => .known (.self (.inl h)))),
    rfl, rfl, rfl, by decide⟩

theorem number_refused (c : Cert) : accept passesNumber c 1 0 [0] false {} = false :=
  refused_if_it_differs number_differs c

def walks : Prog :=
  [⟨[.shift 1 0 1, .load 0 1 none, .lend 3 0 1, .shift 4 3 1, .store 4 [none], .load 1 1 (some 0)], []⟩]

theorem walk_differs : Differs walks :=
  ⟨1, 1, 0, [], [],
    ⟨[⟨true, [⟨some 7, [([2, 1, 0], .reserved), ([1, 0], .reserved), ([0], .active)]⟩,
      ⟨some 100, [([1, 0], .active), ([0], .active)]⟩, ⟨some 8, [([1, 0], .reserved), ([0], .active)]⟩]⟩], 3⟩,
    _, _, _, _, _, ⟨0, 1, [1, 0]⟩, 5, 100,
    .tail (.tail (.tail (.tail (.tail .refl (.shift (q := ⟨0, 0, [1, 0]⟩) rfl))
      (.load (q := ⟨0, 1, [1, 0]⟩) (v := 5) rfl rfl))
      (.lend (q := ⟨0, 0, [1, 0]⟩) (r := ⟨0, 0, [2, 1, 0]⟩) rfl rfl)) (.shift (q := ⟨0, 0, [2, 1, 0]⟩) rfl))
      (.store (q := ⟨0, 1, [2, 1, 0]⟩) (vs := [100]) rfl
        ⟨rfl, fun i x h => by match i, h with | 0, h => cases h | i + 1, h => simp at h⟩
        (.next (.inr rfl) (fun _ _ _ _ h => h.elim) rfl .done)),
    rfl, rfl, rfl, by decide⟩

theorem walk_refused (c : Cert) : accept walks c 1 0 [0] false {} = false := refused_if_it_differs walk_differs c

theorem walk_leaves_the_borrow : ∃ (r : Ptr) (m : Mem), (held 7 5 8 .reserved .reserved).borrow ⟨0, 0, [1, 0]⟩ 1 .reserved =
    some (r, m) ∧ m.write (r.add 1) 100 = none ∧ (m.poke (r.add 1) 100).isSome := ⟨_, _, rfl, rfl, rfl⟩

def sharesCell : Bool → Prog := fun cell =>
  [⟨[.shift 1 0 1, .load 0 1 none, .share 4 0 3 cell, .call [4] [] none, .load 1 1 (some 0)], []⟩]

theorem cell_differs : Differs (sharesCell true) :=
  ⟨1, 1, 0, [], [],
    ⟨[⟨true, [⟨some 7, [([2, 1, 0], .cell), ([1, 0], .reserved), ([0], .active)]⟩,
      ⟨some 100, [([2, 1, 0], .cell), ([1, 0], .active), ([0], .active)]⟩,
      ⟨some 8, [([2, 1, 0], .cell), ([1, 0], .reserved), ([0], .active)]⟩]⟩], 3⟩,
    _, _, _, fun _ => False, _, ⟨0, 1, [1, 0]⟩, 5, 100,
    .tail (.tail (.tail (.tail .refl (.shift (q := ⟨0, 0, [1, 0]⟩) rfl)) (.load (q := ⟨0, 1, [1, 0]⟩) (v := 5) rfl rfl))
      (.share (q := ⟨0, 0, [1, 0]⟩) (r := ⟨0, 0, [2, 1, 0]⟩) rfl rfl))
      (.call (.move (e := .deed (.access (.write ⟨0, 1, [2, 1, 0]⟩ 100))) (.self (.inr ⟨4, ⟨0, 0, [2, 1, 0]⟩, rfl, rfl⟩))
          (own_write_allowed (.known (.self (.inr ⟨4, ⟨0, 0, [2, 1, 0]⟩, rfl, fun _ h => (by cases h), rfl⟩)))) rfl .stop)
        (fun _ _ h => by cases h) (fun _ h => h.elim) (fun _ h => h.elim)),
    rfl, rfl, rfl, by decide⟩

theorem cell_refused (c : Cert) : accept (sharesCell true) c 1 0 [0] false {} = false :=
  refused_if_it_differs cell_differs c

def usesResult : List (Nat × Nat) → Prog := fun lent =>
  [⟨[.shift 1 0 1, .call [0] lent none, .fetch 3, .load 0 1 none, .store 3 [none], .load 1 1 (some 0)], []⟩]

theorem raw_result_differs : Differs (usesResult []) :=
  ⟨1, 1, 0, [], [], held 7 100 8 .reserved .active, held 7 100 8 .reserved .active, _, _, fun τ => τ = [1, 0], _,
    ⟨0, 1, [1, 0]⟩, 5, 100,
    .tail (.tail (.tail (.tail (.tail .refl (.shift (q := ⟨0, 0, [1, 0]⟩) rfl))
      (.call .stop (fun _ _ h => by cases h) (fun _ h => .self (.inr ⟨0, ⟨0, 0, [1, 0]⟩, rfl, h⟩))
        (fun _ h => .known (.self (.inr ⟨0, ⟨0, 0, [1, 0]⟩, rfl, fun _ h => (by cases h), h⟩)))))
      (.fetch (q := ⟨0, 1, [1, 0]⟩) (.self rfl))) (.load (q := ⟨0, 1, [1, 0]⟩) (v := 5) rfl rfl))
      (.store (q := ⟨0, 1, [1, 0]⟩) (vs := [100]) rfl
        ⟨rfl, fun i x h => by match i, h with | 0, h => cases h | i + 1, h => simp at h⟩
        (.next (.inl rfl) (by intro _ _ e; cases e) rfl .done)),
    rfl, rfl, rfl, by decide⟩

theorem raw_result_refused (c : Cert) : accept (usesResult []) c 1 0 [0] false {} = false :=
  refused_if_it_differs raw_result_differs c

def returnsParam : Prog := [⟨[.stash 0], []⟩]

theorem returned_param_is_no_promise (H : List Hand) (n : Nat) : hands returnsParam H [(0, n)] 1 = false := by
  cases h : hands returnsParam H [(0, n)] 1 with
  | false => rfl
  | true =>
    simp only [hands, returnsParam, List.all_cons, List.all_nil, Bool.and_true, handOp, Bool.and_eq_true,
      decide_eq_true_eq] at h
    have h2 := List.all_eq_true.mp h.2 0 (by simp)
    rw [h.1] at h2
    simp [lends] at h2

theorem stranger_changes : ∃ m₁, vecMem.poke ⟨0, 1, [7]⟩ 9 = some m₁ ∧ ¬ Above [0] [7] ∧
    vecMem.valAt 0 1 = some 5 ∧ m₁.valAt 0 1 = some 9 ∧ m₁.read ⟨0, 1, [0]⟩ = none :=
  ⟨_, rfl, by decide, rfl, rfl, rfl⟩

def reads : Prog := [⟨[.shift 1 0 1, .load 0 1 none, .share 4 0 3 false, .call [4] [] none, .load 1 1 (some 0)], []⟩]

theorem reads_runs : ∃ m m' ptrs vals K F q, Steps reads (opened reads) ⟨[.load 1 1 (some 0)], [], m, ptrs, vals, K, F⟩ ∧
    ptrs 1 = some q ∧ m.read q = some (5, m') ∧ vals 0 = some 5 := by
  refine ⟨_, _, _, _, fun _ => False, _, _,
    .tail (.tail (.tail (.tail .refl (.shift (q := ⟨0, 0, [1, 0]⟩) rfl)) (.load (q := ⟨0, 1, [1, 0]⟩) (v := 5) rfl rfl))
      (.share (q := ⟨0, 0, [1, 0]⟩) (r := ⟨0, 0, [2, 1, 0]⟩) rfl rfl))
      (.call (.move (e := .deed (.access (.read ⟨0, 1, [2, 1, 0]⟩))) (.self (.inr ⟨4, ⟨0, 0, [2, 1, 0]⟩, rfl, rfl⟩))
          (allowed_tame (fun _ => quiet_read)) rfl .stop)
        (fun _ _ h => by cases h) (fun _ h => h.elim) (fun _ h => h.elim)),
    rfl, rfl, rfl⟩

def buildsLocal : Prog := [⟨[.shift 1 0 1, .store 0 [some 8, some 7, some 8], .load 2 1 (some 7)], []⟩]

def localVals : Nat → Option Nat := fun i => if i = 7 then some 3 else some 4

theorem local_runs : ∃ m m' ptrs vals K F q,
    acceptLocal buildsLocal ⟨[{ at? := some 0 }, { at? := some 1 }], [{}]⟩ 1 0 [0] = true ∧
    Steps buildsLocal ⟨(buildsLocal[0]).ops, [], (vecMem.alloc 3).2, upd (fun _ => none) 0 (some (vecMem.alloc 3).1),
        localVals, fun _ => False, fun _ => False⟩
      ⟨[.load 2 1 (some 7)], [], m, ptrs, vals, K, F⟩ ∧
    ptrs 1 = some q ∧ m.read q = some (3, m') ∧ vals 7 = some 3 := by
  refine ⟨_, _, _, _, _, _, _, by decide,
    .tail (.tail .refl (.shift (q := ⟨1, 0, [1]⟩) rfl)) (.store (q := ⟨1, 0, [1]⟩) (vs := [4, 3, 4]) rfl
      ⟨rfl, fun i x h => ?_⟩ (.next (.inl rfl) (by intro _ _ e; cases e) rfl
        (.next (.inl rfl) (by intro _ _ e; cases e) rfl (.next (.inl rfl) (by intro _ _ e; cases e) rfl .done)))),
    rfl, rfl, rfl⟩
  match i, h with
  | 0, h => cases h; exact ⟨4, rfl, rfl⟩
  | 1, h => cases h; exact ⟨3, rfl, rfl⟩
  | 2, h => cases h; exact ⟨4, rfl, rfl⟩
  | i + 3, h => simp at h

def lendsLocal (lent : List (Nat × Nat)) : Prog :=
  [⟨[.shift 1 0 1, .store 0 [some 8, some 7, some 8], .share 4 0 3 false, .call [4] lent none, .load 2 1 (some 7)], []⟩]

def localStart (P : Prog) : Conf :=
  ⟨(P[0]?.getD (⟨[], []⟩ : Block)).ops, (P[0]?.getD (⟨[], []⟩ : Block)).next, (vecMem.alloc 3).2,
    upd (fun _ => none) 0 (some (vecMem.alloc 3).1), localVals, fun _ => False, fun _ => False⟩

theorem exposed_local_differs : ∃ m m' ptrs vals K F q,
    Steps (lendsLocal []) (localStart (lendsLocal [])) ⟨[.load 2 1 (some 7)], [], m, ptrs, vals, K, F⟩ ∧
    ptrs 1 = some q ∧ m.read q = some (100, m') ∧ vals 7 = some 3 := by
  refine ⟨_, _, _, _, fun _ => False, _, _,
    .tail (.tail (.tail (.tail .refl (.shift (q := ⟨1, 0, [1]⟩) rfl)) (.store (q := ⟨1, 0, [1]⟩) (vs := [4, 3, 4]) rfl
      ⟨rfl, fun i x h => ?_⟩ (.next (.inl rfl) (by intro _ _ e; cases e) rfl
        (.next (.inl rfl) (by intro _ _ e; cases e) rfl (.next (.inl rfl) (by intro _ _ e; cases e) rfl .done)))))
      (.share (q := ⟨1, 0, [1]⟩) (r := ⟨1, 0, [2, 1]⟩) rfl rfl))
      (.call (.move (e := .deed (.access (.write ⟨1, 1, [1]⟩ 100))) ⟨[2, 1], .inr ⟨4, ⟨1, 0, [2, 1]⟩, rfl, rfl⟩, .inr rfl⟩
          (own_write_allowed (.known ⟨[2, 1], .inr ⟨4, ⟨1, 0, [2, 1]⟩, rfl, fun _ h => (by cases h), rfl⟩, .inr rfl⟩)) rfl .stop)
        (fun _ _ h => by cases h) (fun _ h => h.elim) (fun _ h => h.elim)),
    rfl, rfl, rfl⟩
  match i, h with
  | 0, h => cases h; exact ⟨4, rfl, rfl⟩
  | 1, h => cases h; exact ⟨3, rfl, rfl⟩
  | 2, h => cases h; exact ⟨4, rfl, rfl⟩
  | i + 3, h => simp at h

theorem exposed_local_refused (c : Cert) : acceptLocal (lendsLocal []) c 1 0 [0] = false := by
  cases ha : acceptLocal (lendsLocal []) c 1 0 [0] with
  | false => rfl
  | true =>
    obtain ⟨m, m', ptrs, vals, K, F, q, hs, hq, hr, hv⟩ := exposed_local_differs
    have := repeated_load_of_local (l := ⟨(vecMem.alloc 3).1, 1⟩) (n := 3) (ptrs₀ := fun _ => none) ha rfl vecMem_fresh
      (fun _ _ h => by cases h) (fun _ h => h.elim) (fun _ _ h => by cases h) List.mem_cons_self rfl hs hq hr
    rw [hv] at this
    cases this

theorem lent_local_accepted : acceptLocal (lendsLocal [(4, 3)]) ⟨[{ at? := some 0 }, { at? := some 1 }, {}, {},
    { at? := some 0, view := true }], [{}]⟩ 1 0 [0] = true := by decide

end Invariants.Flow

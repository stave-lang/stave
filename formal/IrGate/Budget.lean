import IrGate.Kin
set_option autoImplicit false

namespace Ir.Arms

def bulk (M : Module) (f : FnId) : Nat := ((M.body? f).getD #[]).foldl (fun n b => n + b.insts.size + 1) 1

def budget : Nat := 24000

def ways (n : Nat) : Nat := max 3 (budget / n)

def frugal (n : Nat) : Seek.Options := { opts with steps := min opts.steps (2000 + 40 * n) }

def spentOn (n : Nat) (w : Why) : Why :=
  if manners.length ≤ ways n then w else
  match w with
  | .search b m => .search b s!"{m}; {ways n} of {manners.length} ways to search were tried, then the budget for one function was used up"
  | w => w

def sparing (soft : Bool) : Search := fun A B f =>
  let n := bulk A f + bulk B f
  match seekIn kit (frugal n) {} soft A B f with
  | .ok c => .ok c
  | .error w => (tries kit (frugal n) soft A B f w ((manners.take (ways n)).drop 1)).mapError fun w => spentOn n (excuse soft A B f w)

theorem sparing_near (soft : Bool) (A B C : Module) (f : FnId) (_ : B.tab = C.tab) (h : B.fn? f = C.fn? f) : sparing soft A B f = sparing soft A C f := by
  have b : bulk B f = bulk C f := by unfold bulk; rw [(Gate.mix_body h).2]
  have e : excuse soft A B f = excuse soft A C f := by funext w; simp only [excuse, (Gate.mix_body h).2]
  simp only [sparing, b, seekIn_near kit _ {} soft A h, tries_near kit _ soft A h, e]

def spareCheck : Check := checkWith kit (sparing false)

theorem spare_sound {W : World} {A B : Module} (hA : Fine W A) (hB : Fine W B) (h : Pairwise spareCheck A B) : Refines W A B :=
  checkWith_sound kit (sparing false) hA hB h

def spare : Stage := .of "arms" spareCheck spare_sound

def spareWideCheck : Check := eitherWith kit floaty (sparing false) (sparing true)

theorem spareWide_sound {W : World} {A B : Module} (E : Exact W A) (hA : Fine W A) (hB : Fine W B) (h : Pairwise spareWideCheck A B) : Refines W A B :=
  eitherWith_sound kit floaty (sparing false) (sparing true) E hA hB h

def spareGiven (A B : Module) (f : FnId) : List Assumption := if unfit spareCheck A B f then [exact] else []

theorem spareGiven_sound {Z : Starts} {W : World} {A B : Module} (g : ∀ f, ∀ a ∈ spareGiven A B f, a.says Z W A) (hA : Fine W A) (hB : Fine W B)
    (h : Pairwise spareWideCheck A B) : Refines W A B := by
  by_cases plain : ∀ f, unfit spareCheck A B f = false
  · exact spare_sound hA hB (h.narrow plain)
  · obtain ⟨f, hf⟩ := Classical.not_forall.mp plain
    exact spareWide_sound (g f exact (by simp [spareGiven, hf])) hA hB h

def spareWide : Stage := ⟨"arms", spareWideCheck, spareGiven, fun _ _ _ => false, fun g hA hB h => (spareGiven_sound g hA hB h).from_ fun _ _ _ _ => trivial⟩

theorem spareCheck_near : Gate.Near spareCheck := with_near kit _ false (sparing_near false)

theorem spareWideCheck_near : Gate.Near spareWideCheck := by
  intro A B C f t h
  unfold spareWideCheck eitherWith
  rw [with_near kit _ false (sparing_near false) A B C f t h, with_near kit _ true (sparing_near true) A B C f t h]

theorem spare_over (A B : Module) (f : FnId) (h : spareCheck A B f = .ok ()) : spareWideCheck A B f = .ok () := by
  unfold spareWideCheck eitherWith
  rw [show checkWith kit (sparing false) false A B f = .ok () from h]

theorem spare_bare (A B : Module) (f : FnId) (h : spareCheck A B f = .ok ()) : spareGiven A B f = [] := by
  simp [spareGiven, unfit, h, Except.toBool]

theorem spare_kin : Gate.Kin spare spareWide := ⟨spareCheck_near, spareWideCheck_near, spare_over, spare_bare⟩

end Ir.Arms

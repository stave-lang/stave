import IrArms.Seek
set_option autoImplicit false

namespace Ir.Arms

def kit : Kit := { rules := rules, sures := allSures }
def opts : Seek.Options := { keep := 6 }
def search : Search := seek kit opts false
def softSearch : Search := seek kit opts true
def check : Check := checkWith kit search

theorem sound {W : World} {A B : Module} (hA : Fine W A) (hB : Fine W B) (h : Pairwise check A B) : Refines W A B :=
  checkWith_sound kit search hA hB h

def stage : Stage := .of "arms" check sound

def wideCheck : Check := eitherWith kit floaty search softSearch

theorem wide_sound {W : World} {A B : Module} (E : Exact W A) (hA : Fine W A) (hB : Fine W B) (h : Pairwise wideCheck A B) : Refines W A B :=
  eitherWith_sound kit floaty search softSearch E hA hB h

def exact : Assumption := ⟨"Exact", fun _ W A => Exact W A⟩

def given (A B : Module) (f : FnId) : List Assumption := if unfit check A B f then [exact] else []

theorem given_sound {Z : Starts} {W : World} {A B : Module} (g : ∀ f, ∀ a ∈ given A B f, a.says Z W A) (hA : Fine W A) (hB : Fine W B)
    (h : Pairwise wideCheck A B) : Refines W A B := by
  by_cases plain : ∀ f, unfit check A B f = false
  · exact sound hA hB (h.narrow plain)
  · obtain ⟨f, hf⟩ := Classical.not_forall.mp plain
    exact wide_sound (g f exact (by simp [given, hf])) hA hB h

def wide : Stage := ⟨"arms", wideCheck, given, fun _ _ _ => false, fun g hA hB h => (given_sound g hA hB h).from_ fun _ _ _ _ => trivial⟩

theorem wide_inner (A B : Module) (f : FnId) : wide.inner A B f = false := rfl

end Ir.Arms

import IrArms.Kit
import IrScalar.Seek
import IrScalar.Words
set_option autoImplicit false

namespace Ir.Scalar

open Arms (floaty exact)

def kit : Kit := { rules := selfRule :: amountRule :: rollRule :: fixedRule :: cutRule :: wholeRule :: maskRule :: Arms.rules, sures := Arms.allSures, depth := 4 }
def search : Finder := lone (seek kit Arms.opts false)
def softSearch : Finder := lone (seek kit Arms.opts true)

def plain : Check := checkWith kit search

theorem plain_sound {W : World} {A B : Module} (hA : Fine W A) (hB : Fine W B) (h : Pairwise plain A B) : Refines W A B :=
  checkWith_sound kit search hA hB h

def check : Check := eitherWith kit floaty search softSearch

theorem check_sound {W : World} {A B : Module} (E : Exact W A) (hA : Fine W A) (hB : Fine W B) (h : Pairwise check A B) : Refines W A B :=
  eitherWith_sound kit floaty search softSearch E hA hB h

def given (A B : Module) (f : FnId) : List Assumption := if unfit plain A B f then [exact] else []

theorem given_sound {Z : Starts} {W : World} {A B : Module} (g : ∀ f, ∀ a ∈ given A B f, a.says Z W A) (hA : Fine W A) (hB : Fine W B)
    (h : Pairwise check A B) : Refines W A B := by
  by_cases all : ∀ f, unfit plain A B f = false
  · exact plain_sound hA hB (h.narrow all)
  · obtain ⟨f, hf⟩ := Classical.not_forall.mp all
    exact check_sound (g f exact (by simp [given, hf])) hA hB h

def stage : Stage :=
  ⟨"scalar", check, given, fun _ _ _ => false, fun g hA hB h => (given_sound g hA hB h).from_ fun _ _ _ _ => trivial⟩

end Ir.Scalar

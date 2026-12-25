import IrElide.Wide
import IrWf.Pair
set_option autoImplicit false

namespace Ir.Elide

theorem texts_refine {W : World} {ts : List ByteArray} {A B : Module} (h : Read.texts ts = .ok [A, B]) (hA : Wf.check A = .ok ())
    (hB : Wf.check B = .ok ()) (good : Pair.every check A B = true) :
    Refines W A B ∧ (Known W A → RefinesOn (Had A) W B A) :=
  have p := Pair.texts_pairwise h good
  ⟨sound (Wf.fine hA W) (Wf.fine hB W) p, fun known => back known (Wf.fine hA W) (Wf.fine hB W) p⟩

theorem texts_refine_wide {Z : Starts} {W : World} {ts : List ByteArray} {A B : Module} (h : Read.texts ts = .ok [A, B]) (hA : Wf.check A = .ok ())
    (hB : Wf.check B = .ok ()) (good : Pair.every wider A B = true) (g : wide.under Z W A B) :
    RefinesFrom (fun f as m => Z f as m ∧ (!begins A f) = false) W A B :=
  wide_sound g (Wf.fine hA W) (Wf.fine hB W) (Pair.texts_pairwise h good)

end Ir.Elide

import IrArms.Real
import IrWf.Real
set_option autoImplicit false

namespace Ir.Arms.Real

def tyOne : Types := ⟨#[.float .f64], #[none], #[⟨8, 8, []⟩]⟩
def headOne : Head := ⟨⟨[0], false⟩, "f", [], [], some 0, [], none, none, false, false, false, false, none, true⟩
def modOne (b : Array Block) : Module := ⟨{ tabUp with types := tyOne }, .checked, #[some ⟨headOne, [], some b⟩]⟩

def tenth : Opnd := .float .f64 0x3fb999999999999a
def fifth : Opnd := .float .f64 0x3fc999999999999a

def sum : Module := modOne #[⟨[], #[⟨some 0, .arith .add, some 0, [tenth, fifth], [some 0, some 0], none⟩], .ret (some (.val 0))⟩]
def sumFolded : Module := modOne #[⟨[], #[], .ret (some (.float .f64 0x3fd3333333333334))⟩]

def sumCert : Cert where
  places := #[({ top := { fn := 0 }, out := { fn := 0 } }, .top .ret)]

theorem sum_verified : verify kit sum sumFolded 0 sumCert true = true := by decide +kernel

theorem sum_refused : verify kit sum sumFolded 0 sumCert false = false := by decide +kernel

theorem sum_pairs : Pairwise (eitherWith kit (fun _ _ => true) (fun _ _ _ => .error .limit) fun _ _ _ => .ok sumCert) sum sumFolded := by
  refine ⟨rfl, rfl, fun f => ?_⟩
  cases f with
  | zero =>
    refine .inr ⟨.inr rfl, ?_⟩
    have e : checkWith kit (fun _ _ _ => .error .limit) false sum sumFolded 0 = .error .limit := rfl
    unfold eitherWith
    rw [e]
    unfold checkWith
    rw [ite_eq_right (by simp [Module.fn?, sum, modOne])]
    simp only [sum_verified, ite_true]
  | succ f => exact .inl ⟨by simp [Module.head?, Module.fn?, sum, sumFolded, modOne], by simp [Module.body?, Module.fn?, sum, sumFolded, modOne]⟩

theorem sum_folds {W : World} (E : Exact W sum) : Refines W sum sumFolded :=
  eitherWith_sound _ _ _ _ E (Wf.fine (Wf.good_ok (by decide +kernel)) W) (Wf.fine (Wf.good_ok (by decide +kernel)) W) sum_pairs

theorem sum_folds_somewhere : ∃ W : World, Exact W sum ∧ Refines W sum sumFolded :=
  (Exact.possible sum).imp fun _ E => ⟨E, sum_folds E⟩

end Ir.Arms.Real

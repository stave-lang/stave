import IrArms.Kit
import Ir.Real
set_option autoImplicit false

namespace Ir.Arms.Real

def tyUp : Types := ⟨#[.int false .w64, .bool, .tuple [1, 0], .int false .size], #[none, none, none, none],
  #[⟨8, 8, []⟩, ⟨1, 1, []⟩, ⟨16, 8, [[0, 8]]⟩, ⟨8, 8, []⟩]⟩

def tabUp : Tables := ⟨"x86_64-linux-v2", true, tyUp, [], #[], #[], #[], none, none, none⟩

def headUp : Head := ⟨⟨[4426], false⟩, "ir.vtypes.align_up", [], [0, 0], some 2, [], none, none, false, false, false, false, some 95998, true⟩

def lit (n : Int) : Opnd := .int n (some 0)
def arith (r : Vid) (o : Op) (a b : Opnd) (site : Option Nat := none) : Inst := ⟨some r, o, some 0, [a, b], [some 0, some 0], site⟩
def test (r : Vid) (o : Total) (a b : Opnd) : Inst := ⟨some r, .total o, some 1, [a, b], [some 0, some 0], none⟩
def choose (r c : Vid) (a b : Opnd) : Inst := ⟨some r, .select, some 0, [.val c, a, b], [some 1, some 0, some 0], none⟩
def two (r a b : Vid) : Inst := ⟨some r, .make, some 2, [.val a, .val b], [some 1, some 0], none⟩
def part (r a : Vid) (i : Int) (t : Ty) : Inst := ⟨some r, .get, some t, [.val a, .int i (some 3)], [some 2, some 3], none⟩

def inline : Array Block := #[
  ⟨[(0, 0), (1, 0)], #[test 2 .eq (.val 1) (lit 0)], .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩⟩,
  ⟨[], #[], .br ⟨3, [lit 1]⟩⟩,
  ⟨[], #[], .br ⟨3, [.val 1]⟩⟩,
  ⟨[(3, 0)], #[arith 4 (.arith .sub) (.val 3) (lit 1) (some 96000), arith 5 (.total .addWrap) (.val 0) (.val 4),
    test 6 .ge (.val 5) (.val 0), two 7 6 5], .br ⟨4, [.val 7]⟩⟩,
  ⟨[(8, 2)], #[part 9 8 0 1, part 10 8 1 0, arith 11 (.arith .div) (.val 10) (.val 3) (some 96001),
    arith 12 (.arith .mul) (.val 11) (.val 3) (some 96002), two 13 9 12], .ret (some (.val 13))⟩]

def clean : Array Block := #[
  ⟨[(0, 0), (1, 0)], #[test 2 .eq (.val 1) (lit 0), choose 3 2 (lit 1) (.val 1),
    arith 4 (.arith .sub) (.val 3) (lit 1) (some 96000), arith 5 (.total .addWrap) (.val 0) (.val 4), test 6 .ge (.val 5) (.val 0),
    arith 7 (.arith .div) (.val 5) (.val 3) (some 96001), arith 8 (.arith .mul) (.val 7) (.val 3) (some 96002), two 9 6 8],
    .ret (some (.val 9))⟩]

def modUp (b : Array Block) : Module := ⟨tabUp, .checked, #[some ⟨headUp, [], some b⟩]⟩

def arm : Script := .top <| .top <| .out <| .cut 1

def cert : Cert where
  places := #[({
    nodes := #[.name 0, .name 1]
    top := { fn := 0, env := [(0, .name 1), (1, .name 0)] }
    out := { fn := 0, env := [(0, .name 1), (1, .name 0)] } },
    .top <| .out <| .split 2 arm arm), ({
    nodes := #[.name 0, .name 1]
    top := { fn := 0, blk := 3, env := [(0, .name 1), (3, .name 0)] }
    out := { fn := 0, pos := 2, env := [(0, .name 1), (3, .name 0)] } },
    .both <| (List.replicate 6 Script.top).foldr (· ·) <| .out <| .out <| .both <| .both <| .top <| .out .ret)]

theorem verified : verify kit (modUp inline) (modUp clean) 0 cert = true := by decide +kernel

theorem alone {T : Tables} {ph : Level} {h : Head} {x y : Array Block} {k : Kit} {c : Cert}
    (hv : verify k ⟨T, ph, #[some ⟨h, [], some x⟩]⟩ ⟨T, ph, #[some ⟨h, [], some y⟩]⟩ 0 c = true) :
    Pairwise (checkWith k fun _ _ _ => .ok c) ⟨T, ph, #[some ⟨h, [], some x⟩]⟩ ⟨T, ph, #[some ⟨h, [], some y⟩]⟩ := by
  refine ⟨rfl, rfl, fun f => ?_⟩
  cases f with
  | zero =>
    refine .inr ⟨.inr rfl, ?_⟩
    unfold checkWith
    rw [ite_eq_right (by simp [Module.fn?])]
    simp only [hv, ite_true]
  | succ f => exact .inl ⟨by simp [Module.head?, Module.fn?], by simp [Module.body?, Module.fn?]⟩

theorem refined {W : World} (h : Fine W (modUp inline)) (k : Fine W (modUp clean)) : Refines W (modUp inline) (modUp clean) :=
  checkWith_sound _ _ h k (alone verified)

end Ir.Arms.Real

import Ir.Less
import Ir.Sim
import Ir.Shaped
set_option autoImplicit false

namespace Ir

def tyU : Types := ⟨#[.int false .size, .int false .w8, .ptr true 1, .ref true 0],
  #[none, none, none, none], #[⟨8, 8, []⟩, ⟨1, 1, []⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩]⟩

def tabU : Tables := ⟨"x86_64-linux", true, tyU, [], #[], #[], #[], some 0, none, none⟩

def headU (n : Nat) (ps : List Ty) (r : Option Ty) : Head :=
  ⟨⟨[n], false⟩, "f", [], ps, r, [], none, none, false, false, false, false, none, true⟩

def body : Array Block := #[⟨[(0, 0), (1, 0)], #[
  ⟨some 2, .slot, some 3, [], [], none⟩,
  ⟨none, .store, none, [.val 2, .val 0], [some 3, some 0], none⟩,
  ⟨some 3, .load, some 0, [.val 2], [some 3], none⟩,
  ⟨some 4, .arith .add, some 0, [.val 3, .val 1], [some 0, some 0], some 7⟩], .ret (some (.val 4))⟩]

def modU : Module := ⟨tabU, .checked, #[some ⟨headU 0 [0, 0] (some 0), [], some body⟩]⟩

def fixU : Fixed where
  fnAddr f := BitVec.ofNat 64 f
  fnAt w := some w.toNat
  strAddr _ := 0
  staticAddr _ := 0
  table _ := 0
  pure _ _ _ _ := 0
  trap _ _ _ := none
  other _ _ _ _ := 0

def choice : Choice := ⟨false, [16], fun _ => 0⟩

def run (F : Fixed) (M : Module) (c : Choice) : Nat → State → Option Int
  | 0, _ => none
  | n + 1, s => match step F M c s with
    | .next s' => run F M c n s'
    | .fin (.ret (some v) _) => some v.toInt
    | .fin (.trap _ s _) => some (-(s.getD 0 : Nat))
    | _ => none

def quiet : World where
  toFixed := fixU
  outside _ _ m r seen m' := r = [] ∧ seen = [] ∧ m' = m
  less := by
    rintro _ _ m _ _ _ n ⟨rfl, rfl, rfl⟩ h
    exact ⟨n, ⟨rfl, rfl, rfl⟩, h⟩
  slots := by rintro _ _ _ _ _ _ ⟨_, _, rfl⟩ _ _; exact Iff.rfl
  ok := by rintro _ _ _ _ _ _ ⟨_, _, rfl⟩ h; exact h

example : (start modU choice 0 [.int 5, .int 37] ⟨∅, [], 0⟩).bind (run fixU modU choice 9) = some 42 := by decide +kernel
example : (start modU choice 0 [.int (2 ^ 64 - 1), .int 1] ⟨∅, [], 0⟩).bind (run fixU modU choice 9) = some (-7) := by
  decide +kernel

def tyW : Types := ⟨#[.int false .w64, .bool, .adt 0 []],
  #[none, none, some (.struct [0, 0])], #[⟨8, 8, []⟩, ⟨1, 1, []⟩, ⟨16, 8, [[0, 8]]⟩]⟩

def tabW : Tables := ⟨"x86_64-linux-v2", true, tyW, [(0, false, "ir.wcheck.W128")], #[], #[], #[], none, none, none⟩

def headW : Head :=
  ⟨⟨[4952], false⟩, "ir.wcheck.w_add_raw", [], [2, 2], some 2, [], none, none, false, false, false, false, none, true⟩

def op2 (r : Vid) (o : Op) (t u : Ty) (a b : Opnd) : Inst := ⟨some r, o, some t, [a, b], [some u, some 0], none⟩

def wAddRaw : Array Block := #[
  ⟨[(0, 2), (1, 2)], #[
    op2 2 .get 0 2 (.val 0) (.int 1 none), op2 3 .get 0 2 (.val 1) (.int 1 none),
    op2 4 (.total .addWrap) 0 0 (.val 2) (.val 3),
    op2 5 .get 0 2 (.val 0) (.int 0 none), op2 6 .get 0 2 (.val 1) (.int 0 none),
    op2 7 (.total .addWrap) 0 0 (.val 5) (.val 6),
    op2 8 .get 0 2 (.val 0) (.int 1 none), op2 9 (.total .lt) 1 0 (.val 4) (.val 8)],
    .cbr (.val 9) ⟨1, []⟩ ⟨2, []⟩⟩,
  ⟨[], #[], .br ⟨3, [.int 1 (some 0)]⟩⟩,
  ⟨[], #[], .br ⟨3, [.int 0 (some 0)]⟩⟩,
  ⟨[(10, 0)], #[
    op2 11 (.total .addWrap) 0 0 (.val 7) (.val 10),
    ⟨some 12, .make, some 2, [.val 11, .val 4], [some 0, some 0], none⟩], .ret (some (.val 12))⟩]

def modW : Module := ⟨tabW, .checked, #[some ⟨headW, [], some wAddRaw⟩]⟩

def w128 (hi lo : Int) : Val := .agg [.int hi, .int lo]

def result (F : Fixed) (M : Module) (c : Choice) : Nat → State → Option (List Int)
  | 0, _ => none
  | n + 1, s => match step F M c s with
    | .next s' => result F M c n s'
    | .fin (.ret (some (.agg vs)) _) => some (vs.map (·.toInt))
    | _ => none

example : (start modW choice 0 [w128 0 (2 ^ 64 - 1), w128 3 1] ⟨∅, [], 0⟩).bind (result fixU modW choice 20) = none := by
  decide +kernel
example : (start modW ⟨false, [], fun _ => 0⟩ 0 [w128 0 (2 ^ 64 - 1), w128 3 1] ⟨∅, [], 0⟩).bind
    (result fixU modW choice 20) = some [4, 0] := by decide +kernel
example : (tyW.has tyW.depth 2 (w128 3 1)) = true := by decide +kernel

def returns (ps : List (Vid × Ty)) (z : Int) : Module :=
  ⟨tabU, .opt, #[some ⟨headU 0 [] (some 0), [], some #[⟨ps, #[], .ret (some (.int z (some 0)))⟩]⟩]⟩

theorem no_start (W : World) : ¬ Refines W (returns [] 1) (returns [(0, 0)] 2) := by
  intro h
  obtain ⟨c, t, ht⟩ := h.starts 0 [] trivial ⟨_, rfl, rfl, fun _ _ _ e => by cases e⟩ ⟨⟨false, [], fun _ => 0⟩, _, rfl⟩
  cases ht

example : (returns [] 1).flaw.isNone := by decide +kernel
example : (returns [(0, 0)] 2).flaw.isSome := by decide +kernel
example : (returns [] (2 ^ 64)).flaw.isSome := by decide +kernel
example : modU.flaw.isNone := by decide +kernel

end Ir

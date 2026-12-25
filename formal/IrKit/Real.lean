import IrKit.Search
import Ir.Real
set_option autoImplicit false

namespace Ir

def tyRow : Types := ⟨#[.int false .w64, .int false .size, .ref false 0, .slice 0 none, .ref false 3, .adt 0 [], .ptr false 0],
  #[none, none, none, none, none, some (.struct [0, 0]), none],
  #[⟨8, 8, []⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩, ⟨0, 8, []⟩, ⟨16, 8, []⟩, ⟨16, 8, [[0, 8]]⟩, ⟨8, 8, []⟩]⟩

def tabRow : Tables := ⟨"x86_64-linux-v2", true, tyRow, [(0, false, "ir.wcheck.W128")], #[], #[], #[], none, none, none⟩

def headRow : Head :=
  ⟨⟨[4938], false⟩, "ir.wcheck.w_row", [], [4, 4, 1], some 5, [], none, none, false, false, false, false, some 105613, true⟩

def lenOf (r : Vid) (a : Vid) : Inst := ⟨some r, .sliceLen, some 1, [.val a], [some 4], none⟩
def ptrOf (r : Vid) (a : Vid) : Inst := ⟨some r, .slicePtr, some 6, [.val a], [some 4], none⟩
def below (i n : Vid) (s : Nat) : Inst := ⟨none, .checkBounds, none, [.val i, .val n], [some 1, some 1], some s⟩
def elemOf (r a i : Vid) (t : Ty) : Inst := ⟨some r, .addrElem, some 2, [.val a, .val i], [some t, some 1], none⟩
def loadOf (r a : Vid) : Inst := ⟨some r, .load, some 0, [.val a], [some 2], none⟩
def makeOf (r a b : Vid) : Inst := ⟨some r, .make, some 5, [.val a, .val b], [some 0, some 0], none⟩

def rowClean : Array Block := #[⟨[(0, 4), (1, 4), (2, 1)], #[
  lenOf 3 0, below 2 3 105614, elemOf 4 0 2 4, loadOf 5 4,
  lenOf 6 1, below 2 6 105615, elemOf 7 1 2 4, loadOf 8 7, makeOf 9 5 8], .ret (some (.val 9))⟩]

def rowOpt : Array Block := #[⟨[(0, 4), (1, 4), (2, 1)], #[
  lenOf 3 0, below 2 3 105614, ptrOf 4 0, elemOf 5 4 2 6, loadOf 6 5,
  lenOf 7 1, below 2 7 105615, ptrOf 8 1, elemOf 9 8 2 6, loadOf 10 9, makeOf 11 6 10], .ret (some (.val 11))⟩]

def modRow (b : Array Block) : Module := ⟨tabRow, .opt, #[some ⟨headRow, [], some b⟩]⟩

def moved : Array Block := #[
  ⟨[(20, 2), (21, 2)], #[
    op2 9 .get 0 2 (.val 20) (.int 1 none), op2 8 .get 0 2 (.val 21) (.int 1 none),
    op2 7 (.total .addWrap) 0 0 (.val 9) (.val 8),
    op2 6 .get 0 2 (.val 20) (.int 0 none), op2 5 .get 0 2 (.val 21) (.int 0 none),
    op2 4 (.total .addWrap) 0 0 (.val 6) (.val 5),
    op2 3 .get 0 2 (.val 20) (.int 1 none), op2 2 (.total .lt) 1 0 (.val 7) (.val 3)],
    .cbr (.val 2) ⟨3, []⟩ ⟨2, []⟩⟩,
  ⟨[(1, 0)], #[
    op2 0 (.total .addWrap) 0 0 (.val 4) (.val 1),
    ⟨some 12, .make, some 2, [.val 0, .val 7], [some 0, some 0], none⟩], .ret (some (.val 12))⟩,
  ⟨[], #[], .br ⟨1, [.int 0 (some 0)]⟩⟩,
  ⟨[], #[], .br ⟨1, [.int 1 (some 0)]⟩⟩]

def modMoved (b : Array Block) : Module := ⟨tabW, .checked, #[some ⟨headW, [], some b⟩]⟩

def plain : Kit := { rules := [], forms := [], sures := [Sure.certain], depth := 0 }

def threeNames (a b c : Vid) : List (Vid × Tm) := [(a, .name 0), (b, .name 1), (c, .name 2)]

def rowCert : Cert where
  places := #[({
    nodes := #[.name 0, .name 1, .name 2]
    top := { fn := 0, env := threeNames 0 1 2 }
    out := { fn := 0, env := threeNames 0 1 2 } },
    .out <| .top <| .both <| .out <| .out <| .top <| .both <| .out <| .top <| .both <| .out <| .out <| .top <| .both <|
      .out <| .top .ret)]

def movedCert : Cert where
  places := #[({
    nodes := #[.name 0, .name 1]
    top := { fn := 0, env := [(0, .name 0), (1, .name 1)] }
    out := { fn := 0, env := [(20, .name 0), (21, .name 1)] } },
    (List.replicate 8 Script.out).foldr (· ·) <| (List.replicate 8 Script.top).foldr (· ·) <|
      .forkTop (.out <| .out <| .top <| .top <| .cut 1) (.out <| .out <| .top <| .top <| .cut 1)), ({
    nodes := #[.name 0, .name 1, .name 2]
    top := { fn := 0, blk := 3, env := threeNames 4 7 10 }
    out := { fn := 0, blk := 1, env := threeNames 7 4 1 } },
    .out <| .out <| .top <| .top .ret)]

theorem row_verified : verify {} (modRow rowClean) (modRow rowOpt) 0 0 rowCert = true := by decide +kernel

theorem moved_verified : verify plain (modMoved wAddRaw) (modMoved moved) 0 0 movedCert = true := by decide +kernel

theorem single {T : Tables} {ph : Level} {h : Head} {x y : Array Block} {kit : Kit} {c : Cert}
    (hv : verify kit ⟨T, ph, #[some ⟨h, [], some x⟩]⟩ ⟨T, ph, #[some ⟨h, [], some y⟩]⟩ 0 0 c = true) :
    Pairwise (kit.check fun _ _ _ => .ok c) ⟨T, ph, #[some ⟨h, [], some x⟩]⟩ ⟨T, ph, #[some ⟨h, [], some y⟩]⟩ := by
  refine ⟨rfl, rfl, fun f => ?_⟩
  cases f with
  | zero =>
    refine .inr ⟨.inr rfl, ?_⟩
    unfold Kit.check
    rw [ite_eq_right (by simp [Module.fn?])]
    simp only [hv, ite_true]
  | succ f => exact .inl ⟨by simp [Module.head?, Module.fn?], by simp [Module.body?, Module.fn?]⟩

theorem row_refines {W : World} (h : Fine W (modRow rowClean)) (k : Fine W (modRow rowOpt)) :
    Refines W (modRow rowClean) (modRow rowOpt) := Kit.sound _ rfl _ h k (single row_verified)

theorem moved_refines {W : World} (h : Fine W (modMoved wAddRaw)) (k : Fine W (modMoved moved)) :
    Refines W (modMoved wAddRaw) (modMoved moved) := Kit.sound _ rfl _ h k (single moved_verified)

end Ir

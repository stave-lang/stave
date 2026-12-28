import IrLate.Closed
import IrElide.Real
set_option autoImplicit false

namespace Ir.Late.Real

open Elide

def types : Types := ⟨
  #[.int false .w64, .int false .size, .bool, .array 0 27, .ref false 3, .ref false 0, .adt 1 [], .adt 2 [], .int false .w8, .array 8 129, .ref false 9, .ref false 8],
  #[none, none, none, none, none, none, some (.struct [1, 1]), some (.enum [[], [6]]), none, none, none, none],
  #[⟨8, 8, []⟩, ⟨8, 8, []⟩, ⟨1, 1, []⟩, ⟨216, 8, []⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩, ⟨16, 8, [[0, 8]]⟩, ⟨24, 8, [[], [8]]⟩, ⟨1, 1, []⟩, ⟨129, 1, []⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩]⟩

def tables : Tables := { tabFind with types := types }
def modOf (name : String) (ps : List Ty) (r : Ty) (b : Array Block) : Module := ⟨tables, .opt, #[some ⟨headFind 0 name ps r, [], some b⟩]⟩

def at_ (o : Op) (r : Vid) (t : Ty) (as : List Opnd) (tys : List (Option Ty)) (s : Option Nat := none) : Inst := ⟨some r, o, some t, as, tys, s⟩
def two (o : Op) (r : Vid) (a b : Opnd) (t : Ty := 1) (s : Option Nat := none) : Inst := at_ o r t [a, b] [some t, some t] s
def test (o : Total) (r : Vid) (a b : Opnd) (t : Ty := 1) : Inst := at_ (.total o) r 2 [a, b] [some t, some t]
def num (z : Int) (t : Ty := 1) : Opnd := .int z (some t)

def soft (o : Arith) (r : Vid) (a b : Opnd) (s : Nat) (left : Bool) (t : Ty := 1) : Inst :=
  if left then two (.arith o) r a b t (some s) else two (.total ((loosen o).getD .not)) r a b t

def close (left : Bool) : Module := modOf "runtime.cpu.close" [0] 0 #[
  ⟨[(0, 0)], #[at_ (.staticAddr 2) 1 4 [] []], .br ⟨1, [num 0, num 0 0]⟩⟩,
  ⟨[(2, 1), (3, 0)], #[test .lt 4 (.val 2) (num 27)], .cbr (.val 4) ⟨2, []⟩ ⟨3, []⟩⟩,
  ⟨[], #[at_ .addrElem 5 5 [.val 1, .val 2] [some 4, some 1], at_ .load 6 0 [.val 5] [some 5], two (.total .and) 7 (.val 0) (.val 6) 0, test .eq 8 (.val 7) (.val 6) 0],
    .cbr (.val 8) ⟨4, []⟩ ⟨5, [.val 3]⟩⟩,
  ⟨[], #[], .ret (some (.val 3))⟩,
  ⟨[], #[at_ (.cast .exact) 9 0 [.val 2] [some 1], soft .shl 10 (num 1 0) (.val 9) 374 left 0, two (.total .or) 11 (.val 3) (.val 10) 0], .br ⟨5, [.val 11]⟩⟩,
  ⟨[(12, 0)], #[two (.total .addWrap) 13 (.val 2) (num 1)], .br ⟨1, [.val 13, .val 12]⟩⟩]

def layout (left : Bool) : Module := modOf "std.map.table_layout" [1] 7 #[
  ⟨[(0, 1)], #[test .gt 1 (.val 0) (num 2305843009213693951)], .cbr (.val 1) ⟨1, []⟩ ⟨2, []⟩⟩,
  ⟨[], #[at_ (.enumMake 0) 2 7 [] []], .ret (some (.val 2))⟩,
  ⟨[], #[two (.total .subWrap) 3 (.val 0) (num 1), two (.total .shlWrap) 4 (.val 3) (num 3), two (.total .or) 5 (.val 4) (num 7), two (.total .addWrap) 6 (.val 5) (num 1),
    soft .mul 7 (.val 0) (num 8) 1291 left, test .lt 8 (.val 6) (.val 7)], .cbr (.val 8) ⟨3, []⟩ ⟨4, []⟩⟩,
  ⟨[], #[at_ (.enumMake 0) 9 7 [] []], .ret (some (.val 9))⟩,
  ⟨[], #[soft .sub 10 (num 18446744073709551615) (.val 6) 1292 left, two (.arith .div) 11 (.val 10) (num 32) 1 (some 1293), test .gt 12 (.val 0) (.val 11)],
    .cbr (.val 12) ⟨5, []⟩ ⟨6, []⟩⟩,
  ⟨[], #[at_ (.enumMake 0) 13 7 [] []], .ret (some (.val 13))⟩,
  ⟨[], #[soft .mul 14 (.val 0) (num 32) 1295 left, two (.arith .add) 15 (.val 6) (.val 14) 1 (some 1296), at_ .make 16 6 [.val 15, num 8] [some 1, some 1],
    at_ (.enumMake 1) 17 7 [.val 16] [some 6]], .ret (some (.val 17))⟩]

def classOf (n : Int) (left : Bool) : Module := modOf "runtime.alloc.class_of" [1, 1] 1 #[
  ⟨[(0, 1), (1, 1)], #[test .le 2 (.val 0) (num 1024)], .cbr (.val 2) ⟨3, []⟩ ⟨2, []⟩⟩,
  ⟨[], ([at_ (.staticAddr 13) 3 10 [] [], two (.total .addWrap) 4 (.val 0) (num 7), two (.arith .shr) 5 (.val 4) (num 3) 1 (some 530)] ++
    (if left then ([⟨none, .checkBounds, none, [.val 5, num n], [some 1, some 1], some 529⟩] : List Inst) else []) ++
    [at_ .addrElem 6 11 [.val 3, .val 5] [some 10, some 1], at_ .load 7 8 [.val 6] [some 11], at_ (.cast .exact) 8 1 [.val 7] [some 8]]).toArray, .ret (some (.val 8))⟩,
  ⟨[], #[], .ret (some (num 29))⟩,
  ⟨[], #[test .le 10 (.val 1) (num 8)], .cbr (.val 10) ⟨1, []⟩ ⟨2, []⟩⟩]

#guard (check (close true) (close false) 0).toBool
#guard (check (layout true) (layout false) 0).toBool
#guard (check (classOf 129 true) (classOf 129 false) 0).toBool
#guard !(check (classOf 128 true) (classOf 128 false) 0).toBool
#guard [close, layout, classOf 129].all fun p => (given (p true) (p false) 0).isEmpty

theorem close_checked : (check (close true) (close false) 0).toBool = true := by decide +kernel
theorem class_checked : (check (classOf 129 true) (classOf 129 false) 0).toBool = true := by decide +kernel

theorem alone {A B : Module} (ha : A.fns.size = 1) (hb : B.fns.size = 1) (tab : A.tab = B.tab) (head : A.head? 0 = B.head? 0)
    (h : (check A B 0).toBool = true) (g : (given A B 0).isEmpty = true) {W : World} (hA : Fine W A) (hB : Fine W B) :
    RefinesFrom (fun _ _ _ => True) W A B := by
  have big : ∀ {M : Module} {f : Nat}, M.fns.size = 1 → ¬ f + 1 < M.fns.size := fun e => by rw [e]; exact Nat.not_lt.mpr (Nat.le_add_left 1 _)
  have quiet : ∀ f, given A B f = [] := fun f => by
    cases f with
    | zero => exact List.isEmpty_iff.mp g
    | succ f =>
      have a := outside (M := A) (f := f + 1) (big ha)
      have b := outside (M := B) (f := f + 1) (big hb)
      unfold given; rw [ite_eq_left ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩]
  have no : needy A B = false := by
    simp only [needy, List.any_eq_false]; intro f _; rw [quiet f]; simp
  refine (sound (Z := fun _ _ _ => True) (fun f a h => by rw [quiet f] at h; cases h) hA hB ⟨tab, ha.trans hb.symm, fun f => ?_⟩).fewer
    fun f _ _ _ => ⟨trivial, by simp [inner, no]⟩
  cases f with
  | zero =>
    refine .inr ⟨.inr head, ?_⟩
    cases e : check A B 0 with
    | ok u => rfl
    | error w => rw [e] at h; cases h
  | succ f =>
    have a := outside (M := A) (f := f + 1) (big ha)
    have b := outside (M := B) (f := f + 1) (big hb)
    exact .inl ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩

theorem modOf_size (n : String) (ps : List Ty) (r : Ty) (b : Array Block) : (modOf n ps r b).fns.size = 1 := rfl
theorem modOf_tab (n : String) (ps : List Ty) (r : Ty) (b : Array Block) : (modOf n ps r b).tab = tables := rfl
theorem modOf_head (n : String) (ps : List Ty) (r : Ty) (b : Array Block) : (modOf n ps r b).head? 0 = some (headFind 0 n ps r) := rfl

theorem close_refines {W : World} (hA : Fine W (close true)) (hB : Fine W (close false)) : RefinesFrom (fun _ _ _ => True) W (close true) (close false) :=
  alone (modOf_size ..) (modOf_size ..) ((modOf_tab ..).trans (modOf_tab ..).symm) ((modOf_head ..).trans (modOf_head ..).symm) close_checked (by decide +kernel) hA hB

end Ir.Late.Real

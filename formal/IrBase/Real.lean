import IrBase.Stage
import IrKit.Line
set_option autoImplicit false

namespace Ir.Base

def tySet : Types := ⟨#[.int false .w64, .int false .size, .ref true 0, .slice 0 none, .ref true 3, .ptr true 0],
  #[none, none, none, none, none, none], #[⟨8, 8, []⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩, ⟨0, 8, []⟩, ⟨16, 8, []⟩, ⟨8, 8, []⟩]⟩

def tabSet : Tables := ⟨"x86_64-linux-v2", true, tySet, [], #[], #[], #[], none, none, none⟩

def headSet : Head :=
  ⟨⟨[3681], false⟩, "wasm.cfg.bs_set", [], [4, 1], none, [], none, none, false, false, false, false, some 80482, true⟩

def lenAt (r a : Vid) : Inst := ⟨some r, .sliceLen, some 1, [.val a], [some 4], none⟩
def ptrAt (r a : Vid) : Inst := ⟨some r, .slicePtr, some 5, [.val a], [some 4], none⟩
def under (i n : Vid) (s : Nat) : Inst := ⟨none, .checkBounds, none, [.val i, .val n], [some 1, some 1], some s⟩
def elemAt (r a i : Vid) (t : Ty) : Inst := ⟨some r, .addrElem, some 2, [.val a, .val i], [some t, some 1], none⟩
def wordOf (r i : Vid) (s : Nat) : Inst := ⟨some r, .arith .shr, some 1, [.val i, .int 6 (some 1)], [some 1, some 1], some s⟩
def bitOf (r i : Vid) : Inst := ⟨some r, .total .and, some 1, [.val i, .int 63 (some 1)], [some 1, some 1], none⟩
def wide (r i : Vid) : Inst := ⟨some r, .cast .exact, some 0, [.val i], [some 1], none⟩
def maskOf (r i : Vid) (s : Nat) : Inst := ⟨some r, .arith .shl, some 0, [.int 1 (some 0), .val i], [some 0, some 0], some s⟩
def join2 (r a b : Vid) : Inst := ⟨some r, .total .or, some 0, [.val a, .val b], [some 0, some 0], none⟩
def loadAt' (r a : Vid) : Inst := ⟨some r, .load, some 0, [.val a], [some 2], none⟩
def storeTo (a v : Vid) : Inst := ⟨none, .store, none, [.val a, .val v], [some 2, some 0], none⟩

def setClean : Array Block := #[⟨[(0, 4), (1, 1)], #[
  wordOf 2 1 80484, lenAt 3 0, under 2 3 80483, wordOf 4 1 80486, lenAt 5 0, under 4 5 80485, elemAt 6 0 4 4, loadAt' 7 6,
  bitOf 8 1, wide 9 8, maskOf 10 9 80487, join2 11 7 10, elemAt 12 0 2 4, storeTo 12 11], .ret none⟩]

def setOpt : Array Block := #[⟨[(0, 4), (1, 1)], #[
  ptrAt 2 0, lenAt 3 0, wordOf 4 1 80484, under 4 3 80483, under 4 3 80485, elemAt 5 2 4 5, loadAt' 6 5,
  bitOf 7 1, wide 8 7, maskOf 9 8 80487, join2 10 6 9, elemAt 11 2 4 5, storeTo 11 10], .ret none⟩]

def modSet (b : Array Block) : Module := ⟨tabSet, .opt, #[some ⟨headSet, [], some b⟩]⟩

def tyPair : Types := ⟨#[.int false .w32, .int false .size, .bool, .ref false 0, .slice 0 none, .ref false 4, .ptr false 0, .tuple [1, 1]],
  #[none, none, none, none, none, none, none, none],
  #[⟨4, 4, []⟩, ⟨8, 8, []⟩, ⟨1, 1, []⟩, ⟨8, 8, []⟩, ⟨0, 4, []⟩, ⟨16, 8, []⟩, ⟨8, 8, []⟩, ⟨16, 8, [[0, 8]]⟩]⟩

def tabPair : Tables := ⟨"x86_64-linux-v2", true, tyPair, [], #[], #[], #[], none, none, none⟩

def headPair : Head :=
  ⟨⟨[11343], false⟩, "lw_job_st.rows_of", [], [5, 1, 1], some 7, [], none, none, false, false, false, false, some 192753, true⟩

def lenIn (r a : Vid) : Inst := ⟨some r, .sliceLen, some 1, [.val a], [some 5], none⟩
def ptrIn (r a : Vid) : Inst := ⟨some r, .slicePtr, some 6, [.val a], [some 5], none⟩
def cellIn (r a i : Vid) (t : Ty) : Inst := ⟨some r, .addrElem, some 3, [.val a, .val i], [some t, some 1], none⟩
def readIn (r a : Vid) : Inst := ⟨some r, .load, some 0, [.val a], [some 3], none⟩
def wideIn (r i : Vid) : Inst := ⟨some r, .cast .exact, some 1, [.val i], [some 0], none⟩
def nextIn (r i : Vid) (s : Nat) : Inst := ⟨some r, .arith .add, some 1, [.val i, .int 1 (some 1)], [some 1, some 1], some s⟩
def lessIn (r a b : Vid) : Inst := ⟨some r, .total .lt, some 2, [.val a, .val b], [some 1, some 1], none⟩
def bothIn (r a b : Vid) : Inst := ⟨some r, .make, some 7, [.val a, .val b], [some 1, some 1], none⟩

def pairClean : Array Block := #[
  ⟨[(0, 5), (1, 1), (2, 1)], #[lenIn 3 0, under 1 3 192754, cellIn 4 0 1 5, readIn 5 4, wideIn 6 5, nextIn 7 1 192755, lenIn 8 0, lessIn 9 7 8],
    .cbr (.val 9) ⟨1, []⟩ ⟨2, []⟩⟩,
  ⟨[], #[nextIn 10 1 192757, cellIn 11 0 10 5, readIn 12 11, wideIn 13 12], .br ⟨3, [.val 13]⟩⟩,
  ⟨[], #[], .br ⟨3, [.val 2]⟩⟩,
  ⟨[(14, 1)], #[bothIn 15 6 14], .ret (some (.val 15))⟩]

def pairOpt : Array Block := #[
  ⟨[(0, 5), (1, 1), (2, 1)], #[ptrIn 3 0, lenIn 4 0, under 1 4 192754, cellIn 5 3 1 6, readIn 6 5, wideIn 7 6, nextIn 8 1 192755, lessIn 9 8 4],
    .cbr (.val 9) ⟨1, []⟩ ⟨2, []⟩⟩,
  ⟨[], #[cellIn 10 3 8 6, readIn 11 10, wideIn 12 11], .br ⟨3, [.val 12]⟩⟩,
  ⟨[], #[], .br ⟨3, [.val 2]⟩⟩,
  ⟨[(13, 1)], #[bothIn 14 7 13], .ret (some (.val 14))⟩]

def modPair (b : Array Block) : Module := ⟨tabPair, .opt, #[some ⟨headPair, [], some b⟩]⟩

def names (n : Nat) : List Tm := (List.range n).map .name

def entry (n : Nat) : Place where
  nodes := (names n).toArray
  top := { fn := 0, env := (List.range n).zip (names n) }
  out := { fn := 0, env := (List.range n).zip (names n) }

def setCert : Cert where
  places := #[(entry 2,
    .out <| .out <| .both <| .top <| .both <| .out <| .out <| .top <| .top <| .top <| .top <| .both <| .out <| .out <| .top <| .top <|
      .both <| .out <| .out <| .top <| .top <| .both .ret)]

def pairCert : Cert where
  places := #[(entry 3,
    .out <| .out <| .top <| .both <| .out <| .top <| .both <| .out <| .top <| .both <| .out <| .top <| .top <|
      .forkTop (.out <| .out <| .top <| .top <| .top <| .both <| .out <| .out <| .top <| .top <| .cut 1)
        (.out <| .out <| .top <| .top <| .cut 1)), ({
    nodes := #[.name 0, .name 1]
    top := { fn := 0, blk := 3, env := [(6, .name 0), (14, .name 1)] }
    out := { fn := 0, blk := 3, env := [(7, .name 0), (13, .name 1)] } },
    .out <| .top .ret)]

theorem row_verified : verify kit (modRow rowClean) (modRow rowOpt) 0 0 rowCert = true := by decide +kernel
theorem set_verified : verify kit (modSet setClean) (modSet setOpt) 0 0 setCert = true := by decide +kernel
theorem pair_verified : verify kit (modPair pairClean) (modPair pairOpt) 0 0 pairCert = true := by decide +kernel

theorem row_proved (W : World) : Refines W (modRow rowClean) (modRow rowOpt) :=
  Kit.sound kit pairs _ (rowClean_fine W) (rowOpt_fine W) (single row_verified)

theorem set_refines {W : World} (h : Fine W (modSet setClean)) (k : Fine W (modSet setOpt)) :
    Refines W (modSet setClean) (modSet setOpt) := Kit.sound kit pairs _ h k (single set_verified)

theorem pair_refines {W : World} (h : Fine W (modPair pairClean)) (k : Fine W (modPair pairOpt)) :
    Refines W (modPair pairClean) (modPair pairOpt) := Kit.sound kit pairs _ h k (single pair_verified)

#guard (check (modRow rowClean) (modRow rowOpt) 0).toOption.isSome
#guard (check (modSet setClean) (modSet setOpt) 0).toOption.isSome
#guard (check (modPair pairClean) (modPair pairOpt) 0).toOption.isSome

end Ir.Base

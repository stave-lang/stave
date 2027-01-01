import A64Safe.OutRow

set_option autoImplicit false
set_option maxRecDepth 100000

open A64 A64Run A64Safe

namespace A64Safe.KeepTest

def deal (keeps : List Nat) : Deal := { name := "g", args := [.x], keeps := keeps }

def sig : Sig := ⟨[.x], .x, 16, [19, 20, 29, 30], false, [], false⟩

def fn (keeps : List Nat) : OFn where
  js := [0, 1]
  room := 16
  u := {
    code := [.word 0xa9bf7bfd#32, .word 0xaa0003e9#32, .call 0, .word 0x8b090000#32, .word 0xa8c17bfd#32, .word 0xd65f03c0#32]
    sig := sig
    lo := 0
    size := 0
    heads := [⟨0, [.x], entrySt sig⟩,
      ⟨2, [.x, .x], ⟨2, [(0, .full (.var .x 0)), (9, .full (.var .x 1))], .junk, 0, [⟨8, .x, .init 30⟩, ⟨0, .x, .init 29⟩]⟩⟩]
    callees := []
    deals := [(0, deal keeps)] }

def blocks (o : OFn) : List Blk := [0, 1].flatMap fun h => match o.block h with
  | .ok b => [b]
  | .error _ => []

def left (o : OFn) : Bool := (blocks o).any fun b => b.moves.any fun m => match m with | .free => true | _ => false

theorem kept : (fn [9]).check (blocks (fn [9])) = true := by kernel_rfl

theorem lost_no : (fn []).check (blocks (fn [9])) = false := by kernel_rfl
theorem other_no : (fn [10]).check (blocks (fn [9])) = false := by kernel_rfl
theorem kept_sure : left (fn [9]) = false := by kernel_rfl
theorem other_open : left (fn [10]) = true := by kernel_rfl

theorem writer_no {img : Mem} {room : Nat} {K : Shelf} {hp : HeapB} {s t : State} (h : ¬ gpr t 9 = gpr s 9) :
    ¬ Comes (deal [9]) img room K hp s t :=
  fun hc => h (hc.regs 9 (by decide))

def known (spec : String) : Bool :=
  match OutRow.reqOf s!"fn f x 1 x 1 !g|{spec} a9bf7bfd aa0003e9 @0 8b090000 a8c17bfd d65f03c0" with
  | none => false
  | some r => match A64Run.OutPlan.planO (OutRow.askOf r []) with
    | Except.ok l => OutRow.sureOf l
    | Except.error _ => false

#guard known "a=x;keep=9"
#guard known "a=x;keep=1.9.10"
#guard !known "a=x"
#guard !known "a=x;keep=10"
#guard ((Deal.parse "g" "a=x;keep=1.9").map (·.keeps)) == some [1, 9]
#guard (Deal.parse "g" "a=x;keep=1.y").isNone

def diamond22 : List A64Run.Slot :=
  ((List.range 22).flatMap fun k =>
    [A64Run.Slot.word (BitVec.ofNat 32 (0x36000040 ||| (k <<< 19))),
     A64Run.Slot.word 0x91000421#32]) ++
  [A64Run.Slot.word 0xd65f03c0#32]

def diamondCut : Bool :=
  let ask : A64Run.OutPlan.Ask := {
    code := diamond22
    args := [.x, .x]
    ret := .x
    callees := []
    data := []
    deals := []
    edges := []
    globs := []
    gmap := []
  }
  match A64Run.OutPlan.planO ask with
  | Except.ok l => l.blocks.length > 1
  | Except.error _ => false

#guard diamondCut

end A64Safe.KeepTest

#print axioms A64Safe.KeepTest.writer_no

import A64Safe.OutAllFind
import A64Safe.MemTest

set_option autoImplicit false
set_option maxRecDepth 100000

namespace A64Safe.ExclTest

open A64 A64Run A64Safe.All

def again : Q := .jump 1 [(.x, .var .x 0), (.w, .var .w 1)]

def out : Q := .ret (.var .w 3)

def failed : Cnd := .cmp .ne .w (.var .x 5) (.lit 0)

def full_ : Cnd := .cmp .ne .w (.var .w 2) (.lit 0)

def word : Pull := ⟨.w, false, .w⟩

def tries (k : Bool) : List Move :=
  [.load 0 word (.var .x 0), .bind .w (.val (.bin .add (.var .w 2) (.var .w 1))), .load 2 word (.var .x 0), .free (k := k),
    .store 2 .w (.var .x 0) .w (pickE .w (.var .x 5) (.var .w 4) (.var .w 3))]

def loop (ms : List Move) (q : Q) : List SBlk := [⟨ms.map .move, q⟩, ⟨ms.map .move, q⟩]

def wide : List Rng := [(0, 18446744073709551615), (0, 4294967295)]

def care (a b : Nat) (term : Bool := true) : Cfg :=
  ⟨[], [], term, [[.x, .w], [.x, .w]], [⟨wide, [], 0, [(.x, ⟨a, []⟩)], []⟩, ⟨wide, [], 0, [(.x, ⟨b, []⟩)], []⟩], [], 0, [], []⟩

def adds : List SBlk := loop (tries true) (.ite failed again out)

def looks : List SBlk := loop (tries false) (.ite failed again out)

def upside : List SBlk := loop (tries true) (.ite failed out again)

def skips : List SBlk := loop (tries true) (.ite full_ again (.ite failed again out))

def spins : List SBlk := loop [.load 0 word (.var .x 0), .bind .w (.val (.var .w 2))] (.ite full_ again out)

example : Excl.certLuck adds (care 1 0) {} = true := by kernel_rfl
example : All.certAll adds (care 1 0) {} = false := by kernel_rfl
example : Excl.certLuck adds (care 1 0 false) {} = false := by kernel_rfl
example : Excl.certLuck looks (care 1 0) {} = false := by kernel_rfl
example : Excl.certLuck upside (care 1 0) {} = false := by kernel_rfl
example : Excl.certLuck skips (care 1 0) {} = false := by kernel_rfl
example : Excl.certLuck spins (care 1 0) {} = false := by kernel_rfl

def found (bs : List SBlk) : Bool :=
  let t : Task := ⟨bs, [[.x, .w], [.x, .w]], ⟨wide, []⟩⟩
  (luck MemTest.excl_add t [] (find t)).isSome

#guard found adds
#guard !found looks
#guard !found upside
#guard !found skips
#guard !found spins

end A64Safe.ExclTest

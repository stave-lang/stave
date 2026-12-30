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

def count_ : OFn := MemTest.unit [.x, .w] .w [1] 2 0 0 [0x081ffc01, 0x52800000, 0xd65f03c0]

def drop_ (k : Bool) (e : E) : List Blk :=
  MemTest.one [.load 0 ⟨.b, false, .w⟩ (.var .x 0), .free (k := k), .store 0 .b (.var .x 0) .w (pickE .w (.var .x 3) (.var .w 2) e)] (.ret (.lit 0))

theorem count_.right : count_.check (drop_ true (.var .w 1)) = true := by kernel_rfl
theorem count_.unmarked : count_.check (drop_ false (.var .w 1)) = false := by kernel_rfl
theorem count_.other : count_.check (drop_ true (.lit 7)) = false := by kernel_rfl
theorem count_.always : count_.check (MemTest.one [.store 0 .b (.var .x 0) .w (.var .w 1)] (.ret (.lit 0))) = false := by kernel_rfl

#print axioms count_.right

def own_ (add_ jump : BitVec 32) : OFn :=
  MemTest.unit [.w] .w [0] 9 16 0 [0xd10043ff, add_, jump, 0x910043ff, 0xd65f03c0, 0x52800000, 0x910043ff, 0xd65f03c0]

def split (c : Cnd) : List Blk := MemTest.one [] (.ite c (.ret (.lit 0)) (.ret (.var .w 0)))

theorem own_.null : (own_ 0x910033e8 0xb5000068).check (split (.cmp .ne .x (.lit 12) (.lit 0))) = true := by kernel_rfl
theorem own_.bit : (own_ 0x910033e8 0x37100068).check (split (.bit .w (.lit 12) 2)) = true := by kernel_rfl
theorem own_.other_way : (own_ 0x910033e8 0xb5000068).check (split (.cmp .eq .x (.lit 12) (.lit 0))) = false := by kernel_rfl
theorem own_.other_bits : (own_ 0x910033e8 0x37100068).check (split (.bit .w (.lit 8) 2)) = false := by kernel_rfl
theorem own_.may_be_null : (own_ 0x910003e8 0xb5000068).check (split (.cmp .ne .x (.lit 0) (.lit 0))) = false := by kernel_rfl
theorem own_.high_bit : (own_ 0x910033e8 0x37200068).check (split (.bit .w (.lit 12) 4)) = false := by kernel_rfl

def found (bs : List SBlk) : Bool :=
  let t : Task := ⟨bs, [[.x, .w], [.x, .w]], ⟨wide, []⟩⟩
  (luck MemTest.excl_add t [] (find t)).isSome

#guard found adds
#guard !found looks
#guard !found upside
#guard !found skips
#guard !found spins

end A64Safe.ExclTest

import A64Safe.UbDrop
import A64Safe.UbRow

set_option autoImplicit false
set_option maxRecDepth 100000

open A64 A64Run A64Safe

namespace A64Safe.Ub.Test

def ws (l : List (BitVec 32)) : List Slot := l.map .word

def nop : BitVec 32 := 0xd503201f#32
def ret : BitVec 32 := 0xd65f03c0#32

def plain (l : List (BitVec 32)) (D : Nat := 0) : Cfg := { code := ws l, D := D }

def sees (c : Cfg) (K : Kinds) : Bool := check c [] (kindChk c K) 100

example : sees (plain [nop, ret]) {} = true := by kernel_rfl
example : sees (plain [nop]) {} = false := by kernel_rfl
example : sees (plain [nop, 0xffffffff#32, ret]) {} = false := by kernel_rfl

def frame : Cfg := plain [0xd10083ff#32, 0x910083ff#32, ret] 32

example : sees frame { stack := 32 } = true := by kernel_rfl
example : sees frame { stack := 31 } = false := by kernel_rfl

def load (al : Als) : Cfg := { code := ws [0xf9400000#32, ret], D := 0, ptrs := [0], al := al }

example : sees (load [(2, 8, 0)]) { align := 16 } = true := by kernel_rfl
example : sees (load [(2, 4, 0)]) { align := 16 } = false := by kernel_rfl
example : sees (load [(2, 8, 4)]) { align := 16 } = false := by kernel_rfl
example : sees (load []) { align := 16 } = false := by kernel_rfl

def table : Cfg := { code := [.page 8#5 0, .addLo 8#5 8#5 0, .word 0x39000101#32, .word ret], D := 32 }

example : sees table { store := some [(.dat 0, 0, 1)] } = true := by kernel_rfl
example : sees table { store := some [] } = false := by kernel_rfl
example : sees table { store := some [(.dat 4, 0, 1)] } = false := by kernel_rfl
example : sees table { store := some [(.sp, -32, 0)] } = false := by kernel_rfl

example : sees (plain [0x1e780000#32, ret]) {} = true := by kernel_rfl
example : sees (plain [0x1e780000#32, ret]) { conv := true } = false := by kernel_rfl
example : sees (plain [0x5ee1bbff#32, ret]) { conv := true } = false := by kernel_rfl
example : sees (plain [nop, ret]) { conv := true } = true := by kernel_rfl

def leaks : Cfg := plain [0xd10083ff#32, 0x910003e0#32, 0x910083ff#32, ret] 32

example : sees leaks { live := some (32, [], [], false) } = true := by kernel_rfl
example : sees leaks { live := some (32, [], [], true) } = false := by kernel_rfl
example : sees (plain [0x385f83e2#32, ret] 32) { live := some (32, [], [], false) } = false := by kernel_rfl
example : sees leaks { live := some (32, [], [(.sp, -32, 0), (.num, 0, 4294967295), (.dat 2, 0, 0)], true) } = false := by kernel_rfl

def gives (l : List (BitVec 32)) : Cfg := { plain l with ptrs := [0] }

example : sees (gives [ret]) { live := some (0, [], [(.dat 2, 0, 0)], true) } = true := by kernel_rfl
example : sees (gives [ret]) { live := some (0, [], [], true) } = false := by kernel_rfl
example : sees (gives [0x91001000#32, ret]) { live := some (0, [], [(.dat 2, 0, 0)], true) } = false := by kernel_rfl

def lets (to : BitVec 32) (keep : BitVec 32 := 0x910003e1#32) : Cfg := { plain [0xd10083ff#32, keep, to, 0x910083ff#32, ret] 32 with ptrs := [0] }

example : sees (lets 0xf90007e1#32) { live := some (32, [], [], false) } = true := by kernel_rfl
example : sees (lets 0xf90007e1#32) { live := some (16, [], [], false) } = false := by kernel_rfl
example : sees (lets 0xf9000001#32) { live := some (32, [], [(.sp, -32, 0), (.dat 2, 0, 0)], false) } = false := by kernel_rfl
example : sees (lets 0xf9000001#32 0xaa0003e1#32) { live := some (32, [], [(.sp, -32, 0), (.dat 2, 0, 0)], false) } = true := by kernel_rfl

theorem far_off {W : World} {t : State} (h1 : W.R (.dat 2) = 4096) (h2 : W.R .sp = 8192) : ¬ NotOwn W [] [(.dat 2, 0, 0)] t (spAt W.R (-16)) := by
  rintro (⟨_, h, _⟩ | ⟨o, h, _, k, h3, h4, h5⟩)
  · cases h
  · obtain rfl := List.mem_singleton.mp h
    have e : k = 0 := by have h3 : (0 : Int) ≤ k := h3; have h4 : k ≤ (0 : Int) := h4; omega
    subst e
    unfold spAt at h5
    rw [h1, h2] at h5
    exact absurd h5 (by decide)

theorem not_apart {W : World} {c : Cfg} (h1 : W.R (.dat 2) = 4096) : ¬ Apart W c [(.dat 2, 0, 4)] ⟨8192#64, 4, 4, false⟩ := by
  rintro ⟨o, h, _, _, k, h3, h4, h5⟩
  obtain rfl := List.mem_singleton.mp h
  have e : k = 0 := by have h3 : (0 : Int) ≤ k := h3; have h4 : k + 4 ≤ (4 : Int) := h4; omega
  subst e
  rw [h1] at h5
  exact absurd h5 (by decide)

theorem five {W : World} (h1 : W.R (.dat 2) = 4096) : ¬ Pointer W.R [(.dat 2, 0, 0)] 5#64 := by
  rintro ⟨o, h, _, k, h3, h4, h5⟩
  obtain rfl := List.mem_singleton.mp h
  have e : k = 0 := by have h3 : (0 : Int) ≤ k := h3; have h4 : k ≤ (0 : Int) := h4; omega
  subst e
  rw [h1] at h5
  exact absurd h5 (by decide)

def down (guard step : BitVec 32) : Cfg :=
  { code := ws [0xd10043ff#32, 0xf90003fe#32, 0x7101001f#32, guard, 0x34000060#32, step] ++ [.call 0] ++ ws [nop, nop, 0xf94003fe#32, 0x910043ff#32, ret], D := 16 }

def falling : Cfg := down 0x540000c8#32 0x51000400#32

example : nestAll [falling] [(0, 0, 0)] 16 64 0 100 = true := by kernel_rfl
example : nestAll [falling] [(0, 0, 0)] 16 63 0 100 = false := by kernel_rfl
example : nestAll [falling] [(0, 0, 0)] 15 64 0 100 = false := by kernel_rfl
example : nestAll [falling] [(0, 0, 0)] 16 64 1 100 = false := by kernel_rfl
example : nestAll [falling] [(0, 0, 1)] 16 64 0 100 = false := by kernel_rfl
example : nestAll [down 0x540000c8#32 0x2a0003e0#32] [(0, 0, 0)] 16 64 0 100 = false := by kernel_rfl
example : nestAll [down nop 0x51000400#32] [(0, 0, 0)] 16 64 0 100 = false := by kernel_rfl

example {E : Family} (hE : FamilyOk E [falling] [(0, 0, 0)]) {s0 : State} (h0 : Enter E 0 s0) {d f : Nat} {s : State} (hn : Nest E [falling] [(0, 0, 0)] 0 s0 d f s)
    {c : Cfg} (hc : [falling][f]? = some c) {t : State} (hg : Goes c (E.world f s) t) : d ≤ 64 ∧ ∃ n, n ≤ 65 * 16 ∧ t.sp = s0.sp - BitVec.ofNat 64 n :=
  nest_stack (fuel := 100) (r := 0) (by kernel_rfl) hE h0 (by decide) hn hc hg

example : covers 0 [(0, 0), (1, 4294967295)] = true := by kernel_rfl
example : covers 0 [(0, 0), (2, 4294967295)] = false := by kernel_rfl
example : covers 0 [(0, 0), (1, 4294967294)] = false := by kernel_rfl

def parts (l : List (Nat × Nat)) : Bool := checkS frame 1 (l.map fun p => (p.1, p.2, [])) (fun c => kindChk c { stack := 32 }) 100

example : parts [(0, 64), (65, 4294967295)] = true := by kernel_rfl
example : parts [(0, 64), (66, 4294967295)] = false := by kernel_rfl

def masked (guard : BitVec 32) : Cfg := { code := ws [0x8b214004#32, 0xf240089f#32, guard, 0xf8214802#32, ret], D := 0, ptrs := [0] }

example : checkC (masked 0x54000041#32) 0 1 [] (fun c => kindChk c { align := 16 }) 20 = true := by kernel_rfl
example : checkC (masked nop) 0 1 [] (fun c => kindChk c { align := 16 }) 20 = false := by kernel_rfl
example : checkC (masked 0x54000040#32) 0 1 [] (fun c => kindChk c { align := 16 }) 20 = false := by kernel_rfl

def block : Cfg := { code := ws [0xd2800080#32] ++ [.call 0] ++ ws [0xb4000040#32, 0xb9400000#32, ret], D := 0, al := [(400004, 16, 0)], news := [(1, 100001)] }

def filled (m : Maker) (l : List (BitVec 32)) : Bool :=
  let c := { block with code := ws [0xd2800080#32] ++ [.call 0] ++ ws l }
  checkG c (([], none) : HA) [] (heapChk c [(1, m)] []) (nextAH c [(1, m)]) (fun a b => a == b) 50

example : filled .fresh [0xb4000040#32, 0xb9400000#32, ret] = false := by kernel_rfl
example : filled .zero [0xb4000040#32, 0xb9400000#32, ret] = true := by kernel_rfl
example : filled .fresh [0xb4000040#32, 0xb900001f#32, ret] = true := by kernel_rfl

def copied (m : Maker) (size : BitVec 32) : Bool :=
  let c := { block with code := ws [0xd2800080#32] ++ [.call 0] ++ ws [0xb40000a0#32, size, nop] ++ [.call 1] ++ ws [nop, ret] }
  checkG c (([], none) : HA) [] (fun i A a => heapChk c [(1, .fresh), (5, m)] [] i A a && (i != 6 || a.1.all Blk.full)) (nextAH c [(1, .fresh), (5, m)]) (fun a b => a == b) 50

example : copied .copy 0xd2800082#32 = true := by kernel_rfl
example : copied .copy 0xd2800062#32 = false := by kernel_rfl
example : copied .copy nop = false := by kernel_rfl

example : allOf (heapOne frame 1 [] [] 50) [(0, 0), (1, 4294967295)] = true := by kernel_rfl
example : allOf (heapOne block 1 [(1, .fresh)] [] 50) [(0, 0)] = false := by kernel_rfl

def rests (os : List (Root × Int × Int)) : List String := Row.strays default (plain [ret] 32) os

#guard rests [(.dat 2, 0, 0), (.sp, -32, 0), (.num, 5, 5)] == []
#guard rests [(.dat 2, 0, 4)] == ["in_bounds"]
#guard rests [(.sp, -40, 0)] == ["in_bounds"]
#guard rests [(.dat 4, 0, 4)] == ["in_bounds"]
#guard rests [(.num, 0, 5)] == ["stack:high"]
#guard Row.pointed { plain [ret] with ptrs := [0] } (.dat 2) && !Row.pointed { plain [ret] with ptrs := [0] } (.dat 6)

def beside (load : BitVec 32) (os : List (Root × Int × Int)) : Bool :=
  let c : Cfg := { block with code := ws [0xaa0003f3#32, 0xd2800080#32] ++ [.call 0] ++ ws [load, ret], news := [(2, 100001)], ptrs := [0] }
  checkG c (([], none) : HA) [] (heapChk c [(2, .fresh)] os) (nextAH c [(2, .fresh)]) (fun a b => a == b) 50

example : beside 0xb9400260#32 [(.dat 2, 0, 4)] = true := by kernel_rfl
example : beside 0xb9400260#32 [] = false := by kernel_rfl
example : beside 0xb9400260#32 [(.dat 2, 0, 3)] = false := by kernel_rfl
example : beside 0xb9400660#32 [(.dat 2, 0, 4)] = false := by kernel_rfl
example : beside 0xb9400000#32 [(.dat 2, 0, 4), (.dat 400004, 0, 4)] = false := by kernel_rfl

def fits (l : List (BitVec 32)) : Bool :=
  let c := plain l
  checkG c ({} : FB) [] (fitChk c) (nextF c) leB 100

def above : BitVec 32 := 0x1e602018#32
def limit : List (BitVec 32) := [0xd2c80000#32, 0xf2e811e0#32, 0x9e67001f#32, 0x1e7f2010#32]

example : fits ([above, 0x540000eb#32] ++ limit ++ [0x5400004a#32, 0x1e780000#32, ret]) = true := by kernel_rfl
example : fits ([above, 0x540000eb#32] ++ limit ++ [nop, 0x1e780000#32, ret]) = false := by kernel_rfl
example : fits ([nop, nop] ++ limit ++ [0x5400004a#32, 0x1e780000#32, ret]) = false := by kernel_rfl
example : fits ([above, 0x540000eb#32] ++ limit ++ [0x5400004b#32, 0x1e780000#32, ret]) = false := by kernel_rfl

def share (guard : BitVec 32) (cut : BitVec 32) : Bool := fits [guard, 0x1e62001f#32, 0x1e62003d#32, 0x1e7d1bff#32, cut, ret, ret]

example : share 0x340000c1#32 0x9e7803e0#32 = true := by kernel_rfl
example : share nop 0x9e7803e0#32 = false := by kernel_rfl
example : share 0x340000c0#32 0x9e7803e0#32 = false := by kernel_rfl
example : share 0x350000c1#32 0x9e7803e0#32 = false := by kernel_rfl
example : share 0x340000c1#32 0x1e7803e0#32 = false := by kernel_rfl

example : fitsF .f64 32 true (-2147483648) 0 = true := by kernel_rfl
example : fitsF .f64 32 true 0 (ordF .f64 0x41dfffffffc00000#64) = true := by kernel_rfl
example : fitsF .f64 32 true 0 (ordF .f64 0x41e0000000000000#64) = false := by kernel_rfl
example : fitsF .f64 32 true (ordF .f64 0xc1e0000000000000#64) 0 = true := by kernel_rfl
example : fitsF .f64 32 true (ordF .f64 0xc1e0000000200000#64) 0 = false := by kernel_rfl
example : fitsF .f64 32 false (ordF .f64 0xbfefffffffffffff#64) 0 = true := by kernel_rfl
example : fitsF .f64 32 false (ordF .f64 0xbff0000000000000#64) 0 = false := by kernel_rfl
example : fitsF .f32 64 false 0 (ordF .f32 0x5f7fffff#64) = true := by kernel_rfl
example : fitsF .f32 64 false 0 (ordF .f32 0x5f800000#64) = false := by kernel_rfl

def says (text : String) (l : List Slot) (os : List (Root × Int × Int) := [(.dat 4, 0, 0)]) : Bool :=
  let c : Cfg := { code := [.page 0#5 0, .addLo 0#5 0#5 0] ++ l ++ [.call 1, .word ret], D := 0 }
  checkG c 0 [] (printChk [printOf (l.length + 2) 0 0 0 text] os) (nextS c.code) leM 50

example : says "%d" [.word 0x52800021#32] = true := by kernel_rfl
example : says "%d" [.word nop] = false := by kernel_rfl
example : says "%d %d" [.word 0x52800021#32] = false := by kernel_rfl
example : says "%d %lu" [.word 0x52800021#32, .word 0xd2800042#32] = true := by kernel_rfl
example : says "%s" [.page 1#5 1, .addLo 1#5 1#5 1] = true := by kernel_rfl
example : says "%s" [.page 1#5 1] = false := by kernel_rfl
example : says "%s" [.page 1#5 1, .addLo 1#5 1#5 1] [] = false := by kernel_rfl
example : says "%s" [.word 0x528000a1#32] [(.num, 5, 5)] = false := by kernel_rfl

def minus (compare jump sub : BitVec 32) : Bool :=
  fits [compare, jump, sub, 0xd2de2000#32, 0xf2e816c0#32, 0x9e67001f#32, 0x1e7f2010#32, 0x54000045#32, 0x1e790000#32, ret]

example : minus 0x1e612010#32 0x5400010d#32 0x1e613800#32 = true := by kernel_rfl
example : minus 0x1e612010#32 0x54000109#32 0x1e613800#32 = false := by kernel_rfl
example : minus 0x1e612010#32 0x5400010a#32 0x1e613800#32 = false := by kernel_rfl
example : minus 0x1e612010#32 0x5400010d#32 0x1e603820#32 = false := by kernel_rfl
example : minus 0x1e212010#32 0x5400010d#32 0x1e613800#32 = false := by kernel_rfl
example : minus nop 0x5400010d#32 0x1e613800#32 = false := by kernel_rfl

example : fits [0x2f00e400#32, 0x1e790000#32, ret] = true := by kernel_rfl
example : fits [0x2f04e400#32, 0x1e790000#32, ret] = false := by kernel_rfl

example : leB { f := { vals := [(0, .f64, 0#64)] } } { f := { rng := [(0, .f64, 0, 10)] } } = true := by kernel_rfl
example : leB { f := { vals := [(0, .f64, 0#64)] } } { f := { rng := [(0, .f64, 1, 10)] } } = false := by kernel_rfl
example : leB { f := { vals := [(0, .f64, 0x7ff8000000000000#64)] } } { f := { rng := [(0, .f64, 0, 10000000000000000000)] } } = false := by kernel_rfl
example : leB {} { gt := [(0, 1, .f64)] } = false := by kernel_rfl

def fitsU (l : List (BitVec 32)) : Bool :=
  let c := plain l
  checkG c ({} : FB) [] (fitChkU c) (nextF c) leB 100

def thrown (hi conv compare second pick last : BitVec 32) : Bool :=
  let c := plain [0xb26b6be8#32, 0x2f00e402#32, 0x528000a9#32, hi, 0x9e670101#32, conv, compare, second, pick, last, ret]
  checkG c ({} : FB) [] (fitChkU c) (nextF c) leB 100

example : thrown 0xf2e83de8#32 0x1e790008#32 0x1e612000#32 0x1e629408#32 0x1a89a100#32 ret = true := by kernel_rfl
example : fits [0xb26b6be8#32, 0x2f00e402#32, 0x528000a9#32, 0xf2e83de8#32, 0x9e670101#32, 0x1e790008#32, 0x1e612000#32, 0x1e629408#32, 0x1a89a100#32, ret] = false := by kernel_rfl
example : thrown 0xf2e83e08#32 0x1e790008#32 0x1e612000#32 0x1e629408#32 0x1a89a100#32 ret = false := by kernel_rfl
example : thrown 0xf2e83de8#32 0x1e780008#32 0x1e612000#32 0x1e629408#32 0x1a89a100#32 ret = false := by kernel_rfl
example : thrown 0xf2e83de8#32 0x1e790008#32 0x1e612060#32 0x1e629408#32 0x1a89a100#32 ret = false := by kernel_rfl
example : thrown 0xf2e83de8#32 0x1e790008#32 0x1e612000#32 0x1e629400#32 0x1a89a100#32 ret = false := by kernel_rfl
example : thrown 0xf2e83de8#32 0x1e790008#32 0x1e612000#32 0x1e622408#32 0x1a89a100#32 ret = false := by kernel_rfl
example : thrown 0xf2e83de8#32 0x1e790008#32 0x1e612000#32 0x1e629408#32 0x1a89b100#32 ret = false := by kernel_rfl
example : thrown 0xf2e83de8#32 0x1e790008#32 0x1e612000#32 0x1e629408#32 0x1a88a120#32 ret = false := by kernel_rfl
example : thrown 0xf2e83de8#32 0x1e790008#32 0x1e612000#32 0x1e629408#32 0x1a89a100#32 0xaa0803e0#32 = false := by kernel_rfl

def chosen (low sub between pick last : BitVec 32) : Bool :=
  let c := plain [low, sub, 0xd2de2008#32, 0x1e612000#32, between, 0x9e670101#32, pick, 0x1e790009#32, 0x1e612000#32, last, ret]
  checkG c ({} : FB) [] (fitChkU c) (nextF c) leB 100

example : chosen 0x2f00e402#32 0x1e613803#32 0xf2e816c8#32 0x1e62cc60#32 0x1a9f4120#32 = true := by kernel_rfl
example : chosen 0x1e7e1002#32 0x1e613803#32 0xf2e816c8#32 0x1e62cc60#32 0x1a9f4120#32 = false := by kernel_rfl
example : chosen 0x2f00e402#32 0x1e603823#32 0xf2e816c8#32 0x1e62cc60#32 0x1a9f4120#32 = false := by kernel_rfl
example : chosen 0x2f00e402#32 0x1e613803#32 0x9e670103#32 0x1e62cc60#32 0x1a9f4120#32 = false := by kernel_rfl
example : chosen 0x2f00e402#32 0x1e613803#32 0xf2e816c8#32 0x1e628c60#32 0x1a9f4120#32 = false := by kernel_rfl
example : chosen 0x2f00e402#32 0x1e613803#32 0xf2e816c8#32 0x1e62bc60#32 0x1a9f4120#32 = false := by kernel_rfl
example : chosen 0x2f00e402#32 0x1e613803#32 0xf2e816c8#32 0x1e63cc40#32 0x1a9f4120#32 = false := by kernel_rfl
example : chosen 0x2f00e402#32 0x1e613803#32 0xf2e816c8#32 0x1e62cc60#32 0x1a9fc120#32 = false := by kernel_rfl

example : fitsU [0xb26a67e8#32, 0xf2e83be8#32, 0x9e670101#32, 0xd2f83c08#32, 0x1e612000#32, 0x9e670101#32, 0x1e780008#32, 0x1e619408#32, 0x1a9fa500#32, ret] = true := by kernel_rfl
example : fitsU [0xb26a67e8#32, 0xf2e83be8#32, 0x9e670101#32, 0xd2f83c08#32, 0x1e612000#32, 0x9e670101#32, 0x1e790008#32, 0x1e619408#32, 0x1a9fa500#32, ret] = false := by kernel_rfl
example : fitsU [0xb26a67e8#32, 0xf2e83be8#32, 0x9e670101#32, 0xd2f83c08#32, 0xeb01001f#32, 0x9e670101#32, 0x1e780008#32, 0x1e619408#32, 0x1a9fa500#32, ret] = false := by kernel_rfl

end A64Safe.Ub.Test

#print axioms A64Safe.Ub.walk_sound
#print axioms A64Safe.Ub.no_fall
#print axioms A64Safe.Ub.stack_low
#print axioms A64Safe.Ub.aligned
#print axioms A64Safe.Ub.stored
#print axioms A64Safe.Ub.no_conv
#print axioms A64Safe.Ub.floats_fit
#print axioms A64Safe.Ub.floats_used
#print axioms A64Safe.Ub.alive
#print axioms A64Safe.Ub.track
#print axioms A64Safe.Ub.printed
#print axioms A64Safe.Ub.heap_read
#print axioms A64Safe.Ub.heap_split
#print axioms A64Safe.Ub.Test.far_off
#print axioms A64Safe.Ub.Test.not_apart
#print axioms A64Safe.Ub.Test.five
#print axioms A64Safe.Ub.nest_stack
#print axioms A64Safe.Ub.split_ok
#print axioms A64Safe.Ub.class_ok

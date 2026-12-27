import SrcOps.Extra
set_option autoImplicit false

namespace Ir.Src.Small

def types : Types := ⟨#[.int false .w32, .int false .w64, .int false .size, .slice 0 none, .ref false 3],
  #[none, none, none, none, none], #[⟨4, 4, []⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩, ⟨0, 4, []⟩, ⟨16, 8, []⟩]⟩

def sites : Array Site := #[⟨[109], 4, 14, "plus"⟩, ⟨[109], 5, 14, "plus"⟩, ⟨[109], 8, 13, "pick"⟩]
def tables : Tables := ⟨"x86_64-linux", false, types, [], #[], sites, #[], none, none, none⟩

def head (ps : List Ty) (r : Ty) : Head :=
  ⟨⟨[0], false⟩, "f", [], ps, some r, [], none, none, false, false, false, false, some 0, true⟩

def one (ps : List Ty) (r : Ty) (is : Array Inst) (o : Opnd) : Module :=
  ⟨tables, .lowered, #[some ⟨head ps r, [], some #[⟨ps.zipIdx.map fun x => (x.2, x.1), is, .ret (some o)⟩]⟩]⟩

def bin (r : Vid) (o : Op) (t : Ty) (a b : Vid) (s : Option Nat) : Inst := ⟨some r, o, some t, [.val a, .val b], [some t, some t], s⟩
def cast (r : Vid) (c : Cast) (t u : Ty) (a : Vid) : Inst := ⟨some r, .cast c, some t, [.val a], [some u], none⟩

def right : Module := one [0, 0] 0 #[bin 2 (.arith .add) 0 0 1 (some 0)] (.val 2)
def wraps : Module := one [0, 0] 0 #[bin 2 (.total .addWrap) 0 0 1 none] (.val 2)
def wraps' : Module := one [0, 0] 0 #[bin 2 (.total .addWrap) 0 0 1 (some 0)] (.val 2)
def wide : Module := one [0, 0] 0
  #[cast 2 .exact 1 0 0, cast 3 .exact 1 0 1, bin 4 (.arith .add) 1 2 3 (some 0), cast 5 .wrap 0 1 4] (.val 5)
def other : Module := one [0, 0] 0 #[bin 2 (.arith .sub) 0 0 1 (some 0)] (.val 2)
def line : Module := one [0, 0] 0 #[bin 2 (.arith .add) 0 0 1 (some 1)] (.val 2)
def noPlace : Module := one [0, 0] 0 #[bin 2 (.arith .add) 0 0 1 none] (.val 2)
def twice : Module := one [0, 0] 0 #[bin 2 (.arith .add) 0 0 1 (some 0), bin 3 (.arith .add) 0 2 1 (some 1)] (.val 2)

def plus : Row := ⟨.arith .add false .w32, ⟨4, 14, [109]⟩⟩

example : accepts right 0 [plus] = true := by decide +kernel
example : accepts wraps 0 [plus] = false := by decide +kernel
example : accepts wraps' 0 [plus] = false := by decide +kernel
example : accepts wide 0 [plus] = false := by decide +kernel
example : accepts other 0 [plus] = false := by decide +kernel
example : accepts line 0 [plus] = false := by decide +kernel
example : accepts noPlace 0 [plus] = false := by decide +kernel
example : accepts twice 0 [plus] = false := by decide +kernel
example : accepts right 0 [] = false := by decide +kernel

def len (r a : Vid) : Inst := ⟨some r, .sliceLen, some 2, [.val a], [some 4], none⟩
def test (a b : Vid) (s : Option Nat) : Inst := ⟨none, .checkBounds, none, [.val a, .val b], [some 2, some 2], s⟩
def elem (r p i : Vid) : Inst := ⟨some r, .addrElem, some 4, [.val p, .val i], [some 4, some 2], none⟩
def get (r p : Vid) : Inst := ⟨some r, .load, some 0, [.val p], [some 4], none⟩
def stop (k : TrapKind) (s : Option Nat) : Inst := ⟨none, .panic k, none, [], [], s⟩

def pick : Row := ⟨.index, ⟨8, 13, [109]⟩⟩
def tested : Module := one [4, 2] 0 #[len 2 0, test 1 2 (some 2), elem 3 0 1, get 4 3] (.val 4)
def untested : Module := one [4, 2] 0 #[len 2 0, elem 3 0 1, get 4 3] (.val 4)
def asserts : Module := one [4, 2] 0 #[len 2 0, stop .assert (some 2), elem 3 0 1, get 4 3] (.val 4)
def swapped : Module := one [4, 2] 0 #[len 2 0, test 2 1 (some 2), elem 3 0 1, get 4 3] (.val 4)

example : accepts tested 0 [pick] = true := by decide +kernel
example : accepts untested 0 [pick] = false := by decide +kernel
example : accepts asserts 0 [pick] = false := by decide +kernel

theorem swapped_accepted : accepts swapped 0 [pick] = true := by decide +kernel

theorem alone : Alone [plus] plus := ⟨by simp, by simp⟩

theorem right_traps {W : World} {s t : State} {tr : List Event} (hs : Runs W right s tr t) {fr : Frame} {rest : List Frame}
    (k : Stands right t fr rest (bin 2 (.arith .add) 0 0 1 (some 0))) (hf : fr.fn = 0) (a b : BitVec 32)
    (ha : arg W.toFixed right fr (bin 2 (.arith .add) 0 0 1 (some 0)) 0 = a.toNat)
    (hb : arg W.toFixed right fr (bin 2 (.arith .add) 0 0 1 (some 0)) 1 = b.toNat) (h : 2 ^ 32 ≤ a.toNat + b.toNat) :
    Ends W right s tr (.trap .overflow (some 0) t.mem) := by
  refine (trap_kept (e := .overflow) (o := .add) (sg := false) (w := .w32) (by decide +kernel : accepts right 0 [plus] = true) hs k hf alone (by decide +kernel)
    (by decide +kernel) a b ha hb ?_).1
  refine (StaveCore.chk_overflow_iff .add .u32 a b).mpr ?_
  simp only [StaveCore.inRange, StaveCore.arithZ, StaveCore.toZ, StaveCore.minZ, StaveCore.maxZ, StaveCore.signed, StaveCore.bits,
    Bool.false_eq_true, ite_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  omega

end Ir.Src.Small

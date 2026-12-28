import IrMem.Defs
import IrWf.Real
import IrArms
import IrElide
set_option autoImplicit false

namespace Ir.Opt.Cases

def ty : Types := ⟨#[.int false .size, .bool, .int false .w32, .ref false 0, .adt 0 [], .ref false 4, .ref true 2, .adt 1 [], .ref true 7,
    .adt 2 [], .ref true 0, .int true .size, .int false .w64, .array 12 27, .ptr false 13, .ptr false 12],
  #[none, none, none, none, some (.struct [12, 0, 0]), none, none, some (.struct [2]), none, some (.enum [[], [2]]), none, none, none, none,
    none, none],
  #[⟨8, 8, []⟩, ⟨1, 1, []⟩, ⟨4, 4, []⟩, ⟨8, 8, []⟩, ⟨24, 8, [[0, 8, 16]]⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩, ⟨4, 4, [[0]]⟩, ⟨8, 8, []⟩,
    ⟨8, 4, [[], [4]]⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩, ⟨216, 8, []⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩]⟩

def tab : Tables := ⟨"x86_64-linux-v2", true, ty, [(0, false, "std.map.HashMap"), (1, false, "main.It"), (2, false, "std.core.Option")],
  #[], #[], #[⟨13, "runtime.cpu.IMPLIES", [], []⟩], none, none, none⟩

def head (path : String) (ps : List Ty) (r : Ty) : Head :=
  ⟨⟨[0], false⟩, path, [], ps, some r, [], none, none, false, false, false, false, none, true⟩

def mod (h : Head) (l : Level) (b : Array Block) : Module := ⟨tab, l, #[some ⟨h, [], some b⟩]⟩

def ins (r : Vid) (o : Op) (t : Ty) (as : List Opnd) (ts : List Ty) : Inst := ⟨some r, o, some t, as, ts.map some, none⟩

def field (r a : Vid) (t u : Ty) (i : Nat) : Inst := ins r (.addrField i) t [.val a] [u]
def loadAt (r a : Vid) (t u : Ty) : Inst := ins r .load t [.val a] [u]
def num (z : Int) (t : Ty) : Opnd := .int z (some t)

def capacity : Level → Array Block → Module := mod (head "std.map.HashMap.capacity" [5] 0)

def capacityIn : Module := capacity .opt #[⟨[(0, 5)], #[field 1 0 3 5 1, loadAt 2 1 0 3, field 3 0 3 5 1, loadAt 4 3 0 3,
  ins 5 (.arith .shr) 0 [.val 4, num 2 0] [0, 0], ins 6 (.total .subWrap) 0 [.val 2, .val 5] [0, 0]], .ret (some (.val 6))⟩]

def capacityOut : Module := capacity .opt #[⟨[(0, 5)], #[field 1 0 3 5 1, loadAt 2 1 0 3,
  ins 3 (.arith .shr) 0 [.val 2, num 2 0] [0, 0], ins 4 (.total .subWrap) 0 [.val 2, .val 3] [0, 0]], .ret (some (.val 4))⟩]

def capacityDead : Module := capacity .opt #[⟨[(0, 5)], #[field 1 0 3 5 1, loadAt 2 1 0 3, field 3 0 3 5 1,
  ins 4 (.arith .shr) 0 [.val 2, num 2 0] [0, 0], ins 5 (.total .subWrap) 0 [.val 2, .val 4] [0, 0]], .ret (some (.val 5))⟩]

def capacityElse : Module := capacity .opt #[⟨[(0, 5)], #[field 1 0 3 5 1, loadAt 2 1 0 3, field 3 0 3 5 2, loadAt 4 3 0 3,
  ins 5 (.arith .shr) 0 [.val 4, num 2 0] [0, 0], ins 6 (.total .subWrap) 0 [.val 2, .val 5] [0, 0]], .ret (some (.val 6))⟩]

def taken (is : Array Inst) (r : Vid) : Module := mod (head "main.It.take" [8] 2) .opt #[⟨[(0, 8)], is, .ret (some (.val r))⟩]

def storedIn : Module := taken #[field 1 0 6 8 0, loadAt 2 1 2 6, ⟨none, .store, none, [.val 1, num 7 2], [some 6, some 2], none⟩, loadAt 3 1 2 6] 3
def storedOut : Module := taken #[field 1 0 6 8 0, loadAt 2 1 2 6, ⟨none, .store, none, [.val 1, num 7 2], [some 6, some 2], none⟩] 2

def invoke (r a : Vid) : Inst := ins r (.call 1) 2 [.val a] [2]

def called (is : Array Inst) : Module := ⟨tab, .opt, #[some ⟨head "main.asks" [2] 2, [], some #[⟨[(0, 2)], is, .ret (some (.val 1))⟩]⟩,
  some ⟨{ head "main.same" [2] 2 with name := ⟨[1], false⟩ }, [], some #[⟨[(0, 2)], #[], .ret (some (.val 0))⟩]⟩]⟩

def calledIn : Module := called #[invoke 1 0, ins 2 (.total .ne) 1 [.val 1, .val 1] [2, 2]]
def calledOut : Module := called #[invoke 1 0]

def pointer : Array Block → Module := mod (head "runtime.os.set_thread_pointer" [0] 11) .opt

def syscall (r : Vid) : Inst :=
  ins r (.sys .syscall6) 11 [num 158 0, num 4098 0, .val 0, num 0 0, num 0 0, num 0 0, num 0 0] [0, 0, 0, 0, 0, 0, 0]

def pointerIn : Module := pointer #[⟨[(0, 0)], #[⟨some 1, .slot, some 10, [], [], none⟩, syscall 2], .ret (some (.val 2))⟩]
def pointerOut : Module := pointer #[⟨[(0, 0)], #[syscall 1], .ret (some (.val 1))⟩]

def pointerKept : Module := pointer #[⟨[(0, 0)], #[⟨some 1, .slot, some 10, [], [], none⟩,
  ⟨none, .store, none, [.val 1, .val 0], [some 10, some 0], none⟩, loadAt 2 1 0 10,
  { syscall 3 with args := [num 158 0, num 4098 0, .val 2, num 0 0, num 0 0, num 0 0, num 0 0] }], .ret (some (.val 3))⟩]
def pointerLost : Module := pointer #[⟨[(0, 0)],
  #[{ syscall 1 with args := [num 158 0, num 4098 0, num 0 0, num 0 0, num 0 0, num 0 0, num 0 0] }], .ret (some (.val 1))⟩]

def unequal : Array Block → Module := mod (head "main.ne_self" [2] 2) .opt

def unequalIn : Module := unequal #[⟨[(0, 2)], #[ins 1 (.total .ne) 1 [.val 0, .val 0] [2, 2]], .cbr (.val 1) ⟨1, []⟩ ⟨2, []⟩⟩,
  ⟨[], #[], .ret (some (.val 0))⟩, ⟨[], #[ins 2 (.arith .add) 2 [.val 0, num 1 2] [2, 2]], .ret (some (.val 2))⟩]
def unequalOut : Module := unequal #[⟨[(0, 2)], #[ins 1 (.arith .add) 2 [.val 0, num 1 2] [2, 2]], .ret (some (.val 1))⟩]

def unequalLost : Module := unequal #[⟨[(0, 2)], #[], .ret (some (.val 0))⟩]

def close : Array Block → Module := mod (head "runtime.cpu.close" [12] 12) .opt

def closeBody (up : Bool) : Array Block :=
  let k : Vid := if up then 2 else 1
  let s : Vid := if up then 1 else 4
  let at_ : Inst := ins s (.staticAddr 0) 14 [] []
  let v : Nat → Vid := fun i => i + (if up then 1 else 0)
  #[⟨[(0, 12)], if up then #[at_] else #[], .br ⟨1, [num 0 0, num 0 12]⟩⟩,
    ⟨[(k, 0), (k + 1, 12)], #[ins (v 3) (.total .lt) 1 [.val k, num 27 0] [0, 0]], .cbr (.val (v 3)) ⟨2, []⟩ ⟨3, []⟩⟩,
    ⟨[], (if up then #[] else #[at_]) ++ #[ins 5 .addrElem 15 [.val s, .val k] [14, 0], loadAt 6 5 12 15,
      ins 7 (.total .and) 12 [.val 0, .val 6] [12, 12], ins 8 (.total .eq) 1 [.val 7, .val 6] [12, 12]], .cbr (.val 8) ⟨4, []⟩ ⟨5, [.val (k + 1)]⟩⟩,
    ⟨[], #[], .ret (some (.val (k + 1)))⟩,
    ⟨[], #[ins 9 (.cast .exact) 12 [.val k] [0], ins 10 (.arith .shl) 12 [num 1 12, .val 9] [12, 12],
      ins 11 (.total .or) 12 [.val (k + 1), .val 10] [12, 12]], .br ⟨5, [.val 11]⟩⟩,
    ⟨[(12, 12)], #[ins 13 (.total .addWrap) 0 [.val k, num 1 0] [0, 0]], .br ⟨1, [.val 13, .val 12]⟩⟩]

def closeIn : Module := close (closeBody false)
def closeOut : Module := close (closeBody true)

def twice (r : Vid) (a : Opnd) (site : Nat) : Inst := { ins r (.arith .mul) 0 [a, num 2 0] [0, 0] with site := some site }
def plusTwo (r : Vid) (a : Opnd) : Inst := { ins r (.arith .add) 0 [a, num 2 0] [0, 0] with site := some 98193 }
def below (r : Vid) (a b : Opnd) : Inst := ins r (.total .lt) 1 [a, b] [0, 0]

def cap : Array Block → Module := mod (head "wasm.module.sym_pow2_cap" [0] 0) .opt

def capIn : Module := cap #[⟨[(0, 0)], #[], .br ⟨1, [num 16 0]⟩⟩,
  ⟨[(1, 0)], #[twice 2 (.val 0) 98192, plusTwo 3 (.val 2), below 4 (.val 1) (.val 3)], .cbr (.val 4) ⟨2, []⟩ ⟨3, []⟩⟩,
  ⟨[], #[twice 5 (.val 1) 98194], .br ⟨1, [.val 5]⟩⟩, ⟨[], #[], .ret (some (.val 1))⟩]

def capOut : Module := cap #[⟨[(0, 0)], #[twice 1 (.val 0) 98192, plusTwo 2 (.val 1), below 3 (num 16 0) (.val 2)],
    .cbr (.val 3) ⟨4, []⟩ ⟨3, [num 16 0]⟩⟩,
  ⟨[(4, 0)], #[below 5 (.val 4) (.val 2)], .cbr (.val 5) ⟨2, []⟩ ⟨3, [.val 4]⟩⟩,
  ⟨[], #[twice 6 (.val 4) 98194], .br ⟨1, [.val 6]⟩⟩, ⟨[(7, 0)], #[], .ret (some (.val 7))⟩, ⟨[], #[], .br ⟨1, [num 16 0]⟩⟩]

def capLoose : Module := cap #[⟨[(0, 0)], #[twice 1 (.val 0) 98192, plusTwo 2 (.val 1), below 3 (num 16 0) (.val 2)],
    .cbr (.val 3) ⟨4, []⟩ ⟨3, [num 16 0]⟩⟩,
  ⟨[(4, 0)], #[below 5 (.val 4) (.val 1)], .cbr (.val 5) ⟨2, []⟩ ⟨3, [.val 4]⟩⟩,
  ⟨[], #[twice 6 (.val 4) 98194], .br ⟨1, [.val 6]⟩⟩, ⟨[(7, 0)], #[], .ret (some (.val 7))⟩, ⟨[], #[], .br ⟨1, [num 16 0]⟩⟩]

def next : Array Block → Module := mod (head "main.It.next" [8] 9) .opt

def nextBody (o : Op) (t : Total := .ge) : Array Block := #[
  ⟨[(0, 8)], #[field 1 0 6 8 0, loadAt 2 1 2 6, ins 3 (.total t) 1 [.val 2, num 3 2] [2, 2]], .cbr (.val 3) ⟨1, []⟩ ⟨2, []⟩⟩,
  ⟨[], #[ins 4 (.enumMake 0) 9 [] []], .ret (some (.val 4))⟩,
  ⟨[], #[ins 5 o 2 [.val 2, num 1 2] [2, 2], field 6 0 6 8 0, ⟨none, .store, none, [.val 6, .val 5], [some 6, some 2], none⟩,
    ins 7 (.enumMake 1) 9 [.val 5] [2]], .ret (some (.val 7))⟩]

def nextIn : Module := next (nextBody (.arith .add))
def nextOut : Module := next (nextBody (.total .addWrap))
def nextOpen (o : Op) : Module := next (nextBody o .lt)

def all : List (String × Module × Module) := [("load", capacityIn, capacityOut), ("load, dead address", capacityIn, capacityDead),
  ("slot", pointerIn, pointerOut), ("scalar", unequalIn, unequalOut), ("loops", capIn, capOut), ("moved", closeIn, closeOut), ("late", nextIn, nextOut)]

def wrongLoad : List (Module × Module) := [(capacityElse, capacityDead), (storedIn, storedOut)]
def wrongSlot : List (Module × Module) := [(pointerKept, pointerLost)]
def wrongScalar : List (Module × Module) := [(unequalIn, unequalLost)]
def wrongLoops : List (Module × Module) := [(capIn, capLoose)]
def wrongLate : List (Module × Module) := [(nextOpen (.arith .add), nextOpen (.total .addWrap))]

#guard all.all fun p => Wf.good p.2.1 && Wf.good p.2.2
#guard (all.filter fun p => (Arms.check p.2.1 p.2.2 0).toBool).map (·.1) == ["moved"]
#guard [wrongLoad, wrongSlot, wrongScalar, wrongLoops, wrongLate].flatten.all fun p =>
  Wf.good p.1 && Wf.good p.2 && !(Arms.check p.1 p.2 0).toBool && !(Elide.wide.check p.1 p.2 0).toBool
#guard Wf.good calledIn && Wf.good calledOut

end Ir.Opt.Cases

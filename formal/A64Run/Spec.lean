import A64Run.FloatM

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

abbrev Mem := BitVec 64 → Option (BitVec 8)

inductive Val where
  | w (v : BitVec 32)
  | x (v : BitVec 64)
  deriving DecidableEq, Repr

namespace Val

def wd : Val → Width
  | .w _ => .w
  | .x _ => .x

def at32 : Val → BitVec 32
  | .w v => v
  | .x v => v.setWidth 32

def at64 : Val → BitVec 64
  | .w v => v.setWidth 64
  | .x v => v

end Val

def step (s : State) : StepOut :=
  if !isAligned s.pc 4 then
    .fault .pcAlign s
  else
    match s.readU32 s.pc with
    | none => .fault (.memUnmapped s.pc) s
    | some w =>
      match decode w with
      | none => .unmodeled w s
      | some i => execInstr s w i

theorem step_eq {s : State} (h : ∀ w, s.readU32 s.pc = some w → decode w = none → decodeVec w = none ∧ decodeQuad w = none) :
    step s = A64.step s := by
  unfold step A64.step
  split
  · rfl
  · cases hr : s.readU32 s.pc with
    | none => simp only
    | some w =>
      cases hd : decode w with
      | none => simp only [hd, (h w hr hd).1, (h w hr hd).2]
      | some i => simp only [hd]

def next1 (s : State) : Option State :=
  match step s with
  | .next t => some t
  | .ask (.pac (.bti _)) t => some (advance t)
  | .unmodeled w t => execX w t
  | _ => none

def runN : Nat → State → Option State
  | 0, s => some s
  | k + 1, s => (next1 s).bind (runN k)

def wordAt (m : Mem) (a : BitVec 64) : Option (BitVec 32) :=
  State.readU32 { State.empty with mem := m } a

def gpr (s : State) (r : Nat) : BitVec 64 :=
  if h : r < 31 then s.gprs ⟨r, h⟩ else 0#64

def low64 (s : State) (r : Nat) : BitVec 64 := (vreg s (BitVec.ofNat 5 r)).setWidth 64

def keyReg (s : State) (k : Nat) : BitVec 64 := if k < 64 then gpr s k else low64 s (k - 64)

def dwordAt (m : Mem) (a : BitVec 64) : Option (BitVec 64) :=
  State.readU64 { State.empty with mem := m } a

inductive Slot where
  | word (w : BitVec 32)
  | call (k : Nat)
  | page (rd : Reg) (k : Nat)
  | loadD (rt rn : Reg) (k : Nat)
  deriving DecidableEq, Repr

def pcOf (base : BitVec 64) (i : Nat) : BitVec 64 :=
  base + BitVec.ofNat 64 (4 * i)

def pageOf (a : BitVec 64) : BitVec 64 := a &&& ~~~0xfff#64

def SlotAt (img : Mem) (callee data : Nat → BitVec 64) (a : BitVec 64) : Slot → Prop
  | .word w => wordAt img a = some w
  | .call k => ∃ w imm, wordAt img a = some w ∧ decode w = some (.bl imm) ∧
      a + (imm.signExtend 64 <<< 2) = callee k
  | .page rd k => ∃ w imm, wordAt img a = some w ∧ decode w = some (.adrp rd imm) ∧
      pageOf a + (imm.signExtend 64 <<< 12) = pageOf (data k)
  | .loadD rt rn k => ∃ w imm, wordAt img a = some w ∧ decode w = none ∧
      decodeDM w = some (.ldr rt (.unsignedOff rn imm)) ∧ imm.setWidth 64 <<< 3 = data k &&& 0xfff#64

def Placed (img : Mem) (base : BitVec 64) (code : List Slot) (callee : Nat → BitVec 64)
    (data : Nat → BitVec 64 := fun _ => 0#64) : Prop :=
  ∀ i sl, code[i]? = some sl → SlotAt img callee data (pcOf base i) sl

def Holds (img : Mem) (vals : List (BitVec 64)) (data : Nat → BitVec 64) : Prop :=
  ∀ k v, vals[k]? = some v → dwordAt img (data k) = some v

theorem holds_nil {img : Mem} {data : Nat → BitVec 64} : Holds img [] data :=
  fun _ _ h => by cases h

def bottom (sp : BitVec 64) (depth : Nat) : BitVec 64 :=
  sp - BitVec.ofNat 64 depth

def InStack (sp : BitVec 64) (depth : Nat) (a : BitVec 64) : Prop :=
  (a - bottom sp depth).toNat < depth

structure Pre (img : Mem) (entry : BitVec 64) (depth : Nat) (s : State) : Prop where
  pc : s.pc = entry
  pcAligned : entry.toNat % 4 = 0
  spAligned : s.sp.toNat % 16 = 0
  code : ∀ a b, img a = some b → s.mem a = some b
  apart : ∀ a b, img a = some b → ¬ InStack s.sp depth a
  stack : ∀ a, InStack s.sp depth a → (s.mem a).isSome

structure Post (depth : Nat) (keep : List Nat) (s t : State) : Prop where
  pc : t.pc = gpr s 30
  sp : t.sp = s.sp
  regs : ∀ r, r ∈ keep → gpr t r = gpr s r
  fregs : ∀ r, r ∈ keep → 64 ≤ r → r < 96 → low64 t (r - 64) = low64 s (r - 64)
  mem : ∀ a, ¬ InStack s.sp depth a → t.mem a = s.mem a
  mapped : ∀ a, (s.mem a).isSome → (t.mem a).isSome

def ArgAt (s : State) (i : Nat) : Val → Prop
  | .w v => (keyReg s i).setWidth 32 = v
  | .x v => keyReg s i = v

def ArgsAt (s : State) (as : List Val) (locs : List Nat := []) : Prop :=
  ∀ i v, as[i]? = some v → ArgAt s (locs.getD i i) v

def ResAt (t : State) : (w : Width) → BitVec w.bits → (fret : Bool := false) → Prop
  | .w, r, false => (gpr t 0).setWidth 32 = r
  | .x, r, false => gpr t 0 = r
  | .w, r, true => (low64 t 0).setWidth 32 = r
  | .x, r, true => low64 t 0 = r

def Returns (depth : Nat) (keep : List Nat) (rw : Width) (s : State) (r : BitVec rw.bits)
    (fret : Bool := false) : Prop :=
  ∃ k t, runN k s = some t ∧ ResAt t rw r fret ∧ Post depth keep s t

def Forever (s : State) : Prop :=
  ∀ k, (runN k s).isSome = true

structure Sig where
  args : List Width
  ret : Width
  depth : Nat
  keep : List Nat
  exact : Bool
  locs : List Nat := []
  fret : Bool := false
  deriving DecidableEq, Repr

def Sig.key (g : Sig) (i : Nat) : Nat := g.locs.getD i i

def Meets (img : Mem) (entry : BitVec 64) (g : Sig) (den : List Val → Option (BitVec g.ret.bits)) : Prop :=
  ∀ s as, Pre img entry g.depth s → as.map Val.wd = g.args → ArgsAt s as g.locs →
    (∀ r, den as = some r → Returns g.depth g.keep g.ret s r g.fret) ∧
    (g.exact = true → den as = none → Forever s)

def calleeSaved : List Nat := [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30]

end A64Run

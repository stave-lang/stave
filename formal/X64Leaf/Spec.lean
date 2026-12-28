import X64
import A64Leaf.Check

set_option autoImplicit false

namespace X64Leaf

open A64Leaf (Code TrapEnv trapKindCode trapKindOfCode)

inductive Refusal where
  | ir (r : A64Leaf.Refusal)
  | code (pc : BitVec 64) (tag why : String)
  | block (blk : Ir.Bid) (tag why : String)
  | fn (tag why : String)
  deriving DecidableEq, Repr

def Refusal.tag : Refusal → String
  | .ir r => r.tag
  | .code _ t _ => t
  | .block _ t _ => t
  | .fn t _ => t

def isLeafTarget (target : String) : Bool := target.startsWith "x86_64-linux"

def argRegs : List X64.Reg :=
  [X64.Reg.rdi, X64.Reg.rsi, X64.Reg.rdx, X64.Reg.rcx, X64.Reg.r8, X64.Reg.r9]

def savable : List X64.Reg :=
  [X64.Reg.rbx, X64.Reg.r12, X64.Reg.r13, X64.Reg.r14, X64.Reg.r15]

def calleeSaved : List X64.Reg := X64.Reg.rbp :: savable

def decodeAt (c : Code) (pc : BitVec 64) : Option (X64.Instr × Nat) :=
  X64.decode (X64.fetch c.readU8 pc X64.maxLen)

structure Frame where
  locals : Nat
  saved : List (X64.Reg × Nat)
  holes : A64Leaf.Holes := []
  inn : Nat := 0
  deriving DecidableEq, Repr

namespace Frame

def low (fr : Frame) : Int := -((24 + fr.locals : Nat) : Int)

def slot (below : Nat) : Int := -((8 + below : Nat) : Int)

def clear (fr : Frame) (rel : Int) (n : Nat) : Bool := fr.holes.apart 0 (rel - fr.low).toNat n

def inHole (fr : Frame) (rel : Int) (n : Nat) : Bool := decide (fr.low ≤ rel) && fr.holes.within 0 (rel - fr.low).toNat n

def ok (fr : Frame) : Bool :=
  fr.locals % 16 == 0 && decide (fr.locals ≤ 2 ^ 30) &&
  decide (fr.saved.map Prod.fst).Nodup && decide (fr.saved.map Prod.snd).Nodup &&
  fr.saved.all (fun p => savable.contains p.1 && decide (8 ≤ p.2) && decide (p.2 ≤ fr.locals) && p.2 % 8 == 0) &&
  (fr.holes.all (fun h => decide (16 ≤ h.1) && decide (h.1 + h.2 ≤ 16 + fr.locals)) &&
    fr.saved.all (fun p => fr.clear (slot p.2) 8)) &&
  (decide (fr.inn ≤ 2 ^ 20) && (fr.holes.isEmpty || fr.inn == 0))

def high (fr : Frame) : Int := ((8 + fr.inn : Nat) : Int)

def bodySp (fr : Frame) : Int := -((8 + fr.locals : Nat) : Int)

def arg (off : Nat) : Int := ((8 + off : Nat) : Int)

def bytes (fr : Frame) : Nat := 32 + fr.locals + fr.inn

end Frame

def regOfHint (s : String) : Option X64.Reg :=
  (List.finRange 16).find? (fun r => "x" ++ toString r.val == s)

def savedOfHint (s : A64Leaf.SavedHint) : Option (X64.Reg × Nat) :=
  match regOfHint s.reg with
  | some r => if savable.contains r && decide (s.fpOff < 0) then some (r, Int.natAbs s.fpOff) else none
  | none => none

def frameOfHint (h : A64Leaf.FnHint) : Frame :=
  { locals := h.frame.locals, saved := h.saved.filterMap savedOfHint, holes := h.frame.holes }

def climbs (c : Code) (pc : BitVec 64) : Nat → Bool
  | 0 => true
  | k + 1 =>
    match decodeAt c pc with
    | some (.alu (.bin .sub .q (.reg r) (.imm v)), n) =>
      r == X64.Reg.rsp && v == 4096#64 &&
        match decodeAt c (pc + BitVec.ofNat 64 n) with
        | some (.alu (.bin .or .q (.mem ⟨.reg q, none, d⟩) (.imm w)), m) =>
          q == X64.Reg.rsp && d == 0#64 && w == 0#64 &&
            climbs c (pc + BitVec.ofNat 64 n + BitVec.ofNat 64 m) k
        | _ => false
    | _ => false

def Frame.climbed (c : Code) (fr : Frame) : Bool :=
  match decodeAt c c.base with
  | some (.mem (.push (.reg r)), n) =>
    r == X64.Reg.rbp &&
      match decodeAt c (c.base + BitVec.ofNat 64 n) with
      | some (.alu (.mov .q (.reg p) (.reg q)), m) =>
        p == X64.Reg.rbp && q == X64.Reg.rsp &&
          climbs c (c.base + BitVec.ofNat 64 n + BitVec.ofNat 64 m) (fr.locals / 4096)
      | _ => false
  | _ => false

inductive StepsUntil (Stop : X64.State → Prop) : Nat → X64.State → X64.State → Prop where
  | zero {s : X64.State} : StepsUntil Stop 0 s s
  | succ {n : Nat} {s s' s'' : X64.State} :
      ¬ Stop s → X64.step s = .next s' → StepsUntil Stop n s' s'' → StepsUntil Stop (n + 1) s s''

def ReachStop (Stop : X64.State → Prop) (s s' : X64.State) : Prop := ∃ n : Nat, StepsUntil Stop n s s'

def ForeverStop (Stop : X64.State → Prop) (s : X64.State) : Prop :=
  ∃ f : Nat → X64.State, f 0 = s ∧ ∀ i, ¬ Stop (f i) ∧ X64.step (f i) = .next (f (i + 1))

theorem StepsUntil.trans {Stop : X64.State → Prop} {n m : Nat} {a b c : X64.State}
    (h1 : StepsUntil Stop n a b) (h2 : StepsUntil Stop m b c) : StepsUntil Stop (n + m) a c := by
  induction h1 with
  | zero => rw [Nat.zero_add]; exact h2
  | succ hns hs _ ih => rw [Nat.succ_add]; exact .succ hns hs (ih h2)

theorem ReachStop.refl {Stop : X64.State → Prop} (s : X64.State) : ReachStop Stop s s := ⟨0, .zero⟩

theorem ReachStop.trans {Stop : X64.State → Prop} {a b c : X64.State}
    (h1 : ReachStop Stop a b) (h2 : ReachStop Stop b c) : ReachStop Stop a c := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  exact ⟨n + m, hn.trans hm⟩

inductive TrapStub where
  | ud2 (info : Option (Ir.TrapKind × Option Nat))
  | call (handler : BitVec 64) (kind : Ir.TrapKind) (site : Nat)
  deriving DecidableEq, Repr

def stubSet (c : Code) (pc : BitVec 64) (r : X64.Reg) : Option (BitVec 32 × BitVec 64) :=
  match decodeAt c pc with
  | some (.alu (.mov .d (.reg r') (.imm v)), n) =>
    if r' = r then some (v.setWidth 32, pc + BitVec.ofNat 64 n) else none
  | _ => none

def decodeTrapStub (c : Code) (tenv : TrapEnv) (pc : BitVec 64) : Option TrapStub :=
  match decodeAt c pc with
  | some (.flow .ud2, _) => some (.ud2 (tenv.siteAt pc))
  | _ =>
    match tenv.handlerPc with
    | none => none
    | some h =>
      if c.inBounds h 1 then none
      else
        match stubSet c pc X64.Reg.rdi with
        | none => none
        | some (k, pc1) =>
          match stubSet c pc1 X64.Reg.rsi with
          | none => none
          | some (site, pc2) =>
            match decodeAt c pc2 with
            | some (.flow (.call rel), n) =>
              if pc2 + BitVec.ofNat 64 n + rel = h then
                (trapKindOfCode k.toNat).map (fun kind => .call h kind site.toNat)
              else none
            | _ => none

inductive Term where
  | ud2 (s : X64.State)
  | call (s : X64.State)

def runSteps : Nat → X64.State → Option X64.State
  | 0, s => some s
  | n + 1, s =>
    match X64.step s with
    | .next s' => runSteps n s'
    | _ => none

def runTrapStub (c : Code) (tenv : TrapEnv) (a : X64.State) : Option Term :=
  match decodeTrapStub c tenv a.rip with
  | some (.ud2 _) =>
    match X64.step a with
    | .fault .ud2 s => some (.ud2 s)
    | _ => none
  | some (.call h _ _) =>
    match runSteps 3 a with
    | some s => if s.rip = h then some (.call s) else none
    | none => none
  | none => none

def leafStop (c : Code) (tenv : TrapEnv) (ret : BitVec 64) (s : X64.State) : Prop :=
  s.rip = ret ∨ (decodeTrapStub c tenv s.rip).isSome = true

end X64Leaf

import PtxThreads.KernelCheck

namespace PtxThreads.Kernel

open Ptx

structure Launch where
  mod : Module
  blocks : Nat
  size : Nat
  rule : Exits := .free
  params : List Nat
  bytes : List (Nat × Option (BitVec 8))

namespace Launch

variable (u : Launch)

abbrev n : Nat := u.blocks * u.size

def layout : Layout u.n := grid u.blocks u.size u.rule

def up (a n : Nat) : Nat := (a + n - 1) / n * n

def offsets (sp : Space) (vs : List VarDecl) : List (String × Nat) × Nat :=
  (vs.filter (·.space == sp)).foldl (fun p v =>
    let at_ := up p.2 (v.align.getD v.ty.bytes)
    (p.1 ++ [(v.name, at_)], at_ + v.bytes)) ([], 0)

def entry : Option Func := u.mod.entry?

def sharedVars : List (String × Nat) × Nat := offsets .shared (u.mod.vars ++ (u.entry.map (·.vars)).getD [])

def localVars : List (String × Nat) × Nat := offsets .loc ((u.entry.map (·.vars)).getD [])

def find (l : List (String × Nat)) (name : String) : Option (BitVec 64) := (l.lookup name).map (BitVec.ofNat 64)

def window : Space → Nat
  | .shared => 2 ^ 56
  | .loc => 2 ^ 57
  | _ => 0

def wide : Space → Nat
  | .shared | .loc => 2 ^ 24
  | _ => 2 ^ 56

def env : Env where
  mod := u.mod
  sym := find u.sharedVars.1
  const := Mem.empty
  gen sp a := if a.toNat < wide sp then some (a + BitVec.ofNat 64 (window sp)) else none
  ungen sp g := if window sp ≤ g.toNat ∧ g.toNat < window sp + wide sp then some (g - BitVec.ofNat 64 (window sp)) else none
  func _ := none

def wordMem (v : Nat) (n : Nat) : Mem where
  mapped a := decide (a.toNat < n)
  byte a := if a.toNat < n then some (BitVec.ofNat 8 (v / 256 ^ a.toNat)) else none

def thread (f : Func) (i : Fin u.n) : Thread where
  fn := f
  param name := ((f.head.params.zip u.params).find? fun p => p.1.name == name).map fun p => wordMem p.2 p.1.bytes
  locals := find (u.sharedVars.1 ++ u.localVars.1)
  loc := Mem.fresh u.localVars.2
  top := BitVec.ofNat 64 u.localVars.2
  sreg r := match r with
    | .tidX => some (BitVec.ofNat 64 (i.val % u.size))
    | .ntidX => some (BitVec.ofNat 64 u.size)
    | .ctaidX => some (BitVec.ofNat 64 (i.val / u.size))
    | .nctaidX => some (BitVec.ofNat 64 u.blocks)
    | .laneid => some (BitVec.ofNat 64 (i.val % u.size % 32))
    | .tidY | .tidZ | .ctaidY | .ctaidZ => some 0#64
    | .ntidY | .ntidZ | .nctaidY | .nctaidZ => some 1#64
    | _ => none

def memory : Bytes
  | .glob a => (u.bytes.lookup a.toNat)
  | .shared _ a => if a.toNat < u.sharedVars.2 then some none else none

def start (f : Func) : (u.layout.core u.env).St := u.layout.start u.env (u.thread f) u.memory

def ended (s : (u.layout.core u.env).St) : Bool := (List.finRange u.n).all fun i => s.thr[i].isNone

inductive End where
  | same (steps : Nat) (mem : Bytes)
  | race (i j : Nat) (at_ : Spot)
  | stuck (i : Nat) (why : String)

def raceAt (s : (u.layout.core u.env).St) (i : Fin u.n) (l : Fin u.n × Thread) : Option (Nat × Spot) :=
  (s.log.find? (Core.bad i (u.layout.foot u.env l))).map fun k => (k.who.val, k.at_)

def why (s : (u.layout.core u.env).St) : End :=
  let bad := (List.finRange u.n).findSome? fun i => match s.thr[i] with
    | none => none
    | some l => match u.layout.view u.env l with
      | .go => match raceAt u s i l with
        | some (j, x) => some (.race i.val j x)
        | none => match step u.env (on l.2 (sees (u.layout.block i) s.mem)) with
          | .stuck w => some (.stuck i.val (reprStr w))
          | .ask q _ => some (.stuck i.val s!"asks {reprStr q}")
          | _ => none
      | _ => none
  match bad with
  | some e => e
  | none => match (List.finRange u.n).find? fun i => s.thr[i].isSome with
    | some i => .stuck i.val (if (u.layout.race u.env 1 1 s).2.isEmpty then "waits" else "out of steps")
    | none => .stuck u.n "out of steps"

def go (steps : Nat) : End :=
  match u.entry with
  | none => .stuck u.n "no entry"
  | some f =>
    let r := u.layout.race u.env steps steps (u.start f)
    match Core.replay (u.layout.runs u.env) (u.start f) r.2 with
    | some s => if u.ended s then .same r.2.length s.mem else u.why s
    | none => .stuck u.n "replay"

theorem go_same {steps len : Nat} {f : Func} {m : Bytes} (hf : u.entry = some f) (h : u.go steps = .same len m)
    {ks : List (Lab u.n)} {c : Block (u.layout.core u.env).machine}
    (hr : Run (u.layout.core u.env).machine ⟨fun i => some (i, u.thread f i), u.memory⟩ ks c) :
    ks.length ≤ len ∧ (Final c ∨ ∃ a c', Step (u.layout.core u.env).machine c a c') ∧ (Final c → c.mem = m) := by
  unfold go at h
  rw [hf] at h
  dsimp only at h
  split at h
  · rename_i s hs
    split at h
    · rename_i he
      cases h
      exact u.layout.all_schedules hs he hr
    · unfold why at h
      dsimp only at h
      split at h
      · rename_i e he
        subst h
        obtain ⟨i, _, hi⟩ := List.exists_of_findSome?_eq_some he
        repeat' split at hi
        all_goals cases hi
      · split at h <;> cases h
  · cases h

end Launch

end PtxThreads.Kernel

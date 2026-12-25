import Ir
import IrRun.Linux
set_option autoImplicit false

namespace Ir

def callee? (F : Fixed) (M : Module) (fr : Frame) : Option FnId :=
  match M.block? fr.fn fr.blk with
  | none => none
  | some b => match b.insts[fr.pos]? with
    | none => none
    | some i =>
      let first := fun (_ : Unit) => (i.args.head?.map (opnd F M.tab fr.env)).getD (.int 0)
      match i.op with
      | .call f => some f
      | .callInd => match first () with | .code a _ => F.fnAt a | _ => none
      | .cpuInit => M.tab.init
      | .callOnStack => if (first ()).word = F.table .mainAddr then M.tab.main else F.fnAt (first ()).word
      | _ => none

def stackLow (top : Nat) : List Frame → Nat
  | [] => top
  | fr :: rest => match fr.slots.getLast? with
    | some r => r.base.toNat
    | none => stackLow top rest

def stackSpots : List Lay → Nat → List Word
  | [], _ => []
  | l :: ls, top =>
    let a := (top - max 1 l.size) / max 16 l.align * max 16 l.align
    BitVec.ofNat 64 a :: stackSpots ls a

structure Chooser where
  stackTop : Nat
  depth : Nat
  fill : Nat → Raw

def Chooser.choice (R : Chooser) (F : Fixed) (M : Module) (n : Nat) (s : State) : Choice :=
  match s.frames with
  | [] => ⟨false, [], R.fill n⟩
  | fr :: _ => match callee? F M fr with
    | none => ⟨false, [], R.fill n⟩
    | some f => match M.block? f 0 with
      | none => ⟨false, [], R.fill n⟩
      | some b => match slotLays M.tab.types b with
        | [] => ⟨false, [], R.fill n⟩
        | ls =>
          let b := stackLow R.stackTop s.frames
          ⟨decide (b + R.depth < R.stackTop), stackSpots ls b, R.fill n⟩

structure Reply where
  ret : List UInt8
  seen : List UInt8
  does : List Do

inductive Stop (W : World) (M : Module) (s : State)
  | ended (e : End) (last : State) (steps : Nat) (h : ∃ tr, Ends W M s tr e)
  | asked (o : Ask) (as : List Val) (m : Mem) (steps : Nat) (h : ∃ tr, Asks W M s tr o as m)
  | outOfRules (o : Ask) (as : List Val) (steps : Nat)
  | limit (at_ : List FnId)
  | noChoice (steps : Nat)
  | seen (what : String) (steps : Nat)

theorem Runs.then {W : World} {M : Module} {s s' s'' : State} {tr' : List Event} (h : ∃ tr, Runs W M s tr s')
    (k : Step W M s' tr' s'') : ∃ tr, Runs W M s tr s'' := by
  obtain ⟨tr, h⟩ := h
  exact ⟨_, h.append (Runs.one k)⟩

def drive (num : Nat → Nat) (F : Fixed) (M : Module) (R : Chooser) (host : Ask → List Val → Mem → IO (Option Reply))
    (watch : State → IO (Option String)) (s₀ : State) :
    Nat → Nat → (s : State) → (∃ tr, Runs (Linux.worldBy num F) M s₀ tr s) → IO (Stop (Linux.worldBy num F) M s₀)
  | 0, _, s, _ => pure (.limit (s.frames.map (·.fn)))
  | fuel + 1, n, s, hr =>
    let c := R.choice F M n s
    match h : step F M c s with
    | .next s' => do match ← watch s' with
      | none => drive num F M R host watch s₀ fuel (n + 1) s' (Runs.then hr (.silent h))
      | some e => pure (.seen e n)
    | .fin e => pure (.ended e s n (hr.elim fun tr hr => ⟨tr, _, c, hr, h⟩))
    | .noChoice => pure (.noChoice n)
    | .ask o as k => do
      match ← host o (Linux.numbered num o as) s.mem with
      | none => pure (.asked o as s.mem n (hr.elim fun tr hr => ⟨tr, _, c, k, hr, h, rfl⟩))
      | some a => match ha : Linux.answer o (Linux.numbered num o as) s.mem a.ret a.seen a.does with
        | none => pure (.outOfRules o as n)
        | some m' => match ← watch (k a.ret m') with
          | none => drive num F M R host watch s₀ fuel (n + 1) (k a.ret m') (Runs.then hr (.outside h ⟨a.does, ha⟩))
          | some e => pure (.seen e n)

end Ir

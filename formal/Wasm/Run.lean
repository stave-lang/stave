import Wasm.Step

set_option autoImplicit false

namespace Wasm

def constant : Instr → Option Value
  | .i32Const v => some (.i32 v) | .i64Const v => some (.i64 v)
  | .f32Const v => some (.f32 v) | .f64Const v => some (.f64 v)
  | .vec (.const v) => some (.v128 v)
  | _ => none

def Memory.fresh (pages : Nat) : Memory := ⟨∅, pages⟩

def Memory.place (m : Memory) (d : Data) : Option Memory :=
  if d.offset.toNat + d.bytes.size ≤ m.size then
    some { m with bytes := (d.bytes.data.foldl (fun (b, a) x => (b.insert a x, a + 1)) (m.bytes, d.offset.toNat)).1 }
  else none

def Module.instance (M : Module) (left : Nat) : Option State := do
  let gs ← M.globals.mapM fun g => constant g.init
  guard (M.elems.all fun e => e.offset.toNat + e.funcs.length ≤ M.tableSize)
  let m ← M.data.foldlM Memory.place (Memory.fresh ((M.memory.map (·.min)).getD 0))
  pure ⟨[], gs, m, left⟩

def Module.exported (M : Module) (n : List UInt8) : Option Nat :=
  (M.exports.find? fun e => e.kind = .func ∧ e.name = n).map (·.index)

def State.enter (M : Module) (s : State) (f : Nat) (args : List Value) : Option State :=
  (M.activation f args).map fun fr => { s with frames := [fr] }

inductive Last
  | done (vs : List Value)
  | trap (k : Trap)
  | full
  | refused (q : Ask)
  | stuck (w : Stuck)
  | more

structure Halt where
  last : Last
  state : State
  steps : Nat

def runs (M : Module) (answer : State → Ask → Value) : Nat → Nat → State → Halt
  | 0, k, s => ⟨.more, s, k⟩
  | n + 1, k, s =>
    match step M s with
    | .next t => runs M answer n (k + 1) t
    | .done vs t => ⟨.done vs, t, k + 1⟩
    | .trap w => ⟨.trap w, s, k⟩
    | .full => ⟨.full, s, k⟩
    | .stuck w => ⟨.stuck w, s, k⟩
    | .ask q r => match r (answer s q) with
      | some t => runs M answer n (k + 1) t
      | none => ⟨.refused q, s, k⟩

theorem runs_goes (M : Module) (answer : State → Ask → Value) (n : Nat) : ∀ (k : Nat) (s : State),
    ∃ t, Goes M s t ∧ match (runs M answer n k s).last with
      | .done vs => step M t = .done vs (runs M answer n k s).state
      | .trap w => step M t = .trap w ∧ (runs M answer n k s).state = t
      | .full => step M t = .full ∧ (runs M answer n k s).state = t
      | .stuck w => step M t = .stuck w ∧ (runs M answer n k s).state = t
      | .refused q => ∃ r, step M t = .ask q r ∧ r (answer t q) = none
      | .more => (runs M answer n k s).state = t := by
  induction n with
  | zero => intro k s; exact ⟨s, .here s, rfl⟩
  | succ n ih =>
    intro k s
    unfold runs
    cases hs : step M s with
    | next t => obtain ⟨u, hu, h⟩ := ih (k + 1) t; exact ⟨u, .next hs hu, h⟩
    | done vs t => exact ⟨s, .here s, hs⟩
    | trap w => exact ⟨s, .here s, hs, rfl⟩
    | full => exact ⟨s, .here s, hs, rfl⟩
    | stuck w => exact ⟨s, .here s, hs, rfl⟩
    | ask q r =>
      cases hr : r (answer s q) with
      | none => simp only [hr]; exact ⟨s, .here s, r, hs, hr⟩
      | some t => simp only [hr]; obtain ⟨u, hu, h⟩ := ih (k + 1) t; exact ⟨u, .reply _ hs hr hu, h⟩

end Wasm

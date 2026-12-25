import IrRun.Exec
import IrRun.Setup
set_option autoImplicit false

namespace Ir

namespace Linear

def base : Nat := 0x40000000

inductive End | ret (v : Option Val) | trap (k : TrapKind) (site : Option Nat) | unreachable | other (what : String)

def _root_.Ir.Mem.grown (m : Mem) (top n : Nat) : Option Mem :=
  (Do.all m [.map (BitVec.ofNat 64 top) n]).map fun m =>
    { m with live := ⟨BitVec.ofNat 64 base, top + n - base, .heap⟩ ::
        m.live.filter fun r => r.kind != .heap || r.base.toNat < base || top + n ≤ r.base.toNat }

structure Memory where
  mem : Mem
  pages : Nat := base / 65536 + 1
  steps : Nat := 0

def Memory.answer (h : Memory) (o : Ask) (as : List Val) : Option (List UInt8 × Memory) :=
  match o with
  | .sys .wasmHeapBase => some (bytes 8 base, h)
  | .sys .wasmMemorySize => some (bytes 4 h.pages, h)
  | .sys .wasmMemoryGrow =>
    let n := (as.getD 0 (.int 0)).toInt.toNat
    if n = 0 then some (bytes 4 h.pages, h)
    else if h.pages + n > 65536 then some (bytes 4 0xffffffff, h)
    else (h.mem.grown (h.pages * 65536) (n * 65536)).map fun m => (bytes 4 h.pages, { h with mem := m, pages := h.pages + n })
  | _ => none

def run (F : Fixed) (M : Module) (R : Chooser) (watch : State → IO Unit) : Nat → Memory → State → IO (End × Memory)
  | 0, h, _ => return (.other "limit", h)
  | fuel + 1, h, s => do
    watch s
    let h := { h with mem := s.mem, steps := h.steps + 1 }
    match step F M (R.choice F M h.steps s) s with
    | .next t => run F M R watch fuel h t
    | .noChoice => return (.other "no choice", h)
    | .fin (.ret v m) => return (.ret v, { h with mem := m })
    | .fin (.trap k site m) => return (.trap k site, { h with mem := m })
    | .fin (.wrong w) => return (.other s!"wrong {repr w}", h)
    | .ask o as k => match h.answer o as with
      | some (r, h) => run F M R watch fuel h (k r h.mem)
      | none => return (if o matches .sys .wasmUnreachable then .unreachable else .other "no answer", h)

def begins (F : Fixed) (M : Module) (R : Chooser) (steps : Nat) (f : FnId) (as : List Val) (m : Mem) : Option State :=
  let slots := (M.block? f 0).elim [] fun b => stackSpots (slotLays M.tab.types b) R.stackTop
  start M { R.choice F M steps ⟨[], m⟩ with slots } f as m

def enter (F : Fixed) (M : Module) (R : Chooser) (watch : State → IO Unit) (fuel : Nat) (h : Memory) (f : FnId) : IO (End × Memory) :=
  match begins F M R h.steps f [] h.mem with
  | none => return (.other "does not start", h)
  | some s => run F M R watch fuel h s

def host (F : Fixed) (M : Module) (R : Chooser) (h : Memory) (symbol : String) : IO (Option Val) := do
  let some f := M.fns.findIdx? fun x => x.any (·.head.symbol == some symbol) | return none
  match ← enter F M R (fun _ => pure ()) 100000 h f with
  | (.ret v, _) => return v
  | _ => return none

def panic (F : Fixed) (M : Module) (R : Chooser) (h : Memory) : IO (List UInt8) := do
  match ← host F M R h "stave_last_panic_ptr", ← host F M R h "stave_last_panic_len" with
  | some (.addr a), some (.int n) =>
    let cs : List (Option UInt8) := h.mem.cells a n.toNat
    return cs.map (·.getD 0)
  | _, _ => return []

end Linear

end Ir

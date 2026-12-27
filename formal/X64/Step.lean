import X64.Decode
import X64.Exec.Alu
import X64.Exec.Shift
import X64.Exec.Mem
import X64.Exec.Flow

set_option autoImplicit false

namespace X64

def maxLen : Nat := 15

def fetch (m : MemFn) (a : BitVec 64) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 =>
    match m a with
    | some b => b :: fetch m (a + 1#64) n
    | none => []

def execInstr (s : State) (next : BitVec 64) : Instr → Exec State
  | .alu i => execAlu s next i
  | .shift i => execShift s next i
  | .mem i => execMem s next i
  | .flow i => execFlow s next i

def step (s : State) : StepOut :=
  let bytes := fetch s.mem s.rip maxLen
  if bytes.isEmpty then .fault (.unmapped s.rip) s
  else
    match decode bytes with
    | none => .unmodeled bytes s
    | some (i, n) =>
      match execInstr s (s.rip + BitVec.ofNat 64 n) i with
      | .ok s' => .next s'
      | .error (.fault k) => .fault k s
      | .error .unmodeled => .unmodeled bytes s

end X64

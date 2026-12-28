import A64.Step

set_option autoImplicit false

open A64

def hex (s : String) : Nat :=
  s.foldl (fun n c => 16 * n + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

def fromAt : Nat := 0x10000
def toAt : Nat := 0x20000
def codeAt : Nat := 0x1000
def size : Nat := 4096
def middle : Nat := 2048

def begin (from_ : Array Nat) (w v : Nat) : State :=
  { gprs := fun i => if i.val = 0 then BitVec.ofNat 64 (fromAt + middle) else if i.val = 1 then BitVec.ofNat 64 (toAt + middle) else 0#64
    sp := 0x8000#64
    pc := BitVec.ofNat 64 codeAt
    nzcv := Nzcv.ofBitVec 0#4
    mem := fun a =>
      let n := a.toNat
      if codeAt ≤ n ∧ n < codeAt + 4 then some (BitVec.ofNat 8 (w >>> (8 * (n - codeAt))))
      else if codeAt + 4 ≤ n ∧ n < codeAt + 8 then some (BitVec.ofNat 8 (v >>> (8 * (n - codeAt - 4))))
      else if fromAt ≤ n ∧ n < fromAt + size then some (BitVec.ofNat 8 (from_.getD (n - fromAt) 0))
      else if toAt ≤ n ∧ n < toAt + size then some 0#8
      else none
    sysregs := fun _ => 0#64 }

def twice (s : State) : Option State :=
  match step s with
  | .next t => match step t with
    | .next u => some u
    | _ => none
  | _ => none

def seen (s : State) (first : Nat) : List Nat :=
  let lo := first - 40
  (List.range 112).map fun k => if lo + k < size then ((s.mem (BitVec.ofNat 64 (toAt + lo + k))).map (·.toNat)).getD 256 else 0

def wanted (first : Nat) (outs : Array Nat) : List Nat :=
  let lo := first - 40
  (List.range 112).map fun k => if first ≤ lo + k then outs.getD (lo + k - first) 0 else 0

def main (argv : List String) : IO UInt32 := do
  let lines := (← IO.FS.lines (argv.headD "")).toList.map fun l => l.splitOn " "
  let from_ := ((lines.findSome? fun | "in" :: r => some (r.map hex).toArray | _ => none).getD #[])
  let mut ops := 0
  let mut bad := 0
  for l in lines do
    if let "op" :: r := l then
      ops := ops + 1
      let r := (r.map hex).toArray
      let (w, v, first, count) := (r.getD 0 0, r.getD 1 0, r.getD 2 0, r.getD 3 0)
      let outs := r.extract 6 r.size
      let ok := outs.size == count && (count == 16 || count == 32) && match twice (begin from_ w v) with
        | some s => seen s first == wanted first outs &&
            s.gprs 0 == BitVec.ofNat 64 (fromAt + middle + r.getD 4 0) && s.gprs 1 == BitVec.ofNat 64 (toAt + middle + r.getD 5 0)
        | none => false
      if !ok then
        if bad < 20 then IO.println s!"{r.getD 0 0} {r.getD 1 0} first {first} count {count} differs"
        bad := bad + 1
  IO.println s!"pairs {ops} bad {bad}"
  return if bad == 0 && ops != 0 && from_.size == size then 0 else 1

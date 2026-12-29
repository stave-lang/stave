import A64Run.Spec

set_option autoImplicit false

open A64 A64Run

def hex (s : String) : Nat :=
  s.foldl (fun n c => 16 * n + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

def areaAt : Nat := 0x10000
def codeAt : Nat := 0x1000
def area : Nat := 192

def begin (r : Array Nat) : State :=
  let at_ (i : Nat) : Nat := r.getD i 0
  { gprs := fun i => if i.val = 0 then BitVec.ofNat 64 (areaAt + at_ 3) else if i.val < 6 then BitVec.ofNat 64 (at_ (3 + i.val)) else 0#64
    vregs := fun i => if i.val < 4 then BitVec.ofNat 64 (at_ (10 + 2 * i.val)) ++ BitVec.ofNat 64 (at_ (9 + 2 * i.val)) else 0#128
    sp := 0x8000#64
    pc := BitVec.ofNat 64 codeAt
    nzcv := Nzcv.ofBitVec 0#4
    mem := fun a =>
      let n := a.toNat
      if codeAt ≤ n ∧ n < codeAt + 8 then some (BitVec.ofNat 8 (at_ (1 + (n - codeAt) / 4) >>> (8 * ((n - codeAt) % 4))))
      else if areaAt ≤ n ∧ n < areaAt + area then some (BitVec.ofNat 8 (at_ (17 + (n - areaAt) / 8) >>> (8 * ((n - areaAt) % 8))))
      else none
    sysregs := fun _ => 0#64 }

def same (r : Array Nat) (s : State) : Bool :=
  let at_ (i : Nat) : Nat := r.getD (41 + i) 0
  (List.range 6).all (fun i => gpr s i == BitVec.ofNat 64 (at_ i + if i = 0 then areaAt else 0)) &&
    (List.range 4).all (fun i => vreg s (BitVec.ofNat 5 i) == BitVec.ofNat 64 (at_ (7 + 2 * i)) ++ BitVec.ofNat 64 (at_ (6 + 2 * i))) &&
    (List.range 24).all (fun i => dwordAt s.mem (BitVec.ofNat 64 (areaAt + 8 * i)) == some (BitVec.ofNat 64 (at_ (14 + i)))) &&
    s.pc == BitVec.ofNat 64 (codeAt + 4 * r.getD 0 0)

def main (argv : List String) : IO UInt32 := do
  let mut ops := 0
  let mut bad := 0
  for l in (← IO.FS.lines (argv.headD "")) do
    if let "op" :: r := l.splitOn " " then
      ops := ops + 1
      let r := (r.map hex).toArray
      let ok := r.size == 79 && match runN (r.getD 0 0) (begin r) with
        | some s => same r s
        | none => false
      if !ok then
        if bad < 20 then IO.println s!"{BitVec.ofNat 32 (r.getD 1 0)} {BitVec.ofNat 32 (r.getD 2 0)} differs"
        bad := bad + 1
  IO.println s!"words {ops} bad {bad}"
  return if bad == 0 && ops != 0 then 0 else 1

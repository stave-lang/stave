import A64Run.VMemM

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

inductive Fix where
  | keep
  | apart (es : Nat)
  | copy (es : Nat)
  deriving DecidableEq, Repr

structure Fan where
  vm : VM
  rs : List Reg
  fix : Fix
  n : Nat
  deriving DecidableEq, Repr

def laneB (v : BitVec 128) (i : Nat) : BitVec 8 := v.extractLsb' (8 * i) 8

def joinB (n : Nat) (f : Nat → BitVec 8) : BitVec 128 :=
  (List.range n).foldl (fun v i => v ||| (f i).setWidth 128 <<< (8 * i)) 0#128

def apartV (s : State) (rs : List Reg) (n es j : Nat) : BitVec 128 :=
  joinB n fun i =>
    let k := (i / es * rs.length + j) * es + i % es
    laneB (vreg s (rs.getD (k / n) 0#5)) (k % n)

def Fan.regs (d : Fan) : List Reg :=
  match d.fix with
  | .keep => []
  | _ => d.rs

def Fan.val (d : Fan) (s : State) (r : Reg) : BitVec 128 :=
  match d.fix with
  | .keep => vreg s r
  | .apart es => apartV s d.rs d.n es (d.rs.idxOf r)
  | .copy es => joinB d.n fun i => laneB (vreg s r) (i % es)

def setQs (s : State) (l : List (Reg × BitVec 128)) : State :=
  l.foldl (fun s p => putQ s p.1 p.2) s

def execFan (s : State) (d : Fan) : Option State :=
  (execVM s d.vm).map fun t => setQs t (d.regs.map fun r => (r, d.val t r))

def manyOf (o : BitVec 4) : Option (Nat × Bool) :=
  match o.toNat with
  | 0 => some (4, true)
  | 2 => some (4, false)
  | 4 => some (3, true)
  | 6 => some (3, false)
  | 7 => some (1, false)
  | 8 => some (2, true)
  | 10 => some (2, false)
  | _ => none

def oneSz (k : Nat) : VSz :=
  match k with
  | 0 => .b
  | 1 => .h
  | 2 => .s
  | _ => .d

def fanOf (w : BitVec 32) : Option Fan :=
  let rt := w.extractLsb' 0 5
  let rn := w.extractLsb' 5 5
  let k := (w.extractLsb' 10 2).toNat
  let q := w.getLsbD 30
  let st := !w.getLsbD 22
  let at_ (len : Nat) : Option VAddr :=
    if !w.getLsbD 23 then (if w.extractLsb' 16 5 = 0#5 then some (.imm rn 0#64) else none)
    else if w.extractLsb' 16 5 = 31#5 then some (.post rn (BitVec.ofNat 64 len)) else none
  if w &&& 0xbf200000#32 = 0x0c000000#32 then
    (manyOf (w.extractLsb' 12 4)).bind fun (c, mix) =>
      if mix && (st || (k == 3 && !q)) then none
      else
        let rs := (List.range c).map fun i => rt + BitVec.ofNat 5 i
        let n := if q then 16 else 8
        (at_ (c * n)).map fun a => ⟨⟨st, rs.flatMap fun r => (if q then VSz.q else .d).chunks r, a⟩, rs, if mix then .apart (2 ^ k) else .keep, n⟩
  else if w &&& 0xbf60f000#32 = 0x0d40c000#32 then
    (at_ (2 ^ k)).map fun a => ⟨⟨false, (oneSz k).chunks rt, a⟩, [rt], .copy (2 ^ k), if q then 16 else 8⟩
  else none

end A64Run

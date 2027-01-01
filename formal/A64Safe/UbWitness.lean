import A64Safe.UbDrop

set_option autoImplicit false

namespace A64Safe.Ub.Witness

open A64 A64Run A64Safe.Ub

def witMem (bs : List (Nat × Nat)) (regions : List (Nat × Nat)) (a : BitVec 64) : Option (BitVec 8) :=
  if 0x7ffec000 ≤ a.toNat ∧ a.toNat < 0x7fff0000 then some 0#8
  else if regions.any (fun h => decide (h.1 ≤ a.toNat ∧ a.toNat < h.1 + h.2)) then some 0#8
  else (bs.find? (fun p => p.1 == a.toNat)).map (fun p => BitVec.ofNat 8 p.2)

def witGprs (rs : List (Nat × Nat)) (i : Fin 31) : BitVec 64 :=
  match rs.find? (fun p => p.1 == i.val) with
  | some p => BitVec.ofNat 64 p.2
  | none => 0#64

def mkBytes (base : Nat) (ws : List (BitVec 32)) : List (Nat × Nat) :=
  (ws.zipIdx).flatMap fun (w, i) =>
    let a := base + 4 * i
    let n := w.toNat
    [(a, n % 256), (a + 1, (n / 256) % 256), (a + 2, (n / 65536) % 256), (a + 3, (n / 16777216) % 256)]

def mkSegs (segs : List (Nat × List (BitVec 32))) : List (Nat × Nat) :=
  segs.flatMap fun (base, ws) => mkBytes base ws

def mkState (pc0 : BitVec 64) (segs : List (Nat × List (BitVec 32))) (rs : List (Nat × Nat)) (regions : List (Nat × Nat)) : State :=
  { gprs := witGprs rs
    sp := 0x7fff0000#64
    pc := pc0
    nzcv := Nzcv.zero
    mem := witMem (mkSegs segs) regions
    sysregs := fun _ => 0#64
    vregs := fun _ => 0#128 }

inductive CallEv where
  | mallocOk (steps : Nat) (pc : BitVec 64) (cw : BitVec 32) (rpc : BitVec 64) (base : BitVec 64) (size : Nat)
  | mallocNull (steps : Nat) (pc : BitVec 64) (cw : BitVec 32) (rpc : BitVec 64)
  | freeCall (steps : Nat) (pc : BitVec 64) (cw : BitVec 32) (rpc : BitVec 64) (base : BitVec 64)
  | extQuiet (steps : Nat) (pc : BitVec 64) (cw : BitVec 32) (rpc : BitVec 64)
  | arenaAlloc (steps : Nat) (pc : BitVec 64) (cw : BitVec 32) (rpc : BitVec 64) (base : BitVec 64) (size : Nat) (arena : Nat)
  | bailout (steps : Nat) (pc : BitVec 64) (cw : BitVec 32)

def afterCall (s : State) (rpc : BitVec 64) (ret0 : Option (BitVec 64)) : State :=
  { s with
    gprs := fun i =>
      if i.val == 0 then ret0.getD 0#64
      else if 19 ≤ i.val && i.val < 30 then s.gprs i
      else 0#64
    vregs := fun _ => 0#128
    nzcv := Nzcv.zero
    pc := rpc }

def runPhase : List CallEv → State → List (Nat × Nat × Nat) → Option (State × List (Nat × Nat × Nat) × Bool)
  | [], s, blks => some (s, blks, false)
  | .mallocOk k cpc cw rpc base size :: rest, s, blks =>
    match runN k s with
    | some t =>
      if t.pc == cpc && t.readU32 t.pc == some cw
      then runPhase rest (afterCall t rpc (some base)) (blks ++ [(base.toNat, size, 0)])
      else none
    | none => none
  | .mallocNull k cpc cw rpc :: rest, s, blks =>
    match runN k s with
    | some t =>
      if t.pc == cpc && t.readU32 t.pc == some cw
      then runPhase rest (afterCall t rpc (some 0#64)) blks
      else none
    | none => none
  | .freeCall k cpc cw rpc base :: rest, s, blks =>
    match runN k s with
    | some t =>
      if t.pc == cpc && t.readU32 t.pc == some cw && gpr t 0 == base
      then runPhase rest (afterCall t rpc none) (blks.filter fun b => b.1 != base.toNat)
      else none
    | none => none
  | .extQuiet k cpc cw rpc :: rest, s, blks =>
    match runN k s with
    | some t =>
      if t.pc == cpc && t.readU32 t.pc == some cw
      then runPhase rest (afterCall t rpc none) blks
      else none
    | none => none
  | .arenaAlloc k cpc cw rpc base size arena :: rest, s, blks =>
    match runN k s with
    | some t =>
      if t.pc == cpc && t.readU32 t.pc == some cw
      then runPhase rest (afterCall t rpc (some base)) (blks ++ [(base.toNat, size, arena)])
      else none
    | none => none
  | .bailout k cpc cw :: [], s, blks =>
    match runN k s with
    | some t =>
      if t.pc == cpc && t.readU32 t.pc == some cw
      then some (t, blks, true)
      else none
    | none => none
  | .bailout _ _ _ :: _ :: _, _, _ => none

def unmapRange (lo size : Nat) (m : Mem) : Mem :=
  fun a => if lo ≤ a.toNat ∧ a.toNat < lo + size then none else m a

def resetForPhase2 (s : State) (pc2 : BitVec 64) (rs2 : List (Nat × Nat)) (unmap : List (Nat × Nat)) : State :=
  let mem0 : Mem := unmap.foldl (fun m r => unmapRange r.1 r.2 m) s.mem
  let mem1 : Mem := fun a =>
    if 0x7ffec000 ≤ a.toNat ∧ a.toNat < 0x7fff0000 then some 0#8 else mem0 a
  { gprs := witGprs rs2
    sp := 0x7fff0000#64
    pc := pc2
    nzcv := Nzcv.zero
    mem := mem1
    sysregs := fun _ => 0#64
    vregs := fun _ => 0#128 }

def arenaUafChk (s0 : State) (evs1 : List CallEv) (tail1 : Nat) (retPc1 : BitVec 64) (arena : Nat)
    (pc2 : BitVec 64) (rs2 : List (Nat × Nat)) (evs2 : List CallEv) (tail2 : Nat) (faultPc : BitVec 64) : Bool :=
  match runPhase evs1 s0 [] with
  | some (s1, blks, false) =>
    match runN tail1 s1 with
    | some t1 =>
      if t1.pc != retPc1 then false
      else
        let gone := (blks.filter fun b => b.2.2 == arena).map fun b => (b.1, b.2.1)
        if gone.isEmpty then false
        else
          let s2 := resetForPhase2 t1 pc2 rs2 gone
          match runPhase evs2 s2 [] with
          | some (s2', _, false) =>
            match runN tail2 s2' with
            | some t2 =>
              t2.pc == faultPc &&
                (touches t2).any (fun x => gone.any fun r => decide (x.a.toNat < r.1 + r.2 ∧ r.1 < x.a.toNat + x.len)) &&
                (next1 t2).isNone
            | none => false
          | _ => false
    | none => false
  | _ => false

def bailoutInitChk (s0 : State) (evs1 : List CallEv) (pc2 : BitVec 64) (rs2 : List (Nat × Nat))
    (evs2 : List CallEv) (tail2 : Nat) (faultPc : BitVec 64) : Bool :=
  match runPhase evs1 s0 [] with
  | some (s1, _, true) =>
    let s2 := resetForPhase2 s1 pc2 rs2 []
    match runPhase evs2 s2 [] with
    | some (s2', _, false) =>
      match runN tail2 s2' with
      | some t2 =>
        t2.pc == faultPc &&
          ((touches t2).any (fun x => x.a == 0#64) || (next1 t2).isNone)
      | none => false
    | _ => false
  | _ => false

end A64Safe.Ub.Witness

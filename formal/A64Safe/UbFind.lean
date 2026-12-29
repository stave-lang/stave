import A64Safe.UbKinds

set_option autoImplicit false

namespace A64Safe.Ub.Find

open A64 A64Run A64Safe.Ub

def inf : Int := 1180591620717411303424

def targetsOf (len i : Nat) : Slot → List Nat
  | .word w =>
    let t (d : BitVec 64) := (targetI len i (d <<< 2)).toList
    match decode w with
    | some (.b imm) => t (imm.signExtend 64)
    | some (.bCond _ imm) | some (.cbz _ _ imm) | some (.cbnz _ _ imm) => t (imm.signExtend 64) ++ [i + 1]
    | some (.tbz _ _ imm) | some (.tbnz _ _ imm) => t (imm.signExtend 64) ++ [i + 1]
    | some (.ret _) | some (.br _) | some (.brk _) => []
    | _ => [i + 1]
  | .tail _ => []
  | _ => [i + 1]

def edges (code : List Slot) : List (Nat × Nat) :=
  (code.zipIdx).flatMap fun (sl, i) => (targetsOf code.length i sl).map (i, ·)

def backHeads (code : List Slot) : List Nat := ((edges code).filter fun (i, j) => j ≤ i).map (·.2) |>.eraseDups

def joinHeads (code : List Slot) : List Nat :=
  let e := edges code
  (List.range code.length).filter fun j => (e.filter (·.2 == j)).length ≥ 2 || e.any fun (i, k) => k == j && k ≤ i

structure Seen where
  outs : Array (Nat × St) := #[]
  seen : Array (Nat × St) := #[]
  bad : Option Nat := none
  steps : Nat := 0

partial def explore (c : Cfg) (heads : List Nat) (limit : Nat) (stack : List (Nat × St × Bool)) (s : Seen) : Seen :=
  match stack with
  | [] => s
  | (i, A, first) :: rest =>
    if s.bad.isSome then s
    else if s.steps > limit then { s with bad := some 1000000 }
    else if !first && heads.contains i then explore c heads limit rest { s with outs := s.outs.push (i, A) }
    else match c.next i A with
      | none => { s with bad := some i, seen := s.seen.push (i, A) }
      | some l => explore c heads limit (l.map (fun p => (p.1, p.2, false)) ++ rest) { s with seen := s.seen.push (i, A), steps := s.steps + 1 }

def consts (code : List Slot) : List Int :=
  let l := code.flatMap fun s => match s with
    | .word w => match decode w with
      | some (.addSubImm _ _ _ _ imm sh) => [((if sh then imm.toNat * 4096 else imm.toNat) : Int)]
      | some (.movWide _ _ _ imm hw) => [((imm.toNat * 2 ^ (16 * hw.toNat)) : Int)]
      | some (.condCmpImm _ _ _ k _ _) => [(k.toNat : Int)]
      | _ => []
    | _ => []
  l.flatMap fun k => [k - 1, k, k + 1, -k, -k - 1]

def ladder (code : List Slot) : Array Int :=
  let l := consts code ++ [0, 1, -1, 15, 31, 63, 127, 255, 65535, 2147483647, 2147483648, 4294967295, 9223372036854775807, 18446744073709551615, inf, -inf, -2147483648, -4096]
  (l.eraseDups.toArray).qsort (· < ·)

def wide1 (ts : Array Int) (old new : AV) : AV :=
  let lo := if new.lo < old.lo then (ts.filter (· ≤ new.lo)).back?.getD (-inf) else new.lo
  let hi := if new.hi > old.hi then (ts.find? (· ≥ new.hi)).getD inf else new.hi
  if (lo ≤ -inf || hi ≥ inf) && new.root = .num then full (Nat.gcd new.m P64) new.r
  else if new.root = .num then ⟨.num, lo, hi, new.m, new.r⟩
  else { new with lo := lo, hi := hi }

def joinSt (al : Als) (A B : St) : St :=
  { x := (List.range 31).map fun r => (at_ A.x r).join al (at_ B.x r)
    sp := A.sp.join al B.sp
    cells := A.cells.filterMap fun e => (B.cells.find? fun d => d.off == e.off && d.mw == e.mw).map fun d => { e with v := e.v.join al d.v }
    cp := A.cp.filter fun p => B.cp.contains p
    fl := if A.cc.isNone && B.cc.isNone && A.fl == B.fl then A.fl else none
    cc := none }

def wideSt (ts : Array Int) (old new : St) : St :=
  { new with
    x := (List.range 31).map fun r => wide1 ts (at_ old.x r) (at_ new.x r)
    sp := wide1 ts old.sp new.sp
    cells := new.cells.map fun e => match old.cells.find? fun d => d.off == e.off && d.mw == e.mw with
      | some d => { e with v := wide1 ts d.v e.v }
      | none => e }

structure Fix where
  inv : List (Nat × St) := []
  seen : Array (Nat × St) := #[]
  bad : Option Nat := none
  steps : Nat := 0

partial def settle (c : Cfg) (heads : List Nat) (ts : Array Int) (limit : Nat) (work : List (Nat × St)) (count : List (Nat × Nat)) (inv : List (Nat × St)) : Except Nat (List (Nat × St)) := do
  match work with
  | [] => return inv
  | (h, A) :: rest =>
    match inv.find? (·.1 == h) with
    | some (_, B) =>
      if A.le c.al B then settle c heads ts limit rest count inv
      else
        let n := ((count.find? (·.1 == h)).map (·.2)).getD 0
        let J := joinSt c.al B A
        let J := if n ≥ 2 then wideSt ts B J else J
        let J := if n ≥ 12 then { J with cells := [], x := (List.range 31).map fun r => if at_ J.x r == at_ B.x r then at_ B.x r else top } else J
        if n > 40 then throw 1000001
        let s := explore c heads limit [(h, J, true)] {}
        if let some i := s.bad then throw i
        settle c heads ts limit (rest ++ s.outs.toList) ((h, n + 1) :: count.filter (·.1 != h)) ((h, J) :: inv.filter (·.1 != h))
    | none =>
      let s := explore c heads limit [(h, { A with cc := none, fl := if A.cc.isNone then A.fl else none }, true)] {}
      if let some i := s.bad then throw i
      settle c heads ts limit (rest ++ s.outs.toList) ((h, 0) :: count) ((h, { A with cc := none, fl := if A.cc.isNone then A.fl else none }) :: inv)

def solve (c : Cfg) (heads : List Nat) (limit : Nat) : Fix :=
  let s := explore c heads limit [(0, entrySt c, false)] {}
  match s.bad with
  | some i => { bad := some i, seen := s.seen }
  | none =>
    match settle c heads (ladder c.code) limit s.outs.toList [] [] with
    | .error i => { bad := some i, seen := s.seen }
    | .ok inv =>
      let all := inv.foldl (fun s (h, A) => explore c heads (10 * limit) [(h, A, true)] { s with outs := #[], steps := s.steps }) s
      { inv := inv, seen := all.seen, bad := all.bad, steps := all.steps }

structure Facts where
  far : List Nat := []
  low : Int := 0
  spLow : Int := 0
  loose : List Nat := []
  deriving Inhabited

def readsOf : Instr → List Reg
  | .logicImm _ _ _ rn _ _ _ => [rn]
  | .logicReg _ _ _ rn rm _ _ => [rn, rm]
  | .bitfield _ _ _ rn _ _ _ => [rn]
  | .extr _ _ rn rm _ _ => [rn, rm]
  | .shiftReg _ _ _ rn rm => [rn, rm]
  | .madd _ _ rn rm ra | .msub _ _ rn rm ra => [rn, rm, ra]
  | .condSel _ _ _ rn rm _ => [rn, rm]
  | .addSubReg _ _ _ rn rm _ _ => [rn, rm]
  | _ => []

def storesOf : Slot → List Reg
  | .word w => match decode w with
    | some (.str _ rt _) => [rt]
    | some (.stp _ a b _) => [a, b]
    | some _ => []
    | none => []
  | .memLo (.str _ _) rt _ _ => [rt]
  | _ => []

def isMov (w : BitVec 32) : Bool := match decode w with
  | some (.logicReg .orr .x _ rn _ _ k) => rn == 31#5 && k == 0#6
  | some (.logicImm _ _ rd _ _ _ _) => rd == 31#5
  | some (.addSubReg _ _ rd _ _ _ _) => rd == 31#5
  | _ => false

def facts (c : Cfg) (seen : Array (Nat × St)) : Facts := Id.run do
  let mut f : Facts := {}
  for (i, A) in seen do
    let some sl := c.code[i]? | continue
    let lows (r : Nat) : Int := let v := at_ A.x r; if v.root == .sp then min v.lo 0 else 0
    for y in accs c.al A sl do
      if y.st && y.a.root != .sp && !f.far.contains i then
        f := if y.a.root == .num then { f with loose := f.loose ++ [i] } else { f with far := f.far ++ [i] }
    if A.sp.lo < f.spLow then f := { f with spLow := A.sp.lo }
    let mut lo := f.low
    for r in storesOf sl do
      if r.toNat < 31 then lo := min lo (lows r.toNat)
    if isCall sl then for r in List.range 9 do lo := min lo (lows r)
    if let .word w := sl then
      if !isMov w then
        if let some j := decode w then
          for r in readsOf j do
            if r.toNat < 31 && (at_ A.x r.toNat).root == .sp then
              let rd := (w.extractLsb' 0 5).toNat
              let after := match c.next i A with | some ((_, B) :: _) => (at_ B.x rd).root | _ => .num
              if rd < 31 && after != .sp then lo := min lo (lows r.toNat)
        else for r in [(w.extractLsb' 5 5).toNat] do if r < 31 then lo := min lo (lows r)
    f := { f with low := lo }
  return { f with far := (f.far ++ if f.low < 0 then [] else f.loose).eraseDups }

def lost (c : Cfg) (runs : List Fix) (bad : Root → Bool) : Option Nat := Id.run do
  for fx in runs do
    if fx.inv.isEmpty then continue
    for (i, A) in fx.seen do
      let some l := c.next i A | continue
      for (j, A') in l do
        let some (_, B) := fx.inv.find? (·.1 == j) | continue
        for r in List.range 31 do
          if bad (at_ A'.x r).root && (at_ B.x r).root == .num then return some i
        for e in A'.cells do
          if bad e.v.root then
            match B.cells.find? fun d => d.off == e.off && d.mw == e.mw with
            | some d => if d.v.root == .num then return some i
            | none => return some i
  return none

def callsAt (code : List Slot) : List Nat := (code.zipIdx.filter fun (s, _) => isCall s).map (·.2)

structure Ready where
  c : Cfg
  fix : Fix
  heads : List Nat

partial def ready (c : Cfg) (n : Nat) (flat : Bool := false) : Except (Nat × Cfg) Ready :=
  let go (heads : List Nat) (limit : Nat) : Except (Nat × Cfg) Ready :=
    let fx := solve c heads limit
    let f := facts c fx.seen
    let far := f.far.filter fun i => !c.far.contains i
    let calls := callsAt c.code
    let low := max f.low (-(c.D : Int))
    let keep := calls.map fun i => (i, low)
    let old := (c.keep.head?.map (·.2)).getD 0
    if n > 0 && (!far.isEmpty || (!calls.isEmpty && (c.keep.isEmpty || low < old))) then
      ready { c with far := c.far ++ far, keep := if c.keep.isEmpty || low < old then keep else c.keep } (n - 1) flat
    else match fx.bad with
      | some i => .error (i, c)
      | none =>
        let D := (-f.spLow).toNat
        .ok ⟨{ c with D := D, keep := c.keep.map fun p => (p.1, max p.2 (-(D : Int))) }, fx, heads⟩
  if flat then go [] 4000
  else match go (backHeads c.code) 1500 with
  | .ok r => .ok r
  | .error (i, c') => if i ≥ 1000000 then go (joinHeads c.code) 20000 else .error (i, c')

end A64Safe.Ub.Find

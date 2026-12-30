import A64Run.Plan

namespace A64Run.Plan

open A64

def frameOff (ns : Array Node) (off : Array Int) (depth : Nat) : Option Nat :=
  (List.range ns.size).findSome? fun pc => match ns[pc]!.instr with
    | some (.addSubImm .add .x rd rn imm sh) =>
      if rn = 31#5 ∧ rd = 29#5 then some (off[pc]! + depth + (if sh then imm.toNat * 4096 else imm.toNat)).toNat else none
    | _ => none

def ownSpots (ns : Array Node) (seen : Array Bool) (off : Array Int) (depth : Nat) : List Nat :=
  let fp := frameOff ns off depth
  let at_ (pc : Nat) (rn : Reg) : Option Nat :=
    if rn = 31#5 then some (off[pc]! + depth).toNat else if rn = 29#5 then fp else none
  let l := (List.range ns.size).filterMap fun pc =>
    if !seen[pc]! then none
    else match ns[pc]!.instr with
      | some (.addSubImm .add .x rd rn imm sh) =>
        if rd = 31#5 ∨ rd = 29#5 then none else (at_ pc rn).map (· + (if sh then imm.toNat * 4096 else imm.toNat))
      | some (.addSubImm .sub .x rd rn imm sh) =>
        if rd = 31#5 ∨ rd = 29#5 then none else (at_ pc rn).map (· - (if sh then imm.toNat * 4096 else imm.toNat))
      | some (.str _ _ (.regOff rn ..)) => at_ pc rn
      | some (.ldr _ _ (.regOff rn ..)) => at_ pc rn
      | _ => none
  (l.filter (· < depth)).mergeSort.eraseDups

def ownCells (ns : Array Node) (seen : Array Bool) (off : Array Int) (depth : Nat) (wide : Bool) : List (Nat × Nat) :=
  let fp := frameOff ns off depth
  let at_ (pc : Nat) (rn : Reg) (d : Int) (n : Nat) : List (Nat × Nat) :=
    if rn = 31#5 then [((off[pc]! + depth + d).toNat, n)] else if rn = 29#5 then fp.toList.map fun (f : Nat) => (((f : Int) + d).toNat, n) else []
  let ok (r : Reg) : Bool := wide || decide (19 ≤ r.toNat ∧ r.toNat ≤ 30)
  let l := (List.range ns.size).flatMap fun pc =>
    if !seen[pc]! then []
    else match ns[pc]!.instr with
      | some (.stp .x a _ (.off b i)) | some (.stp .x a _ (.preIdx b i)) => if ok a then at_ pc b (i.toInt * 8) 16 else []
      | some (.str .x a (.unsignedOff b i)) => if ok a then at_ pc b (i.toNat * 8) 8 else []
      | some (.str .x a (.unscaledOff b i)) | some (.str .x a (.preIdx b i)) => if ok a then at_ pc b i.toInt 8 else []
      | _ => []
  (l.mergeSort fun a b => a.1 ≤ b.1).eraseDups

def lentZones (ns : Array Node) (seen : Array Bool) (off : Array Int) (depth : Nat) : List (Nat × Nat) :=
  let bottom := ownBottom off depth
  match ownSpots ns seen off depth with
  | [] => []
  | o :: t =>
    let top := t.foldl max o
    let upTo (l : List (Nat × Nat)) : Nat := ((l.find? fun c => c.1 > top).map (·.1)).getD depth
    let downTo (l : List (Nat × Nat)) : Nat := (l.filter fun c => c.1 + c.2 ≤ o).foldl (fun b c => max b (c.1 + c.2)) bottom
    let saved := ownCells ns seen off depth false
    let all := ownCells ns seen off depth true
    ([(o, upTo all), (o, upTo saved), (downTo saved, upTo saved)].filter fun z => bottom ≤ z.1 && z.1 < z.2).eraseDups

end A64Run.Plan

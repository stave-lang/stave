import A64Safe.OutPick

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace A64Safe.OutRow

open A64 A64Run A64Run.Plan A64Run.OutPlan A64Run.Emit

def hx (n : Nat) : String := "+0x" ++ String.ofList (Nat.toDigits 16 n)

def rg (w : Width) (r : Reg) : String :=
  if r.toNat == 31 then (match w with | .w => "wzr" | .x => "xzr") else (match w with | .w => "w" | .x => "x") ++ toString r.toNat

def lastName (s : String) : String := (s.splitOn ".").getLastD s

def opTx (op : AddSubOp) (w : Width) (rd : Reg) : String :=
  let n := lastName (repr op).pretty
  if rd.toNat == 31 then (if n == "subs" then "cmp" else "cmn") else s!"{n} {rg w rd},"

def setText : Instr → Option String
  | .addSubImm op w rd rn imm sh =>
    if op.setsFlags then some s!"{opTx op w rd} {rg w rn}, #{if sh then imm.toNat * 4096 else imm.toNat}" else none
  | .addSubReg op w rd rn rm _ k => if op.setsFlags then some s!"{opTx op w rd} {rg w rn}, {rg w rm}{if k == 0 then "" else s!", shifted by {k.toNat}"}" else none
  | .addSubExt op w rd rn rm _ _ => if op.setsFlags then some s!"{opTx op w rd} {rg w rn}, {rg .w rm} extended" else none
  | .logicImm op w _ rn _ _ _ => if op.setsFlags then some s!"tst {rg w rn}, #constant" else none
  | .logicReg op w _ rn rm _ _ => if op.setsFlags then some s!"tst {rg w rn}, {rg w rm}" else none
  | .condCmpReg _ w rn rm _ c => some s!"ccmp {rg w rn}, {rg w rm}, {lastName (repr c).pretty}"
  | .condCmpImm _ w rn i _ c => some s!"ccmp {rg w rn}, #{i.toNat}, {lastName (repr c).pretty}"
  | _ => none

def branchText (ns : Array Node) (seen : Array Bool) (pc : Nat) : String := Id.run do
  match ns[pc]!.instr with
  | some (.cbz w r _) => return s!"cbz {rg w r}"
  | some (.cbnz w r _) => return s!"cbnz {rg w r}"
  | some (.tbz r b _) => return s!"tbz {rg .x r}, #{b.toNat}"
  | some (.tbnz r b _) => return s!"tbnz {rg .x r}, #{b.toNat}"
  | some (.bCond c _) =>
    let mut q := pc
    let mut out := ""
    for _ in [0:ns.size] do
      match predsOf ns seen q with
      | [p] =>
        q := p
        if let some i := ns[q]!.instr then
          if let some t := setText i then
            out := s!" after {t}"
            break
        else if ns[q]!.dfn.contains flagsReg then
          out := " after a float compare"
          break
      | _ => break
    return s!"b.{lastName (repr c).pretty}{out}"
  | _ => return "?"

def isBranch : Option Instr → Bool
  | some (.cbz ..) | some (.cbnz ..) | some (.tbz ..) | some (.tbnz ..) | some (.bCond ..) => true
  | _ => false

def reachNo (ns : Array Node) (q : Nat) (s : Nat) : Array Bool :=
  let ns' := ns.modify q fun n => { n with succ := n.succ.filter (· != s) }
  reachFrom ns' [0] fun _ => false

def around (ns : Array Node) (pc : Nat) : Array Bool :=
  let fwd := reachFrom ns ns[pc]!.succ fun _ => false
  (Array.range ns.size).map fun q => fwd[q]! && (reachFrom ns ns[q]!.succ fun _ => false)[pc]!

def forced (code : List Slot) (q s : Nat) : List Slot :=
  code.set q (.word (0x14000000#32 ||| (BitVec.ofInt 26 ((s : Int) - q)).setWidth 32))

structure Reach where
  lo : Int
  hi : Int
  over : Int

def Seen.reach (s : Seen) (args : List Arg) (pc : Nat) : Option (Nat × Reach) :=
  match (s.far.filter fun r => r.1 == pc).toList with
  | [] => none
  | r :: t =>
    let best := t.foldl (fun (b : Nat × Int × Int) r => if r.2.2.2 - r.2.2.1 > b.2.2 - b.2.1 then r.2 else b) r.2
    some (best.1, ⟨best.2.1, best.2.2, (s.over.find? (·.1 == pc)).map (·.2) |>.getD 0⟩)

def lvls : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 16, 17, 23, 31, 32, 40]

def argText (a : Arg) (i : Nat) : String :=
  s!"argument {i} ({match a.cnt with
    | .none => s!"{a.size}-byte elements, no length given"
    | .lit n => s!"{n} elements of {a.size} bytes"
    | .arg j => s!"{a.size}-byte elements counted by argument {j}"})"

def again (ask : Ask) (args : List Arg) : R (Option Seen) := do
  match planO ask with
  | .ok l => return some (← drive l args lvls 6 160)
  | .error _ => return none

def fieldOfId (args : List Arg) (id : Nat) : Option (Nat × FieldSpec) := Id.run do
  let mut k := args.length
  for (a, i) in args.zipIdx do
    if a.size > 0 then
      for fs in a.fields do
        if k == id then return some (i, fs)
        k := k + 1
  return none

def bufArgText (args : List Arg) (argc i : Nat) : String :=
  match args.toArray[i]? with
  | some a => if i < argc then argText a i else s!"g{i - argc} (data of the program, {match a.cnt with | .lit n => toString (a.size * n) | _ => "?"} bytes)"
  | none =>
    match fieldOfId args i with
    | some (oi, fs) => s!"field at +{fs.off} of argument {oi} ({match fs.cnt with
      | .none => s!"{fs.size}-byte elements, no length given"
      | .lit n => s!"{n} elements of {fs.size} bytes"
      | .arg j => s!"{fs.size}-byte elements counted by argument {j}"})"
    | none => s!"buffer {i}"

def bufHasNoLen (args : List Arg) (i : Nat) : Bool :=
  match args.toArray[i]? with
  | some a => a.cnt == .none
  | none => match fieldOfId args i with
    | some (_, fs) => fs.cnt == .none
    | none => true

def accessRows (name : String) (ask : Ask) (l : OLifted) (args : List Arg) (argc : Nat) (seen : Seen) : R (List String) := do
  let ns := (ask.code.zipIdx.map fun (s, i) => nodeO [] ask.code.length ask.fret i s).toArray
  let on := reachFrom ns [0] fun _ => false
  let mut forcedRuns : List ((Nat × Nat) × Option Seen) := []
  let mut out : List String := []
  for (pc, b, w, st) in accesses ns on do
    if b == 29 && (seen.reach args pc).isNone then continue
    let some (i, r) := seen.reach args pc |
      out := out ++ [if seen.deepPcs.contains pc then
          s!"{name}\t{hx (4 * pc)}\taccess\thint\t\t{if st then "store" else "load"} of {w} bytes at [x{b}] through a pointer loaded from memory"
        else
          s!"{name}\t{hx (4 * pc)}\taccess\tunknown\t\t{if st then "store" else "load"} of {w} bytes at [x{b}]: in no run through a pointer argument, so an access to the own frame area or one that no run reaches"]
      continue
    let noLen := bufHasNoLen args i
    let mut gs : List String := []
    let mut some_ := false
    let loop := around ns pc
    for q in List.range ns.size do
      if on[q]! && isBranch ns[q]!.instr then
        for s in ns[q]!.succ.eraseDups do
          let before := !(reachNo ns q s)[pc]!
          let back := loop[q]! && loop[s]! && ns[q]!.succ.any fun t => !loop[t]!
          if before || back then
            let key := (q, s)
            if (forcedRuns.lookup key).isNone then
              let r ← again { ask with code := forced ask.code q s } args
              forcedRuns := (key, r) :: forcedRuns
            let verdict := match (forcedRuns.lookup key).join with
              | none => "not known if it bounds the access"
              | some f => match f.reach args pc with
                | none => "not known if it bounds the access"
                | some (i', r') =>
                  let wide := if noLen then i' != i || r'.hi ≥ 2 * r.hi + 64 || r'.lo + 64 ≤ 2 * r.lo else i' != i || (r'.over > r.over && r'.over > 0) || (r'.lo < r.lo && r'.lo < 0)
                  if wide then "bounds the access" else "does not bound it"
            if verdict == "bounds the access" then some_ := true
            gs := gs ++ [s!"{if before then "" else "on the way back "}{hx (4 * q)} {branchText ns on q} {if s == q + 1 then "not taken" else "taken"}: {verdict}"]
    let what := s!"{if st then "store" else "load"} of {w} bytes at [x{b}] through {bufArgText args argc i}, seen from {r.lo} to {r.hi}"
    let sum := if some_ then "a compare bounds it" else if gs.isEmpty then "no compare before it" else "no compare bounds it"
    out := out ++ [s!"{name}\t{hx (4 * pc)}\taccess\thint\t\t{what}; {sum}{String.join (gs.map ("; " ++ ·))}"]
  return out
where
  accesses (ns : Array Node) (on : Array Bool) : List (Nat × Nat × Nat × Bool) :=
    (List.range ns.size).filterMap fun pc =>
      if !on[pc]! then none
      else
        let m (a : AddrMode) : Nat := match a with
          | .unsignedOff b _ | .unscaledOff b _ | .preIdx b _ | .postIdx b _ | .regOff b _ _ _ => b.toNat
        let p (a : PairAddrMode) : Nat := match a with
          | .off b _ | .preIdx b _ | .postIdx b _ => b.toNat
        let r := match ns[pc]!.slot with
          | .word w => match decode w with
            | some (.ldr mw _ a) => some (m a, mw.bytes, false)
            | some (.ldrs mw _ _ a) => some (m a, mw.bytes, false)
            | some (.str mw _ a) => some (m a, mw.bytes, true)
            | some (.ldp w _ _ a) => some (p a, 2 * bytesOf w, false)
            | some (.stp w _ _ a) => some (p a, 2 * bytesOf w, true)
            | some _ => none
            | none => match decodeDM w with
              | some (.ldr _ a) => some (m a, 8, false)
              | some (.str _ a) => some (m a, 8, true)
              | some (.ldp _ _ a) => some (p a, 16, false)
              | some (.stp _ _ a) => some (p a, 16, true)
              | none => none
          | _ => none
        match r with
        | some (b, w, st) => if b == 31 then none else some (pc, b, w, st)
        | none => none

end A64Safe.OutRow

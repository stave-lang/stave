import A64Safe.OutInv
import A64Safe.OutHit

set_option autoImplicit false

namespace A64Safe.LinkSearch

open A64 A64Run A64Safe.OutRow

inductive FormKind where
  | null (cnt : Count)
  | upto (endArg : Nat)
  | cases (idxArg : Nat) (ranges : List (Nat × Nat × Nat))
  deriving Repr

structure Spec where
  name : String
  args : List Arg
  forms : List (Nat × FormKind) := []
  locs : List Nat := []
  hasFl : Bool := false
  rootDepth : Nat := 0
  hints : List Nat := []
  isOwn : Bool := true
  arithKinds : List BadArith := []
  nullFnArgs : List Nat := []
  boolArgs : List Nat := []

structure Hit where
  pc : BitVec 64
  kind : String
  detail : String
  lean : String
  tags : List String

structure LinkOut where
  fnCode : List (BitVec 64 × List (BitVec 32))
  state : State
  fastState : State := state
  tags : List String
  render : String → String

abbrev Linker :=
  List (BitVec 64 × List (BitVec 8)) →
  List (BitVec 64) →
  List (BitVec 64) →
  (Nat → BitVec 64) →
  Nat →
  Option LinkOut

abbrev FaultCheck := List (BitVec 64 × List (BitVec 32)) → State → Bool

private def hexBv (n : Nat) (w : Nat) : String :=
  s!"0x{String.ofList (Nat.toDigits 16 n)}#{w}"

private def leBytes64 (v : BitVec 64) : List (BitVec 8) :=
  (List.range 8).map fun k => v.extractLsb' (8 * k) 8

private def bufAddr (idx : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (0x500000010000 + idx * 0x100000)

private def canaryOf (m : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (0x5a3c9e71b2d4f008 + m * 0x01010101)

private def maxBufBytes : Nat := 4096
private def maxTotalBytes : Nat := 20480
private def maxTrials : Nat := 192

def fastLayout (parts : List (BitVec 64 × List (BitVec 8))) : Mem :=
  let arr := parts.toArray.map fun (p, bs) => (p, bs.toArray)
  fun a => Id.run do
    for (p, bs) in arr do
      let off := (a - p).toNat
      if off < bs.size then return some bs[off]!
    return none

private def nextRng (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  let s := s ^^^ (s <<< 17)
  s * 0x2545F4914F6CDD1D

private def fillBytes (pat : Nat) (n : Nat) (isText : Bool) : List (BitVec 8) :=
  if isText then
    if n == 0 then []
    else
      let body := n - 1
      let b (i : Nat) : BitVec 8 :=
        match pat % 8 with
        | 0 => 0x61#8
        | 1 => 0x39#8
        | 2 => 0x81#8
        | 3 => 0xff#8
        | 4 => if i == 0 then 0x2d#8 else 0x39#8
        | 5 => BitVec.ofNat 8 (1 + (i % 126))
        | 6 => if i % 2 == 0 then 0x31#8 else 0x2f#8
        | _ => 0x80#8
      (List.range body).map b ++ [0#8]
  else
    (List.range n).map fun i =>
      match pat % 10 with
      | 0 => 0#8
      | 1 => 0x41#8
      | 2 => 0x81#8
      | 3 => 0xff#8
      | 4 => 0x39#8
      | 5 => BitVec.ofNat 8 (i % 256)
      | 6 => if i % 2 == 0 then 0x01#8 else 0x80#8
      | 7 => BitVec.ofNat 8 ((i * 37 + 13) % 256)
      | 8 => if i % 4 == 3 then 0x80#8 else 0#8
      | _ => if i % 8 == 7 then 0x80#8 else 0#8

private def setBytesAt (buf : List (BitVec 8)) (off : Nat) (patch : List (BitVec 8)) : List (BitVec 8) :=
  buf.zipIdx.map fun (b, i) =>
    if off ≤ i && i < off + patch.length then patch.getD (i - off) b else b

private def maskVal (wd : Width) (v : Nat) : Nat :=
  match wd with
  | .w => v % 2 ^ 32
  | .x => v % 2 ^ 64

private def checkSpec (spec : Spec) : Bool :=
  if spec.args.any (·.live) then false else
  let argc := spec.args.length
  let locsOk :=
    if spec.locs.isEmpty then argc ≤ 8
    else spec.locs.length == argc && spec.locs.all fun l => l < 8 || (64 ≤ l && l < 72)
  if !locsOk then false else
  let argsOk := spec.args.zipIdx.all fun (a, j) =>
    if a.size == 0 then true
    else
      let formOk := match spec.forms.lookup j with
        | some (.null (.arg k)) => k < argc
        | some (.null (.lit _)) => true
        | some (.null .none) => false
        | some (.upto k) => k < argc
        | some (.cases k ls) => k < argc && !ls.isEmpty
        | none => a.text || match a.cnt with
          | .lit _ => true
          | .arg k => k < argc
          | .none => false
      let fieldsOk := a.fields.all fun fs =>
        fs.size > 0 && match fs.cnt with
        | .lit _ => true
        | .arg k => k < argc
        | .none => false
      formOk && fieldsOk
  argsOk

private def isLenArg (spec : Spec) (k : Nat) : Bool :=
  spec.args.zipIdx.any fun (a, j) =>
    (if a.size > 0 && !a.text then
      match spec.forms.lookup j with
      | some (.null (.arg i)) => i == k
      | none => match a.cnt with | .arg i => i == k | _ => false
      | _ => false
    else false) ||
    a.fields.any fun fs => match fs.cnt with | .arg i => i == k | _ => false

private def isEndTarget (spec : Spec) (k : Nat) : Bool :=
  spec.forms.any fun (_, f) => match f with | .upto e => e == k | _ => false

private def caseArgOf (spec : Spec) : Option (Nat × List (Nat × Nat × Nat)) :=
  spec.forms.findSome? fun (_, f) => match f with | .cases k ls => some (k, ls) | _ => none

private def lenChoices : List Nat := [0, 1, 2, 3, 4, 8, 16, 32, 64]

private def maxLenElem (spec : Spec) : Nat :=
  let ptrElems := spec.args.filterMap fun a => if a.size > 0 then some a.size else none
  let fieldElems := spec.args.flatMap fun a => a.fields.map (·.size)
  ((ptrElems ++ fieldElems).filter (· > 0)).foldl max 1

private def hintLenChoices (spec : Spec) : List Nat :=
  let elem := maxLenElem spec
  (spec.hints.flatMap (fun h => [h - 1, h, h + 1]) |>.filter fun h => h * elem ≤ maxBufBytes).eraseDups

private def scalarChoices (hints : List Nat) : List Nat :=
  let base := [0, 1, 2, 3, 4, 5, 8, 10, 12, 16, 32, 33, 64, 128, 255, 256]
  let bounds := [0x7fffffff, 0x80000000, 0xffffffff, 0xfffffffffffffffe, 0xffffffffffffffff,
    0x7fffffffffffffff, 0x8000000000000000]
  let nearHints := hints.flatMap (fun h => [h - 1, h, h + 1]) |>.filter (· < 2 ^ 64)
  (base ++ bounds ++ nearHints).eraseDups

private def floatChoices : List (BitVec 64) :=
  [0#64, 0x3ff0000000000000#64, 0x4000000000000000#64, 0xbff0000000000000#64]

private def patDesc (pat : Nat) (isText : Bool) : String :=
  if isText then
    match pat % 8 with
    | 0 => "text 0x61"
    | 1 => "text 0x39"
    | 2 => "text 0x81"
    | 3 => "text 0xff"
    | 4 => "text -9.."
    | 5 => "text ascii"
    | 6 => "text 1/.."
    | _ => "text 0x80"
  else
    match pat % 10 with
    | 0 => "0x00"
    | 1 => "0x41"
    | 2 => "0x81"
    | 3 => "0xff"
    | 4 => "0x39"
    | 5 => "ramp"
    | 6 => "0x01/0x80"
    | 7 => "mix"
    | 8 => "0x80@4"
    | _ => "0x80@8"

private def insnAccess (u : State) : String :=
  match u.readU32 u.pc with
  | none => "fetch"
  | some w =>
    let wn := w.toNat
    if (wn &&& 0x3a000000) == 0x28000000 then
      let opc := (wn >>> 30) &&& 3
      let isLoad := ((wn >>> 22) &&& 1) == 1
      let isSimd := ((wn >>> 26) &&& 1) == 1
      let elem := if isSimd then 4 <<< opc else if opc == 2 then 8 else 4
      s!"{if isLoad then "load" else "store"} of {2 * elem} bytes"
    else if (wn &&& 0x3a000000) == 0x38000000 then
      let sz := (wn >>> 30) &&& 3
      let isSimd := ((wn >>> 26) &&& 1) == 1
      let opc := (wn >>> 22) &&& 3
      let bytes := if isSimd && opc >= 2 then 16 else 1 <<< sz
      let isLoad := if isSimd then (opc &&& 1) == 1 else opc != 0
      s!"{if isLoad then "load" else "store"} of {bytes} bytes"
    else if (wn &&& 0x3f000000) == 0x08000000 || (wn &&& 0x3b200c00) == 0x38200000 then
      let sz := (wn >>> 30) &&& 3
      s!"access of {1 <<< sz} bytes"
    else
      "access"

private def addrDesc (addr : BitVec 64) (bufMeta : List (BitVec 64 × Nat × String)) : String :=
  match bufMeta.find? fun (base, _, _) => addr.toNat ≥ base.toNat && addr.toNat < base.toNat + 0x100000 with
  | some (base, _, label) => s!"{label} + {addr.toNat - base.toNat}"
  | none =>
    if addr.toNat < 4096 then s!"null + {addr.toNat}"
    else hexBv addr.toNat 64

private def faultDesc (u : State) (bufMeta : List (BitVec 64 × Nat × String)) : String :=
  match A64Run.step u with
  | .fault (.memUnmapped addr) _ => s!"{insnAccess u} at {addrDesc addr bufMeta}"
  | .fault (.memAlign addr) _ => s!"unaligned {insnAccess u} at {addrDesc addr bufMeta}"
  | .trap (.brk imm) _ => s!"brk #{imm.toNat}"
  | .fault (.udf imm) _ => s!"udf #{imm.toNat}"
  | .fault .spAlign _ => "unaligned sp"
  | .fault .pcAlign _ => "unaligned pc"
  | _ => "fault"

private structure Trial where
  bufs : List (BitVec 64 × List (BitVec 8))
  regs : List (BitVec 64)
  floats : List (BitVec 64)
  detail : String
  bufMeta : List (BitVec 64 × Nat × String) := []
  deriving Repr

private def buildTrial (spec : Spec) (scalars : Nat → Nat) (nullFlags : Nat → Bool)
    (textLens : Nat → Nat) (pat : Nat) (flVal : BitVec 64) (exactPat : Bool := false) : Option Trial := do
  let argc := spec.args.length
  let mut vals : Array Nat := Array.replicate argc 0
  for (a, j) in spec.args.zipIdx do
    if a.size == 0 && !a.fl then
      let v :=
        if spec.nullFnArgs.contains j then 0
        else if spec.boolArgs.contains j then scalars j % 2
        else maskVal a.wd (scalars j)
      vals := vals.set! j v
  -- Resolve pointer counts, addresses, and buffers.
  let mut ptrAddr : Array (BitVec 64) := Array.replicate argc 0#64
  let mut ptrLen : Array Nat := Array.replicate argc 0
  let mut ptrNull : Array Bool := Array.replicate argc false
  let mut ptrPat : Array String := Array.replicate argc ""
  let mut extraBufs : List (BitVec 64 × List (BitVec 8)) := []
  let mut bufMeta : List (BitVec 64 × Nat × String) := []
  let mut nextBufIdx := 0
  let mut totalBytes := 0
  for (a, j) in spec.args.zipIdx do
    if a.size > 0 then
      let (isNull, nBytes) ←
        if a.text then
          let n := max 1 (textLens j)
          if n > maxBufBytes then failure else
          match spec.forms.lookup j with
          | some (.null _) => if nullFlags j then some (true, 0) else some (false, n)
          | _ => some (false, n)
        else
          match spec.forms.lookup j with
          | some (.null (.lit n)) =>
            if nullFlags j then some (true, 0) else some (false, n * a.size)
          | some (.null (.arg k)) =>
            let cnt := vals[k]?.getD 0
            if nullFlags j && cnt == 0 then some (true, 0) else some (false, cnt * a.size)
          | some (.upto _) =>
            let n := textLens j * a.size
            some (false, n)
          | some (.cases k ranges) =>
            let kv := vals[k]?.getD 0
            match ranges.find? fun (lo, hi, _) => lo ≤ kv && kv ≤ hi with
            | some (_, _, cnt) => some (false, cnt * a.size)
            | none => failure
          | some (.null .none) => failure
          | none =>
            match a.cnt with
            | .lit n => some (false, n * a.size)
            | .arg k => some (false, (vals[k]?.getD 0) * a.size)
            | .none => failure
      if nBytes > maxBufBytes then failure
      totalBytes := totalBytes + nBytes
      if totalBytes > maxTotalBytes then failure
      if isNull then
        ptrNull := ptrNull.set! j true
        ptrAddr := ptrAddr.set! j 0#64
        ptrLen := ptrLen.set! j 0
      else
        let addr := bufAddr nextBufIdx
        nextBufIdx := nextBufIdx + 1
        let bufPat := if exactPat then pat else pat + j
        let mut buf := fillBytes bufPat nBytes a.text
        ptrPat := ptrPat.set! j (patDesc bufPat a.text)
        bufMeta := bufMeta ++ [(addr, nBytes, s!"a{j}")]
        -- Populate struct pointer fields if present.
        if !a.fields.isEmpty then
          for fs in a.fields do
            if fs.off + 8 > nBytes then failure
            let fCnt ← match fs.cnt with
              | .lit n => some n
              | .arg k => some (vals[k]?.getD 0)
              | .none => failure
            let fBytes := fCnt * fs.size
            if fBytes > maxBufBytes then failure
            totalBytes := totalBytes + fBytes
            if totalBytes > maxTotalBytes then failure
            let fAddr := bufAddr nextBufIdx
            nextBufIdx := nextBufIdx + 1
            bufMeta := bufMeta ++ [(fAddr, fBytes, s!"f{j}+{fs.off}")]
            if fBytes > 0 then
              extraBufs := extraBufs ++ [(fAddr, fillBytes (if exactPat then pat else pat + nextBufIdx) fBytes false)]
            buf := setBytesAt buf fs.off (leBytes64 fAddr)
        if nBytes > 0 then
          extraBufs := extraBufs ++ [(addr, buf)]
        ptrAddr := ptrAddr.set! j addr
        ptrLen := ptrLen.set! j nBytes
  -- Update end-pointer arguments to point to exact end of their buffer.
  for (j, f) in spec.forms do
    if let .upto endArg := f then
      if endArg < argc then
        vals := vals.set! endArg (ptrAddr[j]!.toNat + ptrLen[j]!)
  -- Pack GPR and FPR argument registers.
  let mut regs : Array (BitVec 64) := Array.replicate 8 0#64
  let mut floats : Array (BitVec 64) := Array.replicate 8 0#64
  let mut parts : List String := []
  for (a, j) in spec.args.zipIdx do
    let loc := spec.locs.getD j j
    if a.fl then
      if loc < 64 || loc ≥ 72 then failure
      floats := floats.set! (loc - 64) flVal
      parts := parts ++ [s!"a{j} = {flVal.toNat}"]
    else if a.size > 0 then
      if loc ≥ 8 then failure
      let addr := ptrAddr[j]!
      regs := regs.set! loc addr
      if ptrNull[j]! then
        parts := parts ++ [s!"a{j} = null"]
      else if ptrLen[j]! > 0 then
        parts := parts ++ [s!"a{j} -> {ptrLen[j]!} bytes (fill {ptrPat[j]!})"]
      else
        parts := parts ++ [s!"a{j} -> {ptrLen[j]!} bytes"]
    else
      if loc ≥ 8 then failure
      if spec.nullFnArgs.contains j then
        regs := regs.set! loc 0#64
        parts := parts ++ [s!"a{j} = null"]
      else
        let v := BitVec.ofNat 64 (vals[j]?.getD 0)
        regs := regs.set! loc v
        parts := parts ++ [s!"a{j} = {v.toNat}"]
  return ⟨extraBufs, regs.toList, floats.toList, ", ".intercalate parts, bufMeta⟩

def insnArithKinds (w : BitVec 32) : List BadArith :=
  match decode w with
  | some (.udiv ..) => [.div0]
  | some (.sdiv ..) => [.div0, .minus]
  | some (.shiftReg ..) => [.shift]
  | _ => []

private def arithCandidates (fnCode : List (BitVec 64 × List (BitVec 32))) : List (BitVec 64 × BadArith) :=
  fnCode.flatMap fun (b, ws) =>
    ws.zipIdx.flatMap fun (w, i) =>
      (insnArithKinds w).map fun kind => (b + BitVec.ofNat 64 (4 * i), kind)

private def nullCallPc? (fnCode : List (BitVec 64 × List (BitVec 32))) (prev : Option State) (u : State) : Option (BitVec 64) := do
  if u.pc != 0#64 then failure
  let p ← prev
  let w ← fnCode.findSome? fun (b, ws) =>
    if p.pc.toNat ≥ b.toNat && p.pc.toNat < b.toNat + 4 * ws.length && (p.pc.toNat - b.toNat) % 4 == 0 then
      ws[(p.pc.toNat - b.toNat) / 4]?
    else none
  match decode w with
  | some (.blr rn) | some (.br rn) =>
    if p.readGpr rn .x == 0#64 then some p.pc else none
  | _ => none

private inductive RunOutcome where
  | stopped (steps : Nat) (u : State) (prev : Option State)
  | fuelOut (firstArith : Option (Nat × BadArith × BitVec 64))

private def runSearch (cands : List (BitVec 64 × BadArith)) (fuel : Nat) (s : State) : RunOutcome × Option (Nat × BadArith × BitVec 64) :=
  let rec go (left steps : Nat) (cur : State) (prev : Option State) (firstArith : Option (Nat × BadArith × BitVec 64)) : RunOutcome × Option (Nat × BadArith × BitVec 64) :=
    match left with
    | 0 => (.fuelOut firstArith, firstArith)
    | k + 1 =>
      let firstArith :=
        if firstArith.isSome || cands.isEmpty then firstArith
        else cands.findSome? fun (pc, b) =>
          if cur.pc == pc && arithHit b cur then some (steps, b, pc) else none
      match next1 cur with
      | some nxt => go k (steps + 1) nxt (some cur) firstArith
      | none => (.stopped steps cur prev, firstArith)
  go fuel 0 s none none

private def badKind : BadArith → String
  | .div0 => "div0"
  | .minus => "min_div"
  | .shift => "shift"

private def badName : BadArith → String
  | .div0 => "div0"
  | .minus => "minus"
  | .shift => "shift"

private def badLabel : BadArith → String
  | .div0 => "division by zero"
  | .minus => "smallest number divided by -1"
  | .shift => "shift past the width"

private def genTrials (spec : Spec) : List Trial := Id.run do
  let argc := spec.args.length
  let lenArgs := (List.range argc).filter fun j => isLenArg spec j
  let textArgs := (List.range argc).filter fun j =>
    match spec.args[j]? with
    | some a => a.text || match spec.forms.lookup j with | some (.upto _) => true | _ => false
    | none => false
  let nullArgs := (List.range argc).filter fun j =>
    match spec.forms.lookup j with | some (.null _) => true | _ => false
  let freeScalars := (List.range argc).filter fun j =>
    match spec.args[j]? with
    | some a => a.size == 0 && !a.fl && !a.live && !isLenArg spec j && !isEndTarget spec j && !spec.nullFnArgs.contains j
    | none => false
  let caseInfo := caseArgOf spec
  let scs := scalarChoices spec.hints
  let hintLens := ((hintLenChoices spec).filter (fun n => !lenChoices.contains n)).take 18
  let allLenChoices := (lenChoices ++ hintLens).eraseDups
  let prngReserve := 24
  let pass6Cap := maxTrials - prngReserve
  let pass3Cap := 72
  let mut out : List Trial := []
  let pushIfCap (cap : Nat) (t : Option Trial) (acc : List Trial) : List Trial :=
    match t with
    | some tr => if acc.length < cap then acc ++ [tr] else acc
    | none => acc
  let pushIf (t : Option Trial) (acc : List Trial) : List Trial := pushIfCap maxTrials t acc
  -- Pass 1: uniform small lengths (0, 1, 2, 4, 8, 16) with clean zero/non-zero patterns.
  for n in [0, 1, 2, 4, 8, 16] do
    if out.length ≥ maxTrials then break
    let pat := if n == 0 then 0 else if n % 2 == 0 then 1 else 2
    let t := buildTrial spec
      (fun j => if isLenArg spec j then n else 0)
      (fun _ => false)
      (fun _ => max 1 n)
      pat
      0#64
    out := pushIf t out
  -- Pass 2: nullable pointers set to null (with dependent lengths set to 0).
  if !nullArgs.isEmpty then
    for pat in [0, 1, 2] do
      let t := buildTrial spec
        (fun j => if isLenArg spec j then 0 else pat)
        (fun _ => true)
        (fun _ => 1)
        pat
        0#64
      out := pushIf t out
    for n in [1, 4, 8] do
      for na in nullArgs do
        let t := buildTrial spec
          (fun j => if isLenArg spec j then n else 0)
          (fun j => j == na)
          (fun _ => n)
          1
          0#64
        out := pushIf t out
  -- Targeted arithmetic pass (INT_MIN / -1, division by zero, shift past width).
  if !spec.arithKinds.isEmpty then
    if spec.arithKinds.contains .minus then
      for (n, sv, pat) in [(4, 0xffffffff, 8), (4, 0xffffffffffffffff, 9),
          (4, 0x80000000, 3), (4, 0x8000000000000000, 3), (4, 0, 8)] do
        let t := buildTrial spec
          (fun j => if isLenArg spec j then n else sv)
          (fun _ => false)
          (fun _ => max 1 n)
          pat
          0#64
          (exactPat := true)
        out := pushIf t out
    if spec.arithKinds.contains .div0 then
      for (n, sv, pat) in [(4, 0, 0), (4, 1, 0)] do
        let t := buildTrial spec
          (fun j => if isLenArg spec j then n else sv)
          (fun _ => false)
          (fun _ => max 1 n)
          pat
          0#64
          (exactPat := true)
        out := pushIf t out
    if spec.arithKinds.contains .shift then
      for (n, sv, pat) in [(16, 32, 1), (16, 64, 2)] do
        let t := buildTrial spec
          (fun j => if isLenArg spec j then n else sv)
          (fun _ => false)
          (fun _ => max 1 n)
          pat
          0#64
          (exactPat := true)
        out := pushIf t out
  -- Pass 3: cases arguments (every branch representative in order).
  if let some (idxArg, ranges) := caseInfo then
    for (lo, hi, _) in ranges do
      if out.length ≥ pass3Cap then break
      let t1 := buildTrial spec
        (fun j => if j == idxArg then lo else if isLenArg spec j then 1 else 0)
        (fun _ => false)
        (fun _ => 4)
        1
        0#64
      out := pushIfCap pass3Cap t1 out
      if lo < hi then
        let hiPick := if hi - lo > 64 then lo + 1 else hi
        let t2 := buildTrial spec
          (fun j => if j == idxArg then hiPick else if isLenArg spec j then 2 else 0)
          (fun _ => false)
          (fun _ => 8)
          2
          0#64
        out := pushIfCap pass3Cap t2 out
  -- Pass 4: mismatched lengths for multi-buffer / multi-length functions.
  let pairs := [(0, 1), (1, 0), (0, 4), (4, 0), (1, 4), (4, 1), (1, 8), (8, 1),
    (2, 16), (16, 2), (4, 16), (16, 4), (1, 32), (32, 1)]
  if lenArgs.length ≥ 2 || textArgs.length ≥ 2 || (lenArgs.length ≥ 1 && textArgs.length ≥ 1) then
    for ((n1, n2), idx) in pairs.zipIdx do
      if out.length ≥ maxTrials then break
      let t := buildTrial spec
        (fun j => if isLenArg spec j then (if lenArgs.idxOf j % 2 == 0 then n1 else n2) else 0)
        (fun _ => false)
        (fun j => if textArgs.idxOf j % 2 == 0 then max 1 n1 else max 1 n2)
        (idx % 8)
        0#64
      out := pushIf t out
  -- Pass 5: varied buffer contents (high-bit varint, digits, 0xff, ramp, minus-digits).
  for pat in [2, 3, 4, 5, 6, 7] do
    for n in [1, 4, 16] do
      if out.length ≥ pass6Cap then break
      let t := buildTrial spec
        (fun j => if isLenArg spec j then n else 1)
        (fun _ => false)
        (fun _ => n)
        pat
        0#64
      out := pushIfCap pass6Cap t out
  -- Hint-derived length boundaries that fit within maxBufBytes.
  if (!lenArgs.isEmpty || !textArgs.isEmpty) && !hintLens.isEmpty then
    for n in hintLens do
      if out.length ≥ pass6Cap then break
      let t := buildTrial spec
        (fun j => if isLenArg spec j then n else 0)
        (fun _ => false)
        (fun _ => max 1 n)
        1
        0#64
      out := pushIfCap pass6Cap t out
  -- Pass 6: structured scalar sweeps (bounds, hint boundaries, pairs, individual).
  if !freeScalars.isEmpty then
    let uniformCap := if freeScalars.length ≥ 2 then min (pass6Cap - 16) (out.length + 48) else pass6Cap
    for (v, idx) in scs.zipIdx do
      if out.length ≥ uniformCap then break
      let n := if idx % 3 == 0 then 0 else if idx % 3 == 1 then 1 else 4
      let t := buildTrial spec
        (fun j => if isLenArg spec j then n else v)
        (fun _ => false)
        (fun _ => max 1 n)
        (idx % 8)
        (floatChoices.getD (idx % floatChoices.length) 0#64)
      out := pushIfCap uniformCap t out
    if freeScalars.length ≥ 2 then
      for (sa, sb) in [(0, 1), (1, 0), (0xffffffff, 1), (0x80000000, 0xffffffff), (0x8000000000000000, 0xffffffffffffffff), (1, 32), (1, 64)] do
        if out.length ≥ pass6Cap then break
        let t := buildTrial spec
          (fun j => if isLenArg spec j then 4 else if freeScalars.idxOf j % 2 == 0 then sa else sb)
          (fun _ => false)
          (fun _ => 4)
          1
          0#64
        out := pushIfCap pass6Cap t out
      let indVals := ([1, 0, 2, 0x7fffffff, 0x80000000, 0xffffffff,
        0x7fffffffffffffff, 0x8000000000000000, 0xffffffffffffffff] ++
        (spec.hints.flatMap (fun h => [h - 1, h, h + 1]) |>.filter (· < 2 ^ 64))).eraseDups.take 16
      for (k, ki) in freeScalars.zipIdx do
        for (v, vi) in indVals.zipIdx do
          if out.length ≥ pass6Cap then break
          let other := if vi % 2 == 0 then 0 else 1
          let t := buildTrial spec
            (fun j => if j == k then v else if isLenArg spec j then 4 else other)
            (fun _ => false)
            (fun _ => 4)
            ((ki + vi) % 8)
            0#64
          out := pushIfCap pass6Cap t out
  -- Pass 7: deterministic PRNG trials with small clamped lengths to fill remaining budget.
  let mut rng : UInt64 := 0x9e3779b97f4a7c15
  let mut tries := 0
  while out.length < maxTrials && tries < maxTrials * 2 do
    tries := tries + 1
    rng := nextRng rng
    let pat := (rng >>> 8).toNat % 8
    let seed := rng
    let casePick := caseInfo.bind fun (idxArg, ranges) =>
      (ranges[(rng >>> 14).toNat % ranges.length]?).map fun (lo, hi, _) =>
        let span := min 64 (hi - lo + 1)
        (idxArg, lo + (rng >>> 21).toNat % max 1 span)
    let t := buildTrial spec
      (fun j =>
        let r := nextRng (seed ^^^ UInt64.ofNat (j * 2654435761))
        match casePick with
        | some (idxArg, v) =>
          if j == idxArg then v
          else if isLenArg spec j then allLenChoices.getD ((r >>> 11).toNat % allLenChoices.length) 4
          else
            match (r >>> 3).toNat % 4 with
            | 0 => scs.getD ((r >>> 11).toNat % scs.length) 0
            | 1 => (r >>> 11).toNat % 64
            | 2 => (r >>> 11).toNat % 1024
            | _ => r.toNat
        | none =>
          if isLenArg spec j then allLenChoices.getD ((r >>> 11).toNat % allLenChoices.length) 4
          else
            match (r >>> 3).toNat % 4 with
            | 0 => scs.getD ((r >>> 11).toNat % scs.length) 0
            | 1 => (r >>> 11).toNat % 64
            | 2 => (r >>> 11).toNat % 1024
            | _ => r.toNat)
      (fun j =>
        let r := nextRng (seed ^^^ UInt64.ofNat (j * 40503 + 7))
        (r >>> 17).toNat % 3 == 0)
      (fun j =>
        let r := nextRng (seed ^^^ UInt64.ofNat (j * 2246822519))
        allLenChoices.getD ((r >>> 11).toNat % allLenChoices.length) 4)
      pat
      (if spec.hasFl then floatChoices.getD ((rng >>> 19).toNat % floatChoices.length) 0#64 else 0#64)
    out := pushIf t out
  return out

def search (spec : Spec) (linker : Linker) (isFault : FaultCheck) : Option Hit := Id.run do
  if !checkSpec spec then return none
  let trials := genTrials spec
  let fuel := if spec.isOwn then 4000 else 2500
  let stepBudget := if spec.isOwn then 120000 else 80000
  let mut firstArith : Option (Nat × Trial × LinkOut × BadArith × BitVec 64) := none
  let mut checkedArith := false
  let mut cands : List (BitVec 64 × BadArith) := []
  let mut seenOk := false
  let mut failCount := 0
  let mut stepsUsed := 0
  for tr in trials do
    if stepsUsed ≥ stepBudget then break
    let runFuel := min fuel (stepBudget - stepsUsed)
    match linker tr.bufs tr.regs tr.floats canaryOf 0 with
    | none =>
      failCount := failCount + 1
      if !seenOk && failCount ≥ 4 then return none
      continue
    | some lk =>
      seenOk := true
      if !checkedArith then
        cands := arithCandidates lk.fnCode
        checkedArith := true
      let (out, arithOpt) := runSearch cands runFuel lk.fastState
      match out with
      | .stopped steps u prev =>
        stepsUsed := stepsUsed + steps + 1
        if isFault lk.fnCode u then
          let exactFuel := min fuel (steps + 1)
          if (stopState exactFuel lk.state).isSome then
            let kind := match A64Run.step u with
              | .trap (.brk _) _ | .fault (.udf _) _ => "brk"
              | _ => "outside"
            let thm := s!"theorem {spec.name}.leaves (u : Unsaid) : ∃ i t, i < {exactFuel} ∧ runN i ({spec.name}.start u) = some t ∧ t.pc = {hexBv u.pc.toNat 64} ∧ next1 t = none :=\n  A64Safe.stops_run {exactFuel} _ _ (by kernel_rfl)"
            let detail := s!"stop in linked run ({faultDesc u tr.bufMeta}) with {tr.detail}"
            return some ⟨u.pc, kind, detail, lk.render thm, lk.tags⟩
        else if let some callPc := nullCallPc? lk.fnCode prev u then
          let exactFuel := min fuel (steps + 1)
          if stopsAt exactFuel lk.state == some 0#64 then
            let thm := s!"theorem {spec.name}.leaves (u : Unsaid) : ∃ i t, i < {exactFuel} ∧ runN i ({spec.name}.start u) = some t ∧ t.pc = 0x0#64 ∧ next1 t = none :=\n  A64Safe.stops_run {exactFuel} _ _ (by kernel_rfl)"
            let detail := s!"null function pointer call in linked run with {tr.detail}"
            return some ⟨callPc, "null", detail, lk.render thm, lk.tags⟩
      | .fuelOut _ =>
        stepsUsed := stepsUsed + runFuel
      if firstArith.isNone then
        if let some (steps, b, pc) := arithOpt then
          firstArith := some (steps, tr, lk, b, pc)
  match firstArith with
  | some (steps, tr, lk, b, pc) =>
    let exactFuel := min fuel (steps + 1)
    if arithAt b pc exactFuel lk.state then
      let thm := s!"theorem {spec.name}.leaves (u : Unsaid) : ∃ i t, i < {exactFuel} ∧ runN i ({spec.name}.start u) = some t ∧ t.pc = {hexBv pc.toNat 64} ∧ A64Safe.arithHit .{badName b} t = true :=\n  A64Safe.arith_run .{badName b} {hexBv pc.toNat 64} {exactFuel} _ (by kernel_rfl)"
      let detail := s!"{badLabel b} in linked run with {tr.detail}"
      return some ⟨pc, badKind b, detail, lk.render thm, lk.tags⟩
    else return none
  | none => return none

end A64Safe.LinkSearch

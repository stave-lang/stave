import A64

open A64

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def stripHexPrefix (cs : List Char) : List Char :=
  match cs with
  | '0' :: 'x' :: rest => rest
  | '0' :: 'X' :: rest => rest
  | rest => rest

def parseHexNat (s : String) : Option Nat :=
  let digits := stripHexPrefix s.trimAscii.toString.toList
  let rec go : List Char → Nat → Option Nat
    | [], acc => some acc
    | c :: cs, acc =>
      match hexVal c with
      | none => none
      | some d => go cs (acc * 16 + d)
  match digits with
  | [] => none
  | _ => go digits 0

def parseHex32 (s : String) : Option (BitVec 32) :=
  (parseHexNat s).map (BitVec.ofNat 32)

def parseHex64 (s : String) : Option (BitVec 64) :=
  (parseHexNat s).map (BitVec.ofNat 64)

def parseHexBytes (s : String) : Option (Array (BitVec 8)) :=
  if s == "-" then some #[]
  else
    let rec go : List Char → Array (BitVec 8) → Option (Array (BitVec 8))
      | [], acc => some acc
      | hi :: lo :: rest, acc =>
        match hexVal hi, hexVal lo with
        | some h, some l => go rest (acc.push (BitVec.ofNat 8 (h * 16 + l)))
        | _, _ => none
      | [_], _ => none
    go s.trimAscii.toString.toList #[]

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + n - 10)

def fmtHexN (n : Nat) (width : Nat) : String :=
  let rec go : Nat → Nat → List Char → List Char
    | 0, _, acc => acc
    | k + 1, v, acc => go k (v / 16) (hexDigit (v % 16) :: acc)
  String.ofList (go width n [])

def fmtHex64 (v : BitVec 64) : String := fmtHexN v.toNat 16
def fmtHex32 (v : BitVec 32) : String := fmtHexN v.toNat 8
def fmtHex8 (v : BitVec 8) : String := fmtHexN v.toNat 2

def fmtMem (s : State) (base : BitVec 64) (len : Nat) : String :=
  if len == 0 then "-"
  else
    let rec go : Nat → Nat → String → String
      | 0, _, acc => acc
      | k + 1, i, acc =>
        let b := (s.mem (base + BitVec.ofNat 64 i)).getD 0#8
        go k (i + 1) (acc ++ fmtHex8 b)
    go len 0 ""

def makeState (mapWord : Bool) (word : BitVec 32) (pc sp : BitVec 64)
    (nzcv : BitVec 4) (regs : Array (BitVec 64))
    (memBase : BitVec 64) (memBytes : Array (BitVec 8)) : State :=
  let len := memBytes.size
  let memFn (a : BitVec 64) : Option (BitVec 8) :=
    if mapWord && a.toNat ≥ pc.toNat && a.toNat < pc.toNat + 4 then
      let off := a.toNat - pc.toNat
      some ((word >>> (off * 8)).setWidth 8)
    else if a.toNat ≥ memBase.toNat && a.toNat < memBase.toNat + len then
      memBytes[a.toNat - memBase.toNat]?
    else
      none
  { gprs := fun i => regs[i.val]?.getD 0#64
    sp := sp
    pc := pc
    nzcv := Nzcv.ofBitVec nzcv
    mem := memFn
    sysregs := fun | .tpidr_el0 => 0x0000ffff5ca1ab1e#64 | _ => 0#64 }

def fmtRegs (s : State) : String :=
  let rec go : Nat → Nat → List String → List String
    | 0, _, acc => acc.reverse
    | k + 1, i, acc =>
      if h : i < 31 then
        go k (i + 1) (fmtHex64 (s.gprs ⟨i, h⟩) :: acc)
      else
        acc.reverse
  String.intercalate " " (go 31 0 [])

def runStepLine (line : String) : IO (Except String String) := do
  let toks := (line.trimAscii.toString.splitOn " ").filter (fun t => !t.isEmpty)
  if toks.length != 38 then
    return .error s!"expected 38 tokens, got {toks.length}"
  let modeStr := toks[0]!
  let wordOpt := parseHex32 toks[1]!
  let pcOpt := parseHex64 toks[2]!
  let spOpt := parseHex64 toks[3]!
  let nzcvOpt := (parseHexNat toks[4]!).map (BitVec.ofNat 4)
  let memBaseOpt := parseHex64 toks[36]!
  let memBytesOpt := parseHexBytes toks[37]!
  let mut regs : Array (BitVec 64) := Array.mkEmpty 31
  for idx in [0:31] do
    match parseHex64 toks[5 + idx]! with
    | none => return .error s!"bad reg {idx}"
    | some v => regs := regs.push v
  match wordOpt, pcOpt, spOpt, nzcvOpt, memBaseOpt, memBytesOpt with
  | some word, some pc, some sp, some nzcv, some memBase, some memBytes =>
    let mapWord := modeStr == "1"
    let s := makeState mapWord word pc sp nzcv regs memBase memBytes
    let out : StepOut := match (s.readU32 s.pc).filter fun w => (decode w).isNone && ((decodeVec w).isSome || (decodeQuad w).isSome) with
      | some w => .unmodeled w s
      | none => step s
    match out with
    | .next s' =>
      let out := s!"next {fmtHex64 s'.pc} {fmtHex64 s'.sp} {fmtHexN s'.nzcv.toBitVec.toNat 1} {fmtRegs s'} {fmtMem s' memBase memBytes.size}"
      return .ok out
    | .ask q _ => return .ok s!"ask {reprStr q}"
    | .trap t _ => return .ok s!"trap {reprStr t}"
    | .fault f _ => return .ok s!"fault {reprStr f}"
    | .unmodeled w _ => return .ok s!"unmodeled {fmtHex32 w}"
  | _, _, _, _, _, _ => return .error "parse error"

def readLines (stdin : IO.FS.Stream) : IO (List String) := do
  let text ← stdin.readToEnd
  return (text.splitOn "\n").filter (fun l => !l.trimAscii.toString.isEmpty)

def main (args : List String) : IO Unit := do
  match args with
  | ["decode", hex] =>
    match parseHex32 hex with
    | none =>
      IO.eprintln s!"invalid hex word: {hex}"
      IO.Process.exit 1
    | some w =>
      match decode w with
      | none => IO.println "none"
      | some i => IO.println (reprStr i)
  | ["decode-batch"] =>
    let lines ← readLines (← IO.getStdin)
    for line in lines do
      match parseHex32 line with
      | none =>
        IO.eprintln s!"invalid hex word: {line}"
        IO.Process.exit 1
      | some w =>
        match decode w with
        | none => IO.println "none"
        | some i => IO.println (reprStr i)
  | ["roundtrip-batch"] =>
    let lines ← readLines (← IO.getStdin)
    let mut bad := 0
    for line in lines do
      match parseHex32 line with
      | none =>
        IO.eprintln s!"invalid hex word: {line}"
        IO.Process.exit 1
      | some w =>
        match decode w with
        | none => IO.println s!"none {fmtHex32 w}"
        | some i =>
          match encode i with
          | none =>
            bad := bad + 1
            IO.println s!"enc-none {fmtHex32 w} {reprStr i}"
          | some w' =>
            if w' == w then
              IO.println s!"ok {fmtHex32 w}"
            else
              bad := bad + 1
              IO.println s!"mismatch {fmtHex32 w} {fmtHex32 w'} {reprStr i}"
    if bad > 0 then
      IO.eprintln s!"roundtrip failures: {bad}"
      IO.Process.exit 1
  | ["step-batch"] =>
    let lines ← readLines (← IO.getStdin)
    for line in lines do
      match ← runStepLine line with
      | .ok out => IO.println out
      | .error err =>
        IO.eprintln s!"error: {err}"
        IO.Process.exit 1
  | _ =>
    IO.eprintln "usage: a64test decode <hex32> | decode-batch | roundtrip-batch | step-batch"
    IO.Process.exit 1

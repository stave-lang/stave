import X64

open X64

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

def parseHexNat (s : String) : Option Nat :=
  if s.isEmpty then none
  else s.foldl (fun acc c => do pure ((← acc) * 16 + (← hexVal c))) (some 0)

def parseHexBytes (s : String) : Option (Array (BitVec 8)) :=
  let rec go : List Char → Array (BitVec 8) → Option (Array (BitVec 8))
    | [], acc => some acc
    | hi :: lo :: rest, acc =>
      match hexVal hi, hexVal lo with
      | some h, some l => go rest (acc.push (BitVec.ofNat 8 (h * 16 + l)))
      | _, _ => none
    | [_], _ => none
  go s.toList #[]

def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n)
  else Char.ofNat ('a'.toNat + n - 10)

def fmtHexN (n : Nat) (width : Nat) : String :=
  let rec go : Nat → Nat → List Char → List Char
    | 0, _, acc => acc
    | k + 1, v, acc => go k (v / 16) (hexDigit (v % 16) :: acc)
  String.ofList (go width n [])

def fmtHex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

def gprNames : Array String :=
  #["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
    "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"]

structure Region where
  base : Nat
  bytes : Array (BitVec 8)

structure Case where
  code : Array (BitVec 8) := #[]
  rip : Nat := 0x510000100
  flags : Array (Option Bool) := #[some false, some false, some false, some false, some false, some false]
  gprs : Array (BitVec 64) := (Array.range 16).map fun i => BitVec.ofNat 64 (0x0123456789abcdef * (2 * i + 1))
  xmms : Array (BitVec 128) := (Array.range 16).map fun i =>
    (BitVec.ofNat 64 (0x0123456789abcdef * (2 * i + 65))) ++ (BitVec.ofNat 64 (0x0123456789abcdef * (2 * i + 33)))
  regions : List Region := []
  windows : List (Nat × Nat) := []
  fs : Nat := 0

def pageOf (a : Nat) : Bool :=
  let p := a / 4096
  p == 0x20000 || p == 0x510000 || p == 0x510010 || p == 0x510020

def Case.byte (c : Case) (addr : BitVec 64) : Option (BitVec 8) :=
  let a := addr.toNat
  if !pageOf a then none
  else if a / 4096 == 0x510000 then
    if a ≥ c.rip && a < c.rip + c.code.size then c.code[a - c.rip]? else some 0xcc#8
  else
    let rec look : List Region → BitVec 8
      | [] => BitVec.ofNat 8 ((a % 4096) * 0x9d + 0x35 + a / 65536)
      | r :: rest =>
        if a ≥ r.base && a < r.base + r.bytes.size then r.bytes[a - r.base]?.getD 0#8 else look rest
    some (look c.regions)

def parseFlags (s : String) : Option (Array (Option Bool)) :=
  s.toList.toArray.mapM fun ch =>
    if ch == '0' then some (some false)
    else if ch == '1' then some (some true)
    else if ch == '?' then some none
    else none

def Case.field (c : Case) (tok : String) : Option Case := do
  match tok.splitOn "=" with
  | [key, val] =>
    if key == "g" || key == "u" then return c
    if key == "f" then return { c with flags := ← parseFlags val }
    if key == "fs" then return { c with fs := ← parseHexNat val }
    if key == "rip" then return { c with rip := ← parseHexNat val }
    if key == "m" then
      match val.splitOn ":" with
      | [a, b] => return { c with regions := { base := ← parseHexNat a, bytes := ← parseHexBytes b } :: c.regions }
      | _ => none
    else if key == "w" then
      match val.splitOn ":" with
      | [a, n] => return { c with windows := (← parseHexNat a, ← n.toNat?) :: c.windows }
      | _ => none
    else if key.startsWith "x" then
      let n ← (key.drop 1).toNat?
      return { c with xmms := c.xmms.setIfInBounds n (BitVec.ofNat 128 (← parseHexNat val)) }
    else
      let n ← gprNames.idxOf? key
      return { c with gprs := c.gprs.setIfInBounds n (BitVec.ofNat 64 (← parseHexNat val)) }
  | _ => none

def parseCase (line : String) : Option Case :=
  match (line.trimAscii.toString.splitOn " ").filter (fun t => !t.isEmpty) with
  | _ :: code :: rest => do
    let bytes ← parseHexBytes code
    rest.foldlM Case.field { code := bytes }
  | _ => none

def Case.watched (c : Case) (full : Bool) : List Nat :=
  let ranges :=
    if full then [(0x20000000, 4096), (0x510000000, 4096), (0x510010000, 4096), (0x510020000, 4096)]
    else c.regions.map (fun r => (r.base, r.bytes.size)) ++ c.windows
  let sorted := ranges.mergeSort (fun a b => a.1 ≤ b.1)
  let rec go : List (Nat × Nat) → Nat → List (List Nat)
    | [], _ => []
    | (b, n) :: rest, from' =>
      let lo := max b from'
      (List.range (b + n - lo)).map (lo + ·) :: go rest (max from' (b + n))
  (go sorted 0).flatten

def Case.state (c : Case) : State :=
  { gprs := fun r => c.gprs[r.val]?.getD 0#64
    xmm := fun r => c.xmms[r.val]?.getD 0#128
    rip := BitVec.ofNat 64 c.rip
    flags := ⟨c.flags[0]?.getD none, c.flags[1]?.getD none, c.flags[2]?.getD none,
      c.flags[3]?.getD none, c.flags[4]?.getD none, c.flags[5]?.getD none⟩
    mem := c.byte
    fs := BitVec.ofNat 64 c.fs }

def fmtFlag : Option Bool → String
  | some true => "1"
  | some false => "0"
  | none => "?"

def fmtFlags (f : Flags) : String :=
  String.join ([f.cf, f.pf, f.af, f.zf, f.sf, f.of].map fmtFlag)

def fmtChanges (c : Case) (full : Bool) (s : State) : String :=
  let regs := (List.finRange 16).filterMap fun r =>
    let v := s.gprs r
    if v = c.gprs[r.val]?.getD 0#64 then none
    else some s!" {gprNames[r.val]?.getD ""}={fmtHex v.toNat}"
  let xmms := (List.finRange 16).filterMap fun r =>
    let v := s.xmm r
    if v = c.xmms[r.val]?.getD 0#128 then none
    else some s!" x{r.val}={fmtHexN v.toNat 32}"
  let mem := (c.watched full).filterMap fun a =>
    let addr := BitVec.ofNat 64 a
    let v := s.mem addr
    if v = c.byte addr then none
    else some (match v with
      | some b => s!" @{fmtHex a}={fmtHexN b.toNat 2}"
      | none => s!" @{fmtHex a}=none")
  String.join (regs ++ xmms ++ mem)

def fmtFault : FaultKind → String
  | .ud2 => "ud2"
  | .int3 => "int3"
  | .divide => "divide"
  | .unmapped _ => "unmapped"
  | .misaligned _ => "misaligned"

def fmtOut (c : Case) (full : Bool) : StepOut → String
  | .next s => s!"next rip={fmtHex s.rip.toNat} f={fmtFlags s.flags}{fmtChanges c full s}"
  | .fault k s => s!"fault {fmtFault k}{fmtChanges c full s}"
  | .unmodeled bytes _ => s!"unmodeled {String.join (bytes.map fun b => fmtHexN b.toNat 2)}"

def usesJunk (c : Case) (full : Bool) : Bool :=
  let with' (v : BitVec 64) : String := fmtOut c full (step { c.state with junk := fun _ => v })
  with' 0#64 != with' (BitVec.allOnes 64)

def runCase (c : Case) (full : Bool) : String :=
  if usesJunk c full then fmtOut c full (.unmodeled (fetch c.state.mem c.state.rip maxLen) c.state)
  else fmtOut c full (step c.state)

def agrees (less more : Option Bool) : Bool :=
  match less with
  | none => true
  | some b => more == some b

def Flags.below (a b : Flags) : Bool :=
  agrees a.cf b.cf && agrees a.pf b.pf && agrees a.af b.af &&
  agrees a.zf b.zf && agrees a.sf b.sf && agrees a.of b.of

def flagCheck (c : Case) (i : Nat) : Option String :=
  let at' (v : Option Bool) : StepOut := step { c with flags := c.flags.setIfInBounds i v }.state
  let fits (a b : StepOut) : Bool :=
    match a, b with
    | .unmodeled _ _, _ => true
    | .next x, .next y => x.rip == y.rip && Flags.below x.flags y.flags && fmtChanges c false x == fmtChanges c false y
    | .fault j _, .fault k _ => j == k
    | _, _ => false
  let unknown := at' none
  if fits unknown (at' (some true)) && fits unknown (at' (some false)) then none
  else some s!"flag {i} undefined before the instruction is not carried"

def eachLine (stdin : IO.FS.Stream) (f : String → IO Unit) : IO Unit := do
  for line in (← stdin.readToEnd).splitOn "\n" do
    if !line.trimAscii.toString.isEmpty then f line

def withCase (line : String) (f : Case → IO Unit) : IO Unit :=
  match parseCase line with
  | some c => f c
  | none => do
    IO.eprintln s!"x64test: bad case: {line}"
    IO.Process.exit 2

def main (args : List String) : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  match args with
  | ["step"] => eachLine stdin fun l => withCase l fun c => stdout.putStrLn (runCase c false)
  | ["step-full"] => eachLine stdin fun l => withCase l fun c => stdout.putStrLn (runCase c true)
  | ["flags"] =>
    let bad ← IO.mkRef 0
    let seen ← IO.mkRef 0
    eachLine stdin fun l => withCase l fun c => do
      seen.modify (· + 1)
      for i in [0:6] do
        if let some e := flagCheck c i then
          bad.modify (· + 1)
          if (← bad.get) ≤ 20 then stdout.putStrLn s!"{e}: {l.trimAscii}"
    stdout.putStrLn s!"x64test: {← seen.get} cases with each flag undefined, {← bad.get} wrong"
    if (← bad.get) != 0 then IO.Process.exit 1
  | ["decode"] =>
    eachLine stdin fun l =>
      match parseHexBytes l.trimAscii.toString with
      | none => stdout.putStrLn "bad"
      | some b =>
        match decode b.toList with
        | none => stdout.putStrLn "none"
        | some (i, n) => stdout.putStrLn s!"{n} {(reprStr i).replace "\n" " "}"
  | _ =>
    IO.eprintln "usage: x64test step | step-full | flags | decode"
    IO.Process.exit 2

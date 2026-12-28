import Ir.Syntax
import A64.Syntax

set_option autoImplicit false

namespace A64Leaf

inductive MapMode where
  | debug
  | release
  deriving DecidableEq, Repr, Inhabited

structure SavedHint where
  reg : String
  fpOff : Int
  deriving DecidableEq, Repr

inductive ProbeHint where
  | fixedUnroll (pages rest : Nat) (lo hi : Nat)
  | fixedLoop (pages rest : Nat) (lo hi : Nat)
  | reserve (slot : Nat) (off : Int) (below stride : Nat) (lo hi : Nat)
  deriving DecidableEq, Repr

inductive BlockHint where
  | atPc (blk : Ir.Bid) (pcOff : Nat)
  | bypassed (blk : Ir.Bid)
  deriving DecidableEq, Repr

structure EdgeHint where
  fromBlk : Ir.Bid
  toBlk : Ir.Bid
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr

inductive Place where
  | regX (idx : Nat)
  | regSp
  | regV (idx : Nat)
  | slotSp (off size : Nat)
  | slotFp (off : Int) (size : Nat)
  | const (val : BitVec 64)
  | slotAddr (off : Nat)
  deriving DecidableEq, Repr

structure LocHint where
  val : Ir.Vid
  place : Place
  lo : Nat
  hi : Nat
  low : Bool := false
  deriving DecidableEq, Repr

structure TrapHint where
  branchPc : Nat
  stubPc : Nat
  kind : Ir.TrapKind
  site : Nat
  loc : Option (Ir.Bid × Nat)
  deriving DecidableEq, Repr

structure RelocHint where
  off : Nat
  kind : String
  sym : String
  addend : Int
  deriving DecidableEq, Repr

structure FrameHint where
  total : Nat
  locals : Nat
  below : Nat
  holes : List (Nat × Nat) := []
  deriving DecidableEq, Repr

structure FnHint where
  fnId : Ir.FnId
  sym : String
  textLo : Nat
  textHi : Nat
  vaddr : BitVec 64
  size : Nat
  entryOff : Nat
  frameless : Bool
  stubOff : Option Nat
  altEntry : Option (Nat × Nat)
  epilogues : List Nat
  frame : FrameHint
  saved : List SavedHint
  probes : List ProbeHint
  blocks : List BlockHint
  edges : List EdgeHint
  locs : List LocHint
  traps : List TrapHint
  relocs : List RelocHint
  facts : Bool := false
  wide : Bool := false
  keep : List Ir.Bid := []
  deriving DecidableEq, Repr

structure MapFile where
  target : String
  mode : MapMode
  textVaddr : BitVec 64
  fns : List FnHint
  deriving DecidableEq, Repr

def FnHint.empty (fnId : Ir.FnId) : FnHint :=
  { fnId := fnId
    sym := ""
    textLo := 0
    textHi := 0
    vaddr := 0#64
    size := 0
    entryOff := 0
    frameless := true
    stubOff := none
    altEntry := none
    epilogues := []
    frame := { total := 0, locals := 0, below := 0 }
    saved := []
    probes := []
    blocks := []
    edges := []
    locs := []
    traps := []
    relocs := [] }

def parseTrapKind (s : String) : Option Ir.TrapKind :=
  match s with
  | "bounds" => some .bounds
  | "overflow" => some .overflow
  | "div_by_zero" => some .divByZero
  | "assert" => some .assert
  | "out_of_memory" => some .outOfMemory
  | "stack_overflow" => some .stackOverflow
  | "unwrap" => some .unwrap
  | "unsupported_cpu" => some .unsupportedCpu
  | "deadlock" => some .deadlock
  | "contract" => some .contract
  | _ => none

def trapKindName : Ir.TrapKind → String
  | .bounds => "bounds"
  | .overflow => "overflow"
  | .divByZero => "div_by_zero"
  | .assert => "assert"
  | .outOfMemory => "out_of_memory"
  | .stackOverflow => "stack_overflow"
  | .unwrap => "unwrap"
  | .unsupportedCpu => "unsupported_cpu"
  | .deadlock => "deadlock"
  | .contract => "contract"

private def isDecDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

private def hexDigitVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

def parseDecNat (s : String) : Option Nat :=
  let cs := s.toList
  if cs.isEmpty then none
  else
    cs.foldl (fun acc c =>
      match acc with
      | none => none
      | some n => if isDecDigit c then some (n * 10 + (c.toNat - '0'.toNat)) else none) (some 0)

def parseSignedInt (s : String) : Option Int :=
  match s.toList with
  | '+' :: rest => (parseDecNat (String.ofList rest)).map (fun n => (n : Int))
  | '-' :: rest => (parseDecNat (String.ofList rest)).map (fun n => -(n : Int))
  | _ => (parseDecNat s).map (fun n => (n : Int))

def parseHexNat (s : String) : Option Nat :=
  match s.toList with
  | '0' :: 'x' :: rest =>
    if rest.isEmpty then none
    else
      rest.foldl (fun acc c =>
        match acc, hexDigitVal c with
        | some n, some d => some (n * 16 + d)
        | _, _ => none) (some 0)
  | _ => none

def parseHexBv64 (s : String) : Option (BitVec 64) :=
  (parseHexNat s).map (BitVec.ofNat 64)

private def stripPrefix (pfx s : String) : Option String :=
  if s.startsWith pfx then some ((s.drop pfx.length).toString) else none

private def stripSuffix (sfx s : String) : Option String :=
  if s.endsWith sfx then some ((s.dropEnd sfx.length).toString) else none

private def parsePrefixedNat (pfx s : String) : Option Nat :=
  (stripPrefix pfx s).bind parseDecNat

private def parseRange (loTok hiTok : String) : Option (Nat × Nat) := do
  let loS ← stripPrefix "[" loTok
  let loS ← stripSuffix "," loS
  let hiS ← stripSuffix ")" hiTok
  let lo ← parseHexNat loS
  let hi ← parseHexNat hiS
  pure (lo, hi)

private def parseBracketFpOff (tok : String) : Option Int := do
  let inner ← stripPrefix "[x29" tok
  let inner ← stripSuffix "]" inner
  parseSignedInt inner

private def parseBracketSpOff (tok : String) : Option Nat := do
  let inner ← stripPrefix "[sp+" tok
  let inner ← stripSuffix "]" inner
  parseDecNat inner

private def parseOptPairs : List String → FnHint → Except String FnHint
  | [], fn => .ok fn
  | ["stub", sOff], fn =>
    match parseHexNat sOff with
    | some o => .ok { fn with stubOff := some o }
    | none => .error s!"bad stub offset: {sOff}"
  | "stub" :: sOff :: rest, fn =>
    match parseHexNat sOff with
    | some o => parseOptPairs rest { fn with stubOff := some o }
    | none => .error s!"bad stub offset: {sOff}"
  | "alt_entry" :: loT :: hiT :: rest, fn =>
    match parseRange loT hiT with
    | some r => parseOptPairs rest { fn with altEntry := some r }
    | none => .error s!"bad alt_entry range: {loT} {hiT}"
  | toks, _ => .error s!"unexpected fn header tokens: {toks}"

private def parseFnHeader (toks : List String) : Except String FnHint :=
  match toks with
  | "fn" :: fnTok :: sym :: "text" :: tLo :: tHi :: "vaddr" :: vTok :: "size" :: szTok ::
    "entry" :: eTok :: "frameless" :: flTok :: rest =>
    match parsePrefixedNat "@" fnTok, parseRange tLo tHi, parseHexBv64 vTok,
          parseDecNat szTok, parseHexNat eTok with
    | some fid, some (lo, hi), some va, some sz, some eo =>
      let fl? := if flTok == "1" then some true else if flTok == "0" then some false else none
      match fl? with
      | some fl =>
        parseOptPairs rest { FnHint.empty fid with
          sym := sym
          textLo := lo
          textHi := hi
          vaddr := va
          size := sz
          entryOff := eo
          frameless := fl }
      | none => .error s!"bad frameless flag: {flTok}"
    | _, _, _, _, _ => .error s!"bad fn header line: {toks}"
  | _ => .error s!"bad fn header: {toks}"

private def parseHexList : List String → Option (List Nat)
  | [] => some []
  | t :: ts => do
    let x ← parseHexNat t
    let xs ← parseHexList ts
    pure (x :: xs)

private def parseFnDetail (fn : FnHint) (toks : List String) : Except String FnHint :=
  match toks with
  | ["epilogue", "none"] => .ok { fn with epilogues := [] }
  | "epilogue" :: rest =>
    match parseHexList rest with
    | some es => .ok { fn with epilogues := es }
    | none => .error s!"bad epilogue list: {rest}"
  | ["frame", totT, "locals", locT, "below", belT] =>
    match parseDecNat totT, parseDecNat locT, parseDecNat belT with
    | some tot, some loc, some bel =>
      .ok { fn with frame := { total := tot, locals := loc, below := bel } }
    | _, _, _ => .error s!"bad frame line: {toks}"
  | ["saved", reg, offT] =>
    match parseBracketFpOff offT with
    | some off => .ok { fn with saved := fn.saved ++ [{ reg := reg, fpOff := off }] }
    | none => .error s!"bad saved line: {toks}"
  | ["probe", "fixed", "unroll", "pages", pT, "rest", rT, "pc", loT, hiT] =>
    match parseDecNat pT, parseDecNat rT, parseRange loT hiT with
    | some p, some r, some (lo, hi) =>
      .ok { fn with probes := fn.probes ++ [.fixedUnroll p r lo hi] }
    | _, _, _ => .error s!"bad probe line: {toks}"
  | ["probe", "fixed", "loop", "pages", pT, "rest", rT, "pc", loT, hiT] =>
    match parseDecNat pT, parseDecNat rT, parseRange loT hiT with
    | some p, some r, some (lo, hi) =>
      .ok { fn with probes := fn.probes ++ [.fixedLoop p r lo hi] }
    | _, _, _ => .error s!"bad probe line: {toks}"
  | ["probe", "reserve", "slot", slT, "off", offT, "below", bT, "stride", stT, "pc", loT, hiT] =>
    match parseDecNat slT, parseSignedInt offT, parseDecNat bT, parseDecNat stT, parseRange loT hiT with
    | some sl, some off, some b, some st, some (lo, hi) =>
      .ok { fn with probes := fn.probes ++ [.reserve sl off b st lo hi] }
    | _, _, _, _, _ => .error s!"bad reserve probe line: {toks}"
  | ["block", bT, "bypassed"] =>
    match parsePrefixedNat "b" bT with
    | some bid => .ok { fn with blocks := fn.blocks ++ [.bypassed bid] }
    | none => .error s!"bad block line: {toks}"
  | ["block", bT, pcT] =>
    match parsePrefixedNat "b" bT, parseHexNat pcT with
    | some bid, some pc => .ok { fn with blocks := fn.blocks ++ [.atPc bid pc] }
    | _, _ => .error s!"bad block line: {toks}"
  | ["edge", fT, "->", tT, loT, hiT] =>
    match parsePrefixedNat "b" fT, parsePrefixedNat "b" tT, parseRange loT hiT with
    | some fb, some tb, some (lo, hi) =>
      .ok { fn with edges := fn.edges ++ [{ fromBlk := fb, toBlk := tb, lo := lo, hi := hi }] }
    | _, _, _ => .error s!"bad edge line: {toks}"
  | ["loc", vT, "reg", "sp", loT, hiT] =>
    match parsePrefixedNat "%" vT, parseRange loT hiT with
    | some vid, some (lo, hi) =>
      .ok { fn with locs := fn.locs ++ [{ val := vid, place := .regSp, lo := lo, hi := hi }] }
    | _, _ => .error s!"bad loc line: {toks}"
  | ["loc", vT, "reg", rT, loT, hiT] =>
    match parsePrefixedNat "%" vT, parseRange loT hiT with
    | some vid, some (lo, hi) =>
      match parsePrefixedNat "x" rT, parsePrefixedNat "v" rT with
      | some idx, _ =>
        .ok { fn with locs := fn.locs ++ [{ val := vid, place := .regX idx, lo := lo, hi := hi }] }
      | none, some idx =>
        .ok { fn with locs := fn.locs ++ [{ val := vid, place := .regV idx, lo := lo, hi := hi }] }
      | none, none =>
        match parsePrefixedNat "w" rT with
        | some idx => .ok { fn with locs := fn.locs ++ [{ val := vid, place := .regX idx, lo := lo, hi := hi, low := true }] }
        | none => .error s!"bad loc reg: {rT}"
    | _, _ => .error s!"bad loc line: {toks}"
  | ["loc", vT, "slot", slT, szT, loT, hiT] =>
    match parsePrefixedNat "%" vT, parseDecNat szT, parseRange loT hiT with
    | some vid, some sz, some (lo, hi) =>
      match parseBracketSpOff slT, parseBracketFpOff slT with
      | some off, _ =>
        .ok { fn with locs := fn.locs ++ [{ val := vid, place := .slotSp off sz, lo := lo, hi := hi }] }
      | none, some off =>
        .ok { fn with locs := fn.locs ++ [{ val := vid, place := .slotFp off sz, lo := lo, hi := hi }] }
      | none, none => .error s!"bad loc slot: {slT}"
    | _, _, _ => .error s!"bad loc line: {toks}"
  | ["loc", vT, "const", cT, loT, hiT] =>
    match parsePrefixedNat "%" vT, parseHexBv64 cT, parseRange loT hiT with
    | some vid, some bv, some (lo, hi) =>
      .ok { fn with locs := fn.locs ++ [{ val := vid, place := .const bv, lo := lo, hi := hi }] }
    | _, _, _ => .error s!"bad loc line: {toks}"
  | ["trap", brT, "->", stT, kT, "site", sT, "-"] =>
    match parseHexNat brT, parseHexNat stT, parseTrapKind kT, parseDecNat sT with
    | some br, some st, some k, some s =>
      .ok { fn with traps := fn.traps ++ [{ branchPc := br, stubPc := st, kind := k, site := s, loc := none }] }
    | _, _, _, _ => .error s!"bad trap line: {toks}"
  | ["trap", brT, "->", stT, kT, "site", sT, bT, iT] =>
    match parseHexNat brT, parseHexNat stT, parseTrapKind kT, parseDecNat sT,
          parsePrefixedNat "b" bT, parsePrefixedNat "i" iT with
    | some br, some st, some k, some s, some b, some i =>
      .ok { fn with traps := fn.traps ++ [{ branchPc := br, stubPc := st, kind := k, site := s, loc := some (b, i) }] }
    | _, _, _, _, _, _ => .error s!"bad trap line: {toks}"
  | ["reloc", offT, kT, sym, addT] =>
    match parseHexNat offT, parseSignedInt addT with
    | some off, some add =>
      .ok { fn with relocs := fn.relocs ++ [{ off := off, kind := kT, sym := sym, addend := add }] }
    | _, _ => .error s!"bad reloc line: {toks}"
  | _ => .error s!"unknown map line: {toks}"

private def parseLines (cur : Option FnHint) (acc : List FnHint) : List String → Except String (List FnHint)
  | [] => .ok (match cur with | some f => acc ++ [f] | none => acc)
  | ln :: rest =>
    let trimmed := ln.trimAscii.toString
    if trimmed.isEmpty then
      parseLines cur acc rest
    else
      let toks := trimmed.splitOn " " |>.filter (fun s => !s.isEmpty)
      match toks with
      | "fn" :: _ =>
        match parseFnHeader toks with
        | .error e => .error e
        | .ok nf =>
          let acc' := match cur with | some f => acc ++ [f] | none => acc
          parseLines (some nf) acc' rest
      | _ =>
        match cur with
        | none => .error s!"detail line before fn header: {trimmed}"
        | some f =>
          match parseFnDetail f toks with
          | .error e => .error e
          | .ok f' => parseLines (some f') acc rest

def parseMap (bytes : ByteArray) : Except String MapFile :=
  match String.fromUTF8? bytes with
  | none => .error "map is not valid UTF-8"
  | some txt =>
    let lines := (txt.splitOn "\n").map (fun s => if s.endsWith "\r" then (s.dropEnd 1).toString else s)
    match lines with
    | h0 :: h1 :: h2 :: h3 :: rest =>
      if h0.trimAscii.toString != "stave.map 1" then
        .error s!"bad map header: {h0}"
      else
        match stripPrefix "target " h1.trimAscii.toString,
              stripPrefix "mode " h2.trimAscii.toString,
              stripPrefix "text_vaddr " h3.trimAscii.toString with
        | some target, some modeS, some vaS =>
          let mode? := if modeS == "debug" then some MapMode.debug else if modeS == "release" then some MapMode.release else none
          match mode?, parseHexBv64 vaS with
          | some mode, some va =>
            match parseLines none [] rest with
            | .ok fns => .ok { target := target, mode := mode, textVaddr := va, fns := fns }
            | .error e => .error e
          | _, _ => .error s!"bad map mode/text_vaddr: {modeS} {vaS}"
        | _, _, _ => .error "bad map header fields"
    | _ => .error "truncated map header"

def MapFile.findFn? (mf : MapFile) (fid : Ir.FnId) : Option FnHint :=
  mf.fns.find? (fun f => f.fnId == fid)

inductive Refusal where
  | badTarget (target : String)
  | missingFn (fnId : Ir.FnId)
  | missingBody (fnId : Ir.FnId)
  | unsupportedIrType (ty : Ir.Ty)
  | unsupportedIrOp (blk : Ir.Bid) (pos : Nat) (op : Ir.Op)
  | unsupportedIrTerm (blk : Ir.Bid) (term : Ir.Term)
  | hasCall (blk : Ir.Bid) (pos : Nat)
  | hasFrame (reason : String)
  | hasProbe
  | hasAltEntry
  | hasReloc (off : Nat) (kind : String)
  | unsupportedAbi (reason : String)
  | badCodeBounds (pc : BitVec 64)
  | unalignedPc (pc : BitVec 64)
  | decodeFailed (pc : BitVec 64) (word : BitVec 32)
  | unsupportedA64 (pc : BitVec 64) (instr : A64.Instr)
  | unmodeledA64 (pc : BitVec 64)
  | badBlockHint (blk : Ir.Bid) (reason : String)
  | badLocHint (blk : Ir.Bid) (vid : Ir.Vid) (reason : String)
  | badBranchTarget (blk : Ir.Bid) (pc target : BitVec 64)
  | badPrologue (pc : BitVec 64) (reason : String)
  | badEpilogue (pc : BitVec 64) (reason : String)
  | badRetReg (pc : BitVec 64) (rn : A64.Reg)
  | clobberedCalleeSaved (reg : A64.Reg)
  | badSp (pc : BitVec 64) (reason : String)
  | memAliasUnknown (blk : Ir.Bid) (pc : BitVec 64)
  | memBounds (blk : Ir.Bid) (pc : BitVec 64)
  | trapMismatch (blk : Ir.Bid) (pc : BitVec 64) (reason : String)
  | trapUnverifiable (stubPc : BitVec 64) (reason : String)
  | symMismatch (blk : Ir.Bid) (reason : String)
  | stepLimit (blk : Ir.Bid) (pc : BitVec 64)
  | exprLimit (blk : Ir.Bid)
  | splitLimit (blk : Ir.Bid)
  | readerRefused (reason : String)
  deriving DecidableEq, Repr

def Refusal.tag : Refusal → String
  | .badTarget _ => "badTarget"
  | .missingFn _ => "missingFn"
  | .missingBody _ => "missingBody"
  | .unsupportedIrType _ => "unsupportedIrType"
  | .unsupportedIrOp _ _ _ => "unsupportedIrOp"
  | .unsupportedIrTerm _ _ => "unsupportedIrTerm"
  | .hasCall _ _ => "hasCall"
  | .hasFrame _ => "hasFrame"
  | .hasProbe => "hasProbe"
  | .hasAltEntry => "hasAltEntry"
  | .hasReloc _ _ => "hasReloc"
  | .unsupportedAbi _ => "unsupportedAbi"
  | .badCodeBounds _ => "badCodeBounds"
  | .unalignedPc _ => "unalignedPc"
  | .decodeFailed _ _ => "decodeFailed"
  | .unsupportedA64 _ _ => "unsupportedA64"
  | .unmodeledA64 _ => "unmodeledA64"
  | .badBlockHint _ _ => "badBlockHint"
  | .badLocHint _ _ _ => "badLocHint"
  | .badBranchTarget _ _ _ => "badBranchTarget"
  | .badPrologue _ _ => "badPrologue"
  | .badEpilogue _ _ => "badEpilogue"
  | .badRetReg _ _ => "badRetReg"
  | .clobberedCalleeSaved _ => "clobberedCalleeSaved"
  | .badSp _ _ => "badSp"
  | .memAliasUnknown _ _ => "memAliasUnknown"
  | .memBounds _ _ => "memBounds"
  | .trapMismatch _ _ _ => "trapMismatch"
  | .trapUnverifiable _ _ => "trapUnverifiable"
  | .symMismatch _ _ => "symMismatch"
  | .stepLimit _ _ => "stepLimit"
  | .exprLimit _ => "exprLimit"
  | .splitLimit _ => "splitLimit"
  | .readerRefused _ => "readerRefused"

end A64Leaf

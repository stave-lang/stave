import X64Leaf.SlotLow
import Leaf.CallCheckX64
import X64Leaf.Prologue
import Leaf.Blockers
import Ir.Typed
import Std.Data.HashMap
import IrText.Texts

set_option autoImplicit false

namespace X64LeafMain

structure Args where
  irPath : String := ""
  codePath : String := ""
  base : BitVec 64 := 0#64
  hasBase : Bool := false
  mapPath : Option String := none
  trapTablePath : Option String := none
  fnFilter : Option String := none
  namesPath : Option String := none
  maxSteps : Nat := 1024
  summary : Bool := false
  records : Bool := false
  fromFn : Nat := 0
  handler : Option (BitVec 64) := none
  calls : Bool := false

private def parseArgs : List String → Args → Except String Args
  | [], a => .ok a
  | "--ir" :: p :: rest, a => parseArgs rest { a with irPath := p }
  | "--code" :: p :: rest, a => parseArgs rest { a with codePath := p }
  | "--base" :: s :: rest, a =>
    match A64Leaf.parseHexBv64 s with
    | some bv => parseArgs rest { a with base := bv, hasBase := true }
    | none => .error s!"bad --base hex: {s}"
  | "--map" :: p :: rest, a => parseArgs rest { a with mapPath := some p }
  | "--trap-table" :: p :: rest, a => parseArgs rest { a with trapTablePath := some p }
  | "--fn" :: s :: rest, a => parseArgs rest { a with fnFilter := some s }
  | "--names" :: p :: rest, a => parseArgs rest { a with namesPath := some p }
  | "--max-steps" :: s :: rest, a =>
    match A64Leaf.parseDecNat s with
    | some n => parseArgs rest { a with maxSteps := n }
    | none => .error s!"bad --max-steps: {s}"
  | "--summary" :: rest, a => parseArgs rest { a with summary := true }
  | "--records" :: rest, a => parseArgs rest { a with records := true }
  | "--calls" :: rest, a => parseArgs rest { a with calls := true }
  | "--from" :: s :: rest, a =>
    match A64Leaf.parseDecNat s with
    | some n => parseArgs rest { a with fromFn := n }
    | none => .error s!"bad --from: {s}"
  | "--linked" :: s :: rest, a =>
    match A64Leaf.parseHexBv64 s with
    | some bv => parseArgs rest { a with handler := some bv }
    | none => .error s!"bad --linked hex: {s}"
  | tok :: _, _ => .error s!"unknown argument: {tok}"

private def parseTrapTable (txt : String) : Except String A64Leaf.TrapEnv := do
  let mut handlerPc : Option (BitVec 64) := none
  let mut entries : List (BitVec 64 × Ir.TrapKind × Option Nat) := []
  for rawLine in txt.splitOn "\n" do
    let ln := rawLine.trimAscii.toString
    if ln.isEmpty then continue
    let toks := (ln.splitOn " ").filter (fun s => !s.isEmpty)
    match toks with
    | ["handler", hTok] =>
      match A64Leaf.parseHexBv64 hTok with
      | some bv => handlerPc := some bv
      | none => .error s!"bad handler pc: {hTok}"
    | ["stub", pcTok, kTok] =>
      match A64Leaf.parseHexBv64 pcTok, A64Leaf.parseTrapKind kTok with
      | some pc, some k => entries := (pc, k, none) :: entries
      | _, _ => .error s!"bad stub line: {ln}"
    | ["stub", pcTok, kTok, sTok] =>
      match A64Leaf.parseHexBv64 pcTok, A64Leaf.parseTrapKind kTok, A64Leaf.parseDecNat sTok with
      | some pc, some k, some s => entries := (pc, k, some s) :: entries
      | _, _, _ => .error s!"bad stub line: {ln}"
    | _ => .error s!"unknown trap table line: {ln}"
  pure {
    handlerPc := handlerPc
    siteAt := fun pc => (entries.find? (fun e => e.1 == pc)).map (fun e => (e.2.1, e.2.2))
  }

private def formatIr : A64Leaf.Refusal → String
  | .badTarget t => s!"badTarget({t})"
  | .missingFn f => s!"missingFn({f})"
  | .missingBody f => s!"missingBody({f})"
  | .unsupportedIrType t => s!"unsupportedIrType({t})"
  | .unsupportedIrOp b p _ => s!"unsupportedIrOp(b{b},i{p})"
  | .unsupportedIrTerm b _ => s!"unsupportedIrTerm(b{b})"
  | .hasCall b p => s!"hasCall(b{b},i{p})"
  | .hasFrame r => s!"hasFrame({r})"
  | .hasProbe => "hasProbe"
  | .hasAltEntry => "hasAltEntry"
  | .hasReloc o k => s!"hasReloc({o},{k})"
  | .unsupportedAbi r => s!"unsupportedAbi({r})"
  | .badCodeBounds pc => s!"badCodeBounds(0x{String.ofList (Nat.toDigits 16 pc.toNat)})"
  | .unalignedPc pc => s!"unalignedPc(0x{String.ofList (Nat.toDigits 16 pc.toNat)})"
  | .decodeFailed pc w => s!"decodeFailed(0x{String.ofList (Nat.toDigits 16 pc.toNat)},0x{String.ofList (Nat.toDigits 16 w.toNat)})"
  | .unsupportedA64 pc _ => s!"unsupportedA64(0x{String.ofList (Nat.toDigits 16 pc.toNat)})"
  | .unmodeledA64 pc => s!"unmodeledA64(0x{String.ofList (Nat.toDigits 16 pc.toNat)})"
  | .badBlockHint b r => s!"badBlockHint(b{b},{r})"
  | .badLocHint b v r => s!"badLocHint(b{b},%{v},{r})"
  | .badBranchTarget b pc t => s!"badBranchTarget(b{b},0x{String.ofList (Nat.toDigits 16 pc.toNat)},0x{String.ofList (Nat.toDigits 16 t.toNat)})"
  | .badPrologue pc r => s!"badPrologue(0x{String.ofList (Nat.toDigits 16 pc.toNat)},{r})"
  | .badEpilogue pc r => s!"badEpilogue(0x{String.ofList (Nat.toDigits 16 pc.toNat)},{r})"
  | .badRetReg pc r => s!"badRetReg(0x{String.ofList (Nat.toDigits 16 pc.toNat)},x{r.toNat})"
  | .clobberedCalleeSaved r => s!"clobberedCalleeSaved(x{r.toNat})"
  | .badSp pc r => s!"badSp(0x{String.ofList (Nat.toDigits 16 pc.toNat)},{r})"
  | .memAliasUnknown b pc => s!"memAliasUnknown(b{b},0x{String.ofList (Nat.toDigits 16 pc.toNat)})"
  | .memBounds b pc => s!"memBounds(b{b},0x{String.ofList (Nat.toDigits 16 pc.toNat)})"
  | .trapMismatch b pc r => s!"trapMismatch(b{b},0x{String.ofList (Nat.toDigits 16 pc.toNat)},{r})"
  | .trapUnverifiable pc r => s!"trapUnverifiable(0x{String.ofList (Nat.toDigits 16 pc.toNat)},{r})"
  | .symMismatch b r => s!"symMismatch(b{b},{r})"
  | .stepLimit b pc => s!"stepLimit(b{b},0x{String.ofList (Nat.toDigits 16 pc.toNat)})"
  | .exprLimit b => s!"exprLimit(b{b})"
  | .splitLimit b => s!"splitLimit(b{b})"
  | .readerRefused r => s!"readerRefused({r})"

private def hex (n : Nat) : String := String.ofList (Nat.toDigits 16 n)

private def oneLine (s : String) : String :=
  String.ofList (s.toList.map fun c => if c == '\n' || c == '\t' then ' ' else c)

private def formatRefusal : X64Leaf.Refusal → String
  | .ir r => formatIr r
  | .code pc t w => oneLine s!"{t}(0x{hex pc.toNat},{w})"
  | .block b t w => oneLine s!"{t}(b{b},{w})"
  | .fn t w => oneLine s!"{t}({w})"

private def showWhy : Ir.Why → String
  | .text l m => s!"line {l}: {m}"
  | .unsupported m => s!"unsupported: {m}"
  | _ => "reader error"

private def bumpCount (xs : List (String × Nat)) (k : String) : List (String × Nat) :=
  match xs with
  | [] => [(k, 1)]
  | (x, n) :: rest => if x == k then (x, n + 1) :: rest else (x, n) :: bumpCount rest k

abbrev Hints := Std.HashMap Nat A64Leaf.FnHint

private def hintsOf (mf? : Option A64Leaf.MapFile) : Hints :=
  match mf? with
  | some mf => mf.fns.foldl (fun m h => if m.contains h.fnId then m else m.insert h.fnId h) ∅
  | none => ∅

private def fnLabel (hints : Hints) (f : Ir.FnId) : String :=
  match hints[f]? with
  | some h => h.sym
  | none => s!"@{f}"

private def matchesFilter (hints : Hints) (flt : String) (f : Ir.FnId) : Bool :=
  if flt == toString f || flt == s!"@{f}" then true
  else
    match hints[f]? with
    | some h => h.sym == flt
    | none => false

private def codeSliceForFn (base : BitVec 64) (bytes : ByteArray) (hint? : Option A64Leaf.FnHint)
    : A64Leaf.Code :=
  match hint? with
  | some h =>
    if h.textLo < h.textHi && h.textHi ≤ bytes.size && h.size == h.textHi - h.textLo &&
        h.vaddr == base + BitVec.ofNat 64 h.textLo then
      { base := base + BitVec.ofNat 64 h.textLo
        bytes := bytes.extract h.textLo h.textHi }
    else
      { base := base, bytes := ByteArray.empty }
  | none => { base := base, bytes := bytes }

private def linkedMap (mf : A64Leaf.MapFile) : A64Leaf.MapFile :=
  { mf with fns := mf.fns.map fun h => { h with relocs := [] } }

private def symbolOf (h : Ir.Head) : String :=
  h.path ++ "@" ++ ".".intercalate (h.name.id.map toString) ++ (if h.name.unchecked then ".u" else "")

private def wrongName? (M : Ir.Module) (mf : A64Leaf.MapFile) : Option String :=
  mf.fns.findSome? fun h =>
    match M.head? h.fnId with
    | none => some s!"the map has @{h.fnId} {h.sym}, the IR has no such function"
    | some hd =>
      if h.sym == hd.path || h.sym == symbolOf hd then none
      else some s!"@{h.fnId} is {h.sym} in the map and {hd.path} in the IR"

private def isCallOp : Ir.Op → Bool
  | .call _ | .callInd | .cpuInit | .callOnStack => true
  | _ => false

private def hasCallInst (M : Ir.Module) (f : Ir.FnId) : Bool :=
  match M.body? f with
  | some bs => bs.any fun b => b.insts.any fun i => isCallOp i.op
  | none => false

private def tyName (M : Ir.Module) (t : Ir.Ty) : String :=
  oneLine (toString (repr (M.tab.types.key t)))

private def irBlockers (M : Ir.Module) (ranks : Option (Array Nat)) (f : Ir.FnId) : List String :=
  Leaf.Blockers.ofFn M ranks f
    (fun h => if Leaf.Blockers.manyWords M.tab.types 6 false h && !h.params.all (A64Leaf.isScalarTy M.tab.types) then
      ["abi:aggregate_on_the_stack"] else [])
    (fun s => "irop:" ++ oneLine s) (fun s => "irtype:" ++ oneLine s)

private def isIrCandidate (M : Ir.Module) (ranks : Option (Array Nat)) (f : Ir.FnId) : Bool :=
  (M.body? f).isSome && !hasCallInst M f && (irBlockers M ranks f).isEmpty

private def hintBlockers (M : Ir.Module) (f : Ir.FnId) (hint : A64Leaf.FnHint) :
    List String := Id.run do
  let mut out : List String := []
  for bh in hint.blocks do
    match bh with
    | .atPc _ _ => pure ()
    | .bypassed b =>
      match (M.body? f).bind (fun bs => bs[b]?) with
      | some blk =>
        if blk.insts.size != 0 then out := "map:bypassed_block_with_code" :: out
        else match blk.term with
          | .br _ => pure ()
          | _ => out := "map:bypassed_block_without_br" :: out
      | none => pure ()
  return out

private def mapBlockers (hint : A64Leaf.FnHint) : List String := Id.run do
  let mut out : List String := []
  for r in hint.relocs do
    out := s!"map:reloc:{r.kind}" :: out
  if hint.probes.any (fun p => match p with | .fixedUnroll .. => false | _ => true) then out := "map:probe" :: out
  if hint.altEntry.isSome then out := "map:alt_entry" :: out
  if hint.frameless then out := "map:frameless" :: out
  if hint.frame.total != 16 + hint.frame.locals + hint.frame.below then out := "map:realigned_frame" :: out
  if hint.textLo % 16 != 0 then out := "map:unaligned_function" :: out
  return out

private def byteName (b : BitVec 8) : String :=
  let s := hex b.toNat
  if s.length == 1 then "0" ++ s else s

private def codeBlockers (c : A64Leaf.Code) : List String := Id.run do
  let mut out : List String := []
  let mut pc := c.base
  let mut off : Nat := 0
  for _ in [0:c.size] do
    if off ≥ c.size then break
    match X64Leaf.decodeAt c pc with
    | some (_, n) =>
      if n == 0 then break
      off := off + n
      pc := pc + BitVec.ofNat 64 n
    | none =>
      let bytes := (X64.fetch c.readU8 pc 3).map byteName
      out := s!"x64:undecoded {".".intercalate bytes}" :: out
      break
  return out

private def refusalExtra : X64Leaf.Refusal → String
  | .ir (.unsupportedIrOp _ _ op) => oneLine (toString (repr op))
  | .ir (.unsupportedIrTerm _ t) => oneLine (toString (repr t))
  | .code pc _ _ => s!"0x{hex pc.toNat}"
  | _ => ""

private def record (M : Ir.Module) (ranks : Option (Array Nat)) (hints : Hints) (f : Ir.FnId)
    (status tag detail extra : String) (blockers : List String) : String :=
  let cand := if isIrCandidate M ranks f then "1" else "0"
  let call := if hasCallInst M f then "1" else "0"
  "\t".intercalate ["fn", toString f, oneLine (fnLabel hints f), cand, call, status, tag,
    detail, extra, ";".intercalate blockers.eraseDups]

private def calleeOf (hints : Hints) (g : Ir.FnId) : Option Leaf.CallX.Callee :=
  (hints[g]?).bind fun h => if h.textLo < h.textHi then some ⟨h.vaddr, h.size⟩ else none

private def checkAny (cfg : A64Leaf.CheckConfig) (ranks : Option (Array Nat)) (M : Ir.Module) (hints : Hints) (c : A64Leaf.Code)
    (hint : A64Leaf.FnHint) (tenv : A64Leaf.TrapEnv) (f : Ir.FnId) : Except X64Leaf.Refusal Leaf.CallX.Info :=
  if !(X64Leaf.frameOfHint hint).entered c then .error (.fn "frame" "the prologue does not take the locals of the map")
  else if hasCallInst M f then Leaf.CallX.checkCallsBoth cfg M c hint tenv (calleeOf hints) f
  else match X64Leaf.Slot.checkLowFn cfg M ranks c hint tenv f with
    | .ok () => .ok { calls := [], size := 0, own := X64Leaf.Slot.frameSize hint }
    | .error e =>
      if (M.head? f).any fun h => decide (X64Leaf.argRegs.length < h.params.length) then
        Leaf.CallX.checkCallsBoth cfg M c hint tenv (calleeOf hints) f
      else .error e

private def provedBy (cfg : A64Leaf.CheckConfig) (M : Ir.Module) (c : A64Leaf.Code) (hint : A64Leaf.FnHint) (tenv : A64Leaf.TrapEnv)
    (f : Ir.FnId) : String :=
  if hasCallInst M f then "calls"
  else match X64Leaf.Agg.checkAll cfg M c hint tenv f with
    | .ok () => "leaf"
    | .error _ =>
      if (M.head? f).any fun h => decide (X64Leaf.argRegs.length < h.params.length) && h.params.all (A64Leaf.isScalarTy M.tab.types) then "calls"
      else "words"

private def okLine (hints : Hints) (f : Ir.FnId) (i : Leaf.CallX.Info) (way : String) : String :=
  let gs := if i.calls.isEmpty then "-" else ",".intercalate (i.calls.map (fnLabel hints))
  s!"ok {fnLabel hints f} calls={gs} size={i.size} own={i.own} by={way}"

private def emitRecord (cfg : A64Leaf.CheckConfig) (ranks : Option (Array Nat)) (M : Ir.Module) (hints : Hints)
    (base : BitVec 64) (codeBytes : ByteArray) (tenv : A64Leaf.TrapEnv) (f : Ir.FnId) : IO Bool := do
  let out ← IO.getStdout
  match hints[f]? with
  | none =>
    out.putStrLn (record M ranks hints f "not_emitted" "" "" "" (irBlockers M ranks f))
    out.flush
    return false
  | some h =>
    let c := codeSliceForFn base codeBytes (some h)
    let blockers := irBlockers M ranks f ++ hintBlockers M f h ++ mapBlockers h ++ codeBlockers c
    out.putStrLn s!"begin\t{f}"
    out.flush
    match checkAny cfg ranks M hints c h tenv f with
    | .ok _ =>
      out.putStrLn (record M ranks hints f "accept" "" "" "" blockers)
      out.flush
      return true
    | .error r =>
      out.putStrLn (record M ranks hints f "refuse" r.tag (oneLine (formatRefusal r)) (refusalExtra r) blockers)
      out.flush
      return false

def run (argv : List String) : IO UInt32 := do
  let args ← match parseArgs argv {} with
    | .ok a => pure a
    | .error e =>
      IO.eprintln s!"error: {e}"
      return 2
  if args.irPath.isEmpty || args.codePath.isEmpty || !args.hasBase then
    IO.eprintln "usage: x64leaf --ir TEXT --code BIN --base HEX [--map MAP] [--trap-table TBL] [--fn NAME_OR_ID] [--names FILE] [--max-steps N] [--linked HANDLER_HEX] [--calls] [--summary] [--records] [--from ID]"
    return 2
  let irRaw ← IO.FS.readBinFile args.irPath
  let M ← match Ir.Read.texts [irRaw] with
    | .ok [m] => pure m
    | .ok _ =>
      IO.eprintln "error: expected single IR module"
      return 2
    | .error w =>
      IO.eprintln s!"refused: readerRefused({showWhy w})"
      return 1
  let codeBytes ← IO.FS.readBinFile args.codePath
  let mf? ← match args.mapPath with
    | none => pure none
    | some mp =>
      let mBytes ← IO.FS.readBinFile mp
      match A64Leaf.parseMap mBytes with
      | .ok mf =>
        if let some e := wrongName? M mf then
          IO.eprintln s!"error: map of another program: {e}"
          return 2
        pure (some mf)
      | .error e =>
        IO.eprintln s!"error: bad map file: {e}"
        return 2
  let tenv ← match args.trapTablePath with
    | none => pure A64Leaf.TrapEnv.bytesOnly
    | some tp =>
      let txt ← IO.FS.readFile tp
      match parseTrapTable txt with
      | .ok t => pure t
      | .error e =>
        IO.eprintln s!"error: bad trap table: {e}"
        return 2
  let (mf?, tenv) ← match args.handler, mf? with
    | none, _ => pure (mf?, tenv)
    | some _, none =>
      IO.eprintln "error: --linked needs --map"
      return 2
    | some pc, some mf => pure (some (linkedMap mf), { tenv with handlerPc := some pc })
  let hints := hintsOf mf?
  let names ← match args.namesPath with
    | none => pure none
    | some p => pure (some ((← IO.FS.readFile p).splitOn "\n"))
  let cfg : A64Leaf.CheckConfig := { maxBlockSteps := args.maxSteps }
  let ranks := Leaf.Lower.ranksOf M.tab.types
  let mut totalFns : Nat := 0
  let mut leafCand : Nat := 0
  let mut checked : Nat := 0
  let mut accepted : Nat := 0
  let mut refused : Nat := 0
  let mut reasons : List (String × Nat) := []
  for f in [args.fromFn:M.fns.size] do
    if (M.head? f).isNone then continue
    totalFns := totalFns + 1
    if isIrCandidate M ranks f then
      leafCand := leafCand + 1
    match args.fnFilter with
    | some flt =>
      if !matchesFilter hints flt f then continue
    | none => pure ()
    if let some ns := names then
      if !ns.contains (fnLabel hints f) then continue
    let hint? := hints[f]?
    if !args.records && mf?.isSome && hint?.isNone then continue
    checked := checked + 1
    if args.records then
      if ← emitRecord cfg ranks M hints args.base codeBytes tenv f then
        accepted := accepted + 1
      continue
    let hint := hint?.getD (A64Leaf.FnHint.empty f)
    let c := codeSliceForFn args.base codeBytes hint?
    let name := fnLabel hints f
    match checkAny cfg ranks M hints c hint tenv f with
    | .ok i =>
      accepted := accepted + 1
      unless args.summary do
        IO.println s!"ACCEPT {name} (@{f})"
      if args.calls || !args.summary then IO.println (okLine hints f i (provedBy cfg M c hint tenv f))
    | .error r =>
      refused := refused + 1
      reasons := bumpCount reasons r.tag
      unless args.summary do
        IO.println s!"REFUSE {name} (@{f}) {formatRefusal r}"
  if args.summary then
    IO.println s!"total_fns {totalFns}"
    IO.println s!"leaf_candidates {leafCand}"
    IO.println s!"checked {checked}"
    IO.println s!"accepted {accepted}"
    IO.println s!"refused {refused}"
    for (tag, n) in reasons do
      IO.println s!"refusal {tag} {n}"
  if args.records then
    return if checked == 0 && args.fromFn == 0 then 2 else 0
  if checked == 0 then
    IO.eprintln "error: no matching functions"
    return 2
  return if refused == 0 then 0 else 1

end X64LeafMain

def main (argv : List String) : IO UInt32 :=
  X64LeafMain.run argv

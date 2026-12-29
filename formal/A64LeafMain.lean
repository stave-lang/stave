import A64Leaf.SlotLow
import A64Leaf.Mac
import Leaf.CallCheckA64
import Leaf.Blockers
import Ir.Typed
import IrText.Texts

set_option autoImplicit false

namespace A64LeafMain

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
  calls : Bool := false
  fromFn : Nat := 0
  handler : Option (BitVec 64) := none
  stubsPath : Option String := none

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
  | "--stubs" :: p :: rest, a => parseArgs rest { a with stubsPath := some p }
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

private def formatRefusal : A64Leaf.Refusal → String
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

private def showWhy : Ir.Why → String
  | .text l m => s!"line {l}: {m}"
  | .unsupported m => s!"unsupported: {m}"
  | _ => "reader error"

private def bumpCount (xs : List (String × Nat)) (k : String) : List (String × Nat) :=
  match xs with
  | [] => [(k, 1)]
  | (x, n) :: rest => if x == k then (x, n + 1) :: rest else (x, n) :: bumpCount rest k

private def fnLabel (M : Ir.Module) (mf? : Option A64Leaf.MapFile) (f : Ir.FnId) : String :=
  match mf?.bind (fun mf => mf.findFn? f) with
  | some h => h.sym
  | none =>
    match M.head? f with
    | some _ => s!"@{f}"
    | none => s!"@{f}"

private def matchesFilter (mf? : Option A64Leaf.MapFile) (flt : String) (f : Ir.FnId) : Bool :=
  if flt == toString f || flt == s!"@{f}" then true
  else
    match mf?.bind (fun mf => mf.findFn? f) with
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
  { mf with fns := mf.fns.map fun h =>
      { h with relocs := [], entryOff := if h.frameless then 0 else h.entryOff } }

private def symbolOf (h : Ir.Head) : String :=
  h.path ++ "@" ++ ".".intercalate (h.name.id.map toString) ++ (if h.name.unchecked then ".u" else "")

private def wrongName? (M : Ir.Module) (mf : A64Leaf.MapFile) : Option String :=
  mf.fns.findSome? fun h =>
    match M.head? h.fnId with
    | none => some s!"the map has @{h.fnId} {h.sym}, the IR has no such function"
    | some hd =>
      if h.sym == hd.path || h.sym == symbolOf hd then none
      else some s!"@{h.fnId} is {h.sym} in the map and {hd.path} in the IR"

private def oneLine (s : String) : String :=
  String.ofList (s.toList.map fun c => if c == '\n' || c == '\t' then ' ' else c)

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
    (fun h => if Leaf.Blockers.manyWords M.tab.types 8 true h then ["abi:more_than_8_words"] else [])
    (fun s => "irop:" ++ oneLine s) (fun s => "irtype:" ++ oneLine s)

private def isIrCandidate (M : Ir.Module) (ranks : Option (Array Nat)) (f : Ir.FnId) : Bool :=
  (M.body? f).isSome && !hasCallInst M f && (irBlockers M ranks f).isEmpty

private def hintBlockers (hint : A64Leaf.FnHint) :
    List String := Id.run do
  let mut out : List String := []
  let mut seen : List Nat := []
  for bh in hint.blocks do
    match bh with
    | .atPc _ off =>
      if seen.contains off then out := "map:two_blocks_one_pc" :: out
      seen := off :: seen
    | .bypassed _ => pure ()
  return out

private def codeBlockers (c : A64Leaf.Code) (hint : A64Leaf.FnHint) : List String := Id.run do
  let mut out : List String := []
  for r in hint.relocs do
    out := s!"map:reloc:{r.kind}" :: out
  if hint.probes.any A64Leaf.strided then out := "map:probe" :: out
  if hint.altEntry.isSome then out := "map:alt_entry" :: out
  for k in [0:c.size / 4] do
    let pc := c.base + BitVec.ofNat 64 (4 * k)
    match c.decodeAt pc with
    | some (_, ins) =>
      match ins with
      | .brk _ | .udf _ | .bitOp .rbit _ _ _ | .bitOp .clz _ _ _ | .bl _ => pure ()
      | _ =>
        if !A64Leaf.isLeafA64Instr ins then out := s!"a64:{oneLine (toString (repr ins))}" :: out
    | none =>
      let word := match c.readU32 pc with
        | some w => String.ofList (Nat.toDigits 16 w.toNat)
        | none => "none"
      out := s!"a64:undecoded {word}" :: out
  return out

private def refusalExtra : A64Leaf.Refusal → String
  | .unsupportedIrOp _ _ op => oneLine (toString (repr op))
  | .unsupportedIrTerm _ t => oneLine (toString (repr t))
  | .unsupportedA64 _ i => oneLine (toString (repr i))
  | _ => ""

private def record (M : Ir.Module) (ranks : Option (Array Nat)) (mf? : Option A64Leaf.MapFile) (f : Ir.FnId)
    (status tag detail extra : String) (blockers : List String) : String :=
  let cand := if isIrCandidate M ranks f then "1" else "0"
  let call := if hasCallInst M f then "1" else "0"
  "\t".intercalate ["fn", toString f, oneLine (fnLabel M mf? f), cand, call, status, tag,
    detail, extra, ";".intercalate blockers.eraseDups]

private def calleeOf (mf? : Option A64Leaf.MapFile) (code : A64Leaf.FnHint → A64Leaf.Code) (g : Ir.FnId) : Option Leaf.CallA.Callee :=
  (mf?.bind fun mf => mf.findFn? g).bind fun h =>
    if h.textLo < h.textHi then
      let c := code h
      some ⟨h.vaddr, h.size, (A64Leaf.Descend.follow c c.base [A64Leaf.Descend.Asm.push]).isSome⟩
    else none

private structure Stops where
  fault : Ir.FnId → Option String := fun _ => none
  asks : Ir.FnId → Option String := fun _ => none

private def stopsOf (M : Ir.Module) (mf? : Option A64Leaf.MapFile) (text : A64Leaf.Code) (stubs : List A64Leaf.Mac.Stub) : Stops :=
  match mf?, A64Leaf.inX28 M.tab.target with
  | some mf, true =>
    let names : Std.HashSet String := .ofList (mf.fns.map (·.sym))
    let outside : Std.HashSet String := .ofList (A64Leaf.Mac.cNames M)
    { fault := fun f => (mf.findFn? f).bind fun h =>
        A64Leaf.Mac.codeFault M f text (codeSliceForFn text.base text.bytes (some h)) names.contains outside.contains stubs h.relocs
      asks := fun f => match A64Leaf.Mac.cCallees M f with
        | [] => none
        | cs => some s!"calls the C functions {", ".intercalate cs}: no rule checks such a call" }
  | _, _ => {}

private def checkAny (stops : Stops) (cfg : A64Leaf.CheckConfig) (ranks : Option (Array Nat)) (M : Ir.Module) (mf? : Option A64Leaf.MapFile)
    (code : A64Leaf.FnHint → A64Leaf.Code) (c : A64Leaf.Code) (hint : A64Leaf.FnHint) (tenv : A64Leaf.TrapEnv) (f : Ir.FnId) :
    Except A64Leaf.Refusal Leaf.CallA.Info :=
  if let some e := stops.fault f then .error (.unsupportedAbi e)
  else A64Leaf.Mac.guarded M c fun _ =>
    if let some e := stops.asks f then .error (.unsupportedAbi e)
    else if hasCallInst M f then Leaf.CallA.checkCallsA64 cfg M c hint tenv (calleeOf mf? code) f
    else match A64Leaf.Slot.checkLowFn cfg M ranks c hint tenv f with
      | .ok () => .ok ⟨[], 0, A64Leaf.Slot.frameSize hint⟩
      | .error e => .error e

private def provedBy (cfg : A64Leaf.CheckConfig) (M : Ir.Module) (c : A64Leaf.Code) (hint : A64Leaf.FnHint) (tenv : A64Leaf.TrapEnv)
    (f : Ir.FnId) : String :=
  if hasCallInst M f then "calls"
  else match A64Leaf.Agg.checkAll cfg M c hint tenv f with
    | .ok () => "leaf"
    | .error _ => "words"

private def okLine (M : Ir.Module) (mf? : Option A64Leaf.MapFile) (f : Ir.FnId) (i : Leaf.CallA.Info) (way : String) : String :=
  let gs := if i.calls.isEmpty then "-" else ",".intercalate (i.calls.map (fnLabel M mf?))
  s!"ok {fnLabel M mf? f} calls={gs} size={i.size} own={i.own} by={way}"

private def emitRecord (stops : Stops) (cfg : A64Leaf.CheckConfig) (ranks : Option (Array Nat)) (M : Ir.Module) (mf? : Option A64Leaf.MapFile)
    (base : BitVec 64) (codeBytes : ByteArray) (tenv : A64Leaf.TrapEnv) (f : Ir.FnId) : IO Bool := do
  let out ← IO.getStdout
  match mf?.bind (fun mf => mf.findFn? f) with
  | none =>
    out.putStrLn (record M ranks mf? f "not_emitted" "" "" "" (irBlockers M ranks f))
    out.flush
    return false
  | some h =>
    let c := codeSliceForFn base codeBytes (some h)
    let blockers := irBlockers M ranks f ++ hintBlockers h ++ codeBlockers c h
    out.putStrLn s!"begin\t{f}"
    out.flush
    match checkAny stops cfg ranks M mf? (codeSliceForFn base codeBytes ∘ some) c h tenv f with
    | .ok _ =>
      out.putStrLn (record M ranks mf? f "accept" "" "" "" blockers)
      out.flush
      return true
    | .error r =>
      out.putStrLn (record M ranks mf? f "refuse" r.tag (oneLine (formatRefusal r)) (refusalExtra r) blockers)
      out.flush
      return false

def run (argv : List String) : IO UInt32 := do
  let args ← match parseArgs argv {} with
    | .ok a => pure a
    | .error e =>
      IO.eprintln s!"error: {e}"
      return 2
  if args.irPath.isEmpty || args.codePath.isEmpty || !args.hasBase then
    IO.eprintln "usage: a64leaf --ir TEXT --code BIN --base HEX [--map MAP] [--trap-table TBL] [--fn NAME_OR_ID] [--names FILE] [--max-steps N] [--linked HANDLER_HEX] [--stubs FILE] [--calls] [--summary] [--records] [--from ID]"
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
        if A64Leaf.inX28 mf.target != A64Leaf.inX28 M.tab.target then
          IO.eprintln s!"error: map of another program: the map is for {mf.target}, the IR for {M.tab.target}"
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
  let stubs ← match args.stubsPath with
    | none => pure []
    | some p => match A64Leaf.Mac.parseStubs (← IO.FS.readFile p) with
      | .ok l => pure l
      | .error e =>
        IO.eprintln s!"error: bad stub table: {e}"
        return 2
  if let some e := A64Leaf.Mac.tableFault M ⟨args.base, codeBytes⟩ stubs then
    IO.eprintln s!"error: bad stub table: {e}"
    return 2
  if args.stubsPath.isSome && args.handler.isNone then
    IO.eprintln "error: --stubs needs --linked"
    return 2
  let stops := if args.handler.isSome then stopsOf M mf? ⟨args.base, codeBytes⟩ stubs else {}
  let (mf?, tenv) ← match args.handler, mf? with
    | none, _ => pure (mf?, tenv)
    | some _, none =>
      IO.eprintln "error: --linked needs --map"
      return 2
    | some pc, some mf => pure (some (linkedMap mf), { tenv with handlerPc := some pc })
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
      if !matchesFilter mf? flt f then continue
    | none => pure ()
    if let some ns := names then
      if !ns.contains (fnLabel M mf? f) then continue
    let hint? := mf?.bind (fun mf => mf.findFn? f)
    if mf?.isSome && hint?.isNone then continue
    checked := checked + 1
    if args.records then
      if ← emitRecord stops cfg ranks M mf? args.base codeBytes tenv f then
        accepted := accepted + 1
      continue
    let hint := hint?.getD (A64Leaf.FnHint.empty f)
    let c := codeSliceForFn args.base codeBytes hint?
    let name := fnLabel M mf? f
    match checkAny stops cfg ranks M mf? (codeSliceForFn args.base codeBytes ∘ some) c hint tenv f with
    | .ok i =>
      accepted := accepted + 1
      unless args.summary do
        IO.println s!"ACCEPT {name} (@{f})"
      if args.calls || !args.summary then IO.println (okLine M mf? f i (provedBy cfg M c hint tenv f))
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

end A64LeafMain

def main (argv : List String) : IO UInt32 :=
  A64LeafMain.run argv

import A64Leaf
import IrText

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
  maxSteps : Nat := 1024
  summary : Bool := false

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
  | "--max-steps" :: s :: rest, a =>
    match A64Leaf.parseDecNat s with
    | some n => parseArgs rest { a with maxSteps := n }
    | none => .error s!"bad --max-steps: {s}"
  | "--summary" :: rest, a => parseArgs rest { a with summary := true }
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

private def isIrCandidate (M : Ir.Module) (f : Ir.FnId) : Bool :=
  match M.head? f, M.body? f with
  | some h, some bs =>
    h.hasBody && !h.variadic && !h.altstack && h.params.length ≤ 8 &&
    h.params.all (A64Leaf.isScalarTy M.tab.types) &&
    (match h.ret with | some t => A64Leaf.isScalarTy M.tab.types t | none => true) &&
    bs.all fun b =>
      b.insts.all fun i =>
        match i.op with
        | .call _ | .callInd | .cpuInit | .callOnStack | .slot => false
        | op => A64Leaf.isLeafOp op
  | _, _ => false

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
    if h.textLo ≤ h.textHi && h.textHi ≤ bytes.size && h.textLo < h.textHi then
      { base := base + BitVec.ofNat 64 h.textLo
        bytes := bytes.extract h.textLo h.textHi }
    else
      { base := base, bytes := bytes }
  | none => { base := base, bytes := bytes }

def run (argv : List String) : IO UInt32 := do
  let args ← match parseArgs argv {} with
    | .ok a => pure a
    | .error e =>
      IO.eprintln s!"error: {e}"
      return 2
  if args.irPath.isEmpty || args.codePath.isEmpty || !args.hasBase then
    IO.eprintln "usage: a64leaf --ir TEXT --code BIN --base HEX [--map MAP] [--trap-table TBL] [--fn NAME_OR_ID] [--max-steps N] [--summary]"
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
      | .ok mf => pure (some mf)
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
  let cfg : A64Leaf.CheckConfig := { maxBlockSteps := args.maxSteps }
  let mut totalFns : Nat := 0
  let mut leafCand : Nat := 0
  let mut checked : Nat := 0
  let mut accepted : Nat := 0
  let mut refused : Nat := 0
  let mut reasons : List (String × Nat) := []
  for f in [0:M.fns.size] do
    if (M.head? f).isNone then continue
    totalFns := totalFns + 1
    if isIrCandidate M f then
      leafCand := leafCand + 1
    match args.fnFilter with
    | some flt =>
      if !matchesFilter mf? flt f then continue
    | none => pure ()
    checked := checked + 1
    let hint? := mf?.bind (fun mf => mf.findFn? f)
    let hint := hint?.getD (A64Leaf.FnHint.empty f)
    let c := codeSliceForFn args.base codeBytes hint?
    let name := fnLabel M mf? f
    match A64Leaf.checkLeaf cfg M c hint tenv f with
    | .ok () =>
      accepted := accepted + 1
      unless args.summary do
        IO.println s!"ACCEPT {name} (@{f})"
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
  if checked == 0 then
    IO.eprintln "error: no matching functions"
    return 2
  return if refused == 0 then 0 else 1

end A64LeafMain

def main (argv : List String) : IO UInt32 :=
  A64LeafMain.run argv

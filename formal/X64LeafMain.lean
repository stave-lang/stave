import X64Leaf.Check
import Ir.Typed
import Std.Data.HashMap
import Std.Data.HashSet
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
  maxSteps : Nat := 1024
  summary : Bool := false
  records : Bool := false
  fromFn : Nat := 0
  handler : Option (BitVec 64) := none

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
  | "--records" :: rest, a => parseArgs rest { a with records := true }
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

private def isIrCandidate (M : Ir.Module) (f : Ir.FnId) : Bool :=
  match M.head? f, M.body? f with
  | some h, some bs =>
    h.hasBody && !h.variadic && !h.altstack && h.params.length ≤ 6 &&
    h.params.all (A64Leaf.isScalarTy M.tab.types) &&
    (match h.ret with | some t => A64Leaf.isScalarTy M.tab.types t | none => true) &&
    bs.all fun b =>
      b.insts.all fun i =>
        match i.op with
        | .call _ | .callInd | .cpuInit | .callOnStack | .slot => false
        | op => A64Leaf.isLeafOp op
  | _, _ => false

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

private def isEvaluated : Ir.Op → Bool
  | .arith .add | .arith .sub | .arith .div | .arith .neg => true
  | .arith _ => false
  | .total .addSat | .total .subSat | .total .mulSat | .total .rotl | .total .ctz => false
  | .cast .sat => false
  | op => A64Leaf.isLeafOp op

private def isWide (M : Ir.Module) (t : Ir.Ty) : Bool :=
  match M.tab.types.key t with
  | .int _ .w32 | .int _ .w64 | .int _ .size => true
  | _ => false

private def needsWide : Ir.Op → Bool
  | .arith _ => true
  | .total .addWrap | .total .subWrap | .total .mulWrap | .total .not
  | .total .shlWrap | .total .shrWrap | .total .rotr | .total .clz
  | .total .reverseBits | .total .bswap => true
  | _ => false

private def usesOtherBlock (b : Ir.Block) : Bool :=
  let own : Std.HashSet Nat :=
    Std.HashSet.ofList (b.params.map Prod.fst ++ b.insts.toList.filterMap (fun i => i.res))
  let used := b.insts.toList.flatMap (fun i => i.args.flatMap Ir.Opnd.uses) ++ b.term.uses
  used.any fun v => !own.contains v

private def irBlockers (M : Ir.Module) (f : Ir.FnId) : List String := Id.run do
  let mut out : List String := []
  match M.head? f with
  | some h =>
    if h.variadic then out := "abi:variadic" :: out
    if h.altstack then out := "abi:altstack" :: out
    if h.params.length > 6 then out := "abi:more_than_6_params" :: out
    for t in h.params do
      if !A64Leaf.isScalarTy M.tab.types t then out := s!"abi:param:{tyName M t}" :: out
    match h.ret with
    | some t =>
      if !A64Leaf.isScalarTy M.tab.types t then out := s!"abi:return:{tyName M t}" :: out
    | none => pure ()
  | none => pure ()
  match M.body? f with
  | some bs =>
    for b in bs do
      if !(Ir.slotLays M.tab.types b).isEmpty then out := "ir:slot" :: out
      if usesOtherBlock b then out := "ir:value_of_other_block" :: out
      match b.term with
      | .switch _ _ _ => out := "ir:switch" :: out
      | _ => pure ()
      for i in b.insts do
        match i.op with
        | .call _ | .callInd | .cpuInit | .callOnStack => pure ()
        | .slot => out := "ir:slot" :: out
        | op =>
          if !isEvaluated op then out := s!"irop:{oneLine (toString (repr op))}" :: out
          else if needsWide op && !(i.ty.any (isWide M)) then out := "ir:narrow_arith" :: out
        match i.ty with
        | some t =>
          if !A64Leaf.isScalarTy M.tab.types t then out := s!"irtype:{tyName M t}" :: out
        | none => pure ()
  | none => pure ()
  return out

private def hintBlockers (M : Ir.Module) (f : Ir.FnId) (hint : A64Leaf.FnHint) :
    List String := Id.run do
  let mut out : List String := []
  let mut seen : List Nat := []
  for bh in hint.blocks do
    match bh with
    | .atPc _ off =>
      if seen.contains off then out := "map:two_blocks_one_pc" :: out
      seen := off :: seen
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
  if !hint.probes.isEmpty then out := "map:probe" :: out
  if hint.altEntry.isSome then out := "map:alt_entry" :: out
  if hint.frameless then out := "map:frameless" :: out
  if hint.frame.total != 16 + hint.frame.locals + hint.frame.below then out := "map:realigned_frame" :: out
  if hint.frame.locals > 4080 then out := "map:frame_over_4080" :: out
  if hint.frame.below > 0 then out := "map:frame_below" :: out
  if hint.textLo % 16 != 0 then out := "map:unaligned_function" :: out
  return out

private def byteName (b : BitVec 8) : String :=
  let s := hex b.toNat
  if s.length == 1 then "0" ++ s else s

private def codeBlockers (c : A64Leaf.Code) (handler? : Option (BitVec 64)) : List String := Id.run do
  let mut out : List String := []
  let mut pc := c.base
  let mut off : Nat := 0
  for _ in [0:c.size] do
    if off ≥ c.size then break
    match X64Leaf.decodeAt c pc with
    | some (ins, n) =>
      match ins with
      | .flow (.call rel) =>
        if handler? != some (pc + BitVec.ofNat 64 n + rel) then out := "x64:call_not_trap" :: out
      | _ => pure ()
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

private def record (M : Ir.Module) (hints : Hints) (f : Ir.FnId)
    (status tag detail extra : String) (blockers : List String) : String :=
  let cand := if isIrCandidate M f then "1" else "0"
  let call := if hasCallInst M f then "1" else "0"
  "\t".intercalate ["fn", toString f, oneLine (fnLabel hints f), cand, call, status, tag,
    detail, extra, ";".intercalate blockers.eraseDups]

private def emitRecord (cfg : A64Leaf.CheckConfig) (M : Ir.Module) (hints : Hints)
    (base : BitVec 64) (codeBytes : ByteArray) (tenv : A64Leaf.TrapEnv) (f : Ir.FnId) : IO Bool := do
  let out ← IO.getStdout
  match hints[f]? with
  | none =>
    out.putStrLn (record M hints f "not_emitted" "" "" "" (irBlockers M f))
    out.flush
    return false
  | some h =>
    let c := codeSliceForFn base codeBytes (some h)
    let blockers := irBlockers M f ++ hintBlockers M f h ++ mapBlockers h ++ codeBlockers c tenv.handlerPc
    out.putStrLn s!"begin\t{f}"
    out.flush
    match X64Leaf.checkLeafX64 cfg M c h tenv f with
    | .ok () =>
      out.putStrLn (record M hints f "accept" "" "" "" blockers)
      out.flush
      return true
    | .error r =>
      out.putStrLn (record M hints f "refuse" r.tag (oneLine (formatRefusal r)) (refusalExtra r) blockers)
      out.flush
      return false

def run (argv : List String) : IO UInt32 := do
  let args ← match parseArgs argv {} with
    | .ok a => pure a
    | .error e =>
      IO.eprintln s!"error: {e}"
      return 2
  if args.irPath.isEmpty || args.codePath.isEmpty || !args.hasBase then
    IO.eprintln "usage: x64leaf --ir TEXT --code BIN --base HEX [--map MAP] [--trap-table TBL] [--fn NAME_OR_ID] [--max-steps N] [--linked HANDLER_HEX] [--summary] [--records] [--from ID]"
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
  let cfg : A64Leaf.CheckConfig := { maxBlockSteps := args.maxSteps }
  let mut totalFns : Nat := 0
  let mut leafCand : Nat := 0
  let mut checked : Nat := 0
  let mut accepted : Nat := 0
  let mut refused : Nat := 0
  let mut reasons : List (String × Nat) := []
  for f in [args.fromFn:M.fns.size] do
    if (M.head? f).isNone then continue
    totalFns := totalFns + 1
    if isIrCandidate M f then
      leafCand := leafCand + 1
    match args.fnFilter with
    | some flt =>
      if !matchesFilter hints flt f then continue
    | none => pure ()
    let hint? := hints[f]?
    if !args.records && mf?.isSome && hint?.isNone then continue
    checked := checked + 1
    if args.records then
      if ← emitRecord cfg M hints args.base codeBytes tenv f then
        accepted := accepted + 1
      continue
    let hint := hint?.getD (A64Leaf.FnHint.empty f)
    let c := codeSliceForFn args.base codeBytes hint?
    let name := fnLabel hints f
    match X64Leaf.checkLeafX64 cfg M c hint tenv f with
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
  if args.records then
    return if checked == 0 && args.fromFn == 0 then 2 else 0
  if checked == 0 then
    IO.eprintln "error: no matching functions"
    return 2
  return if refused == 0 then 0 else 1

end X64LeafMain

def main (argv : List String) : IO UInt32 :=
  X64LeafMain.run argv

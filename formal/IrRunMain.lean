import IrText
import IrRun
import IrElide.Turned
import IrGate.House
import IrGate.Worded
open Ir

structure Opts where
  file : String := ""
  args : List String := []
  steps : Nat := 100000000
  fill : Nat := 0
  other : Nat := 0
  nan : Nat := 0
  copies : Bool := false
  avx : Bool := false
  types : Bool := false
  held : Bool := false
  aimed : Bool := false
  housed : Bool := false
  worded : Bool := false
  depth : Nat := 8388608
  files : Bool := false
  env : List String := []
  tables : String := ""

def Opts.parse : List String → Opts → Opts
  | [], o => o
  | "--steps" :: n :: r, o => parse r { o with steps := n.toNat! }
  | "--fill" :: n :: r, o => parse r { o with fill := n.toNat! }
  | "--other" :: n :: r, o => parse r { o with other := n.toNat! }
  | "--nan" :: n :: r, o => parse r { o with nan := n.toNat! }
  | "--copy-calls" :: r, o => parse r { o with copies := true }
  | "--depth" :: n :: r, o => parse r { o with depth := n.toNat! }
  | "--tables" :: n :: r, o => parse r { o with tables := n }
  | "--env" :: e :: r, o => parse r { o with env := o.env ++ [e] }
  | "--files" :: r, o => parse r { o with files := true }
  | "--types" :: r, o => parse r { o with types := true }
  | "--held" :: r, o => parse r { o with held := true }
  | "--aimed" :: r, o => parse r { o with aimed := true }
  | "--housed" :: r, o => parse r { o with housed := true }
  | "--worded" :: r, o => parse r { o with worded := true }
  | "--avx" :: r, o => parse r { o with avx := true }
  | f :: r, o => if o.file == "" then parse r { o with file := f } else { o with args := f :: r }

def mixed (seed a b : Nat) : UInt8 :=
  if seed == 0 then 0 else UInt8.ofNat ((seed * 2654435761 + a * 40503 + b * 2246822519 + a * b) / 8192)

def showWhy : Why → String
  | .text l m => s!"line {l}: {m}"
  | .unsupported m => s!"unsupported: {m}"
  | w => toString (repr w)

def place? (M : Module) (s : Option Nat) : String :=
  match s.bind (M.tab.sites[·]?) with
  | some s => s!"{(String.fromUTF8? ⟨s.file.toArray⟩).getD "?"}:{s.line}:{s.col} in {s.path}"
  | none => "<unknown>:0:0 in <unknown>"

def whereIs (F : Fixed) (M : Module) (s : State) : String :=
  match s.frames with
  | [] => "nowhere"
  | fr :: _ =>
    let path := ((M.head? fr.fn).map (·.path)).getD "?"
    let inst := (M.block? fr.fn fr.blk).bind (·.insts[fr.pos]?)
    match inst with
    | none => s!"at the end of b{fr.blk} of {path}"
    | some i =>
      let vs := i.args.map fun a => toString (repr (opnd F M.tab fr.env a))
      s!"at {repr i.op} {vs} in b{fr.blk}.{fr.pos} of {path}, {place? M i.site}"

def kindName : TrapKind → String
  | .overflow => "Overflow"
  | .bounds => "Bounds"
  | .divByZero => "DivByZero"
  | .assert => "Assert"
  | .outOfMemory => "OutOfMemory"
  | .stackOverflow => "StackOverflow"
  | .unwrap => "Unwrap"
  | .unsupportedCpu => "UnsupportedCpu"
  | .deadlock => "Deadlock"
  | .contract => "Contract"

def linear (o : Opts) (M : Module) (F : Fixed) (R : Chooser) (home : Setting) (watch : State → IO Unit) : IO String := do
  let some m := Do.all (home.mem M.tab) [.map (BitVec.ofNat 64 Linear.base) 65536] | return "no answer: no memory for the heap"
  let mut h : Linear.Memory := { mem := m }
  let mut last := "no answer: no main"
  for f in (M.named "runtime.start.entry_wasm" []).toList ++ M.tab.main.toList do
    let (e, h') ← Linear.enter F M R watch o.steps h f
    h := h'
    match e with
    | .ret v => last := match v with
      | some (.int z) => s!"returned {z}"
      | some v => s!"returned {repr v}"
      | none => "returned"
    | .trap k site => return s!"trap {kindName k} at {place? M site} ({h.steps} steps)"
    | .unreachable =>
      (← IO.getStderr).write ⟨(← Linear.panic F M R h).toArray⟩
      return s!"stopped ({h.steps} steps)"
    | .other w => return s!"{w} ({h.steps} steps)"
  return s!"{last} ({h.steps} steps)"

def main (argv : List String) : IO UInt32 := do
  let o := Opts.parse argv {}
  if o.file == "" then IO.eprintln "irrun [--steps N] [--fill SEED] [--other SEED] [--nan SEED] [--copy-calls] [--depth BYTES] [--avx] [--types] [--held] [--aimed] [--housed] [--worded] [--files] [--env NAME=VALUE] [--tables NAME] TEXT [ARGS..]"; return 2
  let done := fun (r : String) => do IO.eprintln s!"irrun: {r}"; return (0 : UInt32)
  match Read.texts [← IO.FS.readBinFile o.file] with
  | .error w => done s!"unread {showWhy w}"
  | .ok [] => done "unread nothing"
  | .ok (M₀ :: _) =>
    let some M := if o.copies then M₀.copyCalls else some M₀ | done "unread no function that copies"
    if o.tables != "" then
      IO.print (M.tab.dump o.tables)
      return 0
    let wasm := M.tab.target.startsWith "wasm32"
    let some entry := if wasm then M.tab.main else M.named "runtime.start.entry" [] | done "no entry"
    if let some f := M.tooLarge then return ← done s!"no answer: a value of more than {most} parts in {f}"
    let P : Params := { pure := Soft.pure o.nan, trap := Soft.trap, other := fun _ v f i => mixed o.other (v * 64 + f) i }
    let args := (("program" :: o.args).map fun s => s.toUTF8.toList)
    let (home, sp) := Setting.make M.tab M.fns.size P args (o.env.map fun s => s.toUTF8.toList)
    if !home.check M.tab then return ← done "the memory at the start is not laid out as the tables say"
    let F := home.fixed
    let R : Chooser := ⟨stackTop, o.depth, fun n i => mixed o.fill n i⟩
    let host ← Host.new heapBase (UInt8.ofNat o.fill) o.avx o.files
    let flush := do
      let so ← IO.getStdout
      so.write (← host.out.get)
      so.flush
      let se ← IO.getStderr
      se.write (← host.err.get)
      se.flush
    let holding ← IO.mkRef (Holding.new M)
    let turning ← IO.mkRef (Elide.Turning.new M)
    let housing ← IO.mkRef (Gate.Housing.new M)
    let num := numbering M.tab.target
    let plan : Except String Opt.Word.Plan := if !o.worded then .error "" else match Opt.Word.planOf M M with
      | .error w => .error (showWhy w)
      | .ok P => (Gate.Worded.able M P).elim (.ok P) .error
    let stops := match plan with | .ok P => Gate.Wording.stopsOf M P | .error _ => #[]
    let wording ← IO.mkRef (none : Option Gate.Wording)
    let note := fun (s : State) => do
      if o.worded then wording.modify (·.map (·.next s))
      if o.housed then housing.modify (·.next F M s)
      if o.held then holding.modify (·.next F M s)
      if o.aimed then turning.modify (·.next M s)
    let tell := do
      if o.held then
        let h ← holding.get
        for l in h.found do IO.eprintln s!"irrun: changed behind a shared reference: {l}"
        IO.eprintln s!"irrun: held: {h.entries} entered shared references, {h.through} integers read behind one, {h.again} of them again, {h.found.length} changed"
      if o.aimed then
        let h ← turning.get
        for l in h.found do IO.eprintln s!"irrun: entered by an indirect call: {l}"
        IO.eprintln s!"irrun: aimed: {h.turned} indirect calls, {h.found.length} closed functions entered by one"
      if o.housed then
        for l in (← housing.get).told do IO.eprintln s!"irrun: {l}"
      if o.worded then
        let why := match plan with | .ok _ => "no function that stores or reads it was entered" | .error e => e
        for l in ((← wording.get).map (·.told)).getD [Gate.Wording.idle why] do IO.eprintln s!"irrun: {l}"
    let place := fun (s : State) => match plan with | .ok P => Gate.Worded.find F M P (stops.getD · false) s | .error _ => none
    let put := fun (w : Option Word) => match plan, w with
      | .ok P, some w => wording.set (some (Gate.Wording.new F M P num stops w))
      | _, _ => pure ()
    if wasm then
      if plan.toOption.isSome then
        let first ← IO.mkRef (none : Option Word)
        let _ ← linear o M F R home fun s => first.modify (· <|> place s)
        put (← first.get)
      let r ← linear o M F R home note
      tell
      return ← done r
    let some s₀ := Linear.begins F M R 0 entry [.addr (BitVec.ofNat 64 sp)] (home.mem M.tab)
      | done "the entry does not start"
    let t0 ← IO.monoMsNow
    let watch : State → IO (Option String) :=
      if o.held || o.aimed || o.housed || o.worded then fun s => do note s; return if o.types then s.watch M else none
      else if o.types then fun s => return s.watch M
      else fun _ => return none
    if plan.toOption.isSome then
      let first ← IO.mkRef (none : Option Word)
      let still ← Host.new heapBase (UInt8.ofNat o.fill) o.avx o.files
      let _ ← drive num F M R still.answer (fun s => do
        let w := place s
        first.set w
        return w.map fun _ => "") s₀ o.steps 0 s₀ ⟨[], .here s₀⟩
      put (← first.get)
    note s₀
    let answer := fun (o₁ : Ask) (as : List Val) (m : Mem) => do
      let r ← host.answer o₁ as m
      if o.housed then if let some a := r then housing.modify (·.answered M o₁ as m a)
      return r
    let r ← drive num F M R answer watch s₀ o.steps 0 s₀ ⟨[], .here s₀⟩
    let t1 ← IO.monoMsNow
    tell
    let tail := fun (n : Nat) => s!"({n} steps, {t1 - t0} ms)"
    match r with
    | .ended (.ret _ _) _ n _ => flush; done s!"returned {tail n}"
    | .ended (.trap k s _) l n _ =>
      let entered := (l.frames.head?.bind (callee? F M)).bind fun f => (M.head? f).bind (·.site)
      flush; done s!"trap {kindName k} at {place? M (if k == .stackOverflow then s <|> entered else s)} {tail n}"
    | .ended (.wrong w) l n _ => flush; done s!"wrong {repr w} {whereIs F M l} {tail n}"
    | .asked o as _ n _ =>
      flush
      let nr := ((Linux.numbered (numbering M.tab.target) o as).getD 0 (.int 0)).toInt
      if Linux.isCall (match o with | .sys o => o | _ => .cpuid) && (nr == 231 || nr == 60) then
        done s!"exit {(as.getD 1 (.int 0)).toInt % 256} {tail n}"
      else done s!"no answer: {← host.note.get} {tail n}"
    | .outOfRules o _ n => flush; done s!"the host broke the rules at {repr o} {tail n}"
    | .limit fs => flush; done s!"limit {fs.take 6 |>.filterMap (M.head? ·) |>.map (·.path)} {tail o.steps}"
    | .noChoice n => flush; done s!"no choice {tail n}"
    | .seen e n => flush; done s!"types {e} {tail n}"

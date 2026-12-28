import IrGate.Stages
import IrText.Face
import IrRun
set_option autoImplicit false

namespace Ir.Gate

open Ir.Face

structure Shown where
  events : List String
  ended : String
  left : List (Option UInt8)

inductive Seen | same | differs (what : String) | unclear (what : String)

def lastWord (s : String) : String := (s.splitOn ".").getLastD ""

def valFace : Nat → Val → String
  | 0, _ => ".."
  | n + 1, v => match v with
    | .int z => toString z
    | .bool b => toString b
    | .addr a => s!"address {a.toNat}"
    | .fat a n => s!"address {a.toNat} length {n.toNat}"
    | .code f _ => s!"function {f.toNat}"
    | .bits bs => s!"bytes {bs.map (·.toNat)}"
    | .agg vs => "(" ++ commas (vs.map (valFace n)) ++ ")"
    | .enm t vs => s!"variant {t}(" ++ commas (vs.map (valFace n)) ++ ")"

def shownOp (M : Module) : Ask → String
  | .extern f => pathOf M f
  | .sys o => lastWord (toString (repr o))

def trapText (M : Module) (k : TrapKind) (s : Option Nat) : String :=
  let at_ := (s.bind (M.tab.sites[·]?)).elim "" fun s => s!" at {s.line}:{s.col} of {s.path}"
  s!"traps with {lastWord (toString (repr k))}{at_}"

def drives (F : Fixed) (M : Module) (R : Chooser) (watched : List (Word × Nat)) : Nat → Nat → State → List String → Shown
  | 0, _, _, ev => ⟨ev.reverse, "no end", []⟩
  | n + 1, k, s, ev =>
    let left := fun (m : Mem) => watched.flatMap fun w => m.cells w.1 w.2
    match step F M (R.choice F M k s) s with
    | .next s => drives F M R watched n (k + 1) s ev
    | .noChoice => ⟨ev.reverse, "no choice", []⟩
    | .ask (.sys .wasmUnreachable) _ _ => ⟨ev.reverse, "does not return", left s.mem⟩
    | .ask (.sys .eretTrap) as _ =>
      let e := s!"{shownOp M (.sys .eretTrap)}({commas (as.map (valFace 4))})"
      ⟨(e :: ev).reverse, "does not return", left s.mem⟩
    | .ask (.sys .brkImm) as _ =>
      let e := s!"{shownOp M (.sys .brkImm)}({commas (as.map (valFace 4))})"
      ⟨(e :: ev).reverse, "does not return", left s.mem⟩
    | .ask (.sys .threadExit) as _ =>
      let e := s!"{shownOp M (.sys .threadExit)}({commas (as.map (valFace 4))})"
      ⟨(e :: ev).reverse, "does not return", left s.mem⟩
    | .ask o as next =>
      let a := ev.length + 1
      let e := s!"{shownOp M o}({commas (as.map (valFace 4))})"
      drives F M R watched n (k + 1) (next (bytes 8 a) s.mem) (e :: ev)
    | .fin (.ret v m) => ⟨ev.reverse, "returns " ++ v.elim "nothing" (valFace 4), left m⟩
    | .fin (.trap t s m) => ⟨ev.reverse, trapText M t s, left m⟩
    | .fin (.wrong w) => ⟨ev.reverse, s!"goes wrong, {lastWord (toString (repr w))}", []⟩

def firstField (T : Types) : Nat → Ty → Ty
  | 0, t => t
  | n + 1, t => match T.key t with
    | .array u _ | .slice u _ => firstField T n u
    | .adt _ _ => match T.shape t with | .struct (u :: _) => firstField T n u | _ => t
    | .tuple (u :: _) => firstField T n u
    | _ => t

def listOf (s : String) : Option (List Int) :=
  let inner := ((s.drop 1).dropEnd 1).toString
  if inner == "" then some [] else
  match inner.splitOn "*" with
  | [v, n] => do some (List.replicate (← n.toNat?) (← v.toInt?))
  | _ => (inner.splitOn ",").mapM (·.toInt?)

def hexOf (s : String) : Option Nat :=
  s.toList.foldlM (fun n c =>
    let d := "0123456789abcdef".toList.idxOf c
    if d < 16 then some (16 * n + d) else none) 0

def little (n : Nat) (z : Int) : List UInt8 := bytes n (z % 2 ^ (8 * n)).toNat

structure Given where
  vals : List Val := []
  pieces : List Piece := []

def Given.add (g : Given) (v : Val) (ps : List Piece := []) : Given := ⟨g.vals ++ [v], g.pieces ++ ps⟩

def given (T : Types) (g : Given) (t : Ty) (s : String) : Option Given :=
  if s.startsWith "[" then
    (listOf s).bind fun zs =>
      let base : Word := BitVec.ofNat 64 (heapBase + 65536 * (g.pieces.length + 1))
      let data := fun (u : Ty) => zs.flatMap (little (T.lay (firstField T 8 u)).size)
      match T.key t with
      | .ref _ u | .ptr _ u => match T.key u with
        | .slice e _ => some (g.add (Val.fat base (BitVec.ofNat 64 ((data u).length / max 1 (T.lay e).size))) [⟨base, .heap, data u⟩])
        | _ => some (g.add (Val.addr base) [⟨base, .heap, data u⟩])
      | .array _ _ => some (g.add (Val.agg (zs.map Val.int)))
      | _ => none
  else if s.startsWith "0x" then (hexOf (s.drop 2).toString).map fun n => g.add (Val.bits (bytes (T.lay t).size n))
  else s.toInt?.map fun z => g.add ((T.key t).val z)

def givens (T : Types) : List Ty → List String → Given → Option Given
  | [], [], g => some g
  | t :: ts, s :: ss, g => (given T g t s).bind (givens T ts ss)
  | _, _, _ => none

def Mem.adding (m : Mem) (p : Piece) : Mem :=
  if p.data.isEmpty then m else (m.open [⟨p.base, p.data.length, p.kind⟩]).write p.base (p.data.map some)

def params : Params := { pure := Soft.pure 0, trap := Soft.trap, other := fun _ _ _ _ => 0 }

def runs (M : Module) (f : FnId) (g : Given) (steps : Nat := 20000) : Shown :=
  let (home, _) := Setting.make M.tab M.fns.size params [] []
  let F := home.fixed
  let m := g.pieces.foldl Mem.adding (home.mem M.tab)
  let R : Chooser := ⟨stackTop, 8388608, fun _ _ => 0⟩
  let first := R.choice F M 0 ⟨[], m⟩
  let slots := (M.block? f 0).elim [] fun b => stackSpots (slotLays M.tab.types b) stackTop
  match start M { first with slots := slots } f g.vals m with
  | none => ⟨[], "does not start", []⟩
  | some s => drives F M R (g.pieces.map fun p => (p.base, p.data.length)) steps 0 s []

def covers : List (Option UInt8) → List (Option UInt8) → Bool
  | [], [] => true
  | a :: as, b :: bs => (a.isNone || a == b) && covers as bs
  | _, _ => false

def compared (a b : Shown) : Seen :=
  if a.ended.startsWith "goes wrong" || a.ended == "does not start" || a.ended == "no choice" then
    .unclear s!"the input {a.ended}"
  else if a.events.isPrefixOf b.events && a.ended == "no end" && b.ended == "no end" then .same
  else if a.events != b.events then .differs s!"input asks {a.events}, output asks {b.events}"
  else if a.ended != b.ended then .differs s!"input {a.ended}, output {b.ended}"
  else if !covers a.left b.left then .differs "the memory at the end"
  else .same

structure Fault where
  name : String
  args : List (List String)
  hidden : Bool
  what : String

def fields (l : String) (c : String) : List String := (l.splitOn c).map fun s => s.trimAscii.toString

def Fault.read (l : String) : Option Fault :=
  match fields l "|" with
  | [n, a, h, w] => some ⟨n, (fields a ";").map fun s => (s.splitOn " ").filter fun x => x != "" && x != "none", h != "-", w⟩
  | _ => none

def tried (A B : Module) (f : FnId) (args : List (List String)) : Except String (List Seen) := do
  let some h := A.head? f | .error "the input lacks the function"
  args.mapM fun as => match givens A.tab.types h.params as {} with
    | none => .error s!"arguments that do not fit: {as}"
    | some g => .ok (compared (runs A f g) (runs B f g))

def differing (l : List Seen) : Option String := l.findSome? fun | .differs w => some w | _ => none
def unclear (l : List Seen) : Option String := l.findSome? fun | .unclear w => some w | _ => none

structure Verdict where
  lines : List String := []
  faults : List String := []
  opens : List String := []
  waits : List String := []

def Verdict.note (v : Verdict) (l : String) : Verdict := { v with lines := v.lines ++ [l] }
def Verdict.fail (v : Verdict) (l : String) : Verdict := { v with faults := v.faults ++ [l] }


def Stage.waits (s : Stage) (A B : Module) (f : FnId) : Bool :=
  match s.check A B f with | .error w => saying nothing w == saying nothing noChecker | .ok _ => false

def Fault.judge (s : Stage) (A B : Module) (known : List String) (v : Verdict) (x : Fault) : Verdict :=
  let key := s!"{s.name} {x.name}"
  match A.named ("bad." ++ x.name) [], A.named ("good." ++ x.name) [] with
  | some bad, some good =>
    let v := match tried A B bad x.args with
      | .error w => v.fail s!"{key}: {w}"
      | .ok l => match unclear l, differing l with
        | some w, _ => v.fail s!"{key}: {w}"
        | _, some w => if x.hidden then v.fail s!"{key}: running shows it after all: {w}" else v.note s!"{key}: {w}"
        | _, none => if x.hidden then v.note s!"{key}: not seen by running" else v.fail s!"{key}: running shows no difference"
    let v := match tried A B good x.args with
      | .error w => v.fail s!"{key}, twin: {w}"
      | .ok l => match unclear l, differing l with
        | some w, _ | none, some w => v.fail s!"{key}, twin: {w}"
        | none, none => v
    if Stage.waits s A B bad then { v with waits := v.waits ++ [key] } else
    let v := match s.check A B bad with
      | .ok _ => v.fail s!"{key}: ACCEPTED, but {x.what}"
      | .error w => v.note s!"{key}: refused, {kindOf w}, {saying A w}"
    match s.check A B good, known.contains key with
    | .ok _, false => v
    | .ok _, true => v.fail s!"{key}: the twin is accepted, take it off the list of open twins"
    | .error w, true => { v with opens := v.opens ++ [s!"{key}: {kindOf w}, {saying A w}"] }
    | .error w, false => v.fail s!"{key}: the function without the fault is refused, {kindOf w}, {saying A w}"
  | _, _ => v.fail s!"{key}: the text lacks bad.{x.name} or good.{x.name}"

def strays (A : Module) (xs : List Fault) : List String :=
  (List.range A.fns.size).filterMap fun f =>
    let p := pathOf A f
    let n := (p.splitOn ".").getD 1 ""
    if (p.startsWith "bad." || p.startsWith "good.") && !xs.any (·.name == n) then some p else none

def planted (s : Stage) (texts : List ByteArray) (list : String) (known : List String) : Verdict :=
  match Read.texts texts with
  | .ok [A, B] =>
    match sick wellCheck [A, B] with
    | some w => ({} : Verdict).fail s!"{s.name}: {kindOf w}, {saying A w}"
    | none =>
      let rows := (list.splitOn "\n").filter (· != "")
      let xs := rows.filterMap Fault.read
      let v : Verdict := if xs.length == rows.length && !xs.isEmpty then {} else ({} : Verdict).fail s!"{s.name}: a line that is no fault, or none"
      let v := (strays A xs).foldl (fun v p => v.fail s!"{s.name}: {p} is on no line of the list") v
      xs.foldl (Fault.judge s A B known) v
  | .ok _ => ({} : Verdict).fail s!"{s.name}: not two texts"
  | .error w => ({} : Verdict).fail s!"{s.name}: {kindOf w}, {match w with | .text l m => s!"line {l}: {m}" | .unsupported m => m | _ => "?"}"

def typeNamed (s d : String) : String :=
  ((s.splitOn "\n").findSome? fun l => match l.splitOn " " with
    | "type" :: t :: rest => if " ".intercalate rest == d then some t else none
    | _ => none).getD "t0"

def onWasm (t : ByteArray) : ByteArray :=
  let s := (String.fromUTF8? t).getD ""
  let s := s.replace "\"x86_64-linux-v2\"" "\"wasm32+simd128\""
  let i := typeNamed s "int s size"
  let u := typeNamed s "int u size"
  let r := (s.replace s!"intrinsic.syscall0 {i} " s!"call {i} @900 ").replace s!"intrinsic.syscall1 {i} " s!"call {i} @901 "
  if s == r then s.toUTF8
  else (r ++ s!"fn @900 host.ask0({u}) -> {i} symbol \"ask0\"\nfn @901 host.ask1({u}, {u}) -> {i} symbol \"ask1\"\n").toUTF8

end Ir.Gate

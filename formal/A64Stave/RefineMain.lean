import A64Stave.Corpus
import A64Stave.RefineCmd

set_option autoImplicit false

open A64Run A64Run.Plan A64Run.Emit A64Run.Print

namespace A64Stave.RefineMain

def leanName (n : String) : String := "old_" ++ Corpus.irName n

def rename (i : Corpus.Item) : Done := { i.d with name := leanName i.d.name }

def irPath (pkg n : String) : String := s!"Ir.Code.{pkg}.at.{Ir.Extract.identPath n}"

def irOpts (pkg : String) : Ir.Extract.Options := .pkg "Ir.Code" pkg [.checked]

def irText (pkg : String) (M : Ir.Module) (ns : List String) : Except String String := do
  let t ← Ir.Extract.writeWith (irOpts pkg) (← Ir.Extract.extractWith (irOpts pkg) M ns)
  return "\n".intercalate ((t.splitOn "\n").filter fun l => !l.startsWith "import ")

structure Shape where
  args : List View
  ret : View
  loops : List Nat

def targets : Ir.Term → List Nat
  | .br t => [t.blk]
  | .cbr _ t f => [t.blk, f.blk]
  | .switch _ cs d => d.blk :: cs.map (·.2.blk)
  | _ => []

def reach (bs : List Ir.Block) : Nat → List Nat → List Nat → List Nat
  | 0, done, _ => done
  | _, done, [] => done
  | n + 1, done, b :: rest =>
    if done.contains b then reach bs n done rest else reach bs n (b :: done) ((match bs[b]? with | some x => targets x.term | none => []) ++ rest)

def loopHeads (bs : List Ir.Block) : List Nat :=
  let steps := bs.foldl (fun n b => n + 1 + (targets b.term).length) 1
  (bs.zipIdx.flatMap fun (b, i) => (targets b.term).filter fun h => h ≤ i && (reach bs steps [] [h]).contains i).eraseDups

def shapeOf (M : Ir.Module) (n : String) : Except String Shape := do
  let some f := Corpus.idOf M n | .error s!"{n} is not in the IR"
  let some x := M.fn? f | .error s!"{n} is not in the IR"
  let some bs := x.body | .error s!"{n} has no body"
  let view (t : Ir.Ty) : Except String View := match View.ofKey (M.tab.types.key t) with
    | some v => .ok v
    | none => .error s!"{n} has a type other than u32, u64, usize, i32, i64"
  let args ← x.head.params.mapM view
  let some rt := x.head.ret | .error s!"{n} has no result"
  if bs.any fun b => b.insts.any fun i => match i.op with | .slot => true | _ => false then .error s!"{n} has a stack slot"
  return ⟨args, ← view rt, loopHeads bs.toList⟩

def section_ (all : List Corpus.Item) (i : Corpus.Item) : String :=
  let d := rename i
  let cs := i.callees.filterMap fun c => (all.find? (·.d.name == c)).map rename
  s!"section {d.name}\n\n" ++ emitFn cs d.name d.lifted ++ s!"end {d.name}\n\n"

def stub (pkg clean : String) (s : Shape) (i : Corpus.Item) : String :=
  let d := rename i
  let ps := fnParams d
  let args := String.join ((ps.zip s.args).map fun (p, v) => s!" ({p.1} : {v.name})")
  s!"refine_port {d.name} := {irPath pkg clean}{args} : {s.ret.name} by\n  {if d.total then s!"refine_total\n  refine_start {s.loops} 10\n  refine_cases h <;> words_done [{d.name}]" else "refine_ends"}\n\n#print axioms {d.name}.port_joined\n"

end A64Stave.RefineMain

open A64Stave A64Stave.RefineMain in
def main (argv : List String) : IO UInt32 := do
  let (code, argv) := match argv with
    | "--port" :: m :: r => (some m, r)
    | _ => (none, argv)
  let pkg :: irFile :: req :: want := argv | IO.eprintln "usage: a64refine [--port MODULE] PACKAGE IRTEXT REQUEST SYMBOL=IRNAME.."; return 2
  let lines := (← IO.FS.lines req).toList
  let items := Corpus.liftAll lines
  let .ok [(_, M)] := Ir.Read.numbered [← IO.FS.readBinFile irFile] | IO.eprintln "the IR text was not read as one module"; return 2
  let good := items.filterMap fun (_, r) => match r with
    | .ok i => if (Corpus.early i).isNone then some i else none
    | .error _ => none
  let real := good.foldl (fun fs i => if needsF i.d.lifted.u i.d.lifted.bodies || i.callees.any fs.contains then i.d.name :: fs else fs) []
  let mut out := ""
  let mut stubs := ""
  let mut names : List String := []
  let mut done : List String := []
  let mut bad := 0
  for w in want do
    let (sym, clean) := match w.splitOn "=" with
      | [a, b] => (a, b)
      | _ => (w, s!"ops.{w}")
    let why := match items.find? (·.1 == sym) with
      | some (_, .ok i) => (Corpus.early i).getD ""
      | some (_, .error e) => if e == "callee" then "the lifter refuses a callee" else "the lifter refuses it, a64lift names the instruction"
      | none => "not in the request"
    match good.find? (·.d.name == sym), shapeOf M clean with
    | none, _ => bad := bad + 1; IO.eprintln s!"{sym} refused: {why}"
    | _, .error e => bad := bad + 1; IO.eprintln s!"{sym} refused: {e}"
    | some i, .ok s =>
      if real.contains sym then
        bad := bad + 1; IO.eprintln s!"{sym} refused: float operations in it or in a function it calls; they are for chain.py, a proof against your own Stave text takes integers only"
      else if s.args.map View.width != i.d.lifted.u.sig.args || s.ret.width != i.d.lifted.u.sig.ret then
        bad := bad + 1; IO.eprintln s!"{sym} refused: other widths of arguments or result"
      else
        names := names ++ [clean]
        for g in good do
          if (g.d.name == sym || i.callees.contains g.d.name) && !done.contains g.d.name then
            done := g.d.name :: done
            out := out ++ section_ good g
        stubs := stubs ++ stub pkg clean s i ++ "\n"
        IO.eprintln s!"{sym} written, loop heads {s.loops}"
  if names.isEmpty then return 1
  let opening := "open A64 A64Run\nset_option linter.unusedVariables false\n\n"
  if let some m := code then
    IO.print (s!"import {m}\n\nset_option autoImplicit false\nset_option maxRecDepth 10000\n\n" ++ opening ++ "open A64Stave (U I Gives)\n\n" ++ stubs.trimAsciiEnd.toString ++ "\n")
    return if bad == 0 then 0 else 1
  match irText pkg M names with
  | .error w => IO.eprintln s!"the IR was not written: {w}"; return 2
  | .ok t => IO.print s!"import A64Stave.RefineCmd\nimport IrCode.Text\n\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n{t}\n"
  IO.print (opening ++ out.trimAsciiEnd.toString ++ "\n")
  return if bad == 0 then 0 else 1

import IrText.Texts
import Wasm.Load
import WasmLeaf

set_option autoImplicit false

namespace WasmLeafMain

open Ir (FnId)
open WasmLeaf WasmLeaf.Pair

def fuel : Nat := 4000

structure Row where
  f : FnId
  w : Nat
  path : String
  bytes : Nat
  size : Nat
  callees : List FnId
  verdict : Except String (List FnId)
  closed : Bool

def Row.accepted (r : Row) : Bool := match r.verdict with | .ok _ => true | .error _ => false

def isAt (M : Ir.Module) (path : String) (f : FnId) : Bool := (M.head? f).any (·.path == path)

def wayOf (gs : Array Guess) (f : FnId) : Way := (gs.getD f {}).way

def short (s : String) : String := ((s.splitOn " | ").head?).getD s

def why (F : Found) (M : Ir.Module) (f : FnId) : String :=
  if (F.prog.fn f).isNone then "not in the wasm"
  else match Path.sitesIn F.prog M fuel f with
    | .ok _ => "the check says no"
    | .error e =>
      let far := match leafSites F.prog M f F.prog.lo false with
        | .ok _ => leafWhy F.prog M f F.prog.lo false
        | .error e => e
      if far == "calls" then short e else short e ++ "; alone: " ++ short far

def said (w : Ir.Why) : String := match w with
  | .text l m => s!"line {l}: {m}"
  | .unsupported m => m
  | _ => toString (repr w)

def oneLine (s : String) : String := String.ofList (s.toList.map fun c => if c == '\n' || c == '\t' then ' ' else c)

def rowsOf (M : Ir.Module) (N : Wasm.Module) (F : Found) (only : Option String) (t : Table) (shut : Array Bool) : Array Row := Id.run do
  let first := N.imports.size
  let mut out : Array Row := #[]
  for w in [first:first + N.code.size] do
    if let .body f := F.pairs.roles.getD w (.lost "") then
      let path := ((M.head? f).map (·.path)).getD "?"
      if only.any (· != path) then continue
      let b := N.code.getD (w - first) ⟨[], #[]⟩
      out := out.push {
        f := f, w := w, path := path, bytes := (Wasm.Writer.body b).length, size := b.code.size,
        callees := (fnsOf M f).eraseDups, closed := shut.getD f false,
        verdict := match t.getD f (.error "not in the table") with | .ok gs => .ok gs | .error _ => .error (why F M f) }
  return out

def exportFault (P : Prog) (M : Ir.Module) : Option String :=
  if exportsOk P M then none
  else match P.mod.exports.find? fun x => !exportFits M x with
    | some x => some s!"{textOf x.name} is no export that the IR has"
    | none => match (entries M).find? fun x => !wired P M x with
      | some x => some (match P.mod.exported x.1 with
        | some u => s!"{textOf x.1} leads to function {u}, which is not a call of its function"
        | none => s!"{textOf x.1} is missing")
      | none => some "the memory is missing"

def parts (M : Ir.Module) (N : Wasm.Module) (F : Found) (c : Option Closed) : List (String × Option String) :=
  let P := F.prog
  let data := match dataFault P M.tab with
    | some e => some (oneLine (toString (repr e)))
    | none => if dataOk P M.tab then none else some "the check says no and the search finds no reason"
  let slots := if slotsOk P M.fns.size (reachesFn N F.pairs.fn) && decide (N.tableSize ≤ 2 ^ 32) then none else some "a slot of the table does not lead to its function"
  let loose := (List.range N.tableSize).filter fun k => k != 0 && !(List.range M.fns.size).any fun f => P.slots f == some k
  let lost := (List.range F.pairs.roles.size).findSome? fun w => match F.pairs.roles.getD w (.lost "") with
    | .lost why => some s!"function {w}: {why}"
    | _ => none
  [("data", data),
   ("stack pointer", if stackOk P then none else some "the first global is not the stack pointer at the start of the data"),
   ("table", slots.or (loose.head?.map fun k => s!"slot {k} has no function of the IR, or its function has two slots")),
   ("handler", if P.handler.isNone then some s!"no {handlerPath}"
     else if c.all (handlerOk P M) then none else some s!"{handlerPath} is not closed"),
   ("exports", exportFault P M),
   ("names", lost),
   ("imports", if N.imports.isEmpty then none else some s!"{N.imports.size} imports"),
   ("vectors", if scalarOnly N then none else some "an instruction on v128")]

def around (F : Found) (M : Ir.Module) (g : FnId) (u : Nat) : Option Tail := tails.find? fun e => outer F.prog M g u e

inductive Help | open (g : FnId) | bad (why : String)

def helper (F : Found) (M : Ir.Module) (w : Nat) : Role → Option (String × Help)
  | .export p =>
    let g? := (named M p).filter fun g => (around F M g w).isSome
    some (p ++ "#export", (g?.map Help.open).getD (.bad "not a call of its function"))
  | .thunk p =>
    let g? := (List.range M.fns.size).find? fun g => (M.head? g).any (·.path == p) && (F.prog.fn g).any fun v => thunk F.prog v w
    some (p ++ "#thunk", (g?.map Help.open).getD (.bad "not a call of its function"))
  | .helper n =>
    let g? := if n == "_start" then M.tab.main.filter fun g => (around F M g w).isSome else none
    some (n, (g?.map Help.open).getD (.bad (if n == "_start" then "not a call of main" else "no check for it")))
  | _ => none

def program (F : Found) (M : Ir.Module) (c : Closed) : Option String :=
  if wholeOk F.prog M F.pairs.fn c then none
  else match M.tab.main with
    | none => some "no main"
    | some g => if !(c.shut.getD g false) then some "main is not closed"
      else match (entries M).find? fun x => !(c.shut.getD x.2 false) with
        | some x => some s!"{textOf x.1} is not closed"
        | none => some "a part of the module is refused"

def share (a n : Nat) : String := if n = 0 then "-" else s!"{a * 1000 / n / 10}.{a * 1000 / n % 10}%"

structure Args where
  records : Bool := false
  summary : Bool := false
  only : Option String := none
  rest : List String := []

def ask : List String → Except String Args
  | "--records" :: l => (ask l).map ({ · with records := true })
  | "--summary" :: l => (ask l).map ({ · with summary := true })
  | "--fn" :: p :: l => (ask l).map ({ · with only := some p })
  | w :: l => if w.startsWith "--" then .error s!"unknown flag {w}, or its value is missing" else (ask l).map fun a => { a with rest := w :: a.rest }
  | [] => .ok {}

def run (args : Args) (ir wasm : String) : IO UInt32 := do
  let M ← match Ir.Read.texts [← IO.FS.readBinFile ir] with
    | .ok [M] => pure M
    | .ok _ => IO.eprintln "wasmleaf: the IR file holds no module"; return 2
    | .error w => IO.eprintln s!"wasmleaf: {ir}: {said w}"; return 2
  let N ← match Wasm.Module.load (← IO.FS.readBinFile wasm) with
    | .ok N => pure N
    | .error e => IO.eprintln s!"wasmleaf: {wasm}: byte {e.place}: {e.why}"; return 2
  if M.tab.target != "wasm32" then
    IO.eprintln s!"wasmleaf: the IR is for {M.tab.target}, not for wasm32"
    return 2
  let bare := find M N (fun _ _ => none) (nanOf N) (2 ^ 32)
  let gs := (Array.range M.fns.size).map fun f => if args.only.all (isAt M · f) then guess bare.prog M fuel f else {}
  let mut fns := Array.replicate (N.imports.size + N.code.size) 0
  for f in [0:M.fns.size] do
    if let some w := bare.prog.fn f then fns := fns.setIfInBounds w f
  let F := find M N (.of bare.prog gs fns) (nanOf N) (2 ^ 32)
  let table := (joined (wayOf gs) F.prog M fuel).table M.fns.size
  let c := table.closed
  let ps := parts M N F (if args.only.isNone then some c else none)
  let shut := if groundOk F.prog M F.pairs.fn then c.shut else #[]
  let rows := rowsOf M N F args.only table shut
  let help := (List.range F.pairs.roles.size).filterMap fun w => helper F M w (F.pairs.roles.getD w (.lost ""))
  let run := program F M c
  let out ← IO.getStdout
  for (what, bad) in ps do
    match bad with
    | some e => out.putStrLn (if args.records then s!"module\t{what}\trefused\t{oneLine e}" else s!"refused {what}: {e}")
    | none => if args.records then out.putStrLn s!"module\t{what}\taccepted\t"
              else unless args.summary do out.putStrLn s!"accepted {what}"
  if args.records then
    for p in pieces F.prog M.tab do
      out.putStrLn s!"piece\t{(toString (repr p.kind)).replace "Ir.Kind." ""}\t{p.base.toNat}\t{p.data.length}"
    for w in [0:F.pairs.roles.size] do
      for pc in [0:((N.body? w).map (·.code.size)).getD 0] do
        if let some q := F.prog.asks w pc then out.putStrLn s!"ask\t{w}\t{pc}\t{oneLine (toString (repr q))}"
  for r in rows do
    let (word, why) := match r.verdict with | .ok _ => ("accepted", "") | .error e => ("refused", oneLine e)
    if args.records then
      out.putStrLn ("\t".intercalate ["fn", toString r.f, toString r.w, r.path, toString r.bytes, toString r.size,
        toString r.callees.length, word, if r.closed then "closed" else "open", why])
    else unless args.summary do
      out.putStrLn s!"{word} {r.path} (@{r.f}, wasm {r.w}, {r.bytes} bytes){if why.isEmpty then "" else ": " ++ why}"
  for (n, h) in help do
    let (word, why) := match h with | .open g => ("accepted", if shut.getD g false then "closed" else "open") | .bad e => ("refused", e)
    if args.records then out.putStrLn s!"helper\t{n}\t{word}\t{why}"
    else unless args.summary && word == "accepted" do out.putStrLn s!"{word} {n}: {why}"
  let ok := rows.filter Row.accepted
  let closed := rows.filter (·.closed)
  let weight := fun (rs : Array Row) => rs.foldl (fun n r => n + r.bytes) 0
  let badHelp := (help.filter fun x => match x.2 with | .bad _ => true | _ => false).length
  let refusedParts := (ps.filter (·.2.isSome)).length
  unless args.records do
    if args.summary then
      let mut why : Std.TreeMap String Nat := ∅
      for r in rows do
        if let .error e := r.verdict then why := why.insert (oneLine e) (why.getD (oneLine e) 0 + 1)
      for (e, n) in why.toList.mergeSort (fun a b => a.2 ≥ b.2) do out.putStrLn s!"{n} refused: {e}"
    out.putStrLn s!"functions {rows.size} accepted {ok.size} refused {rows.size - ok.size}{if args.only.isSome then "" else s!" closed {closed.size} ({share closed.size rows.size})"}"
    out.putStrLn s!"bytes {weight rows} accepted {weight ok} closed {weight closed} ({share (weight closed) (weight rows)})"
    out.putStrLn s!"helpers {help.length} accepted {help.length - badHelp} refused {badHelp}"
    if args.only.isNone then
      out.putStrLn (match run with | none => "program accepted: each export keeps the statement from a fresh start on" | some e => s!"program refused: {e}")
  out.flush
  return if ok.size > 0 && ok.size = rows.size && refusedParts = 0 && badHelp = 0 && (args.only.isSome || run.isNone) then 0 else 1

end WasmLeafMain

def main (args : List String) : IO UInt32 := do
  match WasmLeafMain.ask args with
  | .error e => IO.eprintln s!"wasmleaf: {e}"; return 2
  | .ok a => match a.rest with
    | [ir, wasm] => WasmLeafMain.run a ir wasm
    | _ => IO.eprintln "usage: wasmleaf [--records | --summary] [--fn PATH] IR WASM"; return 2

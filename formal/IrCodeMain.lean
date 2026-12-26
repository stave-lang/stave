import IrCode.Write
import IrCode.Verdict
open Ir

def said : Why → String
  | .text l m => s!"line {l}: {m}"
  | .unsupported m => s!"unsupported: {m}"
  | _ => "refused"

def fresh (file : String) (names : List String) (name : String := "wcheck") : IO (Except String String) := do
  match Read.numbered [← IO.FS.readBinFile file] with
  | .error w => return .error (said w)
  | .ok xs => match xs with
    | [(_, M)] => return do Extract.write (← Extract.extract M (if names.isEmpty then Extract.roots else names)) name
    | _ => return .error "not one text"

def usage : String := "ircode [--module NAME] TEXT [NAMES..] | --compare TEXT FILE | --verdicts NUMBERS WITNESSES"

def isName (s : String) : Bool :=
  match s.toList with
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun c => c.isAlphanum || c == '_'
  | [] => false

def main : List String → IO UInt32
  | ["--compare", text, tracked] => do
    match ← fresh text [] with
    | .error e => IO.eprintln s!"ircode: {e}"; return 1
    | .ok s =>
      let old ← IO.FS.readFile tracked
      match Extract.firstOther (old.splitOn "\n") (s.splitOn "\n") with
      | none => IO.println s!"equal: {tracked}"; return 0
      | some (k, a, b) =>
        IO.println s!"different: {tracked}, line {k}\n  tracked: {a}\n  now:     {b}"
        return 1
  | ["--verdicts", numbers, witnesses] => do
    let out ← IO.getStdout
    for s in Code.Verdict.verdicts (← IO.FS.readBinFile numbers) (← IO.FS.readBinFile witnesses) do out.putStrLn s
    return 0
  | "--module" :: name :: text :: names => do
    if !isName name || text.startsWith "--" then IO.eprintln usage; return 2
    match ← fresh text names name with
    | .error e => IO.eprintln s!"ircode: {e}"; return 1
    | .ok s => IO.print s; return 0
  | text :: names => do
    if text.startsWith "--" then IO.eprintln usage; return 2
    match ← fresh text names with
    | .error e => IO.eprintln s!"ircode: {e}"; return 1
    | .ok s => IO.print s; return 0
  | [] => do IO.eprintln usage; return 2

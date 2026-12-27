import IrCode.Write
open Ir

private def said : Why → String
  | .text l m => s!"line {l}: {m}"
  | .unsupported m => s!"unsupported: {m}"
  | _ => "refused"

private structure Config where
  text : Option String := none
  fns : List String := []
  out : Option String := none
  ns : String := "StavePkg"
  name : String := "pkg"
  levels : List Level := [.checked]

private def parseLevel : String → Option (List Level)
  | "any" => some [.lowered, .checked, .opt]
  | "lowered" => some [.lowered]
  | "checked" => some [.checked]
  | "opt" => some [.opt]
  | _ => none

private def usage : String :=
  "usage: irlean TEXT --fn NAMES -o FILE [--ns NAMESPACE] [--name IDENT] [--level any|lowered|checked|opt]"

private def parseArgs : List String → Config → Except String Config
  | [], cfg => do
    if cfg.text.isNone then throw "missing TEXT"
    if cfg.fns.isEmpty then throw "missing --fn"
    if cfg.out.isNone then throw "missing -o"
    return cfg
  | "--fn" :: raw :: rest, cfg => do
    let parts := raw.splitOn ","
    if raw.isEmpty || parts.any (·.isEmpty) then throw "empty function name in --fn"
    parseArgs rest { cfg with fns := cfg.fns ++ parts }
  | "--fn" :: [], _ => throw "missing value for --fn"
  | "-o" :: path :: rest, cfg => do
    if path.isEmpty then throw "empty path for -o"
    if cfg.out.isSome then throw "duplicate -o"
    parseArgs rest { cfg with out := some path }
  | "-o" :: [], _ => throw "missing value for -o"
  | "--ns" :: ns :: rest, cfg => do
    if ns.isEmpty then throw "empty value for --ns"
    parseArgs rest { cfg with ns := ns }
  | "--ns" :: [], _ => throw "missing value for --ns"
  | "--name" :: nm :: rest, cfg => do
    if nm.isEmpty then throw "empty value for --name"
    parseArgs rest { cfg with name := nm }
  | "--name" :: [], _ => throw "missing value for --name"
  | "--level" :: lv :: rest, cfg => do
    match parseLevel lv with
    | some ls => parseArgs rest { cfg with levels := ls }
    | none => throw s!"invalid level: {lv}"
  | "--level" :: [], _ => throw "missing value for --level"
  | arg :: rest, cfg => do
    if arg.startsWith "-" then throw s!"unknown option: {arg}"
    if cfg.text.isSome then throw s!"unexpected argument: {arg}"
    parseArgs rest { cfg with text := some arg }

private def run (cfg : Config) : IO (Except String Unit) := do
  let some textPath := cfg.text | return .error "missing TEXT"
  let some outPath := cfg.out | return .error "missing -o"
  let bytes ← try
    pure (Except.ok (← IO.FS.readBinFile textPath))
  catch e =>
    pure (Except.error s!"cannot read {textPath}: {e}")
  match bytes with
  | .error e => return .error e
  | .ok raw =>
    match Read.numbered [raw] with
    | .error w => return .error (said w)
    | .ok [(_, M)] =>
      let opts := Extract.Options.pkg cfg.ns cfg.name cfg.levels
      match (do Extract.writeWith opts (← Extract.extractWith opts M cfg.fns)) with
      | .error e => return .error e
      | .ok content =>
        try
          IO.FS.writeFile outPath content
          return .ok ()
        catch e =>
          return .error s!"cannot write {outPath}: {e}"
    | .ok _ => return .error "not one text"

def main (args : List String) : IO UInt32 := do
  match parseArgs args {} with
  | .error e =>
    IO.eprintln s!"irlean: {e}"
    IO.eprintln usage
    return 2
  | .ok cfg =>
    match ← run cfg with
    | .error e =>
      IO.eprintln s!"irlean: {e}"
      return 1
    | .ok () => return 0

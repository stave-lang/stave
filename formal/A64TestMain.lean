import A64

open A64

def parseHex32 (s : String) : Option (BitVec 32) :=
  let digits := s.trimAscii.toString.toList
  let digits := match digits with
    | '0' :: 'x' :: rest => rest
    | '0' :: 'X' :: rest => rest
    | rest => rest
  let hexVal (c : Char) : Option Nat :=
    if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
    else none
  let rec go : List Char → Nat → Option Nat
    | [], acc => some acc
    | c :: cs, acc =>
      match hexVal c with
      | none => none
      | some d => go cs (acc * 16 + d)
  match digits with
  | [] => none
  | _ => (go digits 0).map (BitVec.ofNat 32)

def main (args : List String) : IO Unit := do
  match args with
  | "decode" :: hex :: [] =>
    match parseHex32 hex with
    | none =>
      IO.eprintln s!"invalid hex word: {hex}"
      IO.Process.exit 1
    | some w =>
      match decode w with
      | none => IO.println "none"
      | some i => IO.println (reprStr i)
  | _ =>
    IO.eprintln "usage: a64test decode <hex32>"
    IO.Process.exit 1

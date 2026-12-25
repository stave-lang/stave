import IrText.Texts
set_option autoImplicit false

namespace Ir.Read.Sample

def top (level : String) : List String :=
  [s!"stave.ir 4 \"x86_64-linux-v2\" release {level}", "decl d7 struct app.Pair", "type t0 int u 8", "type t1 adt d7",
   "shape t1 struct t0 t0", "site 0 \"app.stv\" 1 4 app.f"]

def f : List String :=
  ["fn @0 app.f(t0, t1) -> t0 site 0 {", "b0(%0: t0, %1: t1):", "  %2 = get t0 %1 1", "  %3 = shl t0 %0 3 !0",
   "  %4 = add t0 %2 %3 !0", "  ret %4", "}"]

def g (called : String) : List String :=
  ["fn @1 app.g(t1) -> t0 {", "b0(%0: t1):", s!"  %1 = call t0 {called} 255 %0", "  ret %1", "}"]

def text (ls : List String) : ByteArray := (String.join (ls.map (· ++ "\n"))).toUTF8

def said (ts : List (List String)) : String :=
  match texts (ts.map text) with
  | .ok Ms => s!"{Ms.length}"
  | .error (.text _ m) => m
  | .error (.unsupported m) => "unsupported " ++ m
  | .error _ => "other"

def amount (ls : List String) : Option (List (Option Ty)) :=
  match texts [text ls] with
  | .ok [M] => ((M.block? 0 0).bind (·.insts[1]?)).map (·.tys)
  | _ => none

def swapped (a b : String) (ls : List String) : List String := ls.map fun l => if l == a then b else l

#guard said [top "checked" ++ f ++ g "@0", top "opt" ++ f ++ g "@0"] == "2"
#guard amount (top "checked" ++ f) == some [some 0, some 0]
#guard amount (swapped "  %3 = shl t0 %0 3 !0" "  %3 = shl t0 %0 %0 !0" (top "checked" ++ f)) == some [some 0, some 0]
#guard said [top "checked" ++ f, (top "opt" ++ f).filter (· != "shape t1 struct t0 t0")] ==
  "text 1: type t1 has a shape and is no struct or enum, or is one and has none"
#guard said [(top "checked" ++ f).filter (· != "decl d7 struct app.Pair"), top "opt" ++ f] ==
  "text 0: d7 is declared and not named, or named and not declared"
#guard said [swapped "shape t1 struct t0 t0" "shape t0 struct t0 t0" (top "checked" ++ f)] ==
  "text 0: type t0 has a shape and is no struct or enum, or is one and has none"
#guard said [top "checked" ++ f, swapped "site 0 \"app.stv\" 1 4 app.f" "site 0 \"app.stv\" 2 4 app.f" (top "opt" ++ f)] ==
  "text 1: another site 0"
#guard said [top "opt" ++ f, top "checked" ++ f] == "a text of an earlier level after one of a later level"
#guard said [top "checked" ++ f ++ g "@0", top "opt" ++ g "@0"] ==
  "text 1: app.g: a function @0 that this text does not have"
#guard said [swapped "  %3 = shl t0 %0 3 !0" "  %3 = shl t0 %0 300 !0" (top "checked" ++ f)] ==
  "text 0: app.f, b0, place 1: a constant that its type does not hold, or a function or string that is not there"
#guard said [swapped "b0(%0: t0, %1: t1):" "b0(%0: t0, %1: t0):" (swapped "  %2 = get t0 %1 1" "  %2 = add t0 %1 1" (top "checked" ++ f))] ==
  "text 0: app.f, b0, place 0: a first block with other parameters than the function"

end Ir.Read.Sample

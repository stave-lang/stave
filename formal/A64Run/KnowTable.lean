import A64Run.Know

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

namespace Known

def memcpy : Deal where
  name := "memcpy"
  args := [.x, .x, .x]
  spans := [{ at_ := 0, size := .arg 2, wr := true }, { at_ := 1, size := .arg 2 }]
  apart := [(0, 1)]
  back := .same 0
  tidy := true

def memmove : Deal where
  name := "memmove"
  args := [.x, .x, .x]
  spans := [{ at_ := 0, size := .arg 2, wr := true }, { at_ := 1, size := .arg 2 }]
  back := .same 0
  tidy := true

def memset : Deal where
  name := "memset"
  args := [.x, .w, .x]
  spans := [{ at_ := 0, size := .arg 2, wr := true }]
  back := .same 0
  tidy := true

def memcmp : Deal where
  name := "memcmp"
  args := [.x, .x, .x]
  spans := [{ at_ := 0, size := .arg 2 }, { at_ := 1, size := .arg 2 }]
  tidy := true

def strlen : Deal where
  name := "strlen"
  args := [.x]
  spans := [{ at_ := 0, size := .str 0, zero := true }]
  back := .is .x (.sub (.str 0) (.lit 1))
  tidy := true

def strcpy : Deal where
  name := "strcpy"
  args := [.x, .x]
  spans := [{ at_ := 0, size := .str 1, wr := true }, { at_ := 1, size := .str 1, zero := true }]
  apart := [(0, 1)]
  back := .same 0
  tidy := true

def strncpy : Deal where
  name := "strncpy"
  args := [.x, .x, .x]
  spans := [{ at_ := 0, size := .arg 2, wr := true }, { at_ := 1, size := .arg 2, stop := true }]
  apart := [(0, 1)]
  back := .same 0
  tidy := true

def strcmp : Deal where
  name := "strcmp"
  args := [.x, .x]
  spans := [{ at_ := 0, size := .str 0, zero := true }, { at_ := 1, size := .str 1, zero := true }]
  tidy := true

def strchr : Deal where
  name := "strchr"
  args := [.x, .w]
  spans := [{ at_ := 0, size := .str 0, zero := true }]
  back := .inside 0 (.str 0)
  tidy := true

def malloc : Deal where
  name := "malloc"
  args := [.x]
  back := .fresh (.arg 0)
  tidy := true

def calloc : Deal where
  name := "calloc"
  args := [.x, .x]
  back := .fresh (.mul (.arg 0) (.arg 1))
  tidy := true

def free : Deal where
  name := "free"
  args := [.x]
  frees := some 0

def abort : Deal where
  name := "abort"
  gone := true

def exit : Deal where
  name := "exit"
  args := [.w]
  gone := true

def stack_chk_fail : Deal where
  name := "__stack_chk_fail"
  args := [.w]
  spans := [{ at_ := 0, size := .lit 1 }]
  gone := true

def table : List Deal :=
  [memcpy, memmove, memset, memcmp, strlen, strcpy, strncpy, strcmp, strchr, malloc, calloc, free, abort, exit, stack_chk_fail]

end Known

def Deal.find (name : String) : Option Deal := Known.table.find? fun D => D.name == name

def Size.parse : Nat → List String → Option (Size × List String)
  | 0, _ => none
  | _, [] => none
  | f + 1, w :: t =>
    let two (g : Size → Size → Size) : Option (Size × List String) :=
      (Size.parse f t).bind fun (a, t) => (Size.parse f t).map fun (b, t) => (g a b, t)
    let num : Option Nat := (w.drop 1).toString.toNat?
    match w with
    | "add" => two .add
    | "mul" => two .mul
    | "sub" => two .sub
    | "min" => two .min
    | "ret" => some (.ret, t)
    | _ =>
      if w.startsWith "a" then num.map fun i => (.arg i, t)
      else if w.startsWith "s" then num.map fun i => (.sarg i, t)
      else if w.startsWith "t" then num.map fun i => (.str i, t)
      else w.toNat?.map fun n => (.lit n, t)

def sizeOfText (s : String) : Option Size :=
  let l := s.splitOn "."
  match Size.parse (l.length + 1) l with
  | some (z, []) => some z
  | _ => none

def Test.parse : Nat → List String → Option (Test × List String)
  | 0, _ => none
  | _, [] => none
  | f + 1, w :: t =>
    let sizes (g : Size → Size → Test) : Option (Test × List String) :=
      (Size.parse f t).bind fun (a, t) => (Size.parse f t).map fun (b, t) => (g a b, t)
    let tests (g : Test → Test → Test) : Option (Test × List String) :=
      (Test.parse f t).bind fun (a, t) => (Test.parse f t).map fun (b, t) => (g a b, t)
    match w with
    | "tt" => some (.tt, t)
    | "eq" => sizes .eq
    | "lt" => sizes .lt
    | "not" => (Test.parse f t).map fun (a, t) => (.not a, t)
    | "and" => tests .and
    | "or" => tests .or
    | _ => none

def testOfText (s : String) : Option Test :=
  let l := s.splitOn "."
  match Test.parse (l.length + 1) l with
  | some (z, []) => some z
  | _ => none

def widthOfText : String → Option Width
  | "w" => some .w
  | "x" => some .x
  | _ => none

def Span.more (p : Span) (s : String) : Option Span :=
  if s == "z" then some { p with zero := true }
  else if s == "n" then some { p with null := true }
  else if s == "u" then some { p with stop := true }
  else if s.startsWith "f" then (sizeOfText (s.drop 1).toString).map fun z => { p with fill := some z }
  else if s.startsWith "o" then (sizeOfText (s.drop 1).toString).map fun z => { p with off := z }
  else if s.startsWith "?" then (testOfText (s.drop 1).toString).map fun t => { p with when_ := t }
  else none

def spanOfText (wr : Bool) (s : String) : Option Span :=
  match s.splitOn ":" with
  | i :: z :: more => i.toNat?.bind fun i => (sizeOfText z).bind fun z => more.foldlM Span.more { at_ := i, size := z, wr := wr }
  | _ => none

def backOfText (s : String) : Option Back :=
  let size (l : List String) : Option Size := sizeOfText (".".intercalate l)
  match s.splitOn "." with
  | ["any"] => some .any
  | ["same", i] => i.toNat?.map .same
  | "is" :: w :: t => (widthOfText w).bind fun w => (size t).map (.is w)
  | "upto" :: w :: t => (widthOfText w).bind fun w => (size t).map (.upTo w)
  | "between" :: w :: t => (widthOfText w).bind fun w => match Size.parse (t.length + 1) t with
    | some (a, t) => (size t).map (.between w a)
    | none => none
  | "signed" :: w :: t => (widthOfText w).bind fun w => (size t).map (.signed w)
  | "inside" :: i :: t => i.toNat?.bind fun i => (size t).map (.inside i)
  | "into" :: i :: t => i.toNat?.bind fun i => (size t).map (.into i)
  | "fresh" :: t => (size t).map .fresh
  | _ => none

def pairOfText (s : String) : Option (Nat × Nat) :=
  match s.splitOn "-" with
  | [a, b] => a.toNat?.bind fun a => b.toNat?.map fun b => (a, b)
  | _ => none

def cellOfText (s : String) : Option (Nat × Nat × Width) :=
  match s.splitOn "." with
  | [i, o, w] => i.toNat?.bind fun i => o.toNat?.bind fun o => (widthOfText w).map fun w => (i, o, w)
  | _ => none

def Deal.more (D : Deal) (s : String) : Option Deal :=
  let rest (n : Nat) : String := (s.drop n).toString
  if s == "" then some D
  else if s == "tidy" then some { D with tidy := true }
  else if s == "gone" then some { D with gone := true }
  else if s.startsWith "a=" then ((rest 2).toList.mapM fun c => widthOfText (String.ofList [c])).map fun l => { D with args := l }
  else if s.startsWith "apart=" then (((rest 6).splitOn ",").mapM pairOfText).map fun l => { D with apart := l }
  else if s.startsWith "ret=" then (backOfText (rest 4)).map fun b => { D with back := b }
  else if s.startsWith "free=" then (rest 5).toNat?.map fun i => { D with frees := some i }
  else if s.startsWith "cell=" then (((rest 5).splitOn ",").mapM cellOfText).map fun l => { D with cells := l }
  else if s.startsWith "keep=" then (((rest 5).splitOn ".").mapM String.toNat?).map fun l => { D with keeps := l }
  else if s.startsWith "r" then (spanOfText false (rest 1)).map fun p => { D with spans := D.spans ++ [p] }
  else if s.startsWith "w" then (spanOfText true (rest 1)).map fun p => { D with spans := D.spans ++ [p] }
  else none

def Size.ends (ws : List Width) : Size → Nat × Nat
  | .lit n => (n, n)
  | .arg i | .sarg i => (0, if ws[i]? = some .w then 2 ^ 32 - 1 else 2 ^ 64 - 1)
  | .str _ => (0, 2 ^ 64)
  | .ret => (0, 0)
  | .add a b => ((a.ends ws).1 + (b.ends ws).1, (a.ends ws).2 + (b.ends ws).2)
  | .mul a b => ((a.ends ws).1 * (b.ends ws).1, (a.ends ws).2 * (b.ends ws).2)
  | .sub a b => ((a.ends ws).1 - (b.ends ws).2, (a.ends ws).2 - (b.ends ws).1)
  | .min a b => (Nat.min (a.ends ws).1 (b.ends ws).1, Nat.min (a.ends ws).2 (b.ends ws).2)

def Deal.can (D : Deal) : Bool :=
  D.gone || !D.keeps.contains 0 && match D.back with
    | .is w s => Nat.blt (s.ends D.args).2 (2 ^ w.bits)
    | .between w a b => Nat.blt (a.ends D.args).2 (2 ^ w.bits) && Nat.ble (a.ends D.args).2 (b.ends D.args).1
    | .into _ s => Nat.blt 0 (s.ends D.args).1
    | _ => true

def Deal.parse (name spec : String) : Option Deal := ((spec.splitOn ";").foldlM Deal.more { name := name }).filter Deal.can

def Size.text : Size → String
  | .lit n => s!"(.lit {n})"
  | .arg i => s!"(.arg {i})"
  | .sarg i => s!"(.sarg {i})"
  | .str i => s!"(.str {i})"
  | .ret => ".ret"
  | .add a b => s!"(.add {a.text} {b.text})"
  | .mul a b => s!"(.mul {a.text} {b.text})"
  | .sub a b => s!"(.sub {a.text} {b.text})"
  | .min a b => s!"(.min {a.text} {b.text})"

def Test.text : Test → String
  | .tt => ".tt"
  | .eq a b => s!"(.eq {a.text} {b.text})"
  | .lt a b => s!"(.lt {a.text} {b.text})"
  | .not t => s!"(.not {t.text})"
  | .and a b => s!"(.and {a.text} {b.text})"
  | .or a b => s!"(.or {a.text} {b.text})"

def widthText : Width → String
  | .w => ".w"
  | .x => ".x"

def Span.text (p : Span) : String :=
  "{ " ++ ", ".intercalate ([s!"at_ := {p.at_}"] ++ (if p.off = .lit 0 then [] else [s!"off := {p.off.text}"]) ++ [s!"size := {p.size.text}"] ++
    (if p.wr then ["wr := true"] else []) ++ (match p.fill with | some f => [s!"fill := some {f.text}"] | none => []) ++
    (if p.zero then ["zero := true"] else []) ++ (if p.null then ["null := true"] else []) ++ (if p.stop then ["stop := true"] else []) ++
    (if p.when_ = .tt then [] else [s!"when_ := {p.when_.text}"])) ++ " }"

def Back.text : Back → String
  | .any => ".any"
  | .same i => s!".same {i}"
  | .is w s => s!".is {widthText w} {s.text}"
  | .upTo w s => s!".upTo {widthText w} {s.text}"
  | .between w a b => s!".between {widthText w} {a.text} {b.text}"
  | .signed w s => s!".signed {widthText w} {s.text}"
  | .inside i s => s!".inside {i} {s.text}"
  | .into i s => s!".into {i} {s.text}"
  | .fresh s => s!".fresh {s.text}"

def listText {α : Type} (f : α → String) (l : List α) : String := "[" ++ ", ".intercalate (l.map f) ++ "]"

def Deal.record (D : Deal) : String :=
  "{ " ++ ", ".intercalate ([s!"name := {D.name.quote}"] ++ (if D.args.isEmpty then [] else [s!"args := {listText widthText D.args}"]) ++
    (if D.spans.isEmpty then [] else [s!"spans := {listText Span.text D.spans}"]) ++
    (if D.apart.isEmpty then [] else [s!"apart := {listText (fun p => s!"({p.1}, {p.2})") D.apart}"]) ++
    (if D.back = .any then [] else [s!"back := {D.back.text}"]) ++ (if D.tidy then ["tidy := true"] else []) ++ (if D.gone then ["gone := true"] else []) ++
    (match D.frees with | some i => [s!"frees := some {i}"] | none => []) ++
    (if D.cells.isEmpty then [] else [s!"cells := {listText (fun c => s!"({c.1}, {c.2.1}, {widthText c.2.2})") D.cells}"]) ++
    (if D.keeps.isEmpty then [] else [s!"keeps := {listText toString D.keeps}"])) ++ " }"

def Deal.known (D : Deal) : Bool := Deal.find D.name == some D

def Deal.text (D : Deal) : String :=
  if D.known then s!"A64Run.Known.{if D.name == "__stack_chk_fail" then "stack_chk_fail" else D.name}" else s!"({D.record} : A64Run.Deal)"

end A64Run

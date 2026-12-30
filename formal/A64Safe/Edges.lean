import A64Safe.Border

set_option autoImplicit false

namespace A64Safe.Border

open A64 A64Run A64Safe Find

structure Edge where
  below : Nat
  size : Nat
  use : Option Nat := none
  read : Nat := 0
  arg : Option Nat := none
  deriving Repr, BEq

def edgesOf (raw : List String) : List Edge :=
  (raw.filter isEdge).filterMap fun s =>
    if s == "&*" then some { below := 0, size := 0 } else
    let t := (s.drop 1).toString
    if t.startsWith "@" then match ((t.drop 1).toString.splitOn ":").map (·.toNat?) with
      | [some pc, some k, some a, some n] => some { below := a, size := n, use := some pc, arg := some k }
      | [some pc, some k, some a, some n, some r] => some { below := a, size := n, use := some pc, read := r, arg := some k }
      | _ => none
    else match ((if t.startsWith "=" then (t.drop 1).toString else t).splitOn ":").map (·.toNat?) with
    | [some a, some n] => some { below := a, size := n }
    | [some pc, some a, some n] => some { below := a, size := n, use := some pc }
    | [some pc, some a, some n, some r] => some { below := a, size := n, use := some pc, read := r }
    | _ => none

def places (es : List Edge) : List Edge := es.filter fun e => e.use.isNone && 0 < e.size

def armed (es : List Edge) : Bool := es.any fun e => e.use.isNone && e.size == 0

def oddsOf (raw : List String) : List Nat :=
  (raw.filter isEdge).filterMap fun s => match (s.drop 1).toString.splitOn ":" with
    | ["-", pc] => pc.toNat?
    | _ => none

def oddText : String := "an access to the own frame in a function with an array or with a variable whose address is taken, and neither the debug information nor the source line shows which variable it starts from: a spilled value, or a place past the variable"

def startsIn (r : Rng) (all : List Site) (pc : Nat) : Bool := (all.filter (·.pc == pc)).all fun p => r.1 ≤ p.base && p.base < r.2

def namesBy : Nat → String
  | 0 => "border:debug"
  | 1 => "border:source"
  | _ => "border:source source:given"

def owned (starts : Bool) (read : Nat) : String :=
  if starts then s!", the place of the variable that the code starts from, by {match read with | 0 => "the debug information" | 1 => "the C text that the line table names" | _ => "the C text in the folder that the user names"}; [assume {namesBy read}]"
  else ", the place of one variable, but nothing shows that the code starts from it; [assume border:debug border:base]"

def assumed (t : String) : String := match t.splitOn "; [assume " with
  | [_, l] => "; [assume " ++ l
  | _ => ""

def spot (u : Fn) (e : Edge) : Option Rng :=
  let at_ := u.sig.depth - e.below
  if e.below ≤ u.sig.depth ∧ u.lo ≤ at_ ∧ at_ + e.size ≤ u.lo + u.size ∧ 0 < e.size then some (at_ - u.lo, at_ - u.lo + e.size) else none

def homes (u : Fn) (es : List Edge) : List Rng := ((places es).filterMap (spot u)).eraseDups

def used (es : List Edge) (pc : Nat) : Option Edge := es.find? fun e => e.use == some pc && e.arg.isNone

def held (u : Fn) (es : List Edge) (p : Site) : Bool := match used es p.pc with
  | some e => decide (e.below ≤ u.sig.depth ∧ u.sig.depth - e.below ≤ u.lo + p.lo ∧ u.lo + p.hi ≤ u.sig.depth - e.below + e.size)
  | none => false

def lies (u : Fn) (e : Edge) (r : Rng) : Bool := decide (r.1 < r.2 ∧ e.below ≤ u.sig.depth ∧ u.sig.depth - e.below ≤ u.lo + r.1 ∧ u.lo + r.2 ≤ u.sig.depth - e.below + e.size)

def given (u : Fn) (es : List Edge) (pc k : Nat) (r : Rng) : Bool :=
  let l := es.filter fun e => e.use == some pc && e.arg == some k
  !l.isEmpty && l.all (lies u · r)

def lentText (k : Nat) (r : Option Rng) : String :=
  s!"a callee gets the address of a place in the own frame as argument {k}, and nothing shows that {match r with | some r => s!"bytes {r.1} to {r.2 - 1} of the frame area, which its contract asks for," | none => "the bytes that its contract asks for, whose place or number is not fixed,"} lie in the variable that the address starts from"

def strays (u : Fn) (es : List Edge) (all : List Site) : List Nat :=
  if armed es then ((all.filter fun p => p.fixed && !held u es p).map (·.pc)).eraseDups else []

def houses (p : Site) (r : Rng) : Bool := r.1 ≤ p.lo && p.hi ≤ r.2

def homeOf (hs : List Rng) (p : Site) : Option Rng :=
  let least (l : List Rng) : Option Rng := l.foldl (fun a r => match a with
    | some b => if r.2 - r.1 < b.2 - b.1 then some r else a
    | none => some r) none
  match least (hs.filter (houses p)) with
  | some r => some r
  | none => least (hs.filter fun r => (r.1 ≤ p.base && p.base < r.2) || (r.1 ≤ p.at_ && p.at_ < r.2))

def linesIn (u : Fn) (es : List Edge) (all : List Site) : Lines × List Nat :=
  let hs := homes u es
  let own := all.filterMap fun p => if p.fixed then none else (((used es p.pc).bind (spot u)).orElse fun _ => homeOf hs p).map fun r => (p.pc, r)
  let l := lines u.size (all.filter fun p => p.fixed || !own.any (·.1 == p.pc))
  ({ l with cross := own ++ l.cross }, own.map (·.1))

def ownText (u : Fn) (es : List Edge) (all : List Site) (l : Lines) (own : List Nat) : List (Nat × String) :=
  own.map fun pc => (pc, owned (match l.cross.lookup pc with
    | some r => if armed es then ((used es pc).bind (spot u)).isSome else startsIn r all pc
    | none => !armed es) (((used es pc).map (·.read)).getD 0))

def foundIn (es : List Edge) (u : Fn) (ps : List Prog) (f : Found) : Found × Lines × List (Nat × String) × List Nat :=
  let all := sitesOf u ps f.cfg
  let (l, own) := linesIn u es all
  (use u ps f l.cross l.near, l, ownText u es all l own, strays u es all)

end A64Safe.Border

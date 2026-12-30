import A64Safe.NeedText

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace A64Safe.Need

open A64 A64Run A64Run.Plan A64Run.OutPlan A64Run.Emit A64Run.Print A64Safe.OutRow

structure Sign where
  path : String
  null : Bool := false
  toks : List String := []
  link : Option Nat := none
  lap : Option Nat := none
  deriving Inhabited

abbrev Signs := List (String × List Sign)

def signOf (w : String) : Option Sign :=
  match w.splitOn "~" with
  | [p, k] => k.toNat?.map fun n => { path := p, link := some n }
  | _ => match w.splitOn "^" with
  | [p, k] => k.toNat?.map fun n => { path := p, lap := some n }
  | _ => match w.splitOn "=" with
    | [p, t] => some { path := (p.replace "?" ""), null := p.endsWith "?", toks := t.splitOn "," }
    | _ => none

def signsOf (text : String) : Signs :=
  (text.splitOn "\n").filterMap fun l => match (l.splitOn " ").filter (· != "") with
    | n :: ws => some (n, ws.filterMap signOf)
    | [] => none

inductive Who where
  | lost
  | taken
  | by_ (l : List String)
  deriving DecidableEq, Repr, Inhabited

def whoOf (w : String) : Option Who :=
  if !w.startsWith "@" then none
  else
    let l := ((w.drop 1).toString.splitOn ",").filter (· != "")
    some (if l.contains "*" then .taken else .by_ l)

def whosOf (text : String) : List (String × Who) :=
  (text.splitOn "\n").filterMap fun l => match (l.splitOn " ").filter (· != "") with
    | n :: ws => some (n, (ws.findSome? whoOf).getD .lost)
    | [] => none

def Who.join (w : Who) (l : List String) : Who :=
  match w with
  | .by_ k => .by_ (k ++ l).eraseDups
  | w => if l.isEmpty then w else .by_ l

def Who.open_ : Who → Option String
  | .lost => some "its callers are not known"
  | .taken => some "its address is taken: each call through a pointer must prove the need"
  | .by_ [] => none
  | .by_ l => some s!"called by {", ".intercalate l}: these calls must prove the need"

def widthOfBytes : Nat → Option MemWidth
  | 1 => some .b
  | 2 => some .h
  | 4 => some .w
  | 8 => some .x
  | _ => none

def tmOf (s : Shape) (k : Nat) (up : Nat) : Nat → List String → Option (Tm × List String)
  | 0, _ => none
  | _, [] => none
  | f + 1, t :: r =>
    let two (g : Tm → Tm → Tm) : Option (Tm × List String) := do
      let (a, r) ← tmOf s k up f r
      let (b, r) ← tmOf s k up f r
      return (g a b, r)
    let four (o : Rel1) : Option (Tm × List String) := do
      let (a, r) ← tmOf s k up f r
      let (b, r) ← tmOf s k up f r
      let (c, r) ← tmOf s k up f r
      let (d, r) ← tmOf s k up f r
      return (.ite o a b c d, r)
    let rest := (t.drop 1).toString
    let pair : Option (Nat × Nat) := match rest.splitOn "." with
      | [a, b] => (a.toNat?).bind fun a => b.toNat?.map fun b => (a, b)
      | _ => none
    let text (k : Nat) : Option (Tm × List String) := if s.zeros.any (·.1 == k) then some (.first k, r) else none
    if t == "*" then two fun a b => match a, b with | .lit x, .lit y => .lit (x * y) | a, b => .mul a b
    else if t == "+" then two .add
    else if t == "-" then two .sub
    else if t == "ie" then four .eq
    else if t == "il" then four .le
    else if t == "z" then text k
    else if t.startsWith "l" then rest.toNat?.map fun n => (.lit n, r)
    else if t.startsWith "a" then rest.toNat?.map fun n => (.arg n, r)
    else if t.startsWith "s" then rest.toNat?.map fun n => (.sarg n, r)
    else if t.startsWith "t" then (rest.toNat?.bind fun n => s.parts.findIdx? (· == .arg n)).bind text
    else if t.startsWith "g" then pair.map fun (a, b) => (.gap a b, r)
    else if t.startsWith "c" then pair.bind fun (o, b) => (widthOfBytes b).bind fun mw =>
      if s.nums.contains (up, o, mw) then some (.cell up o mw, r) else none
    else none

def pathOf (s : Shape) (l : List Sign) : Nat → Nat → Option (String × Bool)
  | 0, _ => none
  | f + 1, k => match s.parts[k]? with
    | some (.arg i) => some (toString i, false)
    | some (.at p off) => (pathOf s l f p).map fun (q, _) =>
      if l.any fun g => g.path == q && g.link == some off then (q, true) else (s!"{q}+{off}", false)
    | _ => none

def asksNull (w : Work) (i : Nat) : Bool :=
  let zero (as : List (Option Nat)) (a b : E) : Bool := match a, b with
    | .var _ v, .lit 0 => (as[v]?.getD none) == some i
    | _, _ => false
  let rec walk (as : List (Option Nat)) : Prog → Bool
    | .ite c a b => (match c with | .cmp _ _ x y => zero as x y | _ => false) || walk as a || walk as b
    | .bind _ _ k | .callT _ _ _ k | .callP _ _ _ k | .load _ _ k | .store _ _ _ _ k | .loadN _ _ k | .storeN _ _ _ _ k => walk as k
    | _ => false
  w.p.l.blocks.zipIdx.any fun (b, h) =>
    let n := if h == 0 then w.p.s.args.length else ((w.p.l.o.u.heads.toArray[h]?).map (·.params.length)).getD 0
    let as : List (Option Nat) := (List.range n).map fun v =>
      if h == 0 then some v else (w.symAll h).findSome? fun (j, _, e) => if j == v then (match e with | .var _ a => some a | _ => none) else none
    walk as b.body

def signFor (w : Work) (l : List Sign) (k : Nat) (q : Part) : Option Tm := do
  let s := w.p.s
  let (path, linked) ← pathOf s l 12 k
  let g ← l.find? fun g => g.path == path && g.link.isNone && g.lap.isNone
  let up := match q.base with | .at p _ => p | _ => k
  let (t, r) ← tmOf s k up 40 g.toks
  if !r.isEmpty then none
  let t := match t with | .mul (.lit 1) t => t | t => t
  match q.base with
  | .arg i => return (if g.null || asksNull w i then .ite .eq (.arg i) (.lit 0) (.lit 0) t else t)
  | .at p off =>
    if linked || g.null then
      if s.nums.contains (p, off, .x) then return .ite .eq (.cell p off .x) (.lit 0) (.lit 0) t else none
    else return t
  | .glob _ => none

def laps (w : Work) (l : List Sign) : List (Nat × Nat) :=
  w.p.apart.filter fun (i, j) =>
    let at_ (k : Nat) : String := ((pathOf w.p.s l 12 k).map (·.1)).getD "?"
    l.any fun g => match g.lap with
      | some k => (g.path == at_ i && toString k == at_ j) || (g.path == at_ j && toString k == at_ i)
      | none => false

def signs (w : Work) (l : List Sign) : List (Option Tm) :=
  w.p.parts.zipIdx.map fun (q, k) => match q.base with
    | .glob _ => none
    | _ => if isLit0 q.rd && isLit0 q.wr then none else signFor w l k q

end A64Safe.Need

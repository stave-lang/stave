import A64Stave.FloatSpec

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64 (Width)
open A64Run (E Rhs Prog Callee fbase)

def kE (vs : Array Cls) : E → Option Cls
  | .lit _ => none
  | .var .x i => some (vs.getD i .bits)
  | .bin .xor a (.lit n) => if n = 0x8000000000000000 ∧ kE vs a = some .dbl then some .dbl else some .bits
  | .bin .and a (.lit n) => if n = 0x7fffffffffffffff ∧ kE vs a = some .dbl then some .dbl else some .bits
  | _ => some .bits

def kBoth : Option Cls → Option Cls → Option Cls
  | none, k => k
  | k, none => k
  | some .dbl, some .dbl => some .dbl
  | _, _ => some .bits

def kR (vs : Array Cls) : Rhs → Option Cls
  | .val e => kE vs e
  | .sel _ a b => kBoth (kE vs a) (kE vs b)

def kBind (vs : Array Cls) : Width → Rhs → Cls
  | .x, r => (kR vs r).getD .bits
  | .w, _ => .bits

def kCall (cs : List Callee) (w : Width) (g : Nat) : Cls :=
  if g ≥ fbase then retCls w (g - fbase) else ((cs[g]?).map fun c => resCls c.sig).getD .bits

abbrev May := Option Cls

def kU (vs : Array May) : E → May
  | .lit _ => none
  | .var .x i => vs.getD i (some .bits)
  | .bin .xor a (.lit n) => if n = 0x8000000000000000 then kU vs a else some .bits
  | .bin .and a (.lit n) => if n = 0x7fffffffffffffff then kU vs a else some .bits
  | _ => some .bits

def kUR (vs : Array May) : Width → Rhs → May
  | .x, .val e => kU vs e
  | .x, .sel _ a b => kBoth (kU vs a) (kU vs b)
  | .w, _ => some .bits

def kJoin : May → May → May
  | none, k => k
  | some .dbl, _ => some .dbl
  | _, some .dbl => some .dbl
  | k, _ => k

structure Area where
  cells : List Nat
  one : Bool
  deriving DecidableEq, Repr

def Area.key (a : Area) : Width → E → Option Nat
  | .x, .lit o => if a.cells.contains o then some (if a.one then 0 else o) else none
  | .x, _ => if a.one then some 0 else none
  | .w, _ => none

inductive Into where
  | head (h : Nat)
  | cell (o : Nat)
  deriving DecidableEq, Repr

abbrev Flow := List (Into × List May)

def kUAt (a : Area) (cells : List (Nat × May)) (w : Width) (off : E) : May :=
  match a.key w off with
  | some k => ((cells.find? (·.1 == k)).map (·.2)).getD (some .bits)
  | none => some .bits

def kFlow (cs : List Callee) (a : Area) (cells : List (Nat × May)) : Prog → Array May → Flow
  | .ret _, _ => []
  | .bind w r k, vs => kFlow cs a cells k (vs.push (kUR vs w r))
  | .ite _ p q, vs => kFlow cs a cells p vs ++ kFlow cs a cells q vs
  | .jump h as, vs => [(.head h, as.map fun p => match p.1 with | .x => kU vs p.2 | .w => some .bits)]
  | .callT w g _ k, vs => kFlow cs a cells k (vs.push (some (kCall cs w g)))
  | .callP w g _ k, vs => kFlow cs a cells k (vs.push (some (kCall cs w g)))
  | .load w o k, vs => kFlow cs a cells k (vs.push (kUAt a cells w o))
  | .store w _ o v k, vs => match a.key w o with
    | some c => (.cell c, [kU vs v]) :: kFlow cs a cells k vs
    | none => kFlow cs a cells k vs
  | .loadN _ _ k, vs => kFlow cs a cells k (vs.push (some .bits))
  | .storeN _ _ _ _ k, vs => kFlow cs a cells k vs

def spots : Prog → List (Width × Option Nat)
  | .bind _ _ k => spots k
  | .ite _ a b => spots a ++ spots b
  | .callT _ _ _ k => spots k
  | .callP _ _ _ k => spots k
  | .load w (.lit o) k => (w, some o) :: spots k
  | .load w _ k => (w, none) :: spots k
  | .store w _ (.lit o) _ k => (w, some o) :: spots k
  | .store w _ _ _ k => (w, none) :: spots k
  | _ => []

def areaOf (size : Nat) (ps : List Prog) : Area :=
  let l := ps.flatMap spots
  if l.any (·.2.isNone) then
    if size % 8 == 0 && l.all (fun s => match s with | (.x, o) => o.getD 0 % 8 == 0 | _ => false) then
      ⟨(List.range (size / 8)).map (8 * ·), true⟩
    else ⟨[], false⟩
  else
    let at8 := l.filterMap fun s => match s with | (.x, some o) => some o | _ => none
    ⟨at8.eraseDups.filter fun o => o % 4 == 0 && l.all fun s => match s with
      | (.x, some p) => p == o || p + 8 ≤ o || o + 8 ≤ p
      | (.w, some p) => p + 4 ≤ o || o + 8 ≤ p
      | _ => false, false⟩

structure Guess where
  heads : List (List May)
  cells : List (Nat × May)
  deriving DecidableEq, Repr

structure Kinds where
  heads : List (List Cls)
  area : Area
  dbl : List Nat
  deriving DecidableEq, Repr

def Kinds.at (ks : Kinds) (w : Width) (off : E) : Cls :=
  match ks.area.key w off with
  | some k => if ks.dbl.contains k then .dbl else .bits
  | none => .bits

def Kinds.wide (ks : Kinds) : List Nat :=
  ks.area.cells.filter fun o => ks.dbl.contains (if ks.area.one then 0 else o)

def kStep (cs : List Callee) (ps : List Prog) (a : Area) (ks : Guess) : Guess :=
  let js := (ps.zip ks.heads).flatMap fun (p, k) => kFlow cs a ks.cells p k.toArray
  let to (t : Into) := js.filterMap fun j => if j.1 = t then some j.2 else none
  { heads := ks.heads.zipIdx.map fun (k, h) =>
      if h = 0 then k
      else
        let ins := to (.head h)
        k.zipIdx.map fun (c, i) => ins.foldl (fun c as => kJoin c (as.getD i (some .bits))) c
    cells := ks.cells.map fun (o, c) => (o, (to (.cell o)).foldl (fun c as => as.foldl kBoth c) c) }

def kLoop (cs : List Callee) (ps : List Prog) (a : Area) : Nat → Guess → Guess
  | 0, ks => ks
  | n + 1, ks => let qs := kStep cs ps a ks; if qs = ks then ks else kLoop cs ps a n qs

def wanted : E → List Nat
  | .var .x i => [i]
  | .bin .xor a (.lit n) => if n = 0x8000000000000000 then wanted a else []
  | .bin .and a (.lit n) => if n = 0x7fffffffffffffff then wanted a else []
  | _ => []

def wantAll (as : List (Width × E)) (qs : List May) : List Nat :=
  (as.zip qs).flatMap fun ((_, e), q) => if q = some .dbl then wanted e else []

def callArgs (cs : List Callee) (w : Width) (g : Nat) : List May :=
  (if g ≥ fbase then argCls w (g - fbase) else ((cs[g]?).map fun c => sigCls c.sig).getD []).map some

def kNeed (cs : List Callee) (rc : Cls) (a : Area) (ks : Guess) : Prog → Array May → List Nat
  | .ret e, _ => if rc = .dbl then wanted e else []
  | .bind w r k, vs =>
    (match w, r with
      | .x, .sel _ p q => if kU vs p = some .dbl then wanted q else if kU vs q = some .dbl then wanted p else []
      | _, _ => []) ++ kNeed cs rc a ks k (vs.push (kUR vs w r))
  | .ite _ p q, vs => kNeed cs rc a ks p vs ++ kNeed cs rc a ks q vs
  | .jump h as, _ => wantAll as (ks.heads.getD h [])
  | .callT w g as k, vs => wantAll as (callArgs cs w g) ++ kNeed cs rc a ks k (vs.push (some (kCall cs w g)))
  | .callP w g as k, vs => wantAll as (callArgs cs w g) ++ kNeed cs rc a ks k (vs.push (some (kCall cs w g)))
  | .load w o k, vs => kNeed cs rc a ks k (vs.push (kUAt a ks.cells w o))
  | .store w _ o v k, vs => (if kUAt a ks.cells w o = some .dbl then wanted v else []) ++ kNeed cs rc a ks k vs
  | .loadN _ _ k, vs => kNeed cs rc a ks k (vs.push (some .bits))
  | .storeN _ _ _ _ k, vs => kNeed cs rc a ks k vs

def kFill (l : List Nat) (k : List May) : List May :=
  k.zipIdx.map fun (c, i) => if c = none ∧ l.contains i then some .dbl else c

def kGrow (cs : List Callee) (rc : Cls) (ps : List Prog) (a : Area) (n : Nat) : Nat → Guess → Guess
  | 0, ks => ks
  | m + 1, ks =>
    let ks := kLoop cs ps a n ks
    let hs := (ps.zip ks.heads).map fun (p, k) => kFill (kNeed cs rc a ks p k.toArray) k
    if hs = ks.heads then ks else kGrow cs rc ps a n m ⟨hs, ks.cells⟩

def kindsOf (g : A64Run.Sig) (cs : List Callee) (heads : List (List Width)) (ps : List Prog) (a : Area) : Kinds :=
  let start := (sigCls g).map some :: heads.tail.map fun ws => ws.map fun w => match w with | .x => none | .w => some .bits
  let keys := (a.cells.filterMap fun o => a.key .x (.lit o)).eraseDups
  let n := (heads.map List.length).sum + keys.length
  let r := kGrow cs (resCls g) ps a (2 * n + 1) (n + 1) ⟨start, keys.map (·, none)⟩
  ⟨r.heads.map (·.map (·.getD .bits)), a, r.cells.filterMap fun (o, c) => if c = some .dbl then some o else none⟩

def kinds (g : A64Run.Sig) (cs : List Callee) (heads : List (List Width)) (ps : List Prog) : List (List Cls) :=
  (kindsOf g cs heads ps ⟨[], false⟩).heads

example : kinds { args := [.x, .w], ret := .x, depth := 0, keep := [], exact := true, locs := [64, 0], fret := true } []
    [[.x, .w], [.x, .x, .x, .w]]
    [.jump 1 [(.x, .var .x 0), (.x, .lit 0), (.x, .lit 5), (.w, .var .w 1)],
     .callT .x (fbase + 2) [(.x, .var .x 0), (.x, .var .x 1)] (.bind .x (.val (.bin .add (.var .x 2) (.lit 1)))
       (.jump 1 [(.x, .var .x 4), (.x, .bin .xor (.var .x 4) (.lit 0x8000000000000000)), (.x, .var .x 5), (.w, .var .w 3)]))] =
    [[.dbl, .bits], [.dbl, .dbl, .bits, .bits]] := by decide +kernel

example : kindsOf { args := [.x, .x], ret := .x, depth := 32, keep := [], exact := false, locs := [64, 0], fret := true } [] [[.x, .x]]
    [.store .x 32 (.lit 0) (.var .x 0) (.store .x 32 (.lit 8) (.var .x 1) (.store .x 32 (.lit 16) (.var .x 0) (.load .w (.lit 20)
      (.load .x (.lit 0) (.ret (.var .x 3))))))] ⟨[0, 8], false⟩ = ⟨[[.dbl, .bits]], ⟨[0, 8], false⟩, [0]⟩ := by decide +kernel

example : kinds { args := [.x], ret := .x, depth := 0, keep := [], exact := true } [] [[.x], [.x, .x]]
    [.jump 1 [(.x, .lit 5), (.x, .var .x 0)], .jump 1 [(.x, .var .x 0), (.x, .bin .add (.var .x 1) (.var .x 0))]] =
    [[.bits], [.bits, .bits]] := by decide +kernel

example : kinds { args := [.x], ret := .x, depth := 0, keep := [], exact := true, locs := [64], fret := true } [] [[.x], [.x, .x, .x]]
    [.jump 1 [(.x, .lit 5), (.x, .var .x 0), (.x, .lit 7)],
      .callT .x (fbase + 2) [(.x, .var .x 0), (.x, .var .x 1)] (.jump 1 [(.x, .var .x 0), (.x, .var .x 3), (.x, .var .x 2)])] =
    [[.dbl], [.dbl, .dbl, .bits]] := by decide +kernel

end A64Stave

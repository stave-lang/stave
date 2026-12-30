import A64Run.KnowTable
import A64Run.Out

set_option autoImplicit false

namespace A64Safe.KnowText

open A64 A64Run

inductive GTx where
  | val (w : Width) (s : String)
  | own
  deriving Inhabited

structure Ctx where
  bufs : List (String × String)
  slots : List String := []
  zeros : List (String × String) := []
  words : List (String × String) := []

def argT (gs : List GTx) (i : Nat) : GTx := gs.getD i (.val .w "0#32")

def strOfT (js : List (Nat × String)) (i : Nat) : String := ((js.find? fun p => p.1 == i).map (·.2)).getD "0"

def sizeT (gs : List GTx) (js : List (Nat × String)) : Size → String
  | .lit n => toString n
  | .arg i => match argT gs i with | .val _ s => s!"{s}.toNat" | .own => "0"
  | .sarg i => match argT gs i with | .val _ s => s!"{s}.toInt.toNat" | .own => "0"
  | .str i => strOfT js i
  | .ret => "0"
  | .add a b => s!"({sizeT gs js a} + {sizeT gs js b})"
  | .mul a b => s!"({sizeT gs js a} * {sizeT gs js b})"
  | .sub a b => s!"({sizeT gs js a} - {sizeT gs js b})"
  | .min a b => s!"(min {sizeT gs js a} {sizeT gs js b})"

def isValT (gs : List GTx) (i : Nat) : Bool := match argT gs i with | .val _ _ => true | .own => false

def fitSize (gs : List GTx) : Size → Bool
  | .arg i | .sarg i => isValT gs i
  | .add a b | .mul a b | .sub a b | .min a b => fitSize gs a && fitSize gs b
  | .str i => i < soft
  | _ => true

def lenT (gs : List GTx) (js : List (Nat × String)) (p : Span) : String :=
  if p.till then s!"(min {sizeT gs js p.size} {strOfT js (p.at_ + soft)})" else sizeT gs js p.size

def fitTest (gs : List GTx) : Test → Bool
  | .tt => true
  | .eq a b | .lt a b => fitSize gs a && fitSize gs b
  | .not t => fitTest gs t
  | .and a b | .or a b => fitTest gs a && fitTest gs b

def fitDeal (D : Deal) (gs : List GTx) : Bool :=
  (match D.back with | .is _ s | .upTo _ s | .signed _ s | .inside _ s | .into _ s | .fresh s => fitSize gs s | .between _ a b => fitSize gs a && fitSize gs b | _ => true) &&
    D.spans.all fun p => fitSize gs p.off && fitSize gs p.size && fitTest gs p.when_ && (!(p.zero || p.till) || p.at_ < soft && p.off == .lit 0) &&
      (match p.fill with | some f => fitSize gs f | none => true)

def testT (gs : List GTx) (js : List (Nat × String)) : Test → String
  | .tt => "True"
  | .eq a b => s!"({sizeT gs js a} = {sizeT gs js b})"
  | .lt a b => s!"({sizeT gs js a} < {sizeT gs js b})"
  | .not t => s!"(¬ {testT gs js t})"
  | .and a b => s!"({testT gs js a} ∧ {testT gs js b})"
  | .or a b => s!"({testT gs js a} ∨ {testT gs js b})"

def askT (gs : List GTx) (js : List (Nat × String)) (p : Span) (k : String → String → String) : String :=
  match argT gs p.at_ with
  | .own => "True"
  | .val .w _ => if p.when_ == .tt then "False" else s!"({testT gs js p.when_} → False)"
  | .val .x a =>
    let n := lenT gs js p
    let b := if p.off == .lit 0 then a else s!"({a} + BitVec.ofNat 64 {sizeT gs js p.off})"
    let w := if p.when_ == .tt then "" else s!"{testT gs js p.when_} → "
    let z := if p.null then s!"¬ {a} = 0#64 → " else ""
    s!"({w}{z}0 < {n} → {k b n})"

def bufsT (bufs : List (String × String)) (k a : String) : String :=
  match bufs with
  | [] => "False"
  | (p, n) :: t => s!"(({a} - {p}).toNat + {k} ≤ {n} ∨ {bufsT t k a})"

def allT (l : List String) : String := String.join (l.map fun s => s ++ " ∧ ") ++ "True"

def offZeroT (c : Ctx) (n a : String) : String :=
  "(" ++ allT (c.zeros.map fun (z, m) => s!"(0 < {m} → {n} ≤ ({z} + BitVec.ofNat 64 ({m} - 1) - {a}).toNat)") ++ ")"

def zeroEqT (c : Ctx) (a v : String) (w : Nat) : String :=
  "(" ++ allT (c.zeros.map fun (z, m) => s!"(({a} - {z}).toNat + 1 = {m} → {v} = 0#{w})") ++ ")"

def keepT (c : Ctx) (a n : String) : String :=
  "((" ++ allT (c.slots.map fun s => s!"(8 ≤ ({a} - {s}).toNat ∧ {n} ≤ ({s} - {a}).toNat)") ++ s!") ∧ {offZeroT c n a})"

def inZerosT (c : Ctx) (a : String) : String :=
  "(" ++ String.join (c.zeros.map fun (z, m) => s!"({a} - {z}).toNat < {m} ∨ ") ++ "False)"

def toZeroT (c : Ctx) (a j : String) : String :=
  "(" ++ allT (c.zeros.map fun (z, m) => s!"(({a} - {z}).toNat < {m} → ({a} - {z}).toNat + {j} ≤ {m})") ++ ")"

def strsT (c : Ctx) (u : String) (gs : List GTx) : List Nat → List (Nat × String) → (List (Nat × String) → String) → String
  | [], js, k => k js
  | i :: t, js, k =>
    let j := s!"j{u}_{i}"
    if i ≥ soft then
      let j := s!"i{u}_{i - soft}"
      match argT gs (i - soft) with
      | .val .x a => s!"(∀ {j} : Nat, 0 < {j} → {toZeroT c a j} →\n  {strsT c u gs t ((i, j) :: js) k})"
      | _ => s!"(∀ {j} : Nat, 0 < {j} →\n  {strsT c u gs t ((i, j) :: js) k})"
    else match argT gs i with
    | .val .x a => s!"({inZerosT c a} ∧ ∀ {j} : Nat, 0 < {j} → {toZeroT c a j} →\n  {strsT c u gs t ((i, j) :: js) k})"
    | .own => s!"(∀ {j} : Nat, 0 < {j} →\n  {strsT c u gs t ((i, j) :: js) k})"
    | .val .w _ => "False"

def pairT (gs : List GTx) (js : List (Nat × String)) (ps : List Span) (ij : Nat × Nat) : String :=
  match ps[ij.1]?, ps[ij.2]? with
  | some p, some q => match argT gs p.at_, argT gs q.at_ with
    | .val .x _, .val .x _ => askT gs js p fun a n => askT gs js q fun b m => s!"({m} ≤ ({a} - {b}).toNat ∧ {n} ≤ ({b} - {a}).toNat)"
    | _, _ => "True"
  | _, _ => "True"

def backT (gs : List GTx) (js : List (Nat × String)) (v : String) : Back → String
  | .any | .fresh _ => ""
  | .same i => match argT gs i with
    | .val .x a => s!"{v} = {a} → "
    | .val .w a => s!"{v}.setWidth 32 = {a} → "
    | .own => ""
  | .is w s => s!"{low w v}.toNat = {sizeT gs js s} → "
  | .upTo w s => s!"{low w v}.toNat ≤ {sizeT gs js s} → "
  | .between w a b => s!"¬ {low w v}.toNat < {sizeT gs js a} → {low w v}.toNat ≤ {sizeT gs js b} → "
  | .signed w s =>
    let n := sizeT gs js s
    let x := s!"{low w v}.toNat"
    match w with
    | .w => s!"({x} = 4294967295 ∨ ({x} ≤ {n} ∧ {x} < 2147483648)) → "
    | .x => s!"({x} = 18446744073709551615 ∨ ({x} ≤ {n} ∧ {x} < 9223372036854775808)) → "
  | .inside i s => match argT gs i with
    | .val .x a => s!"({v} = 0#64 ∨ ({v} - {a}).toNat < {sizeT gs js s}) → "
    | _ => ""
  | .into i s => match argT gs i with
    | .val .x a => s!"({v} - {a}).toNat < {sizeT gs js s} → "
    | _ => ""
where
  low (w : Width) (v : String) : String := match w with
    | .w => s!"({v}.setWidth 32)"
    | .x => v

def wordEqT (words : List (String × String)) (a v : String) : String :=
  "(" ++ allT (words.map fun (p, x) => s!"({a} = {p} → {v} = {x})") ++ ")"

def cellsT (c : Ctx) (u : String) (gs acc : List GTx) (i : Nat) (l : List (Nat × Nat × Width)) (k : List GTx → String) : String :=
  match l with
  | [] => k acc
  | (j, o, w) :: t => match argT gs j with
    | .val .x a =>
      let v := s!"w{u}_{i}"
      let at_ := s!"({a} + {o}#64)"
      let eqs := if w == .w then "" else if c.words.isEmpty then "" else s!"{wordEqT c.words at_ v} → "
      s!"({bufsT c.bufs (if w == .w then "4" else "8") at_} ∧ ∀ {v} : BitVec {w.bits}, {eqs}\n  {cellsT c u gs (acc ++ [.val w v]) (i + 1) t k})"
    | _ => "False"

def dealT (c : Ctx) (u v d : String) (D : Deal) (gs : List GTx) (k : String) : String :=
  cellsT c u gs gs 0 D.cells fun gs => if !fitDeal D gs then "False" else
  strsT c u gs D.strs [] fun js =>
    let reads := allT (D.spans.map fun p => askT gs js p fun a n => bufsT c.bufs n a)
    let clears := allT (D.apart.map (pairT gs js D.spans))
    let frees := match D.frees with
      | none => "True"
      | some i => match argT gs i with | .val .x a => s!"{a} = 0#64" | _ => "False"
    let keeps := if c.slots.isEmpty && c.zeros.isEmpty then "True" else if !D.tidy then "False" else
      allT (D.spans.map fun p => if p.wr then askT gs js p (keepT c) else "True")
    let next := if D.gone then "True" else s!"∀ {v} {d} : BitVec 64, {backT gs js v D.back}{k}"
    s!"(({reads}) ∧ ({clears}) ∧ {frees} ∧ ({keeps}) ∧\n  ({next}))"

def offTabsT (tabs : List (String × String)) (n a : String) : String :=
  "(" ++ allT (tabs.map fun (p, m) => s!"({m} ≤ ({a} - {p}).toNat ∧ {n} ≤ ({p} - {a}).toNat)") ++ ")"

def tabNeT (tabs : List (String × String)) (a v : String) : String :=
  "(" ++ allT (tabs.map fun (p, m) => s!"(({a} - {p}).toNat + 8 ≤ {m} → ({a} - {p}).toNat % 8 = 0 → ¬ {v} = 0#64)") ++ ")"

def liveBufs (g : List (String × String)) : List (String × String) := g.map fun (p, n) => (p, s!"{n}.toNat")

def farT (v n : String) (bufs : List (String × String)) : String :=
  "(" ++ allT (bufs.map fun (p, m) => s!"(0 < {n} → 0 < {m} → {m} ≤ ({v} - {p}).toNat ∧ {n} ≤ ({p} - {v}).toNat)") ++ ")"

def goodT (static : List (String × String)) : List (String × String) → String
  | [] => "True"
  | (p, n) :: t => s!"(({p}.toNat + {n}.toNat < 2 ^ 64 ∧ {farT p s!"{n}.toNat" (static ++ liveBufs t)}) ∧ {goodT static t})"

def zapT (u a : String) (g : List (String × String)) (k : List (String × String) → String) : String :=
  go 0 g []
where
  go (i : Nat) : List (String × String) → List (String × String) → String
    | [], done => k done.reverse
    | (p, n) :: t, done =>
      let p' := s!"p{u}_{i}"
      let n' := s!"n{u}_{i}"
      s!"∀ {p'} {n'} : BitVec 64, ({p} = {a} → {p'} = 0#64 ∧ {n'} = 0#64) → (¬ {p} = {a} → {p'} = {p} ∧ {n'} = {n}) →\n  {go (i + 1) t ((p', n') :: done)}"

def putAt (g : List (String × String)) (site : Option Nat) (e : String × String) : List (String × String) :=
  match site with
  | some i => g.set i e
  | none => g

def dealLT (static : List (String × String)) (zeros tabs words live : List (String × String)) (site : Option Nat) (u v d : String) (D : Deal) (gs : List GTx)
    (k : List (String × String) → String) : String :=
  let c : Ctx := { bufs := static ++ liveBufs live, zeros := zeros, words := words }
  cellsT c u gs gs 0 D.cells fun gs => if !fitDeal D gs || (D.frees.isSome && (match D.back with | .fresh _ => true | _ => false)) then "False" else
  strsT c u gs D.strs [] fun js =>
    let reads := allT (D.spans.map fun p => askT gs js p fun a n => bufsT c.bufs n a)
    let clears := allT (D.apart.map (pairT gs js D.spans))
    let keeps := if zeros.isEmpty then "True" else if !D.tidy then "False" else
      allT (D.spans.map fun p => if p.wr then askT gs js p (keepT c) else "True")
    let offs := if tabs.isEmpty then "True" else allT (D.spans.map fun p => if p.wr then askT gs js p (fun a n => offTabsT tabs n a) else "True")
    let next (live : List (String × String)) : String := if D.gone then "True" else
      s!"∀ {v} {d} : BitVec 64, {backT gs js v D.back}{match D.back with
        | .fresh s =>
          let w := s!"n{u}"
          s!"∀ {w} : BitVec 64, ({v} = 0#64 → {w} = 0#64) → (¬ {v} = 0#64 → {w}.toNat = {sizeT gs js s} ∧ {v}.toNat + {w}.toNat < 2 ^ 64 ∧ {farT v s!"{w}.toNat" (static ++ liveBufs live)}) →\n  {k (putAt live site (v, w))}"
        | _ => k live}"
    let ends_ := match D.frees with
      | none => s!"({next live})"
      | some i => match argT gs i with
        | .val .x a => s!"(({String.join (live.map fun (q : String × String) => s!"{a} = {q.1} ∨ ")}{a} = 0#64) ∧ ({zapT u a live next}))"
        | _ => "False"
    s!"(({reads}) ∧ ({clears}) ∧ ({keeps}) ∧ ({offs}) ∧\n  {ends_})"

def ownsOf (l : List Given) : Bool := l.any fun g => match g with | .own _ _ => true | _ => false

end A64Safe.KnowText

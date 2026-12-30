import A64Run.OutPlan
import A64Run.KnowTable

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Aim

open A64 A64Run A64Run.OutPlan

inductive Src where
  | num
  | arg (i : Nat)
  | glob (j : Nat)
  | cell (j : Nat)
  | odd
  deriving DecidableEq, Repr, Inhabited

def Src.isNum : Src → Bool
  | .num => true
  | _ => false

def Src.isCell : Src → Bool
  | .cell _ => true
  | _ => false

def join (a b : Src) : Src := if a = b then a else .odd

def eights : E → Bool
  | .lit n => n % 8 == 0
  | .shi .lsl _ k => Nat.ble 3 k
  | .bin .and a b => eights a || eights b
  | .bin .add a b => eights a && eights b
  | _ => false

def srcE (env : Array Src) : E → Src
  | .lit _ => .num
  | .var w i =>
    let s := env.getD i .odd
    if w == .x || s.isNum then s else .odd
  | .bin .add a b => match srcE env a, srcE env b with
    | .num, .num => .num
    | .glob j, .num => if eights b then .glob j else .odd
    | .num, .glob j => if eights a then .glob j else .odd
    | _, _ => .odd
  | .bin _ a b | .mulh _ a b => if (srcE env a).isNum && (srcE env b).isNum then .num else .odd
  | .shi _ a _ | .not a | .low a | .sx a | .bit _ a => if (srcE env a).isNum then .num else .odd

def srcR (env : Array Src) : Rhs → Src
  | .val e => srcE env e
  | .sel _ a b => join (srcE env a) (srcE env b)

def srcL (env : Array Src) (l : Pull) (a : E) : Src :=
  match l.mw, srcE env a with
  | .x, .glob j => .cell j
  | .x, .num => .num
  | .x, .arg _ => .num
  | .x, _ => .odd
  | _, _ => .num

def step (env : Array Src) : Move → Array Src
  | .bind _ r => env.push (srcR env r)
  | .load _ l a => env.push (srcL env l a)
  | .store .. | .live .. => env
  | .ask .. => (env.push .num).push .num
  | .deal _ _ D _ _ => (env.push (match D.back with | .any | .is .. | .upTo .. | .between .. | .signed .. => .num | _ => .odd)).push .num
  | .fop .. => env.push .num
  | .free => env.push .num

def flow (env : Array Src) : Prog → List (Nat × List Src)
  | .ret _ => []
  | .bind _ r k => flow (env.push (srcR env r)) k
  | .ite _ t f => flow env t ++ flow env f
  | .jump h as => [(h, as.map fun (w, e) =>
      let s := srcE env e
      if w == .x || s.isNum then s else .odd)]
  | .callT _ _ _ k => flow (env.push .num) k
  | .callP w g as k => flow (env.push (match as with
      | (_, a) :: _ => if g < outBase then .num else srcL env (pullOf w (g - outBase)) a
      | [] => .odd)) k
  | .load w _ k => flow (env.push (if w == .w then .num else .odd)) k
  | .store _ _ _ _ k | .storeN _ _ _ _ k => flow env k
  | .loadN _ _ k => flow (env.push .num) k

def meet (old : Option (List Src)) (new : List Src) : List Src :=
  match old with
  | none => new
  | some l => (l.zip new).map fun (a, b) => join a b

def heads (bs : Array Blk) (start : List Src) : Option (Array (Option (List Src))) := Id.run do
  let mut st : Array (Option (List Src)) := (Array.replicate bs.size none).set! 0 (some start)
  for _ in List.range (4 * bs.size + 200) do
    let old := st
    for h in List.range bs.size do
      if let some l := st[h]! then
        for (h', as) in flow (bs[h]!.moves.foldl step l.toArray) bs[h]!.body do
          st := st.set! h' (some (meet st[h']! as))
    if st == old then return some st
  return none

def lives (bs : Array Blk) (start : List Src) : List (Nat × Src) :=
  match heads bs start with
  | none => []
  | some st => (List.range bs.size).flatMap fun h => match st[h]! with
    | none => []
    | some l => (bs[h]!.moves.foldl (fun (env, out) m => (step env m, match m with
        | .live pc a => out ++ [(pc, srcE env a)]
        | _ => out)) (l.toArray, [])).2

def calm (bs : Array Blk) : Bool := bs.all fun b => b.moves.all fun m => match m with
  | .store .. | .ask .. | .free => false
  | .deal _ _ D _ _ => D.gone || (D.tidy && !D.heapy && D.spans.all fun p => !p.wr)
  | _ => true

def holds (bs : Array Blk) (start : List Src) (p : Nat × Src) : Bool :=
  let l := (lives bs start).filter (·.1 == p.1)
  !l.isEmpty && l.all (·.2 == p.2) && (!p.2.isCell || calm bs)

def startOf (n ng : Nat) (said : List (Src × Deal)) (ptrs : List Nat) : List Src :=
  ((List.range n).map fun i => if ptrs.contains i || said.any (·.1 == .arg i) then .arg i else .num) ++ (List.range ng).map .glob

def settle (a : Ask) (start : List Src) (said : List (Src × Deal)) : Nat → List (Nat × Src) → List (Nat × Src)
  | 0, _ => []
  | _, [] => []
  | n + 1, ps =>
    let ds := ps.filterMap fun (pc, s) => (said.find? (·.1 == s)).map fun p => (regBase + pc, p.2)
    match planO { a with deals := ds ++ a.deals } with
    | .error _ => []
    | .ok l =>
      let good := ps.filter (holds l.blocks.toArray start)
      if good.length == ps.length then ps else settle a start said n good

def pins (a : Ask) (ptrs : List Nat) (said : List (Src × Deal)) : List (Nat × Src × Deal) :=
  if said.isEmpty then [] else
  let start := startOf a.args.length a.globs.length said ptrs
  match planO a with
  | .error _ => []
  | .ok l =>
    let first := ((lives l.blocks.toArray start).filter fun (pc, s) => said.any (·.1 == s) && !a.deals.any (·.1 == regBase + pc)).eraseDups
    (settle a start said (first.length + 1) first).filterMap fun (pc, s) => (said.find? (·.1 == s)).map fun p => (regBase + pc, s, p.2)

def srcOf? (s : String) : Option (Src × Deal) :=
  match (s.drop 1).toString.splitOn "|" with
  | [at_, name, spec] =>
    let k := (at_.drop 1).toString.toNat?
    let src := if at_.startsWith "a" then k.map Src.arg else if at_.startsWith "g" then k.map Src.cell else none
    src.bind fun x => (Deal.parse name spec).map fun D => (x, D)
  | _ => none

def marks : List String := ["given:", "pointer:"]

def nameOf (n : String) : String := if marks.any (n.startsWith ·) then n.replace " " "_" else "contract:" ++ n.replace " " "_"

def bare (n : String) : String := (marks.find? (n.startsWith ·)).elim n fun m => (n.drop m.length).toString

end A64Safe.Aim

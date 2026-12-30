import A64Run.Expr

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

inductive Size where
  | lit (n : Nat)
  | arg (i : Nat)
  | sarg (i : Nat)
  | str (i : Nat)
  | ret
  | add (a b : Size)
  | mul (a b : Size)
  | sub (a b : Size)
  | min (a b : Size)
  deriving DecidableEq, Repr

inductive Test where
  | tt
  | eq (a b : Size)
  | lt (a b : Size)
  | not (t : Test)
  | and (a b : Test)
  | or (a b : Test)
  deriving DecidableEq, Repr

structure Span where
  at_ : Nat
  off : Size := .lit 0
  size : Size
  wr : Bool := false
  fill : Option Size := none
  zero : Bool := false
  null : Bool := false
  when_ : Test := .tt
  stop : Bool := false
  deriving DecidableEq, Repr

inductive Back where
  | any
  | same (i : Nat)
  | is (w : Width) (s : Size)
  | upTo (w : Width) (s : Size)
  | between (w : Width) (a b : Size)
  | signed (w : Width) (s : Size)
  | inside (i : Nat) (s : Size)
  | into (i : Nat) (s : Size)
  | fresh (s : Size)
  deriving DecidableEq, Repr

def Size.strs : Size → List Nat
  | .str i => [i]
  | .add a b | .mul a b | .sub a b | .min a b => a.strs ++ b.strs
  | _ => []

def Test.strs : Test → List Nat
  | .tt => []
  | .eq a b | .lt a b => a.strs ++ b.strs
  | .not t => t.strs
  | .and a b | .or a b => a.strs ++ b.strs

def Span.till (p : Span) : Bool := p.stop && !p.wr

def soft : Nat := 64

def Span.strs (p : Span) : List Nat :=
  (if p.zero then [p.at_] else []) ++ (if p.till then [p.at_ + soft] else []) ++ p.off.strs ++ p.size.strs ++ p.when_.strs ++ (match p.fill with | some f => f.strs | none => [])

def Back.strs : Back → List Nat
  | .is _ s | .upTo _ s | .signed _ s | .inside _ s | .into _ s | .fresh s => s.strs
  | .between _ a b => a.strs ++ b.strs
  | _ => []

structure Deal where
  name : String := ""
  args : List Width := []
  spans : List Span := []
  apart : List (Nat × Nat) := []
  back : Back := .any
  tidy : Bool := false
  gone : Bool := false
  frees : Option Nat := none
  cells : List (Nat × Nat × Width) := []
  keeps : List Nat := []
  deriving DecidableEq, Repr

def once : List Nat → List Nat
  | [] => []
  | a :: t => if t.contains a then once t else a :: once t

def Deal.strs (D : Deal) : List Nat := once (D.back.strs ++ D.spans.flatMap Span.strs)

inductive Given where
  | val (w : Width) (e : E)
  | own (size : Nat) (off : E)
  deriving DecidableEq, Repr

inductive Got where
  | val (v : Val)
  | own (size : Nat) (off : BitVec 64)

def Given.ev (ρ : Env) : Given → Got
  | .val w e => .val (Val.mk w (e.ev ρ w))
  | .own n e => .own n (e.ev ρ .x)

def argAt (vs : List Got) (i : Nat) : Got := vs.getD i (.val (.w 0#32))

def Got.num : Got → Nat
  | .val (.w v) => v.toNat
  | .val (.x v) => v.toNat
  | .own _ _ => 0

def Got.pos : Got → Nat
  | .val (.w v) => v.toInt.toNat
  | .val (.x v) => v.toInt.toNat
  | .own _ _ => 0

def strIn (M : Mem) : Nat → BitVec 64 → Option Nat
  | 0, _ => none
  | k + 1, a => match M a with
    | none => none
    | some b => if b = 0#8 then some 1 else (strIn M k (a + 1#64)).map (· + 1)

def allIn (M : Mem) : Nat → BitVec 64 → Bool
  | 0, _ => true
  | k + 1, a => (M a).isSome && allIn M k (a + 1#64)

def noneIn (M : Mem) : Nat → BitVec 64 → Bool
  | 0, _ => true
  | k + 1, a => (M a).isNone && noneIn M k (a + 1#64)

def Got.str (M z : Mem) : Got → Option Nat
  | .val (.x a) => strIn M (2 ^ 64) a
  | .own _ o => strIn z (2 ^ 64) o
  | .val (.w _) => none

def Got.isVal : Got → Bool
  | .val _ => true
  | .own _ _ => false

def Size.ok (M z : Mem) (vs : List Got) : Size → Bool
  | .str i => ((argAt vs i).str M z).isSome
  | .arg i | .sarg i => (argAt vs i).isVal
  | .add a b | .mul a b | .sub a b | .min a b => a.ok M z vs && b.ok M z vs
  | _ => true

def Size.ev (M z : Mem) (vs : List Got) (r : BitVec 64) : Size → Nat
  | .lit n => n
  | .arg i => (argAt vs i).num
  | .sarg i => (argAt vs i).pos
  | .str i => ((argAt vs i).str M z).getD 0
  | .ret => r.toInt.toNat
  | .add a b => a.ev M z vs r + b.ev M z vs r
  | .mul a b => a.ev M z vs r * b.ev M z vs r
  | .sub a b => a.ev M z vs r - b.ev M z vs r
  | .min a b => Nat.min (a.ev M z vs r) (b.ev M z vs r)

def Test.ok (M z : Mem) (vs : List Got) : Test → Bool
  | .tt => true
  | .eq a b | .lt a b => a.ok M z vs && b.ok M z vs
  | .not t => t.ok M z vs
  | .and a b | .or a b => a.ok M z vs && b.ok M z vs

def Test.ev (M z : Mem) (vs : List Got) : Test → Bool
  | .tt => true
  | .eq a b => a.ev M z vs 0 == b.ev M z vs 0
  | .lt a b => Nat.blt (a.ev M z vs 0) (b.ev M z vs 0)
  | .not t => !t.ev M z vs
  | .and a b => a.ev M z vs && b.ev M z vs
  | .or a b => a.ev M z vs || b.ev M z vs

def ldCell (m : Mem) (a : BitVec 64) : Width → Option Val
  | .w => (ld32 m a).map .w
  | .x => (ld64 m a).map .x

def cellAt (M z : Mem) (vs : List Got) (c : Nat × Nat × Width) : Option Got :=
  match argAt vs c.1 with
  | .val (.x a) => (ldCell M (a + BitVec.ofNat 64 c.2.1) c.2.2).map .val
  | .own _ o => (ldCell z (o + BitVec.ofNat 64 c.2.1) c.2.2).map .val
  | .val (.w _) => none

def cellsAt (M z : Mem) (vs : List Got) : List (Nat × Nat × Width) → Option (List Got)
  | [] => some []
  | c :: t => (cellAt M z vs c).bind fun v => (cellsAt M z vs t).map (v :: ·)

def Deal.all (D : Deal) (M z : Mem) (vs : List Got) : Option (List Got) :=
  (cellsAt M z vs D.cells).map (vs ++ ·)

def Got.isNull : Got → Bool
  | .val (.x a) => a == 0#64
  | _ => false

def Span.ok (M z : Mem) (vs : List Got) (p : Span) : Bool :=
  p.off.ok M z vs && p.size.ok M z vs && p.when_.ok M z vs && (match p.fill with | some f => f.ok M z vs | none => true)

def Span.asks (M z : Mem) (vs : List Got) (p : Span) : Bool :=
  p.when_.ev M z vs && !(p.null && (argAt vs p.at_).isNull)

def Span.from_ (M z : Mem) (vs : List Got) (p : Span) : BitVec 64 := BitVec.ofNat 64 (p.off.ev M z vs 0)

def Got.text (M z : Mem) (d : BitVec 64) : Got → Nat
  | .val (.x a) => (strIn M (2 ^ 64) (a + d)).getD (2 ^ 64)
  | .own _ o => (strIn z (2 ^ 64) (o + d)).getD (2 ^ 64)
  | .val (.w _) => 2 ^ 64

def Span.len (M z : Mem) (vs : List Got) (p : Span) : Nat :=
  match p.till with
  | false => p.size.ev M z vs 0
  | true => Nat.min (p.size.ev M z vs 0) ((argAt vs p.at_).text M z (p.from_ M z vs))

def Span.lentOk (M z : Mem) (vs : List Got) (p : Span) : Bool :=
  !p.asks M z vs || match argAt vs p.at_ with
    | .val (.x a) => (!p.zero || (strIn M (2 ^ 64) (a + p.from_ M z vs)).isSome) && allIn M (p.len M z vs) (a + p.from_ M z vs)
    | .val (.w _) => false
    | .own _ _ => true

def Span.ownOk (M z : Mem) (vs : List Got) (p : Span) : Bool :=
  !p.asks M z vs || match argAt vs p.at_ with
    | .own n o => (!p.zero || (strIn z (2 ^ 64) (o + p.from_ M z vs)).isSome) &&
        Nat.ble ((o + p.from_ M z vs).toNat + p.len M z vs) n && (p.wr || allIn z (p.len M z vs) (o + p.from_ M z vs))
    | _ => true

def clear (a : BitVec 64) (k : Nat) (b : BitVec 64) (n : Nat) : Bool :=
  k == 0 || n == 0 || (Nat.ble n (a - b).toNat && Nat.ble k (b - a).toNat)

def pairOk (M z : Mem) (vs : List Got) (own : Bool) (p q : Span) : Bool :=
  !(p.asks M z vs && q.asks M z vs) || match argAt vs p.at_, argAt vs q.at_ with
    | .val (.x a), .val (.x b) => own || clear (a + p.from_ M z vs) (p.len M z vs) (b + q.from_ M z vs) (q.len M z vs)
    | .own _ a, .own _ b => !own || clear (a + p.from_ M z vs) (p.len M z vs) (b + q.from_ M z vs) (q.len M z vs)
    | _, _ => true

abbrev HeapB := List (BitVec 64 × Nat)

def blockOf (hp : HeapB) (p : BitVec 64) : Option Nat := (hp.find? fun b => b.1 == p).map (·.2)

def Deal.freesOk (hp : HeapB) (vs : List Got) (D : Deal) : Bool :=
  match D.frees with
  | none => true
  | some i => match argAt vs i with
    | .val (.x p) => p == 0#64 || (blockOf hp p).isSome
    | _ => false

def Back.ok (M z : Mem) (vs : List Got) : Back → Bool
  | .is _ s | .upTo _ s | .signed _ s | .inside _ s | .into _ s | .fresh s => s.ok M z vs
  | .between _ a b => a.ok M z vs && b.ok M z vs
  | _ => true

def Deal.needOk (M z : Mem) (vs : List Got) (D : Deal) : Bool :=
  D.back.ok M z vs && D.spans.all fun p => p.ok M z vs && p.lentOk M z vs

def Deal.apartOk (M z : Mem) (vs : List Got) (D : Deal) : Bool :=
  D.apart.all fun (i, j) => match D.spans[i]?, D.spans[j]? with
    | some p, some q => pairOk M z vs false p q
    | _, _ => true

def Deal.lentOk (M z : Mem) (hp : HeapB) (vs : List Got) (D : Deal) : Bool :=
  D.needOk M z vs && D.freesOk hp vs && D.apart.all fun (i, j) => match D.spans[i]?, D.spans[j]? with
    | some p, some q => pairOk M z vs false p q
    | _, _ => true

def ownStr (z : Mem) (vs : List Got) (i : Nat) : Bool :=
  match argAt vs i with
  | .own _ o => (strIn z (2 ^ 64) o).isSome
  | _ => true

def Deal.ownOk (M z : Mem) (vs : List Got) (D : Deal) : Bool :=
  D.spans.all (fun p => p.ownOk M z vs) && D.strs.all (ownStr z vs) && D.apart.all fun (i, j) => match D.spans[i]?, D.spans[j]? with
    | some p, some q => pairOk M z vs true p q
    | _, _ => true

def Back.said (M z : Mem) (vs : List Got) (r : BitVec 64) : Back → Bool
  | .any => true
  | .same i => match argAt vs i with
    | .val (.x v) => r == v
    | .val (.w v) => r.setWidth 32 == v
    | .own _ _ => true
  | .is w s => (of64 w r).toNat == s.ev M z vs 0
  | .upTo w s => Nat.ble (of64 w r).toNat (s.ev M z vs 0)
  | .between w a b => Nat.ble (a.ev M z vs 0) (of64 w r).toNat && Nat.ble (of64 w r).toNat (b.ev M z vs 0)
  | .signed w s => decide (-1 ≤ (of64 w r).toInt) && decide ((of64 w r).toInt ≤ (s.ev M z vs 0 : Int))
  | .inside i s => r == 0#64 || match argAt vs i with
    | .val (.x v) => Nat.blt (r - v).toNat (s.ev M z vs 0)
    | _ => true
  | .into i s => match argAt vs i with
    | .val (.x v) => Nat.blt (r - v).toNat (s.ev M z vs 0)
    | _ => true
  | .fresh s => r == 0#64 || (Nat.blt (r.toNat + s.ev M z vs 0) (2 ^ 64) && noneIn M (s.ev M z vs 0) r)

def Back.fits (M z : Mem) (vs : List Got) (r : BitVec 64) : Back → Bool
  | .fresh s => r == 0#64 || Nat.blt (r.toNat + s.ev M z vs 0) (2 ^ 64)
  | b => b.said M z vs r

structure Answer where
  r : BitVec 64
  d : BitVec 64
  m : BitVec 64 → BitVec 8
  z : BitVec 64 → BitVec 8 := fun _ => 0#8

def Answer.on (a : Answer) (M : Mem) : Mem := fun x => (M x).map fun _ => a.m x

def Span.write (M z : Mem) (vs : List Got) (r : BitVec 64) (p : Span) : Option (Got × Nat × Nat) :=
  if p.wr && p.asks M z vs then
    let k := p.len M z vs
    let f := match p.fill with | some f => f.ev M z vs r | none => k
    match argAt vs p.at_ with
    | .val (.x a) => some (.val (.x (a + p.from_ M z vs)), k, f)
    | .own n o => some (.own n (o + p.from_ M z vs), k, f)
    | _ => none
  else none

def Back.whole (r : BitVec 64) : Back → BitVec 64
  | .is .w _ | .upTo .w _ | .between .w _ _ | .signed .w _ => (r.setWidth 32).signExtend 64
  | _ => r

def Deal.writes (D : Deal) (M z : Mem) (vs : List Got) (r : BitVec 64) : List (Got × Nat × Nat) :=
  D.spans.filterMap fun p => p.write M z vs (D.back.whole r)

def lentHit (x : BitVec 64) : Got × Nat × Nat → Bool
  | (.val (.x a), k, _) => Nat.blt (x - a).toNat k
  | _ => false

def ownHit (x : BitVec 64) : Got × Nat × Nat → Bool
  | (.own _ o, k, _) => Nat.blt (x - o).toNat k
  | _ => false

def Deal.freed (D : Deal) (hp : HeapB) (vs : List Got) (r : BitVec 64) : Option (BitVec 64 × Nat) :=
  match D.frees with
  | none => none
  | some i => match argAt vs i, D.back with
    | .val (.x p), .fresh _ => if p == 0#64 || r == 0#64 then none else (blockOf hp p).map fun n => (p, n)
    | .val (.x p), _ => if p == 0#64 then none else (blockOf hp p).map fun n => (p, n)
    | _, _ => none

def Deal.given (D : Deal) (M z : Mem) (vs : List Got) (r : BitVec 64) : Option (BitVec 64 × Nat) :=
  match D.back with
  | .fresh s => if r == 0#64 then none else some (r, s.ev M z vs 0)
  | _ => none

def inBlock (b : Option (BitVec 64 × Nat)) (x : BitVec 64) : Bool :=
  match b with
  | some (p, n) => Nat.blt (x - p).toNat n
  | none => false

def Deal.lend (D : Deal) (M z : Mem) (hp : HeapB) (vs : List Got) (a : Answer) : Mem := fun x =>
  if inBlock (D.given M z vs a.r) x then some (a.m x)
  else if inBlock (D.freed hp vs a.r) x then none
  else (M x).map fun b => if D.tidy && !(D.writes M z vs a.r).any (lentHit x) then b else a.m x

def Deal.own (D : Deal) (M z : Mem) (vs : List Got) (up : Nat) (a : Answer) : Mem := fun x =>
  match (D.writes M z vs a.r).find? (ownHit x) with
  | some (.own _ o, _, f) =>
    if Nat.blt (x - o).toNat f then some (a.z (x + BitVec.ofNat 64 up)) else (z x).map fun _ => a.z (x + BitVec.ofNat 64 up)
  | _ => z x

def Deal.heap (D : Deal) (M z : Mem) (hp : HeapB) (vs : List Got) (a : Answer) : HeapB :=
  let kept := match D.freed hp vs a.r with | some (p, _) => hp.filter fun b => b.1 != p | none => hp
  match D.given M z vs a.r with | some b => b :: kept | none => kept

def Deal.heapy (D : Deal) : Bool :=
  D.frees.isSome || match D.back with | .fresh _ => true | _ => false

end A64Run

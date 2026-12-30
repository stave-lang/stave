import A64Run.Know

set_option autoImplicit false

namespace A64Run

open A64

structure Conv where
  left : Bool := false
  plus : Bool := false
  gap : Bool := false
  alt : Bool := false
  zero : Bool := false
  wide : Nat := 0
  exact : Option Nat := none
  bits : Nat := 32

def digitsOf (l : List Char) (n : Nat) : Nat × List Char :=
  match l with
  | c :: t => if c.isDigit then digitsOf t (10 * n + (c.toNat - 48)) else (n, l)
  | [] => (n, [])

def flagsOf (c : Conv) : List Char → Conv × List Char
  | '-' :: t => flagsOf { c with left := true } t
  | '+' :: t => flagsOf { c with plus := true } t
  | ' ' :: t => flagsOf { c with gap := true } t
  | '#' :: t => flagsOf { c with alt := true } t
  | '0' :: t => flagsOf { c with zero := true } t
  | l => (c, l)

def convOf (l : List Char) : Conv × List Char :=
  let (c, l) := flagsOf {} l
  let (n, l) := digitsOf l 0
  let c := { c with wide := n }
  let (c, l) := match l with
    | '.' :: t => let (n, t) := digitsOf t 0; ({ c with exact := some n }, t)
    | _ => (c, l)
  match l with
  | 'h' :: 'h' :: t => ({ c with bits := 8 }, t)
  | 'h' :: t => ({ c with bits := 16 }, t)
  | 'l' :: 'l' :: t => ({ c with bits := 64 }, t)
  | 'l' :: t | 'j' :: t | 'z' :: t | 't' :: t => ({ c with bits := 64 }, t)
  | _ => (c, l)

def Conv.pad (c : Conv) (l : List Char) : List Char :=
  let more := List.replicate (c.wide - l.length) ' '
  if c.left then l ++ more else more ++ l

def Conv.number (c : Conv) (head : List Char) (l : List Char) : List Char :=
  let l := match c.exact with
    | some n => List.replicate (n - l.length) '0' ++ l
    | none => if c.zero && !c.left then List.replicate (c.wide - head.length - l.length) '0' ++ l else l
  c.pad (head ++ l)

def Conv.digits (c : Conv) (base n : Nat) : List Char :=
  if n == 0 && c.exact == some 0 then [] else Nat.toDigits base n

def Conv.signed (c : Conv) (n : Nat) : List Char :=
  let neg := n ≥ 2 ^ (c.bits - 1)
  c.number (if neg then ['-'] else if c.plus then ['+'] else if c.gap then [' '] else []) (c.digits 10 (if neg then 2 ^ c.bits - n else n))

def Conv.octal (c : Conv) (n : Nat) : List Char :=
  let l := c.digits 8 n
  let have_ := match c.exact with
    | some k => k
    | none => if c.zero && !c.left then c.wide else 0
  c.number [] (if c.alt && l.head? != some '0' && have_ ≤ l.length then '0' :: l else l)

def Conv.hex (c : Conv) (up : Bool) (n : Nat) : List Char :=
  let l := c.number (if c.alt && n != 0 then ['0', 'x'] else []) (c.digits 16 n)
  if up then l.map Char.toUpper else l

def bytesTo (at_ : Nat → Option (BitVec 8)) : Nat → Nat → Option (List Char)
  | 0, _ => some []
  | n + 1, i => (at_ i).bind fun b => if b == 0#8 then some [] else (bytesTo at_ n (i + 1)).map (Char.ofNat b.toNat :: ·)

def Got.cut (M z : Mem) (most : Nat) : Got → Option (List Char)
  | .val (.x a) => bytesTo (fun i => M (a + BitVec.ofNat 64 i)) most 0
  | .own _ o => bytesTo (fun i => z (o + BitVec.ofNat 64 i)) most 0
  | .val (.w _) => none

def longest : Nat := 5000

def Got.whole (M z : Mem) (g : Got) : Option (List Char) := (g.cut M z longest).filter fun l => l.length < longest

def Conv.said (c : Conv) (M z : Mem) (k : Char) (g : Got) : Option (List Char) :=
  let n := g.num % 2 ^ c.bits
  match k with
  | 'd' | 'i' => if g.isVal then some (c.signed n) else none
  | 'u' => if g.isVal then some (c.number [] (c.digits 10 n)) else none
  | 'o' => if g.isVal then some (c.octal n) else none
  | 'x' => if g.isVal then some (c.hex false n) else none
  | 'X' => if g.isVal then some (c.hex true n) else none
  | 'c' => if g.isVal then some (c.pad [Char.ofNat (g.num % 256)]) else none
  | 's' => (match c.exact with
    | some n => if n < longest then g.cut M z n else none
    | none => g.whole M z).map c.pad
  | _ => none

def printed (M z : Mem) : Nat → List Char → List Got → Option (List Char)
  | 0, _, _ => none
  | _, [], _ => some []
  | f + 1, '%' :: '%' :: t, gs => (printed M z f t gs).map ('%' :: ·)
  | f + 1, '%' :: t, gs =>
    let (c, t) := convOf t
    match t, gs with
    | k :: t, g :: gs => if c.wide < longest && c.exact.getD 0 < longest then (c.said M z k g).bind fun l => (printed M z f t gs).map (l ++ ·) else none
    | _, _ => none
  | f + 1, k :: t, gs => (printed M z f t gs).map (k :: ·)

def Deal.prints (D : Deal) : Bool := D.name == "snprintf"

def Deal.printed (D : Deal) (M z : Mem) (vs : List Got) : Option (List (BitVec 8)) :=
  if !D.prints then none else
  ((((argAt vs 2).whole M z).bind fun f => A64Run.printed M z (f.length + 1) f (vs.drop 3)).map fun l => l.map fun c => BitVec.ofNat 8 c.toNat).filter fun l =>
    D.back.said M z vs (BitVec.ofNat 64 l.length)

end A64Run

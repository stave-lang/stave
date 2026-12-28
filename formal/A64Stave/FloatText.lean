set_option autoImplicit false

namespace A64Stave.Print

def halfEven (a b : Nat) : Nat :=
  let q := a / b
  let r := 2 * (a % b)
  if r > b || (r == b && q % 2 == 1) then q + 1 else q

def scaled (num den base : Nat) (e : Int) : Nat × Nat :=
  if e ≥ 0 then (num, den * base ^ e.toNat) else (num * base ^ (-e).toNat, den)

def logUp (num den base : Nat) : Nat → Int → Int
  | 0, e => e
  | k + 1, e => let (a, b) := scaled num den base (e + 1); if a ≥ b then logUp num den base k (e + 1) else e

def logOf (num den base : Nat) (guess : Int) : Int := logUp num den base 6 (guess - 3)

def nearest64 (num den : Nat) : Nat :=
  if num == 0 then 0
  else
    let e := max (-1022) (logOf num den 2 ((Nat.log2 num : Int) - (Nat.log2 den : Int)))
    let (a, b) := scaled num den 2 (e - 52)
    (e + 1022).toNat * 2 ^ 52 + halfEven a b

def digitsOf (num den : Nat) (lead : Int) (p : Nat) : Nat × Int :=
  let e := lead - (p : Int) + 1
  let (a, b) := scaled num den 10 e
  (halfEven a b, e)

def valueOf (d : Nat) (e : Int) : Nat × Nat := if e ≥ 0 then (d * 10 ^ e.toNat, 1) else (d, 10 ^ (-e).toNat)

def shortest (num den bits : Nat) (lead : Int) : Nat → Nat → Nat × Int
  | 0, p => digitsOf num den lead p
  | k + 1, p =>
    let (d, e) := digitsOf num den lead p
    let (a, b) := valueOf d e
    if nearest64 a b == bits then (d, e) else shortest num den bits lead k (p + 1)

def zerosEnd : Nat → Nat → Int → Nat × Int
  | 0, d, e => (d, e)
  | k + 1, d, e => if d % 10 == 0 then zerosEnd k (d / 10) (e + 1) else (d, e)

def decimal (d : Nat) (e : Int) : String :=
  let (d, e) := zerosEnd 20 d e
  let s := toString d
  let lead := e + (s.length : Int) - 1
  let rep (n : Nat) := String.ofList (List.replicate n '0')
  if e ≥ 0 && lead < 16 then s!"{s}{rep e.toNat}.0"
  else if e < 0 && lead ≥ 0 then
    let k := (lead + 1).toNat
    s!"{(s.take k).toString}.{(s.drop k).toString}"
  else if lead < 0 && lead ≥ -5 then s!"0.{rep (-lead - 1).toNat}{s}"
  else
    let more := (s.drop 1).toString
    s!"{(s.take 1).toString}.{if more.isEmpty then "0" else more}e{lead}"

def finite64 (n : Nat) : String :=
  let x := n / 2 ^ 52
  let f := n % 2 ^ 52
  let m := if x == 0 then f else 2 ^ 52 + f
  if m == 0 then "0.0"
  else
    let (num, den) := scaled m 1 2 (1075 - (max x 1 : Nat))
    let lead := logOf num den 10 (((Nat.log2 num : Int) - (Nat.log2 den : Int)) * 30103 / 100000)
    let (d, e) := shortest num den n lead 16 1
    decimal d e

def ofBitsText (s : String) : String := s!"u64x2.splat({s}).bitcast::<f64x2>().extract::<0>()"
def toBitsText (s : String) : String := s!"f64x2.splat({s}).bitcast::<u64x2>().extract::<0>()"

def lit64 (n : Nat) : String :=
  let n := n % 2 ^ 64
  let less := n ≥ 2 ^ 63
  let r := n % 2 ^ 63
  if r > 0x7ff0000000000000 then ofBitsText s!"{n}u64"
  else if r == 0x7ff0000000000000 then (if less then "(-1.0f64 / 0.0f64)" else "(1.0f64 / 0.0f64)")
  else if less then s!"(-{finite64 r}f64)" else s!"{finite64 r}f64"

end A64Stave.Print

import A64Run.FloatM

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

namespace Wide

open Arm64 (FpPrec)

def lane (e : Nat) (v : BitVec 128) (i : Nat) : Nat := (v.toNat >>> (e * i)) % 2 ^ e

def packN (e : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => packN e f n ||| (f n % 2 ^ e) <<< (e * n)

def pack (e n : Nat) (f : Nat → Nat) : BitVec 128 := BitVec.ofNat 128 (packN e f n)

def sg (e x : Nat) : Int := if x < 2 ^ (e - 1) then (x : Int) else (x : Int) - (2 ^ e : Nat)

def un (e : Nat) (z : Int) : Nat := (z % ((2 ^ e : Nat) : Int)).toNat

def ext (u : Bool) (e x : Nat) : Int := if u then (x : Int) else sg e x

def ones (e : Nat) (b : Bool) : Nat := if b then 2 ^ e - 1 else 0

def shifted (e : Nat) (x : Int) (k : Int) : Nat := if 0 ≤ k then un e (x * ((2 ^ k.toNat : Nat) : Int)) else un e (x / ((2 ^ (-k).toNat : Nat) : Int))

def gap (x y : Int) : Int := if y ≤ x then x - y else y - x

def same (u : Bool) (op e : Nat) : Option (Nat → Nat → Nat → Nat) :=
  let x := ext u e
  match op with
  | 0 => some fun _ a b => un e ((x a + x b) / 2)
  | 2 => some fun _ a b => un e ((x a + x b + 1) / 2)
  | 4 => some fun _ a b => un e ((x a - x b) / 2)
  | 6 => some fun _ a b => ones e (decide (x b < x a))
  | 7 => some fun _ a b => ones e (decide (x b ≤ x a))
  | 8 => some fun _ a b => shifted e (x a) (sg 8 (b % 256))
  | 12 => some fun _ a b => un e (if x a ≤ x b then x b else x a)
  | 13 => some fun _ a b => un e (if x a ≤ x b then x a else x b)
  | 14 => some fun _ a b => un e (gap (x a) (x b))
  | 15 => some fun d a b => un e ((d : Int) + gap (x a) (x b))
  | 16 => some fun _ a b => if u then un e ((a : Int) - b) else a + b
  | 17 => some fun _ a b => if u then ones e (a == b) else ones e (a &&& b != 0)
  | 18 => some fun d a b => if u then un e ((d : Int) - a * b) else d + a * b
  | 19 => if u then none else some fun _ a b => a * b
  | _ => none

def pairs (u : Bool) (op e : Nat) : Option (Nat → Nat → Nat) :=
  let x := ext u e
  match op with
  | 20 => some fun a b => un e (if x a ≤ x b then x b else x a)
  | 21 => some fun a b => un e (if x a ≤ x b then x a else x b)
  | 23 => if u then none else some fun a b => a + b
  | _ => none

def bitwise (u : Bool) (sz d a b : Nat) : Nat :=
  let m := 2 ^ 128 - 1
  match u, sz with
  | false, 0 => a &&& b
  | false, 1 => a &&& (b ^^^ m)
  | false, 2 => a ||| b
  | false, _ => a ||| (b ^^^ m)
  | true, 0 => a ^^^ b
  | true, 1 => ((a ^^^ b) &&& d) ^^^ b
  | true, 2 => ((d ^^^ a) &&& b) ^^^ d
  | true, _ => ((d ^^^ a) &&& (b ^^^ m)) ^^^ d

def prec (e : Nat) : FpPrec := if e = 64 then .f64 else .f32

def bv (x : Nat) : BitVec 64 := BitVec.ofNat 64 x

def nanOr (p : FpPrec) (a b : Nat) (f : Nat) : Nat :=
  if Arm64.fpIsNan p (bv a) || Arm64.fpIsNan p (bv b) then (Arm64.fpPropagateNan2 p false (bv a) (bv b)).1.toNat else f

def fcmp (p : FpPrec) (a b : Nat) : Arm64.Nzcv := (Arm64.fpCompare p false (bv a) (bv b)).1

def feq (p : FpPrec) (a b : Nat) : Bool := (fcmp p a b).z

def fge (p : FpPrec) (a b : Nat) : Bool := let f := fcmp p a b; f.c && !f.v

def fgt (p : FpPrec) (a b : Nat) : Bool := let f := fcmp p a b; f.c && !f.v && !f.z

def fneg (p : FpPrec) (a : Nat) : Nat := (Arm64.fpNeg p (bv a)).toNat

def fabs (p : FpPrec) (a : Nat) : Nat := (Arm64.fpAbs p (bv a)).toNat

def fmax (p : FpPrec) (a b : Nat) : Nat :=
  nanOr p a b (if feq p a b then (if Arm64.fpSign p (bv a) then b else a) else if fgt p a b then a else b)

def fmin (p : FpPrec) (a b : Nat) : Nat :=
  nanOr p a b (if feq p a b then (if Arm64.fpSign p (bv a) then a else b) else if fgt p a b then b else a)

def quiet (p : FpPrec) (a : Nat) : Bool := Arm64.fpIsNan p (bv a) && !Arm64.fpIsSnan p (bv a)

def fnum (big : Bool) (p : FpPrec) (a b : Nat) : Nat :=
  let f := if big then fmax p else fmin p
  let i := (p.inf big).toNat
  if quiet p a && !quiet p b then f i b else if quiet p b && !quiet p a then f a i else f a b

def fma (p : FpPrec) (d a b : Nat) : Nat := (Arm64.fpMadd p false (bv d) (bv a) (bv b)).1.toNat

def fmul (p : FpPrec) (a b : Nat) : Nat := (Arm64.fpMul p false (bv a) (bv b)).1.toNat

def fadd (p : FpPrec) (a b : Nat) : Nat := (Arm64.fpAdd p false (bv a) (bv b)).1.toNat

def fsub (p : FpPrec) (a b : Nat) : Nat := (Arm64.fpSub p false (bv a) (bv b)).1.toNat

def fdiv (p : FpPrec) (a b : Nat) : Nat := (Arm64.fpDiv p false (bv a) (bv b)).1.toNat

def one (p : FpPrec) (a : Nat) (f : Bool → Int → Nat → Nat) : Nat :=
  if Arm64.fpIsNan p (bv a) then (Arm64.fpQuietNan p false (bv a)).toNat
  else if Arm64.fpIsInf p (bv a) || Arm64.fpIsZero p (bv a) then a
  else let (s, x, m) := Arm64.fpUnpackFinite p (bv a); f s x m

def round (mode : Nat) (p : FpPrec) (a : Nat) : Nat := one p a fun s x m =>
  if 0 ≤ x then a else
    let k := (-x).toNat
    let q := m >>> k
    let r := m % 2 ^ k
    let up := match mode with
      | 0 => decide (2 ^ (k - 1) < r) || (r == 2 ^ (k - 1) && q % 2 == 1)
      | 1 => !s && r != 0
      | 2 => s && r != 0
      | 3 => false
      | _ => decide (2 ^ (k - 1) ≤ r)
    (Arm64.fpPackFinite p s 0 (if up then q + 1 else q) false).1.toNat

def convert (p q : FpPrec) (a : Nat) : Nat :=
  let sign := if Arm64.fpSign p (bv a) then q.signBitMask.toNat else 0
  if Arm64.fpIsNan p (bv a) then
    let f := a % 2 ^ p.fracBits
    let f := if p.fracBits ≤ q.fracBits then f <<< (q.fracBits - p.fracBits) else f >>> (p.fracBits - q.fracBits)
    sign ||| q.posInf.toNat ||| q.qnanBitNat ||| f
  else if Arm64.fpIsInf p (bv a) then sign ||| q.posInf.toNat
  else if Arm64.fpIsZero p (bv a) then sign
  else let (s, x, m) := Arm64.fpUnpackFinite p (bv a); (Arm64.fpPackFinite q s x m false).1.toNat

def rootN (x : Nat) : Nat → Nat → Nat
  | 0, r => r
  | k + 1, r => let t := r ||| 1 <<< k; rootN x k (if t * t ≤ x then t else r)

def sqrt (p : FpPrec) (a : Nat) : Nat :=
  if Arm64.fpSign p (bv a) && !Arm64.fpIsNan p (bv a) && !Arm64.fpIsZero p (bv a) then p.defaultNan.toNat
  else one p a fun _ x m =>
    let k := if (x - 120) % 2 == 0 then 120 else 121
    let r := rootN (m <<< k) 90 0
    (Arm64.fpPackFinite p false ((x - k) / 2) r (r * r != m <<< k)).1.toNat

def fsame (u hi : Bool) (op : Nat) (p : FpPrec) (e : Nat) : Option (Nat → Nat → Nat → Nat) :=
  match u, op with
  | false, 24 => some fun _ a b => fnum (!hi) p a b
  | false, 25 => some fun d a b => fma p d (if hi then fneg p a else a) b
  | false, 26 => some fun _ a b => if hi then fsub p a b else fadd p a b
  | false, 28 => if hi then none else some fun _ a b => ones e (feq p a b)
  | false, 30 => some fun _ a b => if hi then fmin p a b else fmax p a b
  | true, 26 => if hi then some fun _ a b => fabs p (fsub p a b) else none
  | true, 27 => if hi then none else some fun _ a b => fmul p a b
  | true, 28 => some fun _ a b => ones e (if hi then fgt p a b else fge p a b)
  | true, 29 => some fun _ a b => ones e (if hi then fgt p (fabs p a) (fabs p b) else fge p (fabs p a) (fabs p b))
  | true, 31 => if hi then none else some fun _ a b => fdiv p a b
  | _, _ => none

def fromInt (u : Bool) (p : FpPrec) (e a : Nat) : Nat :=
  let x := ext u e a
  (Arm64.fpPackFinite p (decide (x < 0)) 0 x.natAbs false).1.toNat

def misc (u hi : Bool) (op e : Nat) : Option (Nat → Nat) :=
  let x := sg e
  let p := prec e
  match u, op with
  | false, 8 => some fun a => ones e (decide (0 < x a))
  | true, 8 => some fun a => ones e (decide (0 ≤ x a))
  | false, 9 => some fun a => ones e (a == 0)
  | true, 9 => some fun a => ones e (decide (x a ≤ 0))
  | false, 10 => some fun a => ones e (decide (x a < 0))
  | false, 11 => some fun a => (x a).natAbs
  | true, 11 => some fun a => un e (-(x a))
  | false, 12 => some fun a => ones e (fgt p a 0)
  | true, 12 => some fun a => ones e (fge p a 0)
  | false, 13 => some fun a => ones e (feq p a 0)
  | true, 13 => some fun a => ones e (fge p 0 a)
  | false, 14 => some fun a => ones e (fgt p 0 a)
  | false, 15 => some fun a => fabs p a
  | true, 15 => some fun a => fneg p a
  | u, 29 => if hi then none else some fun a => fromInt u p e a
  | true, 31 => if hi then some fun a => sqrt p a else none
  | _, _ => none

def upper (q : Bool) (d : BitVec 128) (r : Nat) : BitVec 128 :=
  if q then BitVec.ofNat 128 (d.toNat % 2 ^ 64 ||| (r % 2 ^ 64) <<< 64) else BitVec.ofNat 128 (r % 2 ^ 64)

def immOf (op : Bool) (cm imm : Nat) : Nat :=
  let rep (e x : Nat) : Nat := packN e (fun _ => x) (64 / e)
  match cm / 2 with
  | 0 => rep 32 imm
  | 1 => rep 32 (imm <<< 8)
  | 2 => rep 32 (imm <<< 16)
  | 3 => rep 32 (imm <<< 24)
  | 4 => rep 16 imm
  | 5 => rep 16 (imm <<< 8)
  | 6 => if cm % 2 == 0 then rep 32 (imm <<< 8 ||| 0xff) else rep 32 (imm <<< 16 ||| 0xffff)
  | _ =>
    if cm % 2 == 0 then (if op then packN 8 (fun i => if imm.testBit i then 0xff else 0) 8 else rep 8 imm)
    else if op then (Arm64.fpExpandImm .f64 (BitVec.ofNat 8 imm)).toNat
    else rep 32 (Arm64.fpExpandImm .f32 (BitVec.ofNat 8 imm)).toNat

def modImm (op : Bool) (cm imm : Nat) (d : BitVec 128) : BitVec 128 :=
  let i := immOf op cm imm
  let i := i ||| i <<< 64
  let m := 2 ^ 128 - 1
  BitVec.ofNat 128 (if cm % 2 == 1 && cm < 12 then (if op then d.toNat &&& (i ^^^ m) else d.toNat ||| i)
    else if op && cm < 14 then i ^^^ m else i)

def cut (q : Bool) (v : BitVec 128) : BitVec 128 := if q then v else BitVec.ofNat 128 (v.toNat % 2 ^ 64)

abbrev File := Nat → BitVec 128

def shImm (q u : Bool) (op hb : Nat) (n d : Nat) : Option (File → BitVec 128) :=
  let e := 8 <<< (hb / 8).log2
  let right := 2 * e - hb
  let left := hb - e
  let k := (if q then 128 else 64) / e
  let x := ext u e
  let lanes (f : Nat → Nat → Nat) : Option (File → BitVec 128) := some fun v => pack e k fun i => f (lane e (v d) i) (lane e (v n) i)
  let r (a : Nat) : Nat := un e ((x a + (2 ^ (right - 1) : Nat)) / ((2 ^ right : Nat) : Int))
  match op with
  | 0 => lanes fun _ a => shifted e (x a) (-(right : Int))
  | 2 => lanes fun d a => d + shifted e (x a) (-(right : Int))
  | 4 => lanes fun _ a => r a
  | 6 => lanes fun d a => d + r a
  | 8 => if u then lanes fun d a => d / 2 ^ (e - right) * 2 ^ (e - right) + a / 2 ^ right else none
  | 10 => if u then lanes fun d a => d % 2 ^ left + a * 2 ^ left else lanes fun _ a => a * 2 ^ left
  | 16 => if u then none else some fun v => upper q (v d) (packN e (fun i => lane (2 * e) (v n) i / 2 ^ right) (64 / e))
  | 17 => if u then none else some fun v => upper q (v d) (packN e (fun i => (lane (2 * e) (v n) i + 2 ^ (right - 1)) / 2 ^ right) (64 / e))
  | 20 => some fun v => pack (2 * e) (64 / e) fun i => shifted (2 * e) (x (lane e (v n) (i + if q then 64 / e else 0))) left
  | _ => none

def differ (q u : Bool) (op e n m d : Nat) : Option (File → BitVec 128) :=
  let o := if q then 64 / e else 0
  let x := ext u e
  let t := 2 * e
  let long (f : Nat → Int → Int → Int) : Option (File → BitVec 128) :=
    some fun v => pack t (64 / e) fun i => un t (f (lane t (v d) i) (x (lane e (v n) (i + o))) (x (lane e (v m) (i + o))))
  let half (f : Nat → Nat → Int) : Option (File → BitVec 128) :=
    some fun v => upper q (v d) (packN e (fun i => un t (f (lane t (v n) i) (lane t (v m) i) + if u then (2 ^ (e - 1) : Nat) else 0) / 2 ^ e) (64 / e))
  match op with
  | 0 => long fun _ a b => a + b
  | 1 => some fun v => pack t (64 / e) fun i => un t ((lane t (v n) i : Int) + x (lane e (v m) (i + o)))
  | 2 => long fun _ a b => a - b
  | 3 => some fun v => pack t (64 / e) fun i => un t ((lane t (v n) i : Int) - x (lane e (v m) (i + o)))
  | 4 => half fun a b => (a : Int) + b
  | 5 => long fun d a b => (d : Int) + gap a b
  | 6 => half fun a b => (a : Int) - b
  | 7 => long fun _ a b => gap a b
  | 8 => long fun d a b => (d : Int) + a * b
  | 10 => long fun d a b => (d : Int) - a * b
  | 12 => long fun _ a b => a * b
  | _ => none

def element (q u : Bool) (op sz n d : Nat) (w : BitVec 32) : Option (File → BitVec 128) :=
  let h := if w.getLsbD 11 then 1 else 0
  let l := if w.getLsbD 21 then 1 else 0
  let mb := if w.getLsbD 20 then 1 else 0
  let e := 8 <<< sz
  let m := if sz = 1 then (w.extractLsb' 16 4).toNat else (w.extractLsb' 16 5).toNat
  let j := if sz = 1 then 4 * h + 2 * l + mb else if sz = 2 then 2 * h + l else h
  let k := (if q then 128 else 64) / e
  let p := prec e
  let o := if q then 64 / e else 0
  let x := ext u e
  let lanes (f : Nat → Nat → Nat → Nat) : Option (File → BitVec 128) := some fun v => pack e k fun i => f (lane e (v d) i) (lane e (v n) i) (lane e (v m) j)
  let long (f : Nat → Int → Int → Int) : Option (File → BitVec 128) :=
    some fun v => pack (2 * e) (64 / e) fun i => un (2 * e) (f (lane (2 * e) (v d) i) (x (lane e (v n) (i + o))) (x (lane e (v m) j)))
  match u, op with
  | false, 8 => lanes fun _ a b => a * b
  | true, 0 => lanes fun d a b => d + a * b
  | true, 4 => lanes fun d a b => un e ((d : Int) - a * b)
  | false, 1 => lanes fun d a b => fma p d a b
  | false, 5 => lanes fun d a b => fma p d (fneg p a) b
  | false, 9 => lanes fun _ a b => fmul p a b
  | _, 2 => long fun d a b => (d : Int) + a * b
  | _, 6 => long fun d a b => (d : Int) - a * b
  | _, 10 => long fun _ a b => a * b
  | _, _ => none

def narrow (q u : Bool) (op sz n d : Nat) : Option (File → BitVec 128) :=
  let e := 8 <<< sz
  let o := if q then 64 / e else 0
  let t := 2 * e
  let k := (if q then 128 else 64) / t
  match u, op with
  | _, 2 => some fun v => pack t k (fun i => un t (ext u e (lane e (v n) (2 * i)) + ext u e (lane e (v n) (2 * i + 1))))
  | _, 6 => some fun v => pack t k (fun i => un t ((lane t (v d) i : Int) + ext u e (lane e (v n) (2 * i)) + ext u e (lane e (v n) (2 * i + 1))))
  | false, 18 => some fun v => upper q (v d) (packN e (fun i => lane t (v n) i) (64 / e))
  | true, 19 => some fun v => pack t (64 / e) fun i => lane e (v n) (i + o) * 2 ^ e
  | false, 22 => if sz = 1 then some fun v => upper q (v d) (packN 32 (fun i => convert .f64 .f32 (lane 64 (v n) i)) 2) else none
  | false, 23 => if sz = 1 then some fun v => pack 64 2 fun i => convert .f32 .f64 (lane 32 (v n) (i + if q then 2 else 0)) else none
  | _, _ => none

def scalar (w : BitVec 32) (n m a : Nat) : Option (File → BitVec 128) :=
  let p : FpPrec := if w.getLsbD 22 then .f64 else .f32
  let e := if w.getLsbD 22 then 64 else 32
  let f1 (f : Nat → Nat) : Option (File → BitVec 128) := some fun v => pack e 1 fun _ => f (lane e (v n) 0)
  let f2 (f : Nat → Nat → Nat) : Option (File → BitVec 128) := some fun v => pack e 1 fun _ => f (lane e (v n) 0) (lane e (v m) 0)
  if w.getLsbD 23 then none
  else if w &&& 0xff207c00#32 == 0x1e204000#32 then
    match (w.extractLsb' 15 6).toNat with
    | 0 => f1 id
    | 1 => f1 (fabs p)
    | 2 => f1 (fneg p)
    | 3 => f1 (sqrt p)
    | 4 => if e = 64 then some fun v => pack 32 1 fun _ => convert .f64 .f32 (lane 64 (v n) 0) else none
    | 5 => if e = 32 then some fun v => pack 64 1 fun _ => convert .f32 .f64 (lane 32 (v n) 0) else none
    | 8 => f1 (round 0 p)
    | 9 => f1 (round 1 p)
    | 10 => f1 (round 2 p)
    | 11 => f1 (round 3 p)
    | 12 => f1 (round 4 p)
    | 14 => f1 (round 0 p)
    | 15 => f1 (round 0 p)
    | _ => none
  else if w &&& 0xff200c00#32 == 0x1e200800#32 then
    match (w.extractLsb' 12 4).toNat with
    | 4 => f2 (fmax p)
    | 5 => f2 (fmin p)
    | 6 => f2 (fnum true p)
    | 7 => f2 (fnum false p)
    | _ => none
  else if w &&& 0xff000000#32 == 0x1f000000#32 then
    let o1 := w.getLsbD 21
    let o0 := w.getLsbD 15
    some fun v => pack e 1 fun _ =>
      let x := lane e (v n) 0
      let c := lane e (v a) 0
      fma p (if o1 then fneg p c else c) (if o1 != o0 then fneg p x else x) (lane e (v m) 0)
  else none

def across (q u : Bool) (op e n : Nat) : Option (File → BitVec 128) :=
  let k := (if q then 128 else 64) / e
  let sum (v : File) : Int := (List.range k).foldl (fun s i => s + ext u e (lane e (v n) i)) 0
  let best (f : Int → Int → Int) (v : File) : Int := (List.range k).foldl (fun s i => f s (ext u e (lane e (v n) i))) (ext u e (lane e (v n) 0))
  match u, op with
  | _, 3 => some fun v => pack (2 * e) 1 fun _ => un (2 * e) (sum v)
  | false, 27 => some fun v => pack e 1 fun _ => un e (sum v)
  | _, 10 => some fun v => pack e 1 fun _ => un e (best (fun a b => if a ≤ b then b else a) v)
  | _, 26 => some fun v => pack e 1 fun _ => un e (best (fun a b => if a ≤ b then a else b) v)
  | _, _ => none

def wide (w : BitVec 32) : Option (File → BitVec 128) :=
  let q := w.getLsbD 30
  let u := w.getLsbD 29
  let sz := (w.extractLsb' 22 2).toNat
  let e := 8 <<< sz
  let d := (w.extractLsb' 0 5).toNat
  let n := (w.extractLsb' 5 5).toNat
  let m := (w.extractLsb' 16 5).toNat
  let a := (w.extractLsb' 10 5).toNat
  let size := if q then 128 else 64
  let op5 := (w.extractLsb' 11 5).toNat
  let opm := (w.extractLsb' 12 5).toNat
  let hi := decide (sz ≥ 2)
  let fe := if sz % 2 = 1 then 64 else 32
  if w &&& 0x9f800400#32 == 0x0f000400#32 then
    let hb := (w.extractLsb' 16 7).toNat
    if hb < 8 then
      if w.getLsbD 11 then none
      else some fun v => cut q (modImm u (w.extractLsb' 12 4).toNat ((w.extractLsb' 16 3).toNat * 32 + n) (v d))
    else shImm q u op5 hb n d
  else if w &&& 0x9f200400#32 == 0x0e200400#32 then
    if op5 = 3 then some fun v => cut q (BitVec.ofNat 128 (bitwise u sz (v d).toNat (v n).toNat (v m).toNat))
    else if op5 ≥ 24 then (fsame u hi op5 (prec fe) fe).map fun f v => pack fe (size / fe) fun i => f (lane fe (v d) i) (lane fe (v n) i) (lane fe (v m) i)
    else match pairs u op5 e with
      | some f => some fun v => pack e (size / e) fun i =>
        let r := if 2 * i < size / e then n else m
        let i := if 2 * i < size / e then i else i - size / e / 2
        f (lane e (v r) (2 * i)) (lane e (v r) (2 * i + 1))
      | none => (same u op5 e).map fun f v => pack e (size / e) fun i => f (lane e (v d) i) (lane e (v n) i) (lane e (v m) i)
  else if w &&& 0x9f200c00#32 == 0x0e200000#32 then differ q u (w.extractLsb' 12 4).toNat e n m d
  else if w &&& 0x9f3e0c00#32 == 0x0e200800#32 then
    match narrow q u opm sz n d with
    | some f => some f
    | none =>
      let t := if opm ≥ 12 then fe else e
      (misc u hi opm t).map fun f v => pack t (size / t) fun i => f (lane t (v n) i)
  else if w &&& 0x9f3e0c00#32 == 0x0e300800#32 then across q u opm e n
  else if w &&& 0x9f000400#32 == 0x0f000000#32 then element q u (w.extractLsb' 12 4).toNat sz n d w
  else if w &&& 0xbfe08c00#32 == 0x0e000000#32 then
    let r := (w.extractLsb' 13 2).toNat + 1
    let keep := w.getLsbD 12
    some fun v => pack 8 (size / 8) fun i =>
      let j := lane 8 (v m) i
      if j < 16 * r then lane 8 (v ((n + j / 16) % 32)) (j % 16) else if keep then lane 8 (v d) i else 0
  else if w &&& 0xdf200400#32 == 0x5e200400#32 then
    if op5 < 20 && op5 != 3 then (same u op5 e).map fun f v => pack e 1 fun _ => f (lane e (v d) 0) (lane e (v n) 0) (lane e (v m) 0)
    else (fsame u hi op5 (prec fe) fe).map fun f v => pack fe 1 fun _ => f (lane fe (v d) 0) (lane fe (v n) 0) (lane fe (v m) 0)
  else if w &&& 0xdf3e0c00#32 == 0x5e200800#32 then
    let t := if opm ≥ 12 then fe else e
    (misc u hi opm t).map fun f v => pack t 1 fun _ => f (lane t (v n) 0)
  else if w &&& 0xffe0fc00#32 == 0x5e000400#32 then
    let k := if w.getLsbD 16 then 0 else if w.getLsbD 17 then 1 else if w.getLsbD 18 then 2 else 3
    some fun v => pack (8 <<< k) 1 fun _ => lane (8 <<< k) (v n) (m / 2 ^ (k + 1))
  else scalar w n m a

end Wide

end A64Run

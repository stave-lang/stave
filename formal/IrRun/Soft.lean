import Ir
set_option autoImplicit false

namespace Ir.Soft

structure Fmt where
  prec : Nat
  ebits : Nat

def fmt : FltW → Fmt | .f16 => ⟨11, 5⟩ | .bf16 => ⟨8, 8⟩ | .f32 => ⟨24, 8⟩ | .f64 => ⟨53, 11⟩

namespace Fmt

def mant (f : Fmt) : Nat := f.prec - 1
def sign (f : Fmt) (neg : Bool) : Nat := if neg then 2 ^ (f.mant + f.ebits) else 0
def full (f : Fmt) : Nat := 2 ^ f.ebits - 1
def low (f : Fmt) : Int := 2 - (2 ^ (f.ebits - 1) : Nat) - f.mant
def inf (f : Fmt) (neg : Bool) : Nat := f.sign neg + f.full * 2 ^ f.mant
def nan (f : Fmt) : Nat := f.inf true + 2 ^ (f.mant - 1)

end Fmt

inductive Num | nan | inf (neg : Bool) | fin (neg : Bool) (m : Nat) (e : Int)

def Fmt.neg? (f : Fmt) (b : Nat) : Bool := b.testBit (f.mant + f.ebits)

def Fmt.read (f : Fmt) (b : Nat) : Num :=
  let neg := f.neg? b
  let ex := b / 2 ^ f.mant % 2 ^ f.ebits
  let fr := b % 2 ^ f.mant
  if ex = f.full then if fr = 0 then .inf neg else .nan
  else if ex = 0 then .fin neg fr f.low
  else .fin neg (fr + 2 ^ f.mant) (f.low + ex - 1)

def Fmt.isNan (f : Fmt) (b : Nat) : Bool := match f.read b with | .nan => true | _ => false

def Fmt.quiet (f : Fmt) (b : Nat) : Nat := b ||| 2 ^ (f.mant - 1)

def Fmt.round (f : Fmt) (neg : Bool) (m : Nat) (e : Int) (sticky : Bool := false) : Nat :=
  if m = 0 then f.sign neg else
  let q := max (e + (m.log2 + 1 : Nat) - f.prec) f.low
  let m := if q ≤ e then m * 2 ^ (e - q).toNat else
    let s := (q - e).toNat
    let d := m / 2 ^ s
    let r := m % 2 ^ s
    let half := 2 ^ (s - 1)
    if half < r || r == half && (sticky || d % 2 == 1) then d + 1 else d
  let (m, q) := if m = 2 ^ f.prec then (m / 2, q + 1) else (m, q)
  if m < 2 ^ f.mant then f.sign neg + m
  else
    let ex := (q - f.low + 1).toNat
    if f.full ≤ ex then f.inf neg else f.sign neg + ex * 2 ^ f.mant + (m - 2 ^ f.mant)

def Fmt.pick (f : Fmt) (a b : Nat) : Nat := if f.isNan a then f.quiet a else if f.isNan b then f.quiet b else f.nan

def signed (neg : Bool) (m : Nat) : Int := if neg then -m else m

def Fmt.sum (f : Fmt) (na : Bool) (ma : Nat) (ea : Int) (nb : Bool) (mb : Nat) (eb : Int) : Nat :=
  let e := min ea eb
  let z := signed na (ma * 2 ^ (ea - e).toNat) + signed nb (mb * 2 ^ (eb - e).toNat)
  if z = 0 then f.sign (na && nb) else f.round (z < 0) z.natAbs e

def Fmt.flip (f : Fmt) (a : Nat) : Nat := if f.neg? a then a - f.sign true else a + f.sign true

def Fmt.add (f : Fmt) (a b : Nat) : Nat :=
  match f.read a, f.read b with
  | .nan, _ | _, .nan => f.pick a b
  | .inf x, .inf y => if x == y then a else f.nan
  | .inf _, _ => a
  | _, .inf _ => b
  | .fin na ma ea, .fin nb mb eb => f.sum na ma ea nb mb eb

def Fmt.sub (f : Fmt) (a b : Nat) : Nat := if f.isNan a || f.isNan b then f.pick a b else f.add a (f.flip b)

def Fmt.mul (f : Fmt) (a b : Nat) : Nat :=
  match f.read a, f.read b with
  | .nan, _ | _, .nan => f.pick a b
  | .inf x, .inf y => f.inf (x != y)
  | .inf x, .fin y m _ | .fin y m _, .inf x => if m = 0 then f.nan else f.inf (x != y)
  | .fin na ma ea, .fin nb mb eb => f.round (na != nb) (ma * mb) (ea + eb)

def Fmt.div (f : Fmt) (a b : Nat) : Nat :=
  match f.read a, f.read b with
  | .nan, _ | _, .nan => f.pick a b
  | .inf _, .inf _ => f.nan
  | .inf x, .fin y _ _ => f.inf (x != y)
  | .fin x _ _, .inf y => f.sign (x != y)
  | .fin na ma ea, .fin nb mb eb =>
    if mb = 0 then if ma = 0 then f.nan else f.inf (na != nb)
    else
      let k := f.prec + 3 + mb.log2 - ma.log2
      let n := ma * 2 ^ k
      f.round (na != nb) (n / mb) (ea - k - eb) (n % mb != 0)

def rootFrom : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | k + 1, m, x => let y := (x + m / x) / 2; if y < x then rootFrom k m y else x

def root (m : Nat) : Nat := if m = 0 then 0 else rootFrom (m.log2 + 4) m (2 ^ (m.log2 / 2 + 1))

def Fmt.sqrt (f : Fmt) (a : Nat) : Nat :=
  match f.read a with
  | .nan => f.quiet a
  | .inf neg => if neg then f.nan else a
  | .fin neg m e =>
    if m = 0 then a else if neg then f.nan
    else
      let k := 2 * f.prec + 4
      let k := if (e - k) % 2 = 0 then k else k + 1
      let n := m * 2 ^ k
      let r := root n
      f.round false r ((e - k) / 2) (r * r != n)

def Fmt.rem (f : Fmt) (a b : Nat) : Nat :=
  match f.read a, f.read b with
  | .nan, _ | _, .nan => f.pick a b
  | .inf _, _ => f.nan
  | .fin _ _ _, .inf _ => a
  | .fin na ma ea, .fin _ mb eb =>
    if mb = 0 then f.nan
    else
      let e := min ea eb
      f.round na (ma * 2 ^ (ea - e).toNat % (mb * 2 ^ (eb - e).toNat)) e

def Fmt.fma (f : Fmt) (a b c : Nat) : Nat :=
  if f.isNan a || f.isNan b then f.pick a b else if f.isNan c then f.quiet c else
  match f.read a, f.read b, f.read c with
  | .fin na ma ea, .fin nb mb eb, .fin nc mc ec => f.sum (na != nb) (ma * mb) (ea + eb) nc mc ec
  | .fin _ _ _, .fin _ _ _, _ => c
  | _, _, k =>
    let p := f.mul a b
    match f.read p, k with
    | .nan, _ => f.nan
    | .inf x, .inf y => if x == y then p else f.nan
    | _, _ => p

def Fmt.order (f : Fmt) (a b : Nat) : Option Ordering :=
  match f.read a, f.read b with
  | .nan, _ | _, .nan => none
  | .inf x, .inf y => some (if x == y then .eq else if x then .lt else .gt)
  | .inf x, _ => some (if x then .lt else .gt)
  | _, .inf y => some (if y then .gt else .lt)
  | .fin na ma ea, .fin nb mb eb =>
    let e := min ea eb
    some (compare (signed na (ma * 2 ^ (ea - e).toNat)) (signed nb (mb * 2 ^ (eb - e).toNat)))

def Fmt.whole (f : Fmt) (o : FltOp) (a : Nat) : Nat :=
  match f.read a with
  | .nan => f.quiet a
  | .inf _ => a
  | .fin neg m e =>
    if 0 ≤ e then a
    else
      let k := (-e).toNat
      let d := m / 2 ^ k
      let r := m % 2 ^ k
      let half := 2 ^ (k - 1)
      let up := match o with
        | .floor => neg && r != 0
        | .ceil => !neg && r != 0
        | .round => half < r || r == half && d % 2 == 1
        | _ => false
      f.round neg (if up then d + 1 else d) 0

def Fmt.least (f : Fmt) (a b : Nat) : Nat :=
  match f.order a b with
  | some .lt => a
  | some .gt => b
  | _ => if f.neg? a then a else b

def Fmt.most (f : Fmt) (a b : Nat) : Nat :=
  match f.order a b with
  | some .lt => b
  | some .gt => a
  | _ => if f.neg? a then b else a

def Fmt.bin (f : Fmt) (o : FltOp) (a b : Nat) : Nat :=
  let some? := f.isNan a || f.isNan b
  match o with
  | .copysign => a % f.sign true + (if f.neg? b then f.sign true else 0)
  | .min => if some? then f.pick a b else f.least a b
  | .max => if some? then f.pick a b else f.most a b
  | .minNum | .maxNum =>
    if f.isNan a && f.isNan b then f.pick a b else if f.isNan a then b else if f.isNan b then a
    else if o == .minNum then f.least a b else f.most a b
  | _ => 0

def Fmt.trunc? (f : Fmt) (a : Nat) : Option (Int × Bool) :=
  match f.read a with
  | .fin neg m e => if 0 ≤ e then some (signed neg (m * 2 ^ e.toNat), true)
    else some (signed neg (m / 2 ^ (-e).toNat), m % 2 ^ (-e).toNat == 0)
  | _ => none

def Fmt.convert (f g : Fmt) (a : Nat) : Nat :=
  match f.read a with
  | .nan =>
    if g.prec = 8 then g.quiet (g.inf (f.neg? a)) else
    let p := a % 2 ^ f.mant
    let p := if f.mant ≤ g.mant then p * 2 ^ (g.mant - f.mant) else p / 2 ^ (f.mant - g.mant)
    g.quiet (g.inf (f.neg? a) + p)
  | .inf neg => g.inf neg
  | .fin neg m e => g.round neg m e

inductive El | int (t : IT) | flt (w : FltW)

def El.bytes : El → Nat | .int t => t.bits / 8 | .flt w => w.bytes

def el : Key → El
  | .float w => .flt w
  | .bool => .int ⟨false, 8⟩
  | k => .int k.it

def convert (c : Cast) (s d : El) (x : Nat) : Option Nat :=
  match s, d with
  | .int s, .int d =>
    let z := s.wrap x
    match c with
    | .sat => some (d.rep (d.clamp z))
    | .try => if d.fits z then some (d.rep z) else none
    | _ => some (d.rep z)
  | .int s, .flt w =>
    let z := s.wrap x
    let f := fmt w
    let r := f.round (z < 0) z.natAbs 0
    if c == .try then (if f.trunc? r = some (z, true) then some r else none) else some r
  | .flt w, .int d =>
    let f := fmt w
    match f.read x, f.trunc? x with
    | _, some (z, whole) => if c == .try then (if whole && d.fits z then some (d.rep z) else none) else some (d.rep (d.clamp z))
    | .inf neg, _ => if c == .try then none else some (d.rep (if neg then d.lo else d.hi))
    | _, _ => if c == .try then none else some 0
  | .flt v, .flt w =>
    if v = w then some x else
    let r := (fmt v).convert (fmt w) x
    if c == .try then
      if (fmt v).isNan x || (fmt w).order r ((fmt v).convert (fmt w) x) == some .eq && (fmt v).order ((fmt w).convert (fmt v) r) x == some .eq
      then some r else none
    else some r

def clmul (a b : Nat) : Nat := (List.range 64).foldl (fun r i => if b.testBit i then r ^^^ (a <<< i) else r) 0

def arith (e : El) (o : Arith) (a b : Nat) : Except TrapKind Nat :=
  match e with
  | .int t => match o.run t (t.wrap a) (t.wrap b) with
    | .ok z => .ok (t.rep z)
    | .trap k => .error k
  | .flt w =>
    let f := fmt w
    .ok (match o with
      | .add => f.add a b
      | .sub => f.sub a b
      | .mul => f.mul a b
      | .div => f.div a b
      | .rem => f.rem a b
      | .neg => f.flip a
      | _ => 0)

def total (e : El) (o : Total) (a b : Nat) : Nat :=
  match e with
  | .int t => t.rep (match o with
    | .eq => if t.wrap a = t.wrap b then 1 else 0
    | .ne => if t.wrap a = t.wrap b then 0 else 1
    | o => o.int t (t.wrap a) (t.wrap b))
  | .flt w =>
    let r := (fmt w).order a b
    let t : Bool := match o with
      | .eq => r == some .eq
      | .ne => r != some .eq
      | .lt => r == some .lt
      | .le => r == some .lt || r == some .eq
      | .gt => r == some .gt
      | .ge => r == some .gt || r == some .eq
      | _ => false
    if t then 1 else 0

def least (e : El) (a b : Nat) : Nat :=
  match e with | .int t => t.rep (min (t.wrap a) (t.wrap b)) | .flt w => (fmt w).bin .min a b
def most (e : El) (a b : Nat) : Nat :=
  match e with | .int t => t.rep (max (t.wrap a) (t.wrap b)) | .flt w => (fmt w).bin .max a b

def tree (f : Nat → Nat → Nat) : Nat → List Nat → Nat
  | 0, l => l.headD 0
  | n + 1, l => if l.length ≤ 1 then l.headD 0 else tree f n ((l.take (l.length / 2)).zipWith f (l.drop (l.length / 2)))

def scan (f : Nat → Nat → Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => (xs.foldl (fun p y => let z := f p.1 y; (z, z :: p.2)) (x, [x])).2.reverse

structure Vec where
  el : El
  n : Nat

def shape (T : Types) : Key → Vec
  | .vec t n => ⟨el (T.key t), n⟩
  | .mask w n => ⟨.int ⟨false, w⟩, n⟩
  | k => ⟨el k, 1⟩

def lanes (v : Vec) (x : Val) : List Nat :=
  match x with
  | .bits bs => (List.range v.n).map fun i => nat ((bs.drop (i * v.el.bytes)).take v.el.bytes)
  | x => match v.el with
    | .int t => [t.rep x.toInt]
    | .flt _ => [0]

def pack (v : Vec) (xs : List Nat) : List UInt8 := xs.flatMap (bytes v.el.bytes)

def flags (v : Vec) (xs : List Bool) : List UInt8 := xs.flatMap fun b => List.replicate v.el.bytes (if b then 0xff else 0)

def option (T : Types) (k : Key) (r : Option (List UInt8)) : List UInt8 :=
  let t := (T.keys.findIdx? (· == k)).getD 0
  let vs := match T.shape t with | .enum vs => vs | .struct _ => []
  let i := (vs.findIdx? fun v => v.length == if r.isSome then 1 else 0).getD 0
  let pay := match r with
    | some bs => [T.load ((vs.getD i []).headD 0) fun j => bs.getD j 0]
    | none => []
  (T.store t (.enm i pay)).map (·.getD 0)

def payload (T : Types) (k : Key) : Key :=
  match T.shape ((T.keys.findIdx? (· == k)).getD 0) with
  | .enum vs => T.key (((vs.find? (·.length == 1)).getD []).headD 0)
  | .struct _ => k

def sequence {α : Type} (l : List (Option α)) : Option (List α) := l.mapM id

def lane (T : Types) (o : LaneOp) (ks : List Key) (as : List Val) : Except TrapKind (List UInt8) :=
  let rk := ks.headD .bool
  let k := fun i => ks.getD (i + 1) .bool
  let r := shape T rk
  let s := fun i => shape T (k i)
  let x := fun i => lanes (s i) (as.getD i (.int 0))
  let int := fun i => (as.getD i (.int 0)).toInt
  let e := (s 0).el
  let f1 := fun (f : Nat → Nat) => .ok (pack r ((x 0).map f))
  let f2 := fun (f : Nat → Nat → Nat) => .ok (pack r ((x 0).zipWith f (x 1)))
  let flt := fun (o : FltOp) => f1 fun a => match e with | .flt w => (fmt w).whole o a | _ => a
  let fbin := fun (o : FltOp) => f2 fun a b => match e with | .flt w => (fmt w).bin o a b | _ => 0
  let i1 := fun (o : Total) => f1 fun a => total e o a 0
  let i2 := fun (o : Total) => f2 fun a b => total e o a b
  let amount := fun i => if (s 1).n = 1 then (match e with | .int t => t.rep (int 1) | _ => 0) else (x 1).getD i 0
  let shift := fun (o : Arith) => ((x 0).zipIdx.mapM fun p =>
      if (s 1).n = 1 && !(0 ≤ int 1 && int 1 < (8 * e.bytes : Nat)) then .error .overflow else arith e o p.1 (amount p.2)).map (pack r)
  let shiftW := fun (o : Total) => .ok (pack r ((x 0).zipIdx.map fun p => total e o p.1 (amount p.2)))
  let cmp := fun (o : Total) => .ok (flags r ((x 0).zipWith (fun a b => total e o a b != 0) (x 1)))
  let checked := fun (o : Arith) => .ok (option T rk
      ((sequence ((x 0).zipWith (fun a b => (arith e o a b).toOption) (x 1))).map (pack (s 0))))
  let cast := fun (c : Cast) => .ok (pack r ((x 0).map fun a => (convert c e r.el a).getD 0))
  let on := fun i => (x i).map (· != 0)
  let wide := fun (a : Nat) => match e with | .int t => t.wrap a | _ => 0
  let put := fun (z : Int) => match r.el with | .int t => t.rep z | _ => 0
  let half := r.n
  match o with
  | .maskAll => .ok (flags r (List.replicate r.n true))
  | .maskNone => .ok (flags r (List.replicate r.n false))
  | .vecSplat => .ok (pack r (List.replicate r.n (match as.getD 0 (.int 0) with
      | .bits bs => nat bs
      | v => (match r.el with | .int t => t.rep v.toInt | _ => 0))))
  | .vecNeg => f1 fun a => match e with | .flt w => (fmt w).flip a | _ => a
  | .vecAbs => f1 fun a => match e with | .flt w => a % (fmt w).sign true | _ => a
  | .vecSqrt => f1 fun a => match e with | .flt w => (fmt w).sqrt a | _ => a
  | .vecFloor => flt .floor
  | .vecCeil => flt .ceil
  | .vecRound => flt .round
  | .vecTrunc => flt .trunc
  | .vecAbsWrap => f1 fun a => match e with | .int t => t.rep (t.wrap a).natAbs | _ => a
  | .vecPopcount => i1 .popcount
  | .vecClz => i1 .clz
  | .vecNot => i1 .not
  | .vecBswap => i1 .bswap
  | .vecReverseBits => i1 .reverseBits
  | .vecReduceAdd => .ok (pack r [tree (fun a b => (arith e .add a b).toOption.getD 0) 7 (x 0)])
  | .vecReduceAddWrap => .ok (pack r [tree (total e .addWrap) 7 (x 0)])
  | .vecReduceMin => .ok (pack r [tree (least e) 7 (x 0)])
  | .vecReduceMax => .ok (pack r [tree (most e) 7 (x 0)])
  | .vecReduceAnd => .ok (pack r [tree (total e .and) 7 (x 0)])
  | .vecReduceOr => .ok (pack r [tree (total e .or) 7 (x 0)])
  | .vecScanAdd => .ok (pack r (scan (fun a b => (arith e .add a b).toOption.getD 0) (x 0)))
  | .vecScanAddWrap => .ok (pack r (scan (total e .addWrap) (x 0)))
  | .vecCast => cast .exact
  | .vecCastWrap => cast .wrap
  | .vecCastSat => cast .sat
  | .vecCastRound => cast .round
  | .vecCastTry =>
    let p := shape T (payload T rk)
    .ok (option T rk ((sequence ((x 0).map (convert .try e p.el))).map (pack p)))
  | .vecBitcast | .vecSplit => .ok (match as.getD 0 (.int 0) with | .bits bs => bs | _ => [])
  | .vecWidenLo => .ok (pack r (((x 0).take half).map fun a => (convert .exact e r.el a).getD 0))
  | .vecWidenHi => .ok (pack r (((x 0).drop half).map fun a => (convert .exact e r.el a).getD 0))
  | .vecAddPairs => .ok (pack r ((List.range half).map fun j => put (wide ((x 0).getD (2 * j) 0) + wide ((x 0).getD (2 * j + 1) 0))))
  | .maskNot => .ok (flags r ((on 0).map (!·)))
  | .maskToBits => .ok (pack r [ofBits (on 0)])
  | .maskToVec => .ok (flags r (on 0))
  | .maskFirstN => .ok (flags r ((List.range r.n).map fun (i : Nat) => decide ((i : Int) < int 0)))
  | .maskRewiden => .ok (flags r (on 0))
  | .vecAdd => f2 fun a b => (arith e .add a b).toOption.getD 0
  | .vecSub => f2 fun a b => (arith e .sub a b).toOption.getD 0
  | .vecMul => f2 fun a b => (arith e .mul a b).toOption.getD 0
  | .vecDiv => f2 fun a b => (arith e .div a b).toOption.getD 0
  | .vecCopysign => fbin .copysign
  | .vecMin => f2 (least e)
  | .vecMax => f2 (most e)
  | .vecMinNum => fbin .minNum
  | .vecMaxNum => fbin .maxNum
  | .vecMinX86 => f2 fun a b => if total e .lt a b != 0 then a else b
  | .vecMaxX86 => f2 fun a b => if total e .gt a b != 0 then a else b
  | .vecAddWrap => i2 .addWrap
  | .vecSubWrap => i2 .subWrap
  | .vecMulWrap => i2 .mulWrap
  | .vecAddSat => i2 .addSat
  | .vecSubSat => i2 .subSat
  | .vecMulSat => i2 .mulSat
  | .vecMulHi => f2 fun a b => match e with | .int t => t.rep (t.wrap a * t.wrap b / 2 ^ t.bits) | _ => 0
  | .vecCheckedAdd => checked .add
  | .vecCheckedSub => checked .sub
  | .vecCheckedMul => checked .mul
  | .vecDivLanes => (((x 0).zip (x 1)).mapM fun p => arith e .div p.1 p.2).map (pack r)
  | .vecDivConst => ((x 0).mapM fun a => arith e .div a (match e with | .int t => t.rep (int 1) | _ => 0)).map (pack r)
  | .vecAnd => i2 .and
  | .vecOr => i2 .or
  | .vecXor => i2 .xor
  | .vecAndnot => f2 fun a b => total e .and a (total e .not b 0)
  | .vecShl => shift .shl
  | .vecShr => shift .shr
  | .vecShlWrap => shiftW .shlWrap
  | .vecShrWrap => shiftW .shrWrap
  | .vecRotl => i2 .rotl
  | .vecRotr => i2 .rotr
  | .vecEq => cmp .eq
  | .vecNe => cmp .ne
  | .vecLt => cmp .lt
  | .vecLe => cmp .le
  | .vecGt => cmp .gt
  | .vecGe => cmp .ge
  | .vecReduceAddOrdered => .ok (pack r [(x 0).foldl (fun a b => (arith e .add a b).toOption.getD 0) ((x 1).headD 0)])
  | .vecJoin => .ok (pack r (x 0 ++ x 1))
  | .vecNarrowWrap => .ok (pack r ((x 0 ++ x 1).map fun a => (convert .wrap e r.el a).getD 0))
  | .vecNarrowSat => .ok (pack r ((x 0 ++ x 1).map fun a => (convert .sat e r.el a).getD 0))
  | .vecMulWideLo => .ok (pack r ((List.range half).map fun j => put (wide ((x 0).getD j 0) * wide ((x 1).getD j 0))))
  | .vecMulWideHi => .ok (pack r ((List.range half).map fun j =>
      put (wide ((x 0).getD (half + j) 0) * wide ((x 1).getD (half + j) 0))))
  | .vecDotPairsWrap => .ok (pack r ((List.range half).map fun j =>
      put (wide ((x 0).getD (2 * j) 0) * wide ((x 1).getD (2 * j) 0) +
        wide ((x 0).getD (2 * j + 1) 0) * wide ((x 1).getD (2 * j + 1) 0))))
  | .vecLookup => .ok (pack r ((x 1).map fun i => (x 0).getD i 0))
  | .vecLookup16 => .ok (pack r ((x 1).zipIdx.map fun p =>
      if p.1.testBit 7 then 0 else (x 0).getD (p.2 / 16 * 16 + p.1 % 16) 0))
  | .vecExtract => .ok (pack r [(x 0).getD (int 1).toNat 0])
  | .vecCompress =>
    let l := ((x 0).zip (on 1)).filterMap fun p => if p.2 then some p.1 else none
    .ok (pack r (l ++ List.replicate (r.n - l.length) 0))
  | .vecExpand => .ok (pack r ((on 1).foldl (fun p b =>
      if b then ((x 0).getD p.2 0 :: p.1, p.2 + 1) else (0 :: p.1, p.2)) (([] : List Nat), 0) |>.1.reverse))
  | .maskAnd => .ok (flags r ((on 0).zipWith (· && ·) (on 1)))
  | .maskOr => .ok (flags r ((on 0).zipWith (· || ·) (on 1)))
  | .maskXor => .ok (flags r ((on 0).zipWith (· != ·) (on 1)))
  | .vecFma => .ok (pack r (((x 0).zip ((x 1).zip (x 2))).map fun p => match e with
      | .flt w => (fmt w).fma p.1 p.2.1 p.2.2
      | _ => 0))
  | .maskSelect => .ok (pack r (((on 0).zip ((x 1).zip (x 2))).map fun p => if p.1 then p.2.1 else p.2.2))
  | .vecPermute => .ok (pack r ((as.drop 1).map fun i => (x 0).getD i.toInt.toNat 0))

def scalar (T : Types) (op : Op) (ks : List Key) (as : List Val) : Except TrapKind (List UInt8) :=
  let rk := ks.headD .bool
  let r := shape T rk
  let arg := fun i => match ks.getD (i + 1) .bool with | .int _ _ => ⟨.int ⟨true, 128⟩, 1⟩ | k => shape T k
  let s := arg 0
  let x := fun i => (lanes (arg i) (as.getD i (.int 0))).headD 0
  match op with
  | .arith o => (arith r.el o (x 0) (x 1)).map fun a => pack r [a]
  | .total o => .ok (pack ⟨.int ⟨false, 8⟩, 1⟩ [total s.el o (x 0) (x 1)])
  | .cast .try =>
    let p := shape T (payload T rk)
    .ok (option T rk ((convert .try s.el p.el (x 0)).map fun a => pack p [a]))
  | .cast c => .ok (pack r [(convert c s.el r.el (x 0)).getD 0])
  | .flt o => match s.el with
    | .int _ => .ok (pack r [if o == .clmul then clmul (x 0) (x 1) % 2 ^ 64 else clmul (x 0) (x 1) / 2 ^ 64])
    | .flt w =>
      let f := fmt w
      .ok (pack r [match o with
        | .abs => x 0 % f.sign true
        | .sqrt => f.sqrt (x 0)
        | .floor | .ceil | .round | .trunc => f.whole o (x 0)
        | .fma => f.fma (x 0) (x 1) (x 2)
        | _ => f.bin o (x 0) (x 1)])
  | _ => .ok []

def eval (T : Types) (op : Op) (ks : List Key) (as : List Val) : Except TrapKind (List UInt8) :=
  match op with
  | .lane o => lane T o ks as
  | .select => lane T .maskSelect ks as
  | op => scalar T op ks as

def read (a : Array UInt8) : Raw := fun i => a.getD i 0

def computes : Op → List Key → Bool
  | .arith .shl, _ | .arith .shr, _ | .arith .neg, _ => false
  | .arith _, _ => true
  | .flt o, _ => match o with
    | .clmul | .clmulHi | .abs | .copysign | .minNum | .maxNum => false
    | _ => true
  | .cast .exact, r :: a :: _ | .cast .round, r :: a :: _ => r != a
  | .lane o, ks => match o with
    | .vecCast | .vecCastRound => match ks with | r :: a :: _ => r != a | _ => false
    | .vecSqrt | .vecFloor | .vecCeil | .vecRound | .vecTrunc | .vecReduceAdd | .vecReduceMin | .vecReduceMax | .vecScanAdd
    | .vecWidenLo | .vecWidenHi | .vecAdd | .vecSub | .vecMul | .vecDiv | .vecMin | .vecMax | .vecReduceAddOrdered | .vecFma => true
    | _ => false
  | _, _ => false

def Fmt.dye (f : Fmt) (seed b : Nat) : Nat :=
  if f.isNan b then f.quiet (f.inf (seed.testBit 7) + seed / 256 % 2 ^ (f.mant - 1)) else b

def digest (as : List Val) : Nat :=
  as.foldl (fun n a => (n * 1000003 + match a with | .bits bs => nat bs | a => a.toInt.natAbs) % 2 ^ 512) 17

def dyed (T : Types) (seed : Nat) (ks : List Key) (as : List Val) (bs : List UInt8) : List UInt8 :=
  let v := shape T (ks.headD .bool)
  match v.el with
  | .flt w =>
    let n := (seed + digest as) * 6364136223846793005
    pack v ((lanes v (.bits bs)).zipIdx.map fun x => (fmt w).dye ((n + x.2 * 1442695040888963407) / 2 ^ 20) x.1)
  | .int _ => bs

def pure (seed : Nat) (T : Types) (op : Op) (ks : List Key) (as : List Val) : Raw :=
  read (match eval T op ks as with
    | .ok bs => (if seed != 0 && computes op ks then dyed T seed ks as bs else bs).toArray
    | .error _ => #[])

def trap (T : Types) (op : Op) (ks : List Key) (as : List Val) : Option TrapKind :=
  match eval T op ks as with | .ok _ => none | .error k => some k

end Ir.Soft

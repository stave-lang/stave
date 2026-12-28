import A64Leaf.Sym
import Ir.Act

set_option autoImplicit false

namespace Leaf

open A64Leaf (SymExpr SymCond SymBin SymUn SymCmp simpConst)

structure Out where
  traps : List (SymCond × Ir.TrapKind)
  val : SymExpr

def ovNarrow (op : SymBin) (n : Nat) (a b : SymExpr) : SymCond :=
  .cmp .ne .x (.un (.sext n) .x (.bin op .w a b)) (.bin op .x (.un (.sext n) .x a) (.un (.sext n) .x b))

namespace Arith

def zero : SymExpr := .const 0#64

def lit (z : Int) : SymExpr := .const (BitVec.ofInt 64 z)

def ext (s : Bool) (n : Nat) (e : SymExpr) : SymExpr := .un (if s then .sext n else .zext n) .x e

def norm (s : Bool) (n : Nat) (e : SymExpr) : SymExpr := if n < 64 then simpConst (ext s n e) else e

def bin (op : SymBin) (wd : A64.Width) (a b : SymExpr) : SymExpr := simpConst (.bin op wd a b)

def low (e : SymExpr) : SymExpr := .un (.zext 32) .x e

def topOf (s : Bool) (n : Nat) : Int := if s then 2 ^ (n - 1) - 1 else 2 ^ n - 1

def botOf (s : Bool) (n : Nat) : Int := if s then -(2 ^ (n - 1)) else 0

def highMask (n : Nat) : BitVec 64 := ~~~(BitVec.ofNat 64 (2 ^ n - 1))

def outArm (s : Bool) (n : Nat) (r : SymExpr) : SymCond :=
  if s then .cmp .ne .x (simpConst (ext true n r)) r
  else .cmp .ne .x (.bin .and .x r (.const (highMask n))) zero

def outX64 (s : Bool) (n : Nat) (r : SymExpr) : SymCond := .cmp .ne .x (simpConst (ext s n r)) r

def isLit : SymExpr → Bool
  | .const _ => true
  | _ => false

def litOf : SymExpr → Option (BitVec 64)
  | .const c => some c
  | _ => none

def imm12 (m : Nat) : Bool := decide (m < 4096) || (m % 4096 == 0 && decide (m < 2 ^ 24))

def negImm (s : Bool) (c : BitVec 64) : Bool :=
  s && decide (c.toInt < 0) && imm12 (-c.toInt).toNat

def over (r : SymExpr) (c : SymCond) : Out := ⟨[(c, .overflow)], r⟩

def immOrLow (b : SymExpr) : SymExpr :=
  match b with
  | .const c => if imm12 c.toNat then .const c else low b
  | _ => low (low b)

def addSubArm (sub s : Bool) (n : Nat) (a b : SymExpr) : Option Out :=
  let op : SymBin := if sub then .sub else .add
  if n < 32 then
    let r := bin op .x a b
    some (over r (outArm s n r))
  else if n = 32 then
    let x := low a
    let y := immOrLow b
    let c : SymCond := match sub, s with
      | false, true => .addOv .w x y
      | false, false => .addCarry .w x y
      | true, true => .subOv .w x y
      | true, false => .cmp .ult .w x y
    some (over (norm s 32 (bin op .w x y)) c)
  else
    let c : SymCond := match sub, s with
      | false, true => .addOv .x a b
      | false, false => .addCarry .x a b
      | true, true => .subOv .x a b
      | true, false => .cmp .ult .x a b
    some (over (bin op .x a b) c)

def fitsByte (e : SymExpr) : Bool :=
  match e with
  | .const c => decide (c.toNat < 128)
  | _ => true

def addSubX64 (sub s : Bool) (n : Nat) (a b : SymExpr) : Option Out :=
  let op : SymBin := if sub then .sub else .add
  if n < 32 then
    if s then
      let p := simpConst (ext false n a)
      let q := simpConst (ext false n b)
      some (over (norm true n (.bin op .w p q)) (ovNarrow op n p q))
    else if sub then
      some (over (bin op .w a b) (.cmp .ult .w a b))
    else
      let r := bin op .w a b
      let v := if n = 8 ∨ (fitsByte a && fitsByte b) = true then norm false n r else r
      some (over v (.cmp .ult .w (lit (topOf false n)) r))
  else none

def mulArm (s : Bool) (n : Nat) (a b : SymExpr) : Option Out :=
  if n = 64 then
    let r := bin .mul .x a b
    if s then some (over r (.cmp .ne .x (bin .smulh .x a b) (.bin .asr .x r (.const 63#64))))
    else some (over r (.cmp .ne .x (bin .umulh .x a b) zero))
  else if n = 32 then
    let r := bin .mul .x (ext s 32 (low a)) (ext s 32 (low b))
    some (over r (outArm s 32 r))
  else
    let r := bin .mul .x a b
    some (over r (outArm s n r))

def pow2 (k : Nat) : Bool := k != 0 && 2 ^ k.log2 == k

def mulConst64 (a : SymExpr) (c : BitVec 64) : Option Out :=
  let k := c.toNat
  if k = 0 then some ⟨[], zero⟩
  else if k = 1 then some ⟨[], a⟩
  else if k = 2 then some (over (bin .add .x a a) (.addCarry .x a a))
  else if pow2 k then
    some (over (bin .lsl .x a (.const (BitVec.ofNat 64 k.log2)))
      (.cmp .ne .x (bin .lsr .x a (.const (BitVec.ofNat 64 (64 - k.log2)))) zero))
  else if k < 2 ^ 31 then
    some (over (bin .mul .x a (.const c)) (.cmp .ult .x (.const (BitVec.ofNat 64 ((2 ^ 64 - 1) / k))) a))
  else none

def mulConst32 (n : Nat) (a : SymExpr) (c : BitVec 64) : Option Out :=
  let k := c.toNat
  if 1 < k ∧ k < 2 ^ 31 ∧ (n = 32 ∨ pow2 k = true) then
    let t : SymCond := .cmp .ult .w (.const (BitVec.ofNat 64 ((2 ^ n - 1) / k))) a
    if pow2 k then some (over (low (bin .lsl .w a (.const (BitVec.ofNat 64 k.log2)))) t)
    else some (over (bin .mul .w a (.const c)) t)
  else none

def mulX64 (s : Bool) (n : Nat) (a b : SymExpr) : Option Out :=
  if s then
    if n = 64 then some (over (bin .mul .x a b) (.mulOv true 64 a b))
    else if n = 32 then some (over (norm true 32 (bin .mul .w a b)) (.mulOv true 32 (simpConst (low a)) (simpConst (low b))))
    else
      let r := bin .mul .x a b
      some (over r (outX64 true n r))
  else
    let part := match litOf b with
      | some c => if n = 64 then mulConst64 a c else mulConst32 n a c
      | none => none
    match part with
    | some o => some o
    | none =>
      if n = 64 then some (over (bin .mul .x a b) (.mulOv false 64 a b))
      else
        let r := bin .mul .x a b
        if n = 32 then some (over r (outX64 false 32 r))
        else some (over r (.cmp .ult .w (lit (topOf false n)) (simpConst (low r))))

def ovArm (n : Nat) (a b : SymExpr) : SymCond :=
  .and (.cmp .eq .x (.bin .add .x b (.const 1#64)) zero) (.cmp .eq .x (.bin .sub .x a (lit (botOf true n))) zero)

def ovX64 (n : Nat) (a b : SymExpr) : SymCond :=
  .and (.cmp .eq .x a (lit (botOf true n))) (.cmp .eq .x b (lit (-1)))

def divTraps (x86 s : Bool) (n : Nat) (a b : SymExpr) : List (SymCond × Ir.TrapKind) :=
  let z : SymCond × Ir.TrapKind := (.cmp .eq .x b zero, .divByZero)
  if s then [z, (if x86 then ovX64 n a b else ovArm n a b, .overflow)] else [z]

def divVar (x86 rem s : Bool) (n : Nat) (a b : SymExpr) : Option Out :=
  let v :=
    if x86 then
      let op : SymBin := match rem, s with
        | false, false => .udiv
        | false, true => .sdiv
        | true, false => .umod
        | true, true => .smod
      if n ≤ 32 then (if s then norm true 32 (bin op .w a b) else bin op .w a b) else bin op .x a b
    else
      let q := bin (if s then .sdiv else .udiv) .x a b
      if rem then bin .sub .x a (.bin .mul .x q b) else q
  some ⟨divTraps x86 s n a b, v⟩

def divConst (rem : Bool) (a : SymExpr) (c : BitVec 64) : Option Out :=
  let k := c.toNat
  if k = 1 then some ⟨[], if rem then zero else a⟩
  else if pow2 k then
    some ⟨[], if rem then bin .and .x a (.const (BitVec.ofNat 64 (k - 1)))
      else bin .lsr .x a (.const (BitVec.ofNat 64 k.log2))⟩
  else none

def divPow (x86 rem : Bool) (a : SymExpr) (c : BitVec 64) : Option Out :=
  let k := c.toNat
  if k = 1 then some ⟨[], if rem then zero else a⟩
  else if pow2 k && decide (k < 2 ^ 31) then
    let bias := bin .lsr .x (bin .asr .x a (.const 63#64)) (.const (BitVec.ofNat 64 (64 - k.log2)))
    let sum := if x86 then bin .add .x bias a else bin .add .x a bias
    let q := bin .asr .x sum (.const (BitVec.ofNat 64 k.log2))
    some ⟨[], if rem then
      (if x86 then bin .sub .x a (bin .and .x sum (.const (BitVec.ofInt 64 (-(k : Int)))))
       else bin .sub .x a (.bin .mul .x q (.const c)))
      else q⟩
  else none

def chooseGo : Nat → Nat → Nat → Nat × Nat
  | 0, _, hi => (hi, 0)
  | s + 1, lo, hi => if lo / 2 < hi / 2 then chooseGo s (lo / 2) (hi / 2) else (hi, s + 1)

def chooseMul (k p : Nat) : Nat × Nat :=
  let l := (k - 1).log2 + 1
  chooseGo l (2 ^ (64 + l) / k) ((2 ^ (64 + l) + 2 ^ (64 + l - p)) / k)

def chooseMul32 (k p : Nat) : Nat × Nat :=
  let l := (k - 1).log2 + 1
  chooseGo l (2 ^ (32 + l) / k) ((2 ^ (32 + l) + 2 ^ (32 + l - p)) / k)

def hiMul (x86 : Bool) (op : SymBin) (a : SymExpr) (c : BitVec 64) : SymExpr :=
  if x86 then bin op .x (.const c) a else bin op .x a (.const c)

def shrOpt (op : SymBin) (e : SymExpr) (j : Nat) : SymExpr := if j = 0 then e else bin op .x e (.const (BitVec.ofNat 64 j))

def quoU (x86 : Bool) (n : Nat) (a : SymExpr) (k : Nat) : Option SymExpr :=
  let m := (chooseMul k n).1
  let sh := (chooseMul k n).2
  if decide (m < 2 ^ 64) && decide (sh < 64) && decide (2 ^ (64 + sh) ≤ m * k) && decide ((m * k - 2 ^ (64 + sh)) * 2 ^ n ≤ 2 ^ (64 + sh)) then
    some (shrOpt .lsr (hiMul x86 .umulh a (BitVec.ofNat 64 m)) sh)
  else if decide (2 ^ 64 ≤ m) && decide (m < 2 ^ 65) && decide (1 ≤ sh ∧ sh < 64) && decide (2 ^ (64 + sh) ≤ m * k) &&
      decide ((m * k - 2 ^ (64 + sh)) * 2 ^ n ≤ 2 ^ (64 + sh)) then
    let t := hiMul x86 .umulh a (BitVec.ofNat 64 (m - 2 ^ 64))
    some (shrOpt .lsr (bin .add .x t (bin .lsr .x (bin .sub .x a t) (.const (BitVec.ofNat 64 1)))) (sh - 1))
  else none

def signFix (x86 : Bool) (q a : SymExpr) : SymExpr :=
  if x86 then bin .add .x q (bin .lsr .x a (.const 63#64)) else bin .sub .x q (bin .asr .x a (.const 63#64))

def quoS (x86 : Bool) (n : Nat) (a : SymExpr) (k : Nat) : Option SymExpr :=
  let m := (chooseMul k (n - 1)).1
  let sh := (chooseMul k (n - 1)).2
  if decide (m < 2 ^ 63) && decide (sh < 64) && decide (2 ^ (64 + sh) < m * k) && decide ((m * k - 2 ^ (64 + sh)) * 2 ^ (n - 1) ≤ 2 ^ (64 + sh)) then
    some (signFix x86 (shrOpt .asr (hiMul x86 .smulh a (BitVec.ofNat 64 m)) sh) a)
  else none

def quoU32 (n : Nat) (a : SymExpr) (k : Nat) : Option SymExpr :=
  let m := (chooseMul32 k n).1
  let sh := (chooseMul32 k n).2
  if decide (sh < 32) && decide (2 ^ (32 + sh) ≤ m * k) && decide ((m * k - 2 ^ (32 + sh)) * 2 ^ n ≤ 2 ^ (32 + sh)) then
    if m * 2 ^ n ≤ 2 ^ 64 then
      some (bin .lsr .x (bin .mul .x a (.const (BitVec.ofNat 64 m))) (.const (BitVec.ofNat 64 (32 + sh))))
    else if n = 32 ∧ 2 ^ 32 ≤ m ∧ m < 2 ^ 33 then
      let t := bin .lsr .x (bin .mul .x a (.const (BitVec.ofNat 64 (m - 2 ^ 32)))) (.const (BitVec.ofNat 64 32))
      some (bin .lsr .x (bin .add .x t a) (.const (BitVec.ofNat 64 sh)))
    else none
  else none

def quoS32 (n : Nat) (a : SymExpr) (k : Nat) : Option SymExpr :=
  let m := (chooseMul32 k (n - 1)).1
  let sh := (chooseMul32 k (n - 1)).2
  if decide (m < 2 ^ 32) && decide (sh < 32) && decide (2 ^ (32 + sh) < m * k) &&
      decide ((m * k - 2 ^ (32 + sh)) * 2 ^ (n - 1) ≤ 2 ^ (32 + sh)) then
    some (signFix true (bin .asr .x (bin .mul .x a (.const (BitVec.ofNat 64 m))) (.const (BitVec.ofNat 64 (32 + sh)))) a)
  else none

def quoOf (x86 s : Bool) (n : Nat) (a : SymExpr) (k : Nat) : Option SymExpr :=
  if x86 && n != 64 then (if s then quoS32 n a k else quoU32 n a k)
  else if s then quoS x86 n a k else quoU x86 n a k

def subMul (x86 : Bool) (a q : SymExpr) (c : BitVec 64) : SymExpr :=
  if x86 then bin .add .x (.bin .mul .x q (.const (-c))) a else bin .sub .x a (.bin .mul .x q (.const c))

def divMagic (x86 rem s : Bool) (n : Nat) (a : SymExpr) (c : BitVec 64) : Option Out :=
  if 1 < c.toNat ∧ c.toNat < 2 ^ 63 then
    (quoOf x86 s n a c.toNat).map (fun q => ⟨[], if rem then subMul x86 a q c else q⟩)
  else none

def divRem (x86 rem s : Bool) (n : Nat) (a b : SymExpr) : Option Out :=
  match litOf b with
  | some c =>
    match (if s then divPow x86 rem a c else divConst rem a c) with
    | some o => some o
    | none => divMagic x86 rem s n a c
  | none => divVar x86 rem s n a b

def below (n : Nat) : SymExpr → Bool
  | .const v => decide (v.toNat < n)
  | .bin .and _ a b => below n a || below n b
  | .un (.zext _) _ a => below n a
  | _ => false

def shiftOp (shr s : Bool) : SymBin := if shr then (if s then .asr else .lsr) else .lsl

def shiftE (shr s narrow : Bool) (n : Nat) (a k : SymExpr) : SymExpr :=
  let r := if narrow then bin (shiftOp shr s) .w a k else bin (shiftOp shr s) .x a k
  if shr then r else norm s n r

def shiftVal (x86 shr s const : Bool) (n : Nat) (a k : SymExpr) : SymExpr :=
  if n = 32 ∧ s = false then
    if shr && x86 && const then bin .lsr .x a k
    else if x86 then low (bin (shiftOp shr s) .w a k)
    else low (bin (shiftOp shr s) .w (low a) (if const then k else low k))
  else if n = 32 ∧ x86 = true ∧ shr = false ∧ const = false then norm s n (bin .lsl .w a k)
  else shiftE shr s false n a k

def shiftStep (x86 shr s : Bool) (n : Nat) (a b : SymExpr) : Option Out :=
  match litOf b with
  | some c =>
    if c.toNat < n then
      some ⟨[], if c = 0#64 then a else shiftVal x86 shr s true n a (.const c)⟩
    else some ⟨[(.tt, .overflow)], a⟩
  | none =>
    let v := shiftVal x86 shr s false n a b
    if x86 && below n b then some ⟨[], v⟩
    else some (over v (.cmp .ule .x (.const (BitVec.ofNat 64 n)) b))

def negStep (x86 s : Bool) (n : Nat) (a : SymExpr) : Option Out :=
  if !s then none
  else if x86 then
    if n = 64 then none
    else
      let e := ext false n a
      some (over (norm true n (.un .neg .w e)) (.cmp .eq .w e (.const (BitVec.ofNat 64 (2 ^ (n - 1))))))
  else if n = 64 then some (over (bin .sub .x zero a) (.subOv .x zero a))
  else if n = 32 then some (over (norm true 32 (bin .sub .w zero (low a))) (.subOv .w zero (low (low a))))
  else
    let r := bin .sub .x zero a
    some (over r (outArm true n r))

def swapLit (a b : SymExpr) : Bool := isLit a && !isLit b

def commute (o : Ir.Arith) : Bool :=
  match o with
  | .add | .mul => true
  | _ => false

def isShift : Ir.Arith → Bool
  | .shl | .shr => true
  | _ => false

def arithCore (x86 : Bool) (o : Ir.Arith) (s : Bool) (n : Nat) (a b : SymExpr) : Option Out :=
  match o with
  | .add =>
    if x86 then addSubX64 false s n a b
    else
      match litOf b with
      | some c => if negImm s c then addSubArm true s n a (.const (-c)) else addSubArm false s n a b
      | none => addSubArm false s n a b
  | .sub =>
    if x86 then addSubX64 true s n a b
    else
      match litOf b with
      | some c => if negImm s c then addSubArm false s n a (.const (-c)) else addSubArm true s n a b
      | none => addSubArm true s n a b
  | .mul => if x86 then mulX64 s n a b else mulArm s n a b
  | .div => if x86 && decide (32 ≤ n) && !(s && decide (n = 32)) && !isLit b then none else divRem x86 false s n a b
  | .rem => divRem x86 true s n a b
  | .neg => negStep x86 s n a
  | .shl => shiftStep x86 false s n a b
  | .shr => shiftStep x86 true s n a b

def arith (x86 : Bool) (o : Ir.Arith) (s : Bool) (n : Nat) (a b : SymExpr) : Option Out :=
  if commute o && swapLit a b then arithCore x86 o s n b a else arithCore x86 o s n a b

def cmpOf (o : Ir.Total) (s : Bool) (a b : SymExpr) : Option SymCond :=
  match o with
  | .eq => some (.cmp .eq .x a b)
  | .ne => some (.cmp .ne .x a b)
  | .lt => some (.cmp (if s then .slt else .ult) .x a b)
  | .le => some (.cmp (if s then .sle else .ule) .x a b)
  | .gt => some (.cmp (if s then .slt else .ult) .x b a)
  | .ge => some (.cmp (if s then .sle else .ule) .x b a)
  | _ => none

def wrapBin (x86 sub s : Bool) (n : Nat) (a b : SymExpr) : Option SymExpr :=
  if x86 && decide (32 ≤ n) then none
  else
    let e (sub : Bool) (b : SymExpr) := norm s n (bin (if sub then .sub else .add) (if n = 32 then .w else .x) a b)
    match litOf b with
    | some c => if !x86 && negImm s c then some (e (!sub) (.const (-c))) else some (e sub b)
    | none => some (e sub b)

def clampHi (s : Bool) (n : Nat) (r : SymExpr) : SymExpr :=
  .ite (.cmp (if s then .slt else .ult) .x (lit (topOf s n)) r) (lit (topOf s n)) r

def clampLo (s : Bool) (n : Nat) (r : SymExpr) : SymExpr :=
  .ite (.cmp .slt .x r (lit (botOf s n))) (lit (botOf s n)) r

def satBin (x86 sub s : Bool) (n : Nat) (op : SymBin) (a b : SymExpr) : Option SymExpr :=
  if 64 ≤ n then none
  else
    let r := bin op .x a b
    if s then some (clampLo true n (clampHi true n r))
    else if sub then
      if x86 then some (clampLo false n r) else some (.ite (.cmp .ult .x a b) zero r)
    else some (clampHi false n r)

inductive SatOp
  | add | sub | mul

def satEdge (e : SymExpr) : SymExpr := bin .xor .x (bin .asr .x e (.const 63#64)) (.const 0x7fff_ffff_ffff_ffff#64)

def sat64 (x86 s : Bool) (o : SatOp) (a b : SymExpr) : Option SymExpr :=
  if s then
    match o with
    | .add => some (.ite (.addOv .x a b) (satEdge a) (bin .add .x a b))
    | .sub => some (.ite (.subOv .x a b) (satEdge a) (bin .sub .x a b))
    | .mul =>
      if x86 then some (.ite (.mulOv true 64 a b) (satEdge (bin .xor .x a b)) (bin .mul .x a b))
      else some (.ite (.cmp .eq .x (bin .smulh .x a b) (.bin .asr .x (bin .mul .x a b) (.const 63#64)))
          (bin .mul .x a b) (satEdge (bin .xor .x a b)))
  else match o with
    | .add => if x86 then some (.ite (.addCarry .x a b) (.const (-1#64)) (bin .add .x a b))
      else some (.ite (.not (.addCarry .x a b)) (bin .add .x a b) (.const (-1#64)))
    | .sub => if x86 then some (.ite (.cmp .ult .x a b) zero (bin .sub .x a b))
      else some (.ite (.cmp .ule .x b a) (bin .sub .x a b) zero)
    | .mul => if x86 then some (.ite (.mulOv false 64 a b) (.const (-1#64)) (bin .mul .x a b))
      else some (.ite (.cmp .eq .x (bin .umulh .x a b) zero) (bin .mul .x a b) (.const (-1#64)))

def wrapShift (x86 shr s : Bool) (n : Nat) (a b : SymExpr) : Option SymExpr :=
  if 32 ≤ n then none
  else
    match litOf b with
    | some c =>
      let k := c &&& BitVec.ofNat 64 (n - 1)
      some (if k = 0#64 then a else shiftE shr s false n a (.const k))
    | none => some (shiftE shr s false n a (bin .and (if x86 then .w else .x) b (.const (BitVec.ofNat 64 (n - 1)))))

def onlyBits (s : Bool) (n : Nat) (a : SymExpr) : SymExpr := if s && decide (n < 64) then simpConst (.un (.zext n) .x a) else a

def countOf (x86 : Bool) (o : Ir.Total) (s : Bool) (n : Nat) (a : SymExpr) : Option SymExpr :=
  let z := onlyBits s n a
  match o with
  | .popcount =>
    if x86 || decide (n = 64) then some (.un .ones .x z)
    else if n = 32 then some (.un .ones .w a)
    else some (.un .ones .x (bin .and .x a (.const (BitVec.ofNat 64 (2 ^ n - 1)))))
  | .clz =>
    if x86 then
      some (bin .sub .x (.const (BitVec.ofNat 64 (n - 1)))
        (.ite (.cmp .eq .x z zero) (.const (-1#64)) (.bin .sub .x (.const 63#64) (.un .clz .x z))))
    else if n = 64 then some (.un .clz .x a)
    else if n = 32 then some (low (.un .clz .w (low a)))
    else some (low (bin .sub .w (low (.un .clz .w (low (bin .and .x a (.const (BitVec.ofNat 64 (2 ^ n - 1))))))) (.const (BitVec.ofNat 64 (32 - n)))))
  | .ctz =>
    if x86 then some (.ite (.cmp .eq .x z zero) (.const (BitVec.ofNat 64 n)) (.un .clz .x (.un .rbit .x z)))
    else if n = 64 then some (.un .clz .x (.un .rbit .x a))
    else if n = 32 then some (low (.un .clz .w (low (.un .rbit .w (low a)))))
    else some (low (.un .clz .w (low (.un .rbit .w (low (bin .or .w (low a) (.const (BitVec.ofNat 64 (2 ^ n)))))))))
  | _ => none

def satCast (s : Bool) (m : Nat) (t : Bool) (n : Nat) (a : SymExpr) : SymExpr :=
  let r := if topOf s m ≤ topOf t n then a
    else .ite (.cmp (if s then .slt else .ult) .x (lit (topOf t n)) a) (lit (topOf t n)) a
  if botOf t n ≤ botOf s m then r else .ite (.cmp .slt .x r (lit (botOf t n))) (lit (botOf t n)) r

def wideOf (s : Bool) (n : Nat) (a b : SymExpr) : SymExpr × SymExpr :=
  if n = 64 then (bin (if s then .smulh else .umulh) .x a b, bin .mul .x a b)
  else
    let p := bin .mul .x a b
    (bin (if s then .asr else .lsr) .x p (.const (BitVec.ofNat 64 n)), norm s n p)

def totalOf (x86 : Bool) (o : Ir.Total) (s : Bool) (n : Nat) (a b : SymExpr) : Option SymExpr :=
  match o with
  | .addWrap => if swapLit a b then wrapBin x86 false s n b a else wrapBin x86 false s n a b
  | .subWrap => wrapBin x86 true s n a b
  | .mulWrap => if n < 32 then some (norm s n (bin .mul .x a b)) else none
  | .addSat => if n = 64 then sat64 x86 s .add a b else satBin x86 false s n .add a b
  | .subSat => if n = 64 then sat64 x86 s .sub a b else satBin x86 true s n .sub a b
  | .mulSat => if n = 64 then sat64 x86 s .mul a b else satBin x86 false s n .mul a b
  | .shlWrap => wrapShift x86 false s n a b
  | .shrWrap => wrapShift x86 true s n a b
  | _ => none

end Arith

def firstTrap (ρ : A64Leaf.SymEnv) : List (SymCond × Ir.TrapKind) → Option Ir.TrapKind
  | [] => none
  | (c, k) :: r => if A64Leaf.evalSymCond ρ c = true then some k else firstTrap ρ r

end Leaf

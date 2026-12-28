import PtxLeaf.Arith
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep)

structure Kit where
  T : Ir.Types
  ty : Nat → Option Ir.Ty

def regW (n : Nat) : Nat := if n ≤ 16 then 16 else n

def firstTrap (ρ : Rho) : List (E × Nat) → Option Nat
  | [] => none
  | (e, c) :: l => if e.eval ρ = 0#64 then firstTrap ρ l else some c

def kindOf : Nat → Ir.TrapKind
  | 0 => .bounds
  | 2 => .divByZero
  | 4 => .outOfMemory
  | 5 => .stackOverflow
  | 6 => .unwrap
  | 7 => .unsupportedCpu
  | 8 => .deadlock
  | 9 => .contract
  | 10 => .assert
  | _ => .overflow

def panicNo : Ir.TrapKind → Nat
  | .bounds => 0
  | .overflow => 1
  | .divByZero => 2
  | .outOfMemory => 4
  | .stackOverflow => 5
  | .unwrap => 6
  | .unsupportedCpu => 7
  | .deadlock => 8
  | .contract => 9
  | .assert => 10

theorem kindOf_panicNo (k : Ir.TrapKind) : kindOf (panicNo k) = k := by cases k <;> rfl

def trapNo : Ir.TrapKind → Nat
  | .bounds => 0
  | .overflow => 1
  | .divByZero => 2
  | .assert => 3
  | .outOfMemory => 4
  | .stackOverflow => 5
  | .unwrap => 6
  | .unsupportedCpu => 7
  | .deadlock => 8
  | .contract => 9

namespace Kit

def keyOf (K : Kit) (x : Nat) : Option Ir.Key := (K.ty x).map K.T.key

def litInt (K : Kit) : Option Ir.Ty → Bool
  | none => true
  | some t => match K.T.key t with | .int _ _ => true | _ => false

def litBool (K : Kit) : Option Ir.Ty → Bool
  | none => true
  | some t => K.T.key t == .bool

def thin (K : Kit) (t : Ir.Ty) : Bool := match K.T.key t with | .ref _ u | .ptr _ u => !K.T.wide u | _ => false

def broad (K : Kit) (t : Ir.Ty) : Bool := match K.T.key t with | .ref _ u | .ptr _ u => K.T.wide u | _ => false

def broadArg (K : Kit) : Ir.Opnd → Option Nat
  | .val x => match K.ty x with
    | some t => if K.broad t then some x else none
    | none => none
  | _ => none

def intArg (K : Kit) (s : Bool) (n : Nat) : Ir.Opnd → Option E
  | .val x => match K.keyOf x with
    | some (.int s' w) => if s' = s ∧ w.bits = n then some (.v x (regW n)) else none
    | _ => none
  | .int z t => if K.litInt t && (Ir.IT.mk s n).fits z then some (.k (W (regW n) z)) else none
  | _ => none

def boolArg (K : Kit) : Ir.Opnd → Option E
  | .val x => if K.keyOf x = some .bool then some (.v x 1) else none
  | .int z t => if K.litBool t && (z == 0 || z == 1) then some (.k (bit (z != 0))) else none
  | _ => none

def ptrArg (K : Kit) : Ir.Opnd → Option E
  | .val x => match K.ty x with
    | some t => if K.thin t then some (.v x 64) else none
    | none => none
  | _ => none

end Kit

def narrow (s : Bool) (v : E) : E :=
  if s then mkCmp .ne 16 (.sx 8 16 v) v else mkCmp .ltU 16 (.k 255#64) v

def arithLow (o : Ir.Arith) (s : Bool) (n : Nat) (a b : E) : Option (List (E × Nat) × E) :=
  let m := regW n
  match o with
  | .add =>
    let v := E.bin .add m a b
    if n = 8 then some ([(narrow s v, 1)], v)
    else if s then some ([(mkCmp .ltS m (.bin .and m (.bin .xor m a v) (.bin .xor m b v)) (.k 0#64), 1)], v)
    else some ([(mkCmp .ltU m v a, 1)], v)
  | .sub =>
    let v := E.bin .sub m a b
    if n = 8 ∧ s = true then some ([(narrow s v, 1)], v)
    else if s then some ([(mkCmp .ltS m (.bin .and m (.bin .xor m a b) (.bin .xor m a v)) (.k 0#64), 1)], v)
    else some ([(mkCmp .ltU m a b, 1)], v)
  | .mul =>
    let v := E.bin .mul m a b
    if n = 8 then some ([(narrow s v, 1)], v)
    else if s then some ([(mkCmp .ne m (.bin .hiS m a b) (.bin .shrS m v (.k (BitVec.ofNat 64 (m - 1)))), 1)], v)
    else some ([(mkCmp .ne m (.bin .hiU m a b) (.k 0#64), 1)], v)
  | .neg => if s then some ([(mkCmp .eq m a (.k (W m (-(2 ^ (n - 1))))), 1)], .bin .sub m (.k 0#64) a) else none
  | .div => if s then none else some ([(mkCmp .eq m b (.k 0#64), 2)], .bin .divU m a b)
  | .rem => if s then none else some ([(mkCmp .eq m b (.k 0#64), 2)], .bin .remU m a b)
  | _ => none

def wrapE (s : Bool) (n : Nat) (v : E) : E :=
  if n = 8 then (if s then .sx 8 16 v else .bin .and 16 v (.k 255#64)) else v

def totalInt (o : Ir.Total) (s : Bool) (n : Nat) (a b : E) : Option E :=
  let m := regW n
  match o with
  | .addWrap => some (wrapE s n (.bin .add m a b))
  | .subWrap => some (wrapE s n (.bin .sub m a b))
  | .mulWrap => some (wrapE s n (.bin .mul m a b))
  | .subSat => if s then none else some (.sel (mkCmp .ltU m a b) (.k 0#64) (.bin .sub m a b))
  | .and => some (.bin .and m a b)
  | .or => some (.bin .or m a b)
  | .xor => some (.bin .xor m a b)
  | .not => some (wrapE s n (.bin .xor m a (ones m)))
  | _ => none

def cmpInt (o : Ir.Total) (s : Bool) (n : Nat) (a b : E) : Option E :=
  let m := regW n
  match o with
  | .eq => some (mkCmp .eq m a b)
  | .ne => some (mkCmp .ne m a b)
  | .lt => some (mkCmp (if s then .ltS else .ltU) m a b)
  | .le => some (mkCmp (if s then .leS else .leU) m a b)
  | .gt => some (mkCmp (if s then .ltS else .ltU) m b a)
  | .ge => some (mkCmp (if s then .leS else .leU) m b a)
  | _ => none

def boolE (o : Ir.Total) (a b : E) : Option E :=
  match o with
  | .and => some (.bin .and 1 a b)
  | .or => some (.bin .or 1 a b)
  | .xor => some (.bin .xor 1 a b)
  | .not => some (.bin .xor 1 a (ones 1))
  | .ne => some (.bin .xor 1 a b)
  | .eq => some (.bin .xor 1 (.bin .xor 1 a b) (ones 1))
  | _ => none

abbrev Low := List (E × Nat) × Option (Nat × E)

def pick (tys : List (Option Ir.Ty)) : Option Ir.Ty := (tys.getD 0 none).or (tys.getD 1 none)

def Kit.second (K : Kit) (o : Ir.Total) (s : Bool) (n : Nat) (ea : E) (b : Ir.Opnd) : Option E :=
  if o = .not then some ea else K.intArg s n b

def lowPart (n : Nat) (a : E) : E := if n = 8 then .bin .and 32 (mkZx 16 a) (.k 255#64) else mkZx 16 a

def none64 : E := .k 0#64

def countE (o : Ir.Total) (n : Nat) (a : E) : Option E :=
  match o with
  | .popcount =>
    if n = 64 then some (.zx 32 (.bin .popc 64 a none64)) else if n = 32 then some (.bin .popc 32 a none64)
    else some (.zx 16 (.bin .popc 32 (lowPart n a) none64))
  | .clz =>
    if n = 64 then some (.zx 32 (.bin .clz 64 a none64)) else if n = 32 then some (.bin .clz 32 a none64)
    else some (.zx 16 (.bin .sub 32 (.bin .clz 32 (lowPart n a) none64) (.k (BitVec.ofNat 64 (32 - n)))))
  | .ctz =>
    if n = 64 then some (.zx 32 (.bin .clz 64 (.bin .brev 64 a none64) none64))
    else if n = 32 then some (.bin .clz 32 (.bin .brev 32 a none64) none64)
    else some (.zx 16 (.bin .clz 32 (.bin .brev 32 (.bin .or 32 (mkZx 16 a) (.k (BitVec.ofNat 64 (2 ^ n)))) none64) none64))
  | _ => none

def turnE (o : Ir.Total) (s : Bool) (n : Nat) (a : E) : Option E :=
  match o with
  | .reverseBits =>
    if n = 64 then some (.bin .brev 64 a none64) else if n = 32 then some (.bin .brev 32 a none64)
    else some (wrapE s n (.zx 16 (.bin .shrU 32 (.bin .brev 32 (lowPart n a) none64) (.k (BitVec.ofNat 64 (32 - n))))))
  | .bswap =>
    if n = 8 then some a else if n = 16 then some (.zx 16 (.bin .prmt 32 (mkZx 16 a) (.k 1#64)))
    else if n = 32 then some (.bin .prmt 32 a (.k 0x123#64))
    else if n = 64 then some (.bin .or 64 (.bin .prmt 32 (.zx 32 (.bin .shrU 64 a (.k 32#64))) (.k 0x123#64))
      (.bin .shl 64 (.bin .prmt 32 (mkZx 32 a) (.k 0x123#64)) (.k 32#64)))
    else none
  | _ => none

def rotE (o : Ir.Total) (s : Bool) (n : Nat) (a b : E) : Option E :=
  if o = .rotl ∨ o = .rotr then
    if n = 64 then
      let k := .bin .and 32 (mkZx 32 b) (.k 63#64)
      let j := .bin .sub 32 (.k 64#64) k
      some (.bin .or 64 (.bin .shl 64 a (if o = .rotl then k else j)) (.bin .shrU 64 a (if o = .rotl then j else k)))
    else if n = 32 then some (.bin (if o = .rotl then .rotl else .rotr) 32 a b)
    else some (wrapE s n (.zx 16 (.bin (if o = .rotl then .rotl else .rotr) 32
      (.bin .mul 32 (lowPart n a) (.k (if n = 8 then 0x01010101#64 else 0x00010001#64))) (mkZx 16 b))))
  else none

def lowRot (K : Kit) (o : Ir.Total) (t : Ir.Ty) (a b : Ir.Opnd) : Option Low :=
  match K.T.key t with
  | .int s w => do return ([], some (regW w.bits, ← rotE o s w.bits (← K.intArg s w.bits a) (← K.intArg s w.bits b)))
  | _ => none

def oneE (o : Ir.Total) (s : Bool) (n : Nat) (a : E) : Option E :=
  if o = .reverseBits ∨ o = .bswap then turnE o s n a else countE o n a

def lowOne (K : Kit) (o : Ir.Total) (t : Ir.Ty) (a : Ir.Opnd) : Option Low :=
  match K.T.key t with
  | .int s w => do return ([], some (regW w.bits, ← oneE o s w.bits (← K.intArg s w.bits a)))
  | _ => none

def lowTotal (K : Kit) (o : Ir.Total) (t : Ir.Ty) (tys : List (Option Ir.Ty)) (a b : Ir.Opnd) : Option Low :=
  match K.T.key t with
  | .int s w => do
    let ea ← K.intArg s w.bits a
    let eb ← K.second o s w.bits ea b
    return ([], some (regW w.bits, ← totalInt o s w.bits ea eb))
  | .bool =>
    match o with
    | .and | .or | .xor => do return ([], some (1, ← boolE o (← K.boolArg a) (← K.boolArg b)))
    | .not => do return ([], some (1, ← boolE o (← K.boolArg a) (.k 0#64)))
    | _ => match (pick tys).map K.T.key with
      | some (.int s w) => do
        return ([], some (1, ← cmpInt o s w.bits (← K.intArg s w.bits a) (← K.intArg s w.bits b)))
      | some .bool => do return ([], some (1, ← boolE o (← K.boolArg a) (← K.boolArg b)))
      | _ => none
  | _ => none

def castInt (s1 : Bool) (n1 : Nat) (s2 : Bool) (n2 : Nat) (a : E) : E :=
  let m := regW n2
  let m1 := regW n1
  wrapE s2 n2 (if s1 && decide (m1 < m) then .sx m1 m a else if s1 then mkZx m a else mkZx (min m1 m) a)

def lowPtr (K : Kit) (t : Ir.Ty) (a : Ir.Opnd) : Option Low :=
  if K.thin t then
    match a with
    | .val x => match K.ty x with
      | some u =>
        if K.thin u then some ([], some (64, .v x 64))
        else match K.T.key u with
          | .int _ w => if w.bits = 64 then some ([], some (64, .v x 64)) else none
          | _ => none
      | none => none
    | .int z u => if K.litInt u then some ([], some (64, .k (BitVec.ofInt 64 z))) else none
    | _ => none
  else match K.T.key t, K.ptrArg a with
    | .int s w, some e => some ([], some (regW w.bits, castInt false 64 s w.bits e))
    | _, _ => none

def lowCast (K : Kit) (t : Ir.Ty) (a : Ir.Opnd) : Option Low :=
  match K.T.key t, a with
  | .int s w, .val x => match K.keyOf x with
    | some (.int s1 w1) => some ([], some (regW w.bits, castInt s1 w1.bits s w.bits (.v x (regW w1.bits))))
    | some .bool => some ([], some (regW w.bits, wrapE s w.bits (.sel (.v x 1) (.k 1#64) (.k 0#64))))
    | _ => none
  | _, _ => none

def lowSelect (K : Kit) (t : Ir.Ty) (c a b : Ir.Opnd) : Option Low :=
  match K.T.key t with
  | .int s w => do
    return ([], some (regW w.bits, .sel (← K.boolArg c) (← K.intArg s w.bits a) (← K.intArg s w.bits b)))
  | .bool => do
    let p ← K.boolArg c
    let x ← K.boolArg a
    let y ← K.boolArg b
    return ([], some (1, .bin .or 1 (.bin .and 1 (.bin .xor 1 p (ones 1)) y) (.bin .and 1 p x)))
  | _ => none

def Kit.countArg (K : Kit) : Ir.Opnd → Option E
  | .val x => match K.keyOf x with
    | some (.int false w) => some (.v x (regW w.bits))
    | _ => none
  | .int z t => if K.litInt t && (Ir.IT.mk false 64).fits z then some (.k (W 64 z)) else none
  | _ => none

def Kit.maskAmt (K : Kit) (n : Nat) : Ir.Opnd → Option E
  | .val x => match K.keyOf x with
    | some (.int _ w) => some (.bin .and 32 (mkZx 32 (.v x (regW w.bits))) (.k (BitVec.ofNat 64 (n - 1))))
    | _ => none
  | .int z t => if K.litInt t then some (.k (BitVec.ofNat 64 (z % (n : Int)).toNat)) else none
  | _ => none

def Kit.testAmt (K : Kit) (n : Nat) : Ir.Opnd → Option (E × E)
  | .val x => match K.keyOf x with
    | some (.int _ w) =>
      some (mkCmp .leU (regW w.bits) (.k (BitVec.ofNat 64 n)) (.v x (regW w.bits)), mkZx 32 (.v x (regW w.bits)))
    | _ => none
  | .int z t => if K.litInt t then (if 0 ≤ z ∧ z < n then some (.k 0#64, .k (BitVec.ofNat 64 z.toNat)) else some (.k 1#64, .k 0#64)) else none
  | _ => none

def shlE (s : Bool) (n : Nat) (a c : E) : E := wrapE s n (.bin .shl (regW n) a c)
def shrE (s : Bool) (n : Nat) (a c : E) : E := .bin (if s then .shrS else .shrU) (regW n) a c

def lowShift (K : Kit) (test left : Bool) (t : Ir.Ty) (a b : Ir.Opnd) : Option Low :=
  match K.T.key t with
  | .int s w => do
    let ea ← K.intArg s w.bits a
    if test then do
      let (p, c) ← K.testAmt w.bits b
      return ([(p, 3)], some (regW w.bits, if left then shlE s w.bits ea c else shrE s w.bits ea c))
    else do
      let c ← K.maskAmt w.bits b
      return ([], some (regW w.bits, if left then shlE s w.bits ea c else shrE s w.bits ea c))
  | _ => none

def sregOf : Ir.Axis → Ptx.SReg
  | .tidX => .tidX
  | .tidY => .tidY
  | .tidZ => .tidZ
  | .ntidX => .ntidX
  | .ntidY => .ntidY
  | .ntidZ => .ntidZ
  | .ctaidX => .ctaidX
  | .ctaidY => .ctaidY
  | .ctaidZ => .ctaidZ
  | .nctaidX => .nctaidX
  | .nctaidY => .nctaidY
  | .nctaidZ => .nctaidZ

def Axes (F : Ir.Fixed) (sr : Ptx.SReg → BitVec 64) : Prop := ∀ a, keep 32 (sr (sregOf a)) = BitVec.ofNat 64 (F.axis a).toNat

def low (K : Kit) (i : Ir.Inst) : Option Low :=
  if K.T.param i.op (i.ty.getD 0) (i.tys.map fun u => match u with | some u => K.T.key u | none => .int true .w64) then none
  else match i.op, i.ty, i.args with
  | .arith .neg, some t, [a] => match K.T.key t with
    | .int s w => do
      let ea ← K.intArg s w.bits a
      let (cs, v) ← arithLow .neg s w.bits ea ea
      return (cs, some (regW w.bits, v))
    | _ => none
  | .arith .shl, some t, [a, b] => lowShift K true true t a b
  | .arith .shr, some t, [a, b] => lowShift K true false t a b
  | .total .shlWrap, some t, [a, b] => lowShift K false true t a b
  | .total .shrWrap, some t, [a, b] => lowShift K false false t a b
  | .arith o, some t, [a, b] => match K.T.key t with
    | .int s w => if o = .neg then none else do
      let (cs, v) ← arithLow o s w.bits (← K.intArg s w.bits a) (← K.intArg s w.bits b)
      return (cs, some (regW w.bits, v))
    | _ => none
  | .total .not, some t, [a] => lowTotal K .not t i.tys a a
  | .total o, some t, [a] => lowOne K o t a
  | .total o, some t, [a, b] =>
    if o = .not then none else if o = .rotl ∨ o = .rotr then lowRot K o t a b else lowTotal K o t i.tys a b
  | .cast .exact, some t, [a] => match lowCast K t a with
    | some l => some l
    | none => lowPtr K t a
  | .cast .wrap, some t, [a] => lowCast K t a
  | .select, some t, [c, a, b] => lowSelect K t c a b
  | .axis a, some t, [] => if K.T.key t = .int false .w32 then some ([], some (32, .sr (sregOf a))) else none
  | .slicePtr, some _, [a] => do return ([], some (64, .v (← K.broadArg a) 64))
  | .sliceLen, some _, [a] => do return ([], some (64, .hi (← K.broadArg a)))
  | .checkBounds, none, [a, b] => do
    return ([(mkCmp .leU 64 (← K.countArg b) (← K.countArg a), 0)], none)
  | .panic k, none, _ => some ([(.k 1#64, panicNo k)], none)
  | .addrElem, some _, [a, b] => do
    let p ← K.ptrArg a
    let k := K.T.elem ((i.tys.getD 0 none).getD 0)
    match b with
    | .int z t => if K.litInt t then return ([], some (64, .bin .add 64 p (.k (BitVec.ofInt 64 (z * k))))) else none
    | .val x => match K.keyOf x with
      | some (.int _ w) =>
        if w.bits = 64 then return ([], some (64, .bin .add 64 (.bin .mul 64 (.v x 64) (.k (BitVec.ofNat 64 k))) p)) else none
      | _ => none
    | _ => none
  | .addrField j, some _, [a] => do
    return ([], some (64, .bin .add 64 (← K.ptrArg a) (.k (BitVec.ofNat 64 (K.T.offset ((i.tys.getD 0 none).getD 0) 0 j)))))
  | _, _, _ => none

def codeOf (site : Option Nat) (c : Nat) : Nat := (site.getD 0x3fffff) * 4 + c

def callOf (site : Option Nat) (k : Ir.TrapKind) : Nat := (site.getD 0x3fffff) * 16 + trapNo k

end PtxLeaf

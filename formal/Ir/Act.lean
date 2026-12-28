import Ir.Mem
set_option autoImplicit false

namespace Ir

inductive Ask | sys (o : Sys) | extern (f : FnId) deriving DecidableEq, Repr

def Axis.probe : Axis → BitVec 32
  | .tidX => 5 | .tidY => 3 | .tidZ => 1
  | .ntidX => 32 | .ntidY => 4 | .ntidZ => 2
  | .ctaidX => 7 | .ctaidY => 6 | .ctaidZ => 1
  | .nctaidX => 16 | .nctaidY => 8 | .nctaidZ => 2

structure Fixed where
  fnAddr : FnId → Word
  fnAt : Word → Option FnId
  strAddr : Nat → Word
  staticAddr : Nat → Word
  table : Table → Word
  pure : Op → List Key → List Val → Raw
  trap : Op → List Key → List Val → Option TrapKind
  other : Val → Nat → Nat → Raw
  axis : Axis → BitVec 32 := Axis.probe

inductive Act
  | val (v : Option Val) (m : Mem)
  | trap (k : TrapKind)
  | wrong (w : Wrong)
  | call (f : FnId) (as : List Val) (status : Bool)
  | ask (o : Ask) (as : List Val)

inductive Res | ok (z : Int) | trap (k : TrapKind)

def IT.keep (t : IT) (z : Int) : Res := if t.fits z then .ok z else .trap .overflow

def IT.amount (t : IT) (z : Int) : Option Nat := if 0 ≤ z ∧ z < t.bits then some z.toNat else none

def Arith.run (t : IT) : Arith → Int → Int → Res
  | .add, a, b => t.keep (a + b)
  | .sub, a, b => t.keep (a - b)
  | .mul, a, b => t.keep (a * b)
  | .div, a, b => if b = 0 then .trap .divByZero else t.keep (a.tdiv b)
  | .rem, a, b => if b = 0 then .trap .divByZero else if t.fits (a.tdiv b) then .ok (a.tmod b) else .trap .overflow
  | .neg, a, _ => t.keep (-a)
  | .shl, a, b => match t.amount b with | some k => .ok (t.wrap (a * 2 ^ k)) | none => .trap .overflow
  | .shr, a, b => match t.amount b with | some k => .ok (a / 2 ^ k) | none => .trap .overflow

def IT.masked (t : IT) (z : Int) : Nat := (z % (t.bits : Int)).toNat

def bitsOf (n x : Nat) : List Bool := (List.range n).map x.testBit
def ofBits (bs : List Bool) : Nat := bs.foldr (fun b n => (if b then 1 else 0) + 2 * n) 0

def IT.map (t : IT) (f : List Bool → List Bool) (a : Int) : Int := t.wrap (ofBits (f (bitsOf t.bits (t.rep a))))

def chunks (l : List Bool) : List (List Bool) := (List.range (l.length / 8)).map fun i => (l.drop (8 * i)).take 8

def Total.int (t : IT) : Total → Int → Int → Int
  | .addWrap, a, b => t.wrap (a + b)
  | .subWrap, a, b => t.wrap (a - b)
  | .mulWrap, a, b => t.wrap (a * b)
  | .shlWrap, a, b => t.wrap (a * 2 ^ t.masked b)
  | .shrWrap, a, b => a / 2 ^ t.masked b
  | .addSat, a, b => t.clamp (a + b)
  | .subSat, a, b => t.clamp (a - b)
  | .mulSat, a, b => t.clamp (a * b)
  | .and, a, b => t.wrap (Nat.land (t.rep a) (t.rep b))
  | .or, a, b => t.wrap (Nat.lor (t.rep a) (t.rep b))
  | .xor, a, b => t.wrap (Nat.xor (t.rep a) (t.rep b))
  | .not, a, _ => t.wrap (2 ^ t.bits - 1 - t.rep a)
  | .rotl, a, b => t.map (fun l => l.drop (t.bits - t.masked b) ++ l.take (t.bits - t.masked b)) a
  | .rotr, a, b => t.map (fun l => l.drop (t.masked b) ++ l.take (t.masked b)) a
  | .popcount, a, _ => ((bitsOf t.bits (t.rep a)).filter id).length
  | .clz, a, _ => ((bitsOf t.bits (t.rep a)).reverse.takeWhile (!·)).length
  | .ctz, a, _ => ((bitsOf t.bits (t.rep a)).takeWhile (!·)).length
  | .bswap, a, _ => t.map (fun l => (chunks l).reverse.flatten) a
  | .reverseBits, a, _ => t.map List.reverse a
  | .lt, a, b => if a < b then 1 else 0
  | .le, a, b => if a ≤ b then 1 else 0
  | .gt, a, b => if b < a then 1 else 0
  | .ge, a, b => if b ≤ a then 1 else 0
  | _, _, _ => 0

def Val.same : Val → Val → Bool
  | .code f e, .code g h => f == g && e == h
  | .fat a n, .fat b k => a == b && n == k
  | a, b => a.toInt == b.toInt

def Types.option (T : Types) (t : Ty) (z : Option Int) : Val :=
  match T.shape t with
  | .enum vs => match z with
    | some z => match vs.findIdx? (·.length == 1) with
      | some i => .enm i [(T.key ((vs.getD i []).headD 0)).val z]
      | none => .enm 0 []
    | none => .enm ((vs.findIdx? (·.isEmpty)).getD 0) []
  | .struct _ => .enm 0 []

def Types.part (T : Types) (t : Ty) : Key :=
  match T.shape t with
  | .enum vs => T.key (((vs.find? (·.length == 1)).getD []).headD 0)
  | .struct _ => .tuple []

def Types.payload (T : Types) (t : Ty) : IT := (T.part t).it

def Total.run (T : Types) (ty arg : Ty) (o : Total) (a b : Val) : Val :=
  match o with
  | .eq => .bool (a.same b)
  | .ne => .bool (!a.same b)
  | .mulWide =>
    let t := (T.key arg).it
    let p := a.toInt * b.toInt
    match T.key ty with
    | .tuple [h, l] => .agg [.int ((T.key h).it.wrap (p / 2 ^ t.bits)), .int ((T.key l).it.wrap p)]
    | _ => .agg []
  | .checkedAdd => opt (a.toInt + b.toInt)
  | .checkedSub => opt (a.toInt - b.toInt)
  | .checkedMul => opt (a.toInt * b.toInt)
  | o => (T.key ty).val (o.int (T.key ty).it a.toInt b.toInt)
where
  opt (z : Int) : Val := T.option ty (if (T.payload ty).fits z then some z else none)

def isChar (z : Int) : Bool := (0 ≤ z && z < 0xd800) || (0xe000 ≤ z && z < 0x110000)

def Cast.run (T : Types) (ty : Ty) (c : Cast) (v : Val) : Val :=
  let k := T.key ty
  match c with
  | .exact => match k, v with
    | .ref _ u, .fat a n | .ptr _ u, .fat a n => if T.wide u then .fat a n else .addr a
    | .ref _ _, v | .ptr _ _, v => .addr v.word
    | k, v => if k.isInt then k.val (k.it.wrap v.toInt) else v
  | .wrap => k.val (k.it.wrap v.toInt)
  | .sat => k.val (k.it.clamp v.toInt)
  | .round => v
  | .try =>
    let z := v.toInt
    T.option ty (if (T.payload ty).fits z && (T.part ty != .char || isChar z) then some z else none)

def Types.pointee (T : Types) (t : Ty) : Ty := match T.key t with | .ref _ u | .ptr _ u => u | _ => t

def Types.elem (T : Types) (t : Ty) : Nat :=
  let u := T.pointee t
  match T.key u with
  | .array e _ | .slice e _ => (T.lay e).size
  | .str => 1
  | _ => (T.lay u).size

def Types.offset (T : Types) (t : Ty) (v f : Nat) : Nat := ((T.lay (T.pointee t)).offs.getD v []).getD f 0

def Op.lanewise : Op → Bool
  | .flt _ | .lane _ => true
  | _ => false

def Op.mayTrap : Op → Bool
  | .lane .vecDivLanes | .lane .vecDivConst | .lane .vecShl | .lane .vecShr => true
  | _ => false

def Op.scalar : Op → Bool
  | .arith _ | .total _ | .cast _ | .select => true
  | _ => false

def Types.param (T : Types) (op : Op) (t : Ty) (ks : List Key) : Bool :=
  op.lanewise || op.scalar && (
    if op = .select then (ks.getD 0 .bool).opaque
    else (T.key t).opaque || ks.any Key.opaque || op = .cast .try && (T.part t).opaque)

def loadAt (T : Types) (m : Mem) (fill : Raw) (a : Word) (t : Ty) : Act :=
  match m.reach a (T.lay t).size false with
  | some w => .wrong w
  | none => .val (some (T.load t (m.raw a fill))) m

def Tables.selfThread (B : Tables) : Bool := "x86_64".toList.isPrefixOf B.target.toList

def storeAt (T : Types) (m : Mem) (a : Word) (t : Ty) (v : Val) : Act :=
  match m.reach a (T.lay t).size true with
  | some w => .wrong w
  | none => .val none (m.write a (T.store t v))

def Key.plain : Key → Key | .int _ _ => .int true .w64 | k => k

def Fixed.lanes (F : Fixed) (T : Types) (op : Op) (ty : Ty) (ks : List Key) (as : List Val) (m : Mem) : Act :=
  let ks := T.key ty :: ks.map Key.plain
  match if op.mayTrap then F.trap op ks as else none with
  | some k => .trap k
  | none => .val (some (T.load ty (F.pure op ks as))) m

structure Lanes where
  n : Nat
  lane : Nat

def Types.lanes (T : Types) (t : Ty) : Lanes :=
  match T.key t with
  | .vec e n => ⟨n, (T.lay e).size⟩
  | .mask w n => ⟨n, w / 8⟩
  | _ => ⟨0, 0⟩

def Val.lane (v : Val) (w i : Nat) : List UInt8 := match v with | .bits bs => (bs.drop (i * w)).take w | _ => []
def Val.active (v : Val) (w i : Nat) : Bool := (v.lane w i).any (· != 0)
def Val.count (v : Val) : Option Nat := match v with | .fat _ n => some n.toNat | _ => none
def past (s : Val) (i : Nat) : Bool := match s.count with | some n => decide (n ≤ i) | none => false
def offset (a : Word) (i w : Nat) : Word := a + BitVec.ofNat 64 (i * w)

def loadLanes (m : Mem) (fill : Raw) (w : Nat) : Nat → List (Option Word) → Except Wrong (List UInt8)
  | _, [] => .ok []
  | k, none :: r => (loadLanes m fill w (k + 1) r).map (List.replicate w 0 ++ ·)
  | k, some a :: r => match m.reach a w false with
    | some e => .error e
    | none => (loadLanes m fill w (k + 1) r).map (((m.raw a fun i => fill (k * w + i)).at 0 w) ++ ·)

def storeLanes (m : Mem) (w : Nat) : List (Option Word × List UInt8) → Except Wrong Mem
  | [] => .ok m
  | (none, _) :: r => storeLanes m w r
  | (some a, bs) :: r => match m.reach a w true with
    | some e => .error e
    | none => storeLanes (m.write a (fit w (cells bs))) w r

structure Plan where
  ty : Ty
  lane : Nat
  at_ : List (Option Word)

def VecMem.loads : VecMem → Bool | .load | .loadAligned | .loadMasked | .gather => true | _ => false
def VecMem.aligned : VecMem → Bool | .loadAligned | .storeAligned | .storeStream => true | _ => false
def VecMem.tests : VecMem → Bool | .loadMasked | .storeMasked | .gather | .scatter => true | _ => false

def vecPlan (T : Types) (o : VecMem) (ty : Option Ty) (tys : List (Option Ty)) (as : List Val) : Option Plan :=
  let arg := fun k => as.getD k (.int 0)
  let argTy := fun k => (tys.getD k none).getD 0
  let vt := if o.loads then ty.getD 0 else argTy 2
  let l := T.lanes vt
  let at1 := (arg 1).toInt.toNat
  let mk := match o with | .loadMasked => 2 | _ => 3
  let row : List (Option Nat) := (List.range l.n).map fun k => match o with
    | .loadMasked | .storeMasked => if (arg mk).active (T.lanes (argTy mk)).lane k then some (at1 + k) else none
    | .gather | .scatter => some (nat ((arg 1).lane (T.lanes (argTy 1)).lane k))
    | _ => some (at1 + k)
  if o.aligned && at1 % l.n != 0 then none
  else if o.tests && row.any (fun x => match x with | some i => past (arg 0) i | none => false) then none
  else some ⟨vt, l.lane, row.map (·.map fun i => offset (arg 0).word i l.lane)⟩

def runLoad (T : Types) (m : Mem) (fill : Raw) (p : Plan) : Act :=
  match loadLanes m fill p.lane 0 p.at_ with
  | .ok bs => .val (some (T.load p.ty fun i => bs.getD i 0)) m
  | .error e => .wrong e

def runStore (m : Mem) (p : Plan) (v : Val) : Act :=
  match storeLanes m p.lane (p.at_.zipIdx.map fun x => (x.1, v.lane p.lane x.2)) with
  | .ok m => .val none m
  | .error e => .wrong e

def vecMem (T : Types) (m : Mem) (fill : Raw) (o : VecMem) (ty : Option Ty) (tys : List (Option Ty)) (as : List Val) : Act :=
  match vecPlan T o ty tys as with
  | none => .trap .bounds
  | some p => if o.loads then runLoad T m fill p else runStore m p (as.getD 2 (.int 0))

def overlap (a b : Word) (n : Nat) : Bool := n != 0 && !(a.toNat + n ≤ b.toNat || b.toNat + n ≤ a.toNat)

def act (F : Fixed) (B : Tables) (m : Mem) (fill : Raw) (op : Op) (ty : Option Ty) (tys : List (Option Ty))
    (as : List Val) : Act :=
  let T := B.types
  let t := ty.getD 0
  let ks := tys.map fun u => match u with | some u => T.key u | none => .int true .w64
  let a := as.getD 0 (.int 0)
  let b := as.getD 1 (.int 0)
  let c := as.getD 2 (.int 0)
  let ta := (tys.getD 0 none).getD 0
  let ok := fun v => Act.val (some v) m
  if T.param op t ks then F.lanes T op t ks as m
  else match op with
  | .arith o => match o.run (T.key t).it a.toInt b.toInt with
    | .ok z => ok ((T.key t).val z)
    | .trap k => .trap k
  | .total o => ok (o.run T t ta a b)
  | .cast c => ok (c.run T t a)
  | .select => ok (if a.isTrue then b else c)
  | .make => ok (.agg as)
  | .get => match a with
    | .agg vs => match vs[b.toInt.toNat]? with
      | some v => ok v
      | none => .trap .bounds
    | _ => .wrong .stuck
  | .set => match a with
    | .agg vs => if b.toInt.toNat < vs.length then ok (.agg (vs.set b.toInt.toNat c)) else .trap .bounds
    | _ => .wrong .stuck
  | .enumMake v => ok (.enm v as)
  | .enumTag => ok (.int a.toInt)
  | .enumGet v f => match a with
    | .enm k vs => if k = v then match vs[f]? with
        | some x => ok x
        | none => .wrong .stuck
      else ok (T.load t (F.other a v f))
    | _ => .wrong .stuck
  | .load => loadAt T m fill a.word t
  | .store | .storeStream => storeAt T m a.word (T.pointee ta) b
  | .addrField i => ok (.addr (a.word + BitVec.ofNat 64 (T.offset ta 0 i)))
  | .addrEnumField v i => ok (.addr (a.word + BitVec.ofNat 64 (T.offset ta v i)))
  | .addrElem => ok (.addr (a.word + BitVec.ofInt 64 (b.toInt * T.elem ta)))
  | .sliceMake => ok (.fat a.word b.word)
  | .sliceLen => match a with | .fat _ n => ok (.int n.toNat) | _ => .wrong .stuck
  | .slicePtr => ok (.addr a.word)
  | .checkBounds => if a.toInt < b.toInt then .val none m else .trap .bounds
  | .panic k => .trap k
  | .fnMake f => ok (.code (F.fnAddr f) a.word)
  | .call f => .call f as false
  | .callInd => match a with
    | .code f e => match F.fnAt f with
      | some g => .call g (as.drop 1 ++ [.addr e]) false
      | none => .wrong .badFn
    | _ => .wrong .stuck
  | .cpuInit => match B.init with | some f => .call f [] false | none => .val none m
  | .callOnStack =>
    if a.word = F.table .mainAddr then match B.main with
      | some f => .call f [] true
      | none => .wrong .badFn
    else match F.fnAt a.word with
      | some f => .call f [b] false
      | none => .wrong .badFn
  | .staticAddr i => ok (.addr (F.staticAddr i))
  | .table k => ok ((T.key t).val (F.table k).toNat)
  | .axis a => ok ((T.key t).val (F.axis a).toNat)
  | .threadBlock => if B.selfThread then loadAt T m fill m.thread t else ok ((T.key t).val m.thread.toNat)
  | .setThreadBlock => .val none { m with thread := a.word }
  | .copyBytes =>
    let n := c.toInt.toNat
    match m.reach b.word n false, m.reach a.word n true with
    | none, none => if overlap a.word b.word n then .wrong .overlap else .val none (m.write a.word (m.cells b.word n))
    | some w, _ | _, some w => .wrong w
  | .fillBytes =>
    let n := c.toInt.toNat
    match m.reach a.word n true with
    | none => .val none (m.write a.word (List.replicate n (some (UInt8.ofNat b.toInt.toNat))))
    | some w => .wrong w
  | .vecMem o => vecMem T m fill o ty tys as
  | .fenceStream | .prefetch _ => .val none m
  | .sys o => .ask (.sys o) as
  | .slot | .flt _ | .lane _ => .wrong .stuck

end Ir

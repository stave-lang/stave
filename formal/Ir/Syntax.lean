set_option autoImplicit false

namespace Ir

abbrev Word := BitVec 64
abbrev Ty := Nat
abbrev Vid := Nat
abbrev Bid := Nat
abbrev FnId := Nat

structure FnName where
  id : List Nat
  unchecked : Bool
deriving DecidableEq, Repr

inductive IntW | w8 | w16 | w32 | w64 | size deriving DecidableEq, Repr
inductive FltW | f16 | bf16 | f32 | f64 deriving DecidableEq, Repr
inductive GArg | ty (t : Ty) | num (n : Int) deriving DecidableEq, Repr

inductive Key
  | int (signed : Bool) (w : IntW) | float (w : FltW) | bool | char | str
  | ref (w : Bool) (t : Ty) | ptr (w : Bool) (t : Ty)
  | array (t : Ty) (n : Nat) | slice (t : Ty) (align : Option Nat) | tuple (ts : List Ty)
  | adt (d : Nat) (args : List GArg) | fn (ps : List Ty) (ret : Ty) (needs : List Nat)
  | vec (t : Ty) (n : Nat) | mask (w n : Nat)
deriving DecidableEq, Repr

inductive Shape | struct (fs : List Ty) | enum (vs : List (List Ty)) deriving DecidableEq, Repr

structure Lay where
  size : Nat
  align : Nat
  offs : List (List Nat)
deriving DecidableEq, Repr

structure Types where
  keys : Array Key
  shapes : Array (Option Shape)
  lays : Array Lay

inductive TrapKind
  | overflow | bounds | divByZero | assert | outOfMemory | stackOverflow | unwrap
  | unsupportedCpu | deadlock | contract
deriving DecidableEq, Repr

inductive Opnd
  | val (v : Vid) | int (z : Int) (t : Option Ty) | float (w : FltW) (bits : Nat) | str (s : Nat)
  | fn (f : FnId) | ty (t : Ty)
deriving DecidableEq, Repr

inductive Arith | add | sub | mul | div | rem | neg | shl | shr deriving DecidableEq, Repr
inductive Total
  | addWrap | subWrap | mulWrap | shlWrap | shrWrap | addSat | subSat | mulSat
  | and | or | xor | not | rotl | rotr | popcount | clz | ctz | bswap | reverseBits
  | eq | ne | lt | le | gt | ge | mulWide | checkedAdd | checkedSub | checkedMul
deriving DecidableEq, Repr
inductive Cast | exact | wrap | sat | round | try deriving DecidableEq, Repr

inductive FltOp
  | abs | sqrt | floor | ceil | round | trunc | copysign | min | max | minNum | maxNum | fma | clmul
  | clmulHi
deriving DecidableEq, Repr

inductive LaneOp
  | maskAll | maskNone | vecSplat | vecNeg | vecAbs | vecSqrt | vecFloor | vecCeil | vecRound | vecTrunc
  | vecAbsWrap | vecPopcount | vecClz | vecNot | vecBswap | vecReverseBits | vecReduceAdd | vecReduceAddWrap
  | vecReduceMin | vecReduceMax | vecReduceAnd | vecReduceOr | vecScanAdd | vecScanAddWrap | vecCast
  | vecCastWrap | vecCastSat | vecCastRound | vecCastTry | vecBitcast | vecSplit | vecWidenLo | vecWidenHi
  | vecAddPairs | maskNot | maskToBits | maskToVec | maskFirstN | maskRewiden | vecAdd | vecSub | vecMul
  | vecDiv | vecCopysign | vecMin | vecMax | vecMinNum | vecMaxNum | vecMinX86 | vecMaxX86 | vecAddWrap
  | vecSubWrap | vecMulWrap | vecAddSat | vecSubSat | vecMulSat | vecMulHi | vecCheckedAdd | vecCheckedSub
  | vecCheckedMul | vecDivLanes | vecAnd | vecOr | vecXor | vecAndnot | vecShl | vecShr | vecShlWrap
  | vecShrWrap | vecRotl | vecRotr | vecEq | vecNe | vecLt | vecLe | vecGt | vecGe | vecReduceAddOrdered
  | vecJoin | vecNarrowWrap | vecNarrowSat | vecMulWideLo | vecMulWideHi | vecDotPairsWrap | vecLookup
  | vecLookup16 | vecExtract | vecCompress | vecExpand | maskAnd | maskOr | maskXor | vecFma | maskSelect
  | vecDivConst | vecPermute
deriving DecidableEq, Repr

inductive VecMem
  | load | store | loadAligned | storeAligned | storeStream | loadMasked | storeMasked | gather | scatter
deriving DecidableEq, Repr

inductive Table | site | pc | stack | gpu | mainAddr | signalHandler | threadStart deriving DecidableEq, Repr

inductive Sys
  | syscall0 | syscall1 | syscall2 | syscall3 | syscall4 | syscall5 | syscall6 | ccall0 | ccall1 | ccall2
  | ccall3 | ccall4 | ccall5 | ccall6 | ccall7 | ccall8 | ccall9 | ccall10 | ccall11 | ccall12 | cpuid
  | xgetbv | dlError | dlOpen | dlSym | linkDynamic | cpuBaseline | threadClone | atomicLoadU32
  | atomicLoadU64 | atomicXchgU32 | atomicXchgU64 | atomicAddU32 | atomicAddU64 | atomicCasU32 | atomicCasU64
  | wasmHeapBase | wasmMemoryGrow | wasmMemorySize | wasmUnreachable
  | libAbort | libRegion | libRelocated | libResume | callOnHost
deriving DecidableEq, Repr

inductive Op
  | arith (o : Arith) | total (o : Total) | cast (c : Cast) | flt (o : FltOp) | lane (o : LaneOp)
  | select | make | get | set
  | enumMake (v : Nat) | enumTag | enumGet (v f : Nat)
  | slot | load | store
  | addrField (i : Nat) | addrEnumField (v f : Nat) | addrElem
  | sliceMake | sliceLen | slicePtr
  | checkBounds | panic (k : TrapKind)
  | fnMake (f : FnId) | call (f : FnId) | callInd | cpuInit | callOnStack
  | staticAddr (i : Nat) | table (t : Table) | threadBlock | setThreadBlock | copyBytes | fillBytes
  | vecMem (o : VecMem) | storeStream | fenceStream
  | sys (o : Sys)
  | prefetch (n : Nat)
deriving DecidableEq, Repr

structure Inst where
  res : Option Vid
  op : Op
  ty : Option Ty
  args : List Opnd
  tys : List (Option Ty)
  site : Option Nat
deriving DecidableEq, Repr

structure Target where
  blk : Bid
  args : List Opnd
deriving DecidableEq, Repr

inductive Term
  | br (t : Target) | cbr (c : Opnd) (t f : Target)
  | switch (c : Opnd) (cases : List (Int × Target)) (other : Target)
  | ret (o : Option Opnd) | unreachable
deriving DecidableEq, Repr

structure Block where
  params : List (Vid × Ty)
  insts : Array Inst
  term : Term
deriving DecidableEq, Repr

inductive CTerm | zero | result | lenResult | par (i : Nat) | lenPar (i : Nat) deriving DecidableEq, Repr

structure Claim where
  post : Bool
  checked : Bool
  a : CTerm
  b : CTerm
  w : Int
deriving DecidableEq, Repr

structure Head where
  name : FnName
  path : String
  gargs : List GArg
  params : List Ty
  ret : Option Ty
  needs : List Nat
  symbol : Option String
  library : Option String
  variadic : Bool
  known : Bool
  altstack : Bool
  unbuilt : Bool
  site : Option Nat
  hasBody : Bool
deriving DecidableEq, Repr

structure Fn where
  head : Head
  claims : List Claim
  body : Option (Array Block)
deriving DecidableEq

structure Site where
  file : List UInt8
  line : Nat
  col : Nat
  path : String
deriving DecidableEq

structure Ref where
  off : Nat
  target : Nat ⊕ Nat
  add : Nat
deriving DecidableEq

structure Static where
  ty : Ty
  path : String
  data : List (Nat × List UInt8)
  refs : List Ref
deriving DecidableEq

inductive Level | lowered | checked | opt deriving DecidableEq, Repr

structure Tables where
  target : String
  release : Bool
  types : Types
  decls : List (Nat × Bool × String)
  strs : Array (List UInt8)
  sites : Array Site
  statics : Array Static
  main : Option FnId
  init : Option FnId
  cell : Option Nat

structure Module where
  tab : Tables
  level : Level
  fns : Array (Option Fn)

def Module.fn? (M : Module) (f : FnId) : Option Fn := (M.fns[f]?).join
def Module.body? (M : Module) (f : FnId) : Option (Array Block) := (M.fn? f).bind (·.body)
def Module.block? (M : Module) (f : FnId) (b : Bid) : Option Block := (M.body? f).bind (·[b]?)
def Module.head? (M : Module) (f : FnId) : Option Head := (M.fn? f).map (·.head)

def Types.key (T : Types) (t : Ty) : Key := T.keys.getD t (.tuple [])
def Types.lay (T : Types) (t : Ty) : Lay := T.lays.getD t ⟨0, 1, []⟩
def Types.shape (T : Types) (t : Ty) : Shape := (T.shapes.getD t none).getD (.struct [])

end Ir

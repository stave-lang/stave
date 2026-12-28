import Std.Data.TreeSet
import Ir.Less
import IrText.Ops
import IrWf.Strict
set_option autoImplicit false

namespace Ir.Wf

def member (T : Types) (t : Ty) (o : Option Opnd) : Option Ty :=
  match T.key t with
  | .array u _ => some u
  | _ => match o with
    | some (.int z _) => if z < 0 then none else (T.members t)[z.toNat]?
    | _ => none

def optional (T : Types) (t : Ty) : Bool :=
  match T.key t with
  | .adt _ _ => match T.shape t with
    | .enum vs => vs.any (·.length == 1) && vs.any (·.isEmpty) && (T.part t).isInt
    | .struct _ => false
  | _ => false

def casts (T : Types) (c : Cast) (s : Option Ty) (t : Ty) : Bool :=
  match c with
  | .exact => match T.key t with
    | .ref _ u | .ptr _ u => !T.wide u || s.any (fat T)
    | k => k.isInt || s == some t
  | .wrap | .sat => num T t
  | .round => s == some t
  | .try => optional T t

def arity : Op → Option Nat
  | .arith o => some o.count
  | .total o => some o.count
  | .flt o => some o.count
  | .lane .vecPermute => none
  | .lane o => some o.count
  | .vecMem o => some o.count
  | .sys o => some o.params.length
  | .cast _ | .load | .enumTag | .enumGet _ _ | .addrField _ | .addrEnumField _ _ | .sliceLen | .slicePtr | .fnMake _
  | .setThreadBlock => some 1
  | .select | .set | .copyBytes | .fillBytes | .callOnStack => some 3
  | .get | .store | .storeStream | .addrElem | .sliceMake | .checkBounds | .prefetch _ => some 2
  | .slot | .cpuInit | .staticAddr _ | .table _ | .axis _ | .threadBlock | .fenceStream | .panic _ => some 0
  | .make | .enumMake _ | .call _ | .callInd => none

def named : Opnd → Bool | .val _ => true | _ => false

def head (tys : List (Option Ty)) (p : Ty → Bool) : Bool := (tys.getD 0 none).any p

def callee (T : Types) (tys : List (Option Ty)) (args : List Opnd) : Bool :=
  match args with | .fn _ :: _ => true | _ => head tys (code T)

def value (T : Types) (op : Op) (t : Ty) (tys : List (Option Ty)) (args : List Opnd) : Say :=
  match op with
  | .arith _ => need (num T t && tys.all (· == some t)) "numbers of one type"
  | .total .eq | .total .ne | .total .lt | .total .le | .total .gt | .total .ge =>
    need (T.key t == .bool && (!args.any named || tys.getD 0 none == tys.getD 1 none)) "a comparison of one type"
  | .total .mulWide => need (match T.key t with | .tuple [h, l] => whole T h && whole T l | _ => false) "a pair of numbers"
  | .total .checkedAdd | .total .checkedSub | .total .checkedMul => need (optional T t) "an optional number"
  | .total _ => need (num T t && tys.all (· == some t)) "numbers of one type"
  | .cast c => need (casts T c (tys.getD 0 none) t) "a cast between types that do not fit"
  | .select => need (tys.drop 1 == [some t, some t]) "two values of the type of the result"
  | .make => match T.key t with
    | .array u n => need (tys.length == n && tys.all (· == some u)) "the elements of an array"
    | _ => need (record T t && (T.members t).map some == tys) "the fields of a struct"
  | .get => need (tys.length == 2 && head tys fun ta => member T ta args[1]? == some t) "a field of the type of the result"
  | .set => need (tys.getD 0 none == some t && (tys.getD 2 none).isSome && member T t args[1]? == tys.getD 2 none) "a field of the type of the value"
  | .enumMake v => need (match T.variant t v with | some us => us.map some == tys | none => false) "the fields of a variant"
  | .enumTag => need (T.key t == .int false .w32 && head tys (sums T)) "the tag of an enum"
  | .enumGet v f => need (head tys fun ta => match T.variant ta v with | some us => us[f]? == some t | none => false) "a field of a variant"
  | .slot | .addrField _ | .addrEnumField _ _ | .addrElem | .slicePtr | .staticAddr _ => need (thin T t) "an address"
  | .load => need (head tys fun ta => T.pointee ta == t && thin T ta) "a load through an address of the type"
  | .sliceMake => need (fat T t) "a slice"
  | .sliceLen => need (word T t && head tys (fat T)) "a length"
  | .fnMake _ => need (code T t) "a function value"
  | .callInd => need (callee T tys args) "a call of a function value"
  | .call _ | .sys _ | .flt _ | .lane _ => .ok ()
  | .callOnStack => need (word T t) "a status"
  | .table _ => need (word T t || thin T t) "a word"
  | .axis _ => need (T.key t == .int false .w32) "a u32"
  | .threadBlock => need (word T t || thin T t) "a word"
  | .vecMem o => need o.loads "a vector"
  | .store | .storeStream | .checkBounds | .panic _ | .cpuInit | .setThreadBlock | .copyBytes | .fillBytes | .fenceStream
  | .prefetch _ => need false "an operation without a value"

def effect (T : Types) (op : Op) (tys : List (Option Ty)) (args : List Opnd) : Say :=
  match op with
  | .store | .storeStream => need (head tys fun ta => thin T ta && tys.getD 1 none == some (T.pointee ta)) "a store through an address of the type"
  | .checkBounds => need (!args.all named || tys.getD 0 none == tys.getD 1 none) "an index and a length of one type"
  | .vecMem o => need (!o.loads) "a vector without a name"
  | .callInd => need (callee T tys args) "a call of a function value"
  | .call _ | .callOnStack | .sys _ | .panic _ | .cpuInit | .setThreadBlock | .copyBytes | .fillBytes | .fenceStream | .prefetch _ => .ok ()
  | _ => need false "a value without a name"

def opnd (T : Types) (N : Names) (t : Ty) : Opnd → Bool
  | .val v => N.ty v == some t
  | .int z u => u == some t && T.holds t z
  | .float w _ => T.key t == .float w
  | .str _ => fat T t
  | .fn _ => code T t
  | .ty _ => false

def loose (T : Types) (N : Names) (o : Opnd) (t : Option Ty) : Bool :=
  match t with
  | some t => opnd T N t o
  | none => match o with | .fn _ => true | _ => false

def result (T : Types) (r : Array Nat) (i : Inst) : Say :=
  match i.ty with
  | some t =>
    if solid r t then if T.param i.op t (T.keysOf i.tys) then .ok () else value T i.op t i.tys i.args
    else need false "a value of a type without a size"
  | none => if i.res.isNone then effect T i.op i.tys i.args else need false "a name without a type"

def fitsCall (M : Module) (i : Inst) : Bool :=
  match i.op with
  | .call f => match M.head? f with
    | some h => all2 (suits M.tab.types) h.params (if h.variadic then i.tys.take h.params.length else i.tys) &&
        (i.ty.isNone || h.ret == i.ty)
    | none => false
  | _ => true

def points (T : Types) (t : Ty) (u : Option Ty) : Bool := thin T t && u == some (T.pointee t)

def element (T : Types) (t u : Ty) : Bool :=
  match T.key (T.pointee t) with
  | .array e _ | .slice e _ => e == u
  | .str => T.key u == .int false .w8
  | _ => T.pointee t == u

def abi (T : Types) (a : Read.Abi) (t : Option Ty) : Bool :=
  match a, t.map T.key with
  | .usize, some (.int false .size) => true
  | .u8, some (.int false .w8) => true
  | .u16, some (.int false .w16) => true
  | .u32, some (.int false .w32) => true
  | .u64, some (.int false .w64) => true
  | .constPtrU8, some (.ptr false u) => T.key u == .int false .w8
  | .constPtrU16, some (.ptr false u) => T.key u == .int false .w16
  | .constPtrU32, some (.ptr false u) => T.key u == .int false .w32
  | .constPtrU64, some (.ptr false u) => T.key u == .int false .w64
  | .mutPtrU8, some (.ptr true u) => T.key u == .int false .w8
  | .mutPtrU16, some (.ptr true u) => T.key u == .int false .w16
  | .mutPtrU32, some (.ptr true u) => T.key u == .int false .w32
  | .mutPtrU64, some (.ptr true u) => T.key u == .int false .w64
  | _, _ => false

def lanesOk (T : Types) (o : LaneOp) (t : Ty) (tys : List (Option Ty)) : Bool :=
  let same := tys.all (· == some t)
  let alike := match tys with | a :: r => a.isSome && r.all (· == a) | [] => true
  match o with
  | .vecNeg | .vecAbs | .vecSqrt | .vecFloor | .vecCeil | .vecRound | .vecTrunc | .vecAbsWrap | .vecPopcount | .vecClz | .vecNot
  | .vecBswap | .vecReverseBits | .vecScanAdd | .vecScanAddWrap | .maskNot | .vecAdd | .vecSub | .vecMul | .vecDiv | .vecCopysign
  | .vecMin | .vecMax | .vecMinNum | .vecMaxNum | .vecMinX86 | .vecMaxX86 | .vecAddWrap | .vecSubWrap | .vecMulWrap | .vecAddSat
  | .vecSubSat | .vecMulSat | .vecMulHi | .vecDivLanes | .vecAnd | .vecOr | .vecXor | .vecAndnot | .vecFma
  | .maskAnd | .maskOr | .maskXor => same
  | .vecReduceAdd | .vecReduceAddWrap | .vecReduceMin | .vecReduceMax | .vecReduceAnd | .vecReduceOr =>
    head tys fun u => match T.key u with | .vec e _ => e == t | _ => false
  | .vecEq | .vecNe | .vecLt | .vecLe | .vecGt | .vecGe | .vecCheckedAdd | .vecCheckedSub | .vecCheckedMul | .vecJoin
  | .vecNarrowWrap | .vecNarrowSat | .vecMulWideLo | .vecMulWideHi => alike
  | _ => true

def source (T : Types) (s : Option Ty) (t : Ty) : Bool :=
  s == some t || s.any fun u => num T u || thin T u || fat T u || code T u || sums T u || (T.key u).opaque

def gives (T : Types) (o : Sys) (t : Ty) : Bool :=
  match o with
  | .syscall0 | .syscall1 | .syscall2 | .syscall3 | .syscall4 | .syscall5 | .syscall6 | .threadClone => T.key t == .int true .size
  | .mmioReadU8 | .readOnceU8 | .ldarU8 => T.key t == .int false .w8
  | .mmioReadU16 | .readOnceU16 | .ldarU16 => T.key t == .int false .w16
  | .xgetbv | .cpuBaseline | .atomicLoadU64 | .atomicXchgU64 | .atomicAddU64 | .atomicCasU64
  | .mmioReadU64 | .readOnceU64 | .ldarU64 | .atomicLoadRelaxedU64 | .lseAddRelaxedU64 | .lseAddAcqU64
  | .lseAddRelU64 | .lseAddAcqrelU64 | .lseClrAcqrelU64 | .lseSetAcqrelU64 | .lseEorAcqrelU64
  | .lseSwpAcqrelU64 | .lseCasRelaxedU64 | .lseCasAcqU64 | .lseCasRelU64 | .lseCasAcqrelU64
  | .specIndexMaskU64 | .mrsSysReg | .daifGet => T.key t == .int false .w64
  | .ldAcquireSysU64 | .ldAcquireGpuU64 | .ldRelaxedGpuU64 | .atomAddGpuU64 | .atomAddGpuU64Acqrel | .atomOrGpuU64
  | .atomOrGpuU64Acqrel | .atomAndGpuU64 | .atomAndGpuU64Acqrel | .atomMinGpuU64 | .atomMinGpuU64Acqrel
  | .atomMaxGpuU64 | .atomMaxGpuU64Acqrel | .atomExchGpuU64 | .atomExchGpuU64Acqrel | .atomCasGpuU64
  | .atomCasGpuU64Acqrel | .globaltimer | .clock64 => T.key t == .int false .w64
  | .atomicLoadU32 | .atomicXchgU32 | .atomicAddU32 | .atomicCasU32 | .wasmMemoryGrow | .wasmMemorySize
  | .mmioReadU32 | .readOnceU32 | .ldarU32 | .atomicLoadRelaxedU32 | .lseAddRelaxedU32 | .lseSwpAcqrelU32
  | .lseCasAcqrelU32 | .specIndexMaskU32 => T.key t == .int false .w32
  | .ldAcquireSysU32 | .ldAcquireGpuU32 | .ldRelaxedGpuU32 | .atomAddGpuU32 | .atomAddGpuU32Acqrel | .atomOrGpuU32
  | .atomOrGpuU32Acqrel | .atomAndGpuU32 | .atomAndGpuU32Acqrel | .atomMinGpuU32 | .atomMinGpuU32Acqrel
  | .atomMaxGpuU32 | .atomMaxGpuU32Acqrel | .atomExchGpuU32 | .atomExchGpuU32Acqrel | .atomCasGpuU32
  | .atomCasGpuU32Acqrel | .laneid | .smid | .activemask | .matchAnyU32 | .shflIdxU32 | .voteBallot | .ldSharedU32
  | .atomAddSharedU32 | .atomExchSharedU32 | .atomCasSharedU32 => T.key t == .int false .w32
  | .wasmUnreachable | .libAbort | .libResume | .mmioWriteU8 | .mmioWriteU16 | .mmioWriteU32
  | .mmioWriteU64 | .writeOnceU8 | .writeOnceU16 | .writeOnceU32 | .writeOnceU64 | .stlrU8 | .stlrU16
  | .stlrU32 | .stlrU64 | .atomicStoreRelaxedU32 | .atomicStoreRelaxedU64 | .compilerFence | .dmbIsh
  | .dmbIshld | .dmbIshst | .dmbOsh | .dmbOshld | .dmbOshst | .dmbSy | .dsbIsh | .dsbIshld | .dsbIshst
  | .dsbOsh | .dsbOshld | .dsbOshst | .dsbSy | .isb | .csdb | .sb | .ssbb | .pssbb | .clrbhb | .msrSysReg
  | .daifSetMask | .daifClrMask | .setPanVal | .setSpselVal | .tlbiVmalle1 | .tlbiVmalle1is | .tlbiVae1
  | .tlbiVae1is | .tlbiVale1 | .tlbiVale1is | .tlbiVaae1is | .tlbiAside1 | .tlbiAside1is | .dcCvac
  | .dcCvau | .dcCivac | .dcIvac | .dcZva | .icIvau | .icIallu | .icIalluis | .eretTrap | .svcImm
  | .hvcImm | .smcImm | .brkImm | .wfi | .wfe | .sev | .sevl | .yieldHint => false
  | .stReleaseSysU32 | .stReleaseSysU64 | .stReleaseGpuU32 | .stReleaseGpuU64 | .stRelaxedGpuU32 | .stRelaxedGpuU64
  | .fenceScGpu | .fenceScSys | .fenceAcqrelGpu | .nanosleep | .barSync | .barWarpSync | .stSharedU32 | .threadExit => false
  | .cpuid => match T.key t with | .tuple us => us.length == 4 && us.all (T.key · == .int false .w32) | _ => false
  | _ => T.key t == .int false .size

def tidy (T : Types) (i : Inst) : Bool :=
  let t := i.ty.getD 0
  let on := fun k p => (i.tys.getD k none).any p
  match i.op with
  | .arith _ => i.tys.all (· == i.ty)
  | .total .eq | .total .ne | .total .lt | .total .le | .total .gt | .total .ge =>
    T.key t == .bool && (!i.args.any named || i.tys.getD 0 none == i.tys.getD 1 none)
  | .select => on 0 (fun u => T.key u == .bool || isMask T u) && i.tys.drop 1 == [i.ty, i.ty]
  | .cast _ => source T (i.tys.getD 0 none) t
  | .total .checkedAdd | .total .checkedSub | .total .checkedMul => i.tys.all fun u => u.any fun u => T.key u == T.part t
  | .total .mulWide => i.tys.all (· == (T.members t).head?)
  | .total _ => i.tys.all (· == i.ty)
  | .flt _ => i.tys.all (· == i.ty)
  | .lane o => lanesOk T o t i.tys
  | .addrField f => on 0 fun a => points T t (T.members (T.pointee a))[f]?
  | .addrEnumField v f => on 0 fun a => points T t ((T.variant (T.pointee a) v).bind (·[f]?))
  | .addrElem => on 0 (fun a => (thin T a || fat T a) && element T a (T.pointee t)) && on 1 (word T)
  | .sliceMake => on 0 (fun a => thin T a && element T t (T.pointee a)) && on 1 (word T)
  | .slicePtr => on 0 fun a => fat T a && element T a (T.pointee t)
  | .copyBytes => on 0 (thin T) && on 1 (thin T) && on 2 (word T)
  | .fillBytes => on 0 (thin T) && on 1 (fun u => T.key u == .int false .w8) && on 2 (word T)
  | .setThreadBlock => on 0 (word T)
  | .callOnStack => i.tys.all fun u => u.any (word T)
  | .sys o => all2 (abi T) o.params i.tys && i.ty.isSome == o.answers && i.ty.all (gives T o)
  | .vecMem o =>
    let v := if o.loads then t else (i.tys.getD 2 none).getD 0
    let lanes := match T.key v with | .vec e n => some (e, n) | _ => none
    lanes.any (fun l => on 0 (fun a => (thin T a || fat T a) && element T a l.1) &&
      match o with
      | .gather | .scatter => on 1 (fun u => match T.key u with | .vec _ n => n == l.2 | _ => false)
      | _ => on 1 (word T)) &&
    match o with
    | .loadMasked => on 2 (isMask T)
    | .storeMasked => on 3 (isMask T)
    | _ => true
  | _ => true

def inst (M : Module) (r : Array Nat) (N : Names) (i : Inst) : Say := do
  need (all2 (loose M.tab.types N) i.args i.tys) "an operand of another type"
  need (i.tys.all fun t => t.all (solid r)) "an operand of a type without a size"
  need ((arity i.op).all (· == i.args.length)) "a missing or additional operand"
  result M.tab.types r i
  need (fitsCall M i) "a call that does not fit the function"
  need (tidy M.tab.types i) "an operand that the operation does not take"
  need (strict M i) "a type that the operation does not take"
  need (built M.tab.target i.op) "an operation that is not built for the target"
  need (lent M.tab.types i) "a write through a shared pointer, or a mutable pointer made from one"

def target (T : Types) (N : Names) (bs : Array Block) (g : Target) : Bool :=
  match bs[g.blk]? with
  | some k => g.blk != 0 && all2 (fun (p : Vid × Ty) o => opnd T N p.2 o) k.params g.args
  | none => false

def isBool (T : Types) (N : Names) (o : Opnd) : Bool :=
  match o with
  | .val v => (N.ty v).any fun t => T.key t == .bool
  | .int _ t => t.any fun t => T.key t == .bool
  | _ => false

def isNum (T : Types) (N : Names) (o : Opnd) : Bool :=
  match o with
  | .val v => (N.ty v).any (num T)
  | .int _ t => t.any (num T)
  | _ => false

def once (cs : List (Int × Target)) : Bool :=
  (cs.foldl (fun (s : Std.TreeSet Int) c => s.insert c.1) ∅).size == cs.length

def term (T : Types) (N : Names) (bs : Array Block) (ret : Option Ty) : Term → Say
  | .br g => need (target T N bs g) "a jump that does not fit the block"
  | .cbr c g h => do
    need (isBool T N c) "a branch on something other than a bool"
    need (target T N bs g && target T N bs h) "a jump that does not fit the block"
  | .switch c cs d => do
    need (isNum T N c) "a switch on something other than a number"
    need (once cs) "a switch value that stands twice"
    need (cs.all (fun c => target T N bs c.2) && target T N bs d) "a jump that does not fit the block"
  | .ret o => need (match o, ret with | some o, some t => opnd T N t o | none, none => true | _, _ => false) "a result of another type"
  | .unreachable => .ok ()

def closed (k : Block) : Bool :=
  k.insts.toList.zipIdx.all fun x => x.1.op != .sys .wasmUnreachable || x.2 + 1 == k.insts.size && k.term == .unreachable

def seenAll (N : Names) (D : Dom) (b n : Nat) (vs : List Vid) : Bool := vs.all (N.sees D b n)

def body (M : Module) (r : Array Nat) (N : Names) (D : Dom) (b : Nat) (np : Nat) : Bool → Nat → List Inst → Except (Nat × String) Unit
  | _, _, [] => .ok ()
  | front, p, i :: is =>
    match (do
      need (seenAll N D b (np + p) (i.args.flatMap Opnd.uses)) "a name that is read before it has a value"
      need (i.op != .slot || (front && b == 0)) "a slot after another instruction"
      inst M r N i : Say) with
    | .error e => .error (p, e)
    | .ok _ => body M r N D b np (front && i.op == .slot) (p + 1) is

def block (M : Module) (r : Array Nat) (N : Names) (D : Dom) (bs : Array Block) (ret : Option Ty) (b : Nat) (k : Block) :
    Except (Nat × String) Unit :=
  if D.reached b then
    match body M r N D b k.params.length true 0 k.insts.toList with
    | .error e => .error e
    | .ok _ => match (do
        need (closed k) "code after an operation that does not return"
        need (seenAll N D b (k.params.length + k.insts.size) k.term.uses) "a name that is read before it has a value"
        term M.tab.types N bs ret k.term : Say) with
      | .error e => .error (k.insts.size, e)
      | .ok _ => .ok ()
  else .error (0, "a block that no jump reaches")

def blocks (M : Module) (r : Array Nat) (N : Names) (D : Dom) (bs : Array Block) (ret : Option Ty) : Nat → List Block → Except (Nat × Nat × String) Unit
  | _, [] => .ok ()
  | b, k :: ks =>
    if N.block b k && k.params.all (fun p => solid r p.2) then match block M r N D bs ret b k with
      | .error (p, e) => .error (b, p, e)
      | .ok _ => blocks M r N D bs ret (b + 1) ks
    else .error (b, 0, "a name that is defined twice, or without a type")

def fn (M : Module) (r : Array Nat) (x : Fn) : Except (Nat × Nat × String) Unit :=
  match x.body with
  | none => .ok ()
  | some bs =>
    let D := Dom.find bs
    if (bs[0]?.map fun k => k.params.map (·.2)) = some x.head.params then
      if D.check bs then blocks M r (Names.make bs) D bs x.head.ret 0 bs.toList
      else .error (0, 0, "a jump to a block that is not there, or no tree of dominators")
    else .error (0, 0, "a first block with other parameters than the function")

def fnAt (M : Module) (r : Array Nat) (f : FnId) : Except Why Unit :=
  match M.fn? f with
  | none => .ok ()
  | some x => match fn M r x with
    | .ok _ => .ok ()
    | .error (b, p, e) => .error (.differs b p s!"{x.head.path}: {e}")

def fns (M : Module) (r : Array Nat) : List FnId → Except Why Unit
  | [] => .ok ()
  | f :: fs => match fnAt M r f with
    | .ok _ => fns M r fs
    | .error e => .error e

def check (M : Module) : Except Why Unit :=
  match M.flaw with
  | some x => .error (.differs x.blk x.pos s!"{((M.head? x.fn).map (·.path)).getD "?"}: {x.what}")
  | none =>
    let r := ranks M.tab.types
    match typesBad M.tab.types r with
    | some (t, e) => .error (.text 1 s!"type {t}, {repr (M.tab.types.key t)}: {e}")
    | none => fns M r (List.range M.fns.size)

end Ir.Wf

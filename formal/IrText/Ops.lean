import Ir
set_option autoImplicit false

namespace Ir

inductive Read.Abi
  | usize | u8 | u16 | u32 | u64
  | constPtrU8 | constPtrU16 | constPtrU32 | constPtrU64
  | mutPtrU8 | mutPtrU16 | mutPtrU32 | mutPtrU64
deriving DecidableEq, Repr

def Arith.words : List Arith :=
  [.add, .sub, .mul, .div, .rem, .neg, .shl, .shr]

def Arith.word : Arith → String
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"
  | .div => "div"
  | .rem => "rem"
  | .neg => "neg"
  | .shl => "shl"
  | .shr => "shr"

def Arith.count : Arith → Nat
  | .neg => 1
  | _ => 2

def Total.words : List Total :=
  [.addWrap, .subWrap, .mulWrap, .shlWrap, .shrWrap, .addSat, .subSat, .mulSat, .and, .or, .xor, .not, .rotl,
   .rotr, .popcount, .clz, .ctz, .bswap, .reverseBits, .eq, .ne, .lt, .le, .gt, .ge, .mulWide, .checkedAdd,
   .checkedSub, .checkedMul]

def Total.word : Total → String
  | .addWrap => "add.wrap"
  | .subWrap => "sub.wrap"
  | .mulWrap => "mul.wrap"
  | .shlWrap => "shl.wrap"
  | .shrWrap => "shr.wrap"
  | .addSat => "add.sat"
  | .subSat => "sub.sat"
  | .mulSat => "mul.sat"
  | .and => "and"
  | .or => "or"
  | .xor => "xor"
  | .not => "not"
  | .rotl => "rotl"
  | .rotr => "rotr"
  | .popcount => "popcount"
  | .clz => "clz"
  | .ctz => "ctz"
  | .bswap => "bswap"
  | .reverseBits => "reverse_bits"
  | .eq => "eq"
  | .ne => "ne"
  | .lt => "lt"
  | .le => "le"
  | .gt => "gt"
  | .ge => "ge"
  | .mulWide => "mul.wide"
  | .checkedAdd => "checked_add"
  | .checkedSub => "checked_sub"
  | .checkedMul => "checked_mul"

def Total.count : Total → Nat
  | .not | .popcount | .clz | .ctz | .bswap | .reverseBits => 1
  | _ => 2

def Cast.words : List Cast :=
  [.exact, .wrap, .sat, .round, .try]

def Cast.word : Cast → String
  | .exact => "cast"
  | .wrap => "cast.wrap"
  | .sat => "cast.sat"
  | .round => "cast.round"
  | .try => "cast.try"

def FltOp.words : List FltOp :=
  [.abs, .sqrt, .floor, .ceil, .round, .trunc, .copysign, .min, .max, .minNum, .maxNum, .fma, .clmul, .clmulHi]

def FltOp.word : FltOp → String
  | .abs => "abs"
  | .sqrt => "sqrt"
  | .floor => "floor"
  | .ceil => "ceil"
  | .round => "round"
  | .trunc => "trunc"
  | .copysign => "copysign"
  | .min => "min"
  | .max => "max"
  | .minNum => "min_num"
  | .maxNum => "max_num"
  | .fma => "fma"
  | .clmul => "clmul"
  | .clmulHi => "clmul_hi"

def FltOp.count : FltOp → Nat
  | .abs | .sqrt | .floor | .ceil | .round | .trunc => 1
  | .fma => 3
  | _ => 2

def LaneOp.words : List LaneOp :=
  [.maskAll, .maskNone, .vecSplat, .vecNeg, .vecAbs, .vecSqrt, .vecFloor, .vecCeil, .vecRound, .vecTrunc,
   .vecAbsWrap, .vecPopcount, .vecClz, .vecNot, .vecBswap, .vecReverseBits, .vecReduceAdd, .vecReduceAddWrap,
   .vecReduceMin, .vecReduceMax, .vecReduceAnd, .vecReduceOr, .vecScanAdd, .vecScanAddWrap, .vecCast,
   .vecCastWrap, .vecCastSat, .vecCastRound, .vecCastTry, .vecBitcast, .vecSplit, .vecWidenLo, .vecWidenHi,
   .vecAddPairs, .maskNot, .maskToBits, .maskToVec, .maskFirstN, .maskRewiden, .vecAdd, .vecSub, .vecMul,
   .vecDiv, .vecCopysign, .vecMin, .vecMax, .vecMinNum, .vecMaxNum, .vecMinX86, .vecMaxX86, .vecAddWrap,
   .vecSubWrap, .vecMulWrap, .vecAddSat, .vecSubSat, .vecMulSat, .vecMulHi, .vecCheckedAdd, .vecCheckedSub,
   .vecCheckedMul, .vecDivLanes, .vecAnd, .vecOr, .vecXor, .vecAndnot, .vecShl, .vecShr, .vecShlWrap,
   .vecShrWrap, .vecRotl, .vecRotr, .vecEq, .vecNe, .vecLt, .vecLe, .vecGt, .vecGe, .vecReduceAddOrdered,
   .vecJoin, .vecNarrowWrap, .vecNarrowSat, .vecMulWideLo, .vecMulWideHi, .vecDotPairsWrap, .vecLookup,
   .vecLookup16, .vecExtract, .vecCompress, .vecExpand, .maskAnd, .maskOr, .maskXor, .vecFma, .maskSelect,
   .vecDivConst, .vecPermute]

def LaneOp.word : LaneOp → String
  | .maskAll => "mask.all"
  | .maskNone => "mask.none"
  | .vecSplat => "vec.splat"
  | .vecNeg => "vec.neg"
  | .vecAbs => "vec.abs"
  | .vecSqrt => "vec.sqrt"
  | .vecFloor => "vec.floor"
  | .vecCeil => "vec.ceil"
  | .vecRound => "vec.round"
  | .vecTrunc => "vec.trunc"
  | .vecAbsWrap => "vec.abs_wrap"
  | .vecPopcount => "vec.popcount"
  | .vecClz => "vec.clz"
  | .vecNot => "vec.not"
  | .vecBswap => "vec.bswap"
  | .vecReverseBits => "vec.reverse_bits"
  | .vecReduceAdd => "vec.reduce_add"
  | .vecReduceAddWrap => "vec.reduce_add_wrap"
  | .vecReduceMin => "vec.reduce_min"
  | .vecReduceMax => "vec.reduce_max"
  | .vecReduceAnd => "vec.reduce_and"
  | .vecReduceOr => "vec.reduce_or"
  | .vecScanAdd => "vec.scan_add"
  | .vecScanAddWrap => "vec.scan_add_wrap"
  | .vecCast => "vec.cast"
  | .vecCastWrap => "vec.cast.wrap"
  | .vecCastSat => "vec.cast.sat"
  | .vecCastRound => "vec.cast.round"
  | .vecCastTry => "vec.cast.try"
  | .vecBitcast => "vec.bitcast"
  | .vecSplit => "vec.split"
  | .vecWidenLo => "vec.widen_lo"
  | .vecWidenHi => "vec.widen_hi"
  | .vecAddPairs => "vec.add_pairs"
  | .maskNot => "mask.not"
  | .maskToBits => "mask.to_bits"
  | .maskToVec => "mask.to_vec"
  | .maskFirstN => "mask.first_n"
  | .maskRewiden => "mask.rewiden"
  | .vecAdd => "vec.add"
  | .vecSub => "vec.sub"
  | .vecMul => "vec.mul"
  | .vecDiv => "vec.div"
  | .vecCopysign => "vec.copysign"
  | .vecMin => "vec.min"
  | .vecMax => "vec.max"
  | .vecMinNum => "vec.min_num"
  | .vecMaxNum => "vec.max_num"
  | .vecMinX86 => "vec.min_x86"
  | .vecMaxX86 => "vec.max_x86"
  | .vecAddWrap => "vec.add.wrap"
  | .vecSubWrap => "vec.sub.wrap"
  | .vecMulWrap => "vec.mul.wrap"
  | .vecAddSat => "vec.add.sat"
  | .vecSubSat => "vec.sub.sat"
  | .vecMulSat => "vec.mul.sat"
  | .vecMulHi => "vec.mul_hi"
  | .vecCheckedAdd => "vec.checked_add"
  | .vecCheckedSub => "vec.checked_sub"
  | .vecCheckedMul => "vec.checked_mul"
  | .vecDivLanes => "vec.div_lanes"
  | .vecAnd => "vec.and"
  | .vecOr => "vec.or"
  | .vecXor => "vec.xor"
  | .vecAndnot => "vec.andnot"
  | .vecShl => "vec.shl"
  | .vecShr => "vec.shr"
  | .vecShlWrap => "vec.shl.wrap"
  | .vecShrWrap => "vec.shr.wrap"
  | .vecRotl => "vec.rotl"
  | .vecRotr => "vec.rotr"
  | .vecEq => "vec.eq"
  | .vecNe => "vec.ne"
  | .vecLt => "vec.lt"
  | .vecLe => "vec.le"
  | .vecGt => "vec.gt"
  | .vecGe => "vec.ge"
  | .vecReduceAddOrdered => "vec.reduce_add_ordered"
  | .vecJoin => "vec.join"
  | .vecNarrowWrap => "vec.narrow_wrap"
  | .vecNarrowSat => "vec.narrow_sat"
  | .vecMulWideLo => "vec.mul_wide_lo"
  | .vecMulWideHi => "vec.mul_wide_hi"
  | .vecDotPairsWrap => "vec.dot_pairs_wrap"
  | .vecLookup => "vec.lookup"
  | .vecLookup16 => "vec.lookup16"
  | .vecExtract => "vec.extract"
  | .vecCompress => "vec.compress"
  | .vecExpand => "vec.expand"
  | .maskAnd => "mask.and"
  | .maskOr => "mask.or"
  | .maskXor => "mask.xor"
  | .vecFma => "vec.fma"
  | .maskSelect => "mask.select"
  | .vecDivConst => "vec.div_const"
  | .vecPermute => "vec.permute"

def LaneOp.count : LaneOp → Nat
  | .maskAll | .maskNone => 0
  | .vecSplat | .vecNeg | .vecAbs | .vecSqrt | .vecFloor | .vecCeil | .vecRound | .vecTrunc | .vecAbsWrap
  | .vecPopcount | .vecClz | .vecNot | .vecBswap | .vecReverseBits | .vecReduceAdd | .vecReduceAddWrap
  | .vecReduceMin | .vecReduceMax | .vecReduceAnd | .vecReduceOr | .vecScanAdd | .vecScanAddWrap | .vecCast
  | .vecCastWrap | .vecCastSat | .vecCastRound | .vecCastTry | .vecBitcast | .vecSplit | .vecWidenLo
  | .vecWidenHi | .vecAddPairs | .maskNot | .maskToBits | .maskToVec | .maskFirstN | .maskRewiden => 1
  | .vecFma | .maskSelect => 3
  | _ => 2

def VecMem.words : List VecMem :=
  [.load, .store, .loadAligned, .storeAligned, .storeStream, .loadMasked, .storeMasked, .gather, .scatter]

def VecMem.word : VecMem → String
  | .load => "vec.load"
  | .store => "vec.store"
  | .loadAligned => "vec.load_aligned"
  | .storeAligned => "vec.store_aligned"
  | .storeStream => "vec.store_stream"
  | .loadMasked => "vec.load_masked"
  | .storeMasked => "vec.store_masked"
  | .gather => "vec.gather"
  | .scatter => "vec.scatter"

def VecMem.count : VecMem → Nat
  | .load | .loadAligned | .gather => 2
  | .storeMasked => 4
  | _ => 3

def TrapKind.words : List TrapKind :=
  [.overflow, .bounds, .divByZero, .assert, .outOfMemory, .stackOverflow, .unwrap, .unsupportedCpu, .deadlock,
   .contract]

def TrapKind.word : TrapKind → String
  | .overflow => "panic.overflow"
  | .bounds => "panic.bounds"
  | .divByZero => "panic.div_by_zero"
  | .assert => "panic.assert"
  | .outOfMemory => "panic.out_of_memory"
  | .stackOverflow => "panic.stack_overflow"
  | .unwrap => "panic.unwrap"
  | .unsupportedCpu => "panic.unsupported_cpu"
  | .deadlock => "panic.deadlock"
  | .contract => "panic.contract"

def Table.words : List Table :=
  [.site, .pc, .stack, .gpu, .mainAddr, .signalHandler, .threadStart]

def Table.word : Table → String
  | .site => "intrinsic.site_table"
  | .pc => "intrinsic.pc_table"
  | .stack => "intrinsic.stack_table"
  | .gpu => "intrinsic.gpu_table"
  | .mainAddr => "intrinsic.main_addr"
  | .signalHandler => "intrinsic.signal_handler_addr"
  | .threadStart => "intrinsic.thread_start_addr"

def Axis.words : List Axis :=
  [.tidX, .tidY, .tidZ, .ntidX, .ntidY, .ntidZ, .ctaidX, .ctaidY, .ctaidZ, .nctaidX, .nctaidY, .nctaidZ]

def Axis.word : Axis → String
  | .tidX => "intrinsic.tid_x"
  | .tidY => "intrinsic.tid_y"
  | .tidZ => "intrinsic.tid_z"
  | .ntidX => "intrinsic.ntid_x"
  | .ntidY => "intrinsic.ntid_y"
  | .ntidZ => "intrinsic.ntid_z"
  | .ctaidX => "intrinsic.ctaid_x"
  | .ctaidY => "intrinsic.ctaid_y"
  | .ctaidZ => "intrinsic.ctaid_z"
  | .nctaidX => "intrinsic.nctaid_x"
  | .nctaidY => "intrinsic.nctaid_y"
  | .nctaidZ => "intrinsic.nctaid_z"

def Sys.words : List Sys :=
  [.syscall0, .syscall1, .syscall2, .syscall3, .syscall4, .syscall5, .syscall6, .ccall0, .ccall1, .ccall2,
   .ccall3, .ccall4, .ccall5, .ccall6, .ccall7, .ccall8, .ccall9, .ccall10, .ccall11, .ccall12, .cpuid,
   .xgetbv, .dlError, .dlOpen, .dlSym, .linkDynamic, .cpuBaseline, .threadClone, .atomicLoadU32,
   .atomicLoadU64, .atomicXchgU32, .atomicXchgU64, .atomicAddU32, .atomicAddU64, .atomicCasU32,
   .atomicCasU64, .wasmHeapBase, .wasmMemoryGrow, .wasmMemorySize, .wasmUnreachable, .libAbort, .libRegion,
   .libRelocated, .libResume, .callOnHost, .mmioReadU8, .mmioReadU16, .mmioReadU32, .mmioReadU64,
   .mmioWriteU8, .mmioWriteU16, .mmioWriteU32, .mmioWriteU64, .readOnceU8, .readOnceU16, .readOnceU32,
   .readOnceU64, .writeOnceU8, .writeOnceU16, .writeOnceU32, .writeOnceU64, .ldarU8, .ldarU16, .ldarU32,
   .ldarU64, .stlrU8, .stlrU16, .stlrU32, .stlrU64, .atomicLoadRelaxedU32, .atomicLoadRelaxedU64,
   .atomicStoreRelaxedU32, .atomicStoreRelaxedU64, .lseAddRelaxedU32, .lseAddRelaxedU64, .lseAddAcqU64,
   .lseAddRelU64, .lseAddAcqrelU64, .lseClrAcqrelU64, .lseSetAcqrelU64, .lseEorAcqrelU64, .lseSwpAcqrelU32,
   .lseSwpAcqrelU64, .lseCasRelaxedU64, .lseCasAcqU64, .lseCasRelU64, .lseCasAcqrelU32, .lseCasAcqrelU64,
   .compilerFence, .dmbIsh, .dmbIshld, .dmbIshst, .dmbOsh, .dmbOshld, .dmbOshst, .dmbSy, .dsbIsh, .dsbIshld,
   .dsbIshst, .dsbOsh, .dsbOshld, .dsbOshst, .dsbSy, .isb, .csdb, .sb, .ssbb, .pssbb, .clrbhb,
   .specIndexMaskU32, .specIndexMaskU64, .mrsSysReg, .msrSysReg, .daifGet, .daifSetMask, .daifClrMask,
   .setPanVal, .setSpselVal, .tlbiVmalle1, .tlbiVmalle1is, .tlbiVae1, .tlbiVae1is, .tlbiVale1, .tlbiVale1is,
   .tlbiVaae1is, .tlbiAside1, .tlbiAside1is, .dcCvac, .dcCvau, .dcCivac, .dcIvac, .dcZva, .icIvau, .icIallu,
   .icIalluis, .eretTrap, .svcImm, .hvcImm, .smcImm, .brkImm, .wfi, .wfe, .sev, .sevl, .yieldHint, .xpaci,
   .ldAcquireSysU32, .ldAcquireSysU64, .ldAcquireGpuU32, .ldAcquireGpuU64, .stReleaseSysU32, .stReleaseSysU64,
   .stReleaseGpuU32, .stReleaseGpuU64, .ldRelaxedGpuU32, .ldRelaxedGpuU64, .stRelaxedGpuU32, .stRelaxedGpuU64,
   .atomAddGpuU32, .atomAddGpuU32Acqrel, .atomAddGpuU64, .atomAddGpuU64Acqrel, .atomOrGpuU32, .atomOrGpuU32Acqrel,
   .atomOrGpuU64, .atomOrGpuU64Acqrel, .atomAndGpuU32, .atomAndGpuU32Acqrel, .atomAndGpuU64, .atomAndGpuU64Acqrel,
   .atomMinGpuU32, .atomMinGpuU32Acqrel, .atomMinGpuU64, .atomMinGpuU64Acqrel, .atomMaxGpuU32, .atomMaxGpuU32Acqrel,
   .atomMaxGpuU64, .atomMaxGpuU64Acqrel, .atomExchGpuU32, .atomExchGpuU32Acqrel, .atomExchGpuU64,
   .atomExchGpuU64Acqrel, .atomCasGpuU32, .atomCasGpuU32Acqrel, .atomCasGpuU64, .atomCasGpuU64Acqrel, .fenceScGpu,
   .fenceScSys, .fenceAcqrelGpu, .nanosleep, .globaltimer, .clock64, .laneid, .smid, .activemask, .matchAnyU32, .shflIdxU32,
   .voteBallot, .barSync, .barWarpSync, .ldSharedU32, .stSharedU32, .atomAddSharedU32, .atomExchSharedU32,
   .atomCasSharedU32, .stacksave, .threadExit]

def Sys.word : Sys → String
  | .syscall0 => "intrinsic.syscall0"
  | .syscall1 => "intrinsic.syscall1"
  | .syscall2 => "intrinsic.syscall2"
  | .syscall3 => "intrinsic.syscall3"
  | .syscall4 => "intrinsic.syscall4"
  | .syscall5 => "intrinsic.syscall5"
  | .syscall6 => "intrinsic.syscall6"
  | .ccall0 => "intrinsic.ccall0"
  | .ccall1 => "intrinsic.ccall1"
  | .ccall2 => "intrinsic.ccall2"
  | .ccall3 => "intrinsic.ccall3"
  | .ccall4 => "intrinsic.ccall4"
  | .ccall5 => "intrinsic.ccall5"
  | .ccall6 => "intrinsic.ccall6"
  | .ccall7 => "intrinsic.ccall7"
  | .ccall8 => "intrinsic.ccall8"
  | .ccall9 => "intrinsic.ccall9"
  | .ccall10 => "intrinsic.ccall10"
  | .ccall11 => "intrinsic.ccall11"
  | .ccall12 => "intrinsic.ccall12"
  | .cpuid => "intrinsic.cpuid"
  | .xgetbv => "intrinsic.xgetbv"
  | .dlError => "intrinsic.dl_error"
  | .dlOpen => "intrinsic.dl_open"
  | .dlSym => "intrinsic.dl_sym"
  | .linkDynamic => "intrinsic.link_dynamic"
  | .cpuBaseline => "intrinsic.cpu_baseline"
  | .threadClone => "intrinsic.thread_clone"
  | .atomicLoadU32 => "intrinsic.atomic_load_u32"
  | .atomicLoadU64 => "intrinsic.atomic_load_u64"
  | .atomicXchgU32 => "intrinsic.atomic_xchg_u32"
  | .atomicXchgU64 => "intrinsic.atomic_xchg_u64"
  | .atomicAddU32 => "intrinsic.atomic_add_u32"
  | .atomicAddU64 => "intrinsic.atomic_add_u64"
  | .atomicCasU32 => "intrinsic.atomic_cas_u32"
  | .atomicCasU64 => "intrinsic.atomic_cas_u64"
  | .wasmHeapBase => "intrinsic.wasm_heap_base"
  | .wasmMemoryGrow => "intrinsic.wasm_memory_grow"
  | .wasmMemorySize => "intrinsic.wasm_memory_size"
  | .wasmUnreachable => "intrinsic.wasm_unreachable"
  | .libAbort => "intrinsic.lib_abort"
  | .libRegion => "intrinsic.lib_region"
  | .libRelocated => "intrinsic.lib_relocated"
  | .libResume => "intrinsic.lib_resume"
  | .callOnHost => "intrinsic.call_on_host"
  | .mmioReadU8 => "intrinsic.mmio_read_u8"
  | .mmioReadU16 => "intrinsic.mmio_read_u16"
  | .mmioReadU32 => "intrinsic.mmio_read_u32"
  | .mmioReadU64 => "intrinsic.mmio_read_u64"
  | .mmioWriteU8 => "intrinsic.mmio_write_u8"
  | .mmioWriteU16 => "intrinsic.mmio_write_u16"
  | .mmioWriteU32 => "intrinsic.mmio_write_u32"
  | .mmioWriteU64 => "intrinsic.mmio_write_u64"
  | .readOnceU8 => "intrinsic.read_once_u8"
  | .readOnceU16 => "intrinsic.read_once_u16"
  | .readOnceU32 => "intrinsic.read_once_u32"
  | .readOnceU64 => "intrinsic.read_once_u64"
  | .writeOnceU8 => "intrinsic.write_once_u8"
  | .writeOnceU16 => "intrinsic.write_once_u16"
  | .writeOnceU32 => "intrinsic.write_once_u32"
  | .writeOnceU64 => "intrinsic.write_once_u64"
  | .ldarU8 => "intrinsic.ldar_u8"
  | .ldarU16 => "intrinsic.ldar_u16"
  | .ldarU32 => "intrinsic.ldar_u32"
  | .ldarU64 => "intrinsic.ldar_u64"
  | .stlrU8 => "intrinsic.stlr_u8"
  | .stlrU16 => "intrinsic.stlr_u16"
  | .stlrU32 => "intrinsic.stlr_u32"
  | .stlrU64 => "intrinsic.stlr_u64"
  | .atomicLoadRelaxedU32 => "intrinsic.atomic_load_relaxed_u32"
  | .atomicLoadRelaxedU64 => "intrinsic.atomic_load_relaxed_u64"
  | .atomicStoreRelaxedU32 => "intrinsic.atomic_store_relaxed_u32"
  | .atomicStoreRelaxedU64 => "intrinsic.atomic_store_relaxed_u64"
  | .lseAddRelaxedU32 => "intrinsic.lse_add_relaxed_u32"
  | .lseAddRelaxedU64 => "intrinsic.lse_add_relaxed_u64"
  | .lseAddAcqU64 => "intrinsic.lse_add_acq_u64"
  | .lseAddRelU64 => "intrinsic.lse_add_rel_u64"
  | .lseAddAcqrelU64 => "intrinsic.lse_add_acqrel_u64"
  | .lseClrAcqrelU64 => "intrinsic.lse_clr_acqrel_u64"
  | .lseSetAcqrelU64 => "intrinsic.lse_set_acqrel_u64"
  | .lseEorAcqrelU64 => "intrinsic.lse_eor_acqrel_u64"
  | .lseSwpAcqrelU32 => "intrinsic.lse_swp_acqrel_u32"
  | .lseSwpAcqrelU64 => "intrinsic.lse_swp_acqrel_u64"
  | .lseCasRelaxedU64 => "intrinsic.lse_cas_relaxed_u64"
  | .lseCasAcqU64 => "intrinsic.lse_cas_acq_u64"
  | .lseCasRelU64 => "intrinsic.lse_cas_rel_u64"
  | .lseCasAcqrelU32 => "intrinsic.lse_cas_acqrel_u32"
  | .lseCasAcqrelU64 => "intrinsic.lse_cas_acqrel_u64"
  | .compilerFence => "intrinsic.compiler_fence"
  | .dmbIsh => "intrinsic.dmb_ish"
  | .dmbIshld => "intrinsic.dmb_ishld"
  | .dmbIshst => "intrinsic.dmb_ishst"
  | .dmbOsh => "intrinsic.dmb_osh"
  | .dmbOshld => "intrinsic.dmb_oshld"
  | .dmbOshst => "intrinsic.dmb_oshst"
  | .dmbSy => "intrinsic.dmb_sy"
  | .dsbIsh => "intrinsic.dsb_ish"
  | .dsbIshld => "intrinsic.dsb_ishld"
  | .dsbIshst => "intrinsic.dsb_ishst"
  | .dsbOsh => "intrinsic.dsb_osh"
  | .dsbOshld => "intrinsic.dsb_oshld"
  | .dsbOshst => "intrinsic.dsb_oshst"
  | .dsbSy => "intrinsic.dsb_sy"
  | .isb => "intrinsic.isb"
  | .csdb => "intrinsic.csdb"
  | .sb => "intrinsic.sb"
  | .ssbb => "intrinsic.ssbb"
  | .pssbb => "intrinsic.pssbb"
  | .clrbhb => "intrinsic.clrbhb"
  | .specIndexMaskU32 => "intrinsic.spec_index_mask_u32"
  | .specIndexMaskU64 => "intrinsic.spec_index_mask_u64"
  | .mrsSysReg => "intrinsic.mrs_sys_reg"
  | .msrSysReg => "intrinsic.msr_sys_reg"
  | .daifGet => "intrinsic.daif_get"
  | .daifSetMask => "intrinsic.daif_set_mask"
  | .daifClrMask => "intrinsic.daif_clr_mask"
  | .setPanVal => "intrinsic.set_pan_val"
  | .setSpselVal => "intrinsic.set_spsel_val"
  | .tlbiVmalle1 => "intrinsic.tlbi_vmalle1"
  | .tlbiVmalle1is => "intrinsic.tlbi_vmalle1is"
  | .tlbiVae1 => "intrinsic.tlbi_vae1"
  | .tlbiVae1is => "intrinsic.tlbi_vae1is"
  | .tlbiVale1 => "intrinsic.tlbi_vale1"
  | .tlbiVale1is => "intrinsic.tlbi_vale1is"
  | .tlbiVaae1is => "intrinsic.tlbi_vaae1is"
  | .tlbiAside1 => "intrinsic.tlbi_aside1"
  | .tlbiAside1is => "intrinsic.tlbi_aside1is"
  | .dcCvac => "intrinsic.dc_cvac"
  | .dcCvau => "intrinsic.dc_cvau"
  | .dcCivac => "intrinsic.dc_civac"
  | .dcIvac => "intrinsic.dc_ivac"
  | .dcZva => "intrinsic.dc_zva"
  | .icIvau => "intrinsic.ic_ivau"
  | .icIallu => "intrinsic.ic_iallu"
  | .icIalluis => "intrinsic.ic_ialluis"
  | .eretTrap => "intrinsic.eret_trap"
  | .svcImm => "intrinsic.svc_imm"
  | .hvcImm => "intrinsic.hvc_imm"
  | .smcImm => "intrinsic.smc_imm"
  | .brkImm => "intrinsic.brk_imm"
  | .wfi => "intrinsic.wfi"
  | .wfe => "intrinsic.wfe"
  | .sev => "intrinsic.sev"
  | .sevl => "intrinsic.sevl"
  | .yieldHint => "intrinsic.yield_hint"
  | .xpaci => "intrinsic.xpaci"
  | .ldAcquireSysU32 => "intrinsic.ld_acquire_sys_u32"
  | .ldAcquireSysU64 => "intrinsic.ld_acquire_sys_u64"
  | .ldAcquireGpuU32 => "intrinsic.ld_acquire_gpu_u32"
  | .ldAcquireGpuU64 => "intrinsic.ld_acquire_gpu_u64"
  | .stReleaseSysU32 => "intrinsic.st_release_sys_u32"
  | .stReleaseSysU64 => "intrinsic.st_release_sys_u64"
  | .stReleaseGpuU32 => "intrinsic.st_release_gpu_u32"
  | .stReleaseGpuU64 => "intrinsic.st_release_gpu_u64"
  | .ldRelaxedGpuU32 => "intrinsic.ld_relaxed_gpu_u32"
  | .ldRelaxedGpuU64 => "intrinsic.ld_relaxed_gpu_u64"
  | .stRelaxedGpuU32 => "intrinsic.st_relaxed_gpu_u32"
  | .stRelaxedGpuU64 => "intrinsic.st_relaxed_gpu_u64"
  | .atomAddGpuU32 => "intrinsic.atom_add_gpu_u32"
  | .atomAddGpuU32Acqrel => "intrinsic.atom_add_gpu_u32_acqrel"
  | .atomAddGpuU64 => "intrinsic.atom_add_gpu_u64"
  | .atomAddGpuU64Acqrel => "intrinsic.atom_add_gpu_u64_acqrel"
  | .atomOrGpuU32 => "intrinsic.atom_or_gpu_u32"
  | .atomOrGpuU32Acqrel => "intrinsic.atom_or_gpu_u32_acqrel"
  | .atomOrGpuU64 => "intrinsic.atom_or_gpu_u64"
  | .atomOrGpuU64Acqrel => "intrinsic.atom_or_gpu_u64_acqrel"
  | .atomAndGpuU32 => "intrinsic.atom_and_gpu_u32"
  | .atomAndGpuU32Acqrel => "intrinsic.atom_and_gpu_u32_acqrel"
  | .atomAndGpuU64 => "intrinsic.atom_and_gpu_u64"
  | .atomAndGpuU64Acqrel => "intrinsic.atom_and_gpu_u64_acqrel"
  | .atomMinGpuU32 => "intrinsic.atom_min_gpu_u32"
  | .atomMinGpuU32Acqrel => "intrinsic.atom_min_gpu_u32_acqrel"
  | .atomMinGpuU64 => "intrinsic.atom_min_gpu_u64"
  | .atomMinGpuU64Acqrel => "intrinsic.atom_min_gpu_u64_acqrel"
  | .atomMaxGpuU32 => "intrinsic.atom_max_gpu_u32"
  | .atomMaxGpuU32Acqrel => "intrinsic.atom_max_gpu_u32_acqrel"
  | .atomMaxGpuU64 => "intrinsic.atom_max_gpu_u64"
  | .atomMaxGpuU64Acqrel => "intrinsic.atom_max_gpu_u64_acqrel"
  | .atomExchGpuU32 => "intrinsic.atom_exch_gpu_u32"
  | .atomExchGpuU32Acqrel => "intrinsic.atom_exch_gpu_u32_acqrel"
  | .atomExchGpuU64 => "intrinsic.atom_exch_gpu_u64"
  | .atomExchGpuU64Acqrel => "intrinsic.atom_exch_gpu_u64_acqrel"
  | .atomCasGpuU32 => "intrinsic.atom_cas_gpu_u32"
  | .atomCasGpuU32Acqrel => "intrinsic.atom_cas_gpu_u32_acqrel"
  | .atomCasGpuU64 => "intrinsic.atom_cas_gpu_u64"
  | .atomCasGpuU64Acqrel => "intrinsic.atom_cas_gpu_u64_acqrel"
  | .fenceScGpu => "intrinsic.fence_sc_gpu"
  | .fenceScSys => "intrinsic.fence_sc_sys"
  | .fenceAcqrelGpu => "intrinsic.fence_acqrel_gpu"
  | .nanosleep => "intrinsic.nanosleep"
  | .globaltimer => "intrinsic.globaltimer"
  | .clock64 => "intrinsic.clock64"
  | .laneid => "intrinsic.laneid"
  | .smid => "intrinsic.smid"
  | .activemask => "intrinsic.activemask"
  | .matchAnyU32 => "intrinsic.match_any_u32"
  | .shflIdxU32 => "intrinsic.shfl_idx_u32"
  | .voteBallot => "intrinsic.vote_ballot"
  | .barSync => "intrinsic.bar_sync"
  | .barWarpSync => "intrinsic.bar_warp_sync"
  | .ldSharedU32 => "intrinsic.ld_shared_u32"
  | .stSharedU32 => "intrinsic.st_shared_u32"
  | .atomAddSharedU32 => "intrinsic.atom_add_shared_u32"
  | .atomExchSharedU32 => "intrinsic.atom_exch_shared_u32"
  | .atomCasSharedU32 => "intrinsic.atom_cas_shared_u32"
  | .stacksave => "intrinsic.stacksave"
  | .threadExit => "intrinsic.thread_exit"

def Sys.params : Sys → List Read.Abi
  | .syscall0 => [.usize]
  | .syscall1 => [.usize, .usize]
  | .syscall2 => [.usize, .usize, .usize]
  | .syscall3 => [.usize, .usize, .usize, .usize]
  | .syscall4 => List.replicate 5 .usize
  | .syscall5 => List.replicate 6 .usize
  | .syscall6 => List.replicate 7 .usize
  | .ccall0 => [.usize]
  | .ccall1 => [.usize, .usize]
  | .ccall2 => [.usize, .usize, .usize]
  | .ccall3 => [.usize, .usize, .usize, .usize]
  | .ccall4 => List.replicate 5 .usize
  | .ccall5 => List.replicate 6 .usize
  | .ccall6 => List.replicate 7 .usize
  | .ccall7 => List.replicate 8 .usize
  | .ccall8 => List.replicate 9 .usize
  | .ccall9 => List.replicate 10 .usize
  | .ccall10 => List.replicate 11 .usize
  | .ccall11 => List.replicate 12 .usize
  | .ccall12 => List.replicate 13 .usize
  | .cpuid => [.u32, .u32]
  | .xgetbv => [.u32]
  | .dlError => []
  | .dlOpen => [.usize, .usize]
  | .dlSym => [.usize, .usize]
  | .linkDynamic => []
  | .cpuBaseline => []
  | .threadClone => List.replicate 7 .usize
  | .atomicLoadU32 => [.usize]
  | .atomicLoadU64 => [.usize]
  | .atomicXchgU32 => [.usize, .u32]
  | .atomicXchgU64 => [.usize, .u64]
  | .atomicAddU32 => [.usize, .u32]
  | .atomicAddU64 => [.usize, .u64]
  | .atomicCasU32 => [.usize, .u32, .u32]
  | .atomicCasU64 => [.usize, .u64, .u64]
  | .wasmHeapBase | .wasmMemorySize | .wasmUnreachable => []
  | .wasmMemoryGrow => [.u32]
  | .libAbort | .libRegion | .libRelocated => []
  | .libResume => [.usize]
  | .callOnHost => List.replicate 6 .usize
  | .mmioReadU8 => [.usize]
  | .mmioReadU16 => [.usize]
  | .mmioReadU32 => [.usize]
  | .mmioReadU64 => [.usize]
  | .mmioWriteU8 => [.usize, .u8]
  | .mmioWriteU16 => [.usize, .u16]
  | .mmioWriteU32 => [.usize, .u32]
  | .mmioWriteU64 => [.usize, .u64]
  | .readOnceU8 => [.constPtrU8]
  | .readOnceU16 => [.constPtrU16]
  | .readOnceU32 => [.constPtrU32]
  | .readOnceU64 => [.constPtrU64]
  | .writeOnceU8 => [.mutPtrU8, .u8]
  | .writeOnceU16 => [.mutPtrU16, .u16]
  | .writeOnceU32 => [.mutPtrU32, .u32]
  | .writeOnceU64 => [.mutPtrU64, .u64]
  | .ldarU8 => [.usize]
  | .ldarU16 => [.usize]
  | .ldarU32 => [.usize]
  | .ldarU64 => [.usize]
  | .stlrU8 => [.usize, .u8]
  | .stlrU16 => [.usize, .u16]
  | .stlrU32 => [.usize, .u32]
  | .stlrU64 => [.usize, .u64]
  | .atomicLoadRelaxedU32 => [.usize]
  | .atomicLoadRelaxedU64 => [.usize]
  | .atomicStoreRelaxedU32 => [.usize, .u32]
  | .atomicStoreRelaxedU64 => [.usize, .u64]
  | .lseAddRelaxedU32 => [.usize, .u32]
  | .lseAddRelaxedU64 => [.usize, .u64]
  | .lseAddAcqU64 => [.usize, .u64]
  | .lseAddRelU64 => [.usize, .u64]
  | .lseAddAcqrelU64 => [.usize, .u64]
  | .lseClrAcqrelU64 => [.usize, .u64]
  | .lseSetAcqrelU64 => [.usize, .u64]
  | .lseEorAcqrelU64 => [.usize, .u64]
  | .lseSwpAcqrelU32 => [.usize, .u32]
  | .lseSwpAcqrelU64 => [.usize, .u64]
  | .lseCasRelaxedU64 => [.usize, .u64, .u64]
  | .lseCasAcqU64 => [.usize, .u64, .u64]
  | .lseCasRelU64 => [.usize, .u64, .u64]
  | .lseCasAcqrelU32 => [.usize, .u32, .u32]
  | .lseCasAcqrelU64 => [.usize, .u64, .u64]
  | .compilerFence => []
  | .dmbIsh => []
  | .dmbIshld => []
  | .dmbIshst => []
  | .dmbOsh => []
  | .dmbOshld => []
  | .dmbOshst => []
  | .dmbSy => []
  | .dsbIsh => []
  | .dsbIshld => []
  | .dsbIshst => []
  | .dsbOsh => []
  | .dsbOshld => []
  | .dsbOshst => []
  | .dsbSy => []
  | .isb => []
  | .csdb => []
  | .sb => []
  | .ssbb => []
  | .pssbb => []
  | .clrbhb => []
  | .specIndexMaskU32 => [.u32, .u32]
  | .specIndexMaskU64 => [.u64, .u64]
  | .mrsSysReg => [.u32]
  | .msrSysReg => [.u32, .u64]
  | .daifGet => []
  | .daifSetMask => [.u32]
  | .daifClrMask => [.u32]
  | .setPanVal => [.u32]
  | .setSpselVal => [.u32]
  | .tlbiVmalle1 => []
  | .tlbiVmalle1is => []
  | .tlbiVae1 => [.u64]
  | .tlbiVae1is => [.u64]
  | .tlbiVale1 => [.u64]
  | .tlbiVale1is => [.u64]
  | .tlbiVaae1is => [.u64]
  | .tlbiAside1 => [.u64]
  | .tlbiAside1is => [.u64]
  | .dcCvac => [.usize]
  | .dcCvau => [.usize]
  | .dcCivac => [.usize]
  | .dcIvac => [.usize]
  | .dcZva => [.usize]
  | .icIvau => [.usize]
  | .icIallu => []
  | .icIalluis => []
  | .eretTrap => []
  | .svcImm => [.u16]
  | .hvcImm => [.u16]
  | .smcImm => [.u16]
  | .brkImm => [.u16]
  | .wfi => []
  | .wfe => []
  | .sev => []
  | .sevl => []
  | .yieldHint => []
  | .xpaci => [.usize]
  | .ldAcquireSysU32 => [.usize]
  | .ldAcquireSysU64 => [.usize]
  | .ldAcquireGpuU32 => [.usize]
  | .ldAcquireGpuU64 => [.usize]
  | .stReleaseSysU32 => [.usize, .u32]
  | .stReleaseSysU64 => [.usize, .u64]
  | .stReleaseGpuU32 => [.usize, .u32]
  | .stReleaseGpuU64 => [.usize, .u64]
  | .ldRelaxedGpuU32 => [.usize]
  | .ldRelaxedGpuU64 => [.usize]
  | .stRelaxedGpuU32 => [.usize, .u32]
  | .stRelaxedGpuU64 => [.usize, .u64]
  | .atomAddGpuU32 => [.usize, .u32]
  | .atomAddGpuU32Acqrel => [.usize, .u32]
  | .atomAddGpuU64 => [.usize, .u64]
  | .atomAddGpuU64Acqrel => [.usize, .u64]
  | .atomOrGpuU32 => [.usize, .u32]
  | .atomOrGpuU32Acqrel => [.usize, .u32]
  | .atomOrGpuU64 => [.usize, .u64]
  | .atomOrGpuU64Acqrel => [.usize, .u64]
  | .atomAndGpuU32 => [.usize, .u32]
  | .atomAndGpuU32Acqrel => [.usize, .u32]
  | .atomAndGpuU64 => [.usize, .u64]
  | .atomAndGpuU64Acqrel => [.usize, .u64]
  | .atomMinGpuU32 => [.usize, .u32]
  | .atomMinGpuU32Acqrel => [.usize, .u32]
  | .atomMinGpuU64 => [.usize, .u64]
  | .atomMinGpuU64Acqrel => [.usize, .u64]
  | .atomMaxGpuU32 => [.usize, .u32]
  | .atomMaxGpuU32Acqrel => [.usize, .u32]
  | .atomMaxGpuU64 => [.usize, .u64]
  | .atomMaxGpuU64Acqrel => [.usize, .u64]
  | .atomExchGpuU32 => [.usize, .u32]
  | .atomExchGpuU32Acqrel => [.usize, .u32]
  | .atomExchGpuU64 => [.usize, .u64]
  | .atomExchGpuU64Acqrel => [.usize, .u64]
  | .atomCasGpuU32 => [.usize, .u32, .u32]
  | .atomCasGpuU32Acqrel => [.usize, .u32, .u32]
  | .atomCasGpuU64 => [.usize, .u64, .u64]
  | .atomCasGpuU64Acqrel => [.usize, .u64, .u64]
  | .fenceScGpu => []
  | .fenceScSys => []
  | .fenceAcqrelGpu => []
  | .nanosleep => [.u32]
  | .globaltimer => []
  | .clock64 => []
  | .laneid => []
  | .smid => []
  | .activemask => []
  | .matchAnyU32 => [.u32, .u32]
  | .shflIdxU32 => [.u32, .u32, .u32]
  | .voteBallot => [.u32, .u32]
  | .barSync => [.u32, .u32]
  | .barWarpSync => [.u32]
  | .ldSharedU32 => [.u32]
  | .stSharedU32 => [.u32, .u32]
  | .atomAddSharedU32 => [.u32, .u32]
  | .atomExchSharedU32 => [.u32, .u32]
  | .atomCasSharedU32 => [.u32, .u32, .u32]
  | .stacksave => []
  | .threadExit => []

def Sys.answers : Sys → Bool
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
  | .syscall0 | .syscall1 | .syscall2 | .syscall3 | .syscall4 | .syscall5 | .syscall6 | .ccall0 | .ccall1
  | .ccall2 | .ccall3 | .ccall4 | .ccall5 | .ccall6 | .ccall7 | .ccall8 | .ccall9 | .ccall10 | .ccall11
  | .ccall12 | .cpuid | .xgetbv | .dlError | .dlOpen | .dlSym | .linkDynamic | .cpuBaseline
  | .threadClone | .atomicLoadU32 | .atomicLoadU64 | .atomicXchgU32 | .atomicXchgU64 | .atomicAddU32
  | .atomicAddU64 | .atomicCasU32 | .atomicCasU64 | .wasmHeapBase | .wasmMemoryGrow | .wasmMemorySize
  | .libRegion | .libRelocated | .callOnHost | .mmioReadU8 | .mmioReadU16 | .mmioReadU32 | .mmioReadU64
  | .readOnceU8 | .readOnceU16 | .readOnceU32 | .readOnceU64 | .ldarU8 | .ldarU16 | .ldarU32 | .ldarU64
  | .atomicLoadRelaxedU32 | .atomicLoadRelaxedU64 | .lseAddRelaxedU32 | .lseAddRelaxedU64 | .lseAddAcqU64
  | .lseAddRelU64 | .lseAddAcqrelU64 | .lseClrAcqrelU64 | .lseSetAcqrelU64 | .lseEorAcqrelU64
  | .lseSwpAcqrelU32 | .lseSwpAcqrelU64 | .lseCasRelaxedU64 | .lseCasAcqU64 | .lseCasRelU64
  | .lseCasAcqrelU32 | .lseCasAcqrelU64 | .specIndexMaskU32 | .specIndexMaskU64 | .mrsSysReg | .daifGet
  | .xpaci => true
  | .ldAcquireSysU32 | .ldAcquireSysU64 | .ldAcquireGpuU32 | .ldAcquireGpuU64 | .ldRelaxedGpuU32 | .ldRelaxedGpuU64
  | .atomAddGpuU32 | .atomAddGpuU32Acqrel | .atomAddGpuU64 | .atomAddGpuU64Acqrel | .atomOrGpuU32
  | .atomOrGpuU32Acqrel | .atomOrGpuU64 | .atomOrGpuU64Acqrel | .atomAndGpuU32 | .atomAndGpuU32Acqrel
  | .atomAndGpuU64 | .atomAndGpuU64Acqrel | .atomMinGpuU32 | .atomMinGpuU32Acqrel | .atomMinGpuU64
  | .atomMinGpuU64Acqrel | .atomMaxGpuU32 | .atomMaxGpuU32Acqrel | .atomMaxGpuU64 | .atomMaxGpuU64Acqrel
  | .atomExchGpuU32 | .atomExchGpuU32Acqrel | .atomExchGpuU64 | .atomExchGpuU64Acqrel | .atomCasGpuU32
  | .atomCasGpuU32Acqrel | .atomCasGpuU64 | .atomCasGpuU64Acqrel | .globaltimer | .clock64 | .laneid | .smid
  | .activemask | .matchAnyU32 | .shflIdxU32 | .voteBallot | .ldSharedU32 | .atomAddSharedU32 | .atomExchSharedU32
  | .atomCasSharedU32 | .stacksave => true

#guard Sys.words.length == 207
#guard (Sys.words.filter Sys.isHal).length == 101
#guard (Sys.words.filter fun o => o.isHal && o.answers).length == 34
#guard (Sys.words.filter fun o => o.isHal && !o.answers).length == 67
#guard (Sys.words.filter Sys.isPtx).length == 61
#guard (Sys.words.filter fun o => o.isPtx && o.answers).length == 47
#guard Sys.words.all fun o => !(o.isHal && o.isPtx)
#guard Axis.words.length == 12

def Read.prefetches : List String :=
  ["mem.prefetch_read_l1", "mem.prefetch_read_l2", "mem.prefetch_read_l3", "mem.prefetch_read_nta",
   "mem.prefetch_write_l1", "mem.prefetch_write_l2", "mem.prefetch_write_l3", "mem.prefetch_write_nta"]

def Op.word : Op → String
  | .arith o => o.word
  | .total o => o.word
  | .cast o => o.word
  | .flt o => o.word
  | .lane o => o.word
  | .vecMem o => o.word
  | .panic k => k.word
  | .table t => t.word
  | .axis a => a.word
  | .sys o => o.word
  | .prefetch n => Read.prefetches.getD n "?"
  | .select => "select"
  | .make => "make"
  | .get => "get"
  | .set => "set"
  | .enumMake _ => "enum.make"
  | .enumTag => "enum.tag"
  | .enumGet _ _ => "enum.get"
  | .slot => "slot"
  | .load => "load"
  | .store => "store"
  | .addrField _ => "addr.field"
  | .addrEnumField _ _ => "addr.enum_field"
  | .addrElem => "addr.elem"
  | .sliceMake => "slice.make"
  | .sliceLen => "slice.len"
  | .slicePtr => "slice.ptr"
  | .checkBounds => "check.bounds"
  | .fnMake _ => "fn.make"
  | .call _ => "call"
  | .callInd => "call.ind"
  | .storeStream => "mem.store_stream"
  | .fenceStream => "mem.fence_stream"
  | .staticAddr _ => "intrinsic.static_addr"
  | .threadBlock => "intrinsic.thread_block"
  | .setThreadBlock => "intrinsic.set_thread_block"
  | .cpuInit => "intrinsic.cpu_init"
  | .callOnStack => "intrinsic.call_on_stack"
  | .copyBytes => "intrinsic.copy_bytes"
  | .fillBytes => "intrinsic.fill_bytes"

def Read.num (n : Nat) : Opnd := .int n none

def Op.before : Op → List Opnd
  | .enumMake v => [Read.num v]
  | .fnMake f | .call f => [.fn f]
  | .staticAddr i => [Read.num i]
  | _ => []

def Op.after : Op → List Opnd
  | .enumGet v f | .addrEnumField v f => [Read.num v, Read.num f]
  | .addrField i => [Read.num i]
  | _ => []

namespace Read

inductive Form
  | fixed (o : Op) (res : Bool) (n : Nat)
  | make | enumMake | enumGet | addrField | addrEnumField | fnMake | call | callInd | permute | staticAddr

def Form.plain : List Form :=
  Arith.words.map (fun o => .fixed (.arith o) true o.count) ++ Total.words.map (fun o => .fixed (.total o) true o.count) ++
  Cast.words.map (fun o => .fixed (.cast o) true 1) ++ FltOp.words.map (fun o => .fixed (.flt o) true o.count) ++
  (LaneOp.words.filter (· != .vecPermute)).map (fun o => .fixed (.lane o) true o.count) ++
  VecMem.words.map (fun o => .fixed (.vecMem o) o.loads o.count) ++ TrapKind.words.map (fun k => .fixed (.panic k) false 0) ++
  Table.words.map (fun t => .fixed (.table t) true 0) ++ Axis.words.map (fun a => .fixed (.axis a) true 0) ++ Sys.words.map (fun o => .fixed (.sys o) o.answers o.params.length) ++
  (List.range prefetches.length).map (fun n => .fixed (.prefetch n) false 2) ++
  [.fixed .select true 3, .fixed .get true 2, .fixed .set true 3, .fixed .enumTag true 1, .fixed .slot true 0,
   .fixed .load true 1, .fixed .store false 2, .fixed .addrElem true 2, .fixed .sliceMake true 2, .fixed .sliceLen true 1,
   .fixed .slicePtr true 1, .fixed .checkBounds false 2, .fixed .storeStream false 2, .fixed .fenceStream false 0,
   .fixed .threadBlock true 0, .fixed .setThreadBlock false 1, .fixed .cpuInit false 0, .fixed .callOnStack true 3,
   .fixed .copyBytes false 3, .fixed .fillBytes false 3]

def Form.word : Form → String
  | .fixed o _ _ => o.word
  | .make => Op.make.word
  | .enumMake => (Op.enumMake 0).word
  | .enumGet => (Op.enumGet 0 0).word
  | .addrField => (Op.addrField 0).word
  | .addrEnumField => (Op.addrEnumField 0 0).word
  | .fnMake => (Op.fnMake 0).word
  | .call => (Op.call 0).word
  | .callInd => Op.callInd.word
  | .permute => (Op.lane .vecPermute).word
  | .staticAddr => (Op.staticAddr 0).word

def Form.words : List Form :=
  Form.plain ++ [.make, .enumMake, .enumGet, .addrField, .addrEnumField, .fnMake, .call, .callInd, .permute, .staticAddr]

def Form.build (f : Form) (res : Bool) (as : List Opnd) : Option (Op × List Opnd) :=
  match f, res, as with
  | .fixed o r n, res, as => if r == res && as.length == n then some (o, as) else none
  | .make, true, as => some (.make, as)
  | .enumMake, true, .int (.ofNat v) _ :: as => some (.enumMake v, as)
  | .enumGet, true, [a, .int (.ofNat v) _, .int (.ofNat f) _] => some (.enumGet v f, [a])
  | .addrField, true, [a, .int (.ofNat i) _] => some (.addrField i, [a])
  | .addrEnumField, true, [a, .int (.ofNat v) _, .int (.ofNat f) _] => some (.addrEnumField v f, [a])
  | .fnMake, true, [.fn f, e] => some (.fnMake f, [e])
  | .call, _, .fn f :: as => some (.call f, as)
  | .callInd, _, f :: as => some (.callInd, f :: as)
  | .permute, true, a :: k :: ks => some (.lane .vecPermute, a :: k :: ks)
  | .staticAddr, true, [.int (.ofNat i) _] => some (.staticAddr i, [])
  | _, _, _ => none

end Read
end Ir

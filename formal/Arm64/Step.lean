import Arm64.Base
import Arm64.DataProcImm
import Arm64.DataProcReg
import Arm64.BranchSys
import Arm64.LoadStore
import Arm64.SimdFp
import Arm64.System
import Arm64.Decode

namespace Arm64

structure VmsaConfig where
  mmuEnabled : Bool := false
  stage2Enabled : Bool := false
  vmid : BitVec 16 := 0#16
  coreId : Nat := 0
  checkPan : Bool := true
  isUserPage : BitVec 64 → Bool := fun _ => false
  isDevice : BitVec 64 → Bool := fun _ => false
  useCacheReads : Bool := false

structure SystemState where
  pe : ArchState
  vmsaCfg : VmsaConfig := {}
  tlb : TlbState := TlbState.empty
  gic : GicState := GicState.init
  smmu : SmmuState :=
    { bypassDisabled := true
      gerror := 0#32
      steTable := fun _ => none
      cmdq := []
      eventq := []
      cfgiEpoch := 0
      tlbiEpoch := 0
      atcInvEpoch := 0
      syncEpoch := 0
      currentEpoch := 0 }
  caches : LineState := LineState.empty
  ptMem : Nat → BitVec 64 → BitVec 64 := fun _ _ => 0#64
  pendingIrq : Option Nat := none
  pendingFiq : Option Nat := none

def isDeviceAttr : MemAttr → Bool
  | .deviceNGnRnE | .deviceNGnRE | .deviceNGRE | .deviceGRE => true
  | _ => false

def vmsaFaultIss (f : VmsaFault) : BitVec 25 :=
  let wnr : BitVec 1 := if f.isWrite then 1#1 else 0#1
  let base : BitVec 6 :=
    match f.kind with
    | .addressSize => 0b000000#6
    | .translation => 0b000100#6
    | .accessFlag  => 0b001000#6
    | .permission  => 0b001100#6
    | .external    => 0b010000#6
  let lvl : BitVec 6 := BitVec.ofNat 6 (f.level % 4)
  0#18 ++ wnr ++ (base ||| lvl)

def vmsaToFault (s : ArchState) (isExec : Bool) (vf : VmsaFault) : Fault :=
  let ec :=
    if isExec then
      if s.pstate.el == .el0 then ExceptionClass.ecIabtLower else ExceptionClass.ecIabtSame
    else
      if s.pstate.el == .el0 then ExceptionClass.ecDabtLower else ExceptionClass.ecDabtSame
  mkFault ec (vmsaFaultIss vf) vf.far s.pc

def tlbiVaFromXt (val : BitVec 64) : BitVec 64 :=
  let raw := BitVec.zeroExtend 64 (BitVec.extractLsb' 0 44 val) <<< 12
  if raw.getLsbD 55 then raw ||| 0xff00000000000000#64 else raw

def tlbRegimeEl (el : ExceptionLevel) : ExceptionLevel :=
  match el with
  | .el0 => .el1
  | other => other

def tlbLookup (tlb : TlbState) (vmid asid : BitVec 16) (va : BitVec 64)
    (el : ExceptionLevel := .el1) : Option TlbEntry :=
  let regimeEl := tlbRegimeEl el
  tlb.entries.find? (fun e =>
    e.valid && e.el == regimeEl && e.vmid == vmid && (e.global || e.asid == asid) && vaInEntry va e)

def stripTagIfTbi (tcr : TcrFields) (va : BitVec 64) : BitVec 64 :=
  let upper := isUpperVa va
  let tbi := if upper then tcr.tbi1 else tcr.tbi0
  if tbi then
    if va.getLsbD 55 then va ||| 0xff00000000000000#64
    else va &&& 0x00ffffffffffffff#64
  else va

def regimeSctlr : ExceptionLevel → SysRegId
  | .el3 => SysRegId.SCTLR_EL3
  | .el2 => SysRegId.SCTLR_EL2
  | _    => SysRegId.SCTLR_EL1

def isMmuActiveForEl (st : SystemState) (s : ArchState) (regimeEl : ExceptionLevel) : Bool :=
  st.vmsaCfg.mmuEnabled || (readSysReg s (regimeSctlr regimeEl)).getLsbD 0

def isMmuActive (st : SystemState) (s : ArchState) : Bool :=
  isMmuActiveForEl st s s.pstate.el

def encodeParOk (tr : TranslationResult) : BitVec 64 :=
  let attrByte : BitVec 64 :=
    match tr.attr with
    | .deviceNGnRnE => 0x00#64
    | .deviceNGnRE  => 0x04#64
    | .deviceNGRE   => 0x08#64
    | .deviceGRE    => 0x0c#64
    | .normalNC     => 0x44#64
    | .normalWT     => 0xbb#64
    | .normalWB     => 0xff#64
  (attrByte <<< 56) ||| (tr.pa &&& 0x000ffffffffff000#64)

def encodeParFault (f : Fault) : BitVec 64 :=
  let fst := BitVec.zeroExtend 64 (BitVec.extractLsb' 0 6 f.iss)
  (fst <<< 1) ||| 1#64

def translateVaAt (st : SystemState) (s : ArchState) (targetEl : ExceptionLevel)
    (va : BitVec 64) (access : AccessType) (unpriv : Bool) (useStage2 : Bool)
    (ignorePan : Bool := false) : Except Fault TranslationResult :=
  if !isMmuActiveForEl st s targetEl then
    Except.ok
      { pa := va
        attr := if st.vmsaCfg.isDevice va then .deviceNGnRnE else .normalWB
        ap := 0b01#2
        uxn := false
        pxn := false
        ng := false
        level := 3
        pageSize := 4096
        gp := false }
  else if st.tlb.conflictFault then
    let ec :=
      if access == .exec then
        if s.pstate.el == .el0 then ExceptionClass.ecIabtLower else ExceptionClass.ecIabtSame
      else
        if s.pstate.el == .el0 then ExceptionClass.ecDabtLower else ExceptionClass.ecDabtSame
    let wnr : BitVec 25 := if access == .write then 0x40#25 else 0#25
    Except.error (mkFault ec (wnr ||| 0x30#25) va s.pc)
  else
    let (tcrOpt, ttbr0, ttbr1, mair, sctlr) :=
      match targetEl with
      | .el3 =>
        (decodeTcrEl23Fields (readSysReg s SysRegId.TCR_EL3),
         readSysReg s SysRegId.TTBR0_EL3,
         0#64,
         readSysReg s SysRegId.MAIR_EL3,
         readSysReg s SysRegId.SCTLR_EL3)
      | .el2 =>
        let e2h := (readSysReg s SysRegId.HCR_EL2).getLsbD 34
        let tcrO :=
          if e2h then decodeTcrFields (readSysReg s SysRegId.TCR_EL2)
          else decodeTcrEl23Fields (readSysReg s SysRegId.TCR_EL2)
        let t1 := if e2h then readSysReg s SysRegId.TTBR1_EL2 else 0#64
        (tcrO,
         readSysReg s SysRegId.TTBR0_EL2,
         t1,
         readSysReg s SysRegId.MAIR_EL2,
         readSysReg s SysRegId.SCTLR_EL2)
      | _ =>
        (decodeTcrFields (readSysReg s SysRegId.TCR_EL1),
         readSysReg s SysRegId.TTBR0_EL1,
         readSysReg s SysRegId.TTBR1_EL1,
         readSysReg s SysRegId.MAIR_EL1,
         readSysReg s SysRegId.SCTLR_EL1)
    match tcrOpt with
    | none =>
      Except.error (vmsaToFault s (access == .exec)
        { kind := .translation, level := 0, stage := 1, isWrite := access == .write, far := va })
    | some tcr =>
      let wxn := sctlr.getLsbD 19
      let ctx : AccessCtx :=
        { el := targetEl
          access := access
          unprivileged := unpriv
          pan := if ignorePan then false else s.pstate.pan
          uao := s.pstate.uao
          wxn := wxn
          mair := mair }
      let curAsid :=
        if tcr.a1 then BitVec.extractLsb' 48 16 ttbr1 else BitVec.extractLsb' 48 16 ttbr0
      let cleanVa := stripTagIfTbi tcr va
      match tlbLookup st.tlb st.vmsaCfg.vmid curAsid cleanVa targetEl with
      | some e =>
        match checkStage1Permissions ctx e.ap e.uxn e.pxn 3 va with
        | some vf => Except.error (vmsaToFault s (access == .exec) vf)
        | none =>
          Except.ok
            { pa := e.paBase + (cleanVa - e.vaBase)
              attr := e.attr
              ap := e.ap
              uxn := e.uxn
              pxn := e.pxn
              ng := !e.global
              level := 3
              pageSize := e.sizeBytes
              gp := e.gp }
      | none =>
        let res :=
          if useStage2 then
            match decodeVtcrFields (readSysReg s SysRegId.VTCR_EL2) with
            | none =>
              Except.error
                { kind := .translation, level := 0, stage := 2, isWrite := access == .write, far := va }
            | some vtcr =>
              let vttbr := readSysReg s SysRegId.VTTBR_EL2
              translateStage1And2 (st.ptMem 0) tcr ttbr0 ttbr1 vtcr vttbr ctx va
          else
            walkStage1 (st.ptMem 0) tcr ttbr0 ttbr1 ctx va
        match res with
        | Except.ok tr => Except.ok tr
        | Except.error vf => Except.error (vmsaToFault s (access == .exec) vf)

def translateVa (st : SystemState) (s : ArchState) (va : BitVec 64)
    (access : AccessType) (unpriv : Bool) : Except Fault TranslationResult :=
  translateVaAt st s s.pstate.el va access unpriv
    (st.vmsaCfg.stage2Enabled && (s.pstate.el == .el0 || s.pstate.el == .el1))

def readCacheLeAux (caches : LineState) (core : Nat) (pa : BitVec 64) : Nat → Nat → BitVec 128
  | 0, _ => 0#128
  | n + 1, k =>
    let b := BitVec.zeroExtend 128 (cpuRead caches core (pa + BitVec.ofNat 64 k))
    (b <<< (k * 8)) ||| readCacheLeAux caches core pa n (k + 1)

def readCacheLe (caches : LineState) (core : Nat) (pa : BitVec 64) (sizeBytes : Nat) : BitVec 128 :=
  readCacheLeAux caches core pa sizeBytes 0

def readMemBytesLeAux (m : MemMap) (pa : BitVec 64) : Nat → Nat → BitVec 128
  | 0, _ => 0#128
  | n + 1, k =>
    let b := BitVec.zeroExtend 128 (m.readByte (pa + BitVec.ofNat 64 k))
    (b <<< (k * 8)) ||| readMemBytesLeAux m pa n (k + 1)

def readMemBytesLe (m : MemMap) (pa : BitVec 64) (len : Nat) : BitVec 128 :=
  readMemBytesLeAux m pa len 0

def writeMemBytesLeAux (m : MemMap) (pa : BitVec 64) (val : BitVec 128) : Nat → Nat → MemMap
  | 0, _ => m
  | n + 1, k =>
    let b := BitVec.extractLsb' 0 8 (val >>> (k * 8))
    writeMemBytesLeAux (m.writeByte (pa + BitVec.ofNat 64 k) b) pa val n (k + 1)

def writeMemBytesLe (m : MemMap) (pa : BitVec 64) (len : Nat) (val : BitVec 128) : MemMap :=
  writeMemBytesLeAux m pa val len 0

def sctlrAlignCheckEnabled (s : ArchState) : Bool :=
  match s.pstate.el with
  | .el0 | .el1 => (readSysReg s SysRegId.SCTLR_EL1).getLsbD 1
  | .el2 => (readSysReg s SysRegId.SCTLR_EL2).getLsbD 1
  | .el3 => (readSysReg s SysRegId.SCTLR_EL3).getLsbD 1

def systemMemBus (st : SystemState) : MemBus :=
  { read := fun s addr sizeBytes unpriv _ =>
      if sctlrAlignCheckEnabled s && sizeBytes > 0 && !isAligned addr sizeBytes then
        Except.error (dataAbortFault s addr 0x21#25)
      else if sizeBytes == 0 || (addr.toNat % 4096) + sizeBytes <= 4096 then
        if !isMmuActive st s && st.vmsaCfg.checkPan && s.pstate.pan && !unpriv &&
            s.pstate.el != .el0 && st.vmsaCfg.isUserPage addr then
          Except.error (dataAbortFault s addr 0x0f#25)
        else
          match translateVa st s addr .read unpriv with
          | Except.error f => Except.error f
          | Except.ok tr =>
            if isDeviceAttr tr.attr && !isAligned tr.pa sizeBytes then
              Except.error (dataAbortFault s addr 0x21#25)
            else
              let val :=
                if st.vmsaCfg.useCacheReads then
                  readCacheLe st.caches st.vmsaCfg.coreId tr.pa sizeBytes
                else
                  readMemLe s.mem tr.pa sizeBytes
              Except.ok (val, s)
      else
        let firstLen := 4096 - (addr.toNat % 4096)
        let restLen := sizeBytes - firstLen
        let addr2 := addr + BitVec.ofNat 64 firstLen
        if !isMmuActive st s && st.vmsaCfg.checkPan && s.pstate.pan && !unpriv &&
            s.pstate.el != .el0 && st.vmsaCfg.isUserPage addr then
          Except.error (dataAbortFault s addr 0x0f#25)
        else if !isMmuActive st s && st.vmsaCfg.checkPan && s.pstate.pan && !unpriv &&
            s.pstate.el != .el0 && st.vmsaCfg.isUserPage addr2 then
          Except.error (dataAbortFault s addr2 0x0f#25)
        else
          match translateVa st s addr .read unpriv with
          | Except.error f => Except.error f
          | Except.ok tr1 =>
            match translateVa st s addr2 .read unpriv with
            | Except.error f => Except.error f
            | Except.ok tr2 =>
              if isDeviceAttr tr1.attr || isDeviceAttr tr2.attr then
                Except.error (dataAbortFault s addr 0x21#25)
              else
                let lo :=
                  if st.vmsaCfg.useCacheReads then
                    readCacheLe st.caches st.vmsaCfg.coreId tr1.pa firstLen
                  else
                    readMemBytesLe s.mem tr1.pa firstLen
                let hi :=
                  if st.vmsaCfg.useCacheReads then
                    readCacheLe st.caches st.vmsaCfg.coreId tr2.pa restLen
                  else
                    readMemBytesLe s.mem tr2.pa restLen
                Except.ok (lo ||| (hi <<< (firstLen * 8)), s)
    write := fun s addr sizeBytes val unpriv _ =>
      if sctlrAlignCheckEnabled s && sizeBytes > 0 && !isAligned addr sizeBytes then
        Except.error (dataAbortFault s addr 0x61#25)
      else if sizeBytes == 0 || (addr.toNat % 4096) + sizeBytes <= 4096 then
        if !isMmuActive st s && st.vmsaCfg.checkPan && s.pstate.pan && !unpriv &&
            s.pstate.el != .el0 && st.vmsaCfg.isUserPage addr then
          Except.error (dataAbortFault s addr 0x4f#25)
        else
          match translateVa st s addr .write unpriv with
          | Except.error f => Except.error f
          | Except.ok tr =>
            if isDeviceAttr tr.attr && !isAligned tr.pa sizeBytes then
              Except.error (dataAbortFault s addr 0x61#25)
            else
              Except.ok { s with mem := writeMemLe s.mem tr.pa sizeBytes val }
      else
        let firstLen := 4096 - (addr.toNat % 4096)
        let restLen := sizeBytes - firstLen
        let addr2 := addr + BitVec.ofNat 64 firstLen
        if !isMmuActive st s && st.vmsaCfg.checkPan && s.pstate.pan && !unpriv &&
            s.pstate.el != .el0 && st.vmsaCfg.isUserPage addr then
          Except.error (dataAbortFault s addr 0x4f#25)
        else if !isMmuActive st s && st.vmsaCfg.checkPan && s.pstate.pan && !unpriv &&
            s.pstate.el != .el0 && st.vmsaCfg.isUserPage addr2 then
          Except.error (dataAbortFault s addr2 0x4f#25)
        else
          match translateVa st s addr .write unpriv with
          | Except.error f => Except.error f
          | Except.ok tr1 =>
            match translateVa st s addr2 .write unpriv with
            | Except.error f => Except.error f
            | Except.ok tr2 =>
              if isDeviceAttr tr1.attr || isDeviceAttr tr2.attr then
                Except.error (dataAbortFault s addr 0x61#25)
              else
                let m1 := writeMemBytesLe s.mem tr1.pa firstLen val
                let m2 := writeMemBytesLe m1 tr2.pa restLen (val >>> (firstLen * 8))
                Except.ok { s with mem := m2 } }

def fetchWord32 (caches : LineState) (core : Nat) (pa : BitVec 64) : BitVec 32 :=
  cpuFetchIcache caches core (pa + 3#64) ++
  cpuFetchIcache caches core (pa + 2#64) ++
  cpuFetchIcache caches core (pa + 1#64) ++
  cpuFetchIcache caches core pa

def SystemState.withCodeWord (st : SystemState) (pa : BitVec 64) (w : BitVec 32) : SystemState :=
  let b0 := BitVec.extractLsb' 0 8 w
  let b1 := BitVec.extractLsb' 8 8 w
  let b2 := BitVec.extractLsb' 16 8 w
  let b3 := BitVec.extractLsb' 24 8 w
  let dram' := fun a =>
    if a == pa then b0
    else if a == pa + 1#64 then b1
    else if a == pa + 2#64 then b2
    else if a == pa + 3#64 then b3
    else st.caches.dram a
  { st with caches := { st.caches with dram := dram' } }

def isBtiCompatibleInst (btype : BitVec 2) : Inst → Bool
  | .branchSys (.bti kind) => btiCompatible kind btype
  | .branchSys .paciasp => btiCompatible .c btype
  | .branchSys .pacibsp => btiCompatible .c btype
  | .branchSys (.brk _) => true
  | _ => false

def writeBytesToCache (caches : LineState) (core : Nat) (mem : MemMap) (pa : BitVec 64)
    (isRelease : Bool) : Nat → LineState
  | 0 => caches
  | n + 1 =>
    let addr := pa + BitVec.ofNat 64 n
    let byte := mem.readByte addr
    let caches' := if isRelease then stlrByte caches core addr byte else cpuWrite caches core addr byte
    writeBytesToCache caches' core mem pa isRelease n

def zeroLineInCache (caches : LineState) (core : Nat) (pa : BitVec 64) : LineState :=
  let base := BitVec.ofNat 64 ((pa.toNat / cacheLineSize) * cacheLineSize)
  let rec go (c : LineState) (i : Nat) : LineState :=
    match i with
    | 0 => c
    | k + 1 => go (cpuWrite c core (base + BitVec.ofNat 64 k) 0#8) k
  go caches cacheLineSize

def zeroLineInMem (mem : MemMap) (pa : BitVec 64) : MemMap :=
  let base := BitVec.ofNat 64 ((pa.toNat / cacheLineSize) * cacheLineSize)
  let rec go (m : MemMap) (i : Nat) : MemMap :=
    match i with
    | 0 => m
    | k + 1 => go (m.writeByte (base + BitVec.ofNat 64 k) 0#8) k
  go mem cacheLineSize

def writeBytesToCacheByVa (st : SystemState) (peBefore peAfter : ArchState)
    (caches : LineState) (va : BitVec 64) (unpriv isRel : Bool) : Nat → LineState
  | 0 => caches
  | n + 1 =>
    let curVa := va + BitVec.ofNat 64 n
    let caches' :=
      match translateVa st peBefore curVa .write unpriv with
      | Except.ok tr =>
        let byte := peAfter.mem.readByte tr.pa
        if isRel then stlrByte caches st.vmsaCfg.coreId tr.pa byte
        else cpuWrite caches st.vmsaCfg.coreId tr.pa byte
      | Except.error _ => caches
    writeBytesToCacheByVa st peBefore peAfter caches' va unpriv isRel n

def syncStoreToCaches (st : SystemState) (peBefore peAfter : ArchState)
    (inst : LoadStoreInst) : LineState :=
  let core := st.vmsaCfg.coreId
  let recordChunk (va : BitVec 64) (sz : Nat) (unpriv : Bool) (isRel : Bool)
      (caches : LineState) : LineState :=
    if sz == 0 then caches
    else if (va.toNat / 4096) == ((va + BitVec.ofNat 64 (sz - 1)).toNat / 4096) then
      match translateVa st peBefore va .write unpriv with
      | Except.ok tr => writeBytesToCache caches core peAfter.mem tr.pa isRel sz
      | Except.error _ => caches
    else
      writeBytesToCacheByVa st peBefore peAfter caches va unpriv isRel sz
  let record (va : BitVec 64) (sz : Nat) (unpriv : Bool) (isRel : Bool) : LineState :=
    recordChunk va sz unpriv isRel st.caches
  let recordPair (va : BitVec 64) (eb : Nat) (unpriv : Bool) (isRel : Bool) : LineState :=
    let c1 := recordChunk va eb unpriv isRel st.caches
    recordChunk (va + BitVec.ofNat 64 eb) eb unpriv isRel c1
  let readOld (pa : BitVec 64) (sz : Nat) : BitVec 128 :=
    if st.vmsaCfg.useCacheReads then readCacheLe st.caches core pa sz
    else readMemLe peBefore.mem pa sz
  match inst with
  | .ldstReg false _ _ sz _ rn mode =>
    let (va, _) := calcAddr peBefore rn sz.scale mode
    record va sz.bytes false false
  | .sttr sz _ rn imm9 =>
    let va := readGprOrSp64 peBefore rn + BitVec.signExtend 64 imm9
    let unpriv := peBefore.pstate.el == .el1 && !peBefore.pstate.uao
    record va sz.bytes unpriv false
  | .stnp width _ _ rn imm7 =>
    let (va, _) := calcPairAddr peBefore rn width.scale (.signedOffset imm7)
    recordPair va width.elemBytes false false
  | .stnpFp width _ _ rn imm7 =>
    let (va, _) := calcPairAddr peBefore rn width.scale (.signedOffset imm7)
    recordPair va width.elemBytes false false
  | .stp width _ _ rn mode =>
    let (va, _) := calcPairAddr peBefore rn width.scale mode
    recordPair va width.elemBytes false false
  | .stlr sz _ rn =>
    record (readGprOrSp64 peBefore rn) sz.bytes false true
  | .stlur sz _ rn imm9 =>
    record (readGprOrSp64 peBefore rn + BitVec.signExtend 64 imm9) sz.bytes false true
  | .stxr rel sz _ _ rn =>
    let va := readGprOrSp64 peBefore rn
    if peBefore.excl.valid && peBefore.excl.addr == va && peBefore.excl.sizeBytes == sz.bytes then
      record va sz.bytes false rel
    else st.caches
  | .stxp rel is64 _ _ _ rn =>
    let va := readGprOrSp64 peBefore rn
    let eb := if is64 then 8 else 4
    if peBefore.excl.valid && peBefore.excl.addr == va && peBefore.excl.sizeBytes == 2 * eb then
      recordPair va eb false rel
    else st.caches
  | .ldAtomic _ ord sz _ _ rn =>
    record (readGprOrSp64 peBefore rn) sz.bytes false ord.isRelease
  | .swp ord sz _ _ rn =>
    record (readGprOrSp64 peBefore rn) sz.bytes false ord.isRelease
  | .cas ord sz rs _ rn =>
    let va := readGprOrSp64 peBefore rn
    match translateVa st peBefore va .write false with
    | Except.ok tr =>
      let oldVal := maskToWidth sz.bits (BitVec.extractLsb' 0 64 (readOld tr.pa sz.bytes))
      let expected := maskToWidth sz.bits (readGpr64 peBefore rs)
      if oldVal == expected then
        writeBytesToCache st.caches core peAfter.mem tr.pa ord.isRelease sz.bytes
      else st.caches
    | Except.error _ => st.caches
  | .casp ord is64 rs _ rn =>
    let va := readGprOrSp64 peBefore rn
    let eb := if is64 then 8 else 4
    let va1 := va + BitVec.ofNat 64 eb
    let rs1 := rs + 1#5
    match translateVa st peBefore va .write false,
          translateVa st peBefore va1 .write false with
    | Except.ok tr0, Except.ok tr1 =>
      let old0 := maskToWidth (eb * 8) (BitVec.extractLsb' 0 64 (readOld tr0.pa eb))
      let old1 := maskToWidth (eb * 8) (BitVec.extractLsb' 0 64 (readOld tr1.pa eb))
      let exp0 := maskToWidth (eb * 8) (readGpr64 peBefore rs)
      let exp1 := maskToWidth (eb * 8) (readGpr64 peBefore rs1)
      if old0 == exp0 && old1 == exp1 then
        let c1 := writeBytesToCache st.caches core peAfter.mem tr0.pa ord.isRelease eb
        writeBytesToCache c1 core peAfter.mem tr1.pa ord.isRelease eb
      else st.caches
    | _, _ => st.caches
  | .strFp sz _ rn mode =>
    let (va, _) := calcAddr peBefore rn sz.scale mode
    record va sz.bytes false false
  | .stpFp width _ _ rn mode =>
    let (va, _) := calcPairAddr peBefore rn width.scale mode
    recordPair va width.elemBytes false false
  | _ => st.caches

def applySysEvent (st : SystemState) (ev : SysEvent) : SystemState :=
  let core := st.vmsaCfg.coreId
  let vmid := st.vmsaCfg.vmid
  match ev with
  | .barrier true .sy .full =>
    { st with
      gic := gicDsbSy st.gic
      caches := dmbDrain st.caches core }
  | .barrier _ _ _ =>
    { st with caches := dmbDrain st.caches core }
  | .tlbiOp op1 crm op2 val =>
    if op1 == 0#3 then
      if (crm == 1#4 || crm == 3#4 || crm == 7#4) && op2 == 0#3 then
        { st with tlb := tlbiOp st.tlb vmid .vmalle1is }
      else if (crm == 1#4 || crm == 3#4 || crm == 7#4) && op2 == 1#3 then
        let asid := BitVec.extractLsb' 48 16 val
        { st with tlb := tlbiOp st.tlb vmid (.vae1is asid (tlbiVaFromXt val)) }
      else if (crm == 1#4 || crm == 3#4 || crm == 7#4) && op2 == 2#3 then
        let asid := BitVec.extractLsb' 48 16 val
        { st with tlb := tlbiOp st.tlb vmid (.aside1is asid) }
      else if (crm == 1#4 || crm == 3#4 || crm == 7#4) && op2 == 3#3 then
        { st with tlb := tlbiOp st.tlb vmid (.vaae1is (tlbiVaFromXt val)) }
      else if (crm == 1#4 || crm == 3#4 || crm == 7#4) && op2 == 5#3 then
        let asid := BitVec.extractLsb' 48 16 val
        { st with tlb := tlbiOp st.tlb vmid (.vale1is asid (tlbiVaFromXt val)) }
      else if (crm == 1#4 || crm == 3#4 || crm == 7#4) && op2 == 7#3 then
        { st with tlb := tlbiOp st.tlb vmid (.vaale1is (tlbiVaFromXt val)) }
      else if (crm == 2#4 || crm == 5#4 || crm == 6#4) && op2 == 1#3 then
        let (asid, baseVa, rangeBytes) := decodeTlbiRange val
        { st with tlb := tlbiOp st.tlb vmid (.rvae1is asid baseVa rangeBytes) }
      else if (crm == 2#4 || crm == 5#4 || crm == 6#4) && op2 == 3#3 then
        let (_, baseVa, rangeBytes) := decodeTlbiRange val
        { st with tlb := tlbiOp st.tlb vmid (.rvaae1is baseVa rangeBytes) }
      else if (crm == 2#4 || crm == 5#4 || crm == 6#4) && op2 == 5#3 then
        let (asid, baseVa, rangeBytes) := decodeTlbiRange val
        { st with tlb := tlbiOp st.tlb vmid (.rvale1is asid baseVa rangeBytes) }
      else if (crm == 2#4 || crm == 5#4 || crm == 6#4) && op2 == 7#3 then
        let (_, baseVa, rangeBytes) := decodeTlbiRange val
        { st with tlb := tlbiOp st.tlb vmid (.rvaale1is baseVa rangeBytes) }
      else st
    else if op1 == 4#3 then
      if (crm == 1#4 || crm == 3#4 || crm == 7#4) && op2 == 0#3 then
        { st with tlb := tlbiOp st.tlb vmid .alle2is }
      else if (crm == 1#4 || crm == 3#4 || crm == 7#4) && op2 == 1#3 then
        { st with tlb := tlbiOp st.tlb vmid (.vae2is (tlbiVaFromXt val)) }
      else if (crm == 1#4 || crm == 3#4 || crm == 7#4) && op2 == 4#3 then
        { st with tlb := tlbiOp st.tlb vmid .alle1is }
      else if (crm == 1#4 || crm == 3#4 || crm == 7#4) && op2 == 5#3 then
        { st with tlb := tlbiOp st.tlb vmid (.vale2is (tlbiVaFromXt val)) }
      else if (crm == 2#4 || crm == 5#4 || crm == 6#4) && op2 == 1#3 then
        let (_, baseVa, rangeBytes) := decodeTlbiRange val
        { st with tlb := tlbiOp st.tlb vmid (.rvae2is baseVa rangeBytes) }
      else if (crm == 2#4 || crm == 5#4 || crm == 6#4) && op2 == 5#3 then
        let (_, baseVa, rangeBytes) := decodeTlbiRange val
        { st with tlb := tlbiOp st.tlb vmid (.rvale2is baseVa rangeBytes) }
      else if (crm == 1#4 || crm == 3#4 || crm == 7#4) && op2 == 6#3 then
        { st with tlb := tlbiOp st.tlb vmid .vmalls12e1is }
      else st
    else if op1 == 6#3 then
      if (crm == 1#4 || crm == 3#4 || crm == 7#4) && op2 == 0#3 then
        { st with tlb := tlbiOp st.tlb vmid .alle3is }
      else if (crm == 1#4 || crm == 3#4 || crm == 7#4) && op2 == 1#3 then
        { st with tlb := tlbiOp st.tlb vmid (.vae3is (tlbiVaFromXt val)) }
      else if (crm == 1#4 || crm == 3#4 || crm == 7#4) && op2 == 5#3 then
        { st with tlb := tlbiOp st.tlb vmid (.vale3is (tlbiVaFromXt val)) }
      else if (crm == 2#4 || crm == 5#4 || crm == 6#4) && op2 == 1#3 then
        let (_, baseVa, rangeBytes) := decodeTlbiRange val
        { st with tlb := tlbiOp st.tlb vmid (.rvae3is baseVa rangeBytes) }
      else if (crm == 2#4 || crm == 5#4 || crm == 6#4) && op2 == 5#3 then
        let (_, baseVa, rangeBytes) := decodeTlbiRange val
        { st with tlb := tlbiOp st.tlb vmid (.rvale3is baseVa rangeBytes) }
      else st
    else st
  | .dcOp op1 crm op2 addr =>
    let unpriv := st.pe.pstate.el == .el0
    if op1 == 3#3 && crm == 10#4 && op2 == 1#3 then
      match translateVa st st.pe addr .read unpriv with
      | Except.ok tr => { st with caches := dcCvac st.caches core tr.pa }
      | Except.error f => { st with pe := takeException st.pe f .sync }
    else if op1 == 3#3 && crm == 11#4 && op2 == 1#3 then
      match translateVa st st.pe addr .read unpriv with
      | Except.ok tr => { st with caches := dcCvau st.caches core tr.pa }
      | Except.error f => { st with pe := takeException st.pe f .sync }
    else if op1 == 3#3 && crm == 14#4 && op2 == 1#3 then
      match translateVa st st.pe addr .read unpriv with
      | Except.ok tr => { st with caches := dcCivac st.caches core tr.pa }
      | Except.error f => { st with pe := takeException st.pe f .sync }
    else if op1 == 0#3 && crm == 6#4 && op2 == 1#3 then
      match translateVa st st.pe addr .write false with
      | Except.ok tr => { st with caches := dcCivac st.caches core tr.pa }
      | Except.error f => { st with pe := takeException st.pe f .sync }
    else if op1 == 3#3 && crm == 4#4 && op2 == 1#3 then
      match translateVa st st.pe addr .write false with
      | Except.ok tr =>
        if isDeviceAttr tr.attr then
          { st with pe := takeException st.pe (dataAbortFault st.pe addr 0x61#25) .sync }
        else
          { st with
            caches := zeroLineInCache st.caches core tr.pa
            pe := { st.pe with mem := zeroLineInMem st.pe.mem tr.pa } }
      | Except.error f =>
        { st with pe := takeException st.pe f .sync }
    else st
  | .icOp op1 crm op2 addr =>
    let unpriv := st.pe.pstate.el == .el0
    if op1 == 3#3 && crm == 5#4 && op2 == 1#3 then
      match translateVa st st.pe addr .read unpriv with
      | Except.ok tr => { st with caches := icIvau st.caches core tr.pa }
      | Except.error f => { st with pe := takeException st.pe f .sync }
    else if op1 == 0#3 && crm == 5#4 && op2 == 0#3 then
      { st with caches := { st.caches with icache := fun c a => if c == core then none else st.caches.icache c a } }
    else if op1 == 0#3 && crm == 1#4 && op2 == 0#3 then
      { st with caches := { st.caches with icache := fun _ _ => none } }
    else st
  | .atOp op1 crm op2 va =>
    let spec : Option (ExceptionLevel × AccessType × Bool × Bool × Bool) :=
      match op1.toNat, crm.toNat, op2.toNat with
      | 0, 8, 0 => some (.el1, .read, false, false, true)
      | 0, 8, 1 => some (.el1, .write, false, false, true)
      | 0, 8, 2 => some (.el0, .read, true, false, false)
      | 0, 8, 3 => some (.el0, .write, true, false, false)
      | 0, 9, 0 => some (.el1, .read, false, false, false)
      | 0, 9, 1 => some (.el1, .write, false, false, false)
      | 4, 8, 0 => some (.el2, .read, false, false, false)
      | 4, 8, 1 => some (.el2, .write, false, false, false)
      | 4, 8, 4 => some (.el1, .read, false, st.vmsaCfg.stage2Enabled, false)
      | 4, 8, 5 => some (.el1, .write, false, st.vmsaCfg.stage2Enabled, false)
      | 4, 8, 6 => some (.el0, .read, true, st.vmsaCfg.stage2Enabled, false)
      | 4, 8, 7 => some (.el0, .write, true, st.vmsaCfg.stage2Enabled, false)
      | 6, 8, 0 => some (.el3, .read, false, false, false)
      | 6, 8, 1 => some (.el3, .write, false, false, false)
      | _, _, _ => none
    match spec with
    | some (targetEl, access, unpriv, useS2, ignorePan) =>
      let par :=
        match translateVaAt st st.pe targetEl va access unpriv useS2 ignorePan with
        | Except.ok tr => encodeParOk tr
        | Except.error f => encodeParFault f
      { st with pe := writeSysReg st.pe SysRegId.PAR_EL1 par }
    | none => st
  | _ => st

def takeAsyncException (s : ArchState) (kind : IrqKind) : ArchState :=
  let target := targetExceptionLevel s s.pstate.el kind .ecUnknown
  let (esrReg, farReg) :=
    match target with
    | .el3 => (SysRegId.ESR_EL3, SysRegId.FAR_EL3)
    | .el2 => (SysRegId.ESR_EL2, SysRegId.FAR_EL2)
    | _    => (SysRegId.ESR_EL1, SysRegId.FAR_EL1)
  let oldEsr := readSysReg s esrReg
  let oldFar := readSysReg s farReg
  let s1 := takeException s (mkFault .ecUnknown 0#25 0#64 s.pc) kind
  writeSysReg (writeSysReg s1 esrReg oldEsr) farReg oldFar

def pendingIrqFiring (st : SystemState) : Option (IrqKind × Nat) :=
  let curEl := st.pe.pstate.el
  let irqTarget := targetExceptionLevel st.pe curEl .irq .ecUnknown
  let fiqTarget := targetExceptionLevel st.pe curEl .fiq .ecUnknown
  let irqUnmasked := !st.pe.pstate.i || irqTarget.toNat > curEl.toNat
  let fiqUnmasked := !st.pe.pstate.f || fiqTarget.toNat > curEl.toNat
  match st.pendingIrq with
  | some id =>
    if irqUnmasked && gicCanAck st.gic id then some (.irq, id)
    else
      match st.pendingFiq with
      | some fid =>
        if fiqUnmasked && gicCanAck st.gic fid then some (.fiq, fid)
        else none
      | none => none
  | none =>
    match st.pendingFiq with
    | some fid =>
      if fiqUnmasked && gicCanAck st.gic fid then some (.fiq, fid)
      else none
    | none => none

def stepPe (st : SystemState) : SystemState :=
  match pendingIrqFiring st with
  | some (kind, id) =>
    let (_, gic') := gicAckIar1 st.gic (some id)
    let pe' := takeAsyncException st.pe kind
    { st with pe := pe', gic := gic' }
  | none =>
    if st.pe.pstate.il then
      let f := mkFault .ecIllegalExec 0#25 st.pe.pc st.pe.pc
      { st with pe := takeException st.pe f .sync }
    else if !isAligned st.pe.pc 4 then
      let f := mkFault .ecPcAlign 0#25 st.pe.pc st.pe.pc
      { st with pe := takeException st.pe f .sync }
    else
      match translateVa st st.pe st.pe.pc .exec false with
      | Except.error f =>
        { st with pe := takeException st.pe f .sync }
      | Except.ok tr =>
        let word := fetchWord32 st.caches st.vmsaCfg.coreId tr.pa
        match decodeInst word with
        | none =>
          let f := mkFault .ecUnknown 0#25 0#64 st.pe.pc
          { st with pe := takeException st.pe f .sync }
        | some inst =>
          let btype := st.pe.pstate.btype
          if tr.gp && btype != 0#2 && !isBtiCompatibleInst btype inst then
            let f := mkFault .ecBti (BitVec.zeroExtend 25 btype) st.pe.pc st.pe.pc
            { st with pe := takeException st.pe f .sync }
          else
            let peCleared := { st.pe with pstate := { st.pe.pstate with btype := 0#2 } }
            match inst with
            | .dataProcImm i =>
              match execDataProcImm i peCleared with
              | Except.ok pe' => { st with pe := pe' }
              | Except.error f => { st with pe := takeException st.pe f .sync }
            | .dataProcReg i =>
              match execDataProcReg i peCleared with
              | Except.ok pe' => { st with pe := { pe' with pc := pe'.pc + 4#64 } }
              | Except.error f => { st with pe := takeException st.pe f .sync }
            | .branchSys i =>
              match execBranchSys i peCleared with
              | Except.ok (pe', none) =>
                match i with
                | .mrs rt sr =>
                  if sr == SysRegId.ICC_IAR1_EL1 then
                    let (iar, gic') := gicAckIar1 st.gic st.pendingIrq
                    let pend' := if st.pendingIrq == some iar then none else st.pendingIrq
                    { st with pe := writeGpr64 pe' rt (BitVec.ofNat 64 iar), gic := gic', pendingIrq := pend' }
                  else if sr == SysRegId.ICC_RPR_EL1 then
                    { st with pe := writeGpr64 pe' rt (BitVec.ofNat 64 (gicRunningPriority st.gic)) }
                  else if sr == SysRegId.ICC_PMR_EL1 then
                    { st with pe := writeGpr64 pe' rt (BitVec.zeroExtend 64 st.gic.pmr) }
                  else if sr == SysRegId.ICC_CTLR_EL1 then
                    let base := readGpr64 pe' rt
                    let bit1 := if st.gic.eoimode then 2#64 else 0#64
                    { st with pe := writeGpr64 pe' rt ((base &&& ~~~2#64) ||| bit1) }
                  else
                    { st with pe := pe' }
                | .msrReg sr rt =>
                  let val := readGpr64 peCleared rt
                  if sr == SysRegId.ICC_EOIR1_EL1 then
                    { st with pe := pe', gic := gicWriteEoir1 st.gic val.toNat }
                  else if sr == SysRegId.ICC_DIR_EL1 then
                    { st with pe := pe', gic := gicWriteDir st.gic val.toNat }
                  else if sr == SysRegId.ICC_PMR_EL1 then
                    { st with pe := pe', gic := { st.gic with pmr := BitVec.extractLsb' 0 8 val } }
                  else if sr == SysRegId.ICC_CTLR_EL1 then
                    { st with pe := pe', gic := { st.gic with eoimode := val.getLsbD 1 } }
                  else
                    { st with pe := pe' }
                | _ => { st with pe := pe' }
              | Except.ok (pe', some ev) =>
                let unpriv := peCleared.pstate.el == .el0
                match ev with
                | .dcOp 3#3 4#4 1#3 addr =>
                  match translateVa st peCleared addr .write false with
                  | Except.ok tr =>
                    if isDeviceAttr tr.attr then
                      { st with pe := takeException st.pe (dataAbortFault st.pe addr 0x61#25) .sync }
                    else
                      { st with
                        pe := { pe' with mem := zeroLineInMem pe'.mem tr.pa }
                        caches := zeroLineInCache st.caches st.vmsaCfg.coreId tr.pa }
                  | Except.error f =>
                    { st with pe := takeException st.pe f .sync }
                | .dcOp 3#3 10#4 1#3 addr =>
                  match translateVa st peCleared addr .read unpriv with
                  | Except.ok tr =>
                    { st with pe := pe', caches := dcCvac st.caches st.vmsaCfg.coreId tr.pa }
                  | Except.error f =>
                    { st with pe := takeException st.pe f .sync }
                | .dcOp 3#3 11#4 1#3 addr =>
                  match translateVa st peCleared addr .read unpriv with
                  | Except.ok tr =>
                    { st with pe := pe', caches := dcCvau st.caches st.vmsaCfg.coreId tr.pa }
                  | Except.error f =>
                    { st with pe := takeException st.pe f .sync }
                | .dcOp 3#3 14#4 1#3 addr =>
                  match translateVa st peCleared addr .read unpriv with
                  | Except.ok tr =>
                    { st with pe := pe', caches := dcCivac st.caches st.vmsaCfg.coreId tr.pa }
                  | Except.error f =>
                    { st with pe := takeException st.pe f .sync }
                | .dcOp 0#3 6#4 1#3 addr =>
                  match translateVa st peCleared addr .write false with
                  | Except.ok tr =>
                    { st with pe := pe', caches := dcCivac st.caches st.vmsaCfg.coreId tr.pa }
                  | Except.error f =>
                    { st with pe := takeException st.pe f .sync }
                | .icOp 3#3 5#4 1#3 addr =>
                  match translateVa st peCleared addr .read unpriv with
                  | Except.ok tr =>
                    { st with pe := pe', caches := icIvau st.caches st.vmsaCfg.coreId tr.pa }
                  | Except.error f =>
                    { st with pe := takeException st.pe f .sync }
                | _ => applySysEvent { st with pe := pe' } ev
              | Except.error f => { st with pe := takeException st.pe f .sync }
            | .loadStore i =>
              match execLoadStore (systemMemBus st) i peCleared with
              | Except.ok pe' =>
                let caches' := syncStoreToCaches st peCleared pe' i
                { st with pe := { pe' with pc := pe'.pc + 4#64 }, caches := caches' }
              | Except.error f => { st with pe := takeException st.pe f .sync }
            | .simdFp i =>
              match execSimdFp i peCleared with
              | Except.ok pe' => { st with pe := pe' }
              | Except.error f => { st with pe := takeException st.pe f .sync }

def runSteps : Nat → SystemState → SystemState
  | 0, st => st
  | n + 1, st => runSteps n (stepPe st)

theorem runSteps_zero (st : SystemState) :
    runSteps 0 st = st := rfl

theorem runSteps_succ (n : Nat) (st : SystemState) :
    runSteps (n + 1) st = runSteps n (stepPe st) := rfl

theorem stepPe_il_traps_illegal_exec (st : SystemState)
    (hirq : pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = true) :
    stepPe st =
      { st with pe := takeException st.pe (mkFault .ecIllegalExec 0#25 st.pe.pc st.pe.pc) .sync } := by
  simp [stepPe, hirq, hil]

theorem stepPe_il_sets_ec_0e (st : SystemState)
    (hirq : pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = true)
    (hel : st.pe.pstate.el = .el1) :
    BitVec.extractLsb' 26 6 (readSysReg (stepPe st).pe SysRegId.ESR_EL1) = 0x0e#6 := by
  rw [stepPe_il_traps_illegal_exec st hirq hil]
  have hne : SysRegId.ESR_EL1 ≠ SysRegId.FAR_EL1 := by decide
  simp [takeException, targetExceptionLevel, hel, writeExcRegsForEL, readSysReg, writeSysReg,
    encodeEsr, mkFault, ExceptionClass.toBits, hne]

theorem stepPe_pc_misaligned_traps (st : SystemState)
    (hirq : pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (halign : isAligned st.pe.pc 4 = false) :
    stepPe st =
      { st with pe := takeException st.pe (mkFault .ecPcAlign 0#25 st.pe.pc st.pe.pc) .sync } := by
  simp [stepPe, hirq, hil, halign]

theorem stepPe_bti_violation_traps (st : SystemState) (tr : TranslationResult)
    (hirq : pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (hpc : st.pe.pc = 0#64)
    (htr : translateVa st st.pe 0#64 .exec false = Except.ok tr)
    (hgp : tr.gp = true)
    (hbtype : st.pe.pstate.btype = 2#2)
    (hcode : fetchWord32 st.caches st.vmsaCfg.coreId tr.pa = 0xd503201f#32) :
    stepPe st =
      { st with pe := takeException st.pe (mkFault .ecBti 2#25 0#64 0#64) .sync } := by
  have hdec : decodeInst 0xd503201f#32 = some (.branchSys .nop) := decodeInst_nop
  simp [stepPe, hirq, hil, hpc, isAligned, htr, hgp, hcode, hdec, hbtype,
    isBtiCompatibleInst]

theorem translateVa_of_no_mmu (st : SystemState) (s : ArchState) (va : BitVec 64)
    (access : AccessType) (unpriv : Bool) (h : isMmuActive st s = false) :
    translateVa st s va access unpriv =
      Except.ok
        { pa := va
          attr := if st.vmsaCfg.isDevice va then .deviceNGnRnE else .normalWB
          ap := 0b01#2
          uxn := false
          pxn := false
          ng := false
          level := 3
          pageSize := 4096
          gp := false } := by
  unfold isMmuActive at h
  simp [translateVa, translateVaAt, h]

theorem stepPe_bti_c_accepts_blr (st : SystemState)
    (hirq : pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (hpc : st.pe.pc = 0#64)
    (hno_mmu : isMmuActive st st.pe = false)
    (hbtype : st.pe.pstate.btype = 2#2)
    (hcode : fetchWord32 st.caches st.vmsaCfg.coreId 0#64 = 0xd503245f#32) :
    (stepPe st).pe.pstate.btype = 0#2 ∧ (stepPe st).pe.pc = 4#64 := by
  have hdec : decodeInst 0xd503245f#32 = some (.branchSys (.bti .c)) := decodeInst_bti_c
  have htr := translateVa_of_no_mmu st st.pe 0#64 .exec false hno_mmu
  simp [stepPe, hirq, hil, hpc, isAligned, htr, hcode, hdec, hbtype,
    isBtiCompatibleInst, btiCompatible, execBranchSys, checkIllegalState]

theorem stepPe_paciasp_implicit_bti_c (st : SystemState)
    (hirq : pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (hpc : st.pe.pc = 0#64)
    (hno_mmu : isMmuActive st st.pe = false)
    (hbtype : st.pe.pstate.btype = 2#2)
    (hcode : fetchWord32 st.caches st.vmsaCfg.coreId 0#64 = 0xd503233f#32) :
    (stepPe st).pe.pstate.btype = 0#2 ∧ (stepPe st).pe.pc = 4#64 := by
  have hdec : decodeInst 0xd503233f#32 = some (.branchSys .paciasp) := decodeInst_paciasp
  have htr := translateVa_of_no_mmu st st.pe 0#64 .exec false hno_mmu
  simp [stepPe, hirq, hil, hpc, isAligned, htr, hcode, hdec, hbtype,
    isBtiCompatibleInst, btiCompatible, execBranchSys, checkIllegalState, writeGpr64]

theorem stepPe_bti_j_rejects_blr (st : SystemState) (tr : TranslationResult)
    (hirq : pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (hpc : st.pe.pc = 0#64)
    (htr : translateVa st st.pe 0#64 .exec false = Except.ok tr)
    (hgp : tr.gp = true)
    (hbtype : st.pe.pstate.btype = 2#2)
    (hcode : fetchWord32 st.caches st.vmsaCfg.coreId tr.pa = 0xd503249f#32) :
    stepPe st =
      { st with pe := takeException st.pe (mkFault .ecBti 2#25 0#64 0#64) .sync } := by
  have hdec : decodeInst 0xd503249f#32 = some (.branchSys (.bti .j)) := by decide
  simp [stepPe, hirq, hil, hpc, isAligned, htr, hgp, hcode, hdec, hbtype,
    isBtiCompatibleInst, btiCompatible]

theorem stepPe_unknown_opcode_traps (st : SystemState)
    (hirq : pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (hpc : st.pe.pc = 0#64)
    (hno_mmu : isMmuActive st st.pe = false)
    (hcode : fetchWord32 st.caches st.vmsaCfg.coreId 0#64 = 0x00000000#32) :
    stepPe st =
      { st with pe := takeException st.pe (mkFault .ecUnknown 0#25 0#64 0#64) .sync } := by
  have hdec : decodeInst 0x00000000#32 = none := decodeInst_unknown_udf
  have htr := translateVa_of_no_mmu st st.pe 0#64 .exec false hno_mmu
  simp [stepPe, hirq, hil, hpc, isAligned, htr, hcode, hdec]

theorem stepPe_el0_mrs_traps (st : SystemState)
    (hirq : pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (hel : st.pe.pstate.el = .el0)
    (hpc : st.pe.pc = 0#64)
    (hno_mmu : isMmuActive st st.pe = false)
    (hbtype : st.pe.pstate.btype = 0#2)
    (hcode : fetchWord32 st.caches st.vmsaCfg.coreId 0#64 = 0xd5381000#32) :
    stepPe st =
      { st with
        pe := takeException st.pe
          (mkFault .ecSysReg (sysRegIss true SysRegId.SCTLR_EL1 0#5) 0#64 0#64) .sync } := by
  have hdec : decodeInst 0xd5381000#32 = some (.branchSys (.mrs 0#5 SysRegId.SCTLR_EL1)) :=
    decodeInst_mrs_sctlr
  have htr := translateVa_of_no_mmu st st.pe 0#64 .exec false hno_mmu
  have hmin : SysRegId.SCTLR_EL1.minEL = .el1 := by decide
  simp [stepPe, hirq, hil, hpc, isAligned, htr, hcode, hdec, hbtype,
    execBranchSys, checkIllegalState, hel, hmin, ExceptionLevel.toNat]

theorem stepPe_fpen_disabled_traps (st : SystemState)
    (hirq : pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (hel : st.pe.pstate.el = .el1)
    (hcpacr : readSysReg st.pe SysRegId.CPACR_EL1 = 0#64)
    (hpc : st.pe.pc = 0#64)
    (hno_mmu : isMmuActive st st.pe = false)
    (hbtype : st.pe.pstate.btype = 0#2)
    (hcode : fetchWord32 st.caches st.vmsaCfg.coreId 0#64 = 0x1e222820#32) :
    stepPe st =
      { st with
        pe := takeException st.pe (mkFault .ecFpSimd 0x1e00000#25 0#64 0#64) .sync } := by
  have hdec : decodeInst 0x1e222820#32 = some (.simdFp (.fadd .f32 0#5 1#5 2#5)) :=
    decodeInst_fadd_s0_s1_s2
  have htr := translateVa_of_no_mmu st st.pe 0#64 .exec false hno_mmu
  simp [stepPe, hirq, hil, hpc, isAligned, htr, hcode, hdec, hbtype,
    execSimdFp, isSveInst, fpSimdTrap?, cpacrFpen, readSysReg, hel] at hcpacr ⊢
  simp [hcpacr]

theorem stepPe_irq_preempts_exec (st : SystemState)
    (hi : st.pe.pstate.i = false)
    (hpirq : st.pendingIrq = some 32)
    (hcan : gicCanAck st.gic 32 = true) :
    (stepPe st).gic.active 32 = true ∧
    (stepPe st).gic.pending 32 = false ∧
    (stepPe st).pe = takeAsyncException st.pe .irq := by
  simp [stepPe, pendingIrqFiring, hi, hpirq, hcan, gicAckIar1]

theorem stepPe_irq_preserves_esr_far (st : SystemState)
    (hi : st.pe.pstate.i = false)
    (hpirq : st.pendingIrq = some 32)
    (hcan : gicCanAck st.gic 32 = true) :
    readSysReg (stepPe st).pe SysRegId.ESR_EL1 = readSysReg st.pe SysRegId.ESR_EL1 ∧
    readSysReg (stepPe st).pe SysRegId.FAR_EL1 = readSysReg st.pe SysRegId.FAR_EL1 := by
  simp only [stepPe, pendingIrqFiring, hi, hpirq, hcan, takeAsyncException, takeException, mkFault]
  cases ht : targetExceptionLevel st.pe st.pe.pstate.el .irq .ecUnknown <;>
    simp [ht, writeExcRegsForEL, readSysReg, writeSysReg,
      show SysRegId.ESR_EL1 ≠ SysRegId.FAR_EL1 by decide,
      show SysRegId.ESR_EL1 ≠ SysRegId.ESR_EL2 by decide,
      show SysRegId.ESR_EL1 ≠ SysRegId.FAR_EL2 by decide,
      show SysRegId.ESR_EL1 ≠ SysRegId.ELR_EL2 by decide,
      show SysRegId.ESR_EL1 ≠ SysRegId.SPSR_EL2 by decide,
      show SysRegId.FAR_EL1 ≠ SysRegId.ESR_EL2 by decide,
      show SysRegId.FAR_EL1 ≠ SysRegId.FAR_EL2 by decide,
      show SysRegId.FAR_EL1 ≠ SysRegId.ELR_EL2 by decide,
      show SysRegId.FAR_EL1 ≠ SysRegId.SPSR_EL2 by decide,
      show SysRegId.ESR_EL1 ≠ SysRegId.ESR_EL3 by decide,
      show SysRegId.ESR_EL1 ≠ SysRegId.FAR_EL3 by decide,
      show SysRegId.ESR_EL1 ≠ SysRegId.ELR_EL3 by decide,
      show SysRegId.ESR_EL1 ≠ SysRegId.SPSR_EL3 by decide,
      show SysRegId.FAR_EL1 ≠ SysRegId.ESR_EL3 by decide,
      show SysRegId.FAR_EL1 ≠ SysRegId.FAR_EL3 by decide,
      show SysRegId.FAR_EL1 ≠ SysRegId.ELR_EL3 by decide,
      show SysRegId.FAR_EL1 ≠ SysRegId.SPSR_EL3 by decide]

theorem stepPe_bti_exempts_brk (st : SystemState)
    (hirq : pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (hpc : st.pe.pc = 0#64)
    (hno_mmu : isMmuActive st st.pe = false)
    (hbtype : st.pe.pstate.btype = 2#2)
    (hcode : fetchWord32 st.caches st.vmsaCfg.coreId 0#64 = 0xd4200000#32) :
    stepPe st =
      { st with pe := takeException st.pe (mkFault .ecBrk64 0#25 0#64 0#64) .sync } := by
  have hdec : decodeInst 0xd4200000#32 = some (.branchSys (.brk 0#16)) := by decide
  have htr := translateVa_of_no_mmu st st.pe 0#64 .exec false hno_mmu
  simp [stepPe, hirq, hil, hpc, isAligned, htr, hcode, hdec, hbtype,
    isBtiCompatibleInst, execBranchSys, checkIllegalState, mkFault]

theorem stepPe_masked_irq_executes_nop (st : SystemState)
    (hi : st.pe.pstate.i = true)
    (hroute : (targetExceptionLevel st.pe st.pe.pstate.el .irq .ecUnknown).toNat ≤ st.pe.pstate.el.toNat)
    (hfiq : st.pendingFiq = none)
    (hil : st.pe.pstate.il = false)
    (hpc : st.pe.pc = 0#64)
    (hno_mmu : isMmuActive st st.pe = false)
    (hbtype : st.pe.pstate.btype = 0#2)
    (hcode : fetchWord32 st.caches st.vmsaCfg.coreId 0#64 = 0xd503201f#32) :
    (stepPe st).pe.pc = 4#64 := by
  have hnotGt : ¬((targetExceptionLevel st.pe st.pe.pstate.el .irq .ecUnknown).toNat > st.pe.pstate.el.toNat) := by
    omega
  have hirq : pendingIrqFiring st = none := by
    unfold pendingIrqFiring
    cases st.pendingIrq <;> simp [hi, hnotGt, hfiq]
  have hdec : decodeInst 0xd503201f#32 = some (.branchSys .nop) := decodeInst_nop
  have htr := translateVa_of_no_mmu st st.pe 0#64 .exec false hno_mmu
  simp [stepPe, hirq, hil, hpc, isAligned, htr, hcode, hdec, hbtype,
    execBranchSys, checkIllegalState]

theorem stepPe_addShifted32_zero_extends (st : SystemState)
    (hirq : pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (hpc : st.pe.pc = 0#64)
    (hno_mmu : isMmuActive st st.pe = false)
    (hbtype : st.pe.pstate.btype = 0#2)
    (hcode : fetchWord32 st.caches st.vmsaCfg.coreId 0#64 = 0x0b020020#32) :
    BitVec.extractLsb' 32 32 (readGpr64 (stepPe st).pe 0#5) = 0#32 := by
  have hdec : decodeInst 0x0b020020#32 =
      some (.dataProcReg (.addShifted false 0#5 1#5 2#5 .lsl 0#6)) := by decide
  let peCleared := { st.pe with pstate := { st.pe.pstate with btype := 0#2 } }
  obtain ⟨s', hok, hzero⟩ := addShifted32_zero_extends peCleared 0#5 1#5 2#5 .lsl 0#6 (by decide)
  have htr := translateVa_of_no_mmu st st.pe 0#64 .exec false hno_mmu
  have hstep : stepPe st = { st with pe := { s' with pc := s'.pc + 4#64 } } := by
    simp [stepPe, hirq, hil, hpc, isAligned, htr, hcode, hdec, hbtype]
    have hpe : ({ st.pe with pc := 0#64, pstate := { st.pe.pstate with il := false, btype := 0#2 } } : ArchState) =
        peCleared := by
      cases hp : st.pe
      cases hps : st.pe.pstate
      simp_all [peCleared]
    rw [hpe, hok]
  rw [hstep]
  simpa [readGpr64] using hzero

theorem stepPe_movz_x0_42 (st : SystemState)
    (hirq : pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (hpc : st.pe.pc = 0#64)
    (hno_mmu : isMmuActive st st.pe = false)
    (hbtype : st.pe.pstate.btype = 0#2)
    (hcode : fetchWord32 st.caches st.vmsaCfg.coreId 0#64 = 0xd2800540#32) :
    readGpr64 (stepPe st).pe 0#5 = 42#64 ∧ (stepPe st).pe.pc = 4#64 := by
  have hdec : decodeInst 0xd2800540#32 =
      some (.dataProcImm (.movz true 0#2 42#16 0#5)) := by decide
  have htr := translateVa_of_no_mmu st st.pe 0#64 .exec false hno_mmu
  simp [stepPe, hirq, hil, hpc, isAligned, htr, hcode, hdec, hbtype,
    execDataProcImm, validMoveWideHw, advancePc, readGpr64, writeGpr64]

theorem stepPe_madd_zero_mul (st : SystemState)
    (hirq : pendingIrqFiring st = none)
    (hil : st.pe.pstate.il = false)
    (hpc : st.pe.pc = 0#64)
    (hno_mmu : isMmuActive st st.pe = false)
    (hbtype : st.pe.pstate.btype = 0#2)
    (hcode : fetchWord32 st.caches st.vmsaCfg.coreId 0#64 = 0x9b020c20#32)
    (hzero : readGpr64 st.pe 2#5 = 0#64) :
    readGpr64 (stepPe st).pe 0#5 = readGpr64 st.pe 3#5 ∧
    (stepPe st).pe.pc = 4#64 := by
  have hdec : decodeInst 0x9b020c20#32 =
      some (.dataProcReg (.madd true 0#5 1#5 2#5 3#5)) := by decide
  have htr := translateVa_of_no_mmu st st.pe 0#64 .exec false hno_mmu
  simp [stepPe, hirq, hil, hpc, isAligned, htr, hcode, hdec, hbtype,
    execDataProcReg, readGpr64, writeGpr64] at hzero ⊢
  simp [hzero]

theorem syncStoreToCaches_stxr_fail_wzr_preserves_caches :
    let peBefore := writeGpr64 (writeGpr64 ArchState.init 1#5 0x2000#64) 2#5 0x55#64
    let st : SystemState := { pe := peBefore }
    let inst := LoadStoreInst.stxr true .x64 31#5 2#5 1#5
    ∃ peAfter,
      execLoadStore (systemMemBus st) inst peBefore = Except.ok peAfter ∧
      readGpr64 peAfter 31#5 = 0#64 ∧
      (syncStoreToCaches st peBefore peAfter inst).storeBuf 0 = [] ∧
      (syncStoreToCaches st peBefore peAfter inst).dcache 0 0x2000#64 = none := by
  dsimp only
  refine ⟨_, rfl, by decide, by decide, by decide⟩

theorem syncStoreToCaches_stxr_success_updates_caches :
    let pe0 := writeGpr64 (writeGpr64 ArchState.init 1#5 0x2000#64) 2#5 0xaa#64
    let peBefore := { pe0 with excl := { valid := true, addr := 0x2000#64, sizeBytes := 8 } }
    let st : SystemState := { pe := peBefore }
    let inst := LoadStoreInst.stxr true .x64 31#5 2#5 1#5
    ∃ peAfter,
      execLoadStore (systemMemBus st) inst peBefore = Except.ok peAfter ∧
      peAfter.mem.readLe64 0x2000#64 = 0xaa#64 ∧
      (syncStoreToCaches st peBefore peAfter inst).dcache 0 0x2000#64 = some (0xaa#8, true) := by
  dsimp only
  refine ⟨_, rfl, by decide, by decide⟩

theorem syncStoreToCaches_stxp_fail_preserves_caches :
    let pe0 := writeGpr64 (writeGpr64 (writeGpr64 ArchState.init 1#5 0x2000#64) 2#5 0x11#64) 3#5 0x22#64
    let peBefore := { pe0 with excl := { valid := true, addr := 0x2000#64, sizeBytes := 8 } }
    let st : SystemState := { pe := peBefore }
    let inst := LoadStoreInst.stxp true true 31#5 2#5 3#5 1#5
    ∃ peAfter,
      execLoadStore (systemMemBus st) inst peBefore = Except.ok peAfter ∧
      readGpr64 peAfter 31#5 = 0#64 ∧
      (syncStoreToCaches st peBefore peAfter inst).storeBuf 0 = [] ∧
      (syncStoreToCaches st peBefore peAfter inst).dcache 0 0x2000#64 = none := by
  dsimp only
  refine ⟨_, rfl, by decide, by decide, by decide⟩

theorem syncStoreToCaches_cas_mismatch_preserves_caches :
    let mem0 := MemMap.empty.writeLe64 0x2000#64 0x1234#64
    let pe0 := { ArchState.init with mem := mem0 }
    let peBefore := writeGpr64 (writeGpr64 (writeGpr64 pe0 1#5 0x2000#64) 2#5 0x9999#64) 3#5 0xabcd#64
    let st : SystemState := { pe := peBefore }
    let inst := LoadStoreInst.cas .acqrel .x64 2#5 3#5 1#5
    ∃ peAfter,
      execLoadStore (systemMemBus st) inst peBefore = Except.ok peAfter ∧
      readGpr64 peAfter 2#5 = 0x1234#64 ∧
      (syncStoreToCaches st peBefore peAfter inst).storeBuf 0 = [] ∧
      (syncStoreToCaches st peBefore peAfter inst).dcache 0 0x2000#64 = none := by
  dsimp only
  refine ⟨_, rfl, by decide, by decide, by decide⟩

theorem syncStoreToCaches_cas_match_updates_caches :
    let mem0 := MemMap.empty.writeLe64 0x2000#64 0x1234#64
    let pe0 := { ArchState.init with mem := mem0 }
    let peBefore := writeGpr64 (writeGpr64 (writeGpr64 pe0 1#5 0x2000#64) 2#5 0x1234#64) 3#5 0xabcd#64
    let st : SystemState := { pe := peBefore }
    let inst := LoadStoreInst.cas .acqrel .x64 2#5 3#5 1#5
    ∃ peAfter,
      execLoadStore (systemMemBus st) inst peBefore = Except.ok peAfter ∧
      peAfter.mem.readLe64 0x2000#64 = 0xabcd#64 ∧
      (syncStoreToCaches st peBefore peAfter inst).dcache 0 0x2000#64 = some (0xcd#8, true) := by
  dsimp only
  refine ⟨_, rfl, by decide, by decide⟩

theorem syncStoreToCaches_casp_mismatch_preserves_caches :
    let mem0 := (MemMap.empty.writeLe64 0x2000#64 0x1111#64).writeLe64 0x2008#64 0x2222#64
    let pe0 := { ArchState.init with mem := mem0 }
    let peBefore :=
      writeGpr64
        (writeGpr64
          (writeGpr64
            (writeGpr64 (writeGpr64 pe0 1#5 0x2000#64) 2#5 0x1111#64)
            3#5 0x9999#64)
          4#5 0xaaaa#64)
        5#5 0xbbbb#64
    let st : SystemState := { pe := peBefore }
    let inst := LoadStoreInst.casp .acqrel true 2#5 4#5 1#5
    ∃ peAfter,
      execLoadStore (systemMemBus st) inst peBefore = Except.ok peAfter ∧
      readGpr64 peAfter 2#5 = 0x1111#64 ∧
      readGpr64 peAfter 3#5 = 0x2222#64 ∧
      (syncStoreToCaches st peBefore peAfter inst).storeBuf 0 = [] ∧
      (syncStoreToCaches st peBefore peAfter inst).dcache 0 0x2000#64 = none := by
  dsimp only
  refine ⟨_, rfl, by decide, by decide, by decide, by decide⟩

theorem dc_zva_zeroes_both_cache_and_mem :
    let mem0 := (MemMap.empty.writeByte 0x2000#64 0xde#8).writeByte 0x203f#64 0xad#8
    let c0 := cpuWrite (cpuWrite LineState.empty 0 0x2000#64 0xde#8) 0 0x203f#64 0xad#8
    let st0 : SystemState := { pe := { ArchState.init with mem := mem0 }, caches := c0 }
    let st1 := applySysEvent st0 (.dcOp 3#3 4#4 1#3 0x2018#64)
    cpuRead st1.caches 0 0x2000#64 = 0#8 ∧
    cpuRead st1.caches 0 0x2018#64 = 0#8 ∧
    cpuRead st1.caches 0 0x203f#64 = 0#8 ∧
    st1.pe.mem.readByte 0x2000#64 = 0#8 ∧
    st1.pe.mem.readByte 0x2018#64 = 0#8 ∧
    st1.pe.mem.readByte 0x203f#64 = 0#8 := by
  decide

theorem dc_zva_translation_fault_leaves_state_unchanged :
    let mem0 := MemMap.empty.writeByte 0x2000#64 0xde#8
    let c0 := cpuWrite LineState.empty 0 0x2000#64 0xde#8
    let st0 : SystemState :=
      { pe := { ArchState.init with mem := mem0 }
        vmsaCfg := { mmuEnabled := true }
        caches := c0 }
    let st1 := applySysEvent st0 (.dcOp 3#3 4#4 1#3 0x2000#64)
    cpuRead st1.caches 0 0x2000#64 = 0xde#8 ∧
    st1.pe.mem.readByte 0x2000#64 = 0xde#8 := by
  decide

theorem systemMemBus_read_useCacheReads_store_to_load_coherence :
    let pe0 := writeGpr64 (writeGpr64 ArchState.init 0#5 0x0102030405060708#64) 1#5 0x2000#64
    let stCached : SystemState :=
      { pe := pe0, vmsaCfg := { useCacheReads := true }, caches := LineState.empty }
    let stAfterStr := stepPe (stCached.withCodeWord 0#64 0xf9000020#32)
    let stStaleMem : SystemState :=
      { stAfterStr with pe := { stAfterStr.pe with mem := MemMap.empty } }
    let stFlat : SystemState :=
      { stStaleMem with vmsaCfg := { useCacheReads := false } }
    (systemMemBus stStaleMem).read stStaleMem.pe 0x2000#64 8 false false =
      Except.ok (0x0102030405060708#128, stStaleMem.pe) ∧
    (systemMemBus stFlat).read stFlat.pe 0x2000#64 8 false false =
      Except.ok (0#128, stFlat.pe) := by
  have hread : ∀ (st : SystemState) (p : ArchState),
      isMmuActive st p = false →
      st.vmsaCfg.isDevice 0x2000#64 = false →
      st.vmsaCfg.isUserPage 0x2000#64 = false →
      (systemMemBus st).read p 0x2000#64 8 false false =
        Except.ok (if st.vmsaCfg.useCacheReads then readCacheLe st.caches st.vmsaCfg.coreId 0x2000#64 8
                   else readMemLe p.mem 0x2000#64 8, p) := by
    intro st p hm hd hu
    have htr := translateVa_of_no_mmu st p 0x2000#64 .read false hm
    simp [systemMemBus, hm, htr, hd, hu, isDeviceAttr, show isAligned 0x2000#64 8 = true by decide]
  constructor
  · rw [hread _ _ (by decide) rfl rfl]
    refine congrArg Except.ok (Prod.ext ?_ rfl)
    decide
  · rw [hread _ _ (by decide) rfl rfl]
    refine congrArg Except.ok (Prod.ext ?_ rfl)
    decide

theorem systemMemBus_read_useCacheReads_dma_dcCivac_visibility :
    let c0 : LineState :=
      { LineState.empty with
        dram := fun a => if a == 0x2000#64 then 0x11#8 else 0#8
        dcache := fun c a => if c == 0 && a == 0x2000#64 then some (0x11#8, false) else none }
    let cDma := dmaWriteDram c0 0x2000#64 0x99#8
    let pe0 := writeGpr64 ArchState.init 1#5 0x2000#64
    let stBefore : SystemState :=
      ({ pe := pe0, vmsaCfg := { useCacheReads := true }, caches := cDma } : SystemState)
        |>.withCodeWord 0#64 0xf9400020#32
    let stAfterInv := applySysEvent stBefore (.dcOp 3#3 14#4 1#3 0x2000#64)
    let peBeforeLdr := stepPe stBefore
    let peAfterInv := stepPe stAfterInv
    readGpr64 peBeforeLdr.pe 0#5 = 0x11#64 ∧
    readGpr64 peAfterInv.pe 0#5 = 0x99#64 := by
  decide

theorem stepPe_tlbi_rvae1is_x5 :
    let eMatch : TlbEntry :=
      { valid := true, vmid := 0#16, asid := 7#16, global := false, isLastLevel := true,
        vaBase := 0x2000#64, sizeBytes := 4096, paBase := 0x80000#64,
        ap := 0b01#2, uxn := false, pxn := false, attr := .normalWB, el := .el1 }
    let eGlobal : TlbEntry := { eMatch with global := true, paBase := 0x81000#64 }
    let eOutOfRange : TlbEntry := { eMatch with vaBase := 0x8000#64, paBase := 0x82000#64 }
    let rangeVal : BitVec 64 :=
      (7#64 <<< 48) ||| (1#64 <<< 46) ||| (0#64 <<< 44) ||| (0#64 <<< 39) ||| 2#64
    let pe0 := writeGpr64 ArchState.init 5#5 rangeVal
    let st0 : SystemState :=
      ({ pe := pe0, tlb := { entries := [eMatch, eGlobal, eOutOfRange], conflictFault := false } } :
        SystemState).withCodeWord 0#64 0xd5088225#32
    (stepPe st0).tlb.entries = [eGlobal, eOutOfRange] := by
  decide

theorem applySysEvent_tlbi_el2_el3_and_range_witness :
    let eEl1 : TlbEntry :=
      { valid := true, vmid := 0#16, asid := 5#16, global := false, isLastLevel := true,
        vaBase := 0x2000#64, sizeBytes := 4096, paBase := 0x80000#64,
        ap := 0b01#2, uxn := false, pxn := false, attr := .normalWB, el := .el1 }
    let eEl1Glob : TlbEntry := { eEl1 with global := true, paBase := 0x81000#64 }
    let eEl1OtherVmid : TlbEntry := { eEl1 with vmid := 2#16, paBase := 0x82000#64 }
    let eEl2 : TlbEntry := { eEl1 with vaBase := 0x4000#64, paBase := 0x83000#64, el := .el2 }
    let eEl3 : TlbEntry := { eEl1 with vaBase := 0x5000#64, paBase := 0x84000#64, el := .el3 }
    let st0 : SystemState :=
      { pe := ArchState.init
        tlb := { entries := [eEl1, eEl1Glob, eEl1OtherVmid, eEl2, eEl3], conflictFault := false } }
    let rVal : BitVec 64 := (5#64 <<< 48) ||| (1#64 <<< 46) ||| 2#64
    (applySysEvent st0 (.tlbiOp 0#3 2#4 3#3 rVal)).tlb.entries = [eEl1OtherVmid, eEl2, eEl3] ∧
    (applySysEvent st0 (.tlbiOp 0#3 2#4 5#3 rVal)).tlb.entries = [eEl1Glob, eEl1OtherVmid, eEl2, eEl3] ∧
    (applySysEvent st0 (.tlbiOp 4#3 3#4 0#3 0#64)).tlb.entries = [eEl1, eEl1Glob, eEl1OtherVmid, eEl3] ∧
    (applySysEvent st0 (.tlbiOp 4#3 3#4 1#3 4#64)).tlb.entries = [eEl1, eEl1Glob, eEl1OtherVmid, eEl3] ∧
    (applySysEvent st0 (.tlbiOp 4#3 3#4 4#3 0#64)).tlb.entries = [eEl2, eEl3] ∧
    (applySysEvent st0 (.tlbiOp 4#3 3#4 6#3 0#64)).tlb.entries = [eEl1OtherVmid, eEl2, eEl3] ∧
    (applySysEvent st0 (.tlbiOp 6#3 3#4 0#3 0#64)).tlb.entries = [eEl1, eEl1Glob, eEl1OtherVmid, eEl2] ∧
    (applySysEvent st0 (.tlbiOp 6#3 3#4 1#3 5#64)).tlb.entries = [eEl1, eEl1Glob, eEl1OtherVmid, eEl2] := by
  decide

theorem tlbLookup_isolates_el :
    let eEl2 : TlbEntry :=
      { valid := true, vmid := 0#16, asid := 1#16, global := true, isLastLevel := true,
        vaBase := 0x4000#64, sizeBytes := 4096, paBase := 0x80000#64,
        ap := 0b01#2, uxn := false, pxn := false, attr := .normalWB, el := .el2 }
    let eEl3 : TlbEntry := { eEl2 with vaBase := 0x5000#64, paBase := 0x81000#64, el := .el3 }
    let tlb : TlbState := { entries := [eEl2, eEl3], conflictFault := false }
    tlbLookup tlb 0#16 1#16 0x4000#64 .el0 = none ∧
    tlbLookup tlb 0#16 1#16 0x4000#64 .el1 = none ∧
    tlbLookup tlb 0#16 1#16 0x4000#64 .el2 = some eEl2 ∧
    tlbLookup tlb 0#16 1#16 0x5000#64 .el1 = none ∧
    tlbLookup tlb 0#16 1#16 0x5000#64 .el3 = some eEl3 := by
  decide

private def crossPageTlb : TlbState :=
  let e0 : TlbEntry :=
    { valid := true, vmid := 0#16, asid := 0#16, global := true, isLastLevel := true,
      vaBase := 0x2000#64, sizeBytes := 4096, paBase := 0x80000#64,
      ap := 0b01#2, uxn := false, pxn := false, attr := .normalWB, el := .el1 }
  let e1 : TlbEntry := { e0 with vaBase := 0x3000#64, paBase := 0x90000#64 }
  { entries := [e0, e1], conflictFault := false }

private def crossPagePe : ArchState :=
  let p0 := writeSysReg ArchState.init SysRegId.TCR_EL1 (16#64 ||| (16#64 <<< 16) ||| (2#64 <<< 30))
  let p1 := writeGpr64 p0 1#5 0x2ff8#64
  let p2 := writeGpr64 p1 2#5 0x1111#64
  writeGpr64 p2 3#5 0x2222#64

theorem syncStoreToCaches_cross_page_stp_coherent :
    let st : SystemState :=
      { pe := crossPagePe
        vmsaCfg := { mmuEnabled := true, useCacheReads := true }
        tlb := crossPageTlb }
    let inst := LoadStoreInst.stp .x64 2#5 3#5 1#5 (.signedOffset 0#7)
    ∃ peAfter,
      execLoadStore (systemMemBus st) inst crossPagePe = Except.ok peAfter ∧
      let c := syncStoreToCaches st crossPagePe peAfter inst
      readCacheLe c 0 0x80ff8#64 8 = 0x1111#128 ∧
      readCacheLe c 0 0x81000#64 8 = 0#128 ∧
      readCacheLe c 0 0x90000#64 8 = 0x2222#128 := by
  dsimp only
  refine ⟨_, rfl, by decide, by decide, by decide⟩

theorem syncStoreToCaches_cross_page_stxp_unaligned_faults :
    let pe0 := { crossPagePe with excl := { valid := true, addr := 0x2ff8#64, sizeBytes := 16 } }
    let st : SystemState :=
      { pe := pe0
        vmsaCfg := { mmuEnabled := true, useCacheReads := true }
        tlb := crossPageTlb }
    let inst := LoadStoreInst.stxp true true 31#5 2#5 3#5 1#5
    (match execLoadStore (systemMemBus st) inst pe0 with
    | Except.error f => f.ec == .ecDabtSame && f.iss == 0x61#25
    | Except.ok _ => false) = true := by
  decide

theorem syncStoreToCaches_cross_page_casp_unaligned_faults :
    let mem0 := (MemMap.empty.writeLe64 0x80ff8#64 0x1111#64).writeLe64 0x90000#64 0x2222#64
    let p0 := { crossPagePe with mem := mem0 }
    let p1 := writeGpr64 (writeGpr64 p0 4#5 0xaaaa#64) 5#5 0xbbbb#64
    let st : SystemState :=
      { pe := p1
        vmsaCfg := { mmuEnabled := true, useCacheReads := false }
        tlb := crossPageTlb }
    let inst := LoadStoreInst.casp .acqrel true 2#5 4#5 1#5
    (match execLoadStore (systemMemBus st) inst p1 with
    | Except.error f => f.ec == .ecDabtSame && f.iss == 0x61#25
    | Except.ok _ => false) = true := by
  decide

theorem syncStoreToCaches_aligned_stxp_and_casp_coherent :
    let p0 := writeGpr64 crossPagePe 1#5 0x2ff0#64
    let peStxp := { p0 with excl := { valid := true, addr := 0x2ff0#64, sizeBytes := 16 } }
    let stStxp : SystemState :=
      { pe := peStxp
        vmsaCfg := { mmuEnabled := true, useCacheReads := true }
        tlb := crossPageTlb }
    let instStxp := LoadStoreInst.stxp true true 31#5 2#5 3#5 1#5
    let mem0 := (MemMap.empty.writeLe64 0x80ff0#64 0x1111#64).writeLe64 0x80ff8#64 0x2222#64
    let pCasp := writeGpr64 (writeGpr64 { p0 with mem := mem0 } 4#5 0xaaaa#64) 5#5 0xbbbb#64
    let stCasp : SystemState :=
      { pe := pCasp
        vmsaCfg := { mmuEnabled := true, useCacheReads := false }
        tlb := crossPageTlb }
    let instCasp := LoadStoreInst.casp .acqrel true 2#5 4#5 1#5
    (match execLoadStore (systemMemBus stStxp) instStxp peStxp with
     | Except.ok peAfter =>
       let c := syncStoreToCaches stStxp peStxp peAfter instStxp
       readCacheLe c 0 0x80ff0#64 8 == 0x1111#128 && readCacheLe c 0 0x80ff8#64 8 == 0x2222#128
     | Except.error _ => false) = true ∧
    (match execLoadStore (systemMemBus stCasp) instCasp pCasp with
     | Except.ok peAfter =>
       let c := syncStoreToCaches stCasp pCasp peAfter instCasp
       readCacheLe c 0 0x80ff0#64 8 == 0xaaaa#128 && readCacheLe c 0 0x80ff8#64 8 == 0xbbbb#128
     | Except.error _ => false) = true := by
  decide

theorem stepPe_dc_zva_permission_fault_traps :
    let eCode : TlbEntry :=
      { valid := true, vmid := 0#16, asid := 0#16, global := true, isLastLevel := true,
        vaBase := 0#64, sizeBytes := 4096, paBase := 0#64,
        ap := 0b10#2, uxn := false, pxn := false, attr := .normalWB, el := .el1 }
    let eRo : TlbEntry := { eCode with vaBase := 0x2000#64, paBase := 0x2000#64, ap := 0b10#2 }
    let p0 := writeSysReg ArchState.init SysRegId.TCR_EL1 (16#64 ||| (16#64 <<< 16) ||| (2#64 <<< 30))
    let p1 := writeGpr64 { p0 with mem := MemMap.empty.writeByte 0x2000#64 0xaa#8 } 0#5 0x2000#64
    let c0 := cpuWrite LineState.empty 0 0x2000#64 0xaa#8
    let st0 : SystemState :=
      ({ pe := p1
         vmsaCfg := { mmuEnabled := true }
         tlb := { entries := [eCode, eRo], conflictFault := false }
         caches := c0 } : SystemState).withCodeWord 0#64 0xd50b7420#32
    let st1 := stepPe st0
    readSysReg st1.pe SysRegId.ELR_EL1 = 0#64 ∧
    readSysReg st1.pe SysRegId.FAR_EL1 = 0x2000#64 ∧
    BitVec.extractLsb' 26 6 (readSysReg st1.pe SysRegId.ESR_EL1) = ExceptionClass.ecDabtSame.toBits ∧
    cpuRead st1.caches 0 0x2000#64 = 0xaa#8 ∧
    st1.pe.mem.readByte 0x2000#64 = 0xaa#8 := by
  decide

theorem stepPe_dc_zva_device_alignment_fault :
    let p0 := writeGpr64 { ArchState.init with mem := MemMap.empty.writeByte 0x2000#64 0xbb#8 } 0#5 0x2000#64
    let c0 := cpuWrite LineState.empty 0 0x2000#64 0xbb#8
    let st0 : SystemState :=
      ({ pe := p0
         vmsaCfg := { mmuEnabled := false, isDevice := fun a => a == 0x2000#64 }
         caches := c0 } : SystemState).withCodeWord 0#64 0xd50b7420#32
    let st1 := stepPe st0
    readSysReg st1.pe SysRegId.ELR_EL1 = 0#64 ∧
    readSysReg st1.pe SysRegId.FAR_EL1 = 0x2000#64 ∧
    BitVec.extractLsb' 0 6 (readSysReg st1.pe SysRegId.ESR_EL1) = 0x21#6 ∧
    cpuRead st1.caches 0 0x2000#64 = 0xbb#8 ∧
    st1.pe.mem.readByte 0x2000#64 = 0xbb#8 := by
  decide

theorem applySysEvent_rvaale1is_vale2is_vale3is_os_witness :
    let eEl1Last : TlbEntry :=
      { valid := true, vmid := 0#16, asid := 5#16, global := true, isLastLevel := true,
        vaBase := 0x2000#64, sizeBytes := 4096, paBase := 0x80000#64,
        ap := 0b01#2, uxn := false, pxn := false, attr := .normalWB, el := .el1 }
    let eEl1NonLast : TlbEntry := { eEl1Last with isLastLevel := false, paBase := 0x81000#64 }
    let eEl2Last : TlbEntry := { eEl1Last with vaBase := 0x4000#64, paBase := 0x82000#64, el := .el2 }
    let eEl2NonLast : TlbEntry := { eEl2Last with isLastLevel := false, paBase := 0x83000#64 }
    let eEl3Last : TlbEntry := { eEl1Last with vaBase := 0x5000#64, paBase := 0x84000#64, el := .el3 }
    let eEl3NonLast : TlbEntry := { eEl3Last with isLastLevel := false, paBase := 0x85000#64 }
    let st0 : SystemState :=
      { pe := ArchState.init
        tlb := { entries := [eEl1Last, eEl1NonLast, eEl2Last, eEl2NonLast, eEl3Last, eEl3NonLast]
                 conflictFault := false } }
    let rVal : BitVec 64 := (1#64 <<< 46) ||| 2#64
    (applySysEvent st0 (.tlbiOp 0#3 2#4 7#3 rVal)).tlb.entries =
      [eEl1NonLast, eEl2Last, eEl2NonLast, eEl3Last, eEl3NonLast] ∧
    (applySysEvent st0 (.tlbiOp 0#3 3#4 7#3 2#64)).tlb.entries =
      [eEl1NonLast, eEl2Last, eEl2NonLast, eEl3Last, eEl3NonLast] ∧
    (applySysEvent st0 (.tlbiOp 0#3 1#4 0#3 0#64)).tlb.entries =
      [eEl2Last, eEl2NonLast, eEl3Last, eEl3NonLast] ∧
    (applySysEvent st0 (.tlbiOp 4#3 3#4 5#3 4#64)).tlb.entries =
      [eEl1Last, eEl1NonLast, eEl2NonLast, eEl3Last, eEl3NonLast] ∧
    (applySysEvent st0 (.tlbiOp 6#3 3#4 5#3 5#64)).tlb.entries =
      [eEl1Last, eEl1NonLast, eEl2Last, eEl2NonLast, eEl3NonLast] := by
  decide

end Arm64

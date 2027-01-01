import A64Run.Why

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run.Plan

open A64 A64Run

def baseUse : AddrMode → List Nat
  | .unsignedOff b _ => [b.toNat]
  | .unscaledOff b _ => [b.toNat]
  | .preIdx b _ => [b.toNat]
  | .postIdx b _ => [b.toNat]
  | .regOff b i _ _ => [b.toNat, i.toNat]

def baseUseP : PairAddrMode → List Nat
  | .off b _ => [b.toNat]
  | .preIdx b _ => [b.toNat]
  | .postIdx b _ => [b.toNat]

def flagsReg : Nat := 40

def useDefA : Atom → List Nat × List Nat
  | .ld _ rt rn => ([rn.toNat], [rt.toNat])
  | .st _ rt rn => ([rt.toNat, rn.toNat], [])
  | .stx _ rs rt rn => ([rt.toNat, rn.toNat], [rs.toNat])
  | .rmw _ _ rs rt rn => ([rs.toNat, rn.toNat], [rt.toNat])
  | .cas _ rs rt rn => ([rs.toNat, rt.toNat, rn.toNat], [rs.toNat])

def useDef : Instr → List Nat × List Nat
  | .movWide .movk _ rd _ _ => ([rd.toNat], [rd.toNat])
  | .movWide _ _ rd _ _ => ([], [rd.toNat])
  | .addSubImm op _ rd rn _ _ => ([rn.toNat], rd.toNat :: if op.setsFlags then [flagsReg] else [])
  | .addSubReg op _ rd rn rm _ _ => ([rn.toNat, rm.toNat], rd.toNat :: if op.setsFlags then [flagsReg] else [])
  | .addSubExt op _ rd rn rm _ _ => ([rn.toNat, rm.toNat], rd.toNat :: if op.setsFlags then [flagsReg] else [])
  | .logicImm op _ rd rn _ _ _ => ([rn.toNat], rd.toNat :: if op.setsFlags then [flagsReg] else [])
  | .logicReg op _ rd rn rm _ _ => ([rn.toNat, rm.toNat], rd.toNat :: if op.setsFlags then [flagsReg] else [])
  | .bitfield .bfm _ rd rn _ _ _ => ([rn.toNat, rd.toNat], [rd.toNat])
  | .bitfield _ _ rd rn _ _ _ => ([rn.toNat], [rd.toNat])
  | .extr _ rd rn rm _ _ => ([rn.toNat, rm.toNat], [rd.toNat])
  | .shiftReg _ _ rd rn rm => ([rn.toNat, rm.toNat], [rd.toNat])
  | .madd _ rd rn rm ra => ([rn.toNat, rm.toNat, ra.toNat], [rd.toNat])
  | .msub _ rd rn rm ra => ([rn.toNat, rm.toNat, ra.toNat], [rd.toNat])
  | .smaddl rd rn rm ra => ([rn.toNat, rm.toNat, ra.toNat], [rd.toNat])
  | .smsubl rd rn rm ra => ([rn.toNat, rm.toNat, ra.toNat], [rd.toNat])
  | .umaddl rd rn rm ra => ([rn.toNat, rm.toNat, ra.toNat], [rd.toNat])
  | .umsubl rd rn rm ra => ([rn.toNat, rm.toNat, ra.toNat], [rd.toNat])
  | .smulh rd rn rm => ([rn.toNat, rm.toNat], [rd.toNat])
  | .umulh rd rn rm => ([rn.toNat, rm.toNat], [rd.toNat])
  | .udiv _ rd rn rm => ([rn.toNat, rm.toNat], [rd.toNat])
  | .sdiv _ rd rn rm => ([rn.toNat, rm.toNat], [rd.toNat])
  | .bitOp _ _ rd rn => ([rn.toNat], [rd.toNat])
  | .condSel _ _ rd rn rm _ => ([rn.toNat, rm.toNat, flagsReg], [rd.toNat])
  | .condCmpReg _ _ rn rm _ _ => ([rn.toNat, rm.toNat, flagsReg], [flagsReg])
  | .condCmpImm _ _ rn _ _ _ => ([rn.toNat, flagsReg], [flagsReg])
  | .bCond _ _ => ([flagsReg], [])
  | .cbz _ rt _ => ([rt.toNat], [])
  | .cbnz _ rt _ => ([rt.toNat], [])
  | .tbz rt _ _ => ([rt.toNat], [])
  | .tbnz rt _ _ => ([rt.toNat], [])
  | .ret _ => ([0], [])
  | .br rn => ([rn.toNat], [])
  | .adr rd _ => ([], [rd.toNat])
  | .ldr _ rt a => (baseUse a, [rt.toNat])
  | .ldrs _ _ rt a => (baseUse a, [rt.toNat])
  | .str _ rt a => (rt.toNat :: baseUse a, [])
  | .ldp _ a b m => (baseUseP m, [a.toNat, b.toNat])
  | .stp _ a b m => (a.toNat :: b.toNat :: baseUseP m, [])
  | i => ((atomOf i).map useDefA).getD ([], [])

def useDefF : Arm64.SimdFpInst → List Nat × List Nat
  | .fcmp _ n m z _ => (if z then [vkey n] else [vkey n, vkey m], [flagsReg])
  | .fccmp _ n m _ _ _ => ([vkey n, vkey m, flagsReg], [flagsReg])
  | .fcsel _ d n m _ => ([vkey n, vkey m, flagsReg], [vkey d])
  | .fabs _ d n => ([vkey n], [vkey d])
  | .fneg _ d n => ([vkey n], [vkey d])
  | .fmovReg _ d n => ([vkey n], [vkey d])
  | .fmovImm _ d _ => ([], [vkey d])
  | .fmovGpr .xFromD d n => ([vkey n], [d.toNat])
  | .fmovGpr .wFromS d n => ([vkey n], [d.toNat])
  | .fmovGpr .dFromX d n => ([n.toNat], [vkey d])
  | .fmovGpr .sFromW d n => ([n.toNat], [vkey d])
  | .fadd _ d n m => ([vkey n, vkey m], [vkey d])
  | .fsub _ d n m => ([vkey n, vkey m], [vkey d])
  | .fmul _ d n m => ([vkey n, vkey m], [vkey d])
  | .fdiv _ d n m => ([vkey n, vkey m], [vkey d])
  | .fnmul _ d n m => ([vkey n, vkey m], [vkey d])
  | .fmadd _ d n m a => ([vkey n, vkey m, vkey a], [vkey d])
  | .scvtf _ _ d n => ([n.toNat], [vkey d])
  | .ucvtf _ _ d n => ([n.toNat], [vkey d])
  | .fcvtzs _ _ d n => ([vkey n], [d.toNat])
  | .fcvtzu _ _ d n => ([vkey n], [d.toNat])
  | _ => ([], [])

def useDefD : DM → List Nat × List Nat
  | .str r a => (vkey r :: baseUse a, [])
  | .ldr r a => (baseUse a, [vkey r])
  | .stp r1 r2 a => (vkey r1 :: vkey r2 :: baseUseP a, [])
  | .ldp r1 r2 a => (baseUseP a, [vkey r1, vkey r2])

def useVA : VAddr → List Nat
  | .imm b _ | .pre b _ | .post b _ => [b.toNat]
  | .reg b i _ _ => [b.toNat, i.toNat]

def useDefV (m : VM) : List Nat × List Nat :=
  let rs := (m.cs.map fun c => vkey c.r).eraseDups
  if m.st then (rs ++ useVA m.addr, []) else (useVA m.addr, rs)

def asIntV (m : VM) : Option Instr :=
  match m.addr with
  | .pre b off | .post b off =>
    if b = 31#5 then
      some (if off.toInt < 0 then .addSubImm .sub .x 31 31 (BitVec.ofInt 12 (-off.toInt)) false else .addSubImm .add .x 31 31 (BitVec.ofInt 12 off.toInt) false)
    else none
  | .reg b i _ _ => some (.ldr .x 0 (.regOff b i .uxtx false))
  | _ => none

def dstKeys : Arm64.Dst → List Nat
  | .none => []
  | .vec r => [vkey r]
  | .gpr r _ => [r.toNat]
  | .flags => [flagsReg]
  | .both r _ => [r.toNat, flagsReg]

def effKeys (w : BitVec 32) : List Nat := ((effOf w).map dstKeys).getD []

def shadow (r : Reg) : Reg := if 8 ≤ r.toNat ∧ r.toNat < 16 then BitVec.ofNat 5 (r.toNat + 11) else 0#5

def asInt : DM → Instr
  | .str r a => .str .x (shadow r) a
  | .ldr r a => .ldr .x (shadow r) a
  | .stp r1 r2 a => .stp .x (shadow r1) (shadow r2) a
  | .ldp r1 r2 a => .ldp .x (shadow r1) (shadow r2) a

structure Node where
  slot : Slot
  instr : Option Instr
  succ : List Nat
  use : List Nat
  dfn : List Nat

instance : Inhabited Slot := ⟨.word 0#32⟩
instance : Inhabited Node := ⟨⟨default, none, [], [], []⟩⟩
instance : Inhabited Sig := ⟨{ args := [], ret := .x, depth := 0, keep := [], exact := true }⟩
instance : Inhabited Fn := ⟨⟨[], default, 0, 0, [], [], [], [], [], [], []⟩⟩
instance : Inhabited Head := ⟨⟨0, [], ⟨0, [], .junk, 0, []⟩⟩⟩

def node (callees : List Callee) (len : Nat) (fret : Bool) (pc : Nat) (sl : Slot) : Node :=
  match sl with
  | .call g =>
    let c := callees[g]?
    let args := (c.map fun c => (List.range c.sig.args.length).map c.sig.key).getD []
    let keep := (c.map fun c => c.sig.keep).getD []
    ⟨sl, none, [pc + 1], args, (flagsReg :: (List.range 31).filter fun r => !keep.contains r || r == 30) ++ ((List.range 32).map (64 + ·)).filter fun r => !keep.contains r⟩
  | .tail g =>
    let c := callees[g]?
    let keep := (c.map fun c => c.sig.keep).getD []
    ⟨sl, none, [], 30 :: (c.map fun c => (List.range c.sig.args.length).map c.sig.key).getD [],
      (List.range 30 ++ (List.range 32).map (64 + ·)).filter fun r => !keep.contains r⟩
  | .page rd _ => ⟨sl, none, [pc + 1].filter (· < len), [], [rd.toNat]⟩
  | .loadD rt rn _ | .loadQ rt rn _ => ⟨sl, none, [pc + 1].filter (· < len), [rn.toNat], [vkey rt]⟩
  | .addLo rd rn _ => ⟨sl, none, [pc + 1].filter (· < len), [rn.toNat], [rd.toNat]⟩
  | .adrAt rd _ => ⟨sl, none, [pc + 1].filter (· < len), [], [rd.toNat]⟩
  | .gotLo rt rn _ _ => ⟨sl, none, [pc + 1].filter (· < len), [rn.toNat], [rt.toNat]⟩
  | .tabLo rd rn _ _ _ _ => ⟨sl, none, [pc + 1].filter (· < len), [rn.toNat], [rd.toNat]⟩
  | .tls _ rd rn _ => ⟨sl, none, [pc + 1].filter (· < len), [rn.toNat], [rd.toNat]⟩
  | .memLo op rt rn _ =>
    match op with
    | .ldr .. => ⟨sl, none, [pc + 1].filter (· < len), [rn.toNat], [rt.toNat]⟩
    | .str .. => ⟨sl, none, [pc + 1].filter (· < len), [rt.toNat, rn.toNat], []⟩
    | .fldr => ⟨sl, none, [pc + 1].filter (· < len), [rn.toNat], [vkey rt]⟩
    | .fstr => ⟨sl, none, [pc + 1].filter (· < len), [vkey rt, rn.toNat], []⟩
  | .litAt op rt _ =>
    match op with
    | .fldr => ⟨sl, none, [pc + 1].filter (· < len), [], [vkey rt]⟩
    | _ => ⟨sl, none, [pc + 1].filter (· < len), [], [rt.toNat]⟩
  | .word w =>
    match decode w with
    | none => if let some d := decodeDM w then ⟨sl, some (asInt d), [pc + 1].filter (· < len), (useDefD d).1, (useDefD d).2⟩ else
      match decodeV w with
      | none =>
        match decodeFp w with
        | none => match relaxed w with
          | some a => ⟨sl, none, [pc + 1].filter (· < len), (useDefA a).1, (useDefA a).2 ++ effKeys w⟩
          | none => match fanOf w with
            | some d => ⟨sl, asIntV d.vm, [pc + 1].filter (· < len), (useDefV d.vm).1, (useDefV d.vm).2 ++ effKeys w⟩
            | none => ⟨sl, none, if (effOf w).isSome then [pc + 1].filter (· < len) else [], [], effKeys w⟩
        | some i => ⟨sl, none, [pc + 1].filter (· < len), (useDefF i).1, (useDefF i).2 ++ effKeys w⟩
      | some (.imm rd _) => ⟨sl, none, [pc + 1].filter (· < len), [], [vkey rd]⟩
      | some (.mem m) => ⟨sl, asIntV m, [pc + 1].filter (· < len), (useDefV m).1, (useDefV m).2⟩
      | some (.st rs _ rn _) => ⟨sl, none, [pc + 1].filter (· < len), rn.toNat :: rs.map vkey, []⟩
      | some (.fold _ rd rn) => ⟨sl, none, [pc + 1].filter (· < len), [vkey rn], [vkey rd]⟩
      | some (.dup4 rd rn) | some (.fix rd rn _) => ⟨sl, none, [pc + 1].filter (· < len), [rn.toNat], [vkey rd]⟩
      | some (.pair _ rd rn rm) | some (.mask _ rd rn rm) => ⟨sl, none, [pc + 1].filter (· < len), [vkey rn, vkey rm], [vkey rd]⟩
      | some (.ldq rt rn _) => ⟨sl, none, [pc + 1].filter (· < len), [rn.toNat], [vkey rt]⟩
    | some i =>
      let (u, d) := match i with
        | .ret _ => (if fret then [64] else [0], [])
        | _ => useDef i
      let tgt (x : BitVec 64) := (targetI len pc x).toList
      let succ := match i with
        | .ret _ | .br _ => []
        | .b imm => tgt (imm.signExtend 64 <<< 2)
        | .bCond _ imm => (pc + 1) :: tgt (imm.signExtend 64 <<< 2)
        | .cbz _ _ imm => (pc + 1) :: tgt (imm.signExtend 64 <<< 2)
        | .cbnz _ _ imm => (pc + 1) :: tgt (imm.signExtend 64 <<< 2)
        | .tbz _ _ imm => (pc + 1) :: tgt (imm.signExtend 64 <<< 2)
        | .tbnz _ _ imm => (pc + 1) :: tgt (imm.signExtend 64 <<< 2)
        | _ => [pc + 1]
      ⟨sl, some i, succ.filter (· < len), u, d ++ effKeys w⟩

def instrAt (code : List Slot) (pc : Nat) : Option Instr :=
  match code[pc]? with
  | some (.word w) => decode w
  | _ => none

def back (code : List Slot) (pc : Nat) (f : Nat → Bool) : Option Nat := (List.range pc).reverse.find? f

def nearTab (code : List Slot) (pc : Nat) (b : Reg) : Option (Nat × MemWidth × Bool × List Nat) :=
  let at_ (i : Nat) := match code[i]? with
    | some (.tabLo rd _ _ mw rel ents) => if rd = b then some (i, mw, rel, ents) else none
    | _ => none
  (((List.range pc).reverse ++ (List.range code.length)).filterMap at_).head?

def runs : List Nat → List Nat
  | a :: b :: t => if a = b then runs (b :: t) else a :: runs (b :: t)
  | l => l

def targetsOf (code : List Slot) (pc : Nat) (rn : Reg) : List Nat :=
  let defs (r : Reg) (i : Nat) : Bool := match instrAt code i with
    | some j => (useDef j).2.contains r.toNat
    | none => match code[i]? with
      | some (.tabLo rd ..) | some (.page rd _) | some (.addLo rd ..) | some (.adrAt rd _) => rd = r
      | _ => false
  let last (p : Nat) (r : Reg) : Option Nat := back code p (defs r)
  let base (p : Nat) (r : Reg) : Option Nat :=
    (last p r).bind fun i => match instrAt code i with
      | some (.adr _ imm) => targetI code.length i (imm.signExtend 64)
      | some (.addSubImm .add .x _ x imm sh) =>
        (last i x).bind fun j => match instrAt code j with
          | some (.adr _ imm2) =>
            let off := if sh then imm.setWidth 64 <<< 12 else imm.setWidth 64
            targetI code.length j (imm2.signExtend 64 + off)
          | _ => none
      | _ => none
  let entries (p : Nat) (r : Reg) : Option (Nat × Tab × Bool × Width) :=
    (last p r).bind fun i => match instrAt code i with
      | some (.ldr mw _ (.regOff b ..)) => (nearTab code i b).map fun (j, m, rel, es) => (j, ⟨m, rel, es⟩, false, mw.toWidth)
      | some (.ldrs _ wd _ (.regOff b ..)) => (nearTab code i b).map fun (j, m, rel, es) => (j, ⟨m, rel, es⟩, true, wd)
      | _ => none
  let far (a : Nat) (t : Tab × Bool × Width) (f : BitVec 64 → BitVec 64) : List Nat :=
    (runs t.1.ents).filterMap fun e => targetI code.length a (f (entVal t.1.mw t.2.1 t.2.2 e))
  let straight (j : Nat) (t : Tab) : List Nat := (runs t.ents).filterMap fun e => targetI code.length j (BitVec.ofNat 64 e)
  ((last pc rn).map fun i => match instrAt code i with
    | some (.addSubReg _ _ _ a b sh k) =>
      match entries i a, entries i b with
      | some (j, t, _, _), none | none, some (j, t, _, _) =>
        if t.rel then straight j t
        else match base i a, base i b, entries i a, entries i b with
          | some x, _, _, some (_, y) => far x y fun d => applyShift .x sh d k.toNat
          | _, some x, some (_, y), _ => far x y id
          | _, _, _, _ => []
      | _, _ => []
    | some (.addSubExt _ _ _ a b ext k) =>
      match base i a, entries i b with
      | some x, some (_, y) => far x y fun d => applyExtend d ext k.toNat
      | _, _ => []
    | _ => []).getD []

def isTabLoad (code : List Slot) (pc : Nat) : Bool :=
  match instrAt code pc with
  | some (.ldr _ _ (.regOff b ..)) | some (.ldrs _ _ _ (.regOff b ..)) =>
    match back code pc fun i => match instrAt code i with
        | some j => (useDef j).2.contains b.toNat
        | none => match code[i]? with
          | some (.tabLo rd ..) | some (.page rd _) | some (.addLo rd ..) | some (.adrAt rd _) => rd = b
          | _ => false with
    | some i => match code[i]? with
      | some (.tabLo ..) => true
      | _ => false
    | none => (nearTab code pc b).isSome
  | _ => false

def aimed (code : List Slot) (ns : Array Node) : Array Node :=
  ns.mapIdx fun pc n => match n.instr with
    | some (.br rn) => { n with succ := targetsOf code pc rn }
    | _ => n

partial def reachFrom (ns : Array Node) (start : List Nat) (stop : Nat → Bool) : Array Bool := Id.run do
  let mut seen := Array.replicate ns.size false
  let mut work := start
  while !work.isEmpty do
    match work with
    | [] => break
    | pc :: t =>
      work := t
      if pc < ns.size && !seen[pc]! then
        seen := seen.set! pc true
        if !stop pc then work := ns[pc]!.succ ++ work
  return seen

partial def loopHeads (ns : Array Node) : List Nat := Id.run do
  let mut color : Array Nat := Array.replicate ns.size 0
  let mut heads : List Nat := []
  let mut stack : List (Nat × List Nat) := [(0, (ns[0]?.map (·.succ)).getD [])]
  color := color.set! 0 1
  while !stack.isEmpty do
    match stack with
    | [] => break
    | (pc, []) :: t =>
      color := color.set! pc 2
      stack := t
    | (pc, s :: ss) :: t =>
      stack := (pc, ss) :: t
      if color[s]! == 1 then
        if !heads.contains s then heads := s :: heads
      else if color[s]! == 0 then
        color := color.set! s 1
        stack := (s, ns[s]!.succ) :: stack
  return heads

partial def liveness (ns : Array Node) : Array (List Nat) := Id.run do
  let mut live : Array (List Nat) := Array.replicate ns.size []
  let mut changed := true
  while changed do
    changed := false
    for k in [0:ns.size] do
      let pc := ns.size - 1 - k
      let n := ns[pc]!
      let out := n.succ.foldl (fun acc s => acc ++ (live[s]!).filter fun r => !acc.contains r) []
      let inn := n.use.eraseDups ++ out.filter fun r => !n.dfn.contains r && !n.use.contains r
      if inn.length != (live[pc]!).length then
        live := live.set! pc inn
        changed := true
  return live

def spDelta : Instr → Int
  | .addSubImm .add .x 31 31 imm sh => if sh then imm.toNat * 4096 else imm.toNat
  | .addSubImm .sub .x 31 31 imm sh => -(if sh then (imm.toNat * 4096 : Int) else imm.toNat)
  | .stp .x _ _ (.preIdx 31 i) => i.toInt * 8
  | .stp .w _ _ (.preIdx 31 i) => i.toInt * 4
  | .ldp .x _ _ (.postIdx 31 i) => i.toInt * 8
  | .ldp .w _ _ (.postIdx 31 i) => i.toInt * 4
  | .str _ _ (.preIdx 31 i) => i.toInt
  | .ldr _ _ (.postIdx 31 i) => i.toInt
  | _ => 0

partial def spOffs (ns : Array Node) : Array Int := Id.run do
  let mut off : Array (Option Int) := Array.replicate ns.size none
  let mut work : List (Nat × Int) := [(0, 0)]
  while !work.isEmpty do
    match work with
    | [] => break
    | (pc, o) :: t =>
      work := t
      if pc < ns.size && off[pc]!.isNone then
        off := off.set! pc (some o)
        let o' := o + ((ns[pc]!.instr.map spDelta).getD 0)
        work := (ns[pc]!.succ.map fun s => (s, o')) ++ work
  return off.map (·.getD 0)

def up16 (n : Nat) : Nat := (n + 15) / 16 * 16

def depthOf (ns : Array Node) (off : Array Int) (callees : List Callee) : Nat := Id.run do
  let mut d := 0
  for pc in [0:ns.size] do
    let o := (-off[pc]!).toNat
    d := max d o
    let o' := (-(off[pc]! + ((ns[pc]!.instr.map spDelta).getD 0))).toNat
    d := max d o'
    match ns[pc]!.slot with
    | .call g | .tail g => d := max d (o + ((callees[g]?.map (·.sig.depth)).getD 0))
    | _ => pure ()
  return up16 d

def isDyn : Instr → Bool
  | .str _ _ (.regOff ..) => true
  | .ldr _ _ (.regOff ..) => true
  | .ldrs _ _ _ (.regOff ..) => true
  | _ => false

def savedEnd (ns : Array Node) (off : Array Int) (depth : Nat) : Nat := Id.run do
  let mut hi : Nat := 0
  let saved (r : Reg) : Bool := decide (19 ≤ r.toNat ∧ r.toNat ≤ 30)
  for pc in [0:ns.size] do
    let sp : Int := off[pc]! + depth
    match ns[pc]!.instr with
    | some (.stp .x a b (.off 31 i)) => if saved a && saved b then hi := max hi (sp + i.toInt * 8 + 16).toNat
    | some (.stp .x a b (.preIdx 31 i)) => if saved a && saved b then hi := max hi (sp + i.toInt * 8 + 16).toNat
    | some (.str .x a (.unsignedOff 31 i)) => if saved a then hi := max hi (sp + i.toNat * 8 + 8).toNat
    | some (.str .x a (.preIdx 31 i)) => if saved a then hi := max hi (sp + i.toInt + 8).toNat
    | _ => pure ()
  return hi

def savedSpans (ns : Array Node) (off : Array Int) (depth : Nat) : List (Nat × Nat) :=
  let saved (r : Reg) : Bool := decide (19 ≤ r.toNat ∧ r.toNat ≤ 30)
  let l := (List.range ns.size).filterMap fun pc =>
    let sp : Int := off[pc]! + depth
    match ns[pc]!.instr with
    | some (.stp .x a b (.off 31 i)) => if saved a && saved b then some ((sp + i.toInt * 8).toNat, 16) else none
    | some (.stp .x a b (.preIdx 31 i)) => if saved a && saved b then some ((sp + i.toInt * 8).toNat, 16) else none
    | some (.str .x a (.unsignedOff 31 i)) => if saved a then some ((sp + i.toNat * 8).toNat, 8) else none
    | some (.str .x a (.preIdx 31 i)) => if saved a then some ((sp + i.toInt).toNat, 8) else none
    | _ => none
  l.eraseDups.mergeSort fun a b => a.1 ≤ b.1

def ownBottom (off : Array Int) (depth : Nat) : Nat :=
  (off.foldl (fun (a : Int) o => min a o) 0 + depth).toNat

def frameBase (ns : Array Node) (off : Array Int) (depth pc : Nat) (b : Reg) : Option Int :=
  if b = 31#5 then some (off[pc]! + depth)
  else if b = 29#5 then
    (List.range ns.size).findSome? fun q => match ns[q]!.instr with
      | some (.addSubImm .add .x 29 31 imm false) => some (off[q]! + depth + imm.toNat)
      | _ => none
  else none

def spotsOf (ns : Array Node) (off : Array Int) (depth : Nat) : List Nat :=
  let base := frameBase ns off depth
  ((List.range ns.size).filterMap fun pc => match ns[pc]!.instr with
    | some (.addSubImm op .x rd rn imm false) =>
      if rd = 31#5 ∨ rd = 29#5 then none
      else (base pc rn).map fun k => (match op with | .sub => k - imm.toNat | _ => k + imm.toNat).toNat
    | some (.str _ _ (.regOff rn ..)) | some (.ldr _ _ (.regOff rn ..)) | some (.ldrs _ _ _ (.regOff rn ..)) => (base pc rn).map (·.toNat)
    | _ => none).filter (· < depth)

def frameCells (ns : Array Node) (off : Array Int) (depth : Nat) : List Nat :=
  let base := frameBase ns off depth
  (List.range ns.size).filterMap fun pc =>
    let at_ (mw : MemWidth) : AddrMode → Option Nat
      | .unsignedOff b imm => (base pc b).map fun (k : Int) => (k + Int.ofNat (imm.toNat * mw.bytes)).toNat
      | .unscaledOff b imm => (base pc b).map fun k => (k + imm.toInt).toNat
      | _ => none
    match ns[pc]!.instr with
    | some (.str mw _ m) | some (.ldr mw _ m) | some (.ldrs mw _ _ m) => at_ mw m
    | some (.stp w _ _ (.off b i)) | some (.ldp w _ _ (.off b i)) => (base pc b).map fun k => (k + i.toInt * (if w == .w then 4 else 8)).toNat
    | _ => none

def baseReg : Instr → Option Reg
  | .str _ _ m | .ldr _ _ m | .ldrs _ _ _ m => match m with
    | .unsignedOff b _ | .unscaledOff b _ | .preIdx b _ | .postIdx b _ | .regOff b _ _ _ => some b
  | .addSubReg _ .x _ b _ _ _ | .addSubExt _ .x _ b _ _ _ => some b
  | _ => none

def ptrCells (ns : Array Node) (off : Array Int) (depth : Nat) : List Nat :=
  (List.range ns.size).filterMap fun pc =>
    let hot (rt : Reg) : Bool := (List.range 6).any fun k => match ns[pc + 1 + k]? with
      | some n => (n.instr.bind baseReg) == some rt
      | none => false
    match ns[pc]!.instr with
    | some (.ldr .x rt (.unsignedOff b imm)) => if hot rt then (frameBase ns off depth pc b).map fun (k : Int) => (k + Int.ofNat (imm.toNat * 8)).toNat else none
    | some (.ldr .x rt (.unscaledOff b imm)) => if hot rt then (frameBase ns off depth pc b).map fun k => (k + imm.toInt).toNat else none
    | _ => none

def spotGaps (ns : Array Node) (off : Array Int) (depth : Nat) : List (Nat × Nat) :=
  match spotsOf ns off depth with
  | [] => []
  | s :: t =>
    let lo := t.foldl min s
    let top := t.foldl max s
    ((((frameCells ns off depth).filter fun c => top < c && c < depth).mergeSort fun a b => b ≤ a).eraseDups.map fun hi => (lo, hi - lo)).take 4

def belowPtr (ns : Array Node) (off : Array Int) (depth : Nat) : Option (Nat × Nat) :=
  match spotsOf ns off depth, ptrCells ns off depth with
  | s :: t, p :: ps =>
    let lo := t.foldl min s
    let top := t.foldl max s
    match (p :: ps).filter fun c => lo ≤ c && c < depth with
    | c :: cs => let hi := cs.foldl min c; if top < hi then some (lo, hi - lo) else none
    | [] => none
  | _, _ => none

def gapsOf (ns : Array Node) (off : Array Int) (depth : Nat) : List (Nat × Nat) :=
  let r := (savedSpans ns off depth).foldl (fun (r : Nat × List (Nat × Nat)) s =>
    (max r.1 (s.1 + s.2), if r.1 + 4 ≤ s.1 then (r.1, s.1 - r.1) :: r.2 else r.2)) (ownBottom off depth, [])
  r.2.mergeSort fun a b => b.2 ≤ a.2

def encRV : RV → Width × E
  | .full e => (.x, e)
  | .low e => (.w, e)
  | .init r => (.x, .bin .sar (.lit 1000000) (.lit r))
  | .frame k => (.x, .bin .sar (.lit 1001000) (.lit k))
  | .ptr k s e => (.x, .bin .sar (.lit (1003000 + s)) (.bin .add (.lit k) e))
  | .page i => (.x, .bin .sar (.lit 1004000) (.lit i))
  | .roPage k b off => (.x, .bin .sar (.lit 1005000) (.bin .add (.lit k) (.bin .add (.lit b) (.lit off))))
  | .ro b e => (.x, .bin .sar (.lit (1006000 + b)) e)
  | .gpage k e => (.x, .bin .sar (.lit 1005500) (.bin .add (.lit k) e))
  | .quad _ _ => (.x, .bin .sar (.lit 1002000) (.lit 0))
  | .spot (.code t) => (.x, .bin .sar (.lit 1005600) (.lit t))
  | .spot (.tab i j) => (.x, .bin .sar (.lit 1005601) (.bin .add (.lit i) (.lit j)))
  | .spot (.rel i j t) => (.x, .bin .sar (.lit 1005602) (.bin .add (.lit i) (.bin .add (.lit j) (.lit t))))
  | .spot .tp => (.x, .bin .sar (.lit 1005603) (.lit 0))
  | .spot (.tpHi i) => (.x, .bin .sar (.lit 1005604) (.lit i))
  | .spot (.pg i) => (.x, .bin .sar (.lit 1005605) (.lit i))
  | .junk => (.x, .bin .sar (.lit 1002000) (.lit 0))

def decRV : Width × E → RV
  | (_, .bin .sar (.lit 1000000) (.lit r)) => .init r
  | (_, .bin .sar (.lit 1001000) (.lit k)) => .frame k
  | (_, .bin .sar (.lit 1002000) _) => .junk
  | (_, .bin .sar (.lit 1004000) (.lit i)) => .page i
  | (_, .bin .sar (.lit 1005000) (.bin .add (.lit k) (.bin .add (.lit b) (.lit off)))) => .roPage k b off
  | (_, .bin .sar (.lit 1005500) (.bin .add (.lit k) e)) => .gpage k e
  | (_, .bin .sar (.lit 1005600) (.lit t)) => .spot (.code t)
  | (_, .bin .sar (.lit 1005601) (.bin .add (.lit i) (.lit j))) => .spot (.tab i j)
  | (_, .bin .sar (.lit 1005602) (.bin .add (.lit i) (.bin .add (.lit j) (.lit t)))) => .spot (.rel i j t)
  | (_, .bin .sar (.lit 1005603) (.lit 0)) => .spot .tp
  | (_, .bin .sar (.lit 1005604) (.lit i)) => .spot (.tpHi i)
  | (_, .bin .sar (.lit 1005605) (.lit i)) => .spot (.pg i)
  | (.x, .bin .sar (.lit n) (.bin .add (.lit k) e)) =>
    if 1003000 ≤ n ∧ n < 1003064 then .ptr k (n - 1003000) e
    else if 1006000 ≤ n ∧ n < 1100000 then .ro (n - 1006000) (.bin .add (.lit k) e)
    else .full (.bin .sar (.lit n) (.bin .add (.lit k) e))
  | (.x, .bin .sar (.lit n) e) =>
    if 1006000 ≤ n ∧ n < 1100000 then .ro (n - 1006000) e else .full (.bin .sar (.lit n) e)
  | (.x, e) => .full e
  | (.w, e) => .low e

def allKeys : List Nat := List.range 31 ++ (List.range 32).map (64 + ·)

def encSt (st : St) : List (Width × E) :=
  (.x, .lit st.sp) :: allKeys.map (fun r => encRV (getR st.regs r)) ++
    st.cells.flatMap fun c => [(.x, .lit (4 * c.off + c.wd.scale)), encRV c.rv]

def decCells : List (Width × E) → List Cell
  | (_, .lit o) :: v :: t => ⟨o / 4, if o % 4 = 0 then .b else if o % 4 = 1 then .h else if o % 4 = 2 then .w else .x, decRV v⟩ :: decCells t
  | _ => []

def decSt (l : List (Width × E)) : St :=
  let sp := match l with
    | (_, .lit n) :: _ => n
    | _ => 0
  let rs := (l.drop 1).take allKeys.length
  { n := 0, regs := allKeys.zip (rs.map decRV), fl := .junk, sp := sp, cells := decCells (l.drop (1 + allKeys.length)) }

inductive Abs where
  | const (n : Nat)
  | par (k : Width)
  | low
  | init (r : Nat)
  | frame (k : Nat)
  | ptr (k s : Nat)
  | page (i : Nat)
  | roPage (k b off : Nat)
  | roLit (b off : Nat)
  | ro (b : Nat)
  | gpage (k : Nat)
  | spot (a : Spot)
  | junk
  deriving DecidableEq, Repr, Inhabited

def absOf : RV → Abs
  | .full (.lit n) => .const n
  | .full e => .par (if e.isW then .w else .x)
  | .low _ => .low
  | .init r => .init r
  | .frame k => .frame k
  | .ptr k s _ => .ptr k s
  | .page i => .page i
  | .roPage k b off => .roPage k b off
  | .ro b (.lit off) => .roLit b off
  | .ro b _ => .ro b
  | .quad _ _ => .junk
  | .gpage k _ => .gpage k
  | .spot a => .spot a
  | .junk => .junk

def scaleOf (k k' : Nat) : Nat :=
  let d := max k k' - min k k'
  if d % 8 = 0 then 3 else if d % 4 = 0 then 2 else if d % 2 = 0 then 1 else 0

def joinAbs (a b : Abs) : Abs :=
  if a == b then a
  else match a, b with
    | .const n, .const m => .par (if n < 2 ^ 32 && m < 2 ^ 32 then .w else .x)
    | .const n, .par .w => .par (if n < 2 ^ 32 then .w else .x)
    | .par .w, .const n => .par (if n < 2 ^ 32 then .w else .x)
    | .const _, .par .x => .par .x
    | .par .x, .const _ => .par .x
    | .par _, .par _ => .par .x
    | .low, .const _ => .low
    | .const _, .low => .low
    | .low, .par _ => .low
    | .par _, .low => .low
    | .frame k, .frame k' => .ptr (min k k') (scaleOf k k')
    | .frame k, .ptr k' s => .ptr (min k k') (min s (scaleOf k k'))
    | .ptr k s, .frame k' => .ptr (min k k') (min s (scaleOf k k'))
    | .ptr k s, .ptr k' s' => .ptr (min k k') (min (min s s') (scaleOf k k'))
    | .roLit b _, .roLit b' _ => if b == b' then .ro b else .junk
    | .roLit b _, .ro b' => if b == b' then .ro b else .junk
    | .ro b, .roLit b' _ => if b == b' then .ro b else .junk
    | .ro b, .ro b' => if b == b' then .ro b else .junk
    | _, _ => .junk

inductive VAbs where
  | init
  | junk
  | const (n : Nat)
  | par
  deriving DecidableEq, Repr

def absV (live : Bool) : RV → VAbs
  | .init _ => .init
  | .full (.lit n) => if live then .const n else .junk
  | .low _ => if live then .par else .junk
  | _ => .junk

def joinV (a b : VAbs) : VAbs :=
  if a == b then a
  else match a, b with
    | .const n, .const m => if n < 2 ^ 64 && m < 2 ^ 64 then .par else .junk
    | .const n, .par => if n < 2 ^ 64 then .par else .junk
    | .par, .const n => if n < 2 ^ 64 then .par else .junk
    | _, _ => .junk

structure Tmpl where
  sp : Nat
  regs : List Abs
  cells : List (Nat × MemWidth × Abs)
  vecs : List VAbs
  deriving DecidableEq, Repr

def tmplOf (live : List Nat) (st : St) : Tmpl :=
  { sp := st.sp
    regs := (List.range 31).map fun r =>
      let a := absOf (getR st.regs r)
      match a with
      | .init _ => a
      | _ => if live.contains r then a else .junk
    cells := st.cells.map fun c => (c.off, c.wd, absOf c.rv)
    vecs := (List.range 32).map fun r => absV (live.contains (64 + r)) (getR st.regs (64 + r)) }

def joinT (a b : Tmpl) : Tmpl :=
  { sp := a.sp
    regs := List.zipWith joinAbs a.regs b.regs
    cells := a.cells.filterMap fun (o, w, v) =>
      match b.cells.find? fun (o', w', _) => o == o' && w == w' with
      | some (_, _, v') => some (o, w, joinAbs v v')
      | none => none
    vecs := List.zipWith joinV a.vecs b.vecs }

def inst (a : Abs) (n : Nat) : RV × List Width :=
  match a with
  | .const k => (.full (.lit k), [])
  | .par k => (.full (.var k n), [k])
  | .low => (.low (.var .w n), [.w])
  | .init r => (.init r, [])
  | .frame k => (.frame k, [])
  | .ptr k s => (.ptr k s (.var .x n), [.x])
  | .page i => (.page i, [])
  | .roPage k b off => (.roPage k b off, [])
  | .roLit b off => (.ro b (.lit off), [])
  | .ro b => (.ro b (.var .x n), [.x])
  | .gpage k => (.gpage k (.lit 0), [])
  | .spot a => (.spot a, [])
  | .junk => (.junk, [])

def instT (held : List (Nat × RV)) (pc : Nat) (t : Tmpl) : Head × List String := Id.run do
  let mut n := 0
  let mut ks : List Width := []
  let mut regs : List (Nat × RV) := []
  let mut names : List String := []
  let mut r := 0
  for a in t.regs do
    let (v, k) := inst a n
    n := n + k.length
    ks := ks ++ k
    if k.length > 0 then names := names ++ [s!"x{r}"]
    if v != .init r then regs := regs ++ [(r, v)]
    r := r + 1
  let mut d := 64
  let short := scratchD.all fun p => t.vecs[p.1 - 64]? != some .init
  for v in t.vecs do
    match v with
    | .init => pure ()
    | .junk => if !short || !scratchD.contains (d, .junk) then regs := regs ++ [(d, .junk)]
    | .const k => regs := regs ++ [(d, .full (.lit k))]
    | .par =>
      regs := regs ++ [(d, .low (.var .x n))]
      n := n + 1
      ks := ks ++ [.x]
      names := names ++ [s!"d{d - 64}"]
    d := d + 1
  regs := regs ++ (if short then scratchD else []) ++ held
  let mut cells : List Cell := []
  for (o, w, a) in t.cells do
    let (v, k) := inst a n
    n := n + k.length
    ks := ks ++ k
    if k.length > 0 then names := names ++ [s!"s{o}"]
    cells := cells ++ [⟨o, w, v⟩]
  return ({ pc := pc, params := ks, st := { n := n, regs := regs, fl := .junk, sp := t.sp, cells := cells } }, names)

def jumps : Prog → List (Nat × List (Width × E))
  | .ret _ => []
  | .bind _ _ k => jumps k
  | .ite _ t f => jumps t ++ jumps f
  | .jump h as => [(h, as)]
  | .callT _ _ _ k => jumps k
  | .callP _ _ _ k => jumps k
  | .load _ _ k => jumps k
  | .store _ _ _ _ k => jumps k
  | .loadN _ _ k => jumps k
  | .storeN _ _ _ _ k => jumps k

structure Lifted where
  u : Fn
  bodies : List Prog
  names : List (List String)
  deriving Inhabited

def written (ns : Array Node) (seen : Array Bool) : List Nat := Id.run do
  let mut w : List Nat := []
  for pc in [0:ns.size] do
    if seen[pc]! then
      w := w ++ (ns[pc]!.dfn.filter fun r => !w.contains r)
      match ns[pc]!.slot with
      | .call _ => w := 30 :: w
      | _ => pure ()
  return w

def starts (code : List Slot) (callees : List Callee) (fret : Bool) : List Nat :=
  let ns := aimed code (code.zipIdx.map fun (s, i) => node callees code.length fret i s).toArray
  let seen := reachFrom ns [0] fun _ => false
  let off := spOffs ns
  let depth := depthOf ns off callees
  let spots := (List.range ns.size).filterMap fun pc =>
    if !seen[pc]! then none
    else match ns[pc]!.instr with
      | some (.addSubImm .add .x rd rn imm sh) =>
        if rn = 31#5 ∧ rd ≠ 31#5 then some (off[pc]! + depth + (if sh then imm.toNat * 4096 else imm.toNat)).toNat else none
      | some (.str _ _ (.regOff rn ..)) => if rn = 31#5 then some (off[pc]! + depth).toNat else none
      | some (.ldr _ _ (.regOff rn ..)) => if rn = 31#5 then some (off[pc]! + depth).toNat else none
      | some (.ldrs _ _ _ (.regOff rn ..)) => if rn = 31#5 then some (off[pc]! + depth).toNat else none
      | _ => none
  ((spots.filter fun o => o > ownBottom off depth && o < depth).mergeSort).eraseDups

inductive Tag where
  | any
  | nan
  | bits
  deriving DecidableEq

def tagE (vs : Array Tag) : E → Tag
  | .lit _ => .any
  | .var .x i => vs.getD i .any
  | .bin .xor a (.lit _) => tagE vs a
  | .bin .and a (.lit _) => tagE vs a
  | _ => .bits

def Tag.or : Tag → Tag → Tag
  | .nan, _ => .nan
  | _, .nan => .nan
  | .any, t => t
  | t, _ => t

structure Look where
  dyn : Bool := false
  odd : Bool := false
  nan : Bool := false

def Look.or (a b : Look) : Look := ⟨a.dyn || b.dyn, a.odd || b.odd, a.nan || b.nan⟩

def lookAt : Width → E → Look
  | w, .lit o => { odd := w == Width.w || o % 8 != 0 }
  | w, _ => { dyn := true, odd := w == Width.w }

def tagCall (cs : List Callee) (w : Width) (g : Nat) : Tag :=
  if w == Width.w then .bits
  else if Nat.ble fbase g then (if Nat.blt g (fbase + 6) then .nan else if Nat.blt g (fbase + 10) then .any else .bits)
  else match cs[g]? with
    | some c => if c.sig.fret then .any else .bits
    | none => .any

def look (cs : List Callee) (vs : Array Tag) : Prog → Look
  | .bind .x (.val e) k => look cs (vs.push (tagE vs e)) k
  | .bind .x (.sel _ a b) k => look cs (vs.push ((tagE vs a).or (tagE vs b))) k
  | .bind .w _ k => look cs (vs.push .bits) k
  | .ite _ a b => (look cs vs a).or (look cs vs b)
  | .callT w g _ k => look cs (vs.push (tagCall cs w g)) k
  | .callP w g _ k => look cs (vs.push (tagCall cs w g)) k
  | .load w o k => (lookAt w o).or (look cs (vs.push .any) k)
  | .store w _ o v k =>
    let a := lookAt w o
    Look.or { a with odd := a.odd || tagE vs v = .bits, nan := w == Width.x && tagE vs v = .nan } (look cs vs k)
  | .loadN _ o k => (lookAt .w o).or (look cs (vs.push .bits) k)
  | .storeN _ _ o _ k => (lookAt .w o).or (look cs vs k)
  | _ => {}

def Lifted.muddled (l : Lifted) : Bool :=
  let k : Look := (l.bodies.zip l.u.heads).foldl (fun (k : Look) (p, h) => k.or (look l.u.callees (h.params.map fun _ => Tag.any).toArray p)) {}
  k.dyn && k.odd && k.nan

def hasTab (code : List Slot) : Bool := code.any fun s => match s with
  | .tabLo .. => true
  | _ => false

def hasRoCall : Prog → Bool
  | .ret _ | .jump _ _ => false
  | .bind _ _ k | .callT _ _ _ k | .load _ _ k | .store _ _ _ _ k | .loadN _ _ k | .storeN _ _ _ _ k => hasRoCall k
  | .ite _ t f => hasRoCall t || hasRoCall f
  | .callP _ g _ k => (decide (roBase ≤ g) && decide (g < 2 ^ 40)) || hasRoCall k

/-- Promote join points to block cuts when the acyclic path count through a cut-free
    forward region reaches `maxPaths`, preventing exponential diamond blowups. -/
def fanoutCuts (ns : Array Node) (seen : Array Bool) (joins : List Nat)
    (baseCuts : List Nat) (maxPaths : Nat := 32) : List Nat := Id.run do
  let n := ns.size
  let mut isCut := Array.replicate n false
  for c in baseCuts do
    if c < n then isCut := isCut.set! c true
  let mut isJoin := Array.replicate n false
  for pc in joins do
    if pc < n then isJoin := isJoin.set! pc true
  -- Compute reverse-postorder over cut-stopped forward edges so reordered blocks (s < pc) are counted.
  let mut color : Array Nat := Array.replicate n 0
  let mut post : Array Nat := #[]
  let mut fuel := ns.foldl (fun (a : Nat) (nd : Node) => a + nd.succ.length + 2) 16
  let starts : List Nat := (if n > 0 && seen[0]! then [0] else []) ++ baseCuts
  for start in starts do
    if start < n && seen[start]! && color[start]! == 0 then
      color := color.set! start 1
      let mut stack : List (Nat × List Nat) := [(start, ns[start]!.succ.eraseDups)]
      while !stack.isEmpty && fuel > 0 do
        fuel := fuel - 1
        match stack with
        | [] => break
        | (pc, []) :: t =>
          color := color.set! pc 2
          post := post.push pc
          stack := t
        | (pc, s :: ss) :: t =>
          stack := (pc, ss) :: t
          if s < n && seen[s]! && !isCut[s]! && color[s]! == 0 then
            color := color.set! s 1
            stack := (s, ns[s]!.succ.eraseDups) :: stack
  let order := post.reverse
  let mut pos : Array Nat := Array.replicate n 0
  for i in [0:order.size] do
    pos := pos.set! order[i]! i
  let mut paths := Array.replicate n 0
  let mut extra : Array Nat := #[]
  if n > 0 && seen[0]! then
    paths := paths.set! 0 1
  let cap := maxPaths * 2
  for i in [0:order.size] do
    let pc := order[i]!
    if !seen[pc]! then continue
    let mut p := paths[pc]!
    if isCut[pc]! then
      p := 1
    else if isJoin[pc]! && p ≥ maxPaths then
      isCut := isCut.set! pc true
      extra := extra.push pc
      p := 1
    if p == 0 then continue
    for s in ns[pc]!.succ.eraseDups do
      if s < n && !isCut[s]! && color[s]! == 2 && pos[s]! > i then
        paths := paths.set! s (min cap (paths[s]! + p))
  return extra.toList

def attempt (code : List Slot) (args : List Width) (ret : Width) (callees : List Callee) (cutMin : Nat) (zoned : Bool)
    (locs : List Nat) (fret : Bool) (data : List (BitVec 64)) (low : Option Nat := none)
    (blobs : List (List (BitVec 8)) := []) (rmap : List (Nat × Nat × Nat) := []) (gap : Option (Nat × Nat) := none) :
    Except Stop Lifted := do
  let ns := aimed code (code.zipIdx.map fun (s, i) => node callees code.length fret i s).toArray
  let seen := reachFrom ns [0] fun _ => false
  let off := spOffs ns
  let depth := depthOf ns off callees
  let live := liveness ns
  let loops := loopHeads ns
  let joins := (List.range ns.size).filter fun pc =>
    seen[pc]! && !loops.contains pc && pc != 0 && !(live[pc]!).contains flagsReg &&
    (List.range ns.size).foldl (fun a q => if seen[q]! then a + (ns[q]!.succ).count pc else a) 0 ≥ 2
  let sized := joins.filter fun pc =>
    let r := reachFrom ns [pc] fun q => q != pc && (loops.contains q || joins.contains q)
    r.foldl (fun a b => if b then a + 1 else a) 0 > cutMin
  let baseCuts := loops ++ sized
  let fanout := if cutMin < 1000000 then fanoutCuts ns seen joins baseCuts else []
  let cuts := (baseCuts ++ fanout).mergeSort
  let wr := written ns seen
  let free (r : Nat) : Bool := !wr.contains r && r != (if fret then 64 else 0)
  let keep := ((List.range 31).filter fun r => calleeSaved.contains r || free r) ++
    ((List.range 32).map (64 + ·)).filter fun r => (72 ≤ r && r < 80) || free r
  let dyn := (List.range ns.size).any fun pc => seen[pc]! && ((ns[pc]!.instr.map isDyn).getD false)
  let lo := if let some g := gap then g.1 else if dyn || zoned then low.getD (max (savedEnd ns off depth) (ownBottom off depth)) else 0
  let size := if let some g := gap then g.2 else if dyn || zoned then depth - lo else 0
  let sig : Sig := ⟨args, ret, depth, keep, size == 0 && blobs.isEmpty && !hasTab code && callees.all fun c => c.sig.exact, locs, fret⟩
  let base : Head := ⟨0, args, entrySt sig⟩
  let held := heldArgs sig
  let mut tm : Array (Option Tmpl) := (cuts.map fun _ => none).toArray
  let mk (tm : Array (Option Tmpl)) : List Head :=
    base :: ((cuts.zip tm.toList).map fun (pc, t) => ((t.map fun t => (instT held pc t).1).getD ⟨pc, [], entrySt sig⟩))
  let mut work : List Nat := [0]
  let mut fuel := 4000
  while !work.isEmpty && fuel > 0 do
    fuel := fuel - 1
    match work with
    | [] => break
    | b :: rest =>
      work := rest
      let hs := mk tm
      let u : Fn := ⟨code, sig, lo, size, hs, callees, data, blobs, rmap, [], []⟩
      let h := hs[b]!
      let p ← liftCore u (fun h _ st => .ok (.jump h (encSt st))) (code.length + 1) true h.pc h.st
      for (j, as) in jumps p do
        let st := decSt as
        let a := tmplOf (live[cuts[j - 1]!]!) st
        let t := match tm[j - 1]! with
          | none => a
          | some t => joinT t a
        if tm[j - 1]! != some t then
          tm := tm.set! (j - 1) (some t)
          if !work.contains j then work := work ++ [j]
  let used := (List.range cuts.length).filter fun i => (tm[i]!).isSome
  let cuts' := used.map fun i => cuts[i]!
  let tm' := used.filterMap fun i => tm[i]!
  let hs := base :: ((cuts'.zip tm').map fun (pc, t) => (instT held pc t).1)
  let nm := ((List.range args.length).map fun i => let k := locs.getD i i; if k < 64 then s!"x{k}" else s!"d{k - 64}") :: ((cuts'.zip tm').map fun (pc, t) => (instT held pc t).2)
  let u : Fn := ⟨code, sig, lo, size, hs, callees, data, blobs, rmap, [], []⟩
  let bodies ← hs.mapM fun h => liftCore u (jumpToRo hs) (code.length + 1) true h.pc h.st
  let exact := size == 0 && !bodies.any hasRoCall && !hasTab code && callees.all fun c => c.sig.exact
  let sig := { sig with exact := exact }
  let hs := ⟨0, args, entrySt sig⟩ :: hs.tail
  return ⟨{ u with sig := sig, heads := hs }, bodies, nm⟩

def gaps (code : List Slot) (callees : List Callee) (fret : Bool) : List (Nat × Nat) :=
  let ns := (code.zipIdx.map fun (s, i) => node callees code.length fret i s).toArray
  let off := spOffs ns
  gapsOf ns off (depthOf ns off callees)

def Lifted.total (l : Lifted) : Bool :=
  l.bodies.all Prog.total

def seenE : E → Nat
  | .lit _ => 0
  | .var _ i => 1 <<< i
  | .bin _ a b => seenE a ||| seenE b
  | .shi _ a _ => seenE a
  | .not a => seenE a
  | .low a => seenE a
  | .sx a => seenE a
  | .mulh _ a b => seenE a ||| seenE b
  | .bit _ a => seenE a

def seenC : Cnd → Nat
  | .tt => 0
  | .ff => 0
  | .cmp _ _ a b => seenE a ||| seenE b
  | .bit _ a _ => seenE a
  | .carry _ a b => seenE a ||| seenE b
  | .addOv _ a b => seenE a ||| seenE b
  | .subOv _ a b => seenE a ||| seenE b
  | .not c => seenC c
  | .and a b => seenC a ||| seenC b
  | .or a b => seenC a ||| seenC b

def seenR : Rhs → Nat
  | .val e => seenE e
  | .sel c a b => seenC c ||| seenE a ||| seenE b

def seenL (as : List (Width × E)) : Nat := as.foldl (fun m a => m ||| seenE a.2) 0

def seenP (at' : Nat → Nat) : Prog → Nat → Nat
  | .ret e, _ => seenE e
  | .bind _ r k, i => let l := seenP at' k (i + 1); if l.testBit i then l ||| seenR r else l
  | .ite c a b, i => seenC c ||| seenP at' a i ||| seenP at' b i
  | .jump h as, _ => as.zipIdx.foldl (fun m (a, j) => if (at' h).testBit j then m ||| seenE a.2 else m) 0
  | .callT _ g as k, i => let l := seenP at' k (i + 1); if Nat.ble fbase g && !l.testBit i then l else l ||| seenL as
  | .callP _ _ as k, i => seenP at' k (i + 1) ||| seenL as
  | .load _ o k, i => seenP at' k (i + 1) ||| seenE o
  | .store _ _ o v k, i => seenP at' k i ||| seenE o ||| seenE v
  | .loadN _ o k, i => seenP at' k (i + 1) ||| seenE o
  | .storeN _ _ o v k, i => seenP at' k i ||| seenE o ||| seenE v

def seenAll (ps : List (Prog × Nat)) : Nat → Array Nat
  | 0 => (ps.map fun (_, k) => 2 ^ k - 1).toArray
  | n + 1 => Id.run do
    let mut a : Array Nat := (ps.map fun _ => 0).toArray
    for _ in [0:n + 1] do
      let b := (ps.map fun (p, k) => seenP (fun h => a.getD h 0) p k % 2 ^ k).toArray
      if a == b then return a
      a := b
    return (ps.map fun (_, k) => 2 ^ k - 1).toArray

def pruneRV (seen : Nat) : RV → RV
  | .full (.var w i) => if seen.testBit i then .full (.var w (rank i)) else .junk
  | .low (.var w i) => if seen.testBit i then .low (.var w (rank i)) else .junk
  | .ptr k s (.var w i) => if seen.testBit i then .ptr k s (.var w (rank i)) else .junk
  | .ro b (.var w i) => if seen.testBit i then .ro b (.var w (rank i)) else .junk
  | v => v
where
  rank (i : Nat) : Nat := ((List.range i).filter seen.testBit).length

def pruneHead (seen : Nat) (h : Head) : Head :=
  let ps := (h.params.zipIdx.filter fun p => seen.testBit p.2).map (·.1)
  { h with
    params := ps
    st := { h.st with
      n := ps.length
      regs := h.st.regs.map fun p => (p.1, pruneRV seen p.2)
      cells := (h.st.cells.map fun c => { c with rv := pruneRV seen c.rv }).filter (·.rv != .junk) } }

def onlyCells (h : Head) (seen : Nat) : Nat :=
  h.st.regs.foldl (fun m p => m ||| (valOf p.2 |>.map seenE).getD 0 ||| (match p.2 with | .ptr _ _ e => seenE e | .ro _ e => seenE e | _ => 0)) seen % 2 ^ h.params.length

def Lifted.pruned (l : Lifted) : Lifted :=
  let sizes := l.u.heads.map (·.params.length)
  let seen := (seenAll (l.bodies.zip sizes) (sizes.foldl (· + ·) 1)).toList
  let go (seen : List Nat) : Option Lifted :=
    let hs := (l.u.heads.zip seen).zipIdx.map fun ((h, s), i) => if i = 0 then h else pruneHead s h
    let u := { l.u with heads := hs }
    let nm := (l.names.zip seen).zipIdx.map fun ((n, s), i) => if i = 0 then n else (n.zipIdx.filter fun p => s.testBit p.2).map (·.1)
    (hs.mapM fun h => liftCore u (jumpToRo hs) (u.code.length + 1) true h.pc h.st).toOption.map fun ps => ⟨u, ps, nm⟩
  let cells := (l.u.heads.zip seen).map fun (h, s) => onlyCells h s
  let whole (m : List Nat) : Bool := (sizes.zip m).tail.all fun (k, s) => s == 2 ^ k - 1
  if whole seen then l
  else match go seen with
    | some l' => l'
    | none => if whole cells then l else (go cells).getD l

def Stop.framed : Stop → Bool
  | .badFrame _ => true
  | _ => false

def later (a b : Stop) : Stop :=
  if Stop.framed a != Stop.framed b then (if Stop.framed a then b else a) else if a.pc ≤ b.pc then b else a

def firstOf (worst : Stop) : List (Unit → Except Stop Lifted) → Except Stop Lifted
  | [] => .error worst
  | f :: fs =>
    match f () with
    | .ok l => .ok l
    | .error e => firstOf (later worst e) fs

def farLit (n : Nat) : E → Bool
  | .lit k => n ≤ k
  | .bin .add a b => farLit n a || farLit n b
  | _ => false

def reachesFar (n : Nat) : Prog → Bool
  | .ret _ | .jump _ _ => false
  | .bind _ _ k | .callT _ _ _ k | .callP _ _ _ k => reachesFar n k
  | .ite _ a b => reachesFar n a || reachesFar n b
  | .load _ o k | .loadN _ o k => farLit n o || reachesFar n k
  | .store _ _ o _ k | .storeN _ _ o _ k => farLit n o || reachesFar n k

def beside (callees : List Callee) (l : Lifted) : Bool :=
  l.bodies.any (reachesFar l.u.size) &&
    let ns := (l.u.code.zipIdx.map fun (s, i) => node callees l.u.code.length l.u.sig.fret i s).toArray
    let off := spOffs ns
    (spotsOf ns off (depthOf ns off callees)).any fun s => s < l.u.lo || l.u.lo + l.u.size ≤ s

def plan (code : List Slot) (args : List Width) (ret : Width) (callees : List Callee) (cutMin : Nat := 6)
    (locs : List Nat := []) (fret : Bool := false) (data : List (BitVec 64) := [])
    (blobs : List (List (BitVec 8)) := []) (rmap : List (Nat × Nat × Nat) := []) :
    Except Stop Lifted :=
  let whole (r : Except Stop Lifted) : Except Stop Lifted := match r with
    | .ok l => if beside callees l then .error (.badFrame 0) else .ok l
    | e => e
  let go (zoned : Bool) (low : Option Nat) := whole (attempt code args ret callees cutMin zoned locs fret data low blobs rmap)
  let lows := (starts code callees fret).take 4
  let gaps := (gaps code callees fret).take 2
  let first : Except Stop Lifted := match go false none with
    | .ok l => .ok l
    | .error e => firstOf e ((fun _ => go true none) :: lows.map (fun low _ => go true (some low)) ++
      gaps.map fun g _ => whole (attempt code args ret callees cutMin true locs fret data none blobs rmap (some g)))
  first.map fun l =>
    Lifted.pruned (if l.muddled then (lows.findSome? fun low => (go true (some low)).toOption.filter fun (l : Lifted) => !l.muddled).getD l else l)

end A64Run.Plan

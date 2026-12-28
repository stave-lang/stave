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
  | .ldr _ rt a => (baseUse a, [rt.toNat])
  | .ldrs _ _ rt a => (baseUse a, [rt.toNat])
  | .str _ rt a => (rt.toNat :: baseUse a, [])
  | .ldp _ a b m => (baseUseP m, [a.toNat, b.toNat])
  | .stp _ a b m => (a.toNat :: b.toNat :: baseUseP m, [])
  | _ => ([], [])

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
instance : Inhabited Fn := ⟨⟨[], default, 0, 0, [], [], []⟩⟩
instance : Inhabited Head := ⟨⟨0, [], ⟨0, [], .junk, 0, []⟩⟩⟩

def node (callees : List Callee) (len : Nat) (fret : Bool) (pc : Nat) (sl : Slot) : Node :=
  match sl with
  | .call g =>
    let c := callees[g]?
    let args := (c.map fun c => (List.range c.sig.args.length).map c.sig.key).getD []
    let keep := (c.map fun c => c.sig.keep).getD []
    ⟨sl, none, [pc + 1], args, (flagsReg :: (List.range 31).filter fun r => !keep.contains r || r == 30) ++ ((List.range 32).map (64 + ·)).filter fun r => !keep.contains r⟩
  | .page rd _ => ⟨sl, none, [pc + 1].filter (· < len), [], [rd.toNat]⟩
  | .loadD rt rn _ => ⟨sl, none, [pc + 1].filter (· < len), [rn.toNat], [vkey rt]⟩
  | .word w =>
    match decode w with
    | none => if let some d := decodeDM w then ⟨sl, some (asInt d), [pc + 1].filter (· < len), (useDefD d).1, (useDefD d).2⟩ else
      match decodeV w with
      | none =>
        match decodeFp w with
        | none => ⟨sl, none, [], [], []⟩
        | some i => ⟨sl, none, [pc + 1].filter (· < len), (useDefF i).1, (useDefF i).2⟩
      | some (.imm rd _) => ⟨sl, none, [pc + 1].filter (· < len), [], [vkey rd]⟩
      | some (.st rs _ rn _) => ⟨sl, none, [pc + 1].filter (· < len), rn.toNat :: rs.map vkey, []⟩
    | some i =>
      let (u, d) := match i with
        | .ret _ => (if fret then [64] else [0], [])
        | _ => useDef i
      let tgt (x : BitVec 64) := (targetI len pc x).toList
      let succ := match i with
        | .ret _ => []
        | .b imm => tgt (imm.signExtend 64 <<< 2)
        | .bCond _ imm => (pc + 1) :: tgt (imm.signExtend 64 <<< 2)
        | .cbz _ _ imm => (pc + 1) :: tgt (imm.signExtend 64 <<< 2)
        | .cbnz _ _ imm => (pc + 1) :: tgt (imm.signExtend 64 <<< 2)
        | .tbz _ _ imm => (pc + 1) :: tgt (imm.signExtend 64 <<< 2)
        | .tbnz _ _ imm => (pc + 1) :: tgt (imm.signExtend 64 <<< 2)
        | _ => [pc + 1]
      ⟨sl, some i, succ.filter (· < len), u, d⟩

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
      let inn := n.use ++ out.filter fun r => !n.dfn.contains r && !n.use.contains r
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
    | .call g => d := max d (o + ((callees[g]?.map (·.sig.depth)).getD 0))
    | _ => pure ()
  return up16 d

def isDyn : Instr → Bool
  | .str _ _ (.regOff ..) => true
  | .ldr _ _ (.regOff ..) => true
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

def ownBottom (off : Array Int) (depth : Nat) : Nat :=
  (off.foldl (fun (a : Int) o => min a o) 0 + depth).toNat

def encRV : RV → Width × E
  | .full e => (.x, e)
  | .low e => (.w, e)
  | .init r => (.x, .bin .sar (.lit 1000000) (.lit r))
  | .frame k => (.x, .bin .sar (.lit 1001000) (.lit k))
  | .ptr k s e => (.x, .bin .sar (.lit (1003000 + s)) (.bin .add (.lit k) e))
  | .page i => (.x, .bin .sar (.lit 1004000) (.lit i))
  | .junk => (.x, .bin .sar (.lit 1002000) (.lit 0))

def decRV : Width × E → RV
  | (_, .bin .sar (.lit 1000000) (.lit r)) => .init r
  | (_, .bin .sar (.lit 1001000) (.lit k)) => .frame k
  | (_, .bin .sar (.lit 1002000) _) => .junk
  | (_, .bin .sar (.lit 1004000) (.lit i)) => .page i
  | (.x, .bin .sar (.lit n) (.bin .add (.lit k) e)) =>
    if 1003000 ≤ n ∧ n < 1003064 then .ptr k (n - 1003000) e else .full (.bin .sar (.lit n) (.bin .add (.lit k) e))
  | (.x, e) => .full e
  | (.w, e) => .low e

def allKeys : List Nat := List.range 31 ++ (List.range 32).map (64 + ·)

def encSt (st : St) : List (Width × E) :=
  (.x, .lit st.sp) :: allKeys.map (fun r => encRV (getR st.regs r)) ++
    st.cells.flatMap fun c => [(c.wd, .lit c.off), encRV c.rv]

def decCells : List (Width × E) → List Cell
  | (w, .lit o) :: v :: t => ⟨o, w, decRV v⟩ :: decCells t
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
  cells : List (Nat × Width × Abs)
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
  | .junk => (.junk, [])

def instT (pc : Nat) (t : Tmpl) : Head × List String := Id.run do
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
  for v in t.vecs do
    match v with
    | .init => pure ()
    | .junk => if !scratchD.contains (d, .junk) then regs := regs ++ [(d, .junk)]
    | .const k => regs := regs ++ [(d, .full (.lit k))]
    | .par =>
      regs := regs ++ [(d, .low (.var .x n))]
      n := n + 1
      ks := ks ++ [.x]
      names := names ++ [s!"d{d - 64}"]
    d := d + 1
  if t.vecs.any (· != .init) then regs := regs ++ scratchD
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

def attempt (code : List Slot) (args : List Width) (ret : Width) (callees : List Callee) (cutMin : Nat) (zoned : Bool)
    (locs : List Nat) (fret : Bool) (data : List (BitVec 64)) :
    Except Stop Lifted := do
  let ns := (code.zipIdx.map fun (s, i) => node callees code.length fret i s).toArray
  let seen := reachFrom ns [0] fun _ => false
  let off := spOffs ns
  let depth := depthOf ns off callees
  let live := liveness ns
  let loops := loopHeads ns
  let joins := (List.range ns.size).filter fun pc =>
    seen[pc]! && !loops.contains pc && pc != 0 && !(live[pc]!).contains flagsReg &&
    ((List.range ns.size).filter fun q => seen[q]! && (ns[q]!.succ).contains pc).length ≥ 2
  let sized := joins.filter fun pc =>
    let r := reachFrom ns [pc] fun q => q != pc && (loops.contains q || joins.contains q)
    r.foldl (fun a b => if b then a + 1 else a) 0 > cutMin
  let cuts := (loops ++ sized).mergeSort
  let wr := written ns seen
  let keep := ((List.range 31).filter fun r => calleeSaved.contains r || (!wr.contains r && !((List.range args.length).any fun i => locs.getD i i == r))) ++
    (List.range 8).map (72 + ·)
  let dyn := (List.range ns.size).any fun pc => seen[pc]! && ((ns[pc]!.instr.map isDyn).getD false)
  let lo := if dyn || zoned then max (savedEnd ns off depth) (ownBottom off depth) else 0
  let size := if dyn || zoned then depth - lo else 0
  let sig : Sig := ⟨args, ret, depth, keep, size == 0 && callees.all fun c => c.sig.exact, locs, fret⟩
  let base : Head := ⟨0, args, entrySt sig⟩
  let mut tm : Array (Option Tmpl) := (cuts.map fun _ => none).toArray
  let mk (tm : Array (Option Tmpl)) : List Head :=
    base :: ((cuts.zip tm.toList).map fun (pc, t) => ((t.map fun t => (instT pc t).1).getD ⟨pc, [], entrySt sig⟩))
  let mut work : List Nat := [0]
  let mut fuel := 4000
  while !work.isEmpty && fuel > 0 do
    fuel := fuel - 1
    match work with
    | [] => break
    | b :: rest =>
      work := rest
      let hs := mk tm
      let u : Fn := ⟨code, sig, lo, size, hs, callees, data⟩
      let h := hs[b]!
      let p ← lift u (fun h _ st => .ok (.jump h (encSt st))) (code.length + 1) true h.pc h.st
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
  let hs := base :: ((cuts'.zip tm').map fun (pc, t) => (instT pc t).1)
  let nm := ((List.range args.length).map fun i => let k := locs.getD i i; if k < 64 then s!"x{k}" else s!"d{k - 64}") :: ((cuts'.zip tm').map fun (pc, t) => (instT pc t).2)
  let u : Fn := ⟨code, sig, lo, size, hs, callees, data⟩
  let bodies ← hs.mapM fun h => lift u (jumpTo hs) (code.length + 1) true h.pc h.st
  return ⟨u, bodies, nm⟩

def Lifted.total (l : Lifted) : Bool :=
  l.bodies.all Prog.total

def plan (code : List Slot) (args : List Width) (ret : Width) (callees : List Callee) (cutMin : Nat := 6)
    (locs : List Nat := []) (fret : Bool := false) (data : List (BitVec 64) := []) :
    Except Stop Lifted :=
  match attempt code args ret callees cutMin false locs fret data with
  | .ok l => .ok l
  | .error e =>
    match attempt code args ret callees cutMin true locs fret data with
    | .ok l => .ok l
    | .error e' => .error (if e.pc ≤ e'.pc then e' else e)

end A64Run.Plan

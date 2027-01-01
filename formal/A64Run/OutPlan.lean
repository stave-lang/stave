import A64Run.Emit
import A64Run.OutSound
import A64Run.KnowPlan

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run.OutPlan

open A64 A64Run A64Run.Plan

instance : Inhabited Blk := ⟨⟨[], .ret (.lit 0)⟩⟩
instance : Inhabited OFn := ⟨⟨default, [], 0, [], []⟩⟩

structure OLifted where
  o : OFn
  blocks : List Blk
  names : List (List String)
  deriving Inhabited

def regOf : Slot → Option Reg
  | .word w => (decode w).bind viaReg
  | _ => none

def isAsk (callees : List Callee) (s : Slot) : Bool :=
  match s with
  | .call g => (callees[g]?).isNone
  | s => (regOf s).isSome

def isTailAsk (callees : List Callee) (s : Slot) : Bool :=
  match s with
  | .tail g => (callees[g]?).isNone
  | _ => false

def dealAt (deals : List (Nat × Deal)) (pc : Nat) (s : Slot) : Option Deal :=
  let k := match s with
    | .call g | .tail g => g
    | _ => regBase + pc
  (deals.find? fun p => p.1 == k).map (·.2)

def isTrapSlot : Slot → Bool
  | .word w => trapWord w
  | _ => false

def nodeO (callees : List Callee) (deals : List (Nat × Deal)) (wide : Bool) (len : Nat) (fret : Bool) (pc : Nat) (s : Slot) : Node :=
  let d := dealAt deals pc s
  let given := match d with
    | some D => List.range (min D.args.length 8)
    | none => if wide then List.range 8 else []
  let held := match d with
    | some D => D.held
    | none => strangers
  if isTrapSlot s then ⟨s, none, [], [], []⟩
  else if isAsk callees s then
    let next := if (d.map Deal.gone).getD false then [] else [pc + 1].filter (· < len)
    ⟨s, none, next, ((regOf s).toList.map (·.toNat)) ++ given, flagsReg :: allKeys.filter fun r => !held.contains r⟩
  else if isTailAsk callees s then
    ⟨s, none, [], 30 :: (if d.isSome then given else List.range 8) ++ (if fret then [64] else []), 30 :: flagsReg :: allKeys.filter fun r => !held.contains r⟩
  else node callees len fret pc s

def outsOf (code : List Slot) : List Nat := (List.range code.length).filter fun pc => match instrAt code pc with
  | some (.br rn) => (targetsOf code pc rn).isEmpty
  | _ => false

def nodesO (callees : List Callee) (deals : List (Nat × Deal)) (wide : Bool) (code : List Slot) (fret : Bool) : Array Node :=
  let outs := outsOf code
  (aimed code (code.zipIdx.map fun (s, i) => nodeO callees deals wide code.length fret i s).toArray).mapIdx fun pc n =>
    if !outs.contains pc then n else
    let at_ := match instrAt code pc with | some (.br rn) => [rn.toNat] | _ => []
    let given := match dealAt deals pc n.slot with
      | some D => List.range (min D.args.length 8)
      | none => List.range 8
    ⟨n.slot, none, [], 30 :: at_ ++ given ++ (if fret then [64] else []), 30 :: flagsReg :: allKeys.filter fun r => !strangers.contains r⟩

def lostFrame (live8 : List Nat) (st : St) (old : Option Tmpl) (t : Tmpl) : Bool :=
  let of (t : Tmpl) (r : Nat) : Bool := hides (getR (instT [] 0 t).1.st.regs r)
  (List.range 8).any fun r => live8.contains r && (hides (getR st.regs r) || ((old.map (of · r)).getD false)) && !of t r

def isPoke (s : Slot) : Bool :=
  match s with
  | .memLo (.str ..) _ _ _ | .memLo .fstr _ _ _ => true
  | .word w => match decode w with
    | some (.str ..) | some (.stp ..) => true
    | some i => (atomOf i).isSome
    | none => match decodeDM w with
      | some (.str ..) | some (.stp ..) => true
      | some _ => false
      | none => ((decodeV w).bind vmAll).isSome || (lax w).isSome || (fans w).isSome
  | _ => false

def frameReg (b : Reg) : Bool := b.toNat == 31 || b.toNat == 29

def calm (i : Instr) : Bool :=
  let a : AddrMode → Bool := fun m => match m with
    | .unsignedOff b _ | .unscaledOff b _ | .preIdx b _ | .postIdx b _ | .regOff b _ _ _ => !frameReg b
  let p : PairAddrMode → Bool := fun m => match m with
    | .off b _ | .preIdx b _ | .postIdx b _ => !frameReg b
  match i with
  | .ldr _ _ m | .ldrs _ _ _ m | .str _ _ m => a m
  | .ldp _ _ _ m | .stp _ _ _ m => p m
  | .br _ | .adr _ _ => false
  | .b _ | .bCond _ _ | .cbz _ _ _ | .cbnz _ _ _ | .tbz _ _ _ | .tbnz _ _ _ | .ret _ => false
  | .pac (.bti _) | .pac .paciasp | .pac .autiasp => true
  | i => match atomOf i with
    | some a => !frameReg a.at_
    | none => true

def calmV (w : BitVec 32) : Bool :=
  match decodeV w with
  | some (.imm ..) | some (.dup4 ..) => true
  | some v => match vmAll v with
    | some m => match m.addr with
      | .imm b _ | .pre b _ | .post b _ | .reg b _ _ _ => !frameReg b
    | none => false
  | none => (decodeFp w).isSome || ((lax w).any fun a => !frameReg a.at_) || (fans w).any fun d => match d.vm.addr with
    | .imm b _ | .pre b _ | .post b _ | .reg b _ _ _ => !frameReg b

def calmAt (callees : List Callee) (n : Node) : Bool :=
  isAsk callees n.slot || (match n.slot with
    | .page .. | .loadD .. | .loadQ .. | .addLo .. | .adrAt .. | .memLo .. | .litAt .. | .tls .. | .gotLo .. => true
    | .word w => (decode w).isNone && (decodeDM w).isNone && ((effOf w).isSome || calmV w)
    | _ => false) || (match n.instr, n.slot with
    | some i, .word w => ((decode w).isSome || (decodeDM w).isSome) && calm i
    | _, _ => false)

def predsOf (ns : Array Node) (seen : Array Bool) (pc : Nat) : List Nat :=
  (List.range ns.size).filter fun q => seen[q]! && (ns[q]!.succ).contains pc

def startOf (ns : Array Node) (seen : Array Bool) (live : Array (List Nat)) (w : Nat) : Nat := Id.run do
  let mut p := w
  for _ in [0:ns.size] do
    if !(live[p]!).contains flagsReg then return p
    match predsOf ns seen p with
    | [q] => if ns[q]!.succ.length == 1 && q + 1 == p then p := q else return p
    | _ => return p
  return p

def inBody (pc : Nat) : Nat := pc + 2 ^ 32

def spanJ (ns : Array Node) (seen : Array Bool) (callees : List Callee) (wants : List Nat) (merge : Bool) (p : Nat) : Nat × Nat := Id.run do
  let mut last := (0, 0)
  let mut pc := p
  for _ in [0:ns.size] do
    if pc ≥ ns.size then return last
    if pc != p && (predsOf ns seen pc).length != 1 then return last
    if wants.contains (inBody pc) || !calmAt callees ns[pc]! then return if wants.contains pc then (pc - p, pc - p + 1) else last
    if wants.contains pc then
      last := (pc - p + 1, pc - p + 1)
      if !merge then return last
    pc := pc + 1
  return last

def reachJ (ns : Array Node) (seen : Array Bool) (callees : List Callee) (wants : List Nat) (merge : Bool) (p : Nat) : Nat :=
  (spanJ ns seen callees wants merge p).1

def cutsFor (ns : Array Node) (seen : Array Bool) (live : Array (List Nat)) (callees : List Callee) (wants base : List Nat) (merge : Bool) :
    List Nat := Id.run do
  let mut cuts := base
  for _ in [0:wants.length + 1] do
    let cov := (0 :: cuts).flatMap fun p => (List.range (spanJ ns seen callees wants merge p).2).map (p + ·)
    match (wants.filter fun w => w < ns.size && seen[w]! && !cov.contains w).mergeSort with
    | [] => return cuts.mergeSort
    | w :: _ =>
      let p := startOf ns seen live w
      let p := if cuts.contains p || p == 0 then w else p
      if cuts.contains p || p == 0 then return cuts.mergeSort
      cuts := p :: cuts
  return cuts.mergeSort

def isGlobSlot (gmap : List (Nat × Nat × Nat)) : Slot → Bool
  | .page _ k | .addLo _ _ k | .adrAt _ k | .memLo _ _ _ k | .litAt _ _ k | .tls _ _ _ k => gmap.any fun t => t.1 == k
  | .gotLo .. => true
  | _ => false

def isGotPage (code : List Slot) : Slot → Bool
  | .page _ k => gotKey code k
  | _ => false

def shiftE (d : Nat) : E → E
  | .var w i => .var w (i + d)
  | .bin o a b => .bin o (shiftE d a) (shiftE d b)
  | .shi o a k => .shi o (shiftE d a) k
  | .not a => .not (shiftE d a)
  | .low a => .low (shiftE d a)
  | .sx a => .sx (shiftE d a)
  | .mulh s a b => .mulh s (shiftE d a) (shiftE d b)
  | .bit o a => .bit o (shiftE d a)
  | .lit n => .lit n

def shiftRV (d : Nat) : RV → RV
  | .full e => .full (shiftE d e)
  | .low e => .low (shiftE d e)
  | .ptr k s e => .ptr k s (shiftE d e)
  | .ro b e => .ro b (shiftE d e)
  | .gpage k e => .gpage k (shiftE d e)
  | rv => rv

def pageAt (gmap : List (Nat × Nat × Nat)) : RV → RV
  | .gpage k _ => match gmapExpr 0 gmap k with
    | some e => .gpage k e
    | none => .junk
  | rv => rv

def instTG (held : List (Nat × RV)) (gmap : List (Nat × Nat × Nat)) (ng pc : Nat) (t : Tmpl) : Head × List String :=
  let (h, nm) := instT held pc t
  if ng = 0 then (h, nm)
  else
    ({ h with
        params := List.replicate ng .x ++ h.params
        st := { h.st with
          n := h.st.n + ng
          regs := h.st.regs.map fun (r, v) => (r, pageAt gmap (shiftRV ng v))
          cells := h.st.cells.map fun c => { c with rv := shiftRV ng c.rv } } },
      (List.range ng).map (fun m => s!"pg{m}") ++ nm)

structure Ask where
  code : List Slot
  args : List Width
  ret : Width
  callees : List Callee
  locs : List Nat := []
  fret : Bool := false
  data : List (BitVec 64) := []
  globs : List Nat := []
  gmap : List (Nat × Nat × Nat) := []
  cutMin : Nat := 6
  deals : List (Nat × Deal) := []
  edges : List (Nat × Nat) := []

def spills (ns : Array Node) (seen : Array Bool) (off : Array Int) (depth : Nat) : List Nat :=
  ((List.range ns.size).filterMap fun pc =>
    if !seen[pc]! then none else match ns[pc]!.instr with
    | some (.str .x _ (.unsignedOff 31 i)) => some (off[pc]! + depth + i.toNat * 8).toNat
    | some (.str .x _ (.unscaledOff 31 i)) => some (off[pc]! + depth + i.toInt).toNat
    | _ => none).mergeSort.eraseDups

def zonesOf (a : Ask) (ns : Array Node) (off : Array Int) (depth : Nat) : List (Nat × Nat) :=
  let seen := reachFrom ns [0] fun _ => false
  let bottom := ownBottom off depth
  let spots := starts a.code a.callees a.fret
  let low := (List.range ns.size).any fun pc => seen[pc]! && match ns[pc]!.instr with
    | some (.addSubImm .add .x rd 31 0 _) => rd != 31 && (off[pc]! + depth).toNat == bottom
    | _ => false
  let vars := (a.edges.filter fun e => e.1 ≤ depth && e.2 ≤ e.1).map fun e => (depth - e.1, depth - e.1 + e.2)
  let hull (l : List (Nat × Nat)) : List (Nat × Nat) := match l with
    | [] => []
    | r :: t => [t.foldl (fun b r => (min b.1 r.1, max b.2 r.2)) r]
  let known := hull (vars.filter fun r => r.2 - r.1 > 8 && (spots ++ if low then [bottom] else []).any fun o => r.1 ≤ o && o < r.2) ++ hull (vars.filter fun r => r.2 - r.1 > 8)
  let guess := match spots with
    | [] => []
    | o :: _ =>
      let top := spots.foldl max o
      ((spills ns seen off depth).filter (· > top)).take 2 |>.map fun h => (o, h)
  let dyn := (List.range ns.size).any fun pc => seen[pc]! && ((ns[pc]!.instr.map isDyn).getD false)
  if !dyn then []
  else ((known ++ guess).filter fun r => bottom ≤ r.1 && r.1 < r.2 && r.2 ≤ depth).eraseDups.map fun r => (r.1, r.2 - r.1)

def stuckAt (u : Fn) (room g0 : Nat) (gmap : List (Nat × Nat × Nat)) : Nat → Nat → St → Option Nat
  | 0, _, _ => none
  | j + 1, pc, st => match stepAny u room g0 gmap pc st with
    | some (st', _) => stuckAt u room g0 gmap j (pc + 1) st'
    | none => some pc

def try1 (a : Ask) (zoned merge : Bool) (wants : List Nat) (gap : Option (Nat × Nat) := none) : Except Stop OLifted := do
  let code := a.code
  let ns := nodesO a.callees a.deals false code a.fret
  let seen := reachFrom ns [0] fun _ => false
  let off := spOffs ns
  let depth := depthOf ns off a.callees
  let live := liveness ns
  let live8 := liveness (nodesO a.callees a.deals true code a.fret)
  let loops := loopHeads ns
  let joins := (List.range ns.size).filter fun pc =>
    seen[pc]! && !loops.contains pc && pc != 0 && !(live[pc]!).contains flagsReg && (List.range ns.size).foldl (fun a q => if seen[q]! then a + (ns[q]!.succ).count pc else a) 0 ≥ 2
  let sized := joins.filter fun pc =>
    let r := reachFrom ns [pc] fun q => q != pc && (loops.contains q || joins.contains q)
    r.foldl (fun a b => if b then a + 1 else a) 0 > a.cutMin
  let baseCuts := loops ++ sized
  let fanout := if a.cutMin < 1000000 then fanoutCuts ns seen joins baseCuts else []
  let cuts := cutsFor ns seen live a.callees wants (baseCuts ++ fanout) merge
  let jAt (p : Nat) : Nat := reachJ ns seen a.callees wants merge p
  let wr := written ns seen
  let outs := outsOf code
  let hasTailAsk := (List.range ns.size).any fun pc => seen[pc]! && (isTailAsk a.callees ns[pc]!.slot || outs.contains pc)
  let keep := ((List.range 31).filter fun r =>
      (calleeSaved.contains r && !(hasTailAsk && r == 30)) ||
      (!wr.contains r && !((List.range a.args.length).any fun i => a.locs.getD i i == r))) ++
    (List.range 8).map (72 + ·)
  let lo := if let some g := gap then g.1 else if zoned then max (savedEnd ns off depth) (ownBottom off depth) else 0
  let size := if let some g := gap then g.2 else if zoned then depth - lo else 0
  let sig : Sig := ⟨a.args, a.ret, depth, keep, false, a.locs, a.fret⟩
  let ng := a.globs.length
  let base : Head := ⟨0, a.args, entrySt sig⟩
  let held := heldArgs sig
  let mut tm : Array (Option Tmpl) := (cuts.map fun _ => none).toArray
  let mk (tm : Array (Option Tmpl)) : List Head :=
    base :: ((cuts.zip tm.toList).map fun (pc, t) => ((t.map fun t => (instTG held a.gmap ng pc t).1).getD ⟨pc, List.replicate ng .x, entryStG sig ng⟩))
  let mut work : List Nat := [0]
  let mut fuel := 4000
  while !work.isEmpty && fuel > 0 do
    fuel := fuel - 1
    match work with
    | [] => break
    | b :: rest =>
      work := rest
      let hs := mk tm
      let u : Fn := ⟨code, sig, lo, size, hs, a.callees, a.data, [], [], a.deals, outs⟩
      let h := hs[b]!
      let g0 := if b == 0 then a.args.length else 0
      let hb : Head := if b == 0 then { h with st := { h.st with n := h.st.n + ng } } else h
      if let some q := stuckAt u depth g0 a.gmap (jAt hb.pc) hb.pc hb.st then throw (.stuck q)
      let p ← blockO u depth (fun h _ st => .ok (.jump h (encSt st))) (jAt hb.pc) hb g0 a.gmap
      for (j, as) in Plan.jumps p.body do
        if j == 0 then throw (.badHead hb.pc 0)
        let st := decSt as
        let t0 := tmplOf (live[cuts[j - 1]!]!) st
        let t := match tm[j - 1]! with
          | none => t0
          | some t => joinT t t0
        if lostFrame (live8[cuts[j - 1]!]!) st tm[j - 1]! t then throw (.badCall cuts[j - 1]!)
        if tm[j - 1]! != some t then
          tm := tm.set! (j - 1) (some t)
          if !work.contains j then work := work ++ [j]
  let used := (List.range cuts.length).filter fun i => (tm[i]!).isSome
  let cuts' := used.map fun i => cuts[i]!
  let tm' := used.filterMap fun i => tm[i]!
  let hs := base :: ((cuts'.zip tm').map fun (pc, t) => (instTG held a.gmap ng pc t).1)
  let nm := ((List.range a.args.length).map fun i => let k := a.locs.getD i i; if k < 64 then s!"x{k}" else s!"d{k - 64}") ::
    ((cuts'.zip tm').map fun (pc, t) => (instTG held a.gmap ng pc t).2)
  let o : OFn := ⟨⟨code, sig, lo, size, hs, a.callees, a.data, [], [], a.deals, outs⟩, hs.map fun h => jAt h.pc, depth, a.globs, a.gmap⟩
  let blocks ← (List.range hs.length).mapM fun h => o.block h
  return ⟨o, blocks, nm⟩

def lookKey : A64Run.Look → Nat
  | .g r => r.toNat
  | .d r | .q r => vkey r
  | .fl => flagsReg

def murky (w : BitVec 32) : Bool :=
  (effOf w).isSome && ((decode w).isNone && match decodeFp w with
    | some i => (floatV (fun _ _ => some (.lit 0)) (fun _ => some (.lit 0)) (fun _ => some .tt) i).isNone
    | none => match decodeV w with
      | some (.mask ..) | some (.imm ..) => false
      | _ => true)

partial def dirty (ns : Array Node) (reads : Array (List Nat)) : List Nat := Id.run do
  let n := ns.size
  let mut inn : Array (List Nat) := Array.replicate n []
  let mut hit : Array Bool := Array.replicate n false
  let mut work : List Nat := List.range n
  while !work.isEmpty do
    match work with
    | [] => break
    | pc :: t =>
      work := t
      let nd := ns[pc]!
      let have_ := inn[pc]!
      if reads[pc]!.any have_.contains then hit := hit.set! pc true
      let rest := have_.filter fun r => !nd.dfn.contains r && !reads[pc]!.contains r
      let made := match nd.slot with
        | .word w => if murky w then effKeys w else []
        | _ => []
      let out := made ++ rest
      for s in nd.succ do
        let add := out.filter fun r => !(inn[s]!).contains r
        if !add.isEmpty then
          inn := inn.set! s (add ++ inn[s]!)
          if !work.contains s then work := s :: work
  return (List.range n).filter fun pc => hit[pc]!

def wantsOf (a : Ask) : List Nat :=
  let ns := nodesO a.callees a.deals false a.code a.fret
  let sig : Sig := ⟨a.args, a.ret, 0, [], false, a.locs, a.fret⟩
  let u : Fn := ⟨a.code, sig, 0, 0, [], a.callees, a.data, [], [], a.deals, outsOf a.code⟩
  dirty ns ((List.range ns.size).map fun pc => (readsAt u pc).map lookKey).toArray

def readsSome (a : Ask) (pc : Nat) : Bool :=
  let sig : Sig := ⟨a.args, a.ret, 0, [], false, a.locs, a.fret⟩
  !(readsAt ⟨a.code, sig, 0, 0, [], a.callees, a.data, [], [], a.deals, outsOf a.code⟩ pc).isEmpty

def grow (a : Ask) (zoned merge : Bool) (gap : Option (Nat × Nat) := none) : Nat → List Nat → Except Stop OLifted
  | 0, wants => try1 a zoned merge wants gap
  | fuel + 1, wants => match try1 a zoned merge wants gap with
    | .ok l => .ok l
    | .error (.stuck p) =>
      if wants.contains (inBody p) then .error (.stuck p)
      else match grow a zoned merge gap fuel (inBody p :: wants.filter (· != p)) with
        | .ok l => .ok l
        | .error e' => .error (match e' with | .badHead .. => .stuck p | _ => e')
    | .error e =>
      let s := a.code[e.pc]?
      if !wants.contains e.pc && ((s.map isPoke).getD false || readsSome a e.pc) then
        match grow a zoned merge gap fuel (e.pc :: wants) with
        | .ok l => .ok l
        | .error e' => .error (match e' with | .badHead .. | .stuck _ => e | _ => e')
      else .error e

def isTpSlot : Slot → Bool
  | .word w => ((decode w).bind tpReg).isSome
  | _ => false

def firstOk (a : Ask) (wants : List Nat) : List (Bool × Bool × Option (Nat × Nat)) → Option Stop → Except Stop OLifted
  | [], e => .error (e.getD .fuel)
  | (z, m, g) :: t, best => match grow a z m g (2 * a.code.length) wants with
    | .ok l => .ok l
    | .error e => firstOk a wants t (match best with | none => some e | some b => if e.pc > b.pc then some e else some b)

def firm (u : Fn) : Bool :=
  let ns := nodesO u.callees u.deals false u.code u.sig.fret
  let off := spOffs ns
  let depth := depthOf ns off u.callees
  let hi := u.lo + u.size
  (hi == depth || (savedSpans ns off depth).any fun s => s.1 == hi) && (spotsOf ns off depth).all fun s => u.lo ≤ s && s < hi

def planO (a : Ask) : Except Stop OLifted :=
  let outs := outsOf a.code
  let w0 := (a.code.zipIdx.filter fun (s, i) => isAsk a.callees s || isTailAsk a.callees s || outs.contains i || isGlobSlot a.gmap s || isTpSlot s && !noTls a.code || isGotPage a.code s).map (·.2)
  let w0 := w0 ++ (wantsOf a).filter fun w => !w0.contains w
  let ns := nodesO a.callees a.deals false a.code a.fret
  let off := spOffs ns
  let depth := depthOf ns off a.callees
  let gaps := (gapsOf ns off depth).take 2 ++ spotGaps ns off depth
  let first := match belowPtr ns off depth with | some g => [(true, true, some g), (true, false, some g)] | none => []
  let tight := (zonesOf a ns off depth).flatMap fun g => [(true, true, some g), (true, false, some g)]
  let near := if a.deals.isEmpty then [] else
    (lentZones ns (reachFrom ns [0] fun _ => false) off depth).map fun z => (z.1, z.2 - z.1)
  firstOk a w0 ([(false, true, none), (false, false, none)] ++ tight ++ first ++ [(true, true, none), (true, false, none)] ++
    (near ++ gaps).flatMap fun g => [(true, true, some g), (true, false, some g)]) none

end A64Run.OutPlan

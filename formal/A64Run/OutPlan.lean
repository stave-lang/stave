import A64Run.Emit
import A64Run.OutSound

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

def isAsk (callees : List Callee) (s : Slot) : Bool :=
  match s with
  | .call g => (callees[g]?).isNone
  | _ => false

def isTailAsk (callees : List Callee) (s : Slot) : Bool :=
  match s with
  | .tail g => (callees[g]?).isNone
  | _ => false

def nodeO (callees : List Callee) (len : Nat) (fret : Bool) (pc : Nat) (s : Slot) : Node :=
  if isAsk callees s then
    ⟨s, none, [pc + 1].filter (· < len), [], flagsReg :: allKeys.filter fun r => !strangers.contains r⟩
  else if isTailAsk callees s then
    ⟨s, none, [], 30 :: List.range 8 ++ (if fret then [64] else []), 30 :: flagsReg :: allKeys.filter fun r => !strangers.contains r⟩
  else node callees len fret pc s

def isPoke (s : Slot) : Bool :=
  match s with
  | .memLo (.str ..) _ _ _ | .memLo .fstr _ _ _ => true
  | .word w => match decode w with
    | some (.str ..) | some (.stp ..) => true
    | some _ => false
    | none => match decodeDM w with
      | some (.str ..) | some (.stp ..) => true
      | _ => false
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
  | .b _ | .bCond _ _ | .cbz _ _ _ | .cbnz _ _ _ | .tbz _ _ _ | .tbnz _ _ _ | .ret _ => false
  | .pac (.bti _) | .pac .paciasp | .pac .autiasp => true
  | _ => true

def calmAt (callees : List Callee) (n : Node) : Bool :=
  isAsk callees n.slot || (match n.slot with
    | .page .. | .addLo .. | .adrAt .. | .memLo .. | .litAt .. => true
    | .word w => (decode w).isNone && (decodeDM w).isNone && (decodeV w).isNone && (decodeFp w).isSome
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

def reachJ (ns : Array Node) (seen : Array Bool) (callees : List Callee) (wants : List Nat) (merge : Bool) (p : Nat) : Nat := Id.run do
  let mut last := 0
  let mut pc := p
  for _ in [0:ns.size] do
    if pc ≥ ns.size then return last
    if pc != p && (predsOf ns seen pc).length != 1 then return last
    if !calmAt callees ns[pc]! then return last
    if wants.contains pc then
      last := pc - p + 1
      if !merge then return last
    pc := pc + 1
  return last

def cutsFor (ns : Array Node) (seen : Array Bool) (live : Array (List Nat)) (callees : List Callee) (wants base : List Nat) (merge : Bool) :
    List Nat := Id.run do
  let mut cuts := base
  for _ in [0:wants.length + 1] do
    let cov := (0 :: cuts).flatMap fun p => (List.range (reachJ ns seen callees wants merge p)).map (p + ·)
    match (wants.filter fun w => seen[w]! && !cov.contains w).mergeSort with
    | [] => return cuts.mergeSort
    | w :: _ =>
      let p := startOf ns seen live w
      if cuts.contains p || p == 0 then return cuts.mergeSort
      cuts := p :: cuts
  return cuts.mergeSort

def isGlobSlot (gmap : List (Nat × Nat × Nat)) : Slot → Bool
  | .page _ k | .addLo _ _ k | .adrAt _ k | .memLo _ _ _ k | .litAt _ _ k => gmap.any fun t => t.1 == k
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

def instTG (held : List (Nat × RV)) (ng pc : Nat) (t : Tmpl) : Head × List String :=
  let (h, nm) := instT held pc t
  if ng = 0 then (h, nm)
  else
    ({ h with
        params := List.replicate ng .x ++ h.params
        st := { h.st with
          n := h.st.n + ng
          regs := h.st.regs.map fun (r, v) => (r, shiftRV ng v)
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

def try1 (a : Ask) (zoned merge : Bool) (wants : List Nat) : Except Stop OLifted := do
  let code := a.code
  let ns := (code.zipIdx.map fun (s, i) => nodeO a.callees code.length a.fret i s).toArray
  let seen := reachFrom ns [0] fun _ => false
  let off := spOffs ns
  let depth := depthOf ns off a.callees
  let live := liveness ns
  let loops := loopHeads ns
  let joins := (List.range ns.size).filter fun pc =>
    seen[pc]! && !loops.contains pc && pc != 0 && !(live[pc]!).contains flagsReg && (predsOf ns seen pc).length ≥ 2
  let sized := joins.filter fun pc =>
    let r := reachFrom ns [pc] fun q => q != pc && (loops.contains q || joins.contains q)
    r.foldl (fun a b => if b then a + 1 else a) 0 > a.cutMin
  let cuts := cutsFor ns seen live a.callees wants (loops ++ sized) merge
  let jAt (p : Nat) : Nat := reachJ ns seen a.callees wants merge p
  let wr := written ns seen
  let hasTailAsk := (List.range ns.size).any fun pc => seen[pc]! && isTailAsk a.callees ns[pc]!.slot
  let keep := ((List.range 31).filter fun r =>
      (calleeSaved.contains r && !(hasTailAsk && r == 30)) ||
      (!wr.contains r && !((List.range a.args.length).any fun i => a.locs.getD i i == r))) ++
    (List.range 8).map (72 + ·)
  let dyn := (List.range ns.size).any fun pc => seen[pc]! && ((ns[pc]!.instr.map isDyn).getD false)
  let lo := if zoned then max (savedEnd ns off depth) (ownBottom off depth) else 0
  let size := if zoned && dyn then depth - lo else if zoned then depth - lo else 0
  let sig : Sig := ⟨a.args, a.ret, depth, keep, false, a.locs, a.fret⟩
  let ng := a.globs.length
  let base : Head := ⟨0, a.args, entrySt sig⟩
  let held := heldArgs sig
  let mut tm : Array (Option Tmpl) := (cuts.map fun _ => none).toArray
  let mk (tm : Array (Option Tmpl)) : List Head :=
    base :: ((cuts.zip tm.toList).map fun (pc, t) => ((t.map fun t => (instTG held ng pc t).1).getD ⟨pc, List.replicate ng .x, entryStG sig ng⟩))
  let mut work : List Nat := [0]
  let mut fuel := 4000
  while !work.isEmpty && fuel > 0 do
    fuel := fuel - 1
    match work with
    | [] => break
    | b :: rest =>
      work := rest
      let hs := mk tm
      let u : Fn := ⟨code, sig, lo, size, hs, a.callees, a.data, [], []⟩
      let h := hs[b]!
      let g0 := if b == 0 then a.args.length else 0
      let hb : Head := if b == 0 then { h with st := { h.st with n := h.st.n + ng } } else h
      let p ← blockO u depth (fun h _ st => .ok (.jump h (encSt st))) (jAt hb.pc) hb g0 a.gmap
      for (j, as) in Plan.jumps p.body do
        if j == 0 then throw (.badHead hb.pc 0)
        let st := decSt as
        let t0 := tmplOf (live[cuts[j - 1]!]!) st
        let t := match tm[j - 1]! with
          | none => t0
          | some t => joinT t t0
        if tm[j - 1]! != some t then
          tm := tm.set! (j - 1) (some t)
          if !work.contains j then work := work ++ [j]
  let used := (List.range cuts.length).filter fun i => (tm[i]!).isSome
  let cuts' := used.map fun i => cuts[i]!
  let tm' := used.filterMap fun i => tm[i]!
  let hs := base :: ((cuts'.zip tm').map fun (pc, t) => (instTG held ng pc t).1)
  let nm := ((List.range a.args.length).map fun i => let k := a.locs.getD i i; if k < 64 then s!"x{k}" else s!"d{k - 64}") ::
    ((cuts'.zip tm').map fun (pc, t) => (instTG held ng pc t).2)
  let o : OFn := ⟨⟨code, sig, lo, size, hs, a.callees, a.data, [], []⟩, hs.map fun h => jAt h.pc, depth, a.globs, a.gmap⟩
  let blocks ← (List.range hs.length).mapM fun h => o.block h
  return ⟨o, blocks, nm⟩

def grow (a : Ask) (zoned merge : Bool) : Nat → List Nat → Except Stop OLifted
  | 0, wants => try1 a zoned merge wants
  | fuel + 1, wants => match try1 a zoned merge wants with
    | .ok l => .ok l
    | .error e =>
      let s := a.code[e.pc]?
      if !wants.contains e.pc && ((s.map isPoke).getD false) then
        match grow a zoned merge fuel (e.pc :: wants) with
        | .ok l => .ok l
        | .error e' => .error (match e' with | .badHead .. => e | _ => e')
      else .error e

def planO (a : Ask) : Except Stop OLifted :=
  let w0 := (a.code.zipIdx.filter fun (s, _) => isAsk a.callees s || isTailAsk a.callees s || isGlobSlot a.gmap s).map (·.2)
  let runs := [(false, true), (false, false), (true, true), (true, false)].map fun (z, m) => grow a z m a.code.length w0
  match runs.find? fun r => match r with | .ok _ => true | _ => false with
  | some r => r
  | none => (runs.foldl (fun (b : Option Stop) r => match r, b with
      | .error e, none => some e
      | .error e, some e' => if e.pc > e'.pc then some e else some e'
      | _, b => b) none).elim (.error .fuel) .error

end A64Run.OutPlan

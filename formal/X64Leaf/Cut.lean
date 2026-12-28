import X64Leaf.Sym.Flow
import X64Leaf.Apart
import A64Leaf.BlockSound

set_option autoImplicit false

namespace X64Leaf

open A64Leaf (Code TrapEnv SymExpr SymWrite RepMode isScalarTy isNarrowSigned canonizeExpr)

structure BlockStart where
  ss : SymState
  env : List (Ir.Vid × Ir.Ty × SymExpr)
  nn : List Nat
  ci : List (Nat × Bool × Nat)

namespace Cuts

def widIdx : X64.Width → Nat
  | .b => 0
  | .w => 1
  | .d => 2
  | .q => 3

def widOf : Nat → X64.Width
  | 0 => .b
  | 1 => .w
  | 2 => .d
  | _ => .q

def slotVar (below : Nat) (wd : X64.Width) : Nat := 40000 + 8 * below + widIdx wd

def argVar (off : Nat) (wd : X64.Width) : Nat := 40004 + 8 * off + widIdx wd

def relE (rel : Int) : SymExpr := .bin .add .x (.var entryVar) (.const (BitVec.ofInt 64 rel))

def frameW (rel : Int) (wd : X64.Width) (v : SymExpr) : SymWrite := ⟨0, .frame, relE rel, mwOf wd, v⟩

def widthOfSize : Nat → Option X64.Width
  | 1 => some .b
  | 2 => some .w
  | 4 => some .d
  | 8 => some .q
  | _ => none

def placeHint (fr : Frame) (lh : A64Leaf.LocHint) : Option CutPlace :=
  match lh.place with
  | .regX idx => if h : idx < 16 then some (.reg ⟨idx, h⟩) else none
  | .slotFp off size =>
    if off < 0 then (widthOfSize size).map (fun wd => .slot off.natAbs wd)
    else if 16 ≤ off then (widthOfSize size).map (fun wd => .arg (off.natAbs - 16) wd) else none
  | .const v => some (.const v)
  | .slotAddr off => some (.addr (fr.low + (off : Int)))
  | _ => none

def modeOf (T : Ir.Types) (t : Ir.Ty) (low : Bool) : CutPlace → RepMode
  | .reg _ => if low then .lowBits else .canon
  | .slot _ .q => .canon
  | .slot _ _ => if isNarrowSigned T t then .lowBits else .canon
  | .arg _ .q => .canon
  | .arg _ _ => if isNarrowSigned T t then .lowBits else .canon
  | _ => .canon

def bindParam (T : Ir.Types) (fr : Frame) (hint : A64Leaf.FnHint) (off : Nat) (p : Ir.Vid × Ir.Ty) : Option CutBinding :=
  let at_ := hint.locs.find? (fun lh => lh.val == p.1 && decide (lh.lo ≤ off) && decide (off < lh.hi))
  match at_.or (hint.locs.find? (fun lh => lh.val == p.1 && lh.lo == off)) with
  | none => none
  | some lh => (placeHint fr lh).map (fun pl => { vid := p.1, ty := p.2, place := pl, mode := modeOf T p.2 lh.low pl })

def entryBinds (fr : Frame) (ps : List (Ir.Vid × Ir.Ty)) : List CutBinding :=
  ps.zipIdx.filterMap (fun p => (fr.argPlace ps.length p.2).map
    fun pl => { vid := p.1.1, ty := p.1.2, place := pl, mode := .canon })

def stackBinds (inn : Nat) (ps : List (Ir.Vid × Ir.Ty)) : List CutBinding :=
  (List.range (inn / 8)).filterMap fun k =>
    (ps[argRegs.length + k]?).map fun p => { vid := p.1, ty := p.2, place := .arg (8 * k) .q, mode := .canon }

def isHop (b : Ir.Block) : Bool :=
  b.insts.size == 0 && match b.term with
    | .br _ | .ret _ => true
    | _ => false

def factsOf (M : Ir.Module) (hint : A64Leaf.FnHint) (f : Ir.FnId) (blocks : Array Ir.Block) : A64Leaf.Facts.Table :=
  if hint.facts then A64Leaf.Facts.infer (Pairs.litsOf 8) Range.weaker Pairs.apart M f blocks else #[]

def blockCut (T : Ir.Types) (fr : Frame) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv) (blocks : Array Ir.Block)
    (facts : A64Leaf.Facts.Table) :
    A64Leaf.BlockHint → Option CutSpec
  | .bypassed _ => none
  | .atPc bi off =>
    match blocks[bi]? with
    | none => none
    | some b =>
      let pc := c.base + BitVec.ofNat 64 off
      if bi == 0 || (isHop b && !hint.keep.contains bi) || (decodeTrapStub c tenv pc).isSome then none
      else some { blk := bi, pc := pc, bindings := b.params.filterMap (bindParam T fr hint off),
                  facts := facts.at bi }

end Cuts

open Cuts in
def resolveCuts (M : Ir.Module) (c : Code) (hint : A64Leaf.FnHint) (tenv : TrapEnv) (f : Ir.FnId) (inn : Nat := 0) :
    Except Refusal (Frame × List CutSpec) :=
  let fr := { frameOfHint hint with inn := inn }
  if let some r := hint.relocs.head? then .error (.ir (.hasReloc r.off r.kind))
  else if hint.altEntry.isSome then .error (.fn "frame" "second entry")
  else if hint.frame.total != 16 + hint.frame.locals + hint.frame.below then .error (.fn "frame" "realigned")
  else if !fr.ok then .error (.fn "frame" "not of the known form")
  else if decide (4096 ≤ fr.locals) && !fr.climbed c then .error (.fn "frame" "a large frame without a probe of each page")
  else if !isLeafTarget M.tab.target then .error (.fn "target" M.tab.target)
  else if c.base.toNat % 16 != 0 then .error (.fn "cuts" "code not aligned")
  else
    match M.body? f with
    | none => .error (.ir (.missingBody f))
    | some blocks =>
      match blocks[0]? with
      | none => .error (.ir (.missingBody f))
      | some b0 =>
        if !decide (b0.params.map Prod.fst).Nodup then .error (.fn "cuts" "a parameter twice")
        else .ok (fr, { blk := 0, pc := c.base, bindings := entryBinds fr b0.params ++ stackBinds inn b0.params } ::
          hint.blocks.filterMap (blockCut M.tab.types fr c hint tenv blocks (factsOf M hint f blocks)))

namespace Cuts

def entryRegs (r : X64.Reg) : SymExpr :=
  if r = X64.Reg.rsp then .var entryVar
  else if r ∈ calleeSaved then .var (origVar r)
  else .var (regVar r)

def bodyRegs (fr : Frame) (r : X64.Reg) : SymExpr :=
  if r = X64.Reg.rsp then relE fr.bodySp
  else if r = X64.Reg.rbp then relE (-8)
  else if r ∈ savable ∧ r ∉ fr.saved.map Prod.fst then .var (origVar r)
  else .var (regVar r)

def placeExpr (regs : X64.Reg → SymExpr) : CutPlace → SymExpr
  | .reg r => regs r
  | .slot below wd => .var (slotVar below wd)
  | .const v => .const v
  | .addr rel => slotE rel
  | .arg off wd => .var (argVar off wd)

def slotWrite (b : CutBinding) : Option SymWrite :=
  match b.place with
  | .slot below wd => some (frameW (Frame.slot below) wd (.var (slotVar below wd)))
  | .arg off wd => some (frameW (Frame.arg off) wd (.var (argVar off wd)))
  | _ => none

def entryWrites : List SymWrite := [frameW 0 .q (.var retVar)]

def bodyWrites (fr : Frame) : List SymWrite :=
  fr.saved.map (fun p => frameW (Frame.slot p.2) .q (.var (origVar p.1))) ++
    frameW (-8) .q (.var (origVar X64.Reg.rbp)) :: entryWrites

def bindEnv (T : Ir.Types) (regs : X64.Reg → SymExpr) (b : CutBinding) : Ir.Vid × Ir.Ty × SymExpr :=
  (b.vid, b.ty, canonizeExpr T b.ty b.mode (placeExpr regs b.place))

def bindNn (T : Ir.Types) (regs : X64.Reg → SymExpr) (b : CutBinding) : Option Nat :=
  match placeExpr regs b.place, b.mode, T.key b.ty with
  | .var id, .canon, .int false bw => if bw.bits < 64 then some id else none
  | .var id, .canon, .bool => some id
  | .var id, .canon, .char => some id
  | _, _, _ => none

def bindCi (T : Ir.Types) (regs : X64.Reg → SymExpr) (b : CutBinding) : Option (Nat × Bool × Nat) :=
  match placeExpr regs b.place, b.mode, T.key b.ty with
  | .var id, .canon, .int s bw => if bw.bits < 64 then some (id, s, bw.bits) else none
  | .var id, .canon, .bool => some (id, false, 1)
  | .var id, .canon, .char => some (id, false, 32)
  | _, _, _ => none

def startState (T : Ir.Types) (fr : Frame) (cs : CutSpec) : SymState :=
  let regs := if cs.blk = 0 then entryRegs else bodyRegs fr
  { regs := regs
    xmm := fun r => (.var (xmmVar r false), .var (xmmVar r true))
    pc := cs.pc
    flags := .unknown
    memId := 0
    writes := cs.bindings.filterMap slotWrite ++ (if cs.blk = 0 then entryWrites else bodyWrites fr)
    reads := []
    path := .tt
    steps := 0
    ci := cs.bindings.filterMap (bindCi T regs) }

end Cuts

open Cuts in
def startBlock (M : Ir.Module) (fr : Frame) (cs : CutSpec) : Except Refusal BlockStart :=
  let ss := startState M.tab.types fr cs
  let env := cs.bindings.map (bindEnv M.tab.types ss.regs)
  .ok { ss := { ss with path := A64Leaf.Facts.startPath env cs.facts }
        env := env
        nn := cs.bindings.filterMap (bindNn M.tab.types ss.regs)
        ci := ss.ci }

end X64Leaf

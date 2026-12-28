import PtxLeaf.Edge
import Ir.Typed
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep Reg SReg Instr Opnd Func Stmt)

structure Guess where
  starts : List (Option Nat)
  fails : List (Nat × Nat)
  inv : List (List (Reg × E))
  err : Reg
  seq : Reg
  shared : Bool
  prog : Bool := false
  ret : Option (Ir.Ty × String) := none
  slots : List ((String × Nat) × E) := []
deriving Repr

deriving instance Repr for Sy

def mkCx (M : Ir.Module) (bs : Array Ir.Block) (fn : Func) (g : Guess) : Cx :=
  let defs := bs.toList.flatMap Ir.Block.defs
  let starts := g.starts.toArray
  let invs := g.inv.toArray
  { K := ⟨M.tab.types, fun x => defs.lookup x⟩, fn := fn, blocks := bs,
    start := fun b => (starts[b]?).join,
    fail := fun pc => g.fails.lookup pc,
    stop := fun pc => g.fails.any (·.1 == pc) || g.starts.contains (some pc),
    inv := fun b => invs.getD b [],
    live := fun b => ((starts[b]?).join).isSome,
    err := g.err, seq := g.seq, prog := g.prog, ret := g.ret, slots := g.slots }

namespace Infer

def clsOf (T : Ir.Types) (t : Ir.Ty) : Option (Ptx.Cls × Nat) :=
  match T.key t with
  | .bool => some (.pred, 1)
  | .int _ w => if w.bits ≤ 16 then some (.b16, 16) else if w.bits = 32 then some (.b32, 32) else some (.b64, 64)
  | .char => some (.b32, 32)
  | .float .f32 => some (.f32, 32)
  | .float .f64 => some (.f64, 64)
  | .ref _ u | .ptr _ u => if T.wide u then none else some (.b64, 64)
  | _ => none

def homes (T : Ir.Types) (defs : List (Ir.Vid × Ir.Ty)) : List (Reg × E) :=
  let sorted := (defs.toArray.qsort (·.1 < ·.1)).toList
  (sorted.foldl (fun (acc : List (Ptx.Cls × Nat) × List (Reg × E)) d =>
    match clsOf T d.2 with
    | some (c, n) =>
      let k := (acc.1.lookup c).getD 0
      ((c, k + 1) :: acc.1.filter (·.1 != c), (⟨c, k⟩, .v d.1 n) :: acc.2)
    | none => acc) ([], [])).2.reverse

def stubs (fn : Func) : List (Nat × Nat) :=
  (List.range fn.body.size).filterMap fun pc =>
    match (fn.body[pc]? : Option Stmt), (fn.body[pc + 1]? : Option Stmt) with
    | some (.label l), some (.instr none (.mov .u32 _ (.imm (.dec v)))) =>
      if l.startsWith "$L__FAIL_" && l != "$L__FAIL_DONE" then some (pc, v.toNat) else none
    | _, _ => none

def pairs (fn : Func) : List (Nat × Nat) :=
  (List.range fn.body.size).filterMap fun pc =>
    match (fn.body[pc]? : Option Stmt), (fn.body[pc + 1]? : Option Stmt), (fn.body[pc + 2]? : Option Stmt) with
    | some (.label l), some (.instr none (.mov .u32 _ (.imm (.dec k)))), some (.instr none (.mov .u32 _ (.imm (.dec s)))) =>
      if l.startsWith "$L__FAIL_" then some (pc, s.toNat * 16 + k.toNat) else none
    | _, _, _ => none

def first (fn : Func) : Option (Reg × Reg) := do
  let e ← (fn.body.toList.findSome? fun | .instr none (.ld none .param .u64 [d] _) => some d | _ => none)
  let s ← (fn.body.toList.findSome? fun | .instr none (.cvt none .u32 .u64 d _) => some d | _ => none)
  pure (e, s)

def hasShared (fn : Func) : Bool := fn.body.any fun
  | .instr (some _) (.st none .shared _ _ _) => true
  | _ => false

def arms (c : Cx) (w : Ir.IntW) (x : E) (d : Ir.Target) : List (Int × Ir.Target) → Sy → List (Ir.Target × Sy)
  | [], y => (c.go y).toList.map (d, ·)
  | (z, t) :: cs, y =>
    let e := mkCmp .eq (regW w.bits) x (.k (W (regW w.bits) z))
    if e = .k 0#64 then arms c w x d cs y
    else if e = .k 1#64 then (c.go y).toList.map (t, ·)
    else match c.branch y e with
      | some (a, b) => ((c.go a).toList.map (t, ·)) ++ arms c w x d cs b
      | none => []

def exits (c : Cx) (t : Ir.Term) : List Ir.Inst → Sy → List (Ir.Target × Sy)
  | [], y => match t with
    | .br t => (c.go y).toList.map (t, ·)
    | .cbr o a b => match (c.K.boolArg o).bind (c.branch y) with
      | some (ya, yb) => ((c.go ya).toList.map (a, ·)) ++ ((c.go yb).toList.map (b, ·))
      | none => []
    | .switch o cs d => match c.scrut o with
      | some (_, w, x) => arms c w x d cs y
      | none => []
    | _ => []
  | i :: is, y => match c.inst y i with
    | some (some z) => exits c t is z
    | _ => []

def meets (c : Cx) (z : Sy) (t : Ir.Target) (ps : List (Ir.Vid × Ir.Ty)) (p : Reg × E) : Bool :=
  match p.2.subst (fun x n => match Cx.argOf ps t.args x with
    | some o => c.anyArg n o
    | none => some (.v x n)) with
  | some e => z.holds p.1 (z.norm e)
  | none => false

structure Work where
  inv : Array (Option (List (Reg × E)))
  todo : List Nat

def visit (mk : Array (Option (List (Reg × E))) → Cx) (all : List (Reg × E)) (w : Work) : Work :=
  match w.todo with
  | [] => w
  | b :: rest =>
    let c := mk w.inv
    match c.start b, c.blocks[b]? with
    | some pc, some k =>
      (exits c k.term k.insts.toList ⟨pc + 1, c.inv b, [], c.slots⟩).foldl (fun w e =>
        let t := e.1.blk
        let ps := ((c.blocks[t]?).map (·.params)).getD []
        let old := (w.inv[t]?).join
        let new := (old.getD all).filter (meets c e.2 e.1 ps)
        if old.isSome && new.length == (old.getD []).length then w
        else ⟨w.inv.setIfInBounds t (some new), if w.todo.contains t then w.todo else w.todo ++ [t]⟩) ⟨w.inv, rest⟩
    | _, _ => ⟨w.inv, rest⟩

def solve (mk : Array (Option (List (Reg × E))) → Cx) (all : List (Reg × E)) : Nat → Work → Work
  | 0, w => w
  | n + 1, w => if w.todo.isEmpty then w else solve mk all n (visit mk all w)

def fixpoint (M : Ir.Module) (bs : Array Ir.Block) (fn : Func) (g : Guess) (more : List (Reg × E)) : Guess :=
  let all := homes M.tab.types (bs.toList.flatMap Ir.Block.defs)
  let ps := ((bs[0]?).map (·.params)).getD []
  let mk := fun inv => mkCx M bs fn { g with inv := inv.toList.map (·.getD []) }
  let inv0 := all.filter fun p => match p.2 with | .v x _ => ps.any (·.1 == x) | _ => false
  let n := bs.size
  let w := solve mk (all ++ more) (n * 20 + 50) ⟨((Array.replicate n none).setIfInBounds 0 (some (inv0 ++ more))), [0]⟩
  { g with inv := w.inv.toList.map (·.getD []) }

def starts (bs : Array Ir.Block) (fn : Func) : List (Option Nat) := (List.range bs.size).map fun b => fn.target s!"$L__BB{b}"

def spills (c : Cx) (b : Ir.Block) (shared : Bool) : List ((String × Nat) × E) :=
  let y0 : Option Sy := if c.prog then some ⟨0, [], [], []⟩ else do
    c.mayClear shared ⟨← c.gate b.params.length, [(c.err, .par 0), (c.seq, seqE)], [], []⟩
  ((y0.bind fun y => c.args b.params c.fn.head.params y).map (·.slots)).getD []

def withSpills (M : Ir.Module) (bs : Array Ir.Block) (fn : Func) (g : Guess) : Guess :=
  { g with slots := ((bs[0]?).map fun b => spills (mkCx M bs fn g) b g.shared).getD [] }

def guess (M : Ir.Module) (bs : Array Ir.Block) (fn : Func) : Option Guess := do
  let (err, seq) ← first fn
  pure (fixpoint M bs fn (withSpills M bs fn ⟨starts bs fn, stubs fn, [], err, seq, hasShared fn, false, none, []⟩) [(err, E.par 0), (seq, seqE)])

def guessFunc (M : Ir.Module) (f : Nat) (bs : Array Ir.Block) (fn : Func) : Guess :=
  let ret := match (M.head? f).bind (·.ret), fn.head.rets with
    | some t, [d] => some (t, d.name)
    | _, _ => none
  fixpoint M bs fn (withSpills M bs fn ⟨starts bs fn, pairs fn, [], default, default, false, true, ret, []⟩) []

end Infer

namespace Cx

def why (c : Cx) (b : Nat) (t : Ir.Term) : Nat → List Ir.Inst → Sy → Option String
  | _, [], y => if c.term y t then none else some s!"b{b} terminator, statement {y.pc}"
  | n, i :: is, y => match c.inst y i with
    | none => some (if (low c.K i).isSome || i.op == .load || i.op == .store
      then s!"b{b} instruction {n}, statement {((c.go y).map (·.pc)).getD y.pc}: {repr i.op} differs" else s!"b{b} instruction {n}: {repr i.op} not covered")
    | some none => none
    | some (some z) => why c b t (n + 1) is z

def coldTrace (c : Cx) (pc code : Nat) : String :=
  let d := c.free
  let y0 : Sy := ⟨pc, [(c.err, .par 0), (c.seq, seqE)], [], []⟩
  match d.branch y0 (.cmp .eq 64 (.par 0) (.k 0#64)) with
  | none => s!"first test {repr (d.go y0)}"
  | some (_, y1) => match d.ldg y1 .u64 0 curE with
    | none => s!"load {repr (d.go y1)}"
    | some y2 => match d.branch y2 (.cmp .ltU 64 curE (keyE code)) with
      | none => s!"key wanted {repr (keyE code)} have {repr (d.go y2)}"
      | some (_, y3) => match d.stg y3 .u32 8 seqE with
        | none => s!"store {repr ((d.go y3).map (·.pc))}"
        | some y4 => match d.least y4 (keyE code) with
          | none => "atomic"
          | some _ => "end"

def reason (c : Cx) (g : Guess) (trap : String) : Option String :=
  match c.blocks[0]? with
  | none => some "no block"
  | some b0 =>
    if let some q := (b0.params.zip c.fn.head.params).find? fun q => !decide (Sized c.K.T q.1.2 q.2) then
      some s!"parameter {q.2.name}: declared with another size or alignment"
    else if !g.prog && g.shared && !flagged c.fn then some "declaration of the shared word"
    else if g.prog && !c.enter b0 then some "parameters"
    else if !g.prog && !c.open_ b0 g.shared then some (match c.gate b0.params.length with
      | none => "prologue: launch test"
      | some n => s!"prologue: shared word or parameters after statement {n}")
    else match g.fails.find? fun p => if g.prog then !c.tell trap p.1 p.2 else !c.cold p.1 p.2 with
    | some p => some (if g.prog then s!"trap call of statement {p.1}" else s!"failure path of statement {p.1}: {c.coldTrace p.1 p.2}")
    | none => (List.range c.blocks.size).findSome? fun b =>
      if c.live b then match c.start b, c.blocks[b]? with
        | some pc, some k => c.why b k.term 0 k.insts.toList ⟨pc + 1, c.inv b, [], c.slots⟩
        | _, _ => some s!"b{b}"
      else none

end Cx

end PtxLeaf

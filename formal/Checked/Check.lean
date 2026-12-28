import Checked.IR
import Checked.Witness
import Checked.Util

/-!
# The witness checker

A function-by-function transcription of `compiler/ir/src/wcheck.stv`. Each definition names the
wcheck function it follows; tests come in wcheck's order, so a rejection carries wcheck's
reject code. Differences, all on the side of rejecting more:

- Error locations (`err_inst`, `err_edge`, `Rejected`) are not kept: a rejection is its code.
- The sources ASSERT, GETTER, ENSURES and ARG read a callee's body or summary; they reject here
  (RJ_SOURCE). So do call rows (`cp`, `cr`) whose callee is not the fn itself, as in
  `check_func`.
- Loops that terminate in wcheck because each step consumes a block or a list entry take a
  fuel argument here that is at least their step count: `reachWl` pops each block at most
  once and gets `nb + 1`; `dfsVisit` descends at most `nb` levels of the `dom` forest (a block
  in `seen` is not entered again) and gets `nb + 1`; `runsOk` consumes an entry per step and
  gets the list's length. These bounds are not proved; running out rejects, so they bear only
  on completeness.
- `sortTerms` is an insertion sort where wcheck uses a gap insertion sort. Soundness holds for
  every order of the terms (`runsOk_lin`), so it needs only that wcheck's sort permutes its
  input; that is read off its code (it only moves elements), not proved.

One difference goes the other way: `new_cx` also rejects a body with a branch to block 0 from
any block (RJ_ENTRY), and `newCx` does not. The theorems assume `WF.noEntryPred` instead, so they
speak only of bodies that pass that test.
-/

namespace Checked

open W128

abbrev E := Except Nat

def chk (c : Bool) (e : Nat) : E Unit := if c then .ok () else .error e

structure Goal where
  a : Node
  b : Node
  w : W128
deriving DecidableEq, Repr

structure Goals where
  n : Nat
  g0 : Goal
  g1 : Goal
deriving DecidableEq, Repr

structure ValOff where
  n : Node
  k : W128
deriving DecidableEq, Repr

/-- One coefficient of the linear form `proves` cancels. -/
structure CTerm where
  n : Node
  c : W128
deriving DecidableEq, Repr

/-- `Stated`: the `(from, to, w)` triples one source states, at most four. -/
abbrev Triple := Node × Node × W128

-- Stated.push
def push (st : List Triple) (f t : Node) (w : W128) : List Triple :=
  if st.length ≥ 4 then st else st ++ [(f, t, w)]

-- Stated.has
def has (st : List Triple) (f t : Node) (w : W128) : Bool :=
  st.any (fun x => x.1 == f && x.2.1 == t && x.2.2 == w)

-- int_of_ty
def intOfTy (M : Module) (t : Nat) : Bool × Bool × Nat :=
  match M.types[t]? with
  | some r => if r.tag = TK_INT then (true, r.a = 1, intWidth r.b) else (false, false, 0)
  | none => (false, false, 0)

-- le_goal
def leGoal (a b : ValOff) (sub1 : W128) : E Goal := do
  let d ← addSub b.k a.k true RJ_OPERAND
  let w ← addSub d sub1 true RJ_OPERAND
  pure ⟨a.n, b.n, w⟩

-- konst
def konst (consts : List Const) (o : Opnd) : Option W128 :=
  match o with
  | .const c =>
    match consts[c]? with
    | some (.int w) => if w.hi == 0 || w.hi == ONES || (w.hi == 1 && w.lo == 0) then some w else none
    | _ => none
  | _ => none

/-! ## The CFG and its dominance certificate (`new_cx`) -/

/-- Marks `v` reached; a newly reached block joins the worklist. -/
def reachStep (acc : (Nat → Bool) × List Nat) (v : Nat) : (Nat → Bool) × List Nat :=
  if acc.1 v then acc else (upd acc.1 v true, v :: acc.2)

/-- The worklist of `new_cx` (lines 226-251). A target out of range rejects. -/
def reachWl (succ : Nat → List Nat) (nb : Nat) : Nat → List Nat → (Nat → Bool) → E (Nat → Bool)
  | _, [], r => .ok r
  | 0, _ :: _, _ => .error RJ_CFG
  | n + 1, u :: work, r =>
    if (succ u).any (· ≥ nb) then .error RJ_CFG
    else
      let acc := (succ u).foldl reachStep (r, [])
      reachWl succ nb n (acc.2 ++ work) acc.1

/-- Edges from reachable blocks into `v`, with "is the `then` target". `in_count[v]` is their
number; `in_from[v]` and `in_then[v]` are read only when there is one. -/
def inEdges (bs : List Block) (reach : Nat → Bool) (v : Nat) : List (Nat × Bool) :=
  (List.range bs.length).flatMap (fun u =>
    if reach u then (((blockAt bs u).term.succsThen).filter (·.1 == v)).map (fun p => (u, p.2)) else [])

/-- The DFS of `new_cx` (lines 263-283) over the child lists of the `dom` forest. `seen` lists
the visited blocks; the test `d ∈ seen` never holds on a forest and bounds the walk. -/
structure Dfs where
  clock : Nat
  pre : Nat → Nat
  post : Nat → Nat
  seen : List Nat

/-- `head`/`next` child lists: block `v` is a child of `dom[v]`, later blocks first. -/
def children (dom : List Nat) (reach : Nat → Bool) (nb p : Nat) : List Nat :=
  ((List.range nb).filter (fun v => 1 ≤ v && reach v && dom.getD v NONE == p)).reverse

def dfsVisit (ch : Nat → List Nat) : Nat → Nat → Dfs → E Dfs
  | 0, _, _ => .error RJ_CFG
  | n + 1, c, s => do
    let s1 : Dfs := { s with pre := upd s.pre c s.clock, clock := s.clock + 1, seen := s.seen ++ [c] }
    let s2 ← (ch c).foldlM (fun s d => if d ∈ s.seen then .ok s else dfsVisit ch n d s) s1
    pure { s2 with post := upd s2.post c s2.clock, clock := s2.clock + 1 }

structure Cx where
  M : Module
  f : Nat
  fn : Fn
  bs : List Block
  nb : Nat
  nv : Nat
  /-- `inst_row` / `block_of`: body-local instruction `q` is `(block, index, inst)`. -/
  fl : List (Nat × Nat × Inst)
  defInst : Nat → Option Nat
  defBlk : Nat → Option Nat
  reach : Nat → Bool
  inCount : Nat → Nat
  inFrom : Nat → Option Nat
  inThen : Nat → Bool
  pre : Nat → Nat
  post : Nat → Nat
  retOk : Bool
  retSigned : Bool
  retBits : Nat
  assume : Bool

def Cx.ni (cx : Cx) : Nat := cx.fl.length

/-- `def_blk`: the first block with `v` as a param. -/
def defBlkOf (bs : List Block) (nv v : Nat) : Option Nat :=
  if v < nv then (List.range bs.length).find? (fun b => v ∈ (blockAt bs b).params) else none

/-- `def_inst`: the first instruction with result `v`, unless a block up to its own has `v`
as a param (lines 209-224). -/
def defInstOf (bs : List Block) (nv v : Nat) : Option Nat :=
  if v < nv then
    (flat bs).findIdx? (fun x => x.2.2.res == some v && !(List.range (x.1 + 1)).any (fun b => v ∈ (blockAt bs b).params))
  else none

-- new_cx
def newCx (M : Module) (w : FnWitness) : E Cx := do
  let f := w.func
  let some fn := M.fns[f]? | .error RJ_CFG
  let some bs := fn.body | .error RJ_CFG
  let nb := bs.length
  chk (nb != 0 && w.dom.length == nb) RJ_CFG
  let nv := fn.valTy.length
  let succ := fun u => (blockAt bs u).term.succs
  let reach ← reachWl succ nb (nb + 1) [0] (upd (fun _ => false) 0 true)
  let dom := fun v => w.dom.getD v NONE
  chk (dom 0 == 0) RJ_CFG
  chk ((List.range nb).all (fun v => v == 0 || !reach v || (dom v < nb && dom v != v && reach (dom v)))) RJ_CFG
  let d ← dfsVisit (children w.dom reach nb) (nb + 1) 0 ⟨0, fun _ => 0, fun _ => 0, []⟩
  chk (d.seen.length == ((List.range nb).filter reach).length) RJ_CFG
  chk ((List.range nb).all (fun u => !reach u || (succ u).all (fun t =>
    dom t < nb && reach (dom t) && d.pre (dom t) ≤ d.pre u && d.post u ≤ d.post (dom t)))) RJ_CFG
  let r := match fn.ret with | some t => intOfTy M t | none => (false, false, 0)
  pure {
    M := M, f := f, fn := fn, bs := bs, nb := nb, nv := nv, fl := flat bs,
    defInst := defInstOf bs nv, defBlk := defBlkOf bs nv, reach := reach,
    inCount := fun v => (inEdges bs reach v).length,
    inFrom := fun v => ((inEdges bs reach v).head?).map (·.1),
    inThen := fun v => (((inEdges bs reach v).head?).map (·.2)).getD false,
    pre := d.pre, post := d.post, retOk := r.1, retSigned := r.2.1, retBits := r.2.2, assume := false }

namespace Cx

variable (cx : Cx)

-- encloses
def encloses (a b : Nat) : Bool :=
  a < cx.nb && b < cx.nb && cx.reach a && cx.reach b && cx.pre a ≤ cx.pre b && cx.post b ≤ cx.post a

-- before
def before (q blk inst : Nat) : Bool :=
  match cx.fl[q]? with
  | none => false
  | some (bi, _, _) => if bi == blk then decide (q < inst) && cx.encloses bi bi else cx.encloses bi blk

def instAt (q : Nat) : Option Inst := (cx.fl[q]?).map (·.2.2)

def valTy (v : Nat) : Nat := cx.fn.valTy.getD v 0

-- int_ty_of
def intTyOf (v : Nat) : Bool × Bool × Nat := if v ≥ cx.nv then (false, false, 0) else intOfTy cx.M (cx.valTy v)

-- top_of
def topOf (v : Nat) : Option W128 :=
  let t := cx.intTyOf v
  if !t.1 || t.2.1 then none else some (intRange false t.2.2).2

def kst (o : Opnd) : Option W128 := konst cx.fn.consts o

-- arith_k
def arithK (o : Opnd) (sgn : Bool) (bits : Nat) : Option W128 :=
  match cx.kst o with
  | some c => if fits sgn bits c then some c else none
  | none => none

-- vo
def vo (o : Opnd) (chkT : Bool) (sgn : Bool) (bits : Nat) : E ValOff :=
  match o with
  | .val id =>
    let t := cx.intTyOf id
    if t.1 && (if chkT then t.2.1 == sgn && t.2.2 == bits else !t.2.1) then .ok ⟨nodeVal id, zero⟩ else .error RJ_OPERAND
  | _ =>
    match cx.kst o with
    | some c => if (if chkT then fits sgn bits c else !c.negBit) then .ok ⟨NZERO, c⟩ else .error RJ_OPERAND
    | none => .error RJ_OPERAND

-- u_op
def uOp (o : Opnd) : E ValOff := cx.vo o false false 0
-- t_op
def tOp (o : Opnd) (sgn : Bool) (bits : Nat) : E ValOff := cx.vo o true sgn bits

-- typed_op
def typedOp (o : Opnd) (top : W128) : E ValOff := do
  let v ← cx.uOp o
  if v.n.k == ND_ZERO && lt top v.k then .error RJ_OPERAND else .ok v

-- opnd_info: 2 an int value, 1 a constant, 0 neither
def opndInfo (o : Opnd) : Nat × Bool × Nat × W128 :=
  match o with
  | .val id =>
    let t := cx.intTyOf id
    if t.1 then (2, t.2.1, t.2.2, zero) else (0, false, 0, zero)
  | _ =>
    match cx.kst o with
    | some c => (1, false, 0, c)
    | none => (0, false, 0, zero)

def vidOf : Opnd → Nat
  | .val v => v
  | _ => 0

-- pair: both an int value or a constant, values of one int type; a constant must fit the
-- other operand's type. The flag: the type is unsigned.
def pair (x y : Opnd) : E (ValOff × ValOff × Bool) :=
  match cx.opndInfo x, cx.opndInfo y with
  | (2, s1, b1, _), (2, s2, b2, _) =>
    if s1 != s2 || b1 != b2 then .error RJ_OPERAND
    else .ok (⟨nodeVal (vidOf x), zero⟩, ⟨nodeVal (vidOf y), zero⟩, !s1)
  | (1, _, _, c1), (1, _, _, c2) => .ok (⟨NZERO, c1⟩, ⟨NZERO, c2⟩, false)
  | (2, s, b, _), (1, _, _, c2) =>
    if !fits s b c2 then .error RJ_OPERAND else .ok (⟨nodeVal (vidOf x), zero⟩, ⟨NZERO, c2⟩, !s)
  | (1, _, _, c1), (2, s, b, _) =>
    if !fits s b c1 then .error RJ_OPERAND else .ok (⟨NZERO, c1⟩, ⟨nodeVal (vidOf y), zero⟩, !s)
  | _, _ => .error RJ_OPERAND

-- push_subsat
def pushSubsat (px py : ValOff) (sop : Opnd) (isRhs : Bool) (st : List Triple) : List Triple :=
  match sop with
  | .val h =>
    if h ≥ cx.nv then st else
    match (cx.defInst h).bind cx.instAt with
    | some I =>
      if I.op != .subSat then st else
      match I.args with
      | [a0, a1] =>
        match cx.topOf h, cx.kst a1 with
        | some _, some c =>
          if c.negBit then st else
          match cx.uOp a0 with
          | .ok nn =>
            if isRhs then push st px.n nn.n (addRaw (subRaw (subRaw nn.k c) px.k) neg1)
            else push st nn.n py.n (subRaw (addRaw py.k c) nn.k)
          | .error _ => st
        | _, _ => st
      | _ => st
    | none => st
  | _ => st

-- shared_param: the type of `p` when `p` is an entry param of type `&T`, T not UnsafeCell
def sharedParam (p : Nat) : Option Nat :=
  match cx.M.cell with
  | none => none
  | some cell =>
    if p ∉ (blockAt cx.bs 0).params then none else
    let t := cx.valTy p
    match cx.M.types[t]? with
    | some r =>
      if r.tag == TK_REF && r.a == 0 then
        match cx.M.types[r.b]? with
        | some ri => if ri.tag == TK_ADT && ri.a == cell then none else some t
        | none => none
      else none
    | none => none

-- defined_span
def definedSpan (q blk inst : Nat) : E (Nat × Inst) :=
  match cx.fl[q]? with
  | none => .error RJ_SOURCE
  | some (_, _, I) =>
    match I.res with
    | none => .error RJ_SOURCE
    | some v => if !cx.before q blk inst then .error RJ_REGION else .ok (v, I)

-- contract: the failure call `q` of a contract check, its branch block and condition
def contract (q : Nat) : Option (Nat × Opnd) :=
  match cx.fl[q]? with
  | some (fb, i, I) =>
    if I.op != .call then none else
    match I.args with
    | .func g :: _ =>
      match cx.M.fns[g]? with
      | some gf =>
        if !(gf.known.contractFailed && I.res.isNone && I.ty.isNone) then none else
        let B := blockAt cx.bs fb
        if fb == 0 || fb ≥ cx.nb || i != 0 || B.insts.length != 1 || B.term != .unreachable || !cx.reach fb ||
            cx.inCount fb != 1 || cx.inThen fb then none
        else
          match cx.inFrom fb with
          | some p =>
            match (blockAt cx.bs p).term with
            | .cbr c t _ f _ => if f == fb && t != fb then some (p, c) else none
            | _ => none
          | none => none
      | none => none
    | _ => none
  | none => none

-- strip_nots
def stripNots : Nat → Opnd → Bool → Bool × Opnd × Bool
  | 0, o, flip => (false, o, flip)
  | n + 1, o, flip =>
    match o with
    | .val v =>
      match (if v < cx.nv then cx.defInst v else none) with
      | none => (false, o, flip)
      | some d =>
        match cx.instAt d with
        | none => (false, o, flip)
        | some I =>
          if I.op != .not then (true, o, flip) else
          match I.args with
          | [a] => stripNots n a (!flip)
          | _ => (false, o, flip)
    | _ => (true, o, flip)

-- bool_const
def boolConst (cond : Opnd) : Option Bool :=
  let r := cx.stripNots (NOT_DEPTH + 1) cond false
  if !r.1 then none else
  match r.2.1 with
  | .const c =>
    match cx.kst (.const c) with
    | some w => if w.hi == 0 && w.lo ≤ 1 then some ((w.lo != 0) != r.2.2) else none
    | none => none
  | _ => none

/-- Compare ops as wcheck numbers them: `r ^ 1` negates (0 LT / 1 GE, 2 LE / 3 GT, 4 EQ / 5 NE). -/
def relOf : Op → Nat
  | .lt => 0 | .ge => 1 | .le => 2 | .gt => 3 | .eq => 4 | .ne => 5 | _ => 255

def negRel (r : Nat) : Nat := if r % 2 == 0 then r + 1 else r - 1

-- compare
def compare (cond : Opnd) (holdsIn : Bool) : E (Nat × Opnd × Opnd) :=
  let r := cx.stripNots (NOT_DEPTH + 1) cond holdsIn
  match r.1, r.2.1 with
  | true, .val v =>
    match (cx.defInst v).bind cx.instAt with
    | some I =>
      match I.args with
      | [x, y] => if relOf I.op == 255 then .error RJ_SOURCE else .ok (if r.2.2 then relOf I.op else negRel (relOf I.op), x, y)
      | _ => .error RJ_SOURCE
    | none => .error RJ_SOURCE
  | _, _ => .error RJ_SOURCE

-- read_check: the point, goals and jump block of check `q`
def readCheck (q : Nat) : E (Nat × Nat × Goals × Option Nat) :=
  match cx.fl[q]? with
  | none => .error RJ_NOT_A_CHECK
  | some (bk, _, I) =>
    if !cx.encloses bk bk then .error RJ_NOT_A_CHECK
    else if I.op == .checkBounds then
      match I.args with
      | [o0, o1] => do
        let a ← cx.uOp o0
        let b ← cx.uOp o1
        let g ← leGoal a b one
        .ok (bk, q, ⟨1, g, g⟩, none)
      | _ => .error RJ_NOT_A_CHECK
    else
      match (if I.op == .call then cx.contract q else none) with
      | none => .error RJ_NOT_A_CHECK
      | some (p, cond) =>
        match cx.boolConst cond with
        | some bval =>
          let g : Goal := ⟨NZERO, NZERO, if bval then zero else neg1⟩
          .ok (p, END, ⟨1, g, g⟩, some p)
        | none => do
          let (rel, ox, oy) ← cx.compare cond true
          let (x, y, _) ← cx.pair ox oy
          if rel == 4 then do
            let g0 ← leGoal x y zero
            let g1 ← leGoal y x zero
            .ok (p, END, ⟨2, g0, g1⟩, some p)
          -- `v != v` of one operand never holds: its goal is `v < v`.
          else if rel == 5 then
            if ox != oy then .error RJ_GOAL
            else do
              let g ← leGoal x y one
              .ok (p, END, ⟨1, g, g⟩, some p)
          else do
            let g ← leGoal (if rel % 2 == 0 then x else y) (if rel % 2 == 0 then y else x)
              (if rel == 0 || rel == 3 then one else zero)
            .ok (p, END, ⟨1, g, g⟩, some p)

-- cmp_stated
def cmpStated (x y : Opnd) (isLt : Bool) (st : List Triple) : E (List Triple) := do
  let (px, py, ut) ← cx.pair x y
  let st := push st px.n py.n (if isLt then addRaw (subRaw py.k px.k) neg1 else subRaw py.k px.k)
  .ok (if ut then cx.pushSubsat px py (if isLt then y else x) isLt st else st)

def apartStated (x y : Opnd) (st : List Triple) : List Triple :=
  match x with
  | .val v =>
    match cx.kst y with
    | some c => if c.hi == 0 && c.lo == 0 && (cx.topOf v).isSome then push st NZERO (nodeVal v) neg1 else st
    | none => st
  | _ => st

-- cond
def cond (c : Opnd) (holds : Bool) (st : List Triple) : E (List Triple) := do
  let (rel, x, y) ← cx.compare c holds
  if rel < 4 then
    cx.cmpStated (if rel % 2 == 0 then x else y) (if rel % 2 == 0 then y else x) (rel == 0 || rel == 3) st
  else if rel == 4 then do
    let st ← cx.cmpStated x y false st
    cx.cmpStated y x false st
  -- `v != v` of one operand never holds, so `v < v` holds wherever it does.
  else if rel == 5 && x == y then cx.cmpStated x y true st
  else .ok (cx.apartStated y x (cx.apartStated x y st))

end Cx

-- push_eq_k
def pushEqK (st : List Triple) (a : Node) (o : ValOff) (c : W128) (sub : Bool) : List Triple :=
  let kc := if sub then subRaw o.k c else addRaw o.k c
  push (push st a o.n kc) o.n a (negRaw kc)

-- push_pair_eq
def pushPairEq (st : List Triple) (a b : Node) : List Triple := pushEqK st a ⟨b, zero⟩ zero false

namespace Cx

variable (cx : Cx)

/-- `ret_blocks`: reachable blocks ending in `ret`, in order. -/
def retBlocks : List Nat :=
  (List.range cx.nb).filter (fun u => cx.reach u && (match (blockAt cx.bs u).term with | .ret _ => true | _ => false))

-- direct_call: callee, its arguments (after the callee operand), result
def directCall (q : Nat) : Option (Nat × List Opnd × Option Nat) :=
  match cx.instAt q with
  | some I =>
    if I.op != .call then none else
    match I.args with
    | .func g :: rest => some (g, rest, I.res)
    | _ => none
  | none => none

-- sum_term. `res` is the `ret` operand (`isCall = false`) or the call's result (`isCall`).
def sumTerm (isCall : Bool) (targ : Nat) (args : List Opnd) (res : Option Opnd) (tk ti : Nat) : E ValOff :=
  let err := if isCall then RJ_CALL else RJ_SUMMARY
  if tk == TM_ZERO then .ok ⟨NZERO, zero⟩
  else if tk == TM_PARAM && !isCall then
    match (blockAt cx.bs 0).params[ti]? with
    | some p => if (cx.intTyOf p).1 then .ok ⟨nodeVal p, zero⟩ else .error err
    | none => .error err
  else if tk == TM_PARAM then
    match cx.M.fns[targ]? with
    | some g =>
      match g.body with
      | some (gb :: _) =>
        match gb.params[ti]? with
        | some cp =>
          if cp ≥ g.valTy.length then .error err else
          match args[ti]? with
          | some a =>
            let t := intOfTy cx.M (g.valTy.getD cp 0)
            if t.1 then cx.tOp a t.2.1 t.2.2 else .error err
          | none => .error err
        | none => .error err
      | _ => .error err
    | none => .error err
  else if tk == TM_LENPARAM && !isCall then
    match (blockAt cx.bs 0).params[ti]? with
    | some p => .ok ⟨nodeLen p, zero⟩
    | none => .error err
  else if tk == TM_LENPARAM then
    match args[ti]? with
    | some (.val v) => .ok ⟨nodeLen v, zero⟩
    | some _ => .error RJ_OPERAND
    | none => .error err
  else
    match res with
    | none => .error (if isCall then RJ_SOURCE else err)
    | some r =>
      if tk != TM_RESULT && tk != TM_LENRESULT then .error err
      else if tk == TM_RESULT && !isCall then (if cx.retOk then cx.tOp r cx.retSigned cx.retBits else .error err)
      else if tk == TM_RESULT then
        (match r with
         | .val v => if (cx.intTyOf v).1 then .ok ⟨nodeVal v, zero⟩ else .error RJ_OPERAND
         | _ => .error RJ_OPERAND)
      else
        match r with
        | .val v => .ok ⟨nodeLen v, zero⟩
        | _ => .error err

-- sum_goal
def sumGoal (isCall : Bool) (targ : Nat) (args : List Opnd) (res : Option Opnd) (row : SumRow) : E Goal := do
  if isCall then
    match cx.M.fns[targ]? with
    | some g => chk g.body.isSome RJ_CALL
    | none => .error RJ_CALL
  let a ← cx.sumTerm isCall targ args res row.ak row.ai
  let b ← cx.sumTerm isCall targ args res row.bk row.bi
  let w1 ← addSub row.w b.k false RJ_OVERFLOW
  let w2 ← addSub w1 a.k true RJ_OVERFLOW
  pure ⟨a.n, b.n, w2⟩

-- pre_goal
def preGoal (s : FnWitness) (isCall : Bool) (targ : Nat) (args : List Opnd) (k : Nat) : E Goal :=
  match s.pre[k]? with
  | some row => cx.sumGoal isCall targ args none row
  | none => .error RJ_SUMMARY

-- field_node
def fieldNode (v p fidx : Nat) : E (List Triple) :=
  if !(cx.intTyOf v).1 then .error RJ_OPERAND else .ok (pushPairEq [] (nodeVal v) ⟨ND_FIELD, p, fidx⟩)

/-! The sources of `edge` (lines 572-689), one function each. -/

-- BRANCH: the condition of the only `cbr` into block `t`, which encloses the point
def stBranch (t blk : Nat) : E (List Triple) :=
  let u := if 0 < t && t < cx.nb && cx.reach t && cx.inCount t == 1 then cx.inFrom t else none
  match u with
  | none => .error RJ_SOURCE
  | some u =>
    match (blockAt cx.bs u).term with
    | .cbr c _ _ _ _ => if !cx.encloses t blk then .error RJ_REGION else cx.cond c (cx.inThen t) []
    | _ => .error RJ_SOURCE

-- CHECK: an earlier `check.bounds`
def stCheck (q blk inst : Nat) : E (List Triple) :=
  match cx.instAt q with
  | some I =>
    if I.op != .checkBounds then .error RJ_SOURCE else
    match I.args with
    | [o0, o1] =>
      if !cx.before q blk inst then .error RJ_REGION else do
      let px ← cx.uOp o0
      let py ← cx.uOp o1
      let g ← leGoal px py one
      let st := push [] g.a g.b g.w
      match cx.pair o0 o1 with
      | .ok (_, _, true) => .ok (cx.pushSubsat px px o1 true st)
      | _ => .ok st
    | _ => .error RJ_SOURCE
  | none => .error RJ_SOURCE

-- RANGE: `v` is defined before the point
def availAt (v blk inst : Nat) : Bool :=
  match cx.defInst v with
  | some di => cx.before di blk inst
  | none =>
    match cx.defBlk v with
    | some db => cx.encloses db blk
    | none => false

-- RANGE: the bounds of an int type
def stRange (v blk inst : Nat) : E (List Triple) :=
  if !(cx.intTyOf v).1 then .error RJ_OPERAND
  else if !cx.availAt v blk inst then .error RJ_REGION
  else .ok (push (push [] NZERO (nodeVal v) (negRaw (intRange (cx.intTyOf v).2.1 (cx.intTyOf v).2.2).1))
    (nodeVal v) NZERO (intRange (cx.intTyOf v).2.1 (cx.intTyOf v).2.2).2)

-- REQUIRES: a pre row, inside the summary check
def stRequires (w : FnWitness) (k : Nat) : E (List Triple) :=
  if !cx.assume || k ≥ w.pre.length then .error RJ_SOURCE else do
  let g ← cx.preGoal w false 0 [] k
  .ok (push [] g.a g.b g.w)

-- ARITH: `v = x + c`, `v = x - c`
def arithXC (v : Nat) (I : Inst) (o0 o1 : Opnd) : E (List Triple) :=
  match cx.arithK o1 (cx.intTyOf v).2.1 (cx.intTyOf v).2.2 with
  | some cy =>
    if I.op == .add || I.op == .sub then do
      let xo ← cx.tOp o0 (cx.intTyOf v).2.1 (cx.intTyOf v).2.2
      .ok (pushEqK [] (nodeVal v) xo cy (I.op == .sub))
    else .ok []
  | none => .ok []

-- ARITH: `v = c + y`
def arithCY (v : Nat) (I : Inst) (o0 o1 : Opnd) (st : List Triple) : E (List Triple) :=
  match (if I.op == .add then cx.arithK o0 (cx.intTyOf v).2.1 (cx.intTyOf v).2.2 else none) with
  | some c0 => do
    let yo ← cx.tOp o1 (cx.intTyOf v).2.1 (cx.intTyOf v).2.2
    .ok (pushEqK st (nodeVal v) yo c0 false)
  | none => .ok st

def stArith (v : Nat) (I : Inst) : E (List Triple) :=
  if !(cx.intTyOf v).1 then .error RJ_OPERAND else
  match I.args with
  | [o0, o1] => do
    let st ← cx.arithXC v I o0 o1
    let st ← cx.arithCY v I o0 o1 st
    if st.length == 0 then .error RJ_SOURCE else .ok st
  | _ => .error RJ_SOURCE

-- SLICE_LEN: `v = slice.len s`
def stSliceLen (v : Nat) (I : Inst) : E (List Triple) :=
  match I.args with
  | [.val s] =>
    if I.op != .sliceLen then .error RJ_SOURCE
    else if (cx.topOf v).isNone then .error RJ_OPERAND
    else .ok (pushPairEq [] (nodeVal v) (nodeLen s))
  | _ => .error RJ_SOURCE

-- SLICE_MAKE: `len(v) = n`
def stSliceMake (v : Nat) (I : Inst) : E (List Triple) :=
  match I.args with
  | [_, o1] =>
    if I.op != .sliceMake then .error RJ_SOURCE else do
    let n ← cx.uOp o1
    .ok (pushEqK [] (nodeLen v) n zero false)
  | _ => .error RJ_SOURCE

-- SUB_SAT: `v = sub.sat x c` is at least `x - c`
def stSubSat (v : Nat) (I : Inst) : E (List Triple) :=
  match I.args with
  | [o0, o1] =>
    match cx.kst o1 with
    | some c =>
      if I.op != .subSat || c.negBit then .error RJ_SOURCE
      else if (cx.topOf v).isNone then .error RJ_OPERAND
      else do
        let pn ← cx.uOp o0
        .ok (push [] pn.n (nodeVal v) (subRaw c pn.k))
    | none => .error RJ_SOURCE
  | _ => .error RJ_SOURCE

def stShift (v : Nat) (o0 o1 : Opnd) (top : W128) (st : List Triple) : List Triple :=
  match cx.kst o1, cx.tOp o0 false (cx.intTyOf v).2.2 with
  | some cy, .ok _ =>
    if cy.hi == 0 && cy.lo.toNat < (cx.intTyOf v).2.2 && top.hi == 0 then push st (nodeVal v) NZERO ⟨0, top.lo >>> cy.lo⟩ else st
  | _, _ => st

def stBits (v : Nat) (I : Inst) : E (List Triple) :=
  match cx.topOf v with
  | none => .error RJ_OPERAND
  | some top =>
    match I.args with
    | [o0, o1] =>
      if !(I.op == .and || I.op == .rem || I.op == .shr) then .error RJ_SOURCE else do
      let px ← cx.typedOp o0 top
      if I.op == .shr then .ok (cx.stShift v o0 o1 top (push [] (nodeVal v) px.n px.k)) else do
      let py ← cx.typedOp o1 top
      if I.op == .rem && py.n.k == ND_ZERO && lt py.k one then .error RJ_SOURCE
      else .ok (push (push [] (nodeVal v) px.n px.k) (nodeVal v) py.n (if I.op == .and then py.k else addRaw py.k neg1))
    | _ => .error RJ_SOURCE

-- CAST: a widening cast keeps the value
def castWidens (tv tx : Bool × Bool × Nat) : Bool :=
  (tv.2.1 == tx.2.1 && tv.2.2 ≥ tx.2.2) || (!tx.2.1 && tv.2.1 && tv.2.2 > tx.2.2)

def stCast (v : Nat) (I : Inst) : E (List Triple) :=
  match I.args with
  | [.val x] =>
    if !(I.op == .cast || I.op == .castWrap || I.op == .castSat) then .error RJ_SOURCE
    else if !(cx.intTyOf v).1 || !(cx.intTyOf x).1 then .error RJ_OPERAND
    else if !castWidens (cx.intTyOf v) (cx.intTyOf x) then .error RJ_SOURCE
    else .ok (pushPairEq [] (nodeVal v) (nodeVal x))
  | _ => .error RJ_SOURCE

-- FIELD_LOAD: a load of field `k` of a shared-reference entry param
def stFieldLoad (v : Nat) (I : Inst) : E (List Triple) :=
  if I.op != .load then .error RJ_SOURCE else
  match I.args with
  | [.val a] =>
    match (if a < cx.nv then cx.defInst a else none) with
    | some fa =>
      match cx.instAt fa with
      | some FI =>
        if FI.op != .addrField then .error RJ_SOURCE else
        match FI.args with
        | [.val p, ko] =>
          match cx.sharedParam p with
          | some _ =>
            match cx.kst ko with
            | some fk => if fk.hi != 0 || fk.lo.toNat > 0xffffffff then .error RJ_SOURCE else cx.fieldNode v p fk.lo.toNat
            | none => .error RJ_SOURCE
          | none => .error RJ_SOURCE
        | _ => .error RJ_SOURCE
      | none => .error RJ_SOURCE
    | none => .error RJ_SOURCE
  | _ => .error RJ_SOURCE

/-- The triples source `e` states at point `(blk, inst)` (`edge`, lines 572-689). -/
def stated (w : FnWitness) (e : WEdge) (blk inst : Nat) : E (List Triple) :=
  let sk := e.sk
  let sa := e.sa
  if sk == SRC_BRANCH then cx.stBranch sa blk
  else if sk == SRC_ASSERT then .error RJ_SOURCE
  else if sk == SRC_CHECK then cx.stCheck sa blk inst
  else if sk == SRC_RANGE then cx.stRange sa blk inst
  else if sk == SRC_REQUIRES then cx.stRequires w sa
  else if sk == SRC_ENSURES || sk == SRC_ARG then .error RJ_SOURCE
  else do
    let (v, I) ← cx.definedSpan sa blk inst
    if sk == SRC_ARITH then cx.stArith v I
    else if sk == SRC_SLICE_LEN then cx.stSliceLen v I
    else if sk == SRC_SLICE_MAKE then cx.stSliceMake v I
    else if sk == SRC_SUB_SAT then cx.stSubSat v I
    else if sk == SRC_BITS then cx.stBits v I
    else if sk == SRC_CAST then cx.stCast v I
    else if sk == SRC_FIELD_LOAD then cx.stFieldLoad v I
    else .error RJ_SOURCE

-- edge
def edge (w : FnWitness) (ei blk inst : Nat) : E Unit :=
  match w.e[ei]? with
  | none => .error RJ_CHAIN
  | some e =>
    if e.sk > SRC_ARG then .error RJ_SOURCE else do
    let st ← cx.stated w e blk inst
    chk (has st e.frm e.to e.w) RJ_EDGE

end Cx

/-! ## Combining edges (`proves`) -/

def termLe (t u : CTerm) : Bool :=
  t.n.k < u.n.k || (t.n.k == u.n.k && (t.n.a < u.n.a || (t.n.a == u.n.a && t.n.b ≤ u.n.b)))

def insertT (t : CTerm) : List CTerm → List CTerm
  | [] => [t]
  | u :: us => if termLe t u then t :: u :: us else u :: insertT t us

/-- `sort_terms`; any order gives the same verdict when the sort is correct, and soundness does
not depend on the order at all. -/
def sortTerms : List CTerm → List CTerm
  | [] => []
  | t :: ts => insertT t (sortTerms ts)

/-- Consumes the run of node `n` at the head, summing its coefficients with `w_add_raw`. -/
def takeRun (n : Node) (acc : W128) : List CTerm → W128 × List CTerm
  | [] => (acc, [])
  | t :: ts => if t.n == n then takeRun n (addRaw acc t.c) ts else (acc, t :: ts)

/-- Lines 704-715: every run of equal non-ZERO nodes sums to zero. -/
def runsOk : Nat → List CTerm → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | f + 1, t :: ts =>
    let r := takeRun t.n (addRaw zero t.c) ts
    (t.n.k == ND_ZERO || r.1 == zero) && runsOk f r.2

namespace Cx

variable (cx : Cx)

/-- The edge loop of `proves` (lines 699-717): multipliers, the weighted sum, each edge. -/
def provesLoop (w : FnWitness) (blk inst : Nat) : List Nat → W128 → List CTerm → E (W128 × List CTerm)
  | [], sum, ts => .ok (sum, ts)
  | ei :: rest, sum, ts =>
    match w.e[ei]? with
    | none => .error RJ_CHAIN
    | some e => do
      chk (e.mul != 0 && e.mul ≤ MAX_MUL) RJ_EDGE
      let mw ← mulU32 e.w e.mul RJ_OVERFLOW
      let s ← addSub sum mw false RJ_OVERFLOW
      cx.edge w ei blk inst
      provesLoop w blk inst rest s (ts ++ [(⟨e.frm, ⟨0, UInt64.ofNat e.mul⟩⟩ : CTerm), ⟨e.to, negRaw ⟨0, UInt64.ofNat e.mul⟩⟩])

-- proves. Span fields are u32 in wcheck.
def proves (w : FnWitness) (g : Goal) (elo en blk inst : Nat) : E Unit := do
  chk (elo + en ≤ w.e.length && en < 2 ^ 32) RJ_CHAIN
  let (sum, ts) ← cx.provesLoop w blk inst (List.range' elo en) zero []
  let ts := ts ++ [(⟨g.a, neg1⟩ : CTerm), ⟨g.b, one⟩]
  let sorted := sortTerms ts
  chk (runsOk sorted.length sorted) RJ_CHAIN
  chk (!lt g.w sum) RJ_WEAK

-- proves_not
def provesNot (w : FnWitness) (g : Goal) (elo en blk inst why : Nat) : E Unit := do
  chk (!(g.w.hi == TOP && g.w.lo == 0)) why
  let wneg ← addSub (negRaw g.w) one true why
  cx.proves w ⟨g.b, g.a, wneg⟩ elo en blk inst

def prevOk (prev : Option Nat) (q : Nat) : Bool :=
  match prev with
  | some p => decide (p < q)
  | none => true

-- check_row
def checkRow (w : FnWitness) (r : CheckRow) (prev : Option Nat) : E (Option Nat) := do
  chk (prevOk prev r.inst) RJ_NOT_A_CHECK
  let (blk, inst, goals, jump) ← cx.readCheck r.inst
  cx.proves w goals.g0 r.elo r.en blk inst
  if goals.n == 2 then cx.proves w goals.g1 r.alo r.an blk inst else chk (r.an == 0) RJ_GOAL
  .ok jump

-- check_refuted
def checkRefuted (w : FnWitness) (r : RfRow) (prev : Option Nat) : E Unit := do
  chk (prevOk prev r.inst) RJ_NOT_A_CHECK
  chk (!(w.rm.any (·.inst == r.inst))) RJ_NOT_A_CHECK
  let (blk, inst, goals, jump) ← cx.readCheck r.inst
  chk jump.isSome RJ_NOT_A_CHECK
  chk (r.half < goals.n) RJ_GOAL
  cx.provesNot w (if r.half == 0 then goals.g0 else goals.g1) r.elo r.en blk inst RJ_OPERAND

end Cx

/-- The test loop of `exact_entry` (lines 803-809): every edge is the one REQUIRES of the
clause or an exact equality, with multiplier 1. -/
def exactLoop (w : FnWitness) (clause : Nat) : List Nat → W128 → Nat → E (W128 × Nat)
  | [], sum, cited => .ok (sum, cited)
  | ei :: rest, sum, cited =>
    match w.e[ei]? with
    | none => .error RJ_CHAIN
    | some e => do
      let isReq := e.sk == SRC_REQUIRES && e.sa == clause
      chk (isReq || e.sk == SRC_ARITH || e.sk == SRC_SLICE_LEN || e.sk == SRC_SLICE_MAKE || e.sk == SRC_CAST) RJ_SUMMARY
      chk (e.mul == 1) RJ_SUMMARY
      let s ← addSub sum e.w false RJ_OVERFLOW
      exactLoop w clause rest s (if isReq then cited + 1 else cited)

namespace Cx

variable (cx : Cx)

-- exact_entry
def exactEntry (w : FnWitness) (clause ek half : Nat) : E Unit :=
  match w.ent[ek]? with
  | none => .error RJ_SUMMARY
  | some er => do
    let (_, _, goals, _) ← cx.readCheck er.inst
    let ok := match cx.contract er.inst with
      | some (p, _) => match (blockAt cx.bs p).term with
        | .cbr _ t _ _ _ => t
        | _ => 0
      | none => 0
    let rets := cx.retBlocks
    chk (ok != 0 && ok < cx.nb && cx.inCount ok == 1 && rets.length != 0) RJ_SUMMARY
    chk (rets.all (fun r => cx.encloses ok r)) RJ_SUMMARY
    chk (half < goals.n) RJ_GOAL
    let lo := if half == 0 then er.elo else er.alo
    let n := if half == 0 then er.en else er.an
    chk (lo + n ≤ w.e.length) RJ_CHAIN
    let (sum, cited) ← exactLoop w clause (List.range' lo n) zero 0
    let gw := if half == 0 then goals.g0.w else goals.g1.w
    chk (cited == 1 && sum == gw) RJ_SUMMARY

-- safe_row
def safeRow (w : FnWitness) (r : SfRow) (prev : Option Nat) : E Unit :=
  match cx.fl[r.inst]? with
  | none => .error RJ_NOT_A_CHECK
  | some (bk, _, I) => do
    chk (prevOk prev r.inst && cx.encloses bk bk) RJ_NOT_A_CHECK
    match I.res with
    | none => .error RJ_SOURCE
    | some v =>
      let t := cx.intTyOf v
      chk t.1 RJ_OPERAND
      match I.args with
      | [o0, o1] =>
        let fy := cx.arithK o1 t.2.1 t.2.2
        let fx := cx.arithK o0 t.2.1 t.2.2
        let useX := I.op == .add && fx.isSome && fy.isNone
        chk ((I.op == .add || I.op == .sub) && (fy.isSome || useX)) RJ_SOURCE
        let vo ← cx.tOp (if useX then o1 else o0) t.2.1 t.2.2
        let rg := intRange t.2.1 t.2.2
        let kc := addRaw vo.k (if I.op == .sub then negRaw (fy.getD zero) else if useX then fx.getD zero else fy.getD zero)
        cx.proves w ⟨vo.n, NZERO, subRaw rg.2 kc⟩ r.hilo r.hin bk r.inst
        cx.proves w ⟨NZERO, vo.n, subRaw kc rg.1⟩ r.lolo r.lon bk r.inst
      | _ => .error RJ_SOURCE

/-- Rows in strictly increasing instruction order, each checked by `f`. -/
def rows {α β : Type} (key : α → Nat) (f : α → Option Nat → E β) : List α → Option Nat → E (List β)
  | [], _ => .ok []
  | r :: rs, prev => do
    let b ← f r prev
    let bs ← rows key f rs (some (key r))
    .ok (b :: bs)

/-- The pre rows that read a check (`pre_entry != NO_BLOCK`), with their index. -/
def entryRows (w : FnWitness) : List (Nat × SumRow) :=
  (w.pre.zipIdx.map (fun p => (p.2, p.1))).filter (fun p => p.2.entry != NONE)

-- check_entry
def checkEntry (w : FnWitness) : E Unit := do
  let _ ← rows (·.inst) (fun r prev => cx.checkRow w r prev) w.ent none
  let _ ← (entryRows w).mapM (fun p => cx.exactEntry w p.1 p.2.entry p.2.half)
  let _ ← rows (·.inst) (fun r prev => cx.safeRow w r prev) w.sf none
  .ok ()

/-- A reachable call of the requires-failure fn with no result and no type: the calls the
entry rows must list. -/
def isReqCall (q : Nat) : Bool :=
  match cx.directCall q, cx.fl[q]? with
  | some (g, _, res), some (bk, _, I) =>
    res.isNone && I.ty.isNone && (match cx.M.fns[g]? with | some gf => gf.known == .requiresFailed | none => false) &&
      cx.encloses bk bk
  | _, _ => false

/-- The ret operand of block `r`. -/
def retOpnd (r : Nat) : Option Opnd :=
  match (blockAt cx.bs r).term with
  | .ret o => o
  | _ => none

/-- Post rows: one span per row and reachable return, rows outer (lines 855-871). -/
def postRows (w : FnWitness) (rets : List Nat) : List (Nat × SumRow) → E Unit
  | [] => .ok ()
  | (k, row) :: rest => do
    let _ ← (rets.zipIdx).mapM (fun p => do
      let some pa := w.pa[k * rets.length + p.2]? | .error RJ_SUMMARY
      chk (pa.row == k && pa.blk == p.1) RJ_SUMMARY
      let goal ← cx.sumGoal false 0 [] (cx.retOpnd p.1) row
      cx.proves w goal pa.elo pa.en p.1 END)
    postRows w rets rest

-- summary: the post rows
def postCheck (w : FnWitness) : E Unit :=
  if w.post.length == 0 then chk (w.pa.length == 0) RJ_SUMMARY
  else do
    let rets := cx.retBlocks
    chk (rets.length != 0 && rets.length ≤ SUMMARY_RETURNS && w.pa.length == w.post.length * rets.length) RJ_SUMMARY
    cx.postRows w rets (w.post.zipIdx.map (fun p => (p.2, p.1)))

-- summary
def summary (w : FnWitness) : E Unit := do
  let _ ← (List.range w.pre.length).mapM (fun k => cx.preGoal w false 0 [] k)
  chk (!(w.ent.length == 0 && !(w.pre.length == 0 && w.sf.length == 0))) RJ_SUMMARY
  chk (w.ent.length == 0 || (List.range cx.ni).filter cx.isReqCall == w.ent.map (·.inst)) RJ_SUMMARY
  { cx with assume := true }.checkEntry w
  cx.postCheck w

/-- `entered` for `check_func`: the only summary is the fn's own, so the call must be a
reachable direct call of the fn itself, which has entry rows. -/
def entered (w : FnWitness) (q : Nat) (prev : Option Nat) : E (Nat × List Opnd × Nat) := do
  chk (prevOk prev q) RJ_CALL
  match cx.directCall q, cx.fl[q]? with
  | some (targ, args, _), some (bk, _, _) => do
    chk (cx.encloses bk bk) RJ_CALL
    chk (targ == cx.f && w.ent.length != 0) RJ_CALL
    .ok (targ, args, bk)
  | _, _ => .error RJ_CALL

-- check_call_proved
def checkCallProved (w : FnWitness) (r : CpRow) (prev : Option Nat) : E Unit := do
  let (targ, args, bk) ← cx.entered w r.inst prev
  chk (r.rn == w.pre.length && r.rlo + r.rn ≤ w.cg.length) RJ_CALL
  let _ ← (List.range r.rn).mapM (fun p => do
    let some cg := w.cg[r.rlo + p]? | .error RJ_CALL
    let pg ← cx.preGoal w true targ args p
    cx.proves w pg cg.lo cg.n bk r.inst)
  .ok ()

-- check_call_refuted
def checkCallRefuted (w : FnWitness) (r : CrRow) (prev : Option Nat) : E Unit := do
  chk (!(w.cp.any (·.inst == r.inst))) RJ_CALL
  let (targ, args, bk) ← cx.entered w r.inst prev
  match w.pre[r.row]? with
  | some row => do
    chk (row.entry != NONE) RJ_CALL
    let pg ← cx.preGoal w true targ args r.row
    cx.provesNot w pg r.elo r.en bk r.inst RJ_OVERFLOW
  | none => .error RJ_CALL

end Cx

-- check_in with no other witnesses, i.e. check_func
def checkFunc (M : Module) (w : FnWitness) : E Checked := do
  let cx ← newCx M w
  let jumps ← Cx.rows (·.inst) (fun r prev => cx.checkRow w r prev) w.rm none
  let _ ← Cx.rows (·.inst) (fun r prev => cx.checkRefuted w r prev) w.rf none
  cx.summary w
  let _ ← Cx.rows (·.inst) (fun r prev => cx.checkCallProved w r prev) w.cp none
  let _ ← Cx.rows (·.inst) (fun r prev => cx.checkCallRefuted w r prev) w.cr none
  .ok {
    func := w.func, insts := w.rm.map (·.inst), jumps := jumps.filterMap id, refuted := w.rf.map (·.inst),
    entry := w.ent.map (·.inst), safe := w.sf.map (·.inst), calls := w.cp.map (·.inst),
    callRefuted := w.cr.map (·.inst),
    hasSum := w.pre.length != 0 || w.ent.length != 0 || w.sf.length != 0 || w.post.length != 0,
    pre := w.pre, post := w.post }

end Checked

import Std.Data.HashMap
import StaveCore.Semantics

/-!
# Coverage and trap sites

`traceRun` evaluates a program like `run`, through the same operations, and counts the events
that matter for the oracle: arithmetic whose exact result leaves the type, `/` and `%` by zero
and `MIN / -1`, shift amounts by class, casts by mode and type pair, index reads and writes
out of range, `requires` outcomes, loop exits. It also records where a trap is raised (`Site`).
It only measures; the expected results come from `run`, and the driver stops on any program on
which the two disagree.

The site is the statement whose evaluation raises the trap, innermost first: a trap inside a
called fn is at the callee's statement, a trap while a `requires` clause runs is at the fn
header, and a clause that is false (`Contract`) is at the calling statement. That is where the
compiled program reports it.

Statements that only feed the result hash (`scaffoldOf`) are not counted: they would count
the hash's own `*%`, `>>` and `as%` as coverage.

`order.after-oob` marks a trap raised by an operand of a place (a later index, or the right-hand
side of an assignment) evaluated after an index of that place that is out of range and may be
known to the compiler: the model evaluates every operand before the first bounds check, the
compiler traps `Bounds` first when it knows the index. When every such index is a run-time
value (`isOpq`) the event is `order.after-oob.rt`. `discard.index.oob` marks `let _ = a[i];`
out of range with an index that is not a literal, which the compiled program lets pass when
`i` is only known at run time; with literal indices it is `discard.index.oob.lit`.
-/

namespace Oracle

open StaveCore

abbrev Counts := Std.HashMap String Nat

/-- Where a trap is raised: a statement of fn `f`, by its path (innermost first: the index in
its statement list, then the sub-list of the enclosing statement, `0` for a body or the `then`
branch, `1` for `else`, then that statement's index, ...), or the header of `f`. -/
inductive Site where
  | stmt (f : FnId) (path : List Nat)
  | header (f : FnId)
  deriving BEq, Repr, Inhabited

/-- What the tracer knows about the generated program's shape: the fn `body` whose parameter
`input` holds a value known only at run time, and the result hash variable of `body`. -/
structure Shape where
  body : FnId
  input : VarId
  hash : Option VarId

structure TS where
  counts : Counts := {}
  site : Option Site := none
  quiet : Bool := false
  shape : Option Shape := none

abbrev T := StateM TS

def tick (k : String) : T Unit :=
  modify fun s => if s.quiet then s else { s with counts := s.counts.insert k (s.counts.getD k 0 + 1) }

def rb {α β : Type} (r : Res α) (f : α → T (Res β)) : T (Res β) :=
  match r with
  | .ok a => f a
  | .trap k => pure (.trap k)
  | .stuck => pure .stuck
  | .timeout => pure .timeout

/-- The first site recorded wins: a trap ends the run, and inner statements finish first. -/
def markAt {α : Type} (st : Site) (m : T (Res α)) : T (Res α) := do
  let r ← m
  match r with
  | .trap _ => modify fun s => if s.site.isSome then s else { s with site := some st }
  | _ => pure ()
  return r

def tyName : IntTy → String
  | .i8 => "i8" | .i16 => "i16" | .i32 => "i32" | .i64 => "i64" | .isize => "isize"
  | .u8 => "u8" | .u16 => "u16" | .u32 => "u32" | .u64 => "u64" | .usize => "usize"

def arName : ArOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul"

def modeName : Mode → String
  | .chk => "chk" | .wrap => "wrap" | .sat => "sat"

def castName : CastK → String
  | .exact => "as" | .wrap => "as%" | .sat => "as|"

def amtClass (t : IntTy) (y : Int) : String :=
  let b : Int := bits t
  if y = 0 then "0" else if y = b - 1 then "bits-1" else if y = b then "bits"
  else if y > b then ">bits" else if y < 0 then "neg" else "mid"

def binKey (op : BinOp) (t : IntTy) (a b : BitVec (bits t)) : String :=
  let x := toZ t a
  let y := toZ t b
  let divCls :=
    if y = 0 then ".zero" else if signed t ∧ x = minZ t ∧ y = -1 then ".min-1"
    else if x < 0 ∨ y < 0 then ".neg" else ".pos"
  match op with
  | .arith o m =>
    s!"arith.{arName o}.{modeName m}" ++ (if inRange t (arithZ o x y) then "" else ".out")
  | .div => "div" ++ divCls
  | .rem => "rem" ++ divCls
  | .band | .bor | .bxor => "bitop"
  | .shl => s!"shl.amt-{amtClass t y}"
  | .shr => s!"shr.amt-{amtClass t y}"
  | .shlw => s!"shlw.amt-{amtClass t y}"

def tickBin (op : BinOp) : Val → Val → T Unit
  | .int t a, v2 =>
    match Val.asInt t v2 with
    | some b => tick (binKey op t a b)
    | none => pure ()
  | _, _ => pure ()

def tickUn (op : UnOp) : Val → T Unit
  | .int t a =>
    match op with
    | .neg => tick (if signed t ∧ toZ t a = minZ t then "neg.min" else "neg")
    | .bnot => tick "bnot"
    | .lnot => pure ()
  | .bool _ => tick "lnot"
  | _ => pure ()

def tickCast (k : CastK) (t : IntTy) : Val → T Unit
  | .int s a =>
    let lossy := toZ t (castInt k s t a) != toZ s a
    tick (s!"cast.{castName k}.{tyName s}.{tyName t}" ++ (if lossy then ".lossy" else ""))
  | .bool _ => tick s!"cast.{castName k}.bool.{tyName t}"
  | _ => pure ()

def isBounds {α : Type} : Res α → Bool
  | .trap .bounds => true
  | _ => false

/-! ## Run-time values and scaffolding -/

/-- `((x as% T) +% z)` with `x` the input of the body fn: a value no compiler can know. -/
def isOpq (sh : Option Shape) (cf : FnId) : Expr → Bool
  | .bin (.arith .add .wrap) (.cast .wrap (.var x) _) (.lit _ _) =>
    match sh with
    | some s => s.body == cf && s.input == x
    | none => false
  | _ => false

/-- The array lengths along the first elements of `v`, outermost first, `k` levels deep. A
level under an empty array has no element to look at and is left out. -/
def levelLens : Nat → Val → List Nat
  | 0, _ => []
  | k + 1, .arr vs =>
    vs.length :: (match vs with
      | w :: _ => levelLens k w
      | [] => [])
  | _ + 1, _ => []

/-- Whether an index among `es`, with values `ks`, into `vb`, is out of range for its level and
may be known to the compiler (not `isOpq`). A level of unknown length counts as out of range. -/
def constOob (sh : Option Shape) (cf : FnId) (vb : Val) (ks : List Val) (es : List Expr) :
    Bool :=
  let ls := levelLens ks.length vb
  (List.range ks.length).any fun j =>
    let oob := match ls[j]?, (ks[j]?).bind Val.asIdx with
      | some l, some v => decide (l ≤ v)
      | _, _ => true
    oob && !(isOpq sh cf (es.getD j (.blit true)))

def tickAfterOob (cf : FnId) (vb : Val) (ks : List Val) (es : List Expr) : T Unit := do
  let sh := (← get).shape
  if constOob sh cf vb ks es then tick "order.after-oob"
  else if isBounds (readAt vb ks) then tick "order.after-oob.rt"

def isLit : Expr → Bool
  | .lit _ _ => true
  | _ => false

/-- A statement of the body fn that only feeds the result hash: an assignment to the hash, or
the final `return (h as% i32)`. -/
def isScaffold (sh : Option Shape) (cf : FnId) (s : Stmt) : Bool :=
  match sh with
  | some { body, hash := some h, .. } =>
    body == cf &&
      match s with
      | .assign x [] _ => x == h
      | .ret (some (.cast .wrap (.var x) .i32)) => x == h
      | _ => false
  | _ => false

/-- The body fn called by `main` (`return fB(0u64);` or `fB(0u64);`), its input, and the hash
it starts with, if `P` has the generated shape. -/
def shapeOf (P : Prog) : Option Shape :=
  let callee : Option FnId := match P.find? P.main with
    | some { body := [.ret (some (.call b [.lit .u64 _]))], .. } => some b
    | some { body := [.expr (.call b [.lit .u64 _])], .. } => some b
    | _ => none
  match callee with
  | none => none
  | some b =>
    match P.find? b with
    | some { params := [(x, .int .u64)], body, .. } =>
      let h := match body with
        | .letS h true (.int .u64) (.lit .u64 _) :: _ => some h
        | _ => none
      some { body := b, input := x, hash := h }
    | _ => none

mutual

def tEval (P : Prog) (cf : FnId) : Nat → Env → Expr → T (Res Val)
  | 0, _, _ => pure .timeout
  | _ + 1, _, .lit t z => pure (.ok (.int t (ofZ t z)))
  | _ + 1, _, .blit b => pure (.ok (.bool b))
  | _ + 1, E, .var x => pure (varVal E x)
  | n + 1, E, .un op e => do
    rb (← tEval P cf n E e) fun v => do tickUn op v; pure (evalUn op v)
  | n + 1, E, .bin op e1 e2 => do
    rb (← tEval P cf n E e1) fun v1 => do
      rb (← tEval P cf n E e2) fun v2 => do tickBin op v1 v2; pure (evalBin op v1 v2)
  | n + 1, E, .cmp op e1 e2 => do
    rb (← tEval P cf n E e1) fun v1 => do
      rb (← tEval P cf n E e2) fun v2 => pure (evalCmp op v1 v2)
  | n + 1, E, .land e1 e2 => do
    rb (← tEval P cf n E e1) fun v =>
      match v with
      | .bool true => tEval P cf n E e2
      | .bool false => do tick "land.short"; pure (.ok (.bool false))
      | _ => pure .stuck
  | n + 1, E, .lor e1 e2 => do
    rb (← tEval P cf n E e1) fun v =>
      match v with
      | .bool true => do tick "lor.short"; pure (.ok (.bool true))
      | .bool false => tEval P cf n E e2
      | _ => pure .stuck
  | n + 1, E, .cast k e t => do
    rb (← tEval P cf n E e) fun v => do tickCast k t v; pure (evalCast k t v)
  | n + 1, E, .ifte c e1 e2 => do
    tick "if.value"
    rb (← tEval P cf n E c) fun v =>
      match v with
      | .bool true => tEval P cf n E e1
      | .bool false => tEval P cf n E e2
      | _ => pure .stuck
  | n + 1, E, .call f es => do
    rb (← tEvalArgs P cf n E es) fun vs => tCallFn P n f vs
  | n + 1, E, .arrLit es => do
    rb (← tEvalArgs P cf n E es) fun vs => pure (.ok (.arr vs))
  | n + 1, E, .arrRep e k => do
    rb (← tEval P cf n E e) fun v => do
      if k = 0 then tick "arr.repeat0"
      pure (.ok (.arr (List.replicate k v)))
  | n + 1, E, .index a i => do
    let es := (idxChain (.index a i)).2
    rb (← tEval P cf n E (idxChain (.index a i)).1) fun vb => do
      rb (← tEvalIdx P cf n E vb [] es es) fun ks => do
        let r := readAt vb ks
        tick (s!"index.read.d{ks.length}" ++ (if isBounds r then ".oob" else ""))
        pure r
  | n + 1, E, .len a => do
    rb (← tEval P cf n E a) fun va => do tick "len"; pure (lenVal va)
  termination_by structural n _ _ => n

/-- `evalArgs` over the indices of a place into `vb`; `pre` holds the index values so far and
`all` every index expression of the place. -/
def tEvalIdx (P : Prog) (cf : FnId) :
    Nat → Env → Val → List Val → List Expr → List Expr → T (Res (List Val))
  | 0, _, _, _, _, _ => pure .timeout
  | _ + 1, _, _, _, _, [] => pure (.ok [])
  | n + 1, E, vb, pre, all, e :: es => do
    let r ← tEval P cf n E e
    match r with
    | .trap _ => tickAfterOob cf vb pre all
    | _ => pure ()
    rb r fun v => do
      rb (← tEvalIdx P cf n E vb (pre ++ [v]) all es) fun vs => pure (.ok (v :: vs))
  termination_by structural n _ _ _ _ _ => n

def tEvalArgs (P : Prog) (cf : FnId) : Nat → Env → List Expr → T (Res (List Val))
  | 0, _, _ => pure .timeout
  | _ + 1, _, [] => pure (.ok [])
  | n + 1, E, e :: es => do
    rb (← tEval P cf n E e) fun v => do
      rb (← tEvalArgs P cf n E es) fun vs => pure (.ok (v :: vs))
  termination_by structural n _ _ => n

/-- A clause that traps marks the header of `cf`; a false one raises `Contract` unmarked, so
that the calling statement is its site. -/
def tCheckReqs (P : Prog) (cf : FnId) : Nat → Env → List Expr → T (Res Unit)
  | 0, _, _ => pure .timeout
  | _ + 1, _, [] => pure (.ok ())
  | n + 1, E, c :: cs => do
    let r ← markAt (.header cf) (tEval P cf n E c)
    match r with
    | .trap _ => tick "req.trap"
    | _ => pure ()
    rb r fun v =>
      match v with
      | .bool true => do tick "req.pass"; tCheckReqs P cf n E cs
      | .bool false => do tick "req.fail"; pure (.trap .contract)
      | _ => pure .stuck
  termination_by structural n _ _ => n

def tCallFn (P : Prog) : Nat → FnId → List Val → T (Res Val)
  | 0, _, _ => pure .timeout
  | n + 1, f, vs => do
    tick "call"
    match P.find? f with
    | none => pure .stuck
    | some fd =>
      match bindParams fd.params vs with
      | none => pure .stuck
      | some E => do
        rb (← tCheckReqs P f n E fd.req) fun _ => do
          rb (← tExec P f n [] 0 E fd.body) fun r => pure (finishCall fd.ret r.1)
  termination_by structural n _ _ => n

/-- One statement of fn `cf` at path `here`. -/
def tExecS (P : Prog) (cf : FnId) : Nat → List Nat → Env → Stmt → T (Res (Sig × Env))
  | 0, _, _, _ => pure .timeout
  | n + 1, here, E, .letS x _ _ e => markAt (.stmt cf here) do
    rb (← tEval P cf n E e) fun v => pure (.ok (.normal, (x, v) :: E))
  | n + 1, here, E, .assign x idx e => markAt (.stmt cf here) do
    let old := (envGet E x).getD .unit
    rb (← tEvalIdx P cf n E old [] idx idx) fun ks => do
      let re ← tEval P cf n E e
      match re with
      | .trap _ => tickAfterOob cf old ks idx
      | _ => pure ()
      rb re fun v => do
        let r := assignVal E x ks v
        if !idx.isEmpty then
          tick (s!"assign.d{idx.length}" ++ (if isBounds r then ".oob" else ""))
        pure r
  | n + 1, here, E, .expr e => markAt (.stmt cf here) do
    rb (← tEval P cf n E e) fun _ => pure (.ok (.normal, E))
  | n + 1, here, E, .discard e => markAt (.stmt cf here) do
    let r ← tEval P cf n E e
    match e, r with
    | .index _ _, .trap .bounds =>
      tick (if (idxChain e).2.all isLit then "discard.index.oob.lit" else "discard.index.oob")
    | _, _ => pure ()
    rb r fun _ => pure (.ok (.normal, E))
  | n + 1, here, E, .ifte c s1 s2 => markAt (.stmt cf here) do
    rb (← tEval P cf n E c) fun v =>
      match v with
      | .bool true => do
        rb (← tExec P cf n (0 :: here) 0 E s1) fun p => pure (.ok (p.1, restore E p.2))
      | .bool false => do
        rb (← tExec P cf n (1 :: here) 0 E s2) fun p => pure (.ok (p.1, restore E p.2))
      | _ => pure .stuck
  | n + 1, here, E, .whileS c body => markAt (.stmt cf here) do
    rb (← tEval P cf n E c) fun v =>
      match v with
      | .bool true => do
        tick "while.iter"
        rb (← tExec P cf n (0 :: here) 0 E body) fun r =>
          match r with
          | (.normal, E') => tExecS P cf n here (restore E E') (.whileS c body)
          | (.cont, E') => do
            tick "loop.continue"; tExecS P cf n here (restore E E') (.whileS c body)
          | (.brk, E') => do tick "loop.break"; pure (.ok (.normal, restore E E'))
          | (.ret v, E') => pure (.ok (.ret v, restore E E'))
      | .bool false => pure (.ok (.normal, E))
      | _ => pure .stuck
  | n + 1, here, E, .loopS body => markAt (.stmt cf here) do
    tick "loop.iter"
    rb (← tExec P cf n (0 :: here) 0 E body) fun r =>
      match r with
      | (.normal, E') => tExecS P cf n here (restore E E') (.loopS body)
      | (.cont, E') => do tick "loop.continue"; tExecS P cf n here (restore E E') (.loopS body)
      | (.brk, E') => do tick "loop.break"; pure (.ok (.normal, restore E E'))
      | (.ret v, E') => pure (.ok (.ret v, restore E E'))
  | _ + 1, _, E, .brk => pure (.ok (.brk, E))
  | _ + 1, _, E, .cont => pure (.ok (.cont, E))
  | _ + 1, _, E, .ret none => pure (.ok (.ret .unit, E))
  | n + 1, here, E, .ret (some e) => markAt (.stmt cf here) do
    rb (← tEval P cf n E e) fun v => pure (.ok (.ret v, E))
  | n + 1, here, E, .block ss => markAt (.stmt cf here) do
    rb (← tExec P cf n (0 :: here) 0 E ss) fun p => pure (.ok (p.1, restore E p.2))
  termination_by structural n _ _ _ => n

/-- The statements `ss` of fn `cf`, the first of which has index `i` in the list at `base`. -/
def tExec (P : Prog) (cf : FnId) : Nat → List Nat → Nat → Env → List Stmt → T (Res (Sig × Env))
  | 0, _, _, _, _ => pure .timeout
  | _ + 1, _, _, E, [] => pure (.ok (.normal, E))
  | n + 1, base, i, E, s :: ss => do
    let q := (← get).quiet
    let sc := isScaffold (← get).shape cf s
    if sc then modify fun st => { st with quiet := true }
    let r ← tExecS P cf n (i :: base) E s
    if sc then modify fun st => { st with quiet := q }
    rb r fun r =>
      match r with
      | (.normal, E') => tExec P cf n base (i + 1) E' ss
      | (.brk, E') => pure (.ok (.brk, E'))
      | (.cont, E') => pure (.ok (.cont, E'))
      | (.ret v, E') => pure (.ok (.ret v, E'))
  termination_by structural n _ _ _ _ => n


end

def obsOf : Res Val → Obs
  | .ok (.int .i32 v) => .exit (v.toNat % 256)
  | .ok .unit => .exit 0
  | .ok _ => .stuck
  | .trap k => .panic k
  | .stuck => .stuck
  | .timeout => .timeout

structure Traced where
  obs : Obs
  counts : Counts
  site : Option Site

def traceRun (fuel : Nat) (P : Prog) : Traced :=
  let (r, s) := (tCallFn P fuel P.main []).run { shape := shapeOf P }
  { obs := obsOf r, counts := s.counts, site := s.site }

/-! ## Static features -/

mutual
def featE : Expr → List String
  | .lit _ _ | .blit _ | .var _ => []
  | .un _ e | .cast _ e _ | .arrRep e _ => featE e
  | .len e => "len" :: featE e
  | .bin _ a b | .cmp _ a b | .land a b | .lor a b => featE a ++ featE b
  | .index a b =>
    s!"index.chain{(idxChain (.index a b)).2.length}" :: featE a ++ featE b
  | .ifte c a b => "if.value" :: featE c ++ featE a ++ featE b
  | .call _ es => "call" :: featEs es
  | .arrLit es => "arr.literal" :: featEs es
def featEs : List Expr → List String
  | [] => []
  | e :: es => featE e ++ featEs es
end

mutual
def featS : Stmt → List String
  | .letS _ _ τ e => (match τ with | .arr _ _ => ["let.array"] | _ => []) ++ featE e
  | .assign _ idx e => s!"assign.place{idx.length}" :: featEs idx ++ featE e
  | .expr e => "stmt.call" :: featE e
  | .discard e => "stmt.discard" :: featE e
  | .ifte c a b => "if.stmt" :: featE c ++ featSs a ++ featSs b
  | .whileS c b => "while" :: featE c ++ featSs b
  | .loopS b => "loop" :: featSs b
  | .block b => "block" :: featSs b
  | .brk => ["break"]
  | .cont => ["continue"]
  | .ret (some e) => "return" :: featE e
  | .ret none => ["return"]
def featSs : List Stmt → List String
  | [] => []
  | s :: ss => featS s ++ featSs ss
end

def featFn (fd : Fn) : List String :=
  (if fd.isRec then ["fn.rec"] else []) ++ (if fd.req.isEmpty then [] else ["fn.requires"]) ++
    featEs fd.req ++ featSs fd.body

def featProg (P : Prog) : List String :=
  s!"fns.{P.fns.length}" :: P.fns.flatMap featFn

/-! ## Aggregates -/

structure Stats where
  progs : Nat := 0
  attempts : Nat := 0
  results : Counts := {}
  /-- Programs that contain a feature. -/
  static : Counts := {}
  /-- Events over all runs. -/
  events : Counts := {}
  /-- Programs in which an event happens. -/
  eventProgs : Counts := {}
  disagree : Nat := 0

def bump (m : Counts) (k : String) (by_ : Nat := 1) : Counts := m.insert k (m.getD k 0 + by_)

def dedup (xs : List String) : List String :=
  xs.foldl (fun acc x => if acc.contains x then acc else x :: acc) []

def resultKey (s : String) : String :=
  if s.startsWith "exit" then "exit" else s

def Stats.addProg (st : Stats) (P : Prog) (res : String) (attempts : Nat) : Stats :=
  { st with progs := st.progs + 1, attempts := st.attempts + attempts,
            results := bump st.results (resultKey res),
            static := (dedup (featProg P)).foldl (fun m k => bump m k) st.static }

def Stats.addTrace (st : Stats) (r : Obs) (expect : Obs) (c : Counts) : Stats :=
  { st with events := c.fold (fun m k v => bump m k v) st.events,
            eventProgs := c.fold (fun m k _ => bump m k) st.eventProgs,
            disagree := st.disagree + (if r = expect then 0 else 1) }

def renderCounts (title : String) (m : Counts) : String :=
  let ks := (m.toList.map Prod.fst).toArray.qsort (· < ·)
  ks.foldl (fun s k => s ++ s!"{title} {k} {m.getD k 0}\n") ""

def renderEvents (st : Stats) : String :=
  let ks := (st.events.toList.map Prod.fst).toArray.qsort (· < ·)
  ks.foldl (fun s k => s ++ s!"event {k} {st.events.getD k 0} {st.eventProgs.getD k 0}\n") ""

def Stats.render (st : Stats) (header : String) : String :=
  s!"# {header}\nprograms {st.progs}\nattempts {st.attempts}\ntrace-disagree {st.disagree}\n" ++
    renderCounts "result" st.results ++ renderCounts "feature" st.static ++
    "# event NAME COUNT PROGRAMS\n" ++ renderEvents st

end Oracle

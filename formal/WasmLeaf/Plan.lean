import WasmLeaf.Cut

set_option autoImplicit false

namespace WasmLeaf

open Wasm (IntTy IntRel IntUn IntBin LoadOp StoreOp Memory Value ValTy Instr Label Body)
open Ir (IT Types Ty Val Key Op Act Tables Fixed Mem Region World)

structure Marked where
  joins : Array Bool
  lands : Array Bool

structure Aux where
  skipI : Bool := false
  skipW : Bool := false
  debt : Nat := 0
deriving Inhabited

def targets (t : Ir.Term) : List Nat :=
  match t with
  | .br t => [t.blk]
  | .cbr _ t f => [t.blk, f.blk]
  | .switch _ ts d => d.blk :: ts.map (·.2.blk)
  | _ => []

def joins (cs : Array Ir.Block) : Array Bool :=
  let counts := cs.foldl (fun (r : Array Nat) b => (targets b.term).foldl (fun r t => r.modify t (· + 1)) r) (Array.replicate cs.size 0)
  counts.map (decide <| 2 ≤ ·)

def stops (i : Instr) : Bool := match i with
  | .br _ | .brTable _ _ | .return_ | .unreachable => true
  | _ => false

def lands (b : Body) : Array Bool := Id.run do
  let c := b.code
  let mut into : Array Nat := Array.replicate (c.size + 1) 0
  let mut live : Array Bool := (Array.replicate (c.size + 1) false).set! 0 true
  let mut open_ : List (Option Nat × Nat) := []
  for pc in [0:c.size] do
    if 0 < into.getD pc 0 then live := live.set! pc true
    let hit (l : Nat) (into : Array Nat) : Array Nat := match open_[l]? with
      | some (some p, _) => into.modify p (· + 2)
      | some (none, e) => into.modify e (· + 1)
      | none => into
    let here := live.getD pc false
    if let .end_ := c.getD pc .nop then pure ()
    else if let .else_ := c.getD pc .nop then live := live.set! (pc + 1) true
    else if here && !stops (c.getD pc .nop) then live := live.set! (pc + 1) true
    match c.getD pc .nop with
    | .block _ => open_ := (none, ((b.span pc).map (·.stop + 1)).getD 0) :: open_
    | .if_ _ =>
      match b.span pc with
      | some e =>
        if e.other.isNone then into := into.modify (e.stop + 1) (· + 1)
        open_ := (none, e.stop + 1) :: open_
      | none => open_ := (none, 0) :: open_
    | .loop _ => open_ := (some pc, 0) :: open_
    | .else_ => if here then into := hit 0 into
    | .end_ =>
      if here then into := into.modify (pc + 1) (· + 1)
      open_ := open_.drop 1
    | .br l | .brIf l => if here then into := hit l into
    | .brTable ls d => if here then for l in d :: ls do into := hit l into
    | _ => pure ()
  return into.map (decide <| 2 ≤ ·)

def few (r : Option (List Sym)) : Bool := match r with | some [] | some [_] => true | _ => false

def marks (cs : Array Ir.Block) (b : Body) : Marked := ⟨joins cs, lands b⟩

def strategy (U : Unit') (js : Marked) (x : Aux) (S : Sym) : Move × Aux :=
  match S.at_ with
  | .run b p =>
    let paused := S.im && p == 0 && js.joins.getD b false && !x.skipI
    let atLand := S.wm && S.pend.isEmpty && js.lands.getD S.pc false && !x.skipW
    if 8 < x.debt then (.wasm, x)
    else if paused && atLand then (.cut, x)
    else if atLand then
      if few (U.ir S) then (.ir, { x with skipI := false }) else (.wasm, {})
    else if few (U.wasm S) then (.wasm, { x with skipW := false, debt := 0 })
    else if paused then (.ir, { x with debt := x.debt + 1 })
    else match U.ir S with
      | some _ => (.ir, { x with skipI := false })
      | none => (.wasm, { x with skipW := false })
  | .ret (some _) => if (U.ir S).isSome then (.ir, x) else (.wasm, x)
  | _ => (.wasm, x)

abbrev Bind := List (Nat × Tm) × List (Nat × Nat)

def bindAtom (r : Bind) (n : Nat) (t : Tm) : Bind := if (r.1.lookup n).isSome then r else ((n, t) :: r.1, r.2)

def mtch (strict : Bool) : Tm → Tm → Bind → Bind
  | .atom n, t, r => bindAtom r n t
  | .low (.atom n), t, r => if strict then r else match t with
    | .low t => bindAtom r n t
    | t => bindAtom r n t
  | .bin .i32 .and (.low (.atom n)) (.const 1), t, r => if strict then r else match t with
    | .bin .i32 .and (.low t) (.const 1) => bindAtom r n t
    | t => bindAtom r n t
  | .bin _ _ a b, .bin _ _ c d, r => mtch strict b d (mtch strict a c r)
  | .rel _ _ a b, .rel _ _ c d, r => mtch strict b d (mtch strict a c r)
  | .un _ _ a, .un _ _ c, r => mtch strict a c r
  | .low a, .low c, r => mtch strict a c r
  | .sext _ a, .sext _ c, r => mtch strict a c r
  | .load _ v a, .load _ w c, r => mtch strict a c (if (r.2.lookup v).isSome then r else (r.1, (v, w) :: r.2))
  | .ite a b c, .ite d e f, r => mtch strict c f (mtch strict b e (mtch strict a d r))
  | _, _, r => r

def pairsOf (K S : Sym) : List (Tm × Tm) :=
  (K.locals.zip S.locals).map (fun p => (p.1.tm, p.2.tm)) ++ (K.stack.zip S.stack).map (fun p => (p.1.tm, p.2.tm)) ++
  (K.sp, S.sp) :: K.slots.zip S.slots ++
  K.env.flatMap fun p => match S.env.lookup p.1 with
    | some a => (p.2.2.zip a.2).map fun q => (q.1.tm, q.2.tm)
    | none => []

def findBind (K S : Sym) : Bind :=
  let ps := pairsOf K S
  let r : Bind := ([(0, .atom 0), (1, .atom 1)], [(K.ver, S.ver)])
  let r := ps.foldl (fun r p => mtch true p.1 p.2 r) r
  ps.foldl (fun r p => mtch false p.1 p.2 r) r

def find (K S : Sym) : (Nat → Tm) × (Nat → Nat) :=
  let r := findBind K S
  (fun n => (r.1.lookup n).getD (.atom n), fun v => (r.2.lookup v).getD v)

structure Gen where
  memo : List ((Tm × Tm) × Tm)
  next : Nat

def au : Tm → Tm → StateM Gen Tm
  | p, t => do
    if p == t then return p
    let g ← get
    if let some q := g.memo.lookup (p, t) then return q
    let fresh : StateM Gen Tm := do
      let g ← get
      let q := if isBool p && isBool t then Tm.bin .i32 .and (.low (.atom g.next)) (.const 1) else if is32 p && is32 t then Tm.low (.atom g.next) else Tm.atom g.next
      set { g with memo := ((p, t), q) :: g.memo, next := g.next + 1 }
      return q
    match p, t with
    | .bin t1 o1 a b, .bin t2 o2 c d =>
      if t1 = t2 ∧ o1 = o2 then return .bin t1 o1 (← au a c) (← au b d) else fresh
    | .rel t1 o1 a b, .rel t2 o2 c d =>
      if t1 = t2 ∧ o1 = o2 then return .rel t1 o1 (← au a c) (← au b d) else fresh
    | .sext n a, .sext m c => if n = m then return .sext n (← au a c) else fresh
    | _, _ => fresh

def topT : Tm → Nat
  | .atom n => n + 1
  | .const _ => 0
  | .bin _ _ a b | .rel _ _ a b => max (topT a) (topT b)
  | .un _ _ a | .low a | .sext _ a | .load _ _ a => topT a
  | .ite a b c => max (topT a) (max (topT b) (topT c))

def Sym.top (S : Sym) : Nat :=
  let l := fun (l : List SV) => l.foldl (fun n s => max n (topT s.tm)) 0
  max (max (l S.locals) (l S.stack)) (max (topT S.sp) (S.env.foldl (fun n p => max n (l p.2.2)) 0))

def tidyEnv (e : VEnv) : VEnv := e.foldl (fun r p => if r.any (·.1 == p.1) then r else r ++ [p]) []

def auSV (p s : SV) : StateM Gen SV := do return ⟨p.ty, ← au p.tm s.tm⟩

def swap (memo : List ((Tm × Tm) × Tm)) : Tm → Tm → Option Tm
  | p, t =>
    if p == t then some p
    else match memo.lookup (p, t) with
      | some q => some q
      | none => match p, t with
        | .bin t1 o1 a b, .bin t2 o2 c d => if t1 = t2 ∧ o1 = o2 then do return .bin t1 o1 (← swap memo a c) (← swap memo b d) else none
        | .rel t1 o1 a b, .rel t2 o2 c d => if t1 = t2 ∧ o1 = o2 then do return .rel t1 o1 (← swap memo a c) (← swap memo b d) else none
        | .sext n a, .sext m c => if n = m then do return .sext n (← swap memo a c) else none
        | .low a, .low c => do return .low (← swap memo a c)
        | _, _ => none

def merge (K S : Sym) : Sym :=
  let go : StateM Gen Sym := do
    let locals ← (K.locals.zip S.locals).mapM fun p => auSV p.1 p.2
    let stack ← (K.stack.zip S.stack).mapM fun p => auSV p.1 p.2
    let env ← K.env.filterMapM fun p => match S.env.lookup p.1 with
      | some a => if a.1 = p.2.1 then do return some (p.1, (p.2.1, ← (p.2.2.zip a.2).mapM fun q => auSV q.1 q.2)) else return none
      | none => return none
    let g ← get
    let facts := K.facts.flatMap fun f => S.facts.filterMap fun h => if f.2 == h.2 then (swap g.memo f.1 h.1).map (·, f.2) else none
    let mapd := K.mapd.flatMap fun f => S.mapd.filterMap fun h => if f.2 == h.2 then (swap g.memo f.1 h.1).map (·, f.2) else none
    let ver := if K.ver = S.ver then K.ver else max K.ver S.ver + 1
    return { K with locals, stack, env, facts := facts.eraseDups, mapd := mapd.eraseDups, ver }
  (go.run ⟨[], max 2 (max K.top S.top)⟩).1

def fresh0 (S : Sym) : Sym := { S with env := tidyEnv S.env, facts := S.facts.eraseDups, mapd := S.mapd.eraseDups, im := false, wm := false, held := [] }

def place (cuts : Array Sym) (S : Sym) : Option (Array Sym × Nat) :=
  match cuts.findIdx? fun K => K.pc == S.pc && K.at_ == S.at_ with
  | none => some (cuts.push (fresh0 S), cuts.size)
  | some i =>
    let K := cuts.getD i default
    let m := find K S
    if inst m.1 m.2 K S then none
    else
      let K := fresh0 (merge K S)
      let m := find K S
      let K := { K with
        facts := K.facts.filter fun f => decideT S.facts (subst m.1 m.2 f.1) == some f.2
        mapd := K.mapd.filter fun p => inMap S.mapd (subst m.1 m.2 p.1) p.2 }
      some (cuts.set! i K, i)

abbrev Marks := List (Nat × Ir.TrapKind × Option Nat)

def siteAsked (U : Unit') (S : Sym) : Option (Nat × Ir.TrapKind × Option Nat) :=
  match S.at_, U.body.code[S.pc]? with
  | .trap k st, some (.call h) => if U.P.handler = some h ∧ S.pend.isEmpty then some (S.pc, k, st) else none
  | _, _ => none

def nameI (i : Ir.Inst) : String := (((toString (repr i.op)).replace "Ir.Op." "").splitOn " ").headD "" |>.take 24 |>.toString

def Tm.short : Tm → String
  | .atom n => s!"a{n}"
  | .const v => toString v.toNat
  | .bin t op a b => s!"({((toString (repr op)).replace "Wasm.IntBin." "")}{if t = .i32 then "32" else "64"} {a.short} {b.short})"
  | .rel t op a b => s!"({((toString (repr op)).replace "Wasm.IntRel." "")}{if t = .i32 then "32" else "64"} {a.short} {b.short})"
  | .un _ op a => s!"({((toString (repr op)).replace "Wasm.IntUn." "")} {a.short})"
  | .low a => s!"(low {a.short})"
  | .sext n a => s!"(sext{n} {a.short})"
  | .load op v a => s!"({((toString (repr op)).replace "Wasm.LoadOp." "")}@{v} {a.short})"
  | .ite a b c => s!"(if {a.short} {b.short} {c.short})"

def Sym.short (S : Sym) : String :=
  s!"locals {S.locals.map (·.tm.short)} env {S.env.map fun p => (p.1, p.2.2.map (·.tm.short))} stack {S.stack.take 3 |>.map (·.tm.short)} pend {S.pend.map fun p => match p with | .st _ a v => (a.short, v.tm.short) | .cp a b n => (a.short, s!"{n} at {b.short}") | .fill a n => (a.short, s!"{n} zero")} facts {S.facts.map fun f => (f.1.short, f.2)} mapd {S.mapd.map fun p => (p.1.short, p.2)}"

def argsAre (U : Unit') (S : Sym) : String :=
  match S.at_ with
  | .run b p => match (U.cs[b]?).bind (·.insts[p]?) with
    | some i => toString (i.args.map fun o => match opndP U.M.tab.types U.P.places U.M.tab.strs S.env o with
      | some a => toString (a.2.map fun (v : SV) => v.tm.short)
      | none => s!"none {repr o}")
    | none => ""
  | .ret (some a) => toString (a.2.map fun (v : SV) => v.tm.short)
  | _ => ""

def whereIs (U : Unit') (S : Sym) : String :=
  let w := match U.body.code[S.pc]? with | some i => (toString (repr i)).replace "Wasm.Instr." "" | none => "end"
  match S.at_ with
  | .run b p =>
    let i := match (U.cs[b]?).bind (·.insts[p]?) with
      | some i => nameI i ++ " " ++ (toString (repr (i.ty.bind (kind U.M.tab.types)))).replace "WasmLeaf.Sh." ""
      | none => match (U.cs[b]?).map Ir.Block.term with | some t => (((toString (repr t)).replace "Ir.Term." "").take 40).toString | none => "?"
    s!"ir {i} | wasm {w} | at {b}.{p} pc {S.pc}"
  | .trap k st => s!"ir trap | wasm {w} | {repr k} {st} pc {S.pc}"
  | .done => s!"ir ret by area | wasm {w} | pc {S.pc}"
  | .halt => s!"ir halt | wasm {w} | pc {S.pc}"
  | .ret r => s!"ir ret {if r.isSome then "value" else ""} | wasm {w} | pc {S.pc}"

def deep : Bool := false

structure Walk where
  spots : Marks := []
  steps : Nat := 0
  ends : List Sym := []
  bad : Option String := none

def runX (U : Unit') (js : Marked) : Nat → Aux → Sym → StateM Walk Unit
  | 0, _, S => modify fun r => { r with bad := r.bad.or (some s!"too long | {whereIs U S}") }
  | n + 1, x, S => do
    let r ← get
    let fail (w : String) : StateM Walk Unit := modify fun r => { r with bad := r.bad.or (some w) }
    if r.steps > 20000 then
      fail ("too many paths | " ++ whereIs U S ++ (if deep then "\n    " ++ S.short else ""))
      return
    if !slender (S.locals ++ S.stack) (S.env.map (·.2.2)) then
      fail ("a value that grows | " ++ whereIs U S)
      return
    set { r with steps := r.steps + 1 }
    if let some p := siteAsked U S then
      modify fun r => { r with spots := if r.spots.contains p then r.spots else p :: r.spots }
      return
    let go (y : Aux) (r : Option (List Sym)) : StateM Walk Unit :=
      match r with
      | none => fail (whereIs U S ++ (if deep then "\n    " ++ argsAre U S ++ " " ++ S.short else ""))
      | some l =>
        if l.length > 1 && y.debt > 8 then fail ("behind | " ++ whereIs U S ++ (if deep then "\n    " ++ argsAre U S ++ " " ++ S.short else ""))
        else l.forM fun S => runX U js n y S
    match strategy U js x S with
    | (.cut, _) => modify fun r => { r with ends := S :: r.ends }
    | (.ir, y) => go y (U.ir S)
    | (.wasm, y) => go y (U.wasm S)

structure Net where
  cuts : Array Sym
  bad : Array (Option String)
  spots : Marks
  ends : Array (List Sym) := #[]

def settle (r : Array Sym × List Nat) (l : List Sym) : Array Sym × List Nat :=
  l.foldl (fun r S => match place r.1 S with
    | none => r
    | some (cuts, j) => (cuts, if r.2.contains j then r.2 else r.2 ++ [j])) r

def infer (U : Unit') (js : Marked) (fuel : Nat) : Nat → Net → List Nat → Except String Net
  | 0, _, _ => throw "no fixed point"
  | n + 1, N, [] =>
    let r := N.ends.foldl settle (N.cuts, [])
    if r.2.isEmpty then match N.bad.toList.findSome? id with
      | some e => throw e
      | none => return N
    else infer U js fuel n { N with cuts := r.1 } r.2
  | n + 1, N, i :: todo =>
    let K := N.cuts.getD i default
    let w := (runX U js fuel {} { K with im := false, wm := false } {}).2
    let l := w.ends.reverse
    let r := settle (N.cuts, todo) l
    let k := r.1.size
    let bad := N.bad ++ Array.replicate (k - N.bad.size) none
    let ends := N.ends ++ Array.replicate (k - N.ends.size) []
    infer U js fuel n ⟨r.1, bad.setIfInBounds i w.bad, w.spots.foldl (fun l p => if l.contains p then l else p :: l) N.spots, ends.setIfInBounds i l⟩ r.2

def stuck (U : Unit') (js : Marked) (cuts : List Sym) : Nat → Aux → Sym → Option String
  | 0, _, S => some ("too long | " ++ whereIs U S)
  | n + 1, x, S =>
    let go (y : Aux) (r : Option (List Sym)) : Option String := match r with
      | none => some ("stuck | " ++ whereIs U S ++ (if deep then "\n    " ++ argsAre U S ++ " " ++ S.short else ""))
      | some l => l.findSome? (stuck U js cuts n y)
    match strategy U js x S with
    | (.cut, _) => if covered find cuts S then none else some ("not covered | " ++ whereIs U S ++ (if deep then "\n    " ++ S.short else ""))
    | (.ir, y) => go y (U.ir S)
    | (.wasm, y) => go y (U.wasm S)

def whyNot (U : Unit') (js : Marked) (fuel : Nat) (cuts : List Sym) : String :=
  match cuts.zipIdx.findSome? fun K => (stuck U js cuts fuel {} { K.1 with im := false, wm := false }).map fun e => s!"cut {K.2} of {cuts.length} pc {K.1.pc}: {e}" with
  | some e => "not verified | " ++ e
  | none => "not verified"

end WasmLeaf

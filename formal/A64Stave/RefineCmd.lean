import A64Stave.RefineMem

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open Lean Meta Elab Command

namespace View

def ofName : String → Option View
  | "u32" => some .u32
  | "u64" => some .u64
  | "usize" => some .usize
  | "i32" => some .i32
  | "i64" => some .i64
  | _ => none

def ofKey : Ir.Key → Option View
  | .int false .w32 => some .u32
  | .int false .w64 => some .u64
  | .int false .size => some .usize
  | .int true .w32 => some .i32
  | .int true .w64 => some .i64
  | _ => none

def name : View → String
  | .u32 => "u32"
  | .u64 => "u64"
  | .usize => "usize"
  | .i32 => "i32"
  | .i64 => "i64"

def out : View → String
  | .u32 | .u64 | .usize => "A64Stave.U"
  | .i32 | .i64 => "A64Stave.I"

def bits (v : View) : String := match v.width with
  | .w => "BitVec 32"
  | .x => "BitVec 64"

end View

namespace Port

structure Port where
  f : String
  mod : String
  id : String
  number : String
  args : List (String × View)
  ret : View
  sig : A64Run.Sig
  total : Bool

def commas (l : List String) : String := "[" ++ ", ".intercalate l ++ "]"

def Port.binders (p : Port) : String := String.join (p.args.map fun (x, v) => s!" ({x} : {v.bits})")
def Port.vals (p : Port) : String := commas (p.args.map fun (x, v) => s!"{v.out} {x}")
def Port.call (p : Port) : String := p.f ++ String.join (p.args.map fun (x, _) => " " ++ x)
def Port.views (p : Port) : String := commas (p.args.map fun (_, v) => s!"A64Stave.View.{v.name}")
def Port.regs (p : Port) : String := commas (p.args.map fun (x, v) => match v.width with | .w => s!"A64Run.Val.w {x}" | .x => s!"A64Run.Val.x {x}")

def Port.follows (p : Port) : String :=
  s!"A64Stave.Follows W {p.mod} {p.id} {p.vals} {p.sig.exact} {p.ret.out} ({if p.total then s!"some ({p.call})" else p.call})"

def Port.den (p : Port) : String :=
  if p.total then s!"(fun as => some ({p.f}.blocks 0 as))" else s!"(fun as => {p.f}.blocks 0 as A64Run.noMem)"

def Port.refined (p : Port) : String :=
  let names := String.join (p.args.map fun (x, _) => " " ++ x)
  let body := if p.args.isEmpty then s!"{p.f}.port W" else s!"fun{p.binders} => {p.f}.port W{names}"
  s!"theorem {p.f}.refined (W : Ir.World) : A64Stave.Refined W {p.mod} {p.id} {p.views} A64Stave.View.{p.ret.name} ({p.f}.unit).sig {p.den} :=\n" ++
  s!"  A64Stave.refined_of (by kernel_rfl) (by kernel_exact ({body}))"

def Port.hyps (p : Port) : String :=
  let regs := String.join (p.args.zipIdx.map fun ((x, v), i) =>
    let k := p.sig.key i
    let at_ := if k < 64 then s!"A64Run.gpr s {k}" else s!"A64Run.low64 s {k - 64}"
    match v.width with
    | .w => s!" (h{i} : ({at_}).setWidth 32 = {x})"
    | .x => s!" (h{i} : {at_} = {x})")
  s!"(W : Ir.World) \{img : A64Run.Mem} \{base : BitVec 64} (hl : {p.f}.Loaded img base) \{s : A64.State} (hp : A64Run.Pre img base {p.sig.depth} s){p.binders}{regs}"

def Port.old (p : Port) (r : String) : String :=
  let at_ := if p.sig.fret then "A64Run.low64 t 0" else "A64Run.gpr t 0"
  let res := match p.sig.ret with | .w => s!"({at_}).setWidth 32" | .x => at_
  s!"∃ k t, A64Run.runN k s = some t ∧ {res} = {r} ∧ A64Run.Post {p.sig.depth} {commas (p.sig.keep.map toString)} s t"

def Port.new (p : Port) (r : String) : String :=
  s!"∀ m, Ir.Code.Spec W {p.mod} {p.id} {p.vals} m fun v n => v = some ({p.ret.out} {r}) ∧ n = m"

def Port.lost (p : Port) : String :=
  s!"(∀ k, (A64Run.runN k s).isSome = true) ∧ ∀ m, A64Stave.Endless W {p.mod} {p.id} {p.vals} m"

def Port.use (p : Port) : String :=
  let hs := if p.args.isEmpty then "trivial" else "⟨" ++ String.join ((List.range p.args.length).map fun i => s!"h{i}, ") ++ "trivial⟩"
  s!"(({p.f}.refined W)) ({p.f}.meets hl) {p.regs} hp rfl {hs}"

def Port.joined (p : Port) : String :=
  let head := s!"theorem {p.f}.port_joined {p.hyps} :\n"
  if p.total then
    head ++ s!"    ({p.old s!"({p.call})"}) ∧ {p.new s!"({p.call})"} := by\n  kernel_exact (A64Stave.refined_joined {p.use}).1 _ rfl"
  else if p.sig.exact then
    head ++ s!"    (∀ r, {p.call} = some r → ({p.old "r"}) ∧ {p.new "r"}) ∧ ({p.call} = none → {p.lost}) := by\n" ++
      s!"  have h := A64Stave.refined_joined {p.use}\n  kernel_exact And.intro h.1 (h.2 rfl)"
  else
    head ++ s!"    ∀ r, {p.call} = some r → ({p.old "r"}) ∧ {p.new "r"} := by\n  kernel_exact (A64Stave.refined_joined {p.use}).1"

def Port.bytes (p : Port) : Option String :=
  let head := s!"theorem {p.f}.port_bytes {p.hyps} :\n"
  if p.total then
    let names := String.join (p.args.map fun (x, _) => " " ++ x)
    let hs := String.join ((List.range p.args.length).map fun i => s!" h{i}")
    some (head ++ s!"    ∃ r, ({p.old "r"}) ∧ {p.new "r"} :=\n  ⟨_, {p.f}.port_joined W hl hp{names}{hs}⟩")
  else if p.sig.exact then
    some (head ++ s!"    (∃ r, ({p.old "r"}) ∧ {p.new "r"}) ∨ ({p.lost}) := by\n  kernel_exact A64Stave.refined_bytes {p.use} rfl")
  else none

def callRule (mod id number name : String) (args : List (String × View)) (ret : View) (value proof : String) (e : Bool) : String :=
  let bs := String.join (args.map fun (x, v) => s!" ({x} : {v.bits})")
  let vals := commas (args.map fun (x, v) => s!"{v.out} {x}")
  let (rule, callee) := if e then (s!"{name}_ends", "A64Stave.CalleeE") else (name, "Ir.Code.Callee")
  s!"theorem {rule} \{W : Ir.World} \{m : Ir.Mem} \{K : Ir.Code.Post} \{ty : Option Ir.Ty}{bs} (hty : A64Stave.givesAt {mod} {id} ty = true) :\n" ++
  s!"    {callee} W {mod} ty {number} {vals} m K ↔ K (some ({ret.out} {value})) m :=\n  {if e then "A64Stave.callE_of" else "A64Stave.call_of"} {proof} (by refine_fits) hty"

def Port.callRules (p : Port) : List String :=
  if !p.total then [] else
  let names := String.join (p.args.map fun (x, _) => " " ++ x)
  let proof := s!"(fun m => ({p.f}.port W{names} m).1 _ rfl)"
  [false, true].map fun e => callRule p.mod p.id p.number s!"{p.f}.port_call" p.args p.ret s!"({p.call})" proof e

def run (s : String) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s with
  | .ok c => elabCommand c
  | .error e => throwError "refine_port: {e}\n{s}"

end Port

syntax portArg := "(" ident " : " ident ")"
syntax "refine_port " ident " := " ident portArg* " : " ident " by " tacticSeq : command

def viewOf (t : TSyntax `ident) : CommandElabM View := match View.ofName t.getId.toString with
  | some v => return v
  | none => throwErrorAt t "one of u32, u64, usize, i32, i64 is expected"

def argOf (a : TSyntax ``portArg) : CommandElabM (String × View) := match a with
  | `(portArg| ($x:ident : $t:ident)) => return (x.getId.toString, ← viewOf t)
  | _ => throwErrorAt a "an argument is expected"

def fill (s : String) (ts : Option (TSyntax ``Parser.Tactic.tacticSeq)) (hole : Name) (e : Syntax) : CommandElabM Unit := do
  match Parser.runParserCategory (← getEnv) `command s with
  | .error e => throwError "{e}\n{s}"
  | .ok c => elabCommand (← c.replaceM fun s =>
      if s.isOfKind ``Parser.Tactic.tacticSeq && ts.isSome then return ts.map (·.raw) else if s.isIdent && s.getId == hole then return some e else return none)

def numberOf (fn : Name) : CommandElabM String := liftTermElabM do
  let some k ← (Meta.evalNat (← Meta.whnfD (.const fn []))).run | throwError "{fn} is not a number"
  return toString k

syntax "refine_helper " ident " := " ident portArg* " : " ident " => " term " by " tacticSeq : command

elab_rules : command
  | `(refine_helper $f:ident := $p:ident $as:portArg* : $r:ident => $v:term by $ts:tacticSeq) => do
    let n := f.getId.toString
    let fn ← liftCoreM <| realizeGlobalConstNoOverload p
    let some mod := Cmd.moduleOf fn | throwErrorAt p "the IR function must be named MODULE.at.NAME"
    let args ← as.toList.mapM argOf
    let ret ← viewOf r
    let bs := String.join (args.map fun (x, v) => s!" ({x} : {v.bits})")
    let vals := Port.commas (args.map fun (x, v) => s!"{v.out} {x}")
    let value := s!"(refineHole : {ret.bits})"
    fill s!"theorem {n} (W : Ir.World){bs} (m : Ir.Mem) : Ir.Code.Spec W {mod} {fn} {vals} m fun v n => v = some ({ret.out} {value}) ∧ n = m := by skip" (some ts) `refineHole v
    let names := String.join (args.map fun (x, _) => " " ++ x)
    for e in [false, true] do
      fill (Port.callRule mod.toString fn.toString (← numberOf fn) s!"{n}.call" args ret value s!"({n} W{names})" e) none `refineHole v

elab_rules : command
  | `(refine_port $f:ident := $p:ident $as:portArg* : $r:ident by $ts:tacticSeq) => do
    let n := f.getId
    let fn ← liftCoreM <| realizeGlobalConstNoOverload p
    let some mod := Cmd.moduleOf fn | throwErrorAt p "the IR function must be named MODULE.at.NAME"
    let args ← as.toList.mapM argOf
    let ret ← viewOf r
    let u ← liftTermElabM <| A64Run.Check.evalFn (.str n "unit")
    if args.map (·.2.width) != u.sig.args || ret.width != u.sig.ret then throwErrorAt f "the widths of the arguments or of the result are not those of {n}"
    let total := !((← getConstInfo (.str n "blocks")).type.isAppOf ``A64Run.Blocks)
    let q : Port.Port := ⟨n.toString, mod.toString, fn.toString, ← numberOf fn, args, ret, u.sig, total⟩
    let head := s!"theorem {q.f}.port (W : Ir.World){q.binders} : {q.follows} := by skip"
    fill head (some ts) .anonymous .missing
    Port.run q.refined
    Port.run q.joined
    if let some b := q.bytes then Port.run b
    q.callRules.forM Port.run

end A64Stave

import Std.Data.TreeMap
import Ir
import IrText.Print
set_option autoImplicit false

namespace Ir.Face

def kindOf : Why → String
  | .text _ _ => "text" | .unsupported _ => "unsupported" | .search _ _ => "search" | .noReason _ _ => "noReason"
  | .differs _ _ _ => "differs" | .limit => "limit" | .callee _ => "callee"

def pathOf (M : Module) (f : FnId) : String := ((M.head? f).map (·.path)).getD "?"

def saying (M : Module) : Why → String
  | .text l m => s!"line {l}: {m}"
  | .unsupported m => m
  | .search b m => s!"b{b}: {m}"
  | .noReason b p => s!"b{b}, place {p}: no reason was found for a check that is gone"
  | .differs b p m => s!"b{b}, place {p}: {m}"
  | .limit => "the search stopped at its limit"
  | .callee f => s!"it calls {pathOf M f}"

def commas (l : List String) : String := ",".intercalate l

mutual
def tyFace (T : Tables) : Nat → Ty → String
  | 0, _ => ".."
  | n + 1, t =>
    let f := tyFace T n
    match T.types.key t with
    | .int s w => (if s then "i" else "u") ++ Read.IntW.text w
    | .float w => "f" ++ Read.FltW.text w
    | .bool => "bool" | .char => "char" | .str => "str"
    | .ref w u => (if w then "&mut " else "&") ++ f u
    | .ptr w u => (if w then "*mut " else "*") ++ f u
    | .array u k => s!"[{f u};{k}]"
    | .slice u a => s!"[{f u}]" ++ (a.elim "" fun a => s!"align {a}")
    | .tuple ts => "(" ++ commas (ts.map f) ++ ")"
    | .adt d as => ((T.decls.find? (·.1 == d)).elim "?" (·.2.2)) ++ argsFace T n as
    | .fn ps r ns => "fn(" ++ commas (ps.map f) ++ ")" ++ f r ++ toString ns
    | .vec u k => s!"{f u}x{k}"
    | .mask w k => s!"mask{w}x{k}"
termination_by n => (n, 0)

def argsFace (T : Tables) (n : Nat) (as : List GArg) : String :=
  if as.isEmpty then "" else "<" ++ commas (as.map fun | .ty t => tyFace T n t | .num z => toString z) ++ ">"
termination_by (n, 1)
end

def fnFace (M : Module) (f : FnId) : String :=
  match M.head? f with
  | some h => h.path ++ argsFace M.tab 6 h.gargs ++ (if h.name.unchecked then ".u" else "")
  | none => "?"

def opndFace (M : Module) : Opnd → String
  | .val v => s!"%{v}"
  | .int z _ => toString z
  | .float w b => s!"{Read.FltW.text w}:{b}"
  | .str s => toString (repr ((M.tab.strs.getD s []).map (·.toNat)))
  | .fn f => fnFace M f
  | .ty t => tyFace M.tab 6 t

def opFace (M : Module) : Op → String
  | .call f => "call " ++ fnFace M f
  | .fnMake f => "fn.make " ++ fnFace M f
  | .staticAddr i => "static " ++ ((M.tab.statics[i]?).elim "?" (·.path))
  | o => toString (repr o)

def words (l : List String) : String := " ".intercalate l

def instFace (M : Module) (place : Nat → String) (i : Inst) : String :=
  words ([i.res.elim "" fun r => s!"%{r}", opFace M i.op, i.ty.elim "" (tyFace M.tab 6)] ++ i.args.map (opndFace M) ++
    (i.site.map place).toList)

def targetFace (M : Module) (t : Target) : String := words (s!"b{t.blk}" :: t.args.map (opndFace M))

def termFace (M : Module) : Term → String
  | .br t => "br " ++ targetFace M t
  | .cbr c t f => words ["cbr", opndFace M c, targetFace M t, targetFace M f]
  | .switch c cs d => words (["switch", opndFace M c] ++ cs.map (fun x => s!"{x.1}:{targetFace M x.2}") ++ [targetFace M d])
  | .ret o => "ret " ++ o.elim "" (opndFace M)
  | .unreachable => "unreachable"

def bodyFace (M : Module) (place : Nat → String) (f : FnId) : List String :=
  match M.body? f with
  | none => ["no body"]
  | some bs => bs.toList.flatMap fun b =>
    words ("block" :: b.params.map fun p => s!"%{p.1}:{tyFace M.tab 6 p.2}") :: b.insts.toList.map (instFace M place) ++ [termFace M b.term]

def mixed (h : UInt64) (s : String) : UInt64 :=
  (s.toUTF8.foldl (fun h b => (h ^^^ b.toUInt64) * 1099511628211) h ^^^ 10) * 1099511628211

def hex : Nat → Nat → List Char
  | 0, _ => []
  | n + 1, x => hex n (x / 16) ++ ["0123456789abcdef".toList.getD (x % 16) '0']

def placed (M : Module) (f : FnId) (seen : Std.TreeMap Nat Nat) : Std.TreeMap Nat Nat :=
  ((M.body? f).getD #[]).foldl (fun s b => b.insts.foldl (fun s i => match i.site with
    | some x => if s.contains x then s else s.insert x s.size
    | none => s) s) seen

def mark (A B : Module) (fs : List FnId) : String :=
  let seen := fs.foldl (fun s f => placed B f (placed A f s)) ∅
  let place := fun s => s!"!{(seen[s]?).getD 0}"
  let faces := fs.flatMap fun f => bodyFace A place f ++ ["to"] ++ bodyFace B place f
  String.ofList (hex 16 ((faces.foldl mixed 14695981039346656037).toNat))

def instGoals (i : Inst) : List FnId :=
  let own := match i.op with | .call f | .fnMake f => [f] | _ => []
  own ++ i.args.filterMap fun | .fn f => some f | _ => none

def termGoals (t : Term) : List FnId := t.opnds.filterMap fun | .fn f => some f | _ => none

def goalsOf (M : Module) (f : FnId) : List FnId :=
  ((M.body? f).getD #[]).toList.flatMap fun b => b.insts.toList.flatMap instGoals ++ termGoals b.term

def around (M : Module) (f : FnId) : List FnId :=
  let seen := (goalsOf M f).foldl (fun s g => s.insert g ()) (∅ : Std.TreeMap Nat Unit)
  let seen := (List.range M.fns.size).foldl (fun s g => if (goalsOf M g).contains f then s.insert g () else s) seen
  (seen.erase f).toList.map (·.1)

structure Count where
  insts : Nat := 0
  checks : Nat := 0
  calls : Nat := 0
  selects : Nat := 0
  loads : Nat := 0
  stores : Nat := 0

def Count.add (c : Count) (i : Inst) : Count :=
  let c := { c with insts := c.insts + 1 }
  match i.op with
  | .checkBounds => { c with checks := c.checks + 1 }
  | .call _ | .callInd => { c with calls := c.calls + 1 }
  | .select => { c with selects := c.selects + 1 }
  | .load => { c with loads := c.loads + 1 }
  | .store => { c with stores := c.stores + 1 }
  | _ => c

def countOf (which : String → Bool) (M : Module) : Count :=
  M.fns.foldl (fun c f => match f with
    | some f => if which f.head.path then (f.body.getD #[]).foldl (fun c b => b.insts.foldl Count.add c) c else c
    | none => c) {}

def Count.text (c : Count) : String :=
  s!"instructions {c.insts} checks {c.checks} calls {c.calls} selects {c.selects} loads {c.loads} stores {c.stores}"

end Ir.Face

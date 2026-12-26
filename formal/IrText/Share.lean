import IrText.Body
import IrText.Place
import IrText.Layout
set_option autoImplicit false

namespace Ir.Read

deriving instance Hashable for IntW
deriving instance Hashable for FltW
deriving instance Hashable for GArg
deriving instance Hashable for Key

structure Numbers where
  types : Array Ty
  shapes : Array Ty
  strs : Array Nat
  decls : Array Nat
  fns : Array FnId

structure Pool where
  keys : Array Key
  keyAt : Std.HashMap Key Ty
  shapes : Array (Option Shape)
  decls : Array (Nat × Bool × String)
  declAt : Std.HashMap Nat Nat
  strs : Array (List UInt8)
  strAt : Std.HashMap (List UInt8) Nat
  heads : Array Head
  fnAt : Std.HashMap FnName FnId
  sites : Array Site
  statics : Array Static
  main : Option FnId
  cell : Option Nat

abbrev Same := Except String

def Pool.empty : Pool := ⟨#[], ∅, #[], #[], ∅, #[], ∅, #[], ∅, #[], #[], none, none⟩

def GArg.over {m : Type → Type} [Monad m] (f : Ty → m Ty) : GArg → m GArg
  | .ty t => return .ty (← f t)
  | .num n => return .num n

def Key.over {m : Type → Type} [Monad m] (f : Ty → m Ty) : Key → m Key
  | .ref w t => return .ref w (← f t)
  | .ptr w t => return .ptr w (← f t)
  | .array t n => return .array (← f t) n
  | .slice t a => return .slice (← f t) a
  | .tuple ts => return .tuple (← ts.mapM f)
  | .adt d as => return .adt d (← as.mapM (GArg.over f))
  | .fn ps r ns => return .fn (← ps.mapM f) (← f r) ns
  | .vec t n => return .vec (← f t) n
  | k => return k

def Shape.over (f : Ty → Same Ty) : Ir.Shape → Same Ir.Shape
  | .struct ts => return .struct (← ts.mapM f)
  | .enum vs => return .enum (← vs.mapM (List.mapM f))

def Pool.addKey (p : Pool) (k : Key) : Ty × Pool :=
  match p.keyAt[k]? with
  | some t => (t, p)
  | none =>
    let t := p.keys.size
    (t, { p with keys := p.keys.push k, keyAt := p.keyAt.insert k t, shapes := p.shapes.push none })

structure Meet where
  pool : Pool
  map : Array (Option Ty)

def meet (own : Array Key) : Nat → Ty → StateT Meet Same Ty
  | 0, t => throw s!"type t{t} is a part of itself"
  | n + 1, t => do
    match (← get).map.getD t none, own[t]? with
    | some u, _ => return u
    | none, none => throw s!"no type t{t}"
    | none, some k =>
      let k ← Key.over (meet own n) k
      modifyGet fun s =>
        let (u, p) := s.pool.addKey k
        (u, ⟨p, s.map.setIfInBounds t (some u)⟩)

def Pool.seed (p : Pool) (keys : Array Key) : Pool :=
  if p.keys.isEmpty then
    { p with keys := keys, shapes := .replicate keys.size none, keyAt := keys.zipIdx.foldl (fun m x => m.insert x.1 x.2) ∅ }
  else p

def distinct (ns : Array Nat) (size : Nat) : Bool :=
  (ns.foldl (fun (a : Array Bool × Bool) n => (a.1.setIfInBounds n true, a.2 && !(a.1.getD n true))) (.replicate size false, true)).2

def Pool.addTypes (p : Pool) (keys : Array Key) : Same (Pool × Array Ty) := do
  let ((), s) ← ((List.range keys.size).forM fun t => do let _ ← meet keys (keys.size + 1) t : StateT Meet Same Unit).run
    ⟨p.seed keys, .replicate keys.size none⟩
  let ts := s.map.map (·.getD s.pool.keys.size)
  unless distinct ts s.pool.keys.size do throw "two types with one key"
  return (s.pool, ts)

def find (what : String) (ns : Array Nat) (n : Nat) : Same Nat :=
  match ns[n]? with
  | some t => .ok t
  | none => .error s!"no {what}{n}"

def Pool.addShape (tys : Array Ty) (p : Pool) (x : Ty × Shape) : Same Pool := do
  let t ← find "type t" tys x.1
  let s ← Shape.over (find "type t" tys) x.2
  match p.shapes.getD t none with
  | none => return { p with shapes := p.shapes.setIfInBounds t (some s) }
  | some s' => if s = s' then return p else throw s!"another shape of type t{x.1}"

def Pool.addDecl (x : Pool × Array Nat) (d : Nat × Bool × String) : Same (Pool × Array Nat) := do
  let (p, ns) := x
  match p.declAt[d.1]? with
  | some k => if p.decls[k]? = some d then return (p, ns.push k) else throw s!"another declaration d{d.1}"
  | none =>
    let k := p.decls.size
    return ({ p with decls := p.decls.push d, declAt := p.declAt.insert d.1 k }, ns.push k)

def Pool.addStr (x : Pool × Array Nat) (s : List UInt8) : Pool × Array Nat :=
  let (p, ns) := x
  match p.strAt[s]? with
  | some k => (p, ns.push k)
  | none =>
    let k := p.strs.size
    ({ p with strs := p.strs.push s, strAt := p.strAt.insert s k }, ns.push k)

def Head.over (tys : Array Ty) (h : Head) : Same Head := do
  let f := find "type t" tys
  return { h with gargs := ← h.gargs.mapM (GArg.over f), params := ← h.params.mapM f, ret := ← h.ret.mapM f }

def Pool.addFn (tys : Array Ty) (x : Pool × Array FnId × Array Head) (q : Part) : Same (Pool × Array FnId × Array Head) := do
  let (p, ns, hs) := x
  let h ← Head.over tys q.head
  match p.fnAt[h.name]? with
  | some f => match p.heads[f]? with
    | some g =>
      if g.path = h.path ∧ g.gargs = h.gargs then return (p, ns.push f, hs.push h)
      else throw s!"{h.path} has the name of {g.path}"
    | none => throw "a function without a head"
  | none =>
    let f := p.heads.size
    return ({ p with heads := p.heads.push h, fnAt := p.fnAt.insert h.name f }, ns.push f, hs.push h)

def Static.over (tys : Array Ty) (strs : Array Nat) (count : Nat) (s : Static) : Same Static := do
  let refs ← s.refs.mapM fun r => do
    let t ← match r.target with
      | .inl k => Sum.inl <$> find "string s" strs k
      | .inr k => if k < count then pure (Sum.inr k) else throw s!"no static {k}"
    return { r with target := t }
  return { s with ty := ← find "type t" tys s.ty, refs := refs }

def firstDiff {α : Type} [DecidableEq α] (a b : Array α) : Nat :=
  ((List.range a.size).find? fun i => a[i]? ≠ b[i]?).getD a.size

structure Entry where
  level : Level
  numbers : Numbers
  heads : Array Head
  parts : Array (List Claim × Nat)

def Pool.main? (p : Pool) (own : Array FnId) (t : Top) : Same (Option FnId) :=
  match t.main with
  | none => return none
  | some n => match p.fnAt[n]? with
    | some f => if own.contains f then return some f else throw "main is a function that this text does not have"
    | none => throw "main is no function"

def Pool.add (p : Pool) (first : Bool) (t : Top) : Same (Pool × Entry) := do
  let (p, tys) ← p.addTypes t.keys
  let p ← t.shapes.foldlM (Pool.addShape tys) p
  let (p, decls) ← t.decls.foldlM Pool.addDecl (p, #[])
  let (p, strs) := t.strs.foldl Pool.addStr (p, #[])
  unless distinct strs p.strs.size do throw "two strings with the same bytes"
  let (p, fns, heads) ← t.fns.foldlM (Pool.addFn tys) (p, #[], #[])
  unless distinct fns p.heads.size do throw "two functions with one name"
  let statics ← t.statics.mapM (Static.over tys strs t.statics.size)
  let main ← p.main? fns t
  let p ← if first then pure { p with sites := t.sites, statics := statics, main := main, cell := t.cell } else do
    unless p.sites = t.sites do throw s!"another site {firstDiff p.sites t.sites}"
    unless p.statics = statics do throw s!"another static {firstDiff p.statics statics}"
    unless p.main = main do throw "another main"
    unless p.cell = t.cell do throw "another cell"
    pure p
  return (p, ⟨t.level, ⟨tys, t.shapes.map (·.1), strs, decls, fns⟩, heads, t.fns.map fun q => (q.claims, q.start)⟩)

def Pool.base (p : Pool) : Pool × Base :=
  let p := Base.keys.foldl (fun p k => (p.addKey k).2) p
  let at? := fun (k : Key) => p.keyAt[k]?
  let s := p.addKey (.ref false (p.keyAt.getD .str 0))
  (s.2, ⟨at? .bool, at? (.int false .size), at? (.int false .w64), at? (.int true .w64), at? (.int false .w32),
    at? (.int false .w16), at? (.int false .w8), at? (.float .f16), at? (.float .bf16), at? (.float .f32),
    at? (.float .f64), some s.1⟩)

def Pool.init (p : Pool) : Option FnId := p.heads.findIdx? fun h => h.known && h.path == "runtime.cpu.init"

end Ir.Read

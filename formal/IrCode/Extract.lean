import IrText.Texts
import IrText.Face
import IrWf.Sound
set_option autoImplicit false

namespace Ir.Extract

def roots : List String :=
  ["w_add_raw", "w_neg_raw", "w_sub_raw", "w_neg_bit", "w_lt", "w_add_sub", "w_mul_u32", "int_width", "int_range", "w_fits",
    "le_goal", "node_eq", "node_len", "node_val", "Stated.push", "Cx.push_eq_k", "Cx.push_pair_eq", "reject_text", "Stated.has"].map ("ir.wcheck." ++ ·)

structure Kept where
  key : Key
  shape : Option Shape
  lay : Lay

structure State where
  tys : Array (Ty × Kept) := #[]
  tyAt : Std.HashMap Ty Ty := ∅
  whole : Std.HashSet Ty := ∅
  decls : Array Nat := #[]
  strs : Array Nat := #[]
  sites : Array Nat := #[]
  statics : Array Nat := #[]
  fns : Array FnId := #[]

abbrev Take := ReaderT Module (StateT State (Except String))

def index (what : String) (get : State → Array Nat) (put : State → Array Nat → State) (n : Nat) : Take Nat := do
  let s ← getThe State
  match (get s).idxOf? n with
  | some k => return k
  | none =>
    if (get s).size > 100000 then throw s!"too many of {what}"
    set (put s ((get s).push n))
    return (get s).size

def decl := index "declarations" (·.decls) ({ · with decls := · })
def str := index "strings" (·.strs) ({ · with strs := · })
def site := index "sites" (·.sites) ({ · with sites := · })
def static := index "statics" (·.statics) ({ · with statics := · })
def fn := index "functions" (·.fns) ({ · with fns := · })

def seen (t : Ty) (k : Kept) : Take Ty := do
  let s ← getThe State
  let n := s.tys.size
  set { s with tys := s.tys.push (t, k), tyAt := s.tyAt.insert t n }
  return n

def named (f : Ty → Take Ty) (k : Key) : Take Key := do
  match ← Read.Key.over f k with
  | .adt d as => return .adt (← decl d) as
  | k => return k

def outer : Nat → Ty → Take Ty
  | 0, t => throw s!"type {t} is too deep"
  | n + 1, t => do
    match (← getThe State).tyAt[t]? with
    | some u => return u
    | none =>
      let T := (← read).tab.types
      let k ← named (outer n) (T.key t)
      seen t ⟨k, none, ⟨(T.lay t).size, (T.lay t).align, []⟩⟩

def Shape.over (f : Ty → Take Ty) : Shape → Take Shape
  | .struct ts => return .struct (← ts.mapM f)
  | .enum vs => return .enum (← vs.mapM (List.mapM f))

def inner (fuel : Nat) : Nat → Ty → Take Ty
  | 0, t => throw s!"type {t} is a part of itself"
  | n + 1, t => do
    if (← getThe State).whole.contains t then return ← outer fuel t
    modifyThe State fun s => { s with whole := s.whole.insert t }
    let T := (← read).tab.types
    match T.key t with
    | .ref _ _ | .ptr _ _ | .fn _ _ _ => pure ()
    | k => let _ ← Read.Key.over (inner fuel n) k
    let shape ← (T.shapes.getD t none).mapM (Shape.over (inner fuel n))
    let u ← outer fuel t
    modifyThe State fun s => { s with tys := s.tys.modify u fun x => (x.1, { x.2 with shape := shape, lay := T.lay t }) }
    return u

def ty (t : Ty) : Take Ty := do
  let n := (← read).tab.types.keys.size + 1
  inner n n t

def opnd : Opnd → Take Opnd
  | .int z t => return .int z (← t.mapM ty)
  | .str s => return .str (← str s)
  | .fn f => return .fn (← fn f)
  | .ty t => return .ty (← ty t)
  | o => return o

def op : Op → Take Op
  | .call f => return .call (← fn f)
  | .fnMake f => return .fnMake (← fn f)
  | .staticAddr i => return .staticAddr (← static i)
  | .callInd | .callOnStack | .cpuInit => throw "a call of an unknown function"
  | .table _ => throw "a table of the whole program"
  | o => return o

def reaches : Op → Bool
  | .load | .store | .storeStream | .addrField _ | .addrEnumField _ _ | .addrElem | .slot | .vecMem _ => true
  | _ => false

def takesSite (M : Module) : Op → Bool
  | .call f => match M.fn? f with
    | some x => x.head.known && (x.head.path == "runtime.errtrace.restart" || x.head.path == "runtime.errtrace.push")
    | none => false
  | _ => false

def row : Opnd → Take Opnd
  | .int z t => return .int (← site z.toNat) (← t.mapM ty)
  | _ => throw "a trace of an unknown site"

structure Options where
  namespace_ : String := "Ir.Code"
  modName : String := "wcheck"
  stripPrefix : String := "ir.wcheck."
  allowLevels : List Level := [.checked]
  cutErrtrace : Bool := true
  relSites : Bool := true
  emitFullHead : Bool := false
  fnLimit : Nat := 1000

def Options.wcheck : Options := {}

def Options.pkg (ns name : String) (levels : List Level) : Options :=
  { namespace_ := ns
    modName := name
    stripPrefix := ""
    allowLevels := levels
    cutErrtrace := false
    relSites := false
    emitFullHead := true
    fnLimit := 1000 }

def inst (opts : Options) (i : Inst) : Take Inst := do
  let T := (← read).tab.types
  let t ← i.ty.mapM ty
  let ts ← i.tys.mapM (·.mapM ty)
  if reaches i.op then for u in i.ty.toList ++ i.tys.filterMap id do
    let _ ← ty (T.pointee u)
  let as ← i.args.mapM (if opts.cutErrtrace && takesSite (← read) i.op then row else opnd)
  return ⟨i.res, ← op i.op, t, as, ts, ← i.site.mapM site⟩

def target (t : Target) : Take Target := return ⟨t.blk, ← t.args.mapM opnd⟩

def term : Term → Take Term
  | .br t => return .br (← target t)
  | .cbr c t f => return .cbr (← opnd c) (← target t) (← target f)
  | .switch c cs d => return .switch (← opnd c) (← cs.mapM fun x => return (x.1, ← target x.2)) (← target d)
  | .ret o => return .ret (← o.mapM opnd)
  | .unreachable => return .unreachable

def block (opts : Options) (b : Block) : Take Block :=
  return ⟨← b.params.mapM (fun p => return (p.1, ← ty p.2)), ← b.insts.mapM (inst opts), ← term b.term⟩

def body (opts : Options) (x : Fn) : Take Fn := do
  let n ← fn ((← read).fns.findIdx fun y => match y with | some y => y.head.name == x.head.name | none => false)
  let h := x.head
  let h : Head := { h with
    name := ⟨[n], h.name.unchecked⟩
    gargs := ← h.gargs.mapM (Read.GArg.over ty)
    params := ← h.params.mapM ty
    ret := ← h.ret.mapM ty
    site := ← h.site.mapM site }
  match x.body with
  | some bs => return ⟨h, x.claims, some (← bs.mapM (block opts))⟩
  | none => throw s!"{h.path} has no body"

def follow (opts : Options) : Nat → Array Fn → Take (Array Fn)
  | 0, _ => throw "too many functions"
  | n + 1, done => do
    match (← getThe State).fns[done.size]? with
    | none => return done
    | some f => match (← read).fn? f with
      | some x => follow opts n (done.push (← body opts x))
      | none => throw s!"no function {f}"

def find (M : Module) (path : String) : Except String FnId :=
  match (List.range M.fns.size).filter fun f => match M.fn? f with
      | some g => g.head.path == path && g.head.gargs.isEmpty && !g.head.name.unchecked
      | none => false with
  | [f] => .ok f
  | [] => .error s!"no function {path}"
  | _ => .error s!"more than one function {path}"

def nearer (M : Module) (s : Site) : Site :=
  let line := M.fns.findSome? fun x => match x with
    | some x => if x.head.path == s.path then x.head.site.bind (M.tab.sites[·]?) else none
    | none => none
  { s with line := s.line - (line.elim 0 (·.line)) }

def extractWith (opts : Options) (M : Module) (paths : List String) : Except String Module := do
  let fs ← paths.mapM (find M)
  let run : Take (Array Fn) := do
    for f in fs do let _ ← fn f
    let ns ← follow opts opts.fnLimit #[]
    for i in (← getThe State).statics do
      match M.tab.statics[i]? with
      | some s => if s.refs.isEmpty then let _ ← ty s.ty else throw "a static that points to another"
      | none => throw s!"no static {i}"
    return ns
  let (ns, s) ← (run.run M).run {}
  let T : Types := ⟨s.tys.map (·.2.key), s.tys.map (·.2.shape), s.tys.map (·.2.lay)⟩
  let tab : Tables := {
    target := M.tab.target
    release := M.tab.release
    types := T
    decls := s.decls.toList.zipIdx.filterMap fun (d, k) => (M.tab.decls.find? (·.1 == d)).map fun x => (k, x.2)
    strs := s.strs.map fun i => M.tab.strs.getD i []
    sites := s.sites.filterMap fun i => (M.tab.sites[i]?).map (if opts.relSites then nearer M else id)
    statics := s.statics.filterMap fun i => (M.tab.statics[i]?).map fun x => { x with ty := s.tyAt.getD x.ty 0 }
    main := none
    init := none
    cell := none }
  let N : Module := ⟨tab, M.level, ns.map some⟩
  match N.flaw with
  | some x => .error s!"{((N.head? x.fn).map (·.path)).getD "?"}, b{x.blk}, place {x.pos}: {x.what}"
  | none => match Wf.check N with
    | .ok _ => return N
    | .error w => .error s!"what was taken is not well formed: {Face.saying N w}"

def extract (M : Module) (paths : List String) : Except String Module :=
  extractWith Options.wcheck M paths

end Ir.Extract

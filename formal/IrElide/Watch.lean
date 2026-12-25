import Ir.Walk
import Ir.Shaped
import IrKit.Stack
import IrElide.Abs
set_option autoImplicit false

namespace Ir.Elide

structure Glance where
  spot : Word
  ty : Ty
  got : Int
deriving DecidableEq, Repr

structure Seen where
  env : Env
  log : List Glance

def glance (F : Fixed) (A : Module) (i : Inst) (before after : Env) : List Glance :=
  match i.op, i.ty, i.res, i.args with
  | .load, some ty, some r, o :: _ => match after[r]? with
    | some (.int z) => [⟨(opnd F A.tab before o).word, ty, z⟩]
    | _ => []
  | _, _, _, _ => []

def glances (F : Fixed) (A : Module) (s t : State) : List Glance :=
  match s.frames, t.frames with
  | f :: _, g :: _ => match A.code f with
    | some (.inl i) => glance F A i f.env g.env
    | _ => []
  | _, _ => []

def Seen.saw (l : List Glance) (e : Seen) : Seen := { e with log := e.log ++ l }

def arrived (t : State) : Seen := ⟨(t.frames.head?.map (·.env)).getD ∅, []⟩

def notes (F : Fixed) (A : Module) (s t : State) (G : List Seen) : List Seen :=
  if s.frames.length < t.frames.length then arrived t :: G
  else if t.frames.length < s.frames.length then G.tail
  else G.map (Seen.saw (glances F A s t))

structure From (S : Starts) (W : World) (A : Module) (s : State) : Prop where
  intro ::
  from_start : ∃ f as m c t tr, S f as m ∧ ArgsOk A f as ∧ m.Ok ∧ start A c f as m = some t ∧ Runs W A t tr s

theorem From.step {S : Starts} {W : World} {A : Module} {s s' : State} {tr : List Event} (h : From S W A s) (k : Step W A s tr s') :
    From S W A s' := by
  obtain ⟨f, as, m, c, t, tr', a, b, d, e, r⟩ := h
  exact ⟨f, as, m, c, t, tr' ++ tr, a, b, d, e, r.append (.one k)⟩

theorem From.reached {S : Starts} {W : World} {A : Module} {s : State} (h : From S W A s) : Reached W A s := by
  obtain ⟨f, as, m, c, t, tr, _, b, d, e, r⟩ := h
  exact ⟨f, as, m, c, t, tr, b, d, e, r⟩

inductive Watched (S : Starts) (W : World) (A : Module) : State → List Seen → Prop
  | start {f as m c t} : S f as m → ArgsOk A f as → m.Ok → start A c f as m = some t → Watched S W A t [arrived t]
  | step {s t tr G} : Watched S W A s G → Step W A s tr t → Watched S W A t (notes W.toFixed A s t G)

def taken (u : FnId) (A : Module) : Bool :=
  A.fns.any fun g => ((g.bind (·.body)).getD #[]).any fun b => b.insts.any (fun i => i.op == .fnMake u || i.args.contains (.fn u)) ||
    b.term.opnds.contains (.fn u)

def doors : List String := ["runtime.start.entry", "runtime.start.entry_wasm", "runtime.gpu.start.entry"]

def begins (A : Module) (f : FnId) : Bool := A.tab.main == some f || (A.head? f).any fun h => doors.contains h.path

def shut (A : Module) (u : FnId) : Bool :=
  !begins A u && A.tab.init != some u && ((A.head? u).all fun h => h.symbol.isNone && !h.known) && !taken u A

def Aims (Z : Starts) (W : World) (A : Module) : Prop :=
  ∀ s, From Z W A s → ∀ f, s.frames.head? = some f → ∀ a, A.code f = some (.inl a) → ∀ fill q as st,
    act W.toFixed A.tab s.mem fill a.op a.ty a.tys (a.args.map (opnd W.toFixed A.tab f.env)) = .call q as st → a.op ≠ .call q → shut A q = false

def shares (A : Module) (f : FnId) (g : Place) : Bool :=
  match ((A.block? f 0).map (·.params)).bind (·[g.arg]?) with
  | some p => match A.tab.types.key p.2 with
    | .ref false u => match A.tab.types.key u, A.tab.types.shape u with
      | .adt d _, .struct fs => decide (A.tab.cell ≠ some d) && decide (cls A.tab.types g.ty < 8) &&
          (List.range fs.length).any fun k => fs[k]? == some g.ty && A.tab.types.offset p.2 0 k == g.off
      | _, _ => false
    | _ => false
  | none => false

def Seen.at (A : Module) (f : FnId) (e : Seen) (g : Place) : Option Word :=
  (((A.block? f 0).map (·.params)).bind (·[g.arg]?)).map fun p => (e.env.val p.1).word + BitVec.ofNat 64 g.off

def Steady (S : Starts) (W : World) (A : Module) : Prop :=
  ∀ s G, Watched S W A s G → ∀ (k : Nat) f e, s.frames[k]? = some f → G[k]? = some e → ∀ g, shares A f.fn g = true →
    ∀ a, e.at A f.fn g = some a → ∀ y z, ⟨a, g.ty, y⟩ ∈ e.log → ⟨a, g.ty, z⟩ ∈ e.log → y = z

theorem Watched.from_ {S : Starts} {W : World} {A : Module} {s : State} {G : List Seen} (h : Watched S W A s G) : From S W A s := by
  induction h with
  | start z a b c => exact ⟨_, _, _, _, _, [], z, a, b, c, .here _⟩
  | step _ st ih => exact ih.step st

theorem Watched.widen {Y Z : Starts} {W : World} {A : Module} (h : ∀ f as m, Y f as m → Z f as m) {s : State} {G : List Seen} (k : Watched Y W A s G) :
    Watched Z W A s G := by
  induction k with
  | start z a b c => exact .start (h _ _ _ z) a b c
  | step _ st ih => exact .step ih st

theorem Steady.fewer {Y Z : Starts} {W : World} {A : Module} (h : ∀ f as m, Y f as m → Z f as m) (k : Steady Z W A) : Steady Y W A :=
  fun s G r => k s G (r.widen h)

theorem From.fewer {Y Z : Starts} {W : World} {A : Module} (h : ∀ f as m, Y f as m → Z f as m) {s : State} (k : From Y W A s) : From Z W A s := by
  obtain ⟨f, as, m, c, t, tr, z, r⟩ := k
  exact ⟨f, as, m, c, t, tr, h _ _ _ z, r⟩

theorem Aims.fewer {Y Z : Starts} {W : World} {A : Module} (h : ∀ f as m, Y f as m → Z f as m) (k : Aims Z W A) : Aims Y W A :=
  fun s r => k s (r.fewer h)

theorem From.watched {S : Starts} {W : World} {A : Module} {s : State} (h : From S W A s) : ∃ G, Watched S W A s G := by
  obtain ⟨f, as, m, c, t, tr, z, a, b, d, r⟩ := h
  have : ∃ G, Watched S W A t G := ⟨_, .start z a b d⟩
  clear z a b d
  induction r with
  | here => exact this
  | more st _ ih =>
    obtain ⟨G, h⟩ := this
    exact ih ⟨_, .step h st⟩

end Ir.Elide

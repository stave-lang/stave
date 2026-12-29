import IrArms.Solo
set_option autoImplicit false

namespace Ir.Arms

open Tab Duo Seek

variable {F : Fixed} {T : Tables} {tab : Tab} {φ : Nat → Val}

def denies (T : Types) (tab : Tab) (s u : Tm) : Bool :=
  match u, s with
  | .app (.total .eq) ty tys [.name j, .bool false], .name i =>
    T.plain (.total .eq) ty tys && firm T tab j && decide (mirror T tab j = some i)
  | _, _ => false

theorem denies_spec (h : Fit F T tab φ) {s u : Tm} (hs : denies T.types tab s u = true) : u.eval F T φ = s.eval F T φ := by
  unfold denies at hs
  split at hs
  · rename_i ty tys j i
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨h1, h2⟩, h3⟩ := hs
    obtain ⟨c, hc⟩ := firm_spec h h2
    simp only [Tm.eval, got_plain h1 rfl, runScalar, Got.out, Total.run, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, hc, same_false,
      (mirror_spec h h3 hc).2]
  · cases hs

def stands (rs : Aid) (T : Tables) (tab : Tab) (s u : Tm) : Bool :=
  (peel tab s).same u || denies T.types tab s u || match u with
    | .app op ty tys bs => (match shorter rs T op ty tys bs with | some t => s.same t | none => false) || match s, tab.look u with
      | .bool b, some j => decide (sharp T.types tab j = some b)
      | _, _ => false
    | _ => false

theorem stands_spec {rs : Aid} (E : rs.Good F T) (h : Fit F T tab φ) {s u : Tm} (hs : stands rs T tab s u = true) :
    u.eval F T φ = s.eval F T φ := by
  unfold stands at hs
  rw [Bool.or_eq_true, Bool.or_eq_true] at hs
  rcases hs with (hs | hs) | hs
  · rw [← Tm.same_eq hs, peel_eval h]
  · exact denies_spec h hs
  · split at hs
    · rw [Bool.or_eq_true] at hs
      rcases hs with hs | hs
      · split at hs
        · rename_i e
          rw [Tm.same_eq hs]
          exact (shorter_spec (φ := φ) E e).2
        · cases hs
      · split at hs
        · rename_i hj
          rw [h.node _ _ (look_spec hj)]
          exact sharp_spec h (of_decide_eq_true hs)
        · cases hs
    · cases hs

def nodesStand (rs : Aid) (T : Tables) (σ : Nat → Tm) (tab : Tab) (nodes : Array Tm) : Bool :=
  (List.range nodes.size).all fun i => match nodes[i]? with
    | some t => t.upto (i + 1) && (t.same (.name i) || stands rs T tab (σ i) (t.sub σ))
    | none => true

theorem nodesStand_ok {rs : Aid} (E : rs.Good F T) {σ : Nat → Tm} {nodes : Array Tm} (ht : Fit F T tab φ)
    (h : nodesStand rs T σ tab nodes = true) : NodesOk F T φ σ nodes := by
  intro i t hi
  have := all_range h (Array.getElem?_eq_some_iff.mp hi).1
  rw [show nodes[i]? = some t from hi] at this
  simp only [Bool.and_eq_true, Bool.or_eq_true] at this
  refine ⟨this.1, ?_⟩
  rcases this.2 with h | h
  · rw [Tm.same_eq h]; rfl
  · rw [← Tm.sub_eval]; exact stands_spec E ht h

def lost : Tm := .cst (.ty 0)

def image (σ : Array (Option Tm)) (i : Nat) : Tm := ((σ[i]?).join).getD lost

def fillIn (rs : Aid) (T : Tables) (tab : Tab) (nodes : Array Tm) (σ : Array (Option Tm)) : Array (Option Tm) :=
  (List.range nodes.size).foldl (fun σ i => match σ[i]?, nodes[i]? with
    | some none, some t =>
      let s := t.sub (image σ)
      match tab.look s with
      | some j => σ.set! i (some (.name j))
      | none => match s with
        | .app op ty tys bs => match shorter rs T op ty tys bs with | some t => σ.set! i (some t) | none => σ
        | _ => σ
    | _, _ => σ) σ

def guess (rs : Aid) (T : Tables) (d : Place) (x : Cfg) : Array (Option Tm) :=
  let σ := Array.replicate d.nodes.size none
  let σ := matchEnv x.top.env d.top.env σ
  let σ := (d.low.zip x.low).foldl (fun σ p => matchEnv p.2.env p.1.env σ) σ
  let σ := matchEnv x.out.env d.out.env σ
  fillIn rs T x.tab d.nodes (matchDown x.tab d.nodes (matchEnv x.slots d.slots σ))

def fits (rs : Aid) (T : Tables) (d : Place) (x : Cfg) : Bool :=
  let σ := guess rs T d x
  nodesStand rs T (image σ) x.tab d.nodes && d.rest x (image σ)

theorem fits_shows {K : Duo} {rs : Aid} (E : rs.Good K.W.toFixed K.A.tab) {x : Cfg} {d : Place} {f g : Frame} {fs : List Frame}
    (h : fits rs K.A.tab d x = true) (s : Ir.Shows K x φ f fs g) : ∃ ψ, d.Shows K ψ f fs g := by
  unfold fits at h
  rw [Bool.and_eq_true] at h
  exact ⟨_, Place.rest_shows (nodesStand_ok E s.fit h.1) h.2 s⟩

structure Sides where
  S : Tab
  T : Tab
  rules : Aid
  tables : Tables
  images : Array (Option Tm)
  no : Option Ty
  origins : Std.TreeMap Nat Tm

structure Parts where
  op : Op
  ty : Option Ty
  tys : List (Option Ty)
  kids : List (Tm × Tm)

def refuted : Tm → Bool | .app (.total .eq) _ _ [_, .bool false] => true | _ => false

def Sides.back (w : Sides) : Nat → Tm → Option Tm
  | n, .name i => match w.origins[i]? with
    | some a => some a
    | none => match n, w.T.nodes[i]? with
      | n + 1, some (.app op ty tys bs) => (bs.mapM (back w n)).bind fun as => match w.S.look (.app op ty tys as) with
        | some j => some (.name j)
        | none => shorter w.rules w.tables op ty tys as
      | _, _ => none
  | _, t => if t.atom then some t else none

def Sides.reversed (w : Sides) (a b : Tm) : Option Parts :=
  match Seek.look w.T b with
  | .app op ty tys bs => (bs.mapM (w.back 3)).bind fun as =>
      if stands w.rules w.tables w.S a (.app op ty tys as) then some ⟨op, ty, tys, as.zip bs⟩ else none
  | _ => none

def Sides.parts (w : Sides) (a b : Tm) : Option Parts :=
  let given := match Seek.look w.S a with
    | .app op ty tys as =>
      let bs := as.map (·.sub (image w.images))
      if stands w.rules w.tables w.T b (.app op ty tys bs) then some ⟨op, ty, tys, as.zip bs⟩ else none
    | _ => w.reversed a b
  match Seek.look w.S a, Seek.look w.T b with
  | .app op ty tys as, .app op' ty' tys' bs =>
    if op = op' && ty = ty' && tys = tys' && as.length = bs.length && refuted (.app op ty tys as) == refuted (.app op' ty' tys' bs) then
      some ⟨op, ty, tys, as.zip bs⟩ else given
  | _, _ => given

def opposites (T : Types) (no : Option Ty) (tab : Tab) (t : Tm) : List Tm :=
  match t with
  | .bool b => [.bool (!b)]
  | .name i =>
    (match tab.nodes[i]? with | some (.app (.total .eq) _ _ [.name j, .bool false]) => [.name j] | _ => []) ++
    (match mirror T tab i with | some j => [.name j] | none => []) ++
    match no.bind fun ty => tab.look (.app (.total .eq) (some ty) [] [t, .bool false]) with | some j => [.name j] | none => []
  | _ => []

def Mix.known (m : Mix) (a b : Tm) : Option Tm :=
  ((m.seen.getD (mixKey a.key b.key) []).find? fun p => p.1.same a && p.2.1.same b).map (·.2.2)

def Mix.chosen (m : Mix) (a b : Tm) : Option Tm :=
  match a, b with
  | .int _, .int _ => match Mix.known m (.bool true) (.bool false), Mix.known m (.bool false) (.bool true) with
    | some k, _ => some (.app .select none [] [k, a, b])
    | none, some k => some (.app .select none [] [k, b, a])
    | none, none => none
  | _, _ => none

def Sides.other (w : Sides) (m : Mix) (a b : Tm) : Option Tm :=
  let T := w.tables.types
  match w.no.bind fun ty => (opposites T w.no w.S a).findSome? fun c => (opposites T w.no w.T b).findSome? fun d =>
      (Mix.known m c d).map fun k => .app (.total .eq) (some ty) [] [k, .bool false] with
  | some t => some t
  | none => Mix.chosen m a b

def fresh (n : Nat) (m : Mix) (t : Tm) : Bool := match t with | .name i => decide (n ≤ i) && isFree m.nodes i | _ => false

mutual
def blend (w : Sides) : Nat → Mix → Tm → Tm → Mix × Tm
  | n, m, a, b =>
    if a.atom && a.same b && (match a with | .name _ => false | _ => true) then (m, a) else
    let key := mixKey a.key b.key
    match Mix.known m a b with
    | some t => (m, t)
    | none => match n with
      | 0 => m.add key a b (.name m.nodes.size)
      | n + 1 =>
        let free := fun (_ : Unit) => match w.other m a b with
          | some t => m.add key a b t
          | none => m.add key a b (.name m.nodes.size)
        match w.parts a b, Seek.look w.S a, Seek.look w.T b with
        | some p, _, _ =>
          let r := blends w n m p.kids
          if r.2.any (fresh m.nodes.size r.1) && (w.other m a b).isSome then free () else r.1.add key a b (.app p.op p.ty p.tys r.2)
        | _, .elem p i s, .elem q j s' =>
          if s = s' then
            let r := blend w n m p q; let u := blend w n r.1 i j; u.1.add key a b (.elem r.2 u.2 s)
          else free ()
        | _, .off p k, .off q k' =>
          if k = k' then let r := blend w n m p q; r.1.add key a b (.off r.2 k) else free ()
        | _, _, _ => free ()
def blends (w : Sides) : Nat → Mix → List (Tm × Tm) → Mix × List Tm
  | _, m, [] => (m, [])
  | n, m, (a, b) :: l => let r := blend w n m a b; let q := blends w n r.1 l; (q.1, r.2 :: q.2)
end

def paired (keep : Nat → Bool) (l : List (Nat × Tm)) (env : Std.TreeMap Nat Tm) : List (Tm × Tm) :=
  l.filterMap fun p => if keep p.1 then (env[p.1]?).map (p.2, ·) else none

def order : Tm → Nat | .name i => i + 1 | _ => 0

def merge (w : Sides) (depth : Nat) (shA shB : Std.TreeMap Nat Seek.Shape) (d : Place) (x : Cfg) : Place :=
  let lives := fun (sh : Std.TreeMap Nat Seek.Shape) (h : Half) => let l := liveAt sh h; fun v => l.elim true (·.contains v)
  let all := paired (lives shB x.out) d.out.env x.out.env ++ paired (lives shA x.top) d.top.env x.top.env ++
    ((d.low.zip x.low).flatMap fun p => paired (lives shA p.2) p.1.env p.2.env) ++ paired (fun _ => true) d.slots x.slots
  let w := { w with origins := all.foldl (fun s p => match p.2 with | .name i => if s.contains i then s else s.insert i p.1 | _ => s) ∅ }
  let m := (all.mergeSort fun p q => order p.1 ≤ order q.1).foldl (fun m p => (blend w depth m p.1 p.2).1) ({} : Mix)
  let env := fun (keep : Nat → Bool) (l : List (Nat × Tm)) (e : Std.TreeMap Nat Tm) =>
    l.filterMap fun p => if keep p.1 then (e[p.1]?).map fun t => (p.1, (blend w depth m p.2 t).2) else none
  let spot := fun (sh : Std.TreeMap Nat Seek.Shape) (s : Spot) (h : Half) => { s with env := env (lives sh h) s.env h.env }
  let out := spot shB d.out x.out
  let top := spot shA d.top x.top
  let low := (d.low.zip x.low).map fun p => spot shA p.1 p.2
  let slots := env (fun _ => true) d.slots x.slots
  let m := m.facts w.S w.T
  { nodes := m.nodes, passed := m.passed, truth := m.truth, top := top, low := low, out := out, slots := slots, lays := d.lays }

def allOf (m : Memo) (k : List Nat) : List Nat := ((m.index.getD (listKey k) []).filter (·.1 == k)).map (·.2)

def arrive (s : Setup) (soft keen : Bool) (m : Memo) (x : Cfg) (many : Nat := 1) : Memo × Nat :=
  let key := keyOf x
  let rs : Aid := ⟨s.J.rules, soft⟩
  let T := s.J.A.tab
  let ks := allOf m key
  let fresh := fun (_ : Unit) =>
    let k := m.places.size
    let d := join s.opts.keep s.shA s.shB x.tab (raw x) x
    ({ m with
        places := m.places.push (d, none)
        index := m.index.insert (listKey key) ((key, k) :: m.index.getD (listKey key) [])
        todo := k :: m.todo }, k)
  match ks.find? fun k => match m.places[k]? with | some (d, _) => fits rs T d x | none => false with
  | some k => (m, k)
  | none => if ks.length < many then fresh () else match ks with
    | [] => fresh ()
    | k :: _ => match m.places[k]? with
      | some (d, _) =>
        let e := if keen then
            merge ⟨d.tab, x.tab, rs, T, guess rs T d x, T.types.keys.findIdx? (· == .bool), ∅⟩ s.opts.keep s.shA s.shB d x
          else join s.opts.keep s.shA s.shB d.tab d x
        ({ m with places := m.places.set! k (e, none), todo := k :: m.todo }, k)
      | none => (m, k)

end Ir.Arms

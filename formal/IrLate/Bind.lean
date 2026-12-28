import IrLate.Flow
import IrLate.Tie
set_option autoImplicit false

namespace Ir.Late

open Elide

abbrev Binds := Std.TreeMap Bid (List Tie)

structure Cond where
  on : Vid
  yes : List Tie
  no : List Tie

structure Knot where
  ties : List Tie := []
  conds : List Cond := []

abbrev View := Scene × Knot

def fuel : Nat := 5

structure Mind where
  room : Nat := 0
  keys : Std.TreeMap Vid Unit := ∅

def Mind.has (m : Mind) (t : Tie) : Bool := m.keys.contains t.lo.2 && m.keys.contains t.hi.2

def Tie.free (r : Vid) (t : Tie) : Bool := t.lo.2 != r && t.hi.2 != r
def Cond.free (r : Vid) (c : Cond) : Bool := c.on != r && c.yes.all (Tie.free r) && c.no.all (Tie.free r)

def condOf (r : Vid) (o : Total) (x y : Vid) : List Cond :=
  match o with
  | .lt => [⟨r, [⟨(false, x), (false, y), 1⟩], [⟨(false, y), (false, x), 0⟩]⟩]
  | .le => [⟨r, [⟨(false, x), (false, y), 0⟩], [⟨(false, y), (false, x), 1⟩]⟩]
  | .gt => [⟨r, [⟨(false, y), (false, x), 1⟩], [⟨(false, x), (false, y), 0⟩]⟩]
  | .ge => [⟨r, [⟨(false, y), (false, x), 0⟩], [⟨(false, x), (false, y), 1⟩]⟩]
  | .eq => [⟨r, [⟨(false, x), (false, y), 0⟩, ⟨(false, y), (false, x), 0⟩], []⟩]
  | .ne => [⟨r, [], [⟨(false, x), (false, y), 0⟩, ⟨(false, y), (false, x), 0⟩]⟩]
  | _ => []

def condsOf (T : Elide.Tab) (n : Mind) (i : Inst) (r : Vid) : List Cond :=
  match i.op, T.B.types.key (i.ty.getD 0), i.args with
  | .total o, .bool, [.val x, .val y] => if T.calm i.tys && x != r && y != r && n.keys.contains x && n.keys.contains y then condOf r o x y else []
  | _, _, _ => []

def Knot.turn (k : Knot) (v : Vid) (b : Bool) : List Tie :=
  (k.conds.flatMap fun c => if c.on = v then (if b then c.yes else c.no) else []) ++ k.ties

def Knot.ways (k : Knot) : Term → List (Target × List Tie)
  | .br t => [(t, k.ties)]
  | .cbr (.val v) t f => [(t, k.turn v true), (f, k.turn v false)]
  | .cbr _ t f => [(t, k.ties), (f, k.ties)]
  | .switch _ cs d => (cs.map (·.2) ++ [d]).map (·, k.ties)
  | _ => []

def tied (T : Elide.Tab) (K : Kinds) (n : Mind) (c : Scene) (ts : Knot) (i : Inst) : Knot :=
  match i.res with
  | none => match i.op, i.args with
    | .checkBounds, [.val x, .val y] => if n.keys.contains x && n.keys.contains y then ⟨(⟨(false, x), (false, y), 1⟩ :: ts.ties).take n.room, ts.conds⟩ else ts
    | _, _ => ts
  | some r => if n.room = 0 then {} else
    ⟨((if n.keys.contains r then (ties T (side T.B.types c.now K) i r).filter n.has else []) ++ ts.ties.filter (Tie.free r)).take n.room,
      (condsOf T n i r ++ ts.conds.filter (Cond.free r)).take n.room⟩

def both (T : Elide.Tab) (H : Hulls) (K : Kinds) (n : Mind) (p : View) (i : Inst) : View := (p.1.after T H K i, tied T K n p.1 p.2 i)

def viewAt (T : Elide.Tab) (H : Hulls) (K : Kinds) (n : Mind) (F : Flows) (G : Binds) (bs : Array Block) (b k : Nat) : View :=
  (((bs[b]?).map (·.insts.toList.take k)).getD []).foldl (both T H K n) (opening H (F.getD b []), { ties := G.getD b [] })

def ways (u : Target) (d : Block) (v : Vid) : Option (List Opnd) :=
  if d.params.any (·.1 == v) then
    if d.params.length ≤ u.args.length then some ((d.params.zip u.args).filterMap fun q => if q.1.1 = v then some q.2 else none) else none
  else some [.val v]

def soft : Opnd → Box → Box
  | .val _, b => (min 0 b.1, max 0 b.2)
  | _, b => b

def floor (S : Opnd → Option Box) (l : Bool) (o : Opnd) : Option Int := if l then some 0 else (S o).map fun b => (soft o b).1

def apart (S : Opnd → Option Box) (ts : List Tie) (l1 : Bool) (o1 : Opnd) (l2 : Bool) (o2 : Opnd) (k : Int) : Bool :=
  (match o1, o2 with
    | .val x, .val y => below ts fuel (l1, x) (l2, y) k
    | _, _ => false) ||
  (!l1 && match S o1, floor S l2 o2 with
    | some a, some b => decide ((soft o1 a).2 + k ≤ b)
    | _, _ => false)

def carried (S : Opnd → Option Box) (ts : List Tie) (u : Target) (d : Block) (t : Tie) : Bool :=
  match ways u d t.lo.2, ways u d t.hi.2 with
  | some l, some r => l.all fun a => r.all fun b => apart S ts t.lo.1 a t.hi.1 b t.k
  | _, _ => false

def binding (T : Elide.Tab) (H : Hulls) (K : Kinds) (n : Mind) (F : Flows) (G : Binds) (bs : Array Block) : Bool :=
  (G.getD 0 []).isEmpty && (List.range bs.size).all fun b => match bs[b]? with
    | some k =>
      let p := k.insts.toList.foldl (both T H K n) (opening H (F.getD b []), { ties := G.getD b [] })
      (p.2.ways k.term).all fun u => match bs[u.1.blk]? with
        | some d => (G.getD u.1.blk []).all (carried (side T.B.types p.1.now K) u.2 u.1 d)
        | none => true
    | none => true

theorem both_fst {T : Elide.Tab} {H : Hulls} {K : Kinds} {n : Mind} : ∀ (l : List Inst) (p : View), (l.foldl (both T H K n) p).1 = l.foldl (Scene.after T H K) p.1
  | [], _ => rfl
  | i :: l, p => both_fst l (both T H K n p i)

theorem view_scene {T : Elide.Tab} {H : Hulls} {K : Kinds} {n : Mind} {F : Flows} {G : Binds} {bs : Array Block} {b k : Nat} :
    (viewAt T H K n F G bs b k).1 = sceneAt T H K F bs b k := both_fst _ _

theorem view_next {T : Elide.Tab} {H : Hulls} {K : Kinds} {n : Mind} {F : Flows} {G : Binds} {bs : Array Block} {b k : Nat} {p : Block} {i : Inst}
    (hp : bs[b]? = some p) (hi : p.insts[k]? = some i) : viewAt T H K n F G bs b (k + 1) = both T H K n (viewAt T H K n F G bs b k) i := by
  unfold viewAt
  rw [hp]
  have : p.insts.toList[k]? = some i := by simpa using hi
  simp only [Option.map_some, Option.getD_some, List.take_add_one, this, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem ties_clear {T : Elide.Tab} {S : Opnd → Option Box} {i : Inst} {r : Vid} (h : clear i.op = false) : ties T S i r = [] := by
  unfold ties
  split
  · rfl
  · split <;> first | rfl | (rename_i e _; rw [e] at h; cases h)

theorem says_other {e : Env} {r : Vid} {x : Val} {t : Tie} (h : t.Says e) (h1 : t.lo.2 ≠ r) (h2 : t.hi.2 ≠ r) : t.Says (e.insert r x) := by
  unfold Tie.Says Pole.read at h ⊢
  rw [val_insert, val_insert, ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2)]
  exact h

theorem ties_other {e : Env} {r : Vid} {x : Val} {l : List Tie} (h : ∀ t ∈ l, t.Says e) (k : l.all (Tie.free r) = true) : ∀ t ∈ l, t.Says (e.insert r x) := by
  intro t ht
  have := List.all_eq_true.mp k t ht
  simp only [Tie.free, Bool.and_eq_true, bne_iff_ne] at this
  exact says_other (h t ht) this.1 this.2

def Cond.Says (c : Cond) (e : Env) : Prop := ∀ x, e[c.on]? = some x → ∀ t ∈ (if x.isTrue then c.yes else c.no), t.Says e

structure Knot.Says (k : Knot) (e : Env) : Prop where
  ties : ∀ t ∈ k.ties, t.Says e
  conds : ∀ c ∈ k.conds, c.Says e

theorem cond_other {e : Env} {r : Vid} {x : Val} {c : Cond} (h : c.Says e) (k : c.free r = true) : c.Says (e.insert r x) := by
  simp only [Cond.free, Bool.and_eq_true, bne_iff_ne] at k
  intro y hy
  rw [Env.get_insert, ite_eq_right (Ne.symm k.1.1)] at hy
  have h := h y hy
  split <;> rename_i t0
  · rw [ite_eq_left t0] at h; exact ties_other h k.1.2
  · rw [ite_eq_right t0] at h; exact ties_other h k.2

theorem conds_clear {T : Elide.Tab} {n : Mind} {i : Inst} {r : Vid} (h : clear i.op = false) : condsOf T n i r = [] := by
  unfold condsOf
  split
  · rename_i e _ _; rw [e] at h; cases h
  · rfl

theorem same_int {a b : Val} (h : a.same b = true) : a.toInt = b.toInt := by
  unfold Val.same at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; simp only [Val.toInt, h.1]
  · simp only [Bool.and_eq_true, beq_iff_eq] at h; simp only [Val.toInt, h.1]
  · exact beq_iff_eq.mp h

theorem condOf_ok {T : Types} {t u : Ty} {e : Env} {r x y : Vid} {o : Total} (k : T.key t = .bool) (nx : x ≠ r) (ny : y ≠ r) :
    ∀ c ∈ condOf r o x y, c.Says (e.insert r (o.run T t u (e.val x) (e.val y))) := by
  intro c hc
  have put : ∀ {a b : Vid} {j : Int} {v : Val}, a ≠ r → b ≠ r → (e.val a).toInt + j ≤ (e.val b).toInt → (Tie.mk (false, a) (false, b) j).Says (e.insert r v) := by
    intro a b j v ha hb h
    exact says_other (t := ⟨(false, a), (false, b), j⟩) h ha hb
  have even : ∀ {v : Val}, (e.val x).toInt = (e.val y).toInt → ∀ t ∈ ([⟨(false, x), (false, y), 0⟩, ⟨(false, y), (false, x), 0⟩] : List Tie), t.Says (e.insert r v) := by
    intro v h t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact put nx ny (by omega)
    · exact put ny nx (by omega)
  cases o <;> simp only [condOf, List.mem_cons, List.not_mem_nil, or_false] at hc
  case eq =>
    subst hc
    intro v hv t0 ht
    dsimp only at hv
    rw [Env.get_insert, ite_eq_left rfl] at hv
    cases hv
    split at ht
    · rename_i hh; exact even (same_int hh) t0 ht
    · cases ht
  case ne =>
    subst hc
    intro v hv t0 ht
    dsimp only at hv
    rw [Env.get_insert, ite_eq_left rfl] at hv
    cases hv
    split at ht
    · cases ht
    · rename_i hh
      have hh : ¬ (!(e.val x).same (e.val y)) = true := hh
      exact even (same_int (by simpa using hh)) t0 ht
  all_goals
    subst hc
    intro v hv t0 ht
    dsimp only at hv
    rw [Env.get_insert, ite_eq_left rfl] at hv
    cases hv
    rw [cuts_run (s := (0, 0)) (v := (0, 0)) rfl k] at ht
    simp only [Total.int] at ht
    split at ht <;> rename_i hh <;> simp only [show ((1 : Int) != 0) = true from rfl, show ((0 : Int) != 0) = false from rfl, Bool.false_eq_true, ite_true, ite_false, List.mem_singleton] at ht <;> subst ht
  · exact put nx ny (by omega)
  · exact put ny nx (by omega)
  · exact put nx ny (by omega)
  · exact put ny nx (by omega)
  · exact put ny nx (by omega)
  · exact put nx ny (by omega)
  · exact put ny nx (by omega)
  · exact put nx ny (by omega)

theorem knot_ways {F : Fixed} {T : Tables} {k : Knot} {e : Env} (h : k.Says e) {t : Term} (hb : ∀ v ∈ t.uses, (e[v]?).isSome) {u : Target}
    (hu : t.pick F T e = some u) : ∃ l, (u, l) ∈ k.ways t ∧ ∀ t ∈ l, t.Says e := by
  cases t with
  | br t => cases hu; exact ⟨_, List.mem_singleton.mpr rfl, h.ties⟩
  | cbr o t f =>
    cases hu
    cases o with
    | val v =>
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hb v (by simp [Term.uses, Opnd.uses]))
      refine ⟨k.turn v x.isTrue, ?_, fun t ht => ?_⟩
      · rw [show opnd F T e (.val v) = x from val_get hx]
        cases x.isTrue <;> simp [Knot.ways]
      · rcases List.mem_append.mp ht with ht | ht
        · obtain ⟨c, hc, ht⟩ := List.mem_flatMap.mp ht
          split at ht
          · rename_i ev
            exact h.conds c hc x (by rw [ev]; exact hx) t ht
          · cases ht
        · exact h.ties t ht
    | _ => exact ⟨k.ties, by simp only [Knot.ways]; split <;> simp, h.ties⟩
  | switch o cs d =>
    refine ⟨k.ties, ?_, h.ties⟩
    have := pick_exits hu
    exact List.mem_map.mpr ⟨u, this, rfl⟩
  | ret => cases hu
  | unreachable => cases hu

theorem bind_val {v : Vid} : ∀ {ps : List (Vid × Ty)} {xs : List Val} {e : Env}, v ∈ ps.map (·.1) → ps.length ≤ xs.length →
    ∃ (i : Nat) (t : Ty), ps[i]? = some (v, t) ∧ xs[i]? = some (Env.val (bind ps xs e) v)
  | [], _, _, h, _ => by cases h
  | p :: ps, [], _, _, h => by simp at h
  | (w, t) :: ps, y :: xs, e, h, hl => by
    rw [Elide.bind_cons]
    by_cases k : v ∈ ps.map (·.1)
    · obtain ⟨i, u, h1, h2⟩ := bind_val (e := e.insert w y) k (by simpa using hl)
      exact ⟨i + 1, u, h1, h2⟩
    · have : v = w := by
        simp only [List.map_cons, List.mem_cons] at h
        exact h.resolve_right k
      subst this
      refine ⟨0, t, rfl, ?_⟩
      have : (bind ps xs (e.insert v y))[v]? = some y := by rw [bind_notin ps xs _ k, Env.get_insert, ite_eq_left rfl]
      rw [val_get this]; rfl

section
variable {Z : Starts} {W : World} {A : Module} {H : Hulls} {bs : Array Block}

theorem ways_val {F : Fixed} {T : Tables} {u : Target} {d : Block} {v : Vid} {l : List Opnd} (h : ways u d v = some l) (e : Env) :
    ∃ o ∈ l, Env.val (bind d.params (u.args.map (opnd F T e)) e) v = opnd F T e o ∧ (o ∈ u.args ∨ o = .val v) := by
  unfold ways at h
  split at h
  · rename_i has
    split at h
    · rename_i hl
      cases h
      have mem : v ∈ d.params.map (·.1) := by
        obtain ⟨q, q1, q2⟩ := List.any_eq_true.mp has
        exact List.mem_map.mpr ⟨q, q1, by simpa using q2⟩
      obtain ⟨i, t, h1, h2⟩ := bind_val (e := e) (xs := u.args.map (opnd F T e)) mem (by simpa using hl)
      obtain ⟨o, ho, h3⟩ := by rw [List.getElem?_map] at h2; exact Option.map_eq_some_iff.mp h2
      refine ⟨o, List.mem_filterMap.mpr ⟨((v, t), o), List.mem_of_getElem? (i := i) (by rw [List.getElem?_zip_eq_some]; exact ⟨h1, ho⟩), by simp⟩, h3.symm, .inl (List.mem_of_getElem? ho)⟩
    · cases h
  · rename_i has
    cases h
    have no : v ∉ d.params.map (·.1) := by
      intro k
      obtain ⟨q, q1, q2⟩ := List.mem_map.mp k
      exact has (List.any_eq_true.mpr ⟨q, q1, by simpa using q2⟩)
    refine ⟨_, List.mem_singleton.mpr rfl, ?_, .inr rfl⟩
    show Env.val _ v = Env.val e v
    simp only [Env.val, Std.TreeMap.getD_eq_getD_getElem?, bind_notin _ _ _ no]

theorem soft_ok {F : Fixed} {f : Frame} (fine : f.Fine A) (hx : A.body? f.fn = some bs) {N : Hulls} (h : Boxed N f.env) {o : Opnd}
    (hb : (∀ v ∈ o.uses, (f.env[v]?).isSome) ∨ ∃ v, o = .val v) {b : Box} (hs : side A.tab.types N (kinds bs) o = some b) :
    (soft o b).Holds (opnd F A.tab f.env o).toInt := by
  by_cases k : ∀ v ∈ o.uses, (f.env[v]?).isSome
  · obtain ⟨h1, h2⟩ := side_ok (F := F) fine hx h k hs
    unfold soft
    split
    · exact ⟨Int.le_trans (Int.min_le_right _ _) h1, Int.le_trans h2 (Int.le_max_right _ _)⟩
    · exact ⟨h1, h2⟩
  · rcases hb with hb | ⟨v, rfl⟩
    · exact absurd hb k
    · have none_ : f.env[v]? = none := by
        cases hv : f.env[v]? with
        | none => rfl
        | some x => exact absurd (fun w hw => by simp [Opnd.uses] at hw; subst hw; rw [hv]; rfl) k
      have : opnd F A.tab f.env (.val v) = .int 0 := by
        show Env.val f.env v = _
        simp [Env.val, Std.TreeMap.getD_eq_getD_getElem?, none_]
      rw [this]
      exact ⟨Int.min_le_left _ _, Int.le_max_left _ _⟩

theorem apart_ok {F : Fixed} {T : Tables} {e : Env} {S : Opnd → Option Box} {ts : List Tie} (h : ∀ t ∈ ts, t.Says e) {l1 l2 : Bool} {o1 o2 : Opnd} {k : Int}
    (s1 : ∀ b, S o1 = some b → (soft o1 b).Holds (opnd F T e o1).toInt) (s2 : ∀ b, S o2 = some b → (soft o2 b).Holds (opnd F T e o2).toInt)
    (hk : apart S ts l1 o1 l2 o2 k = true) : reading l1 (opnd F T e o1) + k ≤ reading l2 (opnd F T e o2) := by
  simp only [apart, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hk
  rcases hk with hk | ⟨rfl, hk⟩
  · split at hk
    · exact below_ok h hk
    · cases hk
  · split at hk
    · rename_i a b ha hb
      have hk := of_decide_eq_true hk
      have k1 := (s1 a ha).2
      have k2 : b ≤ reading l2 (opnd F T e o2) := by
        unfold floor at hb
        cases l2 with
        | true =>
          cases hb
          unfold reading
          simp only [ite_true]
          split <;> omega
        | false =>
          simp only [Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at hb
          obtain ⟨c, c1, rfl⟩ := hb
          exact (s2 c c1).1
      show (opnd F T e o1).toInt + k ≤ _
      omega
    · cases hk

def Seen (A : Module) (sg : Sight) (H : Hulls) (n : Mind) (F : Flows) (G : Binds) (bs : Array Block) (f : Frame) : Prop :=
  Held A sg H F bs f ∧ (viewAt (tabOf A sg) H (kinds bs) n F G bs f.blk f.pos).2.Says f.env

theorem view_open {T : Elide.Tab} {K : Kinds} {n : Mind} {F : Flows} {G : Binds} {b : Nat} : (viewAt T H K n F G bs b 0).2 = { ties := G.getD b [] } := by
  unfold viewAt
  cases bs[b]? <;> simp

theorem seen_keeps {g : FnId} {sg : Sight} {n : Mind} {F : Flows} {G : Binds} (hx : A.body? g = some bs) (ok : H.stand (tabOf A sg) bs = true)
    (go : flowing (tabOf A sg) H (kinds bs) F bs = true) (hG : binding (tabOf A sg) H (kinds bs) n F G bs = true) : Keeps W A g bs (Seen A sg H n F G bs) where
  first b hb as sl d := by
    refine ⟨(held_keeps (W := W) hx ok go).first b hb as sl d, ?_⟩
    rw [view_open]
    simp only [binding, Bool.and_eq_true, List.isEmpty_iff] at hG
    rw [hG.1]
    exact ⟨fun t ht => (by cases ht), fun c hc => (by cases hc)⟩
  next f b i e hf h fine hb hi k := by
    refine ⟨(held_keeps (W := W) hx ok go).next f b i e hf h.1 fine hb hi k, ?_⟩
    subst hf
    have uses : ∀ o ∈ i.args, ∀ v ∈ o.uses, (f.env[v]?).isSome := fun o ho v hv =>
      fine.bound b v (by simp only [Module.block?, hx, Option.bind_some]; exact hb) (by simp only [Block.usesAt, hi]; exact List.mem_flatMap.mpr ⟨o, ho, hv⟩)
    show (viewAt (tabOf A sg) H (kinds bs) n F G bs f.blk (f.pos + 1)).2.Says e
    rw [view_next hb hi]
    show (tied (tabOf A sg) (kinds bs) n (viewAt (tabOf A sg) H (kinds bs) n F G bs f.blk f.pos).1 (viewAt (tabOf A sg) H (kinds bs) n F G bs f.blk f.pos).2 i).Says e
    rw [view_scene]
    unfold tied
    cases hr : i.res with
    | none =>
      have more : Passed W.toFixed A.tab i f.env → (tied (tabOf A sg) (kinds bs) n (sceneAt (tabOf A sg) H (kinds bs) F bs f.blk f.pos)
          (viewAt (tabOf A sg) H (kinds bs) n F G bs f.blk f.pos).2 i).Says f.env := by
        intro k
        unfold tied
        rw [hr]
        dsimp only
        split
        · rename_i x y ho hargs
          split
          · refine ⟨fun t ht => ?_, h.2.conds⟩
            rcases List.mem_cons.mp (List.mem_of_mem_take ht) with rfl | ht
            · have := k _ _ ho hargs
              show (f.env.val x).toInt + 1 ≤ (f.env.val y).toInt
              exact this
            · exact h.2.ties t ht
          · exact h.2
        · exact h.2
      unfold tied at more
      rw [hr] at more
      cases k with
      | rest _ k => exact more k
      | wait _ k => exact more k
      | put k => rw [hr] at k; cases k
    | some r =>
      dsimp only
      split
      · exact ⟨fun t ht => (by cases ht), fun c hc => (by cases hc)⟩
      refine ⟨fun t ht => ?_, fun c hc => ?_⟩
      · replace ht := List.mem_of_mem_take ht
        rcases List.mem_append.mp ht with ht | ht
        · split at ht
          case isFalse => cases ht
          replace ht := (List.mem_filter.mp ht).1
          cases k with
          | rest k => rw [hr] at k; cases k
          | wait k _ => rw [ties_clear k] at ht; cases ht
          | @put r' v k1 k2 =>
            rw [hr] at k1; cases k1
            rcases k2 with k | ⟨m, fill, m', ha⟩
            · rw [ties_clear k] at ht; cases ht
            · exact ties_ok (F := W.toFixed) (sg := sg) (fun o ho b hs => side_ok fine hx h.1.2.now (uses o ho) hs) ha t ht
        · obtain ⟨h1, h2⟩ := List.mem_filter.mp ht
          have old := h.2.ties t h1
          cases k with
          | rest => exact old
          | wait => exact old
          | @put r' v k1 k2 =>
            rw [hr] at k1; cases k1
            simp only [Tie.free, Bool.and_eq_true, bne_iff_ne] at h2
            exact says_other old h2.1 h2.2
      · replace hc := List.mem_of_mem_take hc
        rcases List.mem_append.mp hc with hc | hc
        · cases k with
          | rest k => rw [hr] at k; cases k
          | wait k _ => rw [conds_clear k] at hc; cases hc
          | @put r' v k1 k2 =>
            rw [hr] at k1; cases k1
            rcases k2 with k | ⟨m, fill, m', ha⟩
            · rw [conds_clear k] at hc; cases hc
            · unfold condsOf at hc
              split at hc
              · rename_i o x y ho hk hargs
                split at hc
                · rename_i cond
                  simp only [Bool.and_eq_true, bne_iff_ne] at cond
                  have e0 := act_total (B := tabOf A sg) (F := W.toFixed) (m := m) (fill := fill) (o := o) (as := i.args.map (opnd W.toFixed A.tab f.env)) (param_calm (B := tabOf A sg) (op := .total o) (t := i.ty.getD 0) rfl (by simp) (by simp)
                    (by show ((tabOf A sg).B.types.key _).opaque = false; rw [hk]; rfl) (calm_keys cond.1.1.1.1))
                  rw [← ho] at e0
                  cases ha.symm.trans e0
                  rw [hargs]
                  exact condOf_ok hk cond.1.1.1.2 cond.1.1.2 c hc
                · cases hc
              · cases hc
        · obtain ⟨h1, h2⟩ := List.mem_filter.mp hc
          have old := h.2.conds c h1
          cases k with
          | rest => exact old
          | wait => exact old
          | @put r' v k1 k2 =>
            rw [hr] at k1; cases k1
            exact cond_other old h2
  jump f b u d hf h fine hb hi hp hd := by
    refine ⟨(held_keeps (W := W) hx ok go).jump f b u d hf h.1 fine hb hi hp hd, ?_⟩
    subst hf
    have uses : ∀ v ∈ b.term.uses, (f.env[v]?).isSome := fun v hv =>
      fine.bound b v (by simp only [Module.block?, hx, Option.bind_some]; exact hb) (by simp only [Block.usesAt, hi]; exact hv)
    have uargs : ∀ o ∈ u.args, ∀ v ∈ o.uses, (f.env[v]?).isSome := fun o ho v hv => uses v (exits_uses (pick_exits hp) ho hv)
    show (viewAt (tabOf A sg) H (kinds bs) n F G bs u.blk 0).2.Says _
    rw [view_open]
    refine ⟨fun t ht => ?_, fun c hc => (by cases hc)⟩
    obtain ⟨l0, m0, says⟩ := knot_ways (F := W.toFixed) (T := A.tab) h.2 uses hp
    simp only [binding, Bool.and_eq_true] at hG
    have k := List.all_eq_true.mp hG.2 f.blk (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hb).1)
    rw [hb] at k
    have all : viewAt (tabOf A sg) H (kinds bs) n F G bs f.blk f.pos = b.insts.toList.foldl (both (tabOf A sg) H (kinds bs) n) (opening H (F.getD f.blk []), { ties := G.getD f.blk [] }) := by
      unfold viewAt
      rw [hb]
      simp only [Option.map_some, Option.getD_some]
      rw [List.take_of_length_le (by simpa using Array.getElem?_eq_none_iff.mp hi)]
    dsimp only at k
    rw [← all] at k
    have k := List.all_eq_true.mp k (u, l0) m0
    dsimp only at k
    rw [hd, view_scene] at k
    have k := List.all_eq_true.mp k t ht
    unfold carried at k
    split at k
    · rename_i l r hl hr
      obtain ⟨o1, m1, e1, w1⟩ := ways_val (F := W.toFixed) (T := A.tab) hl f.env
      obtain ⟨o2, m2, e2, w2⟩ := ways_val (F := W.toFixed) (T := A.tab) hr f.env
      have k := List.all_eq_true.mp (List.all_eq_true.mp k o1 m1) o2 m2
      have s : ∀ {o : Opnd} {v : Vid}, (o ∈ u.args ∨ o = .val v) → ∀ b, side A.tab.types (sceneAt (tabOf A sg) H (kinds bs) F bs f.blk f.pos).now (kinds bs) o = some b →
          (soft o b).Holds (opnd W.toFixed A.tab f.env o).toInt := fun w b hs =>
        soft_ok fine hx h.1.2.now (w.elim (fun w => .inl (uargs _ w)) fun w => .inr ⟨_, w⟩) hs
      have := apart_ok (F := W.toFixed) (T := A.tab) says (s w1) (s w2) k
      show reading t.lo.1 (Env.val (bind d.params (u.args.map (opnd W.toFixed A.tab f.env)) f.env) t.lo.2) + t.k ≤ reading t.hi.1 (Env.val (bind d.params (u.args.map (opnd W.toFixed A.tab f.env)) f.env) t.hi.2)
      rw [e1, e2]; exact this
    · cases k

theorem seen_from {g : FnId} {sg : Sight} {n : Mind} {F : Flows} {G : Binds} (hx : A.body? g = some bs) (ok : H.stand (tabOf A sg) bs = true)
    (go : flowing (tabOf A sg) H (kinds bs) F bs = true) (hG : binding (tabOf A sg) H (kinds bs) n F G bs = true) (hA : Fine W A) {s : State}
    (h : From Z W A s) {f : Frame} (hs : s.frames.head? = some f) (hf : f.fn = g) : Seen A sg H n F G bs f :=
  keep_from hx (seen_keeps hx ok go hG) hA h hs hf

end

end Ir.Late

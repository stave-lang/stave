import IrLate.Tie
set_option autoImplicit false

namespace Ir.Late

open Elide

structure When where
  on : Vid
  of : Vid
  yes : Box
  no : Box
deriving Repr

structure Scene where
  now : Hulls
  whens : List When := []
  lens : List (Vid × Box) := []

abbrev Rows := List (Vid × Box)
abbrev Flows := Std.TreeMap Bid Rows

def cuts (o : Total) (s t : Box) : Option (Box × Box) :=
  match o with
  | .lt => some ((s.1, min s.2 (t.2 - 1)), (max s.1 t.1, s.2))
  | .le => some ((s.1, min s.2 t.2), (max s.1 (t.1 + 1), s.2))
  | .gt => some ((max s.1 (t.1 + 1), s.2), (s.1, min s.2 t.2))
  | .ge => some ((max s.1 t.1, s.2), (s.1, min s.2 (t.2 - 1)))
  | _ => none

def flip : Total → Total | .lt => .gt | .le => .ge | .gt => .lt | .ge => .le | o => o

def whenOf (S : Opnd → Option Box) (r : Vid) (o : Total) (p q : Opnd) : List When :=
  match p with
  | .val x => if x = r then [] else match S p, S q with
    | some s, some t => match cuts o s t with
      | some c => [⟨r, x, c.1, c.2⟩]
      | none => []
    | _, _ => []
  | _ => []

def news (T : Elide.Tab) (S : Opnd → Option Box) (i : Inst) (r : Vid) : List When :=
  match i.op, T.B.types.key (i.ty.getD 0), i.args with
  | .total o, .bool, [p, q] => if T.calm i.tys then whenOf S r o p q ++ whenOf S r (flip o) q p else []
  | _, _, _ => []

def reset (H N : Hulls) (r : Vid) : Option Box → Hulls
  | some b => N.insert r b
  | none => match H[r]? with
    | some b => N.insert r b
    | none => N.erase r

def Scene.fits (T : Elide.Tab) (K : Kinds) (c : Scene) (i : Inst) : Option Box :=
  match c.now.inst T K i with
  | some b => some b
  | none => match i.op, i.args with
    | .sliceLen, [.val s] => (c.lens.find? (·.1 == s)).map (·.2)
    | _, _ => none

def lensOf (S : Opnd → Option Box) (i : Inst) (r : Vid) : List (Vid × Box) :=
  match i.op, i.args with
  | .sliceMake, [_, n] => match S n with
    | some b => if 0 ≤ b.1 ∧ b.2 < 2 ^ 64 then [(r, b)] else []
    | none => []
  | _, _ => []

def narrowed (H : Hulls) (o : Opnd) (b : Box) : Hulls := match o with | .val v => H.insert v b | _ => H

def Scene.checked (T : Elide.Tab) (K : Kinds) (c : Scene) (i : Inst) : Scene :=
  match i.op, i.args with
  | .checkBounds, [x, n] => match side T.B.types c.now K x, side T.B.types c.now K n with
    | some a, some b => { c with now := narrowed (narrowed c.now x (a.1, min a.2 (b.2 - 1))) n (max b.1 (a.1 + 1), b.2) }
    | _, _ => c
  | _, _ => c

def Scene.after (T : Elide.Tab) (H : Hulls) (K : Kinds) (c : Scene) (i : Inst) : Scene :=
  match i.res with
  | none => c.checked T K i
  | some r => ⟨reset H c.now r (c.fits T K i),
      news T (side T.B.types c.now K) i r ++ (c.whens.filter fun w => w.on != r && w.of != r),
      lensOf (side T.B.types c.now K) i r ++ c.lens.filter fun p => p.1 != r⟩

def Scene.turn (c : Scene) (v : Vid) (yes : Bool) : Hulls :=
  c.whens.foldl (fun n w => if w.on = v then n.insert w.of (if yes then w.yes else w.no) else n) c.now

def Scene.ways (c : Scene) : Term → List (Target × Hulls)
  | .br t => [(t, c.now)]
  | .cbr (.val v) t f => [(t, c.turn v true), (f, c.turn v false)]
  | .cbr _ t f => [(t, c.now), (f, c.now)]
  | .switch _ cs d => (cs.map (·.2) ++ [d]).map (·, c.now)
  | _ => []

def lands (T : Types) (K : Kinds) (n : Hulls) (u : Target) (d : Block) (F : Rows) : Bool :=
  F.all fun p => if d.params.any (·.1 == p.1)
    then decide (d.params.length ≤ u.args.length) && (d.params.zip u.args).all fun q => q.1.1 != p.1 || (side T n K q.2).any (·.within p.2)
    else (n[p.1]?).any (·.within p.2)

def opening (H : Hulls) (F : Rows) : Scene := ⟨F.foldr (fun p n => n.insert p.1 p.2) H, [], []⟩

def sceneAt (T : Elide.Tab) (H : Hulls) (K : Kinds) (F : Flows) (bs : Array Block) (b k : Nat) : Scene :=
  (((bs[b]?).map (·.insts.toList.take k)).getD []).foldl (Scene.after T H K) (opening H (F.getD b []))

def flowing (T : Elide.Tab) (H : Hulls) (K : Kinds) (F : Flows) (bs : Array Block) : Bool :=
  (F.getD 0 []).isEmpty && (List.range bs.size).all fun b => match bs[b]? with
    | some k => ((k.insts.toList.foldl (Scene.after T H K) (opening H (F.getD b []))).ways k.term).all fun p => match bs[p.1.blk]? with
      | some d => lands T.B.types K p.2 p.1 d (F.getD p.1.blk [])
      | none => true
    | none => true

theorem hull_insert (H : Hulls) (r v : Vid) (b : Box) : (H.insert r b)[v]? = if r = v then some b else H[v]? := by
  rw [Std.TreeMap.getElem?_insert]
  by_cases h : r = v
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right fun e => h (Nat.compare_eq_eq.mp e)]

theorem hull_erase (H : Hulls) (r v : Vid) : (H.erase r)[v]? = if r = v then none else H[v]? := by
  rw [Std.TreeMap.getElem?_erase]
  by_cases h : r = v
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right fun e => h (Nat.compare_eq_eq.mp e)]

def When.Says (w : When) (e : Env) : Prop :=
  ∀ x y, e[w.on]? = some x → e[w.of]? = some y → (if x.isTrue then w.yes else w.no).Holds y.toInt

structure Sees (c : Scene) (e : Env) : Prop where
  now : Boxed c.now e
  whens : ∀ w ∈ c.whens, w.Says e
  lens : ∀ p ∈ c.lens, ∀ x, e[p.1]? = some x → p.2.Holds (reading true x)

theorem cuts_ok {o : Total} {t : IT} {s u : Box} {a b : Int} {c : Box × Box} (h : cuts o s u = some c) (ha : s.Holds a) (hb : u.Holds b) :
    (if (o.int t a b != 0) = true then c.1 else c.2).Holds a := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  cases o <;> simp only [cuts, reduceCtorEq] at h <;> cases h <;> simp only [Total.int]
  · by_cases k : a < b <;> simp only [k, ite_true, ite_false] <;> refine ⟨?_, ?_⟩ <;> simp <;> omega
  · by_cases k : a ≤ b <;> simp only [k, ite_true, ite_false] <;> refine ⟨?_, ?_⟩ <;> simp <;> omega
  · by_cases k : b < a <;> simp only [k, ite_true, ite_false] <;> refine ⟨?_, ?_⟩ <;> simp <;> omega
  · by_cases k : b ≤ a <;> simp only [k, ite_true, ite_false] <;> refine ⟨?_, ?_⟩ <;> simp <;> omega

theorem flip_int {o : Total} {t : IT} {s u : Box} {c : Box × Box} (h : cuts (flip o) s u = some c) (a b : Int) : (flip o).int t b a = o.int t a b := by
  cases o <;> simp only [flip, cuts, reduceCtorEq] at h <;> rfl

theorem cuts_run {o : Total} {T : Types} {t u : Ty} {x y : Val} {s v : Box} {c : Box × Box} (h : cuts o s v = some c) (k : T.key t = .bool) :
    (o.run T t u x y).isTrue = (o.int (Key.bool).it x.toInt y.toInt != 0) := by
  cases o <;> simp only [cuts, reduceCtorEq] at h <;> simp only [Total.run, k, Key.val, Val.isTrue]

theorem cuts_flip {o : Total} {s u : Box} {c : Box × Box} (h : cuts (flip o) s u = some c) : ∃ c', cuts o u s = some c' := by
  cases o <;> simp only [flip, cuts, reduceCtorEq] at h <;> exact ⟨_, rfl⟩

section
variable {Z : Starts} {W : World} {A : Module} {H : Hulls} {bs : Array Block}

theorem reset_ok {N : Hulls} {e e' : Env} {r : Vid} {b : Option Box} (h : Boxed N e) (hH : Boxed H e') (same : ∀ v, v ≠ r → e'[v]? = e[v]?)
    (new : ∀ q, b = some q → ∀ x, e'[r]? = some x → q.Holds x.toInt) : Boxed (reset H N r b) e' := by
  intro v q x hq hx
  have put : ∀ p, (∀ x, e'[r]? = some x → p.Holds x.toInt) → (N.insert r p)[v]? = some q → q.Holds x.toInt := by
    intro p hp k
    rw [hull_insert] at k
    split at k
    · rename_i e0; subst e0; cases k; exact hp x hx
    · rename_i e0; exact h v q x k (by rw [← same v (Ne.symm e0)]; exact hx)
  unfold reset at hq
  split at hq
  · exact put _ (new _ rfl) hq
  · split at hq
    · rename_i p hp; exact put p (fun x hx => hH r p x hp hx) hq
    · rw [hull_erase] at hq
      split at hq
      · cases hq
      · rename_i e0; exact h v q x hq (by rw [← same v (Ne.symm e0)]; exact hx)

theorem inst_scalar {T : Elide.Tab} {N : Hulls} {K : Kinds} {i : Inst} (h : clear i.op = false) : N.inst T K i = none := by
  unfold Hulls.inst
  split
  · rfl
  · split
    · split
      all_goals first | rfl | (rename_i e _; rw [e] at h; cases h)
    · rfl

theorem news_scalar {T : Elide.Tab} {S : Opnd → Option Box} {i : Inst} {r : Vid} (h : clear i.op = false) : news T S i r = [] := by
  unfold news
  split
  · rename_i e _ _; rw [e] at h; cases h
  · rfl

theorem fits_clear {T : Elide.Tab} {K : Kinds} {c : Scene} {i : Inst} (h : clear i.op = false) : c.fits T K i = none := by
  unfold Scene.fits
  rw [inst_scalar h]
  dsimp only
  split
  · rename_i e _; rw [e] at h; cases h
  · rfl

theorem lens_clear {S : Opnd → Option Box} {i : Inst} {r : Vid} (h : clear i.op = false) : lensOf S i r = [] := by
  unfold lensOf
  split
  · rename_i e _; rw [e] at h; cases h
  · rfl

theorem whenOf_ok {F : Fixed} {S : Opnd → Option Box} {e : Env} {r : Vid} {o : Total} {p q : Opnd} {x : Val}
    (hp : ∀ b, S p = some b → b.Holds (opnd F A.tab e p).toInt) (hq : ∀ b, S q = some b → b.Holds (opnd F A.tab e q).toInt)
    (hz : ∀ s u c, cuts o s u = some c → x.isTrue = (o.int (Key.bool).it (opnd F A.tab e p).toInt (opnd F A.tab e q).toInt != 0)) :
    ∀ w ∈ whenOf S r o p q, w.Says (e.insert r x) := by
  intro w hw
  unfold whenOf at hw
  split at hw
  · rename_i v
    split at hw
    · cases hw
    · rename_i ne
      split at hw
      · rename_i s u hs hu
        split at hw
        · rename_i c hc
          rw [List.mem_singleton] at hw
          subst hw
          intro a y h1 h2
          simp only [Env.get_insert, ite_true] at h1
          cases h1
          rw [Env.get_insert, ite_eq_right (Ne.symm ne)] at h2
          have := cuts_ok (t := (Key.bool).it) hc (hp _ hs) (hq _ hu)
          rw [← hz _ _ _ hc] at this
          rw [show opnd F A.tab e (.val v) = y from val_get h2] at this
          exact this
        · cases hw
      · cases hw
  · cases hw

theorem narrowed_ok {F : Fixed} {T : Tables} {N : Hulls} {e : Env} (h : Boxed N e) {o : Opnd} {b : Box} (k : b.Holds (opnd F T e o).toInt) : Boxed (narrowed N o b) e := by
  unfold narrowed
  split
  · intro v q y hq hy
    rw [hull_insert] at hq
    split at hq
    · rename_i ev; subst ev; cases hq
      rwa [show opnd F T e (.val _) = y from val_get hy] at k
    · exact h v q y hq hy
  · exact h

theorem checked_ok {F : Fixed} {sg : Sight} {c : Scene} {f : Frame} (fine : f.Fine A) (hx : A.body? f.fn = some bs) (h : Sees c f.env) {i : Inst}
    (hb : ∀ o ∈ i.args, ∀ v ∈ o.uses, (f.env[v]?).isSome) (k : Passed F A.tab i f.env) : Sees (c.checked (tabOf A sg) (kinds bs) i) f.env := by
  unfold Scene.checked
  split
  · rename_i x n ho hargs
    split
    · rename_i a b ha hn
      have lt := k _ _ ho hargs
      have h1 := side_ok (F := F) fine hx h.now (hb x (by simp [hargs])) ha
      have h2 := side_ok (F := F) fine hx h.now (hb n (by simp [hargs])) hn
      have g1 : Boxed (narrowed c.now x (a.1, min a.2 (b.2 - 1))) f.env :=
        narrowed_ok (F := F) (T := A.tab) h.now ⟨h1.1, Int.le_min.mpr ⟨h1.2, by have := h2.2; omega⟩⟩
      have g2 : Boxed (narrowed (narrowed c.now x (a.1, min a.2 (b.2 - 1))) n (max b.1 (a.1 + 1), b.2)) f.env :=
        narrowed_ok (F := F) (T := A.tab) g1 ⟨Int.max_le.mpr ⟨h2.1, by have := h1.1; omega⟩, h2.2⟩
      exact ⟨g2, h.whens, h.lens⟩
    · exact h
  · exact h

theorem after_ok {F : Fixed} {sg : Sight} {c : Scene} {f : Frame} (fine : f.Fine A) (hx : A.body? f.fn = some bs) (h : Sees c f.env) {i : Inst} {e : Env}
    (hb : ∀ o ∈ i.args, ∀ v ∈ o.uses, (f.env[v]?).isSome) (hH : Boxed H e) (k : Became F A.tab i f.env e) :
    Sees (c.after (tabOf A sg) H (kinds bs) i) e := by
  unfold Scene.after
  cases hr : i.res with
  | none =>
    cases k with
    | rest _ k => exact checked_ok fine hx h hb k
    | wait _ k => exact checked_ok fine hx h hb k
    | put k => rw [hr] at k; cases k
  | some r =>
    dsimp only
    have old : ∀ {e : Env}, (∀ v, v ≠ r → e[v]? = f.env[v]?) → ∀ w ∈ c.whens.filter (fun w => w.on != r && w.of != r), w.Says e := by
      intro e same w hw
      simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hw
      intro x y h1 h2
      rw [same _ hw.2.1] at h1
      rw [same _ hw.2.2] at h2
      exact h.whens w hw.1 x y h1 h2
    have olds : ∀ {e : Env}, (∀ v, v ≠ r → e[v]? = f.env[v]?) → ∀ p ∈ c.lens.filter (fun p => p.1 != r), ∀ x, e[p.1]? = some x → p.2.Holds (reading true x) := by
      intro e same p hp x hx
      simp only [List.mem_filter, bne_iff_ne] at hp
      rw [same _ hp.2] at hx
      exact h.lens p hp.1 x hx
    cases k with
    | rest k => rw [hr] at k; cases k
    | wait k _ =>
      rw [fits_clear k, news_scalar k, lens_clear k]
      exact ⟨reset_ok h.now hH (fun _ _ => rfl) fun _ e => (by cases e), old fun _ _ => rfl, olds fun _ _ => rfl⟩
    | @put r' v k1 k2 =>
      rw [hr] at k1; cases k1
      have same : ∀ u, u ≠ r → (f.env.insert r v)[u]? = f.env[u]? := fun u hu => by rw [Env.get_insert, ite_eq_right (Ne.symm hu)]
      rcases k2 with k | ⟨m, fill, m', ha⟩
      · rw [fits_clear k, news_scalar k, lens_clear k]
        exact ⟨reset_ok h.now hH same fun _ e => (by cases e), old same, olds same⟩
      · refine ⟨reset_ok h.now hH same fun q hq x hx' => ?_, fun w hw => ?_, fun p hp x hx' => ?_⟩
        · unfold Scene.fits at hq
          split at hq
          case h_2 =>
            rw [Env.get_insert, ite_eq_left rfl] at hx'
            cases hx'
            split at hq
            · rename_i s ho hargs
              obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hq
              have ps : p.1 = s := by simpa using List.find?_some hp
              obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hb (.val s) (by simp [hargs]) s (by simp [Opnd.uses]))
              have hl := h.lens p (List.mem_of_find?_eq_some hp) y (by rw [ps]; exact hy)
              rw [ho, hargs] at ha
              have ha : (match f.env.val s with | .fat _ n => Act.val (some (Val.int n.toNat)) m | _ => .wrong .stuck) = .val (some v) m' := ha
              rw [val_get hy] at ha
              split at ha
              · cases ha; exact hl
              · cases ha
            · cases hq
          rename_i b0 hb0
          cases hq
          have hq := hb0
          rcases inst_ok (F := F) (c := sg) fine hx h.now hb hq m fill with ⟨t, k⟩ | ⟨y, k, k'⟩ <;> rw [ha] at k <;> cases k
          rw [Env.get_insert, ite_eq_left rfl] at hx'
          cases hx'; exact k'
        · rcases List.mem_append.mp hw with hw | hw
          · unfold news at hw
            split at hw
            · rename_i o p q ho hk hargs
              split at hw
              · rename_i calm
                have e0 := act_total (B := tabOf A sg) (F := F) (m := m) (fill := fill) (o := o) (as := i.args.map (opnd F A.tab f.env)) (param_calm (B := tabOf A sg) (op := .total o) (t := i.ty.getD 0) rfl (by simp) (by simp)
                  (by show ((tabOf A sg).B.types.key _).opaque = false; rw [hk]; rfl) (calm_keys calm))
                rw [← ho] at e0
                cases ha.symm.trans e0
                rw [hargs] at hb ⊢
                have sp : ∀ b, side A.tab.types c.now (kinds bs) p = some b → b.Holds (opnd F A.tab f.env p).toInt := fun b h' =>
                  side_ok fine hx h.now (hb p (by simp)) h'
                have sq : ∀ b, side A.tab.types c.now (kinds bs) q = some b → b.Holds (opnd F A.tab f.env q).toInt := fun b h' =>
                  side_ok fine hx h.now (hb q (by simp)) h'
                rcases List.mem_append.mp hw with hw | hw
                · exact whenOf_ok (A := A) (F := F) sp sq (fun s u c hc => cuts_run hc hk) w hw
                · refine whenOf_ok (A := A) (F := F) sq sp (fun s u c hc => ?_) w hw
                  obtain ⟨c', hc'⟩ := cuts_flip hc
                  rw [flip_int hc]
                  exact cuts_run hc' hk
              · cases hw
            · cases hw
          · exact old same w hw
        · rcases List.mem_append.mp hp with hp | hp
          · unfold lensOf at hp
            split at hp
            · rename_i a n ho hargs
              split at hp
              · rename_i b hs
                split at hp
                · rename_i cond
                  rw [List.mem_singleton] at hp
                  subst hp
                  rw [Env.get_insert, ite_eq_left rfl] at hx'
                  cases hx'
                  have hn := side_ok (F := F) fine hx h.now (hb n (by simp [hargs])) hs
                  rw [ho, hargs] at ha
                  have ha : Act.val (some (Val.fat (opnd F A.tab f.env a).word (opnd F A.tab f.env n).word)) m = .val (some v) m' := ha
                  cases ha
                  show b.Holds ((opnd F A.tab f.env n).word.toNat : Int)
                  rw [word_read _ (Int.le_trans cond.1 hn.1) (Int.lt_of_le_of_lt hn.2 cond.2)]
                  exact hn
                · cases hp
              · cases hp
            · cases hp
          · exact olds same p hp x hx'

theorem turn_ok {c : Scene} {e : Env} (h : Sees c e) {v : Vid} {x : Val} (hx : e[v]? = some x) : Boxed (c.turn v x.isTrue) e := by
  unfold Scene.turn
  have : ∀ (l : List When) (n : Hulls), (∀ w ∈ l, w.Says e) → Boxed n e →
      Boxed (l.foldl (fun n w => if w.on = v then n.insert w.of (if x.isTrue then w.yes else w.no) else n) n) e := by
    intro l
    induction l with
    | nil => exact fun n _ h => h
    | cons w l ih =>
      intro n hl hn
      refine ih _ (fun w hw => hl w (List.mem_cons_of_mem _ hw)) ?_
      dsimp only
      by_cases ev : w.on = v
      · rw [ite_eq_left ev]
        intro u b y hb hy
        rw [hull_insert] at hb
        split at hb
        · rename_i eu; cases hb
          exact hl w (List.mem_cons_self ..) x y (by rw [ev]; exact hx) (by rw [eu]; exact hy)
        · exact hn u b y hb hy
      · rw [ite_eq_right ev]; exact hn
  exact this _ _ h.whens h.now

theorem ways_ok {F : Fixed} {T : Tables} {c : Scene} {e : Env} (h : Sees c e) {t : Term} (hb : ∀ v ∈ t.uses, (e[v]?).isSome) {u : Target}
    (hu : t.pick F T e = some u) : ∃ n, (u, n) ∈ c.ways t ∧ Boxed n e := by
  cases t with
  | br t => cases hu; exact ⟨_, List.mem_singleton.mpr rfl, h.now⟩
  | cbr o t f =>
    cases hu
    cases o with
    | val v =>
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hb v (by simp [Term.uses, Opnd.uses]))
      refine ⟨c.turn v x.isTrue, ?_, turn_ok h hx⟩
      rw [show opnd F T e (.val v) = x from val_get hx]
      cases x.isTrue <;> simp [Scene.ways]
    | _ => exact ⟨c.now, by simp only [Scene.ways]; split <;> simp, h.now⟩
  | switch o cs d =>
    refine ⟨c.now, ?_, h.now⟩
    have := pick_exits hu
    exact List.mem_map.mpr ⟨u, this, rfl⟩
  | ret => cases hu
  | unreachable => cases hu

theorem bind_in {v : Vid} {x : Val} : ∀ {ps : List (Vid × Ty)} {xs : List Val} {e : Env}, v ∈ ps.map (·.1) → ps.length ≤ xs.length →
    (bind ps xs e)[v]? = some x → ∃ (i : Nat) (t : Ty), ps[i]? = some (v, t) ∧ xs[i]? = some x
  | [], _, _, h, _, _ => by cases h
  | p :: ps, [], _, _, h, _ => by simp at h
  | (w, t) :: ps, y :: xs, e, h, hl, hx => by
    rw [Elide.bind_cons] at hx
    by_cases k : v ∈ ps.map (·.1)
    · obtain ⟨i, u, h1, h2⟩ := bind_in k (by simpa using hl) hx
      exact ⟨i + 1, u, h1, h2⟩
    · rw [bind_notin ps xs _ k, Env.get_insert] at hx
      have : v = w := by
        simp only [List.map_cons, List.mem_cons] at h
        exact h.resolve_right k
      subst this
      rw [ite_eq_left rfl] at hx
      exact ⟨0, t, rfl, by simpa using hx⟩

theorem opening_ok {e : Env} (h : Boxed H e) : ∀ (F : Rows), (∀ p ∈ F, ∀ x, e[p.1]? = some x → p.2.Holds x.toInt) → Boxed (F.foldr (fun p n => n.insert p.1 p.2) H) e
  | [], _ => h
  | p :: F, hF => by
    have ih := opening_ok h F fun q hq => hF q (List.mem_cons_of_mem _ hq)
    intro v b x hb hx
    simp only [List.foldr_cons, hull_insert] at hb
    split at hb
    · rename_i ev; cases hb; exact hF p (List.mem_cons_self ..) x (by rw [ev]; exact hx)
    · exact ih v b x hb hx

theorem lands_ok {F : Fixed} {f : Frame} (fine : f.Fine A) (hx : A.body? f.fn = some bs) {n : Hulls} (h : Boxed n f.env) {u : Target} {d : Block}
    (hb : ∀ o ∈ u.args, ∀ v ∈ o.uses, (f.env[v]?).isSome) {R : Rows} (hR : lands A.tab.types (kinds bs) n u d R = true) :
    ∀ p ∈ R, ∀ x, (bind d.params (u.args.map (opnd F A.tab f.env)) f.env)[p.1]? = some x → p.2.Holds x.toInt := by
  intro p hp x hx'
  have := List.all_eq_true.mp hR p hp
  split at this
  · rename_i has
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨hl, all⟩ := this
    have mem : p.1 ∈ d.params.map (·.1) := by
      obtain ⟨q, q1, q2⟩ := List.any_eq_true.mp has
      exact List.mem_map.mpr ⟨q, q1, by simpa using q2⟩
    obtain ⟨i, t, h1, h2⟩ := bind_in mem (by simpa using hl) hx'
    obtain ⟨o, ho, rfl⟩ := by rw [List.getElem?_map] at h2; exact Option.map_eq_some_iff.mp h2
    have := List.all_eq_true.mp all ((p.1, t), o) (List.mem_of_getElem? (i := i) (by rw [List.getElem?_zip_eq_some]; exact ⟨h1, ho⟩))
    simp only [bne_self_eq_false, Bool.false_or, Option.any_eq_true] at this
    obtain ⟨q, q1, q2⟩ := this
    exact within_ok q2 (side_ok fine hx h (hb o (List.mem_of_getElem? ho)) q1)
  · rename_i has
    have no : p.1 ∉ d.params.map (·.1) := by
      intro k
      obtain ⟨q, q1, q2⟩ := List.mem_map.mp k
      exact has (List.any_eq_true.mpr ⟨q, q1, by simpa using q2⟩)
    rw [bind_notin _ _ _ no] at hx'
    simp only [Option.any_eq_true] at this
    obtain ⟨q, q1, q2⟩ := this
    exact within_ok q2 (h _ _ _ q1 hx')

theorem scene_next {T : Elide.Tab} {K : Kinds} {F : Flows} {b k : Nat} {p : Block} {i : Inst} (hp : bs[b]? = some p) (hi : p.insts[k]? = some i) :
    sceneAt T H K F bs b (k + 1) = (sceneAt T H K F bs b k).after T H K i := by
  unfold sceneAt
  rw [hp]
  have : p.insts.toList[k]? = some i := by simpa using hi
  simp only [Option.map_some, Option.getD_some, List.take_add_one, this, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

def Held (A : Module) (sg : Sight) (H : Hulls) (F : Flows) (bs : Array Block) (f : Frame) : Prop :=
  Boxed H f.env ∧ Sees (sceneAt (tabOf A sg) H (kinds bs) F bs f.blk f.pos) f.env

theorem opened {T : Elide.Tab} {K : Kinds} {F : Flows} {e : Env} {b : Nat} (h : Boxed H e) (hF : ∀ p ∈ F.getD b [], ∀ x, e[p.1]? = some x → p.2.Holds x.toInt) :
    Sees (sceneAt T H K F bs b 0) e := by
  have : sceneAt T H K F bs b 0 = opening H (F.getD b []) := by
    unfold sceneAt
    cases bs[b]? <;> simp
  rw [this]
  exact ⟨opening_ok h _ hF, fun w hw => (by cases hw), fun p hp => (by cases hp)⟩

theorem held_keeps {g : FnId} {sg : Sight} {F : Flows} (hx : A.body? g = some bs) (ok : H.stand (tabOf A sg) bs = true)
    (go : flowing (tabOf A sg) H (kinds bs) F bs = true) : Keeps W A g bs (Held A sg H F bs) where
  first b hb as sl d := by
    simp only [Hulls.stand, Bool.and_eq_true] at ok
    have entry := ok.1
    rw [hb] at entry
    have h := Boxed.first (H := H) (b := b) (fun p hp => by simpa using List.all_eq_true.mp entry p hp) as
    refine ⟨h, opened h ?_⟩
    simp only [flowing, Bool.and_eq_true, List.isEmpty_iff] at go
    rw [go.1]
    intro p hp; cases hp
  next f b i e hf h fine hb hi k := by
    subst hf
    have uses : ∀ o ∈ i.args, ∀ v ∈ o.uses, (f.env[v]?).isSome := fun o ho v hv =>
      fine.bound b v (by simp only [Module.block?, hx, Option.bind_some]; exact hb) (by simp only [Block.usesAt, hi]; exact List.mem_flatMap.mpr ⟨o, ho, hv⟩)
    have hH : Boxed H e := by
      cases k with
      | rest => exact h.1
      | wait => exact h.1
      | @put r v hr how =>
        refine h.1.insert fun q hq => ?_
        simp only [Hulls.stand, Bool.and_eq_true, List.all_eq_true] at ok
        have := (ok.2 b (by rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hb)).1 i (by rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hi)
        simp only [hr, hq, Option.any_eq_true] at this
        obtain ⟨p, p1, p2⟩ := this
        rcases how with how | ⟨m, fill, m', ha⟩
        · rw [inst_scalar how] at p1; cases p1
        · rcases inst_ok (F := W.toFixed) (c := sg) fine hx h.1 uses p1 m fill with ⟨t, k⟩ | ⟨y, k, k'⟩ <;> rw [ha] at k <;> cases k
          exact within_ok p2 k'
    refine ⟨hH, ?_⟩
    show Sees (sceneAt _ _ _ _ _ f.blk (f.pos + 1)) e
    rw [scene_next hb hi]
    exact after_ok fine hx h.2 uses hH k
  jump f b u d hf h fine hb hi hp hd := by
    subst hf
    have uses : ∀ v ∈ b.term.uses, (f.env[v]?).isSome := fun v hv =>
      fine.bound b v (by simp only [Module.block?, hx, Option.bind_some]; exact hb) (by simp only [Block.usesAt, hi]; exact hv)
    have uargs : ∀ o ∈ u.args, ∀ v ∈ o.uses, (f.env[v]?).isSome := fun o ho v hv => uses v (exits_uses (pick_exits hp) ho hv)
    have hH : Boxed H (f.goto W.toFixed A.tab u d).env := by
      simp only [Hulls.stand, Bool.and_eq_true, List.all_eq_true] at ok
      have pass := (ok.2 b (by rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hb)).2
      exact Boxed.jump (F := W.toFixed) fine hx h.1 uargs hd (pass u (pick_exits hp))
    refine ⟨hH, opened hH ?_⟩
    obtain ⟨n, n1, n2⟩ := ways_ok h.2 uses hp
    simp only [flowing, Bool.and_eq_true] at go
    have k := List.all_eq_true.mp go.2 f.blk (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hb).1)
    rw [hb] at k
    have all : sceneAt (tabOf A sg) H (kinds bs) F bs f.blk f.pos = b.insts.toList.foldl (Scene.after (tabOf A sg) H (kinds bs)) (opening H (F.getD f.blk [])) := by
      unfold sceneAt
      rw [hb]
      simp only [Option.map_some, Option.getD_some]
      rw [List.take_of_length_le (by simpa using Array.getElem?_eq_none_iff.mp hi)]
    have k := List.all_eq_true.mp k (u, n) (by rw [← all]; exact n1)
    dsimp only at k
    rw [hd] at k
    exact lands_ok (F := W.toFixed) fine hx n2 uargs k

theorem held_from {g : FnId} {sg : Sight} {F : Flows} (hx : A.body? g = some bs) (ok : H.stand (tabOf A sg) bs = true)
    (go : flowing (tabOf A sg) H (kinds bs) F bs = true) (hA : Fine W A) {s : State}
    (h : From Z W A s) {f : Frame} (hs : s.frames.head? = some f) (hf : f.fn = g) : Held A sg H F bs f :=
  keep_from hx (held_keeps hx ok go) hA h hs hf

end

end Ir.Late

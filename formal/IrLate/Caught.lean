import IrLate.Net
set_option autoImplicit false

namespace Ir.Late

open Elide

def Clue.Says (c : Clue) (e : Env) : Prop := ∀ x, e[c.on]? = some x → ∀ l ∈ (if x.isTrue then c.yes else c.no), l.Says e

structure Net.Says (N : Net) (e : Env) : Prop where
  links : ∀ l ∈ N.links, l.Says e
  clues : ∀ c ∈ N.clues, c.Says e

theorem clue_other {e : Env} {r : Vid} {x : Val} {c : Clue} (h : c.Says e) (k : c.free r = true) : c.Says (e.insert r x) := by
  simp only [Clue.free, Bool.and_eq_true, bne_iff_ne, List.all_eq_true] at k
  intro y hy
  rw [Env.get_insert, ite_eq_right (Ne.symm k.1.1)] at hy
  have h := h y hy
  split <;> rename_i t0
  · rw [ite_eq_left t0] at h; exact fun l hl => link_other (h l hl) (k.1.2 l hl)
  · rw [ite_eq_right t0] at h; exact fun l hl => link_other (h l hl) (k.2 l hl)

theorem clue_bind {c : Clue} : ∀ {ps : List (Vid × Ty)} {xs : List Val} {e : Env}, c.Says e → (ps.all fun p => c.free p.1) = true → c.Says (bind ps xs e)
  | [], _, _, h, _ => h
  | _ :: _, [], _, h, _ => h
  | (v, t) :: ps, y :: xs, e, h, k => by
    rw [Elide.bind_cons]
    rw [List.all_cons, Bool.and_eq_true] at k
    exact clue_bind (clue_other h k.1) k.2

def numeric : Val → Bool | .int _ | .bool _ => true | _ => false

theorem same_left {a b : Val} (h : numeric a = true) (k : a.same b = false) : a.toInt ≠ b.toInt := by
  cases a <;> cases h <;> cases b <;> exact beq_eq_false_iff_ne.mp k

theorem same_right {a b : Val} (h : numeric b = true) (k : a.same b = false) : a.toInt ≠ b.toInt := by
  cases b <;> cases h <;> cases a <;> exact beq_eq_false_iff_ne.mp k

theorem cmp_true {o : Total} {T : Types} {t u : Ty} {x y : Val} (k : T.key t = .bool) (h : o = .lt ∨ o = .le ∨ o = .gt ∨ o = .ge) :
    (o.run T t u x y).isTrue = (o.int (Key.bool).it x.toInt y.toInt != 0) := by
  rcases h with rfl | rfl | rfl | rfl <;> simp only [Total.run, k, Key.val, Val.isTrue]

theorem cluesOf_ok {T : Types} {t u : Ty} {e : Env} {r : Vid} {o : Total} {x y : Val} {p q : Point} {sure : Bool} (k : T.key t = .bool)
    (hp : x.toInt = p.read (e.insert r (o.run T t u x y))) (hq : y.toInt = q.read (e.insert r (o.run T t u x y)))
    (hs : sure = true → x.same y = false → x.toInt ≠ y.toInt) : ∀ c ∈ cluesOf r o p q sure, c.Says (e.insert r (o.run T t u x y)) := by
  intro c hc
  have gate : ∀ {yes no : List Link}, (∀ l ∈ (if (o.run T t u x y).isTrue then yes else no), l.Says (e.insert r (o.run T t u x y))) →
      Clue.Says ⟨r, yes, no⟩ (e.insert r (o.run T t u x y)) := by
    intro yes no h v hv
    have : some (o.run T t u x y) = some v := by rw [← hv]; show _ = Std.TreeMap.get? _ _; exact ((Env.get_insert _ _ _ _).trans (ite_eq_left rfl)).symm
    cases this
    exact h
  have order : ∀ {a b : Point} {j : Int}, a.read (e.insert r (o.run T t u x y)) + j ≤ b.read (e.insert r (o.run T t u x y)) →
      ∀ l ∈ [under a b j], l.Says (e.insert r (o.run T t u x y)) := by
    intro a b j h l hl
    obtain rfl := List.mem_singleton.mp hl
    exact under_ok h
  cases o <;> simp only [cluesOf, List.mem_cons, List.not_mem_nil, or_false] at hc
  case eq =>
    subst hc
    refine gate ?_
    split
    · rename_i hh; exact even_ok (by rw [← hp, ← hq]; exact same_int hh)
    · rename_i hh
      have hh : ¬ x.same y = true := hh
      have hh : x.same y = false := by simpa using hh
      intro l hl
      split at hl
      · rename_i s
        obtain rfl := List.mem_singleton.mp hl
        exact other_ok (by rw [← hp, ← hq]; exact hs s hh)
      · cases hl
  case ne =>
    subst hc
    refine gate ?_
    split
    · rename_i hh
      have hh : (!x.same y) = true := hh
      have hh : x.same y = false := by simpa using hh
      intro l hl
      split at hl
      · rename_i s
        obtain rfl := List.mem_singleton.mp hl
        exact other_ok (by rw [← hp, ← hq]; exact hs s hh)
      · cases hl
    · rename_i hh
      have hh : ¬ (!x.same y) = true := hh
      exact even_ok (by rw [← hp, ← hq]; exact same_int (by simpa using hh))
  all_goals
    subst hc
    refine gate ?_
    rw [cmp_true k (by simp)]
    simp only [Total.int]
    split <;> rename_i hh <;> simp only [show ((1 : Int) != 0) = true from rfl, show ((0 : Int) != 0) = false from rfl, Bool.false_eq_true, ite_true, ite_false] <;>
      exact order (by rw [← hp, ← hq]; omega)

section
variable {F : Fixed} {T : Tables} {e : Env}

theorem net_ways {N : Net} (h : N.Says e) {t : Term} (hb : ∀ v ∈ t.uses, (e[v]?).isSome) {u : Target}
    (hu : t.pick F T e = some u) : ∃ l, (u, l) ∈ N.ways T.types t ∧ ∀ x ∈ l, x.Says e := by
  cases t with
  | br t => cases hu; exact ⟨_, List.mem_singleton.mpr rfl, h.links⟩
  | cbr o t f =>
    cases hu
    cases o with
    | val v =>
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hb v (by simp [Term.uses, Opnd.uses]))
      refine ⟨N.turn v x.isTrue, ?_, fun l hl => ?_⟩
      · rw [show opnd F T e (.val v) = x from val_get hx]
        cases x.isTrue <;> simp [Net.ways]
      · rcases List.mem_append.mp hl with hl | hl
        · obtain ⟨c, hc, hl⟩ := List.mem_flatMap.mp hl
          split at hl
          · rename_i ev
            exact h.clues c hc x (by rw [ev]; exact hx) l hl
          · cases hl
        · exact h.links l hl
    | _ => exact ⟨N.links, by simp only [Net.ways]; split <;> simp, h.links⟩
  | switch o cs d =>
    cases hu
    cases hf : cs.find? (·.1 == (opnd F T e o).toInt) with
    | none => exact ⟨N.links, by simp [Net.ways], h.links⟩
    | some p =>
      refine ⟨pinned T.types o p.1 ++ N.links, ?_, fun l hl => ?_⟩
      · simp only [Option.map_some, Option.getD_some, Net.ways, List.mem_append, List.mem_map]
        exact .inl ⟨p, List.mem_of_find?_eq_some hf, rfl⟩
      · rcases List.mem_append.mp hl with hl | hl
        · unfold pinned at hl
          split at hl
          · rename_i q hq
            have := point_ok (F := F) (e := e) hq
            have found : p.1 = (opnd F T e o).toInt := beq_iff_eq.mp (List.find?_some (p := fun x : Int × Target => x.1 == (opnd F T e o).toInt) hf)
            exact even_ok (by rw [← this, ← found]; show _ = readAt e 0 + _; rw [read_zero, Int.zero_add]) l hl
          · cases hl
        · exact h.links l hl
  | ret => cases hu
  | unreachable => cases hu

theorem moved1_ok {u : Target} {d : Block} {p : Nat} {q : Point} (h : moved1 T.types u d p = some q) :
    readAt (bind d.params (u.args.map (opnd F T e)) e) p = q.read e := by
  unfold moved1 at h
  split at h
  · rename_i z; cases h; subst z; rfl
  · split at h
    · rename_i o hw
      obtain ⟨o', m, k, _⟩ := ways_val (F := F) (T := T) hw e
      obtain rfl := List.mem_singleton.mp m
      split at h
      · rename_i c
        rw [← point_ok (F := F) h, ← k]
        unfold readAt; rw [ite_eq_left c]
      · rename_i c1
        split at h
        · rename_i c
          split at h
          · rename_i v _
            cases h
            show _ = readAt e (lenSpot v) + 0
            rw [read_len, Int.add_zero]
            unfold readAt
            rw [ite_eq_right c1, ite_eq_left c, k]
            rfl
          · cases h
        · cases h
    · cases h

theorem move_ok {u : Target} {d : Block} {l l' : Link} (h : l.move T.types u d = some l') (k : l'.Says e) :
    l.Says (bind d.params (u.args.map (opnd F T e)) e) := by
  cases l <;> simp only [Link.move, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  · obtain ⟨p, hp, q, hq, rfl⟩ := h
    have k : readAt e p.1 + _ ≤ readAt e q.1 := k
    simp only [Link.Says]
    rw [moved1_ok (F := F) hp, moved1_ok (F := F) hq]
    unfold Point.read
    omega
  · obtain ⟨s, hs, p, hp, q, hq, rfl⟩ := h
    have k : readAt e s.1 = readAt e p.1 - readAt e q.1 + _ := k
    simp only [Link.Says]
    rw [moved1_ok (F := F) hp, moved1_ok (F := F) hq, moved1_ok (F := F) hs]
    unfold Point.read
    omega
  · obtain ⟨p, hp, q, hq, rfl⟩ := h
    have k : readAt e p.1 + _ ≠ readAt e q.1 := k
    simp only [Link.Says]
    rw [moved1_ok (F := F) hp, moved1_ok (F := F) hq]
    unfold Point.read
    omega
  · obtain ⟨s, hs, p, hp, hq⟩ := h
    split at hq
    · rename_i z
      cases hq
      simp only [Link.Says] at k
      refine ⟨k.1, ?_⟩
      rw [moved1_ok (F := F) hp, moved1_ok (F := F) hs]
      unfold Point.read
      rw [z.1, z.2, Int.add_zero, Int.add_zero]; exact k.2
    · cases hq
  · obtain ⟨s, hs, p, hp, rfl⟩ := h
    simp only [Link.Says] at k ⊢
    rw [moved1_ok (F := F) hp, moved1_ok (F := F) hs]
    unfold Point.read
    omega
  · obtain ⟨s, hs, p, hp, q, hq, hz⟩ := h
    split at hz
    · rename_i z
      cases hz
      simp only [Link.Says] at k ⊢
      rw [moved1_ok (F := F) hp, moved1_ok (F := F) hq, moved1_ok (F := F) hs]
      unfold Point.read
      rw [z.1, z.2.1, z.2.2, Int.add_zero, Int.add_zero, Int.add_zero]; exact k
    · cases hz

theorem proves_link {L : Look} (h : L.Says e) {l : Link} (k : L.proves l = true) : l.Says e := by
  cases l <;> simp only [Look.proves, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at k <;> simp only [Link.Says]
  · exact gives_ok h k
  · rcases k with ⟨⟨rfl, k1⟩, k2⟩ | ⟨⟨rfl, k1⟩, k2⟩
    · have := gives_ok h k1; have := gives_ok h k2; rw [read_zero]; omega
    · have := gives_ok h k1; have := gives_ok h k2; rw [read_zero]; omega
  · rcases k with k | k <;> have := gives_ok h k <;> omega
  · cases k
  · cases k
  · cases k

theorem hops_ok {S : Vid → Option Box} {u : Target} {d : Block} {links : List Link} {clues : List Clue} {h : Net} (ok : hops T.types S u d links clues h = true)
    (hS : Sided S e) (hp : Bound S e (seats u.args)) (hl : ∀ l ∈ links, l.Says e) (hc : ∀ c ∈ clues, c.Says e) :
    h.Says (bind d.params (u.args.map (opnd F T e)) e) := by
  unfold hops at ok
  dsimp only at ok
  rw [(look_ok hS hl hp (steep links)).whole, Bool.or_false] at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨k1, k2⟩, k3⟩ := ok
  refine ⟨fun l m => ?_, fun c m => ?_⟩
  · obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp k1 l m)
    refine move_ok (F := F) hg ?_
    by_cases c : links.contains g
    · exact hl g (by simpa using c)
    · have mem : g ∈ (h.links.filterMap (Link.move T.types u d)).filter fun g => !links.contains g :=
        List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨l, m, hg⟩, by simpa using c⟩
      rcases Bool.or_eq_true _ _ ▸ k2 with k2 | k2
      · rw [List.isEmpty_iff.mp k2] at mem; cases mem
      · exact proves_link (look_ok hS hl hp _) (List.all_eq_true.mp k2 g mem)
  · have := List.all_eq_true.mp k3 c m
    rw [Bool.and_eq_true] at this
    exact clue_bind (hc c (by simpa using this.1)) this.2

end

section
variable {Z : Starts} {W : World} {A : Module} {H : Hulls} {bs : Array Block}

theorem pair_fst {T : Elide.Tab} {K : Kinds} {n : Std.TreeMap Vid Unit} : ∀ (l : List Inst) (p : Pair), (l.foldl (Pair.after T H K n) p).1 = l.foldl (Scene.after T H K) p.1
  | [], _ => rfl
  | i :: l, p => pair_fst l (Pair.after T H K n p i)

theorem pair_scene {T : Elide.Tab} {K : Kinds} {F : Flows} {w : Web} {b k : Nat} : (pairAt T H K F w bs b k).1 = sceneAt T H K F bs b k := pair_fst _ _

theorem pair_next {T : Elide.Tab} {K : Kinds} {F : Flows} {w : Web} {b k : Nat} {p : Block} {i : Inst}
    (hp : bs[b]? = some p) (hi : p.insts[k]? = some i) : pairAt T H K F w bs b (k + 1) = Pair.after T H K w.keys (pairAt T H K F w bs b k) i := by
  unfold pairAt
  rw [hp]
  have : p.insts.toList[k]? = some i := by simpa using hi
  simp only [Option.map_some, Option.getD_some, List.take_add_one, this, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem pair_open {T : Elide.Tab} {K : Kinds} {F : Flows} {w : Web} {b : Nat} : (pairAt T H K F w bs b 0).2 = w.head b := by
  unfold pairAt
  cases bs[b]? <;> simp

theorem certain_ok {F : Fixed} {f : Frame} (fine : f.Fine A) (hx : A.body? f.fn = some bs) {o : Opnd} (hb : ∀ v ∈ o.uses, (f.env[v]?).isSome)
    (h : certain A.tab.types (kinds bs) o = true) : numeric (opnd F A.tab f.env o) = true := by
  unfold certain at h
  split at h
  · rename_i z t
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
    unfold point at hp
    split at hp
    · rename_i e0; cases e0
    · rename_i e0; cases e0; rfl
    · rename_i e0
      cases e0
      split at hp
      · rename_i hk; simp only [opnd, hk, Key.val]; rfl
      · cases hp
    · cases hp
  · rename_i v
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp (hb v (by simp [Opnd.uses]))
    show numeric (f.env.val v) = true
    rw [val_get hx']
    split at h
    · rename_i t ht
      have ty : A.tyOf f.fn v = some t := by
        simp only [Module.tyOf, hx, Option.bind_some]
        rw [← kindsOf_get]; exact ht
      split at h
      · rename_i hk; obtain ⟨z, rfl, _⟩ := ok_int (fine.typed v x t hx' ty) hk; rfl
      · rename_i hk; obtain ⟨z, rfl⟩ := ok_bool (fine.typed v x t hx' ty) hk; rfl
      · cases h
    · cases h
  · cases h

theorem clueOf_clear {T : Elide.Tab} {K : Kinds} {i : Inst} {r : Vid} (h : clear i.op = false) : clueOf T K i r = [] := by
  unfold clueOf
  split
  · rename_i e _ _; rw [e] at h; cases h
  · rfl

theorem clueOf_ok {F : Fixed} {sg : Sight} {f : Frame} (fine : f.Fine A) (hx : A.body? f.fn = some bs) {i : Inst} {r : Vid} {x : Val} {m m' : Mem} {fill : Raw}
    (hb : ∀ o ∈ i.args, ∀ v ∈ o.uses, (f.env[v]?).isSome)
    (ha : act F A.tab m fill i.op i.ty i.tys (i.args.map (opnd F A.tab f.env)) = .val (some x) m') :
    ∀ c ∈ clueOf (tabOf A sg) (kinds bs) i r, c.Says (f.env.insert r x) := by
  intro c hc
  unfold clueOf at hc
  split at hc
  · rename_i o a b ho hk hargs
    split at hc
    · rename_i calm
      split at hc
      · rename_i p q hp hq
        have e0 := act_total (B := tabOf A sg) (F := F) (m := m) (fill := fill) (o := o) (as := i.args.map (opnd F A.tab f.env)) (param_calm (B := tabOf A sg) (op := .total o) (t := i.ty.getD 0) rfl (by simp) (by simp)
          (by show ((tabOf A sg).B.types.key _).opaque = false; rw [hk]; rfl) (calm_keys calm))
        rw [← ho] at e0
        cases ha.symm.trans e0
        rw [hargs] at hb ⊢
        refine cluesOf_ok hk (fresh_ok (F := F) (T := A.tab) hp).1 (fresh_ok (F := F) (T := A.tab) hq).1 (fun s k => ?_) c hc
        rcases Bool.or_eq_true _ _ ▸ s with s | s
        · exact same_left (certain_ok (F := F) fine hx (hb a (by simp)) s) k
        · exact same_right (certain_ok (F := F) fine hx (hb b (by simp)) s) k
      · cases hc
    · cases hc
  · cases hc

def Caught (A : Module) (sg : Sight) (H : Hulls) (F : Flows) (w : Web) (bs : Array Block) (f : Frame) : Prop :=
  Held A sg H F bs f ∧ (pairAt (tabOf A sg) H (kinds bs) F w bs f.blk f.pos).2.Says f.env

theorem sided_ok {F : Fixed} {f : Frame} (fine : f.Fine A) (hx : A.body? f.fn = some bs) {N : Hulls} (h : Boxed N f.env) :
    Sided (fun v => side A.tab.types N (kinds bs) (.val v)) f.env := fun v _ hb =>
  soft_ok (F := F) (o := .val v) fine hx h (.inr ⟨v, rfl⟩) hb

theorem bound_ok {F : Fixed} {f : Frame} (fine : f.Fine A) (hx : A.body? f.fn = some bs) {N : Hulls} (h : Boxed N f.env) {os : List Opnd}
    (hb : ∀ o ∈ os, ∀ v ∈ o.uses, (f.env[v]?).isSome) : Bound (fun v => side A.tab.types N (kinds bs) (.val v)) f.env (seats os) := by
  intro p hp _ b hs
  obtain ⟨o, ho, hv⟩ := List.mem_flatMap.mp hp
  obtain ⟨v, mv, rfl⟩ := List.mem_map.mp hv
  have e0 : spot v / 3 = v := (third v).2.1
  rw [e0] at hs ⊢
  refine side_ok (F := F) (o := .val v) fine hx h (fun w hw => ?_) hs
  simp only [Opnd.uses, List.mem_singleton] at hw
  subst hw; exact hb o ho w mv

theorem caught_keeps {g : FnId} {sg : Sight} {F : Flows} {w : Web} (hx : A.body? g = some bs) (ok : H.stand (tabOf A sg) bs = true)
    (go : flowing (tabOf A sg) H (kinds bs) F bs = true) (hw : w.holds (tabOf A sg) H (kinds bs) F bs = true) : Keeps W A g bs (Caught A sg H F w bs) where
  first b hb as sl d := by
    refine ⟨(held_keeps (W := W) hx ok go).first b hb as sl d, ?_⟩
    rw [pair_open]
    simp only [Web.holds, Bool.and_eq_true, List.isEmpty_iff] at hw
    exact ⟨fun l hl => (by rw [hw.1.1] at hl; cases hl), fun c hc => (by rw [hw.1.2] at hc; cases hc)⟩
  next f b i e hf h fine hb hi k := by
    have after := (held_keeps (W := W) hx ok go).next f b i e hf h.1 fine hb hi k
    refine ⟨after, ?_⟩
    subst hf
    have uses : ∀ o ∈ i.args, ∀ v ∈ o.uses, (f.env[v]?).isSome := fun o ho v hv =>
      fine.bound b v (by simp only [Module.block?, hx, Option.bind_some]; exact hb) (by simp only [Block.usesAt, hi]; exact List.mem_flatMap.mpr ⟨o, ho, hv⟩)
    have now : Boxed ((sceneAt (tabOf A sg) H (kinds bs) F bs f.blk f.pos).after (tabOf A sg) H (kinds bs) i).now e := by
      have := after.2.now
      rw [show ({ f with pos := f.pos + 1, env := e } : Frame).pos = f.pos + 1 from rfl, scene_next hb hi] at this
      exact this
    show (pairAt (tabOf A sg) H (kinds bs) F w bs f.blk (f.pos + 1)).2.Says e
    rw [pair_next hb hi]
    show Net.Says (Net.after (tabOf A sg) (kinds bs) w.keys (pairAt (tabOf A sg) H (kinds bs) F w bs f.blk f.pos).1
      ((pairAt (tabOf A sg) H (kinds bs) F w bs f.blk f.pos).1.after (tabOf A sg) H (kinds bs) i) (pairAt (tabOf A sg) H (kinds bs) F w bs f.blk f.pos).2 i) e
    rw [pair_scene]
    have old := h.2
    generalize (pairAt (tabOf A sg) H (kinds bs) F w bs f.blk f.pos).2 = N at old ⊢
    unfold Net.after
    cases hr : i.res with
    | none =>
      have same : e = f.env ∧ Passed W.toFixed A.tab i f.env := by
        cases k with
        | rest _ k => exact ⟨rfl, k⟩
        | wait _ k => exact ⟨rfl, k⟩
        | put k => rw [hr] at k; cases k
      obtain ⟨rfl, pass⟩ := same
      dsimp only
      split
      · rename_i a c ho hargs
        split
        · rename_i p q hp hq
          split
          · refine ⟨fun l hl => ?_, old.clues⟩
            rcases List.mem_cons.mp hl with rfl | hl
            · have := pass _ _ ho hargs
              refine under_ok ?_
              rw [← point_ok (F := W.toFixed) hp, ← point_ok (F := W.toFixed) hq]
              exact this
            · exact old.links l hl
          · exact old
        · exact old
      · exact old
    | some r =>
      dsimp only
      refine ⟨fun l hl => ?_, fun c hc => ?_⟩
      · rcases List.mem_append.mp hl with hl | hl
        · split at hl
          case isFalse => cases hl
          rename_i cond
          rw [Bool.and_eq_true] at cond
          cases k with
          | rest k => rw [hr] at k; cases k
          | wait k _ => rw [k] at cond; cases cond.2
          | @put r' v k1 k2 =>
            rw [hr] at k1; cases k1
            rcases List.mem_append.mp hl with hl | hl
            · rcases k2 with k | ⟨m, fill, m', ha⟩
              · rw [k] at cond; cases cond.2
              · exact gains_ok (F := W.toFixed) (sg := sg) (fun o ho b hs => side_ok fine hx h.1.2.now (uses o ho) hs) ha l (List.mem_filter.mp hl).1
            · unfold wall at hl
              split at hl
              · rename_i q hq
                have hold := now r q v hq (by rw [Env.get_insert, ite_eq_left rfl])
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                rcases hl with rfl | rfl
                · show readAt _ 0 + _ ≤ readAt _ (spot r)
                  rw [read_self, read_zero]; have := hold.1; omega
                · show readAt _ (spot r) + _ ≤ readAt _ 0
                  rw [read_self, read_zero]; have := hold.2; omega
              · cases hl
        · obtain ⟨h1, h2⟩ := List.mem_filter.mp hl
          have old := old.links l h1
          cases k with
          | rest => exact old
          | wait => exact old
          | @put r' v k1 k2 => rw [hr] at k1; cases k1; exact link_other old h2
      · rcases List.mem_append.mp hc with hc | hc
        · replace hc := (List.mem_filter.mp hc).1
          cases k with
          | rest k => rw [hr] at k; cases k
          | wait k _ => rw [clueOf_clear k] at hc; cases hc
          | @put r' v k1 k2 =>
            rw [hr] at k1; cases k1
            rcases k2 with k | ⟨m, fill, m', ha⟩
            · rw [clueOf_clear k] at hc; cases hc
            · exact clueOf_ok (F := W.toFixed) fine hx uses ha c hc
        · obtain ⟨h1, h2⟩ := List.mem_filter.mp hc
          have old := old.clues c h1
          cases k with
          | rest => exact old
          | wait => exact old
          | @put r' v k1 k2 => rw [hr] at k1; cases k1; exact clue_other old h2
  jump f b u d hf h fine hb hi hp hd := by
    refine ⟨(held_keeps (W := W) hx ok go).jump f b u d hf h.1 fine hb hi hp hd, ?_⟩
    subst hf
    have uses : ∀ v ∈ b.term.uses, (f.env[v]?).isSome := fun v hv =>
      fine.bound b v (by simp only [Module.block?, hx, Option.bind_some]; exact hb) (by simp only [Block.usesAt, hi]; exact hv)
    have uargs : ∀ o ∈ u.args, ∀ v ∈ o.uses, (f.env[v]?).isSome := fun o ho v hv => uses v (exits_uses (pick_exits hp) ho hv)
    show (pairAt (tabOf A sg) H (kinds bs) F w bs u.blk 0).2.Says _
    rw [pair_open]
    simp only [Web.holds, Bool.and_eq_true] at hw
    have k := List.all_eq_true.mp hw.2 f.blk (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hb).1)
    rw [hb] at k
    dsimp only at k
    rcases Bool.or_eq_true _ _ ▸ k with k | k
    · have k := List.all_eq_true.mp k u (pick_exits hp)
      have none_ : w.head u.blk = {} := by
        unfold Web.head
        rw [Std.TreeMap.getD_eq_getD_getElem?, Option.isNone_iff_eq_none.mp k]; rfl
      rw [none_]
      exact ⟨fun l hl => (by cases hl), fun c hc => (by cases hc)⟩
    · have all : pairAt (tabOf A sg) H (kinds bs) F w bs f.blk f.pos = b.insts.toList.foldl (Pair.after (tabOf A sg) H (kinds bs) w.keys) (opening H (F.getD f.blk []), w.head f.blk) := by
        unfold pairAt
        rw [hb]
        simp only [Option.map_some, Option.getD_some]
        rw [List.take_of_length_le (by simpa using Array.getElem?_eq_none_iff.mp hi)]
      rw [← all] at k
      obtain ⟨l0, m0, says⟩ := net_ways (F := W.toFixed) (T := A.tab) h.2 uses hp
      have k := List.all_eq_true.mp k (u, l0) m0
      dsimp only at k
      rw [hd, pair_scene] at k
      exact hops_ok (F := W.toFixed) (T := A.tab) k (sided_ok (F := W.toFixed) fine hx h.1.2.now) (bound_ok (F := W.toFixed) fine hx h.1.2.now uargs) says h.2.clues

theorem caught_from {g : FnId} {sg : Sight} {F : Flows} {w : Web} (hx : A.body? g = some bs) (ok : H.stand (tabOf A sg) bs = true)
    (go : flowing (tabOf A sg) H (kinds bs) F bs = true) (hw : w.holds (tabOf A sg) H (kinds bs) F bs = true) (hA : Fine W A) {s : State}
    (h : From Z W A s) {f : Frame} (hs : s.frames.head? = some f) (hf : f.fn = g) : Caught A sg H F w bs f :=
  keep_from hx (caught_keeps hx ok go hw) hA h hs hf

theorem swells_ok {L : Look} {e : Env} (h : L.Says e) {g : Bool} {w : IntW} {o : Arith} {t : Total} {p q : Point} (hl : loosen o = some t)
    (k : swells L ⟨g, w.bits⟩ o p q = true) : o.run ⟨g, w.bits⟩ (p.read e) (q.read e) = .ok (t.int ⟨g, w.bits⟩ (p.read e) (q.read e)) := by
  unfold swells at k
  split at k
  · rename_i a b ha hb
    have ia := box_ok h ha
    have ib := box_ok h hb
    simp only [Bool.and_eq_true, fits_iff] at k
    obtain ⟨⟨⟨⟨a1, a2⟩, b1⟩, b2⟩, k⟩ := k
    have fa : a.1 + p.2 ≤ p.read e ∧ p.read e ≤ a.2 + p.2 := by unfold Point.read; have := ia.1; have := ia.2; omega
    have fb : b.1 + q.2 ≤ q.read e ∧ q.read e ≤ b.2 + q.2 := by unfold Point.read; have := ib.1; have := ib.2; omega
    cases o with
    | add =>
      cases hl
      simp only [Bool.and_eq_true, fits_iff] at k
      have ok : (IT.mk g w.bits).fits (p.read e + q.read e) = true := fits_iff.mpr (by omega)
      exact (kept ok).trans (congrArg Res.ok (wrap_fit ok).symm)
    | sub =>
      cases hl
      simp only [Bool.and_eq_true, Bool.or_eq_true, fits_iff] at k
      have ok : (IT.mk g w.bits).fits (p.read e - q.read e) = true := by
        refine fits_iff.mpr ⟨?_, ?_⟩
        · rcases k.1 with k | k
          · omega
          · have := gives_ok h k; unfold Point.read; omega
        · rcases k.2 with k | k
          · omega
          · have := gives_ok h k; unfold Point.read; omega
      exact (kept ok).trans (congrArg Res.ok (wrap_fit ok).symm)
    | mul =>
      cases hl
      simp only [Bool.and_eq_true, fits_iff] at k
      obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := k
      have m1 := line fa.1 fa.2 c1 c3
      have m2 := line fa.1 fa.2 c2 c4
      rw [Int.mul_comm (p.read e)] at m1 m2
      have m := line fb.1 fb.2 m1 m2
      rw [Int.mul_comm (q.read e)] at m
      have ok : (IT.mk g w.bits).fits (p.read e * q.read e) = true := fits_iff.mpr m
      exact (kept ok).trans (congrArg Res.ok (wrap_fit ok).symm)
    | _ => cases k
  · cases k

theorem shifts_ok {L : Look} {e : Env} (h : L.Says e) {g : Bool} {w : IntW} {a : Int} {q : Point} (k : shifts L ⟨g, w.bits⟩ q = true) :
    Arith.run ⟨g, w.bits⟩ .shl a (q.read e) = .ok (Total.int ⟨g, w.bits⟩ .shlWrap a (q.read e)) := by
  unfold shifts at k
  split at k
  · rename_i b hb
    have ib := box_ok h hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at k
    have low : 0 ≤ q.read e := by unfold Point.read; have := ib.1; omega
    have high : q.read e < (w.bits : Int) := by unfold Point.read; have := ib.2; have := k.2; omega
    have am : (IT.mk g w.bits).amount (q.read e) = some (q.read e).toNat := ite_eq_left ⟨low, high⟩
    have mk : (IT.mk g w.bits).masked (q.read e) = (q.read e).toNat := congrArg Int.toNat (Int.emod_eq_of_lt low high)
    show (match (IT.mk g w.bits).amount (q.read e) with
      | some k => Res.ok ((IT.mk g w.bits).wrap (a * 2 ^ k))
      | none => Res.trap .overflow) = Res.ok ((IT.mk g w.bits).wrap (a * 2 ^ (IT.mk g w.bits).masked (q.read e)))
    rw [am, mk]
  · cases k

theorem serves_ok {g : FnId} {sg : Sight} {F : Flows} {w : Web} (hx : A.body? g = some bs) (ok : H.stand (tabOf A sg) bs = true)
    (go : flowing (tabOf A sg) H (kinds bs) F bs = true) (hw : w.holds (tabOf A sg) H (kinds bs) F bs = true) (hA : Fine W A) {s : State}
    (from_ : From Z W A s) {f : Frame} (hs : s.frames.head? = some f) (hf : f.fn = g) {i : Inst} (fine : f.Fine A)
    (uses : ∀ o ∈ i.args, ∀ v ∈ o.uses, (f.env[v]?).isSome) (h : w.serves (tabOf A sg) H (kinds bs) F bs f.blk f.pos i = true) :
    (i.op = .checkBounds → ∀ (m : Mem) (fill : Raw), act W.toFixed A.tab m fill i.op i.ty i.tys (i.args.map (opnd W.toFixed A.tab f.env)) = .val none m) ∧
    (∀ (o : Arith) (t : Total), i.op = .arith o → loosen o = some t → ∀ (m : Mem) (fill : Raw),
      act W.toFixed A.tab m fill i.op i.ty i.tys (i.args.map (opnd W.toFixed A.tab f.env)) =
          act W.toFixed A.tab m fill (.total t) i.ty i.tys (i.args.map (opnd W.toFixed A.tab f.env)) ∧
        ∃ v, act W.toFixed A.tab m fill i.op i.ty i.tys (i.args.map (opnd W.toFixed A.tab f.env)) = .val v m) := by
  have seen := caught_from hx ok go hw hA from_ hs hf
  subst hf
  simp only [Web.serves, Bool.and_eq_true] at h
  have h := h.2
  split at h
  · rename_i x y hargs
    split at h
    · rename_i p q hp hq
      have says := look_ok (sided_ok (F := W.toFixed) fine hx seen.1.2.now) seen.2.links (bound_ok (F := W.toFixed) fine hx seen.1.2.now uses)
        ([p.1, q.1] ++ steep (pairAt (tabOf A sg) H (kinds bs) F w bs f.blk f.pos).2.links)
      rw [← pair_scene (w := w)] at says
      have ep := point_ok (F := W.toFixed) (T := A.tab) (e := f.env) hp
      have eq := point_ok (F := W.toFixed) (T := A.tab) (e := f.env) hq
      refine ⟨fun ho m fill => ?_, fun o t ho lo m fill => ?_⟩
      · rw [ho] at h
        have k := gives_ok says h
        rw [ho, hargs]
        show (if (opnd W.toFixed A.tab f.env x).toInt < (opnd W.toFixed A.tab f.env y).toInt then Act.val none m else Act.trap .bounds) = _
        rw [ep, eq]
        unfold Point.read
        rw [ite_eq_left (by omega)]
      · rw [ho] at h
        dsimp only at h
        split at h
        · rename_i g0 w0 hk
          rw [Bool.and_eq_true] at h
          obtain ⟨calm, h⟩ := h
          have k := (Bool.or_eq_true _ _ ▸ h).resolve_left fun k => Bool.false_ne_true (says.whole.symm.trans k)
          clear h
          rw [ho, hargs]
          refine act_loose (B := tabOf A sg) lo calm hk ?_
          simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
          rw [ep, eq]
          split at k
          · rename_i c
            obtain rfl := beq_iff_eq.mp c
            cases lo
            exact shifts_ok says k
          · exact swells_ok says lo k
        · cases h
    · cases h
  · cases h

end

end Ir.Late

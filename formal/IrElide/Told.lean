import IrElide.Passed
import IrElide.Sworn
set_option autoImplicit false

namespace Ir.Elide

open Checked (Init Reach)
open Calls (RowOut termWith)

theorem set_split {i : Inst} (h : Inst.plain i = true) (T : Types) (e : Env) (r : List UInt8) :
    i.res = none ∧ e.set i.res (answer T i.ty r) = e ∨ ∃ s w, i.res = some s ∧ e.set i.res (answer T i.ty r) = e.insert s w := by
  cases hr : i.res with
  | none => exact .inl ⟨rfl, rfl⟩
  | some s =>
    simp only [Inst.plain, hr, Option.isNone_some, Bool.false_or, Bool.and_eq_true] at h
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h.1
    exact .inr ⟨s, _, rfl, by rw [ht]; rfl⟩

theorem give_split (e : Env) (d : Option Vid) (st : Bool) (v : Option Val) :
    d = none ∧ give (e.set none none) (dest d st) v = e ∨ ∃ s w, d = some s ∧ give (e.set none none) (dest d st) v = e.insert s w := by
  cases d with
  | none => exact .inl ⟨rfl, rfl⟩
  | some s => cases st <;> exact .inr ⟨s, _, rfl, rfl⟩

def Clear (Z : Starts) (W : World) (A : Module) (c : Sight) : Prop := c.places = [] ∨ Steady Z W A

def Closed (Z : Starts) (W : World) (A : Module) (L : List Oath) : Prop := ∀ o ∈ L, sworn A L o = true ∧ Clear Z W A o.sight

def Fits (A : Module) (f : FnId) (c : Sight) (e : Seen) (g : Nat → Int) : Prop :=
  ∀ (j : Nat) (q : Place) (a : Word) (z : Int), c.places[j]? = some q → e.at A f q = some a → ⟨a, q.ty, z⟩ ∈ e.log → g j = z

structure Orig (A : Module) (f : FnId) (c : Sight) (e : Seen) (env : Env) : Prop where
  roots : ∀ p ∈ c.roots, env[p]? = e.env[p]?
  fields : ∀ a j q w, (a, j) ∈ c.fields → c.places[j]? = some q → env[a]? = some w → e.at A f q = some w.word

structure Seat (Z : Starts) (W : World) (A : Module) (f : Frame) (e : Seen) (p : Nat) : Prop where
  fine : ({ f with pos := p } : Frame).Fine A
  le : ∀ k, A.block? f.fn f.blk = some k → p ≤ k.insts.size
  tracks : ∀ L c x bs, Closed Z W A L → Valid A L f.fn c x bs → ∀ g, Fits A f.fn c e g →
    ∃ args, Tracks c.vows g (progOf (tabOf A c) bs) args f.env f.blk p
  orig : ∀ L c x bs, Valid A L f.fn c x bs → Orig A f.fn c e f.env

structure Grown (e e' : Seen) : Prop where
  env : e'.env = e.env
  log : ∀ r ∈ e.log, r ∈ e'.log

theorem Seen.saw_grown (e : Seen) (l : List Glance) : Grown e (e.saw l) := ⟨rfl, fun _ h => List.mem_append_left _ h⟩

theorem Grown.at {e e' : Seen} (h : Grown e e') (A : Module) (f : FnId) (q : Place) : e'.at A f q = e.at A f q := by
  unfold Seen.at; rw [h.env]

theorem Grown.fits {e e' : Seen} (h : Grown e e') {A : Module} {f : FnId} {c : Sight} {g : Nat → Int} (k : Fits A f c e' g) : Fits A f c e g :=
  fun j q a z h1 h2 h3 => k j q a z h1 (by rw [h.at]; exact h2) (h.log _ h3)

theorem Grown.orig {e e' : Seen} (h : Grown e e') {A : Module} {f : FnId} {c : Sight} {env : Env} (k : Orig A f c e env) : Orig A f c e' env :=
  ⟨fun p hp => by rw [h.env]; exact k.roots p hp, fun a j q w h1 h2 h3 => by rw [h.at]; exact k.fields a j q w h1 h2 h3⟩

theorem Seat.grow {Z : Starts} {W : World} {A : Module} {f : Frame} {e e' : Seen} {p : Nat} (h : Seat Z W A f e p) (k : Grown e e') : Seat Z W A f e' p :=
  ⟨h.fine, h.le, fun L c x bs hL V g hg => h.tracks L c x bs hL V g (k.fits hg), fun L c x bs V => k.orig (h.orig L c x bs V)⟩

theorem fits_some {Z : Starts} {W : World} {A : Module} {s : State} {G : List Seen} (hW : Watched Z W A s G) {k : Nat} {f : Frame} {e : Seen}
    (hf : s.frames[k]? = some f) (he : G[k]? = some e) {L : List Oath} {c : Sight} {x : Array Block} {bs : List Checked.Block}
    (V : Valid A L f.fn c x bs) (hc : Clear Z W A c) : ∃ g, Fits A f.fn c e g := by
  rcases hc with hc | held
  · exact ⟨fun _ => 0, fun j q a z h => by rw [hc] at h; cases h⟩
  · refine ⟨fun j => Classical.epsilon fun z => ∃ q a, c.places[j]? = some q ∧ e.at A f.fn q = some a ∧ ⟨a, q.ty, z⟩ ∈ e.log, fun j q a z h1 h2 h3 => ?_⟩
    obtain ⟨q', a', k1, k2, k3⟩ := Classical.epsilon_spec (p := fun z => ∃ q a, c.places[j]? = some q ∧ e.at A f.fn q = some a ∧ ⟨a, q.ty, z⟩ ∈ e.log) ⟨z, q, a, h1, h2, h3⟩
    rw [h1] at k1; cases k1
    rw [h2] at k2; cases k2
    exact held s G hW k f e hf he q (V.shares q (List.mem_of_getElem? h1)) a h2 _ _ k3 h3

section
variable {A : Module} {L : List Oath} {fn : FnId} {c : Sight} {x : Array Block} {bs : List Checked.Block} {F : Fixed}

theorem Valid.param (V : Valid A L fn c x bs) {i : Nat} {p : Vid} (h : c.roots[i]? = some p) : ∃ q k, A.block? fn 0 = some k ∧ k.params[i]? = some q ∧ q.1 = p ∧
    x[0]? = some k := by
  obtain ⟨k, h1, h2⟩ := V.first
  rw [h2, List.getElem?_map] at h
  obtain ⟨q, h3, h4⟩ := Option.map_eq_some_iff.mp h
  exact ⟨q, k, by simp only [Module.block?, V.body, Option.bind_some, h1], h3, h4, h1⟩

theorem Valid.at_ (V : Valid A L fn c x bs) {e : Seen} {q : Place} {p : Vid} (h : c.roots[q.arg]? = some p) :
    e.at A fn q = some ((e.env.val p).word + BitVec.ofNat 64 q.off) := by
  obtain ⟨r, k, h1, h2, h3, _⟩ := V.param h
  simp only [Seen.at, h1, Option.map_some, Option.bind_some, h2, h3]

theorem Valid.root_def (V : Valid A L fn c x bs) {p : Vid} (h : p ∈ c.roots) : ∃ i, Checked.IsDef bs p (.param 0 i) := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem h
  obtain ⟨q, k, _, h2, rfl, h4⟩ := V.param hi
  obtain ⟨t, _, hB⟩ := V.model.block h4
  exact ⟨i, Checked.lt_of_get hB, by rw [Checked.blockAt_of hB]; show (k.params.map (·.1))[i]? = _; rw [List.getElem?_map, h2]; rfl⟩

theorem inst_def (H : Modelled (tabOf A c) x bs) {b p : Nat} {k : Block} {i : Inst} {r : Vid} (hk : x[b]? = some k) (hi : k.insts[p]? = some i)
    (hr : i.res = some r) : Checked.IsDef bs r (.inst b p) := by
  obtain ⟨t, _, hB⟩ := H.block hk
  refine ⟨Checked.lt_of_get hB, (tabOf A c).inst i, ?_, ?_⟩
  · rw [Checked.blockAt_of hB]; show (k.insts.toList.map _)[p]? = _; rw [List.getElem?_map, Array.getElem?_toList, hi]; rfl
  · unfold Tab.inst; split <;> exact hr

theorem Valid.keeps (V : Valid A L fn c x bs) {b p : Nat} {k : Block} {i : Inst} (hk : x[b]? = some k)
    (hi : k.insts[p]? = some i) {env env' : Env} (made : i.res = none ∧ env' = env ∨ ∃ r w, i.res = some r ∧ env' = env.insert r w) {q : Vid} (hq : q ∈ c.roots) :
    env'[q]? = env[q]? := by
  rcases made with ⟨_, rfl⟩ | ⟨r, w, h1, rfl⟩
  · rfl
  · obtain ⟨n, hn⟩ := V.root_def hq
    have : r ≠ q := by
      rintro rfl
      have := V.model.wf.uniqueDef _ _ _ hn (inst_def V.model hk hi h1)
      cases this
    rw [Env.get_insert, ite_eq_right this]

theorem Orig.inst {e : Seen} {env env' : Env} (O : Orig A fn c e env) (V : Valid A L fn c x bs) {b p : Nat} {k : Block} {i : Inst} (hk : x[b]? = some k)
    (hi : k.insts[p]? = some i) (made : Made F A.tab i env env') (bound : ∀ o ∈ i.args, ∀ v ∈ o.uses, (env[v]?).isSome) : Orig A fn c e env' := by
  have mem : i ∈ k.insts.toList := by rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hi
  have plain := V.model.plain _ _ hk i mem
  refine ⟨fun q hq => ?_, fun a j g w h1 h2 h3 => ?_⟩
  · rw [V.keeps hk hi (made.kept plain) hq]; exact O.roots q hq
  · by_cases hr : i.res = some a
    · obtain ⟨_, g', h4, h5⟩ := V.fields a j h1
      rw [h2] at h4; cases h4
      have ok := (h5 b k hk).2 i mem hr
      unfold fieldAt at ok
      split at ok
      case h_2 => cases ok
      rename_i n q e1 e2
      simp only [Bool.and_eq_true, beq_iff_eq] at ok
      obtain ⟨k1, k2⟩ := ok
      have does : ∀ m fill, act F A.tab m fill i.op i.ty i.tys (i.args.map (opnd F A.tab env)) =
          .val (some (.addr ((env.val q).word + BitVec.ofNat 64 g.off))) m := by
        intro m fill
        rw [e1, e2, ← k2]; rfl
      have qi : (env[q]?).isSome := bound (.val q) (by rw [e2]; simp) q (by simp [Opnd.uses])
      have hw : w = .addr ((env.val q).word + BitVec.ofNat 64 g.off) := by
        generalize he : env' = env₁ at made h3
        cases made with
        | val h =>
          rw [does] at h; cases h
          rw [hr] at h3
          have h3 : (env.insert a (Val.addr ((env.val q).word + BitVec.ofNat 64 g.off)))[a]? = some w := h3
          rw [Env.get_insert] at h3; simpa using h3.symm
        | «open» h n1 _ _ _ => rw [does] at h; exact absurd h.symm (n1 _ _)
        | slot h _ => rw [e1] at h; cases h
      rw [hw, V.at_ k1]
      have mq : q ∈ c.roots := List.mem_of_getElem? k1
      have := O.roots q mq
      show some ((e.env.val q).word + _) = some ((env.val q).word + _)
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp qi
      rw [val_get hu, val_get (this.symm.trans hu)]
    · refine O.fields a j g w h1 h2 ?_
      rcases made.kept plain with ⟨_, rfl⟩ | ⟨r, w', h4, rfl⟩
      · exact h3
      · rw [Env.get_insert, ite_eq_right (by rintro rfl; exact hr h4)] at h3; exact h3


theorem termWith_congr {xs ys : List Checked.Val} {v : Option Checked.Val} {k i : Nat}
    (h : (k = Checked.TM_PARAM ∨ k = Checked.TM_LENPARAM) → xs[i]? = ys[i]?) : termWith xs v k i = termWith ys v k i := by
  unfold termWith Calls.termOn
  split
  · rfl
  split
  · rfl
  split
  · rename_i h1; rw [h (.inl h1)]
  split
  · rename_i h1; rw [h (.inr h1)]
  · rfl

theorem RowOut.swap {xs ys : List Checked.Val} {v : Option Checked.Val} {r : Checked.SumRow}
    (ha : (r.ak = Checked.TM_PARAM ∨ r.ak = Checked.TM_LENPARAM) → xs[r.ai]? = ys[r.ai]?)
    (hb : (r.bk = Checked.TM_PARAM ∨ r.bk = Checked.TM_LENPARAM) → xs[r.bi]? = ys[r.bi]?) (h : RowOut xs v r) : RowOut ys v r := by
  unfold RowOut at h ⊢
  rw [← termWith_congr ha, ← termWith_congr hb]; exact h

theorem inside_lt {n : Nat} {r : Checked.SumRow} (h : inside n r = true) :
    ((r.ak = Checked.TM_PARAM ∨ r.ak = Checked.TM_LENPARAM) → r.ai < n) ∧ ((r.bk = Checked.TM_PARAM ∨ r.bk = Checked.TM_LENPARAM) → r.bi < n) := by
  simp only [inside, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  constructor
  · rintro (e | e) <;> simpa [e, Checked.TM_ZERO, Checked.TM_PARAM, Checked.TM_LENPARAM, Checked.TM_RESULT, Checked.TM_LENRESULT] using h.1
  · rintro (e | e) <;> simpa [e, Checked.TM_ZERO, Checked.TM_PARAM, Checked.TM_LENPARAM, Checked.TM_RESULT, Checked.TM_LENRESULT] using h.2

theorem mentions_of {r : Checked.SumRow} : ((r.ak = Checked.TM_PARAM ∨ r.ak = Checked.TM_LENPARAM) → mentions r r.ai = true) ∧
    ((r.bk = Checked.TM_PARAM ∨ r.bk = Checked.TM_LENPARAM) → mentions r r.bi = true) := by
  constructor <;> rintro (e | e) <;> simp [mentions, e]

theorem paid_other {g : Nat → Int} {env env' : Env} {i : Inst} (h1 : ∀ q, i.op ≠ .call q) (h2 : i.op ≠ .load) : Paid (tabOf A c) bs g env env' i := by
  intro n os σ hm
  rcases model_call_op hm with ⟨q, h, _⟩ | ⟨a, h, _⟩
  · exact absurd h (h1 q)
  · exact absurd h h2

theorem paid_load {g : Nat → Int} {e : Seen} {env env' : Env} {i : Inst} (V : Valid A L fn c x bs) (O : Orig A fn c e env) (hop : i.op = .load)
    (new : ∀ r, i.res = some r → ∃ w t, env'[r]? = some w ∧ i.ty = some t ∧ Checked.ValOk ((tabOf A c).mod bs) (cls A.tab.types t) (absV w))
    (hg : Fits A fn c (e.saw (glance F A i env env')) g) : Paid (tabOf A c) bs g env env' i := by
  intro n os σ hm hl ht bound
  rcases model_call_op hm with ⟨q, h, _⟩ | ⟨a, _, h2, h3, h4⟩
  · rw [hop] at h; cases h
  obtain ⟨j, q, h5, h6, h7, h8⟩ := loading_ok h4
  cases h5
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp h3
  obtain ⟨w, t, w1, w2, w3⟩ := new r hr
  rw [h8] at w2; cases w2
  have sh := V.shares q (List.mem_of_getElem? h7)
  have lt : cls A.tab.types q.ty < 8 := by
    unfold shares at sh
    split at sh
    · split at sh
      · split at sh
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at sh; exact sh.1.2
        · cases sh
      · cases sh
    · cases sh
  obtain ⟨s, k, h9⟩ := lt8_int (M := (tabOf A c).mod bs) rfl lt
  obtain ⟨z, z1, _⟩ := ValOk.int h9 w3
  cases absV_int z1
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (bound (.val a) (by rw [h2]; simp) a (by simp [Opnd.uses]))
  have val : g j = z := by
    refine hg j q u.word z h7 (O.fields a j q u h6 h7 hu) (List.mem_append_right _ ?_)
    simp only [glance, hop, h8, hr, h2, w1, List.mem_singleton]
    congr 1
    show _ = (env.val a).word
    rw [val_get hu]
  refine ⟨[], some (.int z), rfl, ⟨fun j' s e hs => ?_, fun j' e => ?_⟩, fun r' hr' => ?_⟩
  · have := lt_of_some hs; omega
  · have : j' = j := by
      have : (tabOf A c).vows.length + 1 + j = (tabOf A c).vows.length + 1 + j' := e
      omega
    subst this; rw [val]
  · rw [hr] at hr'; cases hr'; exact ⟨_, w1, rfl⟩

theorem backed_ok {s : Vow} (h : backed A L s = true) : (∀ k ∈ s.ks, sure A s.fn k = true) ∧ (∀ r ∈ s.rows, ∃ o ∈ L, o.fn = s.fn ∧ r ∈ o.rows) ∧
    ∀ g, s.gets = some g → ∃ o ∈ L, o.fn = s.fn ∧ o.gets = some g := by
  simp only [backed, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  refine ⟨h.1.1, h.1.2, fun g hg => ?_⟩
  have := h.2
  rw [hg] at this
  simpa only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] using this

theorem paid_call {g : Nat → Int} {env env' : Env} {i : Inst} {q : FnId} {o : Option Checked.Val} (V : Valid A L fn c x bs) (hop : i.op = .call q)
    (h1 : Inst.fresh i = true → ∀ k, sure A q k = true → ∀ v, (i.args.map (opnd F A.tab env))[k]? = some v → v.isTrue = true)
    (h2 : ∀ w ∈ L, w.fn = q → ∀ r ∈ w.rows, RowOut ((i.args.map (opnd F A.tab env)).map absV) o r)
    (h3 : ∀ w ∈ L, w.fn = q → ∀ pl, w.gets = some pl → ∀ p n j, i.args[pl.arg]? = some (.val p) → c.roots[n]? = some p →
      c.places[j]? = some { pl with arg := n } → o = some (.int (g j)))
    (h4 : ∀ r, i.res = some r → ∃ w, env'[r]? = some w ∧ o = some (absV w)) : Paid (tabOf A c) bs g env env' i := by
  intro n os σ hm hl ht bound
  rcases model_call_op hm with ⟨q', h, fresh, h5⟩ | ⟨a, h, _⟩
  case inr => rw [hop] at h; cases h
  rw [hop] at h; cases h
  unfold Tab.calling at h5
  split at h5
  · rename_i j hj
    cases h5
    obtain ⟨s, pl, s1, s2, s3, p, n', p1, p2, p3⟩ := getOf_ok hj
    obtain ⟨w, w1, w2, w3⟩ := (backed_ok (V.vows s s1)).2.2 pl s3
    have := h3 w w1 (w2.trans s2) pl w3 p n' j p1 p2 p3
    refine ⟨[], o, rfl, ⟨fun j' s e hs => ?_, fun j' e => ?_⟩, h4⟩
    · have := lt_of_some hs; omega
    · have : j' = j := by omega
      subst this; assumption
  · obtain ⟨n', os', s, ys, _, e2, e3, R⟩ := callOf_ok (F := F) (M := (tabOf A c).mod bs) hl ht h5 bound
    cases e2
    obtain ⟨j, rfl, hs⟩ := R.row
    obtain ⟨b1, b2, _⟩ := backed_ok (V.vows s (List.mem_of_getElem? hs))
    rw [R.fn] at b1 b2
    refine ⟨ys, o, e3, ⟨fun j' s' e hs' => ?_, fun j' e => ?_⟩, h4⟩
    · have : j' = j := by omega
      subst this
      rw [hs] at hs'; cases hs'
      refine ⟨fun k hk => ?_, fun r hr => ?_⟩
      · obtain ⟨v, v1, v2⟩ := R.bools k hk
        have want : s.wants k = true := by simp [Vow.wants, hk]
        obtain ⟨u, u1, _, u3⟩ := name_ok hl ht (bound _ (List.mem_of_getElem? v1) v (by simp [Opnd.uses]))
        rw [v2] at u3
        obtain ⟨b, u4⟩ := ValOk.bool (M := (tabOf A c).mod bs) rfl u3
        have get : (i.args.map (opnd F A.tab env))[k]? = some u := by
          rw [List.getElem?_map, v1]; show some (env.val v) = _; rw [u1]
        have yes := h1 fresh k (b1 k hk) u get
        rw [R.args k want]
        show ((i.args.map (opnd F A.tab env))[k]?).map absV = _
        rw [get, Option.map_some, u4]
        cases absV_bool u4
        simpa [Val.isTrue] using yes
      · obtain ⟨w, w1, w2, w3⟩ := b2 r hr
        have want : ∀ k, mentions r k = true → ys[k]? = ((i.args.map (opnd F A.tab env)).map absV)[k]? := by
          intro k hk
          exact (R.args k (by simp only [Vow.wants, Bool.or_eq_true, List.any_eq_true]; exact .inr ⟨r, hr, hk⟩)).trans List.getElem?_map.symm
        exact RowOut.swap (fun h => (want _ (mentions_of.1 h)).symm) (fun h => (want _ (mentions_of.2 h)).symm) (h2 w w1 w2 r w3)
    · have := lt_of_some hs
      have : j + 1 = (tabOf A c).vows.length + 1 + j' := e
      omega

end

end Ir.Elide

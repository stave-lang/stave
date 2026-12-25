import IrElide.Model
import IrKit.Sound
import Checked.FastOk
import IrElide.Verify
set_option autoImplicit false

namespace Ir.Elide

open Checked (instSem evalO evalArgs ValOk BindOk Reach Init Prog)

theorem act_quiet {F : Fixed} {B : Tables} {m m' : Mem} {fill : Raw} {op : Op} {ty : Option Ty} {tys : List (Option Ty)}
    {as : List Val} (h : act F B m fill op ty tys as = .val none m') : Op.quiet op = true := by
  unfold act at h
  dsimp only at h
  split at h
  · unfold Fixed.lanes at h
    dsimp only at h
    generalize (if op.mayTrap = true then F.trap op _ as else none) = x at h
    cases x <;> cases h
  · cases op
    case store | storeStream | checkBounds | cpuInit | setThreadBlock | copyBytes | fillBytes | fenceStream | prefetch => rfl
    case vecMem o _ =>
      dsimp only at h
      unfold vecMem at h
      cases o <;> first | rfl | skip
      all_goals
        exfalso
        simp only [VecMem.loads, ite_true] at h
        split at h
        · cases h
        · unfold runLoad at h
          repeat' split at h
          all_goals cases h
    all_goals
      exfalso
      dsimp only at h
      first | (cases h; done) | skip
      try unfold loadAt at h
      repeat' split at h
      all_goals cases h

theorem lookup_mem {α : Type} {l : List (Nat × α)} {r : Nat} {t : α} (h : (r, t) ∈ l) : ∃ u, l.lookup r = some u ∧ (r, u) ∈ l := by
  induction l with
  | nil => cases h
  | cons p l ih =>
    obtain ⟨q, w⟩ := p
    by_cases e : r = q
    · subst e; exact ⟨w, by simp [List.lookup], by simp⟩
    · have : (r, t) ∈ l := by simpa [e] using h
      obtain ⟨u, h1, h2⟩ := ih this
      exact ⟨u, by rw [List.lookup_cons, beq_eq_false_iff_ne.mpr e]; exact h1, List.mem_cons_of_mem _ h2⟩

def progOf (T : Tab) (bs : List Checked.Block) : Prog := ⟨T.mod bs, T.fn bs, bs⟩

theorem dummies (T : Tab) (bs : List Checked.Block) {n : Nat} (h0 : 0 < n) (h : n ≤ T.vows.length + T.places.length) :
    ∃ g, (T.mod bs).fns[n]? = some g ∧ g.known.contractFailed = false := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  exact ⟨⟨[], none, [], [], none, .none⟩, by
    simp only [Tab.mod, List.getElem?_cons_succ, List.getElem?_replicate]; rw [ite_eq_left (by omega)], rfl⟩

theorem place_lt {T : Tab} {as : List Opnd} {g : Place} {j : Nat} (h : T.placeOf as g = some j) :
    ∃ p i, as[g.arg]? = some (.val p) ∧ T.roots[i]? = some p ∧ T.places[j]? = some { g with arg := i } := by
  unfold Tab.placeOf at h
  split at h
  · rename_i p hp
    obtain ⟨i, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨i1, i2, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h1
    obtain ⟨j1, j2, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h2
    exact ⟨p, i, hp, by rw [List.getElem?_eq_getElem i1, eq_of_beq i2], by rw [List.getElem?_eq_getElem j1, eq_of_beq j2]⟩
  · cases h

theorem getOf_ok {T : Tab} {q : FnId} {as : List Opnd} {j : Nat} (h : T.getOf q as = some j) : ∃ s g, s ∈ T.vows ∧ s.fn = q ∧ s.gets = some g ∧
    ∃ p i, as[g.arg]? = some (.val p) ∧ T.roots[i]? = some p ∧ T.places[j]? = some { g with arg := i } := by
  obtain ⟨s, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
  have := List.find?_some h1
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  exact ⟨s, g, List.mem_of_find?_eq_some h1, this.1, h3, place_lt h4⟩

theorem loading_ok {T : Tab} {t : Option Ty} {a : Vid} {as : List Checked.Opnd} (h : T.loading t a = some (.call, as)) : ∃ j g, as = [.func (T.vows.length + 1 + j)] ∧
    (a, j) ∈ T.fields ∧ T.places[j]? = some g ∧ t = some g.ty := by
  unfold Tab.loading at h
  split at h
  · rename_i j hj
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      cases hg : T.places[j]? with
      | none => rw [hg] at hc; rw [hc.2] at hc; cases hc.1
      | some g =>
        refine ⟨j, g, rfl, ?_, hg, by rw [hc.2, hg]; rfl⟩
        generalize T.fields = l at hj
        induction l with
        | nil => cases hj
        | cons p l ih =>
          obtain ⟨b, i⟩ := p
          rw [List.lookup_cons] at hj
          split at hj
          · rename_i e; cases hj; rw [eq_of_beq e]; simp
          · exact List.mem_cons_of_mem _ (ih hj)
    · cases h
  · cases h

theorem lt_of_some {α : Type} {l : List α} {j : Nat} {a : α} (h : l[j]? = some a) : j < l.length := (List.getElem?_eq_some_iff.mp h).1

theorem callOf_func {T : Tab} {q : FnId} {as : List Opnd} {op : Checked.Op} {os : List Checked.Opnd} (h : T.callOf q as = some (op, os)) :
    ∃ n os', os = .func n :: os' ∧ 0 < n ∧ n ≤ T.vows.length := by
  unfold Tab.callOf at h
  split at h
  · cases h
  · rename_i j hj
    obtain ⟨hj1, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
    dsimp only at h
    split at h
    · obtain ⟨os', _, h⟩ := Option.map_eq_some_iff.mp h
      cases h
      exact ⟨j + 1, os', rfl, by omega, by omega⟩
    · cases h

theorem model_func {T : Tab} {i : Inst} {as : List Checked.Opnd} (h : T.model i = some (.call, as)) :
    ∃ n os, as = .func n :: os ∧ 0 < n ∧ n ≤ T.vows.length + T.places.length := by
  rcases model_call_op h with ⟨q, _, _, h⟩ | ⟨a, _, _, _, h⟩
  · unfold Tab.calling at h
    split at h
    · rename_i j hj
      cases h
      obtain ⟨_, _, _, _, _, _, _, _, _, hp⟩ := getOf_ok hj
      have := lt_of_some hp
      exact ⟨_, [], rfl, by omega, by omega⟩
    · obtain ⟨n, os, h1, h2, h3⟩ := callOf_func h
      exact ⟨n, os, h1, h2, by omega⟩
  · obtain ⟨j, g, rfl, _, hp, _⟩ := loading_ok h
    have := lt_of_some hp
    exact ⟨_, [], rfl, by omega, by omega⟩

structure Modelled (T : Tab) (x : Array Block) (bs : List Checked.Block) : Prop where
  body : T.body x = some bs
  types : T.typesOk x = true
  plain : ∀ (b : Nat) (k : Block), x[b]? = some k → ∀ i ∈ k.insts.toList, Inst.plain i = true
  wf : Checked.WF bs

theorem Modelled.block {T : Tab} {x : Array Block} {bs : List Checked.Block} (H : Modelled T x bs) {b : Nat} {k : Block} (hk : x[b]? = some k) :
    ∃ t, T.term x k.term = some t ∧ bs[b]? = some ⟨k.params.map (·.1), k.insts.toList.map T.inst, t⟩ := by
  obtain ⟨_, h⟩ := mapM_get (show x.toList.mapM (T.block x) = some bs from H.body)
  obtain ⟨c, h1, h2⟩ := h b k (by rw [Array.getElem?_toList]; exact hk)
  obtain ⟨t, h3, rfl⟩ := Option.map_eq_some_iff.mp h2
  exact ⟨t, h3, h1⟩

theorem Modelled.has {T : Tab} {x : Array Block} {bs : List Checked.Block} (H : Modelled T x bs) {b : Nat} {k : Block} (hk : x[b]? = some k)
    {r : Vid} {t : Ty} (h : (r, t) ∈ k.defs) : (T.fn bs).valTy[r]? = some (cls T.B.types t) := by
  have := (Array.all_eq_true_iff_forall_mem.mp H.types) k (Array.mem_of_getElem? hk)
  have := List.all_eq_true.mp this _ h
  show T.vt.toList[r]? = _
  rw [Array.getElem?_toList]
  exact eq_of_beq this

theorem def_param {k : Block} {p : Vid × Ty} (h : p ∈ k.params) : p ∈ k.defs := List.mem_append_left _ h

theorem def_inst {k : Block} {i : Inst} {r : Vid} {t : Ty} (h : i ∈ k.insts.toList) (h1 : i.res = some r) (h2 : i.ty = some t) :
    (r, t) ∈ k.defs := List.mem_append_right _ (List.mem_filterMap.mpr ⟨i, h, by simp [h1, h2]⟩)

section
variable {A : Module} {T : Tab} {x : Array Block} {bs : List Checked.Block} {f : Frame} {k : Block} {F : Fixed}

theorem Modelled.bindOk (H : Modelled T x bs) (hT : T.B = A.tab) (hx : A.body? f.fn = some x) (fine : f.Fine A) {b : Nat}
    (hk : x[b]? = some k) {r : Vid} {t : Ty} (h : (r, t) ∈ k.defs) {w : Val} (hw : f.env[r]? = some w) :
    BindOk (progOf T bs) r (absV w) := by
  have mem : (r, t) ∈ x.toList.flatMap Block.defs :=
    List.mem_flatMap.mpr ⟨k, by rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hk, h⟩
  obtain ⟨u, h1, h2⟩ := lookup_mem mem
  obtain ⟨k', h3, h4⟩ := List.mem_flatMap.mp h2
  obtain ⟨b', h5⟩ := List.getElem?_of_mem h3
  rw [Array.getElem?_toList] at h5
  have ok := fine.typed r w u hw (by simp only [Module.tyOf, hx, Option.bind_some]; exact h1)
  exact ⟨_, H.has h5 h4, cls_ok (M := (progOf T bs).M) rfl (by rw [hT]; exact ok)⟩

def Tracks (S : List Vow) (g : Nat → Int) (P : Prog) (args : List Checked.Val) (e : Env) (b p : Nat) : Prop :=
  ∃ σ0 σ, Init P args σ0 ∧ Reach P (rel S g) σ0 (.run b p σ) ∧ Like e σ

def Paid (T : Tab) (bs : List Checked.Block) (g : Nat → Int) (e e' : Env) (i : Inst) : Prop :=
  ∀ (n : Nat) (os : List Checked.Opnd) (σ : Checked.Env), T.model i = some (.call, .func n :: os) → Like e σ → Checked.Typed (progOf T bs) σ →
    (∀ o ∈ i.args, ∀ v ∈ o.uses, (e[v]?).isSome) →
    ∃ ys o, evalArgs (T.fn bs) σ os = some ys ∧ rel T.vows g n ys o ∧ ∀ r, i.res = some r → ∃ w, e'[r]? = some w ∧ o = some (absV w)

theorem Like.insert {e : Env} {σ : Checked.Env} (h : Like e σ) (r : Vid) (w : Val) : Like (e.insert r w) (Checked.upd σ r (some (absV w))) := by
  intro v
  rw [Env.get_insert]
  unfold Checked.upd
  by_cases hv : r = v
  · subst hv; simp
  · rw [ite_eq_right hv, ite_eq_right (Ne.symm hv)]; exact h v

inductive Made (F : Fixed) (B : Tables) (i : Inst) (e : Env) : Env → Prop
  | val {m fill v m'} : act F B m fill i.op i.ty i.tys (i.args.map (opnd F B e)) = .val v m' → Made F B i e (e.set i.res v)
  | open {m fill a e'} : act F B m fill i.op i.ty i.tys (i.args.map (opnd F B e)) = a → (∀ v m, a ≠ .val v m) → (∀ q, a ≠ .trap q) →
      (∀ w, a ≠ .wrong w) → (i.res = none ∧ e' = e ∨ ∃ r w, i.res = some r ∧ e' = e.insert r w) → Made F B i e e'
  | slot {e'} : i.op = .slot → (i.res = none ∧ e' = e ∨ ∃ r w, i.res = some r ∧ e' = e.insert r w) → Made F B i e e'

theorem Made.kept {B : Tables} {i : Inst} {e e' : Env} (h : Made F B i e e') (hp : Inst.plain i = true) :
    i.res = none ∧ e' = e ∨ ∃ r w, i.res = some r ∧ e' = e.insert r w := by
  cases h with
  | val h =>
    rename_i v _
    cases hr : i.res with
    | none => exact .inl ⟨rfl, rfl⟩
    | some r =>
      cases v with
      | some v => exact .inr ⟨r, v, rfl, rfl⟩
      | none =>
        have := act_quiet h
        simp [Inst.plain, hr, this] at hp
  | «open» _ _ _ _ h => exact h
  | slot _ h => exact h

theorem model_slot {i : Inst} (h : i.op = .slot) : T.model i = none := by
  unfold Tab.model
  dsimp only
  split
  · rfl
  · split <;> first | rfl | (rename_i e _; rw [h] at e; cases e) | (rename_i e; rw [h] at e; cases e)

theorem Tracks.inst {g : Nat → Int} {args : List Checked.Val} (H : Modelled T x bs) (hT : T.B = A.tab) (hx : A.body? f.fn = some x) (hk : x[f.blk]? = some k) {i : Inst}
    (hi : k.insts[f.pos]? = some i) (fine : f.Fine A) (tr : Tracks T.vows g (progOf T bs) args f.env f.blk f.pos) {f' : Frame}
    (hg : f'.Fine A) (hf : f'.fn = f.fn) (made : Made F A.tab i f.env f'.env) (paid : Paid T bs g f.env f'.env i) :
    Tracks T.vows g (progOf T bs) args f'.env f.blk (f.pos + 1) := by
  obtain ⟨σ0, σ, h1, h2, h3⟩ := tr
  obtain ⟨t, _, hB⟩ := H.block hk
  have mem : i ∈ k.insts.toList := by rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hi
  have hI : (k.insts.toList.map T.inst)[f.pos]? = some (T.inst i) := by
    rw [List.getElem?_map, Array.getElem?_toList, hi]; rfl
  have hp := H.plain _ _ hk i mem
  have bound : ∀ o ∈ i.args, ∀ v ∈ o.uses, (f.env[v]?).isSome := by
    intro o ho v hv
    refine fine.bound k v (by simp only [Module.block?, hx, Option.bind_some]; exact hk) ?_
    simp only [Block.usesAt, hi]
    exact List.mem_flatMap.mpr ⟨o, ho, hv⟩
  have ht := (Checked.inv_reach H.wf h1 h2).typed
  have hr : ∀ r, i.res = some r → ∃ t, i.ty = some t ∧ (r, t) ∈ k.defs := by
    intro r hr
    simp only [Inst.plain, hr, Option.isNone_some, Bool.false_or, Bool.and_eq_true] at hp
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hp.1
    exact ⟨t, ht, def_inst mem hr ht⟩
  have key : ∃ ys, evalArgs (T.fn bs) σ (T.inst i).args = some ys ∧ (T.inst i).res = i.res ∧
      (instSem (T.mod bs) (T.fn bs) (T.inst i) ys = .any ∨
        (i.res = none ∧ instSem (T.mod bs) (T.fn bs) (T.inst i) ys = .unit) ∨
        (∃ r w, i.res = some r ∧ f'.env = f.env.insert r w ∧ instSem (T.mod bs) (T.fn bs) (T.inst i) ys = .val (absV w)) ∨
        ∃ n rest o, instSem (T.mod bs) (T.fn bs) (T.inst i) ys = .call n rest ∧ rel T.vows g n rest o ∧
          ∀ r, i.res = some r → ∃ w, f'.env[r]? = some w ∧ o = some (absV w)) := by
    cases hm : T.model i with
    | none =>
      refine ⟨[], ?_, ?_, .inl ?_⟩ <;> simp [Tab.inst, hm, evalArgs, instSem]
    | some p =>
      obtain ⟨op, as⟩ := p
      have e : T.inst i = ⟨op, as, i.res, none⟩ := by simp [Tab.inst, hm]
      by_cases hop : op = .call
      · subst hop
        obtain ⟨n, os, rfl, n1, n2⟩ := model_func hm
        obtain ⟨ys, o, y1, y2, y3⟩ := paid n os σ hm h3 ht bound
        obtain ⟨d, d1, d2⟩ := dummies T bs n1 n2
        rw [e]
        refine ⟨.fn n :: ys, ?_, rfl, .inr (.inr (.inr ⟨n, ys, o, ?_, y2, y3⟩))⟩
        · unfold evalArgs at y1 ⊢; simp only [List.mapM_cons, y1, evalO]; rfl
        · simp [instSem, d1, d2]
      obtain ⟨ys, h4, h5⟩ := model_sem (F := F) (M := T.mod bs) rfl h3 ht hm hop bound (fun r h => by
        obtain ⟨t, e1, e2⟩ := hr r h
        rw [H.has hk e2, e1]; rfl)
      rw [hT] at h5
      rw [e]
      refine ⟨ys, h4, rfl, ?_⟩
      generalize he : f'.env = e' at made
      cases made with
      | val h =>
        rename_i m fill v m'
        have := h5 m fill
        rw [h] at this
        cases v with
        | none =>
          obtain ⟨a1, a2 | a2⟩ := this
          · exact .inr (.inl ⟨a1, a2⟩)
          · exact .inl a2
        | some v =>
          obtain ⟨a1, a2 | a2⟩ := this
          · obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp a1
            simp only at hr
            exact .inr (.inr (.inl ⟨r, v, hr, by rw [hr]; rfl, a2⟩))
          · exact .inl a2
      | «open» h n1 n2 n3 _ =>
        rename_i m fill a _
        have := h5 m fill
        rw [h] at this
        cases a with
        | val v m => exact absurd rfl (n1 v m)
        | trap q => exact absurd rfl (n2 q)
        | wrong w => exact absurd rfl (n3 w)
        | call => exact absurd this id
        | ask => exact absurd this id
      | slot h _ => rw [model_slot h] at hm; cases hm
  obtain ⟨ys, k1, k2, k3⟩ := key
  have go : ∀ {s'}, Checked.IStep (progOf T bs) (rel T.vows g) f.blk f.pos σ (T.inst i) ys s' → Reach (progOf T bs) (rel T.vows g) σ0 s' :=
    fun h => .step h2 (.inst (P := progOf T bs) hB hI k1 h)
  rcases made.kept hp with ⟨r1, r2⟩ | ⟨r, w, r1, r2⟩
  · have r3 : (T.inst i).res = none := k2.trans r1
    rw [r2]
    refine ⟨σ0, σ, h1, ?_, h3⟩
    rcases k3 with k3 | ⟨_, k3⟩ | ⟨r, w, e, _⟩ | ⟨n, rest, o, k3, k4, _⟩
    · exact go (.anyUnit k3 r3)
    · exact go (.unit k3 r3)
    · rw [r1] at e; cases e
    · exact go (.callUnit k3 k4 r3)
  · have r3 : (T.inst i).res = some r := k2.trans r1
    have hw : f'.env[r]? = some w := by rw [r2, Env.get_insert]; simp
    obtain ⟨t, _, e2⟩ := hr r r1
    have ok := H.bindOk hT (hf ▸ hx) hg hk e2 hw
    rcases k3 with k3 | ⟨e, _⟩ | ⟨r', w', e, e', k3⟩ | ⟨n, rest, o, k3, k4, k5⟩
    · rw [r2]; exact ⟨σ0, _, h1, go (.anyVal k3 r3 ok), h3.insert r w⟩
    · rw [r1] at e; cases e
    · rw [r1] at e; cases e
      have : w = w' := by rw [e', Env.get_insert] at hw; simpa using hw.symm
      subst this
      rw [r2]; exact ⟨σ0, _, h1, go (.val k3 r3 ok), h3.insert r w⟩
    · obtain ⟨w', k6, rfl⟩ := k5 r r1
      rw [hw] at k6; cases k6
      rw [r2]; exact ⟨σ0, _, h1, go (.callVal k3 k4 r3 ok), h3.insert r w⟩

theorem bind_cons (p : Vid × Ty) (ps : List (Vid × Ty)) (v : Val) (vs : List Val) (e : Env) :
    bind (p :: ps) (v :: vs) e = bind ps vs (e.insert p.1 v) := rfl

theorem bind_like : ∀ (ps : List (Vid × Ty)) (vs : List Val) {e : Env} {σ : Checked.Env}, Like e σ →
    Like (bind ps vs e) (Checked.bindAll (ps.map (·.1)) (vs.map absV) σ)
  | [], vs, e, σ, h => by cases vs <;> exact h
  | p :: ps, [], e, σ, h => h
  | p :: ps, v :: vs, e, σ, h => by
    rw [bind_cons]
    exact bind_like ps vs (h.insert p.1 v)

theorem bind_take : ∀ (ps : List (Vid × Ty)) (vs : List Val) (e : Env), bind ps vs e = bind ps (vs.take ps.length) e
  | [], vs, e => by cases vs <;> rfl
  | p :: ps, [], e => rfl
  | p :: ps, v :: vs, e => by rw [List.length_cons, List.take_succ_cons, bind_cons, bind_cons]; exact bind_take ps vs _

theorem bind_notin : ∀ (ps : List (Vid × Ty)) (vs : List Val) (e : Env) {r : Vid}, r ∉ ps.map (·.1) → (bind ps vs e)[r]? = e[r]?
  | [], vs, e, r, _ => by cases vs <;> rfl
  | p :: ps, [], e, r, _ => rfl
  | p :: ps, v :: vs, e, r, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [bind_cons, bind_notin ps vs _ h.2, Env.get_insert, ite_eq_right (Ne.symm h.1)]

theorem bind_get : ∀ (ps : List (Vid × Ty)) (vs : List Val) (e : Env) {i : Nat} {p : Vid × Ty} {v : Val}, (ps.map (·.1)).Nodup →
    ps[i]? = some p → vs[i]? = some v → (bind ps vs e)[p.1]? = some v
  | [], _, _, _, _, _, _, h, _ => by simp at h
  | p :: ps, [], _, _, _, _, _, _, h => by simp at h
  | p :: ps, v :: vs, e, 0, q, w, hn, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1; subst h2
    rw [bind_cons, bind_notin ps vs _ (List.nodup_cons.mp hn).1, Env.get_insert]; simp
  | p :: ps, v :: vs, e, i + 1, q, w, hn, h1, h2 => by
    rw [bind_cons]
    exact bind_get ps vs _ (List.nodup_cons.mp hn).2 (by simpa using h1) (by simpa using h2)

theorem Modelled.nodup (H : Modelled T x bs) {b : Nat} (hk : x[b]? = some k) : (k.params.map (·.1)).Nodup := by
  obtain ⟨t, _, hB⟩ := H.block hk
  have hb : b < bs.length := Checked.lt_of_get hB
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj hij e
  have d : ∀ l (hl : l < (k.params.map (·.1)).length), Checked.IsDef bs (k.params.map (·.1))[l] (.param b l) := fun l hl =>
    ⟨hb, by rw [Checked.blockAt_of hB]; exact List.getElem?_eq_getElem hl⟩
  have := H.wf.uniqueDef _ _ _ (d i hi) (e ▸ d j hj)
  cases this
  omega

theorem Modelled.paramsOk (H : Modelled T x bs) (hT : T.B = A.tab) (hx : A.body? f.fn = some x) (fine : f.Fine A) {b : Nat}
    (hk : x[b]? = some k) {vs : List Val} {e : Env} (he : f.env = bind k.params vs e) (hl : vs.length = k.params.length) :
    Checked.ParamsOk (progOf T bs) (k.params.map (·.1)) (vs.map absV) := by
  refine ⟨by simp [hl], fun i p x h1 h2 => ?_⟩
  rw [List.getElem?_map] at h1 h2
  obtain ⟨q, h3, rfl⟩ := Option.map_eq_some_iff.mp h1
  obtain ⟨v, h4, rfl⟩ := Option.map_eq_some_iff.mp h2
  exact H.bindOk hT hx fine hk (def_param (p := q) (List.mem_of_getElem? h3)) (by rw [he]; exact bind_get _ _ _ (H.nodup hk) h3 h4)

theorem Modelled.enter {g : Nat → Int} (H : Modelled T x bs) (hT : T.B = A.tab) (hx : A.body? f.fn = some x) (fine : f.Fine A)
    (hk : x[0]? = some k) {vs : List Val} (he : f.env = bind k.params vs ∅) (hl : k.params.length ≤ vs.length) :
    Tracks T.vows g (progOf T bs) ((vs.take k.params.length).map absV) f.env 0 0 := by
  obtain ⟨t, _, hB⟩ := H.block hk
  rw [bind_take] at he
  have hp := H.paramsOk hT hx fine hk he (by simp [hl])
  refine ⟨_, _, ⟨_, hB, hp, fun i p x _ _ t _ h => ?_, rfl⟩, .init, ?_⟩
  · unfold Checked.FrozenRef at h
    exfalso
    revert h
    show (match rows[t]? with | some r => _ | none => False) → False
    split
    · rename_i r hr
      rintro ⟨h, _⟩
      have : ∀ r ∈ rows, r.tag ≠ Checked.TK_REF := by decide
      exact this r (List.mem_of_getElem? hr) h
    · exact id
  · rw [he]
    exact bind_like _ _ fun v => by simp

theorem isBool (H : Modelled T x bs) {b : Nat} (hk : x[b]? = some k) {p : Vid × Ty} (hp : p ∈ k.params) :
    Checked.isBoolTy (T.mod bs) (T.fn bs) p.1 = (T.of p.1 == 8) := by
  have h := H.has hk (r := p.1) (t := p.2) (def_param hp)
  have h1 : T.of p.1 = cls T.B.types p.2 := by
    change T.vt.toList[p.1]? = _ at h
    rw [Array.getElem?_toList] at h
    simp [Tab.of, Array.getD_eq_getD_getElem?, h]
  unfold Checked.isBoolTy
  rw [h, h1]
  have : ∀ c, cls T.B.types p.2 = c → c < 11 → ((rows[c]?).map (·.tag) == some Checked.TK_BOOL) = (c == 8) := by
    intro c _ hc
    have : ∀ c < 11, ((rows[c]?).map (·.tag) == some Checked.TK_BOOL) = (c == 8) := by decide
    exact this c hc
  refine this _ rfl ?_
  unfold cls
  split
  · rename_i s w _; cases s <;> cases w <;> decide
  · omega
  · split <;> omega
  · split <;> omega
  · omega

theorem arg_ok (H : Modelled T x bs) {b : Nat} (hk : x[b]? = some k) {p : Vid × Ty} (hp : p ∈ k.params) {e : Env} {σ : Checked.Env}
    (hl : Like e σ) {o : Opnd} {a : Checked.Opnd} (h : T.arg p o = some a) (hb : ∀ v ∈ o.uses, (e[v]?).isSome) :
    Checked.jumpArg (T.mod bs) (T.fn bs) σ p.1 a = some (absV (opnd F T.B e o)) := by
  have bool := isBool H hk hp
  unfold Tab.arg at h
  split at h
  · rename_i v
    cases h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hb v (by simp [Opnd.uses]))
    show σ v = some (absV (e.val v))
    rw [hl v, hw, val_get hw]; rfl
  · rename_i z t
    split at h
    · rename_i hk
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        obtain ⟨c, h1, rfl⟩ := Option.map_eq_some_iff.mp h
        have ev := constAt_ok (bs := bs) (σ := σ) h1
        simp only [Checked.jumpArg, bool, hc.1, beq_self_eq_true, ite_true, Checked.condVal, ev, opnd, hk, Key.val]
        rcases hc.2 with rfl | rfl <;> rfl
      · cases h
    · rename_i hk; cases h; simp only [Checked.jumpArg, evalO, opnd, hk, Key.val, absV]
    · rename_i hk; cases h; simp only [Checked.jumpArg, evalO, opnd, hk, Key.val, absV]
    · rename_i hk; cases h; simp only [Checked.jumpArg, evalO, opnd, hk, Key.val, absV]
    · rename_i n1 n2 n3 n4
      split at h
      · cases h
      · rename_i hc
        obtain ⟨c, h1, rfl⟩ := Option.map_eq_some_iff.mp h
        have ev := constAt_ok (bs := bs) (σ := σ) h1
        simp only [Checked.jumpArg, bool, hc, Bool.false_eq_true, ite_false, ev, opnd]
        cases hq : T.B.types.key t with
        | bool => exact absurd hq n1
        | ref => exact absurd hq (n2 _ _)
        | ptr => exact absurd hq (n3 _ _)
        | fn => exact absurd hq (n4 _ _ _)
        | _ => rfl
  · cases h
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h

theorem args_ok (H : Modelled T x bs) {b : Nat} (hk : x[b]? = some k) {e : Env} {σ : Checked.Env} (hl : Like e σ) :
    ∀ {ps : List (Vid × Ty)} {os : List Opnd} {as : List Checked.Opnd}, (∀ p ∈ ps, p ∈ k.params) → T.args ps os = some as →
      (∀ o ∈ os, ∀ v ∈ o.uses, (e[v]?).isSome) → os.length = ps.length ∧
        Checked.jumpArgs (T.mod bs) (T.fn bs) σ (ps.map (·.1)) as = some ((os.map (opnd F T.B e)).map absV)
  | [], [], as, _, h, _ => by cases h; exact ⟨rfl, rfl⟩
  | [], _ :: _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, h, _ => by cases h
  | p :: ps, o :: os, as, hp, h, hb => by
    unfold Tab.args at h
    split at h
    · rename_i a as' h1 h2
      cases h
      obtain ⟨e1, e2⟩ := args_ok H hk hl (fun q hq => hp q (List.mem_cons_of_mem _ hq)) h2 fun q hq => hb q (List.mem_cons_of_mem _ hq)
      refine ⟨by simp [e1], ?_⟩
      have := arg_ok (F := F) H hk (hp p (by simp)) hl h1 (hb o (by simp))
      simp only [List.map_cons, Checked.jumpArgs, this, e2]
    · cases h

theorem pick_uses {e : Term} {t : Target} {env : Env} {B : Tables} (h : e.pick F B env = some t) : ∀ v ∈ t.uses, v ∈ e.uses := by
  intro v hv
  cases e with
  | br t' => cases h; exact hv
  | cbr c a b =>
    simp only [Term.pick, Option.some.injEq] at h
    simp only [Term.uses, List.mem_append]
    split at h <;> subst h
    · exact .inl (.inr hv)
    · exact .inr hv
  | switch c cs d =>
    simp only [Term.pick, Option.some.injEq] at h
    simp only [Term.uses, List.mem_append, List.mem_flatMap]
    cases hq : cs.find? (·.1 == (opnd F B env c).toInt) with
    | none => rw [hq] at h; simp at h; subst h; exact .inr hv
    | some q => rw [hq] at h; simp at h; subst h; exact .inl (.inr ⟨q, List.mem_of_find?_eq_some hq, hv⟩)
  | ret => cases h
  | unreachable => cases h

theorem Tracks.jump {g : Nat → Int} {args : List Checked.Val} (H : Modelled T x bs) (hT : T.B = A.tab) (hx : A.body? f.fn = some x) (hk : x[f.blk]? = some k)
    (hi : f.pos = k.insts.size) (fine : f.Fine A) (tr : Tracks T.vows g (progOf T bs) args f.env f.blk f.pos) {t : Target} {b : Block}
    (hp : k.term.pick F A.tab f.env = some t) (hb : x[t.blk]? = some b) (hg : (f.goto F A.tab t b).Fine A) :
    Tracks T.vows g (progOf T bs) args (f.goto F A.tab t b).env t.blk 0 := by
  obtain ⟨σ0, σ, h1, h2, h3⟩ := tr
  obtain ⟨term, ht, hB⟩ := H.block hk
  obtain ⟨term', _, hB'⟩ := H.block hb
  have bound : ∀ v ∈ k.term.uses, (f.env[v]?).isSome := by
    intro v hv
    refine fine.bound k v (by simp only [Module.block?, hx, Option.bind_some]; exact hk) ?_
    simp only [Block.usesAt, hi, Array.getElem?_size]
    exact hv
  have typed := (Checked.inv_reach H.wf h1 h2).typed
  have jump : ∀ {q : Nat × List Checked.Opnd}, T.target x t = some q → q.1 = t.blk ∧
      Checked.Jump (progOf T bs) σ t.blk q.2 (.run t.blk 0 (Checked.bindAll (b.params.map (·.1)) ((t.args.map (opnd F T.B f.env)).map absV) σ)) := by
    intro q hq
    unfold Tab.target at hq
    rw [hb] at hq
    obtain ⟨as, h4, rfl⟩ := Option.map_eq_some_iff.mp hq
    obtain ⟨h5, h6⟩ := args_ok (F := F) H hb h3 (fun _ h => h) h4 fun o ho v hv =>
      bound v (pick_uses hp v (List.mem_flatMap.mpr ⟨o, ho, hv⟩))
    refine ⟨rfl, _, _, hB', h6, ?_, rfl⟩
    exact H.paramsOk hT (f := f.goto F A.tab t b) hx hg hb (by rw [hT]; rfl) (by simp [h5])
  have go : ∀ {s'}, Checked.Step (progOf T bs) (rel T.vows g) (.run f.blk (k.insts.toList.map T.inst).length σ) s' →
      Reach (progOf T bs) (rel T.vows g) σ0 s' := fun h => .step (by rw [hi] at h2; simpa using h2) h
  refine ⟨σ0, Checked.bindAll (b.params.map (·.1)) ((t.args.map (opnd F T.B f.env)).map absV) σ, h1, ?_,
    by rw [hT]; exact bind_like _ _ h3⟩
  cases hq : k.term with
  | br t' =>
    rw [hq] at hp ht
    cases hp
    obtain ⟨q, h4, rfl⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨h5, h6⟩ := jump h4
    exact go (.br (B := ⟨_, _, .br q.1 q.2⟩) hB rfl (h5 ▸ h6))
  | cbr c a d =>
    rw [hq] at hp ht
    simp only [Term.pick, Option.some.injEq] at hp
    simp only [Tab.term] at ht
    split at ht
    · rename_i q r h4 h5
      have any : Reach (progOf T bs) (rel T.vows g) σ0 (.run t.blk 0 (Checked.bindAll (b.params.map (·.1)) ((t.args.map (opnd F T.B f.env)).map absV) σ)) ∨
          term ≠ .switch .type [q, r] := by
        by_cases e : term = .switch .type [q, r]
        · left
          subst e
          have : (∃ s ∈ [q, r], T.target x t = some s) := by
            split at hp <;> subst hp
            · exact ⟨q, by simp, h4⟩
            · exact ⟨r, by simp, h5⟩
          obtain ⟨s, h6, h7⟩ := this
          obtain ⟨h8, h9⟩ := jump h7
          exact go (.sw (B := ⟨_, _, .switch .type [q, r]⟩) (t := s.1) (as := s.2) hB rfl h6 (h8 ▸ h9))
        · exact .inr e
      split at ht
      · rename_i v
        split at ht
        · rename_i hv
          have hv := eq_of_beq hv
          obtain ⟨w, g1, g2, g3⟩ := name_ok h3 typed (bound v (by rw [hq]; simp [Term.uses, Opnd.uses]))
          rw [hv] at g3
          obtain ⟨y, g4⟩ := ValOk.bool (M := T.mod bs) rfl g3
          have g5 : (opnd F A.tab f.env (.val v)).isTrue = y := by
            show (f.env.val v).isTrue = y
            rw [g1, absV_bool g4]; rfl
          have g6 : Checked.condVal (T.fn bs) σ (.val v) = some y := by simp only [Checked.condVal, g2, g4]
          rw [g5] at hp
          cases ht
          cases y with
          | true =>
            simp only [ite_true] at hp
            subst hp
            obtain ⟨h8, h9⟩ := jump h4
            exact go (.cbrT (B := ⟨_, _, .cbr (.val v) q.1 q.2 r.1 r.2⟩) hB rfl g6 (h8 ▸ h9))
          | false =>
            simp only [Bool.false_eq_true, ite_false] at hp
            subst hp
            obtain ⟨h8, h9⟩ := jump h5
            exact go (.cbrF (B := ⟨_, _, .cbr (.val v) q.1 q.2 r.1 r.2⟩) hB rfl g6 (h8 ▸ h9))
        · cases ht; exact any.resolve_right fun h => h rfl
      · cases ht; exact any.resolve_right fun h => h rfl
    · cases ht
  | switch c cs d =>
    rw [hq] at hp ht
    simp only [Term.pick, Option.some.injEq] at hp
    obtain ⟨qs, h4, rfl⟩ := Option.map_eq_some_iff.mp ht
    have mem : t ∈ cs.map (·.2) ++ [d] := by
      cases hf : cs.find? (·.1 == (opnd F A.tab f.env c).toInt) with
      | none => rw [hf] at hp; simp at hp; simp [hp]
      | some p => rw [hf] at hp; simp at hp; subst hp; exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_find?_eq_some hf))
    obtain ⟨i, h5⟩ := List.getElem?_of_mem mem
    obtain ⟨q, h6, h7⟩ := (mapM_get h4).2 i t h5
    obtain ⟨h8, h9⟩ := jump h7
    exact go (.sw (B := ⟨_, _, .switch .type qs⟩) (t := q.1) (as := q.2) hB rfl (List.mem_of_getElem? h6) (h8 ▸ h9))
  | ret => rw [hq] at hp; cases hp
  | unreachable => rw [hq] at hp; cases hp

end

end Ir.Elide

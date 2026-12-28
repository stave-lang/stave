import Leaf.LowerStep
import Leaf.AggRun

set_option autoImplicit false

namespace Leaf.Lower

open A64Leaf (isScalarTy IrEndsInit IrRunsInit IrRunsInitN IrStepInit IrForeverInit AllLoadedBytesInit initLeafIrState)
open Leaf (Image)
open Leaf.Agg (Kit ev ev_opnd Does LoadOk written one Room Fits Outside step_at step_end loaded_at loaded_end does_runs drop_head drop_nil runs_of_n
  forever_n init_one block_new fn_new allOf)
open Ir.Wf (Sane solid rankAt inner)

def One (T : Ir.Types) (t : Ir.Ty) (v : Ir.Val) (us : List Ir.Val) : Prop :=
  T.ok t v ∧ (isScalarTy T t = true → us = [v]) ∧
    (isScalarTy T t = false → ∃ ws : List (BitVec 64), us = (ws.map fun w => .int (w.toNat : Int)) ∧ Image (T.store t v) ws)

inductive Spill (T : Ir.Types) : List Ir.Ty → List Ir.Val → List Ir.Val → Prop where
  | nil : Spill T [] [] []
  | cons {t : Ir.Ty} {ts : List Ir.Ty} {v : Ir.Val} {vs us rest : List Ir.Val} : One T t v us → Spill T ts vs rest →
      Spill T (t :: ts) (v :: vs) (us ++ rest)

theorem Spill.length {T : Ir.Types} {ts : List Ir.Ty} {vs us : List Ir.Val} (h : Spill T ts vs us) : vs.length = ts.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.length_cons, List.length_cons, ih]

theorem has_one {B : Ir.Tables} {e : Ir.Env} {t : Ir.Ty} {os : List Ir.Opnd} {v : Ir.Val} (h : Has B.types e (t, os) v) (F : Ir.Fixed) :
    One B.types t v (os.map (Ir.opnd F B e)) := by
  refine ⟨h.ok, fun hs => ?_, fun hs => ?_⟩
  · obtain ⟨o, h1, h2⟩ := h.one hs
    dsimp only at h1
    rw [h1, List.map_cons, ev_opnd h2 F]; rfl
  · obtain ⟨ws, h1, h2⟩ := h.many hs
    refine ⟨ws, ?_, h2⟩
    dsimp only at h1
    have h3 : (os.map (Ir.opnd F B e)).map some = (ws.map fun w => Ir.Val.int (w.toNat : Int)).map some := by
      rw [List.map_map, List.map_map]
      refine (List.map_congr_left fun o ho => ?_).trans h1
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (has_some h o ho)
      rw [hx]
      exact congrArg some (ev_opnd hx F)
    exact (List.map_inj_right (fun _ _ h => Option.some.inj h)).mp h3

theorem vals_spill {B : Ir.Tables} {e : Ir.Env} {as : List Arg} {xs : List Ir.Val} (h : Vals B.types e as xs) (F : Ir.Fixed) :
    Spill B.types (as.map (·.1)) xs ((as.flatMap (·.2)).map (Ir.opnd F B e)) := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih =>
    rw [List.map_cons, List.flatMap_cons, List.map_append]
    exact .cons (has_one h1 F) ih

def entry (T : Ir.Types) (C : Cfg) (ps : List (Ir.Vid × Ir.Ty)) : List Arg := ps.map fun p => (p.2, (vidsOf T C p).map .val)

theorem vids_len {T : Ir.Types} {C : Cfg} {p : Ir.Vid × Ir.Ty} {v : Ir.Val} {us : List Ir.Val} (h : One T p.2 v us) :
    (vidsOf T C p).length = us.length := by
  unfold vidsOf
  split
  · rename_i hs; rw [h.2.1 hs]; rfl
  · rename_i hs
    obtain ⟨ws, h1, h2⟩ := h.2.2 (by simpa using hs)
    have := h2.1
    rw [Ir.store_length] at this
    rw [h1, List.length_map, this]
    unfold Cfg.names wordsOf
    rw [List.length_map, List.length_range]

theorem spill_vals {T : Ir.Types} {C : Cfg} {e : Ir.Env} : ∀ {ps : List (Ir.Vid × Ir.Ty)} {xs us : List Ir.Val}, Spill T (ps.map Prod.snd) xs us →
    (ps.flatMap (vidsOf T C)).map e.val = us → Vals T e (entry T C ps) xs
  | [], _, _, h, _ => by cases h; exact .nil
  | p :: ps, _, _, h, hu => by
    generalize hts : (p :: ps).map Prod.snd = ts at h
    cases h with
    | nil => cases hts
    | cons h1 h2 =>
      cases hts
      rw [List.flatMap_cons, List.map_append] at hu
      obtain ⟨h3, h4⟩ := List.append_inj hu (by rw [List.length_map]; exact vids_len h1)
      refine .cons ⟨h1.1, fun hs => ?_, fun hs => ?_⟩ (spill_vals h2 h4)
      · have := h1.2.1 hs
        subst this
        have hs : isScalarTy T p.2 = true := hs
        unfold vidsOf at h3 ⊢
        dsimp only
        rw [ite_eq_left hs] at h3 ⊢
        exact ⟨_, rfl, congrArg some (List.cons.inj h3).1⟩
      · obtain ⟨ws, h5, h6⟩ := h1.2.2 hs
        subst h5
        refine ⟨ws, ?_, h6⟩
        have := congrArg (List.map some) h3
        rw [List.map_map, List.map_map] at this
        rw [List.map_map]
        exact this

theorem flat_vals {B : Ir.Tables} {D : Dict} {e e' : Ir.Env} (R : Rel B.types D e e') (F : Ir.Fixed) : ∀ {os : List Ir.Opnd} {ts : List Ir.Ty}
    {ys : List Ir.Opnd}, flatArgs B.types D os ts = some ys → Spill B.types ts (os.map (Ir.opnd F B e)) (ys.map (Ir.opnd F B e'))
  | [], [], _, h => by cases h; exact .nil
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | o :: os, t :: ts, ys, h => by
    simp only [flatArgs] at h
    split at h
    · rename_i x xs h1 h2
      cases h
      rw [List.map_cons, List.map_append]
      exact .cons (has_one (op_has R h1).1 F) (flat_vals R F h2)
    · cases h

theorem ty_len {T : Ir.Types} {C : Cfg} (p : Ir.Vid × Ir.Ty) : (vidsOf T C p).length = (tyOne T C.tools p.2).length := by
  unfold vidsOf tyOne
  split
  · rfl
  · unfold Cfg.names; rw [List.length_map, List.length_range, List.length_replicate]

theorem param_fst {T : Ir.Types} {C : Cfg} : ∀ (ps : List (Ir.Vid × Ir.Ty)), (ps.flatMap (paramOf T C)).map Prod.fst = ps.flatMap (vidsOf T C)
  | [] => rfl
  | p :: ps => by
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append, param_fst ps]
    congr 1
    unfold paramOf
    rw [List.map_fst_zip]
    rw [ty_len]
    exact Nat.le_refl _

theorem enter_rel {T : Ir.Types} {C : Cfg} {ps : List (Ir.Vid × Ir.Ty)} {xs : List Ir.Val} {e0 e' : Ir.Env} (hn : (ps.map Prod.fst).Nodup)
    (h : Vals T e' (entry T C ps) xs) : Rel T (dictOf T C ps) (Ir.bind ps xs e0) e' := by
  intro v a ha
  have hl : xs.length = ps.length := by have := h.length; unfold entry at this; rw [List.length_map] at this; exact this.symm
  have hb := Leaf.Agg.bind_vals e0 hn hl
  unfold look dictOf at ha
  rw [List.find?_map] at ha
  cases hf : ps.find? ((fun p => p.1 == v) ∘ fun p => (p.1, p.2, (vidsOf T C p).map Ir.Opnd.val)) with
  | none => rw [hf] at ha; cases ha
  | some p =>
    rw [hf] at ha
    cases ha
    have hv := List.find?_some hf
    simp only [Function.comp, beq_iff_eq] at hv
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hf)
    have hkx : k < xs.length := by omega
    have hx := h.at (k := k) (a := (ps[k].2, (vidsOf T C ps[k]).map .val)) (x := xs[k])
      (by unfold entry; rw [List.getElem?_map, List.getElem?_eq_getElem hk]; rfl) (List.getElem?_eq_getElem hkx)
    have h1 := congrArg (fun l => l[k]?) hb
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hkx, Option.map_some, Option.some.injEq] at h1
    rw [← hv, h1]
    exact hx

structure Low (C : Cfg) (M M' : Ir.Module) (f : Ir.FnId) : Prop where
  tab : M'.tab = M.tab
  tools : C.tools.ok M.tab.types = true
  sane : Sane M.tab.types C.rank
  base : 0 < C.base
  goes : ∀ (k : Nat) (b : Ir.Block), M.block? f k = some b → (C.fixed = false ∨ k ≠ 0) → ∃ b' b2, C.params[k]? = some (b.params.map Prod.snd) ∧
    lowerBlock M.tab.types C b = some b' ∧ M'.block? f k = some b2 ∧ b2.insts = b'.insts ∧ b2.term = b'.term ∧ b2.params = b'.params

def Keep (C : Cfg) (A : BitVec 64) (e' : Ir.Env) : Prop := ∀ O, C.out = some O → e'.val O.ptr = .addr A

def Place (T : Ir.Types) (C : Cfg) (A : BitVec 64) (m : Ir.Mem) : Prop :=
  ∀ O t, C.out = some O → C.ret = some t → Room A (T.lay t).size m ∧ (T.lay t).size < 2 ^ 64

theorem Cfg.free_out {C : Cfg} {ws : List Ir.Vid} (h : C.free ws = true) {O : Out} (ho : C.out = some O) : O.ptr ∉ ws := by
  unfold Cfg.free at h
  rw [ho] at h
  simpa using h

theorem Keep.does {C : Cfg} {A : BitVec 64} {F : Ir.Fixed} {B : Ir.Tables} {is : List Ir.Inst} {e e1 : Ir.Env} {m m1 : Ir.Mem}
    (h : Keep C A e) (hd : Does F B is e m e1 m1) (hf : C.free (written is) = true) : Keep C A e1 :=
  fun O ho => (hd.kept _ (Cfg.free_out hf ho)).trans (h O ho)

theorem block_parts {T : Ir.Types} {C : Cfg} {b b' : Ir.Block} (h : lowerBlock T C b = some b') :
    ((b.params.flatMap (paramOf T C)).map Prod.fst).Nodup ∧ (b.params.map Prod.fst).Nodup ∧
      C.free ((b.params.flatMap (paramOf T C)).map Prod.fst) = true ∧ b'.params = b.params.flatMap (paramOf T C) ∧
      ∃ is D ex, lowerInsts T C (dictOf T C b.params) b.insts.toList = some (is, D) ∧ lowerEnd T C D b.term = some (ex, b'.term) ∧
        b'.insts.toList = is ++ ex := by
  unfold lowerBlock at h
  dsimp only at h
  split at h
  · rename_i hc
    split at h
    · cases h
    · rename_i is D h1
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨t, h2, rfl⟩ := h
      exact ⟨hc.1, hc.2.1, hc.2.2, rfl, is, D, t.1, h1, h2, rfl⟩
  · cases h

inductive Sim (C : Cfg) (A : BitVec 64) (M M' : Ir.Module) (f : Ir.FnId) : Nat → Ir.State → Ir.State → Prop where
  | mk {k pos pos' : Nat} {b b' : Ir.Block} {D E : Dict} {is js ex : List Ir.Inst} {e e' : Ir.Env} {m m' : Ir.Mem} :
      M.block? f k = some b → M'.block? f k = some b' → b.insts.toList.drop pos = is →
      lowerInsts M.tab.types C D is = some (js, E) → b'.insts.toList.drop pos' = js ++ ex →
      lowerEnd M.tab.types C E b.term = some (ex, b'.term) → Rel M.tab.types D e e' → m.Less m' → m'.live = m.live → Fits m → Keep C A e' →
      Place M.tab.types C A m → Sim C A M M' f is.length (one f k pos e m) (one f k pos' e' m')

def EndRel (T : Ir.Types) (C : Cfg) (A : BitVec 64) : Ir.End → Ir.End → Prop
  | .ret none m, e => ∃ m', e = .ret none m' ∧ m.Less m' ∧ m'.live = m.live ∧ C.ret = none ∧ C.out = none
  | .ret (some v) m, e =>
    match C.out with
    | none => ∃ t us x m', C.ret = some t ∧ One T t v us ∧ us[C.word]? = some x ∧ e = .ret (some x) m' ∧ m.Less m' ∧ m'.live = m.live
    | some O => ∃ t m1 m', C.ret = some t ∧ e = .ret (if O.back then some (.addr A) else none) m' ∧ m.Less m1 ∧ m1.live = m.live ∧
        m'.live = m1.live ∧ m'.thread = m1.thread ∧ Outside A (T.lay t).size m1 m' ∧
        ∀ (j : Nat) (b : UInt8), (T.store t v)[j]? = some (some b) → m'.byte (A + BitVec.ofNat 64 j) = some b
  | .trap k st m, e => ∃ m', e = .trap k st m' ∧ m.Less m' ∧ m'.live = m.live
  | .wrong _, _ => False

theorem insts_cons {T : Ir.Types} {C : Cfg} {D E : Dict} {i : Ir.Inst} {is js : List Ir.Inst} (h : lowerInsts T C D (i :: is) = some (js, E)) :
    ∃ j1 D1 j2, lowerInst T C D i = some (j1, D1) ∧ lowerInsts T C D1 is = some (j2, E) ∧ js = j1 ++ j2 := by
  simp only [lowerInsts] at h
  split at h
  · cases h
  · rename_i j1 D1 h1
    split at h
    · cases h
    · rename_i j2 E' h2
      cases h
      exact ⟨j1, D1, j2, h1, h2, rfl⟩

theorem one_eval {B : Ir.Tables} {D : Dict} {e e' : Ir.Env} (R : Rel B.types D e e') {o o' : Ir.Opnd} (h : oneOf B.types D o = some o') (F : Ir.Fixed) :
    Ir.opnd F B e' o' = Ir.opnd F B e o := by
  unfold oneOf at h
  split at h
  · rename_i v
    split at h
    · rename_i t o1 hv
      split at h
      · rename_i hs
        cases h
        obtain ⟨o2, h1, h2⟩ := (R v _ hv).one hs
        cases h1
        exact ev_opnd h2 F
      · cases h
    · cases h
  · cases h; rfl
  · cases h

theorem cases_find {T : Ir.Types} {C : Cfg} {D : Dict} (z : Int) : ∀ {cs cs' : List (Int × Ir.Target)} {d d' : Ir.Target},
    lowerCases T C D cs = some cs' → lowerTarget T C D d = some d' →
    lowerTarget T C D (((cs.find? (·.1 == z)).map (·.2)).getD d) = some (((cs'.find? (·.1 == z)).map (·.2)).getD d')
  | [], _, d, d', h, hd => by cases h; exact hd
  | (y, t) :: cs, cs', d, d', h, hd => by
    simp only [lowerCases] at h
    split at h
    · rename_i t' xs h1 h2
      cases h
      rw [List.find?_cons, List.find?_cons]
      dsimp only
      cases hy : y == z with
      | true => exact h1
      | false => exact cases_find z h2 hd
    · cases h

section Main

variable {W : Ir.World} {C : Cfg} {M M' : Ir.Module} {f : Ir.FnId} {A : BitVec 64}

theorem jump_sim (S : Low C M M' f) {D : Dict} {e e' : Ir.Env} (R : Rel M.tab.types D e e') {m m' : Ir.Mem} (hm : m.Less m')
    (hlive : m'.live = m.live) (hf : Fits m) (hA : Keep C A e') (hP : Place M.tab.types C A m) {k pos pos' : Nat} {t t' : Ir.Target}
    (ht : lowerTarget M.tab.types C D t = some t') {F : Ir.Fixed} :
    (∃ w, Ir.jump F M ⟨f, k, pos, e, [], .none⟩ [] m t = .fin (.wrong w)) ∨
      ∃ n s s', Ir.jump F M ⟨f, k, pos, e, [], .none⟩ [] m t = .next s ∧
        Ir.jump F M' ⟨f, k, pos', e', [], .none⟩ [] m' t' = .next s' ∧ Sim C A M M' f n s s' := by
  unfold lowerTarget at ht
  split at ht
  · cases ht
  · rename_i ts hts
    split at ht
    · cases ht
    · rename_i hz
      simp only [Option.map_eq_some_iff] at ht
      obtain ⟨as, has, rfl⟩ := ht
      unfold Ir.jump
      dsimp only
      cases hb : M.block? f t.blk with
      | none => exact .inl ⟨_, rfl⟩
      | some b =>
        have hfx : C.fixed = false ∨ t.blk ≠ 0 := by
          cases ho : C.fixed with
          | false => exact .inl rfl
          | true => exact .inr fun h0 => hz ⟨ho, h0⟩
        obtain ⟨b', b2, h1, h2, h3, g1, g2, hpar⟩ := S.goes _ _ hb hfx
        cases h1.symm.trans hts
        rw [h3]
        obtain ⟨p1, p2, p3, p4, is, E, ex, p5, p6, p7⟩ := block_parts h2
        have hsp := flat_vals (B := M.tab) R F has
        have hlen : (as.map (Ir.opnd F M.tab e')).length = (b.params.flatMap (paramOf M.tab.types C)).length := by
          have : ∀ {ps : List (Ir.Vid × Ir.Ty)} {xs us : List Ir.Val}, Spill M.tab.types (ps.map Prod.snd) xs us →
              us.length = (ps.flatMap (paramOf M.tab.types C)).length := by
            intro ps
            induction ps with
            | nil => intro xs us h; cases h; rfl
            | cons p ps ih =>
              intro xs us h
              cases h with
              | cons h1 h2 =>
                rw [List.flatMap_cons, List.length_append, List.length_append, ih h2, ← vids_len (C := C) h1]
                unfold paramOf
                rw [List.length_zip, ← ty_len, Nat.min_self]
          exact this hsp
        have hbv := Leaf.Agg.bind_vals e' p1 hlen
        have hbv' : (b.params.flatMap (vidsOf M.tab.types C)).map (Ir.bind (b.params.flatMap (paramOf M.tab.types C))
            (as.map (Ir.opnd F M.tab e')) e').val = as.map (Ir.opnd F M.tab e') := by
          rw [← param_fst, List.map_map]; exact hbv
        refine .inr ⟨_, _, _, rfl, rfl, .mk (D := dictOf M.tab.types C b.params) hb h3 rfl p5 (by rw [g1]; exact p7)
          (by rw [g2]; exact p6) ?_ hm hlive hf ?_ hP⟩
        · rw [S.tab, hpar, p4]
          exact enter_rel p2 (spill_vals hsp hbv')
        · intro O ho
          rw [S.tab, hpar, p4, Leaf.Agg.bind_none _ _ _ _ (Cfg.free_out p3 ho)]
          exact hA O ho

theorem end_cases {D : Dict} {t t' : Ir.Term} {T : Ir.Types} {ex : List Ir.Inst} (h : lowerEnd T C D t = some (ex, t')) :
    (ex = [] ∧ lowerTerm T C D t = some t' ∧ (C.out = none ∨ ∀ o, t ≠ .ret o)) ∨
      ∃ O o t0 os n, C.out = some O ∧ t = .ret (some o) ∧ C.ret = some t0 ∧ opOf T D t0 o = some os ∧
        storeAll C.tools (C.name (C.base - 1)) (.val O.ptr) (T.lay t0).size 0 os 0 = some (ex, n) ∧
        avoids (C.names (C.base - 1) n) (.val O.ptr :: os) = true ∧ isScalarTy T t0 = false ∧ C.free (written ex) = true ∧
        t' = .ret (if O.back then some (.val O.ptr) else none) := by
  have plain : (lowerTerm T C D t).map (fun t' => (([] : List Ir.Inst), t')) = some (ex, t') → ex = [] ∧ lowerTerm T C D t = some t' := by
    intro h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, h1, h2⟩ := h
    cases h2
    exact ⟨rfl, h1⟩
  unfold lowerEnd at h
  split at h
  · rename_i O o ho
    split at h
    · cases h
    · rename_i t0 h1
      split at h
      · cases h
      · rename_i os h2
        split at h
        · cases h
        · rename_i js n h3
          split at h
          · rename_i h4
            cases h
            exact .inr ⟨O, o, t0, os, n, ho, rfl, h1, h2, h3, h4.1, h4.2.1, h4.2.2, rfl⟩
          · cases h
  · cases h
  · rename_i h1 h2
    obtain ⟨h3, h4⟩ := plain h
    refine .inl ⟨h3, h4, ?_⟩
    cases ho : C.out with
    | none => exact .inl rfl
    | some O =>
      refine .inr fun o he => ?_
      cases o with
      | none => exact h2 O ho he
      | some o => exact h1 O o ho he

theorem term_sim (S : Low C M M' f) {D : Dict} {e e' : Ir.Env} (R : Rel M.tab.types D e e') {m m' : Ir.Mem} (hm : m.Less m')
    (hlive : m'.live = m.live) (hf : Fits m) (hA : Keep C A e') (hP : Place M.tab.types C A m) {k pos pos' : Nat} {t t' : Ir.Term}
    (ht : lowerTerm M.tab.types C D t = some t') (ho : C.out = none ∨ ∀ o, t ≠ .ret o) {F : Ir.Fixed} :
    (∃ w, Ir.stepTerm F M ⟨f, k, pos, e, [], .none⟩ [] m t = .fin (.wrong w)) ∨
      (∃ n s s', Ir.stepTerm F M ⟨f, k, pos, e, [], .none⟩ [] m t = .next s ∧
        Ir.stepTerm F M' ⟨f, k, pos', e', [], .none⟩ [] m' t' = .next s' ∧ Sim C A M M' f n s s') ∨
      ∃ x x', Ir.stepTerm F M ⟨f, k, pos, e, [], .none⟩ [] m t = .fin x ∧
        Ir.stepTerm F M' ⟨f, k, pos', e', [], .none⟩ [] m' t' = .fin x' ∧ EndRel M.tab.types C A x x' := by
  have put : ∀ {g g' : Ir.Target}, lowerTarget M.tab.types C D g = some g' →
      (∃ w, Ir.jump F M ⟨f, k, pos, e, [], .none⟩ [] m g = .fin (.wrong w)) ∨
        (∃ n s s', Ir.jump F M ⟨f, k, pos, e, [], .none⟩ [] m g = .next s ∧
          Ir.jump F M' ⟨f, k, pos', e', [], .none⟩ [] m' g' = .next s' ∧ Sim C A M M' f n s s') ∨
        ∃ x x', Ir.jump F M ⟨f, k, pos, e, [], .none⟩ [] m g = .fin x ∧
          Ir.jump F M' ⟨f, k, pos', e', [], .none⟩ [] m' g' = .fin x' ∧ EndRel M.tab.types C A x x' := by
    intro g g' hg
    rcases jump_sim S R hm hlive hf hA hP (k := k) (pos := pos) (pos' := pos') hg (F := F) with h | h
    · exact .inl h
    · exact .inr (.inl h)
  cases t with
  | br t =>
    simp only [lowerTerm, Option.map_eq_some_iff] at ht
    obtain ⟨g, hg, rfl⟩ := ht
    exact put hg
  | cbr c t1 t2 =>
    simp only [lowerTerm] at ht
    split at ht
    · rename_i c' g1 g2 hc h1 h2
      cases ht
      unfold Ir.stepTerm
      dsimp only
      rw [S.tab, one_eval (B := M.tab) R hc F]
      split
      · exact put h1
      · exact put h2
    · cases ht
  | switch c cs d =>
    simp only [lowerTerm] at ht
    split at ht
    · rename_i c' g1 g2 hc h1 h2
      cases ht
      unfold Ir.stepTerm
      dsimp only
      rw [S.tab, one_eval (B := M.tab) R hc F]
      exact put (cases_find _ h1 h2)
    · cases ht
  | ret o =>
    cases o with
    | none =>
      simp only [lowerTerm] at ht
      split at ht
      · rename_i hr
        cases ht
        refine .inr (.inr ⟨_, _, rfl, rfl, ?_⟩)
        refine ⟨m'.close [], rfl, ?_, ?_, Option.isNone_iff_eq_none.mp hr, ho.resolve_right fun h => h _ rfl⟩ <;>
          rw [A64Leaf.mem_close_nil, A64Leaf.mem_close_nil]
        · exact hm
        · exact hlive
      · cases ht
    | some o =>
      simp only [lowerTerm] at ht
      split at ht
      · cases ht
      · rename_i t0 hr
        split at ht
        · cases ht
        · rename_i os hos
          simp only [Option.map_eq_some_iff] at ht
          obtain ⟨x, hx, rfl⟩ := ht
          have hn : C.out = none := ho.resolve_right fun h => h _ rfl
          refine .inr (.inr ⟨_, _, rfl, rfl, ?_⟩)
          unfold EndRel
          dsimp only [Option.map_some]
          rw [hn]
          refine ⟨t0, _, Ir.opnd F M'.tab e' x, m'.close [], hr, has_one (op_has (B := M.tab) (F := F) R hos).1 F, ?_, rfl, ?_, ?_⟩
          · rw [List.getElem?_map, hx, S.tab]; rfl
          · rw [A64Leaf.mem_close_nil, A64Leaf.mem_close_nil]; exact hm
          · rw [A64Leaf.mem_close_nil, A64Leaf.mem_close_nil]; exact hlive
  | unreachable => exact .inl ⟨_, rfl⟩

theorem fits_live {m m1 : Ir.Mem} (h : Fits m) (hl : m1.live = m.live) : Fits m1 := by
  unfold Fits
  rw [hl]
  exact h

theorem Place.same {T : Ir.Types} {m m1 : Ir.Mem} (h : Place T C A m) (hl : m1.live = m.live) :
    Place T C A m1 := fun O t ho hr => ⟨(h O t ho hr).1.same hl, (h O t ho hr).2⟩

def Strayed (W : Ir.World) (M' : Ir.Module) (s : Ir.State) : Prop := ∃ m, IrEndsInit W M' s (.trap .divByZero none m)

theorem Strayed.back {n : Nat} {s s' : Ir.State} (h : IrRunsInitN W M' n s s') (k : Strayed W M' s') : Strayed W M' s := by
  obtain ⟨m, u, c, h1, h2⟩ := k
  exact ⟨m, u, c, runs_of_n h h1, h2⟩

theorem stray_ends {k pos : Nat} {b' : Ir.Block} (hb : M'.block? f k = some b') {js rest : List Ir.Inst} {e' : Ir.Env} {m' : Ir.Mem}
    (hd : b'.insts.toList.drop pos = js ++ rest) (h : Stray W.toFixed M'.tab js e' m') : Strayed W M' (one f k pos e' m') := by
  obtain ⟨e1, ks, j, rs, rfl, d, h1, h2, h3, h4⟩ := h
  rw [List.append_assoc] at hd
  obtain ⟨r1, r2⟩ := does_runs hb d hd
  obtain ⟨r3, _⟩ := drop_head r2
  have r3 : b'.insts[pos + ks.length]? = some j := by rw [← Array.getElem?_toList]; exact r3
  refine ⟨m', _, ⟨false, [], fun _ => 0⟩, runs_of_n r1 (.here _), (loaded_at hb r3).mpr h2, ?_⟩
  rw [step_at hb r3 h1, h4, ← h3]
  rfl

theorem sim_step (S : Low C M M' f) {n : Nat} {s s' t : Ir.State} (H : Sim C A M M' f n s s') (hcl : ¬ Strayed W M' s')
    (h : IrStepInit W M s t) : ∃ k t' n', IrRunsInitN W M' k s' t' ∧ Sim C A M M' f n' t t' ∧ (k = 0 → n' < n) := by
  obtain ⟨hl, c, hst⟩ := h
  cases H with
  | @mk k pos pos' b b' D E is js ex e e' m m' hb hb' hd hs hj ht R hm hlive hf hA hP =>
    cases is with
    | nil =>
      cases hs
      have h1 : b.insts[pos]? = none := by rw [← Array.getElem?_toList]; exact drop_nil hd
      rw [step_end hb h1] at hst
      rcases end_cases ht with ⟨rfl, ht, ho⟩ | ⟨O, o, t0, os, n, _, h, _⟩
      · have h2 : b'.insts[pos']? = none := by rw [← Array.getElem?_toList]; exact drop_nil hj
        rcases term_sim S R hm hlive hf hA hP (k := k) (pos := pos) (pos' := pos') ht ho (F := W.toFixed) with
          ⟨w, h⟩ | ⟨n, x, x', h, h', H⟩ | ⟨x, x', h, _⟩
        · rw [h] at hst; cases hst
        · rw [h] at hst; cases hst
          refine ⟨1, x', n, .succ ⟨loaded_end hb' h2, c, ?_⟩ (.zero _), H, fun h => by cases h⟩
          rw [step_end hb' h2]
          exact h'
        · rw [h] at hst; cases hst
      · rw [h] at hst; cases hst
    | cons i is =>
      obtain ⟨j1, D1, j2, h1, h3, rfl⟩ := insts_cons hs
      obtain ⟨h4, h5⟩ := drop_head hd
      have h4 : b.insts[pos]? = some i := by rw [← Array.getElem?_toList]; exact h4
      have hlo := (loaded_at hb h4).mp hl
      rw [List.append_assoc] at hj
      obtain ⟨hop, h0, hfo⟩ := inst_ok (F := W.toFixed) (B := M.tab) S.sane (tools_ok S.tools) S.base R hm hlive hf hlo h1 c.fill
      rw [step_at hb h4 hop] at hst
      cases ha : Ir.act W.toFixed M.tab m c.fill i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed M.tab e)) with
      | trap k => rw [ha] at hst; cases hst
      | wrong w => rw [ha] at hst; cases hst
      | call g as st => rw [ha] at hfo; exact hfo.elim
      | ask o as => rw [ha] at hfo; exact hfo.elim
      | val v m1 =>
        have hl1 := Ir.act_live _ _ _ _ _ _ _ _ ha
        rw [ha] at hst hfo
        cases hst
        rcases hfo with ⟨e1, m2, d, a1, a2, R1⟩ | hstr
        · rw [← S.tab] at d
          obtain ⟨hrun, hrest⟩ := does_runs hb' d hj
          exact ⟨j1.length, _, is.length, hrun, .mk hb hb' h5 h3 hrest ht R1 a1 a2 (fits_live hf hl1) (hA.does d h0) (hP.same hl1),
            fun _ => Nat.lt_succ_self _⟩
        · rw [← S.tab] at hstr
          exact absurd (stray_ends hb' hj hstr) hcl

theorem sim_end (S : Low C M M' f) {n : Nat} {s s' : Ir.State} {c : Ir.Choice} {x : Ir.End} (H : Sim C A M M' f n s s')
    (hl : AllLoadedBytesInit M s) (hst : Ir.step W.toFixed M c s = .fin x) (hw : ∀ w, x ≠ .wrong w) :
    ∃ k u x' c', IrRunsInitN W M' k s' u ∧ AllLoadedBytesInit M' u ∧ Ir.step W.toFixed M' c' u = .fin x' ∧ EndRel M.tab.types C A x x' := by
  cases H with
  | @mk k pos pos' b b' D E is js ex e e' m m' hb hb' hd hs hj ht R hm hlive hf hA hP =>
    cases is with
    | nil =>
      cases hs
      have h1 : b.insts[pos]? = none := by rw [← Array.getElem?_toList]; exact drop_nil hd
      rw [step_end hb h1] at hst
      rcases end_cases ht with ⟨rfl, ht, ho⟩ | ⟨O, o, t0, os, n, hO, h, g1, g2, g3, g4, g5, g6, g7⟩
      · have h2 : b'.insts[pos']? = none := by rw [← Array.getElem?_toList]; exact drop_nil hj
        rcases term_sim S R hm hlive hf hA hP (k := k) (pos := pos) (pos' := pos') ht ho (F := W.toFixed) with
          ⟨w, h⟩ | ⟨n, x, x', h, _, _⟩ | ⟨x, x', h, h', H⟩
        · rw [h] at hst; cases hst; exact absurd rfl (hw w)
        · rw [h] at hst; cases hst
        · rw [h] at hst; cases hst
          exact ⟨0, _, x', c, .zero _, loaded_end hb' h2, by rw [step_end hb' h2]; exact h', H⟩
      · obtain ⟨p1, p2⟩ := hP O t0 hO g1
        have hK := tools_ok S.tools
        have hx := (op_has (B := M.tab) (F := W.toFixed) R g2).1
        obtain ⟨ws, w1, w2⟩ := hx.many g5
        dsimp only at w1 w2
        have hfar := avoid_far (nm := C.name (C.base - 1)) (fun k hk => names_mem hk) g4
        have hreach : m'.reach A (M.tab.types.lay t0).size true = none := by
          have := (p1.same hlive).reach (o := 0) (k := (M.tab.types.lay t0).size) (by omega) p2
          rwa [show A + BitVec.ofNat 64 0 = A by simp] at this
        obtain ⟨e1, m1, d1, _, d2, d3, d4, d6⟩ := stores_ok (F := W.toFixed) (B := M.tab) (e0 := e') (e := e') (m := m') (A := A) (ws := ws) hK
          (name_inj S.base _) p2 g3 (Nat.le_refl n) hfar (fun _ _ => rfl) ⟨.addr A, congrArg some (hA O hO), rfl⟩ w1 (fits_live hf hlive) hreach
        have d5 := (hA.does d1 g6) O hO
        rw [← S.tab] at d1
        obtain ⟨hrun, hrest⟩ := does_runs hb' (rest := []) d1 (by rw [List.append_nil]; exact hj)
        have h2 : b'.insts[pos' + ex.length]? = none := by rw [← Array.getElem?_toList]; exact drop_nil hrest
        rw [h] at hst
        cases hst
        refine ⟨_, _, .ret (if O.back then some (.addr A) else none) m1, c, hrun, loaded_end hb' h2, ?_, ?_⟩
        · rw [step_end hb' h2, g7]
          change Ir.Out.fin (.ret _ (m1.close [])) = _
          rw [A64Leaf.mem_close_nil]
          cases O.back
          · rfl
          · change Ir.Out.fin (.ret (some (e1.val O.ptr)) m1) = _
            rw [d5]; rfl
        · change EndRel M.tab.types C A (.ret (some _) (m.close [])) _
          rw [A64Leaf.mem_close_nil]
          unfold EndRel
          dsimp only
          rw [hO]
          refine ⟨t0, m', m1, g1, rfl, hm, hlive, d2, d3, fun p hp => d4 p fun j _ hj => hp j hj, fun j b hj => ?_⟩
          have h3 := Leaf.Agg.image_iff.mp w2
          have hjl := (List.getElem?_eq_some_iff.mp hj).1
          rw [Ir.store_length] at h3 hjl
          have hlt : j / 8 < ws.length := by omega
          have h4 := h3.2 j b hj _ (List.getElem?_eq_getElem hlt)
          have h5 := d6 (j / 8) _ (List.getElem?_eq_getElem hlt) (j % 8) (by omega) (by omega)
          rw [show 0 + 8 * (j / 8) + j % 8 = j by omega] at h5
          rw [h5]
          unfold byteAt
          rw [h4, u8_back]
    | cons i is =>
      obtain ⟨j1, D1, j2, h1, h3, rfl⟩ := insts_cons hs
      obtain ⟨h4, h5⟩ := drop_head hd
      have h4 : b.insts[pos]? = some i := by rw [← Array.getElem?_toList]; exact h4
      have hlo := (loaded_at hb h4).mp hl
      obtain ⟨hop, h0, hfo⟩ := inst_ok (F := W.toFixed) (B := M.tab) S.sane (tools_ok S.tools) S.base R hm hlive hf hlo h1 c.fill
      rw [step_at hb h4 hop] at hst
      cases ha : Ir.act W.toFixed M.tab m c.fill i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed M.tab e)) with
      | val v m1 => rw [ha] at hst; cases hst
      | wrong w => rw [ha] at hst; cases hst; exact absurd rfl (hw w)
      | call g as st => rw [ha] at hfo; exact hfo.elim
      | ask o as => rw [ha] at hfo; exact hfo.elim
      | trap kd =>
        rw [ha] at hst hfo
        cases hst
        obtain ⟨j, fill, rfl, q1, q2, q3, q4⟩ := hfo
        obtain ⟨h7, _⟩ := drop_head hj
        have h7 : b'.insts[pos']? = some j := by rw [← Array.getElem?_toList]; exact h7
        rw [← S.tab] at q3 q4
        refine ⟨0, _, .trap kd i.site m', ⟨false, [], fill⟩, .zero _, (loaded_at hb' h7).mpr q3, ?_, m', rfl, hm, hlive⟩
        rw [step_at hb' h7 q1, q4, ← q2]
        rfl

theorem sim_ends (S : Low C M M' f) {n : Nat} {s s' : Ir.State} {x : Ir.End} (H : Sim C A M M' f n s s') (hcl : ¬ Strayed W M' s')
    (h : IrEndsInit W M s x) (hw : ∀ w, x ≠ .wrong w) : ∃ x', IrEndsInit W M' s' x' ∧ EndRel M.tab.types C A x x' := by
  obtain ⟨t, c, hr, hl, hst⟩ := h
  induction hr generalizing n s' with
  | here s =>
    obtain ⟨k, u, x', c', h0, h1, h2, h3⟩ := sim_end S H hl hst hw
    exact ⟨x', ⟨u, c', runs_of_n h0 (.here _), h1, h2⟩, h3⟩
  | more hs _ ih =>
    obtain ⟨k, t', n', h1, h2, _⟩ := sim_step S H hcl hs
    obtain ⟨x', ⟨u, c', h3, h4, h5⟩, h6⟩ := ih h2 (fun h => hcl (h.back h1)) hl hst
    exact ⟨x', ⟨u, c', runs_of_n h1 h3, h4, h5⟩, h6⟩

theorem sim_goes (S : Low C M M' f) : ∀ (n : Nat) {s s' : Ir.State}, Sim C A M M' f n s s' → ¬ Strayed W M' s' → IrForeverInit W M s →
    ∃ k u, 0 < k ∧ IrRunsInitN W M' k s' u ∧ ¬ Strayed W M' u ∧ ∃ n' t, Sim C A M M' f n' t u ∧ IrForeverInit W M t := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s s' H hcl h
    obtain ⟨t, h1, h2⟩ := A64Leaf.irForeverInit_tail h
    obtain ⟨k, t', n', h3, h4, h5⟩ := sim_step S H hcl h1
    cases k with
    | zero =>
      cases h3
      exact ih n' (h5 rfl) h4 hcl h2
    | succ k => exact ⟨k + 1, t', Nat.succ_pos _, h3, fun h => hcl (h.back h3), n', t, h4, h2⟩

theorem sim_forever (S : Low C M M' f) {n : Nat} {s s' : Ir.State} (H : Sim C A M M' f n s s') (hcl : ¬ Strayed W M' s')
    (h : IrForeverInit W M s) : IrForeverInit W M' s' :=
  forever_n (P := fun s' => ¬ Strayed W M' s' ∧ ∃ n s, Sim C A M M' f n s s' ∧ IrForeverInit W M s)
    (fun _ ⟨hc, n, _, H, h⟩ => by
      obtain ⟨k, u, h1, h2, h3, h4⟩ := sim_goes S n H hc h
      exact ⟨k, u, h1, h2, h3, h4⟩) ⟨hcl, n, s, H, h⟩

theorem sim_init {b b' b2 : Ir.Block} {args ws us : List Ir.Val} {m m' : Ir.Mem} (hb : M.block? f 0 = some b)
    (hb2 : M'.block? f 0 = some b2) (h2 : lowerBlock M.tab.types C b = some b') (g1 : b2.insts = b'.insts) (g2 : b2.term = b'.term)
    (hsp : Spill M.tab.types (b.params.map Prod.snd) args us)
    (hu : (b.params.flatMap (vidsOf M.tab.types C)).map (Ir.bind b2.params ws ∅).val = us) (hm : m.Less m') (hlive : m'.live = m.live)
    (hf : Fits m) (hP : Place M.tab.types C A m) (hA : Keep C A (Ir.bind b2.params ws ∅)) :
    ∃ n, Sim C A M M' f n (initLeafIrState M f args m) (initLeafIrState M' f ws m') := by
  rw [init_one hb, init_one hb2]
  obtain ⟨p1, p2, p3, p4, is, E, ex, p5, p6, p7⟩ := block_parts h2
  exact ⟨_, .mk (D := dictOf M.tab.types C b.params) hb hb2 rfl p5 (by rw [g1]; exact p7) (by rw [g2]; exact p6)
    (enter_rel p2 (spill_vals hsp hu)) hm hlive hf hA hP⟩

end Main

end Leaf.Lower

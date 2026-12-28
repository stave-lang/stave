import Leaf.AggInst

set_option autoImplicit false

namespace Leaf.Agg

open A64Leaf (isScalarTy IrEndsInit IrRunsInit IrRunsInitN IrStepInit IrForeverInit AllLoadedBytesInit initLeafIrState)

def piecesAll : List Shape → List Ir.Val → Option (List Ir.Val)
  | [], [] => some []
  | s :: ss, v :: vs =>
    match pieces s v, piecesAll ss vs with
    | some a, some b => some (a ++ b)
    | _, _ => none
  | _, _ => none

theorem all_cons {s : Shape} {ss : List Shape} {v : Ir.Val} {vs ws : List Ir.Val}
    (h : piecesAll (s :: ss) (v :: vs) = some ws) :
    ∃ a b, pieces s v = some a ∧ piecesAll ss vs = some b ∧ ws = a ++ b := by
  simp only [piecesAll] at h
  split at h
  · rename_i a b h1 h2; cases h; exact ⟨a, b, h1, h2, rfl⟩
  · cases h

theorem ev_opnds {B : Ir.Tables} {e : Ir.Env} (F : Ir.Fixed) : ∀ {os : List Ir.Opnd} {vs : List Ir.Val},
    os.map (ev B.types e) = vs.map some → os.map (Ir.opnd F B e) = vs
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | o :: os, v :: vs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [List.map_cons, ev_opnd h.1 F, ev_opnds F h.2]

theorem args_pieces {F : Ir.Fixed} {B : Ir.Tables} {D : Dict} {e e' : Ir.Env} (R : Rel B.types D e e') :
    ∀ {os : List Ir.Opnd} {ss : List Shape} {as : List Ir.Opnd}, splitArgs D os ss = some as →
      piecesAll ss (os.map (Ir.opnd F B e)) = some (as.map (Ir.opnd F B e')) ∧ os.length = ss.length
  | [], [], as, h => by cases h; exact ⟨rfl, rfl⟩
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | o :: os, s :: ss, as, h => by
    simp only [splitArgs] at h
    split at h
    · rename_i t bs h1 h2
      split at h
      · rename_i hf
        cases h
        obtain ⟨h3, h4⟩ := args_pieces (F := F) R h2
        obtain ⟨vs, h5, h6⟩ := pieces_of (holds_tree R h1 F) hf
        refine ⟨?_, congrArg (· + 1) h4⟩
        rw [List.map_cons, List.map_append, ev_opnds F h6]
        simp only [piecesAll, h5, h3]
      · cases h
    · cases h

theorem tree_flat (C : Cfg) (v : Ir.Vid) (s : Shape) : ∀ k, (s.tree C v k).1.flat.length = (s.types C).length ∧
    (s.tree C v k).1.fits s = true ∧ ∀ o ∈ (s.tree C v k).1.flat, o = .val (vidOf o) := by
  induction s with
  | one t => intro k; exact ⟨rfl, rfl, by simp [Shape.tree, Tree.flat, vidOf]⟩
  | fat => intro k; exact ⟨rfl, rfl, by simp [Shape.tree, Tree.flat, vidOf]⟩
  | nil => intro k; exact ⟨rfl, rfl, by simp [Shape.tree, Tree.flat]⟩
  | cons a b ih1 ih2 =>
    intro k
    obtain ⟨h1, h2, h3⟩ := ih1 k
    obtain ⟨h4, h5, h6⟩ := ih2 (a.tree C v k).2
    refine ⟨?_, ?_, ?_⟩
    · simp only [Shape.tree, Tree.flat, Shape.types, List.length_append, h1, h4]
    · simp only [Shape.tree, Tree.fits, h2, h5, Bool.and_self]
    · intro o ho
      simp only [Shape.tree, Tree.flat, List.mem_append] at ho
      exact ho.elim (h3 o) (h6 o)

theorem param_flat (C : Cfg) (v : Ir.Vid) (s : Shape) : (paramTree C v s).flat.length = (s.types C).length ∧
    (paramTree C v s).fits s = true ∧ ∀ o ∈ (paramTree C v s).flat, o = .val (vidOf o) := by
  cases s with
  | one t => exact ⟨rfl, rfl, by simp [paramTree, Tree.flat, vidOf]⟩
  | fat => exact tree_flat C v _ 0
  | nil => exact tree_flat C v _ 0
  | cons a b => exact tree_flat C v _ 0

theorem param_vals (C : Cfg) (v : Ir.Vid) (s : Shape) (g : Ir.Vid → Ir.Val) :
    (paramList C v s).map (fun p => g p.1) = (paramTree C v s).flat.map (fun o => g (vidOf o)) := by
  have hl := (param_flat C v s).1
  unfold paramList
  have : (((paramTree C v s).flat.map vidOf).zip (s.types C)).map Prod.fst = (paramTree C v s).flat.map vidOf :=
    List.map_fst_zip (by rw [List.length_map, hl]; exact Nat.le_refl _)
  calc _ = ((((paramTree C v s).flat.map vidOf).zip (s.types C)).map Prod.fst).map g := by rw [List.map_map]; rfl
    _ = _ := by rw [this, List.map_map]; rfl

theorem param_len (C : Cfg) (v : Ir.Vid) (s : Shape) : (paramList C v s).length = (s.types C).length := by
  have := congrArg List.length (param_vals C v s fun _ => .int 0)
  simpa [(param_flat C v s).1] using this

theorem pieces_len (C : Cfg) {s : Shape} {x : Ir.Val} {vs : List Ir.Val} (h : pieces s x = some vs) :
    vs.length = (s.types C).length := by
  rw [← (param_flat C 0 s).1]
  exact (flat_len (param_flat C 0 s).2.1 h).symm

theorem params_len (C : Cfg) : ∀ {ps : List (Ir.Vid × Ir.Ty)} {ss : List Shape} {xs ws : List Ir.Val},
    ps.length = ss.length → piecesAll ss xs = some ws → ws.length = (splitParams C ps ss).2.length
  | [], [], [], _, _, h => by cases h; rfl
  | [], [], _ :: _, _, _, h => by cases h
  | [], _ :: _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, h, _ => by cases h
  | (v, t) :: ps, s :: ss, [], _, _, h => by cases h
  | (v, t) :: ps, s :: ss, x :: xs, ws, hl, h => by
    obtain ⟨a, b, h1, h2, rfl⟩ := all_cons h
    simp only [splitParams, List.length_append, param_len, pieces_len C h1, params_len C (Nat.succ.inj hl) h2]

theorem look_cons {D : Dict} {r v : Ir.Vid} {t : Tree} :
    look ((r, t) :: D) v = if r = v then some t else look D v := by
  unfold look
  rw [List.find?_cons]
  by_cases h : r = v
  · subst h; simp
  · have hb : (r == v) = false := beq_false_of_ne h
    simp only [hb, ite_eq_right h]

theorem params_rel {T : Ir.Types} (C : Cfg) {e1 e2 : Ir.Env} : ∀ {ps : List (Ir.Vid × Ir.Ty)} {ss : List Shape}
    {ws : List Ir.Val}, ps.length = ss.length → piecesAll ss (ps.map fun p => e1.val p.1) = some ws →
      (splitParams C ps ss).2.map (fun p => e2.val p.1) = ws → Rel T (splitParams C ps ss).1 e1 e2
  | [], [], _, _, _, _ => fun v t h => by cases h
  | [], _ :: _, _, h, _, _ => by cases h
  | _ :: _, [], _, h, _, _ => by cases h
  | (v, t) :: ps, s :: ss, ws, hl, h, hw => by
    rw [List.map_cons] at h
    obtain ⟨a, b, h1, h2, rfl⟩ := all_cons h
    simp only [splitParams, List.map_append] at hw
    obtain ⟨h3, h4⟩ := List.append_inj hw (by rw [List.length_map, param_len, pieces_len C h1])
    intro x tx hx
    simp only [splitParams, look_cons] at hx
    split at hx
    · rename_i hv
      subst hv
      cases hx
      obtain ⟨_, p2, p3⟩ := param_flat C v s
      refine holds_of p2 h1 ?_
      rw [param_vals C v s e2.val] at h3
      rw [← h3, List.map_map]
      refine List.map_congr_left fun o ho => ?_
      rw [p3 o ho]; rfl
    · exact params_rel C (Nat.succ.inj hl) h2 h4 x tx hx

theorem bind_vals : ∀ {ps : List (Ir.Vid × Ir.Ty)} {vs : List Ir.Val} (e : Ir.Env), (ps.map Prod.fst).Nodup →
    vs.length = ps.length → ps.map (fun p => (Ir.bind ps vs e).val p.1) = vs
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | p :: ps, v :: vs, e, hn, hl => by
    rw [List.map_cons] at hn
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    rw [Leaf.Live.bind_cons, List.map_cons, bind_vals _ h2 (Nat.succ.inj hl), Leaf.Live.bind_other _ _ _ _ h1,
      Leaf.Live.val_insert, ite_eq_left rfl]

theorem block_parts {T : Ir.Types} {C : Cfg} {b b' : Ir.Block} {ss : List Shape} (h : splitBlock T C b ss = some b') :
    b.params.length = ss.length ∧ ((splitParams C b.params ss).2.map Prod.fst).Nodup ∧ (b.params.map Prod.fst).Nodup ∧
      C.free ((splitParams C b.params ss).2.map Prod.fst) = true ∧
      ∃ is E ex, splitInsts T C (splitParams C b.params ss).1 b.insts.toList = some (is, E) ∧
        splitEnd C E b.term = some (ex, b'.term) ∧ b'.params = (splitParams C b.params ss).2 ∧
        b'.insts.toList = is ++ ex := by
  unfold splitBlock at h
  split at h
  · rename_i hl
    dsimp only at h
    split at h
    · rename_i hn
      split at h
      · cases h
      · rename_i is E hi
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨t, ht, rfl⟩ := h
        exact ⟨hl, hn.1, hn.2.1, hn.2.2, is, E, t.1, hi, ht, rfl, rfl⟩
    · cases h
  · cases h

theorem params_go {T : Ir.Types} {C : Cfg} {b b' : Ir.Block} {ss : List Shape} (h : splitBlock T C b ss = some b')
    {xs ws : List Ir.Val} (e e' : Ir.Env) (hx : piecesAll ss xs = some ws) (hl : xs.length = b.params.length) :
    Rel T (splitParams C b.params ss).1 (Ir.bind b.params xs e) (Ir.bind b'.params ws e') := by
  obtain ⟨h1, h2, h3, _, _, _, _, _, _, h4, _⟩ := block_parts h
  refine params_rel C h1 (ws := ws) ?_ ?_
  · rw [bind_vals e h3 hl]; exact hx
  · rw [h4, bind_vals e' h2 (params_len C h1 hx)]

def upd (D : Dict) (r : Option Ir.Vid) (ot : Option Tree) : Dict :=
  match r, ot with
  | some r, some t => (r, t) :: D
  | _, _ => D

theorem insts_cons {T : Ir.Types} {C : Cfg} {D E : Dict} {i : Ir.Inst} {is js : List Ir.Inst}
    (h : splitInsts T C D (i :: is) = some (js, E)) :
    ∃ j1 ot j2, splitInst T C D i = some (j1, ot) ∧ D.all (fun p => p.2.avoids (written j1)) = true ∧
      C.free (written j1) = true ∧
      splitInsts T C (upd D i.res ot) is = some (j2, E) ∧ js = j1 ++ j2 := by
  simp only [splitInsts] at h
  split at h
  · cases h
  · rename_i j1 ot hi
    split at h
    · rename_i ha
      split at h
      · cases h
      · rename_i j2 E' hr
        cases h
        exact ⟨j1, ot, j2, hi, ha.1, ha.2, hr, rfl⟩
    · cases h

theorem rel_after {F : Ir.Fixed} {B : Ir.Tables} {D : Dict} {e e' e1 : Ir.Env} {m m1 : Ir.Mem} {i : Ir.Inst}
    {js : List Ir.Inst} {ot : Option Tree} {v : Option Ir.Val} (R : Rel B.types D e e')
    (hav : D.all (fun p => p.2.avoids (written js)) = true) (hd : Does F B js e' m e1 m1)
    (h : ∀ r, i.res = some r → ∃ x t, v = some x ∧ ot = some t ∧ Holds B.types e1 t x) :
    Rel B.types (upd D i.res ot) (e.set i.res v) e1 := by
  have old : ∀ w t, look D w = some t → Holds B.types e1 t (e.val w) := fun w t hw =>
    (R w t hw).keep (by obtain ⟨p, hp, rfl⟩ := look_mem hw; exact List.all_eq_true.mp hav p hp) hd.kept
  intro w t hw
  cases hr : i.res with
  | none => rw [hr] at hw; exact old w t hw
  | some r =>
    obtain ⟨x, t', rfl, rfl, hh⟩ := h r hr
    rw [hr] at hw
    change look ((r, t') :: D) w = some t at hw
    rw [look_cons] at hw
    change Holds B.types e1 t (Ir.Env.val (e.insert r x) w)
    rw [Leaf.Live.val_insert]
    split at hw
    · rename_i hrw; cases hw; rw [ite_eq_left hrw]; exact hh
    · rename_i hrw; rw [ite_eq_right hrw]; exact old w t hw

end Leaf.Agg

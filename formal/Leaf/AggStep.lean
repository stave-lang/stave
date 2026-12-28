import Leaf.AggValue

set_option autoImplicit false

namespace Leaf.Agg

open A64Leaf (isScalarTy)

def zeroF : Ir.Fixed where
  fnAddr := fun _ => 0#64
  fnAt := fun _ => none
  strAddr := fun _ => 0#64
  staticAddr := fun _ => 0#64
  table := fun _ => 0#64
  pure := fun _ _ _ => fun _ => 0
  trap := fun _ _ _ => none
  other := fun _ _ _ => fun _ => 0

def LoadOk (B : Ir.Tables) (i : Ir.Inst) (e : Ir.Env) (m : Ir.Mem) : Prop :=
  (i.op = .load → ∀ j : Nat, j < (B.types.lay (i.ty.getD 0)).size →
    (m.byte ((Ir.opnd zeroF B e (i.args.getD 0 (.int 0 none))).word + BitVec.ofNat 64 j)).isSome = true) ∧
  (i.op = .threadBlock → B.selfThread = true → ∀ j : Nat, j < (B.types.lay (i.ty.getD 0)).size →
    (m.byte (m.thread + BitVec.ofNat 64 j)).isSome = true)

inductive Does (F : Ir.Fixed) (B : Ir.Tables) : List Ir.Inst → Ir.Env → Ir.Mem → Ir.Env → Ir.Mem → Prop where
  | nil {e : Ir.Env} {m : Ir.Mem} : Does F B [] e m e m
  | cons {i : Ir.Inst} {is : List Ir.Inst} {e e1 : Ir.Env} {m m1 m2 : Ir.Mem} {v : Option Ir.Val} {fill : Ir.Raw} :
      i.op ≠ .slot → Ir.act F B m fill i.op i.ty i.tys (i.args.map (Ir.opnd F B e)) = .val v m1 → LoadOk B i e m →
      Does F B is (e.set i.res v) m1 e1 m2 → Does F B (i :: is) e m e1 m2

theorem Does.kept {F : Ir.Fixed} {B : Ir.Tables} {is : List Ir.Inst} {e e1 : Ir.Env} {m m1 : Ir.Mem}
    (h : Does F B is e m e1 m1) : ∀ x, x ∉ written is → e1.val x = e.val x := by
  induction h with
  | nil => intro x _; rfl
  | @cons i is e e1 m m1 m2 v fill _ _ _ _ ih =>
    intro x hx
    unfold written at hx ih
    cases hr : i.res with
    | none =>
      rw [List.filterMap_cons, hr] at hx
      rw [ih x hx, hr]; rfl
    | some r =>
      rw [List.filterMap_cons, hr] at hx
      simp only [List.mem_cons, not_or] at hx
      rw [ih x hx.2, hr]
      cases v with
      | none => rfl
      | some y => exact (Leaf.Live.val_insert ..).trans (ite_eq_right fun h => hx.1 h.symm)

def Rel (T : Ir.Types) (D : Dict) (e e' : Ir.Env) : Prop := ∀ v t, look D v = some t → Holds T e' t (e.val v)

section Opnds

variable {B : Ir.Tables} {D : Dict} {e e' : Ir.Env} (R : Rel B.types D e e')

include R

theorem holds_tree {o : Ir.Opnd} {t : Tree} (h : treeOf D o = some t) (F : Ir.Fixed) :
    Holds B.types e' t (Ir.opnd F B e o) := by
  cases o with
  | val v => exact R v t h
  | int z ty => cases h; exact .one rfl
  | _ => cases h

theorem ev_one {o o' : Ir.Opnd} (h : oneOf D o = some o') (F : Ir.Fixed) : ev B.types e' o' = some (Ir.opnd F B e o) := by
  unfold oneOf at h
  split at h
  · rename_i x hx
    cases h
    have := holds_tree R hx F
    cases this with
    | one h => exact h
  · cases h

theorem all_ones {os os' : List Ir.Opnd} (h : allOf (oneOf D) os = some os') (F : Ir.Fixed) :
    os'.map (Ir.opnd F B e') = os.map (Ir.opnd F B e) := by
  induction os generalizing os' with
  | nil => cases h; rfl
  | cons o os ih =>
    simp only [allOf] at h
    split at h
    · rename_i y ys h1 h2
      cases h
      rw [List.map_cons, List.map_cons, ih h2, ev_opnd (ev_one R h1 F) F]
    · cases h

theorem all_trees {os : List Ir.Opnd} {ts : List Tree} (h : allOf (treeOf D) os = some ts) (F : Ir.Fixed) :
    Holds B.types e' (Tree.ofList ts) (.agg (os.map (Ir.opnd F B e))) := by
  induction os generalizing ts with
  | nil => cases h; exact .nil
  | cons o os ih =>
    simp only [allOf] at h
    split at h
    · rename_i y ys h1 h2
      cases h
      exact .cons (holds_tree R h1 F) (ih h2)
    · cases h

end Opnds

theorem all_first {α β : Type} {f : α → Option β} {a : α} {as : List α} {bs : List β} (h : allOf f (a :: as) = some bs) :
    ∃ b cs, f a = some b ∧ bs = b :: cs := by
  simp only [allOf] at h
  split at h
  · rename_i y ys h1 _; cases h; exact ⟨y, ys, h1, rfl⟩
  · cases h

theorem all_empty {α β : Type} {f : α → Option β} {bs : List β} (h : allOf f [] = some bs) : bs = [] := by cases h; rfl

theorem look_mem {D : Dict} {v : Ir.Vid} {t : Tree} (h : look D v = some t) : ∃ p ∈ D, p.2 = t := by
  unfold look at h
  cases hf : D.find? (fun p => p.1 == v) with
  | none => rw [hf] at h; cases h
  | some p => rw [hf] at h; cases h; exact ⟨p, List.mem_of_find?_eq_some hf, rfl⟩

theorem tree_avoids {D : Dict} {ws : List Ir.Vid} (h : D.all (fun p => p.2.avoids ws) = true) {o : Ir.Opnd} {t : Tree}
    (ho : treeOf D o = some t) : t.avoids ws = true := by
  cases o with
  | val v =>
    obtain ⟨p, hp, rfl⟩ := look_mem ho
    exact List.all_eq_true.mp h p hp
  | int z ty => cases ho; rfl
  | _ => cases ho

theorem one_avoids {D : Dict} {ws : List Ir.Vid} (h : D.all (fun p => p.2.avoids ws) = true) {o o' : Ir.Opnd}
    (ho : oneOf D o = some o') : ∀ x, o' = .val x → x ∉ ws := by
  unfold oneOf at ho
  split at ho
  · rename_i y hy
    cases ho
    have := tree_avoids h hy
    intro x hx
    subst hx
    simpa [Tree.avoids, Tree.flat] using this
  · cases ho

theorem act_plain {F : Ir.Fixed} {B : Ir.Tables} {m m1 : Ir.Mem} {fill : Ir.Raw} {op : Ir.Op} {ty : Option Ir.Ty}
    {tys : List (Option Ir.Ty)} {as : List Ir.Val} {v : Option Ir.Val} (hop : gives op = true)
    (h : Ir.act F B m fill op ty tys as = .val v m1) : (∃ x, v = some x) ∧ m1 = m := by
  unfold Ir.act at h
  dsimp only at h
  split at h
  · unfold Ir.Fixed.lanes at h
    dsimp only at h
    split at h
    · cases h
    · cases h; exact ⟨⟨_, rfl⟩, rfl⟩
  · cases op <;> simp only [gives, Bool.false_eq_true] at hop <;> dsimp only at h
    all_goals first
      | (cases h; exact ⟨⟨_, rfl⟩, rfl⟩)
      | (split at h <;> first | (cases h; exact ⟨⟨_, rfl⟩, rfl⟩) | cases h)
      | (unfold Ir.loadAt at h; split at h <;> first | (cases h; exact ⟨⟨_, rfl⟩, rfl⟩) | cases h)
      | (unfold Ir.loadAt at h; repeat' split at h
         all_goals first | (cases h; exact ⟨⟨_, rfl⟩, rfl⟩) | cases h)

theorem act_quiet {F : Ir.Fixed} {B : Ir.Tables} {m m1 : Ir.Mem} {fill : Ir.Raw} {op : Ir.Op} {ty : Option Ir.Ty}
    {tys : List (Option Ir.Ty)} {as : List Ir.Val} {v : Option Ir.Val} (hop : quiet op = true)
    (h : Ir.act F B m fill op ty tys as = .val v m1) : m1.live = m.live := by
  cases op <;> simp only [quiet, Bool.false_eq_true] at hop
  · change Ir.storeAt _ _ _ _ _ = _ at h
    unfold Ir.storeAt at h
    split at h
    · cases h
    · cases h; exact A64Leaf.mem_live_write ..
  · unfold Ir.act at h
    dsimp only at h
    split at h
    · unfold Ir.Fixed.lanes at h
      dsimp only at h
      split at h <;> cases h
      rfl
    · split at h <;> cases h
      rfl
  · cases h

theorem act_calm {F : Ir.Fixed} {B : Ir.Tables} {m : Ir.Mem} {fill : Ir.Raw} {op : Ir.Op} {ty : Option Ir.Ty}
    {tys : List (Option Ir.Ty)} {as : List Ir.Val} (hop : gives op = true ∨ quiet op = true) :
    (∀ g xs st, Ir.act F B m fill op ty tys as ≠ .call g xs st) ∧ ∀ o xs, Ir.act F B m fill op ty tys as ≠ .ask o xs := by
  constructor
  · intro g xs st h
    unfold Ir.act at h
    dsimp only at h
    split at h
    · unfold Ir.Fixed.lanes at h
      dsimp only at h
      split at h <;> cases h
    · cases op <;> simp only [gives, quiet, Bool.false_eq_true, or_self] at hop <;> dsimp only at h
      all_goals first
        | cases h
        | (split at h <;> cases h)
        | (unfold Ir.loadAt at h; split at h <;> cases h)
        | (unfold Ir.storeAt at h; split at h <;> cases h)
        | (unfold Ir.loadAt at h; repeat' split at h
           all_goals cases h)
  · intro o xs h
    unfold Ir.act at h
    dsimp only at h
    split at h
    · unfold Ir.Fixed.lanes at h
      dsimp only at h
      split at h <;> cases h
    · cases op <;> simp only [gives, quiet, Bool.false_eq_true, or_self] at hop <;> dsimp only at h
      all_goals first
        | cases h
        | (split at h <;> cases h)
        | (unfold Ir.loadAt at h; split at h <;> cases h)
        | (unfold Ir.storeAt at h; split at h <;> cases h)
        | (unfold Ir.loadAt at h; repeat' split at h
           all_goals cases h)

end Leaf.Agg

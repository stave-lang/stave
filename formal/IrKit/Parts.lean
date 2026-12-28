import IrKit.Form
set_option autoImplicit false

namespace Ir

open Tab Duo

def Types.wordy (T : Types) (t : Ty) : Bool := match T.key t with | .int s w => !s && w.bits == 64 | _ => false

def Half.says (h : Half) (p : Ty → Bool) (t : Tm) : Bool :=
  h.env.toList.any fun q => q.2.same t && match h.tys[q.1]? with | some u => p u | none => false

section
variable {F : Fixed} {T : Tables} {M : Module} {n : Nat} {φ : Nat → Val} {h : Half} {f : Frame} {tab : Tab}

theorem says_spec {p : Ty → Bool} {t : Tm} (o : HalfOk F T M n φ h f) (hf : f.Fine M) (hT : M.tab = T) (s : h.says p t = true) :
    t.eval F T φ = .int 0 ∨ ∃ u, p u = true ∧ T.types.ok u (t.eval F T φ) := by
  simp only [Half.says, List.any_eq_true, Bool.and_eq_true] at s
  obtain ⟨⟨v, w⟩, hm, hs, ht⟩ := s
  have hm := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hm
  obtain ⟨_, e⟩ := o.env v w hm
  rw [← Tm.same_eq hs, ← e]
  split at ht
  · rename_i u hu
    cases hx : f.env[v]? with
    | none => left; simp only [Env.val, Std.TreeMap.getD_eq_getD_getElem?, hx, Option.getD_none]
    | some y =>
      right
      refine ⟨u, ht, ?_⟩
      have : f.env.val v = y := by simp only [Env.val, Std.TreeMap.getD_eq_getD_getElem?, hx, Option.getD_some]
      rw [this, ← hT]
      refine hf.typed v y u hx ?_
      rw [o.tys, typeMap_get] at hu
      simp only [Module.tyOf, o.fn, o.body, Option.bind_some, hu]
  · cases ht

theorem word_back {v : Val} (h : v = .int 0 ∨ ∃ u, T.types.wordy u = true ∧ T.types.ok u v) : Val.int (v.word.toNat : Int) = v := by
  rcases h with rfl | ⟨u, h1, h2⟩
  · rfl
  · unfold Types.wordy at h1
    split at h1
    · rename_i s w hk
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h1
      obtain ⟨z, rfl, h3⟩ := ok_int h2 hk
      rw [h1.1, h1.2] at h3
      simp only [IT.fits, IT.lo, IT.hi, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at h3
      congr 1
      show ((BitVec.ofInt 64 z).toNat : Int) = z
      rw [BitVec.toNat_ofInt]
      omega
    · cases h1

def Tm.placed : Tm → Bool
  | .off _ _ | .elem _ _ _ | .app .slicePtr _ _ _ => true
  | _ => false

theorem placed_back {t : Tm} (h : t.placed = true) : Val.addr (t.eval F T φ).word = t.eval F T φ := by
  unfold Tm.placed at h
  split at h <;> first | rfl | cases h

def Tm.count : Tm → Bool
  | .int z => decide (0 ≤ z) && decide (z < 2 ^ 64)
  | _ => false

theorem count_back {t : Tm} (h : t.count = true) : Val.int ((t.eval F T φ).word.toNat : Int) = t.eval F T φ := by
  unfold Tm.count at h
  split at h
  · rename_i z
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Tm.eval]
    congr 1
    show ((BitVec.ofInt 64 z).toNat : Int) = z
    rw [BitVec.toNat_ofInt]
    omega
  · cases h

def partOf (T : Tables) (tab : Tab) (a b : Half) (op : Op) (t : Tm) : Option Tm :=
  match op, tab.peel t with
  | .sliceLen, .app .sliceMake _ _ [_, n] => if n.count || a.says T.types.wordy n || b.says T.types.wordy n then some n else none
  | .slicePtr, .app .sliceMake _ _ [p, _] => if (tab.peel p).placed then some p else none
  | _, _ => none

theorem partOf_spec {A B : Module} {a b : Half} {g : Frame} {op : Op} {t u : Tm} (ht : Fit F T tab φ) (oa : HalfOk F T A tab.size φ a f)
    (ob : HalfOk F T B tab.size φ b g) (hf : f.Fine A) (hg : g.Fine B) (hA : A.tab = T) (hB : B.tab = T) (up : t.upto tab.size = true)
    (h : partOf T tab a b op t = some u) (ty : Option Ty) (tys : List (Option Ty)) :
    op.pure = true ∧ u.upto tab.size = true ∧ got F T op ty tys [t.eval F T φ] = .val (some (u.eval F T φ)) := by
  have e := peel_eval ht t
  have q := peel_upto ht t up
  unfold partOf at h
  split at h
  · rename_i ty' tys' p n hp
    rw [hp] at e q
    simp only [Tm.upto, Tm.uptos, Bool.and_eq_true] at q
    split at h
    · rename_i hc
      cases h
      refine ⟨rfl, q.2.1, ?_⟩
      have back : Val.int ((u.eval F T φ).word.toNat : Int) = u.eval F T φ := by
        rw [Bool.or_eq_true, Bool.or_eq_true] at hc
        rcases hc with (hc | hc) | hc
        · exact count_back hc
        · exact word_back (T := T) (says_spec oa hf hA hc)
        · exact word_back (T := T) (says_spec ob hg hB hc)
      rw [← e, ← back]
      exact got_len (a := (p.eval F T φ).word) rfl
    · cases h
  · rename_i ty' tys' p n hp
    rw [hp] at e q
    simp only [Tm.upto, Tm.uptos, Bool.and_eq_true] at q
    split at h
    · rename_i hc
      cases h
      refine ⟨rfl, q.1, ?_⟩
      have back := placed_back (F := F) (T := T) (φ := φ) hc
      rw [peel_eval ht] at back
      rw [← e, ← back]
      rfl
    · cases h
  · cases h

end

def partTop (T : Tables) (x : Cfg) (a : Inst) : Option Cfg :=
  match a.res, a.args with
  | some r, [.val v] => match x.top.env[v]? with
    | some t => (partOf T x.tab x.top x.out a.op t).map fun u =>
        { x with top := { x.top with blk := x.top.blk, pos := x.top.pos + 1, env := x.top.env.insert r u } }
    | none => none
  | _, _ => none

def partOut (T : Tables) (x : Cfg) (a : Inst) : Option Cfg :=
  match a.res, a.args with
  | some r, [.val v] => match x.out.env[v]? with
    | some t => (partOf T x.tab x.top x.out a.op t).map fun u =>
        { x with out := { x.out with blk := x.out.blk, pos := x.out.pos + 1, env := x.out.env.insert r u } }
    | none => none
  | _, _ => none

section
variable {K : Duo} {x x' : Cfg} {φ : Nat → Val} {f g : Frame} {fs : List Frame}

theorem partTop_spec {a : Inst} (sh : Shows K x φ f fs g) (tab : K.A.tab = K.B.tab) (hf : f.Fine K.A) (hg : g.Fine K.B)
    (hs : partTop K.A.tab x a = some x') :
    a.op.pure = true ∧ ∃ v, got K.W.toFixed K.A.tab a.op a.ty a.tys (a.args.map (opnd K.W.toFixed K.A.tab f.env)) = .val v ∧
      Shows K x' φ (f.after a.res v) fs g := by
  unfold partTop at hs
  split at hs
  · rename_i r v hr ha
    split at hs
    · rename_i t ht
      simp only [Option.map_eq_some_iff] at hs
      obtain ⟨u, hu, rfl⟩ := hs
      obtain ⟨up, e⟩ := sh.top.env v t ht
      obtain ⟨h1, h2, h3⟩ := partOf_spec sh.fit sh.top sh.out hf hg rfl tab.symm up hu a.ty a.tys
      refine ⟨h1, some (u.eval K.W.toFixed K.A.tab φ), ?_, ?_⟩
      · rw [ha]
        simp only [List.map_cons, List.map_nil, opnd]
        rw [e]; exact h3
      · refine sh.moveTop (tab' := x.tab) (ψ := φ) ⟨sh.fit, fun _ _ => rfl, Nat.le_refl _, ?_, rfl, rfl⟩ rfl rfl
        exact sh.top.assign h2 rfl (by simp only [Frame.after, Env.set, hr, sh.top.blk, sh.top.pos])
    · cases hs
  · cases hs

theorem partOut_spec {a : Inst} (sh : Shows K x φ f fs g) (tab : K.A.tab = K.B.tab) (hf : f.Fine K.A) (hg : g.Fine K.B)
    (hs : partOut K.A.tab x a = some x') :
    a.op.pure = true ∧ ∃ v, got K.W.toFixed K.A.tab a.op a.ty a.tys (a.args.map (opnd K.W.toFixed K.A.tab g.env)) = .val v ∧
      Shows K x' φ f fs (g.after a.res v) := by
  unfold partOut at hs
  split at hs
  · rename_i r v hr ha
    split at hs
    · rename_i t ht
      simp only [Option.map_eq_some_iff] at hs
      obtain ⟨u, hu, rfl⟩ := hs
      obtain ⟨up, e⟩ := sh.out.env v t ht
      obtain ⟨h1, h2, h3⟩ := partOf_spec sh.fit sh.top sh.out hf hg rfl tab.symm up hu a.ty a.tys
      refine ⟨h1, some (u.eval K.W.toFixed K.A.tab φ), ?_, ?_⟩
      · rw [ha]
        simp only [List.map_cons, List.map_nil, opnd]
        rw [e]; exact h3
      · refine sh.moveOut (tab' := x.tab) (ψ := φ) ⟨sh.fit, fun _ _ => rfl, Nat.le_refl _, ?_, rfl, rfl⟩ rfl
        exact sh.out.assign h2 rfl (by simp only [Frame.after, Env.set, hr, sh.out.blk, sh.out.pos])
    · cases hs
  · cases hs

end
end Ir

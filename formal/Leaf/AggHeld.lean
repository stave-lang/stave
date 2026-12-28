import Leaf.AggRun

set_option autoImplicit false

namespace Leaf.Agg

open A64Leaf (isScalarTy ValRep)
open Leaf (Loc Abi Image Words Held ArgsHeld)

theorem word_ext {x y : BitVec 64} (h : ∀ i : Nat, i < 8 → (x >>> (8 * i)).setWidth 8 = (y >>> (8 * i)).setWidth 8) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have := congrArg (fun z : BitVec 8 => z.getLsbD (b % 8)) (h (b / 8) (by omega))
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight] at this
  have h1 : 8 * (b / 8) + b % 8 = b := by omega
  have h2 : b % 8 < 8 := Nat.mod_lt _ (by decide)
  simpa [h1, h2] using this

theorem image_unique {cs : Ir.Cells} {ws ws' : List (BitVec 64)} (h : Image cs ws) (h' : Image cs ws')
    (hall : ∀ j : Nat, j < 8 * ws.length → ∃ b, cs[j]? = some (some b)) : ws = ws' := by
  have hl : ws.length = ws'.length := h.1.trans h'.1.symm
  refine List.ext_getElem hl fun n h1 h2 => word_ext fun i hi => ?_
  obtain ⟨b, hb⟩ := hall (8 * n + i) (by omega)
  have e1 : (8 * n + i) / 8 = n := by omega
  have e2 : (8 * n + i) % 8 = i := by omega
  have a := h.2 (8 * n + i) b ws[n] hb (by rw [e1]; exact List.getElem?_eq_getElem h1)
  have a' := h'.2 (8 * n + i) b ws'[n] hb (by rw [e1]; exact List.getElem?_eq_getElem h2)
  rw [e2] at a a'
  exact a.trans a'.symm

theorem list_kind : ∀ ss : List Shape, Shape.ofList ss ≠ .fat ∧ ∀ t, Shape.ofList ss ≠ .one t
  | [] => ⟨nofun, nofun⟩
  | _ :: _ => ⟨nofun, nofun⟩

theorem shape_one {T : Ir.Types} {n : Nat} {t t' : Ir.Ty} (h : shapeOf T n t = some (.one t')) :
    t' = t ∧ isScalarTy T t = true := by
  cases n with
  | zero => cases h
  | succ n =>
    simp only [shapeOf] at h
    split at h
    · rename_i hs; cases h; exact ⟨rfl, hs⟩
    · split at h
      · split at h <;> cases h
      · split at h <;> cases h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨_, _, h⟩ := h
        exact absurd h ((list_kind _).2 _)
      · split at h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨_, _, h⟩ := h
          exact absurd h ((list_kind _).2 _)
        · cases h
      · split at h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨_, _, h⟩ := h
          exact absurd h ((list_kind _).2 _)
        · cases h
      · cases h

theorem shape_fat {T : Ir.Types} {n : Nat} {t : Ir.Ty} (h : shapeOf T n t = some .fat) :
    ∃ s u, (T.key t = .ref s u ∨ T.key t = .ptr s u) ∧ T.wide u = true ∧ (T.lay t).size = 16 := by
  cases n with
  | zero => cases h
  | succ n =>
    simp only [shapeOf] at h
    split at h
    · cases h
    · split at h
      · rename_i s u hk
        split at h
        · rename_i hw
          simp only [Bool.and_eq_true, beq_iff_eq] at hw
          exact ⟨s, u, .inl hk, hw⟩
        · cases h
      · rename_i s u hk
        split at h
        · rename_i hw
          simp only [Bool.and_eq_true, beq_iff_eq] at hw
          exact ⟨s, u, .inr hk, hw⟩
        · cases h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨_, _, h⟩ := h
        exact absurd h (list_kind _).1
      · split at h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨_, _, h⟩ := h
          exact absurd h (list_kind _).1
        · cases h
      · split at h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨_, _, h⟩ := h
          exact absurd h (list_kind _).1
        · cases h
      · cases h

theorem fat_words {T : Ir.Types} {t u : Ir.Ty} {s : Bool} (hk : T.key t = .ref s u ∨ T.key t = .ptr s u)
    (hw : T.wide u = true) (hz : (T.lay t).size = 16) {v : Ir.Val} {ws : List (BitVec 64)} (h : Words T t v ws) :
    ∃ a n, v = .fat a n ∧ ws = [a, n] := by
  have hs : isScalarTy T t = false := by
    unfold isScalarTy
    rcases hk with h | h <;> simp [h, hw]
  unfold Words at h
  rw [ite_eq_right (by rw [hs]; decide)] at h
  obtain ⟨hok, him⟩ := h
  obtain ⟨a, n, rfl⟩ : ∃ a n, v = .fat a n := by
    unfold Ir.Types.ok Ir.Types.depth Ir.Types.has at hok
    rcases hk with hk | hk <;> rw [hk] at hok <;> cases v <;> simp [hw] at hok ⊢
  have h2 := words_slice hk hw hz a n
  unfold Words at h2
  rw [ite_eq_right (by rw [hs]; decide)] at h2
  refine ⟨a, n, rfl, ?_⟩
  refine image_unique him h2.2 fun j hj => ?_
  have hl := him.1.trans h2.2.1.symm
  have hst : T.store t (.fat a n) = Ir.cells ([a, n].flatMap fun w => Ir.bytes 8 w.toNat) := by
    have hl : (Ir.cells (Ir.bytes 8 a.toNat ++ Ir.bytes 8 n.toNat)).length = 16 := by simp [Ir.cells, bytes_length]
    have e : [a, n].flatMap (fun w => Ir.bytes 8 w.toNat) = Ir.bytes 8 a.toNat ++ Ir.bytes 8 n.toNat := by simp
    rw [e]
    unfold Ir.Types.store Ir.Types.depth Ir.Types.encode
    dsimp only
    rcases hk with h | h <;> rw [h, hz] <;> dsimp only <;> rw [ite_eq_left hw] <;>
      simp [Ir.fit, hl, List.take_of_length_le]
  rw [hst]
  have hlen : ([a, n].flatMap fun w => Ir.bytes 8 w.toNat).length = 16 := by simp [bytes_length]
  rw [hl] at hj
  simp only [List.length_cons, List.length_nil] at hj
  exact ⟨([a, n].flatMap fun w => Ir.bytes 8 w.toNat)[j]'(by omega), by
    unfold Ir.cells
    rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl⟩

def regRead {Reg : Type} (g : Reg → BitVec 64) : Loc Reg → Option (BitVec 64)
  | .reg r => some (g r)
  | .mem _ => none

theorem read_regs {Reg : Type} (g : Reg → BitVec 64) : ∀ rs : List Reg, readAll (regRead g) (rs.map .reg) = some (rs.map g)
  | [] => rfl
  | r :: rs => by
    have := read_regs g rs
    unfold readAll at this ⊢
    rw [List.map_cons, List.mapM_cons, this]
    rfl

theorem rep_ptr {T : Ir.Types} {t : Ir.Ty} (h : isPtr T t = true) {a w : BitVec 64} : ValRep T t (.addr a) w ↔ w = a := by
  obtain ⟨s, u, hk, hw, _⟩ := ptr_key h
  unfold ValRep
  rw [hk]
  exact ⟨fun h => h.2, fun h => ⟨hw, h⟩⟩

theorem rep_len {T : Ir.Types} {t : Ir.Ty} (h : isLen T t = true) {n w : BitVec 64} :
    ValRep T t (.int n.toNat) w ↔ w = n := by
  have hk := (len_key h).1
  have e : BitVec.ofInt 64 (n.toNat : Int) = n := by
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  unfold ValRep
  rw [hk]
  simp only [e]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have := n.isLt
  simp only [Ir.IT.fits, Ir.IT.lo, Ir.IT.hi, Ir.IntW.bits, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem flat_cases {T : Ir.Types} {t : Ir.Ty} (h : (flatOf T t).isSome = true) :
    (flatOf T t = some 1 ∧ shapeOf T 6 t = some (.one t) ∧ isScalarTy T t = true) ∨
      (flatOf T t = some 2 ∧ shapeOf T 6 t = some .fat) := by
  unfold flatOf at h ⊢
  split at h
  · rename_i t' hs
    obtain ⟨rfl, hsc⟩ := shape_one hs
    exact .inl ⟨rfl, hs, hsc⟩
  · rename_i hs; exact .inr ⟨rfl, hs⟩
  · cases h

theorem args_words {Reg : Type} {T : Ir.Types} {C : Cfg} {g : Reg → BitVec 64} (hk : C.kit.ok T = true) :
    ∀ {ts : List Ir.Ty} {vs : List Ir.Val} {ss : List Shape} {rs : List Reg},
      ArgsHeld (regRead g) T ts vs (argLocs T rs ts) → allOf (shapeOf T 6) ts = some ss →
      (∀ t ∈ ts, (flatOf T t).isSome = true) →
      ∃ ws, piecesAll ss vs = some ws ∧ ws.length ≤ rs.length ∧ ∀ (k : Nat) (t : Ir.Ty) (v : Ir.Val) (r : Reg),
        (ss.flatMap (·.types C))[k]? = some t → ws[k]? = some v → rs[k]? = some r → ValRep T t v (g r)
  | [], [], ss, rs, _, hs, _ => by
    cases hs
    exact ⟨[], rfl, Nat.zero_le _, fun k t v r h => by cases h⟩
  | [], _ :: _, _, _, h, _, _ => by cases h.1
  | _ :: _, [], _, _, h, _, _ => by cases h.1
  | t :: ts, v :: vs, ss, rs, H, hs, hf => by
    obtain ⟨s, ss', h1, rfl⟩ := all_first hs
    have hs' : allOf (shapeOf T 6) ts = some ss' := by
      simp only [allOf, h1] at hs
      split at hs
      · rename_i _ ys e1 e2; cases e1; cases hs; exact e2
      · cases hs
    have h0 : Held (regRead g) T t v ((rs.take (lenOf T t)).map .reg) := H.2.2 0 t v _ rfl rfl rfl
    have Hr : ArgsHeld (regRead g) T ts vs (argLocs T (rs.drop (lenOf T t)) ts) :=
      ⟨Nat.succ.inj H.1, Nat.succ.inj H.2.1, fun k t v p a b c => H.2.2 (k + 1) t v p a b c⟩
    obtain ⟨ws, h2, h3, h4⟩ := args_words hk (C := C) Hr hs' fun t ht => hf t (List.mem_cons_of_mem _ ht)
    obtain ⟨xs, hx1, hx2⟩ := h0
    rw [read_regs] at hx1
    cases hx1
    rcases flat_cases (hf t List.mem_cons_self) with ⟨f1, f2, f3⟩ | ⟨f1, f2⟩
    · unfold lenOf at hx2 h3 h4
      rw [f1] at hx2 h3 h4
      cases h1.symm.trans f2
      unfold Words at hx2
      rw [ite_eq_left f3] at hx2
      obtain ⟨w, hw, hr⟩ := hx2
      cases rs with
      | nil => cases hw
      | cons r rs =>
        cases hw
        refine ⟨v :: ws, by simp only [piecesAll, pieces, h2]; rfl, Nat.succ_le_succ h3, fun k t' v' r' a b c => ?_⟩
        cases k with
        | zero => cases a; cases b; cases c; exact hr
        | succ k => exact h4 k t' v' r' a b c
    · unfold lenOf at hx2 h3 h4
      rw [f1] at hx2 h3 h4
      cases h1.symm.trans f2
      obtain ⟨s, u, hkey, hw, hz⟩ := shape_fat f2
      obtain ⟨a, n, rfl, he⟩ := fat_words hkey hw hz hx2
      simp only [Kit.ok, Bool.and_eq_true] at hk
      cases rs with
      | nil => cases he
      | cons r1 rs =>
        cases rs with
        | nil => cases he
        | cons r2 rs =>
          cases he
          refine ⟨_ :: _ :: ws, by simp only [piecesAll, pieces, h2]; rfl, Nat.succ_le_succ (Nat.succ_le_succ h3),
            fun k t' v' r' a b c => ?_⟩
          cases k with
          | zero => cases a; cases b; cases c; exact (rep_ptr hk.1.2).mpr rfl
          | succ k =>
            cases k with
            | zero => cases a; cases b; cases c; exact (rep_len hk.1.1.2).mpr rfl
            | succ k => exact h4 k t' v' r' a b c

theorem ret_words {Reg : Type} {T : Ir.Types} {C : Cfg} {g : Reg → BitVec 64} (hk : C.kit.ok T = true) {t : Ir.Ty}
    {s : Shape} {v : Ir.Val} {vs : List Ir.Val} {rs : List Reg} (hf : (flatOf T t).isSome = true)
    (hs : shapeOf T 6 t = some s) (hp : pieces s v = some vs) (hl : 2 ≤ rs.length)
    (H : ∀ (w : Nat) (t' : Ir.Ty) (x : Ir.Val) (r : Reg), (s.types C)[w]? = some t' → vs[w]? = some x →
      (rs.take (lenOf T t))[w]? = some r → ValRep T t' x (g r)) :
    Held (regRead g) T t v ((rs.take (lenOf T t)).map .reg) := by
  obtain ⟨r1, r2, rs, rfl⟩ : ∃ r1 r2 rs', rs = r1 :: r2 :: rs' := by
    match rs, hl with
    | r1 :: r2 :: rs', _ => exact ⟨r1, r2, rs', rfl⟩
  refine ⟨_, read_regs g _, ?_⟩
  rcases flat_cases hf with ⟨f1, f2, f3⟩ | ⟨f1, f2⟩
  · unfold lenOf at H ⊢
    rw [f1] at H ⊢
    cases hs.symm.trans f2
    simp only [pieces, Option.some.injEq] at hp
    subst hp
    unfold Words
    rw [ite_eq_left f3]
    exact ⟨_, rfl, H 0 t v r1 rfl rfl rfl⟩
  · unfold lenOf at H ⊢
    rw [f1] at H ⊢
    cases hs.symm.trans f2
    obtain ⟨s, u, hkey, hw, hz⟩ := shape_fat f2
    simp only [Kit.ok, Bool.and_eq_true] at hk
    cases v <;> simp only [pieces, Option.some.injEq, reduceCtorEq] at hp
    subst hp
    have e1 := (rep_ptr hk.1.2).mp (H 0 _ _ r1 rfl rfl rfl)
    have e2 := (rep_len hk.1.1.2).mp (H 1 _ _ r2 rfl rfl rfl)
    change Words T t _ [g r1, g r2]
    rw [e1, e2]
    exact words_slice hkey hw hz _ _

theorem types_kit {C D : Cfg} (h : C.kit = D.kit) (s : Shape) : s.types C = s.types D := by
  induction s with
  | one t => rfl
  | fat => simp only [Shape.types, h]
  | nil => rfl
  | cons a b ih1 ih2 => simp only [Shape.types, ih1, ih2]

theorem params_types (C : Cfg) : ∀ {ps : List (Ir.Vid × Ir.Ty)} {ss : List Shape}, ps.length = ss.length →
    (splitParams C ps ss).2.map Prod.snd = ss.flatMap (·.types C)
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | (v, t) :: ps, s :: ss, h => by
    simp only [splitParams, List.map_append, List.flatMap_cons, params_types C (Nat.succ.inj h)]
    congr 1
    unfold paramList
    refine List.map_snd_zip ?_
    rw [List.length_map, (param_flat C v s).1]
    exact Nat.le_refl _

theorem all_at {α β : Type} {f : α → Option β} : ∀ {as : List α} {bs : List β}, allOf f as = some bs →
    ∀ (i : Nat) (a : α), as[i]? = some a → ∃ b, bs[i]? = some b ∧ f a = some b
  | [], _, _, _, _, h => by cases h
  | x :: xs, bs, h, i, a, ha => by
    simp only [allOf] at h
    split at h
    · rename_i y ys h1 h2
      cases h
      cases i with
      | zero => cases ha; exact ⟨y, rfl, h1⟩
      | succ i => exact all_at h2 i a ha
    · cases h

theorem all_map {α β γ : Type} {f : β → Option γ} {g : α → β} : ∀ (as : List α),
    allOf (fun a => f (g a)) as = allOf f (as.map g)
  | [] => rfl
  | a :: as => by simp only [allOf, List.map_cons, all_map as]

theorem not_hidden {T : Ir.Types} {n : Nat} {h : Ir.Head} (hp : plain T h = true) : hidden T n h = false := by
  simp only [plain, Bool.and_eq_true, List.all_eq_true] at hp
  unfold hidden
  split
  · rename_i t ht
    have := hp.2 t (by rw [ht]; exact List.mem_singleton_self t)
    cases h : flatOf T t with
    | none => rw [h] at this; cases this
    | some _ => rfl
  · rfl

end Leaf.Agg

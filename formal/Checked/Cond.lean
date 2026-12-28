import Checked.Operand

/-! # Conditions: `strip_nots`, `compare`, `bool_const`, `cond`, `push_subsat` -/

namespace Checked

open W128

/-- The compare ops as wcheck numbers them. -/
def RelB : Nat → Int → Int → Bool
  | 0, a, b => decide (a < b) | 1, a, b => decide (a ≥ b) | 2, a, b => decide (a ≤ b)
  | 3, a, b => decide (a > b) | 4, a, b => decide (a = b) | 5, a, b => decide (a ≠ b) | _, _, _ => false

theorem relOf_le {op : Op} (h : Cx.relOf op ≠ 255) : Cx.relOf op ≤ 5 := by
  cases op <;> simp [Cx.relOf] at h ⊢

theorem dec_neg {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ ¬ q) : decide p = !decide q := by
  rw [← decide_not]; exact decide_eq_decide.mpr h

theorem relB_neg {r : Nat} (h : r ≤ 5) (a b : Int) : RelB (Cx.negRel r) a b = !RelB r a b := by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> exact dec_neg (by omega)

theorem instSem_cmp {M : Module} {fn : Fn} {I : Inst} {a b : Int} (h : Cx.relOf I.op ≠ 255) :
    instSem M fn I [.int a, .int b] = .val (.bool (RelB (Cx.relOf I.op) a b)) := by
  cases hop : I.op <;> simp [Cx.relOf, hop] at h <;> simp [instSem, hop, RelB, Cx.relOf]

theorem instSem_not_bool {M : Module} {fn : Fn} {I : Inst} {b : Bool} (h : I.op = .not) :
    instSem M fn I [.bool b] = .val (.bool !b) := by simp [instSem, h]

theorem instSem_not_other {M : Module} {fn : Fn} {I : Inst} {x : Val} (h : I.op = .not) (h1 : ∀ b, x ≠ .bool b)
    (h2 : ∀ z, x ≠ .int z) : instSem M fn I [x] = .stuck := by
  cases x <;> simp_all [instSem]

theorem not_int_cases {M : Module} {fn : Fn} {I : Inst} {z : Int} (h : I.op = .not) :
    (instSem M fn I [.int z] = .any ∧ (resInt M fn I).isSome = true) ∨ instSem M fn I [.int z] = .stuck ∨
    (∃ k, I.args = [.const k] ∧ ((z = 0 ∧ instSem M fn I [.int z] = .val (.bool true)) ∨
      (z = 1 ∧ instSem M fn I [.int z] = .val (.bool false)))) := by
  by_cases h1 : (resInt M fn I).isSome = true
  · left; simp [instSem, h, h1]
  · by_cases h2 : resBool M fn I = false
    · right; left; simp [instSem, h, h1, h2]
    · cases ha : I.args with
      | nil => right; left; simp [instSem, h, h1, h2, ha]
      | cons a rest =>
        cases a with
        | const k =>
          cases rest with
          | nil =>
            by_cases z0 : z = 0
            · right; right; exact ⟨k, rfl, .inl ⟨z0, by simp [instSem, h, h1, h2, ha, z0]⟩⟩
            · by_cases z1 : z = 1
              · right; right; exact ⟨k, rfl, .inr ⟨z1, by simp [instSem, h, h1, h2, ha, z1]⟩⟩
              · right; left; simp [instSem, h, h1, h2, ha, z0, z1]
          | cons => right; left; simp [instSem, h, h1, h2, ha]
        | _ => right; left; simp [instSem, h, h1, h2, ha]

theorem instSem_subSat {M : Module} {fn : Fn} {I : Inst} {a b : Int} {t : Bool × Nat} (h : I.op = .subSat)
    (ht : resInt M fn I = some t) :
    instSem M fn I [.int a, .int b] = if inR t a ∧ inR t b then .val (.int (clamp t (a - b))) else .stuck := by
  simp [instSem, h, ht]

/-! ## Facts of executed instructions -/

section
variable {P : Prog} {I : Inst} {σ : Env} {xs : List Val}

theorem PostFact.get (h : PostFact P I σ) (hx : evalArgs P.fn σ I.args = some xs) :
    match instSem P.M P.fn I xs with
    | .val x => ∃ r, I.res = some r ∧ σ r = some x
    | .trap _ => False
    | .stuck => False
    | _ => True := by
  obtain ⟨xs', h1, h2⟩ := h; rw [hx] at h1; cases h1; exact h2

theorem PostFact.val (h : PostFact P I σ) (hx : evalArgs P.fn σ I.args = some xs) {x : Val} {v : Nat}
    (hs : instSem P.M P.fn I xs = .val x) (hr : I.res = some v) : σ v = some x := by
  have := h.get hx; rw [hs] at this
  obtain ⟨r, h1, h2⟩ := this; rw [hr] at h1; cases h1; exact h2

theorem PostFact.notStuck (h : PostFact P I σ) (hx : evalArgs P.fn σ I.args = some xs) :
    instSem P.M P.fn I xs ≠ .stuck := by
  intro e; have := h.get hx; rw [e] at this; exact this

theorem PostFact.notTrap (h : PostFact P I σ) (hx : evalArgs P.fn σ I.args = some xs) (k : StaveCore.Trap) :
    instSem P.M P.fn I xs ≠ .trap k := by
  intro e; have := h.get hx; rw [e] at this; exact this

theorem PostFact.args (h : PostFact P I σ) : ∃ xs, evalArgs P.fn σ I.args = some xs := by
  obtain ⟨xs, h1, _⟩ := h; exact ⟨xs, h1⟩

theorem resInt_int {v : Nat} {x : Val} {t : Bool × Nat} (hr : I.res = some v) (ht : resInt P.M P.fn I = some t)
    (hb : BindOk P v x) : ∃ z, x = .int z ∧ inR t z := by
  obtain ⟨ty, h1, h2⟩ := hb
  unfold resInt resTy at ht
  rw [hr] at ht
  simp only [Option.bind_some, h1] at ht
  unfold tyInt at ht
  unfold ValOk at h2
  cases e : P.M.types[ty]? with
  | none => rw [e] at ht; cases ht
  | some r =>
    rw [e] at ht h2
    simp only at ht h2
    by_cases htag : r.tag = TK_INT
    · rw [iteT htag] at ht h2; cases ht; exact h2
    · rw [iteF htag] at ht; cases ht
end

theorem intTyOf_resInt {M : Module} {w : FnWitness} {cx : Cx} (hcx : CxOk M w cx) {I : Inst} {v : Nat}
    (ht : (cx.intTyOf v).1 = true) (hr : I.res = some v) :
    resInt cx.M cx.fn I = some ((cx.intTyOf v).2.1, (cx.intTyOf v).2.2) := by
  unfold Cx.intTyOf at *
  split at ht
  · cases ht
  · rename_i hlt
    rw [iteF hlt]
    have hl : v < cx.fn.valTy.length := by rw [← hcx.hnv]; omega
    unfold resInt resTy
    rw [hr]
    simp only [Option.bind_some, List.getElem?_eq_getElem hl]
    have hvt : cx.valTy v = cx.fn.valTy[v] := by
      unfold Cx.valTy; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]; rfl
    rw [hvt] at ht ⊢
    unfold intOfTy at *
    unfold tyInt
    cases e : cx.M.types[cx.fn.valTy[v]]? with
    | none => rw [e] at ht; cases ht
    | some r =>
      rw [e] at ht
      simp only at ht ⊢
      by_cases htag : r.tag = TK_INT
      · rw [iteT htag, iteT htag]
      · rw [iteF htag] at ht; cases ht

/-! ## Following definitions from the point -/

section
variable {M : Module} {w : FnWitness} {cx : Cx} {σ0 σ : Env} {blk inst i : Nat}

/-- The defining instruction of an available value, with its fact. -/
theorem Here.defOf (H : Here M w cx σ0 blk inst i σ) {v d : Nat} {I : Inst} (hav : AvailV cx.prog v blk i)
    (hd : cx.defInst v = some d) (hI : cx.instAt d = some I) :
    PostFact cx.prog I σ ∧ I.res = some v ∧ (∀ a, Opnd.val a ∈ I.args → AvailV cx.prog a blk i) := by
  obtain ⟨bd, jd, hq⟩ := H.ok.instAt_some hI
  have ⟨ha, hr, hins, hbd⟩ := H.ok.defInst_avail hav hd hq
  exact ⟨H.post ha hbd hins, hr, fun a hm => availV_of_use H.wf ha H.inv.reach hbd hins hm⟩

theorem condVal_val {fn : Fn} {v : Nat} {β : Bool} (h : condVal fn σ (.val v) = some β) : σ v = some (.bool β) := by
  unfold condVal at h
  split at h
  · cases h; assumption
  · cases h

theorem strip_sound (H : Here M w cx σ0 blk inst i σ) : ∀ n o flip, (cx.stripNots n o flip).1 = true →
    (∀ v, o = .val v → AvailV cx.prog v blk i) → ∀ β, condVal cx.fn σ o = some β →
    condVal cx.fn σ (cx.stripNots n o flip).2.1 = some (xor β (xor flip (cx.stripNots n o flip).2.2)) ∧
    (∀ v, (cx.stripNots n o flip).2.1 = .val v → AvailV cx.prog v blk i) := by
  intro n
  induction n with
  | zero => intro o flip h; simp [Cx.stripNots] at h
  | succ n ih =>
    intro o flip h hav β hβ
    cases o with
    | val v =>
      unfold Cx.stripNots at h ⊢
      simp only at h ⊢
      cases hd : (if v < cx.nv then cx.defInst v else none) with
      | none => rw [hd] at h; simp at h
      | some d =>
        rw [hd] at h
        simp only at h ⊢
        have hd' : cx.defInst v = some d := by
          by_cases hv : v < cx.nv
          · rw [iteT hv] at hd; exact hd
          · rw [iteF hv] at hd; cases hd
        cases hI : cx.instAt d with
        | none => rw [hI] at h; simp at h
        | some I =>
          rw [hI] at h
          simp only at h ⊢
          by_cases hop : (I.op != .not) = true
          · rw [iteT hop]
            simp only
            refine ⟨by rw [hβ]; simp, hav⟩
          · rw [iteF hop] at h ⊢
            simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hop
            cases ha : I.args with
            | nil => rw [ha] at h; simp at h
            | cons a rest =>
              cases rest with
              | cons => rw [ha] at h; simp at h
              | nil =>
                rw [ha] at h
                simp only at h ⊢
                have ⟨hpost, hres, havs⟩ := H.defOf (hav v rfl) hd' hI
                have hσv := condVal_val hβ
                obtain ⟨xs, hxs⟩ := hpost.args
                rw [ha] at hxs
                obtain ⟨xa, rfl, hxa0⟩ := evalArgs_one hxs
                have hxa : evalO cx.fn σ a = some xa := hxa0
                rw [← ha] at hxs
                -- the operand's condition value
                have hca : condVal cx.fn σ a = some (!β) := by
                  by_cases hb : ∃ b, xa = .bool b
                  · obtain ⟨b, rfl⟩ := hb
                    have := hpost.val hxs (instSem_not_bool hop) hres
                    rw [hσv] at this; cases this
                    cases a with
                    | val a' => simp [evalO] at hxa; simp [condVal, hxa]
                    | const k => simp [evalO] at hxa; split at hxa <;> cases hxa
                    | func g => simp [evalO] at hxa
                    | str _ => simp [evalO] at hxa
                    | type => simp [evalO] at hxa
                  · by_cases hz : ∃ z, xa = .int z
                    · obtain ⟨z, rfl⟩ := hz
                      rcases not_int_cases (M := cx.prog.M) (fn := cx.prog.fn) (z := z) hop with
                        ⟨_, hsome⟩ | hst | ⟨k, hk, ⟨rfl, hs⟩ | ⟨rfl, hs⟩⟩
                      · exfalso
                        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hsome
                        obtain ⟨z', e, _⟩ := resInt_int hres ht (H.inv.typed v _ hσv)
                        cases e
                      · exact absurd hst (hpost.notStuck hxs)
                      · have := hpost.val hxs hs hres; rw [hσv] at this; cases this
                        rw [ha] at hk; cases hk
                        simp [condVal, hxa]
                      · have := hpost.val hxs hs hres; rw [hσv] at this; cases this
                        rw [ha] at hk; cases hk
                        simp [condVal, hxa]
                    · exfalso
                      apply hpost.notStuck hxs
                      exact instSem_not_other hop (fun b e => hb ⟨b, e⟩) (fun z e => hz ⟨z, e⟩)
                have := ih a (!flip) h (fun a' e => havs a' (by rw [ha, e]; simp)) (!β) hca
                refine ⟨?_, this.2⟩
                rw [this.1]
                cases β <;> cases flip <;> simp
    | _ => simp [Cx.stripNots, hβ]


theorem compare_sound (H : Here M w cx σ0 blk inst i σ) {cnd : Opnd} {hIn : Bool} {rel : Nat} {x y : Opnd}
    (h : cx.compare cnd hIn = .ok (rel, x, y)) (hav : ∀ v, cnd = .val v → AvailV cx.prog v blk i) {β : Bool}
    (hβ : condVal cx.fn σ cnd = some β) :
    rel ≤ 5 ∧ (∀ v, x = .val v ∨ y = .val v → AvailV cx.prog v blk i) ∧
    ∃ vx vy, evalO cx.fn σ x = some vx ∧ evalO cx.fn σ y = some vy ∧
      ∀ a b, vx = .int a → vy = .int b → RelB rel a b = (β == hIn) := by
  unfold Cx.compare at h
  simp only at h
  have hs := strip_sound H (NOT_DEPTH + 1) cnd hIn
  generalize cx.stripNots (NOT_DEPTH + 1) cnd hIn = r at h hs
  obtain ⟨r1, r2, r3⟩ := r
  cases r1 with
  | false => cases h
  | true =>
  cases r2 with
  | val v =>
    simp only at h hs
    have ⟨hc, havv⟩ := hs trivial hav β hβ
    cases hb : (cx.defInst v).bind cx.instAt with
    | none => rw [hb] at h; cases h
    | some I =>
      rw [hb] at h
      simp only at h
      obtain ⟨d, hd, hI⟩ := Option.bind_eq_some_iff.mp hb
      have ⟨hpost, hres, havs⟩ := H.defOf (havv v rfl) hd hI
      cases ha : I.args with
      | nil => rw [ha] at h; cases h
      | cons x' rest =>
        cases rest with
        | nil => rw [ha] at h; cases h
        | cons y' rest =>
          cases rest with
          | cons => rw [ha] at h; cases h
          | nil =>
            rw [ha] at h
            simp only at h
            by_cases hrel : (Cx.relOf I.op == 255) = true
            · rw [iteT hrel] at h; cases h
            · rw [iteF hrel] at h
              cases h
              have hne : Cx.relOf I.op ≠ 255 := by simpa using hrel
              have hle := relOf_le hne
              have hrl : (if r3 = true then Cx.relOf I.op else Cx.negRel (Cx.relOf I.op)) ≤ 5 := by
                cases r3 <;> simp only [Cx.negRel, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] <;> (try split) <;> omega
              refine ⟨hrl, ?_, ?_⟩
              · intro v' hv'
                apply havs v'
                rw [ha]; rcases hv' with e | e <;> simp [e]
              · obtain ⟨xs, hxs⟩ := hpost.args
                rw [ha] at hxs
                obtain ⟨vx, vy, rfl, h1, h2⟩ := evalArgs_two hxs
                rw [← ha] at hxs
                refine ⟨vx, vy, h1, h2, ?_⟩
                intro a b ea eb
                subst ea; subst eb
                have := hpost.val hxs (instSem_cmp hne) hres
                have hσ := condVal_val hc
                rw [hσ] at this
                injection this with e1
                injection e1 with e2
                cases r3
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [relB_neg hle, ← e2]
                  cases β <;> cases hIn <;> rfl
                · simp only [↓reduceIte]
                  rw [← e2]
                  cases β <;> cases hIn <;> rfl
  | _ => cases h

theorem boolConst_sound (H : Here M w cx σ0 blk inst i σ) {cnd : Opnd} {bv : Bool}
    (h : cx.boolConst cnd = some bv) (hav : ∀ v, cnd = .val v → AvailV cx.prog v blk i) {β : Bool}
    (hβ : condVal cx.fn σ cnd = some β) : β = bv := by
  unfold Cx.boolConst at h
  simp only at h
  have hs := strip_sound H (NOT_DEPTH + 1) cnd false
  generalize cx.stripNots (NOT_DEPTH + 1) cnd false = r at h hs
  obtain ⟨r1, r2, r3⟩ := r
  cases r1 with
  | false => simp at h
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h hs
    have hc := (hs trivial hav β hβ).1
    cases r2 with
    | const k =>
      simp only at h
      cases hk : cx.kst (.const k) with
      | none => rw [hk] at h; cases h
      | some c =>
        rw [hk] at h
        simp only at h
        by_cases hb : (c.hi == 0 && c.lo ≤ 1) = true
        · rw [iteT hb] at h; cases h
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
          have ht : c.toInt = c.lo.toNat := by
            unfold toInt toNat; rw [hb.1]; have := UInt64.toNat_lt c.lo; simp; omega
          have hl : c.lo.toNat ≤ 1 := by have := hb.2; simpa [UInt64.le_iff_toNat_le] using this
          have he := evalO_konst (σ := σ) hk
          simp only [condVal, he, ht] at hc
          have hlo : c.lo = 0 ∨ c.lo = 1 := by
            rcases (show c.lo.toNat = 0 ∨ c.lo.toNat = 1 by omega) with e | e
            · exact .inl (UInt64.toNat_inj.mp (by simpa using e))
            · exact .inr (UInt64.toNat_inj.mp (by simpa using e))
          rcases hlo with e | e <;> rw [e] at hc ⊢ <;> simp at hc <;> cases β <;> cases r3 <;> simp_all
        · rw [iteF hb] at h; cases h
    | _ => cases h

theorem clamp_ge {t : Bool × Nat} {z : Int} (h : z ≤ hiZ t.1 t.2) : z ≤ clamp t z := by
  unfold clamp; omega

theorem clamp_le_of_pos {t : Bool × Nat} {z : Int} (h0 : loZ t.1 t.2 = 0) (h : 0 < clamp t z) : clamp t z ≤ z := by
  unfold clamp at *; rw [h0] at *; omega

theorem push_mem {st : List Triple} {f t : Node} {w' : W128} {x : Triple} (h : x ∈ push st f t w') :
    x ∈ st ∨ x = (f, t, w') := by
  unfold push at h
  split at h
  · exact .inl h
  · simp at h; rcases h with h | h
    · exact .inl h
    · exact .inr h

theorem addRaw_sm {a b : W128} (ha : -(2 ^ 100 : Int) ≤ a.toInt ∧ a.toInt ≤ 2 ^ 100)
    (hb : -(2 ^ 100 : Int) ≤ b.toInt ∧ b.toInt ≤ 2 ^ 100) : (addRaw a b).toInt = a.toInt + b.toInt :=
  addRaw_exact a b (by omega)

theorem subRaw_sm {a b : W128} (ha : -(2 ^ 100 : Int) ≤ a.toInt ∧ a.toInt ≤ 2 ^ 100)
    (hb : -(2 ^ 100 : Int) ≤ b.toInt ∧ b.toInt ≤ 2 ^ 100) : (subRaw a b).toInt = a.toInt - b.toInt :=
  subRaw_exact a b (by omega) (by omega)

theorem negRaw_sm {a : W128} (ha : -(2 ^ 100 : Int) ≤ a.toInt ∧ a.toInt ≤ 2 ^ 100) : (negRaw a).toInt = -a.toInt :=
  negRaw_exact a (by omega)

/-! Bounds for exact `W128` arithmetic, kept out of large contexts: the kernel check of an
`omega` proof over many facts with 64- and 100-bit constants is very slow. -/

abbrev B64 (x : Int) : Prop := -(2 ^ 64 : Int) ≤ x ∧ x ≤ 2 ^ 64
abbrev B100 (x : Int) : Prop := -(2 ^ 100 : Int) ≤ x ∧ x ≤ 2 ^ 100

theorem b100 {x : Int} (h : B64 x) : B100 x := by unfold B64 B100 at *; omega
theorem b100_add {x y : Int} (hx : B64 x) (hy : B64 y) : B100 (x + y) := by unfold B64 B100 at *; omega
theorem b100_sub {x y : Int} (hx : B64 x) (hy : B64 y) : B100 (x - y) := by unfold B64 B100 at *; omega
theorem b100_sub2 {x y z : Int} (hx : B64 x) (hy : B64 y) (hz : B64 z) : B100 (x - y - z) := by
  unfold B64 B100 at *; omega
theorem b100_m1 : B100 (-1) := by unfold B100; omega

theorem subsat_lhs_fact {pyk nnk c : W128} {σ : Env} {nnn pyn : Node} {z0 : Int} {t : Bool × Nat}
    (hky : B64 pyk.toInt) (hnk : B64 nnk.toInt) (hcb : B64 c.toInt) (hc0 : 0 ≤ c.toInt)
    (hz0 : z0 = nodeInt σ nnn + nnk.toInt)
    (hhi : z0 ≤ hiZ t.1 t.2) (h : clamp t (z0 - c.toInt) ≤ nodeInt σ pyn + pyk.toInt) :
    TripleHolds σ (nnn, pyn, subRaw (addRaw pyk c) nnk) := by
  unfold TripleHolds
  simp only
  have e1 := addRaw_sm (b100 hky) (b100 hcb)
  have e2 := subRaw_sm (a := addRaw pyk c) (b := nnk) (by rw [e1]; exact b100_add hky hcb) (b100 hnk)
  rw [e2, e1]
  clear e1 e2 hky hnk hcb
  have := clamp_ge (t := t) (z := z0 - c.toInt) (by omega)
  omega

theorem subsat_rhs_fact {pxk nnk c : W128} {σ : Env} {nnn pxn : Node} {z0 : Int} {t : Bool × Nat}
    (hkx : B64 pxk.toInt) (hnk : B64 nnk.toInt) (hcb : B64 c.toInt) (_hc0 : 0 ≤ c.toInt)
    (hz0 : z0 = nodeInt σ nnn + nnk.toInt) (hlo : loZ t.1 t.2 = 0) {m1 : W128} (hm1 : m1.toInt = -1)
    (h : 0 ≤ nodeInt σ pxn + pxk.toInt ∧ nodeInt σ pxn + pxk.toInt < clamp t (z0 - c.toInt)) :
    TripleHolds σ (pxn, nnn, addRaw (subRaw (subRaw nnk c) pxk) m1) := by
  unfold TripleHolds
  simp only
  have e1 := subRaw_sm (b100 hnk) (b100 hcb)
  have e2 := subRaw_sm (a := subRaw nnk c) (b := pxk) (by rw [e1]; exact b100_sub hnk hcb) (b100 hkx)
  have e3 := addRaw_sm (a := subRaw (subRaw nnk c) pxk) (b := m1) (by rw [e2, e1]; exact b100_sub2 hnk hcb hkx)
    (by rw [hm1]; exact b100_m1)
  rw [e3, e2, e1, hm1]
  clear e1 e2 e3 hkx hnk hcb hm1
  have := clamp_le_of_pos (t := t) (z := z0 - c.toInt) hlo (by omega)
  omega

theorem pushSubsat_sound (H : Here M w cx σ0 blk inst i σ) {px py : ValOff} {sop : Opnd} {isRhs : Bool}
    {st : List Triple} (hkx : -(2 ^ 64 : Int) ≤ px.k.toInt ∧ px.k.toInt ≤ 2 ^ 64)
    (hky : -(2 ^ 64 : Int) ≤ py.k.toInt ∧ py.k.toInt ≤ 2 ^ 64)
    (hav : ∀ v, sop = .val v → AvailV cx.prog v blk i)
    (hsem : ∀ x, evalO cx.fn σ sop = some x → ∃ z, x = .int z ∧
      (isRhs = true → 0 ≤ nodeInt σ px.n + px.k.toInt ∧ nodeInt σ px.n + px.k.toInt < z) ∧
      (isRhs = false → z ≤ nodeInt σ py.n + py.k.toInt)) :
    ∀ t ∈ cx.pushSubsat px py sop isRhs st, t ∈ st ∨ TripleHolds σ t := by
  intro t ht
  unfold Cx.pushSubsat at ht
  cases sop with
  | val h =>
    simp only at ht
    by_cases hh : h ≥ cx.nv
    · rw [iteT hh] at ht; exact .inl ht
    rw [iteF hh] at ht
    cases hb : (cx.defInst h).bind cx.instAt with
    | none => rw [hb] at ht; exact .inl ht
    | some I =>
      rw [hb] at ht
      simp only at ht
      by_cases hop : (I.op != .subSat) = true
      · rw [iteT hop] at ht; exact .inl ht
      rw [iteF hop] at ht
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hop
      cases ha : I.args with
      | nil => rw [ha] at ht; exact .inl ht
      | cons a0 rest =>
        cases rest with
        | nil => rw [ha] at ht; exact .inl ht
        | cons a1 rest =>
          cases rest with
          | cons => rw [ha] at ht; exact .inl ht
          | nil =>
            rw [ha] at ht
            simp only at ht
            cases htop : cx.topOf h with
            | none => rw [htop] at ht; exact .inl ht
            | some top =>
              cases hk : cx.kst a1 with
              | none => rw [htop, hk] at ht; exact .inl ht
              | some c =>
                rw [htop, hk] at ht
                simp only at ht
                by_cases hneg : c.negBit = true
                · rw [iteT hneg] at ht; exact .inl ht
                rw [iteF hneg] at ht
                cases hn : cx.uOp a0 with
                | error e => rw [hn] at ht; exact .inl ht
                | ok nn =>
                  rw [hn] at ht
                  simp only at ht
                  -- the sub.sat and its operands
                  obtain ⟨d, hd, hI⟩ := Option.bind_eq_some_iff.mp hb
                  have ⟨hpost, hres, _⟩ := H.defOf (hav h rfl) hd hI
                  have htopv : (cx.intTyOf h).1 = true ∧ (cx.intTyOf h).2.1 = false := by
                    unfold Cx.topOf at htop
                    simp only at htop
                    by_cases e : (!(cx.intTyOf h).1 || (cx.intTyOf h).2.1) = true
                    · rw [iteT e] at htop; cases htop
                    · simpa using e
                  have hrt := intTyOf_resInt H.ok htopv.1 hres
                  rw [htopv.2] at hrt
                  obtain ⟨xs, hxs⟩ := hpost.args
                  rw [ha] at hxs
                  obtain ⟨x0, x1, rfl, h0, h1⟩ := evalArgs_two hxs
                  rw [← ha] at hxs
                  have ⟨hnk, hnd⟩ := uOp_spec H.inv.typed hn
                  obtain ⟨z0, rfl, hz0, hz0l, hz0u⟩ := hnd x0 h0
                  have h1' : evalO cx.fn σ a1 = some x1 := h1
                  rw [evalO_konst hk] at h1'; cases h1'
                  have hcb := kst_bound hk
                  have hc0 := (negBit_false_iff c).mp (by simpa using hneg)
                  have hss := instSem_subSat (M := cx.prog.M) (fn := cx.prog.fn) (a := z0) (b := c.toInt) hop hrt
                  have hin : inR (false, (cx.intTyOf h).2.2) z0 ∧ inR (false, (cx.intTyOf h).2.2) c.toInt := by
                    by_cases e : inR (false, (cx.intTyOf h).2.2) z0 ∧ inR (false, (cx.intTyOf h).2.2) c.toInt
                    · exact e
                    · rw [iteF e] at hss; exact absurd hss (hpost.notStuck hxs)
                  rw [iteT hin] at hss
                  have hσh := hpost.val hxs hss hres
                  obtain ⟨z, ez, hr1, hr2⟩ := hsem _ (by simp [evalO]; exact hσh)
                  cases ez
                  have hw := width_bounds false (intTyOf_width h htopv.1)
                  have hz0hi : z0 ≤ hiZ false (cx.intTyOf h).2.2 := hin.1.2
                  have hlo := hw.2.2 rfl
                  cases isRhs
                  · simp only [Bool.false_eq_true, ↓reduceIte] at ht
                    rcases push_mem ht with e | e
                    · exact .inl e
                    right; subst e
                    exact subsat_lhs_fact hky hnk hcb hc0 hz0 hz0hi (hr2 rfl)
                  · simp only [↓reduceIte] at ht
                    rcases push_mem ht with e | e
                    · exact .inl e
                    right; subst e
                    exact subsat_rhs_fact hkx hnk hcb hc0 hz0 hlo neg1_toInt (hr1 rfl)
  | _ => exact .inl ht

theorem cmp_fact {pxk pyk : W128} {σ : Env} {pxn pyn : Node} {a b : Int} {isLt : Bool}
    (hkx : B64 pxk.toInt) (hky : B64 pyk.toInt)
    (ea : a = nodeInt σ pxn + pxk.toInt) (eb : b = nodeInt σ pyn + pyk.toInt) {m1 : W128} (hm1 : m1.toInt = -1)
    (hab : if isLt = true then a < b else a ≤ b) :
    TripleHolds σ (pxn, pyn, if isLt then addRaw (subRaw pyk pxk) m1 else subRaw pyk pxk) := by
  unfold TripleHolds
  simp only
  have e1 := subRaw_sm (b100 hky) (b100 hkx)
  cases isLt
  · simp only [Bool.false_eq_true, ↓reduceIte] at hab ⊢
    rw [e1]; clear e1 hkx hky; omega
  · simp only [↓reduceIte] at hab ⊢
    rw [addRaw_sm (a := subRaw pyk pxk) (b := m1) (by rw [e1]; exact b100_sub hky hkx) (by rw [hm1]; exact b100_m1),
      e1, hm1]
    clear e1 hkx hky hm1; omega

theorem cmpStated_sound (H : Here M w cx σ0 blk inst i σ) {x y : Opnd} {isLt : Bool} {st st' : List Triple}
    (h : cx.cmpStated x y isLt st = .ok st') (hav : ∀ v, x = .val v ∨ y = .val v → AvailV cx.prog v blk i)
    (hsem : ∃ vx vy, evalO cx.fn σ x = some vx ∧ evalO cx.fn σ y = some vy ∧
      ∀ a b, vx = .int a → vy = .int b → (if isLt then a < b else a ≤ b))
    (hst : ∀ t ∈ st, TripleHolds σ t) : ∀ t ∈ st', TripleHolds σ t := by
  unfold Cx.cmpStated at h
  obtain ⟨⟨px, py, ut⟩, hp, h⟩ := E.bind_ok h
  simp only at h
  cases h
  have ⟨hkx, hky, dx, dy, du⟩ := pair_spec H.inv.typed hp
  obtain ⟨vx, vy, hx, hy, hr⟩ := hsem
  obtain ⟨a, rfl, ea, _, _⟩ := dx vx hx
  obtain ⟨b, rfl, eb, _, _⟩ := dy vy hy
  have hab := hr a b rfl rfl
  have hnew : TripleHolds σ (px.n, py.n, if isLt then addRaw (subRaw py.k px.k) neg1 else subRaw py.k px.k) :=
    cmp_fact hkx hky ea eb neg1_toInt hab
  have hst2 : ∀ t ∈ push st px.n py.n (if isLt then addRaw (subRaw py.k px.k) neg1 else subRaw py.k px.k),
      TripleHolds σ t := by
    intro t ht
    rcases push_mem ht with e | e
    · exact hst t e
    · rw [e]; exact hnew
  cases ut
  · exact hst2
  · intro t ht
    simp only [↓reduceIte] at ht
    have ⟨dx0, dy0⟩ := du rfl
    have hs : ∀ x', evalO cx.fn σ (if isLt = true then y else x) = some x' → ∃ z, x' = .int z ∧
        (isLt = true → 0 ≤ nodeInt σ px.n + px.k.toInt ∧ nodeInt σ px.n + px.k.toInt < z) ∧
        (isLt = false → z ≤ nodeInt σ py.n + py.k.toInt) := by
      intro z hz
      cases isLt
      · simp only [Bool.false_eq_true, ↓reduceIte] at hz
        rw [hx] at hz; cases hz
        exact ⟨a, rfl, by simp, fun _ => by rw [← eb]; simpa using hab⟩
      · simp only [↓reduceIte] at hz
        rw [hy] at hz; cases hz
        obtain ⟨a', e1, e2, e3, _⟩ := dx0 _ hx
        cases e1
        exact ⟨b, rfl, fun _ => ⟨by rw [← e2]; exact e3, by rw [← ea]; simpa using hab⟩, by simp⟩
    rcases pushSubsat_sound H hkx hky (fun v e => hav v (by cases isLt <;> simp at e <;> simp [e])) hs t ht with e | e
    · exact hst2 t e
    · exact e

theorem apartStated_sound (H : Here M w cx σ0 blk inst i σ) {x y : Opnd} {vx vy : Val} {st : List Triple}
    (hx : evalO cx.fn σ x = some vx) (hy : evalO cx.fn σ y = some vy)
    (hne : ∀ a b, vx = .int a → vy = .int b → a ≠ b) (hst : ∀ t ∈ st, TripleHolds σ t) :
    ∀ t ∈ cx.apartStated x y st, TripleHolds σ t := by
  unfold Cx.apartStated
  cases x with
  | val v =>
    simp only
    cases hk : cx.kst y with
    | none => exact hst
    | some c =>
      simp only
      by_cases hc : (c.hi == 0 && c.lo == 0 && (cx.topOf v).isSome) = true
      · rw [iteT hc]
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        intro t ht
        rcases push_mem ht with e | e
        · exact hst t e
        · rw [e]
          have hz : c.toInt = 0 := by
            have : c = zero := by cases c; simp only at h1 h2; rw [h1, h2]; rfl
            rw [this, zero_toInt]
          have hty : (cx.intTyOf v).1 = true ∧ (cx.intTyOf v).2.1 = false := by
            unfold Cx.topOf at h3
            simp only at h3
            split at h3
            · cases h3
            · rename_i hn; simpa using hn
          obtain ⟨a, rfl, ea, la, _⟩ := denotes_val H.inv.typed hty.1 vx hx
          obtain ⟨b, rfl, eb, _, _⟩ := denotes_const hk vy hy
          have l0 := (intTyOf_bounds hty.1).2.2 hty.2
          have hn := hne a b rfl rfl
          rw [zero_toInt] at ea
          rw [nodeInt_NZERO, hz] at eb
          rw [l0] at la
          unfold TripleHolds
          dsimp only at ea ⊢
          rw [nodeInt_NZERO, neg1_toInt]
          omega
      · rw [iteF hc]; exact hst
  | _ => exact hst

theorem cond_sound (H : Here M w cx σ0 blk inst i σ) {c : Opnd} {holds : Bool} {st st' : List Triple}
    (h : cx.cond c holds st = .ok st') (hav : ∀ v, c = .val v → AvailV cx.prog v blk i)
    (hβ : condVal cx.fn σ c = some holds) (hst : ∀ t ∈ st, TripleHolds σ t) : ∀ t ∈ st', TripleHolds σ t := by
  unfold Cx.cond at h
  obtain ⟨⟨rel, x, y⟩, hc, h⟩ := E.bind_ok h
  simp only at h
  have ⟨hle, havxy, vx, vy, hx, hy, hr⟩ := compare_sound H hc hav hβ
  have hr' : ∀ a b, vx = .int a → vy = .int b → RelB rel a b = true := by
    intro a b ea eb; rw [hr a b ea eb]; simp
  have hav' : ∀ v, y = .val v ∨ x = .val v → AvailV cx.prog v blk i := fun v e => havxy v e.symm
  have : rel = 0 ∨ rel = 1 ∨ rel = 2 ∨ rel = 3 ∨ rel = 4 ∨ rel = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · have h' : cx.cmpStated x y true st = .ok st' := h
    exact cmpStated_sound H h' havxy ⟨vx, vy, hx, hy, fun a b ea eb => by simpa [RelB] using hr' a b ea eb⟩ hst
  · have h' : cx.cmpStated y x false st = .ok st' := h
    exact cmpStated_sound H h' hav' ⟨vy, vx, hy, hx, fun a b ea eb => by simpa [RelB] using hr' b a eb ea⟩ hst
  · have h' : cx.cmpStated x y false st = .ok st' := h
    exact cmpStated_sound H h' havxy ⟨vx, vy, hx, hy, fun a b ea eb => by simpa [RelB] using hr' a b ea eb⟩ hst
  · have h' : cx.cmpStated y x true st = .ok st' := h
    exact cmpStated_sound H h' hav' ⟨vy, vx, hy, hx, fun a b ea eb => by simpa [RelB] using hr' b a eb ea⟩ hst
  · have h' : (do let st ← cx.cmpStated x y false st; cx.cmpStated y x false st) = .ok st' := h
    obtain ⟨st1, h1, h2⟩ := E.bind_ok h'
    have s1 := cmpStated_sound H h1 havxy
      ⟨vx, vy, hx, hy, fun a b ea eb => by have := hr' a b ea eb; simp [RelB] at this; simp; omega⟩ hst
    exact cmpStated_sound H h2 hav'
      ⟨vy, vx, hy, hx, fun a b ea eb => by have := hr' b a eb ea; simp [RelB] at this; simp; omega⟩ s1
  · -- `x != x` of one operand: the two values are one, so the compare never holds.
    by_cases e : x = y
    · subst y
      have h0 : (if (5 == 5 && x == x) = true then cx.cmpStated x x true st
          else (Except.ok (cx.apartStated x x (cx.apartStated x x st)) : E (List Triple))) = .ok st' := h
      have hc : (5 == 5 && x == x) = true := by simp
      rw [if_pos hc] at h0
      have hv : vx = vy := Option.some.inj (hx.symm.trans hy)
      exact cmpStated_sound H h0 havxy ⟨vx, vy, hx, hy, fun a b ea eb => by
        have hrel := hr' a b ea eb
        rw [hv, eb] at ea
        cases ea
        simp [RelB] at hrel⟩ hst
    · have h0 : (if (5 == 5 && x == y) = true then cx.cmpStated x y true st
          else (Except.ok (cx.apartStated y x (cx.apartStated x y st)) : E (List Triple))) = .ok st' := h
      have hc : ¬ ((5 == 5 && x == y) = true) := by simp [e]
      rw [if_neg hc] at h0
      cases h0
      have hne : ∀ a b, vx = .int a → vy = .int b → a ≠ b := fun a b ea eb => by
        have := hr' a b ea eb; simpa [RelB] using this
      exact apartStated_sound H hy hx (fun a b ea eb e' => hne b a eb ea e'.symm) (apartStated_sound H hx hy hne hst)

end

end Checked

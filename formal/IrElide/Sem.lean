import IrElide.Abs
import Checked.Main
set_option autoImplicit false

namespace Ir.Elide

open Checked (W128 instSem evalO evalArgs ValOk tyInt inR BindOk)

def absV : Val → Checked.Val
  | .int z => .int z
  | .bool b => .bool b
  | .fat _ n => .slice n.toNat
  | _ => .other

theorem absV_int {v : Val} {z : Int} (h : absV v = .int z) : v = .int z := by
  cases v <;> simp only [absV] at h <;> cases h <;> rfl

theorem absV_bool {v : Val} {b : Bool} (h : absV v = .bool b) : v = .bool b := by
  cases v <;> simp only [absV] at h <;> cases h <;> rfl

theorem absV_slice {v : Val} {n : Nat} (h : absV v = .slice n) : ∃ a k, v = .fat a k ∧ k.toNat = n := by
  cases v <;> simp only [absV] at h <;> cases h <;> exact ⟨_, _, rfl, rfl⟩

theorem cls_lt {T : Types} {t : Ty} (h : cls T t < 8) : ∃ s w, T.key t = .int s w := by
  unfold cls at h
  split at h
  · exact ⟨_, _, by assumption⟩
  · omega
  all_goals first | (split at h <;> omega) | omega

theorem cls_eq8 {T : Types} {t : Ty} (h : cls T t = 8) : T.key t = .bool := by
  unfold cls at h
  split at h
  · rename_i s w _; cases s <;> cases w <;> simp [IntW.code] at h
  · assumption
  all_goals first | (split at h <;> omega) | omega

theorem code_int {M : Checked.Module} (hM : M.types = rows) (s : Bool) (w : IntW) :
    tyInt M ((if s then 4 else 0) + IntW.code w) = some (s, w.bits) := by
  unfold tyInt
  rw [hM]
  cases s <;> cases w <;> rfl

theorem cls_int {M : Checked.Module} (hM : M.types = rows) {T : Types} {t : Ty} {s : Bool} {w : IntW} (h : T.key t = .int s w) :
    tyInt M (cls T t) = some (s, w.bits) := by
  unfold cls; rw [h]; exact code_int hM s w

theorem fits_inR {s : Bool} {b : Nat} {z : Int} : (IT.mk s b).fits z = true ↔ inR (s, b) z := by
  simp only [IT.fits, IT.lo, IT.hi, inR, W128.loZ, W128.hiZ, Bool.and_eq_true, decide_eq_true_eq]

theorem has_of_ok {T : Types} {t : Ty} {v : Val} (h : T.ok t v) : ∃ n, T.has (n + 1) t v = true := ⟨_, h⟩

theorem cls_ok {M : Checked.Module} (hM : M.types = rows) {T : Types} {t : Ty} {v : Val} (h : T.ok t v) : ValOk M (cls T t) (absV v) := by
  obtain ⟨n, h⟩ := has_of_ok h
  have hr : ∀ (c : Nat) (r : Checked.TyRow), rows[c]? = some r → M.types[c]? = some r := fun c r h => by rw [hM]; exact h
  have other : ∀ x, ValOk M 10 x := fun x => by
    unfold ValOk; rw [hr 10 ⟨10, 0, 0⟩ rfl]; simp [Checked.TK_INT, Checked.TK_BOOL, Checked.TK_SLICE, Checked.TK_STR, Checked.TK_REF]
  have ptr : ∀ u, (∃ w, T.key t = .ref w u ∨ T.key t = .ptr w u) → ValOk M (if T.wide u then 9 else 10) (absV v) := by
    intro u hk
    split
    · rename_i hw
      have : ∃ a k, v = .fat a k := by
        rcases hk with ⟨w, hk | hk⟩ <;> cases v <;> simp [Types.has, hk, hw] at h <;> exact ⟨_, _, rfl⟩
      obtain ⟨a, k, rfl⟩ := this
      unfold ValOk; rw [hr 9 ⟨8, 0, 0⟩ rfl]
      simp [Checked.TK_INT, Checked.TK_BOOL, Checked.TK_SLICE, absV]
    · exact other _
  unfold cls
  split
  · rename_i s w hk
    have : ∃ z, v = .int z ∧ (IT.mk s w.bits).fits z = true := by
      cases v <;> simp [Types.has, hk] at h
      exact ⟨_, rfl, h⟩
    obtain ⟨z, rfl, hz⟩ := this
    have hi := code_int hM s w
    unfold tyInt at hi
    unfold ValOk
    cases hc : M.types[(if s then 4 else 0) + IntW.code w]? with
    | none => rw [hc] at hi; cases hi
    | some r =>
      rw [hc] at hi
      simp only at hi ⊢
      split at hi
      · rename_i ht
        rw [ite_eq_left ht]
        simp only [Option.some.injEq] at hi
        exact ⟨z, rfl, by rw [hi]; exact fits_inR.mp hz⟩
      · cases hi
  · rename_i hk
    have : ∃ b, v = .bool b := by cases v <;> simp [Types.has, hk] at h; exact ⟨_, rfl⟩
    obtain ⟨b, rfl⟩ := this
    unfold ValOk; rw [hr 8 ⟨2, 0, 0⟩ rfl]
    simp [Checked.TK_INT, Checked.TK_BOOL, absV]
  · rename_i w u hk; exact ptr u ⟨w, .inl hk⟩
  · rename_i w u hk; exact ptr u ⟨w, .inr hk⟩
  · exact other _

theorem ValOk.int {M : Checked.Module} {c : Nat} {x : Checked.Val} {sb : Bool × Nat} (ht : tyInt M c = some sb) (h : ValOk M c x) :
    ∃ z, x = .int z ∧ inR sb z := by
  unfold tyInt at ht
  unfold ValOk at h
  cases hc : M.types[c]? with
  | none => rw [hc] at ht; cases ht
  | some r =>
    rw [hc] at ht h
    simp only at ht h
    split at ht
    · rename_i hr; rw [ite_eq_left hr] at h; cases ht; exact h
    · cases ht

theorem ValOk.bool {M : Checked.Module} (hM : M.types = rows) {x : Checked.Val} (h : ValOk M 8 x) : ∃ b, x = .bool b := by
  unfold ValOk at h
  rw [hM, show rows[8]? = some ⟨2, 0, 0⟩ from rfl] at h
  simpa [Checked.TK_INT, Checked.TK_BOOL] using h

theorem ValOk.slice {M : Checked.Module} (hM : M.types = rows) {x : Checked.Val} (h : ValOk M 9 x) : ∃ n, x = .slice n := by
  unfold ValOk at h
  rw [hM, show rows[9]? = some ⟨8, 0, 0⟩ from rfl] at h
  simpa [Checked.TK_INT, Checked.TK_BOOL, Checked.TK_SLICE] using h

theorem lt8_int {M : Checked.Module} (hM : M.types = rows) {c : Nat} (h : c < 8) : ∃ s w, tyInt M c = some (s, IntW.bits w) := by
  have : ∃ (s : Bool) (w : IntW), c = (if s then 4 else 0) + IntW.code w := by
    match c, h with
    | 0, _ => exact ⟨false, .w8, rfl⟩
    | 1, _ => exact ⟨false, .w16, rfl⟩
    | 2, _ => exact ⟨false, .w32, rfl⟩
    | 3, _ => exact ⟨false, .w64, rfl⟩
    | 4, _ => exact ⟨true, .w8, rfl⟩
    | 5, _ => exact ⟨true, .w16, rfl⟩
    | 6, _ => exact ⟨true, .w32, rfl⟩
    | 7, _ => exact ⟨true, .w64, rfl⟩
    | n + 8, h => exact absurd h (by omega)
  obtain ⟨s, w, rfl⟩ := this
  exact ⟨s, w, code_int hM s w⟩

theorem wrap_fit {s : Bool} {w : IntW} {z : Int} (h : (IT.mk s w.bits).fits z = true) : (IT.mk s w.bits).wrap z = z := by
  simp only [IT.fits, IT.lo, IT.hi, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold IT.wrap IT.rep
  cases s <;> cases w <;> simp [IntW.bits] at h ⊢ <;> first | omega | (split <;> omega)

theorem clamp_fit {t : IT} {z : Int} (h : t.fits z = true) : t.clamp z = z := by
  simp only [IT.fits, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold IT.clamp; omega

theorem rep_nonneg {s : Bool} {w : IntW} {z : Int} (h : (IT.mk s w.bits).fits z = true) (hz : 0 ≤ z) :
    (IT.mk s w.bits).rep z = z.toNat := by
  simp only [IT.fits, IT.lo, IT.hi, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold IT.rep
  cases s <;> cases w <;> simp [IntW.bits] at h ⊢ <;> omega

theorem and_wrap {w : IntW} {a b : Int} (ha : (IT.mk false w.bits).fits a = true) (hb : (IT.mk false w.bits).fits b = true) :
    (IT.mk false w.bits).wrap (Nat.land ((IT.mk false w.bits).rep a) ((IT.mk false w.bits).rep b)) = ((a.toNat &&& b.toNat : Nat) : Int) := by
  have ha0 : 0 ≤ a := by simp [IT.fits, IT.lo] at ha; exact ha.1
  have hb0 : 0 ≤ b := by simp [IT.fits, IT.lo] at hb; exact hb.1
  rw [rep_nonneg ha ha0, rep_nonneg hb hb0]
  have hl : a.toNat &&& b.toNat ≤ a.toNat := Nat.and_le_left
  refine wrap_fit ?_
  show (IT.mk false w.bits).fits ((a.toNat &&& b.toNat : Nat) : Int) = true
  simp only [IT.fits, IT.lo, IT.hi, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false] at ha ⊢
  omega

section
variable {B : Tab} {F : Fixed} {M : Checked.Module} {bs : List Checked.Block} {e : Env} {σ : Checked.Env}

def Like (e : Env) (σ : Checked.Env) : Prop := ∀ v, σ v = (e[v]?).map absV

theorem val_get {v : Vid} {x : Val} (h : e[v]? = some x) : e.val v = x := by
  simp [Env.val, Std.TreeMap.getD_eq_getD_getElem?, h]

theorem constAt_ok {z : Int} {k : Nat} (h : B.constAt z = some k) : evalO (B.fn bs) σ (.const k) = some (.int z) := by
  unfold Tab.constAt at h
  obtain ⟨hl, hp, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  have : (B.fn bs).consts[k]? = some (.int (words B.cs[k])) := by
    simp [Tab.fn, hl]
  simp only [evalO, this, hp.2]
  rw [hp.1]

theorem typed_of {v : Vid} {x : Checked.Val} (ht : Checked.Typed ⟨M, B.fn bs, bs⟩ σ) (h : σ v = some x) :
    ValOk M (B.of v) x := by
  obtain ⟨t, h1, h2⟩ := ht v x h
  have : B.of v = t := by
    change B.vt.toList[v]? = some t at h1
    rw [Array.getElem?_toList] at h1
    simp [Tab.of, Array.getD_eq_getD_getElem?, h1]
  exact this ▸ h2

theorem name_ok (hl : Like e σ) (ht : Checked.Typed ⟨M, B.fn bs, bs⟩ σ) {v : Vid} (hb : (e[v]?).isSome) :
    ∃ x, e.val v = x ∧ σ v = some (absV x) ∧ ValOk M (B.of v) (absV x) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hb
  have : σ v = some (absV x) := by rw [hl v, hx]; rfl
  exact ⟨x, val_get hx, this, typed_of ht this⟩

theorem intOpnd_ok (hM : M.types = rows) (hl : Like e σ) (ht : Checked.Typed ⟨M, B.fn bs, bs⟩ σ) {c : Nat → Bool} {o : Opnd}
    {o' : Checked.Opnd} (h : B.intOpnd c o = some o') (hb : ∀ v ∈ o.uses, (e[v]?).isSome) :
    ∃ z k sb, opnd F B.B e o = .int z ∧ evalO (B.fn bs) σ o' = some (.int z) ∧ k < 8 ∧ c k = true ∧ tyInt M k = some sb ∧ inR sb z := by
  unfold Tab.intOpnd at h
  split at h
  · rename_i v
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨x, h1, h2, h3⟩ := name_ok hl ht (hb v (by simp [Opnd.uses]))
      obtain ⟨s, w, h4⟩ := lt8_int hM hc.1
      obtain ⟨z, h5, h6⟩ := ValOk.int h4 h3
      refine ⟨z, B.of v, _, ?_, ?_, hc.1, hc.2, h4, h6⟩
      · exact h1.trans (absV_int h5)
      · exact h2.trans (by rw [h5])
    · cases h
  · rename_i z t
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨k, h1, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨s, w, h2⟩ := cls_lt hc.1.1
      refine ⟨z, cls B.B.types t, (s, w.bits), ?_, constAt_ok h1, hc.1.1, hc.1.2, cls_int hM h2, ?_⟩
      · simp only [opnd, h2, Key.val]
      · have := hc.2; rw [h2] at this; exact fits_inR.mp this
    · cases h
  · cases h

end

end Ir.Elide

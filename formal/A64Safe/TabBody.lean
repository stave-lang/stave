import A64Safe.OutVcOk

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

def TabNe (a v : BitVec 64) : Bufs → Prop
  | [] => True
  | p :: t => ((a - p.1).toNat + 8 ≤ p.2 → (a - p.1).toNat % 8 = 0 → ¬ v = 0#64) ∧ TabNe a v t

def LoadTabP (T : Bufs) (l : Pull) (a : BitVec 64) {w : Width} (v : BitVec w.bits) (k : Prop) : Prop :=
  match T, l, w with
  | [], _, _ => k
  | _, ⟨.x, false, .x⟩, .x => TabNe a v T → k
  | _, _, _ => k

def BodyT (B : Bufs) (I : Nat → List Val → Prop) (T : Bufs) (p : Prog) (n : Nat) (ρ : Env) (F : Fields := []) (Z : Zeros := []) : Prop :=
  match p with
  | .ret _ => True
  | .bind w r k => ∀ v : BitVec w.bits, RhsP ρ w v (BodyT B I T k (n + 1) (ρ.set n (Val.mk w v)) F Z) r
  | .ite c t f => (CndP ρ c → BodyT B I T t n ρ F Z) ∧ (¬ CndP ρ c → BodyT B I T f n ρ F Z)
  | .jump h as => I h (argVals ρ as)
  | .callT w _ _ k => ∀ v : BitVec w.bits, BodyT B I T k (n + 1) (ρ.set n (Val.mk w v)) F Z
  | .callP w g as k =>
    match Nat.blt g outBase, as with
    | true, _ => ∀ v : BitVec w.bits, BodyT B I T k (n + 1) (ρ.set n (Val.mk w v)) F Z
    | false, (.x, a) :: _ => InBufs (pullOf w (g - outBase)).mw.bytes (a.ev ρ .x) B ∧
        ∀ v : BitVec w.bits, LoadFieldP F (pullOf w (g - outBase)) (a.ev ρ .x) v
          (LoadTabP T (pullOf w (g - outBase)) (a.ev ρ .x) v
            (FitsP (pullOf w (g - outBase)) v.toNat (LoadZeroP Z (pullOf w (g - outBase)) (a.ev ρ .x) v (BodyT B I T k (n + 1) (ρ.set n (Val.mk w v)) F Z))))
    | false, _ => False
  | .load w _ k => ∀ v : BitVec w.bits, BodyT B I T k (n + 1) (ρ.set n (Val.mk w v)) F Z
  | .store _ _ _ _ k => BodyT B I T k n ρ F Z
  | .loadN h _ k => ∀ v : BitVec 32, v.toNat < 2 ^ (8 * nBytes h) → BodyT B I T k (n + 1) (ρ.set n (Val.mk .w v)) F Z
  | .storeN _ _ _ _ k => BodyT B I T k n ρ F Z

theorem body_ok_tab {rw : Width} {B T : Bufs} {F : Fields} {Z : Zeros} {I : Nat → List Val → Prop} {C : Calls} {M : Mem}
    (hc : Covers B M) (hF : FieldsHold F M) (hZ : ZerosHold Z M)
    (hT : ∀ {l : Pull} {a : BitVec 64} {w : Width} {v : BitVec w.bits} {k : Prop}, (l.raw { State.empty with mem := M } a).map (of64 w) = some v → LoadTabP T l a v k → k) (p : Prog) :
    ∀ {n : Nat} {ρ : Env} {m : Mem}, BodyT B I T p n ρ F Z →
    (∃ r, p.go (rw := rw) (C.on M) n ρ m = .ok (.ret r)) ∨ (∃ h as m', p.go (rw := rw) (C.on M) n ρ m = .ok (.jump h as m') ∧ I h as) ∨
      p.go (rw := rw) (C.on M) n ρ m = .error .inner := by
  induction p with
  | ret e => exact fun _ => .inl ⟨_, rfl⟩
  | bind w r k ih => exact fun {n ρ m} h => ih (rhs_use (h (r.ev ρ w)))
  | ite c t f iht ihf =>
    intro n ρ m h
    unfold Prog.go
    cases hc : c.ev ρ with
    | true => exact iht (h.1 ((cnd_iff ρ c).2 hc))
    | false => exact ihf (h.2 (cnd_not ρ c hc))
  | jump h as => exact fun hi => .inr (.inl ⟨_, _, _, rfl, hi⟩)
  | callT w g as k ih => exact fun h => ih (h _)
  | callP w g as k ih =>
    intro n ρ m h
    unfold BodyT at h
    split at h
    · rename_i hg
      have hg : g < outBase := Nat.le_of_ble_eq_true hg
      unfold Prog.go
      split
      · rename_i v _
        exact ih (h v)
      · refine .inr (.inr ?_)
        rw [ite_eq_left hg]
    · rename_i a t hg
      have hg : ¬ g < outBase := fun hh => by
        have : Nat.blt g outBase = true := Nat.ble_eq_true_of_le hh
        rw [this] at hg
        exact Bool.noConfusion hg
      generalize hl : pullOf w (g - outBase) = l at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨v, h3, h4⟩ := pull_some hc l w h1
      have h5 : (C.on M).p w g (argVals ρ ((.x, a) :: t)) = some v := by
        show (if g < outBase then _ else _) = _
        rw [ite_eq_right hg]
        show ((pullOf w (g - outBase)).raw _ _).map _ = _
        rw [hl]
        exact h3
      unfold Prog.go
      rw [h5]
      exact ih (loadZero_use hZ h3 (fits_use (hT h3 (loadField_use hF h3 (h2 v))) h4))
    · cases h
  | load w off k ih =>
    intro n ρ m h
    unfold Prog.go
    cases ldW m (off.ev ρ .x) w with
    | none => exact .inr (.inr rfl)
    | some v => exact ih (h v)
  | store w size off v k ih =>
    intro n ρ m h
    unfold Prog.go
    cases stW size m (off.ev ρ .x) w (v.ev ρ w) with
    | none => exact .inr (.inr rfl)
    | some v => exact ih h
  | loadN hf off k ih =>
    intro n ρ m h
    unfold Prog.go
    cases hv : ldN m (off.ev ρ .x) hf with
    | none => exact .inr (.inr rfl)
    | some v => exact ih (h v (ldN_lt hv))
  | storeN hf size off v k ih =>
    intro n ρ m h
    unfold Prog.go
    cases stN size m (off.ev ρ .x) hf (v.ev ρ .w) with
    | none => exact .inr (.inr rfl)
    | some v => exact ih h

end A64Safe

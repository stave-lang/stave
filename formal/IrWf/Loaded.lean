import IrWf.Number
set_option autoImplicit false

namespace Ir.Wf

theorem raw_length (r : Raw) (o n : Nat) : (r.at o n).length = n := by simp [Raw.at]

theorem nat_lt : ∀ bs : List UInt8, nat bs < 256 ^ bs.length
  | [] => by simp [nat]
  | b :: bs => by
    have := nat_lt bs
    have hb := b.toNat_lt
    simp only [nat, List.foldr_cons, List.length_cons, Nat.pow_succ] at this ⊢
    omega

theorem raw_nat_lt (r : Raw) (o n : Nat) : r.nat o n < 256 ^ n := by
  have := nat_lt (r.at o n)
  rwa [raw_length] at this

theorem flat_length {α : Type} {f : Nat → List α} {w : Nat} (hf : ∀ i, (f i).length = w) (k : Nat) :
    ((List.range k).flatMap f).length = k * w := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.range_succ, ih, hf, Nat.succ_mul]

theorem flat_piece {α : Type} {f : Nat → List α} {w : Nat} (hf : ∀ i, (f i).length = w) {k i : Nat} (hi : i < k) :
    (((List.range k).flatMap f).drop (i * w)).take w = f i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append]
    have hl := flat_length hf k
    by_cases h : i = k
    · subst h
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]
      simp [← hf i]
    · have h1 : i * w + w ≤ k * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right w (by omega)
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by rw [List.length_drop, hl]; omega)]
      exact ih (by omega)

theorem flat_congr {α β : Type} {f g : α → List β} : ∀ {l : List α}, (∀ a ∈ l, f a = g a) → l.flatMap f = l.flatMap g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a (by simp), flat_congr fun b hb => h b (List.mem_cons_of_mem _ hb)]

theorem lanes_length (w : Nat) (bs : List UInt8) (k : Nat) : (maskLanes w bs k).length = k * w := by
  unfold maskLanes
  exact flat_length (fun i => by simp) k

theorem flag_any (c : Bool) (w : Nat) :
    (List.replicate (w + 1) (if c = true then (0xff : UInt8) else 0)).any (· != 0) = c := by
  cases c <;> simp [List.any_replicate]

theorem lanes_again (w : Nat) (bs : List UInt8) (k : Nat) : maskLanes w (maskLanes w bs k) k = maskLanes w bs k := by
  unfold maskLanes
  let f := fun i => List.replicate w (if ((bs.drop (i * w)).take w).any (· != 0) then (0xff : UInt8) else 0)
  have hf : ∀ i, (f i).length = w := fun i => by simp [f]
  show (List.range k).flatMap (fun i => List.replicate w (if (((List.range k).flatMap f).drop (i * w) |>.take w).any (· != 0) then (0xff : UInt8) else 0)) =
    (List.range k).flatMap f
  refine flat_congr fun i hi => ?_
  rw [flat_piece hf (List.mem_range.mp hi)]
  show List.replicate w _ = List.replicate w _
  cases w with
  | zero => rfl
  | succ w =>
    congr 1
    show (if (f i).any (· != 0) = true then (0xff : UInt8) else 0) = _
    rw [show (f i).any (· != 0) = _ from flag_any _ w]

variable {T : Types} {r : Array Nat}

theorem fields_has {p : Ty → Val → Bool} {g : Ty → Nat → Val} : ∀ {us : List Ty} {os : List Nat}, os.length = us.length →
    (∀ u ∈ us, ∀ o, p u (g u o) = true) → all2 p us ((us.zip os).map fun x => g x.1 x.2) = true
  | [], [], _, _ => rfl
  | u :: us, o :: os, hl, h => by
    simp only [List.zip_cons_cons, List.map_cons, all2, Bool.and_eq_true]
    exact ⟨h u (by simp) o, fields_has (by simpa using hl) fun v hv => h v (List.mem_cons_of_mem _ hv)⟩

theorem decode_has (S : Sane T r) : ∀ (n : Nat) (t : Ty) (w : Raw) (o : Nat), solid r t = true → rankAt r t ≤ n →
    T.has n t (T.decode n t w o) = true := by
  intro n
  induction n with
  | zero => intro t w o hs h1; have := solid_pos hs; omega
  | succ n ih =>
    intro t w o hs h1
    have hi := S.inner t hs
    have hl := S.laid t hs
    have hb := S.bare t hs
    have go : ∀ u ∈ inner T t, ∀ w o, T.has n u (T.decode n u w o) = true := by
      intro u hu w o
      obtain ⟨a, b⟩ := hi u hu
      exact ih u w o a (by omega)
    unfold Types.has Types.decode
    unfold inner at go
    unfold laid at hl
    unfold bare at hb
    cases hk : T.key t <;> simp only [hk] at go hl hb ⊢
    case str | slice => cases hb
    case int s w => exact IT.fits_wrap (Key.it_pos (.int s w)) _
    case char =>
      have := raw_nat_lt w o 4
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    case float f => simp [raw_length]
    case ref b u => cases hw : T.wide u <;> simp [hw]
    case ptr b u => cases hw : T.wide u <;> simp [hw]
    case vec => simp [raw_length]
    case mask m k =>
      rw [lanes_again, lanes_length, eq_of_beq hl]
      simp
    case array u k => simp [go u (by simp)]
    case tuple us => exact fields_has (g := fun u p => T.decode n u w (o + p)) (eq_of_beq hl) fun u hu p => go u hu _ _
    case adt =>
      cases hsh : T.shape t <;> simp only [hsh] at go hl ⊢
      · exact fields_has (g := fun u p => T.decode n u w (o + p)) (eq_of_beq hl) fun u hu p => go u hu _ _
      · rename_i vs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hl ⊢
        refine ⟨raw_nat_lt w o 4, fields_has (g := fun u p => T.decode n u w (o + p)) ?_ fun u hu p => go u (getD_mem hu) _ _⟩
        rw [all2_iff] at hl
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
        generalize w.nat o 4 = i
        cases h1 : (T.lay t).offs[i]? with
        | none =>
          rw [List.getElem?_eq_none (hl.2.1 ▸ List.getElem?_eq_none_iff.mp h1)]
        | some os =>
          obtain ⟨us, h2⟩ : ∃ us, vs[i]? = some us :=
            ⟨_, List.getElem?_eq_getElem (hl.2.1 ▸ (List.getElem?_eq_some_iff.mp h1).1)⟩
          rw [h2]
          exact eq_of_beq (hl.2.2 i os us h1 h2)

theorem load_ok (S : Sane T r) {t : Ty} (h : solid r t = true) (w : Raw) : T.ok t (T.load t w) :=
  decode_has S T.depth t w 0 h (Nat.le_succ_of_le (S.small t))

end Ir.Wf

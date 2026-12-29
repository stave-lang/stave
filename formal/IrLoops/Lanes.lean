import IrArms
import IrMem.Defs
set_option autoImplicit false

namespace Ir.Loops

def laid (to : Nat → Word) (cs : Nat → Cells) (m : Mem) : Nat → Mem
  | 0 => m
  | i + 1 => (laid to cs m i).write (to i) (cs i)

theorem laid_live (to : Nat → Word) (cs : Nat → Cells) (m : Mem) : ∀ i, (laid to cs m i).live = m.live
  | 0 => rfl
  | i + 1 => (Mem.write_live _ _ _).trans (laid_live to cs m i)

theorem reach_live {n m : Mem} (h : n.live = m.live) (a : Word) (k : Nat) (w : Bool) : n.reach a k w = m.reach a k w := by
  unfold Mem.reach; rw [h]

theorem laid_byte (to : Nat → Word) (cs : Nat → Cells) (m : Mem) (x : Word) : ∀ i,
    (∀ l < i, ∀ j < (cs l).length, x ≠ to l + BitVec.ofNat 64 j) → (laid to cs m i).byte x = m.byte x
  | 0, _ => rfl
  | i + 1, h => (Opt.write_byte _ _ _ _ (h i (Nat.lt_succ_self i))).trans
      (laid_byte to cs m x i fun l hl => h l (Nat.lt_succ_of_lt hl))

theorem store_row {to : Nat → Word} {bs : Nat → List UInt8} {m : Mem} {w : Nat} : ∀ (n i : Nat),
    ((∀ k, i ≤ k → k < i + n → m.reach (to k) w true = none) ∧
      storeLanes (laid to (fun k => fit w (cells (bs k))) m i) w ((List.range' i n).map fun k => (some (to k), bs k)) =
        .ok (laid to (fun k => fit w (cells (bs k))) m (i + n))) ∨
    ((∃ k, i ≤ k ∧ k < i + n ∧ m.reach (to k) w true ≠ none) ∧
      ∃ e, storeLanes (laid to (fun k => fit w (cells (bs k))) m i) w ((List.range' i n).map fun k => (some (to k), bs k)) = .error e)
  | 0, i => .inl ⟨fun k h1 h2 => by omega, rfl⟩
  | n + 1, i => by
    simp only [List.range'_succ, List.map_cons, storeLanes]
    rw [reach_live (laid_live to _ m i)]
    cases hr : m.reach (to i) w true with
    | some e => exact .inr ⟨⟨i, Nat.le_refl i, by omega, by rw [hr]; exact Option.some_ne_none e⟩, e, rfl⟩
    | none =>
      rcases store_row (to := to) (bs := bs) (m := m) (w := w) n (i + 1) with ⟨h1, h2⟩ | ⟨⟨k, h1, h2, h3⟩, h4⟩
      · refine .inl ⟨fun k a b => ?_, ?_⟩
        · rcases Nat.eq_or_lt_of_le a with rfl | a
          · exact hr
          · exact h1 k a (by omega)
        · rw [show i + (n + 1) = i + 1 + n by omega]; exact h2
      · exact .inr ⟨⟨k, by omega, by omega, h3⟩, h4⟩

theorem load_row {src : Nat → Word} {m : Mem} {fill : Raw} {w : Nat} : ∀ (n i : Nat),
    ((∀ k, i ≤ k → k < i + n → m.reach (src k) w false = none) ∧
      ∃ bs, loadLanes m fill w i ((List.range' i n).map fun k => some (src k)) = .ok bs ∧ bs.length = n * w ∧
        ∀ k < n, ∀ j < w, bs[k * w + j]? = some ((m.byte (src (i + k) + BitVec.ofNat 64 j)).getD (fill ((i + k) * w + j)))) ∨
    ((∃ k, i ≤ k ∧ k < i + n ∧ m.reach (src k) w false ≠ none) ∧
      ∃ e, loadLanes m fill w i ((List.range' i n).map fun k => some (src k)) = .error e)
  | 0, i => .inl ⟨fun k h1 h2 => by omega, [], rfl, by simp, fun k hk => by omega⟩
  | n + 1, i => by
    simp only [List.range'_succ, List.map_cons, loadLanes]
    cases hr : m.reach (src i) w false with
    | some e => exact .inr ⟨⟨i, Nat.le_refl i, by omega, by rw [hr]; exact Option.some_ne_none e⟩, e, rfl⟩
    | none =>
      rcases load_row (src := src) (m := m) (fill := fill) (w := w) n (i + 1) with ⟨h1, bs, h2, h3, h4⟩ | ⟨⟨k, h1, h2, h3⟩, e, h4⟩
      · refine .inl ⟨fun k a b => ?_, _, by rw [h2]; rfl, ?_, fun k hk j hj => ?_⟩
        · rcases Nat.eq_or_lt_of_le a with rfl | a
          · exact hr
          · exact h1 k a (by omega)
        · simp only [List.length_append, Raw.at, List.length_map, List.length_range, h3, Nat.succ_mul]; omega
        · have len : ((m.raw (src i) fun j => fill (i * w + j)).at 0 w).length = w := by simp [Raw.at]
          cases k with
          | zero =>
            rw [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left (by rw [len]; exact hj)]
            simp only [Raw.at, List.getElem?_map, List.getElem?_range hj, Option.map_some, Mem.raw, Nat.zero_add, Nat.add_zero]
          | succ k =>
            have e1 : (k + 1) * w + j = w + (k * w + j) := by rw [Nat.succ_mul]; omega
            rw [e1, List.getElem?_append_right (by rw [len]; omega), len, Nat.add_sub_cancel_left, h4 k (by omega) j hj,
              show i + 1 + k = i + (k + 1) by omega]
      · exact .inr ⟨⟨k, by omega, by omega, h3⟩, e, by rw [h4]; rfl⟩

theorem zip_range {α β : Type} (f : Nat → α) (g : Nat → β) (n : Nat) :
    (((List.range n).map f).zipIdx.map fun x => (x.1, g x.2)) = (List.range' 0 n).map fun k => (f k, g k) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp

theorem bytes_nat : ∀ bs : List UInt8, bytes bs.length (nat bs) = bs
  | [] => rfl
  | b :: bs => by
    have hb := b.toNat_lt
    have e : nat (b :: bs) = b.toNat + 256 * nat bs := rfl
    have e1 : UInt8.ofNat (nat (b :: bs)) = b := by
      apply UInt8.toNat_inj.mp
      rw [e, UInt8.toNat_ofNat']; omega
    have e2 : nat (b :: bs) / 256 = nat bs := by rw [e]; omega
    rw [List.length_cons, bytes, e1, e2, bytes_nat bs]

theorem nat_lt : ∀ bs : List UInt8, nat bs < 256 ^ bs.length
  | [] => by simp [nat]
  | b :: bs => by
    have hb := b.toNat_lt
    have h := nat_lt bs
    have e : nat (b :: bs) = b.toNat + 256 * nat bs := rfl
    rw [e, List.length_cons, Nat.pow_succ]; omega

theorem at_length (r : Raw) (o n : Nat) : (r.at o n).length = n := by simp [Raw.at]

def whole (T : Types) (t : Ty) : Bool :=
  match T.key t with
  | .int _ w => (T.lay t).size == w.bits / 8
  | .float w => (T.lay t).size == w.bytes
  | _ => false

theorem fit_same {n : Nat} {c : Cells} (h : c.length = n) : fit n c = c := by
  subst h; simp [fit]

theorem store_load {T : Types} {t : Ty} (h : whole T t = true) (r : Raw) : T.store t (T.load t r) = cells (r.at 0 (T.lay t).size) := by
  unfold whole at h
  unfold Types.store Types.load Types.depth Types.encode Types.decode
  dsimp only
  cases hk : T.key t <;> rw [hk] at h <;> dsimp only at h ⊢ <;> first | (cases h; done) | skip
  · rename_i s w
    simp only [beq_iff_eq] at h
    simp only [Key.isInt, ite_true, Key.it, Val.toInt]
    have b8 : w.bits = 8 * (w.bits / 8) := by cases w <;> rfl
    have lt := nat_lt (r.at 0 (w.bits / 8))
    rw [at_length] at lt
    have e256 : 256 ^ (w.bits / 8) = 2 ^ w.bits := by
      conv => rhs; rw [b8, Nat.pow_mul]
    rw [e256] at lt
    have e : (IT.mk s w.bits).rep ((IT.mk s w.bits).wrap (r.nat 0 (w.bits / 8))) = r.nat 0 (w.bits / 8) := by
      have h1 := Arms.wrap_fits s w (r.nat 0 (w.bits / 8))
      have h2 := Arms.rep_val ⟨s, w.bits⟩ ((IT.mk s w.bits).wrap (r.nat 0 (w.bits / 8)))
      have h3 : (IT.mk s w.bits).wrap (r.nat 0 (w.bits / 8)) % (2 ^ w.bits : Nat) = (r.nat 0 (w.bits / 8) : Int) % (2 ^ w.bits : Nat) := by
        unfold IT.wrap
        dsimp only
        split
        · rw [Arms.rep_val]; simp
        · rw [Arms.rep_val]; simp
      have h4 : (r.nat 0 (w.bits / 8) : Int) % (2 ^ w.bits : Nat) = r.nat 0 (w.bits / 8) := Int.emod_eq_of_lt (by omega) (by unfold Raw.nat; omega)
      dsimp only at h2
      omega
    rw [e, h]
    have e2 : bytes (w.bits / 8) (r.nat 0 (w.bits / 8)) = r.at 0 (w.bits / 8) := by
      have := bytes_nat (r.at 0 (w.bits / 8))
      rwa [at_length] at this
    rw [e2]
    exact fit_same (by simp [cells, at_length])
  · rename_i w
    simp only [beq_iff_eq] at h
    rw [h]
    exact fit_same (by simp [cells, at_length])

theorem lane_bits (r : Raw) (n i w : Nat) (h : (i + 1) * w ≤ n) : (Val.bits (r.at 0 n)).lane w i = r.at (i * w) w := by
  rw [Nat.succ_mul] at h
  unfold Val.lane
  dsimp only
  refine List.ext_getElem? fun j => ?_
  by_cases hj : j < w
  · rw [List.getElem?_take_of_lt hj, List.getElem?_drop]
    simp only [Raw.at, List.getElem?_map]
    rw [List.getElem?_range (by omega), List.getElem?_range hj]
    simp
  · rw [List.getElem?_eq_none (by simp [Raw.at]; omega), List.getElem?_eq_none (by simp [Raw.at]; omega)]

theorem load_vec {T : Types} {t u : Ty} {n : Nat} (h : T.key t = .vec u n) (r : Raw) : T.load t r = .bits (r.at 0 (T.lay t).size) := by
  unfold Types.load Types.depth Types.decode
  rw [h]

def _root_.Ir.Fixed.Splat (F : Fixed) (T : Types) : Prop :=
  ∀ (t u : Ty) (n : Nat) (ks : List Key) (x : Val), T.key t = .vec u n → (T.lay t).size = n * (T.lay u).size → whole T u = true →
    T.ok u x → ∀ i < n, fit (T.lay u).size (cells ((T.load t (F.pure (.lane .vecSplat) ks [x])).lane (T.lay u).size i)) = T.store u x

end Ir.Loops

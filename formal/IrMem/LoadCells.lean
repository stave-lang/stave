import IrArms.Ints
import IrCode.Trace
import IrMem.Under
set_option autoImplicit false

namespace Ir.Opt.Load

def near (T : Types) : Nat → Ty → Nat → Bool
  | 0, _, _ => true
  | n + 1, t, L =>
    match T.key t with
    | .int _ w => decide (w.bits / 8 ≤ L)
    | .bool => decide (1 ≤ L)
    | .char => decide (4 ≤ L)
    | .ref _ u | .ptr _ u => decide ((if T.wide u then 16 else 8) ≤ L)
    | .fn _ _ _ => decide (16 ≤ L)
    | .float w => decide (w.bytes ≤ L)
    | .vec _ _ | .mask _ _ => decide ((T.lay t).size ≤ L)
    | .array u k => decide (k * (T.lay u).size ≤ L) && near T n u (T.lay u).size
    | .tuple us => (us.zip ((T.lay t).offs.headD [])).all fun p => decide (p.2 + (T.lay p.1).size ≤ L) && near T n p.1 (T.lay p.1).size
    | .adt _ _ => match T.shape t with
      | .struct us => (us.zip ((T.lay t).offs.headD [])).all fun p => decide (p.2 + (T.lay p.1).size ≤ L) && near T n p.1 (T.lay p.1).size
      | .enum vs => decide (4 ≤ L) && (List.range vs.length).all fun k =>
          ((vs.getD k []).zip ((T.lay t).offs.getD k [])).all fun p => decide (p.2 + (T.lay p.1).size ≤ L) && near T n p.1 (T.lay p.1).size
    | .str | .slice _ _ => true

theorem at_congr {r s : Raw} {o k : Nat} (h : ∀ i < k, r (o + i) = s (o + i)) : r.at o k = s.at o k := by
  unfold Raw.at
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem word_congr {r s : Raw} {o : Nat} (h : ∀ i < 8, r (o + i) = s (o + i)) : r.word o = s.word o := by
  unfold Raw.word
  rw [Raw.nat_congr h]

theorem near_spec {T : Types} : ∀ (n : Nat) (t : Ty) (L : Nat), near T n t L = true → ∀ (r s : Raw) (o : Nat), (∀ i < L, r (o + i) = s (o + i)) →
    T.decode n t r o = T.decode n t s o := by
  intro n
  induction n with
  | zero => intro t L _ r s o _; rfl
  | succ n ih =>
    intro t L h r s o e
    have part : ∀ l : List (Ty × Nat), (l.all fun p => decide (p.2 + (T.lay p.1).size ≤ L) && near T n p.1 (T.lay p.1).size) = true →
        l.map (fun p => T.decode n p.1 r (o + p.2)) = l.map fun p => T.decode n p.1 s (o + p.2) := by
      intro l hl
      refine List.map_congr_left fun p hp => ?_
      have := List.all_eq_true.mp hl p hp
      rw [Bool.and_eq_true, decide_eq_true_eq] at this
      refine ih _ _ this.2 r s _ fun i hi => ?_
      rw [Nat.add_assoc]
      exact e _ (by omega)
    unfold near at h
    unfold Types.decode
    cases hk : T.key t <;> simp only [hk] at h ⊢
    case int s' w =>
      rw [Raw.nat_congr fun i hi => e i (Nat.lt_of_lt_of_le hi (of_decide_eq_true h))]
    case bool => have := e 0 (of_decide_eq_true h); rw [Nat.add_zero] at this; rw [this]
    case char => rw [Raw.nat_congr fun i hi => e i (Nat.lt_of_lt_of_le hi (of_decide_eq_true h))]
    case ref b u =>
      cases hw : T.wide u <;> simp only [hw, ite_true, ite_false, Bool.false_eq_true, decide_eq_true_eq] at h ⊢
      · rw [word_congr fun i hi => e i (by omega)]
      · rw [word_congr fun i hi => e i (by omega), word_congr (r := r) (s := s) (o := o + 8) fun i hi => by rw [Nat.add_assoc]; exact e _ (by omega)]
    case ptr b u =>
      cases hw : T.wide u <;> simp only [hw, ite_true, ite_false, Bool.false_eq_true, decide_eq_true_eq] at h ⊢
      · rw [word_congr fun i hi => e i (by omega)]
      · rw [word_congr fun i hi => e i (by omega), word_congr (r := r) (s := s) (o := o + 8) fun i hi => by rw [Nat.add_assoc]; exact e _ (by omega)]
    case fn =>
      rw [decide_eq_true_eq] at h
      rw [word_congr fun i hi => e i (by omega), word_congr (r := r) (s := s) (o := o + 8) fun i hi => by rw [Nat.add_assoc]; exact e _ (by omega)]
    case float w => rw [at_congr fun i hi => e i (Nat.lt_of_lt_of_le hi (of_decide_eq_true h))]
    case vec => rw [at_congr fun i hi => e i (Nat.lt_of_lt_of_le hi (of_decide_eq_true h))]
    case mask => rw [at_congr fun i hi => e i (Nat.lt_of_lt_of_le hi (of_decide_eq_true h))]
    case array u k =>
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      refine congrArg Val.agg (List.map_congr_left fun i hi => ih _ _ h.2 r s _ fun j hj => ?_)
      have hi := List.mem_range.mp hi
      have : i * (T.lay u).size + (T.lay u).size ≤ k * (T.lay u).size := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
      rw [Nat.add_assoc]
      exact e _ (by omega)
    case tuple us => rw [part _ h]
    case adt d gs =>
      cases hs : T.shape t <;> simp only [hs] at h ⊢
      · rw [part _ h]
      · rename_i vs
        rw [Bool.and_eq_true, decide_eq_true_eq] at h
        rw [Raw.nat_congr (r := r) (s := s) (k := 4) fun i hi => e i (by omega)]
        generalize s.nat o 4 = k
        by_cases hk : k < vs.length
        · rw [part _ (List.all_eq_true.mp h.2 k (List.mem_range.mpr hk))]
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
          simp

def narrow (T : Types) (t : Ty) : Bool := near T T.depth t (T.lay t).size

theorem narrow_spec {T : Types} {t : Ty} (h : narrow T t = true) : Narrow T t := fun r s e =>
  near_spec _ _ _ h r s 0 fun i hi => by rw [Nat.zero_add]; exact e i hi

def flat (T : Types) (t : Ty) : Bool :=
  match T.key t with
  | .int _ w => (T.lay t).size == w.bits / 8
  | .bool => (T.lay t).size == 1
  | .char => (T.lay t).size == 4
  | .ref _ u | .ptr _ u => (T.lay t).size == if T.wide u then 16 else 8
  | .fn _ _ _ => (T.lay t).size == 16
  | .float w => (T.lay t).size == w.bytes
  | .vec _ _ | .mask _ _ => true
  | _ => false

def Over (cs : Cells) (r : Raw) : Prop := ∀ i b, cs[i]? = some (some b) → r i = b

theorem fit_same {cs : Cells} {n : Nat} (h : cs.length = n) : fit n cs = cs := by
  unfold fit
  rw [h, Nat.sub_self, List.replicate_zero, List.append_nil, ← h, List.take_length]

theorem cells_length (bs : List UInt8) : (cells bs).length = bs.length := by simp [cells]

theorem bytes_length : ∀ n z, (bytes n z).length = n
  | 0, _ => rfl
  | n + 1, z => by simp [bytes, bytes_length n]

theorem over_at {bs : List UInt8} {pre post : List UInt8} {r : Raw} (h : Over (cells (pre ++ bs ++ post)) r) : r.at pre.length bs.length = bs := by
  apply List.ext_getElem?
  intro i
  unfold Raw.at
  rw [List.getElem?_map]
  by_cases hi : i < bs.length
  · rw [List.getElem?_range hi, List.getElem?_eq_getElem hi, Option.map_some]
    refine congrArg some (h (pre.length + i) bs[i] ?_)
    simp only [cells, List.getElem?_map]
    rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, List.getElem?_append_left hi,
      List.getElem?_eq_getElem hi]; rfl
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]; rfl

theorem over_nat {n z : Nat} {r : Raw} (h : Over (cells (bytes n z)) r) : r.nat 0 n = z % 256 ^ n := by
  have := over_at (pre := []) (post := []) (bs := bytes n z) (r := r) (by simpa using h)
  rw [bytes_length] at this
  unfold Raw.nat
  rw [show ([] : List UInt8).length = 0 from rfl] at this
  rw [this, Ir.Code.nat_bytes]

theorem over_word {a : Word} {r : Raw} (h : Over (cells (bytes 8 a.toNat)) r) : r.word 0 = a := by
  unfold Raw.word
  rw [over_nat h, Nat.mod_eq_of_lt a.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem over_words {a b : Word} {r : Raw} (h : Over (cells (bytes 8 a.toNat ++ bytes 8 b.toNat)) r) : r.word 0 = a ∧ r.word 8 = b := by
  have h1 := over_at (pre := []) (bs := bytes 8 a.toNat) (post := bytes 8 b.toNat) (r := r) (by simpa using h)
  have h2 := over_at (pre := bytes 8 a.toNat) (bs := bytes 8 b.toNat) (post := []) (r := r) (by simpa using h)
  rw [bytes_length, List.length_nil] at h1
  rw [bytes_length, bytes_length] at h2
  unfold Raw.word Raw.nat
  rw [h1, h2, Ir.Code.nat_bytes, Ir.Code.nat_bytes, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]
  simp

theorem flat_store {T : Types} {t : Ty} {v : Val} (h : flat T t = true) (ok : T.ok t v) {r : Raw} (o : Over (T.store t v) r) : T.load t r = v := by
  unfold Types.ok Types.depth Types.has at ok
  unfold Types.store Types.depth Types.encode at o
  unfold Types.load Types.depth Types.decode
  unfold flat at h
  dsimp only at o
  cases hk : T.key t <;> simp only [hk] at h ok o ⊢ <;> first | (cases h; done) | skip
  case int s w =>
    cases v <;> simp only at ok <;> first | (cases ok; done) | skip
    rename_i z
    simp only [Key.isInt, ite_true, Key.it, Val.toInt] at o
    rw [eq_of_beq h] at o
    rw [fit_same (by rw [cells_length, bytes_length])] at o
    rw [over_nat o]
    have e : 256 ^ (w.bits / 8) = 2 ^ w.bits := by cases w <;> rfl
    have lt : (IT.mk s w.bits).rep z < 2 ^ w.bits := by
      unfold IT.rep
      have : (0 : Int) < (2 ^ w.bits : Nat) := by exact_mod_cast Nat.two_pow_pos w.bits
      have := Int.emod_lt_of_pos z this
      have := Int.emod_nonneg z (b := ((2 ^ w.bits : Nat) : Int)) (by omega)
      dsimp only
      omega
    rw [e, Nat.mod_eq_of_lt lt, Arms.wrap_rep ok]
  case bool =>
    cases v <;> simp only at ok <;> first | (cases ok; done) | skip
    rename_i b
    simp only [Key.isInt, ite_true, Key.it, Val.toInt] at o
    rw [eq_of_beq h] at o
    rw [fit_same (by rw [cells_length, bytes_length])] at o
    have := o 0 (UInt8.ofNat ((IT.mk false 1).rep (if b then 1 else 0))) (by simp [bytes, cells])
    rw [this]
    cases b <;> rfl
  case char =>
    cases v <;> simp only at ok <;> first | (cases ok; done) | skip
    rename_i z
    simp only [Key.isInt, ite_true, Key.it, Val.toInt] at o
    rw [eq_of_beq h] at o
    rw [fit_same (by rw [cells_length, bytes_length])] at o
    rw [over_nat o]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    unfold IT.rep
    dsimp only
    congr 1
    omega
  case float w =>
    cases v <;> simp only at ok <;> first | (cases ok; done) | skip
    rename_i bs
    rw [eq_of_beq h] at o
    rw [fit_same (by rw [cells_length]; exact eq_of_beq ok)] at o
    have := over_at (pre := []) (post := []) (bs := bs) (r := r) (by simpa using o)
    rw [eq_of_beq ok] at this
    exact congrArg Val.bits this
  case vec =>
    cases v <;> simp only at ok <;> first | (cases ok; done) | skip
    rename_i bs
    simp only at o
    rw [fit_same (by rw [cells_length]; exact eq_of_beq ok)] at o
    have := over_at (pre := []) (post := []) (bs := bs) (r := r) (by simpa using o)
    rw [eq_of_beq ok] at this
    exact congrArg Val.bits this
  case mask w k =>
    cases v <;> simp only at ok <;> first | (cases ok; done) | skip
    rename_i bs
    rw [Bool.and_eq_true] at ok
    simp only at o
    rw [fit_same (by rw [cells_length]; exact eq_of_beq ok.1)] at o
    have := over_at (pre := []) (post := []) (bs := bs) (r := r) (by simpa using o)
    rw [eq_of_beq ok.1] at this
    rw [show r.at 0 (T.lay t).size = bs from this]
    exact congrArg Val.bits (eq_of_beq ok.2)
  case fn =>
    cases v <;> simp only at ok <;> first | (cases ok; done) | skip
    rename_i a b
    simp only at o
    rw [eq_of_beq h, fit_same (by rw [cells_length, List.length_append, bytes_length, bytes_length])] at o
    obtain ⟨h1, h2⟩ := over_words o
    rw [h1, show r.word (0 + 8) = b from h2]
  case ref b u =>
    cases hw : T.wide u <;> simp only [hw, ite_true, ite_false, Bool.false_eq_true] at h o ⊢
    · cases v <;> simp only [hw] at ok <;> first | (cases ok; done) | skip
      rw [eq_of_beq h, fit_same (by rw [cells_length, bytes_length])] at o
      rw [over_word o]; rfl
    · cases v <;> simp only [hw] at ok <;> first | (cases ok; done) | skip
      simp only at o
      rw [eq_of_beq h, fit_same (by rw [cells_length, List.length_append, bytes_length, bytes_length])] at o
      obtain ⟨h1, h2⟩ := over_words o
      rw [h1, show r.word (0 + 8) = _ from h2]
  case ptr b u =>
    cases hw : T.wide u <;> simp only [hw, ite_true, ite_false, Bool.false_eq_true] at h o ⊢
    · cases v <;> simp only [hw] at ok <;> first | (cases ok; done) | skip
      rw [eq_of_beq h, fit_same (by rw [cells_length, bytes_length])] at o
      rw [over_word o]; rfl
    · cases v <;> simp only [hw] at ok <;> first | (cases ok; done) | skip
      simp only at o
      rw [eq_of_beq h, fit_same (by rw [cells_length, List.length_append, bytes_length, bytes_length])] at o
      obtain ⟨h1, h2⟩ := over_words o
      rw [h1, show r.word (0 + 8) = _ from h2]

theorem Reads.stored {T : Types} {n : Mem} {a : Word} {t : Ty} {v : Val} (h : flat T t = true) (ok : T.ok t v)
    (small : (T.lay t).size ≤ 2 ^ 64) (hr : n.reach a (T.lay t).size false = none) : Reads T (n.write a (T.store t v)) a t v := by
  have len := store_length T t v
  refine ⟨by rw [reach_write]; exact hr, (n.write a (T.store t v)).raw a (fun _ => 0), fun i _ b hb => ?_, flat_store h ok fun i b hb => ?_⟩
  · simp only [Mem.raw, hb, Option.getD_some]
  · have hi : i < (T.store t v).length := (List.getElem?_eq_some_iff.mp hb).1
    simp only [Mem.raw]
    rw [Ir.Code.write_byte _ _ _ _ (by omega)]
    have e : (a + BitVec.ofNat 64 i - a).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [e, ite_eq_left hi, List.getD_eq_getElem?_getD, hb]
    rfl

end Ir.Opt.Load

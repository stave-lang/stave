import Leaf.Lower
import Leaf.AggStore

set_option autoImplicit false

namespace Leaf.Lower

open A64Leaf (isScalarTy scalarByteWidth)
open Leaf.Agg (Kit ev ev_opnd Does LoadOk castTo inst splitInst)

def byteAt (w : BitVec 64) (j : Nat) : BitVec 8 := (w >>> (8 * j)).setWidth 8

theorem byteAt_bit {w : BitVec 64} {j i : Nat} : (byteAt w j).getLsbD i = (decide (i < 8) && w.getLsbD (8 * j + i)) := by
  unfold byteAt
  simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]

def lowOf (s : Nat) (w : BitVec 64) : BitVec 64 := (w.setWidth (8 * s)).setWidth 64

theorem lowOf_bit {w : BitVec 64} {s i : Nat} : (lowOf s w).getLsbD i = (decide (i < 8 * s) && w.getLsbD i) := by
  unfold lowOf
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
  by_cases h : i < 64
  · simp [h]
  · rw [BitVec.getLsbD_of_ge w i (Nat.le_of_not_lt h)]; simp

theorem byte_ext {x y : BitVec 8} (h : ∀ i, i < 8 → x.getLsbD i = y.getLsbD i) : x = y := BitVec.eq_of_getLsbD_eq fun i hi => h i hi

theorem byteAt_low {w : BitVec 64} {s j : Nat} (h : j < s) : byteAt (lowOf s w) j = byteAt w j :=
  byte_ext fun i hi => by rw [byteAt_bit, byteAt_bit, lowOf_bit]; simp [show 8 * j + i < 8 * s by omega]

theorem byteAt_high {w : BitVec 64} {s j : Nat} (h : s ≤ j) : byteAt (lowOf s w) j = 0 :=
  byte_ext fun i hi => by rw [byteAt_bit, lowOf_bit]; simp [show ¬ 8 * j + i < 8 * s by omega]

theorem byteAt_zero (j : Nat) : byteAt 0#64 j = 0 := byte_ext fun i hi => by rw [byteAt_bit]; simp

theorem byteAt_shr {w : BitVec 64} {k j : Nat} : byteAt (w >>> (8 * k)) j = byteAt w (k + j) :=
  byte_ext fun i hi => by
    rw [byteAt_bit, byteAt_bit, BitVec.getLsbD_ushiftRight, show 8 * k + (8 * j + i) = 8 * (k + j) + i by omega]

theorem byteAt_cat_low {a b : BitVec 64} {k j : Nat} (h : j < k) : byteAt (a ||| b <<< (8 * k)) j = byteAt a j :=
  byte_ext fun i hi => by
    rw [byteAt_bit, byteAt_bit, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    simp [show 8 * j + i < 8 * k by omega]

theorem byteAt_cat_high {a b : BitVec 64} {k j : Nat} (h : k ≤ j) (hj : j < 8) (ha : byteAt a j = 0) :
    byteAt (a ||| b <<< (8 * k)) j = byteAt b (j - k) :=
  byte_ext fun i hi => by
    have h1 := congrArg (fun x => x.getLsbD i) ha
    simp only [byteAt_bit, hi, decide_true, Bool.true_and] at h1
    rw [byteAt_bit, byteAt_bit, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, h1]
    simp [show ¬ 8 * j + i < 8 * k by omega, show 8 * j + i < 64 by omega, show 8 * j + i - 8 * k = 8 * (j - k) + i by omega]

theorem word_ext {x y : BitVec 64} (h : ∀ j, j < 8 → byteAt x j = byteAt y j) : x = y := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  have h1 := congrArg (fun z => z.getLsbD (i % 8)) (h (i / 8) (by omega))
  simp only [byteAt_bit, show i % 8 < 8 by omega, decide_true, Bool.true_and, show 8 * (i / 8) + i % 8 = i by omega] at h1
  exact h1

def Calc.val (g : Ir.Opnd → BitVec 64) : Calc → BitVec 64
  | .num z => BitVec.ofNat 64 z
  | .word o => g o
  | .low o s => lowOf s (g o)
  | .cut a s => lowOf s (a.val g)
  | .shr a k => a.val g >>> (8 * k)
  | .cat a b k => a.val g ||| b.val g <<< (8 * k)

theorem apart_of {ps : List Piece} (h : apart ps = true) {p q : Piece} (hp : p ∈ ps) (hq : q ∈ ps) :
    p = q ∨ p.1 + p.2.1 ≤ q.1 ∨ q.1 + q.2.1 ≤ p.1 := by
  unfold apart at h
  have h := List.pairwise_iff_getElem.mp (of_decide_eq_true h)
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
  rcases Nat.lt_trichotomy i j with hl | hl | hl
  · exact .inr (h i j hi hj hl)
  · subst hl; exact .inl rfl
  · exact .inr ((h j i hj hi hl).symm)

theorem low_bytes {ps : List Piece} (ha : apart ps = true) (g : Ir.Opnd → BitVec 64) {h o : Nat} {q : Piece} (hq : q ∈ ps)
    (h1 : q.1 = o) (h2 : 2 ^ h < q.2.1) : (∀ i, 2 ^ h ≤ i → i < 8 → byteAt ((Calc.low q.2.2 (2 ^ h)).val g) i = 0) ∧
      ∀ p ∈ ps, ∀ d, d < p.2.1 → o ≤ p.1 + d → p.1 + d < o + 2 ^ h → byteAt ((Calc.low q.2.2 (2 ^ h)).val g) (p.1 + d - o) = byteAt (g p.2.2) d := by
  refine ⟨fun i h4 _ => byteAt_high h4, fun p hp d hd h4 h5 => ?_⟩
  rcases apart_of ha hp hq with rfl | h6 | h6
  · rw [show p.1 + d - o = d by omega]
    exact byteAt_low (by omega)
  · omega
  · omega

theorem cut_bytes {ps : List Piece} (ha : apart ps = true) (g : Ir.Opnd → BitVec 64) {h o : Nat} {q : Piece} (_ : h ≤ 3) (hq : q ∈ ps)
    (h1 : q.1 < o) (h2 : o + 2 ^ h ≤ q.1 + q.2.1) :
    (∀ i, 2 ^ h ≤ i → i < 8 → byteAt ((Calc.cut (.shr (.word q.2.2) (o - q.1)) (2 ^ h)).val g) i = 0) ∧
      ∀ p ∈ ps, ∀ d, d < p.2.1 → o ≤ p.1 + d → p.1 + d < o + 2 ^ h →
        byteAt ((Calc.cut (.shr (.word q.2.2) (o - q.1)) (2 ^ h)).val g) (p.1 + d - o) = byteAt (g p.2.2) d := by
  refine ⟨fun i h4 _ => byteAt_high h4, fun p hp d hd h4 h5 => ?_⟩
  rcases apart_of ha hp hq with rfl | h6 | h6
  · refine (byteAt_low (by omega)).trans (byteAt_shr.trans ?_)
    rw [show o - p.1 + (p.1 + d - o) = d by omega]
    rfl
  · omega
  · omega

theorem part_bytes {ps : List Piece} (ha : apart ps = true) (g : Ir.Opnd → BitVec 64) : ∀ (h o : Nat) (c : Calc), h ≤ 3 →
    part ps h o = some c → (∀ i, 2 ^ h ≤ i → i < 8 → byteAt (c.val g) i = 0) ∧
      ∀ p ∈ ps, ∀ d, d < p.2.1 → o ≤ p.1 + d → p.1 + d < o + 2 ^ h → byteAt (c.val g) (p.1 + d - o) = byteAt (g p.2.2) d := by
  intro h
  induction h with
  | zero =>
    intro o c h3 hc
    unfold part at hc
    split at hc
    · rename_i p' hf
      have hm := List.mem_of_find?_eq_some hf
      have hb := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      cases hc
      refine ⟨fun i h1 h2 => byteAt_high h1, fun p hp d hd h1 h2 => ?_⟩
      rcases apart_of ha hp hm with rfl | h4 | h4
      · rw [show p.1 + d - o = d by omega]
        exact byteAt_low (by omega)
      · omega
      · omega
    · split at hc
      · rename_i hn
        cases hc
        refine ⟨fun i _ _ => byteAt_zero i, fun p hp d hd h1 h2 => ?_⟩
        have := List.all_eq_true.mp hn p hp
        simp only [Bool.or_eq_true, decide_eq_true_eq] at this
        omega
      · split at hc
        · rename_i q hf
          have hq := List.mem_of_find?_eq_some hf
          have hb := List.find?_some hf
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          cases hc
          exact cut_bytes ha g (by omega) hq hb.1 hb.2
        · split at hc
          · rename_i q hf
            have hq := List.mem_of_find?_eq_some hf
            have hb := List.find?_some hf
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
            cases hc
            exact low_bytes ha g hq hb.1 hb.2
          · cases hc
  | succ h ih =>
    intro o c h3 hc
    have hpow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by rw [Nat.pow_succ]; omega
    have h8 : 2 ^ (h + 1) ≤ 8 := Nat.pow_le_pow_right (by omega) h3
    unfold part at hc
    split at hc
    · rename_i p' hf
      have hm := List.mem_of_find?_eq_some hf
      have hb := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hb
      cases hc
      constructor
      · intro i h1 h2
        split
        · rename_i h4; rw [h4] at h1; omega
        · exact byteAt_high h1
      · intro p hp d hd h1 h2
        rcases apart_of ha hp hm with rfl | h4 | h4
        · rw [show p.1 + d - o = d by omega]
          split
          · rfl
          · exact byteAt_low (by omega)
        · omega
        · omega
    · split at hc
      · rename_i hn
        cases hc
        refine ⟨fun i _ _ => byteAt_zero i, fun p hp d hd h1 h2 => ?_⟩
        have := List.all_eq_true.mp hn p hp
        simp only [Bool.or_eq_true, decide_eq_true_eq] at this
        omega
      · split at hc
        · rename_i q hf
          have hq := List.mem_of_find?_eq_some hf
          have hb := List.find?_some hf
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          cases hc
          exact cut_bytes ha g h3 hq hb.1 hb.2
        split at hc
        · rename_i q hf
          have hq := List.mem_of_find?_eq_some hf
          have hb := List.find?_some hf
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
          cases hc
          exact low_bytes ha g hq hb.1 hb.2
        dsimp only at hc
        split at hc
        · rename_i a h1 h2
          cases hc
          obtain ⟨a1, a2⟩ := ih o _ (by omega) h1
          obtain ⟨b1, b2⟩ := ih (o + 2 ^ h) _ (by omega) h2
          refine ⟨fun i h4 h5 => a1 i (by omega) h5, fun p hp d hd h4 h5 => ?_⟩
          by_cases h6 : p.1 + d < o + 2 ^ h
          · exact a2 p hp d hd h4 h6
          · have := b2 p hp d hd (by omega) (by omega)
            rw [← this, a1 _ (by omega) (by omega)]
            exact (byteAt_zero _).symm
        · rename_i a b _ h1 h2
          cases hc
          obtain ⟨a1, a2⟩ := ih o _ (by omega) h1
          obtain ⟨b1, b2⟩ := ih (o + 2 ^ h) _ (by omega) h2
          constructor
          · intro i h4 h5
            exact (byteAt_cat_high (by omega) h5 (a1 i (by omega) h5)).trans (b1 _ (by omega) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) h5))
          · intro p hp d hd h4 h5
            by_cases h6 : p.1 + d < o + 2 ^ h
            · exact (byteAt_cat_low (by omega)).trans (a2 p hp d hd h4 h6)
            · refine (byteAt_cat_high (by omega) (by omega) (a1 _ (by omega) (by omega))).trans ?_
              rw [show p.1 + d - o - 2 ^ h = p.1 + d - (o + 2 ^ h) by omega]
              exact b2 p hp d hd (by omega) (by omega)
        · cases hc

theorem Does.append {F : Ir.Fixed} {B : Ir.Tables} {is js : List Ir.Inst} {e e1 e2 : Ir.Env} {m m1 m2 : Ir.Mem}
    (h : Does F B is e m e1 m1) (k : Does F B js e1 m1 e2 m2) : Does F B (is ++ js) e m e2 m2 := by
  induction h with
  | nil => exact k
  | cons a b c _ ih => exact .cons a b c (ih k)

theorem widthOf_bits {s : Nat} {w : Ir.IntW} (h : widthOf s = some w) : w.bits = 8 * s ∧ 0 < s ∧ s ≤ 8 ∧ (s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 8) := by
  unfold widthOf at h
  split at h <;> first | cases h | skip
  all_goals exact ⟨rfl, by omega, by omega, by omega⟩

theorem num_key {T : Ir.Types} {s : Nat} {t : Ir.Ty} (h : isNum T s t = true) :
    ∃ w, T.key t = .int false w ∧ w.bits = 8 * s ∧ 0 < s ∧ s ≤ 8 ∧ (s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 8) ∧ (T.lay t).size = s := by
  unfold isNum at h
  split at h
  · rename_i w hw
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨a, b, c, d⟩ := widthOf_bits hw
    exact ⟨w, h.1, a, b, c, d, h.2⟩
  · cases h

structure Tools.Ok (T : Ir.Types) (K : Tools) : Prop where
  kit : K.kit.ok T = true
  flag : T.key K.flag = .bool
  num : ∀ s u, K.num s = some u → isNum T s u = true
  place : ∀ s u q, K.num s = some u → K.place s = some q → splitInst.keyThin T q = true ∧ T.pointee q = u

theorem tools_ok {T : Ir.Types} {K : Tools} (h : K.ok T = true) : K.Ok T := by
  unfold Tools.ok at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, fun s u hu => ?_, fun s u q hu hq => ?_⟩
  · unfold Tools.num at hu
    cases hf : K.nums.find? (fun p => p.1 == s) with
    | none => rw [hf] at hu; cases hu
    | some p =>
      rw [hf] at hu; cases hu
      have := List.all_eq_true.mp h3 p (List.mem_of_find?_eq_some hf)
      unfold numOk at this
      rw [Bool.and_eq_true] at this
      have h4 := List.find?_some hf
      simp only [beq_iff_eq] at h4
      rw [← h4]; exact this.1
  · unfold Tools.num at hu
    unfold Tools.place at hq
    cases hf : K.nums.find? (fun p => p.1 == s) with
    | none => rw [hf] at hu; cases hu
    | some p =>
      rw [hf] at hu hq; cases hu
      have := List.all_eq_true.mp h3 p (List.mem_of_find?_eq_some hf)
      unfold numOk at this
      rw [Bool.and_eq_true] at this
      have h5 := List.all_eq_true.mp this.2 q (by rw [Option.bind_some] at hq; rw [hq]; simp)
      simpa using h5

theorem wrap_low {T : Ir.Types} {s : Nat} {t : Ir.Ty} (h : isNum T s t = true) (v : Ir.Val) :
    Ir.Cast.run T t .wrap v = .int ((v.word.setWidth (8 * s)).toNat : Nat) := by
  obtain ⟨w, hk, hb, h0, h8, _⟩ := num_key h
  unfold Ir.Cast.run
  dsimp only
  rw [hk]
  change Ir.Val.int ((Ir.IT.mk false w.bits).wrap v.toInt) = _
  congr 1
  unfold Ir.IT.wrap
  rw [ite_eq_right (by rintro ⟨h, _⟩; cases h), hb, Leaf.Agg.word_int, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  unfold Ir.IT.rep
  dsimp only
  congr 1
  have h1 : (2 ^ (8 * s) : Nat) ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 (by omega)
  have h2 : ((v.toInt % ((2 ^ 64 : Nat) : Int)) % ((2 ^ (8 * s) : Nat) : Int)) = v.toInt % ((2 ^ (8 * s) : Nat) : Int) :=
    Int.emod_emod_of_dvd _ (Int.natCast_dvd_natCast.mpr h1)
  rw [← h2]
  have h3 : 0 ≤ v.toInt % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg _ (by decide)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h3
  rw [hn]
  rfl

theorem int_word (n : Nat) (x : BitVec 64) (h : n = x.toNat) : (Ir.Val.int (n : Int)).word = x := by
  subst h
  change BitVec.ofInt 64 (x.toNat : Int) = x
  rw [BitVec.ofInt_natCast]
  simp

section Emit

variable {F : Ir.Fixed} {B : Ir.Tables} {K : Tools}

theorem len_opaque (hK : K.Ok B.types) : (B.types.key K.kit.len).opaque = false := by
  have h := hK.kit
  unfold Leaf.Agg.Kit.ok at h
  simp only [Bool.and_eq_true] at h
  rw [(Leaf.Agg.len_key h.1.1.2).1]; rfl

theorem kit_len (hK : K.Ok B.types) : Leaf.Agg.isLen B.types K.kit.len = true := by
  have h := hK.kit
  unfold Leaf.Agg.Kit.ok at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.2

theorem kit_ptr (hK : K.Ok B.types) : Leaf.Agg.isPtr B.types K.kit.ptr = true := by
  have h := hK.kit
  unfold Leaf.Agg.Kit.ok at h
  simp only [Bool.and_eq_true] at h
  exact h.1.2

theorem step_wrap {t : Ir.Ty} {r : Ir.Vid} {a : Ir.Opnd} {x : Ir.Val} {e : Ir.Env} {m : Ir.Mem}
    (hk : (B.types.key t).opaque = false) (ha : ev B.types e a = some x) :
    Does F B [wrapTo r t a] e m (e.set (some r) (some (Ir.Cast.run B.types t .wrap x))) m := by
  refine .cons (fill := fun _ => 0) (v := some (Ir.Cast.run B.types t .wrap x)) nofun ?_ ⟨nofun, nofun⟩ .nil
  change Ir.act F B m _ (.cast .wrap) (some t) [] [Ir.opnd F B e a] = _
  rw [ev_opnd ha F]
  have hp : B.types.param (.cast .wrap) t [] = false := by unfold Ir.Types.param; rw [hk]; rfl
  unfold Ir.act
  exact ite_eq_right (fun hx => by have := hp.symm.trans hx; cases this)

theorem step_low (hK : K.Ok B.types) {s : Nat} {u : Ir.Ty} (hu : K.num s = some u) {r : Ir.Vid} {a : Ir.Opnd} {x : Ir.Val} {e : Ir.Env}
    {m : Ir.Mem} (ha : ev B.types e a = some x) :
    Does F B [wrapTo r u a] e m (e.set (some r) (some (.int ((x.word.setWidth (8 * s)).toNat : Nat)))) m := by
  have h := hK.num s u hu
  obtain ⟨w, hk, _⟩ := num_key h
  have := step_wrap (F := F) (r := r) (m := m) (t := u) (by rw [hk]; rfl) ha
  rwa [wrap_low h] at this

theorem step_len (hK : K.Ok B.types) {r : Ir.Vid} {a : Ir.Opnd} {x : Ir.Val} {e : Ir.Env} {m : Ir.Mem}
    (ha : ev B.types e a = some x) :
    Does F B [castTo r K.kit.len a] e m (e.set (some r) (some (.int x.word.toNat))) m := by
  refine Leaf.Agg.do_cast (len_opaque hK) ha ?_
  rw [Leaf.Agg.cast_len (kit_len hK)]
  exact .nil

theorem step_total (hK : K.Ok B.types) {r : Ir.Vid} {o : Ir.Total} {a b : Ir.Opnd} {x y : Ir.Val} {e : Ir.Env} {m : Ir.Mem}
    (ha : ev B.types e a = some x) (hb : ev B.types e b = some y) :
    Does F B [two K r o a b] e m (e.set (some r) (some (o.run B.types K.kit.len K.kit.len x y))) m := by
  have hk := (Leaf.Agg.len_key (kit_len hK)).1
  refine .cons (fill := fun _ => 0) (v := some (o.run B.types K.kit.len K.kit.len x y)) nofun ?_ ⟨nofun, nofun⟩ .nil
  change Ir.act F B m _ (.total o) (some K.kit.len) [some K.kit.len, some K.kit.len] [Ir.opnd F B e a, Ir.opnd F B e b] = _
  rw [ev_opnd ha F, ev_opnd hb F]
  have hp : B.types.param (.total o) K.kit.len [B.types.key K.kit.len, B.types.key K.kit.len] = false := by
    unfold Ir.Types.param; rw [hk]; rfl
  unfold Ir.act
  exact ite_eq_right (fun hx => by have := hp.symm.trans hx; cases this)

theorem masked_eq {k : Nat} (h : k < 8) : (Ir.IT.mk false 64).masked ((8 * k : Nat) : Int) = 8 * k := by
  unfold Ir.IT.masked
  dsimp only
  omega

theorem wrap64 (n : Nat) : (Ir.IT.mk false 64).wrap (n : Int) = ((n % 2 ^ 64 : Nat) : Int) := by
  unfold Ir.IT.wrap
  rw [ite_eq_right (by rintro ⟨h, _⟩; cases h)]
  unfold Ir.IT.rep
  dsimp only
  omega

theorem rep64 (x : BitVec 64) : (Ir.IT.mk false 64).rep (x.toNat : Int) = x.toNat := by
  unfold Ir.IT.rep
  dsimp only
  have := x.isLt
  omega

theorem run_shr (hK : K.Ok B.types) (x : BitVec 64) {k : Nat} (h : k < 8) :
    Ir.Total.shrWrap.run B.types K.kit.len K.kit.len (.int x.toNat) (.int (8 * k : Nat)) = .int (x >>> (8 * k)).toNat := by
  have hk := (Leaf.Agg.len_key (kit_len hK)).1
  unfold Ir.Total.run
  rw [hk]
  change Ir.Val.int ((x.toNat : Int) / 2 ^ (Ir.IT.mk false 64).masked ((8 * k : Nat) : Int)) = _
  rw [masked_eq h, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem run_shl (hK : K.Ok B.types) (x : BitVec 64) {k : Nat} (h : k < 8) :
    Ir.Total.shlWrap.run B.types K.kit.len K.kit.len (.int x.toNat) (.int (8 * k : Nat)) = .int (x <<< (8 * k)).toNat := by
  have hk := (Leaf.Agg.len_key (kit_len hK)).1
  unfold Ir.Total.run
  rw [hk]
  change Ir.Val.int ((Ir.IT.mk false 64).wrap ((x.toNat : Int) * 2 ^ (Ir.IT.mk false 64).masked ((8 * k : Nat) : Int))) = _
  rw [masked_eq h, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, ← wrap64]
  rfl

theorem run_or (hK : K.Ok B.types) (x y : BitVec 64) :
    Ir.Total.or.run B.types K.kit.len K.kit.len (.int x.toNat) (.int y.toNat) = .int (x ||| y).toNat := by
  have hk := (Leaf.Agg.len_key (kit_len hK)).1
  unfold Ir.Total.run
  rw [hk]
  change Ir.Val.int ((Ir.IT.mk false 64).wrap (Nat.lor ((Ir.IT.mk false 64).rep (x.toNat : Int)) ((Ir.IT.mk false 64).rep (y.toNat : Int)) : Nat)) = _
  rw [rep64, rep64, wrap64]
  have h1 : Nat.lor x.toNat y.toNat = (x ||| y).toNat := by rw [BitVec.toNat_or]; rfl
  rw [h1, Nat.mod_eq_of_lt (x ||| y).isLt]

def Far (nm : Nat → Ir.Vid) (n : Nat) (o : Ir.Opnd) : Prop := ∀ v, o = .val v → ∀ k, k < n → v ≠ nm k

def Keeps (nm : Nat → Ir.Vid) (n n1 : Nat) (e e1 : Ir.Env) : Prop := ∀ v, (∀ k, n ≤ k → k < n1 → v ≠ nm k) → e1.val v = e.val v

theorem Keeps.refl {nm : Nat → Ir.Vid} {n n1 : Nat} {e : Ir.Env} : Keeps nm n n1 e e := fun _ _ => rfl

theorem Keeps.trans {nm : Nat → Ir.Vid} {n n1 n2 : Nat} {e e1 e2 : Ir.Env} (h : Keeps nm n n1 e e1) (k : Keeps nm n1 n2 e1 e2)
    (h1 : n ≤ n1) (h2 : n1 ≤ n2) : Keeps nm n n2 e e2 := fun v hv =>
  (k v fun j a b => hv j (Nat.le_trans h1 a) b).trans (h v fun j a b => hv j a (Nat.lt_of_lt_of_le b h2))

theorem Keeps.wide {nm : Nat → Ir.Vid} {n n1 p p1 : Nat} {e e1 : Ir.Env} (h : Keeps nm n n1 e e1) (h1 : p ≤ n) (h2 : n1 ≤ p1) :
    Keeps nm p p1 e e1 := fun v hv => h v fun j a b => hv j (Nat.le_trans h1 a) (Nat.lt_of_lt_of_le b h2)

theorem set_val {e : Ir.Env} {r v : Ir.Vid} {x : Ir.Val} (h : v ≠ r) : (e.set (some r) (some x)).val v = e.val v := by
  change Ir.Env.val (e.insert r x) v = _
  rw [Leaf.Live.val_insert, ite_eq_right (fun h1 => h h1.symm)]

theorem Keeps.set {nm : Nat → Ir.Vid} {n : Nat} {e : Ir.Env} {x : Ir.Val} : Keeps nm n (n + 1) e (e.set (some (nm n)) (some x)) :=
  fun _ hv => set_val (hv n (Nat.le_refl n) (Nat.lt_succ_self n))

theorem Keeps.ev {nm : Nat → Ir.Vid} {n n1 : Nat} {e e1 : Ir.Env} (h : Keeps nm n n1 e e1) {T : Ir.Types} {o : Ir.Opnd}
    (ho : ∀ v, o = .val v → ∀ k, n ≤ k → k < n1 → v ≠ nm k) : ev T e1 o = ev T e o :=
  Leaf.Agg.ev_other fun v hv => h v (ho v hv)

def Calc.opnds : Calc → List Ir.Opnd
  | .num _ => []
  | .word o | .low o _ => [o]
  | .cut a _ => a.opnds
  | .shr a _ => a.opnds
  | .cat a b _ => a.opnds ++ b.opnds

def wordOf (T : Ir.Types) (e : Ir.Env) (o : Ir.Opnd) : BitVec 64 := ((ev T e o).getD (.int 0)).word

theorem lit_ev {T : Ir.Types} {e : Ir.Env} {n : Nat} : ev T e (.int (n : Int) none) = some (.int (n : Int)) := rfl

theorem emit_mono {nm : Nat → Ir.Vid} : ∀ {c : Calc} {n n1 : Nat} {is : List Ir.Inst} {x : Ir.Opnd},
    emit K nm c n = some (is, x, n1) → n ≤ n1
  | .num z, n, n1, is, x, h => by unfold emit at h; split at h <;> cases h; exact Nat.le_refl _
  | .word o, n, n1, is, x, h => by unfold emit at h; cases h; omega
  | .low o s, n, n1, is, x, h => by unfold emit at h; split at h <;> cases h; omega
  | .cut a s, n, n1, is, x, h => by
    unfold emit at h
    split at h
    · rename_i h1 _
      have := emit_mono h1
      cases h
      omega
    · cases h
  | .shr a k, n, n1, is, x, h => by
    unfold emit at h
    split at h
    · cases h
    · rename_i h1
      have := emit_mono h1
      split at h <;> cases h
      omega
  | .cat a b k, n, n1, is, x, h => by
    unfold emit at h
    split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
      · rename_i h2
        have := emit_mono h1
        have := emit_mono h2
        split at h <;> cases h
        omega

theorem emit_ok (hK : K.Ok B.types) {nm : Nat → Ir.Vid} (hi : ∀ i j, nm i = nm j → i = j) {m : Ir.Mem} {N : Nat} {e0 : Ir.Env} :
    ∀ {c : Calc} {n n1 : Nat} {is : List Ir.Inst} {x : Ir.Opnd} {e : Ir.Env}, emit K nm c n = some (is, x, n1) → n1 ≤ N →
      (∀ o ∈ c.opnds, Far nm N o ∧ (ev B.types e0 o).isSome = true) → (∀ o, Far nm N o → ev B.types e o = ev B.types e0 o) →
      ∃ e1, Does F B is e m e1 m ∧ n ≤ n1 ∧ Keeps nm n n1 e e1 ∧ Far (fun k => nm (n1 + k)) (N - n1) x ∧
        ev B.types e1 x = some (.int (c.val (wordOf B.types e0)).toNat)
  | .num z, n, n1, is, x, e, h, _, _, _ => by
    unfold emit at h
    split at h
    · rename_i hz
      cases h
      refine ⟨e, .nil, Nat.le_refl _, .refl, nofun, ?_⟩
      change some (Ir.Val.int (z : Int)) = some (.int (BitVec.ofNat 64 z).toNat)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz]
    · cases h
  | .word o, n, n1, is, x, e, h, hN, ho, he => by
    unfold emit at h
    cases h
    obtain ⟨h1, h2⟩ := ho o (by simp [Calc.opnds])
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h2
    refine ⟨_, step_len hK ((he o h1).trans hv), Nat.le_succ _, .set, ?_, ?_⟩
    · intro v h k hk he
      cases h
      have := hi _ _ he
      omega
    · rw [Leaf.Agg.ev_set]
      change _ = some (Ir.Val.int ((wordOf B.types e0 o).toNat : Int))
      unfold wordOf
      rw [hv]; rfl
  | .low o s, n, n1, is, x, e, h, hN, ho, he => by
    unfold emit at h
    split at h
    · cases h
    · rename_i u hu
      cases h
      obtain ⟨h1, h2⟩ := ho o (by simp [Calc.opnds])
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h2
      refine ⟨_, Does.append (step_low hK hu ((he o h1).trans hv)) (step_len hK Leaf.Agg.ev_set), by omega,
        Keeps.trans .set (Keeps.set (n := n + 1)) (by omega) (by omega), ?_, ?_⟩
      · intro v h k hk he
        cases h
        have := hi _ _ he
        omega
      · rw [Leaf.Agg.ev_set]
        change _ = some (Ir.Val.int ((lowOf s (wordOf B.types e0 o)).toNat : Int))
        unfold wordOf lowOf
        rw [hv, Option.getD_some]
        obtain ⟨_, _, _, _, h8, _⟩ := num_key (hK.num s u hu)
        rw [int_word _ ((v.word.setWidth (8 * s)).setWidth 64)]
        symm
        rw [BitVec.toNat_setWidth]
        refine Nat.mod_eq_of_lt ?_
        exact Nat.lt_of_lt_of_le (v.word.setWidth (8 * s)).isLt (Nat.pow_le_pow_right (n := 2) (by omega) (show 8 * s ≤ 64 by omega))
  | .cut a s, n, n1, is, x, e, h, hN, ho, he => by
    unfold emit at h
    split at h
    · rename_i is1 x1 n2 u h1 hu
      cases h
      obtain ⟨e1, d1, l1, k1, f1, v1⟩ := emit_ok hK hi h1 (by omega) ho he
      refine ⟨_, Does.append d1 (Does.append (step_low hK hu v1) (step_len hK Leaf.Agg.ev_set)), by omega,
        Keeps.trans k1 (Keeps.trans .set (Keeps.set (n := n2 + 1)) (by omega) (by omega)) l1 (by omega), ?_, ?_⟩
      · intro v h k hk he
        cases h
        have := hi _ _ he
        omega
      · rw [Leaf.Agg.ev_set, int_word _ (a.val (wordOf B.types e0)) rfl]
        change _ = some (Ir.Val.int ((lowOf s (a.val (wordOf B.types e0))).toNat : Int))
        unfold lowOf
        obtain ⟨_, _, _, _, h8, _⟩ := num_key (hK.num s u hu)
        rw [int_word _ (((a.val (wordOf B.types e0)).setWidth (8 * s)).setWidth 64)]
        symm
        rw [BitVec.toNat_setWidth]
        refine Nat.mod_eq_of_lt ?_
        exact Nat.lt_of_lt_of_le ((a.val (wordOf B.types e0)).setWidth (8 * s)).isLt (Nat.pow_le_pow_right (n := 2) (by omega) (show 8 * s ≤ 64 by omega))
    · cases h
  | .shr a k, n, n1, is, x, e, h, hN, ho, he => by
    unfold emit at h
    split at h
    · cases h
    · rename_i is1 x1 n2 h1
      split at h
      · rename_i hk
        cases h
        obtain ⟨e1, d1, l1, k1, f1, v1⟩ := emit_ok hK hi h1 (by omega) ho he
        refine ⟨_, Does.append d1 (step_total hK v1 (lit_ev (n := 8 * k))), by omega, Keeps.trans k1 .set l1 (by omega), ?_, ?_⟩
        · intro v h k hk he
          cases h
          have := hi _ _ he
          omega
        · rw [Leaf.Agg.ev_set, run_shr hK _ hk]; rfl
      · cases h
  | .cat a b k, n, n1, is, x, e, h, hN, ho, he => by
    unfold emit at h
    split at h
    · cases h
    · rename_i is1 x1 n2 h1
      split at h
      · cases h
      · rename_i is2 x2 n3 h2
        split at h
        · rename_i hk
          cases h
          have ln : n2 ≤ n3 := emit_mono h2
          obtain ⟨e1, d1, l1, k1, f1, v1⟩ := emit_ok hK hi h1 (by omega) (fun o hm => ho o (by simp [Calc.opnds, hm])) he
          obtain ⟨e2, d2, l2, k2, f2, v2⟩ := emit_ok hK hi h2 (by omega) (fun o hm => ho o (by simp [Calc.opnds, hm]))
            (e := e1) (fun o hf => by
              rw [k1.ev (fun v hv k _ h2 => hf v hv k (by omega))]; exact he o hf)
          have v1' : ev B.types e2 x1 = _ := (k2.ev fun v hv k h3 h4 => by
            have := f1 v hv (k - n2) (by omega)
            simpa [show n2 + (k - n2) = k by omega] using this).trans v1
          have k3 : Keeps nm n3 (n3 + 1) e2 _ := Keeps.set (nm := nm) (n := n3) (e := e2)
            (x := .int ((b.val (wordOf B.types e0) <<< (8 * k)).toNat : Int))
          refine ⟨_, Does.append d1 (Does.append d2 (Does.append (is := [_]) (js := [_]) (step_total hK v2 (lit_ev (n := 8 * k)))
            (step_total hK (x := .int (a.val (wordOf B.types e0)).toNat) (y := .int (b.val (wordOf B.types e0) <<< (8 * k)).toNat) ?_ ?_))),
            by omega, ?_, ?_, ?_⟩
          · rw [run_shl hK _ hk]
            refine (k3.ev fun v hv j h3 h4 => ?_).trans v1'
            have := f1 v hv (j - n2) (by omega)
            simpa [show n2 + (j - n2) = j by omega] using this
          · rw [run_shl hK _ hk]
            exact Leaf.Agg.ev_set
          · rw [run_shl hK _ hk]
            exact Keeps.trans k1 (Keeps.trans k2 (Keeps.trans k3 (Keeps.set (n := n3 + 1)) (by omega) (by omega)) l2 (by omega)) l1 (by omega)
          · intro v h k hk he
            cases h
            have := hi _ _ he
            omega
          · rw [Leaf.Agg.ev_set, run_or hK]; rfl
        · cases h

theorem emits_mono {nm : Nat → Ir.Vid} : ∀ {cs : List Calc} {n n1 : Nat} {is : List Ir.Inst} {xs : List Ir.Opnd},
    emitAll K nm cs n = some (is, xs, n1) → n ≤ n1
  | [], n, n1, is, x, h => by cases h; exact Nat.le_refl _
  | c :: cs, n, n1, is, x, h => by
    unfold emitAll at h
    split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
      · rename_i h2
        cases h
        have := emit_mono h1
        have := emits_mono h2
        omega

theorem emits_ok (hK : K.Ok B.types) {nm : Nat → Ir.Vid} (hi : ∀ i j, nm i = nm j → i = j) {m : Ir.Mem} {N : Nat} {e0 : Ir.Env} :
    ∀ {cs : List Calc} {n n1 : Nat} {is : List Ir.Inst} {xs : List Ir.Opnd} {e : Ir.Env}, emitAll K nm cs n = some (is, xs, n1) →
      n1 ≤ N → (∀ c ∈ cs, ∀ o ∈ c.opnds, Far nm N o ∧ (ev B.types e0 o).isSome = true) →
      (∀ o, Far nm N o → ev B.types e o = ev B.types e0 o) →
      ∃ e1, Does F B is e m e1 m ∧ Keeps nm n n1 e e1 ∧
        xs.map (ev B.types e1) = (cs.map (Calc.val (wordOf B.types e0))).map fun w => some (.int (w.toNat : Int))
  | [], n, n1, is, xs, e, h, _, _, _ => by cases h; exact ⟨e, .nil, .refl, rfl⟩
  | c :: cs, n, n1, is, xs, e, h, hN, ho, he => by
    unfold emitAll at h
    split at h
    · cases h
    · rename_i is1 x1 n2 h1
      split at h
      · cases h
      · rename_i is2 xs2 n3 h2
        cases h
        have ln := emits_mono h2
        obtain ⟨e1, d1, l1, k1, f1, v1⟩ := emit_ok hK hi h1 (by omega) (ho c List.mem_cons_self) he
        obtain ⟨e2, d2, k2, v2⟩ := emits_ok hK hi h2 hN (fun c' hc => ho c' (List.mem_cons_of_mem _ hc))
          (e := e1) (fun o hf => by rw [k1.ev (fun v hv k _ h2 => hf v hv k (by omega))]; exact he o hf)
        refine ⟨e2, Does.append d1 d2, k1.trans k2 l1 ln, ?_⟩
        have hx := (k2.ev fun v hv k h3 h4 => by
          have := f1 v hv (k - n2) (by omega)
          simpa [show n2 + (k - n2) = k by omega] using this).trans v1
        rw [List.map_cons, List.map_cons, List.map_cons, v2, hx]

end Emit

end Leaf.Lower

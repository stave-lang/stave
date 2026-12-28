import Leaf.AggInst

set_option autoImplicit false

namespace Leaf.Agg

open A64Leaf (isScalarTy ValRep scalarByteWidth)
open Leaf (Image Words Held bytes_length bytes_get)

abbrev Slotted := List ((Ir.Ty × Nat) × Ir.Val)

def Spread (enc : Ir.Ty → Ir.Val → Ir.Cells) : Nat → Slotted → Prop
  | _, [] => True
  | cur, ((t, o), v) :: r => cur ≤ o ∧ Spread enc (o + (enc t v).length) r

theorem spread_low {enc : Ir.Ty → Ir.Val → Ir.Cells} : ∀ {fs : Slotted} {cur : Nat}, Spread enc cur fs →
    ∀ {i : Nat} {t : Ir.Ty} {o : Nat} {v : Ir.Val}, fs[i]? = some ((t, o), v) → cur ≤ o
  | [], _, _, _, _, _, _, h => by cases h
  | ((t, o), v) :: r, cur, h, i, t', o', v', hi => by
    cases i with
    | zero => cases hi; exact h.1
    | succ i => exact Nat.le_trans h.1 (Nat.le_trans (Nat.le_add_right _ _) (spread_low h.2 hi))

theorem fields_at {enc : Ir.Ty → Ir.Val → Ir.Cells} : ∀ {fs : Slotted} {cur : Nat}, Spread enc cur fs →
    ∀ {i : Nat} {t : Ir.Ty} {o : Nat} {v : Ir.Val} {j : Nat} {x : Option UInt8}, fs[i]? = some ((t, o), v) →
      (enc t v)[j]? = some x → (Ir.fields enc cur fs)[o + j - cur]? = some x
  | [], _, _, _, _, _, _, _, _, h, _ => by cases h
  | ((t, o), v) :: r, cur, h, i, t', o', v', j, x, hi, hj => by
    have hc := h.1
    simp only [Ir.fields]
    cases i with
    | zero =>
      cases hi
      have hl := (List.getElem?_eq_some_iff.mp hj).1
      rw [List.getElem?_append_left (by simp only [List.length_append, List.length_replicate]; omega),
        List.getElem?_append_right (by simp only [List.length_replicate]; omega), List.length_replicate]
      rw [show o + j - cur - (o - cur) = j by omega]
      exact hj
    | succ i =>
      have h1 := spread_low h.2 hi
      have h2 := fields_at h.2 hi hj
      rw [List.getElem?_append_right (by simp only [List.length_append, List.length_replicate]; omega)]
      simp only [List.length_append, List.length_replicate]
      rw [show o' + j - cur - (o - cur + (enc t v).length) = o' + j - (o + (enc t v).length) by omega]
      exact h2

theorem fields_only {enc : Ir.Ty → Ir.Val → Ir.Cells} : ∀ {fs : Slotted} {cur : Nat}, Spread enc cur fs →
    ∀ {x : Nat} {b : UInt8}, (Ir.fields enc cur fs)[x]? = some (some b) →
      ∃ (i : Nat) (t : Ir.Ty) (o : Nat) (v : Ir.Val) (j : Nat), fs[i]? = some ((t, o), v) ∧ cur + x = o + j ∧
        (enc t v)[j]? = some (some b)
  | [], _, _, _, _, h => by cases h
  | ((t, o), v) :: r, cur, h, x, b, hx => by
    have hc := h.1
    simp only [Ir.fields] at hx
    by_cases h1 : x < o - cur + (enc t v).length
    · rw [List.getElem?_append_left (by simpa only [List.length_append, List.length_replicate] using h1)] at hx
      by_cases h2 : x < o - cur
      · rw [List.getElem?_append_left (by simpa only [List.length_replicate] using h2), List.getElem?_replicate,
          ite_eq_left h2] at hx
        cases hx
      · rw [List.getElem?_append_right (by simp only [List.length_replicate]; omega), List.length_replicate] at hx
        exact ⟨0, t, o, v, x - (o - cur), rfl, by omega, hx⟩
    · rw [List.getElem?_append_right (by simp only [List.length_append, List.length_replicate]; omega)] at hx
      simp only [List.length_append, List.length_replicate] at hx
      obtain ⟨i, t', o', v', j, h3, h4, h5⟩ := fields_only h.2 hx
      exact ⟨i + 1, t', o', v', j, h3, by omega, h5⟩

theorem fit_get {n j : Nat} {c : Ir.Cells} {b : UInt8} : (Ir.fit n c)[j]? = some (some b) ↔ j < n ∧ c[j]? = some (some b) := by
  unfold Ir.fit
  rw [List.getElem?_take]
  by_cases h : j < n
  · rw [ite_eq_left h]
    by_cases h1 : j < c.length
    · rw [List.getElem?_append_left h1]; exact ⟨fun h2 => ⟨h, h2⟩, fun h2 => h2.2⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt h1), List.getElem?_replicate]
      constructor
      · intro h2; split at h2 <;> cases h2
      · intro h2; rw [List.getElem?_eq_none (Nat.le_of_not_lt h1)] at h2; cases h2.2
  · rw [ite_eq_right h]; exact ⟨fun h2 => by (cases h2), fun h2 => absurd h2.1 h⟩

theorem fit_length (n : Nat) (c : Ir.Cells) : (Ir.fit n c).length = n := by
  unfold Ir.fit
  simp only [List.length_take, List.length_append, List.length_replicate]
  omega

def ByteIn (ws : List (BitVec 64)) (x : Nat) (b : UInt8) : Prop :=
  ∀ w, ws[x / 8]? = some w → (w >>> (8 * (x % 8))).setWidth 8 = BitVec.ofNat 8 b.toNat

theorem image_iff {cs : Ir.Cells} {ws : List (BitVec 64)} :
    Image cs ws ↔ ws.length = (cs.length + 7) / 8 ∧ ∀ (j : Nat) (b : UInt8), cs[j]? = some (some b) → ByteIn ws j b :=
  ⟨fun h => ⟨h.1, fun j b hj w hw => h.2 j b w hj hw⟩, fun h => ⟨h.1, fun j b w hj hw => h.2 j b hj w hw⟩⟩

def Filled (enc : Ir.Ty → Ir.Val → Ir.Cells) (fs : Slotted) (ws : List (BitVec 64)) : Prop :=
  ∀ (i : Nat) (t : Ir.Ty) (o : Nat) (v : Ir.Val), fs[i]? = some ((t, o), v) → ∀ (j : Nat) (b : UInt8),
    (enc t v)[j]? = some (some b) → ByteIn ws (o + j) b

def Inside (enc : Ir.Ty → Ir.Val → Ir.Cells) (n : Nat) (fs : Slotted) : Prop :=
  ∀ (i : Nat) (t : Ir.Ty) (o : Nat) (v : Ir.Val), fs[i]? = some ((t, o), v) → o + (enc t v).length ≤ n

theorem image_fields {enc : Ir.Ty → Ir.Val → Ir.Cells} {n : Nat} {fs : Slotted} {ws : List (BitVec 64)}
    (h : Spread enc 0 fs) (hi : Inside enc n fs) :
    Image (Ir.fit n (Ir.fields enc 0 fs)) ws ↔ ws.length = (n + 7) / 8 ∧ Filled enc fs ws := by
  rw [image_iff, fit_length]
  refine and_congr_right fun _ => ⟨fun h1 i t o v h2 j b h3 => ?_, fun h1 j b h2 => ?_⟩
  · refine h1 _ _ (fit_get.mpr ⟨?_, ?_⟩)
    · have := (List.getElem?_eq_some_iff.mp h3).1
      have := hi i t o v h2
      omega
    · have := fields_at h h2 h3
      rwa [Nat.sub_zero] at this
  · obtain ⟨i, t, o, v, k, h3, h4, h5⟩ := fields_only h (fit_get.mp h2).2
    rw [Nat.zero_add] at h4
    rw [h4]
    exact h1 i t o v h3 k b h5

theorem image_tagged {enc : Ir.Ty → Ir.Val → Ir.Cells} {n k : Nat} {fs : Slotted} {ws : List (BitVec 64)}
    (h : Spread enc 4 fs) (hi : Inside enc n fs) (hn : 4 ≤ n) :
    Image (Ir.fit n (Ir.cells (Ir.bytes 4 k) ++ Ir.fields enc 4 fs)) ws ↔
      ws.length = (n + 7) / 8 ∧ (∀ j, j < 4 → ByteIn ws j (UInt8.ofNat (k / 256 ^ j))) ∧ Filled enc fs ws := by
  have hl : (Ir.cells (Ir.bytes 4 k)).length = 4 := by simp [Ir.cells, bytes_length]
  rw [image_iff, fit_length]
  refine and_congr_right fun _ => ⟨fun h1 => ⟨fun j hj => ?_, fun i t o v h2 j b h3 => ?_⟩, fun h1 j b h2 => ?_⟩
  · refine h1 _ _ (fit_get.mpr ⟨by omega, ?_⟩)
    rw [List.getElem?_append_left (by omega)]
    unfold Ir.cells
    rw [List.getElem?_map, bytes_get _ _ _ hj]
    rfl
  · refine h1 _ _ (fit_get.mpr ⟨?_, ?_⟩)
    · have := (List.getElem?_eq_some_iff.mp h3).1
      have := hi i t o v h2
      omega
    · have h4 := spread_low h h2
      rw [List.getElem?_append_right (by omega), hl]
      exact fields_at h h2 h3
  · obtain ⟨h3, h4⟩ := fit_get.mp h2
    by_cases hj : j < 4
    · rw [List.getElem?_append_left (by omega)] at h4
      unfold Ir.cells at h4
      rw [List.getElem?_map, bytes_get _ _ _ hj] at h4
      cases h4
      exact h1.1 j hj
    · rw [List.getElem?_append_right (by omega), hl] at h4
      obtain ⟨i, t, o, v, m, h5, h6, h7⟩ := fields_only h h4
      have e : j = o + m := by omega
      rw [e]
      exact h1.2 i t o v h5 m b h7

theorem bit_ofNat {n k i : Nat} (h : i < n) : (BitVec.ofNat n k)[i] = k.testBit i := by
  rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]
  simp [h]

theorem tag_word {ws : List (BitVec 64)} {k : Nat} : (∀ j, j < 4 → ByteIn ws j (UInt8.ofNat (k / 256 ^ j))) ↔
    ∀ w, ws[0]? = some w → w.setWidth 32 = BitVec.ofNat 32 k := by
  have byte : ∀ (j : Nat) (w : BitVec 64), (w >>> (8 * j)).setWidth 8 = BitVec.ofNat 8 (UInt8.ofNat (k / 256 ^ j)).toNat ↔
      ∀ i, i < 8 → w.getLsbD (8 * j + i) = k.testBit (8 * j + i) := by
    intro j w
    have e : BitVec.ofNat 8 (UInt8.ofNat (k / 256 ^ j)).toNat = BitVec.ofNat 8 (k >>> (8 * j)) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.pow_mul]
      simp
    rw [e]
    constructor
    · intro h i hi
      have := congrArg (fun x => x.getLsbD i) h
      simpa [hi, bit_ofNat, Nat.testBit_shiftRight] using this
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simpa [hi, bit_ofNat, Nat.testBit_shiftRight] using h i hi
  constructor
  · intro h w hw
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have h1 := h (i / 8) (by omega) w (by rw [Nat.div_eq_of_lt (show i / 8 < 8 by omega)]; exact hw)
    rw [Nat.mod_eq_of_lt (show i / 8 < 8 by omega)] at h1
    have h2 := (byte _ _).mp h1 (i % 8) (Nat.mod_lt _ (by decide))
    rw [show 8 * (i / 8) + i % 8 = i by omega] at h2
    simpa [hi, bit_ofNat] using h2
  · intro h j hj w hw
    rw [Nat.div_eq_of_lt (show j < 8 by omega)] at hw
    rw [Nat.mod_eq_of_lt (show j < 8 by omega)]
    refine (byte _ _).mpr fun i hi => ?_
    have := congrArg (fun x => x.getLsbD (8 * j + i)) (h w hw)
    simpa [show 8 * j + i < 32 by omega, bit_ofNat] using this

theorem Filled.word {enc : Ir.Ty → Ir.Val → Ir.Cells} {fs : Slotted} {ws : List (BitVec 64)} (h : Filled enc fs ws) {i : Nat}
    {t : Ir.Ty} {o : Nat} {v : Ir.Val} (hi : fs[i]? = some ((t, o), v)) (hl : 0 < (enc t v).length)
    (hs : o % 8 + (enc t v).length ≤ 8) {w : BitVec 64} (hw : ws[o / 8]? = some w) :
    Image (enc t v) [w >>> (8 * (o % 8))] := by
  refine image_iff.mpr ⟨by simp only [List.length_cons, List.length_nil]; omega, fun j b hj x hx => ?_⟩
  have hlt := (List.getElem?_eq_some_iff.mp hj).1
  rw [Nat.div_eq_of_lt (by omega)] at hx
  cases hx
  have h1 := h i t o v hi j b hj w (by rw [show (o + j) / 8 = o / 8 by omega]; exact hw)
  rw [show (o + j) % 8 = o % 8 + j by omega] at h1
  rw [Nat.mod_eq_of_lt (show j < 8 by omega), ← BitVec.shiftRight_add, ← Nat.mul_add]
  exact h1

theorem Filled.part {enc : Ir.Ty → Ir.Val → Ir.Cells} {fs : Slotted} {ws : List (BitVec 64)} (h : Filled enc fs ws) {i : Nat}
    {t : Ir.Ty} {o : Nat} {v : Ir.Val} (hi : fs[i]? = some ((t, o), v)) (ho : o % 8 = 0)
    (hs : o + (enc t v).length ≤ 8 * ws.length) :
    Image (enc t v) ((ws.drop (o / 8)).take (((enc t v).length + 7) / 8)) := by
  refine image_iff.mpr ⟨by simp only [List.length_take, List.length_drop]; omega, fun j b hj x hx => ?_⟩
  have hlt := (List.getElem?_eq_some_iff.mp hj).1
  rw [List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop] at hx
  have h1 := h i t o v hi j b hj x (by rw [show (o + j) / 8 = o / 8 + j / 8 by omega]; exact hx)
  rw [show (o + j) % 8 = j % 8 by omega] at h1
  exact h1

theorem image_byte {cs : Ir.Cells} {ws : List (BitVec 64)} (h : Image cs ws) {j : Nat} {b : UInt8}
    (hj : cs[j]? = some (some b)) : ByteIn ws j b := (image_iff.mp h).2 j b hj

theorem Filled.set {enc : Ir.Ty → Ir.Val → Ir.Cells} {fs : Slotted} {ws ws' : List (BitVec 64)} (h : Filled enc fs ws) {n : Nat}
    {t : Ir.Ty} {o : Nat} {v' : Ir.Val} (hnew : ∀ (j : Nat) (b : UInt8), (enc t v')[j]? = some (some b) → ByteIn ws' (o + j) b)
    (hold : ∀ (i : Nat) (t : Ir.Ty) (o : Nat) (v : Ir.Val), i ≠ n → fs[i]? = some ((t, o), v) → ∀ (j : Nat) (b : UInt8),
      (enc t v)[j]? = some (some b) → ByteIn ws (o + j) b → ByteIn ws' (o + j) b) :
    Filled enc (fs.set n ((t, o), v')) ws' := by
  intro i u q x hi j b hj
  rw [List.getElem?_set] at hi
  split at hi
  · split at hi
    · cases hi; exact hnew j b hj
    · cases hi
  · rename_i hne
    exact hold i u q x (fun h => hne h.symm) hi j b hj (h i u q x hi j b hj)

def fieldTys (T : Ir.Types) (t : Ir.Ty) : Option (List Ir.Ty) :=
  match T.key t with
  | .tuple us => some us
  | .adt _ _ => match T.shape t with
    | .struct us => some us
    | .enum _ => none
  | _ => none

def slotted (us : List Ir.Ty) (os : List Nat) (vs : List Ir.Val) : Slotted := (us.zip os).zip vs

theorem struct_scalar {T : Ir.Types} {t : Ir.Ty} {us : List Ir.Ty} (h : fieldTys T t = some us) : isScalarTy T t = false := by
  unfold fieldTys at h
  unfold isScalarTy
  split at h <;> first | (rename_i hk; rw [hk]) | cases h

theorem store_struct {T : Ir.Types} {t : Ir.Ty} {us : List Ir.Ty} (h : fieldTys T t = some us) (vs : List Ir.Val) :
    T.store t (.agg vs) = Ir.fit (T.lay t).size
      (Ir.fields (T.encode T.keys.size) 0 (slotted us ((T.lay t).offs.headD []) vs)) := by
  unfold fieldTys at h
  unfold Ir.Types.store Ir.Types.depth Ir.Types.encode slotted
  dsimp only
  split at h
  · rename_i hk; cases h; rw [hk]
  · rename_i hk
    split at h
    · rename_i hs; cases h; rw [hk]; dsimp only; rw [hs]
    · cases h
  · cases h

theorem words_struct {T : Ir.Types} {t : Ir.Ty} {us : List Ir.Ty} (h : fieldTys T t = some us) {vs : List Ir.Val}
    {ws : List (BitVec 64)} (hs : Spread (T.encode T.keys.size) 0 (slotted us ((T.lay t).offs.headD []) vs))
    (hi : Inside (T.encode T.keys.size) (T.lay t).size (slotted us ((T.lay t).offs.headD []) vs)) :
    Words T t (.agg vs) ws ↔ T.ok t (.agg vs) ∧ ws.length = ((T.lay t).size + 7) / 8 ∧
      Filled (T.encode T.keys.size) (slotted us ((T.lay t).offs.headD []) vs) ws := by
  unfold Words
  rw [ite_eq_right (by rw [struct_scalar h]; decide), store_struct h, image_fields hs hi]

theorem words_make {T : Ir.Types} {t : Ir.Ty} {us : List Ir.Ty} (h : fieldTys T t = some us) {vs : List Ir.Val}
    {ws : List (BitVec 64)} (hs : Spread (T.encode T.keys.size) 0 (slotted us ((T.lay t).offs.headD []) vs))
    (hi : Inside (T.encode T.keys.size) (T.lay t).size (slotted us ((T.lay t).offs.headD []) vs)) (hok : T.ok t (.agg vs))
    (hl : ws.length = ((T.lay t).size + 7) / 8)
    (hf : Filled (T.encode T.keys.size) (slotted us ((T.lay t).offs.headD []) vs) ws) : Words T t (.agg vs) ws :=
  (words_struct h hs hi).mpr ⟨hok, hl, hf⟩

theorem words_get {T : Ir.Types} {t : Ir.Ty} {us : List Ir.Ty} (h : fieldTys T t = some us) {vs : List Ir.Val}
    {ws : List (BitVec 64)} (hs : Spread (T.encode T.keys.size) 0 (slotted us ((T.lay t).offs.headD []) vs))
    (hi : Inside (T.encode T.keys.size) (T.lay t).size (slotted us ((T.lay t).offs.headD []) vs))
    (hw : Words T t (.agg vs) ws) {i : Nat} {u : Ir.Ty} {o : Nat} {v : Ir.Val} (hu : us[i]? = some u)
    (ho : ((T.lay t).offs.headD [])[i]? = some o) (hv : vs[i]? = some v) :
    (∀ w, 0 < (T.encode T.keys.size u v).length → o % 8 + (T.encode T.keys.size u v).length ≤ 8 → ws[o / 8]? = some w →
        Image (T.encode T.keys.size u v) [w >>> (8 * (o % 8))]) ∧
      (o % 8 = 0 → Image (T.encode T.keys.size u v)
        ((ws.drop (o / 8)).take (((T.encode T.keys.size u v).length + 7) / 8))) := by
  obtain ⟨_, h1, h2⟩ := (words_struct h hs hi).mp hw
  have hf : (slotted us ((T.lay t).offs.headD []) vs)[i]? = some ((u, o), v) := by
    unfold slotted
    rw [List.getElem?_zip_eq_some, List.getElem?_zip_eq_some]
    exact ⟨⟨hu, ho⟩, hv⟩
  refine ⟨fun w a b c => h2.word hf a b c, fun a => h2.part hf a ?_⟩
  have := hi i u o v hf
  omega

theorem words_set {T : Ir.Types} {t : Ir.Ty} {us : List Ir.Ty} (h : fieldTys T t = some us) {vs : List Ir.Val}
    {ws ws' : List (BitVec 64)} (hs : Spread (T.encode T.keys.size) 0 (slotted us ((T.lay t).offs.headD []) vs))
    (hi : Inside (T.encode T.keys.size) (T.lay t).size (slotted us ((T.lay t).offs.headD []) vs))
    (hw : Words T t (.agg vs) ws) {n : Nat} {v' : Ir.Val}
    (hs' : Spread (T.encode T.keys.size) 0 (slotted us ((T.lay t).offs.headD []) (vs.set n v')))
    (hi' : Inside (T.encode T.keys.size) (T.lay t).size (slotted us ((T.lay t).offs.headD []) (vs.set n v')))
    (hok : T.ok t (.agg (vs.set n v'))) (hl : ws'.length = ws.length)
    (hnew : ∀ (u : Ir.Ty) (o : Nat), us[n]? = some u → ((T.lay t).offs.headD [])[n]? = some o → ∀ (j : Nat) (b : UInt8),
      (T.encode T.keys.size u v')[j]? = some (some b) → ByteIn ws' (o + j) b)
    (hold : ∀ (i : Nat) (u : Ir.Ty) (o : Nat) (v : Ir.Val), i ≠ n → us[i]? = some u →
      ((T.lay t).offs.headD [])[i]? = some o → vs[i]? = some v → ∀ (j : Nat) (b : UInt8),
        (T.encode T.keys.size u v)[j]? = some (some b) → ByteIn ws (o + j) b → ByteIn ws' (o + j) b) :
    Words T t (.agg (vs.set n v')) ws' := by
  obtain ⟨_, h1, h2⟩ := (words_struct h hs hi).mp hw
  refine words_make h hs' hi' hok (hl.trans h1) fun i u o v hf j b hj => ?_
  unfold slotted at hf
  rw [List.getElem?_zip_eq_some, List.getElem?_zip_eq_some] at hf
  obtain ⟨⟨hu, ho⟩, hv⟩ := hf
  rw [List.getElem?_set] at hv
  split at hv
  · rename_i e
    split at hv
    · cases hv; subst e; exact hnew u o hu ho j b hj
    · cases hv
  · rename_i e
    refine hold i u o v (fun h => e h.symm) hu ho hv j b hj (h2 i u o v ?_ j b hj)
    unfold slotted
    rw [List.getElem?_zip_eq_some, List.getElem?_zip_eq_some]
    exact ⟨⟨hu, ho⟩, hv⟩

theorem store_enum {T : Ir.Types} {t d : Ir.Ty} {as : List Ir.GArg} {ts : List (List Ir.Ty)} (hk : T.key t = .adt d as)
    (hs : T.shape t = .enum ts) (k : Nat) (vs : List Ir.Val) :
    T.store t (.enm k vs) = Ir.fit (T.lay t).size (Ir.cells (Ir.bytes 4 k) ++
      Ir.fields (T.encode T.keys.size) 4 (slotted (ts.getD k []) ((T.lay t).offs.getD k []) vs)) := by
  unfold Ir.Types.store Ir.Types.depth Ir.Types.encode slotted
  dsimp only
  rw [hk]
  dsimp only
  rw [hs]

theorem words_enum {T : Ir.Types} {t d : Ir.Ty} {as : List Ir.GArg} {ts : List (List Ir.Ty)} (hk : T.key t = .adt d as)
    (hs : T.shape t = .enum ts) {k : Nat} {vs : List Ir.Val} {ws : List (BitVec 64)}
    (hsp : Spread (T.encode T.keys.size) 4 (slotted (ts.getD k []) ((T.lay t).offs.getD k []) vs))
    (hi : Inside (T.encode T.keys.size) (T.lay t).size (slotted (ts.getD k []) ((T.lay t).offs.getD k []) vs))
    (hn : 4 ≤ (T.lay t).size) :
    Words T t (.enm k vs) ws ↔ T.ok t (.enm k vs) ∧ ws.length = ((T.lay t).size + 7) / 8 ∧
      (∀ w, ws[0]? = some w → w.setWidth 32 = BitVec.ofNat 32 k) ∧
      Filled (T.encode T.keys.size) (slotted (ts.getD k []) ((T.lay t).offs.getD k []) vs) ws := by
  have hsc : isScalarTy T t = false := by unfold isScalarTy; rw [hk]
  unfold Words
  rw [ite_eq_right (by rw [hsc]; decide), store_enum hk hs, image_tagged hsp hi hn, tag_word]

theorem low_bits {a n s : Nat} (h : s + 8 ≤ n) : a % 2 ^ n / 2 ^ s % 2 ^ 8 = a / 2 ^ s % 2 ^ 8 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  by_cases h1 : i < 8
  · simp [h1, show s + i < n by omega]
  · simp [h1]

theorem byte_rep {n j : Nat} (h : 8 * (j + 1) ≤ n) (hn : n ≤ 64) (z : Int) :
    ((BitVec.ofInt 64 z) >>> (8 * j)).setWidth 8 =
      BitVec.ofNat 8 (UInt8.ofNat ((z % (2 ^ n : Nat)).toNat / 256 ^ j)).toNat := by
  have e : (z % (2 ^ n : Nat)).toNat = (BitVec.ofInt 64 z).toNat % 2 ^ n := by
    rw [BitVec.toNat_ofInt]
    have h1 : ((2 ^ n : Nat) : Int) ∣ ((2 ^ 64 : Nat) : Int) := Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 hn)
    have h2 : 0 ≤ z % ((2 ^ 64 : Nat) : Int) := Int.emod_nonneg _ (by decide)
    have h3 : 0 ≤ z % ((2 ^ n : Nat) : Int) := Int.emod_nonneg _ (by have := Nat.two_pow_pos n; omega)
    apply Int.ofNat.inj
    change ((z % ((2 ^ n : Nat) : Int)).toNat : Int) = (((z % ((2 ^ 64 : Nat) : Int)).toNat % 2 ^ n : Nat) : Int)
    rw [Int.toNat_of_nonneg h3, Int.natCast_emod, Int.toNat_of_nonneg h2, Int.emod_emod_of_dvd _ h1]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, UInt8.toNat_ofNat',
    Nat.shiftRight_eq_div_pow, e, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
  rw [low_bits (by omega)]
  simp

theorem image_addr {T : Ir.Types} {u : Ir.Ty} {a w : BitVec 64} {n : Nat}
    (hw : (if (!T.wide u) = true then some 8 else none) = some n) (h : T.wide u = false ∧ w = a) :
    Image (Ir.fit n (if T.wide u = true then [] else Ir.cells (Ir.bytes 8 (Ir.Val.addr a).word.toNat))) [w] := by
  obtain ⟨h0, rfl⟩ := h
  rw [h0] at hw ⊢
  cases hw
  refine image_iff.mpr ⟨by rw [fit_length]; rfl, fun j b hj x hx => ?_⟩
  obtain ⟨h1, h2⟩ := fit_get.mp hj
  rw [ite_eq_right (by decide)] at h2
  unfold Ir.cells at h2
  rw [List.getElem?_map, bytes_get _ _ _ h1] at h2
  cases h2
  rw [Nat.div_eq_of_lt h1] at hx
  cases hx
  rw [Nat.mod_eq_of_lt h1]
  exact Leaf.byte_of_word _ _

theorem image_scalar {T : Ir.Types} {t : Ir.Ty} {v : Ir.Val} {w : BitVec 64} (n : Nat)
    (hw : scalarByteWidth T t = some (T.lay t).size) (h : ValRep T t v w) : Image (T.encode (n + 1) t v) [w] := by
  have wide : ∀ k, k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 → (Ir.fit k []).length = k := fun k _ => fit_length k []
  unfold scalarByteWidth at hw
  unfold ValRep at h
  unfold Ir.Types.encode
  dsimp only
  split at h
  · rename_i s bw z hk
    rw [hk] at hw ⊢
    simp only [Option.some.injEq] at hw
    dsimp only
    rw [ite_eq_left (by rfl : Ir.Key.isInt (.int s bw) = true), ← hw]
    obtain ⟨_, rfl⟩ := h
    refine image_iff.mpr ⟨?_, fun j b hj x hx => ?_⟩
    · rw [fit_length]; cases bw <;> rfl
    · obtain ⟨h1, h2⟩ := fit_get.mp hj
      unfold Ir.cells at h2
      rw [List.getElem?_map, bytes_get _ _ _ h1] at h2
      cases h2
      have hb : j < 8 := by cases bw <;> simp only [Ir.IntW.bits] at h1 <;> omega
      rw [Nat.div_eq_of_lt hb] at hx
      cases hx
      rw [Nat.mod_eq_of_lt hb]
      refine byte_rep (n := bw.bits) ?_ ?_ z
      · cases bw <;> simp only [Ir.IntW.bits] at h1 ⊢ <;> omega
      · cases bw <;> decide
  · rename_i b hk
    rw [hk] at hw ⊢
    simp only [Option.some.injEq] at hw
    dsimp only
    rw [ite_eq_left (by rfl : Ir.Key.isInt .bool = true), ← hw]
    subst h
    refine image_iff.mpr ⟨by rw [fit_length]; rfl, fun j x hj y hy => ?_⟩
    obtain ⟨h1, h2⟩ := fit_get.mp hj
    obtain rfl : j = 0 := by omega
    cases hy
    cases b <;> (cases h2; rfl)
  · rename_i z hk
    rw [hk] at hw ⊢
    simp only [Option.some.injEq] at hw
    dsimp only
    rw [ite_eq_left (by rfl : Ir.Key.isInt .char = true), ← hw]
    obtain ⟨_, _, rfl⟩ := h
    refine image_iff.mpr ⟨by rw [fit_length]; rfl, fun j b hj x hx => ?_⟩
    obtain ⟨h1, h2⟩ := fit_get.mp hj
    unfold Ir.cells at h2
    rw [List.getElem?_map, bytes_get _ _ _ h1] at h2
    cases h2
    rw [Nat.div_eq_of_lt (by omega)] at hx
    cases hx
    rw [Nat.mod_eq_of_lt (by omega)]
    exact byte_rep (n := 32) (by omega) (by decide) z
  · rename_i s u a hk
    rw [hk] at hw ⊢
    exact image_addr hw h
  · rename_i s u a hk
    rw [hk] at hw ⊢
    exact image_addr hw h
  · exact h.elim

theorem encode_scalar {T : Ir.Types} {t : Ir.Ty} (h : isScalarTy T t = true) (n m : Nat) (v : Ir.Val) :
    T.encode (n + 1) t v = T.encode (m + 1) t v := by
  unfold isScalarTy at h
  unfold Ir.Types.encode
  dsimp only
  split at h <;> first | (rename_i hk; rw [hk]) | cases h

def LoadBool : Prop :=
  ∀ (T : Ir.Types) (t : Ir.Ty) (r : Ir.Raw), T.key t = .bool →
    T.load t r = .bool (r 0 != 0) ∧ ∀ w : BitVec 64, ValRep T t (T.load t r) w ↔ w = if r 0 ≠ 0 then 1#64 else 0#64

theorem loadBool : LoadBool := by
  intro T t r hk
  refine ⟨load_bool hk r, fun w => ?_⟩
  rw [load_bool hk]
  unfold ValRep
  rw [hk]
  by_cases h : r 0 = 0 <;> simp [h]

end Leaf.Agg

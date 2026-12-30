import A64Run.KnowCall
import A64Run.KnowTable

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

theorem num_ends (g : Got) : g.num ≤ 2 ^ 64 - 1 ∧ g.pos ≤ 2 ^ 64 - 1 := by
  match g with
  | .val (.w v) =>
    have h := v.isLt
    have h1 := v.toInt_lt
    constructor
    · show v.toNat ≤ _
      omega
    · show v.toInt.toNat ≤ _
      omega
  | .val (.x v) =>
    have h := v.isLt
    have h1 := v.toInt_lt
    constructor
    · show v.toNat ≤ _
      omega
    · show v.toInt.toNat ≤ _
      omega
  | .own _ _ => exact ⟨Nat.zero_le _, Nat.zero_le _⟩

theorem num_word (v : BitVec 32) : (Got.val (.w v)).num ≤ 2 ^ 32 - 1 ∧ (Got.val (.w v)).pos ≤ 2 ^ 32 - 1 := by
  have h := v.isLt
  have h1 := v.toInt_lt
  constructor
  · show v.toNat ≤ _
    omega
  · show v.toInt.toNat ≤ _
    omega

def Typed (ws : List Width) (vs : List Got) : Prop := ∀ i, ws[i]? = some .w → ∃ v : BitVec 32, argAt vs i = .val (.w v)

theorem str_ends (M z : Mem) (g : Got) : (g.str M z).getD 0 ≤ 2 ^ 64 := by
  cases h : g.str M z with
  | none => exact Nat.zero_le _
  | some n =>
    match g with
    | .val (.x a) => exact strIn_le _ _ _ h
    | .own _ o => exact strIn_le _ _ _ h
    | .val (.w _) => cases h

theorem Size.ends_ok {ws : List Width} {vs : List Got} (M z : Mem) (hv : Typed ws vs) :
    ∀ s : Size, (s.ends ws).1 ≤ s.ev M z vs 0 ∧ s.ev M z vs 0 ≤ (s.ends ws).2 := by
  intro s
  induction s with
  | lit n => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | arg i =>
    refine ⟨Nat.zero_le _, ?_⟩
    show (argAt vs i).num ≤ if ws[i]? = some .w then 2 ^ 32 - 1 else 2 ^ 64 - 1
    split
    · rename_i h
      obtain ⟨v, h1⟩ := hv i h
      rw [h1]
      exact (num_word v).1
    · exact (num_ends _).1
  | sarg i =>
    refine ⟨Nat.zero_le _, ?_⟩
    show (argAt vs i).pos ≤ if ws[i]? = some .w then 2 ^ 32 - 1 else 2 ^ 64 - 1
    split
    · rename_i h
      obtain ⟨v, h1⟩ := hv i h
      rw [h1]
      exact (num_word v).2
    · exact (num_ends _).2
  | str i => exact ⟨Nat.zero_le _, str_ends M z _⟩
  | ret => exact ⟨Nat.zero_le _, Nat.le_refl _⟩
  | add a b ha hb => exact ⟨Nat.add_le_add ha.1 hb.1, Nat.add_le_add ha.2 hb.2⟩
  | mul a b ha hb => exact ⟨Nat.mul_le_mul ha.1 hb.1, Nat.mul_le_mul ha.2 hb.2⟩
  | sub a b ha hb =>
    obtain ⟨h1, h2⟩ := ha
    obtain ⟨h3, h4⟩ := hb
    constructor
    · show (a.ends ws).1 - (b.ends ws).2 ≤ a.ev M z vs 0 - b.ev M z vs 0
      omega
    · show a.ev M z vs 0 - b.ev M z vs 0 ≤ (a.ends ws).2 - (b.ends ws).1
      omega
  | min a b ha hb =>
    exact ⟨Nat.le_min.2 ⟨Nat.le_trans (Nat.min_le_left _ _) ha.1, Nat.le_trans (Nat.min_le_right _ _) hb.1⟩,
      Nat.le_min.2 ⟨Nat.le_trans (Nat.min_le_left _ _) ha.2, Nat.le_trans (Nat.min_le_right _ _) hb.2⟩⟩

theorem seen_typed (D : Deal) (s : State) : Typed D.args (D.seen s) := by
  intro i h
  have h1 := seen_at s D.args 0 i
  rw [h] at h1
  have hi : i < (argsSeen s 0 D.args).length := by
    rw [argsSeen_len]
    exact (List.getElem?_eq_some_iff.1 h).1
  refine ⟨_, Eq.trans ?_ h1⟩
  unfold Deal.seen Deal.all
  cases cellsAt s.mem noMem (argsSeen s 0 D.args) D.cells with
  | none => rfl
  | some gs =>
    show argAt (argsSeen s 0 D.args ++ gs) i = _
    unfold argAt
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem of_small (w : Width) {n : Nat} (h : n < 2 ^ w.bits) : (of64 w (BitVec.ofNat 64 n)).toNat = n := by
  cases w with
  | w =>
    have h1 : n < 2 ^ 32 := h
    show ((BitVec.ofNat 64 n).setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  | x =>
    have h1 : n < 2 ^ 64 := h
    show (BitVec.ofNat 64 n).toNat = _
    rw [BitVec.toNat_ofNat]
    omega

theorem back_met {D : Deal} (M z : Mem) {vs : List Got} (hv : Typed D.args vs) (h : D.can = true) (hg : D.gone = false) :
    ∃ r : BitVec 64, D.back.fits M z vs r = true ∧ D.given M z vs r = none := by
  have h : (match D.back with
    | .is w s => Nat.blt (s.ends D.args).2 (2 ^ w.bits)
    | .between w a b => Nat.blt (a.ends D.args).2 (2 ^ w.bits) && Nat.ble (a.ends D.args).2 (b.ends D.args).1
    | .into _ s => Nat.blt 0 (s.ends D.args).1
    | _ => true) = true := by
    unfold Deal.can at h
    rw [hg, Bool.false_or, Bool.and_eq_true] at h
    exact h.2
  unfold Deal.given
  cases hb : D.back with
  | any => exact ⟨0#64, rfl, rfl⟩
  | same i =>
    match hi : argAt vs i with
    | .val (.x v) =>
      refine ⟨v, ?_, rfl⟩
      show Back.said M z vs v (.same i) = true
      simp only [Back.said, hi, beq_self_eq_true]
    | .val (.w v) =>
      refine ⟨v.setWidth 64, ?_, rfl⟩
      show Back.said M z vs (v.setWidth 64) (.same i) = true
      simp only [Back.said, hi]
      rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq, beq_self_eq_true]
    | .own _ _ =>
      refine ⟨0#64, ?_, rfl⟩
      show Back.said M z vs 0#64 (.same i) = true
      simp only [Back.said, hi]
  | between w s s' =>
    rw [hb] at h
    dsimp only at h
    rw [Bool.and_eq_true] at h
    have h2 := (Size.ends_ok M z hv s).2
    have h3 := Nat.le_trans h2 (Nat.le_trans (Nat.le_of_ble_eq_true h.2) (Size.ends_ok M z hv s').1)
    have h4 := of_small w (Nat.lt_of_le_of_lt h2 (Nat.le_of_ble_eq_true h.1))
    refine ⟨BitVec.ofNat 64 (s.ev M z vs 0), ?_, rfl⟩
    show (Nat.ble _ _ && Nat.ble _ _) = true
    rw [h4, Bool.and_eq_true]
    exact ⟨Nat.ble_eq_true_of_le (Nat.le_refl _), Nat.ble_eq_true_of_le h3⟩
  | is w s =>
    rw [hb] at h
    have h1 := Nat.lt_of_le_of_lt (Size.ends_ok M z hv s).2 (Nat.le_of_ble_eq_true h)
    refine ⟨BitVec.ofNat 64 (s.ev M z vs 0), ?_, rfl⟩
    show ((of64 w (BitVec.ofNat 64 (s.ev M z vs 0))).toNat == s.ev M z vs 0) = true
    rw [beq_iff_eq]
    exact of_small w h1
  | upTo w s =>
    refine ⟨0#64, ?_, rfl⟩
    show Nat.ble (of64 w 0#64).toNat _ = true
    cases w <;> exact Nat.ble_eq_true_of_le (Nat.zero_le _)
  | signed w s =>
    refine ⟨0#64, ?_, rfl⟩
    show (decide _ && decide _) = true
    cases w <;> (rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact ⟨by decide, Int.natCast_nonneg _⟩)
  | inside i s => exact ⟨0#64, rfl, rfl⟩
  | into i s =>
    rw [hb] at h
    have h1 := Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true h) (Size.ends_ok M z hv s).1
    match hi : argAt vs i with
    | .val (.x v) =>
      refine ⟨v, ?_, rfl⟩
      show Back.said M z vs v (.into i s) = true
      simp only [Back.said, hi, BitVec.sub_self]
      exact Nat.ble_eq_true_of_le h1
    | .val (.w v) =>
      refine ⟨0#64, ?_, rfl⟩
      show Back.said M z vs 0#64 (.into i s) = true
      simp only [Back.said, hi]
    | .own _ _ =>
      refine ⟨0#64, ?_, rfl⟩
      show Back.said M z vs 0#64 (.into i s) = true
      simp only [Back.said, hi]
  | fresh s => exact ⟨0#64, rfl, rfl⟩

def answered (s : State) (r : BitVec 64) : State := { s with pc := gpr s 30, gprs := fun i => if i = 0 then r else s.gprs i }

theorem answered_gpr (s : State) (r : BitVec 64) {k : Nat} (h : k ≠ 0) : gpr (answered s r) k = gpr s k := by
  unfold gpr answered
  by_cases hk : k < 31
  · simp only [hk, ↓reduceDIte]
    exact ite_eq_right fun h1 => h (congrArg Fin.val h1)
  · simp only [hk, ↓reduceDIte]

theorem can_met {D : Deal} {img : Mem} {room : Nat} {K : Shelf} {hp : HeapB} {s : State} (h : D.can = true) (hg : D.gone = false)
    (hf : D.frees = none) (ho : K.own s.mem hp) : ∃ t, Comes D img room K hp s t := by
  obtain ⟨r, h1, h2⟩ := back_met s.mem noMem (seen_typed D s) h hg
  have h0 : 0 ∉ D.held := by
    unfold Deal.can at h
    rw [hg, Bool.false_or, Bool.and_eq_true] at h
    have h3 : D.keeps.contains 0 = false := by
      have := h.1
      rwa [Bool.not_eq_true'] at this
    intro h4
    rcases List.mem_append.1 h4 with h4 | h4
    · exact absurd h4 (by decide)
    · rw [List.contains_iff_mem.2 h4] at h3
      cases h3
  refine ⟨answered s r, ⟨rfl, rfl, fun k hk => answered_gpr s r fun e => h0 (e ▸ hk), fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ e => e, fun _ _ e => e,
    fun _ _ _ _ _ => rfl, h1, fun a ha => ?_, ?_⟩⟩
  · have ha : inBlock (D.given s.mem noMem (D.seen s) r) a = true := ha
    rw [h2] at ha
    cases ha
  · have h3 : D.next s.mem noMem hp (D.seen s) r = hp := by
      unfold Deal.next Deal.freed
      rw [hf, h2]
    show K.own s.mem (D.next s.mem noMem hp (D.seen s) r)
    rw [h3]
    exact ho

end A64Run

#print axioms A64Run.can_met

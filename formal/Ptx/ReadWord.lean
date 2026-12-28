import Ptx.ReadBack

namespace Ptx

theorem digit_plain : ∀ k : Fin 16, digit k.val ≠ 's' ∧ digit k.val ≠ 'x' ∧ digit k.val ≠ '-' ∧ digit k.val ≠ '%'
    ∧ digit k.val ≠ 'p' ∧ digit k.val ≠ 'r' ∧ digit k.val ≠ '.' := by decide

theorem digit_ten : ∀ k : Fin 10, digit k.val ≠ 'd' ∧ digit k.val ≠ 'f' := by decide

theorem readReg_text (r : Reg) : readReg r.text = some r := by
  obtain ⟨c, n⟩ := r
  obtain ⟨k, hk, ds, hd⟩ := dec_head n
  have h1 := digit_plain ⟨k, by omega⟩
  have h2 := digit_ten ⟨k, hk⟩
  have hr := readDec_dec n
  rw [hd] at hr
  simp only at h1 h2
  cases c <;> simp only [Reg.text, Cls.mark, List.cons_append, List.nil_append, hd, readReg]
  all_goals first
    | simp only [hr, Option.map_some]
    | (split <;> simp_all)

def NameLike (cs : List Char) : Prop := goodName cs = true

theorem goodName_head {cs : List Char} (h : goodName cs = true) :
    ∃ c r, cs = c :: r ∧ nameStart c = true ∧ (c :: r).all nameChar = true := by
  cases cs with
  | nil => exact absurd h (by decide)
  | cons c r =>
    simp only [goodName, Bool.and_eq_true] at h
    exact ⟨c, r, rfl, h.1, h.2⟩

theorem nameChar_word {c : Char} (h : nameChar c = true) : isWord c = true := by
  unfold nameChar at h
  unfold isWord
  simp only [Bool.or_eq_true] at h ⊢
  rcases h with (h | h) | h
  · exact .inl (.inl (.inl (.inl (.inl h))))
  · exact .inl (.inl (.inl (.inl (.inr h))))
  · exact .inl (.inl (.inl (.inr h)))

theorem goodName_word {cs : List Char} (h : goodName cs = true) : cs.all isWord = true := by
  obtain ⟨c, r, rfl, _, h⟩ := goodName_head h
  rw [List.all_eq_true] at h ⊢
  exact fun x hx => nameChar_word (h x hx)

theorem goodName_ne {cs : List Char} (h : goodName cs = true) : cs ≠ [] := by
  obtain ⟨c, r, rfl, _⟩ := goodName_head h
  exact List.cons_ne_nil _ _

theorem nameStart_not {c : Char} (h : nameStart c = true) :
    c ≠ '%' ∧ c ≠ '0' ∧ c ≠ '-' ∧ c ≠ '.' := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact absurd h (by decide))

theorem nameStart_digit {c : Char} (h : nameStart c = true) {k : Nat} (hk : digitVal c = some k) : ¬ k < 10 := by
  unfold digitVal at hk
  split at hk
  · rename_i hc
    exfalso
    have h1 : 48 ≤ c.toNat := by simpa [Char.le_def, UInt32.le_iff_toNat_le] using hc.1
    have h2 : c.toNat ≤ 57 := by simpa [Char.le_def, UInt32.le_iff_toNat_le] using hc.2
    simp only [nameStart, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | h) | h
    · simp only [Char.isAlpha, Char.isUpper, Char.isLower, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        ge_iff_le, UInt32.le_iff_toNat_le] at h
      have e : c.val.toNat = c.toNat := rfl
      rw [e] at h
      have e1 : 'A'.val.toNat = 65 := rfl
      have e2 : 'Z'.val.toNat = 90 := rfl
      have e3 : 'a'.val.toNat = 97 := rfl
      have e4 : 'z'.val.toNat = 122 := rfl
      rw [e1, e2, e3, e4] at h
      omega
    · subst h; exact absurd h2 (by decide)
    · subst h; exact absurd h1 (by decide)
  · split at hk
    · rename_i hc
      have h1 : 97 ≤ c.toNat := by simpa [Char.le_def, UInt32.le_iff_toNat_le] using hc.1
      cases hk
      omega
    · cases hk

theorem readDec_name {c : Char} {r : List Char} (h : nameStart c = true) : readDec (c :: r) = none := by
  unfold readDec
  simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, digits]
  cases hk : digitVal c with
  | none => rfl
  | some k => simp only [nameStart_digit h hk, ite_false]

theorem readReg_name {cs : List Char} (h : goodName cs = true) : readReg cs = none := by
  obtain ⟨c, r, rfl, hs, _⟩ := goodName_head h
  have h1 := (nameStart_not hs).1
  unfold readReg
  split <;> simp_all

theorem sreg_head (s : SReg) : ∃ r, s.text.toList = '%' :: r := by
  cases s <;> exact ⟨_, rfl⟩

theorem readSReg_other {c : Char} {r : List Char} (h : c ≠ '%') : readSReg (c :: r) = none := by
  unfold readSReg
  rw [List.find?_eq_none]
  intro s _ e
  obtain ⟨q, hq⟩ := sreg_head s
  rw [hq] at e
  simp only [beq_iff_eq, List.cons.injEq] at e
  exact h e.1.symm

theorem readSReg_text (s : SReg) : readSReg s.text.toList = some s := by cases s <;> decide

theorem readReg_sreg (s : SReg) : readReg s.text.toList = none := by cases s <;> rfl

theorem readImm_name {cs : List Char} (h : goodName cs = true) : readImm cs = none := by
  obtain ⟨c, r, rfl, hs, _⟩ := goodName_head h
  have h1 := nameStart_not hs
  have h2 := readDec_name (r := r) hs
  unfold readImm
  split <;> simp_all

theorem readName_name {n : String} (h : goodName n.toList = true) : readName n.toList = some n := by
  unfold readName
  rw [h]
  simp

def Imm.good : Imm → Prop
  | .hex n v => v < 16 ^ n
  | _ => True

theorem readImm_text (i : Imm) (h : i.good) : readImm i.text = some i := by
  cases i with
  | dec z =>
    cases z with
    | ofNat n =>
      obtain ⟨k, hk, ds, hd⟩ := dec_head n
      have h1 := digit_plain ⟨k, by omega⟩
      have hr := readDec_dec n
      show readImm (Ptx.dec n) = _
      have h2 : ∀ (d : Char) (r : List Char), dec n = '0' :: d :: r → d ≠ 'x' ∧ d ≠ 'f' ∧ d ≠ 'd' := by
        intro d r e
        rw [e] at hr
        refine ⟨?_, ?_, ?_⟩ <;>
        · rintro rfl
          simp only [readDec, List.isEmpty_cons, Bool.false_eq_true, ite_false, digits] at hr
          revert hr
          have a0 : digitVal '0' = some 0 := by decide
          have a1 : digitVal 'x' = none := by decide
          have a2 : digitVal 'f' = some 15 := by decide
          have a3 : digitVal 'd' = some 13 := by decide
          simp [a0, a1, a2, a3]
      unfold readImm
      split
      · rename_i e; exact absurd rfl (h2 _ _ e).1
      · rename_i e; exact absurd rfl (h2 _ _ e).2.1
      · rename_i e; exact absurd rfl (h2 _ _ e).2.2
      · rename_i e; rw [hd] at e; simp only [List.cons.injEq] at e; exact absurd e.1 h1.2.2.1
      · rw [hr]; rfl
    | negSucc n =>
      show readImm ('-' :: Ptx.dec (n + 1)) = _
      simp only [readImm, readDec_dec, Option.bind_some]
  | hex n v =>
    show readImm ('0' :: 'x' :: hexes n v) = _
    simp only [readImm, digits_hexes n v h, Option.map_some, hexes_length]
  | f32 b =>
    show readImm ('0' :: 'f' :: hexes 8 b.toNat) = _
    simp only [readImm, digits_hexes 8 b.toNat (by have := b.isLt; omega), Option.map_some, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  | f64 b =>
    show readImm ('0' :: 'd' :: hexes 16 b.toNat) = _
    simp only [readImm, digits_hexes 16 b.toNat (by have := b.isLt; omega), Option.map_some, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]

theorem imm_head (i : Imm) : ∃ c r, i.text = c :: r ∧ c ≠ '%' := by
  cases i with
  | dec z =>
    cases z with
    | ofNat n =>
      obtain ⟨k, hk, ds, hd⟩ := dec_head n
      exact ⟨_, _, hd, (digit_plain ⟨k, by omega⟩).2.2.2.1⟩
    | negSucc n => exact ⟨_, _, rfl, by decide⟩
  | hex n v => exact ⟨_, _, rfl, by decide⟩
  | f32 b => exact ⟨_, _, rfl, by decide⟩
  | f64 b => exact ⟨_, _, rfl, by decide⟩

theorem readReg_other {c : Char} {r : List Char} (h : c ≠ '%') : readReg (c :: r) = none := by
  unfold readReg
  split <;> simp_all

def Opnd.good : Opnd → Prop
  | .imm i => i.good
  | .sym n => goodName n.toList = true
  | _ => True

theorem readOpnd_text (o : Opnd) (h : o.good) : readOpnd o.text = some o := by
  cases o with
  | reg r => simp only [readOpnd, Opnd.text, readReg_text]
  | sreg s => simp only [readOpnd, Opnd.text, readReg_sreg, readSReg_text]
  | imm i =>
    obtain ⟨c, r, e, hc⟩ := imm_head i
    have h1 := readImm_text i h
    simp only [Opnd.text]
    rw [e] at h1 ⊢
    simp only [readOpnd, readReg_other hc, readSReg_other hc, h1]
  | sym n =>
    have h' : goodName n.toList = true := h
    obtain ⟨c, r, e, hs, _⟩ := goodName_head h'
    have h1 := readSReg_other (r := r) (nameStart_not hs).1
    rw [← e] at h1
    simp only [readOpnd, Opnd.text, readReg_name h', h1, readImm_name h', readName_name h', Option.map_some]

def Base.good : Base → Prop
  | .sym n => goodName n.toList = true
  | _ => True

theorem readBase_text (b : Base) (h : b.good) : readBase b.text = some b := by
  cases b with
  | reg r => simp only [readBase, Base.text, readReg_text]
  | sym n =>
    have h' : goodName n.toList = true := h
    simp only [readBase, Base.text, readReg_name h', readName_name h', Option.map_some]

def Word (cs : List Char) : Prop := cs ≠ [] ∧ cs.all isWord = true

theorem word_dec (n : Nat) : Word (dec n) := ⟨dec_ne n, dec_word n⟩

theorem word_name {n : String} (h : goodName n.toList = true) : Word n.toList := ⟨goodName_ne h, goodName_word h⟩

theorem word_reg (r : Reg) : Word r.text := by
  obtain ⟨c, n⟩ := r
  constructor
  · cases c <;> simp [Reg.text, Cls.mark]
  · rw [Reg.text, List.all_append, dec_word]
    cases c <;> rfl

theorem word_sreg (s : SReg) : Word s.text.toList := by
  constructor
  · obtain ⟨r, h⟩ := sreg_head s
    rw [h]; exact List.cons_ne_nil _ _
  · cases s <;> decide

theorem word_imm (i : Imm) : Word i.text := by
  constructor
  · obtain ⟨c, r, h, _⟩ := imm_head i
    rw [h]; exact List.cons_ne_nil _ _
  · cases i with
    | dec z =>
      cases z with
      | ofNat n => exact dec_word n
      | negSucc n =>
        show ('-' :: dec (n + 1)).all isWord = true
        rw [List.all_cons, dec_word]; decide
    | hex n v =>
      show ('0' :: 'x' :: hexes n v).all isWord = true
      rw [List.all_cons, List.all_cons, hexes_word]; decide
    | f32 b =>
      show ('0' :: 'f' :: hexes 8 b.toNat).all isWord = true
      rw [List.all_cons, List.all_cons, hexes_word]; decide
    | f64 b =>
      show ('0' :: 'd' :: hexes 16 b.toNat).all isWord = true
      rw [List.all_cons, List.all_cons, hexes_word]; decide

theorem word_opnd (o : Opnd) (h : o.good) : Word o.text := by
  cases o with
  | reg r => exact word_reg r
  | imm i => exact word_imm i
  | sreg s => exact word_sreg s
  | sym n => exact word_name h

theorem word_base (b : Base) (h : b.good) : Word b.text := by
  cases b with
  | reg r => exact word_reg r
  | sym n => exact word_name h

theorem word_dotted {s : String} (h : okPart s = true) : Word (dotted s) := by
  constructor
  · exact List.cons_ne_nil _ _
  · show ('.' :: s.toList).all isWord = true
    rw [List.all_cons, okPart_word h]; decide

end Ptx

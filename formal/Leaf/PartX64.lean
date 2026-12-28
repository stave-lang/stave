import Leaf.CallStep

set_option autoImplicit false

namespace Leaf.X

open X64 (Exec Stop State Width Opd)

def Near (D : BitVec 64 → Prop) (x : BitVec 64) : Prop := ∃ i : Nat, i < 16 ∧ D (x + BitVec.ofNat 64 i)

structure Part (E D : BitVec 64 → Prop) (g g' : X64.MemFn) : Prop where
  gone : ∀ x, E x → g x = none
  same : ∀ x, ¬ D x → g x = g' x
  sub : ∀ x, D x → E x
  gap : ∀ x (i : Nat), i < 15 → D (x + BitVec.ofNat 64 i) → E x

inductive Same (D : BitVec 64 → Prop) {α β : Type} (R : α → β → Prop) : Exec α → Exec β → Prop
  | ok {a : α} {b : β} : R a b → Same D R (.ok a) (.ok b)
  | err (e : Stop) : Same D R (.error e) (.error e)
  | cut {x : BitVec 64} (r : Exec β) : Near D x → Same D R (.error (.fault (.unmapped x))) r

def Cut (E D : BitVec 64 → Prop) (a a' : State) : Prop := ∃ g', a' = { a with mem := g' } ∧ Part E D a.mem g'

section Same

variable {E D : BitVec 64 → Prop} {α β γ δ : Type} {R : α → β → Prop} {Q : γ → δ → Prop}

theorem Same.bind {r : Exec α} {r' : Exec β} {k : α → Exec γ} {k' : β → Exec δ} (h : Same E R r r')
    (hk : ∀ a b, R a b → Same E Q (k a) (k' b)) : Same E Q (r >>= k) (r' >>= k') := by
  cases h with
  | ok h => exact hk _ _ h
  | err e => exact .err e
  | cut r h => exact .cut _ h

theorem Same.map {r : Exec α} {r' : Exec β} {k : α → γ} {k' : β → δ} (h : Same E R r r')
    (hk : ∀ a b, R a b → Q (k a) (k' b)) : Same E Q (r.map k) (r'.map k') := by
  cases h with
  | ok h => exact .ok (hk _ _ h)
  | err e => exact .err e
  | cut r h => exact .cut _ h

theorem Part.write {g g' : X64.MemFn} (h : Part E D g g') {wd : Width} {a v : BitVec 64}
    (hm : ∀ j : Nat, j < wd.bytes → ¬ E (a + BitVec.ofNat 64 j)) :
    Part E D (X64.storeRaw g wd a v) (X64.storeRaw g' wd a v) := by
  rw [X64Leaf.storeRaw_eq, X64Leaf.storeRaw_eq]
  refine ⟨fun x hx => ?_, fun x hx => X64Leaf.apply_at_congr _ _ _ (h.same x hx), h.sub, h.gap⟩
  · rw [A64Leaf.applyMemWrite_byte_other]
    · exact h.gone x hx
    · intro j hj e
      rw [X64Leaf.mwOf_bytes] at hj
      exact hm j hj (e ▸ hx)

variable {a : State} {g' : X64.MemFn}

theorem read_same (h : Part E D a.mem g') (wd : Width) (x : BitVec 64) :
    Same E Eq (a.readMem wd x) ({ a with mem := g' }.readMem wd x) := by
  by_cases hd : ∃ j : Nat, j < wd.bytes ∧ E (x + BitVec.ofNat 64 j)
  · obtain ⟨j, hj, hd⟩ := hd
    have hn : X64.load a.mem wd x = none := by
      cases hl : X64.load a.mem wd x with
      | none => rfl
      | some v =>
        exfalso
        have h0 := h.gone _ hd
        cases wd with
        | b =>
          have hj : j = 0 := by have : j < 1 := hj; omega
          subst hj
          rw [BitVec.add_zero] at h0
          simp only [X64.load, h0, Option.map_none] at hl
          cases hl
        | w =>
          have hj : j < 2 := hj
          match j, hj with
          | 0, _ => rw [BitVec.add_zero] at h0; simp [X64.load, X64.load16, h0] at hl
          | 1, _ => simp [X64.load, X64.load16, show a.mem (x + 1#64) = none from h0] at hl
        | d =>
          have hj : j < 4 := hj
          match j, hj with
          | 0, _ => rw [BitVec.add_zero] at h0; simp [X64.load, X64.load32, h0] at hl
          | 1, _ => simp [X64.load, X64.load32, show a.mem (x + 1#64) = none from h0] at hl
          | 2, _ => simp [X64.load, X64.load32, show a.mem (x + 2#64) = none from h0] at hl
          | 3, _ => simp [X64.load, X64.load32, show a.mem (x + 3#64) = none from h0] at hl
        | q =>
          have hj : j < 8 := hj
          have e : ∀ k : BitVec 64, x + 4#64 + k = x + (4#64 + k) := fun k => BitVec.add_assoc _ _ _
          match j, hj with
          | 0, _ => rw [BitVec.add_zero] at h0; simp [X64.load, X64.load64, X64.load32, h0] at hl
          | 1, _ => simp [X64.load, X64.load64, X64.load32, show a.mem (x + 1#64) = none from h0] at hl
          | 2, _ => simp [X64.load, X64.load64, X64.load32, show a.mem (x + 2#64) = none from h0] at hl
          | 3, _ => simp [X64.load, X64.load64, X64.load32, show a.mem (x + 3#64) = none from h0] at hl
          | 4, _ => simp [X64.load, X64.load64, X64.load32, show a.mem (x + 4#64) = none from h0] at hl
          | 5, _ => simp [X64.load, X64.load64, X64.load32, e, show a.mem (x + 5#64) = none from h0] at hl
          | 6, _ => simp [X64.load, X64.load64, X64.load32, e, show a.mem (x + 6#64) = none from h0] at hl
          | 7, _ => simp [X64.load, X64.load64, X64.load32, e, show a.mem (x + 7#64) = none from h0] at hl
    have hr : a.readMem wd x = .error (.fault (.unmapped x)) := by
      unfold State.readMem
      rw [hn]
    rw [hr]
    exact .cut _ ⟨j, Nat.lt_of_lt_of_le hj (Nat.le_trans (X64Leaf.bytes_le wd) (by decide)), hd⟩
  · have he : X64.load a.mem wd x = X64.load g' wd x :=
      X64Leaf.load_congr fun j hj => h.same _ fun hd' => hd ⟨j, hj, h.sub _ hd'⟩
    unfold State.readMem
    dsimp only
    rw [← he]
    cases X64.load a.mem wd x with
    | none => exact .err _
    | some v => exact .ok rfl

theorem mapped_same (h : Part E D a.mem g') {x : BitVec 64} {n : Nat} (hn : n ≤ 16) :
    (Near E x ∧ X64.mapped a.mem x n = false) ∨
      ((∀ j : Nat, j < n → ¬ E (x + BitVec.ofNat 64 j)) ∧ X64.mapped a.mem x n = X64.mapped g' x n) := by
  by_cases hd : ∃ j : Nat, j < n ∧ E (x + BitVec.ofNat 64 j)
  · obtain ⟨j, hj, hd⟩ := hd
    refine .inl ⟨⟨j, by omega, hd⟩, ?_⟩
    cases hm : X64.mapped a.mem x n with
    | false => rfl
    | true =>
      obtain ⟨b, hb⟩ := X64Leaf.mapped_iff.mp hm j hj
      rw [h.gone _ hd] at hb
      cases hb
  · refine .inr ⟨fun j hj hd' => hd ⟨j, hj, hd'⟩, ?_⟩
    have e : ∀ j : Nat, j < n → a.mem (x + BitVec.ofNat 64 j) = g' (x + BitVec.ofNat 64 j) :=
      fun j hj => h.same _ fun hd' => hd ⟨j, hj, h.sub _ hd'⟩
    rw [Bool.eq_iff_iff, X64Leaf.mapped_iff, X64Leaf.mapped_iff]
    constructor
    · intro k j hj; rw [← e j hj]; exact k j hj
    · intro k j hj; rw [e j hj]; exact k j hj

theorem write_same (h : Part E D a.mem g') (wd : Width) (x v : BitVec 64) :
    Same E (Cut E D) (a.writeMem wd x v) ({ a with mem := g' }.writeMem wd x v) := by
  unfold State.writeMem
  dsimp only
  rcases mapped_same (x := x) (n := wd.bytes) h (Nat.le_trans (X64Leaf.bytes_le wd) (by decide)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2]; exact .cut _ h1
  · rw [← h2]
    cases X64.mapped a.mem x wd.bytes with
    | false => exact .err _
    | true => exact .ok ⟨_, rfl, h.write h1⟩

theorem readX_same (h : Part E D a.mem g') (al : Bool) (x : BitVec 64) :
    Same E Eq (a.readX al x) ({ a with mem := g' }.readX al x) := by
  unfold State.readX
  cases State.badAlign al x with
  | true => exact .err _
  | false =>
    have h1 := read_same h .q x
    have h2 := read_same h .q (x + 8#64)
    revert h1 h2
    generalize a.readMem .q x = r1
    generalize { a with mem := g' }.readMem .q x = r1'
    generalize a.readMem .q (x + 8#64) = r2
    generalize { a with mem := g' }.readMem .q (x + 8#64) = r2'
    intro h1 h2
    cases h1 with
    | err e => exact .err e
    | cut r hn => exact .cut _ hn
    | ok e =>
      cases e
      cases h2 with
      | err e => exact .err e
      | cut r hn => exact .cut _ hn
      | ok e => cases e; exact .ok rfl

theorem writeX_same (h : Part E D a.mem g') (al : Bool) (x : BitVec 64) (v : BitVec 128) :
    Same E (Cut E D) (a.writeX al x v) ({ a with mem := g' }.writeX al x v) := by
  unfold State.writeX
  cases State.badAlign al x with
  | true => exact .err _
  | false =>
    dsimp only
    rcases mapped_same (x := x) (n := 16) h (Nat.le_refl _) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h2]; exact .cut _ h1
    · rw [← h2]
      cases X64.mapped a.mem x 16 with
      | false => exact .err _
      | true =>
        refine .ok ⟨_, rfl, (h.write (wd := .q) fun j (hj : j < 8) => h1 j (by omega)).write (wd := .q) fun j (hj : j < 8) => ?_⟩
        have h3 := h1 (8 + j) (by omega)
        rw [← X64Leaf.ofNat_add_sub] at h3
        exact h3

theorem readOpd_same (h : Part E D a.mem g') (nx : BitVec 64) (wd : Width) (o : Opd) :
    Same E Eq (a.readOpd nx wd o) ({ a with mem := g' }.readOpd nx wd o) := by
  unfold State.readOpd
  cases o with
  | reg r => exact .ok rfl
  | imm v => exact .ok rfl
  | mem x => exact read_same h wd _
  | high r =>
    dsimp only
    split
    · exact .ok rfl
    · exact .err _

theorem writeOpd_same (h : Part E D a.mem g') (nx : BitVec 64) (wd : Width) (o : Opd) (v : BitVec 64) :
    Same E (Cut E D) (a.writeOpd nx wd o v) ({ a with mem := g' }.writeOpd nx wd o v) := by
  unfold State.writeOpd
  cases o with
  | reg r => exact .ok ⟨_, rfl, h⟩
  | imm v => exact .err _
  | mem x => exact write_same h wd _ v
  | high r =>
    dsimp only
    split
    · exact .ok ⟨_, rfl, h⟩
    · exact .err _

theorem alu_same (h : Part E D a.mem g') (nx : BitVec 64) (i : X64.AluInstr) :
    Same E (Cut E D) (X64.execAlu a nx i) (X64.execAlu { a with mem := g' } nx i) := by
  unfold X64.execAlu
  cases i with
  | mov wd dst src =>
    refine (readOpd_same h nx wd src).bind fun v _ e => ?_
    cases e
    refine (writeOpd_same h nx wd dst v).bind fun s _ e => ?_
    obtain ⟨g2, rfl, h2⟩ := e
    exact .ok ⟨_, rfl, h2⟩
  | movzx dw sw dst src =>
    refine (readOpd_same h nx sw src).bind fun v _ e => ?_
    cases e
    exact .ok ⟨_, rfl, h⟩
  | movsx dw sw dst src =>
    refine (readOpd_same h nx sw src).bind fun v _ e => ?_
    cases e
    exact .ok ⟨_, rfl, h⟩
  | lea wd dst x => exact .ok ⟨_, rfl, h⟩
  | bin op wd dst src =>
    refine (readOpd_same h nx wd dst).bind fun x _ e => ?_
    cases e
    refine (readOpd_same h nx wd src).bind fun y _ e => ?_
    cases e
    dsimp only
    cases X64.aluBin op wd x y a.flags.cf with
    | error e => exact .err e
    | ok p =>
      cases op.writes with
      | true =>
        show Same E (Cut E D) (a.writeOpd nx wd dst p.1 >>= fun s => pure ({ s with flags := p.2 }.go nx))
          ({ a with mem := g' }.writeOpd nx wd dst p.1 >>= fun s => pure ({ s with flags := p.2 }.go nx))
        refine (writeOpd_same h nx wd dst p.1).bind fun s _ e => ?_
        obtain ⟨g2, rfl, h2⟩ := e
        exact .ok ⟨_, rfl, h2⟩
      | false => exact .ok ⟨_, rfl, h⟩
  | un op wd dst =>
    refine (readOpd_same h nx wd dst).bind fun x _ e => ?_
    cases e
    refine (writeOpd_same h nx wd dst _).bind fun s _ e => ?_
    obtain ⟨g2, rfl, h2⟩ := e
    exact .ok ⟨_, rfl, h2⟩
  | setcc c dst =>
    dsimp only
    cases X64.holds c a.flags with
    | none => exact .err _
    | some b =>
      refine (writeOpd_same h nx .b dst _).bind fun s _ e => ?_
      obtain ⟨g2, rfl, h2⟩ := e
      exact .ok ⟨_, rfl, h2⟩
  | cmovcc c wd dst src =>
    refine (readOpd_same h nx wd src).bind fun x _ e => ?_
    cases e
    dsimp only
    cases X64.holds c a.flags with
    | none => exact .err _
    | some b => exact .ok ⟨_, rfl, h⟩
  | xchg wd dst src =>
    have k : Same E (Cut E D)
        (a.readOpd nx wd dst >>= fun x => a.readOpd nx wd src >>= fun y => a.writeOpd nx wd dst y >>= fun s1 =>
          s1.writeOpd nx wd src x >>= fun s2 => pure (s2.go nx))
        ({ a with mem := g' }.readOpd nx wd dst >>= fun x => { a with mem := g' }.readOpd nx wd src >>= fun y =>
          { a with mem := g' }.writeOpd nx wd dst y >>= fun s1 => s1.writeOpd nx wd src x >>= fun s2 => pure (s2.go nx)) := by
      refine (readOpd_same h nx wd dst).bind fun x _ e => ?_
      cases e
      refine (readOpd_same h nx wd src).bind fun y _ e => ?_
      cases e
      refine (writeOpd_same h nx wd dst y).bind fun s _ e => ?_
      obtain ⟨g2, rfl, h2⟩ := e
      refine (writeOpd_same h2 nx wd src x).bind fun s _ e => ?_
      obtain ⟨g3, rfl, h3⟩ := e
      exact .ok ⟨_, rfl, h3⟩
    cases src with
    | mem x => exact .err _
    | reg r => exact k
    | high r => exact k
    | imm r => exact k

theorem flow_same (h : Part E D a.mem g') (nx : BitVec 64) (i : X64.FlowInstr) :
    Same E (Cut E D) (X64.execFlow a nx i) (X64.execFlow { a with mem := g' } nx i) := by
  unfold X64.execFlow
  cases i with
  | jmp rel => exact .ok ⟨_, rfl, h⟩
  | jcc c rel =>
    dsimp only
    cases X64.holds c a.flags with
    | none => exact .err _
    | some b => exact .ok ⟨_, rfl, h⟩
  | call rel =>
    refine (write_same h .q _ _).bind fun s _ e => ?_
    obtain ⟨g2, rfl, h2⟩ := e
    exact .ok ⟨_, rfl, h2⟩
  | ret =>
    refine (read_same h .q _).bind fun x _ e => ?_
    cases e
    exact .ok ⟨_, rfl, h⟩
  | ud2 => exact .err _
  | int3 => exact .err _
  | nop => exact .ok ⟨_, rfl, h⟩
  | endbr64 => exact .ok ⟨_, rfl, h⟩

theorem mem_same (h : Part E D a.mem g') (nx : BitVec 64) (i : X64.MemInstr) :
    Same E (Cut E D) (X64.execMem a nx i) (X64.execMem { a with mem := g' } nx i) := by
  unfold X64.execMem
  cases i with
  | push src =>
    have k := readOpd_same h nx .q src
    dsimp only
    revert k
    generalize a.readOpd nx .q src = r
    generalize { a with mem := g' }.readOpd nx .q src = r'
    intro k
    cases k with
    | err e => exact .err e
    | cut r hn => exact .cut _ hn
    | @ok v _ e =>
    cases e
    refine Same.map (R := Cut E D) ?_ fun s _ e => ?_
    · unfold State.push64
      have k := write_same h .q (a.gprs X64.Reg.rsp - 8#64) v
      dsimp only
      revert k
      generalize a.writeMem .q (a.gprs X64.Reg.rsp - 8#64) v = r
      generalize { a with mem := g' }.writeMem .q (a.gprs X64.Reg.rsp - 8#64) v = r'
      intro k
      cases k with
      | err e => exact .err e
      | cut r hn => exact .cut _ hn
      | ok e => obtain ⟨g2, rfl, h2⟩ := e; exact .ok ⟨_, rfl, h2⟩
    · obtain ⟨g2, rfl, h2⟩ := e
      exact ⟨_, rfl, h2⟩
  | pop dst =>
    have k := read_same h .q (a.gprs X64.Reg.rsp)
    dsimp only
    revert k
    generalize a.readMem .q (a.gprs X64.Reg.rsp) = r
    generalize { a with mem := g' }.readMem .q (a.gprs X64.Reg.rsp) = r'
    intro k
    cases k with
    | err e => exact .err e
    | cut r hn => exact .cut _ hn
    | @ok v _ e =>
    cases e
    refine (writeOpd_same (a := a.setReg X64.Reg.rsp (a.gprs X64.Reg.rsp + 8#64)) h nx .q dst v).map fun s _ e => ?_
    obtain ⟨g2, rfl, h2⟩ := e
    exact ⟨_, rfl, h2⟩
  | leave =>
    have k := read_same h .q (a.gprs X64.Reg.rbp)
    dsimp only
    revert k
    generalize a.readMem .q (a.gprs X64.Reg.rbp) = r
    generalize { a with mem := g' }.readMem .q (a.gprs X64.Reg.rbp) = r'
    intro k
    cases k with
    | err e => exact .err e
    | cut r hn => exact .cut _ hn
    | @ok v _ e =>
    cases e
    exact .ok ⟨_, rfl, h⟩
  | xload al dst x =>
    refine (readX_same h al _).map fun v _ e => ?_
    cases e
    exact ⟨_, rfl, h⟩
  | xstore al x src =>
    refine (writeX_same h al _ _).map fun s _ e => ?_
    obtain ⟨g2, rfl, h2⟩ := e
    exact ⟨_, rfl, h2⟩
  | xmov dst src => exact .ok ⟨_, rfl, h⟩
  | pxor dst src =>
    refine Same.map (R := Eq) ?_ fun v _ e => ?_
    · unfold State.readXOpd
      cases src with
      | reg r => exact .ok rfl
      | mem x => exact readX_same h true _
    · cases e
      exact ⟨_, rfl, h⟩
  | toX wd dst src =>
    dsimp only
    split
    · refine (readOpd_same h nx wd src).map fun v _ e => ?_
      cases e
      exact ⟨_, rfl, h⟩
    · exact .err _
  | ofX wd dst src =>
    dsimp only
    split
    · refine (writeOpd_same h nx wd dst _).map fun s _ e => ?_
      obtain ⟨g2, rfl, h2⟩ := e
      exact ⟨_, rfl, h2⟩
    · exact .err _
  | xmovLow dst src => exact .ok ⟨_, rfl, h⟩
  | fsLoad dst disp =>
    refine (read_same h .q (a.fs + disp)).map fun v _ e => ?_
    cases e
    exact ⟨_, rfl, h⟩

theorem pair_same (h : Part E D a.mem g') (nx : BitVec 64) (left : Bool) (wd : Width) (dst : Opd) (src : X64.Reg)
    (c : X64.Count) : Same E (Cut E D) (X64.Shift.execPair a nx left wd dst src c)
      (X64.Shift.execPair { a with mem := g' } nx left wd dst src c) := by
  unfold X64.Shift.execPair
  split
  · exact .err _
  · refine (readOpd_same h nx wd dst).bind fun x _ e => ?_
    cases e
    show Same E (Cut E D) (if X64.Shift.countOf a wd c = 0 then _ else _) (if X64.Shift.countOf a wd c = 0 then _ else _)
    split
    · refine (writeOpd_same h nx wd dst x).bind fun s _ e => ?_
      obtain ⟨g2, rfl, h2⟩ := e
      exact .ok ⟨_, rfl, h2⟩
    · show Same E (Cut E D) (if wd.bits < X64.Shift.countOf a wd c then _ else _) (if wd.bits < X64.Shift.countOf a wd c then _ else _)
      split
      · exact .err _
      · refine (writeOpd_same h nx wd dst _).bind fun s _ e => ?_
        obtain ⟨g2, rfl, h2⟩ := e
        exact .ok ⟨_, rfl, h2⟩

theorem wide_same (wd : Width) (hi lo : BitVec 64) :
    X64.Shift.writeWide { a with mem := g' } wd hi lo = { X64.Shift.writeWide a wd hi lo with mem := g' } ∧
      (X64.Shift.writeWide a wd hi lo).mem = a.mem ∧
      X64.Shift.readWide { a with mem := g' } wd = X64.Shift.readWide a wd := by
  cases wd <;> exact ⟨rfl, rfl, rfl⟩

theorem shift_same (h : Part E D a.mem g') (nx : BitVec 64) (i : X64.ShiftInstr) :
    Same E (Cut E D) (X64.execShift a nx i) (X64.execShift { a with mem := g' } nx i) := by
  unfold X64.execShift
  cases i with
  | sh op wd dst c =>
    refine (readOpd_same h nx wd dst).bind fun x _ e => ?_
    cases e
    refine (writeOpd_same h nx wd dst _).bind fun s _ e => ?_
    obtain ⟨g2, rfl, h2⟩ := e
    exact .ok ⟨_, rfl, h2⟩
  | shld wd dst src c => exact pair_same h nx true wd dst src c
  | shrd wd dst src c => exact pair_same h nx false wd dst src c
  | mulA signed wd src =>
    refine (readOpd_same h nx wd src).bind fun x _ e => ?_
    cases e
    cases wd <;> exact .ok ⟨_, rfl, h⟩
  | imul wd dst x y =>
    dsimp only
    split
    · exact .err _
    · refine (readOpd_same h nx wd x).bind fun x _ e => ?_
      cases e
      refine (readOpd_same h nx wd y).bind fun x _ e => ?_
      cases e
      exact .ok ⟨_, rfl, h⟩
  | divA signed wd src =>
    refine (readOpd_same h nx wd src).bind fun x _ e => ?_
    cases e
    rw [(wide_same (a := a) (g' := g') wd 0#64 0#64).2.2]
    cases X64.Shift.div signed wd (X64.Shift.readWide a wd) x with
    | none => exact .err _
    | some p => cases wd <;> exact .ok ⟨_, rfl, h⟩
  | signA wd =>
    dsimp only
    split
    · exact .err _
    · exact .ok ⟨_, rfl, h⟩
  | scan op wd dst src =>
    dsimp only
    split
    · exact .err _
    · refine (readOpd_same h nx wd src).bind fun x _ e => ?_
      cases e
      cases X64.Shift.scan op wd x with
      | none => cases op <;> exact .ok ⟨_, rfl, h⟩
      | some p => cases op <;> exact .ok ⟨_, rfl, h⟩
  | bswap wd r => cases wd <;> first | exact .err _ | exact .ok ⟨_, rfl, h⟩
  | andn wd dst x y =>
    dsimp only
    split
    · refine (readOpd_same h nx wd y).bind fun x _ e => ?_
      cases e
      exact .ok ⟨_, rfl, h⟩
    · exact .err _
  | bextr wd dst src ctl =>
    dsimp only
    split
    · refine (readOpd_same h nx wd src).bind fun x _ e => ?_
      cases e
      exact .ok ⟨_, rfl, h⟩
    · exact .err _
  | shx op wd dst src n =>
    dsimp only
    split
    · refine (readOpd_same h nx wd src).bind fun x _ e => ?_
      cases e
      exact .ok ⟨_, rfl, h⟩
    · exact .err _
  | rorx wd dst src n =>
    dsimp only
    split
    · refine (readOpd_same h nx wd src).bind fun x _ e => ?_
      cases e
      exact .ok ⟨_, rfl, h⟩
    · exact .err _
  | mulx wd hi lo src =>
    dsimp only
    split
    · refine (readOpd_same h nx wd src).bind fun x _ e => ?_
      cases e
      exact .ok ⟨_, rfl, h⟩
    · exact .err _

theorem instr_same (h : Part E D a.mem g') (nx : BitVec 64) (i : X64.Instr) :
    Same E (Cut E D) (X64.execInstr a nx i) (X64.execInstr { a with mem := g' } nx i) := by
  cases i with
  | alu i => exact alu_same h nx i
  | shift i => exact shift_same h nx i
  | mem i => exact mem_same h nx i
  | flow i => exact flow_same h nx i

theorem fault_state {a b : State} {k : X64.FaultKind} (h : X64.step a = .fault k b) : b = a := by
  unfold X64.step at h
  dsimp only at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · split at h
      · cases h
      · cases h; rfl
      · cases h

theorem fetch_same (h : Part E D a.mem g') : ∀ (n : Nat) (x : BitVec 64), (∀ i : Nat, i < n → ¬ D (x + BitVec.ofNat 64 i)) →
    X64.fetch g' x n = X64.fetch a.mem x n
  | 0, _, _ => rfl
  | n + 1, x, hd => by
    unfold X64.fetch
    have h0 := hd 0 (by omega)
    rw [BitVec.add_zero] at h0
    have h1 := fetch_same h n (x + 1#64) fun i hi => by
      have := hd (1 + i) (by omega)
      rw [← X64Leaf.ofNat_add_sub] at this
      exact this
    rw [← h.same x h0, h1]

inductive StepSame (E D : BitVec 64 → Prop) : X64.StepOut → X64.StepOut → Prop
  | next {b b' : State} : Cut E D b b' → StepSame E D (.next b) (.next b')
  | fault (k : X64.FaultKind) {b b' : State} : Cut E D b b' → StepSame E D (.fault k b) (.fault k b')
  | unmodeled (l : List (BitVec 8)) {b b' : State} : Cut E D b b' → StepSame E D (.unmodeled l b) (.unmodeled l b')

theorem step_same (h : Part E D a.mem g') : (∃ x, X64.step a = .fault (.unmapped x) a ∧ Near E x) ∨
    StepSame E D (X64.step a) (X64.step { a with mem := g' }) := by
  by_cases he : E a.rip
  · refine .inl ⟨a.rip, ?_, 0, by decide, by rw [BitVec.add_zero]; exact he⟩
    have hf : X64.fetch a.mem a.rip X64.maxLen = [] := by
      show (match a.mem a.rip with
        | some b => b :: X64.fetch a.mem (a.rip + 1#64) 14
        | none => []) = _
      rw [h.gone _ he]
    unfold X64.step
    rw [hf]
    rfl
  have hf : X64.fetch g' a.rip X64.maxLen = X64.fetch a.mem a.rip X64.maxLen :=
    fetch_same h 15 a.rip fun i hi hd => he (h.gap _ i hi hd)
  unfold X64.step
  dsimp only
  rw [hf]
  have hs : Cut E D a { a with mem := g' } := ⟨g', rfl, h⟩
  split
  · exact .inr (.fault _ hs)
  · cases X64.decode (X64.fetch a.mem a.rip X64.maxLen) with
    | none => exact .inr (.unmodeled _ hs)
    | some p =>
      obtain ⟨i, n⟩ := p
      dsimp only
      have k := instr_same h (a.rip + BitVec.ofNat 64 n) i
      revert k
      generalize X64.execInstr a (a.rip + BitVec.ofNat 64 n) i = r
      generalize X64.execInstr { a with mem := g' } (a.rip + BitVec.ofNat 64 n) i = r'
      intro k
      cases k with
      | ok e => exact .inr (.next e)
      | err e =>
        cases e with
        | fault k => exact .inr (.fault _ hs)
        | unmodeled => exact .inr (.unmodeled _ hs)
      | cut r hn => exact .inl ⟨_, rfl, hn⟩

end Same

inductive Path : Nat → State → State → Prop
  | here (a : State) : Path 0 a a
  | more {n : Nat} {a b c : State} : X64.step a = .next b → Path n b c → Path (n + 1) a c

theorem Path.snoc {n : Nat} {a b c : State} (h : Path n a b) (k : X64.step b = .next c) : Path (n + 1) a c := by
  induction h with
  | here => exact .more k (.here _)
  | more h1 _ ih => exact .more h1 (ih k)

def Falls (E D : BitVec 64 → Prop) (a : State) : Prop :=
  (∃ y, D y) ∧ ∃ n b x, Path n a b ∧ X64.step b = .fault (.unmapped x) b ∧ Near E x

section Runs

variable {E D : BitVec 64 → Prop}

theorem Cut.eq {a a' : State} (h : Cut E D a a') (hD : ¬ ∃ y, D y) : a = a' := by
  obtain ⟨g', rfl, h⟩ := h
  have hg : a.mem = g' := funext fun x => h.same x fun hx => hD ⟨x, hx⟩
  rw [← hg]

theorem Cut.falls {a a' : State} (h : Cut E D a a') {x : BitVec 64} (hs : X64.step a = .fault (.unmapped x) a)
    (hn : Near E x) (hk : X64.step a' ≠ .fault (.unmapped x) a') : Falls E D a := by
  by_cases hD : ∃ y, D y
  · exact ⟨hD, 0, a, x, .here _, hs, hn⟩
  · rw [h.eq hD] at hs
    exact absurd hs hk

theorem Falls.pre {a b : State} (h : X64.step a = .next b) (k : Falls E D b) : Falls E D a := by
  obtain ⟨hD, n, c, x, h1, h2, h3⟩ := k
  exact ⟨hD, n + 1, c, x, .more h h1, h2, h3⟩

theorem Path.trans {n k : Nat} {a b c : State} (h : Path n a b) (h2 : Path k b c) : ∃ j, Path j a c := by
  induction h with
  | here => exact ⟨k, h2⟩
  | more h1 _ ih =>
    obtain ⟨j, hj⟩ := ih h2
    exact ⟨j + 1, .more h1 hj⟩

theorem Falls.after {n : Nat} {a b : State} (h : Path n a b) (k : Falls E D b) : Falls E D a := by
  induction h with
  | here => exact k
  | more h1 _ ih => exact (ih k).pre h1

theorem Cut.step {a a' b' : State} (h : Cut E D a a') (k : X64.step a' = .next b') :
    Falls E D a ∨ ∃ b, X64.step a = .next b ∧ Cut E D b b' := by
  have hc := h
  obtain ⟨g', rfl, h⟩ := h
  rcases step_same h with ⟨x, h1, h2⟩ | h1
  · exact .inl (hc.falls h1 h2 (by rw [k]; exact fun e => by cases e))
  · rw [k] at h1
    revert h1
    generalize X64.step a = r
    intro h1
    cases h1 with
    | next e => exact .inr ⟨_, rfl, e⟩

theorem Cut.ud2 {a a' : State} (h : Cut E D a a') (k : X64.step a' = .fault .ud2 a') :
    Falls E D a ∨ X64.step a = .fault .ud2 a := by
  have hc := h
  obtain ⟨g', rfl, h⟩ := h
  rcases step_same h with ⟨x, h1, h2⟩ | h1
  · exact .inl (hc.falls h1 h2 (by rw [k]; exact fun e => by cases e))
  · rw [k] at h1
    refine .inr ?_
    cases hs : X64.step a with
    | next b => rw [hs] at h1; cases h1
    | unmodeled l b => rw [hs] at h1; cases h1
    | fault k b =>
      rw [hs] at h1
      cases h1
      rw [fault_state hs]

theorem Cut.path {n : Nat} {a a' b' : State} (h : Cut E D a a') (k : Path n a' b') :
    Falls E D a ∨ ∃ b, Path n a b ∧ Cut E D b b' := by
  induction k generalizing a with
  | here => exact .inr ⟨a, .here _, h⟩
  | more h1 _ ih =>
    rcases h.step h1 with h2 | ⟨b, h2, h3⟩
    · exact .inl h2
    · rcases ih h3 with h4 | ⟨c, h4, h5⟩
      · exact .inl (h4.pre h2)
      · exact .inr ⟨c, .more h2 h4, h5⟩

theorem Path.unique {n : Nat} {a b c : State} (h : Path n a b) (k : Path n a c) : b = c := by
  induction h with
  | here => cases k; rfl
  | more h1 _ ih =>
    cases k with
    | more h2 h3 =>
      rw [h1] at h2
      cases h2
      exact ih h3

theorem endless_of_paths {a : State} (h : ∀ n, ∃ b, Path n a b) : ∃ f : Nat → State, f 0 = a ∧ ∀ n, X64.step (f n) = .next (f (n + 1)) := by
  refine ⟨fun n => (h n).choose, ?_, fun n => ?_⟩
  · have h1 : ∀ b, Path 0 a b → b = a := by intro b k; cases k; rfl
    exact h1 _ (h 0).choose_spec
  · have h1 := (h n).choose_spec
    have h2 := (h (n + 1)).choose_spec
    have h3 : ∀ {m : Nat} {x y : State}, Path (m + 1) x y → ∃ z, Path m x z ∧ X64.step z = .next y := by
      intro m
      induction m with
      | zero => intro x y k; cases k with | more k1 k2 => cases k2; exact ⟨x, .here _, k1⟩
      | succ m ih =>
        intro x y k
        cases k with
        | more k1 k2 =>
          obtain ⟨z, h5, h6⟩ := ih k2
          exact ⟨z, .more k1 h5, h6⟩
    obtain ⟨z, h5, h6⟩ := h3 h2
    dsimp only
    rw [h1.unique h5]
    exact h6

theorem Cut.endless {a a' : State} (h : Cut E D a a') {f : Nat → State} (h0 : f 0 = a')
    (hf : ∀ n, X64.step (f n) = .next (f (n + 1))) :
    Falls E D a ∨ ∃ f : Nat → State, f 0 = a ∧ ∀ n, X64.step (f n) = .next (f (n + 1)) := by
  by_cases hq : Falls E D a
  · exact .inl hq
  · refine .inr (endless_of_paths fun n => ?_)
    have hp : Path n a' (f n) := by
      rw [← h0]
      induction n with
      | zero => exact .here _
      | succ n ih => exact ih.snoc (hf n)
    rcases h.path hp with h1 | ⟨b, h1, _⟩
    · exact absurd h1 hq
    · exact ⟨b, h1⟩

end Runs

end Leaf.X

import Leaf.ProbedA64
import A64Leaf.Footprint

set_option autoImplicit false

namespace Leaf.A

open A64 (State StepOut MemWidth)
open Leaf.X (Near Part)

def Cut (E D : BitVec 64 → Prop) (a a' : State) : Prop := ∃ g', a' = { a with mem := g' } ∧ Part E D a.mem g'

inductive StepSame (E D : BitVec 64 → Prop) : StepOut → StepOut → Prop
  | next {b b' : State} : Cut E D b b' → StepSame E D (.next b) (.next b')
  | fault (k : A64.FaultKind) {b b' : State} : Cut E D b b' → StepSame E D (.fault k b) (.fault k b')
  | ask (q : A64.OutsideQ) {b b' : State} : Cut E D b b' → StepSame E D (.ask q b) (.ask q b')
  | trap (i : A64.TrapInfo) {b b' : State} : Cut E D b b' → StepSame E D (.trap i b) (.trap i b')
  | unmodeled (w : BitVec 32) {b b' : State} : Cut E D b b' → StepSame E D (.unmodeled w b) (.unmodeled w b')

section Same

variable {E D : BitVec 64 → Prop} {a a' : State}

theorem Cut.gpr (h : Cut E D a a') (r : A64.Reg) (wd : A64.Width) (v : BitVec 64) :
    Cut E D (a.writeGpr r wd v) (a'.writeGpr r wd v) := by
  obtain ⟨g, rfl, h⟩ := h
  unfold State.writeGpr
  split <;> exact ⟨g, rfl, h⟩

theorem Cut.gprSp (h : Cut E D a a') (r : A64.Reg) (wd : A64.Width) (v : BitVec 64) :
    Cut E D (a.writeGprSp r wd v) (a'.writeGprSp r wd v) := by
  obtain ⟨g, rfl, h⟩ := h
  unfold State.writeGprSp
  dsimp only
  split <;> exact ⟨g, rfl, h⟩

theorem Cut.pc (h : Cut E D a a') (x : BitVec 64) : Cut E D (a.setPc x) (a'.setPc x) := by
  obtain ⟨g, rfl, h⟩ := h
  exact ⟨g, rfl, h⟩

theorem Cut.nz (h : Cut E D a a') (f : A64.Nzcv) : Cut E D (a.setNzcv f) (a'.setNzcv f) := by
  obtain ⟨g, rfl, h⟩ := h
  exact ⟨g, rfl, h⟩

theorem Cut.sys (h : Cut E D a a') (r : A64.SysReg) (v : BitVec 64) : Cut E D (a.writeSysReg r v) (a'.writeSysReg r v) := by
  obtain ⟨g, rfl, h⟩ := h
  unfold State.writeSysReg
  split <;> exact ⟨g, rfl, h⟩

theorem Cut.adv (h : Cut E D a a') : Cut E D (A64.advance a) (A64.advance a') := by
  obtain ⟨g, rfl, h⟩ := h
  exact ⟨g, rfl, h⟩

theorem Cut.setV (h : Cut E D a a') (r : A64.Reg) (v : BitVec 128) : Cut E D (a.setV r v) (a'.setV r v) := by
  obtain ⟨g, rfl, h⟩ := h
  exact ⟨g, rfl, h⟩

theorem Cut.wb (h : Cut E D a a') (wb : Option (A64.Reg × BitVec 64)) : Cut E D (A64.applyWb a wb) (A64.applyWb a' wb) := by
  cases wb with
  | none => exact h
  | some p => exact h.gprSp _ _ _

theorem Cut.mem (h : Cut E D a a') (mw : MemWidth) (x v : BitVec 64) (hm : ∀ j : Nat, j < mw.bytes → ¬ E (x + BitVec.ofNat 64 j)) :
    Cut E D (A64.writeMem a mw x v) (A64.writeMem a' mw x v) := by
  obtain ⟨g, rfl, h⟩ := h
  refine ⟨(A64.writeMem { a with mem := g } mw x v).mem, by cases mw <;> rfl, ?_⟩
  rw [A64Leaf.writeMem_mem_eq, A64Leaf.writeMem_mem_eq]
  cases mw with
  | b => have k := h.write (wd := .b) (v := v) hm; rwa [X64Leaf.storeRaw_eq, X64Leaf.storeRaw_eq] at k
  | h => have k := h.write (wd := .w) (v := v) hm; rwa [X64Leaf.storeRaw_eq, X64Leaf.storeRaw_eq] at k
  | w => have k := h.write (wd := .d) (v := v) hm; rwa [X64Leaf.storeRaw_eq, X64Leaf.storeRaw_eq] at k
  | x => have k := h.write (wd := .q) (v := v) hm; rwa [X64Leaf.storeRaw_eq, X64Leaf.storeRaw_eq] at k

theorem u32_none {s : State} {x : BitVec 64} {j : Nat} (hj : j < 4) (h : s.mem (x + BitVec.ofNat 64 j) = none) : s.readU32 x = none := by
  match j, hj with
  | 0, _ => rw [BitVec.add_zero] at h; simp [State.readU32, h]
  | 1, _ => simp [State.readU32, show s.mem (x + 1#64) = none from h]
  | 2, _ => simp [State.readU32, show s.mem (x + 2#64) = none from h]
  | 3, _ => simp [State.readU32, show s.mem (x + 3#64) = none from h]

theorem u64_none {s : State} {x : BitVec 64} {j : Nat} (hj : j < 8) (h : s.mem (x + BitVec.ofNat 64 j) = none) : s.readU64 x = none := by
  unfold State.readU64
  by_cases h4 : j < 4
  · rw [u32_none h4 h]; rfl
  · have e : x + BitVec.ofNat 64 j = (x + 4#64) + BitVec.ofNat 64 (j - 4) := by
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, X64Leaf.ofNat_add_sub]
      congr 2
      omega
    rw [e] at h
    rw [u32_none (x := x + 4#64) (by omega) h]
    cases s.readU32 x <;> rfl

theorem u16_none {s : State} {x : BitVec 64} {j : Nat} (hj : j < 2) (h : s.mem (x + BitVec.ofNat 64 j) = none) : s.readU16 x = none := by
  match j, hj with
  | 0, _ => rw [BitVec.add_zero] at h; simp [State.readU16, h]
  | 1, _ => simp [State.readU16, show s.mem (x + 1#64) = none from h]

theorem read_none {s : State} {mw : MemWidth} {x : BitVec 64} {j : Nat} (hj : j < mw.bytes) (h : s.mem (x + BitVec.ofNat 64 j) = none) :
    A64.readMem s mw x = none := by
  unfold A64.readMem
  cases mw with
  | b =>
    have hj : j = 0 := by have : j < 1 := hj; omega
    subst hj
    rw [BitVec.add_zero] at h
    dsimp only
    unfold State.readU8
    rw [h]
    rfl
  | h => dsimp only; rw [u16_none hj h]; rfl
  | w => dsimp only; rw [u32_none hj h]; rfl
  | x => exact u64_none hj h

theorem reads_none {s : State} {mw : MemWidth} {wd : A64.Width} {x : BitVec 64} {j : Nat} (hj : j < mw.bytes)
    (h : s.mem (x + BitVec.ofNat 64 j) = none) : A64.readMemSigned s mw wd x = none := by
  unfold A64.readMemSigned
  cases mw with
  | b =>
    have hj : j = 0 := by have : j < 1 := hj; omega
    subst hj
    rw [BitVec.add_zero] at h
    dsimp only
    unfold State.readU8
    rw [h]
    rfl
  | h => dsimp only; rw [u16_none hj h]; rfl
  | w => dsimp only; rw [u32_none hj h]; rfl
  | x => exact u64_none hj h

theorem bytes_le (mw : MemWidth) : mw.bytes ≤ 8 := by cases mw <;> decide

theorem u32_same {s t : State} {x : BitVec 64} (h : ∀ j : Nat, j < 4 → s.mem (x + BitVec.ofNat 64 j) = t.mem (x + BitVec.ofNat 64 j)) :
    s.readU32 x = t.readU32 x := by
  have h0 := h 0 (by decide)
  rw [BitVec.add_zero] at h0
  have h1 : s.mem (x + 1#64) = t.mem (x + 1#64) := h 1 (by decide)
  have h2 : s.mem (x + 2#64) = t.mem (x + 2#64) := h 2 (by decide)
  have h3 : s.mem (x + 3#64) = t.mem (x + 3#64) := h 3 (by decide)
  unfold State.readU32
  rw [h0, h1, h2, h3]

theorem u16_same {s t : State} {x : BitVec 64} (h : ∀ j : Nat, j < 2 → s.mem (x + BitVec.ofNat 64 j) = t.mem (x + BitVec.ofNat 64 j)) :
    s.readU16 x = t.readU16 x := by
  have h0 := h 0 (by decide)
  rw [BitVec.add_zero] at h0
  have h1 : s.mem (x + 1#64) = t.mem (x + 1#64) := h 1 (by decide)
  unfold State.readU16
  rw [h0, h1]

theorem u64_same {s t : State} {x : BitVec 64} (h : ∀ j : Nat, j < 8 → s.mem (x + BitVec.ofNat 64 j) = t.mem (x + BitVec.ofNat 64 j)) :
    s.readU64 x = t.readU64 x := by
  unfold State.readU64
  rw [u32_same fun j hj => h j (by omega), u32_same (x := x + 4#64) fun j hj => ?_]
  have k := h (4 + j) (by omega)
  rw [← X64Leaf.ofNat_add_sub] at k
  exact k

theorem reads_same {s t : State} {mw : MemWidth} {x : BitVec 64}
    (h : ∀ j : Nat, j < mw.bytes → s.mem (x + BitVec.ofNat 64 j) = t.mem (x + BitVec.ofNat 64 j)) :
    A64.readMem s mw x = A64.readMem t mw x ∧ ∀ wd, A64.readMemSigned s mw wd x = A64.readMemSigned t mw wd x := by
  unfold A64.readMem A64.readMemSigned
  cases mw with
  | b =>
    have h0 := h 0 (by decide)
    rw [BitVec.add_zero] at h0
    dsimp only
    unfold State.readU8
    rw [h0]
    exact ⟨rfl, fun _ => rfl⟩
  | h => dsimp only; rw [u16_same h]; exact ⟨rfl, fun _ => rfl⟩
  | w => dsimp only; rw [u32_same h]; exact ⟨rfl, fun _ => rfl⟩
  | x => dsimp only; rw [u64_same h]; exact ⟨rfl, fun _ => rfl⟩

theorem Cut.gone (h : Cut E D a a') {x : BitVec 64} (hx : E x) : a.mem x = none := by
  obtain ⟨g, rfl, h⟩ := h
  exact h.gone x hx

theorem Cut.same (h : Cut E D a a') {x : BitVec 64} (hx : ¬ E x) : a.mem x = a'.mem x := by
  obtain ⟨g, rfl, h⟩ := h
  exact h.same x fun hd => hx (h.sub x hd)

theorem Cut.read (h : Cut E D a a') (mw : MemWidth) (x : BitVec 64) :
    ((A64.readMem a mw x = none ∧ ∀ wd, A64.readMemSigned a mw wd x = none) ∧ Near E x) ∨
      (A64.readMem a mw x = A64.readMem a' mw x ∧ ∀ wd, A64.readMemSigned a mw wd x = A64.readMemSigned a' mw wd x) := by
  by_cases hd : ∃ j : Nat, j < mw.bytes ∧ E (x + BitVec.ofNat 64 j)
  · obtain ⟨j, hj, hd⟩ := hd
    have hn := h.gone hd
    exact .inl ⟨⟨read_none hj hn, fun _ => reads_none hj hn⟩, j, by have := bytes_le mw; omega, hd⟩
  · exact .inr (reads_same fun j hj => h.same fun he => hd ⟨j, hj, he⟩)

theorem mapped_none {s : State} : ∀ {n : Nat} {x : BitVec 64} {j : Nat}, j < n → s.mem (x + BitVec.ofNat 64 j) = none → A64.checkMapped s x n = false
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, x, 0, _, h => by
    rw [BitVec.add_zero] at h
    unfold A64.checkMapped
    rw [h]
    rfl
  | n + 1, x, j + 1, hj, h => by
    unfold A64.checkMapped
    rw [mapped_none (n := n) (x := x + 1#64) (j := j) (by omega) ?_, Bool.and_false]
    rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, X64Leaf.ofNat_add_sub, Nat.add_comm]
    exact h

theorem mapped_same {s t : State} : ∀ {n : Nat} {x : BitVec 64},
    (∀ j : Nat, j < n → s.mem (x + BitVec.ofNat 64 j) = t.mem (x + BitVec.ofNat 64 j)) → A64.checkMapped s x n = A64.checkMapped t x n
  | 0, _, _ => rfl
  | n + 1, x, h => by
    have h0 := h 0 (by omega)
    rw [BitVec.add_zero] at h0
    unfold A64.checkMapped
    rw [h0, mapped_same (n := n) (x := x + 1#64) fun j hj => ?_]
    have k := h (1 + j) (by omega)
    rw [← X64Leaf.ofNat_add_sub] at k
    exact k

theorem Cut.mapped (h : Cut E D a a') {n : Nat} (hn : n ≤ 16) (x : BitVec 64) :
    (A64.checkMapped a x n = false ∧ Near E x) ∨
      ((∀ j : Nat, j < n → ¬ E (x + BitVec.ofNat 64 j)) ∧ A64.checkMapped a x n = A64.checkMapped a' x n) := by
  by_cases hd : ∃ j : Nat, j < n ∧ E (x + BitVec.ofNat 64 j)
  · obtain ⟨j, hj, hd⟩ := hd
    exact .inl ⟨mapped_none hj (h.gone hd), j, by omega, hd⟩
  · exact .inr ⟨fun j hj he => hd ⟨j, hj, he⟩, mapped_same fun j hj => h.same fun he => hd ⟨j, hj, he⟩⟩

def Lost (E : BitVec 64 → Prop) (a : State) (r : StepOut) : Prop := ∃ x, r = .fault (.memUnmapped x) a ∧ Near E x

theorem addr_same (h : Cut E D a a') (mw : MemWidth) (m : A64.AddrMode) (b : Bool) : A64.evalAddr a' mw m b = A64.evalAddr a mw m b := by
  obtain ⟨g, rfl, h⟩ := h
  cases m <;> rfl

theorem pair_same (h : Cut E D a a') (wd : A64.Width) (m : A64.PairAddrMode) : A64.evalPairAddr a' wd m = A64.evalPairAddr a wd m := by
  obtain ⟨g, rfl, h⟩ := h
  cases m <;> rfl

theorem Cut.reg (h : Cut E D a a') (r : A64.Reg) (wd : A64.Width) : a'.readGpr r wd = a.readGpr r wd := by
  obtain ⟨g, rfl, h⟩ := h
  rfl

theorem ldr_same (h : Cut E D a a') (w : BitVec 32) (mw : MemWidth) (rt : A64.Reg) (m : A64.AddrMode) :
    Lost E a (A64.execInstr a w (.ldr mw rt m)) ∨ StepSame E D (A64.execInstr a w (.ldr mw rt m)) (A64.execInstr a' w (.ldr mw rt m)) := by
  unfold A64.execInstr
  rw [addr_same h]
  cases A64.evalAddr a mw m with
  | error e => exact .inr (.fault _ h)
  | ok p =>
    obtain ⟨x, wb⟩ := p
    dsimp only
    split
    · exact .inr (.unmodeled _ h)
    · rcases h.read mw x with ⟨⟨h1, _⟩, h2⟩ | ⟨h1, _⟩
      · rw [h1]; exact .inl ⟨_, rfl, h2⟩
      · rw [← h1]
        cases A64.readMem a mw x with
        | none => exact .inr (.fault _ h)
        | some v => exact .inr (.next ((h.wb wb).gpr _ _ _).adv)

theorem ldrs_same (h : Cut E D a a') (w : BitVec 32) (mw : MemWidth) (wd : A64.Width) (rt : A64.Reg) (m : A64.AddrMode) :
    Lost E a (A64.execInstr a w (.ldrs mw wd rt m)) ∨
      StepSame E D (A64.execInstr a w (.ldrs mw wd rt m)) (A64.execInstr a' w (.ldrs mw wd rt m)) := by
  unfold A64.execInstr
  rw [addr_same h]
  cases A64.evalAddr a mw m with
  | error e => exact .inr (.fault _ h)
  | ok p =>
    obtain ⟨x, wb⟩ := p
    dsimp only
    split
    · exact .inr (.unmodeled _ h)
    · rcases h.read mw x with ⟨⟨_, h1⟩, h2⟩ | ⟨_, h1⟩
      · rw [h1]; exact .inl ⟨_, rfl, h2⟩
      · rw [← h1]
        cases A64.readMemSigned a mw wd x with
        | none => exact .inr (.fault _ h)
        | some v => exact .inr (.next ((h.wb wb).gpr _ _ _).adv)

theorem str_same (h : Cut E D a a') (w : BitVec 32) (mw : MemWidth) (rt : A64.Reg) (m : A64.AddrMode) :
    Lost E a (A64.execInstr a w (.str mw rt m)) ∨ StepSame E D (A64.execInstr a w (.str mw rt m)) (A64.execInstr a' w (.str mw rt m)) := by
  unfold A64.execInstr
  dsimp only
  rw [addr_same h, h.reg]
  cases A64.evalAddr a mw m with
  | error e => exact .inr (.fault _ h)
  | ok p =>
    obtain ⟨x, wb⟩ := p
    dsimp only
    split
    · exact .inr (.unmodeled _ h)
    · rcases h.mapped (Nat.le_trans (bytes_le mw) (by decide)) x with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1]; exact .inl ⟨_, rfl, h2⟩
      · rw [← h2]
        cases A64.checkMapped a x mw.bytes with
        | false => exact .inr (.fault _ h)
        | true => exact .inr (.next ((h.wb wb).mem _ _ _ h1).adv)

theorem ldp_core (h : Cut E D a a') (mw : MemWidth) (x k : BitVec 64) (wb : Option (A64.Reg × BitVec 64)) (wd : A64.Width)
    (r1 r2 : A64.Reg) :
    let f := fun s : State => match A64.readMem s mw x with
      | none => StepOut.fault (.memUnmapped x) s
      | some v1 => match A64.readMem s mw (x + k) with
        | none => .fault (.memUnmapped (x + k)) s
        | some v2 => .next (A64.advance (((A64.applyWb s wb).writeGpr r1 wd v1).writeGpr r2 wd v2))
    Lost E a (f a) ∨ StepSame E D (f a) (f a') := by
  dsimp only
  rcases h.read mw x with ⟨⟨h1, _⟩, h2⟩ | ⟨h1, _⟩
  · rw [h1]; exact .inl ⟨_, rfl, h2⟩
  · rw [← h1]
    cases A64.readMem a mw x with
    | none => exact .inr (.fault _ h)
    | some v =>
      dsimp only
      rcases h.read mw (x + k) with ⟨⟨h1, _⟩, h2⟩ | ⟨h1, _⟩
      · rw [h1]; exact .inl ⟨_, rfl, h2⟩
      · rw [← h1]
        cases A64.readMem a mw (x + k) with
        | none => exact .inr (.fault _ h)
        | some v => exact .inr (.next (((h.wb wb).gpr _ _ _).gpr _ _ _).adv)

theorem ldp_same (h : Cut E D a a') (w : BitVec 32) (wd : A64.Width) (r1 r2 : A64.Reg) (m : A64.PairAddrMode) :
    Lost E a (A64.execInstr a w (.ldp wd r1 r2 m)) ∨ StepSame E D (A64.execInstr a w (.ldp wd r1 r2 m)) (A64.execInstr a' w (.ldp wd r1 r2 m)) := by
  unfold A64.execInstr
  dsimp only
  rw [pair_same h]
  split
  · exact .inr (.unmodeled _ h)
  cases A64.evalPairAddr a wd m with
  | error e => exact .inr (.fault _ h)
  | ok p =>
    obtain ⟨x, wb⟩ := p
    dsimp only
    split
    · exact .inr (.unmodeled _ h)
    · cases wd
      · exact ldp_core h .w x 4#64 wb .w r1 r2
      · exact ldp_core h .x x 8#64 wb .x r1 r2

theorem stp_core (h : Cut E D a a') (mw : MemWidth) (x k v1 v2 : BitVec 64) (wb : Option (A64.Reg × BitVec 64)) :
    let f := fun s : State => match A64.checkMapped s x mw.bytes, A64.checkMapped s (x + k) mw.bytes with
      | false, _ => StepOut.fault (.memUnmapped x) s
      | true, false => .fault (.memUnmapped (x + k)) s
      | true, true => .next (A64.advance (A64.writeMem (A64.writeMem (A64.applyWb s wb) mw x v1) mw (x + k) v2))
    Lost E a (f a) ∨ StepSame E D (f a) (f a') := by
  dsimp only
  have hb := Nat.le_trans (bytes_le mw) (by decide : 8 ≤ 16)
  rcases h.mapped hb x with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]; exact .inl ⟨_, rfl, h2⟩
  · rw [← h2]
    cases A64.checkMapped a x mw.bytes with
    | false => exact .inr (.fault _ h)
    | true =>
      rcases h.mapped hb (x + k) with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [h3]; exact .inl ⟨_, rfl, h4⟩
      · rw [← h4]
        cases A64.checkMapped a (x + k) mw.bytes with
        | false => exact .inr (.fault _ h)
        | true => exact .inr (.next (((h.wb wb).mem _ _ _ h1).mem _ _ _ h3).adv)

theorem stp_same (h : Cut E D a a') (w : BitVec 32) (wd : A64.Width) (r1 r2 : A64.Reg) (m : A64.PairAddrMode) :
    Lost E a (A64.execInstr a w (.stp wd r1 r2 m)) ∨ StepSame E D (A64.execInstr a w (.stp wd r1 r2 m)) (A64.execInstr a' w (.stp wd r1 r2 m)) := by
  unfold A64.execInstr
  dsimp only
  rw [pair_same h, h.reg, h.reg]
  cases A64.evalPairAddr a wd m with
  | error e => exact .inr (.fault _ h)
  | ok p =>
    obtain ⟨x, wb⟩ := p
    dsimp only
    split
    · exact .inr (.unmodeled _ h)
    · cases wd
      · exact stp_core h .w x 4#64 _ _ wb
      · exact stp_core h .x x 8#64 _ _ wb

theorem flags_same (h : Cut E D a a') (fl : Option A64.Nzcv) :
    Cut E D (match fl with | some f => a.setNzcv f | none => a) (match fl with | some f => a'.setNzcv f | none => a') := by
  cases fl with
  | none => exact h
  | some f => exact h.nz f

theorem instr_same (h : Cut E D a a') (w : BitVec 32) (i : A64.Instr) :
    Lost E a (A64.execInstr a w i) ∨ StepSame E D (A64.execInstr a w i) (A64.execInstr a' w i) := by
  cases i with
  | ldr mw rt m => exact ldr_same h w mw rt m
  | ldrs mw wd rt m => exact ldrs_same h w mw wd rt m
  | str mw rt m => exact str_same h w mw rt m
  | ldp wd r1 r2 m => exact ldp_same h w wd r1 r2 m
  | stp wd r1 r2 m => exact stp_same h w wd r1 r2 m
  | ldrLit wd rt imm =>
    obtain ⟨g, rfl, hp⟩ := id h
    unfold A64.execInstr
    dsimp only
    cases wd
    · rcases h.read .w (a.pc + (imm.signExtend 64 <<< 2)) with ⟨⟨h1, _⟩, h2⟩ | ⟨h1, _⟩
      · dsimp only; rw [h1]; exact .inl ⟨_, rfl, h2⟩
      · dsimp only; rw [← h1]
        generalize A64.readMem a _ _ = v
        cases v with
        | none => exact .inr (.fault _ h)
        | some v => exact .inr (.next (h.gpr _ _ _).adv)
    · rcases h.read .x (a.pc + (imm.signExtend 64 <<< 2)) with ⟨⟨h1, _⟩, h2⟩ | ⟨h1, _⟩
      · dsimp only; rw [h1]; exact .inl ⟨_, rfl, h2⟩
      · dsimp only; rw [← h1]
        generalize A64.readMem a _ _ = v
        cases v with
        | none => exact .inr (.fault _ h)
        | some v => exact .inr (.next (h.gpr _ _ _).adv)
  | ldrswLit rt imm =>
    obtain ⟨g, rfl, hp⟩ := id h
    unfold A64.execInstr
    dsimp only
    rcases h.read .w (a.pc + (imm.signExtend 64 <<< 2)) with ⟨⟨_, h1⟩, h2⟩ | ⟨_, h1⟩
    · rw [h1]; exact .inl ⟨_, rfl, h2⟩
    · rw [← h1]
      generalize A64.readMemSigned a _ _ _ = v
      cases v with
      | none => exact .inr (.fault _ h)
      | some v => exact .inr (.next (h.gpr _ _ _).adv)
  | movWide op wd rd imm hw =>
    obtain ⟨g, rfl, hp⟩ := id h
    exact .inr (.next (h.gpr _ _ _).adv)
  | addSubImm op wd rd rn imm sh =>
    obtain ⟨g, rfl, hp⟩ := id h
    refine .inr ?_
    cases op
    · exact .next (h.gprSp _ _ _).adv
    · exact .next ((h.gpr _ _ _).nz _).adv
    · exact .next (h.gprSp _ _ _).adv
    · exact .next ((h.gpr _ _ _).nz _).adv
  | addSubReg op wd rd rn rm s k =>
    obtain ⟨g, rfl, hp⟩ := id h
    refine .inr ?_
    cases op
    · exact .next (h.gpr _ _ _).adv
    · exact .next ((h.gpr _ _ _).nz _).adv
    · exact .next (h.gpr _ _ _).adv
    · exact .next ((h.gpr _ _ _).nz _).adv
  | addSubExt op wd rd rn rm e k =>
    obtain ⟨g, rfl, hp⟩ := id h
    refine .inr ?_
    cases op
    · exact .next (h.gprSp _ _ _).adv
    · exact .next ((h.gpr _ _ _).nz _).adv
    · exact .next (h.gprSp _ _ _).adv
    · exact .next ((h.gpr _ _ _).nz _).adv
  | logicImm op wd rd rn n immr imms =>
    obtain ⟨g, rfl, hp⟩ := id h
    refine .inr ?_
    unfold A64.execInstr
    dsimp only
    split
    · exact .fault _ h
    · cases op <;> first | exact .next (h.gprSp _ _ _).adv | exact .next ((h.gpr _ _ _).nz _).adv
  | logicReg op wd rd rn rm s k =>
    obtain ⟨g, rfl, hp⟩ := id h
    refine .inr ?_
    cases op <;> first | exact .next (h.gpr _ _ _).adv | exact .next ((h.gpr _ _ _).nz _).adv
  | bitfield op wd rd rn n immr imms =>
    obtain ⟨g, rfl, hp⟩ := id h
    refine .inr ?_
    unfold A64.execInstr
    dsimp only
    split
    · exact .fault _ h
    · split
      · exact .fault _ h
      · exact .next (h.gpr _ _ _).adv
  | bitOp op wd rd rn =>
    obtain ⟨g, rfl, hp⟩ := id h
    refine .inr ?_
    cases op <;> cases wd <;> first | exact .fault _ h | exact .next (h.gpr _ _ _).adv
  | bCond c imm =>
    obtain ⟨g, rfl, hp⟩ := id h
    refine .inr ?_
    unfold A64.execInstr
    dsimp only
    split
    · exact .next (h.pc _)
    · exact .next h.adv
  | cbz wd rt imm =>
    unfold A64.execInstr
    rw [h.reg]
    obtain ⟨g, rfl, hp⟩ := id h
    split
    · exact .inr (.next (h.pc _))
    · exact .inr (.next h.adv)
  | cbnz wd rt imm =>
    unfold A64.execInstr
    rw [h.reg]
    obtain ⟨g, rfl, hp⟩ := id h
    split
    · exact .inr (.next (h.pc _))
    · exact .inr (.next h.adv)
  | tbz rt b imm =>
    unfold A64.execInstr
    rw [h.reg]
    obtain ⟨g, rfl, hp⟩ := id h
    split
    · exact .inr (.next (h.pc _))
    · exact .inr (.next h.adv)
  | tbnz rt b imm =>
    unfold A64.execInstr
    rw [h.reg]
    obtain ⟨g, rfl, hp⟩ := id h
    split
    · exact .inr (.next (h.pc _))
    · exact .inr (.next h.adv)
  | b imm => obtain ⟨g, rfl, hp⟩ := id h; exact .inr (.next (h.pc _))
  | bl imm => obtain ⟨g, rfl, hp⟩ := id h; exact .inr (.next ((h.gpr _ _ _).pc _))
  | br rn => obtain ⟨g, rfl, hp⟩ := id h; exact .inr (.next (h.pc _))
  | blr rn => obtain ⟨g, rfl, hp⟩ := id h; exact .inr (.next ((h.gpr _ _ _).pc _))
  | ret rn => obtain ⟨g, rfl, hp⟩ := id h; exact .inr (.next (h.pc _))
  | condCmpReg s wd rn rm nz c => obtain ⟨g, rfl, hp⟩ := id h; exact .inr (.next (h.nz _).adv)
  | condCmpImm s wd rn imm nz c => obtain ⟨g, rfl, hp⟩ := id h; exact .inr (.next (h.nz _).adv)
  | prfm op m =>
    unfold A64.execInstr
    rw [addr_same h]
    cases A64.evalAddr a .x m false with
    | error e => exact .inr (.fault _ h)
    | ok p => exact .inr (.ask _ h)
  | ldar mw rt rn =>
    obtain ⟨g, rfl, hp⟩ := id h
    unfold A64.execInstr
    dsimp only
    split <;> rename_i h1
    · exact .inr (by rw [show (A64.State.readGprSp { a with mem := g } rn .x) = a.readGprSp rn .x from rfl, ite_eq_left h1]; exact .fault _ h)
    · rw [show (A64.State.readGprSp { a with mem := g } rn .x) = a.readGprSp rn .x from rfl, ite_eq_right h1]
      split
      · exact .inr (.fault _ h)
      · exact .inr (.ask _ h)
  | stlr mw rt rn =>
    obtain ⟨g, rfl, hp⟩ := id h
    unfold A64.execInstr
    dsimp only
    rw [show (A64.State.readGprSp { a with mem := g } rn .x) = a.readGprSp rn .x from rfl]
    split
    · exact .inr (.fault _ h)
    · split
      · exact .inr (.fault _ h)
      · exact .inr (.ask _ h)
  | ldaxr mw rt rn =>
    obtain ⟨g, rfl, hp⟩ := id h
    unfold A64.execInstr
    dsimp only
    rw [show (A64.State.readGprSp { a with mem := g } rn .x) = a.readGprSp rn .x from rfl]
    split
    · exact .inr (.fault _ h)
    · split
      · exact .inr (.fault _ h)
      · exact .inr (.ask _ h)
  | stlxr mw rs rt rn =>
    obtain ⟨g, rfl, hp⟩ := id h
    unfold A64.execInstr
    dsimp only
    rw [show (A64.State.readGprSp { a with mem := g } rn .x) = a.readGprSp rn .x from rfl]
    split
    · exact .inr (.fault _ h)
    · split
      · exact .inr (.unmodeled _ h)
      · split
        · exact .inr (.fault _ h)
        · exact .inr (.ask _ h)
  | lse op mw ord rs rt rn =>
    obtain ⟨g, rfl, hp⟩ := id h
    unfold A64.execInstr
    dsimp only
    rw [show (A64.State.readGprSp { a with mem := g } rn .x) = a.readGprSp rn .x from rfl]
    split
    · exact .inr (.fault _ h)
    · split
      · exact .inr (.fault _ h)
      · exact .inr (.ask _ h)
  | cas mw ord rs rt rn =>
    obtain ⟨g, rfl, hp⟩ := id h
    unfold A64.execInstr
    dsimp only
    rw [show (A64.State.readGprSp { a with mem := g } rn .x) = a.readGprSp rn .x from rfl]
    split
    · exact .inr (.fault _ h)
    · split
      · exact .inr (.fault _ h)
      · exact .inr (.ask _ h)
  | mrs rt sr =>
    obtain ⟨g, rfl, hp⟩ := id h
    cases sr <;> first | exact .inr (.next (h.gpr _ _ _).adv) | exact .inr (.ask _ h)
  | msr sr rt =>
    obtain ⟨g, rfl, hp⟩ := id h
    cases sr <;> first | exact .inr (.next (h.nz _).adv) | exact .inr (.ask _ h)
  | hint k =>
    cases k <;> first | exact .inr (.next h.adv) | exact .inr (.ask _ h)
  | svc i => exact .inr (.trap _ h)
  | hvc i => exact .inr (.trap _ h)
  | smc i => exact .inr (.trap _ h)
  | brk i => exact .inr (.trap _ h)
  | udf i => exact .inr (.fault _ h)
  | eret => exact .inr (.ask _ h)
  | clrex i => exact .inr (.ask _ h)
  | barrier k => exact .inr (.ask _ h)
  | pac k => exact .inr (.ask _ h)
  | msrImm x y z => exact .inr (.ask _ h)
  | cacheOp k x y z rt => obtain ⟨g, rfl, hp⟩ := id h; exact .inr (.ask _ h)
  | tlbOp x y z rt => obtain ⟨g, rfl, hp⟩ := id h; exact .inr (.ask _ h)
  | _ => obtain ⟨g, rfl, hp⟩ := id h; exact .inr (.next (h.gpr _ _ _).adv)

theorem quad_read (h : Cut E D a a') (x : BitVec 64) :
    (A64.readQuad a x = none ∧ Near E x) ∨ A64.readQuad a x = A64.readQuad a' x := by
  unfold A64.readQuad
  rcases h.read .x x with ⟨⟨h1, _⟩, h2⟩ | ⟨h1, _⟩
  · rw [h1]; exact .inl ⟨rfl, h2⟩
  · rcases h.read .x (x + 8#64) with ⟨⟨h3, _⟩, _⟩ | ⟨h3, _⟩
    · by_cases hd : ∃ j : Nat, j < 8 ∧ E (x + 8#64 + BitVec.ofNat 64 j)
      · obtain ⟨j, hj, hd⟩ := hd
        rw [h3]
        refine .inl ⟨by cases A64.readMem a .x x <;> rfl, 8 + j, by omega, ?_⟩
        rw [show x + 8#64 = x + BitVec.ofNat 64 8 from rfl, X64Leaf.ofNat_add_sub] at hd
        exact hd
      · rw [h1, (reads_same (s := a) (t := a') (mw := .x) fun j hj => h.same fun he => hd ⟨j, hj, he⟩).1]
        exact .inr rfl
    · rw [h1, h3]; exact .inr rfl

theorem loads_same : ∀ (rs : List A64.Reg) {a a' : State} (x : BitVec 64), Cut E D a a' →
    (∃ y, A64.loadQuads a x rs = .error y ∧ Near E y) ∨
      (∃ y, A64.loadQuads a x rs = .error y ∧ A64.loadQuads a' x rs = .error y) ∨
      ∃ b b', A64.loadQuads a x rs = .ok b ∧ A64.loadQuads a' x rs = .ok b' ∧ Cut E D b b'
  | [], _, _, _, h => .inr (.inr ⟨_, _, rfl, rfl, h⟩)
  | r :: rs, a, a', x, h => by
    unfold A64.loadQuads
    rcases quad_read h x with ⟨h1, h2⟩ | h1
    · rw [h1]; exact .inl ⟨_, rfl, h2⟩
    · rw [← h1]
      cases A64.readQuad a x with
      | none => exact .inr (.inl ⟨_, rfl, rfl⟩)
      | some v => exact loads_same rs _ (h.setV r v)

theorem word_write (h : Cut E D a a') (x v : BitVec 64) :
    (A64.writeWord a x v = none ∧ ∃ j : Nat, j < 8 ∧ E (x + BitVec.ofNat 64 j)) ∨ (A64.writeWord a x v = none ∧ A64.writeWord a' x v = none) ∨
      ∃ b b', A64.writeWord a x v = some b ∧ A64.writeWord a' x v = some b' ∧ Cut E D b b' := by
  unfold A64.writeWord
  by_cases hd : ∃ j : Nat, j < 8 ∧ E (x + BitVec.ofNat 64 j)
  · obtain ⟨j, hj, hd⟩ := hd
    rw [mapped_none hj (h.gone hd)]
    exact .inl ⟨rfl, j, hj, hd⟩
  · have h1 : ∀ j : Nat, j < 8 → ¬ E (x + BitVec.ofNat 64 j) := fun j hj he => hd ⟨j, hj, he⟩
    rw [← mapped_same (s := a) (t := a') fun j hj => h.same (h1 j hj)]
    cases A64.checkMapped a x 8 with
    | false => exact .inr (.inl ⟨rfl, rfl⟩)
    | true => exact .inr (.inr ⟨_, _, rfl, rfl, h.mem .x x v h1⟩)

theorem quad_write (h : Cut E D a a') (x : BitVec 64) (v : BitVec 128) :
    (A64.writeQuad a x v = none ∧ Near E x) ∨ (A64.writeQuad a x v = none ∧ A64.writeQuad a' x v = none) ∨
      ∃ b b', A64.writeQuad a x v = some b ∧ A64.writeQuad a' x v = some b' ∧ Cut E D b b' := by
  unfold A64.writeQuad
  rcases word_write h x (v.setWidth 64) with ⟨h1, j, hj, h2⟩ | ⟨h1, h2⟩ | ⟨b, b', h1, h2, h3⟩
  · rw [h1]; exact .inl ⟨rfl, j, by omega, h2⟩
  · rw [h1, h2]; exact .inr (.inl ⟨rfl, rfl⟩)
  · rw [h1, h2]
    dsimp only
    rcases word_write h3 (x + 8#64) (v.extractLsb' 64 64) with ⟨h1, j, hj, h2⟩ | h4 | h4
    · refine .inl ⟨h1, 8 + j, by omega, ?_⟩
      rw [show x + 8#64 = x + BitVec.ofNat 64 8 from rfl, X64Leaf.ofNat_add_sub] at h2
      exact h2
    · exact .inr (.inl h4)
    · exact .inr (.inr h4)

theorem stores_same : ∀ (rs : List A64.Reg) {a a' : State} (x : BitVec 64), Cut E D a a' →
    (∃ y, A64.storeQuads a x rs = .error y ∧ Near E y) ∨
      (∃ y, A64.storeQuads a x rs = .error y ∧ A64.storeQuads a' x rs = .error y) ∨
      ∃ b b', A64.storeQuads a x rs = .ok b ∧ A64.storeQuads a' x rs = .ok b' ∧ Cut E D b b'
  | [], _, _, _, h => .inr (.inr ⟨_, _, rfl, rfl, h⟩)
  | r :: rs, a, a', x, h => by
    unfold A64.storeQuads
    have e : a'.getV r = a.getV r := by obtain ⟨g, rfl, _⟩ := h; rfl
    rw [e]
    rcases quad_write h x (a.getV r) with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨b, b', h1, h2, h3⟩
    · rw [h1]; exact .inl ⟨_, rfl, h2⟩
    · rw [h1, h2]; exact .inr (.inl ⟨_, rfl, rfl⟩)
    · rw [h1, h2]; exact stores_same rs _ h3

theorem quads_same (h : Cut E D a a') (q : A64.QuadInstr) : Lost E a (A64.execQuad a q) ∨ StepSame E D (A64.execQuad a q) (A64.execQuad a' q) := by
  unfold A64.execQuad
  dsimp only
  have e : a'.readGprSp q.base .x = a.readGprSp q.base .x := by obtain ⟨g, rfl, _⟩ := h; rfl
  rw [e]
  generalize (if q.post then a.readGprSp q.base .x else a.readGprSp q.base .x + q.off) = start
  split
  · exact .inr (.fault _ h)
  · cases q.store with
    | true =>
      rcases stores_same q.regs start h with ⟨y, h1, h2⟩ | ⟨y, h1, h2⟩ | ⟨b, b', h1, h2, h3⟩
      · rw [ite_eq_left rfl, h1]; exact .inl ⟨_, rfl, h2⟩
      · rw [ite_eq_left rfl, ite_eq_left rfl, h1, h2]; exact .inr (.fault _ h)
      · rw [ite_eq_left rfl, ite_eq_left rfl, h1, h2]; exact .inr (.next (h3.wb _).adv)
    | false =>
      rcases loads_same q.regs start h with ⟨y, h1, h2⟩ | ⟨y, h1, h2⟩ | ⟨b, b', h1, h2, h3⟩
      · rw [ite_eq_right Bool.false_ne_true, h1]; exact .inl ⟨_, rfl, h2⟩
      · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, h1, h2]; exact .inr (.fault _ h)
      · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true, h1, h2]; exact .inr (.next (h3.wb _).adv)

theorem vec_same (h : Cut E D a a') (v : A64.VecInstr) : Cut E D (A64.execVec a v) (A64.execVec a' v) := by
  obtain ⟨g, rfl, hp⟩ := id h
  cases v <;> first | exact h.setV _ _ | exact h.gpr _ _ _

theorem step_same (h : Cut E D a a') : Lost E a (A64.step a) ∨ StepSame E D (A64.step a) (A64.step a') := by
  have e : a'.pc = a.pc := by obtain ⟨g, rfl, _⟩ := h; rfl
  unfold A64.step
  rw [e]
  split
  · exact .inr (.fault _ h)
  by_cases hd : ∃ j : Nat, j < 4 ∧ E (a.pc + BitVec.ofNat 64 j)
  · obtain ⟨j, hj, hd⟩ := hd
    rw [u32_none hj (h.gone hd)]
    exact .inl ⟨_, rfl, j, by omega, hd⟩
  · rw [← u32_same (s := a) (t := a') fun j hj => h.same fun he => hd ⟨j, hj, he⟩]
    cases a.readU32 a.pc with
    | none => exact .inr (.fault _ h)
    | some w =>
      dsimp only
      cases A64.decode w with
      | some i => exact instr_same h w i
      | none =>
        dsimp only
        cases A64.decodeVec w with
        | some v => exact .inr (.next (vec_same h v).adv)
        | none =>
          dsimp only
          cases A64.decodeQuad w with
          | some q => exact quads_same h q
          | none => exact .inr (.unmodeled _ h)

end Same

inductive Path : Nat → State → State → Prop
  | here (a : State) : Path 0 a a
  | more {n : Nat} {a b c : State} : A64.step a = .next b → Path n b c → Path (n + 1) a c

theorem Path.snoc {n : Nat} {a b c : State} (h : Path n a b) (k : A64.step b = .next c) : Path (n + 1) a c := by
  induction h with
  | here => exact .more k (.here _)
  | more h1 _ ih => exact .more h1 (ih k)

def Falls (E D : BitVec 64 → Prop) (a : State) : Prop :=
  (∃ y, D y) ∧ ∃ n b x, Path n a b ∧ A64.step b = .fault (.memUnmapped x) b ∧ Near E x

section Runs

variable {E D : BitVec 64 → Prop}

theorem Cut.eq {a a' : State} (h : Cut E D a a') (hD : ¬ ∃ y, D y) : a = a' := by
  obtain ⟨g', rfl, h⟩ := h
  have hg : a.mem = g' := funext fun x => h.same x fun hx => hD ⟨x, hx⟩
  rw [← hg]

theorem Cut.falls {a a' : State} (h : Cut E D a a') {x : BitVec 64} (hs : A64.step a = .fault (.memUnmapped x) a)
    (hn : Near E x) (hk : A64.step a' ≠ .fault (.memUnmapped x) a') : Falls E D a := by
  by_cases hD : ∃ y, D y
  · exact ⟨hD, 0, a, x, .here _, hs, hn⟩
  · rw [h.eq hD] at hs
    exact absurd hs hk

theorem Falls.pre {a b : State} (h : A64.step a = .next b) (k : Falls E D b) : Falls E D a := by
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

theorem Cut.step {a a' b' : State} (h : Cut E D a a') (k : A64.step a' = .next b') :
    Falls E D a ∨ ∃ b, A64.step a = .next b ∧ Cut E D b b' := by
  rcases step_same h with ⟨x, h1, h2⟩ | h1
  · exact .inl (h.falls h1 h2 (by rw [k]; exact fun e => by cases e))
  · rw [k] at h1
    revert h1
    generalize A64.step a = r
    intro h1
    cases h1 with
    | next e => exact .inr ⟨_, rfl, e⟩

theorem Cut.brk {a a' b' : State} {i : BitVec 16} (h : Cut E D a a') (k : A64.step a' = .trap (.brk i) b') :
    Falls E D a ∨ ∃ b, A64.step a = .trap (.brk i) b ∧ Cut E D b b' := by
  rcases step_same h with ⟨x, h1, h2⟩ | h1
  · exact .inl (h.falls h1 h2 (by rw [k]; exact fun e => by cases e))
  · rw [k] at h1
    revert h1
    generalize A64.step a = r
    intro h1
    cases h1 with
    | trap _ e => exact .inr ⟨_, rfl, e⟩

theorem Cut.udf {a a' b' : State} {i : BitVec 16} (h : Cut E D a a') (k : A64.step a' = .fault (.udf i) b') :
    Falls E D a ∨ ∃ b, A64.step a = .fault (.udf i) b ∧ Cut E D b b' := by
  rcases step_same h with ⟨x, h1, h2⟩ | h1
  · exact .inl (h.falls h1 h2 (by rw [k]; exact fun e => by cases e))
  · rw [k] at h1
    revert h1
    generalize A64.step a = r
    intro h1
    cases h1 with
    | fault _ e => exact .inr ⟨_, rfl, e⟩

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

theorem endless_of_paths {a : State} (h : ∀ n, ∃ b, Path n a b) : ∃ f : Nat → State, f 0 = a ∧ ∀ n, A64.step (f n) = .next (f (n + 1)) := by
  refine ⟨fun n => (h n).choose, ?_, fun n => ?_⟩
  · have h1 : ∀ b, Path 0 a b → b = a := by intro b k; cases k; rfl
    exact h1 _ (h 0).choose_spec
  · have h1 := (h n).choose_spec
    have h2 := (h (n + 1)).choose_spec
    have h3 : ∀ {m : Nat} {x y : State}, Path (m + 1) x y → ∃ z, Path m x z ∧ A64.step z = .next y := by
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
    (hf : ∀ n, A64.step (f n) = .next (f (n + 1))) :
    Falls E D a ∨ ∃ f : Nat → State, f 0 = a ∧ ∀ n, A64.step (f n) = .next (f (n + 1)) := by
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

end Leaf.A

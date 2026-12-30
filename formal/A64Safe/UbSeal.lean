import A64Safe.UbHeap
import A64Safe.UbNest

set_option autoImplicit false

namespace A64Safe.Ub

open A64 A64Run

abbrev T : AV := top

def fld (w : BitVec 32) (lo n : Nat) : Nat := (w.extractLsb' lo n).toNat

def convW (w : BitVec 32) : Bool :=
  let op := fld w 12 5
  let misc := op == 26 || op == 27 || op == 28
  (fld w 24 7 == 0x1e && fld w 21 1 == 1 && fld w 10 6 == 0 && (fld w 17 2 == 0 || fld w 16 3 == 6 && fld w 19 2 == 3)) ||
    (fld w 24 7 == 0x1e && fld w 21 1 == 0 && fld w 17 2 == 0) ||
    (fld w 24 5 == 0x1e && fld w 30 2 == 1 && (fld w 17 5 == 16 || fld w 17 6 == 60) && fld w 10 2 == 2 && misc) ||
    (fld w 24 5 == 0x0e && fld w 31 1 == 0 && (fld w 17 5 == 16 || fld w 17 6 == 60) && fld w 10 2 == 2 && misc) ||
    (fld w 23 6 == 0x3e && fld w 30 2 == 1 && fld w 10 6 == 63) || (fld w 23 6 == 0x1e && fld w 31 1 == 0 && fld w 10 6 == 63) ||
    fld w 24 8 == 0x65

def convAny (w : BitVec 32) : Bool :=
  match decode w, decodeDM w, decodeV w with
  | none, none, some (.ldq ..) => false
  | none, none, _ => convW w
  | _, _, _ => false

def isConv (s : State) : Bool :=
  match s.readU32 s.pc with
  | some w => convAny w
  | none => false

structure Kinds where
  falls : Bool := false
  stack : Nat := 0
  align : Nat := 0
  store : Option (List (Root × Int × Int)) := none
  conv : Bool := false
  live : Option (Nat × List Nat × List (Root × Int × Int) × Bool) := none
  deriving Repr, Inhabited

def slotConv : Slot → Bool
  | .word w => convAny w
  | _ => false

def kindChk (c : Cfg) (K : Kinds) (i : Nat) (A : St) : Bool :=
  (K.stack == 0 || stackChk K.stack A) && (K.align == 0 || alignChk c K.align i A) &&
    (match K.store with | none => true | some os => storeChk c os i A) && (match K.live with | none => true | some (D, L, os, p) => aliveChk c D L os p i A) && (!K.conv || (match c.code[i]? with | some sl => !slotConv sl | none => false))

theorem kind_stack {c : Cfg} {K : Kinds} {i : Nat} {A : St} (h : kindChk c K i A = true) (hs : K.stack ≠ 0) : stackChk K.stack A = true := by
  unfold kindChk at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.resolve_left hs

theorem kind_align {c : Cfg} {K : Kinds} {i : Nat} {A : St} (h : kindChk c K i A = true) (hs : K.align ≠ 0) : alignChk c K.align i A = true := by
  unfold kindChk at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  exact h.1.1.1.2.resolve_left hs

theorem kind_store {c : Cfg} {K : Kinds} {i : Nat} {A : St} {os : List (Root × Int × Int)} (h : kindChk c K i A = true) (hs : K.store = some os) : storeChk c os i A = true := by
  unfold kindChk at h
  simp only [Bool.and_eq_true] at h
  have := h.1.1.2
  rw [hs] at this
  exact this

theorem kind_live {c : Cfg} {K : Kinds} {i : Nat} {A : St} {D : Nat} {L : List Nat} {os : List (Root × Int × Int)} {p : Bool} (h : kindChk c K i A = true) (hs : K.live = some (D, L, os, p)) : aliveChk c D L os p i A = true := by
  unfold kindChk at h
  simp only [Bool.and_eq_true] at h
  have := h.1.2
  rw [hs] at this
  exact this

def heapChk (c : Cfg) (ms : List (Nat × Maker)) (os : List (Root × Int × Int)) (i : Nat) (A : St) (a : HA) : Bool := heapOk c ms i A a && readChk c os i A a

theorem heap_chk {c : Cfg} {ms : List (Nat × Maker)} {os : List (Root × Int × Int)} (i : Nat) (A : St) (a : HA) (h : heapChk c ms os i A a = true) : heapOk c ms i A a = true ∧ readChk c os i A a = true :=
  Bool.and_eq_true _ _ ▸ h

def heapOne (c : Cfg) (r : Nat) (ms : List (Nat × Maker)) (os : List (Root × Int × Int)) (fuel : Nat) (p : Nat × Nat) : Bool :=
  checkG (bounded c r p.1 p.2) (([], none) : HA) [] (heapChk (bounded c r p.1 p.2) ms os) (nextAH (bounded c r p.1 p.2) ms) (fun a b => a == b) fuel

theorem heap_split {c : Cfg} {r : Nat} {ms : List (Nat × Maker)} {os : List (Root × Int × Int)} {fuel : Nat} {ps : List (Nat × Nat)} (h0 : covers 0 ps = true) (h1 : allOf (heapOne c r ms os fuel) ps = true)
    (hms : ms.all (fun q => decide (q.1 < 4294967296) && isCall (c.code[q.1]?.getD (.tail 0))) = true) {W : World} (h : Starts c W) {t : State} {g : Hp} (hg : GoesG c W Hp.all (nextH W.base ms) t g) :
    ∀ x, x ∈ touches t → x.st = false → Apart W c os x ∨ ∀ j, j < x.len → g.wr (x.a + BitVec.ofNat 64 j) = true := by
  obtain ⟨p, a1, a2⟩ := covers_ok h0 (Nat.zero_le _) (Nat.mod_lt (gpr W.s0 r).toNat (by decide))
  have k := List.all_eq_true.mp h1 p a1
  have hg' : GoesG (bounded c r p.1 p.2) W Hp.all (nextH W.base ms) t g := by
    clear h h0 h1 k a1 a2
    induction hg with
    | start => exact .start
    | move _ hm ih => exact .move ih (moves_with hm rfl rfl rfl rfl rfl rfl rfl)
  exact heap_read (c := bounded c r p.1 p.2) k heap_chk hms (h.bounded a2) hg'

theorem slot_conv {W : World} {i : Nat} {sl : Slot} {s : State} (hat : SlotAt W.img W.callee W.data (pcOf W.base i) sl) (hp : s.pc = pcOf W.base i)
    (him : ∀ a b, W.img a = some b → s.mem a = some b) (h : isConv s = true) : slotConv sl = true := by
  have rd {w : BitVec 32} (h : wordAt W.img (pcOf W.base i) = some w) : s.readU32 s.pc = some w := by rw [hp]; exact word_loaded h him
  have no {w : BitVec 32} (h1 : wordAt W.img (pcOf W.base i) = some w) (h2 : convAny w = false) : False := by
    unfold isConv at h
    rw [rd h1] at h
    simp only [h2] at h
    cases h
  have nd {w : BitVec 32} {j : Instr} (h : decode w = some j) : convAny w = false := by unfold convAny; rw [h]
  have nm {w : BitVec 32} {j : DM} (h : decode w = none) (h1 : decodeDM w = some j) : convAny w = false := by unfold convAny; rw [h, h1]
  cases sl with
  | word w =>
    unfold isConv at h
    rw [rd hat] at h
    exact h
  | call k => obtain ⟨w, imm, h1, h2, _⟩ := hat; exact (no h1 (nd h2)).elim
  | tail k => obtain ⟨w, imm, h1, h2, _⟩ := hat; exact (no h1 (nd h2)).elim
  | page r k => obtain ⟨w, imm, h1, h2, _⟩ := hat; exact (no h1 (nd h2)).elim
  | adrAt r k => obtain ⟨w, imm, h1, h2, _⟩ := hat; exact (no h1 (nd h2)).elim
  | tls hi r rn k => obtain ⟨w, imm, h1, h2⟩ := hat; exact (no h1 (nd h2)).elim
  | addLo r rn k => obtain ⟨w, imm, h1, h2, _⟩ := hat; exact (no h1 (nd h2)).elim
  | tabLo r rn k mw rel ents => obtain ⟨⟨w, imm, h1, h2, _⟩, _⟩ := hat; exact (no h1 (nd h2)).elim
  | gotLo rt rn g k => obtain ⟨w, imm, h1, h2, _⟩ := hat; exact (no h1 (nd h2)).elim
  | loadD rt rn k => obtain ⟨w, imm, h1, h2, h3, _⟩ := hat; exact (no h1 (nm h2 h3)).elim
  | loadQ rt rn k => obtain ⟨w, imm, h1, h2, h3, h4, _⟩ := hat; exact (no h1 (by unfold convAny; rw [h2, h3, h4])).elim
  | memLo op rt rn k =>
    cases op with
    | ldr mw sg wd =>
      cases sg with
      | false => obtain ⟨_, w, imm, h1, h2, _⟩ := hat; exact (no h1 (nd h2)).elim
      | true => obtain ⟨w, imm, h1, h2, _⟩ := hat; exact (no h1 (nd h2)).elim
    | str mw wd => obtain ⟨_, w, imm, h1, h2, _⟩ := hat; exact (no h1 (nd h2)).elim
    | fldr => obtain ⟨w, imm, h1, h2, h3, _⟩ := hat; exact (no h1 (nm h2 h3)).elim
    | fstr => obtain ⟨w, imm, h1, h2, h3, _⟩ := hat; exact (no h1 (nm h2 h3)).elim
  | litAt op rt k =>
    match op, hat with
    | .ldr .w false .w, ⟨w, imm, h1, h2, _⟩ => exact (no h1 (nd h2)).elim
    | .ldr .x false .x, ⟨w, imm, h1, h2, _⟩ => exact (no h1 (nd h2)).elim
    | .ldr .w true .x, ⟨w, imm, h1, h2, _⟩ => exact (no h1 (nd h2)).elim

theorem no_conv {c : Cfg} {K : Kinds} {inv : List (Nat × St)} {fuel : Nat} (hc : check c inv (kindChk c K) fuel = true) (hK : K.conv = true) {W : World} (h : Starts c W) {t : State}
    (hg : Goes c W t) : isConv t = false := by
  obtain ⟨i, A, f, l, h1, h2, h3, h4, _⟩ := walk_sound hc h hg
  have hs := List.getElem?_eq_getElem (next_len h4)
  unfold kindChk at h3
  rw [hs, hK] at h3
  simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h3
  cases hq : isConv t with
  | false => rfl
  | true =>
    have := slot_conv (h.placed _ _ hs) h1 (goes_img h hg) hq
    rw [this] at h3
    cases h3.2

end A64Safe.Ub

import A64Safe.OutHit
import A64Run.OutStep

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Mach

open A64 A64Run

def poke (R lo w v : Nat) : Nat := R ^^^ (((R >>> lo % 2 ^ w) ^^^ (v % 2 ^ w)) <<< lo)

theorem poke_bit (R lo w v k : Nat) : (poke R lo w v).testBit k = if lo ≤ k ∧ k < lo + w then v.testBit (k - lo) else R.testBit k := by
  unfold poke
  rw [Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : lo ≤ k
  · by_cases h2 : k < lo + w
    · have h3 : k - lo < w := by omega
      have h4 : lo + (k - lo) = k := by omega
      simp [h, h2, h3, h4]
    · have h3 : ¬ k - lo < w := by omega
      simp [h, h2, h3]
  · simp [h]

theorem cut_poke (R lo w v at_ n : Nat) (h : at_ + n ≤ lo ∨ lo + w ≤ at_) : BitVec.ofNat n (poke R lo w v >>> at_) = BitVec.ofNat n (R >>> at_) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, Nat.testBit_shiftRight, poke_bit, ite_eq_right]
  omega

theorem cut_poked (R lo w v : Nat) : BitVec.ofNat w (poke R lo w v >>> lo) = BitVec.ofNat w v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, poke_bit, ite_eq_left (by omega)]
  congr 2
  omega

structure Part where
  start : Nat
  size : Nat
  img : Nat

def Part.byte (p : Part) (a : Nat) : BitVec 8 := BitVec.ofNat 8 (p.img >>> (8 * (a - p.start)))

def look : List Part → Nat → Option (BitVec 8)
  | [], _ => none
  | p :: t, a => bif Nat.ble p.start a && Nat.blt a (p.start + p.size) then some (p.byte a) else look t a

def off (p : Part) (a n : Nat) : Bool := Nat.ble (a + n) p.start || Nat.ble (p.start + p.size) a

def hard {α : Type} (n : Nat) (k : Nat → α) : α := Nat.rec (k Nat.zero) (fun m _ => k (Nat.succ m)) n

theorem hard_eq {α : Type} (n : Nat) (k : Nat → α) : hard n k = k n := by cases n <;> rfl

def put : List Part → Nat → Nat → Nat → Option (List Part)
  | [], _, _, _ => none
  | p :: t, a, n, v =>
    bif Nat.ble p.start a && Nat.ble (a + n) (p.start + p.size) then
      hard (poke p.img (8 * (a - p.start)) (8 * n) v) fun i => some (⟨p.start, p.size, i⟩ :: t)
    else bif off p a n then (match put t a n v with | some t => some (p :: t) | none => none) else none

theorem look_put (t : List Part) : ∀ (a n v : Nat) (t' : List Part), put t a n v = some t' → n ≤ 8 → ∀ x,
    look t' x = if a ≤ x ∧ x < a + n then some (byteOf (BitVec.ofNat 64 v) (x - a)) else look t x := by
  induction t with
  | nil => intro a n v t' h; cases h
  | cons p t ih =>
    intro a n v t' h hn x
    unfold put at h
    cases hc : (Nat.ble p.start a && Nat.ble (a + n) (p.start + p.size)) with
    | true =>
      rw [hc, Bool.cond_true, hard_eq] at h
      cases h
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hc
      by_cases hx : a ≤ x ∧ x < a + n
      · rw [ite_eq_left hx]
        have h1 : (Nat.ble p.start x && Nat.blt x (p.start + p.size)) = true := by
          rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq]; omega
        unfold look
        dsimp only
        rw [h1, Bool.cond_true]
        congr 1
        unfold Part.byte
        dsimp only
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [getLsbD_byteOf _ _ i hi, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, Nat.testBit_shiftRight, poke_bit, ite_eq_left (by omega)]
        have h2 : 8 * (x - a) + i < 64 := by omega
        simp only [hi, h2, decide_true, Bool.true_and]
        congr 1
        omega
      · rw [ite_eq_right hx]
        unfold look
        dsimp only
        cases h1 : (Nat.ble p.start x && Nat.blt x (p.start + p.size)) with
        | true =>
          rw [Bool.cond_true, Bool.cond_true]
          rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h1
          congr 1
          have h3 : p.start ≤ x := h1.1
          exact cut_poke _ _ _ _ _ _ (by dsimp only; omega)
        | false => rfl
    | false =>
      rw [hc, Bool.cond_false] at h
      cases ho : off p a n with
      | false => rw [ho, Bool.cond_false] at h; cases h
      | true =>
        rw [ho, Bool.cond_true] at h
        split at h
        · rename_i t1 ht
          cases h
          have h2 := ih a n v t1 ht hn x
          unfold off at ho
          rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at ho
          unfold look
          cases h1 : (Nat.ble p.start x && Nat.blt x (p.start + p.size)) with
          | true =>
            rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h1
            rw [Bool.cond_true, Bool.cond_true, ite_eq_right (by omega)]
          | false => rw [Bool.cond_false, Bool.cond_false]; exact h2
        · cases h

structure C where
  pc : Nat
  sp : Nat
  r : Nat
  v : Nat
  f : Nat
  m : List Part

def memOf (K : Part) (m : List Part) : Mem := fun a => look (K :: m) a.toNat

def abs (K : Part) (q : Unsaid) (c : C) : State where
  gprs := fun i => BitVec.ofNat 64 (c.r >>> (64 * i.val))
  sp := BitVec.ofNat 64 c.sp
  pc := BitVec.ofNat 64 c.pc
  nzcv := Nzcv.ofBitVec (BitVec.ofNat 4 c.f)
  mem := memOf K c.m
  sysregs := fun _ => 0#64
  vregs := fun i => BitVec.ofNat 128 (c.v >>> (128 * i.val))
  unsaid := q

abbrev Write := BitVec 64 × Nat × BitVec 64

def store (m : Mem) (l : List Write) : Mem := l.foldl (fun m w => wr m w.1 w.2.1 w.2.2) m

def putMany (K : Part) : List Part → List Write → Option (List Part)
  | m, [] => some m
  | m, (a, n, v) :: l =>
    hard a.toNat fun a => bif Nat.ble n 8 && off K a n && Nat.ble (a + n) (2 ^ 64) then
      (match put m a n v.toNat with | some m => putMany K m l | none => none) else none

theorem wr_look {K : Part} {m m' : List Part} {a v : BitVec 64} {n : Nat} (h : put m a.toNat n v.toNat = some m') (hn : n ≤ 8)
    (hk : off K a.toNat n = true) (ht : a.toNat + n ≤ 2 ^ 64) : memOf K m' = wr (memOf K m) a n v := by
  funext x
  have h1 := look_put m _ _ _ _ h hn x.toNat
  have h2 : (x - a).toNat < n ↔ a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n := by
    have := a.isLt; have := x.isLt
    rw [BitVec.toNat_sub]
    omega
  unfold off at hk
  rw [Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq] at hk
  unfold memOf wr look
  by_cases hc : (x - a).toNat < n
  · have h3 := h2.1 hc
    have h4 : (Nat.ble K.start x.toNat && Nat.blt x.toNat (K.start + K.size)) = false := by
      rw [Bool.eq_false_iff]
      intro h5
      rw [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h5
      omega
    rw [h4, Bool.cond_false, h1, ite_eq_left h3, ite_eq_left hc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    congr 2
    have := a.isLt; have := x.isLt
    rw [BitVec.toNat_sub]
    omega
  · rw [ite_eq_right hc, h1, ite_eq_right (fun h => hc (h2.2 h))]

theorem putMany_ok {K : Part} (l : List Write) : ∀ {m m' : List Part}, putMany K m l = some m' → memOf K m' = store (memOf K m) l := by
  induction l with
  | nil => intro m m' h; cases h; rfl
  | cons w l ih =>
    obtain ⟨a, n, v⟩ := w
    intro m m' h
    unfold putMany at h
    rw [hard_eq] at h
    cases hc : (Nat.ble n 8 && off K a.toNat n && Nat.ble (a.toNat + n) (2 ^ 64)) with
    | false => rw [hc, Bool.cond_false] at h; cases h
    | true =>
      rw [hc, Bool.cond_true] at h
      rw [Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hc
      split at h
      · rename_i m1 h1
        rw [ih h, wr_look h1 hc.1.1 hc.1.2 hc.2]
        rfl
      · cases h

structure Frame (s t : State) (W : List Write) (xs vs : List Nat) : Prop where
  mem : t.mem = store s.mem W
  sys : t.sysregs = s.sysregs
  say : t.unsaid = s.unsaid
  gprs : ∀ i : Fin 31, i.val ∉ xs → t.gprs i = s.gprs i
  vregs : ∀ i : Fin 32, i.val ∉ vs → t.vregs i = s.vregs i

variable {s t u : State} {W : List Write} {xs vs : List Nat}

theorem Frame.refl (s : State) (xs vs : List Nat) : Frame s s [] xs vs := ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Frame.adv (h : Frame s t W xs vs) : Frame s (advance t) W xs vs := ⟨h.mem, h.sys, h.say, h.gprs, h.vregs⟩

theorem Frame.setPc (h : Frame s t W xs vs) (p : BitVec 64) : Frame s (t.setPc p) W xs vs := ⟨h.mem, h.sys, h.say, h.gprs, h.vregs⟩

theorem Frame.flags (h : Frame s t W xs vs) (f : Nzcv) : Frame s (t.setNzcv f) W xs vs := ⟨h.mem, h.sys, h.say, h.gprs, h.vregs⟩

theorem Frame.gpr (h : Frame s t W xs vs) (r : Reg) (w : Width) (v : BitVec 64) (hr : r.toNat ∈ xs) : Frame s (t.writeGpr r w v) W xs vs := by
  unfold State.writeGpr
  split
  · refine ⟨h.mem, h.sys, h.say, fun i hi => ?_, h.vregs⟩
    show (if i.val = r.toNat then _ else _) = _
    rw [ite_eq_right (show ¬ i.val = r.toNat from fun e => hi (by rw [e]; exact hr))]
    exact h.gprs i hi
  · exact h

theorem Frame.gprSp (h : Frame s t W xs vs) (r : Reg) (w : Width) (v : BitVec 64) (hr : r.toNat ∈ xs) : Frame s (t.writeGprSp r w v) W xs vs := by
  unfold State.writeGprSp
  dsimp only
  split
  · refine ⟨h.mem, h.sys, h.say, fun i hi => ?_, h.vregs⟩
    show (if i.val = r.toNat then _ else _) = _
    rw [ite_eq_right (show ¬ i.val = r.toNat from fun e => hi (by rw [e]; exact hr))]
    exact h.gprs i hi
  · exact ⟨h.mem, h.sys, h.say, h.gprs, h.vregs⟩

theorem Frame.wb (h : Frame s t W xs vs) (b : Option (Reg × BitVec 64)) (hb : ∀ r v, b = some (r, v) → r.toNat ∈ xs) : Frame s (applyWb t b) W xs vs := by
  cases b with
  | none => exact h
  | some p => exact h.gprSp p.1 .x p.2 (hb p.1 p.2 rfl)

theorem writeMem_eta (t : State) (mw : MemWidth) (a v : BitVec 64) : writeMem t mw a v = { t with mem := (writeMem t mw a v).mem } := by
  cases mw <;> simp only [writeMem, State.writeU8, State.writeU16, State.writeU32, State.writeU64, State.writeByte]

theorem Frame.write (h : Frame s t W xs vs) (mw : MemWidth) (a v : BitVec 64) : Frame s (writeMem t mw a v) (W ++ [(a, mw.bytes, v)]) xs vs := by
  have h1 := writeMem_all t mw a v
  rw [writeMem_eta]
  refine ⟨?_, h.sys, h.say, h.gprs, h.vregs⟩
  show (writeMem t mw a v).mem = _
  rw [h1, h.mem]
  unfold store
  rw [List.foldl_append]
  rfl

theorem Frame.vreg (h : Frame s t W xs vs) (r : Reg) (v : BitVec 128) (hr : r.toNat ∈ vs) :
    Frame s { t with vregs := fun i => if i.val = r.toNat then v else t.vregs i } W xs vs := by
  refine ⟨h.mem, h.sys, h.say, h.gprs, fun i hi => ?_⟩
  show (if i.val = r.toNat then _ else _) = _
  rw [ite_eq_right (show ¬ i.val = r.toNat from fun e => hi (by rw [e]; exact hr))]
  exact h.vregs i hi

end A64Safe.Mach

import A64Safe.UbVal
import A64Run.MemS
import A64Run.MemP

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Ub

open A64 A64Run

structure Cell where
  off : Int
  mw : MemWidth
  v : AV
  deriving DecidableEq, Repr, Inhabited

def ones (w : Width) : AV := lit ((2 ^ w.bits - 1 : Nat) : Int)

theorem ones_ok {R : Roots} (hR : R .num = 0) (w : Width) : (ones w).Has R (zx w (BitVec.allOnes w.bits)) := by
  have h := has_nat hR (zx w (BitVec.allOnes w.bits))
  rw [zx_toNat, BitVec.toNat_allOnes] at h
  exact h

theorem ones_only {R : Roots} (hR : R .num = 0) {w : Width} {y : BitVec w.bits} (h : (ones w).Has R (zx w y)) : y = BitVec.allOnes w.bits := by
  obtain ⟨o, h1, h2, _, h4⟩ := h
  rw [show (ones w).root = .num from rfl, hR, zx_toNat] at h4
  have h1 : ((2 ^ w.bits - 1 : Nat) : Int) ≤ o := h1
  have h2 : o ≤ ((2 ^ w.bits - 1 : Nat) : Int) := h2
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_allOnes]
  have := y.isLt
  have hp : 1 ≤ 2 ^ w.bits ∧ 2 ^ w.bits ≤ 18446744073709551616 := by cases w <;> decide
  clear hR
  generalize 2 ^ w.bits = P at *
  omega

structure Cmp where
  w : Width
  log : Bool
  a : AV
  b : AV
  ra : Option Nat := none
  rb : Option Nat := none
  ca : Option Int := none
  cb : Option Int := none
  rz : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

structure St where
  x : List AV
  sp : AV
  cells : List Cell := []
  cp : List (Nat × Int) := []
  fl : Option Cmp := none
  cc : Option (Cmp × Cond × BitVec 4) := none
  esc : Int := 0
  deriving DecidableEq, Repr, Inhabited

def upd (l : List AV) (r : Nat) (v : AV) : List AV := l.set r v

def at_ (l : List AV) (r : Nat) : AV := l.getD r top

theorem at_upd (l : List AV) (r : Nat) (v : AV) (k : Nat) : at_ (upd l r v) k = if k = r ∧ r < l.length then v else at_ l k := by
  unfold at_ upd
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : r = k
  · subst h
    by_cases h1 : r < l.length
    · simp [h1]
    · simp [h1]
  · have : ¬ (k = r ∧ r < l.length) := fun h' => h h'.1.symm
    simp [h, this]

def spAt (R : Roots) (o : Int) : BitVec 64 := BitVec.ofInt 64 (R .sp + o)

def cellVal (R : Roots) (s : State) (c : Cell) : Option (BitVec 64) := readMem s c.mw (spAt R c.off)

def OnPlace (P : BitVec 64 → Prop) (R : Roots) (s : State) (cells : List Cell) (mw : MemWidth) : Option Int → Prop
  | none => True
  | some o => ∀ c, c ∈ cells → c.off = o → c.mw = mw → ∀ v, cellVal R s c = some v → P v

structure Cmp.Holds (R : Roots) (s : State) (cells : List Cell) (n : Nzcv) (c : Cmp) (x y : BitVec c.w.bits) : Prop where
  fl : n = if c.log then logFlags (x &&& y) else subFlags x y
  a : c.a.Has R (zx c.w x)
  b : c.b.Has R (zx c.w y)
  ra : ∀ r, c.ra = some r → of64 c.w (gpr s r) = x
  rb : ∀ r, c.rb = some r → of64 c.w (gpr s r) = y
  ca : OnPlace (fun v => of64 c.w v = x) R s cells (mwOf c.w) c.ca
  cb : OnPlace (fun v => of64 c.w v = y) R s cells (mwOf c.w) c.cb
  rz : ∀ r, c.rz = some r → c.log = false ∧ gpr s r = zx c.w (x - y)

def FlagsOk (R : Roots) (s : State) (cells : List Cell) (fl : Option Cmp) (n : Nzcv) : Option (Cmp × Cond × BitVec 4) → Prop
  | none => ∀ c, fl = some c → ∃ x y, c.Holds R s cells n x y
  | some (c0, k, imm) => ∃ n0 n1, (∃ x y, c0.Holds R s cells n0 x y) ∧ (∀ c, fl = some c → ∃ x y, c.Holds R s cells n1 x y) ∧
      n = if Nzcv.condHolds k n0 then n1 else Nzcv.ofBitVec imm

structure Good (D : Nat) (R : Roots) (A : St) (s : State) : Prop where
  x : ∀ r, r < 31 → (at_ A.x r).Has R (gpr s r)
  sp : A.sp.Has R s.sp
  cell : ∀ c, c ∈ A.cells → -(D : Int) ≤ c.off ∧ c.off + c.mw.bytes ≤ 0 ∧ ∃ v, cellVal R s c = some v ∧ c.v.Has R v
  cp : ∀ p, p ∈ A.cp → p.1 < 31 ∧ ∀ c, c ∈ A.cells → c.off = p.2 → ∀ v, cellVal R s c = some v → v = maskMemWidth c.mw (gpr s p.1)
  fl : FlagsOk R s A.cells A.fl s.nzcv A.cc

def Cmp.dropReg (c : Cmp) (r : Nat) : Cmp :=
  { c with ra := if c.ra = some r then none else c.ra, rb := if c.rb = some r then none else c.rb, rz := if c.rz = some r then none else c.rz }

def St.setX (A : St) (r : Nat) (v : AV) : St :=
  { A with x := upd A.x r v, cp := A.cp.filter (fun p => p.1 != r), fl := A.fl.map (·.dropReg r), cc := A.cc.map fun p => (p.1.dropReg r, p.2) }

def St.setR (A : St) (spForm : Bool) (rd : Reg) (v : AV) : St :=
  if rd = 31#5 then (if spForm then { A with sp := v } else A) else A.setX rd.toNat v

theorem readMem_bytes {s t : State} (mw : MemWidth) (a : BitVec 64) (h : ∀ i, i < mw.bytes → t.mem (a + BitVec.ofNat 64 i) = s.mem (a + BitVec.ofNat 64 i)) :
    readMem t mw a = readMem s mw a := by
  have z : a + BitVec.ofNat 64 0 = a := by simp
  have u32 (b : BitVec 64) (h : ∀ i, i < 4 → t.mem (b + BitVec.ofNat 64 i) = s.mem (b + BitVec.ofNat 64 i)) : t.readU32 b = s.readU32 b := by
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    have h2 := h 2 (by decide)
    have h3 := h 3 (by decide)
    rw [show b + BitVec.ofNat 64 0 = b by simp] at h0
    unfold State.readU32
    rw [h0]
    simp only [h1, h2, h3]
  cases mw with
  | b =>
    have h0 := h 0 (by decide)
    rw [z] at h0
    simp only [readMem, State.readU8, h0]
  | h =>
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    rw [z] at h0
    simp only [readMem, State.readU16, h0, h1]
  | w => simp only [readMem, u32 a h]
  | x =>
    have e1 := u32 a (fun i hi => h i (Nat.lt_of_lt_of_le hi (by decide)))
    have e2 := u32 (a + 4#64) (fun i hi => by
      have := h (4 + i) (Nat.add_lt_add_left hi 4)
      rw [← add_off a 4 i] at this
      exact this)
    simp only [readMem, State.readU64, e1, e2]

theorem readMem_back (s : State) (mw : MemWidth) (a v : BitVec 64) (h : ∀ i, i < mw.bytes → s.mem (a + BitVec.ofNat 64 i) = some (byteOf v i)) :
    readMem s mw a = some (maskMemWidth mw v) := by
  have z : a + BitVec.ofNat 64 0 = a := by simp
  cases mw with
  | b =>
    have h0 := h 0 (by decide)
    rw [z] at h0
    simp only [readMem, State.readU8, h0, Option.map_some, maskMemWidth, byteOf]
    simp
  | h =>
    have h0 := h 0 (by decide)
    have h1 := h 1 (by decide)
    rw [z] at h0
    simp only [readMem, State.readU16, h0, h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, maskMemWidth]
    congr 2
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · rw [getLsbD_byteOf v 0 i h8]
      simp [h8]
    · rw [show (byteOf v 0).getLsbD i = false from BitVec.getLsbD_of_ge _ _ (by omega), getLsbD_byteOf v 1 (i - 8) (by omega), show 8 * 1 + (i - 8) = i by omega]
      simp [h8, show i - 8 < 16 by omega]
  | w =>
    simp only [readMem, read32 s a v h, Option.map_some, maskMemWidth]
  | x =>
    simp only [readMem, read64 s a v h, maskMemWidth]

theorem readMem_mask {s : State} {mw : MemWidth} {a v : BitVec 64} (h : readMem s mw a = some v) : v = maskMemWidth mw v := by
  have k (n : Nat) (x : BitVec n) (hn : n ≤ 64) : (((x.setWidth 64).setWidth n).setWidth 64 : BitVec 64) = x.setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    have h1 := x.isLt
    have h2 : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hn
    simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 h2), Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 h2)]
  cases mw with
  | x => rfl
  | b =>
    simp only [readMem, Option.map_eq_some_iff] at h
    obtain ⟨x, _, rfl⟩ := h
    exact (k 8 x (by decide)).symm
  | h =>
    simp only [readMem, Option.map_eq_some_iff] at h
    obtain ⟨x, _, rfl⟩ := h
    exact (k 16 x (by decide)).symm
  | w =>
    simp only [readMem, Option.map_eq_some_iff] at h
    obtain ⟨x, _, rfl⟩ := h
    exact (k 32 x (by decide)).symm

theorem drop_none {o : Option Nat} {r k : Nat} (h : (if o = some r then none else o) = some k) : o = some k ∧ k ≠ r := by
  split at h
  · cases h
  · next h1 =>
    refine ⟨h, fun e => h1 ?_⟩
    rw [h, e]

theorem holds_drop {R : Roots} {s t : State} {cells : List Cell} {c : Cmp} {x y : BitVec c.w.bits} {r : Nat} {n : Nzcv} (h : c.Holds R s cells n x y)
    (hm : t.mem = s.mem) (hr : ∀ k, k ≠ r → gpr t k = gpr s k) : (c.dropReg r).Holds R t cells n x y where
  fl := h.fl
  a := h.a
  b := h.b
  ra k hk := by
    have := drop_none hk
    show of64 c.w _ = x
    rw [hr k this.2]
    exact h.ra k this.1
  rb k hk := by
    have := drop_none hk
    show of64 c.w _ = y
    rw [hr k this.2]
    exact h.rb k this.1
  ca := by
    have h1 := h.ca
    show OnPlace _ R t cells _ c.ca
    unfold OnPlace at h1 ⊢
    split
    · trivial
    · next o ho =>
      rw [ho] at h1
      intro c' hc h2 h3 v hv
      refine h1 c' hc h2 h3 v ?_
      unfold cellVal at hv ⊢
      rw [← hv]
      exact (readMem_congr hm _ _).symm
  cb := by
    have h1 := h.cb
    show OnPlace _ R t cells _ c.cb
    unfold OnPlace at h1 ⊢
    split
    · trivial
    · next o ho =>
      rw [ho] at h1
      intro c' hc h2 h3 v hv
      refine h1 c' hc h2 h3 v ?_
      unfold cellVal at hv ⊢
      rw [← hv]
      exact (readMem_congr hm _ _).symm
  rz k hk := by
    have := drop_none hk
    refine ⟨(h.rz k this.1).1, ?_⟩
    show _ = zx c.w (x - y)
    rw [hr k this.2]
    exact (h.rz k this.1).2

theorem flags_drop {R : Roots} {s t : State} {cells : List Cell} {fl : Option Cmp} {n : Nzcv} {cc : Option (Cmp × Cond × BitVec 4)} {r : Nat}
    (h : FlagsOk R s cells fl n cc) (hm : t.mem = s.mem) (hk : ∀ k, k ≠ r → gpr t k = gpr s k) :
    FlagsOk R t cells (fl.map (·.dropReg r)) n (cc.map fun p => (p.1.dropReg r, p.2)) := by
  have one (n : Nzcv) (h : ∀ c, fl = some c → ∃ x y, c.Holds R s cells n x y) (c : Cmp) (hc : fl.map (·.dropReg r) = some c) :
      ∃ x y, c.Holds R t cells n x y := by
    rw [Option.map_eq_some_iff] at hc
    obtain ⟨c', h1, rfl⟩ := hc
    obtain ⟨x, y, h2⟩ := h c' h1
    exact ⟨x, y, holds_drop h2 hm hk⟩
  cases cc with
  | none => exact one n h
  | some p =>
    obtain ⟨n0, n1, ⟨x, y, k⟩, h2, h3⟩ := h
    exact ⟨n0, n1, ⟨x, y, holds_drop k hm hk⟩, one n1 h2, h3⟩

theorem good_set {D : Nat} {R : Roots} {A : St} {s t : State} (h : Good D R A s) {r : Nat} {v : AV} (hr : r < 31)
    (hv : v.Has R (gpr t r)) (hk : ∀ k, k ≠ r → gpr t k = gpr s k) (hs : t.sp = s.sp) (hm : t.mem = s.mem)
    (hf : t.nzcv = s.nzcv) (h0 : R .num = 0) : Good D R (A.setX r v) t where
  x k hk31 := by
    show (at_ (upd A.x r v) k).Has R _
    rw [at_upd]
    split
    · next e => rw [e.1]; exact hv
    · next e =>
      by_cases e1 : k = r
      · subst e1
        have : at_ A.x k = top := by
          unfold at_
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
          rfl
        rw [this]
        exact has_top h0 _
      · rw [hk k e1]
        exact h.x k hk31
  sp := by rw [hs]; exact h.sp
  cell c hc := by
    obtain ⟨h1, h2, x, h3, h4⟩ := h.cell c hc
    refine ⟨h1, h2, x, ?_, h4⟩
    unfold cellVal at h3 ⊢
    rw [← h3]
    exact readMem_congr hm _ _
  cp p hp := by
    have hp' := List.mem_filter.mp hp
    have hne : p.1 ≠ r := by simpa using hp'.2
    obtain ⟨h1, h2⟩ := h.cp p hp'.1
    refine ⟨h1, fun c hc ho x hx => ?_⟩
    rw [hk p.1 hne]
    refine h2 c hc ho x ?_
    unfold cellVal at hx ⊢
    rw [← hx]
    exact (readMem_congr hm _ _).symm
  fl := by
    rw [hf]
    exact flags_drop h.fl hm hk

theorem holds_same {R : Roots} {s t : State} {cells : List Cell} {c : Cmp} {x y : BitVec c.w.bits} {n : Nzcv} (h : c.Holds R s cells n x y)
    (hm : t.mem = s.mem) (hg : t.gprs = s.gprs) : c.Holds R t cells n x y := by
  have hc (k : Cell) : cellVal R t k = cellVal R s k := readMem_congr hm _ _
  have hr (k : Nat) : gpr t k = gpr s k := by unfold gpr; rw [hg]
  refine ⟨h.fl, h.a, h.b, fun k e => ?_, fun k e => ?_, ?_, ?_, fun k e => ?_⟩
  · rw [hr]; exact h.ra k e
  · rw [hr]; exact h.rb k e
  · have h1 := h.ca
    unfold OnPlace at h1 ⊢
    split
    · trivial
    · next o ho =>
      rw [ho] at h1
      intro c' a1 a2 a3 v a4
      rw [hc] at a4
      exact h1 c' a1 a2 a3 v a4
  · have h1 := h.cb
    unfold OnPlace at h1 ⊢
    split
    · trivial
    · next o ho =>
      rw [ho] at h1
      intro c' a1 a2 a3 v a4
      rw [hc] at a4
      exact h1 c' a1 a2 a3 v a4
  · rw [hr]; exact h.rz k e

theorem flags_same {R : Roots} {s t : State} {cells : List Cell} {fl : Option Cmp} {n : Nzcv} {cc : Option (Cmp × Cond × BitVec 4)}
    (h : FlagsOk R s cells fl n cc) (hm : t.mem = s.mem) (hg : t.gprs = s.gprs) : FlagsOk R t cells fl n cc := by
  cases cc with
  | none =>
    intro c hc
    obtain ⟨x, y, k⟩ := h c hc
    exact ⟨x, y, holds_same k hm hg⟩
  | some p =>
    obtain ⟨n0, n1, ⟨x, y, k⟩, h2, h3⟩ := h
    refine ⟨n0, n1, ⟨x, y, holds_same k hm hg⟩, fun c hc => ?_, h3⟩
    obtain ⟨x, y, k⟩ := h2 c hc
    exact ⟨x, y, holds_same k hm hg⟩

theorem good_same {D : Nat} {R : Roots} {A : St} {s t : State} (h : Good D R A s) (hm : t.mem = s.mem) (hg : t.gprs = s.gprs) (hs : t.sp = s.sp)
    (hf : t.nzcv = s.nzcv) : Good D R A t where
  x r hr := by
    have := h.x r hr
    unfold gpr at this ⊢
    rw [hg]
    exact this
  sp := by rw [hs]; exact h.sp
  cell c hc := by
    obtain ⟨h1, h2, x, h3, h4⟩ := h.cell c hc
    exact ⟨h1, h2, x, by rw [← h3]; exact readMem_congr hm _ _, h4⟩
  cp p hp := by
    obtain ⟨h1, h2⟩ := h.cp p hp
    refine ⟨h1, fun c hc ho x hx => ?_⟩
    have e : gpr t p.1 = gpr s p.1 := by unfold gpr; rw [hg]
    rw [e]
    exact h2 c hc ho x (by rw [← hx]; exact (readMem_congr hm _ _).symm)
  fl := by rw [hf]; exact flags_same h.fl hm hg

theorem good_pc {D : Nat} {R : Roots} {A : St} {s : State} (h : Good D R A s) (p : BitVec 64) : Good D R A (s.setPc p) :=
  good_same h rfl rfl rfl rfl

theorem good_sp {D : Nat} {R : Roots} {A : St} {s t : State} (h : Good D R A s) {v : AV} (hv : v.Has R t.sp)
    (hm : t.mem = s.mem) (hg : t.gprs = s.gprs) (hf : t.nzcv = s.nzcv) : Good D R { A with sp := v } t := by
  have k : Good D R A { t with sp := s.sp } := good_same h hm hg rfl hf
  exact ⟨k.x, hv, k.cell, k.cp, flags_same k.fl rfl rfl⟩

theorem good_fl {D : Nat} {R : Roots} {A : St} {s : State} (h : Good D R A s) {f : Option Cmp} {cc : Option (Cmp × Cond × BitVec 4)} {n : Nzcv}
    (hf : FlagsOk R s A.cells f n cc) : Good D R { A with fl := f, cc := cc } (s.setNzcv n) where
  x := h.x
  sp := h.sp
  cell := h.cell
  cp := h.cp
  fl := flags_same hf rfl rfl

end A64Safe.Ub

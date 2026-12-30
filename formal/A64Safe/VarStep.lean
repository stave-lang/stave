import A64Safe.VarDom

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Var

open A64 A64Run

structure Cell where
  off : Int
  v : V
  h : Bool
  n : Nat := 0
  deriving DecidableEq, Repr, Inhabited

structure St where
  x : List V
  k : List Nat
  sp : Int
  t : Int
  cells : List Cell := []
  fl : Fl := .no
  deriving DecidableEq, Repr, Inhabited

def at_ (l : List V) (r : Nat) : V := l.getD r .junk

theorem at_set (l : List V) (r : Nat) (v : V) (k : Nat) : at_ (l.set r v) k = if k = r ∧ r < l.length then v else at_ l k := by
  unfold at_
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : r = k
  · subst h
    by_cases h1 : r < l.length
    · simp [h1]
    · simp [h1]
  · have : ¬ (k = r ∧ r < l.length) := fun h' => h h'.1.symm
    simp [h, this]

abbrev Regs := Nat → Nat → Prop

def need (l : List Nat) (r : Nat) : Nat := l.getD r 8

theorem need_set (l : List Nat) (r v k : Nat) : need (l.set r v) k = if k = r ∧ r < l.length then v else need l k := by
  unfold need
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : r = k
  · subst h
    by_cases h1 : r < l.length
    · simp [h1]
    · simp [h1]
  · have : ¬ (k = r ∧ r < l.length) := fun h' => h h'.1.symm
    simp [h, this]

structure Knows (m : Int) (n : Nat) (P : Nat → Prop) : Prop where
  low : n ≤ 7 → (n : Int) ≤ m → ∀ i, i < 4 → P i
  full : n = 0 → ∀ i, i < 8 → P i

theorem knows_all {m : Int} {n : Nat} {P : Nat → Prop} (h : ∀ i, P i) : Knows m n P := ⟨fun _ _ i _ => h i, fun _ i _ => h i⟩

theorem knows_none {m : Int} {n : Nat} {P : Nat → Prop} (h : 7 < n) : Knows m n P := ⟨fun k => absurd k (by omega), fun k => absurd k (by omega)⟩

def Fr (D : Nat) (s0 : State) (a : BitVec 64) : Prop := ∃ o : Int, -(D : Int) ≤ o ∧ o < 0 ∧ a = BitVec.ofInt 64 (spOf s0 + o)

def Arg (s0 : State) (a : BitVec 64) : Prop := ∃ j i : Nat, j + 7 < countOf s0 ∧ i < 4 ∧ a = s0.sp + BitVec.ofNat 64 (8 * j + i)

def Env.pl (E : Env) (o : Int) : BitVec 64 := BitVec.ofInt 64 (E.S + o)

theorem pl_add (E : Env) (o : Int) (i : Nat) : E.pl o + BitVec.ofNat 64 i = E.pl (o + i) := by
  unfold Env.pl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  omega

theorem pl_near {E : Env} {D : Nat} {t : Int} (hE : E.Ok D t) {o p : Int} (h1 : -(D : Int) ≤ o) (h2 : o < 0) (h3 : -(D : Int) ≤ p) (h4 : p < 0) :
    ((E.pl o - E.pl p).toNat : Int) = (o - p) % 18446744073709551616 := by
  unfold Env.pl
  rw [BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  have := hE.room
  have := s_lt E
  omega

theorem pl_has {E : Env} {o : Int} {a : BitVec 64} (h : (V.lin false 0 0 1 o).Has E a) : a = E.pl o := by
  have h : (18446744073709551616 : Int) ∣ E.val 0 0 1 o - a.toNat := h
  unfold Env.val at h
  unfold Env.pl
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  have := a.isLt
  omega

structure Sits (D : Nat) (E : Env) (W : BitVec 64 → Prop) (s : State) (c : Cell) : Prop where
  lo : -(D : Int) ≤ c.off
  hi : c.off + 4 ≤ 0
  al : c.off % 4 = 0
  val : ∃ u, c.v.Has E u ∧ ∀ i : Nat, i < 4 → s.mem (E.pl (c.off + i)) = some (byteOf u (if c.h then 4 + i else i))
  wr : c.n ≤ 7 → (c.n : Int) ≤ E.n → ∀ i : Nat, i < 4 → W (E.pl (c.off + i))

structure Good (D : Nat) (E : Env) (W : BitVec 64 → Prop) (R : Regs) (A : St) (s : State) : Prop where
  env : E.Ok D A.t
  x : ∀ r, r < 31 → (at_ A.x r).Has E (gpr s r)
  sp : (V.lin false 0 0 1 A.sp).Has E s.sp
  cell : ∀ c, c ∈ A.cells → Sits D E W s c
  fl : FlOk E A.fl s.nzcv
  mem : ∀ a, ¬ Fr D E.s0 a → s.mem a = E.s0.mem a
  map : ∀ a, Fr D E.s0 a → (s.mem a).isSome = true
  vr : s.vregs = E.s0.vregs
  kn : ∀ r, r < 31 → Knows E.n (need A.k r) (R r)
  zr : ∀ i, R 31 i

theorem good_wr {D : Nat} {E : Env} {W W' : BitVec 64 → Prop} {R : Regs} {A : St} {s : State} (h : Good D E W R A s) (hw : ∀ a, W a → W' a) : Good D E W' R A s :=
  ⟨h.env, h.x, h.sp, fun c hc => have k := h.cell c hc; ⟨k.lo, k.hi, k.al, k.val, fun h1 h2 i hi => hw _ (k.wr h1 h2 i hi)⟩, h.fl, h.mem, h.map, h.vr, h.kn, h.zr⟩

theorem good_rr {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R R' : Regs} {A : St} {s : State} (h : Good D E W R A s) (hr : ∀ r i, R r i → R' r i) : Good D E W R' A s :=
  ⟨h.env, h.x, h.sp, h.cell, h.fl, h.mem, h.map, h.vr, fun r hr' => have k := h.kn r hr'; ⟨fun h1 h2 i hi => hr _ _ (k.low h1 h2 i hi), fun h1 i hi => hr _ _ (k.full h1 i hi)⟩,
    fun i => hr _ _ (h.zr i)⟩

theorem good_pc {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A : St} {s : State} (h : Good D E W R A s) (p : BitVec 64) : Good D E W R A (s.setPc p) :=
  ⟨h.env, h.x, h.sp, fun c hc => have k := h.cell c hc; ⟨k.lo, k.hi, k.al, k.val, k.wr⟩, h.fl, h.mem, h.map, h.vr, h.kn, h.zr⟩

theorem good_fl {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A : St} {s : State} (h : Good D E W R A s) {f : Fl} {n : Nzcv} (hf : FlOk E f n) :
    Good D E W R { A with fl := f } (s.setNzcv n) :=
  ⟨h.env, h.x, h.sp, fun c hc => have k := h.cell c hc; ⟨k.lo, k.hi, k.al, k.val, k.wr⟩, hf, h.mem, h.map, h.vr, h.kn, h.zr⟩

def St.kc (A : St) (k : Kc) : St :=
  { x := A.x.map (V.kc k), k := A.k, sp := A.sp, t := k.t A.t, cells := A.cells.map fun c => { c with v := c.v.kc k }, fl := A.fl.kc k }

theorem good_kc {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A : St} {s : State} (h : Good D E W R A s) {k : Kc} (hk : k.Is E) : Good D (E.by k) W R (A.kc k) s := by
  have e0 := (by_s0 E k).1
  have ep (o : Int) : (E.by k).pl o = E.pl o := by unfold Env.pl Env.S; rw [e0]
  have en : (E.by k).n = E.n := by unfold Env.n; rw [e0]
  refine ⟨by_ok h.env hk, fun r hr => ?_, ?_, fun c hc => ?_, fl_kc hk h.fl, by rw [e0]; exact h.mem, by rw [e0]; exact h.map, by rw [e0]; exact h.vr, by rw [en]; exact h.kn, h.zr⟩
  · have h1 := kc_ok hk (h.x r hr)
    have e : at_ (A.x.map (V.kc k)) r = (at_ A.x r).kc k := by
      unfold at_
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases A.x[r]? <;> rfl
    show (at_ (A.x.map (V.kc k)) r).Has _ _
    rw [e]
    exact h1
  · have h1 := kc_ok hk h.sp
    have e : (V.lin false 0 0 1 A.sp).kc k = .lin false 0 0 1 A.sp := by
      cases k with
      | same => rfl
      | zero => rfl
      | succ => show V.lin false 0 0 1 (A.sp + 0) = _; rw [Int.add_zero]
    rw [e] at h1
    exact h1
  · obtain ⟨c0, h1, rfl⟩ := List.mem_map.mp hc
    have q := h.cell c0 h1
    refine ⟨q.lo, q.hi, q.al, ?_, fun h1 h2 i hi => by rw [ep]; rw [en] at h2; exact q.wr h1 h2 i hi⟩
    obtain ⟨u, h2, h3⟩ := q.val
    exact ⟨u, kc_ok hk h2, fun i hi => by rw [ep]; exact h3 i hi⟩

def rdV (A : St) (r : Reg) : V := if r = 31#5 then num 0#64 else at_ A.x r.toNat

def rdS (A : St) (r : Reg) : V := if r = 31#5 then .lin false 0 0 1 A.sp else at_ A.x r.toNat

theorem rdV_ok {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A : St} {s : State} (h : Good D E W R A s) (r : Reg) : (rdV A r).Has E (gpr s r.toNat) := by
  unfold rdV
  split
  · next e =>
    subst e
    exact num_has E _
  · next e => exact h.x _ (Ub.ne31 e)

theorem rdV_w {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A : St} {s : State} (h : Good D E W R A s) (w : Width) (r : Reg) :
    ((rdV A r).at A.t w).Has E (s.readGpr r w) := by
  rw [readGpr_eq]
  exact at_ok h.env (rdV_ok h r) w

theorem rdS_ok {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A : St} {s : State} (h : Good D E W R A s) (r : Reg) : (rdS A r).Has E (s.readGprSp r .x) := by
  unfold rdS
  split
  · next e =>
    subst e
    exact h.sp
  · next e =>
    rw [readGprSp_eq _ _ _ e, Ub.readX_eq]
    exact h.x _ (Ub.ne31 e)

theorem readSp_cut (s : State) (r : Reg) (w : Width) : s.readGprSp r w = zx w (of64 w (s.readGprSp r .x)) := by
  unfold State.readGprSp
  split <;> rw [maskWidth_eq] <;> rfl

theorem rdS_w {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A : St} {s : State} (h : Good D E W R A s) (w : Width) (r : Reg) :
    ((rdS A r).at A.t w).Has E (s.readGprSp r w) := by
  rw [readSp_cut]
  exact at_ok h.env (rdS_ok h r) w

def St.setR (A : St) (r : Reg) (v : V) : St := if r = 31#5 then A else { A with x := A.x.set r.toNat v, k := A.k.set r.toNat 0 }

def isSp : V → Option Int
  | .lin false a b c z => if a = 0 ∧ b = 0 ∧ c = 1 then some z else none
  | _ => none

def St.setS (A : St) (r : Reg) (v : V) : Option St := if r = 31#5 then (isSp v).map fun z => { A with sp := z } else some (A.setR r v)

theorem write_rest (s : State) (r : Reg) (w : Width) (v : BitVec 64) : (s.writeGpr r w v).sp = s.sp ∧ (s.writeGpr r w v).mem = s.mem ∧ (s.writeGpr r w v).nzcv = s.nzcv ∧
    (s.writeGpr r w v).vregs = s.vregs ∧ (s.writeGpr r w v).pc = s.pc := by
  unfold State.writeGpr
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem setR_good {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A : St} {s : State} (h : Good D E W R A s) {r : Reg} {v : V} {x : BitVec 64} (hv : v.Has E x)
    (hr : ∀ i, R r.toNat i) : Good D E W R (A.setR r v) (s.writeGpr r .x x) := by
  unfold St.setR
  split
  · next e =>
    subst e
    exact h
  · next e =>
    obtain ⟨e1, e2, e3, e4, _⟩ := write_rest s r .x x
    refine ⟨h.env, fun k hk => ?_, by rw [e1]; exact h.sp, fun c hc => ?_, by rw [e3]; exact h.fl, by rw [e2]; exact h.mem, by rw [e2]; exact h.map, by rw [e4]; exact h.vr, fun k hk => ?_, h.zr⟩
    · show (at_ (A.x.set r.toNat v) k).Has E _
      rw [at_set]
      by_cases hkr : k = r.toNat
      · subst hkr
        rw [gpr_write_self _ _ _ _ e]
        split
        · exact hv
        · next e2 =>
          have : at_ A.x r.toNat = .junk := by
            unfold at_
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
            rfl
          rw [this]
          trivial
      · rw [gpr_write_ne _ _ _ _ _ hkr, ite_eq_right (fun h => hkr h.1)]
        exact h.x k hk
    · have q := h.cell c hc
      exact ⟨q.lo, q.hi, q.al, by rw [e2]; exact q.val, q.wr⟩
    · show Knows E.n (need (A.k.set r.toNat 0) k) (R k)
      rw [need_set]
      split
      · next e => rw [e.1]; exact knows_all hr
      · exact h.kn k hk

theorem setS_good {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A B : St} {s : State} (h : Good D E W R A s) {r : Reg} {v : V} {x : BitVec 64} (hv : v.Has E x)
    (hb : A.setS r v = some B) (hr : ∀ i, R r.toNat i) : Good D E W R B (s.writeGprSp r .x x) := by
  unfold St.setS at hb
  split at hb
  · next e =>
    subst e
    rw [Option.map_eq_some_iff] at hb
    obtain ⟨z, h1, rfl⟩ := hb
    unfold isSp at h1
    split at h1
    · split at h1
      · next e =>
        obtain ⟨rfl, rfl, rfl⟩ := e
        cases h1
        exact ⟨h.env, h.x, hv, fun c hc => have q := h.cell c hc; ⟨q.lo, q.hi, q.al, q.val, q.wr⟩, h.fl, h.mem, h.map, h.vr, h.kn, h.zr⟩
      · cases h1
    · cases h1
  · next e =>
    cases hb
    rw [writeGprSp_eq _ _ _ _ e]
    exact setR_good h hv hr

theorem setR_w {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A : St} {s : State} (h : Good D E W R A s) {r : Reg} {w : Width} {v : V} {x : BitVec 64}
    (hv : v.Has E (zx w (of64 w x))) (hr : ∀ i, R r.toNat i) : Good D E W R (A.setR r v) (s.writeGpr r w x) := by
  rw [Ub.write_x]
  exact setR_good h hv hr

theorem setS_w {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A B : St} {s : State} (h : Good D E W R A s) {r : Reg} {w : Width} {v : V} {x : BitVec 64}
    (hv : v.Has E (zx w (of64 w x))) (hb : A.setS r v = some B) (hr : ∀ i, R r.toNat i) : Good D E W R B (s.writeGprSp r w x) := by
  rw [Ub.writeSp_x]
  exact setS_good h hv hb hr

def outV (A : St) (op : AddSubOp) (w : Width) (rd : Reg) (spf : Bool) (x y : V) : Option St :=
  let v := if Ub.isSub op then x.sub A.t w y else x.add A.t w y
  if op.setsFlags then some ({ A with fl := flagsV A.t w (Ub.isSub op) x y }.setR rd v)
  else if spf then A.setS rd v else some (A.setR rd v)

def outS (s : State) (op : AddSubOp) (w : Width) (rd : Reg) (spf : Bool) (a b : BitVec 64) : State :=
  let r := evalAddSub op w a b
  let s1 := if op.setsFlags then s.writeGpr rd w r.1 else if spf then s.writeGprSp rd w r.1 else s.writeGpr rd w r.1
  match r.2 with | some f => s1.setNzcv f | none => s1

theorem write_nz (s : State) (r : Reg) (w : Width) (v : BitVec 64) (n : Nzcv) : (s.writeGpr r w v).setNzcv n = (s.setNzcv n).writeGpr r w v := by
  unfold State.writeGpr
  split <;> rfl

theorem outV_ok {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A B : St} {s : State} (h : Good D E W R A s) {op : AddSubOp} {w : Width} {rd : Reg} {spf : Bool} {x y : V}
    {a b : BitVec 64} (hx : x.Has E (zx w (of64 w a))) (hy : y.Has E (zx w (of64 w b))) (hb : outV A op w rd spf x y = some B)
    (hr : ∀ i, R rd.toNat i) : Good D E W R B (outS s op w rd spf a b) ∧ (outS s op w rd spf a b).pc = s.pc := by
  have hv : (if Ub.isSub op then x.sub A.t w y else x.add A.t w y).Has E (zx w (of64 w (zx w (if Ub.isSub op then of64 w a - of64 w b else of64 w a + of64 w b)))) := by
    rw [of64_zx]
    split
    · have := sub_ok h.env hx hy w
      rw [of64_zx, of64_zx] at this
      exact this
    · have := add_ok h.env hx hy w
      rw [of64_zx, of64_zx] at this
      exact this
  unfold outV at hb
  unfold outS
  rw [Ub.addSub_val]
  simp only [] at hb ⊢
  cases hf : op.setsFlags with
  | true =>
    simp only [hf, ite_true, Option.some.injEq] at hb ⊢
    subst hb
    rw [write_nz]
    exact ⟨setR_w (good_fl h (flagsV_ok hx hy)) hv hr, by rw [(write_rest _ _ _ _).2.2.2.2]; rfl⟩
  | false =>
    simp only [hf, Bool.false_eq_true, ite_false] at hb ⊢
    cases spf with
    | true =>
      simp only [ite_true] at hb ⊢
      exact ⟨setS_w h hv hb hr, by unfold State.writeGprSp; simp only []; split <;> rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at hb ⊢
      subst hb
      exact ⟨setR_w h hv hr, (write_rest _ _ _ _).2.2.2.2⟩

def extV (x : V) (e : ExtendKind) (k : Nat) : V :=
  match x.known with
  | some u => num (applyExtend u e k)
  | none => if (e = .uxtx ∨ e = .sxtx) ∧ k = 0 then x else .junk

theorem extV_ok {E : Env} {x : V} {u : BitVec 64} (h : x.Has E u) (e : ExtendKind) (k : Nat) : (extV x e k).Has E (applyExtend u e k) := by
  unfold extV
  split
  · next v hv =>
    rw [known_ok hv h]
    exact num_has E _
  · split
    · next c =>
      obtain ⟨c1, rfl⟩ := c
      rcases c1 with rfl | rfl
      · show x.Has E (u <<< 0); rw [BitVec.shiftLeft_zero]; exact h
      · show x.Has E (u <<< 0); rw [BitVec.shiftLeft_zero]; exact h
    · trivial

def shfV (w : Width) (x : V) (k : ShiftKind) (n : Nat) : V :=
  if k = .lsl ∧ n = 0 then x else match x.known with
  | some u => num (applyShift w k u n)
  | none => .junk

theorem lsl0 (w : Width) (v : BitVec 64) (h : v = zx w (of64 w v)) : applyShift w .lsl v 0 = v := by
  cases w with
  | x => show v <<< 0 = v; rw [BitVec.shiftLeft_zero]
  | w =>
    show ((v.setWidth 32) <<< 0).setWidth 64 = v
    rw [BitVec.shiftLeft_zero]
    exact h.symm

theorem shfV_ok {E : Env} {x : V} {u : BitVec 64} (w : Width) (h : x.Has E u) (hu : u = zx w (of64 w u)) (k : ShiftKind) (n : Nat) : (shfV w x k n).Has E (applyShift w k u n) := by
  unfold shfV
  split
  · next e =>
    obtain ⟨rfl, rfl⟩ := e
    rw [lsl0 w u hu]
    exact h
  · split
    · next v hv =>
      rw [known_ok hv h]
      exact num_has E _
    · trivial

def bfRes (op : BitfieldOp) (wd : Width) (src dst : BitVec 64) (immr imms : BitVec 6) (wmask tmask : BitVec 64) : BitVec 64 :=
  let bot := (dst &&& ~~~wmask) ||| (applyShift wd .ror src immr.toNat &&& wmask)
  match op with
  | .ubfm => State.maskWidth wd (bot &&& tmask)
  | .bfm => State.maskWidth wd ((dst &&& ~~~tmask) ||| (bot &&& tmask))
  | .sbfm =>
    let topBit := match wd with
      | .w => (src.setWidth 32).getLsbD imms.toNat
      | .x => src.getLsbD imms.toNat
    let top := if topBit then State.maskWidth wd (~~~0#64) else 0#64
    State.maskWidth wd ((top &&& ~~~tmask) ||| (bot &&& tmask))

def aluV (A : St) : Instr → Option St
  | .movWide op w rd imm hw =>
    let sh := imm.setWidth 64 <<< (hw.toNat * 16)
    match op with
    | .movz => some (A.setR rd ((num sh).at A.t w))
    | .movn => some (A.setR rd ((num (~~~sh)).at A.t w))
    | .movk => match ((rdV A rd).at A.t w).known with
      | some u => some (A.setR rd ((num ((u &&& ~~~(0xffff#64 <<< (hw.toNat * 16))) ||| sh)).at A.t w))
      | none => some (A.setR rd .junk)
  | .addSubImm op w rd rn imm sh => outV A op w rd true ((rdS A rn).at A.t w) ((num (if sh then imm.setWidth 64 <<< 12 else imm.setWidth 64)).at A.t w)
  | .addSubReg op w rd rn rm sh k => outV A op w rd false ((rdV A rn).at A.t w) ((shfV w ((rdV A rm).at A.t w) sh k.toNat).at A.t w)
  | .addSubExt op w rd rn rm ext k => outV A op w rd true ((rdS A rn).at A.t w) ((extV ((rdV A rm).at A.t w) ext k.toNat).at A.t w)
  | .logicImm op w rd rn n immr imms =>
    match decodeBitMasks n imms immr true w with
    | none => none
    | some (m, _) =>
      let v := if op = .and_ ∧ w = .x ∧ m = 0xfffffffffffffff8#64 then (rdV A rn).down8
        else if op = .orr ∧ rn = 31#5 then (num (0#64 ||| m)).at A.t w else .junk
      if op.setsFlags then some ({ A with fl := .no }.setR rd v) else A.setS rd v
  | .logicReg op w rd rn rm sh k =>
    let v := if op = .orr ∧ rn = 31#5 ∧ sh = .lsl ∧ k = 0#6 then (rdV A rm).at A.t w else .junk
    if op.setsFlags then some ({ A with fl := .no }.setR rd v) else some (A.setR rd v)
  | .bitfield op w rd rn n immr imms =>
    if (w == .w && (immr.getLsbD 5 || imms.getLsbD 5)) = true then none
    else match decodeBitMasks n imms immr false w with
      | none => none
      | some (m, t) => match ((rdV A rn).at A.t w).known with
        | some u => some (A.setR rd (if op = .bfm then .junk else (num (bfRes op w u 0#64 immr imms m t)).at A.t w))
        | none => some (A.setR rd .junk)
  | .extr _ rd _ _ _ _ | .madd _ rd _ _ _ | .msub _ rd _ _ _ | .smaddl rd _ _ _ | .smsubl rd _ _ _ | .umaddl rd _ _ _ | .umsubl rd _ _ _
  | .smulh rd _ _ | .umulh rd _ _ | .condSel _ _ rd _ _ _ => some (A.setR rd .junk)
  | _ => none

def bytesIn : Width → Nat | .w => 4 | .x => 8

def extIn : Width → ExtendKind → Nat
  | .x, .uxtx | .x, .sxtx => 8
  | _, _ => 4

def baseOf : AddrMode → Reg
  | .unsignedOff b _ | .unscaledOff b _ | .preIdx b _ | .postIdx b _ | .regOff b _ _ _ => b

def basePair : PairAddrMode → Reg
  | .off b _ | .preIdx b _ | .postIdx b _ => b

def asks : Instr → List (Nat × Nat)
  | .movWide op w rd _ _ => match op with | .movk => [(rd.toNat, bytesIn w)] | _ => []
  | .addSubImm _ w _ rn _ _ | .logicImm _ w _ rn _ _ _ => [(rn.toNat, bytesIn w)]
  | .addSubReg _ w _ rn rm _ _ | .logicReg _ w _ rn rm _ _ | .extr w _ rn rm _ _ | .condSel _ w _ rn rm _ => [(rn.toNat, bytesIn w), (rm.toNat, bytesIn w)]
  | .addSubExt _ w _ rn rm e _ => [(rn.toNat, bytesIn w), (rm.toNat, extIn w e)]
  | .bitfield op w rd rn _ _ _ => (rn.toNat, bytesIn w) :: match op with | .bfm => [(rd.toNat, bytesIn w)] | _ => []
  | .madd w _ rn rm ra | .msub w _ rn rm ra => [(rn.toNat, bytesIn w), (rm.toNat, bytesIn w), (ra.toNat, bytesIn w)]
  | .smaddl _ rn rm ra | .smsubl _ rn rm ra | .umaddl _ rn rm ra | .umsubl _ rn rm ra => [(rn.toNat, 4), (rm.toNat, 4), (ra.toNat, 8)]
  | .smulh _ rn rm | .umulh _ rn rm => [(rn.toNat, 8), (rm.toNat, 8)]
  | .cbz w r _ | .cbnz w r _ => [(r.toNat, bytesIn w)]
  | .tbz r b _ | .tbnz r b _ => [(r.toNat, if b.toNat < 32 then 4 else 8)]
  | .ret r => [(r.toNat, 8)]
  | .b _ | .bCond _ _ | .pac _ => []
  | .ldr _ _ m | .str _ _ m => ((baseOf m).toNat, 8) :: match m with | .regOff _ x e _ => [(x.toNat, extIn .x e)] | _ => []
  | .ldp _ _ _ m | .stp _ _ _ m => [((basePair m).toNat, 8)]
  | _ => (List.range 31).map fun r => (r, 8)

def gets : Instr → List Nat
  | .movWide _ _ rd _ _ | .addSubImm _ _ rd _ _ _ | .addSubReg _ _ rd _ _ _ _ | .addSubExt _ _ rd _ _ _ _ | .logicImm _ _ rd _ _ _ _ | .logicReg _ _ rd _ _ _ _
  | .bitfield _ _ rd _ _ _ _ | .extr _ rd _ _ _ _ | .madd _ rd _ _ _ | .msub _ rd _ _ _ | .smaddl rd _ _ _ | .smsubl rd _ _ _ | .umaddl rd _ _ _ | .umsubl rd _ _ _
  | .smulh rd _ _ | .umulh rd _ _ | .condSel _ _ rd _ _ _ => [rd.toNat]
  | .ldr _ rt m => [rt.toNat, (baseOf m).toNat]
  | .str _ _ m => [(baseOf m).toNat]
  | .ldp _ r1 r2 m => [r1.toNat, r2.toNat, (basePair m).toNat]
  | .stp _ _ _ m => [(basePair m).toNat]
  | _ => []

def Gain (R : Regs) (l : List Nat) : Regs := fun r i => r ∈ l ∨ R r i

def askV (A : St) (l : List (Nat × Nat)) : Bool :=
  l.all fun p => decide (p.1 = 31 ∨ p.1 < 31 ∧ p.2 ≤ 8 ∧ (need A.k p.1 = 0 ∨ p.2 ≤ 4 ∧ need A.k p.1 ≤ 7 ∧ (need A.k p.1 : Int) ≤ A.t))

theorem count_le {E : Env} {D : Nat} {t : Int} (hE : E.Ok D t) : t ≤ E.n := by
  have := hE.j
  have := hE.k
  have := hE.n
  omega

theorem askV_ok {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A : St} {s : State} (h : Good D E W R A s) {l : List (Nat × Nat)} (ha : askV A l = true) :
    ∀ p, p ∈ l → ∀ i, i < p.2 → R p.1 i := by
  intro p hp i hi
  have ht := count_le h.env
  rcases of_decide_eq_true (List.all_eq_true.mp ha p hp) with e | ⟨e, h1, h2 | ⟨h2, h3, h4⟩⟩
  · rw [e]
    exact h.zr i
  · exact (h.kn _ e).full h2 i (by omega)
  · exact (h.kn _ e).low h3 (by omega) i (by omega)

def Next (D : Nat) (E : Env) (W : BitVec 64 → Prop) (R : Regs) (B : St) (s : State) (o : StepOut) : Prop :=
  ∃ t, o = .next (advance t) ∧ t.pc = s.pc ∧ Good D E W R B t

theorem next_reg {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A : St} {s : State} (h : Good D E W R A s) {r : Reg} {w : Width} {v : V} {x : BitVec 64}
    (hv : v.Has E (zx w (of64 w x))) (hr : ∀ i, R r.toNat i) : Next D E W R (A.setR r v) s (.next (advance (s.writeGpr r w x))) :=
  ⟨_, rfl, (write_rest _ _ _ _).2.2.2.2, setR_w h hv hr⟩

theorem cut_mask (w : Width) (v : BitVec 64) : zx w (of64 w (State.maskWidth w v)) = zx w (of64 w v) := by rw [maskWidth_eq, of64_zx]

theorem aluV_ok {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A B : St} {s : State} (h : Good D E W R A s) {j : Instr} (hb : aluV A j = some B) (raw : BitVec 32)
    (hr : ∀ r, r ∈ gets j → ∀ i, R r i) : Next D E W R B s (execInstr s raw j) := by
  have one (r : Reg) (e : gets j = [r.toNat]) : ∀ i, R r.toNat i := hr _ (by rw [e]; exact List.mem_singleton.mpr rfl)
  cases j <;> try (cases hb; done)
  case movWide op w rd imm hw =>
    cases op with
    | movz =>
      cases hb
      exact next_reg h (by rw [cut_mask]; exact at_ok h.env (num_has E _) w) (one rd rfl)
    | movn =>
      cases hb
      exact next_reg h (by rw [cut_mask]; exact at_ok h.env (num_has E _) w) (one rd rfl)
    | movk =>
      simp only [aluV] at hb
      split at hb
      · next u hu =>
        cases hb
        have e := known_ok hu (rdV_w h w rd)
        refine next_reg h ?_ (one rd rfl)
        rw [cut_mask, e]
        exact at_ok h.env (num_has E _) w
      · cases hb
        exact next_reg h trivial (one rd rfl)
  case addSubImm op w rd rn imm sh =>
    have k := outV_ok h (a := s.readGprSp rn w) (b := if sh then imm.setWidth 64 <<< 12 else imm.setWidth 64)
      (by have := rdS_w h w rn; rw [readSp_cut] at this ⊢; rw [of64_zx]; exact this) (at_ok h.env (num_has E _) w) hb (one rd rfl)
    refine ⟨_, ?_, k.2, k.1⟩
    unfold outS execInstr
    simp only []
    cases op <;> rfl
  case addSubReg op w rd rn rm sh n =>
    have k := outV_ok h (a := s.readGpr rn w) (b := applyShift w sh (s.readGpr rm w) n.toNat)
      (by have := rdV_w h w rn; rw [readGpr_eq] at this ⊢; rw [of64_zx]; exact this)
      (at_ok h.env (shfV_ok w (rdV_w h w rm) (Ub.read_cut s rm w) sh n.toNat) w) hb (one rd rfl)
    refine ⟨_, ?_, k.2, k.1⟩
    unfold outS execInstr
    simp only []
    cases op <;> rfl
  case addSubExt op w rd rn rm ext n =>
    have k := outV_ok h (a := s.readGprSp rn w) (b := applyExtend (s.readGpr rm w) ext n.toNat)
      (by have := rdS_w h w rn; rw [readSp_cut] at this ⊢; rw [of64_zx]; exact this) (at_ok h.env (extV_ok (rdV_w h w rm) ext n.toNat) w) hb (one rd rfl)
    refine ⟨_, ?_, k.2, k.1⟩
    unfold outS execInstr
    simp only []
    cases op <;> rfl
  case logicImm op w rd rn n immr imms =>
    simp only [aluV] at hb
    split at hb
    · cases hb
    · next m m' hm =>
      have hv : V.Has E (if op = .and_ ∧ w = .x ∧ m = 0xfffffffffffffff8#64 then (rdV A rn).down8
          else if op = .orr ∧ rn = 31#5 then (num (0#64 ||| m)).at A.t w else .junk) (zx w (of64 w (evalLogic op w (s.readGpr rn w) m).1)) := by
        split
        · next e =>
          obtain ⟨rfl, rfl, rfl⟩ := e
          show V.Has E _ (s.readGpr rn .x &&& 0xfffffffffffffff8#64)
          rw [Ub.readX_eq]
          exact down8_ok h.env (rdV_ok h rn)
        · split
          · next e =>
            obtain ⟨rfl, rfl⟩ := e
            have e0 : s.readGpr 31#5 w = 0#64 := by unfold State.readGpr; exact dite_eq_right (by decide)
            show V.Has E _ (zx w (of64 w (State.maskWidth w (s.readGpr 31#5 w ||| m))))
            rw [e0, cut_mask]
            exact at_ok h.env (num_has E _) w
          · trivial
      unfold execInstr
      simp only [hm]
      cases hf : op.setsFlags with
      | true =>
        simp only [hf, ite_true, Option.some.injEq] at hb
        subst hb
        have e : ∃ f, (evalLogic op w (s.readGpr rn w) m).2 = some f := by unfold evalLogic; simp only [hf, ite_true]; exact ⟨_, rfl⟩
        obtain ⟨f, e⟩ := e
        refine ⟨(s.writeGpr rd w (evalLogic op w (s.readGpr rn w) m).1).setNzcv f, ?_, ?_, ?_⟩
        · simp only [e, ite_true]
        · show (s.writeGpr rd w _).pc = _; exact (write_rest _ _ _ _).2.2.2.2
        · rw [write_nz]
          exact setR_w (good_fl (f := .no) h trivial) hv (one rd rfl)
      | false =>
        simp only [hf, Bool.false_eq_true, ite_false] at hb
        have e : (evalLogic op w (s.readGpr rn w) m).2 = none := by unfold evalLogic; simp only [hf, Bool.false_eq_true, ite_false]
        refine ⟨s.writeGprSp rd w (evalLogic op w (s.readGpr rn w) m).1, ?_, ?_, setS_w h hv hb (one rd rfl)⟩
        · simp only [e, Bool.false_eq_true, ite_false]
        · unfold State.writeGprSp; simp only []; split <;> rfl
  case logicReg op w rd rn rm sh n =>
    simp only [aluV] at hb
    have hv : V.Has E (if op = .orr ∧ rn = 31#5 ∧ sh = .lsl ∧ n = 0#6 then (rdV A rm).at A.t w else .junk)
        (zx w (of64 w (evalLogic op w (s.readGpr rn w) (applyShift w sh (s.readGpr rm w) n.toNat)).1)) := by
      split
      · next e =>
        obtain ⟨rfl, rfl, rfl, rfl⟩ := e
        have e0 : s.readGpr 31#5 w = 0#64 := by unfold State.readGpr; exact dite_eq_right (by decide)
        show V.Has E _ (zx w (of64 w (State.maskWidth w (s.readGpr 31#5 w ||| applyShift w .lsl (s.readGpr rm w) 0))))
        rw [e0, cut_mask, lsl0 w _ (Ub.read_cut s rm w), BitVec.zero_or, ← Ub.read_cut]
        exact rdV_w h w rm
      · trivial
    unfold execInstr
    simp only []
    cases hf : op.setsFlags with
    | true =>
      simp only [hf, ite_true, Option.some.injEq] at hb
      subst hb
      have e : ∃ f, (evalLogic op w (s.readGpr rn w) (applyShift w sh (s.readGpr rm w) n.toNat)).2 = some f := by unfold evalLogic; simp only [hf, ite_true]; exact ⟨_, rfl⟩
      obtain ⟨f, e⟩ := e
      refine ⟨(s.writeGpr rd w (evalLogic op w (s.readGpr rn w) (applyShift w sh (s.readGpr rm w) n.toNat)).1).setNzcv f, ?_, ?_, ?_⟩
      · simp only [e]
      · show (s.writeGpr rd w _).pc = _; exact (write_rest _ _ _ _).2.2.2.2
      · rw [write_nz]
        exact setR_w (good_fl (f := .no) h trivial) hv (one rd rfl)
    | false =>
      simp only [hf, Bool.false_eq_true, ite_false, Option.some.injEq] at hb
      subst hb
      have e : (evalLogic op w (s.readGpr rn w) (applyShift w sh (s.readGpr rm w) n.toNat)).2 = none := by unfold evalLogic; simp only [hf, Bool.false_eq_true, ite_false]
      refine ⟨s.writeGpr rd w (evalLogic op w (s.readGpr rn w) (applyShift w sh (s.readGpr rm w) n.toNat)).1, ?_, (write_rest _ _ _ _).2.2.2.2, setR_w h hv (one rd rfl)⟩
      simp only [e]
  case bitfield op w rd rn n immr imms =>
    simp only [aluV] at hb
    split at hb
    · cases hb
    next h0 =>
    split at hb
    · cases hb
    next m t hm =>
    have hx : ∃ dst, (op ≠ .bfm → dst = 0#64) ∧ execInstr s raw (.bitfield op w rd rn n immr imms) =
        .next (advance (s.writeGpr rd w (bfRes op w (s.readGpr rn w) dst immr imms m t))) := by
      unfold execInstr
      simp only [h0, hm]
      cases op with
      | bfm => exact ⟨s.readGpr rd w, fun e => absurd rfl e, rfl⟩
      | _ => exact ⟨0#64, fun _ => rfl, rfl⟩
    obtain ⟨dst, hd, hx⟩ := hx
    rw [hx]
    cases hu : ((rdV A rn).at A.t w).known with
    | some u =>
      simp only [hu, Option.some.injEq] at hb
      subst hb
      refine next_reg h ?_ (one rd rfl)
      split
      · trivial
      · next ho =>
        rw [known_ok hu (rdV_w h w rn), hd ho]
        exact at_ok h.env (num_has E _) w
    | none =>
      simp only [hu, Option.some.injEq] at hb
      subst hb
      exact next_reg h trivial (one rd rfl)
  all_goals
    cases hb
    exact next_reg h trivial (one _ rfl)

end A64Safe.Var

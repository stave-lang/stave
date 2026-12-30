import A64Safe.UbFlag
import A64Run.SignSound

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Ub

open A64 A64Run

def cut (al : Als) (w : Width) (a : AV) : AV := match w with | .x => a | .w => a.zext al 32

theorem cut_ok {al : Als} {R : Roots} (hR : ROk al R) {a : AV} {v : BitVec 64} (h : a.Has R v) (w : Width) : (cut al w a).Has R (zx w (of64 w v)) := by
  cases w with
  | x => exact h
  | w =>
    refine zext_ok hR h 32 ?_
    show ((v.setWidth 32).setWidth 64).toNat = _
    simp only [BitVec.toNat_setWidth]
    omega

def rdA (A : St) (r : Reg) : AV := if r = 31#5 then lit 0 else at_ A.x r.toNat

def rdS (A : St) (r : Reg) : AV := if r = 31#5 then A.sp else at_ A.x r.toNat

theorem ne31 {r : Reg} (h : r ≠ 31#5) : r.toNat < 31 := by
  have : ¬ ¬ r.toNat < 31 := fun h' => h ((reg31 r).mpr h')
  omega

theorem rdA_ok {D : Nat} {R : Roots} (hR : R .num = 0) {A : St} {s : State} (h : Good D R A s) (r : Reg) : (rdA A r).Has R (gpr s r.toNat) := by
  unfold rdA
  split
  · next e =>
    subst e
    exact has_lit hR 0 _ ⟨0, rfl⟩
  · next e => exact h.x _ (ne31 e)

theorem rdS_ok {D : Nat} {R : Roots} {A : St} {s : State} (h : Good D R A s) (r : Reg) : (rdS A r).Has R (s.readGprSp r .x) := by
  unfold rdS State.readGprSp
  split
  · next e =>
    subst e
    exact h.sp
  · next e =>
    rw [dite_eq_left (ne31 e)]
    have := h.x _ (ne31 e)
    unfold gpr at this
    rw [dite_eq_left (ne31 e)] at this
    exact this

theorem readSp_eq (s : State) (r : Reg) (w : Width) : s.readGprSp r w = zx w (of64 w (s.readGprSp r .x)) := by
  unfold State.readGprSp
  cases w <;> split <;> rfl

theorem readX_eq (s : State) (r : Reg) : s.readGpr r .x = gpr s r.toNat := readGpr_eq s r .x

theorem cutA_ok {al : Als} {D : Nat} {R : Roots} (hR : ROk al R) {A : St} {s : State} (h : Good D R A s) (w : Width) (r : Reg) :
    (cut al w (rdA A r)).Has R (s.readGpr r w) := by
  rw [readGpr_eq]
  exact cut_ok hR (rdA_ok hR.num h r) w

theorem cutS_ok {al : Als} {D : Nat} {R : Roots} (hR : ROk al R) {A : St} {s : State} (h : Good D R A s) (w : Width) (r : Reg) :
    (cut al w (rdS A r)).Has R (s.readGprSp r w) := by
  rw [readSp_eq]
  exact cut_ok hR (rdS_ok h r) w

def wrR (s : State) (spf : Bool) (rd : Reg) (x : BitVec 64) : State := if spf then s.writeGprSp rd .x x else s.writeGpr rd .x x

theorem write_x (s : State) (r : Reg) (w : Width) (v : BitVec 64) : s.writeGpr r w v = s.writeGpr r .x (zx w (of64 w v)) := by
  rw [← maskWidth_eq, ← write_mask s r w v]
  unfold State.writeGpr
  split
  · cases w
    · simp only [maskWidth_eq, of64_zx]
      rfl
    · rfl
  · rfl

theorem writeSp_x (s : State) (r : Reg) (w : Width) (v : BitVec 64) : s.writeGprSp r w v = s.writeGprSp r .x (zx w (of64 w v)) := by
  rw [← maskWidth_eq]
  unfold State.writeGprSp
  cases w <;> rfl

theorem wrR_nz (s : State) (spf : Bool) (rd : Reg) (x : BitVec 64) (n : Nzcv) : (wrR s spf rd x).setNzcv n = wrR (s.setNzcv n) spf rd x := by
  unfold wrR
  split
  · unfold State.writeGprSp
    simp only []
    split <;> rfl
  · unfold State.writeGpr
    split <;> rfl

structure Out where
  rd : Reg
  spf : Bool := false
  v : AV
  fl : Option (Option Cmp) := none
  rz : Bool := false
  deriving Repr

def St.setFl (A : St) : Option (Option Cmp) → St
  | none => A
  | some f => { A with fl := f, cc := none }

def Out.put (A : St) (o : Out) : St :=
  let B := (A.setFl o.fl).setR o.spf o.rd o.v
  if o.rz = true ∧ o.rd ≠ 31#5 then { B with fl := B.fl.map fun c => { c with rz := some o.rd.toNat } } else B

theorem wrR_good {D : Nat} {R : Roots} (hR : R .num = 0) {A : St} {s : State} (h : Good D R A s) {spf : Bool} {rd : Reg} {x : BitVec 64} {v : AV}
    (hv : v.Has R x) : Good D R (A.setR spf rd v) (wrR s spf rd x) := by
  unfold St.setR wrR
  split
  · next e =>
    subst e
    cases spf
    · exact h
    · exact good_sp h hv rfl rfl rfl
  · next e =>
    have key : Good D R (A.setX rd.toNat v) (s.writeGpr rd .x x) := by
      refine good_set h (ne31 e) ?_ (fun k hk => gpr_write_ne _ _ _ _ _ hk) (write_sp _ _ _ _) (write_mem _ _ _ _) (write_nzcv _ _ _ _) hR
      rw [gpr_write_self _ _ _ _ e]
      exact hv
    cases spf
    · exact key
    · simp only [ite_true]
      rw [writeGprSp_eq _ _ _ _ e]
      exact key

theorem out_good {D : Nat} {R : Roots} (hR : R .num = 0) {A : St} {s : State} (h : Good D R A s) {o : Out} {x : BitVec 64} {n : Nzcv}
    (hv : o.v.Has R x) (hk : o.fl = none → n = s.nzcv) (hf : ∀ f, o.fl = some f → FlagsOk R s A.cells f n none)
    (hz : o.rz = true → ∀ c, o.fl = some (some c) → ∃ x' y', c.Holds R s A.cells n x' y' ∧ c.log = false ∧ x = zx c.w (x' - y'))
    (hz0 : o.rz = true → o.fl ≠ none) :
    Good D R (o.put A) (advance ((wrR s o.spf o.rd x).setNzcv n)) := by
  have g1 : Good D R (A.setFl o.fl) (s.setNzcv n) := by
    unfold St.setFl
    split
    · next e =>
      rw [hk e]
      exact good_same h rfl rfl rfl rfl
    · next f e => exact good_fl h (hf f e)
  have g2 := wrR_good hR g1 (spf := o.spf) (rd := o.rd) hv
  rw [wrR_nz]
  refine good_pc ?_ _
  unfold Out.put
  simp only []
  split
  · next hc =>
    refine ⟨g2.x, g2.sp, g2.cell, g2.cp, ?_⟩
    obtain ⟨hc1, hc2⟩ := hc
    cases e : o.fl with
    | none => exact absurd e (hz0 hc1)
    | some f =>
      have hcc : ((A.setFl (some f)).setR o.spf o.rd o.v).cc = none := by
        unfold St.setR St.setFl
        rw [ite_eq_right hc2]
        rfl
      rw [hcc]
      intro c hc
      rw [Option.map_eq_some_iff] at hc
      obtain ⟨c1, h1, rfl⟩ := hc
      have hfl : ((A.setFl (some f)).setR o.spf o.rd o.v).fl = f.map (·.dropReg o.rd.toNat) := by
        unfold St.setR St.setFl
        rw [ite_eq_right hc2]
        rfl
      rw [hfl, Option.map_eq_some_iff] at h1
      obtain ⟨c2, rfl, rfl⟩ := h1
      obtain ⟨x', y', k1, k2, k3⟩ := hz hc1 c2 e
      have hcells : ((A.setFl (some (some c2))).setR o.spf o.rd o.v).cells = A.cells := by
        unfold St.setR St.setFl
        rw [ite_eq_right hc2]
        rfl
      have hm : (wrR (s.setNzcv n) o.spf o.rd x).mem = s.mem := by
        unfold wrR
        split
        · unfold State.writeGprSp; simp only []; split <;> rfl
        · exact write_mem _ _ _ _
      have hg (k : Nat) (hk : k ≠ o.rd.toNat) : gpr (wrR (s.setNzcv n) o.spf o.rd x) k = gpr s k := by
        unfold wrR
        split
        · rw [writeGprSp_eq _ _ _ _ hc2]; exact gpr_write_ne _ _ _ _ _ hk
        · exact gpr_write_ne _ _ _ _ _ hk
      have hs : gpr (wrR (s.setNzcv n) o.spf o.rd x) o.rd.toNat = x := by
        unfold wrR
        split
        · rw [writeGprSp_eq _ _ _ _ hc2]; exact gpr_write_self _ _ _ _ hc2
        · exact gpr_write_self _ _ _ _ hc2
      have k4 := holds_drop (r := o.rd.toNat) k1 hm hg
      have hn : (wrR (s.setNzcv n) o.spf o.rd x).nzcv = n := by
        unfold wrR
        split
        · unfold State.writeGprSp; simp only []; split <;> rfl
        · exact write_nzcv _ _ _ _
      have goal : Cmp.Holds R (wrR (s.setNzcv n) o.spf o.rd x) A.cells n { c2.dropReg o.rd.toNat with rz := some o.rd.toNat } x' y' :=
        ⟨k4.fl, k4.a, k4.b, k4.ra, k4.rb, k4.ca, k4.cb, fun r hr => by
          cases hr
          exact ⟨k2, by rw [hs]; exact k3⟩⟩
      refine ⟨x', y', ?_⟩
      rw [hn]
      rw [← hcells] at goal
      exact goal
  · exact g2

theorem of64_ext (w : Width) (b : BitVec 64) : of64 w (~~~b) = of64 w (~~~(zx w (of64 w b))) := by
  rw [of64_not, of64_not, of64_zx]

theorem awc_cut (w : Width) (a b : BitVec 64) (c : Bool) : addWithCarry w a b c = addWithCarry w (zx w (of64 w a)) (zx w (of64 w b)) c := by
  cases w with
  | x => rfl
  | w =>
    have e (v : BitVec 64) : (zx .w (of64 .w v)).setWidth 32 = v.setWidth 32 := of64_zx .w _
    unfold addWithCarry
    simp only [e]

theorem awc_not (w : Width) (a b : BitVec 64) : addWithCarry w a (~~~b) true = addWithCarry w (zx w (of64 w a)) (~~~(zx w (of64 w b))) true := by
  rw [awc_cut w a, of64_ext, awc_cut w (zx w (of64 w a)) (~~~(zx w (of64 w b))), of64_zx]

def isSub : AddSubOp → Bool
  | .sub | .subs => true
  | _ => false

theorem addSub_val (op : AddSubOp) (w : Width) (a b : BitVec 64) :
    evalAddSub op w a b = (zx w (if isSub op then of64 w a - of64 w b else of64 w a + of64 w b),
      if op.setsFlags then some (if isSub op then subFlags (of64 w a) (of64 w b) else addFlags (of64 w a) (of64 w b)) else none) := by
  have h1 : addWithCarry w a b false = (zx w (of64 w a + of64 w b), addFlags (of64 w a) (of64 w b)) := by rw [awc_cut]; exact awc_add w _ _
  have h2 : addWithCarry w a (~~~b) true = (zx w (of64 w a - of64 w b), subFlags (of64 w a) (of64 w b)) := by rw [awc_not]; exact awc_sub w _ _
  cases op <;> simp only [evalAddSub, h1, h2] <;> rfl

theorem add_as_sub {n : Nat} (hn : 0 < n) (x y : BitVec n) (h0 : 0 < y.toNat) (h1 : y.toNat < 2 ^ (n - 1)) : x + y = x - -y ∧ addFlags x y = subFlags x (-y) := by
  have e : x + y = x - -y := by rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]
  refine ⟨e, ?_⟩
  have hp : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
  have hx := x.isLt
  have ny : (-y).toNat = 2 ^ n - y.toNat := by rw [BitVec.toNat_neg, Nat.mod_eq_of_lt (by omega)]
  have iy : y.toInt = y.toNat := by rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  have iny : (-y).toInt = -(y.toNat : Int) := by rw [BitVec.toInt_eq_toNat_cond, ny]; split <;> omega
  unfold addFlags subFlags
  rw [← e]
  congr 1
  · rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    constructor
    · intro h
      have : x - -y = 0#n := by rw [← e]; exact h
      exact BitVec.sub_eq_iff_eq_add.mp this |>.trans (BitVec.zero_add _)
    · intro h
      rw [e, h, BitVec.sub_self]
  · unfold BitVec.uaddOverflow BitVec.ule
    rw [ny]
    rw [decide_eq_decide]
    omega
  · unfold BitVec.saddOverflow BitVec.ssubOverflow
    rw [iy, iny, Int.sub_neg]

def turn (op : AddSubOp) (b : BitVec 64) : AddSubOp × BitVec 64 := if op = .adds ∧ 0 < b.toNat ∧ b.toNat < 2147483648 then (.subs, -b) else (op, b)

theorem turn_ok (op : AddSubOp) (w : Width) (a b : BitVec 64) : evalAddSub (turn op b).1 w a (turn op b).2 = evalAddSub op w a b ∧ (turn op b).1.setsFlags = op.setsFlags := by
  unfold turn
  split
  · next h =>
    obtain ⟨rfl, h0, h1⟩ := h
    refine ⟨?_, rfl⟩
    have hb : (of64 w b).toNat = b.toNat := by
      cases w
      · show (b.setWidth 32).toNat = _
        rw [BitVec.toNat_setWidth]
        omega
      · rfl
    have hneg : of64 w (-b) = -(of64 w b) := by
      cases w
      · show (-b).setWidth 32 = -(b.setWidth 32)
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_neg]
        omega
      · rfl
    have k := add_as_sub (by cases w <;> decide) (of64 w a) (of64 w b) (by rw [hb]; exact h0) (by rw [hb]; cases w; exact h1; exact Nat.lt_trans h1 (by decide))
    rw [addSub_val, addSub_val]
    simp only [isSub, AddSubOp.setsFlags, ite_true, Bool.false_eq_true, ite_false, hneg]
    rw [← k.1, k.2]
  · exact ⟨rfl, rfl⟩
theorem mask_mem (w : Width) (v : BitVec 64) : maskMemWidth (mwOf w) v = zx w (of64 w v) := by cases w <;> rfl

def cellOf (A : St) (r : Reg) : Option Int := (A.cp.find? (fun p => p.1 == r.toNat)).map (·.2)

theorem cellOf_ok {D : Nat} {R : Roots} {A : St} {s : State} (h : Good D R A s) (r : Reg) (w : Width) :
    OnPlace (fun v => of64 w v = of64 w (gpr s r.toNat)) R s A.cells (mwOf w) (cellOf A r) := by
  unfold OnPlace
  split
  · trivial
  · next o ho =>
    unfold cellOf at ho
    rw [Option.map_eq_some_iff] at ho
    obtain ⟨p, hp, rfl⟩ := ho
    have h1 := List.mem_of_find?_eq_some hp
    have h2 := List.find?_some hp
    simp only [beq_iff_eq] at h2
    intro c hc h3 h4 v hv
    have := (h.cp p h1).2 c hc h3 v hv
    rw [this, h4, h2, mask_mem, of64_zx]

def regOf (r : Reg) : Option Nat := if r = 31#5 then none else some r.toNat

def sumA (al : Als) (op : AddSubOp) (w : Width) (a b : AV) : AV := cut al w (if isSub op then a.sub al b else a.add al b)

theorem sumA_ok {al : Als} {R : Roots} (hR : ROk al R) {op : AddSubOp} {w : Width} {a b : AV} {x y : BitVec 64} (ha : a.Has R (zx w (of64 w x)))
    (hb : b.Has R (zx w (of64 w y))) : (sumA al op w a b).Has R (zx w (if isSub op then of64 w x - of64 w y else of64 w x + of64 w y)) := by
  unfold sumA
  cases isSub op
  · have h := cut_ok hR (add_ok hR ha hb) w
    rw [of64_add, of64_zx, of64_zx] at h
    exact h
  · have h := cut_ok hR (sub_ok hR ha hb) w
    rw [of64_sub, of64_zx, of64_zx] at h
    exact h

def addOut (al : Als) (op : AddSubOp) (w : Width) (rd : Reg) (spf : Bool) (a b : AV) (ra rb : Option Nat) (ca cb : Option Int) : Out :=
  { rd := rd, spf := spf, v := sumA al op w a b
    fl := if op.setsFlags then some (if isSub op then some ⟨w, false, a, b, ra, rb, ca, cb, none⟩ else none) else none
    rz := op.setsFlags && isSub op }

theorem addOut_good {al : Als} {D : Nat} {R : Roots} (hR : ROk al R) {A : St} {s : State} (h : Good D R A s) {op : AddSubOp} {w : Width} {rd : Reg}
    {spf : Bool} {a b : AV} {ra rb : Option Nat} {ca cb : Option Int} {x y : BitVec 64}
    (ha : a.Has R (zx w (of64 w x))) (hb : b.Has R (zx w (of64 w y)))
    (h1 : ∀ r, ra = some r → of64 w (gpr s r) = of64 w x) (h2 : ∀ r, rb = some r → of64 w (gpr s r) = of64 w y)
    (h3 : OnPlace (fun v => of64 w v = of64 w x) R s A.cells (mwOf w) ca) (h4 : OnPlace (fun v => of64 w v = of64 w y) R s A.cells (mwOf w) cb) :
    Good D R ((addOut al op w rd spf a b ra rb ca cb).put A)
      (advance (match (evalAddSub op w x y).2 with
        | some f => (wrR s spf rd (evalAddSub op w x y).1).setNzcv f
        | none => wrR s spf rd (evalAddSub op w x y).1)) := by
  rw [addSub_val]
  simp only []
  have hv := sumA_ok hR (op := op) ha hb
  have same : wrR s spf rd (zx w (if isSub op then of64 w x - of64 w y else of64 w x + of64 w y)) =
      (wrR s spf rd (zx w (if isSub op then of64 w x - of64 w y else of64 w x + of64 w y))).setNzcv s.nzcv := by
    rw [wrR_nz]; rfl
  have holds : isSub op = true → ∃ x' y', Cmp.Holds R s A.cells (subFlags (of64 w x) (of64 w y)) ⟨w, false, a, b, ra, rb, ca, cb, none⟩ x' y' ∧
      x' = of64 w x ∧ y' = of64 w y := fun _ =>
    ⟨of64 w x, of64 w y, ⟨rfl, ha, hb, h1, h2, h3, h4, fun _ e => by cases e⟩, rfl, rfl⟩
  cases hs : op.setsFlags
  · simp only [Bool.false_eq_true, ite_false]
    rw [same]
    refine out_good hR.num h (o := addOut al op w rd spf a b ra rb ca cb) hv (fun _ => rfl) (fun f e => ?_) (fun e => ?_) (fun e => ?_)
    · unfold addOut at e
      rw [hs] at e
      cases e
    · unfold addOut at e
      rw [hs] at e
      cases e
    · unfold addOut at e
      rw [hs] at e
      cases e
  · simp only [ite_true]
    refine out_good hR.num h (o := addOut al op w rd spf a b ra rb ca cb) hv (fun e => ?_) (fun f e => ?_) (fun e c hc => ?_) (fun _ e => ?_)
    · unfold addOut at e
      rw [hs] at e
      cases e
    · unfold addOut at e
      rw [hs] at e
      cases e
      intro c hc
      split at hc
      · next hsub =>
        cases hc
        obtain ⟨x', y', k, rfl, rfl⟩ := holds hsub
        rw [ite_eq_left hsub]
        exact ⟨_, _, k⟩
      · cases hc
    · unfold addOut at e hc
      rw [hs] at hc
      simp only [ite_true] at hc
      split at hc
      · next hsub =>
        cases hc
        obtain ⟨x', y', k, rfl, rfl⟩ := holds hsub
        rw [ite_eq_left hsub, ite_eq_left hsub]
        exact ⟨_, _, k, rfl, rfl⟩
      · cases hc
    · unfold addOut at e
      rw [hs] at e
      cases e

def extA (al : Als) (a : AV) (x : ExtendKind) (k : Nat) : AV :=
  AV.shl al (match x with
    | .uxtb => a.zext al 8
    | .uxth => a.zext al 16
    | .uxtw => a.zext al 32
    | .uxtx => a
    | .sxtb => a.sext al 8
    | .sxth => a.sext al 16
    | .sxtw => a.sext al 32
    | .sxtx => a) k

theorem extA_ok {al : Als} {R : Roots} (hR : ROk al R) {a : AV} {v : BitVec 64} (h : a.Has R v) (x : ExtendKind) (k : Nat) :
    (extA al a x k).Has R (applyExtend v x k) := by
  unfold extA applyExtend
  apply shl_ok hR
  have z (n : Nat) (hn : n ≤ 64) : ((v.setWidth n).setWidth 64 : BitVec 64).toNat = v.toNat % 2 ^ n := by
    simp only [BitVec.toNat_setWidth]
    refine Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.pow_le_pow_right (by decide) hn))
  cases x <;> simp only []
  · exact zext_ok hR h 8 (z 8 (by decide))
  · exact zext_ok hR h 16 (z 16 (by decide))
  · exact zext_ok hR h 32 (z 32 (by decide))
  · exact h
  · exact sext_ok hR h 8 (by decide) (by decide)
  · exact sext_ok hR h 16 (by decide) (by decide)
  · exact sext_ok hR h 32 (by decide) (by decide)
  · exact h

def shA (al : Als) (w : Width) (a : AV) (o : ShiftKind) (k : Nat) : AV :=
  let k := k % w.bits
  if k = 0 then a
  else match o with
    | .lsl => cut al w (a.shl al k)
    | .lsr => a.shr k
    | .asr => if pos w a then a.shr k else if w = .x then a.sar k else cut al w top
    | .ror => cut al w top

theorem cut_top {al : Als} {R : Roots} (hR : ROk al R) (w : Width) (x : BitVec w.bits) : (cut al w top).Has R (zx w x) := by
  have h := cut_ok hR (has_top hR.num (zx w x)) w
  rw [of64_zx] at h
  exact h

theorem shA_ok {al : Als} {R : Roots} (hR : ROk al R) {w : Width} {a : AV} {v : BitVec w.bits} (h : a.Has R (zx w v)) (o : ShiftKind) (k : Nat) :
    (shA al w a o k).Has R (applyShift w o (zx w v) k) := by
  rw [shift_eq]
  unfold shA
  simp only []
  generalize hj : k % w.bits = j
  have hj' : j < w.bits := by rw [← hj]; exact Nat.mod_lt _ (by cases w <;> decide)
  by_cases h0 : j = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    exact h
  · rw [ite_eq_right h0, ite_eq_right h0]
    have hr : zx w (v >>> j) = (zx w v) >>> j := by
      apply BitVec.eq_of_toNat_eq
      rw [zx_toNat, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, zx_toNat]
    cases o with
    | lsl =>
      show (cut al w (a.shl al j)).Has R (zx w (v <<< j))
      have h1 := cut_ok hR (shl_ok hR h j) w
      have e : of64 w (zx w v <<< j) = v <<< j := by
        cases w
        · have k1 (v : BitVec 32) : ((v.setWidth 64) <<< j).setWidth 32 = v <<< j := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
            rw [Nat.mod_mod_of_dvd _ (by decide), Nat.mul_mod, Nat.mod_mod_of_dvd _ (by decide), ← Nat.mul_mod]
          exact k1 v
        · rfl
      rw [e] at h1
      exact h1
    | lsr =>
      show (a.shr j).Has R (zx w (v >>> j))
      rw [hr]
      exact shr_ok hR.num h j
    | asr =>
      show (if pos w a then a.shr j else if w = .x then a.sar j else cut al w top).Has R (zx w (v.sshiftRight j))
      split
      · next hp =>
        have h1 := pos_ok hR.num hp h
        have hm : v.msb = false := by
          rw [BitVec.msb_eq_toInt]
          rw [h1.2.2]
          exact decide_eq_false (by omega)
        rw [BitVec.sshiftRight_eq_of_msb_false hm, hr]
        exact shr_ok hR.num h j
      · split
        · next e =>
          subst e
          exact sar_ok hR.num h j
        · exact cut_top hR w _
    | ror => exact cut_top hR w _

end A64Safe.Ub

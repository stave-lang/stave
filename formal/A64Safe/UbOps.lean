import A64Safe.UbVals
import A64Run.AnyOk

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Ub

open A64 A64Run

def valOut (rd : Reg) (v : AV) : Out := { rd := rd, v := v }

theorem valOut_good {D : Nat} {R : Roots} (hR : R .num = 0) {A : St} {s : State} (h : Good D R A s) {rd : Reg} {w : Width} {v : AV} {x : BitVec 64}
    (hv : v.Has R (zx w (of64 w x))) : Good D R ((valOut rd v).put A) (advance (s.writeGpr rd w x)) := by
  have e : s.writeGpr rd w x = (wrR s false rd (zx w (of64 w x))).setNzcv s.nzcv := by
    rw [wrR_nz, write_x]
    rfl
  rw [e]
  exact out_good hR h (o := valOut rd v) hv (fun _ => rfl) (fun f e => by cases e) (fun e => by cases e) (fun e => by cases e)

def movkVal (w : Width) (a : BitVec 64) (imm : BitVec 16) (hw : BitVec 2) : BitVec 64 :=
  State.maskWidth w ((a &&& ~~~(0xffff#64 <<< (hw.toNat * 16))) ||| (imm.setWidth 64 <<< (hw.toNat * 16)))

def madA (al : Als) (w : Width) (sub : Bool) (a b c : AV) : AV := cut al w (if sub then c.sub al (a.mul al b) else c.add al (a.mul al b))

def longA (al : Als) (A : St) (s : Bool) (rn rm ra : Reg) : AV :=
  let e (r : Reg) : AV := let a := cut al .w (rdA A r); if s then a.sext al 32 else a.zext al 32
  (rdA A ra).add al ((e rn).mul al (e rm))

def selA (al : Als) (A B : St) (op : CondSelOp) (w : Width) (rn rm : Reg) : AV :=
  let a := cut al w (rdA A rn)
  let b := cut al w (rdA B rm)
  a.join al (match op with
    | .csel => b
    | .csinc => cut al w (b.add al (lit 1))
    | .csneg => cut al w (AV.sub al (lit 0) b)
    | .csinv => if b = lit 0 then fetch w (~~~0#64) else cut al w top)

def chain (A : St) (c : Cmp) (k : Cond) (imm : BitVec 4) : St :=
  match A.cc, A.fl with
  | none, some c0 => { A with fl := some c, cc := some (c0, k, imm) }
  | _, _ => { A with fl := none, cc := none }

def aluStep (al : Als) (A : St) : Instr → Option St
  | .movWide op w rd imm hw =>
    let sh := imm.setWidth 64 <<< (hw.toNat * 16)
    match op with
    | .movz => some ((valOut rd (fetch w sh)).put A)
    | .movn => some ((valOut rd (fetch w (~~~sh))).put A)
    | .movk =>
      match known (cut al w (rdA A rd)) with
      | some a => some ((valOut rd (fetch w (movkVal w a imm hw))).put A)
      | none => some ((valOut rd (cut al w top)).put A)
  | .addSubImm op w rd rn imm sh =>
    let b : BitVec 64 := if sh then imm.setWidth 64 <<< 12 else imm.setWidth 64
    some ((addOut al (turn op b).1 w rd (!op.setsFlags) (cut al w (rdS A rn)) (fetch w (turn op b).2) (srcS A rn).1 none (srcS A rn).2 none).put A)
  | .addSubReg op w rd rn rm sh k =>
    some ((addOut al op w rd false (cut al w (rdA A rn)) (shA al w (cut al w (rdA A rm)) sh k.toNat) (regOf rn) (if k = 0#6 then regOf rm else none) (cellOf A rn)
      (if k = 0#6 then cellOf A rm else none)).put A)
  | .addSubExt op w rd rn rm x k =>
    some ((addOut al op w rd (!op.setsFlags) (cut al w (rdS A rn)) (cut al w (extA al (cut al w (rdA A rm)) x k.toNat)) (srcS A rn).1 none (srcS A rn).2 none).put A)
  | .logicImm op w rd rn n immr imms =>
    match decodeBitMasks n imms immr true w with
    | none => none
    | some (m, _) => some ((logOut al op w rd (!op.setsFlags) (cut al w (rdA A rn)) (fetch w m) (regOf rn) (cellOf A rn)).put A)
  | .logicReg op w rd rn rm sh k =>
    some ((logOut al op w rd false (cut al w (rdA A rn)) (shA al w (cut al w (rdA A rm)) sh k.toNat) (regOf rn) (cellOf A rn)).put A)
  | .bitfield op w rd rn n immr imms =>
    if (w == .w && (immr.getLsbD 5 || imms.getLsbD 5)) = true then none
    else
      match decodeBitMasks n imms immr false w with
      | none => none
      | some (m, t) =>
        if masksOk w immr.toNat imms.toNat m t = true then
          match op with
          | .ubfm => some ((valOut rd (fieldA al w (cut al w (rdA A rn)) immr.toNat imms.toNat)).put A)
          | .sbfm => some ((valOut rd (signA al w (cut al w (rdA A rn)) immr.toNat imms.toNat)).put A)
          | .bfm => some ((valOut rd (cut al w top)).put A)
        else none
  | .shiftReg op w rd rn rm =>
    match known (cut al w (rdA A rm)) with
    | some k => some ((valOut rd (cut al w (shA al w (cut al w (rdA A rn)) op k.toNat))).put A)
    | none => some ((valOut rd (cut al w top)).put A)
  | .madd w rd rn rm ra => some ((valOut rd (madA al w false (cut al w (rdA A rn)) (cut al w (rdA A rm)) (cut al w (rdA A ra)))).put A)
  | .msub w rd rn rm ra => some ((valOut rd (madA al w true (cut al w (rdA A rn)) (cut al w (rdA A rm)) (cut al w (rdA A ra)))).put A)
  | .umaddl rd rn rm ra => some ((valOut rd (longA al A false rn rm ra)).put A)
  | .smaddl rd rn rm ra => some ((valOut rd (longA al A true rn rm ra)).put A)
  | .udiv w rd rn rm => some ((valOut rd ((cut al w (rdA A rn)).div (cut al w (rdA A rm)))).put A)
  | .condSel op w rd rn rm c => some ((valOut rd (selA al (A.learn c true) (A.learn c false) op w rn rm)).put A)
  | .condCmpReg true w rn rm imm c =>
    some (chain A ⟨w, false, cut al w (rdA A rn), cut al w (rdA A rm), regOf rn, regOf rm, cellOf A rn, cellOf A rm, none⟩ c imm)
  | .condCmpImm true w rn k imm c =>
    some (chain A ⟨w, false, cut al w (rdA A rn), fetch w (k.setWidth 64), regOf rn, none, cellOf A rn, none, none⟩ c imm)
  | _ => none

theorem wr_if (s : State) (op : Bool) (rd : Reg) (w : Width) (x : BitVec 64) (hx : x = zx w (of64 w x)) :
    (if op then s.writeGpr rd w x else s.writeGprSp rd w x) = wrR s (!op) rd x := by
  unfold wrR
  cases op
  · simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
    rw [writeSp_x, ← hx]
  · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    rw [write_x, ← hx]

theorem match_wr (o : Option Nzcv) (a b : State) (h : a = b) : (match o with | some f => a.setNzcv f | none => a) = (match o with | some f => b.setNzcv f | none => b) := by
  rw [h]

theorem maddl_ok {al : Als} {D : Nat} {R : Roots} (hR : ROk al R) {A : St} {s : State} (h : Good D R A s) (sg : Bool) (rn rm ra : Reg) :
    (longA al A sg rn rm ra).Has R (s.readGpr ra .x +
      (if sg then ((s.readGpr rn .w).setWidth 32).signExtend 64 else ((s.readGpr rn .w).setWidth 32).setWidth 64) *
      (if sg then ((s.readGpr rm .w).setWidth 32).signExtend 64 else ((s.readGpr rm .w).setWidth 32).setWidth 64)) := by
  have e (r : Reg) : (if sg then (cut al .w (rdA A r)).sext al 32 else (cut al .w (rdA A r)).zext al 32).Has R
      (if sg then ((s.readGpr r .w).setWidth 32).signExtend 64 else ((s.readGpr r .w).setWidth 32).setWidth 64) := by
    have k := cutA_ok hR h .w r
    cases sg
    · simp only [Bool.false_eq_true, ite_false]
      refine zext_ok hR k 32 ?_
      simp only [BitVec.toNat_setWidth]
      omega
    · simp only [ite_true]
      exact sext_ok hR k 32 (by decide) (by decide)
  unfold longA
  exact add_ok hR (by rw [readX_eq]; exact rdA_ok hR.num h ra) (mul_ok hR (e rn) (e rm))

theorem mad_ok {al : Als} {R : Roots} (hR : ROk al R) {w : Width} {sub : Bool} {a b c : AV} {x y z : BitVec 64} (ha : a.Has R x) (hb : b.Has R y) (hc : c.Has R z) :
    (madA al w sub a b c).Has R (zx w (of64 w (if sub then z - x * y else z + x * y))) := by
  unfold madA
  cases sub
  · exact cut_ok hR (add_ok hR hc (mul_ok hR ha hb)) w
  · exact cut_ok hR (sub_ok hR hc (mul_ok hR ha hb)) w

theorem udiv_nat (w : Width) (a b : BitVec 64) (ha : a = zx w (of64 w a)) (hb : b = zx w (of64 w b)) :
    zx w (of64 w (evalUdiv w a b)) = evalUdiv w a b ∧ (evalUdiv w a b).toNat = a.toNat / b.toNat := by
  have h := udiv_eq w (of64 w a) (of64 w b)
  rw [← ha, ← hb] at h
  have h' : evalUdiv w a b = zx w (of64 w a / of64 w b) := h
  rw [h', of64_zx]
  refine ⟨rfl, ?_⟩
  rw [zx_toNat, BitVec.toNat_udiv]
  conv => rhs; rw [ha, hb, zx_toNat, zx_toNat]

theorem read_cut (s : State) (r : Reg) (w : Width) : s.readGpr r w = zx w (of64 w (s.readGpr r w)) := by
  rw [readGpr_eq, of64_zx]

theorem selA_ok {al : Als} {D : Nat} {R : Roots} (hR : ROk al R) {A : St} {s : State} (h : Good D R A s) (op : CondSelOp) (w : Width) (rn rm : Reg) (c : Cond) :
    (selA al (A.learn c true) (A.learn c false) op w rn rm).Has R (zx w (of64 w (if Nzcv.condHolds c s.nzcv then s.readGpr rn w else
      match op with
      | .csel => s.readGpr rm w
      | .csinc => State.maskWidth w (s.readGpr rm w + 1#64)
      | .csinv => State.maskWidth w (~~~(s.readGpr rm w))
      | .csneg => State.maskWidth w (0#64 - s.readGpr rm w)))) := by
  unfold selA
  simp only []
  apply join_ok hR
  cases hc : Nzcv.condHolds c s.nzcv with
  | true =>
    left
    simp only [ite_true]
    rw [← read_cut]
    exact cutA_ok hR (learn_good hR.num h hc) w rn
  | false =>
    right
    simp only [Bool.false_eq_true, ite_false]
    have hb := cutA_ok hR (learn_good hR.num h hc) w rm
    have one : (lit 1).Has R 1#64 := has_lit hR.num 1 _ ⟨0, rfl⟩
    have zero : (lit 0).Has R 0#64 := has_lit hR.num 0 _ ⟨0, rfl⟩
    cases op with
    | csel =>
      simp only []
      rw [← read_cut]
      exact hb
    | csinc =>
      simp only [maskWidth_eq, of64_zx]
      exact cut_ok hR (add_ok hR hb one) w
    | csneg =>
      simp only [maskWidth_eq, of64_zx]
      exact cut_ok hR (sub_ok hR zero hb) w
    | csinv =>
      simp only [maskWidth_eq, of64_zx]
      split
      · next e =>
        rw [e] at hb
        rw [lit0_ok hR.num hb]
        exact fetch_ok hR.num w _
      · exact cut_top hR w _

theorem chain_good {D : Nat} {R : Roots} {A : St} {s : State} (h : Good D R A s) {c : Cmp} {k : Cond} {imm : BitVec 4} {x y : BitVec c.w.bits}
    (hc : c.Holds R s A.cells (subFlags x y) x y) :
    Good D R (chain A c k imm) (s.setNzcv (if Nzcv.condHolds k s.nzcv then subFlags x y else Nzcv.ofBitVec imm)) := by
  unfold chain
  split
  · next c0 h1 h2 =>
    refine good_fl h ?_
    have hf := h.fl
    rw [h1, h2] at hf
    exact ⟨s.nzcv, subFlags x y, hf c0 rfl, fun c' e => by cases e; exact ⟨x, y, hc⟩, rfl⟩
  · exact good_fl h (fun c e => by cases e)

theorem ror_cut (w : Width) (src : BitVec 64) (hs : src = zx w (of64 w src)) (r : Nat) : of64 w (applyShift w .ror src r) = rorr (of64 w src) r := by
  conv => lhs; rw [hs]
  rw [ror_eq, of64_zx]

theorem addSub_fix (op : AddSubOp) (w : Width) (a b : BitVec 64) : (evalAddSub op w a b).1 = zx w (of64 w (evalAddSub op w a b).1) := by
  rw [addSub_val, of64_zx]

theorem logic_fix (op : LogicOp) (w : Width) (a b : BitVec 64) : (evalLogic op w a b).1 = zx w (of64 w (evalLogic op w a b).1) := by
  rw [(logic_val op w a b).1, of64_zx]

theorem awc_sub2 (w : Width) (a b : BitVec 64) : (addWithCarry w a (~~~b) true).2 = subFlags (of64 w a) (of64 w b) := by
  rw [awc_not]
  exact congrArg Prod.snd (awc_sub w _ _)

theorem ccmp_reg (s : State) (raw : BitVec 32) (w : Width) (rn rm : Reg) (imm : BitVec 4) (c : Cond) :
    execInstr s raw (.condCmpReg true w rn rm imm c) = .next ((s.setNzcv (if Nzcv.condHolds c s.nzcv then
      subFlags (of64 w (s.readGpr rn w)) (of64 w (s.readGpr rm w)) else Nzcv.ofBitVec imm)).setPc (s.pc + 4#64)) := by
  rw [← awc_sub2]
  rfl

theorem ccmp_imm (s : State) (raw : BitVec 32) (w : Width) (rn : Reg) (k : BitVec 5) (imm : BitVec 4) (c : Cond) :
    execInstr s raw (.condCmpImm true w rn k imm c) = .next ((s.setNzcv (if Nzcv.condHolds c s.nzcv then
      subFlags (of64 w (s.readGpr rn w)) (of64 w (k.setWidth 64)) else Nzcv.ofBitVec imm)).setPc (s.pc + 4#64)) := by
  rw [← awc_sub2]
  rfl

theorem dst_reg {r : Reg} {b b' : Bool} {k : Nat} (h : some (r, b) = some (BitVec.ofNat 5 k, b')) : r.toNat = k % 32 := by
  have h1 := congrArg (fun o => o.map (fun p => p.1.toNat)) h
  simp only [Option.map_some, Option.some.injEq, BitVec.toNat_ofNat] at h1
  exact h1

theorem holds_mk {R : Roots} {s : State} {l : List Cell} {w : Width} {a b : AV} {ra rb : Option Nat} {ca cb : Option Int} {x y : BitVec w.bits}
    (ha : a.Has R (zx w x)) (hb : b.Has R (zx w y)) (h1 : ∀ r, ra = some r → of64 w (gpr s r) = x) (h2 : ∀ r, rb = some r → of64 w (gpr s r) = y)
    (h3 : OnPlace (fun v => of64 w v = x) R s l (mwOf w) ca) (h4 : OnPlace (fun v => of64 w v = y) R s l (mwOf w) cb) :
    Cmp.Holds R s l (subFlags x y) ⟨w, false, a, b, ra, rb, ca, cb, none⟩ x y :=
  ⟨rfl, ha, hb, h1, h2, h3, h4, fun _ e => by cases e⟩

theorem chain_mk {D : Nat} {R : Roots} {A : St} {s : State} (h : Good D R A s) (k : Cond) (imm : BitVec 4) {w : Width} {a b : AV} {ra rb : Option Nat} {ca cb : Option Int} {x y : BitVec w.bits}
    (ha : a.Has R (zx w x)) (hb : b.Has R (zx w y)) (h1 : ∀ r, ra = some r → of64 w (gpr s r) = x) (h2 : ∀ r, rb = some r → of64 w (gpr s r) = y)
    (h3 : OnPlace (fun v => of64 w v = x) R s A.cells (mwOf w) ca) (h4 : OnPlace (fun v => of64 w v = y) R s A.cells (mwOf w) cb) :
    Good D R (chain A ⟨w, false, a, b, ra, rb, ca, cb, none⟩ k imm) (s.setNzcv (if Nzcv.condHolds k s.nzcv then subFlags x y else Nzcv.ofBitVec imm)) :=
  chain_good (c := ⟨w, false, a, b, ra, rb, ca, cb, none⟩) h (holds_mk ha hb h1 h2 h3 h4)

theorem cutZ_ok {al : Als} {D : Nat} {R : Roots} (hR : ROk al R) {A : St} {s : State} (h : Good D R A s) (w : Width) (r : Reg) :
    (cut al w (rdA A r)).Has R (zx w (of64 w (s.readGpr r w))) := by
  rw [← read_cut]
  exact cutA_ok hR h w r

theorem aluStep_ok {al : Als} {D : Nat} {R : Roots} (hR : ROk al R) {A A' : St} {s : State} (h : Good D R A s) {i : Instr} (hs : aluStep al A i = some A') (raw : BitVec 32) :
    ∃ t, execInstr s raw i = .next t ∧ t.pc = s.pc + 4#64 ∧ Good D R A' t := by
  have pcs (spf : Bool) (rd : Reg) (x : BitVec 64) (o : Option Nzcv) :
      (match o with | some f => (wrR s spf rd x).setNzcv f | none => wrR s spf rd x).pc = s.pc := by
    have k : (wrR s spf rd x).pc = s.pc := by
      unfold wrR
      split
      · unfold State.writeGprSp; simp only []; split <;> rfl
      · exact write_pc _ _ _ _
    cases o <;> exact k
  have pcv (rd : Reg) (w : Width) (x : BitVec 64) : (advance (s.writeGpr rd w x)).pc = s.pc + 4#64 := by
    show (s.writeGpr rd w x).pc + 4#64 = _
    rw [write_pc]
  have val {rd : Reg} {w : Width} {v : AV} {x : BitVec 64} (hv : v.Has R (zx w (of64 w x))) (he : execInstr s raw i = .next (advance (s.writeGpr rd w x)))
      (hA : (valOut rd v).put A = A') : ∃ t, execInstr s raw i = .next t ∧ t.pc = s.pc + 4#64 ∧ Good D R A' t :=
    ⟨_, he, pcv _ _ _, by rw [← hA]; exact valOut_good hR.num h hv⟩
  cases i with
  | movWide op w rd imm hw =>
    cases op with
    | movz =>
      simp only [aluStep, Option.some.injEq] at hs
      refine val (x := State.maskWidth w (imm.setWidth 64 <<< (hw.toNat * 16))) ?_ rfl hs
      rw [maskWidth_eq, of64_zx]
      exact fetch_ok hR.num w _
    | movn =>
      simp only [aluStep, Option.some.injEq] at hs
      refine val (x := State.maskWidth w (~~~(imm.setWidth 64 <<< (hw.toNat * 16)))) ?_ rfl hs
      rw [maskWidth_eq, of64_zx]
      exact fetch_ok hR.num w _
    | movk =>
      simp only [aluStep] at hs
      split at hs
      · next a ha =>
        simp only [Option.some.injEq] at hs
        have hk := known_ok hR.num ha (cutA_ok hR h w rd)
        refine val (x := movkVal w (s.readGpr rd w) imm hw) ?_ rfl hs
        rw [hk]
        exact fetch_ok hR.num w _
      · simp only [Option.some.injEq] at hs
        exact val (cut_top hR w _) rfl hs
  | addSubImm op w rd rn imm sh =>
    simp only [aluStep, Option.some.injEq] at hs
    generalize hb : (if sh = true then imm.setWidth 64 <<< 12 else imm.setWidth 64 : BitVec 64) = b at hs
    have k := srcS_ok h rn w
    have g := addOut_good hR h (op := (turn op b).1) (w := w) (rd := rd) (spf := !op.setsFlags) (x := s.readGprSp rn w) (y := (turn op b).2) (rb := none) (cb := none)
      (by have := cutS_ok hR h w rn; rw [readSp_eq] at this ⊢; rw [of64_zx]; exact this) (fetch_ok hR.num w _) k.1 (fun _ e => by cases e) k.2 trivial
    rw [hs, (turn_ok op w _ b).1] at g
    refine ⟨_, ?_, ?_, g⟩
    · show StepOut.next _ = _
      simp only [hb]
      congr 2
      exact match_wr _ _ _ (wr_if s op.setsFlags rd w _ (addSub_fix _ _ _ _))
    · show _ + 4#64 = _
      exact congrArg (· + 4#64) (pcs _ _ _ _)
  | addSubReg op w rd rn rm sh k =>
    simp only [aluStep, Option.some.injEq] at hs
    have k1 := srcA_ok h rn w
    have k2 := srcA_ok h rm w
    have hsh := shA_ok hR (w := w) (v := of64 w (s.readGpr rm w)) (by rw [← read_cut]; exact cutA_ok hR h w rm) sh k.toNat
    rw [← read_cut] at hsh
    have hcut : applyShift w sh (s.readGpr rm w) k.toNat = zx w (of64 w (applyShift w sh (s.readGpr rm w) k.toNat)) := by
      rw [read_cut s rm w, shift_eq, of64_zx]
    have h0 : k = 0#6 → applyShift w sh (s.readGpr rm w) k.toNat = s.readGpr rm w := by
      intro e
      subst e
      rw [read_cut s rm w, shift_eq]
      rw [ite_eq_left (by cases w <;> rfl)]
    have g := addOut_good hR h (op := op) (w := w) (rd := rd) (spf := false) (x := s.readGpr rn w) (y := applyShift w sh (s.readGpr rm w) k.toNat)
      (rb := if k = 0#6 then regOf rm else none) (cb := if k = 0#6 then cellOf A rm else none)
      (by rw [← read_cut]; exact cutA_ok hR h w rn) (by rw [← hcut]; exact hsh) k1.1
      (fun r e => by
        split at e
        · next e0 => rw [h0 e0]; exact k2.1 r e
        · cases e) k1.2
      (by
        split
        · next e0 => rw [h0 e0]; exact k2.2
        · trivial)
    rw [hs] at g
    refine ⟨_, ?_, ?_, g⟩
    · show StepOut.next _ = _
      congr 2
      refine match_wr _ _ _ ?_
      unfold wrR
      simp only [Bool.false_eq_true, ite_false]
      rw [write_x]
      exact congrArg (s.writeGpr rd .x) (addSub_fix _ _ _ _).symm
    · show _ + 4#64 = _
      exact congrArg (· + 4#64) (pcs _ _ _ _)
  | addSubExt op w rd rn rm x k =>
    simp only [aluStep, Option.some.injEq] at hs
    have k1 := srcS_ok h rn w
    have hx := cut_ok hR (extA_ok hR (cutA_ok hR h w rm) x k.toNat) w
    have g := addOut_good hR h (op := op) (w := w) (rd := rd) (spf := !op.setsFlags) (x := s.readGprSp rn w) (y := applyExtend (s.readGpr rm w) x k.toNat) (rb := none) (cb := none)
      (by have := cutS_ok hR h w rn; rw [readSp_eq] at this ⊢; rw [of64_zx]; exact this) hx k1.1 (fun _ e => by cases e) k1.2 trivial
    rw [hs] at g
    refine ⟨_, ?_, ?_, g⟩
    · show StepOut.next _ = _
      congr 2
      exact match_wr _ _ _ (wr_if s op.setsFlags rd w _ (addSub_fix _ _ _ _))
    · show _ + 4#64 = _
      exact congrArg (· + 4#64) (pcs _ _ _ _)
  | logicImm op w rd rn n immr imms =>
    simp only [aluStep] at hs
    split at hs
    · cases hs
    · next m t hm =>
      simp only [Option.some.injEq] at hs
      have k1 := srcA_ok h rn w
      have g := logOut_good hR h (op := op) (w := w) (rd := rd) (spf := !op.setsFlags) (x := s.readGpr rn w) (y := m)
        (by rw [← read_cut]; exact cutA_ok hR h w rn) (fetch_ok hR.num w m) k1.1 k1.2
      rw [hs] at g
      refine ⟨_, ?_, ?_, g⟩
      · show (match decodeBitMasks n imms immr true w with | none => _ | some (wmask, _) => _) = _
        rw [hm]
        show StepOut.next _ = _
        congr 2
        exact match_wr _ _ _ (wr_if s op.setsFlags rd w _ (logic_fix _ _ _ _))
      · show _ + 4#64 = _
        exact congrArg (· + 4#64) (pcs _ _ _ _)
  | logicReg op w rd rn rm sh k =>
    simp only [aluStep, Option.some.injEq] at hs
    have k1 := srcA_ok h rn w
    have hsh := shA_ok hR (w := w) (v := of64 w (s.readGpr rm w)) (by rw [← read_cut]; exact cutA_ok hR h w rm) sh k.toNat
    rw [← read_cut] at hsh
    have hcut : applyShift w sh (s.readGpr rm w) k.toNat = zx w (of64 w (applyShift w sh (s.readGpr rm w) k.toNat)) := by
      rw [read_cut s rm w, shift_eq, of64_zx]
    have g := logOut_good hR h (op := op) (w := w) (rd := rd) (spf := false) (x := s.readGpr rn w) (y := applyShift w sh (s.readGpr rm w) k.toNat)
      (by rw [← read_cut]; exact cutA_ok hR h w rn) (by rw [← hcut]; exact hsh) k1.1 k1.2
    rw [hs] at g
    refine ⟨_, ?_, ?_, g⟩
    · show StepOut.next _ = _
      congr 2
      refine match_wr _ _ _ ?_
      unfold wrR
      simp only [Bool.false_eq_true, ite_false]
      rw [write_x]
      exact congrArg (s.writeGpr rd .x) (logic_fix _ _ _ _).symm
    · show _ + 4#64 = _
      exact congrArg (· + 4#64) (pcs _ _ _ _)
  | bitfield op w rd rn n immr imms =>
    simp only [aluStep] at hs
    split at hs
    · cases hs
    · next hc =>
      split at hs
      · cases hs
      · next m t hm =>
        split at hs
        · next hk =>
          obtain ⟨k1, k2, k3, k4⟩ := masks_inv hk
          have hin := cutA_ok hR h w rn
          rw [read_cut] at hin
          have hrun : ∀ (raw : BitVec 32), ∃ y, execInstr s raw (.bitfield op w rd rn n immr imms) = .next (advance (s.writeGpr rd w y)) := by
            intro raw
            unfold execInstr
            rw [ite_eq_right hc, hm]
            exact ⟨_, rfl⟩
          cases op with
          | bfm =>
            simp only [Option.some.injEq] at hs
            obtain ⟨y, hy⟩ := hrun raw
            exact val (w := w) (cut_top hR w _) hy hs
          | ubfm =>
            simp only [Option.some.injEq] at hs
            have run : execInstr s raw (.bitfield .ubfm w rd rn n immr imms) =
                .next (advance (s.writeGpr rd w (State.maskWidth w (((0#64 &&& ~~~m) ||| (applyShift w .ror (s.readGpr rn w) immr.toNat &&& m)) &&& t)))) := by
              show (if (w == .w && (immr.getLsbD 5 || imms.getLsbD 5)) = true then _ else
                (match decodeBitMasks n imms immr false w with
                  | none => _
                  | some (wmask, tmask) => _)) = _
              rw [ite_eq_right hc, hm]
            refine val (w := w) ?_ run hs
            rw [maskWidth_eq, of64_zx, BitVec.zero_and, BitVec.zero_or, BitVec.and_assoc, of64_and, k3, ror_cut w _ (read_cut s rn w)]
            exact fieldA_ok hR hin k1 k2
          | sbfm =>
            simp only [Option.some.injEq] at hs
            have run : execInstr s raw (.bitfield .sbfm w rd rn n immr imms) =
                .next (advance (s.writeGpr rd w (State.maskWidth w (((if srcBit w (s.readGpr rn w) imms.toNat = true then
                  State.maskWidth w (~~~0#64) else 0#64) &&& ~~~t) |||
                    (((0#64 &&& ~~~m) ||| (applyShift w .ror (s.readGpr rn w) immr.toNat &&& m)) &&& t))))) := by
              show (if (w == .w && (immr.getLsbD 5 || imms.getLsbD 5)) = true then _ else
                (match decodeBitMasks n imms immr false w with
                  | none => _
                  | some (wmask, tmask) => _)) = _
              rw [ite_eq_right hc, hm]
              rfl
            refine val (w := w) ?_ run hs
            rw [maskWidth_eq, of64_zx, sbfm_exec hk (s.readGpr rn w) (read_zx s rn w)]
            exact signA_ok hR hin k1 k2
        · cases hs
  | shiftReg op w rd rn rm =>
    simp only [aluStep] at hs
    split at hs
    · next k hk =>
      simp only [Option.some.injEq] at hs
      have hk' := known_ok hR.num hk (cutA_ok hR h w rm)
      refine val (x := applyShift w op (s.readGpr rn w) (s.readGpr rm w).toNat) ?_ rfl hs
      rw [hk']
      refine cut_ok hR ?_ w
      have g := shA_ok hR (w := w) (v := of64 w (s.readGpr rn w)) (by rw [← read_cut]; exact cutA_ok hR h w rn) op k.toNat
      rw [← read_cut] at g
      exact g
    · simp only [Option.some.injEq] at hs
      exact val (cut_top hR w _) rfl hs
  | madd w rd rn rm ra =>
    simp only [aluStep, Option.some.injEq] at hs
    refine val (x := State.maskWidth w (s.readGpr ra w + s.readGpr rn w * s.readGpr rm w)) ?_ rfl hs
    rw [maskWidth_eq, of64_zx]
    exact mad_ok hR (sub := false) (cutA_ok hR h w rn) (cutA_ok hR h w rm) (cutA_ok hR h w ra)
  | msub w rd rn rm ra =>
    simp only [aluStep, Option.some.injEq] at hs
    refine val (x := State.maskWidth w (s.readGpr ra w - s.readGpr rn w * s.readGpr rm w)) ?_ rfl hs
    rw [maskWidth_eq, of64_zx]
    exact mad_ok hR (sub := true) (cutA_ok hR h w rn) (cutA_ok hR h w rm) (cutA_ok hR h w ra)
  | umaddl rd rn rm ra =>
    simp only [aluStep, Option.some.injEq] at hs
    exact val (w := .x) (maddl_ok hR h false rn rm ra) rfl hs
  | smaddl rd rn rm ra =>
    simp only [aluStep, Option.some.injEq] at hs
    exact val (w := .x) (maddl_ok hR h true rn rm ra) rfl hs
  | udiv w rd rn rm =>
    simp only [aluStep, Option.some.injEq] at hs
    refine val (x := evalUdiv w (s.readGpr rn w) (s.readGpr rm w)) ?_ rfl hs
    have k := udiv_nat w _ _ (read_cut s rn w) (read_cut s rm w)
    rw [k.1]
    exact div_ok hR.num (cutA_ok hR h w rn) (cutA_ok hR h w rm) k.2
  | condSel op w rd rn rm c =>
    simp only [aluStep, Option.some.injEq] at hs
    exact val (selA_ok hR h op w rn rm c) rfl hs
  | condCmpReg isSub w rn rm imm c =>
    cases isSub with
    | false => cases hs
    | true =>
      simp only [aluStep, Option.some.injEq] at hs
      have k1 := srcA_ok h rn w
      have k2 := srcA_ok h rm w
      have g := chain_mk h c imm (cutZ_ok hR h w rn) (cutZ_ok hR h w rm) k1.1 k2.1 k1.2 k2.2
      rw [hs] at g
      exact ⟨_, ccmp_reg s raw w rn rm imm c, rfl, good_pc g (s.pc + 4#64)⟩
  | condCmpImm isSub w rn k imm c =>
    cases isSub with
    | false => cases hs
    | true =>
      simp only [aluStep, Option.some.injEq] at hs
      have k1 := srcA_ok h rn w
      have g := chain_mk h c imm (rb := none) (cb := none) (cutZ_ok hR h w rn) (fetch_ok hR.num w (k.setWidth 64)) k1.1 (fun _ e => by cases e) k1.2 trivial
      rw [hs] at g
      exact ⟨_, ccmp_imm s raw w rn k imm c, rfl, good_pc g (s.pc + 4#64)⟩
  | _ => cases hs

def St.any (al : Als) (A : St) (d : Arm64.Dst) : St :=
  let A := if d.setsFlags then { A with fl := none, cc := none } else A
  match d.gprOf with
  | none => A
  | some (r, b) => if r = 31#5 then A else A.setX r.toNat (if b then top else cut al .w top)

theorem any_good {al : Als} {D : Nat} {R : Roots} (hR : ROk al R) {A : St} {s t : State} (h : Good D R A s) {d : Arm64.Dst} (ho : Only d s t) : Good D R (A.any al d) t := by
  have g0 : Good D R (if d.setsFlags then { A with fl := none, cc := none } else A) (s.setNzcv t.nzcv) := by
    split
    · exact good_fl h (fun c e => by cases e)
    · next e => rw [ho.nzcv (by simpa using e)]; exact good_same h rfl rfl rfl rfl
  have keep (k : Nat) (hk : ∀ b, d.gprOf ≠ some (BitVec.ofNat 5 k, b)) : gpr t k = gpr s k := by
    unfold gpr
    split
    · next hlt => exact ho.gprs ⟨k, hlt⟩ hk
    · rfl
  unfold St.any
  simp only []
  split
  · next e =>
    refine good_same g0 ho.mem ?_ ho.sp rfl
    funext i
    exact ho.gprs i (fun b => by rw [e]; exact fun q => by cases q)
  · next r b e =>
    split
    · next e31 =>
      refine good_same g0 ho.mem ?_ ho.sp rfl
      funext i
      refine ho.gprs i (fun b' => ?_)
      rw [e, e31]
      intro q
      have q1 := dst_reg q
      have := i.isLt
      have : (31#5).toNat = 31 := rfl
      omega
    · next e31 =>
      refine good_set g0 (ne31 e31) ?_ (fun k hk => ?_) ho.sp ho.mem rfl hR.num
      · cases b with
        | true => exact has_top hR.num _
        | false =>
          have hl := ho.low ⟨r.toNat, ne31 e31⟩ (by rw [e]; congr 2; exact (BitVec.ofNat_toNat 5 r ▸ (BitVec.setWidth_eq r).symm))
          have : gpr t r.toNat = zx .w (of64 .w (gpr t r.toNat)) := by
            unfold gpr
            rw [dite_eq_left (ne31 e31)]
            exact hl.symm
          rw [this]
          exact cut_top hR .w _
      · by_cases hk31 : k < 31
        · refine keep k (fun b' => ?_)
          rw [e]
          intro q
          have q1 := dst_reg q
          apply hk
          omega
        · rw [gpr_ge _ _ hk31, gpr_ge _ _ hk31]

end A64Safe.Ub

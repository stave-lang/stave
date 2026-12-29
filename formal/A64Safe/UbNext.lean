import A64Safe.UbEff
import A64Run.Sound

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Ub

open A64 A64Run

abbrev Succ := Option (List (Nat × St))

def Lands (D : Nat) (R : Roots) (base : BitVec 64) (l : List (Nat × St)) (u : State) : Prop :=
  ∃ p, p ∈ l ∧ u.pc = pcOf base p.1 ∧ Good D R p.2 u

def zeroCmp (al : Als) (A : St) (w : Width) (rt : Reg) : Cmp := ⟨w, false, cut al w (rdA A rt), lit 0, regOf rt, none, cellOf A rt, none, none⟩

def St.learnZ (al : Als) (A : St) (w : Width) (rt : Reg) (k : Cond) (b : Bool) : St :=
  { ({ A with fl := some (zeroCmp al A w rt), cc := none } : St).learn k b with fl := none, cc := none }

theorem learnZ_good {al : Als} {D : Nat} {R : Roots} (hR : ROk al R) {A : St} {s : State} (h : Good D R A s) {w : Width} {rt : Reg} {k : Cond} {b : Bool}
    (hk : Nzcv.condHolds k (subFlags (of64 w (s.readGpr rt w)) (0#w.bits)) = b) : Good D R (A.learnZ al w rt k b) s := by
  have k1 := srcA_ok h rt w
  have hc := holds_mk (l := A.cells) (rb := none) (cb := none) (cutZ_ok hR h w rt) (b := lit 0) (y := 0#w.bits)
    (by have := has_lit hR.num 0 (0#64) ⟨0, rfl⟩; cases w <;> exact this) k1.1 (fun _ e => by cases e) k1.2 trivial
  have g1 : Good D R { A with fl := some (zeroCmp al A w rt), cc := none } (s.setNzcv (subFlags (of64 w (s.readGpr rt w)) (0#w.bits))) :=
    good_fl h (fun c e => by cases e; exact ⟨_, _, hc⟩)
  have g2 := learn_good hR.num g1 (k := k) (b := b) hk
  exact good_fl g2 (f := none) (cc := none) (n := s.nzcv) (fun c e => by cases e)

theorem zero_flag (w : Width) (x : BitVec 64) (h : x = zx w (of64 w x)) : Nzcv.condHolds .eq (subFlags (of64 w x) (0#w.bits)) = (x == 0#64) := by
  show (of64 w x == 0#w.bits) = _
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro e
    rw [h, e]
    cases w <;> rfl
  · intro e
    rw [e]
    cases w <;> rfl

theorem sign_flag {n : Nat} (x : BitVec n) (hn : 1 < n) : Nzcv.condHolds .lt (subFlags x (0#n)) = x.msb := by
  show ((x - 0#n).msb != BitVec.ssubOverflow x (0#n)) = _
  have : BitVec.ssubOverflow x (0#n) = false := by
    unfold BitVec.ssubOverflow
    rw [BitVec.toInt_zero, Int.sub_zero]
    have h1 := BitVec.le_toInt x
    have h2 := BitVec.toInt_lt (x := x)
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨by omega, by omega⟩
  rw [this, BitVec.sub_zero]
  cases x.msb <;> rfl

def St.learnBit (al : Als) (A : St) (rt : Reg) (k : Nat) (b : Bool) : St :=
  if k = 63 then A.learnZ al .x rt .lt b else if k = 31 then A.learnZ al .w rt .lt b else A

theorem learnBit_good {al : Als} {D : Nat} {R : Roots} (hR : ROk al R) {A : St} {s : State} (h : Good D R A s) {rt : Reg} {k : Nat} {b : Bool}
    (hb : (s.readGpr rt .x).getLsbD k = b) : Good D R (A.learnBit al rt k b) s := by
  unfold St.learnBit
  split
  · next e =>
    subst e
    refine learnZ_good hR h ?_
    rw [sign_flag _ (by decide), ← hb]
    exact BitVec.msb_eq_getLsbD_last _
  · split
    · next _ e =>
      subst e
      refine learnZ_good hR h ?_
      rw [sign_flag _ (by decide), ← hb]
      show ((s.readGpr rt .w).setWidth 32 : BitVec 32).msb = _
      rw [BitVec.msb_eq_getLsbD_last]
      show ((s.readGpr rt .w).setWidth 32 : BitVec 32).getLsbD 31 = _
      rw [readGpr_eq, readX_eq, BitVec.getLsbD_setWidth]
      show (true && (((gpr s rt.toNat).setWidth 32).setWidth 64 : BitVec 64).getLsbD 31) = _
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth]
      simp
    · exact h

def branch (al : Als) (len i : Nat) (A : St) : Instr → Succ
  | .b imm => (targetI len i (imm.signExtend 64 <<< 2)).map fun t => [(t, A)]
  | .bCond c imm => (targetI len i (imm.signExtend 64 <<< 2)).map fun t => [(t, A.learn c true), (i + 1, A.learn c false)]
  | .cbz w rt imm => (targetI len i (imm.signExtend 64 <<< 2)).map fun t => [(t, A.learnZ al w rt .eq true), (i + 1, A.learnZ al w rt .eq false)]
  | .cbnz w rt imm => (targetI len i (imm.signExtend 64 <<< 2)).map fun t => [(t, A.learnZ al w rt .eq false), (i + 1, A.learnZ al w rt .eq true)]
  | .tbz rt b imm => (targetI len i (imm.signExtend 64 <<< 2)).map fun t => [(t, A.learnBit al rt b.toNat false), (i + 1, A.learnBit al rt b.toNat true)]
  | .tbnz rt b imm => (targetI len i (imm.signExtend 64 <<< 2)).map fun t => [(t, A.learnBit al rt b.toNat true), (i + 1, A.learnBit al rt b.toNat false)]
  | _ => none

theorem lands_two {D : Nat} {R : Roots} {base : BitVec 64} {s u : State} {i t : Nat} {T F : St} {c : Bool} {d : BitVec 64} (hp : s.pc = pcOf base i) (ht : pcOf base i + d = pcOf base t)
    (h1 : c = true → Good D R T s) (h2 : c = false → Good D R F s) (hu : u = if c = true then s.setPc (s.pc + d) else advance s) : Lands D R base [(t, T), (i + 1, F)] u := by
  cases c with
  | true =>
    refine ⟨(t, T), by simp, ?_, ?_⟩
    · rw [hu]
      show s.pc + d = _
      rw [hp, ht]
    · rw [hu]
      exact good_pc (h1 rfl) _
  | false =>
    refine ⟨(i + 1, F), by simp, ?_, ?_⟩
    · rw [hu]
      show s.pc + 4#64 = _
      rw [hp, pc_next]
    · rw [hu]
      exact good_pc (h2 rfl) _

theorem branch_ok {al : Als} {D : Nat} {R : Roots} (hR : ROk al R) {base : BitVec 64} {len i : Nat} {A : St} {s u : State} {w : BitVec 32} {j : Instr} {l : List (Nat × St)}
    (h : Good D R A s) (hp : s.pc = pcOf base i) (hs : branch al len i A j = some l) (ht : took w u (execInstr s w j)) : Lands D R base l u := by
  cases j <;> simp only [branch, Option.map_eq_some_iff] at hs <;> first | (cases hs; done) | (obtain ⟨t, h1, rfl⟩ := hs; have h2 := target_ok h1 base)
  · refine ⟨_, List.mem_singleton.mpr rfl, ?_, ?_⟩
    · have ht : u = s.setPc _ := ht
      rw [ht]
      show s.pc + _ = _
      rw [hp, h2]
    · have ht : u = s.setPc _ := ht
      rw [ht]
      exact good_pc h _
  · next c imm =>
    refine lands_two (c := Nzcv.condHolds c s.nzcv) hp h2 (learn_good hR.num h) (learn_good hR.num h) ?_
    unfold execInstr at ht
    cases hc : Nzcv.condHolds c s.nzcv <;> simp only [hc, ite_true, Bool.false_eq_true, ite_false] at ht ⊢ <;> exact ht
  · next wd rt imm =>
    have z := zero_flag wd (s.readGpr rt wd) (read_cut s rt wd)
    refine lands_two (c := s.readGpr rt wd == 0#64) hp h2 (fun e => learnZ_good hR h (z.trans e)) (fun e => learnZ_good hR h (z.trans e)) ?_
    unfold execInstr at ht
    cases hc : s.readGpr rt wd == 0#64 <;> simp only [hc, ite_true, Bool.false_eq_true, ite_false] at ht ⊢ <;> exact ht
  · next wd rt imm =>
    have z := zero_flag wd (s.readGpr rt wd) (read_cut s rt wd)
    refine lands_two (c := s.readGpr rt wd != 0#64) hp h2 (fun e => learnZ_good hR h (z.trans (by simpa using e))) (fun e => learnZ_good hR h (z.trans (by simpa using e))) ?_
    unfold execInstr at ht
    cases hc : s.readGpr rt wd != 0#64 <;> simp only [hc, ite_true, Bool.false_eq_true, ite_false] at ht ⊢ <;> exact ht
  · next rt b imm =>
    refine lands_two (c := !(s.readGpr rt .x).getLsbD b.toNat) hp h2 (fun e => learnBit_good hR h (by simpa using e)) (fun e => learnBit_good hR h (by simpa using e)) ?_
    unfold execInstr at ht
    cases hc : (s.readGpr rt .x).getLsbD b.toNat <;> simp only [hc, Bool.not_true, Bool.not_false, ite_true, Bool.false_eq_true, ite_false] at ht ⊢ <;> exact ht
  · next rt b imm =>
    refine lands_two (c := (s.readGpr rt .x).getLsbD b.toNat) hp h2 (fun e => learnBit_good hR h e) (fun e => learnBit_good hR h e) ?_
    unfold execInstr at ht
    cases hc : (s.readGpr rt .x).getLsbD b.toNat <;> simp only [hc, ite_true, Bool.false_eq_true, ite_false] at ht ⊢ <;> exact ht

def farOr (al : Als) (D : Nat) (far : Bool) (A : St) (a : AV) (mw : MemWidth) (v : AV) (r : Option Nat) : Option St :=
  if far then (if a.root = .sp then none else some A) else some (storeA al D A a mw v r)

def dmStep (al : Als) (D : Nat) (far : Bool) (ov : Option AV) (A : St) : DM → Option St
  | .str _ addr => let (a0, wb) := addrA al A .x addr; farOr al D far (A.wb wb) (getA ov a0) .x top none
  | .ldr _ addr => let (_, wb) := addrA al A .x addr; some (A.wb wb)
  | .stp _ _ addr =>
    let (a0, wb) := pairA al A .x addr
    let a := getA ov a0
    if far then (if a.root = .sp then none else some (A.wb wb))
    else some (storeA al D (storeA al D (A.wb wb) a .x top none) (a.add al (lit 8)) .x top none)
  | .ldp _ _ addr => let (_, wb) := pairA al A .x addr; some (A.wb wb)

def addrDM (s : State) : DM → Option (BitVec 64)
  | .str _ addr | .ldr _ addr => match evalAddr s .x addr with | .ok (e, _) => some e | .error _ => none
  | .stp _ _ addr | .ldp _ _ addr => match evalPairAddr s .x addr with | .ok (e, _) => some e | .error _ => none

theorem putD_good {D : Nat} {R : Roots} {A : St} {s : State} (h : Good D R A s) (r : Reg) (v : BitVec 64) : Good D R A (putD s r v) := good_same h rfl rfl rfl rfl

theorem dmStep_ok {al : Als} {D : Nat} (hD : (D : Int) ≤ big) {R : Roots} (hR : ROk al R) {far : Bool} {ov : Option AV} {A A' : St} {s u : State} {d : DM}
    (h : Good D R A s) (hs : dmStep al D far ov A d = some A') (ho : ∀ x e, ov = some x → addrDM s d = some e → x.Has R e) (ht : execDM s d = some u)
    (hf : far = true → ∀ a, InFr D R a → u.mem a = s.mem a) : u.pc = s.pc + 4#64 ∧ Good D R A' u := by
  have wbpc (b : Option (Reg × BitVec 64)) : (applyWb s b).pc = s.pc := applyWb_pc s b
  have tp (x : BitVec 64) : top.Has R x := has_top hR.num x
  cases d with
  | str r addr =>
    unfold execDM at ht
    cases he : evalAddr s .x addr with
    | error k => simp only [he] at ht; cases ht
    | ok p =>
      obtain ⟨e, wb⟩ := p
      obtain ⟨h1, h2⟩ := addrA_ok hR h he
      have ha := getA_ok h1 (fun x hx => ho x e hx (by unfold addrDM; simp only [he]))
      simp only [he] at ht
      split at ht
      · cases ht
        have hrest := writeMem_rest (applyWb s wb) .x e (getD64 s r)
        have g := wb_good hR.num h h2
        refine ⟨by show (writeMem (applyWb s wb) .x e (getD64 s r)).pc + 4#64 = _; rw [hrest.1, wbpc], good_pc ?_ _⟩
        simp only [dmStep, farOr] at hs
        split at hs
        · next hfar =>
          split at hs
          · cases hs
          · cases hs
            refine good_far g (fun a ha => ?_) (A64Leaf.writeMem_preserves_gprs _ _ _ _) hrest.2.1 hrest.2.2.1
            rw [mem_wb]
            exact hf hfar a ha
        · cases hs
          exact store_good hD hR g ha (tp _) (fun _ e => by cases e)
      · cases ht
  | ldr r addr =>
    unfold execDM at ht
    cases he : evalAddr s .x addr with
    | error k => simp only [he] at ht; cases ht
    | ok p =>
      obtain ⟨e, wb⟩ := p
      obtain ⟨h1, h2⟩ := addrA_ok hR h he
      simp only [he, Option.map_eq_some_iff] at ht
      obtain ⟨v, _, rfl⟩ := ht
      simp only [dmStep, Option.some.injEq] at hs
      rw [← hs]
      exact ⟨by show (applyWb s wb).pc + 4#64 = _; rw [wbpc], good_pc (putD_good (wb_good hR.num h h2) _ _) _⟩
  | stp r1 r2 addr =>
    unfold execDM at ht
    cases he : evalPairAddr s .x addr with
    | error k => simp only [he] at ht; cases ht
    | ok p =>
      obtain ⟨e, wb⟩ := p
      obtain ⟨h1, h2⟩ := pairA_ok hR h he
      have ha := getA_ok h1 (fun x hx => ho x e hx (by unfold addrDM; simp only [he]))
      simp only [he] at ht
      split at ht
      · cases ht
        have q1 := writeMem_rest (applyWb s wb) .x e (getD64 s r1)
        have q2 := writeMem_rest (writeMem (applyWb s wb) .x e (getD64 s r1)) .x (e + 8#64) (getD64 s r2)
        have g := wb_good hR.num h h2
        refine ⟨by show (writeMem (writeMem (applyWb s wb) .x e (getD64 s r1)) .x (e + 8#64) (getD64 s r2)).pc + 4#64 = _; rw [q2.1, q1.1, wbpc], good_pc ?_ _⟩
        simp only [dmStep] at hs
        split at hs
        · next hfar =>
          split at hs
          · cases hs
          · cases hs
            refine good_far g (fun a ha => ?_) ?_ (q2.2.1.trans q1.2.1) (q2.2.2.1.trans q1.2.2.1)
            · rw [mem_wb]
              exact hf hfar a ha
            · rw [A64Leaf.writeMem_preserves_gprs, A64Leaf.writeMem_preserves_gprs]
        · cases hs
          exact store_good hD hR (store_good hD hR g ha (tp _) (fun _ e => by cases e)) (add_ok hR ha (has_lit hR.num 8 (8#64) ⟨0, rfl⟩)) (tp _) (fun _ e => by cases e)
      · cases ht
  | ldp r1 r2 addr =>
    unfold execDM at ht
    simp only [] at ht
    split at ht
    · cases ht
    · cases he : evalPairAddr s .x addr with
      | error k => simp only [he] at ht; cases ht
      | ok p =>
        obtain ⟨e, wb⟩ := p
        obtain ⟨h1, h2⟩ := pairA_ok hR h he
        simp only [he, Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
        obtain ⟨v1, _, v2, _, rfl⟩ := ht
        simp only [dmStep, Option.some.injEq] at hs
        rw [← hs]
        exact ⟨by show (applyWb s wb).pc + 4#64 = _; rw [wbpc], good_pc (putD_good (putD_good (wb_good hR.num h h2) _ _) _ _) _⟩

def vLen (rs : List Reg) (q : Bool) : Nat := rs.length * (if q then 2 else 1)

theorem halves_len (s : State) (q : Bool) (rs : List Reg) : (rs.flatMap fun r => halves q (vreg s r)).length = vLen rs q := by
  unfold vLen
  induction rs with
  | nil => cases q <;> rfl
  | cons r rs ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    cases q <;> simp only [halves, List.length_cons, List.length_nil] <;> simp <;> omega

def vStep (al : Als) (far : Bool) (ov : Option AV) (A : St) : V → Option St
  | .st rs q rn off =>
    let a := getA ov ((rdS A rn).add al (lit off.toNat))
    if 8 * vLen rs q ≤ 1024 then (if far then (if a.root = .sp then none else some A) else some (blur A a (8 * vLen rs q))) else none
  | .ldq .. => some A
  | _ => none

def addrV (s : State) : V → Option (BitVec 64)
  | .st _ _ rn off | .ldq _ rn off => some (s.readGprSp rn .x + off)
  | _ => none

theorem vStep_ok {al : Als} {D : Nat} (hD : (D : Int) ≤ big) {R : Roots} (hR : ROk al R) {far : Bool} {ov : Option AV} {A A' : St} {s u : State} {v : V}
    (h : Good D R A s) (hs : vStep al far ov A v = some A') (ho : ∀ x e, ov = some x → addrV s v = some e → x.Has R e) (ht : execV s v = some u)
    (hf : far = true → ∀ a, InFr D R a → u.mem a = s.mem a) : u.pc = s.pc + 4#64 ∧ Good D R A' u := by
  cases v with
  | st rs q rn off =>
    simp only [vStep] at hs
    unfold execV at ht
    simp only [] at ht
    split at ht
    · cases ht
    · split at ht
      · cases ht
        split at hs
        · next hn =>
          have ha := getA_ok (ov := ov) (add_ok hR (rdS_ok h rn) (has_nat hR.num off)) (fun x hx => ho x _ hx rfl)
          obtain ⟨p1, p2, p3, p4⟩ := putAll_rest (rs.flatMap fun r => halves q (vreg s r)) s (s.readGprSp rn .x + off)
          refine ⟨by show (putAll s (s.readGprSp rn .x + off) _).pc + 4#64 = _; rw [p4], good_pc ?_ _⟩
          split at hs
          · next hfar =>
            split at hs
            · cases hs
            · cases hs
              exact good_far h (fun a ha => hf hfar a ha) p1 p2 p3
          · cases hs
            refine blur_ok hD h ha (fun x hx => ?_) p1 p2 p3
            rw [← halves_len s q rs] at hx hn
            exact putAll_far _ _ _ _ hx (.inr hn)
        · cases hs
      · cases ht
  | ldq rt rn off =>
    simp only [vStep, Option.some.injEq] at hs
    unfold execV at ht
    simp only [] at ht
    split at ht
    · cases ht
    · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at ht
      obtain ⟨lo, _, hi, _, rfl⟩ := ht
      rw [← hs]
      exact ⟨rfl, good_same h rfl rfl rfl rfl⟩
  | _ => cases hs

theorem next1_none {s : State} {w : BitVec 32} (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w) (hd : decode w = none) (hk : ((decodeDM w).isSome || (decodeV w).isSome || (decodeFp w).isSome || (decodeAny w).isSome) = true) : next1 s = execX w s := by
  have : isAligned s.pc 4 = true := by
    unfold isAligned
    rw [beq_iff_eq]
    exact ha
  have h1 : A64Run.step s = StepOut.unmodeled w s := by
    simp only [A64Run.step, this, Bool.not_true, Bool.false_eq_true, ite_false, hw, hd]
  have h2 : next1 s = execY w s := by simp only [next1, h1]
  rw [h2]
  unfold execY
  cases hx : execX w s with
  | some t => rfl
  | none =>
    have : ((decodeDM w).isNone && (decodeV w).isNone && (decodeFp w).isNone && (decodeAny w).isNone) = false := by
      cases h1 : decodeDM w <;> cases h2 : decodeV w <;> cases h3 : decodeFp w <;> cases h4 : decodeAny w <;> first | rfl | (rw [h1, h2, h3, h4] at hk; cases hk)
    simp only [this, Bool.false_eq_true, ite_false]

def wordStep (al : Als) (D len i : Nat) (far : Bool) (ov : Option AV) (A : St) (w : BitVec 32) : Succ :=
  match decode w with
  | some j =>
    if basic j = false then none else match branch al len i A j with
    | some l => some l
    | none =>
      match memStep al D far ov A j with
      | some B => some [(i + 1, B)]
      | none =>
        match j with
        | .adr rd _ | .adrp rd _ => some [(i + 1, (valOut rd top).put A)]
        | .ldrLit wd rt _ => some [(i + 1, (valOut rt (wide (mwOf wd))).put A)]
        | .ldrswLit rt _ => some [(i + 1, (valOut rt top).put A)]
        | .brk _ => some []
        | _ =>
          match aluStep al A j with
          | some B => some [(i + 1, B)]
          | none => (effU w).map fun d => [(i + 1, A.any al d)]
  | none =>
    match decodeDM w with
    | some d => (dmStep al D far ov A d).map fun B => [(i + 1, B)]
    | none =>
      match decodeV w with
      | some v =>
        match vStep al far ov A v with
        | some B => some [(i + 1, B)]
        | none => (effU w).map fun d => [(i + 1, A.any al d)]
      | none => (effU w).map fun d => [(i + 1, A.any al d)]

def addrW (s : State) (w : BitVec 32) : Option (BitVec 64) :=
  match decode w with
  | some j => addrSay s j
  | none =>
    match decodeDM w with
    | some d => addrDM s d
    | none => (decodeV w).bind (addrV s)

theorem lands_one {D : Nat} {R : Roots} {base : BitVec 64} {i : Nat} {B : St} {s u : State} (hp : s.pc = pcOf base i) (h : u.pc = s.pc + 4#64 ∧ Good D R B u) :
    Lands D R base [(i + 1, B)] u := ⟨_, List.mem_singleton.mpr rfl, by rw [h.1, hp, pc_next], h.2⟩

theorem mem_unmod {s : State} {w : BitVec 32} {j : Instr} {w' : BitVec 32} {t : State} (h : execInstr s w j = .unmodeled w' t) : w' = w := by
  unfold execInstr at h
  repeat' split at h
  all_goals first | (cases h; rfl) | (cases h; done) | skip
  all_goals (try simp only [] at h)
  all_goals (repeat' split at h)
  all_goals first | (cases h; rfl) | (cases h; done) | skip

theorem any_lands {al : Als} {D : Nat} {R : Roots} (hR : ROk al R) {base : BitVec 64} {i : Nat} {A : St} {s u : State} {w : BitVec 32} {l : List (Nat × St)}
    (h : Good D R A s) (hp : s.pc = pcOf base i) (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w) (hn : next1 s = some u)
    (hs : (effU w).map (fun d => [(i + 1, A.any al d)]) = some l) : Lands D R base l u := by
  rw [Option.map_eq_some_iff] at hs
  obtain ⟨d, h1, rfl⟩ := hs
  obtain ⟨t, h2, h3⟩ := effU_ok h1 ha hw
  have : t = u := by
    simp only [runN, hn, Option.bind_some, Option.some.injEq] at h2
    exact h2.symm
  subst this
  exact lands_one hp ⟨h3.pc, any_good hR h h3⟩

theorem wordStep_ok {al : Als} {D : Nat} (hD : (D : Int) ≤ big) {R : Roots} (hR : ROk al R) {base : BitVec 64} {len i : Nat} {far : Bool} {ov : Option AV} {A : St} {s u : State}
    {w : BitVec 32} {l : List (Nat × St)} (h : Good D R A s) (hp : s.pc = pcOf base i) (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w)
    (hs : wordStep al D len i far ov A w = some l) (ho : ∀ x e, ov = some x → addrW s w = some e → x.Has R e) (hn : next1 s = some u)
    (hf : far = true → ∀ a, InFr D R a → u.mem a = s.mem a) : Lands D R base l u := by
  unfold wordStep at hs
  split at hs
  · next j hd =>
    split at hs
    · cases hs
    next hbj =>
    have ht := word_took ha hw hd hn (fun _ _ => mem_unmod) (by simpa using hbj)
    have ho' : ∀ x e, ov = some x → addrSay s j = some e → x.Has R e := fun x e h1 h2 => ho x e h1 (by unfold addrW; rw [hd]; exact h2)
    split at hs
    · next l' hb =>
      cases hs
      exact branch_ok hR h hp hb ht
    · split at hs
      · next B hm =>
        cases hs
        exact lands_one hp (memStep_ok hD hR h hm ho' ht hf)
      · have one {rd : Reg} {v : AV} {x : BitVec 64} (hv : v.Has R x) (hu : u = advance (s.writeGpr rd .x x)) : u.pc = s.pc + 4#64 ∧ Good D R ((valOut rd v).put A) u := by
          rw [hu]
          exact ⟨by show (s.writeGpr rd .x x).pc + 4#64 = _; rw [write_pc], valOut_good hR.num h (w := .x) hv⟩
        split at hs
        · next rd imm _ _ =>
          cases hs
          exact lands_one hp (one (has_top hR.num _) ht)
        · next rd imm _ _ =>
          cases hs
          exact lands_one hp (one (has_top hR.num _) ht)
        · next wd rt imm _ _ =>
          cases hs
          refine lands_one hp ?_
          have ht : took w u (match readMem s (mwOf wd) (s.pc + (imm.signExtend 64 <<< 2)) with
            | none => .fault (.memUnmapped (s.pc + (imm.signExtend 64 <<< 2))) s
            | some v => .next (advance (s.writeGpr rt wd v))) := by cases wd <;> exact ht
          split at ht
          · exact ht.elim
          · next v hv =>
            have ht : u = advance (s.writeGpr rt wd v) := ht
            rw [write_x, load_wideW (readMem_mask hv)] at ht
            exact one (mask_wide hR.num (readMem_mask hv)) ht
        · next rt imm _ _ =>
          cases hs
          refine lands_one hp ?_
          have ht : took w u (match readMemSigned s .w .x (s.pc + (imm.signExtend 64 <<< 2)) with
            | none => .fault (.memUnmapped (s.pc + (imm.signExtend 64 <<< 2))) s
            | some v => .next (advance (s.writeGpr rt .x v))) := ht
          split at ht
          · exact ht.elim
          · exact one (has_top hR.num _) ht
        · exact ht.elim
        · split at hs
          · next B hB =>
            cases hs
            obtain ⟨t, h1, h2, h3⟩ := aluStep_ok hR h hB w
            rw [h1] at ht
            have ht : u = t := ht
            subst ht
            exact lands_one hp ⟨h2, h3⟩
          · exact any_lands hR h hp ha hw hn hs
  · next hd =>
    have hx := fun hk => hn.symm.trans (next1_none ha hw hd hk)
    split at hs
    · next d hdm =>
      rw [Option.map_eq_some_iff] at hs
      obtain ⟨B, h1, rfl⟩ := hs
      have hx := hx (by simp [hdm])
      unfold execX at hx
      simp only [hdm] at hx
      exact lands_one hp (dmStep_ok hD hR h h1 (fun x e k1 k2 => ho x e k1 (by unfold addrW; rw [hd]; simp only [hdm]; exact k2)) hx.symm hf)
    · next hdm =>
      split at hs
      · next v hv =>
        split at hs
        · next B hB =>
          cases hs
          have hx := hx (by simp [hv])
          unfold execX at hx
          simp only [hdm, hv] at hx
          exact lands_one hp (vStep_ok hD hR h hB (fun x e k1 k2 => ho x e k1 (by unfold addrW; rw [hd]; simp only [hdm, hv, Option.bind_some]; exact k2)) hx.symm hf)
        · exact any_lands hR h hp ha hw hn hs
      · exact any_lands hR h hp ha hw hn hs

end A64Safe.Ub

import A64Safe.UbMem

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Ub

open A64 A64Run

def took (w : BitVec 32) (u : State) : StepOut → Prop
  | .next t => u = t
  | .ask _ t => u = advance t
  | .unmodeled _ t => execY w t = some u
  | _ => False

def basic : Instr → Bool
  | .ldar .. | .ldaxr .. | .stlr .. | .stlxr .. | .lse .. | .cas .. => false
  | _ => true

theorem same_fault {s : State} {w : BitVec 32} {i : Instr} {k : FaultKind} {t : State} (h : execInstr s w i = .fault k t) : t = s := by
  unfold execInstr at h
  repeat' split at h
  all_goals first | (cases h; rfl) | (cases h; done) | skip
  all_goals (try simp only [] at h)
  all_goals (repeat' split at h)
  all_goals first | (cases h; rfl) | (cases h; done) | skip

theorem no_atom {s : State} {w : BitVec 32} {i : Instr} {op : AtomicOp} {mw : MemWidth} {o : MemOrder} {a v c : BitVec 64} {x y z : Reg} {t : State} (hb : basic i = true)
    (h : execInstr s w i = .ask (.atomic op mw o a v c x y z) t) : False := by
  unfold execInstr at h
  repeat' split at h
  all_goals first | (cases h; done) | (cases hb; done) | skip
  all_goals (try simp only [] at h)
  all_goals (repeat' split at h)
  all_goals first | (cases h; done) | (cases hb; done) | skip

theorem word_took {s u : State} {w : BitVec 32} {i : Instr} (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w) (hd : decode w = some i)
    (h : next1 s = some u) (hr : ∀ w' t, execInstr s w i = .unmodeled w' t → w' = w) (hb : basic i = true) : took w u (execInstr s w i) := by
  have hs : stepAtom s = none := by
    unfold stepAtom
    rw [hw]
    simp only [Option.bind_some, hd]
    cases i <;> first | rfl | cases hb
  unfold next1 at h
  rw [next1_word ha hw hd] at h
  cases he : execInstr s w i with
  | next t => rw [he] at h; cases h; exact rfl
  | ask q t =>
    rw [he] at h
    unfold took
    cases q <;> first | (cases h; done) | (cases h; rfl) | (exact (no_atom hb he).elim) | (rename_i k; cases k <;> first | (cases h; done) | (cases h; rfl))
  | unmodeled w' t =>
    rw [he] at h
    have := hr w' t he
    subst this
    exact h
  | fault k t =>
    rw [he] at h
    have := same_fault he
    subst this
    cases k <;> first | (cases h; done) | (have h : stepAtom t = some u := h; rw [hs] at h; cases h)
  | trap k t => rw [he] at h; cases h

theorem write_mask {s : State} {mw : MemWidth} {a v v' : BitVec 64} (h : maskMemWidth mw v = maskMemWidth mw v') : writeMem s mw a v = writeMem s mw a v' := by
  have k {n : Nat} (hn : n ≤ 64) (h : (v.setWidth n).setWidth 64 = (v'.setWidth n).setWidth 64) : v.setWidth n = v'.setWidth n := by
    have := congrArg (·.setWidth n) h
    have e (x : BitVec n) : (x.setWidth 64).setWidth n = x := by
      apply BitVec.eq_of_toNat_eq
      have h1 := x.isLt
      have h2 : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hn
      simp only [BitVec.toNat_setWidth]
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 h2), Nat.mod_eq_of_lt h1]
    simpa only [e] using this
  cases mw with
  | x => have : v = v' := h; rw [this]
  | b => unfold writeMem; simp only []; rw [k (by decide) h]
  | h => unfold writeMem; simp only []; rw [k (by decide) h]
  | w => unfold writeMem; simp only []; rw [k (by decide) h]

theorem low32 (v : BitVec 64) : (zx .w (of64 .w v)).toNat = v.toNat % 4294967296 := by
  show ((v.setWidth 32).setWidth 64 : BitVec 64).toNat = _
  simp only [BitVec.toNat_setWidth]
  omega

theorem mask_read (s : State) (rt : Reg) (mw : MemWidth) : maskMemWidth mw (s.readGpr rt mw.toWidth) = maskMemWidth mw (s.readGpr rt .x) := by
  have e : s.readGpr rt .x = s.readGpr rt .x := rfl
  cases mw with
  | x => rfl
  | _ =>
    rw [show (MemWidth.toWidth _) = Width.w from rfl, readGpr_eq s rt .w, readGpr_eq s rt .x]
    apply BitVec.eq_of_toNat_eq
    simp only [maskMemWidth, BitVec.toNat_setWidth, low32]
    show _ = (gpr s rt.toNat).toNat % _ % _
    omega

theorem mask_readW (s : State) (rt : Reg) (w : Width) : maskMemWidth (mwOf w) (s.readGpr rt w) = maskMemWidth (mwOf w) (s.readGpr rt .x) := by
  cases w with
  | x => rfl
  | w => exact mask_read s rt .w

theorem load_wide {mw : MemWidth} {v : BitVec 64} (h : v = maskMemWidth mw v) : zx mw.toWidth (of64 mw.toWidth v) = v := by
  cases mw with
  | x => rfl
  | _ =>
    rw [h]
    apply BitVec.eq_of_toNat_eq
    simp only [MemWidth.toWidth, maskMemWidth, low32, BitVec.toNat_setWidth]
    omega

theorem load_wideW {w : Width} {v : BitVec 64} (h : v = maskMemWidth (mwOf w) v) : zx w (of64 w v) = v := by
  cases w with
  | x => rfl
  | w => exact load_wide (mw := .w) h

theorem signed_wide {s : State} {mw : MemWidth} {w : Width} {e v : BitVec 64} (h : readMemSigned s mw w e = some v) (hx : mw = .x → w = .x) : zx w (of64 w v) = v := by
  have fix (x : BitVec 64) : zx w (of64 w (State.maskWidth w x)) = State.maskWidth w x := by rw [maskWidth_eq, of64_zx]
  cases mw with
  | x => rw [hx rfl]; rfl
  | _ =>
    simp only [readMemSigned, Option.map_eq_some_iff] at h
    obtain ⟨x, _, rfl⟩ := h
    exact fix _

theorem kill_reg {D : Nat} (hD : (D : Int) ≤ big) {R : Roots} {A : St} {s t : State} (h : Good D R A s) {a : AV} {e : BitVec 64} {n : Nat} (hn : n ≤ 1024) (ha : a.Has R e)
    (hr : a.root = .sp ∧ -big ≤ a.lo ∧ a.hi ≤ big) (hm : ∀ x, n ≤ (x - e).toNat → t.mem x = s.mem x) (hg : t.gprs = s.gprs) (hsp : t.sp = s.sp) (hf : t.nzcv = s.nzcv) :
    Good D R (A.kill a.lo (a.hi + n)) t := by
  refine good_cells h (fun c hc => ?_) hg hsp hf
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hc
  refine ⟨h1, ?_⟩
  have h2 := of_decide_eq_true h2
  obtain ⟨b1, b2, _⟩ := h.cell c h1
  obtain ⟨o, l, u, _, d⟩ := ha
  rw [hr.1] at d
  unfold cellVal
  apply readMem_bytes
  intro i hi
  apply hm
  rw [spAt_add]
  unfold spAt
  rw [BitVec.toNat_sub, BitVec.toNat_ofInt]
  have := bytes_le c.mw
  have he := e.isLt
  unfold big at hD hr
  omega

def blur (A : St) (a : AV) (n : Nat) : St :=
  if a.root = .sp ∧ -big ≤ a.lo ∧ a.hi ≤ big ∧ n ≤ 1024 then A.kill a.lo (a.hi + n) else { A with cells := [] }

theorem blur_ok {D : Nat} (hD : (D : Int) ≤ big) {R : Roots} {A : St} {s t : State} (h : Good D R A s) {a : AV} {e : BitVec 64} {n : Nat} (ha : a.Has R e)
    (hm : ∀ x, n ≤ (x - e).toNat → t.mem x = s.mem x) (hg : t.gprs = s.gprs) (hsp : t.sp = s.sp) (hf : t.nzcv = s.nzcv) : Good D R (blur A a n) t := by
  unfold blur
  split
  · next k => exact kill_reg hD h k.2.2.2 ha ⟨k.1, k.2.1, k.2.2.1⟩ hm hg hsp hf
  · exact good_cells h (fun c hc => by cases hc) hg hsp hf

theorem putAll_far (l : List (BitVec 64)) : ∀ (s : State) (a x : BitVec 64), 8 * l.length ≤ (x - a).toNat → a.toNat + 8 * l.length ≤ 2 ^ 64 ∨ 8 * l.length ≤ 1024 →
    (putAll s a l).mem x = s.mem x := by
  induction l with
  | nil => intro s a x _ _; rfl
  | cons v vs ih =>
    intro s a x h hb
    simp only [List.length_cons] at h hb
    unfold putAll
    have e : 8 * vs.length ≤ (x - (a + 8#64)).toNat := by
      rw [BitVec.toNat_sub] at h ⊢
      rw [BitVec.toNat_add]
      have := a.isLt
      have := x.isLt
      have : (8#64).toNat = 8 := rfl
      omega
    rw [ih _ _ _ e (by rw [BitVec.toNat_add]; have : (8#64).toNat = 8 := rfl; have := a.isLt; omega), writeMem_all]
    apply wr_far
    show 8 ≤ _
    omega

theorem putAll_rest (l : List (BitVec 64)) : ∀ (s : State) (a : BitVec 64), (putAll s a l).gprs = s.gprs ∧ (putAll s a l).sp = s.sp ∧ (putAll s a l).nzcv = s.nzcv ∧ (putAll s a l).pc = s.pc := by
  induction l with
  | nil => intro s a; exact ⟨rfl, rfl, rfl, rfl⟩
  | cons v vs ih =>
    intro s a
    unfold putAll
    obtain ⟨h1, h2, h3, h4⟩ := ih (writeMem s .x a v) (a + 8#64)
    have r := writeMem_rest s .x a v
    exact ⟨h1.trans (A64Leaf.writeMem_preserves_gprs _ _ _ _), h2.trans r.2.1, h3.trans r.2.2.1, h4.trans r.1⟩

def getA (o : Option AV) (a : AV) : AV := o.getD a

def srcR (r : Reg) : Option Nat := if r = 31#5 then none else some r.toNat

def memStep (al : Als) (D : Nat) (far : Bool) (ov : Option AV) (A : St) : Instr → Option St
  | .ldr mw rt addr =>
    let (a0, wb) := addrA al A mw addr
    let a := getA ov a0
    if aliasA rt wb then none else some ((A.wb wb).setLink rt (loadA A a mw) (linkA A a mw false))
  | .ldrs mw w rt addr =>
    let (a0, wb) := addrA al A mw addr
    let a := getA ov a0
    if aliasA rt wb ∨ (mw = .x ∧ w = .w) then none else some ((A.wb wb).setLink rt (signedA al w mw (loadA A a mw)) none)
  | .str mw rt addr =>
    let (a0, wb) := addrA al A mw addr
    let a := getA ov a0
    if aliasA rt wb then none
    else if far then (if a.root = .sp then none else some (A.wb wb))
    else some (storeA al D (A.wb wb) a mw (rdA A rt) (srcR rt))
  | .ldp w rt1 rt2 addr =>
    let (a0, wb) := pairA al A w addr
    let a := getA ov a0
    let mw := mwOf w
    if rt1 = rt2 ∨ aliasA rt1 wb ∨ aliasA rt2 wb then none
    else some (((A.wb wb).setLink rt1 (loadA A a mw) none).setLink rt2 (loadA A (a.add al (lit (bytesOf w : Nat))) mw) none)
  | .stp w rt1 rt2 addr =>
    let (a0, wb) := pairA al A w addr
    let a := getA ov a0
    let mw := mwOf w
    if aliasA rt1 wb ∨ aliasA rt2 wb then none
    else if far then (if a.root = .sp then none else some (A.wb wb))
    else some (storeA al D (storeA al D (A.wb wb) a mw (rdA A rt1) (srcR rt1)) (a.add al (lit (bytesOf w : Nat))) mw (rdA A rt2) (srcR rt2))
  | _ => none

def addrSay (s : State) : Instr → Option (BitVec 64)
  | .ldr mw _ addr | .ldrs mw _ _ addr | .str mw _ addr => match evalAddr s mw addr with | .ok (e, _) => some e | .error _ => none
  | .ldp w _ _ addr | .stp w _ _ addr => match evalPairAddr s w addr with | .ok (e, _) => some e | .error _ => none
  | _ => none

theorem gpr_wb {s : State} {b : Option (Reg × BitVec 64)} {rt : Reg} (h : wbHasAlias rt b = false) (hr : rt ≠ 31#5) : gpr (applyWb s b) rt.toNat = gpr s rt.toNat := by
  cases b with
  | none => rfl
  | some p =>
    obtain ⟨b, v⟩ := p
    unfold applyWb
    simp only []
    rw [writeSp_x]
    show gpr (s.writeGprSp b .x v) _ = _
    unfold State.writeGprSp
    simp only []
    split
    · next hb =>
      have hne : rt.toNat ≠ b.toNat := by
        intro e
        have e : rt = b := BitVec.eq_of_toNat_eq e
        subst e
        unfold wbHasAlias at h
        simp only [] at h
        have : (rt != Reg.sp) = true := by simpa [Reg.sp] using hr
        simp [this] at h
      unfold gpr
      split
      · exact ite_eq_right hne
      · rfl
    · rfl

theorem src_ok {s : State} {b : Option (Reg × BitVec 64)} {rt : Reg} (h : wbHasAlias rt b = false) : ∀ r, srcR rt = some r → r < 31 ∧ gpr (applyWb s b) r = s.readGpr rt .x := by
  intro r hr
  unfold srcR at hr
  split at hr
  · cases hr
  · next e =>
    cases hr
    refine ⟨ne31 e, ?_⟩
    rw [gpr_wb h e, readX_eq]

theorem getA_ok {R : Roots} {ov : Option AV} {a : AV} {e : BitVec 64} (h : a.Has R e) (ho : ∀ x, ov = some x → x.Has R e) : (getA ov a).Has R e := by
  cases ov with
  | none => exact h
  | some x => exact ho x rfl

theorem memStep_ok {al : Als} {D : Nat} (hD : (D : Int) ≤ big) {R : Roots} (hR : ROk al R) {far : Bool} {ov : Option AV} {A A' : St} {s u : State} {w : BitVec 32} {i : Instr}
    (h : Good D R A s) (hs : memStep al D far ov A i = some A') (ho : ∀ x e, ov = some x → addrSay s i = some e → x.Has R e) (ht : took w u (execInstr s w i))
    (hf : far = true → ∀ a, InFr D R a → u.mem a = s.mem a) : u.pc = s.pc + 4#64 ∧ Good D R A' u := by
  have wbpc (b : Option (Reg × BitVec 64)) : (applyWb s b).pc = s.pc := applyWb_pc s b
  cases i with
  | ldr mw rt addr =>
    simp only [memStep] at hs
    split at hs
    · cases hs
    · next hal =>
      simp only [Option.some.injEq] at hs
      unfold execInstr at ht
      cases he : evalAddr s mw addr with
      | error k => simp only [he] at ht; exact ht.elim
      | ok p =>
        obtain ⟨e, wb⟩ := p
        obtain ⟨h1, h2⟩ := addrA_ok hR h he
        have hsay : addrSay s (.ldr mw rt addr) = some e := by unfold addrSay; simp only [he]
        have ha := getA_ok h1 (fun x hx => ho x e hx hsay)
        have hal' : wbHasAlias rt wb = false := by rw [alias_ok h2]; simpa using hal
        simp only [he, hal', Bool.false_eq_true, ite_false] at ht
        cases hv : readMem s mw e with
        | none => simp only [hv] at ht; exact ht.elim
        | some v =>
          simp only [hv] at ht
          have ht : u = advance ((applyWb s wb).writeGpr rt mw.toWidth v) := ht
          rw [write_x, load_wide (readMem_mask hv)] at ht
          subst ht
          refine ⟨by show ((applyWb s wb).writeGpr rt .x v).pc + 4#64 = _; rw [write_pc, wbpc], good_pc ?_ _⟩
          rw [← hs]
          exact load_good hR.num h h2 (loadA_ok hR.num h ha hv) (linkA_ok h ha hv)
  | ldrs mw wd rt addr =>
    simp only [memStep] at hs
    split at hs
    · cases hs
    · next hal =>
      simp only [Option.some.injEq] at hs
      unfold execInstr at ht
      cases he : evalAddr s mw addr with
      | error k => simp only [he] at ht; exact ht.elim
      | ok p =>
        obtain ⟨e, wb⟩ := p
        obtain ⟨h1, h2⟩ := addrA_ok hR h he
        have hsay : addrSay s (.ldrs mw wd rt addr) = some e := by unfold addrSay; simp only [he]
        have ha := getA_ok h1 (fun x hx => ho x e hx hsay)
        have hal' : wbHasAlias rt wb = false := by
          rw [alias_ok h2]
          cases hq : aliasA rt (addrA al A mw addr).2 with
          | false => rfl
          | true => exact absurd (.inl hq) hal
        simp only [he, hal', Bool.false_eq_true, ite_false] at ht
        cases hv : readMemSigned s mw wd e with
        | none => simp only [hv] at ht; exact ht.elim
        | some v =>
          simp only [hv] at ht
          have ht : u = advance ((applyWb s wb).writeGpr rt wd v) := ht
          have hx : mw = .x → wd = .x := by
            intro e1
            cases wd with
            | x => rfl
            | w => exact absurd (.inr ⟨e1, rfl⟩) hal
          rw [write_x, signed_wide hv hx] at ht
          subst ht
          refine ⟨by show ((applyWb s wb).writeGpr rt .x v).pc + 4#64 = _; rw [write_pc, wbpc], good_pc ?_ _⟩
          rw [← hs]
          exact load_good hR.num h h2 (signedA_ok hR (fun x hx => loadA_ok hR.num h ha hx) hv) (fun _ e => by cases e)
  | str mw rt addr =>
    simp only [memStep] at hs
    split at hs
    · cases hs
    · next hal =>
      unfold execInstr at ht
      cases he : evalAddr s mw addr with
      | error k => simp only [he] at ht; exact ht.elim
      | ok p =>
        obtain ⟨e, wb⟩ := p
        obtain ⟨h1, h2⟩ := addrA_ok hR h he
        have hsay : addrSay s (.str mw rt addr) = some e := by unfold addrSay; simp only [he]
        have ha := getA_ok h1 (fun x hx => ho x e hx hsay)
        have hal' : wbHasAlias rt wb = false := by rw [alias_ok h2]; simpa using hal
        simp only [he, hal', Bool.false_eq_true, ite_false] at ht
        split at ht
        · exact ht.elim
        · have ht : u = advance (writeMem (applyWb s wb) mw e (s.readGpr rt mw.toWidth)) := ht
          rw [write_mask (mask_read s rt mw)] at ht
          have hrest := writeMem_rest (applyWb s wb) mw e (s.readGpr rt .x)
          have g := wb_good hR.num h h2
          subst ht
          refine ⟨by show (writeMem (applyWb s wb) mw e (s.readGpr rt .x)).pc + 4#64 = _; rw [hrest.1, wbpc], good_pc ?_ _⟩
          split at hs
          · next hfar =>
            split at hs
            · cases hs
            · simp only [Option.some.injEq] at hs
              rw [← hs]
              refine good_far g (fun a ha => ?_) (A64Leaf.writeMem_preserves_gprs _ _ _ _) hrest.2.1 hrest.2.2.1
              rw [mem_wb]
              exact hf hfar a ha
          · simp only [Option.some.injEq] at hs
            rw [← hs]
            refine store_good hD hR g ha ?_ (src_ok hal')
            rw [readX_eq]
            exact rdA_ok hR.num h rt
  | ldp wd rt1 rt2 addr =>
    simp only [memStep] at hs
    split at hs
    · cases hs
    · next hal =>
      simp only [Option.some.injEq] at hs
      have hne : rt1 ≠ rt2 := fun e => hal (.inl e)
      unfold execInstr at ht
      cases he : evalPairAddr s wd addr with
      | error k => simp only [beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ite_false, he] at ht; exact ht.elim
      | ok p =>
        obtain ⟨e, wb⟩ := p
        obtain ⟨h1, h2⟩ := pairA_ok hR h he
        have hsay : addrSay s (.ldp wd rt1 rt2 addr) = some e := by unfold addrSay; simp only [he]
        have ha := getA_ok h1 (fun x hx => ho x e hx hsay)
        have al1 : wbHasAlias rt1 wb = false := by
          rw [alias_ok h2]
          cases hq : aliasA rt1 (pairA al A wd addr).2 with
          | false => rfl
          | true => exact absurd (.inr (.inl hq)) hal
        have al2 : wbHasAlias rt2 wb = false := by
          rw [alias_ok h2]
          cases hq : aliasA rt2 (pairA al A wd addr).2 with
          | false => rfl
          | true => exact absurd (.inr (.inr hq)) hal
        simp only [beq_eq_false_iff_ne.mpr hne, he, al1, al2, Bool.or_self, Bool.false_eq_true, ite_false] at ht
        have ht : took w u (match readMem s (mwOf wd) e with
          | none => .fault (.memUnmapped e) s
          | some v1 => match readMem s (mwOf wd) (e + BitVec.ofNat 64 (bytesOf wd)) with
            | none => .fault (.memUnmapped (e + BitVec.ofNat 64 (bytesOf wd))) s
            | some v2 => .next (advance (((applyWb s wb).writeGpr rt1 wd v1).writeGpr rt2 wd v2))) := by cases wd <;> exact ht
        cases hv1 : readMem s (mwOf wd) e with
        | none => simp only [hv1] at ht; exact ht.elim
        | some v1 =>
          cases hv2 : readMem s (mwOf wd) (e + BitVec.ofNat 64 (bytesOf wd)) with
          | none => simp only [hv1, hv2] at ht; exact ht.elim
          | some v2 =>
            simp only [hv1, hv2] at ht
            have ht : u = advance (((applyWb s wb).writeGpr rt1 wd v1).writeGpr rt2 wd v2) := ht
            rw [write_x, write_x (applyWb s wb), load_wideW (readMem_mask hv1), load_wideW (readMem_mask hv2)] at ht
            subst ht
            refine ⟨by show (((applyWb s wb).writeGpr rt1 .x v1).writeGpr rt2 .x v2).pc + 4#64 = _; rw [write_pc, write_pc, wbpc], good_pc ?_ _⟩
            rw [← hs]
            have hb : (a : AV) → a.Has R e → (a.add al (lit (bytesOf wd : Nat))).Has R (e + BitVec.ofNat 64 (bytesOf wd)) := fun a ha =>
              add_ok hR ha (has_lit hR.num _ _ (by cases wd <;> exact ⟨0, rfl⟩))
            exact setLink_good hR.num (load_good hR.num h h2 (loadA_ok hR.num h ha hv1) (fun _ e => by cases e)) (loadA_ok hR.num h (hb _ ha) hv2) (fun _ e => by cases e)
  | stp wd rt1 rt2 addr =>
    simp only [memStep] at hs
    split at hs
    · cases hs
    · next hal =>
      unfold execInstr at ht
      cases he : evalPairAddr s wd addr with
      | error k => simp only [he] at ht; exact ht.elim
      | ok p =>
        obtain ⟨e, wb⟩ := p
        obtain ⟨h1, h2⟩ := pairA_ok hR h he
        have hsay : addrSay s (.stp wd rt1 rt2 addr) = some e := by unfold addrSay; simp only [he]
        have ha := getA_ok h1 (fun x hx => ho x e hx hsay)
        have al1 : wbHasAlias rt1 wb = false := by
          rw [alias_ok h2]
          cases hq : aliasA rt1 (pairA al A wd addr).2 with
          | false => rfl
          | true => exact absurd (.inl hq) hal
        have al2 : wbHasAlias rt2 wb = false := by
          rw [alias_ok h2]
          cases hq : aliasA rt2 (pairA al A wd addr).2 with
          | false => rfl
          | true => exact absurd (.inr hq) hal
        simp only [he, al1, al2, Bool.or_self, Bool.false_eq_true, ite_false] at ht
        have ht : took w u (match checkMapped s e (mwOf wd).bytes, checkMapped s (e + BitVec.ofNat 64 (bytesOf wd)) (mwOf wd).bytes with
          | false, _ => .fault (.memUnmapped e) s
          | true, false => .fault (.memUnmapped (e + BitVec.ofNat 64 (bytesOf wd))) s
          | true, true => .next (advance (writeMem (writeMem (applyWb s wb) (mwOf wd) e (s.readGpr rt1 wd)) (mwOf wd) (e + BitVec.ofNat 64 (bytesOf wd)) (s.readGpr rt2 wd)))) := by
          cases wd <;> exact ht
        split at ht
        · exact ht.elim
        · exact ht.elim
        · have ht : u = advance (writeMem (writeMem (applyWb s wb) (mwOf wd) e (s.readGpr rt1 wd)) (mwOf wd) (e + BitVec.ofNat 64 (bytesOf wd)) (s.readGpr rt2 wd)) := ht
          rw [write_mask (mask_readW s rt1 wd), write_mask (mask_readW s rt2 wd)] at ht
          have r1 := writeMem_rest (applyWb s wb) (mwOf wd) e (s.readGpr rt1 .x)
          have r2 := writeMem_rest (writeMem (applyWb s wb) (mwOf wd) e (s.readGpr rt1 .x)) (mwOf wd) (e + BitVec.ofNat 64 (bytesOf wd)) (s.readGpr rt2 .x)
          have g := wb_good hR.num h h2
          subst ht
          refine ⟨by show (writeMem (writeMem (applyWb s wb) (mwOf wd) e (s.readGpr rt1 .x)) (mwOf wd) (e + BitVec.ofNat 64 (bytesOf wd)) (s.readGpr rt2 .x)).pc + 4#64 = _; rw [r2.1, r1.1, wbpc], good_pc ?_ _⟩
          split at hs
          · next hfar =>
            split at hs
            · cases hs
            · simp only [Option.some.injEq] at hs
              rw [← hs]
              refine good_far g (fun a ha => ?_) ?_ (r2.2.1.trans r1.2.1) (r2.2.2.1.trans r1.2.2.1)
              · rw [mem_wb]
                exact hf hfar a ha
              · rw [A64Leaf.writeMem_preserves_gprs, A64Leaf.writeMem_preserves_gprs]
          · simp only [Option.some.injEq] at hs
            rw [← hs]
            have hb : (a : AV) → a.Has R e → (a.add al (lit (bytesOf wd : Nat))).Has R (e + BitVec.ofNat 64 (bytesOf wd)) := fun a ha =>
              add_ok hR ha (has_lit hR.num _ _ (by cases wd <;> exact ⟨0, rfl⟩))
            refine store_good hD hR (store_good hD hR g ha ?_ (src_ok al1)) (hb _ ha) ?_ (fun r hr => ?_)
            · rw [readX_eq]; exact rdA_ok hR.num h rt1
            · rw [readX_eq]; exact rdA_ok hR.num h rt2
            · obtain ⟨k1, k2⟩ := src_ok al2 r hr
              exact ⟨k1, by rw [r1.2.2.2 r]; exact k2⟩
  | _ => cases hs

end A64Safe.Ub

import A64Safe.UbOps

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Ub

open A64 A64Run

abbrev Wb := Option (Reg × AV)

def addrA (al : Als) (A : St) (mw : MemWidth) : AddrMode → AV × Wb
  | .unsignedOff b imm => ((rdS A b).add al (lit (imm.setWidth 64 <<< mw.scale : BitVec 64).toNat), none)
  | .unscaledOff b imm => ((rdS A b).add al (lit imm.toInt), none)
  | .preIdx b imm => let e := (rdS A b).add al (lit imm.toInt); (e, some (b, e))
  | .postIdx b imm => (rdS A b, some (b, (rdS A b).add al (lit imm.toInt)))
  | .regOff b x ext sc => ((rdS A b).add al (extA al (rdA A x) ext (if sc then mw.scale else 0)), none)

def pairA (al : Als) (A : St) (w : Width) : PairAddrMode → AV × Wb
  | .off b imm => ((rdS A b).add al (lit (imm.toInt * (bytesOf w : Nat))), none)
  | .preIdx b imm => let e := (rdS A b).add al (lit (imm.toInt * (bytesOf w : Nat))); (e, some (b, e))
  | .postIdx b imm => (rdS A b, some (b, (rdS A b).add al (lit (imm.toInt * (bytesOf w : Nat)))))

def WbOk (R : Roots) : Wb → Option (Reg × BitVec 64) → Prop
  | none, none => True
  | some (b, a), some (c, v) => b = c ∧ a.Has R v
  | _, _ => False

theorem has_sint {R : Roots} (hR : R .num = 0) {n : Nat} (x : BitVec n) (hn : n ≤ 64) : (lit x.toInt).Has R (x.signExtend 64) := by
  refine has_lit hR _ _ ?_
  have h := BitVec.toInt_signExtend_of_le (x := x) hn
  have hj := BitVec.toInt_eq_toNat_cond (x.signExtend 64)
  rw [h] at hj
  split at hj <;> omega

theorem addrA_ok {al : Als} {D : Nat} {R : Roots} (hR : ROk al R) {A : St} {s : State} (h : Good D R A s) {mw : MemWidth} {m : AddrMode} {c : Bool}
    {e : BitVec 64} {wb : Option (Reg × BitVec 64)} (he : evalAddr s mw m c = .ok (e, wb)) : (addrA al A mw m).1.Has R e ∧ WbOk R (addrA al A mw m).2 wb := by
  unfold evalAddr at he
  simp only [] at he
  cases m <;> simp only [] at he <;> split at he <;> (try cases he) <;> (rename_i bv hb; split at hb <;> (try cases hb))
  · exact ⟨add_ok hR (rdS_ok h _) (has_nat hR.num _), trivial⟩
  · exact ⟨add_ok hR (rdS_ok h _) (has_sint hR.num _ (by decide)), trivial⟩
  · exact ⟨add_ok hR (rdS_ok h _) (has_sint hR.num _ (by decide)), rfl, add_ok hR (rdS_ok h _) (has_sint hR.num _ (by decide))⟩
  · exact ⟨rdS_ok h _, rfl, add_ok hR (rdS_ok h _) (has_sint hR.num _ (by decide))⟩
  · refine ⟨add_ok hR (rdS_ok h _) ?_, trivial⟩
    rw [readX_eq]
    exact extA_ok hR (rdA_ok hR.num h _) _ _

theorem scale_ok {R : Roots} (hR : R .num = 0) (w : Width) (x : BitVec 7) :
    (lit (x.toInt * (bytesOf w : Nat))).Has R (x.signExtend 64 <<< (match w with | .w => 2 | .x => 3)) := by
  refine has_lit hR _ _ ?_
  have h := BitVec.toInt_signExtend_of_le (x := x) (show 7 ≤ 64 by decide)
  have hj := BitVec.toInt_eq_toNat_cond (x.signExtend 64)
  rw [h] at hj
  cases w
  · show _ ∣ x.toInt * 4 - ((x.signExtend 64 <<< 2 : BitVec 64).toNat : Int)
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    split at hj <;> omega
  · show _ ∣ x.toInt * 8 - ((x.signExtend 64 <<< 3 : BitVec 64).toNat : Int)
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    split at hj <;> omega

theorem pairA_ok {al : Als} {D : Nat} {R : Roots} (hR : ROk al R) {A : St} {s : State} (h : Good D R A s) {w : Width} {m : PairAddrMode}
    {e : BitVec 64} {wb : Option (Reg × BitVec 64)} (he : evalPairAddr s w m = .ok (e, wb)) : (pairA al A w m).1.Has R e ∧ WbOk R (pairA al A w m).2 wb := by
  unfold evalPairAddr at he
  simp only [] at he
  cases m <;> simp only [] at he <;> split at he <;> (try cases he) <;> (rename_i bv hb; split at hb <;> (try cases hb))
  · exact ⟨add_ok hR (rdS_ok h _) (scale_ok hR.num w _), trivial⟩
  · exact ⟨add_ok hR (rdS_ok h _) (scale_ok hR.num w _), rfl, add_ok hR (rdS_ok h _) (scale_ok hR.num w _)⟩
  · exact ⟨rdS_ok h _, rfl, add_ok hR (rdS_ok h _) (scale_ok hR.num w _)⟩

def St.wb (A : St) : Wb → St
  | none => A
  | some (b, v) => A.setR true b v

theorem wb_good {D : Nat} {R : Roots} (hR : R .num = 0) {A : St} {s : State} (h : Good D R A s) {a : Wb} {b : Option (Reg × BitVec 64)} (hw : WbOk R a b) :
    Good D R (A.wb a) (applyWb s b) := by
  cases a with
  | none => cases b with
    | none => exact h
    | some _ => exact hw.elim
  | some a => cases b with
    | none => exact hw.elim
    | some b =>
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      obtain ⟨h1, h2⟩ := hw
      have h1 : a1 = b1 := h1
      subst h1
      exact wrR_good hR h (spf := true) h2

def aliasA (rt : Reg) : Wb → Bool
  | none => false
  | some (b, _) => b != Reg.sp && rt == b

theorem alias_ok {R : Roots} {rt : Reg} {a : Wb} {b : Option (Reg × BitVec 64)} (hw : WbOk R a b) : wbHasAlias rt b = aliasA rt a := by
  cases a with
  | none => cases b with
    | none => rfl
    | some _ => exact hw.elim
  | some a => cases b with
    | none => exact hw.elim
    | some b =>
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      have h1 : a1 = b1 := hw.1
      subst h1
      rfl

def exact (a : AV) : Option Int := if a.root = .sp ∧ a.lo = a.hi then some a.lo else none

theorem exact_ok {R : Roots} {a : AV} {o : Int} {e : BitVec 64} (h : exact a = some o) (ha : a.Has R e) : e = spAt R o := by
  unfold exact at h
  split at h
  · next k =>
    cases h
    obtain ⟨p, l, u, _, d⟩ := ha
    rw [k.1] at d
    have : p = a.lo := by omega
    subst this
    apply BitVec.eq_of_toNat_eq
    unfold spAt
    rw [BitVec.toNat_ofInt]
    have := e.isLt
    omega
  · cases h

def wide (mw : MemWidth) : AV := match mw with | .x => top | .w => ⟨.num, 0, 4294967295, 1, 0⟩ | .h => ⟨.num, 0, 65535, 1, 0⟩ | .b => ⟨.num, 0, 255, 1, 0⟩

theorem mask_wide {R : Roots} (hR : R .num = 0) {mw : MemWidth} {v : BitVec 64} (h : v = maskMemWidth mw v) : (wide mw).Has R v := by
  rw [h]
  cases mw with
  | x => exact has_top hR _
  | w =>
    refine has_range hR (by omega) ?_
    show (((v.setWidth 32).setWidth 64 : BitVec 64).toNat : Int) ≤ _
    simp only [BitVec.toNat_setWidth]
    omega
  | h =>
    refine has_range hR (by omega) ?_
    show (((v.setWidth 16).setWidth 64 : BitVec 64).toNat : Int) ≤ _
    simp only [BitVec.toNat_setWidth]
    omega
  | b =>
    refine has_range hR (by omega) ?_
    show (((v.setWidth 8).setWidth 64 : BitVec 64).toNat : Int) ≤ _
    simp only [BitVec.toNat_setWidth]
    omega

def findC (A : St) (o : Int) (mw : MemWidth) : Option Cell := A.cells.find? fun c => decide (c.off = o ∧ c.mw = mw)

theorem findC_ok {A : St} {o : Int} {mw : MemWidth} {c : Cell} (h : findC A o mw = some c) : c ∈ A.cells ∧ c.off = o ∧ c.mw = mw := by
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  exact ⟨h1, of_decide_eq_true h2⟩

def loadA (A : St) (a : AV) (mw : MemWidth) : AV :=
  match exact a with
  | some o => match findC A o mw with
    | some c => c.v
    | none => wide mw
  | none => wide mw

theorem loadA_ok {D : Nat} {R : Roots} (hR : R .num = 0) {A : St} {s : State} (h : Good D R A s) {a : AV} {e v : BitVec 64} {mw : MemWidth} (ha : a.Has R e)
    (hv : readMem s mw e = some v) : (loadA A a mw).Has R v := by
  have hw := mask_wide hR (readMem_mask hv)
  unfold loadA
  split
  · next o ho =>
    split
    · next c hc =>
      obtain ⟨h1, rfl, rfl⟩ := findC_ok hc
      obtain ⟨_, _, x, h2, h3⟩ := h.cell c h1
      rw [exact_ok ho ha] at hv
      unfold cellVal at h2
      rw [hv] at h2
      cases h2
      exact h3
    · exact hw
  · exact hw

def bitsM (mw : MemWidth) : Nat := 8 * mw.bytes

def signedA (al : Als) (w : Width) (mw : MemWidth) (a : AV) : AV := if mw = .x then a else cut al w (a.sext al (bitsM mw))

theorem signedA_ok {al : Als} {R : Roots} (hR : ROk al R) {s : State} {w : Width} {mw : MemWidth} {a : AV} {e v : BitVec 64}
    (ha : ∀ x, readMem s mw e = some x → a.Has R x) (hv : readMemSigned s mw w e = some v) : (signedA al w mw a).Has R v := by
  have k (n : Nat) (x : BitVec n) (hn : n ≤ 64) : (x.setWidth 64).setWidth n = x := by
    apply BitVec.eq_of_toNat_eq
    have h1 := x.isLt
    have h2 : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) hn
    simp only [BitVec.toNat_setWidth]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1 h2), Nat.mod_eq_of_lt h1]
  unfold signedA
  cases mw with
  | x => exact ha v hv
  | b =>
    simp only [readMemSigned, Option.map_eq_some_iff] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    have h1 := ha (x.setWidth 64) (by simp only [readMem, hx, Option.map_some])
    have h2 := cut_ok hR (sext_ok hR h1 8 (by decide) (by decide)) w
    rw [k 8 x (by decide)] at h2
    rw [maskWidth_eq]
    exact h2
  | h =>
    simp only [readMemSigned, Option.map_eq_some_iff] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    have h1 := ha (x.setWidth 64) (by simp only [readMem, hx, Option.map_some])
    have h2 := cut_ok hR (sext_ok hR h1 16 (by decide) (by decide)) w
    rw [k 16 x (by decide)] at h2
    rw [maskWidth_eq]
    exact h2
  | w =>
    simp only [readMemSigned, Option.map_eq_some_iff] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    have h1 := ha (x.setWidth 64) (by simp only [readMem, hx, Option.map_some])
    have h2 := cut_ok hR (sext_ok hR h1 32 (by decide) (by decide)) w
    rw [k 32 x (by decide)] at h2
    rw [maskWidth_eq]
    exact h2

def St.setLink (A : St) (rt : Reg) (v : AV) (o : Option Int) : St :=
  let B := A.setR false rt v
  match o with
  | some o => if rt = 31#5 then B else { B with cp := (rt.toNat, o) :: B.cp }
  | none => B

theorem setLink_good {D : Nat} {R : Roots} (hR : R .num = 0) {A : St} {s : State} (h : Good D R A s) {rt : Reg} {v : AV} {x : BitVec 64} {o : Option Int}
    (hv : v.Has R x) (hl : ∀ p, o = some p → ∀ c, c ∈ A.cells → c.off = p → ∀ y, cellVal R s c = some y → y = maskMemWidth c.mw x) :
    Good D R (A.setLink rt v o) (s.writeGpr rt .x x) := by
  have g : Good D R (A.setR false rt v) (s.writeGpr rt .x x) := wrR_good hR h (spf := false) hv
  unfold St.setLink
  simp only []
  split
  · next o =>
    split
    · exact g
    · next e =>
      refine ⟨g.x, g.sp, g.cell, fun p hp => ?_, g.fl⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨ne31 e, fun c hc ho y hy => ?_⟩
        rw [gpr_write_self _ _ _ _ e]
        have hc' : c ∈ A.cells := by
          unfold St.setR at hc
          rw [ite_eq_right e] at hc
          exact hc
        refine hl o rfl c hc' ho y ?_
        unfold cellVal at hy ⊢
        rw [← hy]
        exact (readMem_congr (write_mem _ _ _ _) _ _).symm
      · exact g.cp p hp
  · exact g

def linkA (A : St) (a : AV) (mw : MemWidth) (ld : Bool) : Option Int :=
  match exact a with
  | some o => if ld ∨ (findC A o mw).isNone then none else (if (A.cells.filter fun c => decide (c.off = o)).all (fun c => c.mw == mw) then some o else none)
  | none => none

theorem linkA_ok {D : Nat} {R : Roots} {A : St} {s : State} {a : AV} {e v : BitVec 64} {mw : MemWidth} {ld : Bool} (_ : Good D R A s) (ha : a.Has R e)
    (hv : readMem s mw e = some v) : ∀ p, linkA A a mw ld = some p → ∀ c, c ∈ A.cells → c.off = p → ∀ y, cellVal R s c = some y → y = maskMemWidth c.mw v := by
  intro p hp c hc ho y hy
  unfold linkA at hp
  split at hp
  · next o ho' =>
    split at hp
    · cases hp
    · split at hp
      · next hall =>
        cases hp
        have h1 := List.all_eq_true.mp hall c (List.mem_filter.mpr ⟨hc, decide_eq_true ho⟩)
        have h2 : c.mw = mw := beq_iff_eq.mp h1
        rw [exact_ok ho' ha, ← ho, ← h2] at hv
        unfold cellVal at hy
        rw [hv] at hy
        cases hy
        exact readMem_mask hv
      · cases hp
  · cases hp

theorem cells_wb (A : St) (w : Wb) : (A.wb w).cells = A.cells := by
  unfold St.wb
  split
  · rfl
  · unfold St.setR
    split
    · rfl
    · rfl

theorem mem_wb (s : State) (b : Option (Reg × BitVec 64)) : (applyWb s b).mem = s.mem := applyWb_mem s b

theorem load_good {D : Nat} {R : Roots} (hR : R .num = 0) {A : St} {s : State} (h : Good D R A s) {a : Wb} {b : Option (Reg × BitVec 64)} (hw : WbOk R a b)
    {rt : Reg} {v : AV} {x : BitVec 64} {o : Option Int} (hv : v.Has R x)
    (hl : ∀ p, o = some p → ∀ c, c ∈ A.cells → c.off = p → ∀ y, cellVal R s c = some y → y = maskMemWidth c.mw x) :
    Good D R ((A.wb a).setLink rt v o) ((applyWb s b).writeGpr rt .x x) := by
  refine setLink_good hR (wb_good hR h hw) hv ?_
  rw [cells_wb]
  intro p hp c hc ho y hy
  refine hl p hp c hc ho y ?_
  unfold cellVal at hy ⊢
  rw [← hy]
  exact (readMem_congr (mem_wb _ _) _ _).symm

def InFr (D : Nat) (R : Roots) (a : BitVec 64) : Prop := ∃ o : Int, -(D : Int) ≤ o ∧ o < 0 ∧ a = spAt R o

theorem spAt_add (R : Roots) (o : Int) (j : Nat) : spAt R o + BitVec.ofNat 64 j = spAt R (o + j) := by
  unfold spAt
  rw [show BitVec.ofNat 64 j = BitVec.ofInt 64 (j : Int) from (BitVec.ofInt_natCast 64 j).symm, ← BitVec.ofInt_add]
  congr 1
  omega

theorem place_sub {P : BitVec 64 → Prop} {R : Roots} {s t : State} {l l' : List Cell} {mw : MemWidth} {o : Option Int} (hs : ∀ c, c ∈ l' → c ∈ l ∧ cellVal R t c = cellVal R s c)
    (h : OnPlace P R s l mw o) : OnPlace P R t l' mw o := by
  unfold OnPlace at h ⊢
  split
  · trivial
  · intro c hc h1 h2 v hv
    obtain ⟨a1, a2⟩ := hs c hc
    exact h c a1 h1 h2 v (by rw [← a2]; exact hv)

theorem flags_sub {R : Roots} {s t : State} {l l' : List Cell} {fl : Option Cmp} {n : Nzcv} {cc : Option (Cmp × Cond × BitVec 4)}
    (hs : ∀ c, c ∈ l' → c ∈ l ∧ cellVal R t c = cellVal R s c) (hg : t.gprs = s.gprs) (h : FlagsOk R s l fl n cc) : FlagsOk R t l' fl n cc := by
  have hr (k : Nat) : gpr t k = gpr s k := by unfold gpr; rw [hg]
  have one {c : Cmp} {n : Nzcv} {x y : BitVec c.w.bits} (k : c.Holds R s l n x y) : c.Holds R t l' n x y :=
    ⟨k.fl, k.a, k.b, fun r e => (by rw [hr]; exact k.ra r e), fun r e => (by rw [hr]; exact k.rb r e), place_sub hs k.ca, place_sub hs k.cb, fun r e => (by rw [hr]; exact k.rz r e)⟩
  cases cc with
  | none =>
    intro c hc
    obtain ⟨x, y, k⟩ := h c hc
    exact ⟨x, y, one k⟩
  | some p =>
    obtain ⟨n0, n1, ⟨x, y, k⟩, h2, h3⟩ := h
    refine ⟨n0, n1, ⟨x, y, one k⟩, fun c hc => ?_, h3⟩
    obtain ⟨x, y, k⟩ := h2 c hc
    exact ⟨x, y, one k⟩

theorem good_cells {D : Nat} {R : Roots} {A : St} {s t : State} (h : Good D R A s) {l : List Cell} (hs : ∀ c, c ∈ l → c ∈ A.cells ∧ cellVal R t c = cellVal R s c)
    (hg : t.gprs = s.gprs) (hsp : t.sp = s.sp) (hn : t.nzcv = s.nzcv) : Good D R { A with cells := l } t where
  x r hr := by
    have := h.x r hr
    unfold gpr at this ⊢
    rw [hg]
    exact this
  sp := by rw [hsp]; exact h.sp
  cell c hc := by
    obtain ⟨a1, a2⟩ := hs c hc
    obtain ⟨h1, h2, x, h3, h4⟩ := h.cell c a1
    exact ⟨h1, h2, x, by rw [a2]; exact h3, h4⟩
  cp p hp := by
    obtain ⟨h1, h2⟩ := h.cp p hp
    refine ⟨h1, fun c hc ho x hx => ?_⟩
    obtain ⟨a1, a2⟩ := hs c hc
    have e : gpr t p.1 = gpr s p.1 := by unfold gpr; rw [hg]
    rw [e]
    exact h2 c a1 ho x (by rw [← a2]; exact hx)
  fl := by rw [hn]; exact flags_sub hs hg h.fl

theorem cell_far {D : Nat} {R : Roots} {A : St} {s t : State} (h : Good D R A s) (hm : ∀ a, InFr D R a → t.mem a = s.mem a) (c : Cell) (hc : c ∈ A.cells) :
    cellVal R t c = cellVal R s c := by
  obtain ⟨h1, h2, _⟩ := h.cell c hc
  unfold cellVal
  apply readMem_bytes
  intro i hi
  apply hm
  exact ⟨c.off + i, by omega, by omega, spAt_add R c.off i⟩

theorem good_far {D : Nat} {R : Roots} {A : St} {s t : State} (h : Good D R A s) (hm : ∀ a, InFr D R a → t.mem a = s.mem a)
    (hg : t.gprs = s.gprs) (hsp : t.sp = s.sp) (hn : t.nzcv = s.nzcv) : Good D R A t :=
  good_cells h (l := A.cells) (fun c hc => ⟨hc, cell_far h hm c hc⟩) hg hsp hn

def Cmp.dropOff (c : Cmp) (o : Int) : Cmp := { c with ca := if c.ca = some o then none else c.ca, cb := if c.cb = some o then none else c.cb }

def maskA (al : Als) (mw : MemWidth) (a : AV) : AV := match mw with | .x => a | .w => a.zext al 32 | .h => a.zext al 16 | .b => a.zext al 8

theorem maskA_ok {al : Als} {R : Roots} (hR : ROk al R) (mw : MemWidth) {a : AV} {v : BitVec 64} (h : a.Has R v) : (maskA al mw a).Has R (maskMemWidth mw v) := by
  cases mw with
  | x => exact h
  | w => exact zext_ok hR h 32 (by show ((v.setWidth 32).setWidth 64 : BitVec 64).toNat = _; simp only [BitVec.toNat_setWidth]; omega)
  | h => exact zext_ok hR h 16 (by show ((v.setWidth 16).setWidth 64 : BitVec 64).toNat = _; simp only [BitVec.toNat_setWidth]; omega)
  | b => exact zext_ok hR h 8 (by show ((v.setWidth 8).setWidth 64 : BitVec 64).toNat = _; simp only [BitVec.toNat_setWidth]; omega)

def St.kill (A : St) (lo hi : Int) : St := { A with cells := A.cells.filter fun c => decide (c.off + c.mw.bytes ≤ lo ∨ hi ≤ c.off) }

def St.addCell (A : St) (c : Cell) (rt : Option Nat) : St :=
  let cp := A.cp.filter fun p => p.2 != c.off
  { A with cells := c :: A.cells, cp := (match rt with | some r => (r, c.off) :: cp | none => cp), fl := A.fl.map (·.dropOff c.off), cc := A.cc.map fun p => (p.1.dropOff c.off, p.2) }

def big : Int := 4611686018427387904

def storeA (al : Als) (D : Nat) (A : St) (a : AV) (mw : MemWidth) (v : AV) (rt : Option Nat) : St :=
  if a.root = .sp ∧ -big ≤ a.lo ∧ a.hi ≤ big then
    let B := A.kill a.lo (a.hi + mw.bytes)
    if a.lo = a.hi ∧ -(D : Int) ≤ a.lo ∧ a.lo + mw.bytes ≤ 0 then B.addCell ⟨a.lo, mw, maskA al mw v⟩ rt else B
  else { A with cells := [] }

theorem wr_far {m : Mem} {a v x : BitVec 64} {n : Nat} (h : n ≤ (x - a).toNat) : wr m a n v x = m x := by
  unfold wr
  exact ite_eq_right (by omega)

theorem wr_near {m : Mem} {a v x : BitVec 64} {n : Nat} (h : (x - a).toNat < n) : wr m a n v x = some (byteOf v (x - a).toNat) := by
  unfold wr
  exact ite_eq_left h

theorem bytes_le (mw : MemWidth) : 1 ≤ mw.bytes ∧ mw.bytes ≤ 8 := by cases mw <;> decide

theorem kill_ok {D : Nat} (hD : (D : Int) ≤ big) {R : Roots} {A : St} {s : State} (h : Good D R A s) {a : AV} {e v : BitVec 64} {mw : MemWidth} (ha : a.Has R e)
    (hr : a.root = .sp ∧ -big ≤ a.lo ∧ a.hi ≤ big) : Good D R (A.kill a.lo (a.hi + mw.bytes)) (writeMem s mw e v) := by
  have hrest := writeMem_rest s mw e v
  refine good_cells h (fun c hc => ?_) (A64Leaf.writeMem_preserves_gprs _ _ _ _) hrest.2.1 hrest.2.2.1
  obtain ⟨h1, h2⟩ := List.mem_filter.mp hc
  refine ⟨h1, ?_⟩
  have h2 := of_decide_eq_true h2
  obtain ⟨b1, b2, _⟩ := h.cell c h1
  obtain ⟨o, l, u, _, d⟩ := ha
  rw [hr.1] at d
  unfold cellVal
  apply readMem_bytes
  intro i hi
  rw [writeMem_all]
  apply wr_far
  rw [spAt_add]
  unfold spAt
  rw [BitVec.toNat_sub, BitVec.toNat_ofInt]
  have := bytes_le mw
  have := bytes_le c.mw
  have he := e.isLt
  unfold big at hD hr
  omega

theorem holds_off {R : Roots} {s : State} {l : List Cell} {c : Cell} {k : Cmp} {n : Nzcv} {x y : BitVec k.w.bits} (h : k.Holds R s l n x y) :
    (k.dropOff c.off).Holds R s (c :: l) n x y := by
  have one {P : BitVec 64 → Prop} {mw : MemWidth} {o : Option Int} (h : OnPlace P R s l mw o) : OnPlace P R s (c :: l) mw (if o = some c.off then none else o) := by
    unfold OnPlace at h ⊢
    split
    · trivial
    · next p hp =>
      split at hp
      · cases hp
      · next hne =>
        subst hp
        intro c' hc h1 h2 v hv
        rcases List.mem_cons.mp hc with rfl | hc
        · exact absurd (by rw [h1]) hne
        · exact h c' hc h1 h2 v hv
  exact ⟨h.fl, h.a, h.b, h.ra, h.rb, one h.ca, one h.cb, h.rz⟩

theorem addCell_good {D : Nat} {R : Roots} {A : St} {s : State} (h : Good D R A s) {c : Cell} {rt : Option Nat} {x : BitVec 64}
    (hb : -(D : Int) ≤ c.off ∧ c.off + c.mw.bytes ≤ 0) (hv : cellVal R s c = some x) (hx : c.v.Has R x)
    (hd : ∀ c', c' ∈ A.cells → c'.off ≠ c.off) (hrt : ∀ r, rt = some r → r < 31 ∧ x = maskMemWidth c.mw (gpr s r)) : Good D R (A.addCell c rt) s where
  x := h.x
  sp := h.sp
  cell c' hc := by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨hb.1, hb.2, x, hv, hx⟩
    · exact h.cell c' hc
  cp p hp := by
    have old (hp : p ∈ A.cp.filter fun p => p.2 != c.off) : p.1 < 31 ∧ ∀ c', c' ∈ c :: A.cells → c'.off = p.2 → ∀ v, cellVal R s c' = some v → v = maskMemWidth c'.mw (gpr s p.1) := by
      obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
      have h2 : p.2 ≠ c.off := by simpa using h2
      obtain ⟨h3, h4⟩ := h.cp p h1
      refine ⟨h3, fun c' hc ho v hv => ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact absurd ho.symm h2
      · exact h4 c' hc ho v hv
    change p ∈ (match rt with | some r => (r, c.off) :: _ | none => _) at hp
    cases rt with
    | none => exact old hp
    | some r =>
      rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨(hrt r rfl).1, fun c' hc ho v hv' => ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · rw [hv] at hv'
          cases hv'
          exact (hrt r rfl).2
        · exact absurd ho (hd c' hc)
      · exact old hp
  fl := by
    have hf := h.fl
    show FlagsOk R s (c :: A.cells) (A.fl.map (·.dropOff c.off)) s.nzcv (A.cc.map fun p => (p.1.dropOff c.off, p.2))
    have one (n : Nzcv) (h : ∀ k, A.fl = some k → ∃ x y, k.Holds R s A.cells n x y) (k : Cmp) (hk : A.fl.map (·.dropOff c.off) = some k) : ∃ x y, k.Holds R s (c :: A.cells) n x y := by
      rw [Option.map_eq_some_iff] at hk
      obtain ⟨k', h1, rfl⟩ := hk
      obtain ⟨x, y, h2⟩ := h k' h1
      exact ⟨x, y, holds_off h2⟩
    cases hcc : A.cc with
    | none => rw [hcc] at hf; exact one _ hf
    | some p =>
      rw [hcc] at hf
      obtain ⟨n0, n1, ⟨x, y, k⟩, h2, h3⟩ := hf
      exact ⟨n0, n1, ⟨x, y, holds_off k⟩, one n1 h2, h3⟩

theorem store_good {al : Als} {D : Nat} (hD : (D : Int) ≤ big) {R : Roots} (hR : ROk al R) {A : St} {s : State} (h : Good D R A s) {a v : AV} {e x : BitVec 64} {mw : MemWidth} {rt : Option Nat}
    (ha : a.Has R e) (hv : v.Has R x) (hrt : ∀ r, rt = some r → r < 31 ∧ gpr s r = x) :
    Good D R (storeA al D A a mw v rt) (writeMem s mw e x) := by
  have hrest := writeMem_rest s mw e x
  unfold storeA
  split
  · next hr =>
    have g := kill_ok hD h (v := x) (mw := mw) ha hr
    simp only []
    split
    · next hb =>
      have he : e = spAt R a.lo := exact_ok (o := a.lo) (by unfold exact; rw [ite_eq_left ⟨hr.1, hb.1⟩]) ha
      have hval : cellVal R (writeMem s mw e x) ⟨a.lo, mw, maskA al mw v⟩ = some (maskMemWidth mw x) := by
        unfold cellVal
        apply readMem_back
        intro i hi
        rw [writeMem_all, ← he]
        have h8 := bytes_le mw
        have k : (e + BitVec.ofNat 64 i - e).toNat = i := by
          rw [sub_self_add, BitVec.toNat_ofNat]
          have hi' : i < mw.bytes := hi
          omega
        rw [wr_near (by rw [k]; exact hi), k]
      refine addCell_good g hb.2 hval (maskA_ok hR mw hv) (fun c' hc => ?_) (fun r hrr => ?_)
      · obtain ⟨_, h2⟩ := List.mem_filter.mp hc
        have h2 := of_decide_eq_true h2
        have := bytes_le mw
        have := bytes_le c'.mw
        intro e
        have e : c'.off = a.lo := e
        omega
      · obtain ⟨h1, h2⟩ := hrt r hrr
        exact ⟨h1, by rw [hrest.2.2.2 r, h2]⟩
    · exact g
  · exact good_cells h (fun c hc => by cases hc) (A64Leaf.writeMem_preserves_gprs _ _ _ _) hrest.2.1 hrest.2.2.1

end A64Safe.Ub

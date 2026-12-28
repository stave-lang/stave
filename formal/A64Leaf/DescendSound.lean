import A64Leaf.Descend
import A64Leaf.BlockSound
import A64Leaf.WholeDefs

set_option autoImplicit false

namespace A64Leaf.Descend

structure Here (c : Code) (pc : BitVec 64) (i : A64.Instr) : Prop where
  aligned : pc.toNat % 4 = 0
  inside : c.inBounds pc 4 = true
  word : ∃ w, c.decodeAt pc = some (w, i)

theorem follow_cons {c : Code} {pc e : BitVec 64} {i : A64.Instr} {is : List A64.Instr} (h : follow c pc (i :: is) = some e) :
    Here c pc i ∧ follow c (pc + 4#64) is = some e := by
  unfold follow at h
  split at h
  · rename_i hp
    split at h
    · rename_i w j hd
      split at h
      · rename_i he
        exact ⟨⟨hp.1, hp.2, w, he ▸ hd⟩, h⟩
      · cases h
    · cases h
  · cases h

theorem follow_nil {c : Code} {pc e : BitVec 64} (h : follow c pc [] = some e) : pc = e := by
  unfold follow at h
  exact Option.some.inj h

theorem Here.step {c : Code} {a : A64.State} {pc : BitVec 64} {i : A64.Instr} (h : Here c pc i) (hc : CodeLoaded c a)
    (hpc : a.pc = pc) : ∃ w, A64.step a = A64.execInstr a w i := by
  obtain ⟨w, hw⟩ := h.word
  subst hpc
  exact ⟨w, A64Leaf.code_step_eq_execInstr hc h.aligned h.inside hw⟩

theorem checkMapped_none {a : A64.State} {x : BitVec 64} {n : Nat} (h : a.mem x = none) : A64.checkMapped a x (n + 1) = false := by
  unfold A64.checkMapped
  rw [h]
  rfl

theorem checkMapped_some {a : A64.State} {x : BitVec 64} (h : ∀ j : Nat, j < 8 → ∃ b : BitVec 8, a.mem (x + BitVec.ofNat 64 j) = some b) :
    A64.checkMapped a x 8 = true := A64Leaf.checkMapped_of_mem_exists 8 h

theorem sub_carry (x y : BitVec 64) : BitVec.ofNat 64 (x.toNat + (~~~y).toNat + 1) = x - y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_sub, BitVec.toNat_not]
  have h1 := x.isLt
  have h2 := y.isLt
  congr 1
  omega

theorem sub_toNat {s : BitVec 64} {k : Nat} (h : k ≤ s.toNat) : (s - BitVec.ofNat 64 k).toNat = s.toNat - k := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have := s.isLt
  omega

section Steps

variable {c : Code} {a : A64.State} {pc : BitVec 64}

theorem step_less {i : BitVec 12} {sh : Bool} {n : Nat} (h : Here c pc (.addSubImm .sub .x 31#5 31#5 i sh)) (hc : CodeLoaded c a)
    (hpc : a.pc = pc) (hn : (if sh then i.setWidth 64 <<< 12 else i.setWidth 64) = BitVec.ofNat 64 n) :
    A64.step a = .next { a with sp := a.sp - BitVec.ofNat 64 n, pc := pc + 4#64 } := by
  obtain ⟨w, hs⟩ := h.step hc hpc
  rw [hs]
  subst hpc
  have e : BitVec.ofNat 64 (a.sp.toNat + (~~~(if sh then i.setWidth 64 <<< 12 else i.setWidth 64)).toNat + 1) =
      a.sp - BitVec.ofNat 64 n := by rw [hn, sub_carry]
  exact congrArg (fun x => A64.StepOut.next { a with sp := x, pc := a.pc + 4#64 }) e

theorem step_link (h : Here c pc Asm.link) (hc : CodeLoaded c a) (hpc : a.pc = pc) :
    A64.step a = .next ((a.writeGpr 29#5 .x a.sp).setPc (pc + 4#64)) := by
  obtain ⟨w, hs⟩ := h.step hc hpc
  rw [hs]
  subst hpc
  show A64.StepOut.next ((a.writeGpr 29#5 .x (BitVec.ofNat 64 (a.sp.toNat + 0 + 0))).setPc (a.pc + 4#64)) = _
  rw [Nat.add_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem aligned16 {x : BitVec 64} (h : x.toNat % 16 = 0) : A64.isAligned x 16 = true := by
  unfold A64.isAligned
  rw [h]
  rfl

theorem touch_eq (w : BitVec 32) (ha : a.sp.toNat % 16 = 0) : A64.execInstr a w Asm.touch =
    if (!A64.checkMapped a a.sp 8) = true then .fault (.memUnmapped a.sp) a else .next (A64.advance (A64.writeMem a .x a.sp 0#64)) := by
  have he : A64.evalAddr a .x (.unsignedOff 31#5 0#12) = .ok (a.sp, none) := by
    unfold A64.evalAddr
    dsimp only
    rw [show a.readGprSp 31#5 .x = a.sp from rfl, aligned16 ha]
    show Except.ok (a.sp + 0#64, none) = _
    rw [BitVec.add_zero]
  unfold Asm.touch A64.execInstr
  dsimp only
  rw [he]
  rfl

theorem step_mapped (h : Here c pc Asm.touch) (hc : CodeLoaded c a) (hpc : a.pc = pc) (ha : a.sp.toNat % 16 = 0)
    (hm : A64.checkMapped a a.sp 8 = true) : A64.step a = .next (A64.advance (A64.writeMem a .x a.sp 0#64)) := by
  obtain ⟨w, hs⟩ := h.step hc hpc
  rw [hs, touch_eq w ha, hm]
  rfl

theorem step_touch (h : Here c pc Asm.touch) (hc : CodeLoaded c a) (hpc : a.pc = pc) (ha : a.sp.toNat % 16 = 0)
    (hm : ∀ j : Nat, j < 8 → ∃ b : BitVec 8, a.mem (a.sp + BitVec.ofNat 64 j) = some b) :
    A64.step a = .next (A64.advance (A64.writeMem a .x a.sp 0#64)) := step_mapped h hc hpc ha (checkMapped_some hm)

theorem no_touch (h : Here c pc Asm.touch) (hc : CodeLoaded c a) (hpc : a.pc = pc) (ha : a.sp.toNat % 16 = 0)
    (hm : a.mem a.sp = none) : A64.step a = .fault (.memUnmapped a.sp) a := by
  obtain ⟨w, hs⟩ := h.step hc hpc
  rw [hs, touch_eq w ha, checkMapped_none hm]
  rfl

end Steps

theorem writeMem_rest (s : A64.State) (x v : BitVec 64) : (A64.writeMem s .x x v).pc = s.pc ∧ (A64.writeMem s .x x v).sp = s.sp ∧
    (A64.writeMem s .x x v).sysregs = s.sysregs ∧ (A64.writeMem s .x x v).gprs = s.gprs :=
  ⟨A64Leaf.writeMem_preserves_pc s .x x v, A64Leaf.writeMem_preserves_sp s .x x v,
    by simp [A64.writeMem, A64.State.writeU32, A64.State.writeU64, A64.State.writeByte], A64Leaf.writeMem_preserves_gprs s .x x v⟩

theorem advance_rest (s : A64.State) : (A64.advance s).pc = s.pc + 4#64 ∧ (A64.advance s).sp = s.sp ∧ (A64.advance s).mem = s.mem ∧
    (A64.advance s).sysregs = s.sysregs ∧ (A64.advance s).gprs = s.gprs := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem read_gprs {s t : A64.State} (h : s.gprs = t.gprs) (r : A64.Reg) : readReg s r = readReg t r := by
  unfold A64Leaf.readReg A64.State.readGpr
  rw [h]

section Push

variable {a : A64.State}

theorem push_eq (w : BitVec 32) (ha : a.sp.toNat % 16 = 0) : A64.execInstr a w Asm.push =
    match A64.checkMapped a (a.sp - 16#64) 8, A64.checkMapped a (a.sp - 16#64 + 8#64) 8 with
    | false, _ => .fault (.memUnmapped (a.sp - 16#64)) a
    | true, false => .fault (.memUnmapped (a.sp - 16#64 + 8#64)) a
    | true, true => .next (A64.advance (A64.writeMem (A64.writeMem { a with sp := a.sp - 16#64 } .x (a.sp - 16#64) (readReg a 29#5)) .x
        (a.sp - 16#64 + 8#64) (readReg a 30#5))) := by
  have he : A64.evalPairAddr a .x (.preIdx 31#5 (-2#7)) = .ok (a.sp - 16#64, some (31#5, a.sp - 16#64)) := by
    unfold A64.evalPairAddr
    dsimp only
    rw [show a.readGprSp 31#5 .x = a.sp from rfl, aligned16 ha]
    show Except.ok (a.sp + -16#64, some (31#5, a.sp + -16#64)) = _
    rw [← BitVec.sub_eq_add_neg]
  unfold Asm.push A64.execInstr
  dsimp only
  rw [he]
  rfl

end Push

def plain : A64.Instr → Bool
  | .brk _ | .udf _ | .bl _ | .movWide .. | .logicImm .. => false
  | _ => true

theorem runs_on {c : Code} {tenv : TrapEnv} {lr : BitVec 64} {a : A64.State} {i : A64.Instr} (h : Here c a.pc i)
    (hi : plain i = true) : ¬ leafStop c tenv lr a := by
  intro hs
  rcases hs with ⟨hs, hlr⟩ | hs
  · have h6 := h.inside
    rw [hs] at h6
    unfold Code.inBounds at h6 hlr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h6
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hlr
    omega
  · obtain ⟨w, hw⟩ := h.word
    rw [decodeTrapStub_none_of_instr (tenv := tenv) hw (fun _ e => by subst e; cases hi) (fun _ e => by subst e; cases hi)
      (fun _ e => by subst e; cases hi) (fun _ _ _ _ _ e => by subst e; cases hi) (fun _ _ _ _ _ _ _ e => by subst e; cases hi)] at hs
    cases hs

theorem in_locals {L : Layout} {c : Code} {locals d : Nat} (hOk : L.Ok c) (hfm : L.frameMode = .leafFrame locals []) {x : BitVec 64}
    (hx : x = L.entrySp - BitVec.ofNat 64 (16 + d)) (h8 : 8 ≤ d) (hd : d ≤ locals) :
    x.toNat = L.entrySp.toNat - (16 + d) ∧ L.localsSpan.contains x 8 = true := by
  have hm := layoutOk_leaf_props hOk hfm
  have hlt := L.entrySp.isLt
  have hn : x.toNat = L.entrySp.toNat - (16 + d) := by rw [hx]; exact sub_toNat (by omega)
  refine ⟨hn, ?_⟩
  unfold Span.contains Layout.localsSpan
  rw [hfm]
  simp only [FrameMode.locals, Bool.and_eq_true, decide_eq_true_eq]
  have h1 : L.frameSpan.base.toNat ≤ x.toNat := by omega
  have h2 : x.toNat + 8 ≤ L.frameSpan.base.toNat + locals := by omega
  have h3 : x.toNat + 8 ≤ 2 ^ 64 := by omega
  exact ⟨⟨h1, decide_eq_true h2⟩, h3, by rw [(layoutOk_holes hOk (by rw [hfm]; exact nofun)).1, hfm]; rfl⟩

theorem off_toNat {x : BitVec 64} {j : Nat} (h : x.toNat + 8 ≤ 2 ^ 64) (hj : j < 8) : (x + BitVec.ofNat 64 j).toNat = x.toNat + j := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem byte_in {s : Span} {x : BitVec 64} (h : s.contains x 8 = true) {j : Nat} (hj : j < 8) :
    s.contains (x + BitVec.ofNat 64 j) 1 = true := Span.contains_byte h hj

theorem apart_of {s t : Span} (h : s.disjoint t = true) {x : BitVec 64} (hs : s.contains x 1 = true) : t.contains x 1 = false := by
  cases hc : t.contains x 1 with
  | false => rfl
  | true => exact absurd rfl (span_disjoint_ne h hs hc)

def Outside (L : Layout) (g h : BitVec 64 → Option (BitVec 8)) : Prop := ∀ x, L.localsSpan.contains x 1 = false → h x = g x

theorem not_locals {L : Layout} {c : Code} (hOk : L.Ok c) {x : BitVec 64} (h : L.frameSpan.contains x 1 = false) :
    L.localsSpan.contains x 1 = false := by
  cases hc : L.localsSpan.contains x 1 with
  | false => rfl
  | true => rw [localsSpan_sub_frameSpan_ok hOk hc] at h; cases h

theorem Outside.code {L : Layout} {c : Code} (hOk : L.Ok c) {a b : A64.State} (h : Outside L a.mem b.mem) (hc : CodeLoaded c a) :
    CodeLoaded c b := by
  intro i hi
  rw [h _ ?_]
  · exact hc i hi
  · refine not_locals hOk (apart_of (layoutOk_code_frame_disj hOk) ?_)
    have hf := layoutOk_code_fits hOk
    rw [hOk.1] at hf ⊢
    unfold Span.fits64 at hf
    simp only [decide_eq_true_eq] at hf
    exact Span.contains_byte (n := c.size) (by
      unfold Span.contains
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, hf, rfl⟩) hi

theorem Outside.agree {L : Layout} {c : Code} (hOk : L.Ok c) {m : Ir.Mem} (hm : m.Ok) (hd : DisjointMem L m) {a b : A64.State}
    (h : Outside L a.mem b.mem) (hg : MemAgree m a) : MemAgree m b := by
  intro r hr i hi
  have h1 := hg r hr i hi
  dsimp only at h1 ⊢
  rw [h _ ?_]
  · exact h1
  · exact not_locals hOk (apart_of (hd.apart r hr).1 (region_contains (hm.fits r hr) hi))

section Run

variable {c : Code} {tenv : TrapEnv} {lr : BitVec 64} {L : Layout} {locals : Nat} {is : List A64.Instr} {e : BitVec 64}

theorem page_size : (if true then (1#12).setWidth 64 <<< 12 else (1#12).setWidth 64 : BitVec 64) = BitVec.ofNat 64 4096 := by decide

theorem sub_more {s : BitVec 64} {j k : Nat} : s - BitVec.ofNat 64 j - BitVec.ofNat 64 k = s - BitVec.ofNat 64 (j + k) := by
  rw [BitVec.sub_sub, BitVec.ofNat_add]

theorem less_size {n : Nat} (hn : n < 4096) :
    (if false then (BitVec.ofNat 12 n).setWidth 64 <<< 12 else (BitVec.ofNat 12 n).setWidth 64 : BitVec 64) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  show ((BitVec.ofNat 12 n).setWidth 64).toNat = _
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem page_more {d k n : Nat} (h : d + 4096 * (k + 1) ≤ n) : d + 4096 + 4096 * k ≤ n := by omega

theorem page_even {d : Nat} (h : d % 16 = 0) : (d + 4096) % 16 = 0 := by omega

theorem pages_run (hOk : L.Ok c) (hfm : L.frameMode = .leafFrame locals []) (k : Nat) :
    ∀ {pc : BitVec 64} {d : Nat} {a : A64.State}, follow c pc (Asm.pages k is) = some e → a.pc = pc → CodeLoaded c a → FrameMapped L a →
      a.sp = L.entrySp - BitVec.ofNat 64 (16 + d) → d % 16 = 0 → d + 4096 * k ≤ locals →
      ∃ n a' pc', A64StepsUntil (leafStop c tenv lr) n a a' ∧ follow c pc' is = some e ∧ a'.pc = pc' ∧ CodeLoaded c a' ∧ FrameMapped L a' ∧
        a'.sp = L.entrySp - BitVec.ofNat 64 (16 + (d + 4096 * k)) ∧ a'.gprs = a.gprs ∧ Outside L a.mem a'.mem := by
  induction k with
  | zero => intro pc d a h hpc hc hf hs _ _; exact ⟨0, a, pc, .zero, h, hpc, hc, hf, hs, rfl, fun _ _ => rfl⟩
  | succ k ih =>
    intro pc d a h hpc hc hf hs h16 hd
    obtain ⟨h1, h⟩ := follow_cons h
    obtain ⟨h2, h⟩ := follow_cons h
    have g2 := page_more hd
    have hle : d + 4096 ≤ locals := Nat.le_trans (Nat.le_add_right _ _) g2
    have h8 : 8 ≤ d + 4096 := Nat.le_trans (by decide) (Nat.le_add_left 4096 d)
    have s1 := step_less h1 hc hpc page_size
    have r1 : ¬ leafStop c tenv lr a := runs_on (hpc ▸ h1) rfl
    have p1 : a.sp - BitVec.ofNat 64 4096 = L.entrySp - BitVec.ofNat 64 (16 + (d + 4096)) := by rw [hs, sub_more, Nat.add_assoc]
    generalize hb1 : ({ a with sp := a.sp - BitVec.ofNat 64 4096, pc := pc + 4#64 } : A64.State) = b1 at s1
    have q1 : b1.pc = pc + 4#64 := by rw [← hb1]
    have q2 : b1.sp = L.entrySp - BitVec.ofNat 64 (16 + (d + 4096)) := by rw [← hb1]; exact p1
    have q3 : b1.mem = a.mem := by rw [← hb1]
    have q4 : b1.gprs = a.gprs := by rw [← hb1]
    have q5 : CodeLoaded c b1 := by rw [← hb1]; exact hc
    have q6 : FrameMapped L b1 := by rw [← hb1]; exact ⟨hf.mapped, hf.block⟩
    obtain ⟨hn, hin⟩ := in_locals (d := d + 4096) hOk hfm q2 h8 hle
    have hsp16 := layoutOk_sp_align16 hOk
    have hm := layoutOk_leaf_props hOk hfm
    have ha : b1.sp.toNat % 16 = 0 := by omega
    have hmp := frame_bytes_mapped hOk q6 hin
    have s2 := step_mapped h2 q5 q1 ha hmp
    have r2 : ¬ leafStop c tenv lr b1 := runs_on (q1 ▸ h2) rfl
    obtain ⟨w1, w2, w3, w4⟩ := writeMem_rest b1 b1.sp 0#64
    obtain ⟨v1, v2, v3, v4, v5⟩ := advance_rest (A64.writeMem b1 .x b1.sp 0#64)
    have hf2 := writeMem_preserves_frameMapped_aux q6 .x b1.sp 0#64
    have ho : Outside L b1.mem (A64.writeMem b1 .x b1.sp 0#64).mem := by
      intro x hx
      rw [writeMem_mem_eq]
      refine writeMem_mem_other _ _ _ _ _ fun j hj he => ?_
      rw [he, byte_in hin hj] at hx
      cases hx
    generalize A64.writeMem b1 .x b1.sp 0#64 = b2 at s2 w1 w2 w3 w4 v1 v2 v3 v4 v5 hf2 ho
    generalize A64.advance b2 = b3 at s2 v1 v2 v3 v4 v5
    have t1 : b3.pc = pc + 4#64 + 4#64 := by rw [v1, w1, q1]
    have t2 : b3.sp = L.entrySp - BitVec.ofNat 64 (16 + (d + 4096)) := by rw [v2, w2, q2]
    have t3 : Outside L a.mem b3.mem := by intro x hx; rw [v3, ho x hx, q3]
    have t4 : b3.gprs = a.gprs := by rw [v5, w4, q4]
    have t5 : FrameMapped L b3 := ⟨by rw [v3]; exact hf2.mapped, by rw [v4]; exact hf2.block⟩
    obtain ⟨n, a', pc', u1, u2, u3, u4, u5, u6, u7, u8⟩ := ih h t1 (t3.code hOk hc) t5 t2 (page_even h16) g2
    refine ⟨n + 1 + 1, a', pc', .succ r1 s1 (.succ r2 s2 u1), u2, u3, u4, u5, ?_, u7.trans t4, fun x hx => (u8 x hx).trans (t3 x hx)⟩
    rw [u6, Nat.mul_succ, Nat.add_comm (4096 * k), Nat.add_assoc d]

theorem rest_run {n d : Nat} (hn : n < 4096) {pc : BitVec 64} {a : A64.State}
    (h : follow c pc (Asm.rest n) = some e) (hpc : a.pc = pc) (hc : CodeLoaded c a) (hf : FrameMapped L a)
    (hs : a.sp = L.entrySp - BitVec.ofNat 64 (16 + d)) :
    ∃ k a', A64StepsUntil (leafStop c tenv lr) k a a' ∧ a'.pc = e ∧ CodeLoaded c a' ∧ FrameMapped L a' ∧
      a'.sp = L.entrySp - BitVec.ofNat 64 (16 + (d + n)) ∧ a'.gprs = a.gprs ∧ a'.mem = a.mem := by
  unfold Asm.rest at h
  split at h
  · rename_i h0
    subst h0
    cases follow_nil h
    exact ⟨0, a, .zero, hpc, hc, hf, hs, rfl, rfl⟩
  · obtain ⟨h1, h⟩ := follow_cons h
    cases follow_nil h
    refine ⟨1, _, .succ (runs_on (hpc ▸ h1) rfl) (step_less h1 hc hpc (less_size hn)) .zero, rfl, hc,
      ⟨hf.mapped, hf.block⟩, ?_, rfl, rfl⟩
    show a.sp - BitVec.ofNat 64 n = _
    rw [hs, sub_more, Nat.add_assoc]

theorem two_steps {a b : A64.State} (h0 : Here c c.base Asm.push) (h1 : Here c (c.base + 4#64) Asm.link)
    (hc : CodeLoaded c a) (hpc : a.pc = c.base) (h16 : a.sp.toNat % 16 = 0) (h : A64StepsUntil (fun _ => False) 2 a b) :
    A64StepsUntil (leafStop c tenv lr) 2 a b := by
  cases h with
  | succ _ s1 h =>
    rename_i a1 _
    refine .succ (runs_on (hpc ▸ h0) rfl) s1 ?_
    have p1 : a1.pc = c.base + 4#64 := by
      obtain ⟨w, hw⟩ := h0.step hc hpc
      rw [hw, push_eq w h16] at s1
      split at s1
      · cases s1
      · cases s1
      · cases s1
        rw [(advance_rest _).1, (writeMem_rest _ _ _).1, (writeMem_rest _ _ _).1]
        exact congrArg (· + 4#64) hpc
    cases h with
    | succ _ s2 h =>
      cases h
      exact .succ (runs_on (p1 ▸ h1) rfl) s2 .zero

theorem saved_place (hOk : L.Ok c) (hfm : L.frameMode = .leafFrame locals []) : L.entrySp - 16#64 = L.savedFpAddr := by
  have hp := layoutOk_leaf_props hOk hfm
  have hlt := L.entrySp.isLt
  unfold Layout.savedFpAddr
  rw [hfm]
  apply BitVec.eq_of_toNat_eq
  rw [show (L.entrySp - 16#64).toNat = L.entrySp.toNat - 16 from sub_toNat (k := 16) (by omega), BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [FrameMode.locals]
  omega

theorem same_word {L : Layout} {a b : A64.State} (h : Outside L a.mem b.mem) {x : BitVec 64}
    (hx : ∀ j : Nat, j < 8 → L.localsSpan.contains (x + BitVec.ofNat 64 j) 1 = false) : b.readU64 x = a.readU64 x :=
  readU64_eq_of_mem_eq _ _ _ fun j hj => h _ (hx j hj)

theorem frame_run {m0 : Ir.Mem} {a0 : A64.State} (hfm : L.frameMode = .leafFrame locals []) (hOk : L.Ok c) (hm : m0.Ok)
    (hdisj : DisjointMem L m0) (hpc : a0.pc = c.base) (hsp : a0.sp = L.entrySp)
    (hL : CodeLoaded c a0) (hFM : FrameMapped L a0) (hAg : MemAgree m0 a0) (h : follow c c.base (Asm.frame locals) = some e) :
    ∃ (kFrame : Nat) (aPre : A64.State),
      A64StepsUntil (leafStop c tenv (readReg a0 A64.Reg.lr)) kFrame a0 aPre ∧
      aPre.pc = e ∧
      aPre.sp = L.entrySp - BitVec.ofNat 64 (16 + locals) ∧
      readReg aPre A64.Reg.fp = L.savedFpAddr ∧
      aPre.readU64 L.savedFpAddr = some (readReg a0 A64.Reg.fp) ∧
      aPre.readU64 L.savedLrAddr = some (readReg a0 A64.Reg.lr) ∧
      CodeLoaded c aPre ∧
      FrameMapped L aPre ∧
      MemAgree m0 aPre ∧
      (∀ i : Fin 31, i.val ≠ 29 → aPre.gprs i = a0.gprs i) := by
  have hp := layoutOk_leaf_props hOk hfm
  obtain ⟨h0, h⟩ := follow_cons h
  obtain ⟨h1, h⟩ := follow_cons h
  obtain ⟨w0, d0⟩ := h0.word
  obtain ⟨w1, d1⟩ := h1.word
  obtain ⟨a1, r1, c1, f1, p1, s1, x1, fp1, lr1, g1, q1⟩ :=
    checkPrologue_leafFrame_stp_mov hfm hOk hpc hsp hL hFM w0 w1 d0 d1 h0.inside h1.inside
  have r1 := two_steps (tenv := tenv) (lr := readReg a0 A64.Reg.lr) h0 h1 hL hpc (hsp ▸ layoutOk_sp_align16 hOk) r1
  have p1 : a1.pc = c.base + 4#64 + 4#64 := by rw [p1, BitVec.add_assoc]; rfl
  obtain ⟨n2, a2, pc2, r2, h, p2, c2, f2, s2, q2, o2⟩ := pages_run (tenv := tenv) (lr := readReg a0 A64.Reg.lr) (d := 0) hOk hfm _ h p1 c1 f1 s1 rfl
    (by rw [Nat.zero_add]; exact Nat.mul_div_le _ _)
  obtain ⟨n3, a3, r3, p3, c3, f3, s3, q3, m3⟩ := rest_run (tenv := tenv) (lr := readReg a0 A64.Reg.lr) (Nat.mod_lt _ (by decide)) h p2 c2 f2 s2
  have o3 : Outside L a1.mem a3.mem := by rw [m3]; exact o2
  have q4 : a3.gprs = a1.gprs := q3.trans q2
  refine ⟨_, a3, r1.trans (r2.trans r3), p3, ?_, ?_, ?_, ?_, c3, f3, o3.agree hOk hm hdisj (g1 m0 hm hdisj hAg), fun i hi => ?_⟩
  · rw [s3, Nat.zero_add, Nat.div_add_mod]
  · rw [read_gprs q4, x1, saved_place hOk hfm]
  · rw [same_word o3 fun j hj => savedFp_not_in_locals hOk hfm hj]; exact fp1
  · rw [same_word o3 fun j hj => savedLr_not_in_locals hOk hfm hj]; exact lr1
  · rw [q4]; exact q1 i hi

end Run

end A64Leaf.Descend

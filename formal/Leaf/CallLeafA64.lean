import Leaf.PartA64
import Leaf.AggLeaf

set_option autoImplicit false

namespace Leaf.A

open Ir (World Module Mem Val FnId Region)
open A64Leaf (Code TrapEnv CheckConfig FnHint Layout EntryRel ExitRel TrapRel checkLeaf initLeafIrState extraMem extraMem_extra
  init_frame u8ToBv leafStop A64StepsUntil A64StepsToTerm A64Term Untouched decodeTrapStub readReg calleeSavedNoLr calleeSavedRegs
  stepsUntil_unique trapKindCode)
open A64Leaf.Agg (leafAbi)
open X64Leaf (CodeLoaded MemAgree)
open Leaf.X (Inside in_iff loaded_at loaded_of read_some overlap agree_byte)

theorem out_stub {c : Code} (hf : c.base.toNat + c.size ≤ 2 ^ 64) {tenv : TrapEnv} {pc : BitVec 64} (h : c.inBounds pc 1 = false) : decodeTrapStub c tenv pc = none := by
  have h1 : c.decodeAt pc = none := by
    unfold Code.decodeAt Code.readU32
    rw [Leaf.X.out_none hf h]
    split <;> rfl
  unfold decodeTrapStub
  split
  · rfl
  · rw [h1]

theorem halt_state {a b : A64.State} : (∀ i, A64.step a = .trap i b → b = a) ∧ ∀ k, A64.step a = .fault k b → b = a := by
  have h : ∀ w i, (∀ t, A64.execInstr a w i = .trap t b → b = a) ∧ ∀ k, A64.execInstr a w i = .fault k b → b = a := by
    intro w i
    cases i <;> unfold A64.execInstr <;> try dsimp only
    all_goals repeat' split
    all_goals exact ⟨fun _ e => (by first | (cases e; rfl) | cases e), fun _ e => (by first | (cases e; rfl) | cases e)⟩
  unfold A64.step
  split
  · exact ⟨fun _ e => (by cases e), fun _ e => (by cases e; rfl)⟩
  · split
    · exact ⟨fun _ e => (by cases e), fun _ e => (by cases e; rfl)⟩
    · split
      · split
        · split
          · exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
          · unfold A64.execQuad
            dsimp only
            split
            · exact ⟨fun _ e => (by cases e), fun _ e => (by cases e; rfl)⟩
            · split
              · exact ⟨fun _ e => (by cases e), fun _ e => (by cases e; rfl)⟩
              · exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
        · exact ⟨fun _ e => (by cases e), fun _ e => (by cases e)⟩
      · exact h _ _

theorem path_of {Stop : A64.State → Prop} {n : Nat} {a b : A64.State} (h : A64StepsUntil Stop n a b) : Path n a b := by
  induction h with
  | zero => exact .here _
  | succ _ h1 _ ih => exact .more h1 ih

theorem reach_of {P : Prog A64.Reg} {M : Module} {n : Nat} {a b : A64.State} (h : Path n a b) : Reach (contract P M) a b := by
  induction h with
  | here => exact .here _
  | more h1 _ ih => exact .more h1 ih

theorem trap_same {c : Code} {tenv : TrapEnv} {lr : BitVec 64} {L1 L2 : Layout} {a0 : A64.State}
    {q1 q2 : Ir.TrapKind} {i1 i2 : Option Nat} {m1 m2 : Mem} {k1 k2 : Nat} {t1 t2 : A64Term}
    (h1 : A64StepsToTerm c tenv lr k1 a0 t1) (r1 : TrapRel tenv L1 c a0 q1 i1 m1 t1)
    (h2 : A64StepsToTerm c tenv lr k2 a0 t2) (r2 : TrapRel tenv L2 c a0 q2 i2 m2 t2) : t1.state = t2.state := by
  have hstub : ∀ {j1 j2 : Nat} {s1 s2 : A64.State},
      A64StepsUntil (leafStop c tenv lr) j1 a0 s1 → (decodeTrapStub c tenv s1.pc).isSome = true →
      A64StepsUntil (leafStop c tenv lr) j2 a0 s2 → (decodeTrapStub c tenv s2.pc).isSome = true → s1 = s2 :=
    fun g1 d1 g2 d2 => stepsUntil_unique g1 (.inr d1) g2 (.inr d2)
  have hgo : ∀ {hpc : BitVec 64} {j : Nat} {s s' : A64.State}, 0 < j →
      A64StepsUntil (fun s => s.pc = hpc) j s s' → ∃ s1, A64.step s = .next s1 := by
    intro hpc j s s' hj hs
    cases hs with
    | zero => exact absurd hj (Nat.lt_irrefl 0)
    | succ _ hst _ => exact ⟨_, hst⟩
  cases t1 with
  | ret _ => exact r1.2.2.elim
  | brk _ s1 =>
    obtain ⟨_, a1, _, g1, d1, e1⟩ := h1
    cases t2 with
    | ret _ => exact r2.2.2.elim
    | brk _ s2 => obtain ⟨_, a2, _, g2, d2, e2⟩ := h2; cases hstub g1 d1 g2 d2; rw [e1] at e2; cases e2; rfl
    | udf _ s2 => obtain ⟨_, a2, _, g2, d2, e2⟩ := h2; cases hstub g1 d1 g2 d2; rw [e1] at e2; cases e2
    | callTrap _ _ _ s2 =>
      obtain ⟨_, _, a2, _, p2, g2, d2, e2, _⟩ := h2
      cases hstub g1 d1 g2 d2; obtain ⟨_, e2⟩ := hgo p2 e2; rw [e1] at e2; cases e2
  | udf _ s1 =>
    obtain ⟨_, a1, _, g1, d1, e1⟩ := h1
    cases t2 with
    | ret _ => exact r2.2.2.elim
    | brk _ s2 => obtain ⟨_, a2, _, g2, d2, e2⟩ := h2; cases hstub g1 d1 g2 d2; rw [e1] at e2; cases e2
    | udf _ s2 => obtain ⟨_, a2, _, g2, d2, e2⟩ := h2; cases hstub g1 d1 g2 d2; rw [e1] at e2; cases e2; rfl
    | callTrap _ _ _ s2 =>
      obtain ⟨_, _, a2, _, p2, g2, d2, e2, _⟩ := h2
      cases hstub g1 d1 g2 d2; obtain ⟨_, e2⟩ := hgo p2 e2; rw [e1] at e2; cases e2
  | callTrap hp1 _ _ s1 =>
    obtain ⟨_, _, a1, _, p1, g1, d1, e1, q1, _⟩ := h1
    cases t2 with
    | ret _ => exact r2.2.2.elim
    | brk _ s2 =>
      obtain ⟨_, a2, _, g2, d2, e2⟩ := h2
      cases hstub g1 d1 g2 d2; obtain ⟨_, e1⟩ := hgo p1 e1; rw [e1] at e2; cases e2
    | udf _ s2 =>
      obtain ⟨_, a2, _, g2, d2, e2⟩ := h2
      cases hstub g1 d1 g2 d2; obtain ⟨_, e1⟩ := hgo p1 e1; rw [e1] at e2; cases e2
    | callTrap hp2 _ _ s2 =>
      obtain ⟨_, _, a2, _, p2, g2, d2, e2, q2, _⟩ := h2
      cases hstub g1 d1 g2 d2
      have w1 := r1.2.2.1
      have w2 := r2.2.2.1
      rw [w1] at w2
      cases w2
      exact stepsUntil_unique e1 q1 e2 q2

theorem term_stop {c : Code} {tenv : TrapEnv} {lr : BitVec 64} {k : Nat} {a0 : A64.State} {t : A64Term} (ho : c.inBounds lr 1 = false)
    (h : A64StepsToTerm c tenv lr k a0 t) :
    ∃ j b, A64StepsUntil (leafStop c tenv lr) j a0 b ∧ leafStop c tenv lr b ∧
      ((∃ a, t = .ret a ∧ b = a ∧ a.pc = lr) ∨ (decodeTrapStub c tenv b.pc).isSome = true) := by
  cases t with
  | ret a => exact ⟨_, a, h.1, .inl ⟨h.2, ho⟩, .inl ⟨a, rfl, rfl, h.2⟩⟩
  | brk _ s1 => obtain ⟨_, a1, _, g1, d1, _⟩ := h; exact ⟨_, a1, g1, .inr d1, .inr d1⟩
  | udf _ s1 => obtain ⟨_, a1, _, g1, d1, _⟩ := h; exact ⟨_, a1, g1, .inr d1, .inr d1⟩
  | callTrap _ _ _ s1 => obtain ⟨_, _, a1, _, _, g1, d1, _⟩ := h; exact ⟨_, a1, g1, .inr d1, .inr d1⟩

section Leaves

variable {cfg : CheckConfig} {W : World} {M : Module} {f : FnId} {c : Code} {hint : FnHint} {tenv : TrapEnv} {L : Layout}
  {args : List Val} {m0 : Mem} {a0 : A64.State}

def Over (M : Module) (f : FnId) (L : Layout) (c : Code) (tenv : TrapEnv) (a0 : A64.State) (t : A64Term) : Prop :=
  (∃ v m a, t = .ret a ∧ ExitRel M f L c a0 v m a) ∨ ∃ q i m, TrapRel tenv L c a0 q i m t

theorem over_same {k1 k2 : Nat} {t1 t2 : A64Term} {L1 L2 : Layout} (hf : c.base.toNat + c.size ≤ 2 ^ 64) (hlr : c.inBounds (readReg a0 A64.Reg.lr) 1 = false)
    (h1 : A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k1 a0 t1) (r1 : Over M f L1 c tenv a0 t1)
    (h2 : A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k2 a0 t2) (r2 : Over M f L2 c tenv a0 t2) : t1.state = t2.state := by
  have hmix : ∀ {k1 k2 : Nat} {a : A64.State} {t2 : A64Term} {L2 : Layout} {q i m},
      A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k1 a0 (.ret a) → A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k2 a0 t2 →
      TrapRel tenv L2 c a0 q i m t2 → False := by
    intro k1 k2 a t2 L2 q i m g1 g2 r2
    obtain ⟨j, b, e1, e2, e3⟩ := term_stop hlr g2
    have e := stepsUntil_unique g1.1 (.inl ⟨g1.2, hlr⟩) e1 e2
    subst e
    rcases e3 with ⟨x, rfl, _⟩ | e3
    · exact r2.2.2.elim
    · rw [g1.2, out_stub hf hlr] at e3; cases e3
  rcases r1 with ⟨v1, m1, x1, rfl, _⟩ | ⟨q1, i1, m1, r1⟩ <;> rcases r2 with ⟨v2, m2, x2, rfl, _⟩ | ⟨q2, i2, m2, r2⟩
  · exact A64Leaf.ret_same hlr h1 h2
  · exact (hmix h1 h2 r2).elim
  · exact (hmix h2 h1 r1).elim
  · exact trap_same h1 r1 h2 r2

theorem over_code {t : A64Term} (h : Over M f L c tenv a0 t) : A64Leaf.CodeLoaded c t.state := by
  rcases h with ⟨_, _, a, rfl, _, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, h⟩
  · exact h
  · exact (A64Leaf.trap_facts h).1

theorem leaf_untouched (hck : checkLeaf cfg M c hint tenv f = .ok ()) (hL : L.frameMode = hint.frameMode)
    (hE : EntryRel M f L c args m0 a0) (hw : ¬ GoesWrong W M (initLeafIrState M f args m0)) {k : Nat} {t : A64Term}
    (hr : A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 t) (hx : Over M f L c tenv a0 t) : Untouched L m0 a0 t.state.mem := by
  intro p b hb hfr haway
  have hb2 := A64Leaf.checkLeaf_leafBody hck
  obtain ⟨_, b0, _, hb0, _, _, _, _, _, _, _, _, _, hlr, hok, hLk, _, hcode, _⟩ := id hE
  have hf : c.base.toNat + c.size ≤ 2 ^ 64 := by
    have h1 := hLk.2.2.1
    rw [hLk.1] at h1
    exact of_decide_eq_true h1
  have hT : Tidy m0 := ⟨hok.apart, hok.fits⟩
  cases hc : c.inBounds p 1 with
  | true => rw [A64Leaf.code_kept hcode (over_code hx) hc, hb]
  | false =>
    have hex := extraMem_extra (x := UInt8.ofNat b.toNat) hok haway
    have hE2 := A64Leaf.entry_extra hE hb hfr hc haway
    rcases A64Leaf.leaf_machine_run (W := W) (L := L.unguarded) hck hL hE2 with ⟨w, h⟩ | ⟨e, he, hre⟩ | ⟨_, h⟩
    · rw [init_frame hb0] at h hw
      rcases leaf_back hb2.1 hb2.2 h rfl rfl rfl hT hex with h1 | ⟨h1, _⟩
      · exact absurd h1 hw
      · exact absurd rfl (h1 w)
    · rw [init_frame hb0] at he hw
      rcases leaf_back hb2.1 hb2.2 he rfl rfl rfl hT hex with h1 | ⟨_, h2, h3⟩
      · exact absurd h1 hw
      · cases e with
        | wrong w => exact hre.elim
        | ret v m =>
          obtain ⟨k2, a2, hr2, hx2⟩ := hre
          rw [over_same hf hlr hr hx hr2 (.inl ⟨v, m, a2, rfl, hx2⟩)]
          obtain ⟨n', hn'⟩ := h2 v m rfl
          obtain ⟨_, _, _, _, _, _, _, _, _, _, hag, _⟩ := hx2
          exact A64Leaf.kept_of_agree hn' hag
        | trap q st m =>
          obtain ⟨k2, t2, hr2, hx2⟩ := hre
          rw [over_same hf hlr hr hx hr2 (.inr ⟨q, st, m, hx2⟩)]
          obtain ⟨n', hn'⟩ := h3 q st m rfl
          exact A64Leaf.kept_of_agree hn' (A64Leaf.trap_facts hx2).2
    · exact (A64Leaf.forever_not_term hlr hr h).elim

theorem accepted_head (hck : checkLeaf cfg M c hint tenv f = .ok ()) :
    ∃ h b0, M.head? f = some h ∧ M.block? f 0 = some b0 ∧ h.variadic = false ∧ h.altstack = false ∧ h.hasBody = true ∧
      b0.params.map Prod.snd = h.params ∧ Ir.slotLays M.tab.types b0 = [] ∧ h.params.length ≤ 9 + hint.frameMode.holes.length ∧
      (∀ t ∈ h.params, A64Leaf.isScalarTy M.tab.types t = true) ∧ (∀ t, h.ret = some t → A64Leaf.isScalarTy M.tab.types t = true) ∧
      (hint.frameless = false → hint.frame.locals % 16 = 0 ∧ hint.frame.locals ≤ 2 ^ 30) := by
  obtain ⟨M', hM, hck⟩ := A64Leaf.accepted_closed hck
  have C := A64Leaf.close_same hM
  obtain ⟨blocks, fm, cuts, hbody, hres⟩ : ∃ blocks fm cuts, M'.body? f = some blocks ∧ A64Leaf.resolveCuts M' c hint tenv f = .ok (fm, cuts) := by
    unfold A64Leaf.checkClosed A64Leaf.checkClosedAt at hck
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hck
    cases hres : A64Leaf.resolveCuts M' c hint tenv f with
    | error e => rw [hres] at hck; cases hck
    | ok pair =>
      rw [hres] at hck; dsimp only at hck
      cases hbody : M'.body? f with
      | none => rw [hbody] at hck; cases hck
      | some blocks => exact ⟨blocks, pair.1, pair.2, rfl, rfl⟩
  obtain ⟨hd, b', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := A64Leaf.resolveCuts_head hres hbody
  have hblock : M'.block? f 0 = some b' := by
    unfold Ir.Module.block?
    rw [hbody]
    exact h2
  obtain ⟨b, hb, hp, hi⟩ := C.first b' hblock
  rw [C.tab] at h7 h9 h10
  refine ⟨hd, b, C.head.symm.trans h1, hb, h3, h4, h5, by rw [← hp]; exact h6, ?_, h8, h9, h10, h11⟩
  unfold Ir.slotLays at h7 ⊢
  rw [← hi]
  exact h7

end Leaves

def Lack (P : Prog A64.Reg) (s own : Nat) (x : BitVec 64) : Prop := s ≤ x.toNat + own ∧ x.toNat < P.lo ∧ x.toNat < s

instance (P : Prog A64.Reg) (s own : Nat) (x : BitVec 64) : Decidable (Lack P s own x) := inferInstanceAs (Decidable (_ ∧ _))

def fill (P : Prog A64.Reg) (s own : Nat) (g : X64.MemFn) : X64.MemFn := fun x => if Lack P s own x then some 0#8 else g x

theorem fill_part {P : Prog A64.Reg} {s own : Nat} (hP : P.Ok) (ho : P.lo + own + 16 ≤ s + P.guard) {t : Nat} {m0 : Mem} {g : X64.MemFn}
    (hm : MemOk P t m0 g) : X.Part P.InGuard (Lack P s own) g (fill P s own g) := by
  have hl := hP.low
  refine ⟨hm.guard, fun x hx => (ite_eq_right hx).symm, fun x hx => ?_, fun x i hi hx => ?_⟩
  · unfold Lack at hx; unfold Prog.InGuard; omega
  · unfold Lack at hx
    unfold Prog.InGuard
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hx
    have := x.isLt
    omega

def layoutOf (c : Code) (sp : BitVec 64) (fm : A64Leaf.FrameMode) (th : BitVec 64) (t : String) : Layout where
  codeSpan := ⟨c.base, c.size, []⟩
  frameSpan := ⟨sp - BitVec.ofNat 64 fm.totalSize, fm.totalSize, fm.holes⟩
  guardSpan := ⟨0#64, 0, []⟩
  entrySp := sp
  frameMode := fm
  thread := th
  x28 := if A64Leaf.inX28 t then some th else none

theorem lay_linux {c : Code} {sp th : BitVec 64} {fm : A64Leaf.FrameMode} {t : String} (h : (layoutOf c sp fm th t).x28 = none) :
    A64Leaf.inX28 t = false := by
  cases e : A64Leaf.inX28 t with
  | false => rfl
  | true =>
    unfold layoutOf at h
    rw [e] at h
    cases h

theorem lay_x28 {c : Code} {sp th : BitVec 64} {fm : A64Leaf.FrameMode} {t : String} (h : A64Leaf.inX28 t = false) :
    (layoutOf c sp fm th t).x28 = none := by
  unfold layoutOf
  rw [h]
  rfl

theorem lay_home {c : Code} {sp th : BitVec 64} {fm : A64Leaf.FrameMode} {t : String} : (layoutOf c sp fm th t).home = th := by
  unfold layoutOf A64Leaf.Layout.home
  cases A64Leaf.inX28 t <;> rfl

theorem lay_seat {M : Module} {m : Mem} {a : A64.State} {c : Code} {sp : BitVec 64} {fm : A64Leaf.FrameMode} (h : Block M m a) :
    (layoutOf c sp fm m.thread M.tab.target).x28 = A64Leaf.seatOf M.tab.target a := by
  unfold layoutOf A64Leaf.seatOf
  cases e : A64Leaf.inX28 M.tab.target with
  | false => rfl
  | true => exact congrArg some (h.reg e).symm

section Fits

variable {cfg : CheckConfig} {W : World} {P : Prog A64.Reg} {M : Module} {f : FnId} {hint : FnHint} {args : List Val} {m0 : Mem}
  {a0 : A64.State}

def Even16 (fm : A64Leaf.FrameMode) : Prop :=
  fm.totalSize % 16 = 0 ∧ match fm with
    | .frameless => fm.totalSize = 0
    | .leafFrame l hls => l % 16 = 0 ∧ l ≤ 2 ^ 30 ∧ fm.totalSize = 16 + l ∧ ∀ h ∈ hls, h.1 + h.2 ≤ l

theorem frame_shape {fm : A64Leaf.FrameMode} {hint : FnHint} (he : fm = hint.frameMode) (hc : fm.holes = [])
    (h : hint.frameless = false → hint.frame.locals % 16 = 0 ∧ hint.frame.locals ≤ 2 ^ 30) :
    Even16 fm := by
  subst he
  unfold Even16
  unfold FnHint.frameMode at hc ⊢
  cases hfl : hint.frameless with
  | true => exact ⟨rfl, rfl⟩
  | false =>
    obtain ⟨g1, g2⟩ := h hfl
    rw [hfl] at hc
    have hc : hint.frame.holes = [] := hc
    exact ⟨by show (16 + hint.frame.locals) % 16 = 0; omega, g1, g2, rfl, by rw [hc]; exact fun _ h => nomatch h⟩

theorem layout_ok {c : Code} {s : BitVec 64} {fm : A64Leaf.FrameMode} {th : BitVec 64} {t : String} (hbase : c.base.toNat % 4 = 0)
    (hfits : c.base.toNat + c.size ≤ 2 ^ 64) (hs : s.toNat % 16 = 0) (hroom : fm.totalSize ≤ s.toNat)
    (hfm : Even16 fm)
    (hap : s.toNat ≤ c.base.toNat ∨ c.base.toNat + c.size + fm.totalSize ≤ s.toNat) : (layoutOf c s fm th t).Ok c := by
  have hsz : (s - BitVec.ofNat 64 fm.totalSize).toNat = s.toNat - fm.totalSize := by
    have := s.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hz : ∀ s : A64Leaf.Span, s.disjoint ⟨0#64, 0, []⟩ = true := by
    intro s; unfold A64Leaf.Span.disjoint; simp
  refine ⟨rfl, hbase, decide_eq_true hfits, ?_, rfl, ?_, hz _, hz _, hs, hfm.1, ?_⟩
  · refine decide_eq_true ?_
    show (s - BitVec.ofNat 64 fm.totalSize).toNat + fm.totalSize ≤ 2 ^ 64
    have := s.isLt
    omega
  · unfold layoutOf A64Leaf.Span.disjoint
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    rw [hsz]
    omega
  · obtain ⟨_, hm⟩ := hfm
    unfold layoutOf
    dsimp only
    cases fm with
    | frameless => rfl
    | leafFrame l hls =>
      obtain ⟨g1, g2, g3, g4⟩ := hm
      dsimp only
      rw [hsz, g3]
      rw [g3] at hroom
      exact ⟨g1, g2, rfl, by omega, by omega, rfl, g4⟩

structure Opens (M : Module) (P : Prog A64.Reg) (f : FnId) (fm : A64Leaf.FrameMode) (m0 : Mem) (a0 : A64.State) : Prop where
  layout : (layoutOf (P.body f) a0.sp fm m0.thread M.tab.target).Ok (P.body f)
  apart : A64Leaf.DisjointMem (layoutOf (P.body f) a0.sp fm m0.thread M.tab.target) m0
  code : CodeLoaded (P.body f) (fill P a0.sp.toNat fm.totalSize a0.mem)
  text : A64Leaf.CodeMatchesText (P.body f) m0
  mapped : ∀ i : Nat, i < fm.totalSize → ∃ b : BitVec 8,
    fill P a0.sp.toNat fm.totalSize a0.mem (a0.sp - BitVec.ofNat 64 fm.totalSize + BitVec.ofNat 64 i) = some b
  agree : MemAgree m0 (fill P a0.sp.toNat fm.totalSize a0.mem)

theorem opens {fm : A64Leaf.FrameMode} (hP : P.Ok) (hin : Inside (P.body f) P.code) (hbase : (P.body f).base.toNat % 4 = 0)
    (hfm : Even16 fm)
    (ho : P.lo + fm.totalSize + 16 ≤ a0.sp.toNat + P.guard) (hal : a0.sp.toNat % 16 = 0) (hhi : P.edge f a0.sp.toNat ≤ P.hi)
    (hm : MemOk P (P.edge f a0.sp.toNat) m0 a0.mem) : Opens M P f fm m0 a0 := by
  have hh := hP.hi
  have hg := hP.low
  have hfit := hP.fits
  have hi1 := hin.low
  have hi2 := hin.high
  have hap := hP.apart
  have hed : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have hcf : (P.body f).base.toNat + (P.body f).size ≤ 2 ^ 64 := by omega
  have hz : ∀ s : A64Leaf.Span, s.disjoint ⟨0#64, 0, []⟩ = true := by
    intro s; unfold A64Leaf.Span.disjoint; simp
  have hb : (a0.sp - BitVec.ofNat 64 fm.totalSize).toNat = a0.sp.toNat - fm.totalSize := by
    have := a0.sp.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hB : ∀ x : BitVec 64, a0.sp.toNat ≤ x.toNat + fm.totalSize → x.toNat < a0.sp.toNat → Below P (P.edge f a0.sp.toNat) x := by
    intro x h3 h4
    unfold Below
    omega
  have hC : ∀ x, (P.body f).inBounds x 1 = true → P.code.inBounds x 1 = true ∧ ¬ Lack P a0.sp.toNat fm.totalSize x := by
    intro x hx
    have h3 := (in_iff hcf).mp hx
    refine ⟨(in_iff hfit).mpr (by omega), ?_⟩
    unfold Lack
    omega
  refine ⟨layout_ok hbase hcf hal (by omega) hfm (by omega), ⟨lay_home.symm, fun r hr => ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨overlap (hm.ok.fits r hr) ?_ fun x hx h3 h4 => ?_, hz _, fun hk => overlap (hm.ok.fits r hr) hcf fun x hx h3 h4 => ?_⟩
    · show (a0.sp - BitVec.ofNat 64 fm.totalSize).toNat + fm.totalSize ≤ 2 ^ 64
      omega
    · have h3 : (a0.sp - BitVec.ofNat 64 fm.totalSize).toNat ≤ x.toNat := h3
      have h4 : x.toNat < (a0.sp - BitVec.ofNat 64 fm.totalSize).toNat + fm.totalSize := h4
      exact (hm.off r hr x hx).1 (hB x (by omega) (by omega))
    · have h5 := (hm.off r hr x hx).2 hk
      rw [(hC x ((in_iff hcf).mpr ⟨h3, h4⟩)).1] at h5
      cases h5
  · refine loaded_of hcf fun x hx => ?_
    obtain ⟨h3, h4⟩ := hC x hx
    unfold fill
    rw [ite_eq_right h4, loaded_at hm.code h3, hin.same x hx]
  · intro r hr hk i hi x hx
    rw [hm.text r hr hk i hi (hC x hx).1, hin.same x hx]
  · intro i hi
    have h3 : (a0.sp - BitVec.ofNat 64 fm.totalSize + BitVec.ofNat 64 i).toNat = a0.sp.toNat - fm.totalSize + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, hb]
      have := a0.sp.isLt
      omega
    revert h3
    generalize a0.sp - BitVec.ofNat 64 fm.totalSize + BitVec.ofNat 64 i = x
    intro h3
    unfold fill
    by_cases h4 : Lack P a0.sp.toNat fm.totalSize x
    · rw [ite_eq_left h4]; exact ⟨_, rfl⟩
    · rw [ite_eq_right h4]
      unfold Lack at h4
      exact hm.stack x (by omega) (by omega)
  · intro r hr i hi
    have h3 := has_byte hm.ok hr hi
    dsimp only
    have h4 : ¬ Lack P a0.sp.toNat fm.totalSize (r.base + BitVec.ofNat 64 i) := by
      intro h4
      unfold Lack at h4
      exact (hm.off r hr _ h3).1 (hB _ h4.1 (by omega))
    unfold fill
    rw [ite_eq_right h4]
    exact hm.agree r hr i hi

theorem reg_eq {a : A64.State} {k : Nat} {r : A64.Reg} (h : A64Leaf.Agg.argRegs[k]? = some r) : r = BitVec.ofNat 5 k := by
  unfold A64Leaf.Agg.argRegs at h
  match k, h with
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h => cases h; rfl
  | n + 8, h => cases h

theorem leaf_entry (hP : P.Ok) (hck : checkLeaf cfg M (P.body f) hint P.tenv f = .ok ()) (hin : Inside (P.body f) P.code)
    (hbase : (P.body f).base.toNat % 4 = 0) (habi : ∀ h, M.head? f = some h → P.abi f = leafAbi h) (hloop : P.loops f = false)
    (ho : P.lo + hint.frameMode.totalSize + 16 ≤ a0.sp.toNat + P.guard) (E : Enter P M f args m0 a0) :
    EntryRel M f (layoutOf (P.body f) a0.sp hint.frameMode m0.thread M.tab.target) (P.body f) args m0
      { a0 with mem := fill P a0.sp.toNat hint.frameMode.totalSize a0.mem } := by
  obtain ⟨hd, b0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := accepted_head hck
  have hc : hint.frameMode.holes = [] := by
    have h := A64Leaf.accepted_clean hck
    unfold FnHint.frameMode
    split
    · rfl
    · exact h
  have O := opens (M := M) hP hin hbase (frame_shape rfl hc g11) ho E.align E.high E.mem
  obtain ⟨h, b, h1, h2, _, _, _, hargs⟩ := E.head
  rw [g1] at h1; cases h1
  rw [g2] at h2; cases h2
  have ha := habi hd g1
  refine ⟨hd, b0, g1, g2, g3, g4, g5, g6, g7, hargs.1, g8, g9, g10, E.back hloop, E.mem.ok, O.layout, O.apart, O.code, O.text,
    ⟨⟨O.mapped, fun h => E.block.sys (lay_linux h)⟩, lay_seat E.block⟩, O.agree, E.pc, rfl, fun k t v ht hv => ?_⟩
  have hk : k < hd.params.length := (List.getElem?_eq_some_iff.mp ht).1
  have h3 := hargs.2.1
  rw [ha] at h3
  unfold leafAbi at h3
  simp only [List.length_map, List.length_take] at h3
  have h8 : A64Leaf.Agg.argRegs.length = 8 := rfl
  have hk8 : k < A64Leaf.Agg.argRegs.length := by omega
  have h4 : (P.abi f).args[k]? = some [.reg (A64Leaf.Agg.argRegs[k]'hk8)] := by
    rw [ha]
    show ((A64Leaf.Agg.argRegs.take hd.params.length).map fun r => [Loc.reg r])[k]? = _
    rw [List.getElem?_map, List.getElem?_take_of_lt hk, List.getElem?_eq_getElem hk8]
    rfl
  obtain ⟨w, h5, h6⟩ := (held_scalar (g9 t (List.mem_of_getElem? ht))).mp (hargs.2.2 k t v _ ht hv h4)
  cases h5
  rw [reg_eq (a := a0) (List.getElem?_eq_getElem hk8)] at h6
  rw [A64Leaf.argWord_plain hc]
  exact h6

theorem cut_facts {E D : BitVec 64 → Prop} {b b' : A64.State} (h : Cut E D b b') :
    b.gprs = b'.gprs ∧ b.sp = b'.sp ∧ b.pc = b'.pc ∧ b.sysregs = b'.sysregs ∧ (∀ x, E x → b.mem x = none) ∧ ∀ x, ¬ D x → b.mem x = b'.mem x := by
  obtain ⟨g, rfl, h⟩ := h
  exact ⟨rfl, rfl, rfl, rfl, h.gone, h.same⟩

theorem leaf_code {fm : A64Leaf.FrameMode} (hP : P.Ok) (ho : P.lo + fm.totalSize + 16 ≤ a0.sp.toNat + P.guard)
    (hhi : P.edge f a0.sp.toNat ≤ P.hi) (E : MemOk P (P.edge f a0.sp.toNat) m0 a0.mem) {m : Mem} {g' g : X64.MemFn} (K : Keeps m0 m)
    (ha : MemAgree m g')
    (hU : Untouched (layoutOf (P.body f) a0.sp fm m0.thread M.tab.target) m0 { a0 with mem := fill P a0.sp.toNat fm.totalSize a0.mem } g')
    (hg : ∀ x, ¬ Lack P a0.sp.toNat fm.totalSize x → g x = g' x) :
    CodeLoaded P.code g ∧ MemAgree m g ∧
      ∀ (x : BitVec 64) (b : BitVec 8), a0.mem x = some b → ¬ Below P (P.edge f a0.sp.toNat) x →
        (∀ r ∈ m0.live, r.has x 1 = false) → g x = some b := by
  have hed : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have hh := hP.hi
  have hgl := hP.low
  have hfit := hP.fits
  have hap := hP.apart
  have hb : (a0.sp - BitVec.ofNat 64 fm.totalSize).toNat = a0.sp.toNat - fm.totalSize := by
    have := a0.sp.isLt
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hF : ∀ x : BitVec 64, ¬ Below P (P.edge f a0.sp.toNat) x →
      (layoutOf (P.body f) a0.sp fm m0.thread M.tab.target).frameSpan.contains x 1 = false ∧ ¬ Lack P a0.sp.toNat fm.totalSize x := by
    intro x hx
    unfold Below at hx
    refine ⟨?_, by unfold Lack; omega⟩
    unfold layoutOf A64Leaf.Span.contains
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    omega
  have hfill : ∀ x : BitVec 64, ¬ Lack P a0.sp.toNat fm.totalSize x → fill P a0.sp.toNat fm.totalSize a0.mem x = a0.mem x :=
    fun x hx => ite_eq_right hx
  have hkept : ∀ (x : BitVec 64) (b : BitVec 8), a0.mem x = some b → ¬ Below P (P.edge f a0.sp.toNat) x →
        (∀ r ∈ m0.live, r.has x 1 = false) → g x = some b := by
    intro x b hb1 hx haway
    obtain ⟨h1, h2⟩ := hF x hx
    rw [hg x h2]
    exact hU x b (by rw [← hb1]; exact hfill x h2) h1 haway
  refine ⟨loaded_of hfit fun x hx => ?_, fun r hr i hi => ?_, hkept⟩
  · have h1 := (in_iff hfit).mp hx
    have h2 : ¬ Below P (P.edge f a0.sp.toNat) x := by unfold Below; omega
    obtain ⟨b, h3⟩ := read_some hx
    by_cases h4 : ∃ r ∈ m0.live, r.has x 1 = true
    · obtain ⟨r, hr, h5⟩ := h4
      have hk : r.kind = .text := by
        cases hk : r.kind with
        | text => rfl
        | _ =>
          have h6 := (E.off r hr x h5).2 (by rw [hk]; exact fun e => by cases e)
          rw [hx] at h6
          cases h6
      have h6 := h5
      unfold Region.has at h6
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h6
      have e : r.base + BitVec.ofNat 64 (x.toNat - r.base.toNat) = x := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have := x.isLt
        omega
      have h7 := E.text r hr hk (x.toNat - r.base.toNat) (by omega)
      have h8 := (ha r (K.live ▸ hr) (x.toNat - r.base.toNat) (by omega)).2
      dsimp only at h7 h8
      rw [e] at h7 h8
      have h9 := h7 hx
      rw [h3] at h9
      rw [hg x (hF x h2).2, h8 (UInt8.ofNat b.toNat) (by rw [K.text r hr hk x h5, h9]; rfl), h3, A64Leaf.u8ToBv_ofNat]
    · have h5 : ∀ r ∈ m0.live, r.has x 1 = false := fun r hr => Bool.eq_false_iff.mpr fun h => h4 ⟨r, hr, h⟩
      rw [h3]
      exact hkept x b (by rw [loaded_at E.code hx, h3]) h2 h5
  · have hr0 : r ∈ m0.live := K.live ▸ hr
    have h1 := has_byte E.ok hr0 hi
    dsimp only
    rw [hg _ (hF _ (E.off r hr0 _ h1).1).2]
    exact ha r hr i hi

theorem reg_gprs {a b : A64.State} (h : a.gprs = b.gprs) (r : A64.Reg) : readReg a r = readReg b r := by
  unfold readReg A64.State.readGpr
  rw [h]

theorem word_code {n : Nat} (h : n < 2 ^ 32) : (BitVec.ofNat 32 n).setWidth 64 = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem kind_small (k : Ir.TrapKind) : trapKindCode k < 2 ^ 32 := by cases k <;> decide

theorem leaf_start {b0 : Ir.Block} {hd : Ir.Head} (h1 : M.head? f = some hd) (h2 : M.block? f 0 = some b0)
    (hs : Ir.slotLays M.tab.types b0 = []) (E : Enter P M f args m0 a0) :
    Ir.start M ⟨false, [], fun _ => 0⟩ f args m0 = some (initLeafIrState M f args m0) := by
  have hlen : ¬ args.length < b0.params.length := by
    obtain ⟨h, b, e1, e2, _, _, e3, e4⟩ := E.head
    rw [h1] at e1; cases e1
    rw [h2] at e2; cases e2
    have h3 := e4.1
    have h4 := congrArg List.length e3
    rw [List.length_map] at h4
    omega
  rw [init_frame h2]
  unfold Ir.start Ir.enter
  rw [h2]
  dsimp only
  rw [ite_eq_right hlen, hs]
  rfl

theorem leaf_meets_probed (hP : P.Ok) (hck : checkLeaf cfg M (P.body f) hint P.tenv f = .ok ()) (hin : Inside (P.body f) P.code)
    (hbase : (P.body f).base.toNat % 4 = 0) (habi : ∀ h, M.head? f = some h → P.abi f = leafAbi h) (hloop : P.loops f = false)
    (hown : hint.frameMode.totalSize ≤ P.own f) (hpr : Probed P M f) : Meets (contract P M) W M f := by
  intro n args m0 a0 E _
  have E : Enter P M f args m0 a0 := E
  obtain ⟨hd, b0, g1, g2, _, _, _, _, g7, _, _, g10, _⟩ := accepted_head hck
  have ha := habi hd g1
  have hst : (P.abi f).stack = 0 := by rw [ha]; rfl
  have hout : (P.abi f).out = none := by rw [ha]; rfl
  have hstart := leaf_start g1 g2 g7 E
  by_cases ho' : P.lo + P.own f + 16 ≤ a0.sp.toNat + P.guard
  case neg =>
    obtain ⟨h1, b, h2, h3⟩ := hpr.tight hP E ho'
    exact ⟨_, _, hstart, .tight b h1 h2 h3⟩
  have ho : P.lo + hint.frameMode.totalSize + 16 ≤ a0.sp.toNat + P.guard := by omega
  have hE := leaf_entry hP hck hin hbase habi hloop ho E
  have hcut : Cut P.InGuard (Lack P a0.sp.toNat hint.frameMode.totalSize) a0
      { a0 with mem := fill P a0.sp.toNat hint.frameMode.totalSize a0.mem } := ⟨_, rfl, fill_part hP ho E.mem⟩
  refine ⟨_, _, hstart, ?_⟩
  by_cases hw : GoesWrong W M (initLeafIrState M f args m0)
  · obtain ⟨w, hw⟩ := hw
    exact .wrong w a0 hw (.here _)
  have hfall : Falls P.InGuard (Lack P a0.sp.toNat hint.frameMode.totalSize) a0 →
      Done (contract P M) W M f args m0 a0 (initLeafIrState M f args m0) a0 := by
    rintro ⟨⟨y, hy⟩, k, b, x, h1, h2, i, h3, h4⟩
    refine .tight b ?_ (reach_of h1) ⟨x, i, h2, h3, h4⟩
    show a0.sp.toNat - P.lo < P.own f
    unfold Lack at hy
    omega
  have hbody := A64Leaf.checkLeaf_leafBody hck
  have hT : Tidy m0 := ⟨E.mem.ok.apart, E.mem.ok.fits⟩
  have hgl := hP.low
  have hh := hP.hi
  have hhigh := E.high
  have hed : P.edge f a0.sp.toNat = a0.sp.toNat := by unfold Prog.edge; rw [hst]; rfl
  rcases A64Leaf.leaf_machine_run (W := W) hck rfl hE with h | ⟨e, he, hre⟩ | ⟨h1, h2⟩
  · exact absurd h hw
  · have hK := he
    rw [init_frame g2] at hK
    obtain ⟨k1, k2⟩ := leaf_keeps hbody.1 hbody.2 hK rfl rfl rfl hT
    cases e with
    | wrong w => exact hre.elim
    | ret v m =>
      obtain ⟨k, a', hr, hx⟩ := hre
      have K := k1 v m rfl
      have hu := leaf_untouched (W := W) hck rfl hE hw hr (.inl ⟨v, m, a', rfl, hx⟩)
      rcases hcut.path (path_of hr.1) with h5 | ⟨b, h5, h6⟩
      · exact hfall h5
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := cut_facts h6
      obtain ⟨h, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11⟩ := hx
      obtain ⟨c1, c2, c3⟩ := leaf_code hP ho hhigh E.mem K x10 hu e6
      refine .ret v m b he (reach_of h5) ?_
      have hmaps : ∀ x : BitVec 64, P.lo ≤ x.toNat → (∃ c : BitVec 8, a0.mem x = some c) → (∀ r ∈ m0.live, r.has x 1 = false) →
          ∃ c : BitVec 8, b.mem x = some c := by
        intro x h7 h8 h9
        have h10 : ¬ Lack P a0.sp.toNat hint.frameMode.totalSize x := by unfold Lack; omega
        obtain ⟨c, h8⟩ := h8
        rw [e6 x h10]
        by_cases h11 : (layoutOf (P.body f) a0.sp hint.frameMode m0.thread M.tab.target).frameSpan.contains x 1 = true
        · unfold A64Leaf.Span.contains at h11
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h11
          have h12 := x9 (x.toNat - (layoutOf (P.body f) a0.sp hint.frameMode m0.thread M.tab.target).frameSpan.base.toNat) (by omega)
          have e5 : (layoutOf (P.body f) a0.sp hint.frameMode m0.thread M.tab.target).frameSpan.base +
              BitVec.ofNat 64 (x.toNat - (layoutOf (P.body f) a0.sp hint.frameMode m0.thread M.tab.target).frameSpan.base.toNat) = x := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            have := x.isLt
            omega
          rw [e5] at h12
          exact h12
        · exact ⟨c, hu x c (by show fill P _ _ a0.mem x = _; unfold fill; rw [ite_eq_right h10, h8]) (Bool.eq_false_iff.mpr h11) h9⟩
      have hback : ∀ x : BitVec 64, (∃ r ∈ m0.live, r.has x 1 = true) ∨ ∀ r ∈ m0.live, r.has x 1 = false := by
        intro x
        by_cases h : ∃ r ∈ m0.live, r.has x 1 = true
        · exact .inl h
        · exact .inr fun r hr => Bool.eq_false_iff.mpr fun h1 => h ⟨r, hr, h1⟩
      refine ⟨e3.trans x2, e2.trans x3, fun r hr => (reg_gprs e1 r).trans (x4 r (List.mem_append_left _ hr)), ?_,
        fun r hr => .inl (K.live ▸ hr), fun r hr _ => K.live ▸ hr, ?_, ?_, fun x b' h7 h8 h9 _ => c3 x b' h7 h8 h9, ?_, x6.thread.trans lay_home⟩
      · refine ⟨x5, c1, ?_, c2, ?_, e5, ?_, fun r hr => E.mem.bare r (K.live ▸ hr)⟩
        · intro r hr hk i hi x hin'
          have hr0 : r ∈ m0.live := K.live ▸ hr
          rw [K.text r hr0 hk _ (has_byte E.mem.ok hr0 hi)]
          exact E.mem.text r hr0 hk i hi hin'
        · intro x h7 h8
          rcases hback x with ⟨r, hr, h9⟩ | h9
          · exact agree_byte c2 (K.live ▸ hr) h9
          · exact hmaps x h7 (E.mem.stack x h7 h8) h9
        · exact fun r hr => E.mem.off r (K.live ▸ hr)
      · intro x b' h7 h9
        by_cases h8 : P.lo ≤ x.toNat
        · exact hmaps x h8 ⟨b', h7⟩ h9
        · refine ⟨b', c3 x b' h7 (fun h10 => ?_) h9⟩
          unfold Below at h10
          rw [E.mem.guard x ⟨h10.1, by omega⟩] at h7
          cases h7
      · rw [g1] at x1
        cases x1
        refine ⟨hd, g1, ?_⟩
        cases hr : hd.ret with
        | none =>
          rw [hr] at x11
          cases v with
          | none => trivial
          | some v => exact x11
        | some t =>
          rw [hr] at x11
          cases v with
          | none => exact x11
          | some v =>
            have h9 : (P.abi f).ret = [0#5] := by rw [ha]; unfold leafAbi; rw [hr]; rfl
            dsimp only
            rw [hout, h9]
            exact (held_scalar (g10 t hr)).mpr ⟨_, rfl, by rw [reg_gprs e1]; exact x11⟩
      · intro ht
        rw [e4]
        exact (x9.block (lay_x28 ht)).trans (E.block.sys ht).symm
    | trap k st m =>
      obtain ⟨j, t, hr, hx⟩ := hre
      have K := k2 k st m rfl
      have hu := leaf_untouched (W := W) hck rfl hE hw hr (.inr ⟨k, st, m, hx⟩)
      obtain ⟨_, x2⟩ := A64Leaf.trap_facts hx
      cases t with
      | ret a => exact hx.2.2.elim
      | brk imm a =>
        obtain ⟨_, s, _, h1, _, h2⟩ := hr
        cases halt_state.1 _ h2
        obtain ⟨y1, y2, _⟩ := hx.2.2
        subst y1
        rcases hcut.path (path_of h1) with h5 | ⟨b, h5, h6⟩
        · exact hfall h5
        rcases h6.brk h2 with h7 | ⟨b', h7, _⟩
        · exact hfall (h7.after h5)
        cases halt_state.1 _ h7
        obtain ⟨e1, e2, e3, e4, e5, e6⟩ := cut_facts h6
        obtain ⟨c1, c2, _⟩ := leaf_code hP ho hhigh E.mem K x2 hu e6
        have h9 : P.tenv.siteAt b.pc = some (k, st) := by rw [e3]; exact y2
        exact .trap k st m b he (reach_of h5) ⟨c1, c2, .inl ⟨.inl h7, h9⟩⟩
          fun h10 h11 => hP.named b.pc (h9.trans (by rw [h10, h11]))
      | udf imm a =>
        obtain ⟨_, s, _, h1, _, h2⟩ := hr
        cases halt_state.2 _ h2
        obtain ⟨y1, y2, _⟩ := hx.2.2
        subst y1
        rcases hcut.path (path_of h1) with h5 | ⟨b, h5, h6⟩
        · exact hfall h5
        rcases h6.udf h2 with h7 | ⟨b', h7, _⟩
        · exact hfall (h7.after h5)
        cases halt_state.2 _ h7
        obtain ⟨e1, e2, e3, e4, e5, e6⟩ := cut_facts h6
        obtain ⟨c1, c2, _⟩ := leaf_code hP ho hhigh E.mem K x2 hu e6
        have h9 : P.tenv.siteAt b.pc = some (k, st) := by rw [e3]; exact y2
        exact .trap k st m b he (reach_of h5) ⟨c1, c2, .inl ⟨.inr h7, h9⟩⟩
          fun h10 h11 => hP.named b.pc (h9.trans (by rw [h10, h11]))
      | callTrap hpc kBv sBv a =>
        obtain ⟨_, _, s, _, _, h1, _, h2, _⟩ := hr
        obtain ⟨j, h3⟩ := (path_of h1).trans (path_of h2)
        obtain ⟨y1, y2, y3, y4, y5, _, _, ⟨i, z1, z2, z3⟩, _⟩ := hx.2.2
        rcases hcut.path h3 with h5 | ⟨b, h5, h6⟩
        · exact hfall h5
        obtain ⟨e1, e2, e3, e4, e5, e6⟩ := cut_facts h6
        obtain ⟨c1, c2, _⟩ := leaf_code hP ho hhigh E.mem K x2 hu e6
        have hw0 : ∀ r, b.readGpr r .w = a.readGpr r .w := fun r => by unfold A64.State.readGpr; rw [e1]
        refine .trap k st m b he (reach_of h5) ⟨c1, c2, .inr ⟨by rw [e3, y2]; exact y1, ?_, i, z1, z2, ?_⟩⟩ ?_
        · rw [hw0, y4, y3, word_code (kind_small k)]
        · rw [hw0, y5, z3, word_code z2]
        · intro _ h11
          rw [h11] at z1
          cases z1
  · obtain ⟨g, h3, h4⟩ := h2
    rcases hcut.endless h3 fun i => (h4 i).2 with h5 | h5
    · exact hfall h5
    · exact .forever (.of_silent h1 h5)

theorem leaf_meets (hP : P.Ok) (hck : checkLeaf cfg M (P.body f) hint P.tenv f = .ok ()) (hin : Inside (P.body f) P.code)
    (hbase : (P.body f).base.toNat % 4 = 0) (habi : ∀ h, M.head? f = some h → P.abi f = leafAbi h) (hloop : P.loops f = false)
    (hown : P.own f = hint.frameMode.totalSize) (ho : P.own f + 16 ≤ P.guard / 2) : Meets (contract P M) W M f :=
  leaf_meets_probed hP hck hin hbase habi hloop (Nat.le_of_eq hown.symm) (.small hP ho)

theorem leaf_meets_any (hP : P.Ok) (hck : checkLeaf cfg M (P.body f) hint P.tenv f = .ok ()) (hin : Inside (P.body f) P.code)
    (hbase : (P.body f).base.toNat % 4 = 0) (habi : ∀ h, M.head? f = some h → P.abi f = leafAbi h) (hloop : P.loops f = false)
    (hown : P.own f = hint.frameMode.totalSize) (hg : 8256 ≤ P.guard) : Meets (contract P M) W M f :=
  leaf_meets_probed hP hck hin hbase habi hloop (Nat.le_of_eq hown.symm) (accepted_probed hP hck hin (Nat.le_of_eq hown) hg)

end Fits

end Leaf.A

import Leaf.SlotA64

set_option autoImplicit false

namespace Leaf.A

open Ir (World Module Mem Val FnId Dest Region)
open A64Leaf (readReg calleeSavedNoLr)

structure OutAt (P : Prog A64.Reg) (M : Module) (f g : FnId) (sv : List (A64.Reg × Nat)) (rs : List Region) (a0 a : A64.State)
    (r : A64.Reg) : Prop where
  reg : (P.abi g).out = some r ∧ r ≠ A64.Reg.lr
  fits : (readReg a r).toNat + outSize M g ≤ 2 ^ 64
  spot : (P.lo ≤ (readReg a r).toNat ∧ P.edge g a.sp.toNat ≤ (readReg a r).toNat ∧
      (readReg a r).toNat + outSize M g + 16 ≤ a0.sp.toNat ∧
      (∀ p ∈ sv, (readReg a r).toNat + outSize M g + 16 + p.2 ≤ a0.sp.toNat ∨ a0.sp.toNat ≤ (readReg a r).toNat + 8 + p.2) ∧
      ∀ q ∈ rs, (readReg a r).toNat + outSize M g ≤ q.base.toNat ∨ q.base.toNat + q.size ≤ (readReg a r).toNat) ∨
    ∃ r', (P.abi f).out = some r' ∧ (readReg a0 r').toNat ≤ (readReg a r).toNat ∧
      (readReg a r).toNat + outSize M g ≤ (readReg a0 r').toNat + outSize M f

theorem OutAt.pass {P : Prog A64.Reg} {M : Module} {f g : FnId} {sv : List (A64.Reg × Nat)} {rs : List Region} {args : List Val}
    {m0 : Mem} {a0 a : A64.State} {r r' : A64.Reg} (E : Enter P M f args m0 a0) (h : (P.abi g).out = some r) (hr : r ≠ A64.Reg.lr)
    (h' : (P.abi f).out = some r') (hs : outSize M g = outSize M f) (ha : readReg a r = readReg a0 r') : OutAt P M f g sv rs a0 a r :=
  ⟨⟨h, hr⟩, by rw [ha, hs]; exact E.out.1 _ h', .inr ⟨r', h', by rw [ha]; exact Nat.le_refl _, by rw [ha, hs]; exact Nat.le_refl _⟩⟩

structure OutBack (P : Prog A64.Reg) (M : Module) (f g : FnId) (sv : List (A64.Reg × Nat)) (rs : List Region) (m0 : Mem)
    (a0 a : A64.State) (r : A64.Reg) (v : Option Val) (m : Mem) (b : A64.State) : Prop where
  pc : b.pc = a.pc + 4#64
  sp : b.sp = a.sp
  regs : ∀ q ∈ calleeSavedNoLr, readReg b q = readReg a q
  frame : SlotFrame P M f sv rs m0 a0 m b
  words : ∀ x : BitVec 64, P.lo ≤ x.toNat → P.edge g a.sp.toNat ≤ x.toNat → x.toNat + 8 ≤ P.edge f a0.sp.toNat →
    (∀ q ∈ rs, x.toNat + 8 ≤ q.base.toNat ∨ q.base.toNat + q.size ≤ x.toNat) →
    (x.toNat + 8 ≤ (readReg a r).toNat ∨ (readReg a r).toNat + outSize M g ≤ x.toNat) → X64.load64 b.mem x = X64.load64 a.mem x
  value : ∃ h, M.head? g = some h ∧
    match h.ret, v with
    | none, none => True
    | some t, some v => M.tab.types.ok t v ∧ ImageAt b.mem (M.tab.types.store t v) (readReg a r)
    | _, _ => False

section Out

variable {P : Prog A64.Reg} {M : Module} {f g : FnId} {args as : List Val} {sv : List (A64.Reg × Nat)} {rs : List Region} {m0 m m' : Mem}
  {a0 a : A64.State} {r : A64.Reg}

theorem OutAt.byte (O : OutAt P M f g sv rs a0 a r) {x : BitVec 64} (h : InOut P M g a x) :
    (readReg a r).toNat ≤ x.toNat ∧ x.toNat < (readReg a r).toNat + outSize M g := by
  obtain ⟨r1, h1, i, h2, rfl⟩ := h
  rw [O.reg.1] at h1
  cases h1
  have := O.fits
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem OutAt.inner (O : OutAt P M f g sv rs a0 a r) {x : BitVec 64} (h : InOut P M g a x) :
    (P.lo ≤ x.toNat ∧ P.edge g a.sp.toNat ≤ x.toNat ∧ x.toNat + 1 + 16 ≤ a0.sp.toNat ∧
      (∀ p ∈ sv, x.toNat + 1 + 16 + p.2 ≤ a0.sp.toNat ∨ a0.sp.toNat ≤ x.toNat + 8 + p.2) ∧
      ∀ q ∈ rs, q.has x 1 = false) ∨ InOut P M f a0 x := by
  have h1 := O.byte h
  rcases O.spot with ⟨h0, h2, h3, h4, h5⟩ | ⟨r', h2, h3, h4⟩
  · refine .inl ⟨by omega, by omega, by omega, fun p hp => by have := h4 p hp; omega, fun q hq => ?_⟩
    cases hz : q.has x 1 with
    | false => rfl
    | true =>
      have h6 := has_one.mp hz
      have h7 := h5 q hq
      omega
  · refine .inr ⟨r', h2, x.toNat - (readReg a0 r').toNat, by omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := x.isLt
    omega

theorem Leave.word_out (hP : P.Ok) {t : Nat} {b0 b : A64.State} {v : Option Val} (S : Slots P t rs m0 m b0.mem)
    (ht : t ≤ P.hi) (L : Leave P M g m b0 v m' b) {x : BitVec 64} (hs : P.lo ≤ x.toNat)
    (h1 : P.edge g b0.sp.toNat ≤ x.toNat) (h2 : x.toNat + 8 ≤ t)
    (hc : ∀ r ∈ rs, x.toNat + 8 ≤ r.base.toNat ∨ r.base.toNat + r.size ≤ x.toNat)
    (ho : ∀ j : Nat, j < 8 → ¬ InOut P M g b0 (x + BitVec.ofNat 64 j)) :
    X64.load64 b.mem x = X64.load64 b0.mem x := by
  have hh := hP.hi
  refine load64_congr fun j hj => ?_
  have e := off_add (a := x) (by omega) hj
  unfold Prog.edge at h1
  obtain ⟨c, hc'⟩ := S.shut.stack (x + BitVec.ofNat 64 j) (by omega) (by omega)
  rw [hc']
  refine L.kept _ _ hc' (fun hb => ?_) (fun r hr => ?_) (ho j hj)
  · have := hb.2
    unfold Prog.edge at this
    omega
  · cases hq : r.has (x + BitVec.ofNat 64 j) 1 with
    | false => rfl
    | true =>
      have hlow := hP.low
      by_cases h3 : r ∈ rs
      · have h4 := has_one.mp hq
        have h5 := hc r h3
        omega
      · exact absurd (⟨by omega, by omega⟩ : Below P t (x + BitVec.ofNat 64 j)) (S.shut.off r (close_live.mpr ⟨hr, h3⟩) _ hq).1

theorem SlotFrame.call_out (hP : P.Ok) {a' : A64.State} {v : Option Val} (F : SlotFrame P M f sv rs m0 a0 m a)
    (hhi : P.edge f a0.sp.toNat ≤ P.hi) (L : Leave P M g m a v m' a')
    (hl : P.lo ≤ a0.sp.toNat) (hd : P.edge g a.sp.toNat + 16 ≤ a0.sp.toNat)
    (hv : ∀ p ∈ sv, P.edge g a.sp.toNat + 16 + p.2 ≤ a0.sp.toNat) (hn : ∀ p ∈ sv, 16 + p.2 ≤ P.guard)
    (hin : ∀ x, InOut P M g a x → (x.toNat + 1 + 16 ≤ a0.sp.toNat ∧ P.lo ≤ x.toNat ∧
      ∀ p ∈ sv, x.toNat + 1 + 16 + p.2 ≤ a0.sp.toNat ∨ a0.sp.toNat ≤ x.toNat + 8 + p.2) ∨
      ¬ Below P (P.edge f a0.sp.toNat) x ∧ InOut P M f a0 x) :
    SlotFrame P M f sv rs m0 a0 m' a' := by
  have hh := hP.hi
  have hgg := hP.guard
  have ht : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have hg : P.edge g a.sp.toNat = a.sp.toNat + (P.abi g).stack := rfl
  have hsub : ∀ k : Nat, k ≤ a0.sp.toNat → (a0.sp - BitVec.ofNat 64 k).toNat = a0.sp.toNat - k := fun k hk => down_toNat hk
  have h8 : (a0.sp - 8#64).toNat = a0.sp.toNat - 8 := hsub 8 (by omega)
  have h16 : (a0.sp - 16#64).toNat = a0.sp.toNat - 16 := hsub 16 (by omega)
  have l16 := F.shut.mem.load_low F.shut.old (by omega)
  have hbp : A64.Reg.fp ∈ calleeSavedNoLr := by decide
  have S := F.slots.call hhi L.mem L.live L.slots
  have hfree : ∀ x : BitVec 64, (∀ r ∈ m0.live, r.has x 1 = false) → (∃ b : BitVec 8, a0.mem x = some b) → ∀ r ∈ m.live, r ∉ rs →
      r.has x 1 = false := by
    intro x hn hb r hr h3
    cases hz : r.has x 1 with
    | false => rfl
    | true =>
      obtain ⟨b, hb⟩ := hb
      rcases F.shut.live r (close_live.mpr ⟨hr, h3⟩) with h1 | h1
      · rw [hn r h1] at hz; cases hz
      · rcases h1 x (.inl hz) with h2 | ⟨q, hq, h2⟩
        · rw [hb] at h2; cases h2
        · rw [hn q hq] at h2; cases h2
  refine ⟨⟨(L.regs _ hbp).trans F.shut.fp, ?_, ?_, ?_, ?_, S.shut, ?_, ?_, ?_, ?_, L.sys.trans F.shut.sys, L.thread.trans F.shut.thread⟩, S, F.under, F.clear⟩
  · rw [L.word_out hP F.slots hhi l16 (by omega) (by omega) (fun r hr => by have := F.under r hr; omega) fun j hj h => ?_]
    · exact F.shut.old
    · have e := off_add (a := a0.sp - 16#64) (by omega) hj
      rcases hin _ h with h1 | ⟨h1, _⟩
      · omega
      · exact h1 ⟨by omega, by omega⟩
  · rw [L.word_out hP F.slots hhi (by omega) (by omega) (by omega) (fun r hr => by have := F.under r hr; omega) fun j hj h => ?_]
    · exact F.shut.link
    · have e := off_add (a := a0.sp - 8#64) (by omega) hj
      rcases hin _ h with h1 | ⟨h1, _⟩
      · omega
      · exact h1 ⟨by omega, by omega⟩
  · intro p hp
    have h1 := hv p hp
    have h2 := hsub (16 + p.2) (by omega)
    have h3 := F.shut.mem.load_low (F.shut.saved p hp) (by have := hn p hp; omega)
    rw [L.word_out hP F.slots hhi h3 (by omega) (by omega) (fun r hr => by have := F.clear p hp r hr; omega) fun j hj h => ?_]
    · exact F.shut.saved p hp
    · have e := off_add (a := a0.sp - BitVec.ofNat 64 (16 + p.2)) (by omega) hj
      rcases hin _ h with ⟨_, _, h4⟩ | ⟨h4, _⟩
      · have := h4 p hp
        omega
      · exact h4 ⟨by omega, by omega⟩
  · intro r hr hne hn
    rw [L.regs r hr]
    exact F.shut.regs r hr hne hn
  · intro r hr
    obtain ⟨hr1, hr2⟩ := close_live.mp hr
    rcases F.slots.fresh L.mem.ok L.live L.slots hr1 hr2 with h1 | h1
    · exact F.shut.live r h1
    · refine .inr fun x hx => ?_
      rcases h1 x hx with h2 | ⟨q, hq, h2⟩
      · cases hc : a0.mem x with
        | none => exact .inl rfl
        | some b =>
          refine .inr (Classical.byContradiction fun hn => ?_)
          obtain ⟨c, hc'⟩ := F.shut.maps x b hc fun q hq => by
            cases hz : q.has x 1 with
            | false => rfl
            | true => exact absurd ⟨q, hq, hz⟩ hn
          rw [h2] at hc'
          cases hc'
      · rcases F.shut.live q hq with h3 | h3
        · exact .inr ⟨q, h3, h2⟩
        · exact h3 x (.inl h2)
  · intro r hr hk
    obtain ⟨h1, h2⟩ := close_live.mp (F.shut.slots r hr hk)
    exact close_live.mpr ⟨L.slots r h1 hk, h2⟩
  · intro x b hb hn
    by_cases h1 : ∃ r ∈ rs, r.has x 1 = true
    · obtain ⟨r, hr, h2⟩ := h1
      exact L.mem.live_mapped (S.held r hr).1 h2
    · obtain ⟨c, hc⟩ := F.shut.maps x b hb hn
      refine L.maps x c hc fun r hr => ?_
      by_cases h2 : r ∈ rs
      · cases hz : r.has x 1 with
        | false => rfl
        | true => exact absurd ⟨r, h2, hz⟩ h1
      · exact hfree x hn ⟨b, hb⟩ r hr h2
  · intro x b hb h1 h2 h3
    refine L.kept x b (F.shut.kept x b hb h1 h2 h3) (fun h4 => h1 ⟨h4.1, by have := h4.2; omega⟩) (fun r hr => ?_) (fun h4 => ?_)
    · by_cases h4 : r ∈ rs
      · cases hz : r.has x 1 with
        | false => rfl
        | true =>
          have h5 := has_one.mp hz
          have h6 := F.slots.inside r h4
          exact absurd ⟨by omega, by omega⟩ h1
      · exact hfree x h2 ⟨b, hb⟩ r hr h4
    · rcases hin x h4 with ⟨h5, h6, _⟩ | ⟨_, h5⟩
      · exact h1 ⟨by omega, by omega⟩
      · exact h3 h5

theorem call_out (hP : P.Ok) (E : Enter P M f args m0 a0) (hlo : P.lo ≤ a0.sp.toNat)
    (F : SlotFrame P M f sv rs m0 a0 m a) (S : Site P f g sv a0 a) (hu : ∀ r ∈ rs, P.edge g a.sp.toNat ≤ r.base.toNat)
    (hq : Places (P.abi g)) (O : OutAt P M f g sv rs a0 a r) (A : Takes M (P.abi g) g as a)
    (hv : A64Leaf.inX28 M.tab.target = true → 28#5 ∉ sv.map Prod.fst) :
    ∃ b, A64.step a = .next b ∧ Enter P M g as m b ∧ b.sp.toNat - P.lo < a0.sp.toNat - P.lo ∧
      a0.sp.toNat - P.lo ≤ b.sp.toNat - P.lo + P.size f ∧
      ∀ v m' b', Leave P M g m b v m' b' → OutBack P M f g sv rs m0 a0 a r v m' b' := by
  have hhi := E.high
  obtain ⟨w, imm, hd, htgt⟩ := S.code
  have hgg := hP.guard
  have hgl := hP.low
  have s1 := S.down
  have s2 := S.size
  have hge : P.edge g a.sp.toNat = a.sp.toNat + (P.abi g).stack := rfl
  have hfe : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have h16 : (a0.sp - 16#64).toNat = a0.sp.toNat - 16 := down_toNat (k := 16) (by omega)
  have l16 := F.shut.mem.load_low F.shut.old (by omega)
  have hs := A64Leaf.code_step_eq_execInstr (a := a) F.shut.mem.code S.aligned S.inside hd
  obtain ⟨w1, w2⟩ := write_same (a := a) (r := A64.Reg.lr) (v := a.pc + 4#64)
  let b : A64.State := (a.writeGpr A64.Reg.lr .x (a.pc + 4#64)).setPc (a.pc + (imm.signExtend 64 <<< 2))
  have b1 : b.sp = a.sp := w1
  have b2 : b.mem = a.mem := w2
  have b3 : ∀ r, r ≠ A64.Reg.lr → readReg b r = readReg a r := fun r hr => reg_write hr
  have b4 : readReg b A64.Reg.lr = a.pc + 4#64 := reg_same (a := a) (by decide)
  have b5 : ∀ r ∈ calleeSavedNoLr, readReg b r = readReg a r := fun r hr => b3 r (by rintro rfl; revert hr; decide)
  have Fb : SlotFrame P M f sv rs m0 a0 m b := F.regs_only b2 b5 (write_sys (a := a) (r := A64.Reg.lr) (v := a.pc + 4#64))
  have hsent : ∀ q ∈ (P.abi g).args, ∀ p ∈ q, place a p = place b p := by
    intro q hq1 p hp
    cases p with
    | reg r =>
      show some (readReg a r) = some (readReg b r)
      rw [b3 r]
      rintro rfl
      exact hq.regs q hq1 hp
    | mem off =>
      show X64.load64 a.mem (a.sp + _) = X64.load64 b.mem (b.sp + _)
      rw [b1, b2]
  have hrr : readReg b r = readReg a r := b3 r O.reg.2
  have hio : ∀ {x}, InOut P M g b x → InOut P M g a x := by
    rintro x ⟨r1, h1, i, h2, rfl⟩
    have h3 := h1
    rw [O.reg.1] at h3
    cases h3
    exact ⟨r, h1, i, h2, by rw [hrr]⟩
  refine ⟨b, hs, ?_, by rw [b1]; omega, by rw [b1]; omega, fun v m' b' L => ?_⟩
  · obtain ⟨h, b0, h1, h2, h3, h4, h6, h7⟩ := A.head
    refine ⟨⟨h, b0, h1, h2, h3, h4, h6, args_congr h7 hsent⟩, A.typed, htgt, by rw [b1]; exact S.align, by rw [b1]; exact S.near,
      by rw [b1]; omega, by rw [b1]; exact Fb.mem_at hP hhi (by omega) hu, fun hq1 => by rw [b4]; exact S.back hq1,
      ⟨fun r1 h1 => ?_, fun x hx => ?_⟩, Fb.shut.block E.block hv⟩
    · rw [O.reg.1] at h1
      cases h1
      rw [hrr]
      exact O.fits
    · have hgt : P.edge g b.sp.toNat = P.edge g a.sp.toNat := by rw [b1]
      rw [hgt]
      rcases O.inner (hio hx) with ⟨h0, h1, h2, _, h3⟩ | h1
      · refine ⟨Fb.shut.mem.stack x (by omega) (by omega), fun h4 => ?_, code_off hP (by omega) (by omega), fun r hr => ?_⟩
        · have h4 := h4.2
          omega
        · by_cases h4 : r ∈ rs
          · exact h3 r h4
          · cases hz : r.has x 1 with
            | false => rfl
            | true => exact absurd ⟨by omega, by omega⟩ (F.slots.shut.off r (close_live.mpr ⟨hr, h4⟩) x hz).1
      · obtain ⟨⟨c, h2⟩, h3, h4, h5⟩ := E.out.2 x h1
        refine ⟨Fb.shut.maps x c h2 h5, fun h6 => h3 ⟨h6.1, by have := h6.2; omega⟩, h4, fun r hr => ?_⟩
        cases hz : r.has x 1 with
        | false => rfl
        | true =>
          by_cases h6 : r ∈ rs
          · have h7 := F.slots.inside r h6
            have h8 := has_one.mp hz
            exact absurd ⟨by omega, by omega⟩ h3
          · rcases F.shut.live r (close_live.mpr ⟨hr, h6⟩) with h7 | h7
            · rw [h5 r h7] at hz; cases hz
            · rcases h7 x (.inl hz) with h8 | ⟨q, hq, h8⟩
              · rw [h2] at h8; cases h8
              · rw [h5 q hq] at h8; cases h8
  · refine ⟨L.pc.trans b4, L.sp.trans b1, fun r hr => (L.regs r hr).trans (b5 r hr),
      Fb.call_out hP hhi L hlo (by rw [b1]; exact s1) (fun p hp => by rw [b1]; exact (S.saved p hp).1) (fun p hp => (S.saved p hp).2)
        fun x hx => ?_, fun x h0 h1 h2 h3 h4 => ?_, ?_⟩
    · rcases O.inner (hio hx) with ⟨h0, h1, h2, h3, _⟩ | h1
      · exact .inl ⟨h2, h0, h3⟩
      · exact .inr ⟨(E.out.2 x h1).2.1, h1⟩
    · rw [L.word_out hP Fb.slots hhi h0 (by rw [b1]; exact h1) h2 h3 fun j hj hy => ?_, b2]
      have e := off_add (a := x) (by have := hP.hi; omega) hj
      have h5 := O.byte (hio hy)
      omega
    · obtain ⟨h, h1, h2⟩ := L.value
      refine ⟨h, h1, ?_⟩
      rw [O.reg.1] at h2
      dsimp only at h2
      rw [hrr] at h2
      exact h2

theorem turn_out {W : World} {calls : FnId → List FnId} {R : Ir.State → A64.State → Prop} {s t : Ir.State}
    {a1 : A64.State} {d : Dest} {fr : Ir.Frame} (hP : P.Ok) (E : Enter P M f args m0 a0)
    (hlo : P.lo ≤ a0.sp.toNat) (hr : Ir.Runs W M s [] t) (hc : AtCall W.toFixed M t g as d [fr]) (hf : fr.fn = f)
    (hg : g ∈ calls f) (hm : Reach (contract P M) a1 a) (F : SlotFrame P M f sv rs m0 a0 t.mem a) (S : Site P f g sv a0 a)
    (hu : ∀ r ∈ rs, P.edge g a.sp.toNat ≤ r.base.toNat) (hq : Places (P.abi g)) (O : OutAt P M f g sv rs a0 a r)
    (A : Takes M (P.abi g) g as a) (hv : A64Leaf.inX28 M.tab.target = true → 28#5 ∉ sv.map Prod.fst)
    (hR : ∀ v m' b, OutBack P M f g sv rs m0 a0 a r v m' b → R ⟨[{ fr with env := Ir.give fr.env d v }], m'⟩ b) :
    Turn (contract P M) W M calls f args m0 a0 R s a1 := by
  obtain ⟨b, h1, h2, h3, h4, h5⟩ := call_out hP E hlo F S hu hq O A hv
  exact .call t g as d fr b hr hc hf hg (Moves.of_goes hm h1) ⟨h2, h3, h4, fun _ _ _ v m' b' _ _ L => hR v m' b' (h5 v m' b' L)⟩

end Out

end Leaf.A

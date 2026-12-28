import Leaf.SlotX64

set_option autoImplicit false

namespace Leaf.X

open Ir (World Module Mem Val FnId Dest Region)
open X64Leaf (calleeSaved)

structure OutAt (P : Prog X64.Reg) (M : Module) (f g : FnId) (sv : List (X64.Reg × Nat)) (rs : List Region) (a0 a : X64.State)
    (r : X64.Reg) : Prop where
  reg : (P.abi g).out = some r ∧ r ≠ X64.Reg.rsp
  fits : (a.gprs r).toNat + outSize M g ≤ 2 ^ 64
  spot : ((sp a).toNat + (P.abi g).stack ≤ (a.gprs r).toNat ∧ (a.gprs r).toNat + outSize M g + 8 ≤ (sp a0).toNat ∧
      (∀ p ∈ sv, (a.gprs r).toNat + outSize M g + 8 + p.2 ≤ (sp a0).toNat ∨ (sp a0).toNat ≤ (a.gprs r).toNat + p.2) ∧
      ∀ q ∈ rs, (a.gprs r).toNat + outSize M g ≤ q.base.toNat ∨ q.base.toNat + q.size ≤ (a.gprs r).toNat) ∨
    ∃ r', (P.abi f).out = some r' ∧ (a0.gprs r').toNat ≤ (a.gprs r).toNat ∧
      (a.gprs r).toNat + outSize M g ≤ (a0.gprs r').toNat + outSize M f

theorem OutAt.pass {P : Prog X64.Reg} {M : Module} {f g : FnId} {sv : List (X64.Reg × Nat)} {rs : List Region} {args : List Val}
    {m0 : Mem} {a0 a : X64.State} {r r' : X64.Reg} (E : Enter P M f args m0 a0) (h : (P.abi g).out = some r) (hr : r ≠ X64.Reg.rsp)
    (h' : (P.abi f).out = some r') (hs : outSize M g = outSize M f) (ha : a.gprs r = a0.gprs r') : OutAt P M f g sv rs a0 a r :=
  ⟨⟨h, hr⟩, by rw [ha, hs]; exact E.out.1 _ h', .inr ⟨r', h', by rw [ha]; exact Nat.le_refl _, by rw [ha, hs]; exact Nat.le_refl _⟩⟩

structure OutBack (P : Prog X64.Reg) (M : Module) (f g : FnId) (sv : List (X64.Reg × Nat)) (rs : List Region) (m0 : Mem)
    (a0 a : X64.State) (r : X64.Reg) (ret : BitVec 64) (v : Option Val) (m : Mem) (b : X64.State) : Prop where
  pc : b.rip = ret
  sp : Leaf.X.sp b = Leaf.X.sp a
  regs : ∀ q ∈ calleeSaved, b.gprs q = a.gprs q
  frame : SlotFrame P M f sv rs m0 a0 m b
  words : ∀ x : BitVec 64, (Leaf.X.sp a).toNat + (P.abi g).stack ≤ x.toNat → x.toNat + 8 ≤ P.top f (Leaf.X.sp a0).toNat →
    (∀ q ∈ rs, x.toNat + 8 ≤ q.base.toNat ∨ q.base.toNat + q.size ≤ x.toNat) →
    (x.toNat + 8 ≤ (a.gprs r).toNat ∨ (a.gprs r).toNat + outSize M g ≤ x.toNat) → X64.load64 b.mem x = X64.load64 a.mem x
  value : ∃ h, M.head? g = some h ∧
    match h.ret, v with
    | none, none => True
    | some t, some v => b.gprs X64.Reg.rax = a.gprs r ∧ M.tab.types.ok t v ∧ ImageAt b.mem (M.tab.types.store t v) (a.gprs r)
    | _, _ => False

section Out

variable {P : Prog X64.Reg} {M : Module} {f g : FnId} {args as : List Val} {sv : List (X64.Reg × Nat)} {rs : List Region} {m0 m m' : Mem}
  {a0 a : X64.State} {r : X64.Reg}

theorem OutAt.byte (O : OutAt P M f g sv rs a0 a r) {x : BitVec 64} (h : InOut P M g a x) :
    (a.gprs r).toNat ≤ x.toNat ∧ x.toNat < (a.gprs r).toNat + outSize M g := by
  obtain ⟨r1, h1, i, h2, rfl⟩ := h
  rw [O.reg.1] at h1
  cases h1
  have := O.fits
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem OutAt.inner (O : OutAt P M f g sv rs a0 a r) {x : BitVec 64} (h : InOut P M g a x) :
    ((sp a).toNat + (P.abi g).stack ≤ x.toNat ∧ x.toNat + 1 + 8 ≤ (sp a0).toNat ∧
      (∀ p ∈ sv, x.toNat + 1 + 8 + p.2 ≤ (sp a0).toNat ∨ (sp a0).toNat ≤ x.toNat + p.2) ∧
      ∀ q ∈ rs, q.has x 1 = false) ∨ InOut P M f a0 x := by
  have h1 := O.byte h
  rcases O.spot with ⟨h2, h3, h4, h5⟩ | ⟨r', h2, h3, h4⟩
  · refine .inl ⟨by omega, by omega, fun p hp => by have := h4 p hp; omega, fun q hq => ?_⟩
    cases hz : q.has x 1 with
    | false => rfl
    | true =>
      have h6 := has_one.mp hz
      have h7 := h5 q hq
      omega
  · refine .inr ⟨r', h2, x.toNat - (a0.gprs r').toNat, by omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := x.isLt
    omega

theorem Leave.word_out (hP : P.Ok) {t : Nat} {b0 b : X64.State} {v : Option Val} (S : Slots P t rs m0 m b0.mem)
    (ht : t ≤ P.hi) (L : Leave P M g m b0 v m' b) (hs : P.lo ≤ (Leaf.X.sp b0).toNat)
    {x : BitVec 64} (h1 : P.top g (Leaf.X.sp b0).toNat ≤ x.toNat) (h2 : x.toNat + 8 ≤ t)
    (hc : ∀ r ∈ rs, x.toNat + 8 ≤ r.base.toNat ∨ r.base.toNat + r.size ≤ x.toNat)
    (ho : ∀ j : Nat, j < 8 → ¬ InOut P M g b0 (x + BitVec.ofNat 64 j)) :
    X64.load64 b.mem x = X64.load64 b0.mem x := by
  have hh := hP.hi
  refine load64_congr fun j hj => ?_
  have e := off_add (a := x) (by omega) hj
  unfold Prog.top at h1
  obtain ⟨c, hc'⟩ := S.shut.stack (x + BitVec.ofNat 64 j) (by omega) (by omega)
  rw [hc']
  refine L.kept _ _ hc' (fun hb => ?_) (fun r hr => ?_) (ho j hj)
  · have := hb.2
    unfold Prog.top at this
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

theorem SlotFrame.call_out (hP : P.Ok) {a' : X64.State} {v : Option Val} (F : SlotFrame P M f sv rs m0 a0 m a)
    (hhi : P.top f (sp a0).toNat ≤ P.hi) (L : Leave P M g m a v m' a')
    (hs : P.lo ≤ (sp a).toNat) (hd : P.top g (sp a).toNat + 8 ≤ (sp a0).toNat)
    (hv : ∀ p ∈ sv, P.top g (sp a).toNat + 8 + p.2 ≤ (sp a0).toNat)
    (hin : ∀ x, InOut P M g a x → (x.toNat + 1 + 8 ≤ (sp a0).toNat ∧ P.lo ≤ x.toNat ∧
      ∀ p ∈ sv, x.toNat + 1 + 8 + p.2 ≤ (sp a0).toNat ∨ (sp a0).toNat ≤ x.toNat + p.2) ∨
      ¬ Below P (P.top f (sp a0).toNat) x ∧ InOut P M f a0 x) : SlotFrame P M f sv rs m0 a0 m' a' := by
  have hh := hP.hi
  have hglow := hP.low
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  have hg : P.top g (sp a).toNat = (sp a).toNat + 8 + (P.abi g).stack := rfl
  have hsub : ∀ k : Nat, k ≤ (sp a0).toNat → (sp a0 - BitVec.ofNat 64 k).toNat = (sp a0).toNat - k := fun k hk => sub_toNat hk
  have h8 : (sp a0 - 8#64).toNat = (sp a0).toNat - 8 := hsub 8 (by omega)
  have hbp : X64.Reg.rbp ∈ calleeSaved := by decide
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
  refine ⟨⟨(L.regs _ hbp).trans F.shut.rbp, ?_, ?_, ?_, ?_, S.shut, ?_, ?_, ?_, ?_, L.fs.trans F.shut.fs, L.thread.trans F.shut.thread⟩, S, F.under, F.clear⟩
  · rw [L.word_out hP F.slots hhi hs (by omega) (by omega) (fun r hr => by have := F.under r hr; omega) fun j hj h => ?_]
    · exact F.shut.old
    · have e := off_add (a := sp a0 - 8#64) (by omega) hj
      rcases hin _ h with h1 | ⟨h1, _⟩
      · omega
      · exact h1 ⟨by omega, by omega⟩
  · rw [L.word_out hP F.slots hhi hs (by omega) (by omega) (fun r hr => by have := F.under r hr; omega) fun j hj h => ?_]
    · exact F.shut.ret
    · have e := off_add (a := sp a0) (by omega) hj
      rcases hin _ h with h1 | ⟨h1, _⟩
      · omega
      · exact h1 ⟨by omega, by omega⟩
  · intro p hp
    have h1 := hv p hp
    have h2 := hsub (8 + p.2) (by omega)
    rw [L.word_out hP F.slots hhi hs (by omega) (by omega) (fun r hr => by have := F.clear p hp r hr; omega) fun j hj h => ?_]
    · exact F.shut.saved p hp
    · have e := off_add (a := sp a0 - BitVec.ofNat 64 (8 + p.2)) (by omega) hj
      rcases hin _ h with ⟨_, _, h3⟩ | ⟨h3, _⟩
      · have := h3 p hp
        omega
      · exact h3 ⟨by omega, by omega⟩
  · intro r hr hn
    rw [L.regs r (List.mem_cons_of_mem _ hr)]
    exact F.shut.regs r hr hn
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

theorem call_out {n : Nat} (hP : P.Ok) (E : Enter P M f args m0 a0)
    (F : SlotFrame P M f sv rs m0 a0 m a) (S : Site P f g sv a0 a n) (hu : ∀ r ∈ rs, (sp a).toNat + (P.abi g).stack ≤ r.base.toNat)
    (hq : Places (P.abi g)) (O : OutAt P M f g sv rs a0 a r) (A : Takes M (P.abi g) g as a) :
    ((sp a0).toNat - P.lo < P.size f + P.own g ∧ Fault P a) ∨
      ∃ b, X64.step a = .next b ∧ Enter P M g as m b ∧ (sp b).toNat - P.lo < (sp a0).toNat - P.lo ∧
        (sp a0).toNat - P.lo ≤ (sp b).toNat - P.lo + P.size f ∧
        ∀ v m' b', Leave P M g m b v m' b' → OutBack P M f g sv rs m0 a0 a r (a.rip + BitVec.ofNat 64 n) v m' b' := by
  obtain ⟨rel, hd, htgt⟩ := S.code
  have hh := hP.hi
  have hgl := hP.low
  have hhi := E.high
  have hlo := E.low
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  have s1 := S.down
  have s2 := S.size
  have s3 := S.near
  have hmc := F.slots.shut
  have h8 : (sp a - 8#64).toNat = (sp a).toNat - 8 := sub_toNat (k := 8) (by omega)
  by_cases hs : P.lo + 8 ≤ (sp a).toNat
  case neg =>
    have hx : P.InGuard (sp a - 8#64) := by unfold Prog.InGuard; omega
    exact .inl ⟨by omega, Fault.of (no_call hmc.code rfl hd (hmc.unmapped hx.1 hx.2)) hx⟩
  refine .inr ?_
  obtain ⟨b, D⟩ := do_call hmc.code rfl hd (X64Leaf.mapped_iff.mpr (hmc.mapped (by omega) (by omega) hh))
  have sb : sp b = sp a - 8#64 := by show b.gprs X64.Reg.rsp = _; rw [D.gprs, upd_same]
  have hregs : ∀ r ∈ calleeSaved, b.gprs r = a.gprs r := by rw [D.gprs]; exact upd_saved (by decide)
  have hrr : b.gprs r = a.gprs r := by rw [D.gprs, upd_other O.reg.2]
  have Fb : SlotFrame P M f sv rs m0 a0 m b :=
    F.store hP hhi (by omega) (by omega) (fun p hp => by have := S.saved p hp; omega)
      (fun r hr => by have := hu r hr; omega) D.mem hregs D.fs
  have hl : X64.load64 b.mem (sp b) = some (a.rip + BitVec.ofNat 64 n) := by rw [sb, D.mem]; exact load64_same _ _ _
  have htg : P.top g (sp b).toNat = (sp a).toNat + (P.abi g).stack := by unfold Prog.top; rw [sb]; omega
  have hsent : ∀ q ∈ (P.abi g).args, ∀ p ∈ q, sent a p = place b p := by
    intro q hq1 p hp
    cases p with
    | reg r =>
      show some (a.gprs r) = some (b.gprs r)
      rw [D.gprs, upd_other]
      rintro rfl
      exact hq.regs q hq1 hp
    | mem off =>
      have h1 := hq.mems q hq1 off hp
      have e1 : sp b + BitVec.ofNat 64 (8 + off) = sp a + BitVec.ofNat 64 off := by
        rw [sb]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_add, h8, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      have e2 : (sp a + BitVec.ofNat 64 off).toNat = (sp a).toNat + off := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      show X64.load64 a.mem _ = X64.load64 b.mem _
      rw [e1, D.mem, load64_other (.inr (by omega)) (by omega) (by omega)]
  have hio : ∀ {x}, InOut P M g b x → InOut P M g a x := by
    rintro x ⟨r1, h1, i, h2, rfl⟩
    have h3 := h1
    rw [O.reg.1] at h3
    cases h3
    exact ⟨r, h1, i, h2, by rw [hrr]⟩
  refine ⟨b, D.step, ?_, by rw [sb]; omega, by rw [sb]; omega, fun v m' b' L => ?_⟩
  · obtain ⟨h, b0, h1, h2, h3, h4, h6, h7⟩ := A.head
    refine ⟨⟨h, b0, h1, h2, h3, h4, h6, args_congr h7 hsent⟩, A.typed, D.rip.trans htgt, by rw [sb]; have := S.align; omega,
      by rw [sb]; omega, by rw [htg]; omega, Fb.mem_at hP hhi (by rw [htg]; omega) (by rw [htg]; exact hu), fun hq1 r hr => ?_,
      ⟨fun r1 h1 => ?_, fun x hx => ?_⟩, Fb.shut.block E.block⟩
    · rw [hl] at hr
      cases hr
      exact S.back hq1
    · rw [O.reg.1] at h1
      cases h1
      rw [hrr]
      exact O.fits
    · rw [htg]
      rcases O.inner (hio hx) with ⟨h1, h2, _, h3⟩ | h1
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
  · have hs' : P.lo ≤ (sp b).toNat := by rw [sb]; omega
    refine ⟨?_, ?_, fun r hr => (L.regs r hr).trans (hregs r hr), Fb.call_out hP hhi L hs' (by omega)
      (fun p hp => by have := S.saved p hp; omega) (fun x hx => ?_), fun x hx1 hx2 hx3 hx4 => ?_, ?_⟩
    · have h1 := L.pc
      rw [hl] at h1
      exact (Option.some.inj h1).symm
    · rw [L.sp, sb, BitVec.sub_add_cancel]
    · rcases O.inner (hio hx) with ⟨h1, h2, h3, _⟩ | h1
      · exact .inl ⟨h2, by omega, h3⟩
      · exact .inr ⟨(E.out.2 x h1).2.1, h1⟩
    · rw [L.word_out hP Fb.slots hhi hs' (by omega) hx2 hx3 fun j hj hy => ?_, D.mem, load64_other (.inr (by omega)) (by omega) (by omega)]
      have e := off_add (a := x) (by omega) hj
      have h1 := O.byte (hio hy)
      omega
    · obtain ⟨h, h1, h2⟩ := L.value
      refine ⟨h, h1, ?_⟩
      rw [O.reg.1] at h2
      dsimp only at h2
      rw [hrr] at h2
      exact h2

theorem turn_out {W : World} {calls : FnId → List FnId} {R : Ir.State → X64.State → Prop} {s t : Ir.State} {n : Nat} {a1 : X64.State}
    {d : Dest} {fr : Ir.Frame} (hP : P.Ok) (E : Enter P M f args m0 a0)
    (hr : Ir.Runs W M s [] t) (hc : AtCall W.toFixed M t g as d [fr]) (hf : fr.fn = f) (hg : g ∈ calls f)
    (hm : Reach (contract P M) a1 a) (F : SlotFrame P M f sv rs m0 a0 t.mem a) (S : Site P f g sv a0 a n)
    (hu : ∀ r ∈ rs, (sp a).toNat + (P.abi g).stack ≤ r.base.toNat) (hq : Places (P.abi g)) (O : OutAt P M f g sv rs a0 a r)
    (A : Takes M (P.abi g) g as a)
    (hR : ∀ v m' b, OutBack P M f g sv rs m0 a0 a r (a.rip + BitVec.ofNat 64 n) v m' b →
      R ⟨[{ fr with env := Ir.give fr.env d v }], m'⟩ b) : Turn (contract P M) W M calls f args m0 a0 R s a1 := by
  rcases call_out hP E F S hu hq O A with ⟨h1, h2⟩ | ⟨b, h1, h2, h3, h4, h5⟩
  · exact .full t g as d fr a hr hc hf h1 hm h2
  · exact .call t g as d fr b hr hc hf hg (Moves.of_goes hm h1) ⟨h2, h3, h4, fun _ _ _ v m' b' _ _ L => hR v m' b' (h5 v m' b' L)⟩

end Out

end Leaf.X

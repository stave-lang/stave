import Leaf.CloseDuo

set_option autoImplicit false

namespace Leaf.Duo

open Ir (World Module Mem Val FnId)
open X64Leaf (calleeSaved savable decodeAt)
open Leaf.X

namespace At

theorem f0 : decodeAt code 0x401000#64 = some (.mem (.push (.reg X64.Reg.rbp)), 1) := by decide +kernel
theorem f1 : decodeAt code 0x401001#64 = some (.alu (.mov .q (.reg X64.Reg.rbp) (.reg X64.Reg.rsp)), 3) := by decide +kernel
theorem f4 : decodeAt code 0x401004#64 = some (.alu (.bin .sub .q (.reg X64.Reg.rsp) (.imm 16#64)), 4) := by decide +kernel
theorem f8 : decodeAt code 0x401008#64 =
    some (.alu (.mov .q (.mem ⟨.reg X64.Reg.rbp, none, 0xfffffffffffffff8#64⟩) (.reg X64.Reg.rdi)), 4) := by decide +kernel
theorem fc : decodeAt code 0x40100c#64 = some (.alu (.bin .test .q (.reg X64.Reg.rdi) (.reg X64.Reg.rdi)), 3) := by
  decide +kernel
theorem ff : decodeAt code 0x40100f#64 = some (.flow (.jcc .e 0xf#64), 2) := by decide +kernel
theorem f11 : decodeAt code 0x401011#64 = some (.alu (.bin .sub .q (.reg X64.Reg.rdi) (.imm 1#64)), 4) := by decide +kernel
theorem f15 : decodeAt code 0x401015#64 = some (.flow (.call 0x16#64), 5) := by decide +kernel
theorem f1a : decodeAt code 0x40101a#64 =
    some (.alu (.bin .add .q (.reg X64.Reg.rax) (.mem ⟨.reg X64.Reg.rbp, none, 0xfffffffffffffff8#64⟩)), 4) := by decide +kernel
theorem f1e : decodeAt code 0x40101e#64 = some (.mem .leave, 1) := by decide +kernel
theorem f1f : decodeAt code 0x40101f#64 = some (.flow .ret, 1) := by decide +kernel
theorem f20 : decodeAt code 0x401020#64 = some (.alu (.bin .xor .d (.reg X64.Reg.rax) (.reg X64.Reg.rax)), 2) := by decide +kernel
theorem f22 : decodeAt code 0x401022#64 = some (.mem .leave, 1) := by decide +kernel
theorem f23 : decodeAt code 0x401023#64 = some (.flow .ret, 1) := by decide +kernel
theorem g0 : decodeAt code 0x401030#64 = some (.mem (.push (.reg X64.Reg.rbp)), 1) := by decide +kernel
theorem g1 : decodeAt code 0x401031#64 = some (.alu (.mov .q (.reg X64.Reg.rbp) (.reg X64.Reg.rsp)), 3) := by decide +kernel
theorem g4 : decodeAt code 0x401034#64 = some (.alu (.bin .test .q (.reg X64.Reg.rdi) (.reg X64.Reg.rdi)), 3) := by
  decide +kernel
theorem g7 : decodeAt code 0x401037#64 = some (.flow (.jcc .e 0xb#64), 2) := by decide +kernel
theorem g9 : decodeAt code 0x401039#64 = some (.alu (.bin .sub .q (.reg X64.Reg.rdi) (.imm 1#64)), 4) := by decide +kernel
theorem gd : decodeAt code 0x40103d#64 = some (.flow (.call 0xffffffffffffffbe#64), 5) := by decide +kernel
theorem g12 : decodeAt code 0x401042#64 = some (.mem .leave, 1) := by decide +kernel
theorem g13 : decodeAt code 0x401043#64 = some (.flow .ret, 1) := by decide +kernel
theorem g14 : decodeAt code 0x401044#64 = some (.alu (.mov .d (.reg X64.Reg.rax) (.imm 1#64)), 5) := by decide +kernel
theorem g19 : decodeAt code 0x401049#64 = some (.mem .leave, 1) := by decide +kernel
theorem g1a : decodeAt code 0x40104a#64 = some (.flow .ret, 1) := by decide +kernel

end At

theorem slot_addr (s : BitVec 64) : s - 8#64 + 0xfffffffffffffff8#64 = s - 16#64 := by bv_omega

theorem down (s : BitVec 64) : s - 8#64 - 16#64 = s - 24#64 := by bv_omega

theorem not_saved : X64.Reg.rsp ∉ calleeSaved ∧ X64.Reg.rdi ∉ calleeSaved ∧ X64.Reg.rax ∉ calleeSaved := by decide

section Run

variable {lo hi guard : Nat} {W : World}

theorem f_goal (hP : (prog lo hi guard).Ok) : FnGoal (contract (prog lo hi guard) duo) W duo calls 0 := by
  refine fn_goal fun args m0 a0 E => ?_
  obtain ⟨n, rfl, hn, hdi⟩ := enter_arg (.inl rfl) E
  have hh := hP.hi
  have hg := hP.guard
  have hgl := hP.low
  have hhi : (sp a0).toNat + 8 ≤ hi := E.high
  have hlo : lo ≤ (sp a0).toNat := E.low
  have hal := E.align
  have hh : hi < 2 ^ 64 := hh
  have hg : 4096 ≤ guard := hg
  have hgl : guard ≤ lo := hgl
  let R : Ir.State → X64.State → Prop := fun s a => (s = ⟨[one 0 0 0 (env0 n)], m0⟩ ∧ a = a0) ∨
    ∃ z m, (Ir.IT.mk false 64).fits z = true ∧ s = ⟨[one 0 2 2 (env3 n (.int z))], m⟩ ∧ a.rip = 0x40101a#64 ∧
      a.gprs X64.Reg.rax = BitVec.ofInt 64 z ∧ X64.load64 a.mem (sp a0 - 16#64) = some (BitVec.ofInt 64 n) ∧
      InFrame (prog lo hi guard) duo 0 [] m0 a0 m a
  refine ⟨R, ⟨⟨false, [], fun _ => 0⟩, _, start_f n rfl, .inl ⟨rfl, rfl⟩⟩, ?_⟩
  rintro s a (⟨rfl, rfl⟩ | ⟨z, m, hz, rfl, hpc, hax, hslot, F⟩)
  · have h8 : lo + 8 ≤ (sp a).toNat → (sp a - 8#64).toNat = (sp a).toNat - 8 := fun h => sub_toNat (k := 8) (by omega)
    by_cases r8 : lo + 8 ≤ (sp a).toNat
    case neg =>
      have h1 : (sp a - 8#64).toNat = (sp a).toNat - 8 := sub_toNat (k := 8) (by omega)
      obtain ⟨h2, h3⟩ := fault_low hP E.mem (x := sp a - 8#64) (by show _ < lo; omega) (by show lo ≤ _; omega)
      exact .tight a (by show (sp a).toNat - lo < 16; omega) (.here _) (Fault.of (no_push E.mem.code E.pc At.f0 h2) h3)
    obtain ⟨b1, T1, p1, F1, s1, o1⟩ := InFrame.open hP E r8 At.f0 At.f1
    obtain ⟨b2, D2⟩ := do_sub F1.mem.code (p1.trans rfl) At.f4
    have F2 : InFrame (prog lo hi guard) duo 0 [] m0 a m0 b2 :=
      F1.regs_only D2.mem (by rw [D2.gprs]; exact upd_saved not_saved.1) D2.fs
    have s2 : sp b2 = sp a - 24#64 := by
      show b2.gprs X64.Reg.rsp = _
      rw [D2.gprs, upd_same]
      show sp b1 - 16#64 = _
      rw [s1, down]
    have i2 : b2.gprs X64.Reg.rdi = BitVec.ofInt 64 n := by
      rw [D2.gprs, upd_other (by decide), o1 _ (by decide) (by decide), hdi]
    have T2 : Reach (contract (prog lo hi guard) duo) a b2 := T1.trans (.more D2.step (.here _))
    have hx : b2.gprs X64.Reg.rbp + 0xfffffffffffffff8#64 = sp a - 16#64 := by rw [F2.rbp, slot_addr]
    have h16 : (sp a - 16#64).toNat = (sp a).toNat - 16 := sub_toNat (k := 16) (by omega)
    by_cases r16 : lo + 16 ≤ (sp a).toNat
    case neg =>
      obtain ⟨h2, h3⟩ := fault_low hP F2.mem (x := sp a - 16#64) (by show _ < lo; omega) (by show lo ≤ _; omega)
      have h4 := no_store F2.mem.code (D2.rip.trans rfl) At.f8 (by rw [hx]; exact h2)
      rw [hx] at h4
      exact .tight b2 (by show (sp a).toNat - lo < 16; omega) T2 (Fault.of h4 h3)
    obtain ⟨b3, D3⟩ := do_store F2.mem.code (D2.rip.trans rfl) At.f8
      (by rw [hx]; exact X64Leaf.mapped_iff.mpr (F2.mem.mapped (by show lo ≤ _; omega) (by show _ ≤ hi; omega) hh))
    rw [hx, i2] at D3
    have F3 : InFrame (prog lo hi guard) duo 0 [] m0 a m0 b3 :=
      F2.store hP hhi (by show lo ≤ _; omega) (by omega) (fun _ h => nomatch h) D3.mem (by rw [D3.gprs]; exact fun _ _ => rfl) D3.fs
    have l3 : X64.load64 b3.mem (sp a - 16#64) = some (BitVec.ofInt 64 n) := by rw [D3.mem]; exact load64_same _ _ _
    obtain ⟨b4, D4, z4⟩ := do_test F3.mem.code (D3.rip.trans rfl) At.fc
    obtain ⟨b5, D5⟩ := do_je (by rw [D4.mem]; exact F3.mem.code) (D4.rip.trans rfl) At.ff z4
    have g5 : b5.gprs = b2.gprs := by rw [D5.gprs, D4.gprs, D3.gprs]
    have m5 : b5.mem = b3.mem := by rw [D5.mem, D4.mem]
    have F5 : InFrame (prog lo hi guard) duo 0 [] m0 a m0 b5 :=
      F3.regs_only m5 (by rw [g5, D3.gprs]; exact fun _ _ => rfl) (D5.fs.trans D4.fs)
    have T5 : Reach (contract (prog lo hi guard) duo) a b5 :=
      T2.trans (.more D3.step (.more D4.step (.more D5.step (.here _))))
    have i3 : b3.gprs X64.Reg.rdi = BitVec.ofInt 64 n := by rw [D3.gprs, i2]
    by_cases hz : n = 0
    · have p5 : b5.rip = 0x401020#64 := by
        rw [D5.rip, i3, decide_eq_true ((zero_iff hn).mpr hz)]
        rfl
      obtain ⟨b6, D6⟩ := do_zero F5.mem.code p5 At.f20
      have F6 : InFrame (prog lo hi guard) duo 0 [] m0 a m0 b6 :=
        F5.regs_only D6.mem (by rw [D6.gprs]; exact upd_saved not_saved.2.2) D6.fs
      obtain ⟨b7, T7, L7⟩ := F6.finish hP E (fun r hr => F6.regs r hr (fun h => nomatch h)) (D6.rip.trans rfl) At.f22 At.f23
        (v := some (.int 0)) (fun b hb _ => value_of (a0 := a) (.inl rfl) (by decide) (by rw [D6.gprs, upd_same]; rfl) b hb)
      exact .ret (some (.int 0)) m0 b7 (done0 (.inl rfl) hz) (T5.trans (.more D6.step T7.reach)) L7
    · have p5 : b5.rip = 0x401011#64 := by
        rw [D5.rip, i3, decide_eq_false (fun h => hz ((zero_iff hn).mp h))]
        rfl
      obtain ⟨b6, D6⟩ := do_sub F5.mem.code p5 At.f11
      have F6 : InFrame (prog lo hi guard) duo 0 [] m0 a m0 b6 :=
        F5.regs_only D6.mem (by rw [D6.gprs]; exact upd_saved not_saved.2.1) D6.fs
      have i6 : b6.gprs X64.Reg.rdi = BitVec.ofInt 64 (wrap (n - 1)) := by
        rw [D6.gprs, upd_same, g5, i2, sub_one]
      have s6 : sp b6 = sp a - 24#64 := by
        show b6.gprs X64.Reg.rsp = _
        rw [D6.gprs, upd_other (by decide), g5]
        exact s2
      have T6 : Reach (contract (prog lo hi guard) duo) a b6 := T5.trans (.more D6.step (.here _))
      have h24 : (sp a - 24#64).toNat = (sp a).toNat - 24 := sub_toNat (k := 24) (by omega)
      refine turn_call hP E (to_call (.inl rfl) hz) (at_call 0 (.inl rfl) n) rfl (List.mem_singleton.mpr rfl) T6 F6
        (g := 1) (n := 5) ⟨⟨0x16#64, by rw [D6.rip]; exact At.f15, by rw [D6.rip]; rfl⟩, by rw [s6]; omega,
          by rw [s6]; show _ + 0 + 8 ≤ _; omega, fun _ h => (nomatch h), by rw [s6]; show _ ≤ _ + 32; omega,
          by rw [s6]; show lo + 8 ≤ _ + guard; omega, fun _ => by rw [D6.rip]; show (body 1).inBounds (0x401011#64 + 4#64 + 5#64) 1 = false; decide +kernel⟩
        places rfl (takes (.inr rfl) (fits_wrap _) i6) fun v m' b' K => ?_
      obtain ⟨z, rfl, hz', hax⟩ := back_int (.inr rfl) K
      refine .inr ⟨z, m', hz', rfl, by rw [K.pc, D6.rip]; rfl, hax, ?_, K.frame⟩
      rw [K.words _ (by rw [s6]; show _ + 0 ≤ _; omega) (by show _ ≤ (sp a).toNat + 8 + 0; omega), D6.mem, m5, l3]
  · obtain ⟨b1, D1⟩ := do_addm F.mem.code hpc At.f1a (v := BitVec.ofInt 64 n) (by rw [F.rbp, slot_addr]; exact hslot)
    have F1 : InFrame (prog lo hi guard) duo 0 [] m0 a0 m b1 :=
      F.regs_only D1.mem (by rw [D1.gprs]; exact upd_saved not_saved.2.2) D1.fs
    obtain ⟨b2, T2, L2⟩ := F1.finish hP E (fun r hr => F1.regs r hr (fun h => nomatch h)) (D1.rip.trans rfl) At.f1e At.f1f
      (v := some (.int (wrap (n + z))))
      (fun b hb _ => value_of (a0 := a0) (.inl rfl) (fits_wrap _) (by rw [D1.gprs, upd_same, hax, add_wrap]) b hb)
    refine .ret (some (.int (wrap (n + z)))) m b2 ?_ (.more D1.step T2.reach) L2
    let c : Ir.Choice := ⟨false, [], fun _ => 0⟩
    exact ⟨_, c, .more (tr := []) (.silent (step_add (c := c) n z)) (.here _), step_retf n z⟩

theorem g_goal (hP : (prog lo hi guard).Ok) : FnGoal (contract (prog lo hi guard) duo) W duo calls 1 := by
  refine fn_goal fun args m0 a0 E => ?_
  obtain ⟨n, rfl, hn, hdi⟩ := enter_arg (.inr rfl) E
  have hhi : (sp a0).toNat + 8 ≤ hi := E.high
  have hlo : lo ≤ (sp a0).toNat := E.low
  have hal := E.align
  have hh : hi < 2 ^ 64 := hP.hi
  have hg : 4096 ≤ guard := hP.guard
  have hgl : guard ≤ lo := hP.low
  let R : Ir.State → X64.State → Prop := fun s a => (s = ⟨[one 1 0 0 (env0 n)], m0⟩ ∧ a = a0) ∨
    ∃ z m, (Ir.IT.mk false 64).fits z = true ∧ s = ⟨[one 1 2 2 (env3 n (.int z))], m⟩ ∧ a.rip = 0x401042#64 ∧
      a.gprs X64.Reg.rax = BitVec.ofInt 64 z ∧ InFrame (prog lo hi guard) duo 1 [] m0 a0 m a
  refine ⟨R, ⟨⟨false, [], fun _ => 0⟩, _, start_g n rfl, .inl ⟨rfl, rfl⟩⟩, ?_⟩
  rintro s a (⟨rfl, rfl⟩ | ⟨z, m, hz, rfl, hpc, hax, F⟩)
  · by_cases r8 : lo + 8 ≤ (sp a).toNat
    case neg =>
      have h1 : (sp a - 8#64).toNat = (sp a).toNat - 8 := sub_toNat (k := 8) (by omega)
      obtain ⟨h2, h3⟩ := fault_low hP E.mem (x := sp a - 8#64) (by show _ < lo; omega) (by show lo ≤ _; omega)
      exact .tight a (by show (sp a).toNat - lo < 8; omega) (.here _) (Fault.of (no_push E.mem.code E.pc At.g0 h2) h3)
    obtain ⟨b1, T1, p1, F1, s1, o1⟩ := InFrame.open hP E r8 At.g0 At.g1
    have i1 : b1.gprs X64.Reg.rdi = BitVec.ofInt 64 n := by rw [o1 _ (by decide) (by decide), hdi]
    obtain ⟨b4, D4, z4⟩ := do_test F1.mem.code (p1.trans rfl) At.g4
    obtain ⟨b5, D5⟩ := do_je (by rw [D4.mem]; exact F1.mem.code) (D4.rip.trans rfl) At.g7 z4
    have g5 : b5.gprs = b1.gprs := by rw [D5.gprs, D4.gprs]
    have m5 : b5.mem = b1.mem := by rw [D5.mem, D4.mem]
    have F5 : InFrame (prog lo hi guard) duo 1 [] m0 a m0 b5 := F1.regs_only m5 (by rw [g5]; exact fun _ _ => rfl) (D5.fs.trans D4.fs)
    have T5 : Reach (contract (prog lo hi guard) duo) a b5 := T1.trans (.more D4.step (.more D5.step (.here _)))
    by_cases hz : n = 0
    · have p5 : b5.rip = 0x401044#64 := by
        rw [D5.rip, i1, decide_eq_true ((zero_iff hn).mpr hz)]
        rfl
      obtain ⟨b6, D6⟩ := do_imm F5.mem.code p5 At.g14 (by decide)
      have F6 : InFrame (prog lo hi guard) duo 1 [] m0 a m0 b6 :=
        F5.regs_only D6.mem (by rw [D6.gprs]; exact upd_saved not_saved.2.2) D6.fs
      obtain ⟨b7, T7, L7⟩ := F6.finish hP E (fun r hr => F6.regs r hr (fun h => nomatch h)) (D6.rip.trans rfl) At.g19 At.g1a
        (v := some (.int 1)) (fun b hb _ => value_of (a0 := a) (.inr rfl) (by decide) (by rw [D6.gprs, upd_same]; rfl) b hb)
      exact .ret (some (.int 1)) m0 b7 (done0 (.inr rfl) hz) (T5.trans (.more D6.step T7.reach)) L7
    · have p5 : b5.rip = 0x401039#64 := by
        rw [D5.rip, i1, decide_eq_false (fun h => hz ((zero_iff hn).mp h))]
        rfl
      obtain ⟨b6, D6⟩ := do_sub F5.mem.code p5 At.g9
      have F6 : InFrame (prog lo hi guard) duo 1 [] m0 a m0 b6 :=
        F5.regs_only D6.mem (by rw [D6.gprs]; exact upd_saved not_saved.2.1) D6.fs
      have i6 : b6.gprs X64.Reg.rdi = BitVec.ofInt 64 (wrap (n - 1)) := by
        rw [D6.gprs, upd_same, g5, i1, sub_one]
      have s6 : sp b6 = sp a - 8#64 := by
        show b6.gprs X64.Reg.rsp = _
        rw [D6.gprs, upd_other (by decide), g5]
        exact s1
      have T6 : Reach (contract (prog lo hi guard) duo) a b6 := T5.trans (.more D6.step (.here _))
      have h8 : (sp a - 8#64).toNat = (sp a).toNat - 8 := sub_toNat (k := 8) (by omega)
      refine turn_call hP E (to_call (.inr rfl) hz) (at_call 1 (.inr rfl) n) rfl (List.mem_singleton.mpr rfl) T6 F6
        (g := 0) (n := 5) ⟨⟨0xffffffffffffffbe#64, by rw [D6.rip]; exact At.gd, by rw [D6.rip]; rfl⟩, by rw [s6]; omega,
          by rw [s6]; show _ + 0 + 8 ≤ _; omega, fun _ h => (nomatch h), by rw [s6]; show _ ≤ _ + 16; omega,
          by rw [s6]; show lo + 8 ≤ _ + guard; omega, fun _ => by rw [D6.rip]; show (body 0).inBounds (0x401039#64 + 4#64 + 5#64) 1 = false; decide +kernel⟩
        places rfl (takes (.inl rfl) (fits_wrap _) i6) fun v m' b' K => ?_
      obtain ⟨z, rfl, hz', hax⟩ := back_int (.inl rfl) K
      exact .inr ⟨z, m', hz', rfl, by rw [K.pc, D6.rip]; rfl, hax, K.frame⟩
  · obtain ⟨b2, T2, L2⟩ := F.finish hP E (fun r hr => F.regs r hr (fun h => nomatch h)) hpc At.g12 At.g13
      (v := some (.int z)) (fun b hb _ => value_of (a0 := a0) (.inr rfl) hz hax b hb)
    refine .ret (some (.int z)) m b2 ?_ T2.reach L2
    let c : Ir.Choice := ⟨false, [], fun _ => 0⟩
    exact ⟨_, c, .here _, step_retg n _⟩

theorem duo_meets (h1 : 4096 ≤ guard) (h2 : guard ≤ lo) (h3 : hi < 2 ^ 64)
    (h4 : 0x402000 + guard ≤ lo ∨ hi ≤ 0x401000) :
    ∀ f ∈ [0, 1], Meets (contract (prog lo hi guard) duo) W duo f := by
  have hP := prog_ok h1 h2 h3 h4
  refine close (calls := calls) (fun f hf => ?_) (fun f hf g hg => ?_)
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact f_goal hP
    · cases List.mem_singleton.mp hf; exact g_goal hP
  · rcases List.mem_cons.mp hf with rfl | hf
    · cases List.mem_singleton.mp hg; decide
    · cases List.mem_singleton.mp hf; cases List.mem_singleton.mp hg; decide

end Run

end Leaf.Duo

import Leaf.SlotOnce

set_option autoImplicit false

namespace Leaf.Once

open Ir (World Module Mem Val FnId Env Fixed Choice Region Lay)
open A64Leaf (Code TrapEnv ValRep)
open X64Leaf (CodeLoaded calleeSaved savable decodeAt)
open Leaf.X

def spot (s : BitVec 64) : List Region := spots (s - 8#64) lays [8]

theorem spot_eq (s : BitVec 64) : spot s = [⟨s - 16#64, 8, .slot⟩] := by
  show [(⟨s - 8#64 - 8#64, 8, .slot⟩ : Region)] = _
  rw [show s - 8#64 - 8#64 = s - 16#64 by bv_omega]

theorem rep_ref (x : BitVec 64) : ValRep types 1 (.addr x) x := ⟨rfl, rfl⟩

theorem rep_int {v : Val} {w : BitVec 64} (h : ValRep types 0 v w) :
    ∃ z, v = .int z ∧ (Ir.IT.mk false 64).fits z = true ∧ w = BitVec.ofInt 64 z := by
  cases v with
  | int z => exact ⟨z, rfl, h.1, h.2⟩
  | _ => exact h.elim

theorem int_rep {z : Int} (h : (Ir.IT.mk false 64).fits z = true) : ValRep types 0 (.int z) (BitVec.ofInt 64 z) := ⟨h, rfl⟩

theorem code_size : code.size = 193 := by decide +kernel

section Run

variable {lo hi guard : Nat} {W : World} {args : List Val} {m0 m : Mem} {a0 a : X64.State}

theorem enter_arg (E : Enter (prog lo hi guard) mod 0 args m0 a0) :
    ∃ n, args = [.int n] ∧ (Ir.IT.mk false 64).fits n = true ∧ a0.gprs X64.Reg.rdi = BitVec.ofInt 64 n := by
  obtain ⟨h, b, h1, _, _, _, _, h2⟩ := E.head
  cases h1
  obtain ⟨h5, _, h6⟩ := h2
  match args, h5 with
  | [v], _ =>
    obtain ⟨w, h7, h8⟩ := (held_scalar (T := types) (t := 0) rfl).mp (h6 0 0 v [.reg X64.Reg.rdi] rfl rfl rfl)
    cases h7
    obtain ⟨z, rfl, h9, h10⟩ := rep_int h8
    exact ⟨z, rfl, h9, h10⟩

theorem places (f : FnId) : Places (abi f) := by
  constructor
  · intro q hq
    unfold abi at hq
    dsimp only at hq
    split at hq <;> revert q <;> decide
  · intro q hq off ho
    unfold abi at hq
    dsimp only at hq
    split at hq <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    · subst hq; cases List.mem_singleton.mp ho
    · rcases hq with rfl | rfl <;> cases List.mem_singleton.mp ho

theorem takes {n : Int} {x : BitVec 64} (hn : (Ir.IT.mk false 64).fits n = true) (hx : a.gprs X64.Reg.rdi = x)
    (hd : a.gprs X64.Reg.rsi = BitVec.ofInt 64 n) : Takes mod (abi 1) 1 [.addr x, .int n] a where
  head := by
    refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun k t v p h1 h2 h3 => ?_⟩
    match k with
    | 0 =>
      cases h1; cases h2; cases h3
      exact (held_scalar rfl).mpr ⟨_, rfl, by rw [hx]; exact rep_ref x⟩
    | 1 =>
      cases h1; cases h2; cases h3
      exact (held_scalar rfl).mpr ⟨_, rfl, by rw [hd]; exact int_rep hn⟩
    | k + 2 => cases h1
  typed := by
    refine ⟨_, rfl, rfl, fun i t v h1 h2 => ?_⟩
    match i with
    | 0 => cases h1; cases h2; rfl
    | 1 => cases h1; cases h2; exact hn
    | i + 2 => cases h1

theorem prog_ok (h1 : 4096 ≤ guard) (h2 : guard ≤ lo) (h3 : hi < 2 ^ 64) (h4 : 0x417000 + guard ≤ lo ∨ hi ≤ 0x415fb0) :
    (prog lo hi guard).Ok where
  fits := by
    show (0x415fb0#64).toNat + code.size ≤ 2 ^ 64
    rw [code_size]
    decide
  hi := h3
  guard := h1
  low := h2
  apart := by
    show (0x415fb0#64).toNat + code.size + guard ≤ lo ∨ hi ≤ (0x415fb0#64).toNat
    rw [code_size]
    simp only [BitVec.toNat_ofNat]
    omega
  named := fun _ h => by cases h

theorem once_goal (hP : (prog lo hi guard).Ok) : FnGoal (contract (prog lo hi guard) mod) W mod calls 0 := by
  refine fn_goal fun args m0 a0 E => ?_
  obtain ⟨n, rfl, hn, hdi⟩ := enter_arg E
  have hhi : (sp a0).toNat + 8 ≤ hi := E.high
  have hlo : lo ≤ (sp a0).toNat := E.low
  have hal := E.align
  have hh : hi < 2 ^ 64 := hP.hi
  have hg : 4096 ≤ guard := hP.guard
  have hgl : guard ≤ lo := hP.low
  have h8 : (sp a0 - 8#64).toNat = (sp a0).toNat - 8 := sub_toNat (k := 8) (by omega)
  have h16 : (sp a0 - 16#64).toNat = (sp a0).toNat - 16 := sub_toNat (k := 16) (by omega)
  let x := sp a0 - 16#64
  have hx0 : x.toNat = (sp a0).toNat - 16 := h16
  have hrs : ∀ r ∈ spot (sp a0), r.base = x ∧ r.size = 8 := by
    intro r hr
    rw [spot_eq] at hr
    cases List.mem_singleton.mp hr
    exact ⟨rfl, rfl⟩
  have hx1 : ∀ m : Mem, (∀ r ∈ spot (sp a0), r ∈ m.live ∧ r.kind = .slot) → ∀ w, m.reach x 8 w = none := by
    intro m h w
    obtain ⟨h1, h2⟩ := h ⟨x, 8, .slot⟩ (by rw [spot_eq]; exact List.mem_cons_self)
    exact reach_live (r := ⟨x, 8, .slot⟩) h1 h2 rfl w
  let R : Ir.State → X64.State → Prop := fun s a =>
    (s = ⟨[at' 0 (Duo.env0 n) (spot (sp a0))], m0.open (spot (sp a0))⟩ ∧ a = a0) ∨
    ∃ v m, s = ⟨[at' 3 (env2 n x v) (spot (sp a0))], m⟩ ∧ a.rip = 0x415fc8#64 ∧
      SlotFrame (prog lo hi guard) mod 0 [] (spot (sp a0)) m0 a0 m a
  have hplace := place_free (room := 8) (sv := []) (ls := lays) (os := [8]) E.mem (e := sp a0 - 8#64) (by omega)
    (by show lo + 8 ≤ _ + guard; omega) (by omega) (by show _ ≤ (sp a0).toNat + 8 + 0; omega) (by decide)
  refine ⟨R, ⟨⟨false, _, fun _ => 0⟩, _, start_slots (M := mod) (f := 0) (args := [.int n]) (b := main) rfl (Nat.le_refl _) hplace _ _, .inl ⟨rfl, rfl⟩⟩, ?_⟩
  rintro s a (⟨rfl, rfl⟩ | ⟨v, m, rfl, hpc, F⟩)
  · by_cases r8 : lo + 8 ≤ (sp a).toNat
    case neg =>
      obtain ⟨h2, h3⟩ := fault_low hP E.mem (x := sp a - 8#64) (by show _ < lo; omega) (by show lo ≤ _; omega)
      exact .tight a (by show (sp a).toNat - lo < 16; omega) (.here _) (Fault.of (no_push E.mem.code E.pc At.o0 h2) h3)
    obtain ⟨b1, T1, p1, F1, s1, o1⟩ := InFrame.open hP E r8 At.o0 At.o1
    obtain ⟨b2, D2⟩ := do_sub F1.mem.code (p1.trans rfl) At.o4
    have F2 : InFrame (prog lo hi guard) mod 0 [] m0 a m0 b2 :=
      F1.regs_only D2.mem (by rw [D2.gprs]; exact upd_saved Duo.not_saved.1) D2.fs
    have s2 : sp b2 = sp a - 24#64 := by
      show b2.gprs X64.Reg.rsp = _
      rw [D2.gprs, upd_same]
      show sp b1 - 16#64 = _
      rw [s1, Duo.down]
    have i2 : b2.gprs X64.Reg.rdi = BitVec.ofInt 64 n := by
      rw [D2.gprs, upd_other (by decide), o1 _ (by decide) (by decide), hdi]
    have T2 : Reach (contract (prog lo hi guard) mod) a b2 := T1.trans (.more D2.step (.here _))
    have hx : b2.gprs X64.Reg.rbp + 0xfffffffffffffff8#64 = x := by rw [F2.rbp, Duo.slot_addr]
    by_cases r16 : lo + 16 ≤ (sp a).toNat
    case neg =>
      obtain ⟨h2, h3⟩ := fault_low hP F2.mem (x := x) (by show _ < lo; omega) (by show lo ≤ _; omega)
      have h4 := no_store F2.mem.code (D2.rip.trans rfl) At.o8 (by rw [hx]; exact h2)
      rw [hx] at h4
      exact .tight b2 (by show (sp a).toNat - lo < 16; omega) T2 (Fault.of h4 h3)
    obtain ⟨S2, _⟩ := SlotFrame.open (room := 8) (ls := lays) (os := [8]) hP F2 hhi hal (by show lo + 8 + 8 ≤ _; omega) (by decide)
    obtain ⟨b3, D3⟩ := do_store F2.mem.code (D2.rip.trans rfl) At.o8
      (by rw [hx]; exact X64Leaf.mapped_iff.mpr (F2.mem.mapped (by show lo ≤ _; omega) (by show _ ≤ hi; omega) hh))
    rw [hx, i2] at D3
    have hreach := hx1 (m0.open (spot (sp a))) (fun r hr => ⟨(S2.slots.held r hr).1, (S2.slots.held r hr).2.1⟩)
    have M2 := S2.mem_at hP hhi (t := lo) (by show lo ≤ (sp a).toNat + 8 + 0; omega) fun r hr => by
      rw [(hrs r hr).1]; omega
    obtain ⟨hl, hw⟩ := store_wrote (T := types) (t := 0) (mw := X64Leaf.mwOf .q) M2 (int_rep hn) rfl rfl rfl (hreach true)
    rw [← X64Leaf.storeRaw_eq, ← D3.mem] at hw
    have S3 := S2.wrote hP hhi (by show lo + 8 ≤ _; omega) (fun _ h => nomatch h) (hreach true) (Nat.le_of_eq hl) hw
      (by rw [D3.gprs]; exact fun _ _ => rfl) D3.fs
    obtain ⟨b4, D4⟩ := do_mov S3.slots.shut.code (D3.rip.trans rfl) At.oc
    have S4 := S3.regs_only D4.mem (by rw [D4.gprs]; exact upd_saved (by decide)) D4.fs
    obtain ⟨b5, D5⟩ := do_lea S4.slots.shut.code (D4.rip.trans rfl) At.of
    have S5 := S4.regs_only D5.mem (by rw [D5.gprs]; exact upd_saved (by decide)) D5.fs
    have s5 : sp b5 = sp a - 24#64 := by
      show b5.gprs X64.Reg.rsp = _
      rw [D5.gprs, upd_other (by decide), D4.gprs, upd_other (by decide), D3.gprs]
      exact s2
    have d5 : b5.gprs X64.Reg.rdi = x := by
      rw [D5.gprs, upd_same, D4.gprs, upd_other (by decide), D3.gprs, hx]
    have i5 : b5.gprs X64.Reg.rsi = BitVec.ofInt 64 n := by
      rw [D5.gprs, upd_other (by decide), D4.gprs, upd_same, D3.gprs, i2]
    have T5 : Reach (contract (prog lo hi guard) mod) a b5 :=
      T2.trans (.more D3.step (.more D4.step (.more D5.step (.here _))))
    have h24 : (sp a - 24#64).toNat = (sp a).toNat - 24 := sub_toNat (k := 24) (by omega)
    have r5 : b5.rip = 0x415fc3#64 := D5.rip.trans rfl
    let c : Choice := ⟨false, [], fun _ => 0⟩
    have g1 := step_slot (F := W.toFixed) (c := c) (m := m0.open (spot (sp a))) n ⟨x, 8, .slot⟩
    rw [← spot_eq] at g1
    have g2 := step_store (F := W.toFixed) (c := c) (rs := spot (sp a)) n (hreach true)
    refine turn_slots hP E (.more (tr := []) (.silent g1) (.more (tr := []) (.silent g2) (.here _))) (at_call n hn x) rfl
      (List.mem_singleton.mpr rfl) T5 S5
      (n := 5) ⟨⟨0x58#64, by rw [r5]; exact At.o13, by rw [r5]; rfl⟩, by rw [s5]; omega,
        by rw [s5]; show _ + 0 + 8 ≤ _; omega, fun _ h => (nomatch h), by rw [s5]; show _ ≤ _ + 32; omega,
        by rw [s5]; show lo + 8 ≤ _ + guard; omega, fun h => nomatch h⟩
      (fun r hr => by rw [(hrs r hr).1, s5]; show _ + 0 ≤ _; omega) (places 1) rfl (takes hn d5 i5) fun v m' b' K => ?_
    exact .inr ⟨v.getD (.int 0), m', rfl, by rw [K.pc, r5]; rfl, K.frame⟩
  · have hreach := hx1 m (fun r hr => ⟨(F.slots.held r hr).1, (F.slots.held r hr).2.1⟩)
    have r16 : lo ≤ x.toNat := (F.slots.inside ⟨x, 8, .slot⟩ (by rw [spot_eq]; exact List.mem_cons_self)).1
    have M1 := F.mem_at hP hhi (t := lo) (by show lo ≤ (sp a0).toNat + 8 + 0; omega) fun r hr => by
      rw [(hrs r hr).1]; exact r16
    obtain ⟨w, fill, hw, hv⟩ := load_held (T := types) (t := 0) (mw := X64Leaf.mwOf .q) (signed := false) (lwd := .x) M1 rfl rfl rfl
      (by decide) ⟨rfl, rfl⟩ (hreach false)
    rw [← X64Leaf.load_eq_read] at hw
    obtain ⟨b1, D1⟩ := do_load F.slots.shut.code hpc At.o18 (v := w) (by rw [F.shut.rbp, Duo.slot_addr]; exact hw)
    have F1 := F.regs_only D1.mem (by rw [D1.gprs]; exact upd_saved (by decide)) D1.fs
    obtain ⟨b2, D2⟩ := do_mov F1.slots.shut.code (D1.rip.trans rfl) At.o1c
    have F2 := F1.regs_only D2.mem (by rw [D2.gprs]; exact upd_saved (by decide)) D2.fs
    have hax : b2.gprs X64.Reg.rax = w := by rw [D2.gprs, upd_same, D1.gprs, upd_same]
    obtain ⟨b3, T3, L3⟩ := F2.finish hP E (fun r hr => F2.shut.regs r hr (fun h => nomatch h)) (D2.rip.trans rfl) At.o1f At.o20
      (v := some (types.load 0 (m.raw x fill)))
      (fun b hb _ => ⟨_, rfl, (held_scalar rfl).mpr ⟨w, by rw [hb _ (by decide) (by decide), hax], hv⟩⟩)
    refine .ret _ _ b3 ?_ (.more D1.step (.more D2.step T3.reach)) L3
    let c : Choice := ⟨false, [], fill⟩
    exact ⟨_, c, .more (tr := []) (.silent (step_load (c := c) n v (hreach false))) (.here _), step_ret _ _⟩

theorem once_meets (h1 : 4096 ≤ guard) (h2 : guard ≤ lo) (h3 : hi < 2 ^ 64) (h4 : 0x417000 + guard ≤ lo ∨ hi ≤ 0x415fb0)
    (h : Meets (contract (prog lo hi guard) mod) W mod 1) : Meets (contract (prog lo hi guard) mod) W mod 0 := by
  refine close (calls := calls) (fs := [0, 1]) (fun f hf => ?_) (fun f _ g hg => ?_) 0 (by decide)
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact once_goal (prog_ok h1 h2 h3 h4)
    · cases List.mem_singleton.mp hf; exact .of_meets h
  · cases List.mem_singleton.mp hg; decide

end Run

end Leaf.Once

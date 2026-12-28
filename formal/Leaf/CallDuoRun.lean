import Leaf.CallDuo
import Leaf.SlotBumpRun
import Leaf.CloseDuoStart

set_option autoImplicit false

namespace Leaf.Duo2

open Ir (World Module Mem Val FnId Env Fixed Choice Region Lay)
open A64Leaf (Code TrapEnv ValRep)
open X64Leaf (CodeLoaded calleeSaved savable decodeAt)
open Leaf.X
open Leaf.Once (types rep_int int_rep rep_ref rep_ptr do_load do_lea do_xor spot spot_eq reach_live save reuse mix mix_word mix_fits)

section Open

variable {P : Prog X64.Reg} {M : Module} {f : FnId} {args : List Val} {m0 : Mem} {a0 : X64.State}

theorem open_mem {n k : Nat} (hP : P.Ok) (E : Enter P M f args m0 a0) (hr : P.lo + 8 ≤ (sp a0).toNat)
    (h1 : decodeAt P.code (P.body f).base = some (.mem (.push (.reg X64.Reg.rbp)), n))
    (h2 : decodeAt P.code ((P.body f).base + BitVec.ofNat 64 n) = some (.alu (.mov .q (.reg X64.Reg.rbp) (.reg X64.Reg.rsp)), k)) :
    ∃ b, Reach (contract P M) a0 b ∧ b.rip = (P.body f).base + BitVec.ofNat 64 n + BitVec.ofNat 64 k ∧
      InFrame P M f [] m0 a0 m0 b ∧ sp b = sp a0 - 8#64 ∧ (∀ r, r ≠ X64.Reg.rsp → r ≠ X64.Reg.rbp → b.gprs r = a0.gprs r) ∧
      b.mem = X64.storeRaw a0.mem .q (sp a0 - 8#64) (a0.gprs X64.Reg.rbp) := by
  obtain ⟨b, T, p, F, s, o⟩ := InFrame.open hP E hr h1 h2
  have hh := hP.hi
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  have hhi := E.high
  have h8 : (sp a0 - 8#64).toNat = (sp a0).toNat - 8 := sub_toNat (k := 8) (by omega)
  obtain ⟨b1, D1⟩ := do_push E.mem.code E.pc h1 (X64Leaf.mapped_iff.mpr (E.mem.mapped (by omega) (by omega) hh))
  have hm1 : MemOk P (P.top f (sp a0).toNat) m0 b1.mem := by
    rw [D1.mem]; exact E.mem.store hP hhi (by omega) (by omega)
  obtain ⟨b2, D2⟩ := do_mov hm1.code D1.rip h2
  have hbp : b2.gprs X64.Reg.rbp = sp a0 - 8#64 := by rw [D2.gprs, D1.gprs]; rfl
  have ho : ∀ r, r ≠ X64.Reg.rsp → r ≠ X64.Reg.rbp → b2.gprs r = a0.gprs r := by
    intro r hr1 hr2
    rw [D2.gprs, upd_other hr2, D1.gprs, upd_other hr1]
  have hm : b2.mem = X64.storeRaw a0.mem .q (sp a0 - 8#64) (a0.gprs X64.Reg.rbp) := by rw [D2.mem, D1.mem]
  refine ⟨b2, .more D1.step (.more D2.step (.here _)), D2.rip, ?_, by show b2.gprs X64.Reg.rsp = _; rw [D2.gprs, D1.gprs]; rfl, ho, hm⟩
  refine ⟨hbp, ?_, ?_, (fun _ h => nomatch h), fun r hr _ => ?_, ?_, fun r hr => .inl hr, fun r hr _ => hr, ?_, ?_, D2.fs.trans D1.fs, rfl⟩
  · rw [hm]; exact load64_same _ _ _
  · rw [hm]; exact load64_other (.inr (by omega)) (by omega) (by omega)
  · exact ho r (saved_not r hr).1 (saved_not r hr).2
  · rw [D2.mem]; exact hm1
  · intro x b hb _
    rw [hm]; exact store_some _ _ _ _ ⟨b, hb⟩
  · intro x b hb h3 _ _
    rw [hm, store_other _ _ _ _ fun j hj e => h3 ⟨?_, ?_⟩]
    · exact hb
    · rw [e, off_add (by omega) hj]; omega
    · rw [e, off_add (by omega) hj]; omega

end Open

theorem code_size : code.size = 925 := by decide +kernel

theorem back_high : (body 1).inBounds (0x4154e9#64 + BitVec.ofNat 64 5) 1 = false := by decide +kernel

theorem back_low : (body 0).inBounds (0x415838#64 + BitVec.ofNat 64 5) 1 = false := by decide +kernel

section Run

variable {lo hi guard : Nat} {W : World} {args : List Val} {m0 m : Mem} {a0 a : X64.State}

theorem enter_high (E : Enter (prog lo hi guard) mod 0 args m0 a0) :
    ∃ p n, args = [.addr p, .int n] ∧ (Ir.IT.mk false 64).fits n = true ∧ a0.gprs X64.Reg.rdi = p ∧
      a0.gprs X64.Reg.rsi = BitVec.ofInt 64 n := by
  obtain ⟨h, b, h1, _, _, _, _, h2⟩ := E.head
  cases h1
  obtain ⟨h5, _, h6⟩ := h2
  match args, h5 with
  | [v, u], _ =>
    obtain ⟨w, h7, h8⟩ := (held_scalar (T := types) (t := 1) rfl).mp (h6 0 1 v [.reg X64.Reg.rdi] rfl rfl rfl)
    obtain ⟨x, h9, h10⟩ := (held_scalar (T := types) (t := 0) rfl).mp (h6 1 0 u [.reg X64.Reg.rsi] rfl rfl rfl)
    cases h7
    cases h9
    obtain ⟨z, rfl, h11, h12⟩ := rep_int h10
    rw [rep_ptr h8]
    exact ⟨_, z, rfl, h11, rfl, h12⟩

theorem enter_low (E : Enter (prog lo hi guard) mod 1 args m0 a0) :
    ∃ v0 n v2 v3 v4 v5 k, args = [v0, .int n, v2, v3, v4, v5, .int k] ∧ (Ir.IT.mk false 64).fits n = true ∧
      (Ir.IT.mk false 64).fits k = true ∧ a0.gprs X64.Reg.rsi = BitVec.ofInt 64 n ∧
      X64.load64 a0.mem (sp a0 + 8#64) = some (BitVec.ofInt 64 k) := by
  obtain ⟨h, b, h1, _, _, _, _, h2⟩ := E.head
  cases h1
  obtain ⟨h5, _, h6⟩ := h2
  match args, h5 with
  | [v0, v1, v2, v3, v4, v5, v6], _ =>
    obtain ⟨x, h9, h10⟩ := (held_scalar (T := types) (t := 0) rfl).mp (h6 1 0 v1 [.reg X64.Reg.rsi] rfl rfl rfl)
    obtain ⟨w, h7, h8⟩ := (held_scalar (T := types) (t := 0) rfl).mp (h6 6 0 v6 [.mem 0] rfl rfl rfl)
    cases h9
    obtain ⟨n, rfl, h11, h12⟩ := rep_int h10
    obtain ⟨k, rfl, h13, rfl⟩ := rep_int h8
    exact ⟨_, n, _, _, _, _, k, rfl, h11, h13, h12, h7⟩

theorem places (f : FnId) : Places (abi f) := by
  constructor
  · intro q hq
    unfold abi at hq
    dsimp only at hq
    split at hq <;> revert q <;> decide
  · intro q hq off ho
    unfold abi at hq ⊢
    dsimp only at hq ⊢
    split at hq <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    · rcases hq with rfl | rfl <;> cases List.mem_singleton.mp ho
    · rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases List.mem_singleton.mp ho
      rename_i h
      rw [ite_eq_right h]
      decide

theorem takes_high {n : Int} {x : BitVec 64} (hn : (Ir.IT.mk false 64).fits n = true) (hx : a.gprs X64.Reg.rdi = x)
    (hd : a.gprs X64.Reg.rsi = BitVec.ofInt 64 n) : Takes mod (abi 0) 0 [.addr x, .int n] a where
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

theorem takes_low {n k : Int} {x : BitVec 64} (hn : (Ir.IT.mk false 64).fits n = true) (hk : (Ir.IT.mk false 64).fits k = true)
    (h0 : a.gprs X64.Reg.rdi = x) (h1 : a.gprs X64.Reg.rsi = BitVec.ofInt 64 n) (h2 : a.gprs X64.Reg.rdx = 0#64)
    (h3 : a.gprs X64.Reg.rcx = 0#64) (h4 : a.gprs X64.Reg.r8 = 0#64) (h5 : a.gprs X64.Reg.r9 = 0#64)
    (h6 : X64.load64 a.mem (sp a) = some (BitVec.ofInt 64 k)) : Takes mod (abi 1) 1 (down x n k) a where
  head := by
    refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun j t v p e1 e2 e3 => ?_⟩
    have hz : ValRep types 0 (.int 0) 0#64 := int_rep (z := 0) (by decide)
    match j with
    | 0 => cases e1; cases e2; cases e3; exact (held_scalar rfl).mpr ⟨_, rfl, by rw [h0]; exact rep_ref x⟩
    | 1 => cases e1; cases e2; cases e3; exact (held_scalar rfl).mpr ⟨_, rfl, by rw [h1]; exact int_rep hn⟩
    | 2 => cases e1; cases e2; cases e3; exact (held_scalar rfl).mpr ⟨_, rfl, by rw [h2]; exact hz⟩
    | 3 => cases e1; cases e2; cases e3; exact (held_scalar rfl).mpr ⟨_, rfl, by rw [h3]; exact hz⟩
    | 4 => cases e1; cases e2; cases e3; exact (held_scalar rfl).mpr ⟨_, rfl, by rw [h4]; exact hz⟩
    | 5 => cases e1; cases e2; cases e3; exact (held_scalar rfl).mpr ⟨_, rfl, by rw [h5]; exact hz⟩
    | 6 =>
      cases e1; cases e2; cases e3
      refine (held_scalar rfl).mpr ⟨_, ?_, int_rep hk⟩
      show X64.load64 a.mem (sp a + 0#64) = _
      rw [BitVec.add_zero, h6]
    | j + 7 => cases e1
  typed := by
    refine ⟨_, rfl, rfl, fun i t v e1 e2 => ?_⟩
    match i with
    | 0 => cases e1; cases e2; rfl
    | 1 => cases e1; cases e2; exact hn
    | 2 | 3 | 4 | 5 => cases e1; cases e2; rfl
    | 6 => cases e1; cases e2; exact hk
    | i + 7 => cases e1

theorem value_int {v : Option Val} {g : FnId} {b : X64.State} (hg : g = 0 ∨ g = 1)
    (h : ∃ h, mod.head? g = some h ∧ match h.ret, v with
      | none, none => True
      | some t, some v => Held (fun r => some (b.gprs r)) mod.tab.types t v ((prog lo hi guard).abi g).ret
      | _, _ => False) :
    ∃ z, v = some (.int z) ∧ (Ir.IT.mk false 64).fits z = true ∧ b.gprs X64.Reg.rax = BitVec.ofInt 64 z := by
  obtain ⟨h, h1, h2⟩ := h
  have h3 : h.ret = some 0 := by rcases hg with rfl | rfl <;> cases h1 <;> rfl
  rw [h3] at h2
  cases v with
  | none => exact h2.elim
  | some v =>
    obtain ⟨w, h5, h6⟩ := (held_scalar (T := types) (t := 0) (read := fun r => some (b.gprs r)) (p := X64.Reg.rax) rfl).mp h2
    cases h5
    obtain ⟨z, rfl, h7, h8⟩ := rep_int h6
    exact ⟨z, rfl, h7, h8⟩

theorem prog_ok (h1 : 4096 ≤ guard) (h2 : guard ≤ lo) (h3 : hi < 2 ^ 64) (h4 : 0x416000 + guard ≤ lo ∨ hi ≤ 0x4154b0) :
    (prog lo hi guard).Ok where
  fits := by
    show (0x4154b0#64).toNat + code.size ≤ 2 ^ 64
    rw [code_size]
    decide
  hi := h3
  guard := h1
  low := h2
  apart := by
    show (0x4154b0#64).toNat + code.size + guard ≤ lo ∨ hi ≤ (0x4154b0#64).toNat
    rw [code_size]
    simp only [BitVec.toNat_ofNat]
    omega
  named := fun _ h => by cases h

def envH (p : BitVec 64) (n : Int) : Env := Ir.bind [(0, 1), (1, 0)] [.addr p, .int n] ∅

theorem start_high {c : Choice} (p : BitVec 64) (n : Int) (hs : c.slots = []) :
    Ir.start mod c 0 [.addr p, .int n] m = some ⟨[hi' 0 0 (envH p n)], m⟩ := by
  unfold Ir.start Ir.enter
  rw [show mod.block? 0 0 = some isZero from rfl]
  dsimp only
  rw [show Ir.slotLays mod.tab.types isZero = [] from rfl, hs]
  rfl

theorem to_branch {e : Env} {n : Int} (h : e.val 1 = .int n) (c : Choice) :
    Ir.Runs W mod ⟨[hi' 0 0 e], m⟩ [] ⟨[hi' (if (n == 0) = true then 1 else 2) 0 (e.insert 2 (.bool (n == 0)))], m⟩ :=
  .more (tr := []) (.silent (high_eq (F := W.toFixed) (c := c) h))
    (.more (tr := []) (.silent (high_cbr (F := W.toFixed) (c := c) _)) (.here _))

theorem read_word {t : Nat} {g : X64.MemFn} (h : MemOk (prog lo hi guard) t m g) {p : BitVec 64} (hr : m.reach p 8 false = none) :
    ∃ z fill, X64.load64 g p = some (BitVec.ofInt 64 z) ∧ (Ir.IT.mk false 64).fits z = true ∧ types.load 0 (m.raw p fill) = .int z := by
  obtain ⟨w, fill, hw, hv⟩ := load_held (T := types) (t := 0) (mw := X64Leaf.mwOf .q) (signed := false) (lwd := .x) h rfl rfl rfl
    (by decide) ⟨rfl, rfl⟩ hr
  rw [← X64Leaf.load_eq_read] at hw
  obtain ⟨z, h1, h2, h3⟩ := rep_int hv
  exact ⟨z, fill, by rw [← h3]; exact hw, h2, h1⟩

theorem less_one (n : Int) : BitVec.ofInt 64 n + 0xffffffffffffffff#64 = BitVec.ofInt 64 (Duo.wrap (n - 1)) := by
  rw [← Duo.sub_one]
  bv_omega

theorem high_args (hP : (prog lo hi guard).Ok) {b7 : X64.State} {p : BitVec 64} {n z : Int} (hlo : lo ≤ (sp a0).toNat)
    (hhi : (sp a0).toNat + 8 ≤ hi) (G7 : InFrame (prog lo hi guard) mod 0 [(X64.Reg.rbx, 8)] m0 a0 m b7) (p7 : b7.rip = 0x4154c7#64)
    (x7 : b7.gprs X64.Reg.rbx = BitVec.ofInt 64 n) (q7 : b7.gprs X64.Reg.r9 = p) (s7 : b7.gprs X64.Reg.rsp = sp a0 - 24#64)
    (hw : X64.load64 b7.mem p = some (BitVec.ofInt 64 z)) :
    ((sp a0).toNat - lo < 40 ∧ ∃ b, Reach (contract (prog lo hi guard) mod) b7 b ∧ Fault (prog lo hi guard) b) ∨
      (lo + 40 ≤ (sp a0).toNat ∧ ∃ b, Reach (contract (prog lo hi guard) mod) b7 b ∧
        InFrame (prog lo hi guard) mod 0 [(X64.Reg.rbx, 8)] m0 a0 m b ∧ b.rip = 0x4154e9#64 ∧ sp b = sp a0 - 40#64 ∧
        X64.load64 b.mem (sp b) = some (BitVec.ofInt 64 z) ∧ b.gprs X64.Reg.rdi = p ∧
        b.gprs X64.Reg.rsi = BitVec.ofInt 64 (Duo.wrap (n - 1)) ∧ b.gprs X64.Reg.rbx = BitVec.ofInt 64 n ∧
        b.gprs X64.Reg.rdx = 0#64 ∧ b.gprs X64.Reg.rcx = 0#64 ∧ b.gprs X64.Reg.r8 = 0#64 ∧ b.gprs X64.Reg.r9 = 0#64) := by
  have hh : hi < 2 ^ 64 := hP.hi
  have hg : 4096 ≤ guard := hP.guard
  have hgl : guard ≤ lo := hP.low
  have h40 : (sp a0 - 40#64).toNat = (sp a0).toNat - 40 := sub_toNat (k := 40) (by omega)
  obtain ⟨b8, D8⟩ := do_load G7.mem.code p7 At.h17 (by rw [q7, BitVec.add_zero]; exact hw)
  have G8 := G7.regs_only D8.mem (by rw [D8.gprs]; exact upd_saved (by decide)) D8.fs
  obtain ⟨b9, D9⟩ := do_lea G8.mem.code (D8.rip.trans rfl) At.h1a
  have G9 := G8.regs_only D9.mem (by rw [D9.gprs]; exact upd_saved (by decide)) D9.fs
  obtain ⟨b10, D10⟩ := do_sub G9.mem.code (D9.rip.trans rfl) At.h1e
  have G10 := G9.regs_only D10.mem (by rw [D10.gprs]; exact upd_saved (by decide)) D10.fs
  obtain ⟨b11, D11⟩ := do_mov G10.mem.code (D10.rip.trans rfl) At.h22
  have G11 := G10.regs_only D11.mem (by rw [D11.gprs]; exact upd_saved (by decide)) D11.fs
  have g11 : b11.gprs = upd (upd (upd (upd b7.gprs X64.Reg.rsi (BitVec.ofInt 64 z)) X64.Reg.rdi
      (b7.gprs X64.Reg.rbx + 0xffffffffffffffff#64)) X64.Reg.rsp (b7.gprs X64.Reg.rsp - 16#64)) X64.Reg.r11 (BitVec.ofInt 64 z) := by
    rw [D11.gprs, D10.gprs, D9.gprs, D8.gprs]; rfl
  have s11 : b11.gprs X64.Reg.rsp + 0#64 = sp a0 - 40#64 := by
    rw [g11]
    show b7.gprs X64.Reg.rsp - 16#64 + 0#64 = _
    rw [s7]
    bv_omega
  have T11 : Reach (contract (prog lo hi guard) mod) b7 b11 :=
    .more D8.step (.more D9.step (.more D10.step (.more D11.step (.here _))))
  by_cases r40 : lo + 40 ≤ (sp a0).toNat
  case neg =>
    obtain ⟨h2, h3⟩ := fault_low hP G11.mem (x := sp a0 - 40#64) (by show _ < lo; omega) (by show lo ≤ _; omega)
    have h4 := no_store G11.mem.code (D11.rip.trans rfl) At.h25 (by rw [s11]; exact h2)
    rw [s11] at h4
    exact .inl ⟨by omega, b11, T11, Fault.of h4 h3⟩
  obtain ⟨b12, D12⟩ := do_store G11.mem.code (D11.rip.trans rfl) At.h25
    (by rw [s11]; exact X64Leaf.mapped_iff.mpr (G11.mem.mapped (by show lo ≤ _; omega) (by show _ ≤ hi; omega) hh))
  rw [s11, show b11.gprs X64.Reg.r11 = BitVec.ofInt 64 z by rw [g11]; rfl] at D12
  have G12 := G11.store hP hhi (by show lo ≤ (sp a0 - 40#64).toNat; omega) (by omega)
    (fun q hq => by cases List.mem_singleton.mp hq; show _ + 16 + 8 ≤ _; omega) D12.mem
    (by rw [D12.gprs]; exact fun _ _ => rfl) D12.fs
  obtain ⟨b13, D13⟩ := do_mov G12.mem.code (D12.rip.trans rfl) At.h29
  have G13 := G12.regs_only D13.mem (by rw [D13.gprs]; exact upd_saved (by decide)) D13.fs
  obtain ⟨b14, D14⟩ := do_mov G13.mem.code (D13.rip.trans rfl) At.h2c
  have G14 := G13.regs_only D14.mem (by rw [D14.gprs]; exact upd_saved (by decide)) D14.fs
  obtain ⟨b15, D15⟩ := do_zero G14.mem.code (D14.rip.trans rfl) At.h2f
  have G15 := G14.regs_only D15.mem (by rw [D15.gprs]; exact upd_saved (by decide)) D15.fs
  obtain ⟨b16, D16⟩ := do_zero G15.mem.code (D15.rip.trans rfl) At.h32
  have G16 := G15.regs_only D16.mem (by rw [D16.gprs]; exact upd_saved (by decide)) D16.fs
  obtain ⟨b17, D17⟩ := do_zero G16.mem.code (D16.rip.trans rfl) At.h34
  have G17 := G16.regs_only D17.mem (by rw [D17.gprs]; exact upd_saved (by decide)) D17.fs
  obtain ⟨b18, D18⟩ := do_zero G17.mem.code (D17.rip.trans rfl) At.h36
  have G18 := G17.regs_only D18.mem (by rw [D18.gprs]; exact upd_saved (by decide)) D18.fs
  have g18 : b18.gprs = upd (upd (upd (upd (upd (upd b11.gprs X64.Reg.rsi (b11.gprs X64.Reg.rdi)) X64.Reg.rdi (b11.gprs X64.Reg.r9))
      X64.Reg.r8 0#64) X64.Reg.rcx 0#64) X64.Reg.rdx 0#64) X64.Reg.r9 0#64 := by
    rw [D18.gprs, D17.gprs, D16.gprs, D15.gprs, D14.gprs, D13.gprs, D12.gprs]; rfl
  have s18 : sp b18 = sp a0 - 40#64 := by
    show b18.gprs X64.Reg.rsp = _
    rw [g18]
    show b11.gprs X64.Reg.rsp = _
    rw [← s11, BitVec.add_zero]
  have w18 : X64.load64 b18.mem (sp b18) = some (BitVec.ofInt 64 z) := by
    rw [s18, D18.mem, D17.mem, D16.mem, D15.mem, D14.mem, D13.mem, D12.mem]
    exact load64_same _ _ _
  have d18 : b18.gprs X64.Reg.rdi = p := by
    rw [g18]
    show b11.gprs X64.Reg.r9 = _
    rw [g11]
    exact q7
  have i18 : b18.gprs X64.Reg.rsi = BitVec.ofInt 64 (Duo.wrap (n - 1)) := by
    rw [g18]
    show b11.gprs X64.Reg.rdi = _
    rw [g11]
    show b7.gprs X64.Reg.rbx + 0xffffffffffffffff#64 = _
    rw [x7, less_one]
  have x18 : b18.gprs X64.Reg.rbx = BitVec.ofInt 64 n := by
    rw [g18]
    show b11.gprs X64.Reg.rbx = _
    rw [g11]
    exact x7
  have y18 : b18.gprs X64.Reg.r9 = 0#64 := by rw [g18, upd_same]
  have y17 : b18.gprs X64.Reg.rdx = 0#64 := by rw [g18, upd_other (by decide), upd_same]
  have y16 : b18.gprs X64.Reg.rcx = 0#64 := by rw [g18, upd_other (by decide), upd_other (by decide), upd_same]
  have y15 : b18.gprs X64.Reg.r8 = 0#64 := by
    rw [g18, upd_other (by decide), upd_other (by decide), upd_other (by decide), upd_same]
  have T18 : Reach (contract (prog lo hi guard) mod) b7 b18 :=
    T11.trans (.more D12.step (.more D13.step (.more D14.step (.more D15.step (.more D16.step (.more D17.step
      (.more D18.step (.here _))))))))
  have r18 : b18.rip = 0x4154e9#64 := D18.rip.trans rfl
  exact .inr ⟨by omega, b18, T18, G18, r18, s18, w18, d18, i18, x18, y17, y16, y15, y18⟩

theorem high_site {b : X64.State} (hg : 4096 ≤ guard) (hgl : guard ≤ lo) (hal : (sp a0).toNat % 16 = 8) (r40 : lo + 40 ≤ (sp a0).toNat)
    (r : b.rip = 0x4154e9#64) (s : sp b = sp a0 - 40#64) : Site (prog lo hi guard) 0 1 [(X64.Reg.rbx, 8)] a0 b 5 := by
  have h40 : (sp a0 - 40#64).toNat = (sp a0).toNat - 40 := sub_toNat (k := 40) (by omega)
  refine ⟨⟨0x332#64, by rw [r]; exact At.h39, by rw [r]; rfl⟩, by rw [s]; omega, ?_, fun q hq => ?_, ?_, ?_, fun _ => by rw [r]; exact back_high⟩
  · rw [s]; show _ + 8 + 8 ≤ _; omega
  · cases List.mem_singleton.mp hq; rw [s]; show _ + 8 + 8 + 8 ≤ _; omega
  · rw [s]; show _ ≤ _ + 48; omega
  · rw [s]; show lo + 8 ≤ _ + guard; omega

theorem high_goal (hP : (prog lo hi guard).Ok) : FnGoal (contract (prog lo hi guard) mod) W mod calls 0 := by
  refine fn_goal fun args m0 a0 E => ?_
  obtain ⟨p, n, rfl, hn, hdi, hsi⟩ := enter_high E
  have hhi : (sp a0).toNat + 8 ≤ hi := E.high
  have hlo : lo ≤ (sp a0).toNat := E.low
  have hal := E.align
  have hh : hi < 2 ^ 64 := hP.hi
  have hg : 4096 ≤ guard := hP.guard
  have hgl : guard ≤ lo := hP.low
  have h8 : (sp a0 - 8#64).toNat = (sp a0).toNat - 8 := sub_toNat (k := 8) (by omega)
  have h16 : (sp a0 - 16#64).toNat = (sp a0).toNat - 16 := sub_toNat (k := 16) (by omega)
  have h40 : (sp a0 - 40#64).toNat = (sp a0).toNat - 40 := sub_toNat (k := 40) (by omega)
  have hsv : X64.Reg.rbp ∉ [(X64.Reg.rbx, 8)].map Prod.fst := by decide
  let c0 : Choice := ⟨false, [], fun _ => 0⟩
  have e0n : (envH p n).val 1 = .int n := by simp [envH, Ir.bind, Ir.Env.val]
  have e0p : (envH p n).val 0 = .addr p := by simp [envH, Ir.bind, Ir.Env.val, Std.TreeMap.getD_insert]
  let e1 : Env := (envH p n).insert 2 (.bool (n == 0))
  have e1p : e1.val 0 = .addr p := by rw [Once.old_val _ (by decide), e0p]
  have e1n : e1.val 1 = .int n := by rw [Once.old_val _ (by decide), e0n]
  have restore : ∀ (m : Mem) (a b : X64.State), InFrame (prog lo hi guard) mod 0 [(X64.Reg.rbx, 8)] m0 a0 m a →
      b.gprs = upd a.gprs X64.Reg.rbx (a0.gprs X64.Reg.rbx) → b.mem = a.mem → b.fs = a.fs →
      InFrame (prog lo hi guard) mod 0 [(X64.Reg.rbx, 8)] m0 a0 m b ∧ ∀ r ∈ savable, b.gprs r = a0.gprs r := by
    intro m a b F hr hm hfs
    have hb : ∀ r, r ≠ X64.Reg.rbx → b.gprs r = a.gprs r := fun r h => by rw [hr, upd_other h]
    refine ⟨reuse F hm hsv (fun r _ h => hb r fun h1 => h (by rw [h1]; exact List.mem_cons_self)) hfs, fun r h => ?_⟩
    by_cases h1 : r = X64.Reg.rbx
    · rw [h1, hr, upd_same]
    · rw [hb r h1]
      exact F.regs r h fun h2 => h1 (List.mem_singleton.mp h2)
  have saved : ∀ (m : Mem) (a : X64.State), InFrame (prog lo hi guard) mod 0 [(X64.Reg.rbx, 8)] m0 a0 m a →
      X64.load64 a.mem (a.gprs X64.Reg.rbp + 0xfffffffffffffff8#64) = some (a0.gprs X64.Reg.rbx) := by
    intro m a F
    rw [F.rbp, Duo.slot_addr]
    exact F.saved _ (List.mem_singleton.mpr rfl)
  let R : Ir.State → X64.State → Prop := fun s a =>
    (s = ⟨[hi' 0 0 (envH p n)], m0⟩ ∧ a = a0) ∨
    ∃ (e : Env) (z : Int) (m : Mem), e.val 1 = .int n ∧ (Ir.IT.mk false 64).fits z = true ∧
      s = ⟨[hi' 2 3 (e.insert 5 (.int z))], m⟩ ∧ a.rip = 0x4154ee#64 ∧ a.gprs X64.Reg.rax = BitVec.ofInt 64 z ∧
      a.gprs X64.Reg.rbx = BitVec.ofInt 64 n ∧ InFrame (prog lo hi guard) mod 0 [(X64.Reg.rbx, 8)] m0 a0 m a
  refine ⟨R, ⟨c0, _, start_high p n rfl, .inl ⟨rfl, rfl⟩⟩, ?_⟩
  rintro s a (⟨rfl, rfl⟩ | ⟨e, z, m, hen, hz, rfl, hpc, hax, hbx, F⟩)
  · have hb := to_branch (W := W) (m := m0) e0n c0
    by_cases r8 : lo + 8 ≤ (sp a).toNat
    case neg =>
      obtain ⟨h2, h3⟩ := fault_low hP E.mem (x := sp a - 8#64) (by show _ < lo; omega) (by show lo ≤ _; omega)
      exact .tight a (by show (sp a).toNat - lo < 40; omega) (.here _) (Fault.of (no_push E.mem.code E.pc At.h0 h2) h3)
    obtain ⟨b1, T1, p1, F1, s1, o1, _⟩ := open_mem hP E r8 At.h0 At.h1
    obtain ⟨b2, D2⟩ := do_sub F1.mem.code (p1.trans rfl) At.h4
    have F2 : InFrame (prog lo hi guard) mod 0 [] m0 a m0 b2 :=
      F1.regs_only D2.mem (by rw [D2.gprs]; exact upd_saved Duo.not_saved.1) D2.fs
    have s2 : sp b2 = sp a - 24#64 := by
      show b2.gprs X64.Reg.rsp = _
      rw [D2.gprs, upd_same]
      show sp b1 - 16#64 = _
      rw [s1, Duo.down]
    have o2 : ∀ r, r ≠ X64.Reg.rsp → r ≠ X64.Reg.rbp → b2.gprs r = a.gprs r := fun r h1 h2 => by
      rw [D2.gprs, upd_other h1, o1 r h1 h2]
    have T2 : Reach (contract (prog lo hi guard) mod) a b2 := T1.trans (.more D2.step (.here _))
    have hx : b2.gprs X64.Reg.rbp + 0xfffffffffffffff8#64 = sp a - 16#64 := by rw [F2.rbp, Duo.slot_addr]
    by_cases r16 : lo + 16 ≤ (sp a).toNat
    case neg =>
      obtain ⟨h2, h3⟩ := fault_low hP F2.mem (x := sp a - 16#64) (by show _ < lo; omega) (by show lo ≤ _; omega)
      have h4 := no_store F2.mem.code (D2.rip.trans rfl) At.h8 (by rw [hx]; exact h2)
      rw [hx] at h4
      exact .tight b2 (by show (sp a).toNat - lo < 40; omega) T2 (Fault.of h4 h3)
    obtain ⟨b3, D3⟩ := do_store F2.mem.code (D2.rip.trans rfl) At.h8
      (by rw [hx]; exact X64Leaf.mapped_iff.mpr (F2.mem.mapped (by show lo ≤ _; omega) (by show _ ≤ hi; omega) hh))
    rw [hx, o2 _ (by decide) (by decide)] at D3
    have F3 := F2.store hP hhi (by show lo ≤ (sp a - 16#64).toNat; omega) (by omega) (fun _ h => nomatch h) D3.mem
      (by rw [D3.gprs]; exact fun _ _ => rfl) D3.fs
    have G3 : InFrame (prog lo hi guard) mod 0 [(X64.Reg.rbx, 8)] m0 a m0 b3 := save F3 (by rw [D3.mem]; exact load64_same _ _ _)
    obtain ⟨b4, D4⟩ := do_mov G3.mem.code (D3.rip.trans rfl) At.hc
    have G4 := G3.regs_only D4.mem (by rw [D4.gprs]; exact upd_saved (by decide)) D4.fs
    obtain ⟨b5, D5⟩ := do_mov G4.mem.code (D4.rip.trans rfl) At.hf
    have G5 : InFrame (prog lo hi guard) mod 0 [(X64.Reg.rbx, 8)] m0 a m0 b5 := reuse G4 D5.mem hsv (fun r _ h => by
      rw [D5.gprs, upd_other fun h1 => h (by rw [h1]; exact List.mem_cons_self)]) D5.fs
    obtain ⟨b6, D6, z6⟩ := do_test G5.mem.code (D5.rip.trans rfl) At.h12
    obtain ⟨b7, D7⟩ := do_je (by rw [D6.mem]; exact G5.mem.code) (D6.rip.trans rfl) At.h15 z6
    have G7 := G5.regs_only (b := b7) (by rw [D7.mem, D6.mem]) (by rw [D7.gprs, D6.gprs]; exact fun _ _ => rfl)
      (D7.fs.trans D6.fs)
    have T7 : Reach (contract (prog lo hi guard) mod) a b7 :=
      T2.trans (.more D3.step (.more D4.step (.more D5.step (.more D6.step (.more D7.step (.here _))))))
    have g7 : b7.gprs = b5.gprs := by rw [D7.gprs, D6.gprs]
    have x5 : b5.gprs X64.Reg.rbx = BitVec.ofInt 64 n := by
      rw [D5.gprs, upd_same, D4.gprs, upd_other (by decide), D3.gprs, o2 _ (by decide) (by decide), hsi]
    have x7 : b7.gprs X64.Reg.rbx = BitVec.ofInt 64 n := by rw [g7, x5]
    have q7 : b7.gprs X64.Reg.r9 = p := by
      rw [g7, D5.gprs, upd_other (by decide), D4.gprs, upd_same, D3.gprs, o2 _ (by decide) (by decide), hdi]
    have s7 : b7.gprs X64.Reg.rsp = sp a - 24#64 := by
      rw [g7, D5.gprs, upd_other (by decide), D4.gprs, upd_other (by decide), D3.gprs]
      exact s2
    by_cases h0 : n = 0
    · have p7 : b7.rip = 0x4154fb#64 := by
        rw [D7.rip, x5, decide_eq_true ((Duo.zero_iff hn).mpr h0)]
        rfl
      obtain ⟨b8, D8⟩ := do_mov G7.mem.code p7 At.h4b
      have G8 := G7.regs_only D8.mem (by rw [D8.gprs]; exact upd_saved (by decide)) D8.fs
      obtain ⟨b9, D9⟩ := do_load G8.mem.code (D8.rip.trans rfl) At.h4e (saved _ _ G8)
      obtain ⟨G9, k9⟩ := restore _ _ _ G8 D9.gprs D9.mem D9.fs
      have hax : b9.gprs X64.Reg.rax = BitVec.ofInt 64 n := by
        rw [D9.gprs, upd_other (by decide), D8.gprs, upd_same, x7]
      obtain ⟨b10, T10, L10⟩ := G9.finish hP E k9 (D9.rip.trans rfl) At.h52 At.h53 (v := some (.int n))
        (fun b hb _ => ⟨_, rfl, (held_scalar rfl).mpr ⟨_, by rw [hb _ (by decide) (by decide), hax], int_rep hn⟩⟩)
      refine .ret (tr := []) _ _ b10 ?_ (T7.trans (.more D8.step (.more D9.step T10.reach))) L10
      have hb' := hb
      rw [ite_eq_left (by rw [h0]; rfl)] at hb'
      exact ⟨_, c0, hb', high_done e1n⟩
    · have hb' := hb
      rw [ite_eq_right (by simpa using h0)] at hb'
      cases hr : m0.reach p 8 false with
      | some w => exact .wrong (tr := []) w a ⟨_, c0, hb', high_unload e1p hr⟩ (.here _)
      | none =>
      obtain ⟨z, fill, hw, hz, hv⟩ := read_word G7.mem hr
      let cf : Choice := ⟨false, [], fill⟩
      have p7 : b7.rip = 0x4154c7#64 := by
        rw [D7.rip, x5, decide_eq_false (fun h => h0 ((Duo.zero_iff hn).mp h))]
        rfl
      rcases high_args hP hlo hhi G7 p7 x7 q7 s7 hw with ⟨h1, b, h2, h3⟩ | ⟨r40, b18, T18, G18, r18, s18, w18, d18, i18, x18, y17, y16, y15, y18⟩
      · exact .tight b h1 (T7.trans h2) h3
      have g1 := high_load (F := W.toFixed) (c := cf) e1p hr
      rw [hv] at g1
      have g2 := high_less (F := W.toFixed) (c := cf) (m := m0) (e := e1.insert 3 (.int z)) ((Once.old_val _ (by decide)).trans e1n)
      let e3 : Env := (e1.insert 3 (.int z)).insert 4 (.int (Duo.wrap (n - 1)))
      have e30 : e3.val 0 = .addr p := by rw [Once.old_val _ (by decide), Once.old_val _ (by decide), e1p]
      have e31 : e3.val 1 = .int n := by rw [Once.old_val _ (by decide), Once.old_val _ (by decide), e1n]
      have e33 : e3.val 3 = .int z := by rw [Once.old_val _ (by decide), Once.new_val]
      refine turn_call hP E (hb'.silent (.more (tr := []) (.silent g1) (.more (tr := []) (.silent g2) (.here _))))
        (high_call e30 (Once.new_val _ _ _) e33 (Duo.fits_wrap _) hz) rfl (List.mem_singleton.mpr rfl) (T7.trans T18) G18
        (high_site hg hgl hal r40 r18 s18)
        (places 1) rfl (takes_low (Duo.fits_wrap _) hz d18 i18 y17 y16 y15 y18 w18) fun v m' b' K => ?_
      obtain ⟨z', rfl, hz', hax⟩ := value_int (.inr rfl) K.value
      exact .inr ⟨_, z', m', e31, hz', rfl, by rw [K.pc, r18]; rfl, hax, by rw [K.regs _ (by decide), x18], K.frame⟩
  · obtain ⟨b1, D1⟩ := CallX.do_addi F.mem.code hpc At.h3e
    have F1 := F.regs_only D1.mem (by rw [D1.gprs]; exact upd_saved (by decide)) D1.fs
    obtain ⟨b2, D2⟩ := do_xor F1.mem.code (D1.rip.trans rfl) At.h42
    have F2 := F1.regs_only D2.mem (by rw [D2.gprs]; exact upd_saved (by decide)) D2.fs
    obtain ⟨b3, D3⟩ := do_load F2.mem.code (D2.rip.trans rfl) At.h45 (saved _ _ F2)
    obtain ⟨F3, k3⟩ := restore _ _ _ F2 D3.gprs D3.mem D3.fs
    have hax3 : b3.gprs X64.Reg.rax = BitVec.ofInt 64 (mix z n) := by
      rw [D3.gprs, D2.gprs, D1.gprs]
      show a.gprs X64.Reg.rax ^^^ a.gprs X64.Reg.rbx = _
      rw [hax, hbx, mix_word hz hn]
    obtain ⟨b4, T4, L4⟩ := F3.finish hP E k3 (D3.rip.trans rfl) At.h49 At.h4a (v := some (.int (mix z n)))
      (fun b hb _ => ⟨_, rfl, (held_scalar rfl).mpr ⟨_, by rw [hb _ (by decide) (by decide), hax3], int_rep (mix_fits z n)⟩⟩)
    refine .ret (tr := []) _ _ b4 ?_ (.more D1.step (.more D2.step (.more D3.step T4.reach))) L4
    exact ⟨_, c0, .more (tr := []) (.silent (high_xor (c := c0) ((Once.old_val _ (by decide)).trans hen) (Once.new_val _ _ _))) (.here _),
      high_last _⟩

theorem low_goal (hP : (prog lo hi guard).Ok) : FnGoal (contract (prog lo hi guard) mod) W mod calls 1 := by
  refine fn_goal fun args m0 a0 E => ?_
  obtain ⟨v0, n, v2, v3, v4, v5, k, rfl, hn, hk, hsi, hst⟩ := enter_low E
  have hhi : (sp a0).toNat + 8 + 8 ≤ hi := E.high
  have hlo : lo ≤ (sp a0).toNat := E.low
  have hal := E.align
  have hh : hi < 2 ^ 64 := hP.hi
  have hg : 4096 ≤ guard := hP.guard
  have hgl : guard ≤ lo := hP.low
  have h8 : (sp a0 - 8#64).toNat = (sp a0).toNat - 8 := sub_toNat (k := 8) (by omega)
  have h16 : (sp a0 - 16#64).toNat = (sp a0).toNat - 16 := sub_toNat (k := 16) (by omega)
  have h24 : (sp a0 - 24#64).toNat = (sp a0).toNat - 24 := sub_toNat (k := 24) (by omega)
  have hup : (sp a0 + 8#64).toNat = (sp a0).toNat + 8 := Duo.add_nat (by omega)
  let x := sp a0 - 16#64
  have hx0 : x.toNat = (sp a0).toNat - 16 := h16
  have hrs : ∀ r ∈ spot (sp a0), r.base = x ∧ r.size = 8 := by
    intro r hr
    rw [spot_eq] at hr
    cases List.mem_singleton.mp hr
    exact ⟨rfl, rfl⟩
  let e0 : Env := Ir.bind main.params [v0, .int n, v2, v3, v4, v5, .int k] ∅
  have e01 : e0.val 1 = .int n := by simp [e0, main, Ir.bind, Ir.Env.val, Std.TreeMap.getD_insert]
  have e06 : e0.val 6 = .int k := by simp [e0, main, Ir.bind, Ir.Env.val]
  let R : Ir.State → X64.State → Prop := fun s a =>
    (s = ⟨[lo' 0 e0 (spot (sp a0))], m0.open (spot (sp a0))⟩ ∧ a = a0) ∨
    ∃ (e : Env) (z : Int) (m : Mem), e.val 1 = .int n ∧ e.val 6 = .int k ∧ (Ir.IT.mk false 64).fits z = true ∧
      s = ⟨[lo' 3 (e.insert 8 (.int z)) (spot (sp a0))], m⟩ ∧ a.rip = 0x41583d#64 ∧ a.gprs X64.Reg.rax = BitVec.ofInt 64 z ∧
      SlotFrame (prog lo hi guard) mod 1 [] (spot (sp a0)) m0 a0 m a ∧
      X64.load64 a.mem (sp a0 - 24#64) = some (BitVec.ofInt 64 n) ∧ X64.load64 a.mem (sp a0 + 8#64) = some (BitVec.ofInt 64 k)
  refine ⟨R, ⟨_, _, start_open (b := main) (room := 8) (sv := []) (os := [8]) hP E rfl (by show 8 + 8 < guard; omega) (by decide)
    false fun _ => 0, .inl ⟨rfl, rfl⟩⟩, ?_⟩
  rintro s a (⟨rfl, rfl⟩ | ⟨e, z, m, he1, he6, hz, rfl, hpc, hax, F, w1, w2⟩)
  · by_cases r8 : lo + 8 ≤ (sp a).toNat
    case neg =>
      obtain ⟨h2, h3⟩ := fault_low hP E.mem (x := sp a - 8#64) (by show _ < lo; omega) (by show lo ≤ _; omega)
      exact .tight a (by show (sp a).toNat - lo < 24; omega) (.here _) (Fault.of (no_push E.mem.code E.pc At.l0 h2) h3)
    obtain ⟨b1, T1, p1, F1, s1, o1, m1⟩ := open_mem hP E r8 At.l0 At.l1
    have w1 : X64.load64 b1.mem (sp a + 8#64) = some (BitVec.ofInt 64 k) := by
      rw [m1, load64_other (.inr (by omega)) (by omega) (by omega)]
      exact hst
    obtain ⟨b2, D2⟩ := do_sub F1.mem.code (p1.trans rfl) At.l4
    have F2 : InFrame (prog lo hi guard) mod 1 [] m0 a m0 b2 :=
      F1.regs_only D2.mem (by rw [D2.gprs]; exact upd_saved Duo.not_saved.1) D2.fs
    have s2 : b2.gprs X64.Reg.rsp = sp a - 24#64 := by
      rw [D2.gprs, upd_same]
      show sp b1 - 16#64 = _
      rw [s1, Duo.down]
    have i2 : b2.gprs X64.Reg.rsi = BitVec.ofInt 64 n := by
      rw [D2.gprs, upd_other (by decide), o1 _ (by decide) (by decide), hsi]
    have up : sp a - 8#64 + 0x10#64 = sp a + 8#64 := by bv_omega
    obtain ⟨b3, D3⟩ := do_load F2.mem.code (D2.rip.trans rfl) At.l8 (v := BitVec.ofInt 64 k) (by rw [F2.rbp, up, D2.mem]; exact w1)
    have F3 := F2.regs_only D3.mem (by rw [D3.gprs]; exact upd_saved (by decide)) D3.fs
    have T3 : Reach (contract (prog lo hi guard) mod) a b3 := T1.trans (.more D2.step (.more D3.step (.here _)))
    have hx : b3.gprs X64.Reg.rbp + 0xfffffffffffffff8#64 = x := by rw [F3.rbp, Duo.slot_addr]
    have a3 : b3.gprs X64.Reg.rax = BitVec.ofInt 64 k := by rw [D3.gprs, upd_same]
    by_cases r16 : lo + 16 ≤ (sp a).toNat
    case neg =>
      obtain ⟨h2, h3⟩ := fault_low hP F3.mem (x := x) (by show _ < lo; omega) (by show lo ≤ _; omega)
      have h4 := no_store F3.mem.code (D3.rip.trans rfl) At.lc (by rw [hx]; exact h2)
      rw [hx] at h4
      exact .tight b3 (by show (sp a).toNat - lo < 24; omega) T3 (Fault.of h4 h3)
    obtain ⟨S3, _⟩ := SlotFrame.open (room := 8) (ls := Once.lays) (os := [8]) hP F3 hhi hal (by show lo + 8 + 8 ≤ _; omega) (by decide)
    obtain ⟨b4, D4⟩ := do_store F3.mem.code (D3.rip.trans rfl) At.lc
      (by rw [hx]; exact X64Leaf.mapped_iff.mpr (F3.mem.mapped (by show lo ≤ _; omega) (by show _ ≤ hi; omega) hh))
    rw [hx, a3] at D4
    have hreach : (m0.open (spot (sp a))).reach x 8 true = none := by
      obtain ⟨h1, h2, _⟩ := S3.slots.held ⟨x, 8, .slot⟩ (by show _ ∈ spot (sp a); rw [spot_eq]; exact List.mem_cons_self)
      exact reach_live (r := ⟨x, 8, .slot⟩) h1 h2 rfl true
    have M3 := S3.mem_at hP hhi (t := lo) (by show lo ≤ (sp a).toNat + 8 + 8; omega) fun r hr => by
      rw [(hrs r hr).1]; omega
    obtain ⟨hl, hw⟩ := store_wrote (T := types) (t := 0) (mw := X64Leaf.mwOf .q) M3 (int_rep hk) rfl rfl rfl hreach
    rw [← X64Leaf.storeRaw_eq, ← D4.mem] at hw
    have S4 := S3.wrote hP hhi (by show lo + 8 ≤ _; omega) (fun _ h => nomatch h) hreach (Nat.le_of_eq hl) hw
      (by rw [D4.gprs]; exact fun _ _ => rfl) D4.fs
    have w4 : X64.load64 b4.mem (sp a + 8#64) = some (BitVec.ofInt 64 k) := by
      rw [D4.mem, load64_other (.inr (by omega)) (by omega) (by omega), D3.mem, D2.mem]
      exact w1
    have hy : b4.gprs X64.Reg.rbp + 0xfffffffffffffff0#64 = sp a - 24#64 := by
      rw [S4.shut.rbp]
      bv_omega
    have T4 := T3.trans (.more D4.step (.here _))
    by_cases r24 : lo + 24 ≤ (sp a).toNat
    case neg =>
      obtain ⟨h2, h3⟩ := fault_low hP S4.slots.shut (x := sp a - 24#64) (by show _ < lo; omega) (by show lo ≤ _; omega)
      have h4 := no_store S4.slots.shut.code (D4.rip.trans rfl) At.l10 (by rw [hy]; exact h2)
      rw [hy] at h4
      exact .tight b4 (by show (sp a).toNat - lo < 24; omega) T4 (Fault.of h4 h3)
    obtain ⟨b5, D5⟩ := do_store S4.slots.shut.code (D4.rip.trans rfl) At.l10
      (by rw [hy]; exact X64Leaf.mapped_iff.mpr (S4.slots.shut.mapped (by show lo ≤ _; omega) (by show _ ≤ hi; omega) hh))
    rw [hy, show b4.gprs X64.Reg.rsi = BitVec.ofInt 64 n by rw [D4.gprs, D3.gprs, upd_other (by decide), i2]] at D5
    have S5 := S4.store hP hhi (by show lo ≤ (sp a - 24#64).toNat; omega) (by omega) (fun _ h => nomatch h)
      (fun r hr => by rw [(hrs r hr).1]; omega) D5.mem (by rw [D5.gprs]; exact fun _ _ => rfl) D5.fs
    obtain ⟨b6, D6⟩ := do_lea S5.slots.shut.code (D5.rip.trans rfl) At.l14
    have S6 := S5.regs_only D6.mem (by rw [D6.gprs]; exact upd_saved (by decide)) D6.fs
    have u6 : X64.load64 b6.mem (sp a - 24#64) = some (BitVec.ofInt 64 n) := by
      rw [D6.mem, D5.mem]
      exact load64_same _ _ _
    have w6 : X64.load64 b6.mem (sp a + 8#64) = some (BitVec.ofInt 64 k) := by
      rw [D6.mem, D5.mem, load64_other (.inr (by omega)) (by omega) (by omega)]
      exact w4
    have g6 : b6.gprs = upd (upd b2.gprs X64.Reg.rax (BitVec.ofInt 64 k)) X64.Reg.rdi x := by
      rw [D6.gprs, D5.gprs, D4.gprs, hx, D3.gprs]
    have s6 : sp b6 = sp a - 24#64 := by
      show b6.gprs X64.Reg.rsp = _
      rw [g6]
      exact s2
    have d6 : b6.gprs X64.Reg.rdi = x := by rw [g6, upd_same]
    have i6 : b6.gprs X64.Reg.rsi = BitVec.ofInt 64 n := by
      rw [g6]
      exact i2
    have r6 : b6.rip = 0x415838#64 := D6.rip.trans rfl
    let c : Choice := ⟨false, [], fun _ => 0⟩
    have g1 := low_slot (F := W.toFixed) (c := c) (m := m0.open (spot (sp a))) (e := e0) ⟨x, 8, .slot⟩
    rw [← spot_eq] at g1
    have e17 : Ir.Env.val (e0.insert 7 (.addr x)) 7 = .addr x := Once.new_val _ _ _
    have e11 : Ir.Env.val (e0.insert 7 (.addr x)) 1 = .int n := (Once.old_val _ (by decide)).trans e01
    have e16 : Ir.Env.val (e0.insert 7 (.addr x)) 6 = .int k := (Once.old_val _ (by decide)).trans e06
    have g2 := low_store (F := W.toFixed) (c := c) (rs := spot (sp a)) e17 e16 hreach
    refine turn_slots hP E (.more (tr := []) (.silent g1) (.more (tr := []) (.silent g2) (.here _))) (low_call e17 e11 hn) rfl
      (List.mem_singleton.mpr rfl) (T4.trans (.more D5.step (.more D6.step (.here _)))) S6
      (n := 5) ⟨⟨0xfffffffffffffc73#64, by rw [r6]; exact At.l18, by rw [r6]; rfl⟩, by rw [s6]; omega,
        by rw [s6]; show _ + 0 + 8 ≤ _; omega, fun _ h => (nomatch h), by rw [s6]; show _ ≤ _ + 32; omega,
        by rw [s6]; show lo + 8 ≤ _ + guard; omega, fun _ => by rw [r6]; exact back_low⟩
      (fun r hr => by rw [(hrs r hr).1, s6]; show _ + 0 ≤ _; omega) (places 0) rfl (takes_high hn d6 i6) fun v m' b' K => ?_
    obtain ⟨z, rfl, hz, hax⟩ := value_int (.inl rfl) K.value
    refine .inr ⟨_, z, m', e11, e16, hz, rfl, by rw [K.pc, r6]; rfl, hax, K.frame, ?_, ?_⟩
    · rw [K.words _ (by rw [s6]; show _ + 0 ≤ _; omega) (by show _ ≤ _ + 8 + 8; omega)
        (fun r hr => .inl (by rw [(hrs r hr).1]; omega))]
      exact u6
    · rw [K.words _ (by rw [s6]; show _ + 0 ≤ _; omega) (by show _ ≤ _ + 8 + 8; omega)
        (fun r hr => .inr (by rw [(hrs r hr).1, (hrs r hr).2]; omega))]
      exact w6
  · have up : sp a0 - 8#64 + 0x10#64 = sp a0 + 8#64 := by bv_omega
    have dn : sp a0 - 8#64 + 0xfffffffffffffff0#64 = sp a0 - 24#64 := by bv_omega
    obtain ⟨b1, D1⟩ := do_load F.slots.shut.code hpc At.l1d (v := BitVec.ofInt 64 k) (by rw [F.shut.rbp, up]; exact w2)
    have F1 := F.regs_only D1.mem (by rw [D1.gprs]; exact upd_saved (by decide)) D1.fs
    obtain ⟨b2, D2⟩ := do_xor F1.slots.shut.code (D1.rip.trans rfl) At.l21
    have F2 := F1.regs_only D2.mem (by rw [D2.gprs]; exact upd_saved (by decide)) D2.fs
    obtain ⟨b3, D3⟩ := do_load F2.slots.shut.code (D2.rip.trans rfl) At.l24 (v := BitVec.ofInt 64 n)
      (by rw [F2.shut.rbp, dn, D2.mem, D1.mem]; exact w1)
    have F3 := F2.regs_only D3.mem (by rw [D3.gprs]; exact upd_saved (by decide)) D3.fs
    obtain ⟨b4, D4⟩ := do_addr F3.slots.shut.code (D3.rip.trans rfl) At.l28
    have F4 := F3.regs_only D4.mem (by rw [D4.gprs]; exact upd_saved (by decide)) D4.fs
    have hax4 : b4.gprs X64.Reg.rax = BitVec.ofInt 64 (Duo.wrap (mix z k + n)) := by
      rw [D4.gprs, D3.gprs, D2.gprs, D1.gprs]
      show (a.gprs X64.Reg.rax ^^^ BitVec.ofInt 64 k) + BitVec.ofInt 64 n = _
      rw [hax, mix_word hz hk, Duo.add_wrap, Int.add_comm]
    obtain ⟨b5, T5, L5⟩ := F4.finish hP E (fun r hr => F4.shut.regs r hr (fun h => nomatch h)) (D4.rip.trans rfl) At.l2b At.l2c
      (v := some (.int (Duo.wrap (mix z k + n))))
      (fun b hb _ => ⟨_, rfl, (held_scalar rfl).mpr ⟨_, by rw [hb _ (by decide) (by decide), hax4], int_rep (Duo.fits_wrap _)⟩⟩)
    refine .ret (tr := []) _ _ b5 ?_ (.more D1.step (.more D2.step (.more D3.step (.more D4.step T5.reach)))) L5
    let c : Choice := ⟨false, [], fun _ => 0⟩
    have g1 := low_xor (F := W.toFixed) (c := c) (m := m) (rs := spot (sp a0)) (e := e.insert 8 (.int z)) (Once.new_val _ _ _)
      ((Once.old_val _ (by decide)).trans he6)
    have g2 := low_add (F := W.toFixed) (c := c) (m := m) (rs := spot (sp a0))
      (e := (e.insert 8 (.int z)).insert 9 (.int (mix z k))) (Once.new_val _ _ _)
      ((Once.old_val _ (by decide)).trans ((Once.old_val _ (by decide)).trans he1))
    exact ⟨_, c, .more (tr := []) (.silent g1) (.more (tr := []) (.silent g2) (.here _)), low_last _⟩

theorem pair_meets (h1 : 4096 ≤ guard) (h2 : guard ≤ lo) (h3 : hi < 2 ^ 64) (h4 : 0x416000 + guard ≤ lo ∨ hi ≤ 0x4154b0) :
    ∀ f ∈ [0, 1], Meets (contract (prog lo hi guard) mod) W mod f := by
  have hP := prog_ok h1 h2 h3 h4
  refine close (calls := calls) (fun f hf => ?_) fun f hf g hg => ?_
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact high_goal hP
    · cases List.mem_singleton.mp hf; exact low_goal hP
  · rcases List.mem_cons.mp hf with rfl | hf
    · cases List.mem_singleton.mp hg; decide
    · cases List.mem_singleton.mp hf; cases List.mem_singleton.mp hg; decide

end Run

end Leaf.Duo2

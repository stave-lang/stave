import Leaf.SlotBump

set_option autoImplicit false

namespace Leaf.Once

open Ir (World Module Mem Val FnId Env Fixed Choice Region Lay)
open A64Leaf (Code TrapEnv ValRep)
open X64Leaf (CodeLoaded calleeSaved savable decodeAt)
open Leaf.X

section Keep

variable {P : Prog X64.Reg} {M : Module} {f : FnId} {sv : List (X64.Reg × Nat)} {m0 m : Mem} {a0 a b : X64.State}

theorem save {r : X64.Reg} {k : Nat} (F : InFrame P M f [] m0 a0 m a)
    (h : X64.load64 a.mem (sp a0 - BitVec.ofNat 64 (8 + k)) = some (a0.gprs r)) : InFrame P M f [(r, k)] m0 a0 m a :=
  { F with
    saved := fun p hp => by cases List.mem_singleton.mp hp; exact h
    regs := fun q hq _ => F.regs q hq (fun h => nomatch h) }

theorem reuse (F : InFrame P M f sv m0 a0 m a) (hm : b.mem = a.mem) (hb : X64.Reg.rbp ∉ sv.map Prod.fst)
    (hr : ∀ r ∈ calleeSaved, r ∉ sv.map Prod.fst → b.gprs r = a.gprs r) (hfs : b.fs = a.fs) : InFrame P M f sv m0 a0 m b :=
  ⟨(hr _ (by decide) hb).trans F.rbp, hm ▸ F.old, hm ▸ F.ret, fun p hp => hm ▸ F.saved p hp,
    fun r h1 h2 => (hr r (List.mem_cons_of_mem _ h1) h2).trans (F.regs r h1 h2), hm ▸ F.mem, F.live, F.slots, hm ▸ F.maps, hm ▸ F.kept,
    hfs.trans F.fs, F.thread⟩

end Keep

theorem rep_ptr {v : Val} {w : BitVec 64} (h : ValRep types 1 v w) : v = .addr w := by
  cases v with
  | addr x => rw [h.2]
  | _ => exact h.elim

section Run

variable {lo hi guard : Nat} {W : World} {args : List Val} {m0 m : Mem} {a0 a : X64.State}

theorem enter_two (E : Enter (prog lo hi guard) mod 1 args m0 a0) :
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

theorem back_int {v : Option Val} {f : FnId} {sv : List (X64.Reg × Nat)} {b : X64.State} {ret : BitVec 64}
    (L : Back (prog lo hi guard) mod f 1 sv m0 a0 a ret v m b) :
    ∃ z, v = some (.int z) ∧ (Ir.IT.mk false 64).fits z = true ∧ b.gprs X64.Reg.rax = BitVec.ofInt 64 z := by
  obtain ⟨h, h1, h2⟩ := L.value
  cases h1
  cases v with
  | none => exact h2.elim
  | some v =>
    obtain ⟨w, h5, h6⟩ := (held_scalar (T := types) (t := 0) (read := fun r => some (b.gprs r)) rfl).mp h2
    cases h5
    obtain ⟨z, rfl, h7, h8⟩ := rep_int h6
    exact ⟨z, rfl, h7, h8⟩

def env0 (p : BitVec 64) (n : Int) : Env := Ir.bind [(0, 1), (1, 0)] [.addr p, .int n] ∅

theorem env0_p (p : BitVec 64) (n : Int) : (env0 p n).val 0 = .addr p := by
  simp [env0, Ir.bind, Ir.Env.val, Std.TreeMap.getD_insert]

theorem env0_n (p : BitVec 64) (n : Int) : (env0 p n).val 1 = .int n := by
  simp [env0, Ir.bind, Ir.Env.val, Std.TreeMap.getD_insert]

theorem start_bump {c : Choice} (p : BitVec 64) (n : Int) (hs : c.slots = []) :
    Ir.start mod c 1 [.addr p, .int n] m = some ⟨[in' 0 0 (env0 p n)], m⟩ := by
  unfold Ir.start Ir.enter
  rw [show mod.block? 1 0 = some test from rfl]
  dsimp only
  rw [show Ir.slotLays mod.tab.types test = [] from rfl, hs]
  rfl

theorem to_branch (p : BitVec 64) (n : Int) (c : Choice) :
    Ir.Runs W mod ⟨[in' 0 0 (env0 p n)], m⟩ []
      ⟨[in' (if (n == 0) = true then 1 else 2) 0 ((env0 p n).insert 2 (.bool (n == 0)))], m⟩ :=
  .more (tr := []) (.silent (bump_eq (F := W.toFixed) (c := c) (env0_n p n)))
    (.more (tr := []) (.silent (bump_cbr (F := W.toFixed) (c := c) _)) (.here _))

theorem read_word {t : Nat} {g : X64.MemFn} (h : MemOk (prog lo hi guard) t m g) {p : BitVec 64} (hr : m.reach p 8 false = none) :
    ∃ z fill, X64.load64 g p = some (BitVec.ofInt 64 z) ∧ (Ir.IT.mk false 64).fits z = true ∧ types.load 0 (m.raw p fill) = .int z := by
  obtain ⟨w, fill, hw, hv⟩ := load_held (T := types) (t := 0) (mw := X64Leaf.mwOf .q) (signed := false) (lwd := .x) h rfl rfl rfl
    (by decide) ⟨rfl, rfl⟩ hr
  rw [← X64Leaf.load_eq_read] at hw
  obtain ⟨z, h1, h2, h3⟩ := rep_int hv
  exact ⟨z, fill, by rw [← h3]; exact hw, h2, h1⟩

theorem reach_mapped {t : Nat} {g : X64.MemFn} (h : MemOk (prog lo hi guard) t m g) {p : BitVec 64} (hr : m.reach p 8 false = none) :
    X64.mapped g p 8 = true := by
  obtain ⟨r, h1, h2⟩ := Ir.Mem.reach_region hr (by decide)
  exact X64Leaf.mapped_iff.mpr fun j hj => h.live_mapped h1 (part_has h.ok h1 h2 hj).1

theorem bump_goal (hP : (prog lo hi guard).Ok) : FnGoal (contract (prog lo hi guard) mod) W mod calls 1 := by
  refine fn_goal fun args m0 a0 E => ?_
  obtain ⟨p, n, rfl, hn, hdi, hsi⟩ := enter_two E
  have hhi : (sp a0).toNat + 8 ≤ hi := E.high
  have hlo : lo ≤ (sp a0).toNat := E.low
  have hal := E.align
  have hh : hi < 2 ^ 64 := hP.hi
  have hg : 4096 ≤ guard := hP.guard
  have hgl : guard ≤ lo := hP.low
  have h8 : (sp a0 - 8#64).toNat = (sp a0).toNat - 8 := sub_toNat (k := 8) (by omega)
  have h16 : (sp a0 - 16#64).toNat = (sp a0).toNat - 16 := sub_toNat (k := 16) (by omega)
  have hnr := Duo.fits_range hn
  have hsv : X64.Reg.rbp ∉ [(X64.Reg.rbx, 8)].map Prod.fst := by decide
  let c0 : Choice := ⟨false, [], fun _ => 0⟩
  let e1 : Env := (env0 p n).insert 2 (.bool (n == 0))
  have e1p : e1.val 0 = .addr p := by rw [old_val _ (by decide), env0_p]
  have e1n : e1.val 1 = .int n := by rw [old_val _ (by decide), env0_n]
  have restore : ∀ (m : Mem) (a b : X64.State), InFrame (prog lo hi guard) mod 1 [(X64.Reg.rbx, 8)] m0 a0 m a →
      b.gprs = upd a.gprs X64.Reg.rbx (a0.gprs X64.Reg.rbx) → b.mem = a.mem → b.fs = a.fs →
      InFrame (prog lo hi guard) mod 1 [(X64.Reg.rbx, 8)] m0 a0 m b ∧ ∀ r ∈ savable, b.gprs r = a0.gprs r := by
    intro m a b F hr hm hfs
    have hb : ∀ r, r ≠ X64.Reg.rbx → b.gprs r = a.gprs r := fun r h => by rw [hr, upd_other h]
    refine ⟨reuse F hm hsv (fun r _ h => hb r fun h1 => h (by rw [h1]; exact List.mem_cons_self)) hfs, fun r h => ?_⟩
    by_cases h1 : r = X64.Reg.rbx
    · rw [h1, hr, upd_same]
    · rw [hb r h1]
      exact F.regs r h fun h2 => h1 (List.mem_singleton.mp h2)
  have saved : ∀ (m : Mem) (a : X64.State), InFrame (prog lo hi guard) mod 1 [(X64.Reg.rbx, 8)] m0 a0 m a →
      X64.load64 a.mem (a.gprs X64.Reg.rbp + 0xfffffffffffffff8#64) = some (a0.gprs X64.Reg.rbx) := by
    intro m a F
    rw [F.rbp, Duo.slot_addr]
    exact F.saved _ (List.mem_singleton.mpr rfl)
  let R : Ir.State → X64.State → Prop := fun s a =>
    (s = ⟨[in' 0 0 (env0 p n)], m0⟩ ∧ a = a0) ∨
    ∃ (e : Env) (z : Int) (m : Mem), e.val 1 = .int n ∧ (Ir.IT.mk false 64).fits z = true ∧
      s = ⟨[in' 2 5 (e.insert 7 (.int z))], m⟩ ∧ a.rip = 0x41604b#64 ∧ a.gprs X64.Reg.rax = BitVec.ofInt 64 z ∧
      a.gprs X64.Reg.rbx = BitVec.ofInt 64 n ∧ InFrame (prog lo hi guard) mod 1 [(X64.Reg.rbx, 8)] m0 a0 m a
  refine ⟨R, ⟨c0, _, start_bump p n rfl, .inl ⟨rfl, rfl⟩⟩, ?_⟩
  rintro s a (⟨rfl, rfl⟩ | ⟨e, z, m, hen, hz, rfl, hpc, hax, hbx, F⟩)
  · have hb := to_branch (W := W) (m := m0) p n c0
    cases hr : m0.reach p 8 false with
    | some w =>
      refine .wrong (tr := []) w a ⟨_, c0, hb, ?_⟩ (.here _)
      by_cases h : (n == 0) = true
      · rw [ite_eq_left h]; exact bump_unread e1p hr
      · rw [ite_eq_right h]; exact bump_unget e1p hr
    | none =>
    by_cases r8 : lo + 8 ≤ (sp a).toNat
    case neg =>
      obtain ⟨h2, h3⟩ := fault_low hP E.mem (x := sp a - 8#64) (by show _ < lo; omega) (by show lo ≤ _; omega)
      exact .tight a (by show (sp a).toNat - lo < 16; omega) (.here _) (Fault.of (no_push E.mem.code E.pc At.b0 h2) h3)
    obtain ⟨b1, T1, p1, F1, s1, o1⟩ := InFrame.open hP E r8 At.b0 At.b1
    obtain ⟨b2, D2⟩ := do_sub F1.mem.code (p1.trans rfl) At.b4
    have F2 : InFrame (prog lo hi guard) mod 1 [] m0 a m0 b2 :=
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
      have h4 := no_store F2.mem.code (D2.rip.trans rfl) At.b8 (by rw [hx]; exact h2)
      rw [hx] at h4
      exact .tight b2 (by show (sp a).toNat - lo < 16; omega) T2 (Fault.of h4 h3)
    obtain ⟨b3, D3⟩ := do_store F2.mem.code (D2.rip.trans rfl) At.b8
      (by rw [hx]; exact X64Leaf.mapped_iff.mpr (F2.mem.mapped (by show lo ≤ _; omega) (by show _ ≤ hi; omega) hh))
    rw [hx, o2 _ (by decide) (by decide)] at D3
    have F3 := F2.store hP hhi (by show lo ≤ (sp a - 16#64).toNat; omega) (by omega) (fun _ h => nomatch h) D3.mem
      (by rw [D3.gprs]; exact fun _ _ => rfl) D3.fs
    have G3 : InFrame (prog lo hi guard) mod 1 [(X64.Reg.rbx, 8)] m0 a m0 b3 := save F3 (by rw [D3.mem]; exact load64_same _ _ _)
    obtain ⟨b4, D4⟩ := do_mov G3.mem.code (D3.rip.trans rfl) At.bc
    have G4 := G3.regs_only D4.mem (by rw [D4.gprs]; exact upd_saved (by decide)) D4.fs
    obtain ⟨b5, D5⟩ := do_mov G4.mem.code (D4.rip.trans rfl) At.bf
    have G5 : InFrame (prog lo hi guard) mod 1 [(X64.Reg.rbx, 8)] m0 a m0 b5 := reuse G4 D5.mem hsv (fun r _ h => by
      rw [D5.gprs, upd_other fun h1 => h (by rw [h1]; exact List.mem_cons_self)]) D5.fs
    obtain ⟨b6, D6, z6⟩ := do_test G5.mem.code (D5.rip.trans rfl) At.b12
    obtain ⟨b7, D7⟩ := do_je (by rw [D6.mem]; exact G5.mem.code) (D6.rip.trans rfl) At.b15 z6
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
    have s7 : sp b7 = sp a - 24#64 := by
      show b7.gprs X64.Reg.rsp = _
      rw [g7, D5.gprs, upd_other (by decide), D4.gprs, upd_other (by decide), D3.gprs]
      exact s2
    obtain ⟨z, fill, hw, hz, hv⟩ := read_word G7.mem hr
    let cf : Choice := ⟨false, [], fill⟩
    by_cases h0 : n = 0
    · have p7 : b7.rip = 0x416054#64 := by
        rw [D7.rip, x5, decide_eq_true ((Duo.zero_iff hn).mpr h0)]
        rfl
      obtain ⟨b8, D8⟩ := do_load G7.mem.code p7 At.b34 (by rw [q7, BitVec.add_zero]; exact hw)
      have G8 := G7.regs_only D8.mem (by rw [D8.gprs]; exact upd_saved (by decide)) D8.fs
      obtain ⟨b9, D9⟩ := do_mov G8.mem.code (D8.rip.trans rfl) At.b37
      have G9 := G8.regs_only D9.mem (by rw [D9.gprs]; exact upd_saved (by decide)) D9.fs
      obtain ⟨b10, D10⟩ := do_load G9.mem.code (D9.rip.trans rfl) At.b3a (saved _ _ G9)
      obtain ⟨G10, k10⟩ := restore _ _ _ G9 D10.gprs D10.mem D10.fs
      have hax : b10.gprs X64.Reg.rax = BitVec.ofInt 64 z := by
        rw [D10.gprs, upd_other (by decide), D9.gprs, upd_same, D8.gprs, upd_same]
      obtain ⟨b11, T11, L11⟩ := G10.finish hP E k10 (D10.rip.trans rfl) At.b3e At.b3f (v := some (.int z))
        (fun b hb _ => ⟨_, rfl, (held_scalar rfl).mpr ⟨_, by rw [hb _ (by decide) (by decide), hax], int_rep hz⟩⟩)
      refine .ret (tr := []) _ _ b11 ?_ (T7.trans (.more D8.step (.more D9.step (.more D10.step T11.reach)))) L11
      have g1 := bump_read (F := W.toFixed) (c := cf) e1p hr
      rw [hv] at g1
      have hb' := hb
      rw [ite_eq_left (by rw [h0]; rfl)] at hb'
      exact ⟨_, c0, hb'.silent (.more (tr := []) (.silent g1) (.here _)), bump_done _⟩
    · have hb' := hb
      rw [ite_eq_right (by simpa using h0)] at hb'
      have g1 := bump_get (F := W.toFixed) (c := cf) e1p hr
      rw [hv] at g1
      have g2 := bump_sum (F := W.toFixed) (c := cf) (m := m0) (z := z) e1n
      have e4p : Ir.Env.val (e1.insert 4 (.int z)) 0 = .addr p := by rw [old_val _ (by decide), e1p]
      have runs2 := hb'.silent (.more (tr := []) (.silent g1) (.more (tr := []) (.silent g2) (.here _)))
      cases hrw : m0.reach p 8 true with
      | some w => exact .wrong (tr := []) w a ⟨_, c0, runs2, bump_unput e4p hrw⟩ (.here _)
      | none =>
      have p7 : b7.rip = 0x416037#64 := by
        rw [D7.rip, x5, decide_eq_false (fun h => h0 ((Duo.zero_iff hn).mp h))]
        rfl
      obtain ⟨b8, D8⟩ := do_addto G7.mem.code p7 At.b17 (by rw [q7]; exact hw) (by rw [q7]; exact reach_mapped G7.mem hr)
      rw [q7, x7, Duo.add_wrap, Int.add_comm] at D8
      obtain ⟨hl, hwr⟩ := store_wrote (T := types) (t := 0) (mw := X64Leaf.mwOf .q) G7.mem (int_rep (Duo.fits_wrap (z + n))) rfl rfl rfl hrw
      rw [← X64Leaf.storeRaw_eq, ← D8.mem] at hwr
      have G8 := ((SlotFrame.nil G7).wrote hP hhi (by show lo + 8 ≤ _; omega)
        (fun q hq => by cases List.mem_singleton.mp hq; show lo + 8 + 8 ≤ _; omega) hrw (Nat.le_of_eq hl) hwr
        (by rw [D8.gprs]; exact fun _ _ => rfl) D8.fs).bare
      obtain ⟨b9, D9⟩ := do_mov G8.mem.code (D8.rip.trans rfl) At.b1a
      have G9 := G8.regs_only D9.mem (by rw [D9.gprs]; exact upd_saved (by decide)) D9.fs
      obtain ⟨b10, D10, z10⟩ := do_less G9.mem.code (D9.rip.trans rfl) At.b1d
      have G10 := G9.regs_only D10.mem (by rw [D10.gprs]; exact upd_saved (by decide)) D10.fs
      obtain ⟨b11, D11⟩ := do_jb G10.mem.code (D10.rip.trans rfl) At.b21 z10
      have G11 := G10.regs_only D11.mem (by rw [D11.gprs]; exact fun _ _ => rfl) D11.fs
      obtain ⟨b12, D12⟩ := do_mov (pc := 0x416043#64) G11.mem.code (by
        rw [D11.rip, D9.gprs, upd_same, D8.gprs, x7, decide_eq_false]
        · rfl
        · rw [BitVec.toNat_ofInt]
          show ¬ (n % ((2 ^ 64 : Nat) : Int)).toNat < 1
          omega) At.b23
      have G12 := G11.regs_only D12.mem (by rw [D12.gprs]; exact upd_saved (by decide)) D12.fs
      have g11 : ∀ r, r ≠ X64.Reg.rsi → b11.gprs r = b7.gprs r := fun r h => by
        rw [D11.gprs, D10.gprs, upd_other h, D9.gprs, upd_other h, D8.gprs]
      have s12 : sp b12 = sp a - 24#64 := by
        show b12.gprs X64.Reg.rsp = _
        rw [D12.gprs, upd_other (by decide), g11 _ (by decide)]
        exact s7
      have d12 : b12.gprs X64.Reg.rdi = p := by rw [D12.gprs, upd_same, g11 _ (by decide), q7]
      have i12 : b12.gprs X64.Reg.rsi = BitVec.ofInt 64 (n - 1) := by
        rw [D12.gprs, upd_other (by decide), D11.gprs, D10.gprs, upd_same, D9.gprs, upd_same, D8.gprs, x7, Duo.sub_one, Duo.ofInt_wrap]
      have x12 : b12.gprs X64.Reg.rbx = BitVec.ofInt 64 n := by
        rw [D12.gprs, upd_other (by decide), g11 _ (by decide), x7]
      have T12 : Reach (contract (prog lo hi guard) mod) a b12 :=
        T7.trans (.more D8.step (.more D9.step (.more D10.step (.more D11.step (.more D12.step (.here _))))))
      have h24 : (sp a - 24#64).toNat = (sp a).toNat - 24 := sub_toNat (k := 24) (by omega)
      have r12 : b12.rip = 0x416046#64 := D12.rip.trans rfl
      have hf : (Ir.IT.mk false 64).fits (n - 1) = true := by
        unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi
        simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq]
        omega
      have e5p : Ir.Env.val ((e1.insert 4 (.int z)).insert 5 (.int (Duo.wrap (z + n)))) 0 = .addr p := by rw [old_val _ (by decide), e4p]
      have e5n : Ir.Env.val ((e1.insert 4 (.int z)).insert 5 (.int (Duo.wrap (z + n)))) 1 = .int n := by
        rw [old_val _ (by decide), old_val _ (by decide), e1n]
      have g3 := bump_put (F := W.toFixed) (c := cf) (z := Duo.wrap (z + n)) e4p hrw
      have g4 := bump_less (F := W.toFixed) (c := cf) (m := m0.write p (types.store 0 (.int (Duo.wrap (z + n))))) e5n hf
      refine turn_call hP E (runs2.silent (.more (tr := []) (.silent g3) (.more (tr := []) (.silent g4) (.here _)))) (bump_call e5p hf) rfl
        (List.mem_singleton.mpr rfl) T12 G12
        (n := 5) ⟨⟨0xffffffffffffffd5#64, by rw [r12]; exact At.b26, by rw [r12]; rfl⟩, by rw [s12]; omega,
          by rw [s12]; show _ + 0 + 8 ≤ _; omega, fun q hq => by cases List.mem_singleton.mp hq; rw [s12]; show _ + 0 + 8 + 8 ≤ _; omega,
          by rw [s12]; show _ ≤ _ + 32; omega, by rw [s12]; show lo + 8 ≤ _ + guard; omega, fun h => nomatch h⟩
        (places 1) rfl (takes hf d12 i12) fun v m' b' K => ?_
      obtain ⟨z', rfl, hz', hax⟩ := back_int K
      exact .inr ⟨_, z', m', (old_val _ (by decide)).trans e5n, hz', rfl, by rw [K.pc, r12]; rfl, hax,
        by rw [K.regs _ (by decide), x12], K.frame⟩
  · obtain ⟨b1, D1⟩ := do_xor F.mem.code hpc At.b2b
    have F1 := F.regs_only D1.mem (by rw [D1.gprs]; exact upd_saved (by decide)) D1.fs
    obtain ⟨b2, D2⟩ := do_load F1.mem.code (D1.rip.trans rfl) At.b2e (saved _ _ F1)
    obtain ⟨F2, k2⟩ := restore _ _ _ F1 D2.gprs D2.mem D2.fs
    have hax2 : b2.gprs X64.Reg.rax = BitVec.ofInt 64 (mix z n) := by
      rw [D2.gprs, upd_other (by decide), D1.gprs, upd_same, hax, hbx, mix_word hz hn]
    obtain ⟨b3, T3, L3⟩ := F2.finish hP E k2 (D2.rip.trans rfl) At.b32 At.b33 (v := some (.int (mix z n)))
      (fun b hb _ => ⟨_, rfl, (held_scalar rfl).mpr ⟨_, by rw [hb _ (by decide) (by decide), hax2], int_rep (mix_fits z n)⟩⟩)
    refine .ret (tr := []) _ _ b3 ?_ (.more D1.step (.more D2.step T3.reach)) L3
    exact ⟨_, c0, .more (tr := []) (.silent (bump_mix (c := c0) hen)) (.here _), bump_last _⟩

theorem suite_meets (h1 : 4096 ≤ guard) (h2 : guard ≤ lo) (h3 : hi < 2 ^ 64) (h4 : 0x417000 + guard ≤ lo ∨ hi ≤ 0x415fb0) :
    ∀ f ∈ [0, 1], Meets (contract (prog lo hi guard) mod) W mod f := by
  have hP := prog_ok h1 h2 h3 h4
  refine close (calls := calls) (fun f hf => ?_) fun f _ g hg => ?_
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact once_goal hP
    · cases List.mem_singleton.mp hf; exact bump_goal hP
  · cases List.mem_singleton.mp hg; decide

end Run

end Leaf.Once

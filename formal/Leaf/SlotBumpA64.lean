import Leaf.SlotOnceA64
import Leaf.SlotBumpRun

set_option autoImplicit false

namespace Leaf.OnceA

open Ir (World Module Mem Val FnId Env Fixed Choice Region Lay)
open A64Leaf (Code TrapEnv ValRep readReg calleeSavedNoLr)
open X64Leaf (CodeLoaded)
open Leaf.A
open Leaf.Once (types unit in' env0 env0_p env0_n new_val old_val rep_ref rep_int int_rep rep_ptr mix mix_word mix_fits)

namespace Of

theorem b0 : At code 0x423830#64 0xa9bf7bfd#32 (.stp .x A64.Reg.fp A64.Reg.lr (.preIdx A64.Reg.sp 0x7e#7)) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b4 : At code 0x423834#64 0x910003fd#32 (.addSubImm .add .x A64.Reg.fp A64.Reg.sp 0#12 false) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b8 : At code 0x423838#64 0xd10043ff#32 (.addSubImm .sub .x A64.Reg.sp A64.Reg.sp 0x10#12 false) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem bc : At code 0x42383c#64 0xf81f83b3#32 (.str .x 19#5 (.unscaledOff A64.Reg.fp 0x1f8#9)) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b10 : At code 0x423840#64 0xaa0003f2#32 (.logicReg .orr .x 18#5 31#5 0#5 .lsl 0#6) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b14 : At code 0x423844#64 0xaa0103f3#32 (.logicReg .orr .x 19#5 31#5 1#5 .lsl 0#6) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b18 : At code 0x423848#64 0xf100027f#32 (.addSubImm .subs .x 31#5 19#5 0#12 false) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b1c : At code 0x42384c#64 0x540001e0#32 (.bCond .eq 0xf#19) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b20 : At code 0x423850#64 0xf9400249#32 (.ldr .x 9#5 (.unsignedOff 18#5 0#12)) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b24 : At code 0x423854#64 0x8b13012a#32 (.addSubReg .add .x 10#5 9#5 19#5 .lsl 0#6) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b28 : At code 0x423858#64 0xf900024a#32 (.str .x 10#5 (.unsignedOff 18#5 0#12)) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b2c : At code 0x42385c#64 0xf1000669#32 (.addSubImm .subs .x 9#5 19#5 1#12 false) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b30 : At code 0x423860#64 0x54000203#32 (.bCond .lo 0x10#19) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b34 : At code 0x423864#64 0xaa1203e0#32 (.logicReg .orr .x 0#5 31#5 18#5 .lsl 0#6) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b38 : At code 0x423868#64 0xaa0903e1#32 (.logicReg .orr .x 1#5 31#5 9#5 .lsl 0#6) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b3c : At code 0x42386c#64 0x97fffff1#32 (.bl 0x3fffff1#26) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b40 : At code 0x423870#64 0xca130009#32 (.logicReg .eor .x 9#5 0#5 19#5 .lsl 0#6) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b44 : At code 0x423874#64 0xaa0903e0#32 (.logicReg .orr .x 0#5 31#5 9#5 .lsl 0#6) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b48 : At code 0x423878#64 0xf85f83b3#32 (.ldr .x 19#5 (.unscaledOff A64.Reg.fp 0x1f8#9)) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b4c : At code 0x42387c#64 0x910003bf#32 (.addSubImm .add .x A64.Reg.sp A64.Reg.fp 0#12 false) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b50 : At code 0x423880#64 0xa8c17bfd#32 (.ldp .x A64.Reg.fp A64.Reg.lr (.postIdx A64.Reg.sp 0x02#7)) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b54 : At code 0x423884#64 0xd65f03c0#32 (.ret A64.Reg.lr) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b58 : At code 0x423888#64 0xf9400249#32 (.ldr .x 9#5 (.unsignedOff 18#5 0#12)) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b5c : At code 0x42388c#64 0xaa0903e0#32 (.logicReg .orr .x 0#5 31#5 9#5 .lsl 0#6) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b60 : At code 0x423890#64 0xf85f83b3#32 (.ldr .x 19#5 (.unscaledOff A64.Reg.fp 0x1f8#9)) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b64 : At code 0x423894#64 0x910003bf#32 (.addSubImm .add .x A64.Reg.sp A64.Reg.fp 0#12 false) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b68 : At code 0x423898#64 0xa8c17bfd#32 (.ldp .x A64.Reg.fp A64.Reg.lr (.postIdx A64.Reg.sp 0x02#7)) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem b6c : At code 0x42389c#64 0xd65f03c0#32 (.ret A64.Reg.lr) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩

end Of

section Source

variable {F : Fixed} {c : Choice} {m : Mem} {e : Env} {n z : Int} {p : BitVec 64}

theorem bump_eq (hn : e.val 1 = .int n) :
    Ir.step F mod c ⟨[in' 0 0 e], m⟩ = .next ⟨[in' 0 1 (e.insert 2 (.bool (n == 0)))], m⟩ :=
  (show Ir.step F mod c ⟨[in' 0 0 e], m⟩ = Ir.step F Once.mod c ⟨[in' 0 0 e], m⟩ from rfl).trans (Once.bump_eq hn)

theorem bump_cbr (b : Bool) :
    Ir.step F mod c ⟨[in' 0 1 (e.insert 2 (.bool b))], m⟩ = .next ⟨[in' (if b then 1 else 2) 0 (e.insert 2 (.bool b))], m⟩ :=
  (show Ir.step F mod c ⟨[in' 0 1 (e.insert 2 (.bool b))], m⟩ = Ir.step F Once.mod c ⟨[in' 0 1 (e.insert 2 (.bool b))], m⟩ from rfl).trans
    (Once.bump_cbr b)

theorem bump_read (hp : e.val 0 = .addr p) (h : m.reach p 8 false = none) :
    Ir.step F mod c ⟨[in' 1 0 e], m⟩ = .next ⟨[in' 1 1 (e.insert 3 (types.load 0 (m.raw p c.fill)))], m⟩ :=
  (show Ir.step F mod c ⟨[in' 1 0 e], m⟩ = Ir.step F Once.mod c ⟨[in' 1 0 e], m⟩ from rfl).trans (Once.bump_read hp h)

theorem bump_unread {w : Ir.Wrong} (hp : e.val 0 = .addr p) (h : m.reach p 8 false = some w) :
    Ir.step F mod c ⟨[in' 1 0 e], m⟩ = .fin (.wrong w) :=
  (show Ir.step F mod c ⟨[in' 1 0 e], m⟩ = Ir.step F Once.mod c ⟨[in' 1 0 e], m⟩ from rfl).trans (Once.bump_unread hp h)

theorem bump_done (v : Val) : Ir.step F mod c ⟨[in' 1 1 (e.insert 3 v)], m⟩ = .fin (.ret (some v) m) :=
  (show Ir.step F mod c ⟨[in' 1 1 (e.insert 3 v)], m⟩ = Ir.step F Once.mod c ⟨[in' 1 1 (e.insert 3 v)], m⟩ from rfl).trans
    (Once.bump_done v)

theorem bump_get (hp : e.val 0 = .addr p) (h : m.reach p 8 false = none) :
    Ir.step F mod c ⟨[in' 2 0 e], m⟩ = .next ⟨[in' 2 1 (e.insert 4 (types.load 0 (m.raw p c.fill)))], m⟩ :=
  (show Ir.step F mod c ⟨[in' 2 0 e], m⟩ = Ir.step F Once.mod c ⟨[in' 2 0 e], m⟩ from rfl).trans (Once.bump_get hp h)

theorem bump_unget {w : Ir.Wrong} (hp : e.val 0 = .addr p) (h : m.reach p 8 false = some w) :
    Ir.step F mod c ⟨[in' 2 0 e], m⟩ = .fin (.wrong w) :=
  (show Ir.step F mod c ⟨[in' 2 0 e], m⟩ = Ir.step F Once.mod c ⟨[in' 2 0 e], m⟩ from rfl).trans (Once.bump_unget hp h)

theorem bump_sum (hn : e.val 1 = .int n) :
    Ir.step F mod c ⟨[in' 2 1 (e.insert 4 (.int z))], m⟩ =
      .next ⟨[in' 2 2 ((e.insert 4 (.int z)).insert 5 (.int (Duo.wrap (z + n))))], m⟩ :=
  (show Ir.step F mod c ⟨[in' 2 1 (e.insert 4 (.int z))], m⟩ = Ir.step F Once.mod c ⟨[in' 2 1 (e.insert 4 (.int z))], m⟩ from rfl).trans
    (Once.bump_sum hn)

theorem bump_put (hp : e.val 0 = .addr p) (h : m.reach p 8 true = none) :
    Ir.step F mod c ⟨[in' 2 2 (e.insert 5 (.int z))], m⟩ =
      .next ⟨[in' 2 3 (e.insert 5 (.int z))], m.write p (types.store 0 (.int z))⟩ :=
  (show Ir.step F mod c ⟨[in' 2 2 (e.insert 5 (.int z))], m⟩ = Ir.step F Once.mod c ⟨[in' 2 2 (e.insert 5 (.int z))], m⟩ from rfl).trans
    (Once.bump_put hp h)

theorem bump_unput {w : Ir.Wrong} (hp : e.val 0 = .addr p) (h : m.reach p 8 true = some w) :
    Ir.step F mod c ⟨[in' 2 2 (e.insert 5 (.int z))], m⟩ = .fin (.wrong w) :=
  (show Ir.step F mod c ⟨[in' 2 2 (e.insert 5 (.int z))], m⟩ = Ir.step F Once.mod c ⟨[in' 2 2 (e.insert 5 (.int z))], m⟩ from rfl).trans
    (Once.bump_unput hp h)

theorem bump_less (hn : e.val 1 = .int n) (hf : (Ir.IT.mk false 64).fits (n - 1) = true) :
    Ir.step F mod c ⟨[in' 2 3 e], m⟩ = .next ⟨[in' 2 4 (e.insert 6 (.int (n - 1)))], m⟩ :=
  (show Ir.step F mod c ⟨[in' 2 3 e], m⟩ = Ir.step F Once.mod c ⟨[in' 2 3 e], m⟩ from rfl).trans (Once.bump_less hn hf)

theorem bump_mix (hn : e.val 1 = .int n) :
    Ir.step F mod c ⟨[in' 2 5 (e.insert 7 (.int z))], m⟩ = .next ⟨[in' 2 6 ((e.insert 7 (.int z)).insert 8 (.int (mix z n)))], m⟩ :=
  (show Ir.step F mod c ⟨[in' 2 5 (e.insert 7 (.int z))], m⟩ = Ir.step F Once.mod c ⟨[in' 2 5 (e.insert 7 (.int z))], m⟩ from rfl).trans
    (Once.bump_mix hn)

theorem bump_last (v : Val) : Ir.step F mod c ⟨[in' 2 6 (e.insert 8 v)], m⟩ = .fin (.ret (some v) m) :=
  (show Ir.step F mod c ⟨[in' 2 6 (e.insert 8 v)], m⟩ = Ir.step F Once.mod c ⟨[in' 2 6 (e.insert 8 v)], m⟩ from rfl).trans
    (Once.bump_last v)

theorem bump_call (hp : e.val 0 = .addr p) (hf : (Ir.IT.mk false 64).fits z = true) :
    AtCall F mod ⟨[in' 2 4 (e.insert 6 (.int z))], m⟩ 1 [.addr p, .int z] (.reg 7) [in' 2 5 (e.insert 6 (.int z))] := by
  let i : Ir.Inst := Duo.inst 7 (.call 1) 0 [.val 0, .val 6] [some 1, some 0]
  have ha : ∀ (e : Env) (fill : Ir.Raw), Ir.act F mod.tab m fill i.op i.ty i.tys
      (i.args.map (Ir.opnd F mod.tab e)) = .call 1 [e.val 0, e.val 6] false := fun _ _ => rfl
  refine atCall_of (fr := in' 2 4 (e.insert 6 (.int z))) (i := i) (st := false) (G := Once.bump) rfl rfl (by decide)
    (fun fill => ?_) rfl rfl ?_
  · have h := ha (e.insert 6 (.int z)) fill
    rw [new_val, old_val _ (by decide), hp] at h
    exact h
  · show (true && ((Ir.IT.mk false 64).fits z && true)) && true = true
    rw [hf]; rfl

theorem start_bump (p : BitVec 64) (n : Int) (hs : c.slots = []) :
    Ir.start mod c 1 [.addr p, .int n] m = some ⟨[in' 0 0 (env0 p n)], m⟩ := by
  unfold Ir.start Ir.enter
  rw [show mod.block? 1 0 = some Once.test from rfl]
  dsimp only
  rw [show Ir.slotLays mod.tab.types Once.test = [] from rfl, hs]
  rfl

theorem to_branch {W : World} (p : BitVec 64) (n : Int) (c : Choice) :
    Ir.Runs W mod ⟨[in' 0 0 (env0 p n)], m⟩ []
      ⟨[in' (if (n == 0) = true then 1 else 2) 0 ((env0 p n).insert 2 (.bool (n == 0)))], m⟩ :=
  .more (tr := []) (.silent (bump_eq (F := W.toFixed) (c := c) (env0_n p n)))
    (.more (tr := []) (.silent (bump_cbr (F := W.toFixed) (c := c) _)) (.here _))

end Source

section Run

variable {lo hi guard : Nat} {W : World} {args : List Val} {m0 m : Mem} {a0 a : A64.State}

theorem enter_two (E : Enter (prog lo hi guard) mod 1 args m0 a0) :
    ∃ p n, args = [.addr p, .int n] ∧ (Ir.IT.mk false 64).fits n = true ∧ readReg a0 0#5 = p ∧ readReg a0 1#5 = BitVec.ofInt 64 n := by
  obtain ⟨h, b, h1, _, _, _, _, h2⟩ := E.head
  cases h1
  obtain ⟨h5, _, h6⟩ := h2
  match args, h5 with
  | [v, u], _ =>
    obtain ⟨w, h7, h8⟩ := (held_scalar (T := types) (t := 1) rfl).mp (h6 0 1 v [.reg 0#5] rfl rfl rfl)
    obtain ⟨x, h9, h10⟩ := (held_scalar (T := types) (t := 0) rfl).mp (h6 1 0 u [.reg 1#5] rfl rfl rfl)
    cases h7
    cases h9
    obtain ⟨z, rfl, h11, h12⟩ := rep_int h10
    rw [rep_ptr h8]
    exact ⟨_, z, rfl, h11, rfl, h12⟩

theorem back_int {v : Option Val} {f : FnId} {sv : List (A64.Reg × Nat)} {b : A64.State}
    (L : Back (prog lo hi guard) mod f 1 sv m0 a0 a v m b) :
    ∃ z, v = some (.int z) ∧ (Ir.IT.mk false 64).fits z = true ∧ readReg b 0#5 = BitVec.ofInt 64 z := by
  obtain ⟨h, h1, h2⟩ := L.value
  cases h1
  cases v with
  | none => exact h2.elim
  | some v =>
    obtain ⟨w, h5, h6⟩ := (held_scalar (T := types) (t := 0) (read := fun r => some (readReg b r)) rfl).mp h2
    cases h5
    obtain ⟨z, rfl, h7, h8⟩ := rep_int h6
    exact ⟨z, rfl, h7, h8⟩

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

theorem kept_at (s : BitVec 64) : s - 16#64 + (0x1f8#9).signExtend 64 = s - BitVec.ofNat 64 (16 + 8) := by
  rw [show ((0x1f8#9).signExtend 64 : BitVec 64) = 0xfffffffffffffff8#64 from by decide]
  bv_omega

theorem bump_goal (hP : (prog lo hi guard).Ok) : FnGoal (contract (prog lo hi guard) mod) W mod Once.calls 1 := by
  refine fn_goal fun args m0 a0 E => ?_
  obtain ⟨p, n, rfl, hn, hx0, hx1⟩ := enter_two E
  have hhi : a0.sp.toNat ≤ hi := E.high
  have hlo : lo ≤ a0.sp.toNat + guard / 2 := E.low
  have hal := E.align
  have hh : hi < 2 ^ 64 := hP.hi
  have hg : 4096 ≤ guard := hP.guard
  have hgl : guard ≤ lo := hP.low
  have h16 : (a0.sp - 16#64).toNat = a0.sp.toNat - 16 := low_sub (k := 16) (by omega)
  have h24 : (a0.sp - BitVec.ofNat 64 (16 + 8)).toNat = a0.sp.toNat - 24 := low_sub (k := 24) (by omega)
  have h32 : (a0.sp - 32#64).toNat = a0.sp.toNat - 32 := low_sub (k := 32) (by omega)
  have hnr := Duo.fits_range hn
  have hsv : A64.Reg.fp ∉ [((19#5 : A64.Reg), 8)].map Prod.fst := by decide
  let c0 : Choice := ⟨false, [], fun _ => 0⟩
  let e1 : Env := (env0 p n).insert 2 (.bool (n == 0))
  have e1p : e1.val 0 = .addr p := by rw [old_val _ (by decide), env0_p]
  have e1n : e1.val 1 = .int n := by rw [old_val _ (by decide), env0_n]
  let R : Ir.State → A64.State → Prop := fun s a =>
    (s = ⟨[in' 0 0 (env0 p n)], m0⟩ ∧ a = a0) ∨
    ∃ (e : Env) (z : Int) (m : Mem), e.val 1 = .int n ∧ (Ir.IT.mk false 64).fits z = true ∧ lo + 24 ≤ a0.sp.toNat ∧
      s = ⟨[in' 2 5 (e.insert 7 (.int z))], m⟩ ∧ a.pc = 0x423870#64 ∧ readReg a 0#5 = BitVec.ofInt 64 z ∧
      readReg a 19#5 = BitVec.ofInt 64 n ∧ InFrame (prog lo hi guard) mod 1 [(19#5, 8)] m0 a0 m a
  refine ⟨R, ⟨c0, _, start_bump p n rfl, .inl ⟨rfl, rfl⟩⟩, ?_⟩
  rintro s a (⟨rfl, rfl⟩ | ⟨e, z, m, hen, hz, r24, rfl, hpc, hax, hbx, F⟩)
  · have hb := to_branch (W := W) (m := m0) p n c0
    cases hr : m0.reach p 8 false with
    | some w =>
      refine .wrong (tr := []) w a ⟨_, c0, hb, ?_⟩ (.here _)
      by_cases h : (n == 0) = true
      · rw [ite_eq_left h]; exact bump_unread e1p hr
      · rw [ite_eq_right h]; exact bump_unget e1p hr
    | none =>
    have tight : ∀ b, Reach (contract (prog lo hi guard) mod) a b → Fault (prog lo hi guard) b → a.sp.toNat < lo + 48 →
        Turn (contract (prog lo hi guard) mod) W mod Once.calls 1 [.addr p, .int n] m0 a R ⟨[in' 0 0 (env0 p n)], m0⟩ a := fun b h1 h2 h3 =>
      .tight b (by show a.sp.toNat - lo < 48; omega) h1 h2
    by_cases r16 : lo + 16 ≤ a.sp.toNat
    case neg =>
      obtain ⟨h2, h3⟩ := guard_none E.mem (x := a.sp - 16#64) (by show _ < lo; omega) (by show lo ≤ _ + guard; omega)
      exact tight a (.here _) (Fault.at (no_stp E.mem.code E.pc Of.b0 hal h2) h3) (by omega)
    obtain ⟨b1, T1, p1, F1, s1, o1⟩ := InFrame.open hP E r16 Of.b0 Of.b4
    obtain ⟨b2, D2⟩ := do_down F1.mem.code (p1.trans rfl) Of.b8
    have F2 : InFrame (prog lo hi guard) mod 1 [] m0 a m0 b2 := F1.regs_only D2.mem (fun r _ => D2.regs r) D2.sys
    have s2 : b2.sp = a.sp - 32#64 := by
      rw [D2.sp, s1]
      show a.sp - 16#64 - 16#64 = _
      bv_omega
    have o2 : ∀ r, r ≠ A64.Reg.fp → readReg b2 r = readReg a r := fun r h => by rw [D2.regs, o1 r h]
    have T2 : Reach (contract (prog lo hi guard) mod) a b2 := T1.trans (.more D2.step (.here _))
    have q2 : A64.evalAddr b2 .x (.unscaledOff A64.Reg.fp 0x1f8#9) = .ok (a.sp - BitVec.ofNat 64 (16 + 8), none) := by
      rw [← kept_at, ← F2.fp]
      exact place_near (fun h => absurd h (by decide))
    by_cases r24 : lo + 24 ≤ a.sp.toNat
    case neg =>
      obtain ⟨h2, h3⟩ := guard_none F2.mem (x := a.sp - BitVec.ofNat 64 (16 + 8)) (by show _ < lo; omega) (by show lo ≤ _ + guard; omega)
      exact tight b2 T2 (Fault.at (no_str_at F2.mem.code (D2.pc.trans rfl) Of.bc q2 h2) h3) (by omega)
    obtain ⟨b3, D3⟩ := str_at F2.mem.code (D2.pc.trans rfl) Of.bc q2
      (X64Leaf.mapped_iff.mpr (F2.mem.mapped (by show lo ≤ _; omega) (by show _ ≤ hi; omega) hh))
    rw [o2 _ (by decide)] at D3
    have F3 := F2.spill hP hhi (by show lo ≤ _; omega) (by omega) (fun _ h => nomatch h) D3.mem (fun r _ => D3.regs r) D3.sys
    have G3 : InFrame (prog lo hi guard) mod 1 [(19#5, 8)] m0 a m0 b3 := save F3 (by rw [D3.mem]; exact load64_same _ _ _)
    obtain ⟨b4, D4⟩ := do_mov G3.mem.code (D3.pc.trans rfl) Of.b10 (by decide)
    have G4 := G3.regs_only D4.mem (fun r hr => (D4.regs r).trans (upd_saved (by decide) r hr)) D4.sys
    obtain ⟨b5, D5⟩ := do_mov G4.mem.code (D4.pc.trans rfl) Of.b14 (by decide)
    have G5 : InFrame (prog lo hi guard) mod 1 [(19#5, 8)] m0 a m0 b5 := reuse G4 D5.mem hsv (fun r _ h => by
      rw [D5.regs, upd_other fun h1 => h (by rw [h1]; exact List.mem_cons_self)]) D5.sys
    obtain ⟨b6, D6, z6⟩ := do_cmp G5.mem.code (D5.pc.trans rfl) Of.b18
    rw [show (0#12).setWidth 64 = 0#64 from rfl] at z6
    have G6 := G5.regs_only D6.mem (fun r _ => D6.regs r) D6.sys
    obtain ⟨b7, D7⟩ := do_if G6.mem.code (D6.pc.trans rfl) Of.b1c z6
    have G7 := G6.regs_only D7.mem (fun r _ => D7.regs r) D7.sys
    have T7 : Reach (contract (prog lo hi guard) mod) a b7 :=
      T2.trans (.more D3.step (.more D4.step (.more D5.step (.more D6.step (.more D7.step (.here _))))))
    have g7 : ∀ r, readReg b7 r = readReg b5 r := fun r => by rw [D7.regs, D6.regs]
    have x5 : readReg b5 19#5 = BitVec.ofInt 64 n := by
      rw [D5.regs, upd_same, D4.regs, upd_other (by decide), D3.regs, o2 _ (by decide), hx1]
    have x7 : readReg b7 19#5 = BitVec.ofInt 64 n := by rw [g7, x5]
    have q7 : readReg b7 18#5 = p := by
      rw [g7, D5.regs, upd_other (by decide), D4.regs, upd_same, D3.regs, o2 _ (by decide), hx0]
    have s7 : b7.sp = a.sp - 32#64 := by rw [D7.sp, D6.sp, D5.sp, D4.sp, D3.sp, s2]
    have a7 : A64.evalAddr b7 .x (.unsignedOff 18#5 0#12) = .ok (p, none) := by
      rw [place_of (fun h => absurd h (by decide))]
      show Except.ok (readReg b7 18#5 + _, none) = _
      rw [slot_at, q7]
    obtain ⟨z, fill, hw, hz, hv⟩ := read_word G7.mem hr
    let cf : Choice := ⟨false, [], fill⟩
    have x5' : b5.readGprSp 19#5 .x = BitVec.ofInt 64 n := x5
    by_cases h0 : n = 0
    · have p7 : b7.pc = 0x423888#64 := by
        rw [D7.pc, x5', decide_eq_true ((Duo.zero_iff hn).mpr h0)]
        rfl
      obtain ⟨b8, D8⟩ := ldr_at G7.mem.code p7 Of.b58 (by decide) a7 hw
      have G8 := G7.regs_only D8.mem (fun r hr => (D8.regs r).trans (upd_saved (by decide) r hr)) D8.sys
      obtain ⟨b9, D9⟩ := do_mov G8.mem.code (D8.pc.trans rfl) Of.b5c (by decide)
      have G9 := G8.regs_only D9.mem (fun r hr => (D9.regs r).trans (upd_saved (by decide) r hr)) D9.sys
      have hax : readReg b9 0#5 = BitVec.ofInt 64 z := by rw [D9.regs, upd_same, D8.regs, upd_same]
      obtain ⟨b10, T10, m10, p10, s10, r10, k10, y10⟩ := InFrame.finish hal (by omega) (by decide) (by decide) (by decide) (kept_at _) G9
        (D9.pc.trans rfl) Of.b60 Of.b64 Of.b68 Of.b6c
      refine .ret (tr := []) _ _ b10 ?_ (T7.trans (.more D8.step (.more D9.step T10)))
        (G9.leave (v := some (.int z)) m10 p10 s10 r10 y10
          ⟨_, rfl, (held_scalar rfl).mpr ⟨_, by rw [k10 _ (by decide) (by decide) (by decide), hax], int_rep hz⟩⟩)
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
      have p7 : b7.pc = 0x423850#64 := by
        rw [D7.pc, x5', decide_eq_false (fun h => h0 ((Duo.zero_iff hn).mp h))]
        rfl
      obtain ⟨b8, D8⟩ := ldr_at G7.mem.code p7 Of.b20 (by decide) a7 hw
      have G8 := G7.regs_only D8.mem (fun r hr => (D8.regs r).trans (upd_saved (by decide) r hr)) D8.sys
      obtain ⟨b9, D9⟩ := do_sum G8.mem.code (D8.pc.trans rfl) Of.b24 (by decide)
      have G9 := G8.regs_only D9.mem (fun r hr => (D9.regs r).trans (upd_saved (by decide) r hr)) D9.sys
      have x9 : readReg b9 10#5 = BitVec.ofInt 64 (Duo.wrap (z + n)) := by
        rw [D9.regs, upd_same, D8.regs, upd_same, D8.regs, upd_other (by decide), x7, Duo.add_wrap, Int.add_comm]
      have q9 : readReg b9 18#5 = p := by rw [D9.regs, upd_other (by decide), D8.regs, upd_other (by decide), q7]
      have a9 : A64.evalAddr b9 .x (.unsignedOff 18#5 0#12) = .ok (p, none) := by
        rw [place_of (fun h => absurd h (by decide))]
        show Except.ok (readReg b9 18#5 + _, none) = _
        rw [slot_at, q9]
      obtain ⟨b10, D10⟩ := str_at G9.mem.code (D9.pc.trans rfl) Of.b28 a9 (reach_mapped G9.mem hr)
      rw [x9] at D10
      obtain ⟨hl, hwr⟩ := store_wrote (T := types) (t := 0) (mw := X64Leaf.mwOf .q) G9.mem (int_rep (Duo.fits_wrap (z + n))) rfl rfl rfl hrw
      rw [← X64Leaf.storeRaw_eq, ← D10.mem] at hwr
      have G10 := ((SlotFrame.nil G9).wrote hP hhi (by show lo + 16 ≤ _; omega)
        (fun q hq => by cases List.mem_singleton.mp hq; show lo + 16 + 8 ≤ _; omega) hrw (Nat.le_of_eq hl) hwr
        (fun r _ => D10.regs r) D10.sys).bare
      obtain ⟨b11, D11, z11⟩ := do_subs G10.mem.code (D10.pc.trans rfl) Of.b2c (by decide)
      have G11 := G10.regs_only D11.mem (fun r hr => (D11.regs r).trans (upd_saved (by decide) r hr)) D11.sys
      obtain ⟨b12, D12⟩ := do_if G11.mem.code (D11.pc.trans rfl) Of.b30 z11
      have G12 := G11.regs_only D12.mem (fun r _ => D12.regs r) D12.sys
      have x10 : readReg b10 19#5 = BitVec.ofInt 64 n := by
        rw [D10.regs, D9.regs, upd_other (by decide), D8.regs, upd_other (by decide), x7]
      have x10' : b10.readGprSp 19#5 .x = BitVec.ofInt 64 n := x10
      have p12 : b12.pc = 0x423864#64 := by
        rw [D12.pc, x10', decide_eq_false]
        · rfl
        · rw [BitVec.toNat_ofInt]
          show ¬ (n % ((2 ^ 64 : Nat) : Int)).toNat < 1
          omega
      obtain ⟨b13, D13⟩ := do_mov G12.mem.code p12 Of.b34 (by decide)
      have G13 := G12.regs_only D13.mem (fun r hr => (D13.regs r).trans (upd_saved (by decide) r hr)) D13.sys
      obtain ⟨b14, D14⟩ := do_mov G13.mem.code (D13.pc.trans rfl) Of.b38 (by decide)
      have G14 := G13.regs_only D14.mem (fun r hr => (D14.regs r).trans (upd_saved (by decide) r hr)) D14.sys
      have s14 : b14.sp = a.sp - 32#64 := by rw [D14.sp, D13.sp, D12.sp, D11.sp, D10.sp, D9.sp, D8.sp, s7]
      have d14 : readReg b14 0#5 = p := by
        rw [D14.regs, upd_other (by decide), D13.regs, upd_same, D12.regs, D11.regs, upd_other (by decide), D10.regs, q9]
      have i14 : readReg b14 1#5 = BitVec.ofInt 64 (n - 1) := by
        rw [D14.regs, upd_same, D13.regs, upd_other (by decide), D12.regs, D11.regs, upd_same, x10',
          show (1#12).setWidth 64 = 1#64 from rfl, Duo.sub_one, Duo.ofInt_wrap]
      have x14 : readReg b14 19#5 = BitVec.ofInt 64 n := by
        rw [D14.regs, upd_other (by decide), D13.regs, upd_other (by decide), D12.regs, D11.regs, upd_other (by decide), x10]
      have T14 : Reach (contract (prog lo hi guard) mod) a b14 :=
        T7.trans (.more D8.step (.more D9.step (.more D10.step (.more D11.step (.more D12.step (.more D13.step (.more D14.step (.here _))))))))
      have r14 : b14.pc = 0x42386c#64 := D14.pc.trans rfl
      have hf : (Ir.IT.mk false 64).fits (n - 1) = true := by
        unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi
        simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq]
        omega
      have e5p : Ir.Env.val ((e1.insert 4 (.int z)).insert 5 (.int (Duo.wrap (z + n)))) 0 = .addr p := by rw [old_val _ (by decide), e4p]
      have e5n : Ir.Env.val ((e1.insert 4 (.int z)).insert 5 (.int (Duo.wrap (z + n)))) 1 = .int n := by
        rw [old_val _ (by decide), old_val _ (by decide), e1n]
      have g3 := bump_put (F := W.toFixed) (c := cf) (z := Duo.wrap (z + n)) e4p hrw
      have g4 := bump_less (F := W.toFixed) (c := cf) (m := m0.write p (types.store 0 (.int (Duo.wrap (z + n))))) e5n hf
      have site : Site (prog lo hi guard) 1 1 [(19#5, 8)] a b14 :=
        ⟨⟨_, 0x3fffff1#26, by rw [r14]; exact Of.b3c.code, by rw [r14]; rfl⟩, by rw [r14]; exact Of.b3c.even,
          by rw [r14]; exact Of.b3c.inside, by rw [s14, h32]; omega, by rw [s14]; show (a.sp - 32#64).toNat + 0 + 16 ≤ _; omega,
          fun q hq => by
            cases List.mem_singleton.mp hq
            rw [s14]
            exact ⟨by show (a.sp - 32#64).toNat + 0 + 16 + 8 ≤ _; omega, by show 24 ≤ guard; omega⟩,
          by rw [s14]; show _ ≤ _ + 48; omega, by rw [s14]; show lo ≤ _ + guard / 2; omega, fun h => nomatch h⟩
      refine turn_call hP hhi (by show lo ≤ _; omega) (runs2.silent (.more (tr := []) (.silent g3) (.more (tr := []) (.silent g4) (.here _))))
        (bump_call e5p hf) rfl (List.mem_singleton.mpr rfl) T14 G14 site (places 1) rfl (takes hf d14 i14) E.block (fun _ => by decide) fun v m' b' K => ?_
      obtain ⟨z', rfl, hz', hax⟩ := back_int K
      exact .inr ⟨_, z', m', (old_val _ (by decide)).trans e5n, hz', r24, rfl, by rw [K.pc, r14]; rfl, hax,
        by rw [K.regs _ (by decide), x14], K.frame⟩
  · obtain ⟨b1, D1⟩ := do_eor F.mem.code hpc Of.b40 (by decide)
    have F1 := F.regs_only D1.mem (fun r hr => (D1.regs r).trans (upd_saved (by decide) r hr)) D1.sys
    obtain ⟨b2, D2⟩ := do_mov F1.mem.code (D1.pc.trans rfl) Of.b44 (by decide)
    have F2 := F1.regs_only D2.mem (fun r hr => (D2.regs r).trans (upd_saved (by decide) r hr)) D2.sys
    have hax2 : readReg b2 0#5 = BitVec.ofInt 64 (mix z n) := by rw [D2.regs, upd_same, D1.regs, upd_same, hax, hbx, mix_word hz hn]
    obtain ⟨b3, T3, m3, p3, s3, r3, k3, y3⟩ := InFrame.finish hal (by omega) (by decide) (by decide) (by decide) (kept_at _) F2
      (D2.pc.trans rfl) Of.b48 Of.b4c Of.b50 Of.b54
    refine .ret (tr := []) _ _ b3 ?_ (.more D1.step (.more D2.step T3))
      (F2.leave (v := some (.int (mix z n))) m3 p3 s3 r3 y3
        ⟨_, rfl, (held_scalar rfl).mpr ⟨_, by rw [k3 _ (by decide) (by decide) (by decide), hax2], int_rep (mix_fits z n)⟩⟩)
    exact ⟨_, c0, .more (tr := []) (.silent (bump_mix (c := c0) hen)) (.here _), bump_last _⟩

theorem suite_meets (h1 : 4096 ≤ guard) (h2 : guard ≤ lo) (h3 : hi < 2 ^ 64) (h4 : 0x4238b0 + guard ≤ lo ∨ hi ≤ 0x4237a0) :
    ∀ f ∈ [0, 1], Meets (contract (prog lo hi guard) mod) W mod f := by
  have hP := prog_ok h1 h2 h3 h4
  refine close (calls := Once.calls) (fun f hf => ?_) fun f _ g hg => ?_
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact once_goal hP
    · cases List.mem_singleton.mp hf; exact bump_goal hP
  · cases List.mem_singleton.mp hg; decide

end Run

end Leaf.OnceA

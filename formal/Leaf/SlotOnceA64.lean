import Leaf.SlotA64
import Leaf.SlotOnceRun
import Leaf.StepA64

set_option autoImplicit false

namespace Leaf.OnceA

open Ir (World Module Mem Val FnId Env Fixed Choice Region Lay)
open A64Leaf (Code TrapEnv ValRep readReg calleeSavedNoLr)
open X64Leaf (CodeLoaded)
open Leaf.A
open Leaf.Once (types main at' env1 env2 rep_ref rep_int int_rep reach_live)

def mod : Module := { Once.mod with tab := { Once.mod.tab with target := "aarch64-linux" } }

def bytesO : List UInt8 := [
  0xfd, 0x7b, 0xbf, 0xa9, 0xfd, 0x03, 0x00, 0x91, 0xff, 0x83, 0x00, 0xd1, 0xe0, 0x0b, 0x00, 0xf9,
  0xe9, 0x03, 0x00, 0x91, 0xef, 0x0b, 0x40, 0xf9, 0x2f, 0x01, 0x00, 0xf9, 0xe0, 0x03, 0x09, 0xaa,
  0xe1, 0x0b, 0x40, 0xf9, 0x1b, 0x00, 0x00, 0x94, 0xe9, 0x03, 0x00, 0x91, 0x2a, 0x01, 0x40, 0xf9,
  0xe0, 0x03, 0x0a, 0xaa, 0xbf, 0x03, 0x00, 0x91, 0xfd, 0x7b, 0xc1, 0xa8, 0xc0, 0x03, 0x5f, 0xd6]

def between : List UInt8 := [
  0xfd, 0x7b, 0xbf, 0xa9, 0xfd, 0x03, 0x00, 0x91, 0xff, 0x03, 0x01, 0xd1, 0xe0, 0x03, 0x00, 0xf9,
  0xe1, 0x07, 0x00, 0xf9, 0xe2, 0x0b, 0x00, 0xf9, 0xe9, 0x07, 0x40, 0xf9, 0x3e, 0x7d, 0x40, 0xad,
  0xfe, 0x7f, 0x01, 0xad, 0xe9, 0x03, 0x40, 0xf9, 0xfe, 0x7f, 0x41, 0xad, 0x3e, 0x7d, 0x00, 0xad,
  0x2a, 0x01, 0x40, 0xf9, 0xe9, 0x0b, 0x40, 0xf9, 0x4b, 0x01, 0x09, 0x8b, 0xe0, 0x03, 0x0b, 0xaa,
  0xbf, 0x03, 0x00, 0x91, 0xfd, 0x7b, 0xc1, 0xa8, 0xc0, 0x03, 0x5f, 0xd6, 0x00, 0x00, 0x00, 0x00]

def bytesB : List UInt8 := [
  0xfd, 0x7b, 0xbf, 0xa9, 0xfd, 0x03, 0x00, 0x91, 0xff, 0x43, 0x00, 0xd1, 0xb3, 0x83, 0x1f, 0xf8,
  0xf2, 0x03, 0x00, 0xaa, 0xf3, 0x03, 0x01, 0xaa, 0x7f, 0x02, 0x00, 0xf1, 0xe0, 0x01, 0x00, 0x54,
  0x49, 0x02, 0x40, 0xf9, 0x2a, 0x01, 0x13, 0x8b, 0x4a, 0x02, 0x00, 0xf9, 0x69, 0x06, 0x00, 0xf1,
  0x03, 0x02, 0x00, 0x54, 0xe0, 0x03, 0x12, 0xaa, 0xe1, 0x03, 0x09, 0xaa, 0xf1, 0xff, 0xff, 0x97,
  0x09, 0x00, 0x13, 0xca, 0xe0, 0x03, 0x09, 0xaa, 0xb3, 0x83, 0x5f, 0xf8, 0xbf, 0x03, 0x00, 0x91,
  0xfd, 0x7b, 0xc1, 0xa8, 0xc0, 0x03, 0x5f, 0xd6, 0x49, 0x02, 0x40, 0xf9, 0xe0, 0x03, 0x09, 0xaa,
  0xb3, 0x83, 0x5f, 0xf8, 0xbf, 0x03, 0x00, 0x91, 0xfd, 0x7b, 0xc1, 0xa8, 0xc0, 0x03, 0x5f, 0xd6,
  0x20, 0x00, 0x80, 0x52, 0x41, 0x73, 0x80, 0x52, 0xce, 0xdb, 0xff, 0x97, 0x00, 0x00, 0x20, 0xd4]

def code : Code where
  base := 0x4237a0#64
  bytes := ⟨(bytesO ++ between ++ bytesB).toArray⟩

def body : FnId → Code
  | 0 => { base := 0x4237a0#64, bytes := ⟨bytesO.toArray⟩ }
  | _ => { base := 0x423830#64, bytes := ⟨bytesB.toArray⟩ }

def abi (f : FnId) : Abi A64.Reg where
  args := if f = 0 then [[.reg 0#5]] else [[.reg 0#5], [.reg 1#5]]
  ret := [0#5]
  stack := 0
  out := none

def prog (lo hi guard : Nat) : Prog A64.Reg where
  code := code
  body := body
  tenv := TrapEnv.bytesOnly
  lo := lo
  hi := hi
  guard := guard
  size := fun _ => 48
  own := fun _ => 48
  abi := abi
  loops := fun f => f == 1

theorem code_size : code.size = 272 := by decide +kernel

namespace Of

theorem o0 : At code 0x4237a0#64 0xa9bf7bfd#32 (.stp .x A64.Reg.fp A64.Reg.lr (.preIdx A64.Reg.sp 0x7e#7)) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem o4 : At code 0x4237a4#64 0x910003fd#32 (.addSubImm .add .x A64.Reg.fp A64.Reg.sp 0#12 false) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem o8 : At code 0x4237a8#64 0xd10083ff#32 (.addSubImm .sub .x A64.Reg.sp A64.Reg.sp 0x20#12 false) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem oc : At code 0x4237ac#64 0xf9000be0#32 (.str .x 0#5 (.unsignedOff A64.Reg.sp 2#12)) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem o10 : At code 0x4237b0#64 0x910003e9#32 (.addSubImm .add .x 9#5 A64.Reg.sp 0#12 false) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem o14 : At code 0x4237b4#64 0xf9400bef#32 (.ldr .x 15#5 (.unsignedOff A64.Reg.sp 2#12)) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem o18 : At code 0x4237b8#64 0xf900012f#32 (.str .x 15#5 (.unsignedOff 9#5 0#12)) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem o1c : At code 0x4237bc#64 0xaa0903e0#32 (.logicReg .orr .x 0#5 31#5 9#5 .lsl 0#6) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem o20 : At code 0x4237c0#64 0xf9400be1#32 (.ldr .x 1#5 (.unsignedOff A64.Reg.sp 2#12)) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem o24 : At code 0x4237c4#64 0x9400001b#32 (.bl 0x1b#26) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem o28 : At code 0x4237c8#64 0x910003e9#32 (.addSubImm .add .x 9#5 A64.Reg.sp 0#12 false) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem o2c : At code 0x4237cc#64 0xf940012a#32 (.ldr .x 10#5 (.unsignedOff 9#5 0#12)) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem o30 : At code 0x4237d0#64 0xaa0a03e0#32 (.logicReg .orr .x 0#5 31#5 10#5 .lsl 0#6) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem o34 : At code 0x4237d4#64 0x910003bf#32 (.addSubImm .add .x A64.Reg.sp A64.Reg.fp 0#12 false) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem o38 : At code 0x4237d8#64 0xa8c17bfd#32 (.ldp .x A64.Reg.fp A64.Reg.lr (.postIdx A64.Reg.sp 0x02#7)) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩
theorem o3c : At code 0x4237dc#64 0xd65f03c0#32 (.ret A64.Reg.lr) :=
  ⟨by decide, by decide +kernel, by decide +kernel⟩

end Of

def spot (s : BitVec 64) : List Region := spots (s - 16#64) Once.lays [32]

theorem spot_eq (s : BitVec 64) : spot s = [⟨s - 48#64, 8, .slot⟩] := by
  show [(⟨s - 16#64 - 32#64, 8, .slot⟩ : Region)] = _
  rw [show s - 16#64 - 32#64 = s - 48#64 by bv_omega]

section Source

variable {F : Fixed} {c : Choice} {m : Mem} {rs : List Region}

theorem step_slot (n : Int) (r : Region) :
    Ir.step F mod c ⟨[at' 0 (Duo.env0 n) [r]], m⟩ = .next ⟨[at' 1 (env1 n r.base) [r]], m⟩ :=
  slot_step (fr := at' 0 (Duo.env0 n) [r]) (b := main) (i := Once.iSlot) rfl rfl rfl rfl

theorem step_store (n : Int) {x : BitVec 64} (h : m.reach x 8 true = none) :
    Ir.step F mod c ⟨[at' 1 (env1 n x) rs], m⟩ = .next ⟨[at' 2 (env1 n x) rs], m.write x (types.store 0 (.int n))⟩ :=
  (show _ = Ir.step F Once.mod c ⟨[at' 1 (env1 n x) rs], m⟩ from rfl).trans (Once.step_store n h)

theorem step_load (n : Int) {x : BitVec 64} (v : Val) (h : m.reach x 8 false = none) :
    Ir.step F mod c ⟨[at' 3 (env2 n x v) rs], m⟩ =
      .next ⟨[at' 4 ((env2 n x v).insert 3 (types.load 0 (m.raw x c.fill))) rs], m⟩ :=
  (show _ = Ir.step F Once.mod c ⟨[at' 3 (env2 n x v) rs], m⟩ from rfl).trans (Once.step_load n v h)

theorem step_ret (e : Env) (v : Val) :
    Ir.step F mod c ⟨[at' 4 (e.insert 3 v) rs], m⟩ = .fin (.ret (some v) (m.close rs)) :=
  (show _ = Ir.step F Once.mod c ⟨[at' 4 (e.insert 3 v) rs], m⟩ from rfl).trans (Once.step_ret e v)

theorem at_call (n : Int) (hn : (Ir.IT.mk false 64).fits n = true) (x : BitVec 64) :
    AtCall F mod ⟨[at' 2 (env1 n x) rs], m⟩ 1 [.addr x, .int n] (.reg 2) [at' 3 (env1 n x) rs] := by
  have ha : ∀ (e : Env) (fill : Ir.Raw), Ir.act F mod.tab m fill Once.iCall.op Once.iCall.ty Once.iCall.tys
      (Once.iCall.args.map (Ir.opnd F mod.tab e)) = .call 1 [e.val 1, e.val 0] false := fun _ _ => rfl
  refine atCall_of (fr := at' 2 (env1 n x) rs) (i := Once.iCall) (b := main) (st := false) (G := Once.bump) rfl rfl (by decide)
    (fun fill => ?_) rfl rfl ?_
  · have h := ha (env1 n x) fill
    rw [Once.val1, Once.val10] at h
    exact h
  · show (true && ((Ir.IT.mk false 64).fits n && true)) && true = true
    rw [hn]; rfl

end Source

section Run

variable {lo hi guard : Nat} {W : World} {args : List Val} {m0 m : Mem} {a0 a : A64.State}

theorem enter_arg (E : Enter (prog lo hi guard) mod 0 args m0 a0) :
    ∃ n, args = [.int n] ∧ (Ir.IT.mk false 64).fits n = true ∧ readReg a0 0#5 = BitVec.ofInt 64 n := by
  obtain ⟨h, b, h1, _, _, _, _, h2⟩ := E.head
  cases h1
  obtain ⟨h5, _, h6⟩ := h2
  match args, h5 with
  | [v], _ =>
    obtain ⟨w, h7, h8⟩ := (held_scalar (T := types) (t := 0) rfl).mp (h6 0 0 v [.reg 0#5] rfl rfl rfl)
    cases h7
    obtain ⟨z, rfl, h9, h10⟩ := rep_int h8
    exact ⟨z, rfl, h9, h10⟩

theorem places (f : FnId) : Places (abi f) := by
  constructor
  intro q hq
  unfold abi at hq
  dsimp only at hq
  split at hq <;> revert q <;> decide

theorem takes {n : Int} {x : BitVec 64} (hn : (Ir.IT.mk false 64).fits n = true) (hx : readReg a 0#5 = x)
    (hd : readReg a 1#5 = BitVec.ofInt 64 n) : Takes mod (abi 1) 1 [.addr x, .int n] a where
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

theorem prog_ok (h1 : 4096 ≤ guard) (h2 : guard ≤ lo) (h3 : hi < 2 ^ 64) (h4 : 0x4238b0 + guard ≤ lo ∨ hi ≤ 0x4237a0) :
    (prog lo hi guard).Ok where
  fits := by
    show (0x4237a0#64).toNat + code.size ≤ 2 ^ 64
    rw [code_size]
    decide
  hi := h3
  guard := h1
  low := h2
  apart := by
    show (0x4237a0#64).toNat + code.size + guard ≤ lo ∨ hi ≤ (0x4237a0#64).toNat
    rw [code_size]
    simp only [BitVec.toNat_ofNat]
    omega
  named := fun _ h => by cases h

theorem spill_at (s : BitVec 64) : s - 48#64 + ((2#12).setWidth 64 <<< 3) = s - 32#64 := by
  rw [show ((2#12).setWidth 64 <<< 3 : BitVec 64) = 16#64 from by decide]
  bv_omega

theorem slot_at (s : BitVec 64) : s + ((0#12).setWidth 64 <<< 3) = s := by
  rw [show ((0#12).setWidth 64 <<< 3 : BitVec 64) = 0#64 from by decide, BitVec.add_zero]

theorem same_at (s : BitVec 64) : s + (0#12).setWidth 64 = s := BitVec.add_zero s

theorem once_goal (hP : (prog lo hi guard).Ok) : FnGoal (contract (prog lo hi guard) mod) W mod Once.calls 0 := by
  refine fn_goal fun args m0 a0 E => ?_
  obtain ⟨n, rfl, hn, hx0⟩ := enter_arg E
  have hhi : a0.sp.toNat ≤ hi := E.high
  have hlo : lo ≤ a0.sp.toNat + guard / 2 := E.low
  have hal := E.align
  have hh : hi < 2 ^ 64 := hP.hi
  have hg : 4096 ≤ guard := hP.guard
  have hgl : guard ≤ lo := hP.low
  have h16 : (a0.sp - 16#64).toNat = a0.sp.toNat - 16 := low_sub (k := 16) (by omega)
  have h32 : (a0.sp - 32#64).toNat = a0.sp.toNat - 32 := low_sub (k := 32) (by omega)
  have h48 : (a0.sp - 48#64).toNat = a0.sp.toNat - 48 := low_sub (k := 48) (by omega)
  let x := a0.sp - 48#64
  have hx : x.toNat = a0.sp.toNat - 48 := h48
  have hrs : ∀ r ∈ spot a0.sp, r.base = x ∧ r.size = 8 := by
    intro r hr
    rw [spot_eq] at hr
    cases List.mem_singleton.mp hr
    exact ⟨rfl, rfl⟩
  have hx1 : ∀ m : Mem, (∀ r ∈ spot a0.sp, r ∈ m.live ∧ r.kind = .slot) → ∀ w, m.reach x 8 w = none := by
    intro m h w
    obtain ⟨h1, h2⟩ := h ⟨x, 8, .slot⟩ (by rw [spot_eq]; exact List.mem_cons_self)
    exact reach_live (r := ⟨x, 8, .slot⟩) h1 h2 rfl w
  let R : Ir.State → A64.State → Prop := fun s a =>
    (s = ⟨[at' 0 (Duo.env0 n) (spot a0.sp)], m0.open (spot a0.sp)⟩ ∧ a = a0) ∨
    ∃ v m, s = ⟨[at' 3 (env2 n x v) (spot a0.sp)], m⟩ ∧ a.pc = 0x4237c8#64 ∧ a.sp = x ∧
      SlotFrame (prog lo hi guard) mod 0 [] (spot a0.sp) m0 a0 m a
  have hst := start_open (P := prog lo hi guard) (M := mod) (f := 0) (args := [.int n]) (b := main) (room := 32) (sv := []) (os := [32])
    hP E rfl (by show 48 < guard / 2; omega) (by decide) false (fun _ => 0)
  refine ⟨R, ⟨_, _, hst, .inl ⟨rfl, rfl⟩⟩, ?_⟩
  rintro s a (⟨rfl, rfl⟩ | ⟨v, m, rfl, hpc, hsp, F⟩)
  · have tight : ∀ b, Reach (contract (prog lo hi guard) mod) a b → Fault (prog lo hi guard) b → a.sp.toNat < lo + 48 →
        Turn (contract (prog lo hi guard) mod) W mod Once.calls 0 [.int n] m0 a R
          ⟨[at' 0 (Duo.env0 n) (spot a.sp)], m0.open (spot a.sp)⟩ a := fun b h1 h2 h3 =>
      .tight b (by show a.sp.toNat - lo < 48; omega) h1 h2
    by_cases r16 : lo + 16 ≤ a.sp.toNat
    case neg =>
      obtain ⟨h2, h3⟩ := guard_none E.mem (x := a.sp - 16#64) (by show _ < lo; omega) (by show lo ≤ _ + guard; omega)
      exact tight a (.here _) (Fault.at (no_stp E.mem.code E.pc Of.o0 hal h2) h3) (by omega)
    obtain ⟨b1, T1, p1, F1, s1, o1⟩ := InFrame.open hP E r16 Of.o0 Of.o4
    obtain ⟨b2, D2⟩ := do_down F1.mem.code (p1.trans rfl) Of.o8
    have F2 : InFrame (prog lo hi guard) mod 0 [] m0 a m0 b2 := F1.regs_only D2.mem (fun r _ => D2.regs r) D2.sys
    have s2 : b2.sp = x := by
      rw [D2.sp, s1]
      show a.sp - 16#64 - 32#64 = a.sp - 48#64
      bv_omega
    have al : ∀ b : A64.State, b.sp = x → (∀ q : A64.Reg, q = A64.Reg.sp → b.sp.toNat % 16 = 0) := fun b h _ _ => by
      rw [h, hx]; omega
    have i2 : readReg b2 0#5 = BitVec.ofInt 64 n := by rw [D2.regs, o1 _ (by decide), hx0]
    have T2 : Reach (contract (prog lo hi guard) mod) a b2 := T1.trans (.more D2.step (.here _))
    have a2 : b2.readGprSp A64.Reg.sp .x + ((2#12).setWidth 64 <<< 3) = a.sp - 32#64 := by
      show b2.sp + _ = _
      rw [s2]; exact spill_at _
    by_cases r32 : lo + 32 ≤ a.sp.toNat
    case neg =>
      obtain ⟨h2, h3⟩ := guard_none F2.mem (x := a.sp - 32#64) (by show _ < lo; omega) (by show lo ≤ _ + guard; omega)
      have h4 := no_str F2.mem.code (D2.pc.trans rfl) Of.oc (al b2 s2 _) (by rw [a2]; exact h2)
      rw [a2] at h4
      exact tight b2 T2 (Fault.at h4 h3) (by omega)
    obtain ⟨b3, D3⟩ := do_str F2.mem.code (D2.pc.trans rfl) Of.oc (al b2 s2 _)
      (by rw [a2]; exact X64Leaf.mapped_iff.mpr (F2.mem.mapped (by show lo ≤ _; omega) (by show _ ≤ hi; omega) hh))
    rw [a2, i2] at D3
    have F3 : InFrame (prog lo hi guard) mod 0 [] m0 a m0 b3 :=
      F2.spill hP hhi (by show lo ≤ _; omega) (by omega) (fun _ h => nomatch h) D3.mem (fun r _ => D3.regs r) D3.sys
    have s3 : b3.sp = x := D3.sp.trans s2
    obtain ⟨b4, D4⟩ := do_add F3.mem.code (D3.pc.trans rfl) Of.o10 (by decide)
    have F4 := F3.regs_only D4.mem (fun r hr => (D4.regs r).trans (upd_saved (by decide) r hr)) D4.sys
    have s4 : b4.sp = x := D4.sp.trans s3
    have x4 : readReg b4 9#5 = x := by
      rw [D4.regs, upd_same]
      show b3.sp + _ = _
      rw [same_at, s3]
    have a4 : b4.readGprSp A64.Reg.sp .x + ((2#12).setWidth 64 <<< 3) = a.sp - 32#64 := by
      show b4.sp + _ = _
      rw [s4]; exact spill_at _
    obtain ⟨b5, D5⟩ := do_ldr F4.mem.code (D4.pc.trans rfl) Of.o14 (v := BitVec.ofInt 64 n) (by decide) (al b4 s4 _)
      (by rw [a4, D4.mem, D3.mem]; exact load64_same _ _ _)
    have F5 := F4.regs_only D5.mem (fun r hr => (D5.regs r).trans (upd_saved (by decide) r hr)) D5.sys
    have s5 : b5.sp = x := D5.sp.trans s4
    have x5 : readReg b5 9#5 = x := by rw [D5.regs, upd_other (by decide), x4]
    have v5 : readReg b5 15#5 = BitVec.ofInt 64 n := by rw [D5.regs, upd_same]
    have T5 : Reach (contract (prog lo hi guard) mod) a b5 :=
      T2.trans (.more D3.step (.more D4.step (.more D5.step (.here _))))
    have a5 : b5.readGprSp 9#5 .x + ((0#12).setWidth 64 <<< 3) = x := by
      show readReg b5 9#5 + _ = _
      rw [slot_at, x5]
    by_cases r48 : lo + 48 ≤ a.sp.toNat
    case neg =>
      obtain ⟨h2, h3⟩ := guard_none F5.mem (x := x) (by show _ < lo; omega) (by show lo ≤ _ + guard; omega)
      have h4 := no_str F5.mem.code (D5.pc.trans rfl) Of.o18 (al b5 s5 _) (by rw [a5]; exact h2)
      rw [a5] at h4
      exact tight b5 T5 (Fault.at h4 h3) (by omega)
    obtain ⟨S5, _⟩ := SlotFrame.open (room := 32) (ls := Once.lays) (os := [32]) hP F5 hhi hal (by show lo + 32 + 16 ≤ _; omega)
      (by decide)
    obtain ⟨b6, D6⟩ := do_str F5.mem.code (D5.pc.trans rfl) Of.o18 (al b5 s5 _)
      (by rw [a5]; exact X64Leaf.mapped_iff.mpr (F5.mem.mapped (by show lo ≤ _; omega) (by show _ ≤ hi; omega) hh))
    rw [a5, v5] at D6
    have hreach := hx1 (m0.open (spot a.sp)) (fun r hr => ⟨(S5.slots.held r hr).1, (S5.slots.held r hr).2.1⟩)
    have M5 := S5.mem_at hP hhi (t := lo) (by show lo ≤ a.sp.toNat + 0; omega) fun r hr => by rw [(hrs r hr).1]; omega
    obtain ⟨hl, hw⟩ := store_wrote (T := types) (t := 0) (mw := X64Leaf.mwOf .q) M5 (int_rep hn) rfl rfl rfl (hreach true)
    rw [← X64Leaf.storeRaw_eq, ← D6.mem] at hw
    have S6 := S5.wrote hP hhi (by show lo + 16 ≤ _; omega) (fun _ h => nomatch h) (hreach true) (Nat.le_of_eq hl) hw
      (fun r _ => D6.regs r) D6.sys
    have s6 : b6.sp = x := D6.sp.trans s5
    obtain ⟨b7, D7⟩ := do_mov S6.slots.shut.code (D6.pc.trans rfl) Of.o1c (by decide)
    have S7 := S6.regs_only D7.mem (fun r hr => (D7.regs r).trans (upd_saved (by decide) r hr)) D7.sys
    have s7 : b7.sp = x := D7.sp.trans s6
    have a7 : b7.readGprSp A64.Reg.sp .x + ((2#12).setWidth 64 <<< 3) = a.sp - 32#64 := by
      show b7.sp + _ = _
      rw [s7]; exact spill_at _
    obtain ⟨b8, D8⟩ := do_ldr S7.slots.shut.code (D7.pc.trans rfl) Of.o20 (v := BitVec.ofInt 64 n) (by decide) (al b7 s7 _)
      (by
        rw [a7, D7.mem, D6.mem, load64_other (.inr (by omega)) (by omega) (by omega), D5.mem, D4.mem, D3.mem]
        exact load64_same _ _ _)
    have S8 := S7.regs_only D8.mem (fun r hr => (D8.regs r).trans (upd_saved (by decide) r hr)) D8.sys
    have s8 : b8.sp = x := D8.sp.trans s7
    have x8 : readReg b8 0#5 = x := by
      rw [D8.regs, upd_other (by decide), D7.regs, upd_same, D6.regs, x5]
    have v8 : readReg b8 1#5 = BitVec.ofInt 64 n := by rw [D8.regs, upd_same]
    have T8 : Reach (contract (prog lo hi guard) mod) a b8 :=
      T5.trans (.more D6.step (.more D7.step (.more D8.step (.here _))))
    have r8 : b8.pc = 0x4237c4#64 := D8.pc.trans rfl
    let c : Choice := ⟨false, [], fun _ => 0⟩
    have g1 := step_slot (F := W.toFixed) (c := c) (m := m0.open (spot a.sp)) n ⟨x, 8, .slot⟩
    rw [← spot_eq] at g1
    have g2 := step_store (F := W.toFixed) (c := c) (rs := spot a.sp) n (hreach true)
    have site : Site (prog lo hi guard) 0 1 [] a b8 :=
      ⟨⟨_, 0x1b#26, by rw [r8]; exact Of.o24.code, by rw [r8]; rfl⟩, by rw [r8]; exact Of.o24.even, by rw [r8]; exact Of.o24.inside,
        by rw [s8, hx]; omega, by rw [s8]; show x.toNat + 0 + 16 ≤ _; omega, fun _ h => (nomatch h),
        by rw [s8]; show _ ≤ _ + 48; omega, by rw [s8]; show lo ≤ _ + guard / 2; omega, fun h => nomatch h⟩
    refine turn_slots hP hhi (by show lo ≤ _; omega) (.more (tr := []) (.silent g1) (.more (tr := []) (.silent g2) (.here _)))
      (at_call n hn x) rfl (List.mem_singleton.mpr rfl) T8 S8 site
      (fun r hr => by rw [(hrs r hr).1, s8]; exact Nat.le_refl _) (places 1) rfl (takes hn x8 v8) E.block (fun _ => by decide) fun v m' b' K => ?_
    exact .inr ⟨v.getD (.int 0), m', rfl, by rw [K.pc, r8]; rfl, K.sp.trans s8, K.frame⟩
  · have hreach := hx1 m (fun r hr => ⟨(F.slots.held r hr).1, (F.slots.held r hr).2.1⟩)
    have r48 : lo ≤ x.toNat := (F.slots.inside ⟨x, 8, .slot⟩ (by rw [spot_eq]; exact List.mem_cons_self)).1
    have M1 := F.mem_at hP hhi (t := lo) (by show lo ≤ a0.sp.toNat + 0; omega) fun r hr => by rw [(hrs r hr).1]; exact r48
    obtain ⟨w, fill, hw, hv⟩ := load_held (T := types) (t := 0) (mw := X64Leaf.mwOf .q) (signed := false) (lwd := .x) M1 rfl rfl rfl
      (by decide) ⟨rfl, rfl⟩ (hreach false)
    rw [← X64Leaf.load_eq_read] at hw
    have al : ∀ b : A64.State, b.sp = x → (∀ q : A64.Reg, q = A64.Reg.sp → b.sp.toNat % 16 = 0) := fun b h _ _ => by
      rw [h, hx]; omega
    obtain ⟨b1, D1⟩ := do_add F.slots.shut.code hpc Of.o28 (by decide)
    have x1 : readReg b1 9#5 = x := by
      rw [D1.regs, upd_same]
      show a.sp + _ = _
      rw [same_at, hsp]
    have m1 : CodeLoaded code b1.mem := D1.mem ▸ F.slots.shut.code
    obtain ⟨b2, D2⟩ := do_ldr m1 (D1.pc.trans rfl) Of.o2c (v := w) (by decide) (al b1 (D1.sp.trans hsp) _)
      (by
        show X64.load64 b1.mem (readReg b1 9#5 + _) = _
        rw [slot_at, x1, D1.mem]; exact hw)
    have m2 : CodeLoaded code b2.mem := D2.mem ▸ m1
    obtain ⟨b3, D3⟩ := do_mov m2 (D2.pc.trans rfl) Of.o30 (by decide)
    have m3 : CodeLoaded code b3.mem := D3.mem ▸ m2
    obtain ⟨b4, D4⟩ := do_sp m3 (D3.pc.trans rfl) Of.o34
    have m4 : CodeLoaded code b4.mem := D4.mem ▸ m3
    have e4 : b4.mem = a.mem := D4.mem.trans (D3.mem.trans (D2.mem.trans D1.mem))
    have g3 : ∀ r, r ≠ 0#5 → r ≠ 9#5 → r ≠ 10#5 → readReg b3 r = readReg a r := fun r q1 q2 q3 => by
      rw [D3.regs, upd_other q1, D2.regs, upd_other q3, D1.regs, upd_other q2]
    have s4 : b4.sp = a0.sp - 16#64 := by
      rw [D4.sp]
      show readReg b3 A64.Reg.fp + _ = _
      rw [same_at, g3 _ (by decide) (by decide) (by decide)]
      exact F.shut.fp
    obtain ⟨b5, D5⟩ := do_ldp m4 (D4.pc.trans rfl) Of.o38 (by rw [s4, h16]; omega) (by rw [s4, e4]; exact F.shut.old)
      (by rw [s4, e4, show a0.sp - 16#64 + 8#64 = a0.sp - 8#64 by bv_omega]; exact F.shut.link)
    obtain ⟨b6, D6⟩ := do_ret (D5.mem ▸ m4) (D5.pc.trans rfl) Of.o3c
    have lr : readReg b5 A64.Reg.lr = readReg a0 A64.Reg.lr := by rw [D5.regs, upd_same]
    have regs : ∀ r ∈ calleeSavedNoLr, readReg b6 r = readReg a0 r := by
      intro r hr
      by_cases h1 : r = A64.Reg.fp
      · rw [D6.regs, D5.regs, h1, upd_other (by decide), upd_same]
      · have h2 : ∀ q : A64.Reg, q ∉ calleeSavedNoLr → r ≠ q := fun q hq e => hq (e ▸ hr)
        rw [D6.regs, D5.regs, upd_other (h2 _ (by decide)), upd_other h1, D4.regs, g3 r (h2 _ (by decide)) (h2 _ (by decide))
          (h2 _ (by decide))]
        exact F.shut.regs r hr h1 fun h => nomatch h
    have ax : readReg b6 0#5 = w := by
      rw [D6.regs, D5.regs, upd_other (by decide), upd_other (by decide), D4.regs, D3.regs, upd_same, D2.regs, upd_same]
    refine .ret _ _ b6 ?_ (.more D1.step (.more D2.step (.more D3.step (.more D4.step (.more D5.step (.more D6.step (.here _)))))))
      (F.leave (v := some (types.load 0 (m.raw x fill))) (D6.mem.trans (D5.mem.trans e4)) (D6.pc.trans lr)
        (by rw [D6.sp, D5.sp, s4]; bv_omega) regs
        (D6.sys.trans (D5.sys.trans (D4.sys.trans (D3.sys.trans (D2.sys.trans D1.sys))))) ⟨_, rfl, (held_scalar rfl).mpr ⟨w, by rw [ax], hv⟩⟩)
    let c : Choice := ⟨false, [], fill⟩
    exact ⟨_, c, .more (tr := []) (.silent (step_load (c := c) n v (hreach false))) (.here _), step_ret _ _⟩

theorem once_meets (h1 : 4096 ≤ guard) (h2 : guard ≤ lo) (h3 : hi < 2 ^ 64) (h4 : 0x4238b0 + guard ≤ lo ∨ hi ≤ 0x4237a0)
    (h : Meets (contract (prog lo hi guard) mod) W mod 1) : Meets (contract (prog lo hi guard) mod) W mod 0 := by
  refine close (calls := Once.calls) (fs := [0, 1]) (fun f hf => ?_) (fun f _ g hg => ?_) 0 (by decide)
  · rcases List.mem_cons.mp hf with rfl | hf
    · exact once_goal (prog_ok h1 h2 h3 h4)
    · cases List.mem_singleton.mp hf; exact .of_meets h
  · cases List.mem_singleton.mp hg; decide

end Run

end Leaf.OnceA

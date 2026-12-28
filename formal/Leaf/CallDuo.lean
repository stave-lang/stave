import Leaf.SlotBump
import Leaf.CallPassX64

set_option autoImplicit false

namespace Leaf.Duo2

open Ir (World Module Mem Val FnId Env Fixed Choice Region Lay)
open A64Leaf (Code TrapEnv ValRep)
open X64Leaf (CodeLoaded calleeSaved savable decodeAt)
open Leaf.X
open Leaf.Once (types head unit)

def isZero : Ir.Block where
  params := [(0, 1), (1, 0)]
  insts := #[Duo.inst 2 (.total .eq) 2 [.val 1, Duo.u 0] [some 0, some 0]]
  term := .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩

def iLoad : Ir.Inst := Duo.inst 3 .load 0 [.val 0] [some 1]

def iDown : Ir.Inst :=
  Duo.inst 5 (.call 1) 0 [.val 0, .val 4, Duo.u 0, Duo.u 0, Duo.u 0, Duo.u 0, .val 3]
    [some 1, some 0, some 0, some 0, some 0, some 0, some 0]

def high : Ir.Fn where
  head := head 0 "main.pair_high" [1, 0]
  claims := []
  body := some #[isZero, { params := [], insts := #[], term := .ret (some (.val 1)) },
    { params := []
      insts := #[iLoad, Duo.inst 4 (.total .subWrap) 0 [.val 1, Duo.u 1] [some 0, some 0], iDown,
        Duo.inst 6 (.total .xor) 0 [.val 5, .val 1] [some 0, some 0]]
      term := .ret (some (.val 6)) }]

def iStore : Ir.Inst := unit .store [.val 7, .val 6] [some 1, some 0]

def iUp : Ir.Inst := Duo.inst 8 (.call 0) 0 [.val 7, .val 1] [some 1, some 0]

def main : Ir.Block where
  params := [(0, 1), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0)]
  insts := #[Duo.inst 7 .slot 1 [] [], iStore, iUp, Duo.inst 9 (.total .xor) 0 [.val 8, .val 6] [some 0, some 0],
    Duo.inst 10 (.total .addWrap) 0 [.val 9, .val 1] [some 0, some 0]]
  term := .ret (some (.val 10))

def low : Ir.Fn where
  head := head 1 "main.pair_low" [1, 0, 0, 0, 0, 0, 0]
  claims := []
  body := some #[main]

def mod : Module where
  tab := {
    target := "x86_64-linux"
    release := true
    types := types
    decls := []
    strs := #[]
    sites := #[]
    statics := #[]
    main := none
    init := none
    cell := none
  }
  level := .opt
  fns := #[some high, some low]

def bytesH : List UInt8 := [
  0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x10, 0x48, 0x89, 0x5d, 0xf8, 0x49, 0x89, 0xf9, 0x48,
  0x89, 0xf3, 0x48, 0x85, 0xdb, 0x74, 0x34, 0x49, 0x8b, 0x31, 0x48, 0x8d, 0x7b, 0xff, 0x48, 0x83,
  0xec, 0x10, 0x49, 0x89, 0xf3, 0x4c, 0x89, 0x1c, 0x24, 0x48, 0x89, 0xfe, 0x4c, 0x89, 0xcf, 0x45,
  0x31, 0xc0, 0x31, 0xc9, 0x31, 0xd2, 0x45, 0x31, 0xc9, 0xe8, 0x32, 0x03, 0x00, 0x00, 0x48, 0x83,
  0xc4, 0x10, 0x48, 0x31, 0xd8, 0x48, 0x8b, 0x5d, 0xf8, 0xc9, 0xc3, 0x48, 0x89, 0xd8, 0x48, 0x8b,
  0x5d, 0xf8, 0xc9, 0xc3]

def pad : List UInt8 := List.replicate 796 0xcc

def bytesL : List UInt8 := [
  0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x10, 0x48, 0x8b, 0x45, 0x10, 0x48, 0x89, 0x45, 0xf8,
  0x48, 0x89, 0x75, 0xf0, 0x48, 0x8d, 0x7d, 0xf8, 0xe8, 0x73, 0xfc, 0xff, 0xff, 0x48, 0x8b, 0x75,
  0x10, 0x48, 0x31, 0xf0, 0x48, 0x8b, 0x75, 0xf0, 0x48, 0x01, 0xf0, 0xc9, 0xc3]

def code : Code where
  base := 0x4154b0#64
  bytes := ⟨(bytesH ++ pad ++ bytesL).toArray⟩

def body : FnId → Code
  | 0 => { base := 0x4154b0#64, bytes := ⟨bytesH.toArray⟩ }
  | _ => { base := 0x415820#64, bytes := ⟨bytesL.toArray⟩ }

def abi (f : FnId) : Abi X64.Reg where
  args := if f = 0 then [[.reg X64.Reg.rdi], [.reg X64.Reg.rsi]]
    else [[.reg X64.Reg.rdi], [.reg X64.Reg.rsi], [.reg X64.Reg.rdx], [.reg X64.Reg.rcx], [.reg X64.Reg.r8], [.reg X64.Reg.r9], [.mem 0]]
  ret := [X64.Reg.rax]
  stack := if f = 0 then 0 else 8
  out := none

def prog (lo hi guard : Nat) : Prog X64.Reg where
  code := code
  body := body
  tenv := TrapEnv.bytesOnly
  lo := lo
  hi := hi
  guard := guard
  size := fun f => if f = 0 then 48 else 32
  own := fun f => if f = 0 then 40 else 24
  abi := abi
  loops := fun _ => false

def calls : FnId → List FnId
  | 0 => [1]
  | _ => [0]

def lays : List Lay := [⟨8, 8, []⟩]

namespace At

theorem h0 : decodeAt code 0x4154b0#64 =
    some (.mem (.push (.reg X64.Reg.rbp)), 1) := by decide +kernel
theorem h1 : decodeAt code 0x4154b1#64 =
    some (.alu (.mov .q (.reg X64.Reg.rbp) (.reg X64.Reg.rsp)), 3) := by decide +kernel
theorem h4 : decodeAt code 0x4154b4#64 =
    some (.alu (.bin .sub .q (.reg X64.Reg.rsp) (.imm 16#64)), 4) := by decide +kernel
theorem h8 : decodeAt code 0x4154b8#64 =
    some (.alu (.mov .q (.mem ⟨.reg X64.Reg.rbp, none, 0xfffffffffffffff8#64⟩) (.reg X64.Reg.rbx)), 4) := by decide +kernel
theorem hc : decodeAt code 0x4154bc#64 =
    some (.alu (.mov .q (.reg X64.Reg.r9) (.reg X64.Reg.rdi)), 3) := by decide +kernel
theorem hf : decodeAt code 0x4154bf#64 =
    some (.alu (.mov .q (.reg X64.Reg.rbx) (.reg X64.Reg.rsi)), 3) := by decide +kernel
theorem h12 : decodeAt code 0x4154c2#64 =
    some (.alu (.bin .test .q (.reg X64.Reg.rbx) (.reg X64.Reg.rbx)), 3) := by decide +kernel
theorem h15 : decodeAt code 0x4154c5#64 =
    some (.flow (.jcc .e 0x34#64), 2) := by decide +kernel
theorem h17 : decodeAt code 0x4154c7#64 =
    some (.alu (.mov .q (.reg X64.Reg.rsi) (.mem ⟨.reg X64.Reg.r9, none, 0#64⟩)), 3) := by decide +kernel
theorem h1a : decodeAt code 0x4154ca#64 =
    some (.alu (.lea .q X64.Reg.rdi ⟨.reg X64.Reg.rbx, none, 0xffffffffffffffff#64⟩), 4) := by decide +kernel
theorem h1e : decodeAt code 0x4154ce#64 =
    some (.alu (.bin .sub .q (.reg X64.Reg.rsp) (.imm 16#64)), 4) := by decide +kernel
theorem h22 : decodeAt code 0x4154d2#64 =
    some (.alu (.mov .q (.reg X64.Reg.r11) (.reg X64.Reg.rsi)), 3) := by decide +kernel
theorem h25 : decodeAt code 0x4154d5#64 =
    some (.alu (.mov .q (.mem ⟨.reg X64.Reg.rsp, none, 0#64⟩) (.reg X64.Reg.r11)), 4) := by decide +kernel
theorem h29 : decodeAt code 0x4154d9#64 =
    some (.alu (.mov .q (.reg X64.Reg.rsi) (.reg X64.Reg.rdi)), 3) := by decide +kernel
theorem h2c : decodeAt code 0x4154dc#64 =
    some (.alu (.mov .q (.reg X64.Reg.rdi) (.reg X64.Reg.r9)), 3) := by decide +kernel
theorem h2f : decodeAt code 0x4154df#64 =
    some (.alu (.bin .xor .d (.reg X64.Reg.r8) (.reg X64.Reg.r8)), 3) := by decide +kernel
theorem h32 : decodeAt code 0x4154e2#64 =
    some (.alu (.bin .xor .d (.reg X64.Reg.rcx) (.reg X64.Reg.rcx)), 2) := by decide +kernel
theorem h34 : decodeAt code 0x4154e4#64 =
    some (.alu (.bin .xor .d (.reg X64.Reg.rdx) (.reg X64.Reg.rdx)), 2) := by decide +kernel
theorem h36 : decodeAt code 0x4154e6#64 =
    some (.alu (.bin .xor .d (.reg X64.Reg.r9) (.reg X64.Reg.r9)), 3) := by decide +kernel
theorem h39 : decodeAt code 0x4154e9#64 =
    some (.flow (.call 0x332#64), 5) := by decide +kernel
theorem h3e : decodeAt code 0x4154ee#64 =
    some (.alu (.bin .add .q (.reg X64.Reg.rsp) (.imm 16#64)), 4) := by decide +kernel
theorem h42 : decodeAt code 0x4154f2#64 =
    some (.alu (.bin .xor .q (.reg X64.Reg.rax) (.reg X64.Reg.rbx)), 3) := by decide +kernel
theorem h45 : decodeAt code 0x4154f5#64 =
    some (.alu (.mov .q (.reg X64.Reg.rbx) (.mem ⟨.reg X64.Reg.rbp, none, 0xfffffffffffffff8#64⟩)), 4) := by decide +kernel
theorem h49 : decodeAt code 0x4154f9#64 =
    some (.mem .leave, 1) := by decide +kernel
theorem h4a : decodeAt code 0x4154fa#64 =
    some (.flow .ret, 1) := by decide +kernel
theorem h4b : decodeAt code 0x4154fb#64 =
    some (.alu (.mov .q (.reg X64.Reg.rax) (.reg X64.Reg.rbx)), 3) := by decide +kernel
theorem h4e : decodeAt code 0x4154fe#64 =
    some (.alu (.mov .q (.reg X64.Reg.rbx) (.mem ⟨.reg X64.Reg.rbp, none, 0xfffffffffffffff8#64⟩)), 4) := by decide +kernel
theorem h52 : decodeAt code 0x415502#64 =
    some (.mem .leave, 1) := by decide +kernel
theorem h53 : decodeAt code 0x415503#64 =
    some (.flow .ret, 1) := by decide +kernel
theorem l0 : decodeAt code 0x415820#64 =
    some (.mem (.push (.reg X64.Reg.rbp)), 1) := by decide +kernel
theorem l1 : decodeAt code 0x415821#64 =
    some (.alu (.mov .q (.reg X64.Reg.rbp) (.reg X64.Reg.rsp)), 3) := by decide +kernel
theorem l4 : decodeAt code 0x415824#64 =
    some (.alu (.bin .sub .q (.reg X64.Reg.rsp) (.imm 16#64)), 4) := by decide +kernel
theorem l8 : decodeAt code 0x415828#64 =
    some (.alu (.mov .q (.reg X64.Reg.rax) (.mem ⟨.reg X64.Reg.rbp, none, 0x10#64⟩)), 4) := by decide +kernel
theorem lc : decodeAt code 0x41582c#64 =
    some (.alu (.mov .q (.mem ⟨.reg X64.Reg.rbp, none, 0xfffffffffffffff8#64⟩) (.reg X64.Reg.rax)), 4) := by decide +kernel
theorem l10 : decodeAt code 0x415830#64 =
    some (.alu (.mov .q (.mem ⟨.reg X64.Reg.rbp, none, 0xfffffffffffffff0#64⟩) (.reg X64.Reg.rsi)), 4) := by decide +kernel
theorem l14 : decodeAt code 0x415834#64 =
    some (.alu (.lea .q X64.Reg.rdi ⟨.reg X64.Reg.rbp, none, 0xfffffffffffffff8#64⟩), 4) := by decide +kernel
theorem l18 : decodeAt code 0x415838#64 =
    some (.flow (.call 0xfffffffffffffc73#64), 5) := by decide +kernel
theorem l1d : decodeAt code 0x41583d#64 =
    some (.alu (.mov .q (.reg X64.Reg.rsi) (.mem ⟨.reg X64.Reg.rbp, none, 0x10#64⟩)), 4) := by decide +kernel
theorem l21 : decodeAt code 0x415841#64 =
    some (.alu (.bin .xor .q (.reg X64.Reg.rax) (.reg X64.Reg.rsi)), 3) := by decide +kernel
theorem l24 : decodeAt code 0x415844#64 =
    some (.alu (.mov .q (.reg X64.Reg.rsi) (.mem ⟨.reg X64.Reg.rbp, none, 0xfffffffffffffff0#64⟩)), 4) := by decide +kernel
theorem l28 : decodeAt code 0x415848#64 =
    some (.alu (.bin .add .q (.reg X64.Reg.rax) (.reg X64.Reg.rsi)), 3) := by decide +kernel
theorem l2b : decodeAt code 0x41584b#64 =
    some (.mem .leave, 1) := by decide +kernel
theorem l2c : decodeAt code 0x41584c#64 =
    some (.flow .ret, 1) := by decide +kernel

end At

section Steps

variable {c : Code} {a : X64.State} {pc : BitVec 64} {n : Nat}

theorem do_addr {r q : X64.Reg} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (.alu (.bin .add .q (.reg r) (.reg q)), n)) :
    ∃ b, Did a b (pc + BitVec.ofNat 64 n) (upd a.gprs r (a.gprs r + a.gprs q)) a.mem := by
  refine ⟨_, Did.of hc hpc hd (b := ⟨_, a.xmm, _, (X64.flagsAdd .q (a.gprs r) (a.gprs q) false).2, _, a.junk, a.fs⟩) ?_⟩
  rw [← BitVec.add_zero (a.gprs r + a.gprs q)]
  rfl

end Steps

section Source

variable {F : Fixed} {c : Choice} {m : Mem} {e : Env} {rs : List Region} {n z k : Int} {x : BitVec 64} {v : Val}

def hi' (blk pos : Nat) (e : Env) : Ir.Frame := ⟨0, blk, pos, e, [], .none⟩

def lo' (pos : Nat) (e : Env) (rs : List Region) : Ir.Frame := ⟨1, 0, pos, e, rs, .none⟩

export Leaf.Once (new_val old_val)

theorem high_eq (hn : e.val 1 = .int n) :
    Ir.step F mod c ⟨[hi' 0 0 e], m⟩ = .next ⟨[hi' 0 1 (e.insert 2 (.bool (n == 0)))], m⟩ := by
  have h : ∀ e : Env, Ir.step F mod c ⟨[hi' 0 0 e], m⟩ =
      .next ⟨[hi' 0 1 (e.insert 2 (.bool ((e.val 1).same (.int 0))))], m⟩ := fun _ => rfl
  rw [h, hn]
  rfl

theorem high_cbr (b : Bool) :
    Ir.step F mod c ⟨[hi' 0 1 (e.insert 2 (.bool b))], m⟩ = .next ⟨[hi' (if b then 1 else 2) 0 (e.insert 2 (.bool b))], m⟩ := by
  have h : ∀ e : Env, Ir.step F mod c ⟨[hi' 0 1 e], m⟩ =
      Ir.jump F mod (hi' 0 1 e) [] m (if (e.val 2).isTrue then ⟨1, []⟩ else ⟨2, []⟩) := fun _ => rfl
  rw [h, Once.new_val]
  cases b <;> rfl

theorem high_done (hv : e.val 1 = v) : Ir.step F mod c ⟨[hi' 1 0 e], m⟩ = .fin (.ret (some v) m) := by
  have h : ∀ e : Env, Ir.step F mod c ⟨[hi' 1 0 e], m⟩ = .fin (.ret (some (e.val 1)) (m.close [])) := fun _ => rfl
  rw [h, hv, Duo.close_nil]

theorem high_load (hp : e.val 0 = .addr x) (h : m.reach x 8 false = none) :
    Ir.step F mod c ⟨[hi' 2 0 e], m⟩ = .next ⟨[hi' 2 1 (e.insert 3 (types.load 0 (m.raw x c.fill)))], m⟩ := by
  have h1 : ∀ e : Env, Ir.step F mod c ⟨[hi' 2 0 e], m⟩ =
      Ir.stepAct mod c (hi' 2 0 e) [] m iLoad (Ir.loadAt types m c.fill (e.val 0).word 0) := fun _ => rfl
  rw [h1, hp]
  unfold Ir.loadAt
  rw [show m.reach (Val.addr x).word (types.lay 0).size false = none from h]
  rfl

theorem high_unload {w : Ir.Wrong} (hp : e.val 0 = .addr x) (h : m.reach x 8 false = some w) :
    Ir.step F mod c ⟨[hi' 2 0 e], m⟩ = .fin (.wrong w) := by
  have h1 : ∀ e : Env, Ir.step F mod c ⟨[hi' 2 0 e], m⟩ =
      Ir.stepAct mod c (hi' 2 0 e) [] m iLoad (Ir.loadAt types m c.fill (e.val 0).word 0) := fun _ => rfl
  rw [h1, hp]
  unfold Ir.loadAt
  rw [show m.reach (Val.addr x).word (types.lay 0).size false = some w from h]
  rfl

theorem high_less (hn : e.val 1 = .int n) :
    Ir.step F mod c ⟨[hi' 2 1 e], m⟩ = .next ⟨[hi' 2 2 (e.insert 4 (.int (Duo.wrap (n - 1))))], m⟩ := by
  have h : ∀ e : Env, Ir.step F mod c ⟨[hi' 2 1 e], m⟩ =
      .next ⟨[hi' 2 2 (e.insert 4 (.int (Duo.wrap ((e.val 1).toInt - 1))))], m⟩ := fun _ => rfl
  rw [h, hn]
  rfl

def down (x : BitVec 64) (n k : Int) : List Val := [.addr x, .int n, .int 0, .int 0, .int 0, .int 0, .int k]

theorem high_call (h0 : e.val 0 = .addr x) (h4 : e.val 4 = .int n) (h3 : e.val 3 = .int k)
    (hn : (Ir.IT.mk false 64).fits n = true) (hk : (Ir.IT.mk false 64).fits k = true) :
    AtCall F mod ⟨[hi' 2 2 e], m⟩ 1 (down x n k) (.reg 5) [hi' 2 3 e] := by
  have ha : ∀ (e : Env) (fill : Ir.Raw), Ir.act F mod.tab m fill iDown.op iDown.ty iDown.tys
      (iDown.args.map (Ir.opnd F mod.tab e)) = .call 1 [e.val 0, e.val 4, .int 0, .int 0, .int 0, .int 0, e.val 3] false :=
    fun _ _ => rfl
  refine atCall_of (fr := hi' 2 2 e) (i := iDown) (st := false) (G := low) rfl rfl (by decide) (fun fill => ?_) rfl rfl ?_
  · have h := ha e fill
    rw [h0, h4, h3] at h
    exact h
  · show (true && ((Ir.IT.mk false 64).fits n && (true && (true && (true && (true && ((Ir.IT.mk false 64).fits k && true))))))) && true = true
    rw [hn, hk]; rfl

theorem high_xor (hn : e.val 1 = .int n) (hz : e.val 5 = .int z) :
    Ir.step F mod c ⟨[hi' 2 3 e], m⟩ = .next ⟨[hi' 2 4 (e.insert 6 (.int (Once.mix z n)))], m⟩ := by
  have h : ∀ e : Env, Ir.step F mod c ⟨[hi' 2 3 e], m⟩ =
      .next ⟨[hi' 2 4 (e.insert 6 (.int (Once.mix (e.val 5).toInt (e.val 1).toInt)))], m⟩ := fun _ => rfl
  rw [h, hn, hz]
  rfl

theorem high_last (v : Val) : Ir.step F mod c ⟨[hi' 2 4 (e.insert 6 v)], m⟩ = .fin (.ret (some v) m) := by
  have h : ∀ e : Env, Ir.step F mod c ⟨[hi' 2 4 e], m⟩ = .fin (.ret (some (e.val 6)) (m.close [])) := fun _ => rfl
  rw [h, Once.new_val, Duo.close_nil]

theorem low_slot (r : Region) :
    Ir.step F mod c ⟨[lo' 0 e [r]], m⟩ = .next ⟨[lo' 1 (e.insert 7 (.addr r.base)) [r]], m⟩ :=
  slot_step (fr := lo' 0 e [r]) (b := main) (i := Duo.inst 7 .slot 1 [] []) rfl rfl rfl rfl

theorem low_store (h7 : e.val 7 = .addr x) (h6 : e.val 6 = .int k) (h : m.reach x 8 true = none) :
    Ir.step F mod c ⟨[lo' 1 e rs], m⟩ = .next ⟨[lo' 2 e rs], m.write x (types.store 0 (.int k))⟩ := by
  have h1 : ∀ e : Env, Ir.step F mod c ⟨[lo' 1 e rs], m⟩ =
      Ir.stepAct mod c (lo' 1 e rs) [] m iStore (Ir.storeAt types m (e.val 7).word 0 (e.val 6)) := fun _ => rfl
  rw [h1, h7, h6]
  unfold Ir.storeAt
  rw [show m.reach (Val.addr x).word (types.lay 0).size true = none from h]
  rfl

theorem low_call (h7 : e.val 7 = .addr x) (h1 : e.val 1 = .int n) (hn : (Ir.IT.mk false 64).fits n = true) :
    AtCall F mod ⟨[lo' 2 e rs], m⟩ 0 [.addr x, .int n] (.reg 8) [lo' 3 e rs] := by
  have ha : ∀ (e : Env) (fill : Ir.Raw), Ir.act F mod.tab m fill iUp.op iUp.ty iUp.tys
      (iUp.args.map (Ir.opnd F mod.tab e)) = .call 0 [e.val 7, e.val 1] false := fun _ _ => rfl
  refine atCall_of (fr := lo' 2 e rs) (i := iUp) (b := main) (st := false) (G := high) rfl rfl (by decide)
    (fun fill => ?_) rfl rfl ?_
  · have h := ha e fill
    rw [h7, h1] at h
    exact h
  · show (true && ((Ir.IT.mk false 64).fits n && true)) && true = true
    rw [hn]; rfl

theorem low_xor (h8 : e.val 8 = .int z) (h6 : e.val 6 = .int k) :
    Ir.step F mod c ⟨[lo' 3 e rs], m⟩ = .next ⟨[lo' 4 (e.insert 9 (.int (Once.mix z k))) rs], m⟩ := by
  have h : ∀ e : Env, Ir.step F mod c ⟨[lo' 3 e rs], m⟩ =
      .next ⟨[lo' 4 (e.insert 9 (.int (Once.mix (e.val 8).toInt (e.val 6).toInt))) rs], m⟩ := fun _ => rfl
  rw [h, h8, h6]
  rfl

theorem low_add (h9 : e.val 9 = .int z) (h1 : e.val 1 = .int n) :
    Ir.step F mod c ⟨[lo' 4 e rs], m⟩ = .next ⟨[lo' 5 (e.insert 10 (.int (Duo.wrap (z + n)))) rs], m⟩ := by
  have h : ∀ e : Env, Ir.step F mod c ⟨[lo' 4 e rs], m⟩ =
      .next ⟨[lo' 5 (e.insert 10 (.int (Duo.wrap ((e.val 9).toInt + (e.val 1).toInt)))) rs], m⟩ := fun _ => rfl
  rw [h, h9, h1]
  rfl

theorem low_last (v : Val) : Ir.step F mod c ⟨[lo' 5 (e.insert 10 v) rs], m⟩ = .fin (.ret (some v) (m.close rs)) := by
  have h : ∀ e : Env, Ir.step F mod c ⟨[lo' 5 e rs], m⟩ = .fin (.ret (some (e.val 10)) (m.close rs)) := fun _ => rfl
  rw [h, Once.new_val]

end Source

end Leaf.Duo2

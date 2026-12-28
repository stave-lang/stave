import Leaf.SlotWord
import Leaf.SlotX64
import Leaf.CloseDuoRun

set_option autoImplicit false

namespace Leaf.Once

open Ir (World Module Mem Val FnId Env Fixed Choice Region Lay)
open A64Leaf (Code TrapEnv ValRep)
open X64Leaf (CodeLoaded calleeSaved savable decodeAt)
open Leaf.X

def types : Ir.Types where
  keys := #[.int false .w64, .ref true 0, .bool, .tuple []]
  shapes := #[none, none, none, none]
  lays := #[⟨8, 8, []⟩, ⟨8, 8, []⟩, ⟨1, 1, []⟩, ⟨0, 1, []⟩]

def head (n : Nat) (path : String) (params : List Ir.Ty) : Ir.Head :=
  { Duo.head n path with params := params }

def unit (op : Ir.Op) (args : List Ir.Opnd) (tys : List (Option Ir.Ty)) : Ir.Inst :=
  { res := none, op := op, ty := some 3, args := args, tys := tys, site := none }

def iSlot : Ir.Inst := Duo.inst 1 .slot 1 [] []
def iStore : Ir.Inst := unit .store [.val 1, .val 0] [some 1, some 0]
def iCall : Ir.Inst := Duo.inst 2 (.call 1) 0 [.val 1, .val 0] [some 1, some 0]
def iLoad : Ir.Inst := Duo.inst 3 .load 0 [.val 1] [some 1]

def main : Ir.Block where
  params := [(0, 0)]
  insts := #[iSlot, iStore, iCall, iLoad]
  term := .ret (some (.val 3))

def once : Ir.Fn where
  head := head 0 "main.slot_once" [0]
  claims := []
  body := some #[main]

def test : Ir.Block where
  params := [(0, 1), (1, 0)]
  insts := #[Duo.inst 2 (.total .eq) 2 [.val 1, Duo.u 0] [some 0, some 0]]
  term := .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩

def bump : Ir.Fn where
  head := head 1 "main.bump" [1, 0]
  claims := []
  body := some #[test,
    { params := []
      insts := #[Duo.inst 3 .load 0 [.val 0] [some 1]]
      term := .ret (some (.val 3)) },
    { params := []
      insts := #[Duo.inst 4 .load 0 [.val 0] [some 1], Duo.inst 5 (.total .addWrap) 0 [.val 4, .val 1] [some 0, some 0],
        unit .store [.val 0, .val 5] [some 1, some 0],
        { Duo.inst 6 (.arith .sub) 0 [.val 1, Duo.u 1] [some 0, some 0] with site := some 0 },
        Duo.inst 7 (.call 1) 0 [.val 0, .val 6] [some 1, some 0],
        Duo.inst 8 (.total .xor) 0 [.val 7, .val 1] [some 0, some 0]]
      term := .ret (some (.val 8)) }]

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
  fns := #[some once, some bump]

def bytesO : List UInt8 := [
  0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x10, 0x48, 0x89, 0x7d, 0xf8, 0x48, 0x89, 0xfe, 0x48,
  0x8d, 0x7d, 0xf8, 0xe8, 0x58, 0x00, 0x00, 0x00, 0x48, 0x8b, 0x75, 0xf8, 0x48, 0x89, 0xf0, 0xc9,
  0xc3]

def pad : List UInt8 := List.replicate 79 0xcc

def bytesB : List UInt8 := [
  0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x10, 0x48, 0x89, 0x5d, 0xf8, 0x49, 0x89, 0xf9, 0x48,
  0x89, 0xf3, 0x48, 0x85, 0xdb, 0x74, 0x1d, 0x49, 0x01, 0x19, 0x48, 0x89, 0xde, 0x48, 0x83, 0xee,
  0x01, 0x72, 0x1d, 0x4c, 0x89, 0xcf, 0xe8, 0xd5, 0xff, 0xff, 0xff, 0x48, 0x31, 0xd8, 0x48, 0x8b,
  0x5d, 0xf8, 0xc9, 0xc3, 0x49, 0x8b, 0x31, 0x48, 0x89, 0xf0, 0x48, 0x8b, 0x5d, 0xf8, 0xc9, 0xc3,
  0xbf, 0x01, 0x00, 0x00, 0x00, 0xbe, 0x4a, 0x04, 0x00, 0x00, 0xe8, 0x11, 0x72, 0xff, 0xff, 0x0f,
  0x0b]

def code : Code where
  base := 0x415fb0#64
  bytes := ⟨(bytesO ++ pad ++ bytesB).toArray⟩

def body : FnId → Code
  | 0 => { base := 0x415fb0#64, bytes := ⟨bytesO.toArray⟩ }
  | _ => { base := 0x416020#64, bytes := ⟨bytesB.toArray⟩ }

def abi (f : FnId) : Abi X64.Reg where
  args := if f = 0 then [[.reg X64.Reg.rdi]] else [[.reg X64.Reg.rdi], [.reg X64.Reg.rsi]]
  ret := [X64.Reg.rax]
  stack := 0
  out := none

def prog (lo hi guard : Nat) : Prog X64.Reg where
  code := code
  body := body
  tenv := TrapEnv.bytesOnly
  lo := lo
  hi := hi
  guard := guard
  size := fun _ => 32
  own := fun _ => 16
  abi := abi
  loops := fun f => f == 1

def calls : FnId → List FnId := fun _ => [1]

def lays : List Lay := [⟨8, 8, []⟩]

namespace At

theorem o0 : decodeAt code 0x415fb0#64 = some (.mem (.push (.reg X64.Reg.rbp)), 1) := by decide +kernel
theorem o1 : decodeAt code 0x415fb1#64 = some (.alu (.mov .q (.reg X64.Reg.rbp) (.reg X64.Reg.rsp)), 3) := by decide +kernel
theorem o4 : decodeAt code 0x415fb4#64 = some (.alu (.bin .sub .q (.reg X64.Reg.rsp) (.imm 16#64)), 4) := by decide +kernel
theorem o8 : decodeAt code 0x415fb8#64 =
    some (.alu (.mov .q (.mem ⟨.reg X64.Reg.rbp, none, 0xfffffffffffffff8#64⟩) (.reg X64.Reg.rdi)), 4) := by decide +kernel
theorem oc : decodeAt code 0x415fbc#64 = some (.alu (.mov .q (.reg X64.Reg.rsi) (.reg X64.Reg.rdi)), 3) := by decide +kernel
theorem of : decodeAt code 0x415fbf#64 =
    some (.alu (.lea .q X64.Reg.rdi ⟨.reg X64.Reg.rbp, none, 0xfffffffffffffff8#64⟩), 4) := by decide +kernel
theorem o13 : decodeAt code 0x415fc3#64 = some (.flow (.call 0x58#64), 5) := by decide +kernel
theorem o18 : decodeAt code 0x415fc8#64 =
    some (.alu (.mov .q (.reg X64.Reg.rsi) (.mem ⟨.reg X64.Reg.rbp, none, 0xfffffffffffffff8#64⟩)), 4) := by decide +kernel
theorem o1c : decodeAt code 0x415fcc#64 = some (.alu (.mov .q (.reg X64.Reg.rax) (.reg X64.Reg.rsi)), 3) := by decide +kernel
theorem o1f : decodeAt code 0x415fcf#64 = some (.mem .leave, 1) := by decide +kernel
theorem o20 : decodeAt code 0x415fd0#64 = some (.flow .ret, 1) := by decide +kernel

end At

section Source

variable {F : Fixed} {c : Choice} {m : Mem} {rs : List Region}

def at' (pos : Nat) (e : Env) (rs : List Region) : Ir.Frame := ⟨0, 0, pos, e, rs, .none⟩

def env1 (n : Int) (x : BitVec 64) : Env := (Duo.env0 n).insert 1 (.addr x)

def env2 (n : Int) (x : BitVec 64) (v : Val) : Env := (env1 n x).insert 2 v

theorem val1 (n : Int) (x : BitVec 64) : (env1 n x).val 1 = .addr x := by
  simp [env1, Ir.Env.val, Std.TreeMap.getD_insert]

theorem val10 (n : Int) (x : BitVec 64) : (env1 n x).val 0 = .int n := by
  have h := Duo.val0 n
  unfold Ir.Env.val at h
  simp [env1, Ir.Env.val, Std.TreeMap.getD_insert, h]

theorem val21 (n : Int) (x : BitVec 64) (v : Val) : (env2 n x v).val 1 = .addr x := by
  have h := val1 n x
  unfold Ir.Env.val at h
  simp [env2, Ir.Env.val, Std.TreeMap.getD_insert, h]

theorem step_slot (n : Int) (r : Region) :
    Ir.step F mod c ⟨[at' 0 (Duo.env0 n) [r]], m⟩ = .next ⟨[at' 1 (env1 n r.base) [r]], m⟩ :=
  slot_step (fr := at' 0 (Duo.env0 n) [r]) (b := main) (i := iSlot) rfl rfl rfl rfl

theorem step_store (n : Int) {x : BitVec 64} (h : m.reach x 8 true = none) :
    Ir.step F mod c ⟨[at' 1 (env1 n x) rs], m⟩ = .next ⟨[at' 2 (env1 n x) rs], m.write x (types.store 0 (.int n))⟩ := by
  have h1 : ∀ e : Env, Ir.step F mod c ⟨[at' 1 e rs], m⟩ =
      Ir.stepAct mod c (at' 1 e rs) [] m iStore (Ir.storeAt types m (e.val 1).word 0 (e.val 0)) := fun _ => rfl
  rw [h1, val1, val10]
  unfold Ir.storeAt
  rw [show m.reach (Val.addr x).word (types.lay 0).size true = none from h]
  rfl

theorem step_load (n : Int) {x : BitVec 64} (v : Val) (h : m.reach x 8 false = none) :
    Ir.step F mod c ⟨[at' 3 (env2 n x v) rs], m⟩ =
      .next ⟨[at' 4 ((env2 n x v).insert 3 (types.load 0 (m.raw x c.fill))) rs], m⟩ := by
  have h1 : ∀ e : Env, Ir.step F mod c ⟨[at' 3 e rs], m⟩ =
      Ir.stepAct mod c (at' 3 e rs) [] m iLoad (Ir.loadAt types m c.fill (e.val 1).word 0) := fun _ => rfl
  rw [h1, val21]
  unfold Ir.loadAt
  rw [show m.reach (Val.addr x).word (types.lay 0).size false = none from h]
  rfl

theorem step_ret (e : Env) (v : Val) :
    Ir.step F mod c ⟨[at' 4 (e.insert 3 v) rs], m⟩ = .fin (.ret (some v) (m.close rs)) := by
  have h : ∀ e : Env, Ir.step F mod c ⟨[at' 4 e rs], m⟩ = .fin (.ret (some (e.val 3)) (m.close rs)) := fun _ => rfl
  rw [h]
  simp [Ir.Env.val, Std.TreeMap.getD_insert]

theorem at_call (n : Int) (hn : (Ir.IT.mk false 64).fits n = true) (x : BitVec 64) :
    AtCall F mod ⟨[at' 2 (env1 n x) rs], m⟩ 1 [.addr x, .int n] (.reg 2) [at' 3 (env1 n x) rs] := by
  have ha : ∀ (e : Env) (fill : Ir.Raw), Ir.act F mod.tab m fill iCall.op iCall.ty iCall.tys
      (iCall.args.map (Ir.opnd F mod.tab e)) = .call 1 [e.val 1, e.val 0] false := fun _ _ => rfl
  refine atCall_of (fr := at' 2 (env1 n x) rs) (i := iCall) (b := main) (st := false) (G := bump) rfl rfl (by decide)
    (fun fill => ?_) rfl rfl ?_
  · have h := ha (env1 n x) fill
    rw [val1, val10] at h
    exact h
  · show (true && ((Ir.IT.mk false 64).fits n && true)) && true = true
    rw [hn]; rfl

end Source

theorem reach_live {m : Mem} {r : Region} (hr : r ∈ m.live) (hk : r.kind = .slot) {n : Nat} (hn : r.size = n) (w : Bool) :
    m.reach r.base n w = none := by
  unfold Ir.Mem.reach
  split
  · rfl
  · rw [ite_eq_left]
    refine List.any_eq_true.mpr ⟨r, hr, ?_⟩
    have h1 : r.has r.base n = true := by
      unfold Ir.Region.has
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    rw [h1, hk]
    cases w <;> rfl

section Steps

variable {c : Code} {a : X64.State} {pc : BitVec 64} {n : Nat}

theorem do_load {r q : X64.Reg} {d v : BitVec 64} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (.alu (.mov .q (.reg r) (.mem ⟨.reg q, none, d⟩)), n))
    (h : X64.load64 a.mem (a.gprs q + d) = some v) :
    ∃ b, Did a b (pc + BitVec.ofNat 64 n) (upd a.gprs r v) a.mem := by
  refine ⟨_, Did.of hc hpc hd (b := { a with gprs := _, rip := _, mem := _ }) ?_⟩
  rw [← BitVec.add_zero (a.gprs q)] at h
  show (a.readMem .q (a.gprs q + 0#64 + d) >>= fun v => pure ((a.writeReg r .q v).go (pc + BitVec.ofNat 64 n)) :
    X64.Exec X64.State) = _
  rw [read_ok h]
  rfl

theorem do_lea {r q : X64.Reg} {d : BitVec 64} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (.alu (.lea .q r ⟨.reg q, none, d⟩), n)) :
    ∃ b, Did a b (pc + BitVec.ofNat 64 n) (upd a.gprs r (a.gprs q + d)) a.mem := by
  refine ⟨_, Did.of hc hpc hd (b := { a with gprs := _, rip := _, mem := _ }) ?_⟩
  conv => rhs; rw [← BitVec.add_zero (a.gprs q)]
  rfl

end Steps

end Leaf.Once

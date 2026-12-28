import Leaf.CallTurn
import A64Leaf.WitnessMem

set_option autoImplicit false

namespace Leaf.Duo

open Ir (World Module Mem Val FnId Env Fixed Choice)
open A64Leaf (Code TrapEnv ValRep)
open X64Leaf (CodeLoaded calleeSaved savable decodeAt)
open Leaf.X

def types : Ir.Types where
  keys := #[.int false .w64, .bool]
  shapes := #[none, none]
  lays := #[⟨8, 8, []⟩, ⟨1, 1, []⟩]

def head (n : Nat) (path : String) : Ir.Head where
  name := { id := [n], unchecked := false }
  path := path
  gargs := []
  params := [0]
  ret := some 0
  needs := []
  symbol := none
  library := none
  variadic := false
  known := false
  altstack := false
  unbuilt := false
  site := none
  hasBody := true

def inst (res : Ir.Vid) (op : Ir.Op) (ty : Ir.Ty) (args : List Ir.Opnd) (tys : List (Option Ir.Ty)) : Ir.Inst :=
  { res := some res, op := op, ty := some ty, args := args, tys := tys, site := none }

def u (z : Int) : Ir.Opnd := .int z (some 0)

def isZero : Ir.Block where
  params := [(0, 0)]
  insts := #[inst 1 (.total .eq) 1 [.val 0, u 0] [some 0, some 0]]
  term := .cbr (.val 1) ⟨1, []⟩ ⟨2, []⟩

def less : Ir.Inst := inst 2 (.total .subWrap) 0 [.val 0, u 1] [some 0, some 0]

def f : Ir.Fn where
  head := head 0 "main.f"
  claims := []
  body := some #[isZero, { params := [], insts := #[], term := .ret (some (u 0)) },
    { params := []
      insts := #[less, inst 3 (.call 1) 0 [.val 2] [some 0], inst 4 (.total .addWrap) 0 [.val 0, .val 3] [some 0, some 0]]
      term := .ret (some (.val 4)) }]

def g : Ir.Fn where
  head := head 1 "main.g"
  claims := []
  body := some #[isZero, { params := [], insts := #[], term := .ret (some (u 1)) },
    { params := [], insts := #[less, inst 3 (.call 0) 0 [.val 2] [some 0]], term := .ret (some (.val 3)) }]

def duo : Module where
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
  fns := #[some f, some g]

def bytesF : List UInt8 := [
  0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xec, 0x10, 0x48, 0x89, 0x7d, 0xf8, 0x48, 0x85, 0xff, 0x74,
  0x0f, 0x48, 0x83, 0xef, 0x01, 0xe8, 0x16, 0x00, 0x00, 0x00, 0x48, 0x03, 0x45, 0xf8, 0xc9, 0xc3,
  0x31, 0xc0, 0xc9, 0xc3]

def pad : List UInt8 := List.replicate 12 0xcc

def bytesG : List UInt8 := [
  0x55, 0x48, 0x89, 0xe5, 0x48, 0x85, 0xff, 0x74, 0x0b, 0x48, 0x83, 0xef, 0x01, 0xe8, 0xbe, 0xff,
  0xff, 0xff, 0xc9, 0xc3, 0xb8, 0x01, 0x00, 0x00, 0x00, 0xc9, 0xc3]

def code : Code where
  base := 0x401000#64
  bytes := ⟨(bytesF ++ pad ++ bytesG).toArray⟩

def body : FnId → Code
  | 0 => { base := 0x401000#64, bytes := ⟨bytesF.toArray⟩ }
  | _ => { base := 0x401030#64, bytes := ⟨bytesG.toArray⟩ }

def abi : Abi X64.Reg where
  args := [[.reg X64.Reg.rdi]]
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
  size := fun f => if f = 0 then 32 else 16
  own := fun f => if f = 0 then 16 else 8
  abi := fun _ => abi
  loops := fun _ => false

def calls : FnId → List FnId
  | 0 => [1]
  | _ => [0]

section Source

variable {F : Fixed} {c : Choice} {m : Mem}

def one (fn : FnId) (blk pos : Nat) (e : Env) : Ir.Frame := ⟨fn, blk, pos, e, [], .none⟩

def env0 (n : Int) : Env := Ir.bind [(0, 0)] [.int n] ∅

def env1 (n : Int) : Env := (env0 n).insert 1 (.bool ((Val.int n).same (.int 0)))

def wrap (z : Int) : Int := (Ir.IT.mk false 64).wrap z

def env2 (n : Int) : Env := (env1 n).insert 2 (.int (wrap (n - 1)))

def env3 (n : Int) (v : Val) : Env := (env2 n).insert 3 v

def env4 (n : Int) (z : Int) : Env := (env3 n (.int z)).insert 4 (.int (wrap (n + z)))

theorem val0 (n : Int) : (env0 n).val 0 = .int n := by
  simp [env0, Ir.bind, Ir.Env.val, Std.TreeMap.getD_insert]

theorem val1 (n : Int) : (env1 n).val 1 = .bool ((Val.int n).same (.int 0)) := by
  simp [env1, Ir.Env.val, Std.TreeMap.getD_insert]

theorem val10 (n : Int) : (env1 n).val 0 = .int n := by
  have h := val0 n
  unfold Ir.Env.val at h
  simp [env1, Ir.Env.val, Std.TreeMap.getD_insert, h]

theorem val2 (n : Int) : (env2 n).val 2 = .int (wrap (n - 1)) := by
  simp [env2, Ir.Env.val, Std.TreeMap.getD_insert]

theorem val20 (n : Int) : (env2 n).val 0 = .int n := by
  have h := val10 n
  unfold Ir.Env.val at h
  simp [env2, Ir.Env.val, Std.TreeMap.getD_insert, h]

theorem val3 (n : Int) (v : Val) : (env3 n v).val 3 = v := by
  simp [env3, Ir.Env.val, Std.TreeMap.getD_insert]

theorem val30 (n : Int) (v : Val) : (env3 n v).val 0 = .int n := by
  have h := val20 n
  unfold Ir.Env.val at h
  simp [env3, Ir.Env.val, Std.TreeMap.getD_insert, h]

theorem val4 (n z : Int) : (env4 n z).val 4 = .int (wrap (n + z)) := by
  simp [env4, Ir.Env.val, Std.TreeMap.getD_insert]

theorem same_zero (n : Int) : (Val.int n).same (.int 0) = (n == 0) := rfl

theorem close_nil (m : Mem) : m.close [] = m := by
  show Mem.mk m.bytes (m.live.filter fun x => decide (x ∉ [])) m.thread = m
  rw [List.filter_eq_self.mpr fun x _ => decide_eq_true List.not_mem_nil]

theorem start_f (n : Int) (hs : c.slots = []) : Ir.start duo c 0 [.int n] m = some ⟨[one 0 0 0 (env0 n)], m⟩ := by
  unfold Ir.start Ir.enter
  rw [show duo.block? 0 0 = some isZero from rfl]
  dsimp only
  rw [show Ir.slotLays duo.tab.types isZero = [] from rfl, hs]
  rfl

theorem start_g (n : Int) (hs : c.slots = []) : Ir.start duo c 1 [.int n] m = some ⟨[one 1 0 0 (env0 n)], m⟩ := by
  unfold Ir.start Ir.enter
  rw [show duo.block? 1 0 = some isZero from rfl]
  dsimp only
  rw [show Ir.slotLays duo.tab.types isZero = [] from rfl, hs]
  rfl

theorem step_eq (fn : FnId) (hf : fn = 0 ∨ fn = 1) (n : Int) :
    Ir.step F duo c ⟨[one fn 0 0 (env0 n)], m⟩ = .next ⟨[one fn 0 1 (env1 n)], m⟩ := by
  have h : ∀ e : Env, Ir.step F duo c ⟨[one fn 0 0 e], m⟩ =
      .next ⟨[one fn 0 1 (e.insert 1 (.bool ((e.val 0).same (.int 0))))], m⟩ := by
    rcases hf with rfl | rfl <;> exact fun _ => rfl
  rw [h, val0]
  rfl

theorem step_cbr (fn : FnId) (hf : fn = 0 ∨ fn = 1) (n : Int) :
    Ir.step F duo c ⟨[one fn 0 1 (env1 n)], m⟩ = .next ⟨[one fn (if n = 0 then 1 else 2) 0 (env1 n)], m⟩ := by
  have h : ∀ e : Env, Ir.step F duo c ⟨[one fn 0 1 e], m⟩ =
      Ir.jump F duo (one fn 0 1 e) [] m (if (e.val 1).isTrue then ⟨1, []⟩ else ⟨2, []⟩) := by
    rcases hf with rfl | rfl <;> exact fun _ => rfl
  rw [h, val1, same_zero]
  by_cases hn : n = 0
  · subst hn
    rcases hf with rfl | rfl <;> rfl
  · have : (n == 0) = false := by simpa using hn
    rw [this, ite_eq_right hn]
    rcases hf with rfl | rfl <;> rfl

theorem step_sub (fn : FnId) (hf : fn = 0 ∨ fn = 1) (n : Int) :
    Ir.step F duo c ⟨[one fn 2 0 (env1 n)], m⟩ = .next ⟨[one fn 2 1 (env2 n)], m⟩ := by
  have h : ∀ e : Env, Ir.step F duo c ⟨[one fn 2 0 e], m⟩ =
      .next ⟨[one fn 2 1 (e.insert 2 (.int (wrap ((e.val 0).toInt - 1))))], m⟩ := by
    rcases hf with rfl | rfl <;> exact fun _ => rfl
  rw [h, val10]
  rfl

theorem step_add (n z : Int) :
    Ir.step F duo c ⟨[one 0 2 2 (env3 n (.int z))], m⟩ = .next ⟨[one 0 2 3 (env4 n z)], m⟩ := by
  have h : ∀ e : Env, Ir.step F duo c ⟨[one 0 2 2 e], m⟩ =
      .next ⟨[one 0 2 3 (e.insert 4 (.int (wrap ((e.val 0).toInt + (e.val 3).toInt))))], m⟩ := fun _ => rfl
  rw [h, val30, val3]
  rfl

theorem step_ret0 (e : Env) : Ir.step F duo c ⟨[one 0 1 0 e], m⟩ = .fin (.ret (some (.int 0)) m) := by
  have h : Ir.step F duo c ⟨[one 0 1 0 e], m⟩ = .fin (.ret (some (.int 0)) (m.close [])) := rfl
  rw [h, close_nil]

theorem step_ret1 (e : Env) : Ir.step F duo c ⟨[one 1 1 0 e], m⟩ = .fin (.ret (some (.int 1)) m) := by
  have h : Ir.step F duo c ⟨[one 1 1 0 e], m⟩ = .fin (.ret (some (.int 1)) (m.close [])) := rfl
  rw [h, close_nil]

theorem step_retf (n z : Int) :
    Ir.step F duo c ⟨[one 0 2 3 (env4 n z)], m⟩ = .fin (.ret (some (.int (wrap (n + z)))) m) := by
  have h : ∀ e : Env, Ir.step F duo c ⟨[one 0 2 3 e], m⟩ = .fin (.ret (some (e.val 4)) (m.close [])) := fun _ => rfl
  rw [h, val4, close_nil]

theorem step_retg (n : Int) (v : Val) :
    Ir.step F duo c ⟨[one 1 2 2 (env3 n v)], m⟩ = .fin (.ret (some v) m) := by
  have h : ∀ e : Env, Ir.step F duo c ⟨[one 1 2 2 e], m⟩ = .fin (.ret (some (e.val 3)) (m.close [])) := fun _ => rfl
  rw [h, val3, close_nil]

theorem fits_wrap (z : Int) : (Ir.IT.mk false 64).fits (wrap z) = true :=
  A64Leaf.int_wrap_fits _ (by decide) _

theorem at_call (fn : FnId) (hf : fn = 0 ∨ fn = 1) (n : Int) :
    AtCall F duo ⟨[one fn 2 1 (env2 n)], m⟩ (1 - fn) [.int (wrap (n - 1))] (.reg 3) [one fn 2 2 (env2 n)] := by
  have hfit : ∀ h : Ir.Head, h.params = [0] → h.ret = some 0 →
      h.fits duo.tab.types [.int (wrap (n - 1))] (some 0) = true := by
    intro h h1 h2
    unfold Ir.Head.fits
    rw [h1, h2]
    show ((Ir.IT.mk false 64).fits (wrap (n - 1)) && true) && true = true
    rw [fits_wrap]; rfl
  have ha : ∀ (e : Env) (q : FnId) (fill : Ir.Raw), Ir.act F duo.tab m fill (.call q) (some 0) [some 0]
      ([Ir.Opnd.val 2].map (Ir.opnd F duo.tab e)) = .call q [e.val 2] false := fun _ _ _ => rfl
  rcases hf with rfl | rfl
  · refine atCall_of (fr := one 0 2 1 (env2 n)) (i := inst 3 (.call 1) 0 [.val 2] [some 0]) (st := false) (G := g)
      rfl rfl (by decide) (fun fill => ?_) rfl rfl (hfit _ rfl rfl)
    have h := ha (env2 n) 1 fill
    rw [val2] at h
    exact h
  · refine atCall_of (fr := one 1 2 1 (env2 n)) (i := inst 3 (.call 0) 0 [.val 2] [some 0]) (st := false) (G := f)
      rfl rfl (by decide) (fun fill => ?_) rfl rfl (hfit _ rfl rfl)
    have h := ha (env2 n) 0 fill
    rw [val2] at h
    exact h

end Source

theorem ofInt_wrap (z : Int) : BitVec.ofInt 64 (wrap z) = BitVec.ofInt 64 z := by
  have h : wrap z = z % 2 ^ 64 := by
    show ((z % ((2 ^ 64 : Nat) : Int)).toNat : Int) = _
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))]
    rfl
  rw [h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  omega

theorem fits_range {n : Int} (h : (Ir.IT.mk false 64).fits n = true) : 0 ≤ n ∧ n < 2 ^ 64 := by
  unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi at h
  simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem zero_iff {n : Int} (h : (Ir.IT.mk false 64).fits n = true) : BitVec.ofInt 64 n = 0#64 ↔ n = 0 := by
  have hr := fits_range h
  constructor
  · intro e
    have e := congrArg BitVec.toNat e
    rw [BitVec.toNat_ofInt] at e
    simp at e
    omega
  · rintro rfl; rfl

theorem sub_one (n : Int) : BitVec.ofInt 64 n - 1#64 = BitVec.ofInt 64 (wrap (n - 1)) := by
  rw [ofInt_wrap]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofInt, BitVec.toNat_ofInt]
  simp
  omega

theorem add_wrap (n z : Int) : BitVec.ofInt 64 z + BitVec.ofInt 64 n = BitVec.ofInt 64 (wrap (n + z)) := by
  rw [ofInt_wrap, Int.add_comm, BitVec.ofInt_add]

theorem rep_int {v : Val} {w : BitVec 64} (h : ValRep types 0 v w) :
    ∃ z, v = .int z ∧ (Ir.IT.mk false 64).fits z = true ∧ w = BitVec.ofInt 64 z := by
  cases v with
  | int z => exact ⟨z, rfl, h.1, h.2⟩
  | _ => exact h.elim

theorem int_rep {z : Int} (h : (Ir.IT.mk false 64).fits z = true) : ValRep types 0 (.int z) (BitVec.ofInt 64 z) := ⟨h, rfl⟩

section Machine

variable {lo hi guard : Nat} {fn : FnId} {args : List Val} {m0 m : Mem} {a0 a : X64.State} {W : World}

theorem head_eq (hf : fn = 0 ∨ fn = 1) : ∃ h, duo.head? fn = some h ∧ h.params = [0] ∧ h.ret = some 0 := by
  rcases hf with rfl | rfl <;> exact ⟨_, rfl, rfl, rfl⟩

theorem enter_arg (hf : fn = 0 ∨ fn = 1) (E : Enter (prog lo hi guard) duo fn args m0 a0) :
    ∃ n, args = [.int n] ∧ (Ir.IT.mk false 64).fits n = true ∧ a0.gprs X64.Reg.rdi = BitVec.ofInt 64 n := by
  obtain ⟨h, b, h1, _, _, _, _, h2⟩ := E.head
  obtain ⟨h', h3, h4, _⟩ := head_eq hf
  rw [h1] at h3
  cases h3
  rw [h4] at h2
  obtain ⟨h5, _, h6⟩ := h2
  match args, h5 with
  | [v], _ =>
    obtain ⟨w, h7, h8⟩ := (held_scalar (T := types) (t := 0) rfl).mp (h6 0 0 v [.reg X64.Reg.rdi] rfl rfl rfl)
    cases h7
    obtain ⟨z, rfl, h9, h10⟩ := rep_int h8
    exact ⟨z, rfl, h9, h10⟩

theorem enter_of (hf : fn = 0 ∨ fn = 1) {z : Int} {r : BitVec 64} (hz : (Ir.IT.mk false 64).fits z = true)
    (hpc : a.rip = (body fn).base) (hal : (sp a).toNat % 16 = 8) (hlo : lo ≤ (sp a).toNat) (hhi : (sp a).toNat + 8 ≤ hi)
    (hm : MemOk (prog lo hi guard) ((sp a).toNat + 8) m a.mem) (hr : X64.load64 a.mem (sp a) = some r)
    (hb : (body fn).inBounds r 1 = false) (hd : a.gprs X64.Reg.rdi = BitVec.ofInt 64 z)
    (ht : Block m a) :
    Enter (prog lo hi guard) duo fn [.int z] m a where
  head := by
    have hh : ArgsHeld (place a) types [0] [.int z] abi.args := by
      refine ⟨rfl, rfl, fun k t v p h1 h2 h3 => ?_⟩
      match k with
      | 0 =>
        cases h1; cases h2; cases h3
        exact (held_scalar rfl).mpr ⟨_, rfl, by rw [hd]; exact int_rep hz⟩
      | k + 1 => cases h1
    rcases hf with rfl | rfl <;> exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, hh⟩
  typed := by
    have ht : ∀ (i t : Nat) (v : Val), [0][i]? = some t → [Val.int z][i]? = some v → duo.tab.types.ok t v := by
      intro i t v h1 h2
      match i with
      | 0 => cases h1; cases h2; exact hz
      | i + 1 => cases h1
    rcases hf with rfl | rfl <;> exact ⟨_, rfl, rfl, ht⟩
  pc := hpc
  align := hal
  low := hlo
  high := hhi
  mem := hm
  back _ q hq := by rw [hr] at hq; cases hq; exact hb
  out := ⟨fun _ h => (nomatch h), fun _ ⟨_, h, _⟩ => (nomatch h)⟩
  block := ht

theorem places : Places abi := ⟨by decide, by
  intro q hq off ho
  cases List.mem_singleton.mp hq
  cases List.mem_singleton.mp ho⟩

theorem takes (hf : fn = 0 ∨ fn = 1) {z : Int} (hz : (Ir.IT.mk false 64).fits z = true)
    (hd : a.gprs X64.Reg.rdi = BitVec.ofInt 64 z) : Takes duo abi fn [.int z] a where
  head := by
    have hh : ArgsHeld (sent a) types [0] [.int z] abi.args := by
      refine ⟨rfl, rfl, fun k t v p h1 h2 h3 => ?_⟩
      match k with
      | 0 =>
        cases h1; cases h2; cases h3
        exact (held_scalar rfl).mpr ⟨_, rfl, by rw [hd]; exact int_rep hz⟩
      | k + 1 => cases h1
    rcases hf with rfl | rfl <;> exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, hh⟩
  typed := by
    have ht : ∀ (i t : Nat) (v : Val), [0][i]? = some t → [Val.int z][i]? = some v → duo.tab.types.ok t v := by
      intro i t v h1 h2
      match i with
      | 0 => cases h1; cases h2; exact hz
      | i + 1 => cases h1
    rcases hf with rfl | rfl <;> exact ⟨_, rfl, rfl, ht⟩

theorem value_of (hf : fn = 0 ∨ fn = 1) {z : Int} (hz : (Ir.IT.mk false 64).fits z = true)
    (ha : a.gprs X64.Reg.rax = BitVec.ofInt 64 z) (b : X64.State)
    (hb : ∀ r, r ≠ X64.Reg.rsp → r ≠ X64.Reg.rbp → b.gprs r = a.gprs r) :
    ∃ h, duo.head? fn = some h ∧ match h.ret, some (Val.int z) with
      | none, none => True
      | some t, some v => match ((prog lo hi guard).abi fn).out with
        | none => Held (fun r => some (b.gprs r)) duo.tab.types t v ((prog lo hi guard).abi fn).ret
        | some r => b.gprs X64.Reg.rax = a0.gprs r ∧ duo.tab.types.ok t v ∧
            ImageAt b.mem (duo.tab.types.store t v) (a0.gprs r)
      | _, _ => False := by
  have h1 : Held (fun r => some (b.gprs r)) types 0 (.int z) [X64.Reg.rax] :=
    (held_scalar rfl).mpr ⟨_, rfl, by rw [hb _ (by decide) (by decide), ha]; exact int_rep hz⟩
  rcases hf with rfl | rfl <;> exact ⟨_, rfl, h1⟩

theorem back_int {v : Option Val} {b : X64.State} (hf : fn = 0 ∨ fn = 1) {f : FnId} {ret : BitVec 64}
    (L : Back (prog lo hi guard) duo f fn [] m0 a0 a ret v m b) :
    ∃ z, v = some (.int z) ∧ (Ir.IT.mk false 64).fits z = true ∧ b.gprs X64.Reg.rax = BitVec.ofInt 64 z := by
  obtain ⟨h, h1, h2⟩ := L.value
  obtain ⟨h', h3, _, h4⟩ := head_eq hf
  rw [h1] at h3
  cases h3
  rw [h4] at h2
  cases v with
  | none => exact h2.elim
  | some v =>
    obtain ⟨w, h5, h6⟩ := (held_scalar (T := types) (t := 0) (read := fun r => some (b.gprs r)) rfl).mp h2
    cases h5
    obtain ⟨z, rfl, h7, h8⟩ := rep_int h6
    exact ⟨z, rfl, h7, h8⟩

theorem prog_ok (h1 : 4096 ≤ guard) (h2 : guard ≤ lo) (h3 : hi < 2 ^ 64) (h4 : 0x402000 + guard ≤ lo ∨ hi ≤ 0x401000) :
    (prog lo hi guard).Ok where
  fits := by show 0x401000 + 75 ≤ 2 ^ 64; decide
  hi := h3
  guard := h1
  low := h2
  apart := by
    show 0x401000 + 75 + guard ≤ lo ∨ hi ≤ 0x401000
    omega
  named := fun _ h => by cases h

theorem done0 {n : Int} (hf : fn = 0 ∨ fn = 1) (hn : n = 0) :
    Ir.Ends W duo ⟨[one fn 0 0 (env0 n)], m⟩ [] (.ret (some (.int (if fn = 0 then 0 else 1))) m) := by
  let c : Choice := ⟨false, [], fun _ => 0⟩
  have h1 := step_eq (F := W.toFixed) (c := c) (m := m) fn hf n
  have h2 := step_cbr (F := W.toFixed) (c := c) (m := m) fn hf n
  rw [ite_eq_left hn] at h2
  refine ⟨_, c, .more (tr := []) (.silent h1) (.more (tr := []) (.silent h2) (.here _)), ?_⟩
  rcases hf with rfl | rfl
  · exact step_ret0 _
  · exact step_ret1 _

theorem to_call {n : Int} (hf : fn = 0 ∨ fn = 1) (hn : n ≠ 0) :
    Ir.Runs W duo ⟨[one fn 0 0 (env0 n)], m⟩ [] ⟨[one fn 2 1 (env2 n)], m⟩ := by
  let c : Choice := ⟨false, [], fun _ => 0⟩
  have h1 := step_eq (F := W.toFixed) (c := c) (m := m) fn hf n
  have h2 := step_cbr (F := W.toFixed) (c := c) (m := m) fn hf n
  rw [ite_eq_right hn] at h2
  have h3 := step_sub (F := W.toFixed) (c := c) (m := m) fn hf n
  exact .more (tr := []) (.silent h1) (.more (tr := []) (.silent h2) (.more (tr := []) (.silent h3) (.here _)))

end Machine

end Leaf.Duo

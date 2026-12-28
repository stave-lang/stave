import Leaf.SlotOnceRun

set_option autoImplicit false

namespace Leaf.Once

open Ir (World Module Mem Val FnId Env Fixed Choice Region Lay)
open A64Leaf (Code TrapEnv ValRep)
open X64Leaf (CodeLoaded calleeSaved savable decodeAt)
open Leaf.X

namespace At

theorem b0 : decodeAt code 0x416020#64 = some (.mem (.push (.reg X64.Reg.rbp)), 1) := by decide +kernel
theorem b1 : decodeAt code 0x416021#64 = some (.alu (.mov .q (.reg X64.Reg.rbp) (.reg X64.Reg.rsp)), 3) := by decide +kernel
theorem b4 : decodeAt code 0x416024#64 = some (.alu (.bin .sub .q (.reg X64.Reg.rsp) (.imm 16#64)), 4) := by decide +kernel
theorem b8 : decodeAt code 0x416028#64 =
    some (.alu (.mov .q (.mem ⟨.reg X64.Reg.rbp, none, 0xfffffffffffffff8#64⟩) (.reg X64.Reg.rbx)), 4) := by decide +kernel
theorem bc : decodeAt code 0x41602c#64 = some (.alu (.mov .q (.reg X64.Reg.r9) (.reg X64.Reg.rdi)), 3) := by decide +kernel
theorem bf : decodeAt code 0x41602f#64 = some (.alu (.mov .q (.reg X64.Reg.rbx) (.reg X64.Reg.rsi)), 3) := by decide +kernel
theorem b12 : decodeAt code 0x416032#64 = some (.alu (.bin .test .q (.reg X64.Reg.rbx) (.reg X64.Reg.rbx)), 3) := by decide +kernel
theorem b15 : decodeAt code 0x416035#64 = some (.flow (.jcc .e 0x1d#64), 2) := by decide +kernel
theorem b17 : decodeAt code 0x416037#64 =
    some (.alu (.bin .add .q (.mem ⟨.reg X64.Reg.r9, none, 0#64⟩) (.reg X64.Reg.rbx)), 3) := by decide +kernel
theorem b1a : decodeAt code 0x41603a#64 = some (.alu (.mov .q (.reg X64.Reg.rsi) (.reg X64.Reg.rbx)), 3) := by decide +kernel
theorem b1d : decodeAt code 0x41603d#64 = some (.alu (.bin .sub .q (.reg X64.Reg.rsi) (.imm 1#64)), 4) := by decide +kernel
theorem b21 : decodeAt code 0x416041#64 = some (.flow (.jcc .b 0x1d#64), 2) := by decide +kernel
theorem b23 : decodeAt code 0x416043#64 = some (.alu (.mov .q (.reg X64.Reg.rdi) (.reg X64.Reg.r9)), 3) := by decide +kernel
theorem b26 : decodeAt code 0x416046#64 = some (.flow (.call 0xffffffffffffffd5#64), 5) := by decide +kernel
theorem b2b : decodeAt code 0x41604b#64 = some (.alu (.bin .xor .q (.reg X64.Reg.rax) (.reg X64.Reg.rbx)), 3) := by decide +kernel
theorem b2e : decodeAt code 0x41604e#64 =
    some (.alu (.mov .q (.reg X64.Reg.rbx) (.mem ⟨.reg X64.Reg.rbp, none, 0xfffffffffffffff8#64⟩)), 4) := by decide +kernel
theorem b32 : decodeAt code 0x416052#64 = some (.mem .leave, 1) := by decide +kernel
theorem b33 : decodeAt code 0x416053#64 = some (.flow .ret, 1) := by decide +kernel
theorem b34 : decodeAt code 0x416054#64 =
    some (.alu (.mov .q (.reg X64.Reg.rsi) (.mem ⟨.reg X64.Reg.r9, none, 0#64⟩)), 3) := by decide +kernel
theorem b37 : decodeAt code 0x416057#64 = some (.alu (.mov .q (.reg X64.Reg.rax) (.reg X64.Reg.rsi)), 3) := by decide +kernel
theorem b3a : decodeAt code 0x41605a#64 =
    some (.alu (.mov .q (.reg X64.Reg.rbx) (.mem ⟨.reg X64.Reg.rbp, none, 0xfffffffffffffff8#64⟩)), 4) := by decide +kernel
theorem b3e : decodeAt code 0x41605e#64 = some (.mem .leave, 1) := by decide +kernel
theorem b3f : decodeAt code 0x41605f#64 = some (.flow .ret, 1) := by decide +kernel

end At

section Steps

variable {c : Code} {a : X64.State} {pc : BitVec 64} {n : Nat}

theorem do_addto {r q : X64.Reg} {v : BitVec 64} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (.alu (.bin .add .q (.mem ⟨.reg q, none, 0#64⟩) (.reg r)), n))
    (h : X64.load64 a.mem (a.gprs q) = some v) (hm : X64.mapped a.mem (a.gprs q) 8 = true) :
    ∃ b, Did a b (pc + BitVec.ofNat 64 n) a.gprs (X64.storeRaw a.mem .q (a.gprs q) (v + a.gprs r)) := by
  have e : a.gprs q + 0#64 + 0#64 = a.gprs q := by rw [BitVec.add_zero, BitVec.add_zero]
  refine ⟨_, Did.of hc hpc hd (b := { a with rip := _, flags := (X64.flagsAdd .q v (a.gprs r) false).2, mem := _ }) ?_⟩
  show (a.readMem .q (a.gprs q + 0#64 + 0#64) >>= fun x => a.writeMem .q (a.gprs q + 0#64 + 0#64) (X64.flagsAdd .q x (a.gprs r) false).1 >>=
    fun s => pure ({ s with flags := (X64.flagsAdd .q x (a.gprs r) false).2 }.go (pc + BitVec.ofNat 64 n)) : X64.Exec X64.State) = _
  rw [e, read_ok h]
  show (a.writeMem .q (a.gprs q) (X64.flagsAdd .q v (a.gprs r) false).1 >>= fun s =>
    pure ({ s with flags := (X64.flagsAdd .q v (a.gprs r) false).2 }.go (pc + BitVec.ofNat 64 n)) : X64.Exec X64.State) = _
  rw [write_ok hm, ← BitVec.add_zero (v + a.gprs r)]
  rfl

theorem do_less {r : X64.Reg} {v : BitVec 64} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (.alu (.bin .sub .q (.reg r) (.imm v)), n)) :
    ∃ b, Did a b (pc + BitVec.ofNat 64 n) (upd a.gprs r (a.gprs r - v)) a.mem ∧
      X64.holds .b b.flags = some (decide ((a.gprs r).toNat < v.toNat)) := by
  refine ⟨_, Did.of hc hpc hd (b := { a with gprs := _, rip := _, flags := (X64.flagsSub .q (a.gprs r) v false).2, mem := _ }) ?_, rfl⟩
  rw [← BitVec.sub_zero (a.gprs r - v)]
  rfl

theorem do_jb {rel : BitVec 64} {z : Bool} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (.flow (.jcc .b rel), n)) (h : X64.holds .b a.flags = some z) :
    ∃ b, Did a b (if z then pc + BitVec.ofNat 64 n + rel else pc + BitVec.ofNat 64 n) a.gprs a.mem := by
  refine ⟨_, Did.of hc hpc hd (b := { a with rip := _ }) ?_⟩
  show X64.execFlow a (pc + BitVec.ofNat 64 n) (.jcc .b rel) = _
  unfold X64.execFlow
  dsimp only
  rw [h]
  rfl

theorem do_xor {r q : X64.Reg} (hc : CodeLoaded c a.mem) (hpc : a.rip = pc)
    (hd : decodeAt c pc = some (.alu (.bin .xor .q (.reg r) (.reg q)), n)) :
    ∃ b, Did a b (pc + BitVec.ofNat 64 n) (upd a.gprs r (a.gprs r ^^^ a.gprs q)) a.mem :=
  ⟨_, Did.of hc hpc hd (b := { a with gprs := _, rip := _, flags := X64.flagsLogic .q (a.gprs r ^^^ a.gprs q), mem := _ }) rfl⟩

end Steps

section Source

variable {F : Fixed} {c : Choice} {m : Mem} {e : Env} {n z : Int} {p : BitVec 64}

def in' (blk pos : Nat) (e : Env) : Ir.Frame := ⟨1, blk, pos, e, [], .none⟩

theorem new_val (e : Env) (k : Nat) (v : Val) : Ir.Env.val (e.insert k v) k = v := by
  simp [Ir.Env.val, Std.TreeMap.getD_insert]

theorem old_val {e : Env} {k j : Nat} (v : Val) (h : k ≠ j) : Ir.Env.val (e.insert k v) j = e.val j := by
  simp [Ir.Env.val, Std.TreeMap.getD_insert, h]

theorem bump_eq (hn : e.val 1 = .int n) :
    Ir.step F mod c ⟨[in' 0 0 e], m⟩ = .next ⟨[in' 0 1 (e.insert 2 (.bool (n == 0)))], m⟩ := by
  have h : ∀ e : Env, Ir.step F mod c ⟨[in' 0 0 e], m⟩ =
      .next ⟨[in' 0 1 (e.insert 2 (.bool ((e.val 1).same (.int 0))))], m⟩ := fun _ => rfl
  rw [h, hn]
  rfl

theorem bump_cbr (b : Bool) :
    Ir.step F mod c ⟨[in' 0 1 (e.insert 2 (.bool b))], m⟩ = .next ⟨[in' (if b then 1 else 2) 0 (e.insert 2 (.bool b))], m⟩ := by
  have h : ∀ e : Env, Ir.step F mod c ⟨[in' 0 1 e], m⟩ =
      Ir.jump F mod (in' 0 1 e) [] m (if (e.val 2).isTrue then ⟨1, []⟩ else ⟨2, []⟩) := fun _ => rfl
  rw [h, new_val]
  cases b <;> rfl

theorem bump_read (hp : e.val 0 = .addr p) (h : m.reach p 8 false = none) :
    Ir.step F mod c ⟨[in' 1 0 e], m⟩ = .next ⟨[in' 1 1 (e.insert 3 (types.load 0 (m.raw p c.fill)))], m⟩ := by
  have h1 : ∀ e : Env, Ir.step F mod c ⟨[in' 1 0 e], m⟩ =
      Ir.stepAct mod c (in' 1 0 e) [] m (Duo.inst 3 .load 0 [.val 0] [some 1]) (Ir.loadAt types m c.fill (e.val 0).word 0) := fun _ => rfl
  rw [h1, hp]
  unfold Ir.loadAt
  rw [show m.reach (Val.addr p).word (types.lay 0).size false = none from h]
  rfl

theorem bump_unread {w : Ir.Wrong} (hp : e.val 0 = .addr p) (h : m.reach p 8 false = some w) :
    Ir.step F mod c ⟨[in' 1 0 e], m⟩ = .fin (.wrong w) := by
  have h1 : ∀ e : Env, Ir.step F mod c ⟨[in' 1 0 e], m⟩ =
      Ir.stepAct mod c (in' 1 0 e) [] m (Duo.inst 3 .load 0 [.val 0] [some 1]) (Ir.loadAt types m c.fill (e.val 0).word 0) := fun _ => rfl
  rw [h1, hp]
  unfold Ir.loadAt
  rw [show m.reach (Val.addr p).word (types.lay 0).size false = some w from h]
  rfl

theorem bump_done (v : Val) : Ir.step F mod c ⟨[in' 1 1 (e.insert 3 v)], m⟩ = .fin (.ret (some v) m) := by
  have h : ∀ e : Env, Ir.step F mod c ⟨[in' 1 1 e], m⟩ = .fin (.ret (some (e.val 3)) (m.close [])) := fun _ => rfl
  rw [h, new_val, Duo.close_nil]

theorem bump_get (hp : e.val 0 = .addr p) (h : m.reach p 8 false = none) :
    Ir.step F mod c ⟨[in' 2 0 e], m⟩ = .next ⟨[in' 2 1 (e.insert 4 (types.load 0 (m.raw p c.fill)))], m⟩ := by
  have h1 : ∀ e : Env, Ir.step F mod c ⟨[in' 2 0 e], m⟩ =
      Ir.stepAct mod c (in' 2 0 e) [] m (Duo.inst 4 .load 0 [.val 0] [some 1]) (Ir.loadAt types m c.fill (e.val 0).word 0) := fun _ => rfl
  rw [h1, hp]
  unfold Ir.loadAt
  rw [show m.reach (Val.addr p).word (types.lay 0).size false = none from h]
  rfl

theorem bump_unget {w : Ir.Wrong} (hp : e.val 0 = .addr p) (h : m.reach p 8 false = some w) :
    Ir.step F mod c ⟨[in' 2 0 e], m⟩ = .fin (.wrong w) := by
  have h1 : ∀ e : Env, Ir.step F mod c ⟨[in' 2 0 e], m⟩ =
      Ir.stepAct mod c (in' 2 0 e) [] m (Duo.inst 4 .load 0 [.val 0] [some 1]) (Ir.loadAt types m c.fill (e.val 0).word 0) := fun _ => rfl
  rw [h1, hp]
  unfold Ir.loadAt
  rw [show m.reach (Val.addr p).word (types.lay 0).size false = some w from h]
  rfl

theorem bump_sum (hn : e.val 1 = .int n) :
    Ir.step F mod c ⟨[in' 2 1 (e.insert 4 (.int z))], m⟩ =
      .next ⟨[in' 2 2 ((e.insert 4 (.int z)).insert 5 (.int (Duo.wrap (z + n))))], m⟩ := by
  have h : ∀ e : Env, Ir.step F mod c ⟨[in' 2 1 e], m⟩ =
      .next ⟨[in' 2 2 (e.insert 5 (.int (Duo.wrap ((e.val 4).toInt + (e.val 1).toInt))))], m⟩ := fun _ => rfl
  rw [h, new_val, old_val _ (by decide), hn]
  rfl

theorem bump_put (hp : e.val 0 = .addr p) (h : m.reach p 8 true = none) :
    Ir.step F mod c ⟨[in' 2 2 (e.insert 5 (.int z))], m⟩ =
      .next ⟨[in' 2 3 (e.insert 5 (.int z))], m.write p (types.store 0 (.int z))⟩ := by
  have h1 : ∀ e : Env, Ir.step F mod c ⟨[in' 2 2 e], m⟩ =
      Ir.stepAct mod c (in' 2 2 e) [] m (unit .store [.val 0, .val 5] [some 1, some 0]) (Ir.storeAt types m (e.val 0).word 0 (e.val 5)) :=
    fun _ => rfl
  rw [h1, new_val, old_val _ (by decide), hp]
  unfold Ir.storeAt
  rw [show m.reach (Val.addr p).word (types.lay 0).size true = none from h]
  rfl

theorem bump_unput {w : Ir.Wrong} (hp : e.val 0 = .addr p) (h : m.reach p 8 true = some w) :
    Ir.step F mod c ⟨[in' 2 2 (e.insert 5 (.int z))], m⟩ = .fin (.wrong w) := by
  have h1 : ∀ e : Env, Ir.step F mod c ⟨[in' 2 2 e], m⟩ =
      Ir.stepAct mod c (in' 2 2 e) [] m (unit .store [.val 0, .val 5] [some 1, some 0]) (Ir.storeAt types m (e.val 0).word 0 (e.val 5)) :=
    fun _ => rfl
  rw [h1, new_val, old_val _ (by decide), hp]
  unfold Ir.storeAt
  rw [show m.reach (Val.addr p).word (types.lay 0).size true = some w from h]
  rfl

theorem bump_less (hn : e.val 1 = .int n) (hf : (Ir.IT.mk false 64).fits (n - 1) = true) :
    Ir.step F mod c ⟨[in' 2 3 e], m⟩ = .next ⟨[in' 2 4 (e.insert 6 (.int (n - 1)))], m⟩ := by
  have h1 : ∀ e : Env, Ir.step F mod c ⟨[in' 2 3 e], m⟩ =
      Ir.stepAct mod c (in' 2 3 e) [] m { Duo.inst 6 (.arith .sub) 0 [.val 1, Duo.u 1] [some 0, some 0] with site := some 0 }
        (match (Ir.IT.mk false 64).keep ((e.val 1).toInt - 1) with | .ok z => .val (some (.int z)) m | .trap k => .trap k) := fun _ => rfl
  rw [h1, hn]
  unfold Ir.IT.keep
  rw [show (Ir.IT.mk false 64).fits ((Val.int n).toInt - 1) = true from hf]
  rfl

theorem bump_call (hp : e.val 0 = .addr p) (hf : (Ir.IT.mk false 64).fits z = true) :
    AtCall F mod ⟨[in' 2 4 (e.insert 6 (.int z))], m⟩ 1 [.addr p, .int z] (.reg 7) [in' 2 5 (e.insert 6 (.int z))] := by
  let i : Ir.Inst := Duo.inst 7 (.call 1) 0 [.val 0, .val 6] [some 1, some 0]
  have ha : ∀ (e : Env) (fill : Ir.Raw), Ir.act F mod.tab m fill i.op i.ty i.tys
      (i.args.map (Ir.opnd F mod.tab e)) = .call 1 [e.val 0, e.val 6] false := fun _ _ => rfl
  refine atCall_of (fr := in' 2 4 (e.insert 6 (.int z))) (i := i) (st := false) (G := bump) rfl rfl (by decide)
    (fun fill => ?_) rfl rfl ?_
  · have h := ha (e.insert 6 (.int z)) fill
    rw [new_val, old_val _ (by decide), hp] at h
    exact h
  · show (true && ((Ir.IT.mk false 64).fits z && true)) && true = true
    rw [hf]; rfl

def mix (z n : Int) : Int := Duo.wrap (Nat.xor ((Ir.IT.mk false 64).rep z) ((Ir.IT.mk false 64).rep n))

theorem bump_mix (hn : e.val 1 = .int n) :
    Ir.step F mod c ⟨[in' 2 5 (e.insert 7 (.int z))], m⟩ = .next ⟨[in' 2 6 ((e.insert 7 (.int z)).insert 8 (.int (mix z n)))], m⟩ := by
  have h : ∀ e : Env, Ir.step F mod c ⟨[in' 2 5 e], m⟩ =
      .next ⟨[in' 2 6 (e.insert 8 (.int (mix (e.val 7).toInt (e.val 1).toInt)))], m⟩ := fun _ => rfl
  rw [h, new_val, old_val _ (by decide), hn]
  rfl

theorem bump_last (v : Val) : Ir.step F mod c ⟨[in' 2 6 (e.insert 8 v)], m⟩ = .fin (.ret (some v) m) := by
  have h : ∀ e : Env, Ir.step F mod c ⟨[in' 2 6 e], m⟩ = .fin (.ret (some (e.val 8)) (m.close [])) := fun _ => rfl
  rw [h, new_val, Duo.close_nil]

end Source

theorem mix_word {z n : Int} (hz : (Ir.IT.mk false 64).fits z = true) (hn : (Ir.IT.mk false 64).fits n = true) :
    BitVec.ofInt 64 z ^^^ BitVec.ofInt 64 n = BitVec.ofInt 64 (mix z n) := by
  have h1 := Duo.fits_range hz
  have h2 := Duo.fits_range hn
  have e : ∀ x : Int, 0 ≤ x → x < 2 ^ 64 → (Ir.IT.mk false 64).rep x = (BitVec.ofInt 64 x).toNat := by
    intro x hx hx'
    rw [BitVec.toNat_ofInt]
    rfl
  unfold mix
  rw [Duo.ofInt_wrap, e z h1.1 h1.2, e n h2.1 h2.2]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_xor, BitVec.toNat_ofInt]
  have h3 : (BitVec.ofInt 64 z).toNat ^^^ (BitVec.ofInt 64 n).toNat < 2 ^ 64 :=
    Nat.xor_lt_two_pow (BitVec.ofInt 64 z).isLt (BitVec.ofInt 64 n).isLt
  show (BitVec.ofInt 64 z).toNat ^^^ (BitVec.ofInt 64 n).toNat =
    ((((BitVec.ofInt 64 z).toNat ^^^ (BitVec.ofInt 64 n).toNat : Nat) : Int) % ((2 ^ 64 : Nat) : Int)).toNat
  omega

theorem mix_fits (z n : Int) : (Ir.IT.mk false 64).fits (mix z n) = true := Duo.fits_wrap _

end Leaf.Once

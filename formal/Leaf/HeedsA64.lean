import Leaf.CloseOutside
import Leaf.CallA64

set_option autoImplicit false

namespace Leaf.A

open Ir (World Module Mem Val FnId Event Ask Sys)
open A64Leaf (readReg)

inductive Asking (a : A64.State) : Prop where
  | sys (imm : BitVec 16) : A64.step a = .trap (.svc imm) a → Asking a
  | atomic (op : A64.AtomicOp) (mw : A64.MemWidth) (ord : A64.MemOrder) (addr val cmp : BitVec 64) (rt rs rn : A64.Reg) :
      A64.step a = .ask (.atomic op mw ord addr val cmp rt rs rn) a → Asking a

theorem Asking.stays {a : A64.State} (h : Asking a) (b : A64.State) : A64.step a ≠ .next b := by
  intro e
  cases h with
  | sys _ h => rw [h] at e; cases e
  | atomic _ _ _ _ _ _ _ _ _ h => rw [h] at e; cases e

def sysRegs : List A64.Reg := [8#5, 0#5, 1#5, 2#5, 3#5, 4#5, 5#5]

def sysCount : Ask → Option Nat
  | .sys .syscall0 => some 1
  | .sys .syscall1 => some 2
  | .sys .syscall2 => some 3
  | .sys .syscall3 => some 4
  | .sys .syscall4 => some 5
  | .sys .syscall5 => some 6
  | .sys .syscall6 => some 7
  | _ => none

def atomicShape : Ask → Option (A64.MemWidth × Nat)
  | .sys .atomicLoadU32 => some (.w, 1)
  | .sys .atomicLoadU64 => some (.x, 1)
  | .sys .atomicXchgU32 | .sys .atomicAddU32 => some (.w, 2)
  | .sys .atomicXchgU64 | .sys .atomicAddU64 => some (.x, 2)
  | .sys .atomicCasU32 => some (.w, 3)
  | .sys .atomicCasU64 => some (.x, 3)
  | _ => none

def Word : Val → BitVec 64 → Prop
  | .int z, w => w = BitVec.ofInt 64 z
  | .addr x, w => w = x
  | _, _ => False

def LowWord (mw : A64.MemWidth) : Val → BitVec 64 → Prop
  | .int z, w => A64.maskMemWidth mw w = A64.maskMemWidth mw (BitVec.ofInt 64 z)
  | _, _ => False

def Operands (op : A64.AtomicOp) (mw : A64.MemWidth) (as : List Val) (val : BitVec 64) (a : A64.State) : Prop :=
  match op with
  | .load => as.length = 1
  | .store => as.length = 2 ∧ ∀ v, as[1]? = some v → LowWord mw v val
  | .ldaxr => (as.length = 2 ∧ ∀ v, as[1]? = some v → LowWord mw v (readReg a 2#5)) ∨
      (as.length = 3 ∧ (∀ v, as[1]? = some v → LowWord mw v (readReg a 3#5)) ∧
        ∀ v, as[2]? = some v → LowWord mw v (readReg a 2#5))
  | _ => False

def answerable (o : Ask) : Bool := (sysCount o).isSome || (atomicShape o).isSome

structure Names (o : Ask) (as : List Val) (a : A64.State) : Prop where
  known : answerable o = true
  sys : ∀ n, sysCount o = some n → as.length = n ∧ (∃ imm, A64.step a = .trap (.svc imm) a) ∧
    ∀ (k : Nat) (v : Val) (r : A64.Reg), as[k]? = some v → sysRegs[k]? = some r → Word v (readReg a r)
  atomic : ∀ mw n, atomicShape o = some (mw, n) → as.length = n ∧ ∃ op ord addr val cmp rt rs rn,
    A64.step a = .ask (.atomic op mw ord addr val cmp rt rs rn) a ∧ (∀ v, as[0]? = some v → Word v addr) ∧
      Operands op mw as val a

structure Heeds {H : Type} (Q : Ask → List Val → A64.State → Prop) (K : H → A64.State → Option (Event × A64.State × H)) :
    Prop where
  asks : ∀ {h a r}, K h a = some r → Asking a
  answers : ∀ {h a e b h'}, K h a = some (e, b, h') → Names e.op e.args a
  names : ∀ {o as a}, Q o as a → Names o as a

section Heard

variable {H : Type} {Q : Ask → List Val → A64.State → Prop} {K : H → A64.State → Option (Event × A64.State × H)}

theorem Heeds.sole (h : Heeds Q K) (P : Prog A64.Reg) (M : Module) : ((contract P M).heard H Q K).Sole :=
  (contract_sole P M).heard fun k b => (h.asks k).stays b

theorem Heeds.trace (h : Heeds Q K) {P : Prog A64.Reg} {M : Module} {a b : ((contract P M).heard H Q K).State}
    {tr : List Event}
    (g : Goes ((contract P M).heard H Q K) a tr b) : ∀ e ∈ tr, answerable e.op = true := by
  induction g with
  | here => intro e he; cases he
  | more _ _ ih => exact ih
  | talk h1 _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact (h.answers h1).known
    · exact ih e he

theorem Heeds.halts (h : Heeds Q K) {P : Prog A64.Reg} {M : Module} {o : Ask} {as : List Val} {m : Mem} {a : A64.State × H}
    (g : ((contract P M).heard H Q K).halt o as m a) : answerable o = true :=
  g.elim False.elim fun g => (h.names g.2.2).known

theorem close_heeds (h : Heeds Q K) {P : Prog A64.Reg} {W : World} {M : Module} {calls : FnId → List FnId}
    {fs given : List FnId} (runtime : ∀ f ∈ given, Meets ((contract P M).heard H Q K) W M f)
    (each : ∀ f ∈ fs, Meets (contract P M) W M f ∨ ∀ args m0 a0, (contract P M).enter f args m0 a0 →
      ∃ R, FnSim (contract P M) W M calls f args m0 a0 R)
    (closed : ∀ f ∈ fs, ∀ g ∈ calls f, g ∈ fs ∨ g ∈ given) :
    (∀ f ∈ fs, Meets ((contract P M).heard H Q K) W M f) ∧ ((contract P M).heard H Q K).Sole :=
  ⟨close_heard (fun _ _ _ h => h) runtime each closed, h.sole P M⟩

end Heard

theorem at_word {a : A64.State} {w : BitVec 32} {i : A64.Instr} (hal : A64.isAligned a.pc 4 = true)
    (hw : a.readU32 a.pc = some w) (hd : A64.decode w = some i) : A64.step a = A64.execInstr a w i := by
  unfold A64.step
  rw [hal, hw]
  dsimp only [Bool.not_true, Bool.false_eq_true, ite_false]
  rw [hd]
  rfl

theorem at_svc {a : A64.State} (hal : A64.isAligned a.pc 4 = true) (hw : a.readU32 a.pc = some 0xd4000001#32) :
    A64.step a = .trap (.svc 0#16) a := at_word hal hw (i := .svc 0#16) (by decide +kernel)

namespace Pid

def Q : Ask → List Val → A64.State → Prop := Names

def here (a : A64.State) : Bool :=
  A64.isAligned a.pc 4 && a.readU32 a.pc == some 0xd4000001#32 && readReg a 8#5 == 172#64

def K (pid : BitVec 64) (_ : Unit) (a : A64.State) : Option (Event × A64.State × Unit) :=
  if here a then some (⟨.sys .syscall0, [.int 172], [], []⟩, A64.advance (a.writeGpr 0#5 .x pid), ()) else none

theorem here_ok {a : A64.State} (h : here a = true) :
    A64.step a = .trap (.svc 0#16) a ∧ readReg a 8#5 = 172#64 := by
  unfold here at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨at_svc h.1.1 h.1.2, h.2⟩

theorem heeds (pid : BitVec 64) : Heeds Q (K pid) where
  asks {_ a _} h := by
    unfold K at h
    split at h
    · rename_i hc
      exact .sys _ (here_ok hc).1
    · cases h
  answers {_ a _ _ _} h := by
    unfold K at h
    split at h
    · rename_i hc
      cases h
      refine ⟨rfl, fun n hn => ?_, fun _ _ hn => nomatch hn⟩
      cases hn
      refine ⟨rfl, ⟨_, (here_ok hc).1⟩, fun k v r h1 h2 => ?_⟩
      match k with
      | 0 => cases h1; cases h2; exact (here_ok hc).2
      | k + 1 => cases h1
    · cases h
  names h := h

def ask : A64.State where
  gprs := fun i => if i.val = 8 then 172#64 else 0#64
  sp := 0#64
  pc := 0x401000#64
  nzcv := A64.Nzcv.zero
  mem := fun x => if x = 0x401000#64 then some 0x01#8 else if x = 0x401001#64 then some 0x00#8
    else if x = 0x401002#64 then some 0x00#8 else if x = 0x401003#64 then some 0xd4#8 else none
  sysregs := fun _ => 0#64

theorem answered : ∃ b, K 7#64 () ask = some (⟨.sys .syscall0, [.int 172], [], []⟩, b, ()) ∧ readReg b 0#5 = 7#64 ∧
    b.pc = 0x401004#64 := ⟨_, rfl, rfl, rfl⟩

def loud (_ : Unit) (a : A64.State) : Option (Event × A64.State × Unit) :=
  some (⟨.sys .syscall0, [.int 172], [], []⟩, a, ())

def still : A64.State := { ask with mem := fun x => if x = 0x401000#64 then some 0x1f#8 else if x = 0x401001#64 then some 0x20#8
    else if x = 0x401002#64 then some 0x03#8 else if x = 0x401003#64 then some 0xd5#8 else none }

theorem loud_refused : ¬ Heeds Q loud := by
  intro h
  exact (h.asks (h := ()) (a := still) rfl).stays (A64.advance still) rfl

theorem swapped_refused (pid : BitVec 64) : ¬ Heeds Q (fun (_ : Unit) a =>
    if here a then some (⟨.sys .syscall0, [.int 173], [], []⟩, A64.advance (a.writeGpr 0#5 .x pid), ()) else none) := by
  intro h
  have hn := (h.answers (h := ()) (a := ask) (h' := ()) (e := ⟨.sys .syscall0, [.int 173], [], []⟩) rfl).sys 1 rfl
  have hw : (172#64 : BitVec 64) = BitVec.ofInt 64 173 := hn.2.2 0 (.int 173) 8#5 rfl rfl
  exact absurd hw (by decide)

end Pid

namespace Bump

def there (a : A64.State) : Bool :=
  A64.isAligned a.pc 4 && a.readU32 a.pc == some 0xc85ffc20#32 && A64.isAligned (readReg a 1#5) 8

theorem there_ok {a : A64.State} (h : there a = true) :
    A64.step a = .ask (.atomic .ldaxr .x .acquire (readReg a 1#5) 0#64 0#64 0#5 A64.Reg.zr 1#5) a := by
  unfold there at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [at_word h.1.1 h.1.2 (i := .ldaxr .x 0#5 1#5) (by decide +kernel)]
  have h1 : A64.isAligned (a.readGprSp 1#5 .x) 8 = true := h.2
  show (if (1#5 == A64.Reg.sp && !A64.isAligned (a.readGprSp 1#5 .x) 16) = true then A64.StepOut.fault .spAlign a
    else if (!A64.isAligned (a.readGprSp 1#5 .x) 8) = true then .fault (.memAlign (a.readGprSp 1#5 .x)) a
    else .ask (.atomic .ldaxr .x .acquire (a.readGprSp 1#5 .x) 0#64 0#64 0#5 A64.Reg.zr 1#5) a) = _
  rw [h1]
  rfl

def K (_ : Unit) (a : A64.State) : Option (Event × A64.State × Unit) :=
  if there a then
    match X64.load64 a.mem (readReg a 1#5) with
    | some old => some (⟨.sys .atomicAddU64, [.addr (readReg a 1#5), .int (readReg a 2#5).toNat], Ir.bytes 8 old.toNat, []⟩,
        { a.writeGpr 0#5 .x old with pc := a.pc + 16#64, mem := X64.storeRaw a.mem .q (readReg a 1#5) (old + readReg a 2#5) }, ())
    | none => none
  else none

theorem heeds : Heeds Names K where
  asks {_ a _} h := by
    unfold K at h
    split at h
    · rename_i hc
      exact .atomic _ _ _ _ _ _ _ _ _ (there_ok hc)
    · cases h
  answers {_ a _ _ _} h := by
    unfold K at h
    split at h
    · rename_i hc
      split at h
      · cases h
        refine ⟨rfl, fun n hn => (by cases hn), fun mw n hn => ?_⟩
        cases hn
        refine ⟨rfl, _, _, _, _, _, _, _, _, there_ok hc, fun v hv => by cases hv; rfl, .inl ⟨rfl, fun v hv => ?_⟩⟩
        cases hv
        show readReg a 2#5 = BitVec.ofInt 64 ((readReg a 2#5).toNat : Int)
        rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · cases h
    · cases h
  names h := h

def ask : A64.State where
  gprs := fun i => if i.val = 1 then 0x500000#64 else if i.val = 2 then 3#64 else 0#64
  sp := 0#64
  pc := 0x401000#64
  nzcv := A64.Nzcv.zero
  mem := fun x => if x - 0x500000#64 < 8#64 then some (if x = 0x500000#64 then 4#8 else 0#8)
    else if x = 0x401000#64 then some 0x20#8 else if x = 0x401001#64 then some 0xfc#8
    else if x = 0x401002#64 then some 0x5f#8 else if x = 0x401003#64 then some 0xc8#8 else none
  sysregs := fun _ => 0#64

theorem answered : ∃ e b, K () ask = some (e, b, ()) ∧ e.op = .sys .atomicAddU64 ∧ readReg b 0#5 = 4#64 ∧
    b.mem 0x500000#64 = some 7#8 ∧ b.pc = 0x401010#64 := by
  refine ⟨_, _, rfl, rfl, ?_, ?_, rfl⟩ <;> decide

theorem other_place_refused : ¬ Names (.sys .atomicAddU64) [.addr 0x500008#64, .int 3] ask := by
  intro h
  obtain ⟨_, op, ord, addr, val, cmp, rt, rs, rn, h1, h2, _⟩ := h.atomic _ _ rfl
  rw [there_ok (a := ask) (by decide)] at h1
  cases h1
  have e : (0x500000#64 : BitVec 64) = 0x500008#64 := h2 _ rfl
  exact absurd e (by decide)

theorem other_count_refused : ¬ Names (.sys .atomicAddU64) [.addr 0x500000#64, .int 4] ask := by
  intro h
  obtain ⟨_, op, ord, addr, val, cmp, rt, rs, rn, h1, _, h3⟩ := h.atomic _ _ rfl
  rw [there_ok (a := ask) (by decide)] at h1
  cases h1
  rcases h3 with ⟨_, h3⟩ | ⟨h3, _⟩
  · have e : (3#64 : BitVec 64) = BitVec.ofInt 64 4 := h3 _ rfl
    exact absurd e (by decide)
  · cases h3

end Bump

end Leaf.A

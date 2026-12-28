import Leaf.CloseOutside
import Leaf.CallX64

set_option autoImplicit false

namespace Leaf.X

open Ir (World Module Mem Val FnId Event Ask Sys)

inductive Asking (a : X64.State) : Prop where
  | sys (rest : List (BitVec 8)) : X64.step a = .unmodeled (0x0f#8 :: 0x05#8 :: rest) a → Asking a
  | atomic (rest : List (BitVec 8)) : X64.step a = .unmodeled (0xf0#8 :: rest) a → Asking a

theorem Asking.stays {a : X64.State} (h : Asking a) (b : X64.State) : X64.step a ≠ .next b := by
  intro e
  cases h with
  | sys _ h => rw [h] at e; cases e
  | atomic _ h => rw [h] at e; cases e

def sysRegs : List X64.Reg := [0, 7, 6, 2, 10, 8, 9]

def sysCount : Ask → Option Nat
  | .sys .syscall0 => some 1
  | .sys .syscall1 => some 2
  | .sys .syscall2 => some 3
  | .sys .syscall3 => some 4
  | .sys .syscall4 => some 5
  | .sys .syscall5 => some 6
  | .sys .syscall6 => some 7
  | _ => none

def Word : Val → BitVec 64 → Prop
  | .int z, w => w = BitVec.ofInt 64 z
  | .addr x, w => w = x
  | _, _ => False

def lockText : Ask → Option (List (BitVec 8) × X64.Width × Nat)
  | .sys .atomicAddU32 => some ([0xf0#8, 0x0f#8, 0xc1#8, 0x01#8], .d, 2)
  | .sys .atomicAddU64 => some ([0xf0#8, 0x48#8, 0x0f#8, 0xc1#8, 0x01#8], .q, 2)
  | .sys .atomicCasU32 => some ([0xf0#8, 0x0f#8, 0xb1#8, 0x11#8], .d, 3)
  | .sys .atomicCasU64 => some ([0xf0#8, 0x48#8, 0x0f#8, 0xb1#8, 0x11#8], .q, 3)
  | _ => none

def lockRegs : List X64.Reg := [0, 2]

def LowWord (wd : X64.Width) : Val → BitVec 64 → Prop
  | .int z, w => X64.trunc wd w = X64.trunc wd (BitVec.ofInt 64 z)
  | _, _ => False

def answerable (o : Ask) : Bool := (sysCount o).isSome || (lockText o).isSome

structure Names (o : Ask) (as : List Val) (a : X64.State) : Prop where
  known : answerable o = true
  sys : ∀ n, sysCount o = some n → as.length = n ∧ (∃ rest, X64.step a = .unmodeled (0x0f#8 :: 0x05#8 :: rest) a) ∧
    ∀ (k : Nat) (v : Val) (r : X64.Reg), as[k]? = some v → sysRegs[k]? = some r → Word v (a.gprs r)
  lock : ∀ bs wd n, lockText o = some (bs, wd, n) → as.length = n ∧ (∃ rest, X64.step a = .unmodeled (bs ++ rest) a) ∧
    (∀ v, as[0]? = some v → Word v (a.gprs 1)) ∧
    ∀ (k : Nat) (v : Val) (r : X64.Reg), as[k + 1]? = some v → lockRegs[k]? = some r → LowWord wd v (a.gprs r)

structure Heeds {H : Type} (Q : Ask → List Val → X64.State → Prop) (K : H → X64.State → Option (Event × X64.State × H)) :
    Prop where
  asks : ∀ {h a r}, K h a = some r → Asking a
  answers : ∀ {h a e b h'}, K h a = some (e, b, h') → Names e.op e.args a
  names : ∀ {o as a}, Q o as a → Names o as a

section Heard

variable {H : Type} {Q : Ask → List Val → X64.State → Prop} {K : H → X64.State → Option (Event × X64.State × H)}

theorem Heeds.sole (h : Heeds Q K) (P : Prog X64.Reg) (M : Module) : ((contract P M).heard H Q K).Sole :=
  (contract_sole P M).heard fun k b => (h.asks k).stays b

theorem Heeds.trace (h : Heeds Q K) {P : Prog X64.Reg} {M : Module} {a b : ((contract P M).heard H Q K).State}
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

theorem Heeds.halts (h : Heeds Q K) {P : Prog X64.Reg} {M : Module} {o : Ask} {as : List Val} {m : Mem} {a : X64.State × H}
    (g : ((contract P M).heard H Q K).halt o as m a) : answerable o = true :=
  g.elim False.elim fun g => (h.names g.2.2).known

theorem close_heeds (h : Heeds Q K) {P : Prog X64.Reg} {W : World} {M : Module} {calls : FnId → List FnId}
    {fs given : List FnId} (runtime : ∀ f ∈ given, Meets ((contract P M).heard H Q K) W M f)
    (each : ∀ f ∈ fs, Meets (contract P M) W M f ∨ ∀ args m0 a0, (contract P M).enter f args m0 a0 →
      ∃ R, FnSim (contract P M) W M calls f args m0 a0 R)
    (closed : ∀ f ∈ fs, ∀ g ∈ calls f, g ∈ fs ∨ g ∈ given) :
    (∀ f ∈ fs, Meets ((contract P M).heard H Q K) W M f) ∧ ((contract P M).heard H Q K).Sole :=
  ⟨close_heard (fun _ _ _ h => h) runtime each closed, h.sole P M⟩

end Heard

theorem fetch_two {g : X64.MemFn} {pc : BitVec 64} {x y : BitVec 8} (h0 : g pc = some x) (h1 : g (pc + 1#64) = some y) :
    ∃ rest, X64.fetch g pc X64.maxLen = x :: y :: rest := by
  refine ⟨X64.fetch g (pc + 1#64 + 1#64) 13, ?_⟩
  show (match g pc with
    | some b => b :: X64.fetch g (pc + 1#64) 14
    | none => []) = _
  rw [h0]
  show x :: (match g (pc + 1#64) with
    | some b => b :: X64.fetch g (pc + 1#64 + 1#64) 13
    | none => []) = _
  rw [h1]

theorem decode_sys (rest : List (BitVec 8)) : X64.decode (0x0f#8 :: 0x05#8 :: rest) = none := by
  have hp : X64.prefixes {} (0x0f#8 :: 0x05#8 :: rest.take 13) = some (({}, 0x0f#8), 0x05#8 :: rest.take 13) := by
    rw [X64.prefixes.eq_def]; rfl
  have hi : X64.instr (0x0f#8 :: 0x05#8 :: rest.take 13) = none := by
    unfold X64.instr
    simp only [Bind.bind, StateT.bind]
    rw [hp]
    show (X64.modrm {} (rest.take 13)).bind (fun _ => none) = none
    cases X64.modrm {} (rest.take 13) <;> rfl
  unfold X64.decode
  rw [show (0x0f#8 :: 0x05#8 :: rest).take 15 = 0x0f#8 :: 0x05#8 :: rest.take 13 from rfl, hi]

theorem no_lock (bs : List (BitVec 8)) : X64.oneByte {} 240 bs = none := by
  have h : X64.oneByte {} 240 = X64.oneRM .b 240 {} := by
    unfold X64.oneByte
    simp [X64.isNear]
  rw [h]
  unfold X64.oneRM
  simp only [Bind.bind, StateT.bind]
  cases X64.modrm {} bs with
  | none => rfl
  | some r => simp [X64.Dec.fail]

theorem decode_lock (x : BitVec 8) (rest : List (BitVec 8)) : X64.decode (0xf0#8 :: x :: rest) = none := by
  have hp : X64.prefixes {} (0xf0#8 :: x :: rest.take 13) = some (({}, 0xf0#8), x :: rest.take 13) := by
    rw [X64.prefixes.eq_def]; rfl
  have hi : X64.instr (0xf0#8 :: x :: rest.take 13) = none := by
    unfold X64.instr
    simp only [Bind.bind, StateT.bind]
    rw [hp]
    simp [no_lock]
  unfold X64.decode
  rw [show (0xf0#8 :: x :: rest).take 15 = 0xf0#8 :: x :: rest.take 13 from rfl, hi]

theorem at_sys {a : X64.State} (h0 : a.mem a.rip = some 0x0f#8) (h1 : a.mem (a.rip + 1#64) = some 0x05#8) :
    ∃ rest, X64.step a = .unmodeled (0x0f#8 :: 0x05#8 :: rest) a := by
  obtain ⟨rest, h⟩ := fetch_two h0 h1
  refine ⟨rest, ?_⟩
  unfold X64.step
  dsimp only
  rw [h, decode_sys]
  rfl

theorem at_lock {a : X64.State} {x : BitVec 8} (h0 : a.mem a.rip = some 0xf0#8) (h1 : a.mem (a.rip + 1#64) = some x) :
    Asking a := by
  obtain ⟨rest, h⟩ := fetch_two h0 h1
  refine .atomic (x :: rest) ?_
  unfold X64.step
  dsimp only
  rw [h, decode_lock]
  rfl

def Text (a : X64.State) (bs : List (BitVec 8)) : Prop :=
  ∀ (i : Nat) (b : BitVec 8), bs[i]? = some b → a.mem (a.rip + BitVec.ofNat 64 i) = some b

theorem fetch_text {g : X64.MemFn} : ∀ (bs : List (BitVec 8)) (pc : BitVec 64) (n : Nat), bs.length ≤ n →
    (∀ (i : Nat) (b : BitVec 8), bs[i]? = some b → g (pc + BitVec.ofNat 64 i) = some b) →
    ∃ rest, X64.fetch g pc n = bs ++ rest
  | [], _, _, _, _ => ⟨_, rfl⟩
  | b :: bs, pc, 0, hn, _ => absurd hn (Nat.not_succ_le_zero _)
  | b :: bs, pc, n + 1, hn, h => by
    have h0 : g pc = some b := by
      have := h 0 b rfl
      rwa [show pc + BitVec.ofNat 64 0 = pc from BitVec.add_zero pc] at this
    obtain ⟨rest, hr⟩ := fetch_text bs (pc + 1#64) n (Nat.le_of_succ_le_succ hn) fun i c hc => by
      have := h (i + 1) c hc
      rwa [show BitVec.ofNat 64 (i + 1) = 1#64 + BitVec.ofNat 64 i by rw [Nat.add_comm, BitVec.ofNat_add],
        ← BitVec.add_assoc] at this
    refine ⟨rest, ?_⟩
    show (match g pc with
      | some b => b :: X64.fetch g (pc + 1#64) n
      | none => []) = _
    rw [h0, List.cons_append, ← hr]

theorem at_lock_text {a : X64.State} {x : BitVec 8} {bs : List (BitVec 8)} (hn : bs.length ≤ 13)
    (h : Text a (0xf0#8 :: x :: bs)) : ∃ rest, X64.step a = .unmodeled (0xf0#8 :: x :: bs ++ rest) a := by
  obtain ⟨rest, hr⟩ := fetch_text (0xf0#8 :: x :: bs) a.rip 15 (Nat.succ_le_succ (Nat.succ_le_succ hn)) h
  refine ⟨rest, ?_⟩
  unfold X64.step
  dsimp only
  rw [show X64.fetch a.mem a.rip X64.maxLen = _ from hr]
  rw [List.cons_append, List.cons_append, decode_lock]
  rfl

namespace Pid

def Q : Ask → List Val → X64.State → Prop := Names

def K (pid : BitVec 64) (_ : Unit) (a : X64.State) : Option (Event × X64.State × Unit) :=
  if a.mem a.rip = some 0x0f#8 ∧ a.mem (a.rip + 1#64) = some 0x05#8 ∧ a.gprs 0 = 39#64 then
    some (⟨.sys .syscall0, [.int 39], [], []⟩, { a.setReg 0 pid with rip := a.rip + 2#64 }, ())
  else none

theorem heeds (pid : BitVec 64) : Heeds Q (K pid) where
  asks {_ a _} h := by
    unfold K at h
    split at h
    · rename_i hc
      obtain ⟨rest, hs⟩ := at_sys hc.1 hc.2.1
      exact .sys rest hs
    · cases h
  answers {_ a _ _ _} h := by
    unfold K at h
    split at h
    · rename_i hc
      cases h
      refine ⟨rfl, fun n hn => ?_, fun _ _ _ hn => by cases hn⟩
      cases hn
      refine ⟨rfl, at_sys hc.1 hc.2.1, fun k v r h1 h2 => ?_⟩
      match k with
      | 0 => cases h1; cases h2; exact hc.2.2
      | k + 1 => cases h1
    · cases h
  names h := h

def ask : X64.State where
  gprs := fun r => if r = 0 then 39#64 else 0#64
  xmm := fun _ => 0#128
  rip := 0x401000#64
  flags := X64.Flags.unknown
  mem := fun x => if x = 0x401000#64 then some 0x0f#8 else if x = 0x401001#64 then some 0x05#8 else none

theorem answered : ∃ b, K 7#64 () ask = some (⟨.sys .syscall0, [.int 39], [], []⟩, b, ()) ∧ b.gprs 0 = 7#64 ∧
    b.rip = 0x401002#64 := ⟨_, rfl, rfl, rfl⟩

def loud (_ : Unit) (a : X64.State) : Option (Event × X64.State × Unit) :=
  some (⟨.sys .syscall0, [.int 39], [], []⟩, a, ())

def still : X64.State := { ask with mem := fun x => if x = 0x401000#64 then some 0x90#8 else none }

theorem loud_refused : ¬ Heeds Q loud := by
  intro h
  exact (h.asks (h := ()) (a := still) rfl).stays { still with rip := 0x401001#64 } rfl

end Pid

namespace Bump

def text : List (BitVec 8) := [0xf0#8, 0x48#8, 0x0f#8, 0xc1#8, 0x01#8]

def there (a : X64.State) : Bool :=
  (List.range 5).all fun i => a.mem (a.rip + BitVec.ofNat 64 i) == text[i]?

theorem there_text {a : X64.State} (h : there a = true) : Text a text := by
  intro i b hb
  have hi : i < 5 := (List.getElem?_eq_some_iff.mp hb).1
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [← hb]
  exact eq_of_beq this

def K (_ : Unit) (a : X64.State) : Option (Event × X64.State × Unit) :=
  if there a then
    match X64.load64 a.mem (a.gprs 1) with
    | some old => some (⟨.sys .atomicAddU64, [.addr (a.gprs 1), .int (a.gprs 0).toNat], Ir.bytes 8 old.toNat, []⟩,
        { a.setReg 0 old with rip := a.rip + 5#64, mem := X64.storeRaw a.mem .q (a.gprs 1) (old + a.gprs 0) }, ())
    | none => none
  else none

theorem heeds : Heeds Names K where
  asks {_ a _} h := by
    unfold K at h
    split at h
    · rename_i hc
      obtain ⟨rest, hs⟩ := at_lock_text (by decide) (there_text hc)
      exact .atomic _ hs
    · cases h
  answers {_ a _ _ _} h := by
    unfold K at h
    split at h
    · rename_i hc
      split at h
      · cases h
        refine ⟨rfl, fun n hn => (by cases hn), fun bs wd n hn => ?_⟩
        cases hn
        refine ⟨rfl, at_lock_text (by decide) (there_text hc), fun v hv => by cases hv; rfl, fun k v r h1 h2 => ?_⟩
        match k with
        | 0 =>
          cases h1
          cases h2
          show X64.trunc .q _ = X64.trunc .q (BitVec.ofInt 64 ((a.gprs 0).toNat : Int))
          rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
        | k + 1 => cases h1
      · cases h
    · cases h
  names h := h

def ask : X64.State where
  gprs := fun r => if r = 0 then 3#64 else if r = 1 then 0x500000#64 else 0#64
  xmm := fun _ => 0#128
  rip := 0x401000#64
  flags := X64.Flags.unknown
  mem := fun x => if x - 0x500000#64 < 8#64 then some (if x = 0x500000#64 then 4#8 else 0#8)
    else text[(x - 0x401000#64).toNat]?

theorem answered : ∃ e b, K () ask = some (e, b, ()) ∧ e.op = .sys .atomicAddU64 ∧ b.gprs 0 = 4#64 ∧
    b.mem 0x500000#64 = some 7#8 ∧ b.rip = 0x401005#64 := by
  refine ⟨_, _, rfl, rfl, ?_, ?_, rfl⟩ <;> decide

theorem other_place_refused : ¬ Names (.sys .atomicAddU64) [.addr 0x500008#64, .int 3] ask := by
  intro h
  have e : (0x500000#64 : BitVec 64) = 0x500008#64 := (h.lock _ _ _ rfl).2.2.1 _ rfl
  exact absurd e (by decide)

theorem plain_refused (as : List Val) (a : X64.State) :
    ¬ Names (.sys .atomicLoadU32) as a ∧ ¬ Names (.sys .atomicLoadU64) as a ∧
      ¬ Names (.sys .atomicXchgU32) as a ∧ ¬ Names (.sys .atomicXchgU64) as a :=
  ⟨fun h => (nomatch h.known), fun h => (nomatch h.known), fun h => (nomatch h.known), fun h => (nomatch h.known)⟩

end Bump

end Leaf.X

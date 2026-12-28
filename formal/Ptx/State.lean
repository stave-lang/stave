import Ptx.Syntax

namespace Ptx

def keep (n : Nat) (v : BitVec 64) : BitVec 64 := (v.setWidth n).setWidth 64

theorem keep_keep (n : Nat) (v : BitVec 64) : keep n (keep n v) = keep n v := by
  unfold keep
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth]
  by_cases h : i < n <;> simp [h, hi]

theorem keep_64 (v : BitVec 64) : keep 64 v = v := by
  simp [keep]

theorem keep_bool (n : Nat) (h : 0 < n) (b : Bool) :
    keep n (if b then 1#64 else 0#64) = if b then 1#64 else 0#64 := by
  cases b
  · simp [keep]
  · unfold keep
    ext i hi
    simp only [BitVec.getElem_setWidth, BitVec.getLsbD_setWidth, ite_true, BitVec.getLsbD_one, BitVec.getElem_one]
    by_cases h0 : i = 0
    · subst h0; simp [h]
    · simp [h0]

structure Mem where
  mapped : BitVec 64 → Bool
  byte : BitVec 64 → Option (BitVec 8)

namespace Mem

def empty : Mem := { mapped := fun _ => false, byte := fun _ => none }

def fresh (len : Nat) : Mem :=
  { mapped := fun a => decide (a.toNat < len), byte := fun _ => none }

def fits (m : Mem) (a : BitVec 64) : Nat → Bool
  | 0 => true
  | n + 1 => m.mapped a && m.fits (a + 1#64) n

def get (m : Mem) (a : BitVec 64) : Option (BitVec 8) :=
  if m.mapped a then m.byte a else none

def load (m : Mem) (a : BitVec 64) : Nat → Option (BitVec 64)
  | 0 => some 0#64
  | n + 1 => do
    let b ← m.get a
    let r ← m.load (a + 1#64) n
    pure ((r <<< 8) ||| b.setWidth 64)

def set (m : Mem) (a : BitVec 64) (b : BitVec 8) : Mem :=
  { m with byte := fun x => if x = a then some b else m.byte x }

def put (m : Mem) (a : BitVec 64) : Nat → BitVec 64 → Mem
  | 0, _ => m
  | n + 1, v => (m.set a (v.setWidth 8)).put (a + 1#64) n (v >>> 8)

def store (m : Mem) (a : BitVec 64) (n : Nat) (v : BitVec 64) : Option Mem :=
  if m.fits a n then some (m.put a n v) else none

theorem mapped_put (m : Mem) (a : BitVec 64) (n : Nat) (v : BitVec 64) :
    (m.put a n v).mapped = m.mapped := by
  induction n generalizing m a v with
  | zero => rfl
  | succ n ih => rw [put, ih]; rfl

theorem byte_put_other (m : Mem) (a x : BitVec 64) (n : Nat) (v : BitVec 64)
    (h : ∀ k, k < n → x ≠ a + BitVec.ofNat 64 k) : (m.put a n v).byte x = m.byte x := by
  induction n generalizing m a v with
  | zero => rfl
  | succ n ih =>
    rw [put, ih]
    · have h0 := h 0 (Nat.succ_pos n)
      simp only [BitVec.add_zero] at h0
      simp [set, h0]
    · intro k hk
      have h1 := h (k + 1) (Nat.succ_lt_succ hk)
      intro e
      apply h1
      rw [e, BitVec.add_assoc]
      congr 1
      rw [← BitVec.ofNat_add, Nat.add_comm]

theorem mapped_store {m m' : Mem} {a : BitVec 64} {n : Nat} {v : BitVec 64}
    (h : m.store a n v = some m') : m'.mapped = m.mapped := by
  unfold store at h
  split at h
  · cases h; exact mapped_put m a n v
  · cases h

theorem fits_put (m : Mem) (a c : BitVec 64) (n k : Nat) (v : BitVec 64) :
    (m.put a n v).fits c k = m.fits c k := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => rw [fits, fits, ih, mapped_put]

theorem load_put (m : Mem) (a : BitVec 64) (n : Nat) (v : BitVec 64) (hn : n ≤ 8)
    (h : m.fits a n = true) : (m.put a n v).load a n = some (keep (8 * n) v) := by
  induction n generalizing m a v with
  | zero =>
    simp only [load, keep, Nat.mul_zero, Option.some.injEq]
    rw [BitVec.eq_nil (v.setWidth 0)]
    rfl
  | succ n ih =>
    rw [fits, Bool.and_eq_true] at h
    have hf : (m.set a (v.setWidth 8)).fits (a + 1#64) n = true := by
      rw [← h.2]
      exact fits_put m a (a + 1#64) 1 n v
    have hb : (m.put a (n + 1) v).get a = some (v.setWidth 8) := by
      unfold get
      rw [mapped_put, h.1, ite_eq_left rfl, put, byte_put_other]
      · simp [set]
      · intro k hk e
        have e1 := congrArg BitVec.toNat e
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e1
        have := a.isLt
        omega
    rw [load, hb, put, ih _ _ _ (by omega) hf]
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq]
    unfold keep
    ext i hi
    simp only [BitVec.getElem_or, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    by_cases h8 : i < 8
    · have h9 : i < 8 * (n + 1) := by omega
      simp [h8, h9]
    · have h10 : 8 + (i - 8) = i := by omega
      have h11 : (i - 8 < 8 * n) ↔ (i < 8 * (n + 1)) := by omega
      simp [h8, h10, h11]

theorem load_store {m m' : Mem} {a : BitVec 64} {n : Nat} {v : BitVec 64} (hn : n ≤ 8)
    (h : m.store a n v = some m') : m'.load a n = some (keep (8 * n) v) := by
  unfold store at h
  split at h
  · rename_i hf
    cases h
    exact load_put m a n v hn hf
  · cases h

theorem byte_store_other {m m' : Mem} {a x : BitVec 64} {n : Nat} {v : BitVec 64}
    (h : m.store a n v = some m') (hx : ∀ k, k < n → x ≠ a + BitVec.ofNat 64 k) :
    m'.byte x = m.byte x := by
  unfold store at h
  split at h
  · cases h; exact byte_put_other m a x n v hx
  · cases h

end Mem

structure Frame where
  fn : Func
  pc : Nat := 0
  regs : Reg → Option (BitVec 64) := fun _ => none
  param : String → Option Mem := fun _ => none
  locals : String → Option (BitVec 64) := fun _ => none
  top : BitVec 64 := 0#64

structure Thread extends Frame where
  callers : List Frame := []
  loc : Mem := Mem.empty
  sreg : SReg → Option (BitVec 64) := fun _ => none

structure Common where
  glob : Mem
  shr : Mem

structure State extends Thread, Common

structure Env where
  mod : Module
  sym : String → Option (BitVec 64)
  const : Mem
  gen : Space → BitVec 64 → Option (BitVec 64)
  ungen : Space → BitVec 64 → Option (BitVec 64)
  func : BitVec 64 → Option Func

structure Env.GenericOk (e : Env) : Prop where
  back : ∀ sp a g, e.gen sp a = some g → e.ungen sp g = some a
  apart : ∀ sp sp' g a a', e.ungen sp g = some a → e.ungen sp' g = some a' → sp = sp'

inductive Why where
  | unmodeled (text : String)
  | noStmt (pc : Nat)
  | noLabel (name : String)
  | noReg (r : Reg)
  | noSReg (r : SReg)
  | noSym (name : String)
  | noFunc (name : String)
  | noByte (sp : Space) (a : BitVec 64)
  | align (sp : Space) (a : BitVec 64) (bytes : Nat)
  | form (what : String)
  | undefined (what : String)
  deriving DecidableEq, Repr, Inhabited

inductive Ask where
  | barSync (id : BitVec 32) (count : Option (BitVec 32))
  | barWarpSync (mask : BitVec 32)
  | fence (ord : Order)
  | nanosleep (ns : BitVec 32)
  | atom (ord : Option Order) (sp : Space) (op : AtomOp) (t : Ty) (a b c : BitVec 64) (d : Reg)
  | shflIdx (val lane clamp mask : BitVec 32) (d : Reg)
  | voteBallot (p : Bool) (mask : BitVec 32) (d : Reg)
  | matchAny (val mask : BitVec 32) (d : Reg)
  | activemask (d : Reg)
  | sreg (r : SReg) (d : Reg)
  | stacksave (d : Reg)
  | call (callee : String) (args : List String) (ret : Option String)
  | callAt (a : BitVec 64) (args : List String) (ret : Option String)
  deriving DecidableEq, Repr, Inhabited

namespace Ask

def dst : Ask → Option Reg
  | .atom _ _ _ _ _ _ _ d | .shflIdx _ _ _ _ d | .voteBallot _ _ d | .matchAny _ _ d
  | .activemask d | .sreg _ d | .stacksave d => some d
  | _ => none

def retParam : Ask → Option String
  | .call _ _ r | .callAt _ _ r => r
  | _ => none

end Ask

inductive Ans where
  | ok
  | val (v : BitVec 64)
  | mem (m : Mem)

inductive Out where
  | next (s : State)
  | exit (s : State)
  | ret (s : State)
  | ask (q : Ask) (s : State)
  | stuck (why : Why)

namespace State

def reg (s : State) (r : Reg) : Option (BitVec 64) := (s.regs r).map (keep r.cls.bits)

def setReg (s : State) (r : Reg) (v : BitVec 64) : State :=
  { s with regs := fun q => if q = r then some (keep r.cls.bits v) else s.regs q }

def pred (s : State) (p : Reg) : Option Bool := (s.reg p).map (· != 0#64)

def setPred (s : State) (p : Reg) (b : Bool) : State :=
  s.setReg p (if b then 1#64 else 0#64)

def goto (s : State) (pc : Nat) : State := { s with pc := pc }

def advance (s : State) : State := s.goto (s.pc + 1)

def fetch (s : State) : Option Stmt := s.fn.fetch s.pc

def symbol (e : Env) (s : State) (name : String) : Option (BitVec 64) :=
  match s.locals name with
  | some a => some a
  | none => e.sym name

def space (e : Env) (s : State) : Space → Option Mem
  | .glob => some s.glob
  | .shared => some s.shr
  | .loc => some s.loc
  | .const => some e.const
  | .param => none

def setSpace (s : State) (sp : Space) (m : Mem) : Option State :=
  match sp with
  | .glob => some { s with glob := m }
  | .shared => some { s with shr := m }
  | .loc => some { s with loc := m }
  | .const | .param => none

def setParam (s : State) (name : String) (m : Mem) : State :=
  { s with param := fun q => if q = name then some m else s.param q }

def answer (s : State) (q : Ask) (a : Ans) : Option State :=
  match a, q.dst, q.retParam with
  | .val v, some d, _ => some (s.setReg d v).advance
  | .mem m, none, some r => some (s.setParam r m).advance
  | .ok, none, none => some s.advance
  | _, _, _ => none

theorem reg_setReg (s : State) (r : Reg) (v : BitVec 64) :
    (s.setReg r v).reg r = some (keep r.cls.bits v) := by
  simp [reg, setReg, keep_keep]

theorem reg_setReg_other (s : State) (r q : Reg) (v : BitVec 64) (h : q ≠ r) :
    (s.setReg r v).reg q = s.reg q := by
  simp [reg, setReg, h]

theorem pred_setPred (s : State) (p : Reg) (b : Bool) : (s.setPred p b).pred p = some b := by
  have hb : 0 < p.cls.bits := by cases p.cls <;> decide
  unfold pred setPred
  rw [reg_setReg, keep_bool _ hb]
  cases b <;> rfl

theorem pred_setPred_other (s : State) (p q : Reg) (b : Bool) (h : q ≠ p) :
    (s.setPred p b).pred q = s.pred q := by
  simp [pred, setPred, reg_setReg_other s p q _ h]

theorem toCommon_setReg (s : State) (r : Reg) (v : BitVec 64) :
    (s.setReg r v).toCommon = s.toCommon := rfl

end State

namespace Imm

def bits (t : Ty) : Imm → Option (BitVec 64)
  | .dec v => intBits t (BitVec.ofInt 64 v)
  | .hex _ v => intBits t (BitVec.ofNat 64 v)
  | .f32 b => if t = .f32 ∨ t = .b32 then some (b.setWidth 64) else none
  | .f64 b => if t = .f64 ∨ t = .b64 then some b else none
where
  intBits (t : Ty) (v : BitVec 64) : Option (BitVec 64) :=
    if t.float then none
    else if t = .pred then some (if v = 0#64 then 0#64 else 1#64)
    else some (keep t.bits v)

end Imm

namespace AtomOp

def eval (op : AtomOp) (t : Ty) (old b c : BitVec 64) : Option (BitVec 64) :=
  let o := keep t.bits old
  let x := keep t.bits b
  let y := keep t.bits c
  match op, t with
  | .add, .u32 | .add, .u64 => some (keep t.bits (o + x))
  | .min, .u32 | .min, .u64 => some (if o.toNat ≤ x.toNat then o else x)
  | .max, .u32 | .max, .u64 => some (if x.toNat ≤ o.toNat then o else x)
  | .and, .b32 | .and, .b64 => some (o &&& x)
  | .or, .b32 | .or, .b64 => some (o ||| x)
  | .exch, .b32 | .exch, .b64 => some x
  | .cas, .b32 | .cas, .b64 => some (if o = x then y else o)
  | _, _ => none

end AtomOp

end Ptx

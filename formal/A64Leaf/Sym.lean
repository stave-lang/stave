import A64Leaf.Rel

set_option autoImplicit false

namespace A64Leaf

inductive SymBin where
  | add | sub | mul | udiv | sdiv | umod | smod
  | and | or | xor | lsl | lsr | asr | ror
  | smulh | umulh
  deriving DecidableEq, Repr

inductive SymUn where
  | not | neg | rev16 | rev32 | rev64 | rbit | clz | ones
  | zext (bits : Nat) | sext (bits : Nat)
  deriving DecidableEq, Repr

inductive SymCmp where
  | eq | ne | ult | ule | slt | sle
  deriving DecidableEq, Repr

mutual

inductive SymExpr where
  | const (v : BitVec 64)
  | var (id : Nat)
  | bin (op : SymBin) (wd : A64.Width) (a b : SymExpr)
  | un (op : SymUn) (wd : A64.Width) (a : SymExpr)
  | extr (wd : A64.Width) (a b : SymExpr) (lsb : Nat)
  | ite (c : SymCond) (t f : SymExpr)
  | load (memId : Nat) (mw : A64.MemWidth) (signed : Bool) (wd : A64.Width) (addr : SymExpr)
  deriving DecidableEq, Repr

inductive SymCond where
  | tt
  | ff
  | cmp (op : SymCmp) (wd : A64.Width) (a b : SymExpr)
  | addOv (wd : A64.Width) (a b : SymExpr)
  | subOv (wd : A64.Width) (a b : SymExpr)
  | addCarry (wd : A64.Width) (a b : SymExpr)
  | subNoBorrow (wd : A64.Width) (a b : SymExpr)
  | mulOv (signed : Bool) (bits : Nat) (a b : SymExpr)
  | bit (wd : A64.Width) (e : SymExpr) (idx : Nat)
  | not (c : SymCond)
  | and (a b : SymCond)
  | or (a b : SymCond)
  deriving DecidableEq, Repr

end

structure SymFlags where
  n : SymCond
  z : SymCond
  c : SymCond
  v : SymCond
  deriving DecidableEq, Repr

inductive SymSpace where
  | frame
  | irMem
  deriving DecidableEq, Repr

structure SymWrite where
  id : Nat
  space : SymSpace
  addr : SymExpr
  mw : A64.MemWidth
  val : SymExpr
  deriving DecidableEq, Repr

def threadVar : Nat := 10003

structure SymRead where
  memId : Nat
  addr : SymExpr
  mw : A64.MemWidth
  deriving DecidableEq, Repr

structure SymState where
  regs : Fin 31 → SymExpr
  sp : SymExpr
  pc : BitVec 64
  flags : SymFlags
  memId : Nat
  writes : List SymWrite
  reads : List SymRead
  path : SymCond
  steps : Nat

def SymState.readGpr (s : SymState) (r : A64.Reg) (wd : A64.Width) : SymExpr :=
  if h : r.toNat < 31 then
    match wd with
    | .x => s.regs ⟨r.toNat, h⟩
    | .w => .un (.zext 32) .x (s.regs ⟨r.toNat, h⟩)
  else
    .const 0#64

def SymState.writeGpr (s : SymState) (r : A64.Reg) (wd : A64.Width) (v : SymExpr) : SymState :=
  if r.toNat < 31 then
    let nv := match wd with
      | .x => v
      | .w => .un (.zext 32) .x v
    { s with regs := fun i => if i.val = r.toNat then nv else s.regs i }
  else s

def SymState.readGprSp (s : SymState) (r : A64.Reg) (wd : A64.Width) : SymExpr :=
  if h : r.toNat < 31 then
    match wd with
    | .x => s.regs ⟨r.toNat, h⟩
    | .w => .un (.zext 32) .x (s.regs ⟨r.toNat, h⟩)
  else
    match wd with
    | .x => s.sp
    | .w => .un (.zext 32) .x s.sp

def SymState.writeGprSp (s : SymState) (r : A64.Reg) (wd : A64.Width) (v : SymExpr) : SymState :=
  let nv := match wd with
    | .x => v
    | .w => .un (.zext 32) .x v
  if r.toNat < 31 then
    { s with regs := fun i => if i.val = r.toNat then nv else s.regs i }
  else
    { s with sp := nv }

def SymState.advance (s : SymState) : SymState :=
  { s with pc := s.pc + 4#64, steps := s.steps + 1 }

structure SymEnv where
  vars : Nat → BitVec 64
  memAt : Nat → BitVec 64 → Option (BitVec 8)
  initSp : BitVec 64

def rbitBv (v : BitVec 64) (bits : Nat) : BitVec 64 :=
  let rec go (i : Nat) (acc : BitVec 64) : BitVec 64 :=
    if i >= bits then acc
    else
      let b := if v.getLsbD i then 1#64 <<< (bits - 1 - i) else 0#64
      go (i + 1) (acc ||| b)
  go 0 0#64

def bswap32Bv (v : BitVec 32) : BitVec 32 :=
  ((v &&& 0x0000_00ff#32) <<< 24) |||
  ((v &&& 0x0000_ff00#32) <<< 8) |||
  ((v &&& 0x00ff_0000#32) >>> 8) |||
  ((v &&& 0xff00_0000#32) >>> 24)

def rev16Bv32 (v : BitVec 32) : BitVec 32 :=
  ((v &&& 0x00ff_00ff#32) <<< 8) ||| ((v &&& 0xff00_ff00#32) >>> 8)

def clzBv (v : BitVec 64) (bits : Nat) : Nat :=
  let rec go (i : Nat) (acc : Nat) : Nat :=
    if i >= bits then acc
    else if v.getLsbD (bits - 1 - i) then acc
    else go (i + 1) (acc + 1)
  go 0 0

def evalSymBin (op : SymBin) (wd : A64.Width) (a b : BitVec 64) : BitVec 64 :=
  let x := A64.State.maskWidth wd a
  let y := A64.State.maskWidth wd b
  match op, wd with
  | .add, _ => A64.State.maskWidth wd (x + y)
  | .sub, _ => A64.State.maskWidth wd (x - y)
  | .mul, _ => A64.State.maskWidth wd (x * y)
  | .udiv, _ =>
    if y.toNat == 0 then 0#64 else A64.State.maskWidth wd (BitVec.ofNat 64 (x.toNat / y.toNat))
  | .sdiv, .w =>
    let xi := (x.setWidth 32).toInt
    let yi := (y.setWidth 32).toInt
    if yi == 0 then 0#64 else (BitVec.ofInt 32 (Int.tdiv xi yi)).setWidth 64
  | .sdiv, .x =>
    if y.toInt == 0 then 0#64 else BitVec.ofInt 64 (Int.tdiv x.toInt y.toInt)
  | .umod, _ =>
    if y.toNat == 0 then x else A64.State.maskWidth wd (BitVec.ofNat 64 (x.toNat % y.toNat))
  | .smod, .w =>
    let xi := (x.setWidth 32).toInt
    let yi := (y.setWidth 32).toInt
    if yi == 0 then x else (BitVec.ofInt 32 (Int.tmod xi yi)).setWidth 64
  | .smod, .x =>
    if y.toInt == 0 then x else BitVec.ofInt 64 (Int.tmod x.toInt y.toInt)
  | .and, _ => A64.State.maskWidth wd (x &&& y)
  | .or, _ => A64.State.maskWidth wd (x ||| y)
  | .xor, _ => A64.State.maskWidth wd (x ^^^ y)
  | .lsl, .w => ((x.setWidth 32) <<< (y.toNat % 32)).setWidth 64
  | .lsl, .x => x <<< (y.toNat % 64)
  | .lsr, .w => ((x.setWidth 32) >>> (y.toNat % 32)).setWidth 64
  | .lsr, .x => x >>> (y.toNat % 64)
  | .asr, .w => ((x.setWidth 32).sshiftRight (y.toNat % 32)).setWidth 64
  | .asr, .x => x.sshiftRight (y.toNat % 64)
  | .ror, .w =>
    let xv := x.setWidth 32
    let k := y.toNat % 32
    (if k == 0 then xv else (xv >>> k) ||| (xv <<< (32 - k))).setWidth 64
  | .ror, .x =>
    let k := y.toNat % 64
    if k == 0 then x else (x >>> k) ||| (x <<< (64 - k))
  | .smulh, _ =>
    let p : BitVec 128 := BitVec.ofInt 128 (a.toInt * b.toInt)
    p.extractLsb' 64 64
  | .umulh, _ =>
    BitVec.ofNat 64 ((a.toNat * b.toNat) / 2 ^ 64)

def zextBv (bits : Nat) (v : BitVec 64) : BitVec 64 :=
  if bits ≥ 64 then v else (v.setWidth bits).setWidth 64

def sextBv (bits : Nat) (v : BitVec 64) : BitVec 64 :=
  if bits ≥ 64 then v else (v.setWidth bits).signExtend 64

def onesBv (v : BitVec 64) : Nat → Nat
  | 0 => 0
  | k + 1 => onesBv v k + (v.getLsbD k).toNat

def evalSymUn (op : SymUn) (wd : A64.Width) (a : BitVec 64) : BitVec 64 :=
  match op, wd with
  | .not, _ => A64.State.maskWidth wd (~~~a)
  | .neg, _ => A64.State.maskWidth wd (0#64 - a)
  | .rev16, .w => (rev16Bv32 (a.setWidth 32)).setWidth 64
  | .rev16, .x =>
    ((rev16Bv32 ((a >>> 32).setWidth 32)).setWidth 64 <<< 32) |||
    (rev16Bv32 (a.setWidth 32)).setWidth 64
  | .rev32, .w => (bswap32Bv (a.setWidth 32)).setWidth 64
  | .rev32, .x =>
    ((bswap32Bv ((a >>> 32).setWidth 32)).setWidth 64 <<< 32) |||
    (bswap32Bv (a.setWidth 32)).setWidth 64
  | .rev64, .w => 0#64
  | .rev64, .x =>
    ((bswap32Bv (a.setWidth 32)).setWidth 64 <<< 32) |||
    (bswap32Bv ((a >>> 32).setWidth 32)).setWidth 64
  | .rbit, .w => rbitBv (A64.State.maskWidth .w a) 32
  | .rbit, .x => rbitBv a 64
  | .clz, .w => BitVec.ofNat 64 (clzBv a 32)
  | .clz, .x => BitVec.ofNat 64 (clzBv a 64)
  | .ones, .w => BitVec.ofNat 64 (onesBv a 32)
  | .ones, .x => BitVec.ofNat 64 (onesBv a 64)
  | .zext bits, _ => A64.State.maskWidth wd (zextBv bits a)
  | .sext bits, _ => A64.State.maskWidth wd (sextBv bits a)

def evalSymExtr (wd : A64.Width) (a b : BitVec 64) (lsb : Nat) : BitVec 64 :=
  match wd with
  | .w =>
    let concat := ((a.setWidth 32).setWidth 64 <<< 32) ||| (b.setWidth 32).setWidth 64
    A64.State.maskWidth .w (concat >>> (lsb % 32))
  | .x =>
    let concat := (a.setWidth 128 <<< 64) ||| b.setWidth 128
    (concat >>> (lsb % 64)).setWidth 64

def evalSymCmp (op : SymCmp) (wd : A64.Width) (a b : BitVec 64) : Bool :=
  match wd with
  | .w =>
    let x := a.setWidth 32
    let y := b.setWidth 32
    match op with
    | .eq => x == y
    | .ne => x != y
    | .ult => x.toNat < y.toNat
    | .ule => x.toNat ≤ y.toNat
    | .slt => x.toInt < y.toInt
    | .sle => x.toInt ≤ y.toInt
  | .x =>
    match op with
    | .eq => a == b
    | .ne => a != b
    | .ult => a.toNat < b.toNat
    | .ule => a.toNat ≤ b.toNat
    | .slt => a.toInt < b.toInt
    | .sle => a.toInt ≤ b.toInt

def evalAddOv (wd : A64.Width) (a b : BitVec 64) : Bool :=
  match wd with
  | .w =>
    let x := a.setWidth 32
    let y := b.setWidth 32
    (x + y).toInt != x.toInt + y.toInt
  | .x =>
    (a + b).toInt != a.toInt + b.toInt

def evalSubOv (wd : A64.Width) (a b : BitVec 64) : Bool :=
  match wd with
  | .w =>
    let x := a.setWidth 32
    let y := b.setWidth 32
    (x - y).toInt != x.toInt - y.toInt
  | .x =>
    (a - b).toInt != a.toInt - b.toInt

def evalAddCarry (wd : A64.Width) (a b : BitVec 64) : Bool :=
  match wd with
  | .w =>
    let x := a.setWidth 32
    let y := b.setWidth 32
    (BitVec.ofNat 32 (x.toNat + y.toNat)).toNat != x.toNat + y.toNat
  | .x =>
    (BitVec.ofNat 64 (a.toNat + b.toNat)).toNat != a.toNat + b.toNat

def evalSubNoBorrow (wd : A64.Width) (a b : BitVec 64) : Bool :=
  match wd with
  | .w => (b.setWidth 32).toNat ≤ (a.setWidth 32).toNat
  | .x => b.toNat ≤ a.toNat

def evalMulOv (signed : Bool) (bits : Nat) (a b : BitVec 64) : Bool :=
  let t := Ir.IT.mk signed bits
  let ai := if signed then (sextBv bits a).toInt else (zextBv bits a).toNat
  let bi := if signed then (sextBv bits b).toInt else (zextBv bits b).toNat
  !t.fits (ai * bi)

def readMemFromFn (mem : BitVec 64 → Option (BitVec 8))
    (mw : A64.MemWidth) (signed : Bool) (wd : A64.Width) (addr : BitVec 64) : Option (BitVec 64) :=
  let r8 (a : BitVec 64) : Option (BitVec 8) := mem a
  let r16 (a : BitVec 64) : Option (BitVec 16) := do
    let b0 ← mem a
    let b1 ← mem (a + 1#64)
    pure ((b1.setWidth 16 <<< 8) ||| b0.setWidth 16)
  let r32 (a : BitVec 64) : Option (BitVec 32) := do
    let b0 ← mem a
    let b1 ← mem (a + 1#64)
    let b2 ← mem (a + 2#64)
    let b3 ← mem (a + 3#64)
    pure ((b3.setWidth 32 <<< 24) ||| (b2.setWidth 32 <<< 16) |||
          (b1.setWidth 32 <<< 8) ||| b0.setWidth 32)
  let r64 (a : BitVec 64) : Option (BitVec 64) := do
    let lo ← r32 a
    let hi ← r32 (a + 4#64)
    pure ((hi.setWidth 64 <<< 32) ||| lo.setWidth 64)
  match mw with
  | .b => (r8 addr).map (fun v => if signed then A64.State.maskWidth wd (v.signExtend 64) else v.setWidth 64)
  | .h => (r16 addr).map (fun v => if signed then A64.State.maskWidth wd (v.signExtend 64) else v.setWidth 64)
  | .w => (r32 addr).map (fun v => if signed then A64.State.maskWidth wd (v.signExtend 64) else v.setWidth 64)
  | .x => r64 addr

mutual

def evalSymExpr (ρ : SymEnv) : SymExpr → BitVec 64
  | .const v => v
  | .var id => ρ.vars id
  | .bin op wd a b => evalSymBin op wd (evalSymExpr ρ a) (evalSymExpr ρ b)
  | .un op wd a => evalSymUn op wd (evalSymExpr ρ a)
  | .extr wd a b lsb => evalSymExtr wd (evalSymExpr ρ a) (evalSymExpr ρ b) lsb
  | .ite c t f => if evalSymCond ρ c then evalSymExpr ρ t else evalSymExpr ρ f
  | .load mid mw signed wd addr =>
    (readMemFromFn (ρ.memAt mid) mw signed wd (evalSymExpr ρ addr)).getD 0#64

def evalSymCond (ρ : SymEnv) : SymCond → Bool
  | .tt => true
  | .ff => false
  | .cmp op wd a b => evalSymCmp op wd (evalSymExpr ρ a) (evalSymExpr ρ b)
  | .addOv wd a b => evalAddOv wd (evalSymExpr ρ a) (evalSymExpr ρ b)
  | .subOv wd a b => evalSubOv wd (evalSymExpr ρ a) (evalSymExpr ρ b)
  | .addCarry wd a b => evalAddCarry wd (evalSymExpr ρ a) (evalSymExpr ρ b)
  | .subNoBorrow wd a b => evalSubNoBorrow wd (evalSymExpr ρ a) (evalSymExpr ρ b)
  | .mulOv s bits a b => evalMulOv s bits (evalSymExpr ρ a) (evalSymExpr ρ b)
  | .bit wd e idx =>
    match wd with
    | .w => ((evalSymExpr ρ e).setWidth 32).getLsbD idx
    | .x => (evalSymExpr ρ e).getLsbD idx
  | .not c => !evalSymCond ρ c
  | .and a b => evalSymCond ρ a && evalSymCond ρ b
  | .or a b => evalSymCond ρ a || evalSymCond ρ b

end

def evalSymFlags (ρ : SymEnv) (f : SymFlags) : A64.Nzcv :=
  { n := evalSymCond ρ f.n
    z := evalSymCond ρ f.z
    c := evalSymCond ρ f.c
    v := evalSymCond ρ f.v }

def mkCondExpr (c : A64.Cond) (f : SymFlags) : SymCond :=
  match c with
  | .eq => f.z
  | .ne => .not f.z
  | .hs => f.c
  | .lo => .not f.c
  | .mi => f.n
  | .pl => .not f.n
  | .vs => f.v
  | .vc => .not f.v
  | .hi => .and f.c (.not f.z)
  | .ls => .or (.not f.c) f.z
  | .ge => .or (.and f.n f.v) (.and (.not f.n) (.not f.v))
  | .lt => .or (.and f.n (.not f.v)) (.and (.not f.n) f.v)
  | .gt => .and (.not f.z) (.or (.and f.n f.v) (.and (.not f.n) (.not f.v)))
  | .le => .or f.z (.or (.and f.n (.not f.v)) (.and (.not f.n) f.v))
  | .al => .tt
  | .nv => .tt

theorem eval_mkCondExpr (ρ : SymEnv) (c : A64.Cond) (f : SymFlags) :
    evalSymCond ρ (mkCondExpr c f) = A64.Nzcv.condHolds c (evalSymFlags ρ f) := by
  cases c <;> simp [mkCondExpr, A64.Nzcv.condHolds, evalSymFlags, evalSymCond] <;>
    cases (evalSymCond ρ f.n) <;> cases (evalSymCond ρ f.z) <;>
    cases (evalSymCond ρ f.c) <;> cases (evalSymCond ρ f.v) <;> rfl

def mkAddFlags (wd : A64.Width) (a b : SymExpr) : SymFlags :=
  let res := .bin .add wd a b
  { n := .bit wd res (wd.bits - 1)
    z := .cmp .eq wd res (.const 0#64)
    c := .addCarry wd a b
    v := .addOv wd a b }

def mkSubFlags (wd : A64.Width) (a b : SymExpr) : SymFlags :=
  let res := .bin .sub wd a b
  { n := .bit wd res (wd.bits - 1)
    z := .cmp .eq wd res (.const 0#64)
    c := .subNoBorrow wd a b
    v := .subOv wd a b }

def cmnView (f : SymFlags) : SymFlags :=
  match f.v with
  | .addOv wd a (.const c) =>
    if f = mkAddFlags wd a (.const c) ∧ 0 < c.toNat ∧ c.toNat < 2 ^ (wd.bits - 1) then
      mkSubFlags wd a (.const (-c))
    else f
  | _ => f

private theorem cmn_neg {n : Nat} {c : BitVec n} (h : 0 < c.toNat) : (-c).toNat = 2 ^ n - c.toNat := by
  rw [BitVec.toNat_neg]
  have := c.isLt
  exact Nat.mod_eq_of_lt (by omega)

private theorem cmn_ov {n : Nat} {x c : BitVec (n + 1)} (h : 0 < c.toNat) (h' : c.toNat < 2 ^ n) :
    x.toInt - (-c).toInt = x.toInt + c.toInt := by
  have h1 := cmn_neg h
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [BitVec.toInt_eq_toNat_cond (-c), BitVec.toInt_eq_toNat_cond c, h1, hp]
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  generalize 2 ^ n = p at *
  omega

private theorem cmn_carry {n : Nat} {x c : BitVec n} (h : 0 < c.toNat) :
    decide ((-c).toNat ≤ x.toNat) = ((BitVec.ofNat n (x.toNat + c.toNat)).toNat != x.toNat + c.toNat) := by
  have hx := x.isLt
  have hc := c.isLt
  rw [cmn_neg h, BitVec.toNat_ofNat]
  by_cases hs : x.toNat + c.toNat < 2 ^ n
  · rw [Nat.mod_eq_of_lt hs, decide_eq_false (by omega)]
    simp
  · rw [decide_eq_true (by omega)]
    have := Nat.mod_lt (x.toNat + c.toNat) (show 0 < 2 ^ n by omega)
    exact (bne_iff_ne.mpr (by omega)).symm

private theorem cmn_add {n : Nat} (x c : BitVec n) : x - -c = x + c := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]

private theorem cmn_low (c : BitVec 64) : (-c).setWidth 32 = -(c.setWidth 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_neg]
  have := c.isLt
  omega

private theorem cmn_res_w (x c : BitVec 64) :
    evalSymBin .sub .w x (-c) = evalSymBin .add .w x c := by
  simp only [evalSymBin, A64.State.maskWidth]
  rw [cmn_low]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_neg, BitVec.toNat_sub, BitVec.toNat_add]
  omega

theorem eval_cmnView (ρ : SymEnv) (f : SymFlags) : evalSymFlags ρ (cmnView f) = evalSymFlags ρ f := by
  unfold cmnView
  split
  · rename_i wd a c _
    split
    · rename_i h
      obtain ⟨hf, h0, h1⟩ := h
      rw [hf]
      cases wd with
      | x =>
        have h1 : c.toNat < 2 ^ 63 := h1
        simp only [mkSubFlags, mkAddFlags, evalSymFlags, evalSymCond, evalSymExpr, evalSubNoBorrow, evalAddCarry, evalSubOv,
          evalAddOv, evalSymBin, A64.State.maskWidth, cmn_add, cmn_ov (n := 63) h0 h1]
        exact congrArg (fun b => A64.Nzcv.mk _ _ b _) (cmn_carry h0)
      | w =>
        have h1 : c.toNat < 2 ^ 31 := h1
        have hw : (c.setWidth 32).toNat = c.toNat := by rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
        have h0' : 0 < (c.setWidth 32).toNat := hw ▸ h0
        have h1' : (c.setWidth 32).toNat < 2 ^ 31 := hw ▸ h1
        simp only [mkSubFlags, mkAddFlags, evalSymFlags, evalSymCond, evalSymExpr, evalSubNoBorrow, evalAddCarry, evalSubOv,
          evalAddOv, cmn_res_w, cmn_low, cmn_add, cmn_ov (n := 31) h0' h1', cmn_carry (n := 32) h0']
    · rfl
  · rfl

def mkLogicFlags (wd : A64.Width) (res : SymExpr) : SymFlags :=
  { n := .bit wd res (wd.bits - 1)
    z := .cmp .eq wd res (.const 0#64)
    c := .ff
    v := .ff }

def simpAnd (a b : SymCond) : SymCond :=
  match a, b with
  | .ff, _ | _, .ff => .ff
  | .tt, x | x, .tt => x
  | x, y => if x = y then x else .and x y

def simpOr (a b : SymCond) : SymCond :=
  match a, b with
  | .tt, _ | _, .tt => .tt
  | .ff, x | x, .ff => x
  | x, y => if x = y then x else .or x y

def simpNot : SymCond → SymCond
  | .tt => .ff
  | .ff => .tt
  | .not c => c
  | .cmp .eq wd a b => .cmp .ne wd a b
  | .cmp .ne wd a b => .cmp .eq wd a b
  | .cmp .ult wd a b => .cmp .ule wd b a
  | .cmp .ule wd a b => .cmp .ult wd b a
  | .cmp .slt wd a b => .cmp .sle wd b a
  | .cmp .sle wd a b => .cmp .slt wd b a
  | c => .not c

theorem eval_simpAnd (ρ : SymEnv) (a b : SymCond) :
    evalSymCond ρ (simpAnd a b) = (evalSymCond ρ a && evalSymCond ρ b) := by
  unfold simpAnd
  split
  · rfl
  · simp [evalSymCond]
  · simp [evalSymCond]
  · simp [evalSymCond]
  · split
    · rename_i h; rw [h]; cases evalSymCond ρ _ <;> rfl
    · rfl

theorem eval_simpOr (ρ : SymEnv) (a b : SymCond) :
    evalSymCond ρ (simpOr a b) = (evalSymCond ρ a || evalSymCond ρ b) := by
  unfold simpOr
  split
  · rfl
  · simp [evalSymCond]
  · simp [evalSymCond]
  · simp [evalSymCond]
  · split
    · rename_i h; rw [h]; cases evalSymCond ρ _ <;> rfl
    · rfl

theorem eval_simpNot (ρ : SymEnv) (c : SymCond) :
    evalSymCond ρ (simpNot c) = !evalSymCond ρ c := by
  cases c with
  | tt => rfl
  | ff => rfl
  | not x => simp [simpNot, evalSymCond]
  | cmp op wd a b =>
    cases op <;> cases wd <;> simp only [simpNot, evalSymCond, evalSymCmp]
    · cases h : ((evalSymExpr ρ a).setWidth 32 == (evalSymExpr ρ b).setWidth 32) <;> simp_all [bne]
    · cases h : (evalSymExpr ρ a == evalSymExpr ρ b) <;> simp_all [bne]
    · cases h : ((evalSymExpr ρ a).setWidth 32 == (evalSymExpr ρ b).setWidth 32) <;> simp_all [bne]
    · cases h : (evalSymExpr ρ a == evalSymExpr ρ b) <;> simp_all [bne]
    · change decide (_ ≤ _) = !decide (_ < _)
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; omega
    · change decide (_ ≤ _) = !decide (_ < _)
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; omega
    · change decide (_ < _) = !decide (_ ≤ _)
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; omega
    · change decide (_ < _) = !decide (_ ≤ _)
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; omega
    · change decide (_ ≤ _) = !decide (_ < _)
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; omega
    · change decide (_ ≤ _) = !decide (_ < _)
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; omega
    · change decide (_ < _) = !decide (_ ≤ _)
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; omega
    · change decide (_ < _) = !decide (_ ≤ _)
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; omega
  | addOv _ _ _ => rfl
  | subOv _ _ _ => rfl
  | addCarry _ _ _ => rfl
  | subNoBorrow _ _ _ => rfl
  | mulOv _ _ _ _ => rfl
  | bit _ _ _ => rfl
  | and _ _ => rfl
  | or _ _ => rfl

def simpBin : SymBin → A64.Width → SymExpr → SymExpr → SymExpr
  | op, wd, .const a, .const b => .const (evalSymBin op wd a b)
  | .add, .x, .bin .add .x a (.const c1), .const c2 => .bin .add .x a (.const (c1 + c2))
  | .add, .x, .bin .sub .x a (.const c1), .const c2 => .bin .add .x a (.const (c2 - c1))
  | .sub, .x, .bin .add .x a (.const c1), .const c2 => .bin .add .x a (.const (c1 - c2))
  | .sub, .x, .bin .sub .x a (.const c1), .const c2 => .bin .sub .x a (.const (c1 + c2))
  | .add, wd, a, .const 0#64 => match wd with | .x => a | .w => .un (.zext 32) .x a
  | .add, wd, .const 0#64, b => match wd with | .x => b | .w => .un (.zext 32) .x b
  | .sub, wd, a, .const 0#64 => match wd with | .x => a | .w => .un (.zext 32) .x a
  | .sub, wd, a, b => if a == b then .const 0#64 else .bin .sub wd a b
  | .mul, wd, a, .const 1#64 => match wd with | .x => a | .w => .un (.zext 32) .x a
  | .mul, wd, .const 1#64, b => match wd with | .x => b | .w => .un (.zext 32) .x b
  | .mul, _, _, .const 0#64 => .const 0#64
  | .mul, _, .const 0#64, _ => .const 0#64
  | .and, _, _, .const 0#64 => .const 0#64
  | .and, _, .const 0#64, _ => .const 0#64
  | .or, wd, a, .const 0#64 => match wd with | .x => a | .w => .un (.zext 32) .x a
  | .or, wd, .const 0#64, b => match wd with | .x => b | .w => .un (.zext 32) .x b
  | .xor, wd, a, .const 0#64 => match wd with | .x => a | .w => .un (.zext 32) .x a
  | .xor, wd, .const 0#64, b => match wd with | .x => b | .w => .un (.zext 32) .x b
  | .xor, wd, a, b => if a == b then .const 0#64 else .bin .xor wd a b
  | op, wd, a, b => .bin op wd a b

private theorem zextBv_le_32_mask_w (k : Nat) (hk : k ≤ 32) (v : BitVec 64) :
    A64.State.maskWidth .w (zextBv k v) = zextBv k v := by
  have hk64 : ¬ k ≥ 64 := by omega
  simp only [A64.State.maskWidth, zextBv, hk64, ite_false]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth]
  have hlt : v.toNat % 2 ^ k < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos k)) (Nat.pow_le_pow_right (by omega) hk)
  have hlt64 : v.toNat % 2 ^ k < 2 ^ 64 :=
    Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
  rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hlt]
  exact Nat.mod_eq_of_lt hlt64

private theorem zextBv_zextBv (k m : Nat) (v : BitVec 64) :
    zextBv k (zextBv m v) = zextBv (min k m) v := by
  by_cases hm : m ≥ 64
  · by_cases hk : k ≥ 64
    · have hmin : min k m ≥ 64 := by omega
      simp [zextBv, hm, hk, hmin]
    · have hmin : min k m = k := by omega
      rw [hmin]; simp [zextBv, hm, hk]
  · by_cases hk : k ≥ 64
    · have hmin : min k m = m := by omega
      rw [hmin]; simp [zextBv, hm, hk]
    · have hmin_lt : ¬ min k m ≥ 64 := by omega
      simp only [zextBv, hm, hk, hmin_lt, ite_false]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth]
      have hlt_m : v.toNat % 2 ^ m < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos m)) (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.mod_eq_of_lt hlt_m]
      by_cases hle : k ≤ m
      · rw [Nat.min_eq_left hle, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hle)]
      · have hle' : m ≤ k := by omega
        rw [Nat.min_eq_right hle']
        have hlt_k : v.toNat % 2 ^ m < 2 ^ k :=
          Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos m)) (Nat.pow_le_pow_right (by omega) hle')
        rw [Nat.mod_eq_of_lt hlt_k]

private theorem zextBv_32_readMem_unsigned_w (mem : BitVec 64 → Option (BitVec 8))
    (mw : A64.MemWidth) (hmw : mw ≠ .x) (addr : BitVec 64) :
    zextBv 32 ((readMemFromFn mem mw false .w addr).getD 0#64) =
      (readMemFromFn mem mw false .w addr).getD 0#64 := by
  have hset : ∀ {n : Nat} (hn : n ≤ 32) (v : BitVec n), zextBv 32 (v.setWidth 64) = v.setWidth 64 := by
    intro n hn v
    simp only [zextBv, show ¬(32 ≥ 64) by omega, ite_false]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have hlt32 : v.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) hn)
    have hlt64 : v.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le hlt32 (by decide)
    rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt hlt64]
  have hopt : ∀ {n : Nat} (hn : n ≤ 32) (o : Option (BitVec n)),
      zextBv 32 ((o.map (fun v => v.setWidth 64)).getD 0#64) =
        (o.map (fun v => v.setWidth 64)).getD 0#64 := by
    intro n hn o
    cases o with
    | none => rfl
    | some v => exact hset hn v
  cases mw with
  | b => simpa [readMemFromFn] using hopt (n := 8) (by decide) (mem addr)
  | h =>
    have := hopt (n := 16) (by decide) (do
      let b0 ← mem addr
      let b1 ← mem (addr + 1#64)
      pure ((b1.setWidth 16 <<< 8) ||| b0.setWidth 16))
    simpa [readMemFromFn] using this
  | w =>
    have := hopt (n := 32) (by decide) (do
      let b0 ← mem addr
      let b1 ← mem (addr + 1#64)
      let b2 ← mem (addr + 2#64)
      let b3 ← mem (addr + 3#64)
      pure ((b3.setWidth 32 <<< 24) ||| (b2.setWidth 32 <<< 16) |||
            (b1.setWidth 32 <<< 8) ||| b0.setWidth 32))
    simpa [readMemFromFn] using this
  | x => exact absurd rfl hmw

private theorem sextBv_zextBv_le (k m : Nat) (hkm : k ≤ m) (v : BitVec 64) :
    sextBv k (zextBv m v) = sextBv k v := by
  by_cases hk : k ≥ 64
  · have hm : m ≥ 64 := by omega
    simp [sextBv, zextBv, hk, hm]
  · by_cases hm : m ≥ 64
    · simp [sextBv, zextBv, hk, hm]
    · simp only [sextBv, zextBv, hk, hm, ite_false]
      congr 1
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
      have hi64 : i < 64 := by omega
      have him : i < m := by omega
      simp [hi64, him]

private theorem zextBv_32_evalSymBin_w (op : SymBin) (hop : op ≠ .smulh ∧ op ≠ .umulh)
    (a b : BitVec 64) :
    zextBv 32 (evalSymBin op .w a b) = evalSymBin op .w a b := by
  have hm : ∀ v : BitVec 64, zextBv 32 (A64.State.maskWidth .w v) = A64.State.maskWidth .w v := by
    intro v
    have h := zextBv_le_32_mask_w 32 (by omega) v
    rw [show A64.State.maskWidth .w v = zextBv 32 v by simp [A64.State.maskWidth, zextBv]]
    exact zextBv_zextBv 32 32 v |>.trans (by simp)
  have hsw : ∀ v : BitVec 32, zextBv 32 (v.setWidth 64) = v.setWidth 64 := by
    intro v
    simp only [zextBv, show ¬(32 ≥ 64) by omega, ite_false]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have hlt32 : v.toNat < 2 ^ 32 := v.isLt
    have hlt64 : v.toNat < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt64, Nat.mod_eq_of_lt hlt32, Nat.mod_eq_of_lt hlt64]
  cases op with
  | add | sub | mul | and | or | xor => exact hm _
  | udiv =>
    simp only [evalSymBin]
    split
    · rfl
    · exact hm _
  | sdiv =>
    simp only [evalSymBin]
    split
    · rfl
    · exact hsw _
  | umod =>
    simp only [evalSymBin]
    split
    · exact hm _
    · exact hm _
  | smod =>
    simp only [evalSymBin]
    split
    · exact hm _
    · exact hsw _
  | lsl | lsr | asr | ror =>
    simp only [evalSymBin]
    exact hsw _
  | smulh => exact absurd rfl hop.1
  | umulh => exact absurd rfl hop.2

def stripZext32 : SymExpr → SymExpr
  | .un (.zext 32) .x inner => inner
  | .un (.sext 32) .x inner => inner
  | e => e

private theorem maskWidth_w_stripZext32 (ρ : SymEnv) (e : SymExpr) :
    A64.State.maskWidth .w (evalSymExpr ρ (stripZext32 e)) = A64.State.maskWidth .w (evalSymExpr ρ e) := by
  cases e with
  | un op wd inner =>
    cases op with
    | zext k =>
      cases wd with
      | x =>
        by_cases hk : k = 32
        · subst hk
          simp only [stripZext32, evalSymExpr, evalSymUn, A64.State.maskWidth, zextBv,
            show ¬(32 ≥ 64) by omega, ite_false]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_setWidth]
          have hlt : (evalSymExpr ρ inner).toNat % 2 ^ 32 < 2 ^ 64 :=
            Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
          rw [Nat.mod_eq_of_lt hlt]
          have hlt2 : (evalSymExpr ρ inner).toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
          rw [Nat.mod_eq_of_lt hlt2]
          exact (Nat.mod_eq_of_lt hlt).symm
        · simp [stripZext32, hk]
      | w => simp [stripZext32]
    | sext k =>
      cases wd with
      | x =>
        by_cases hk : k = 32
        · subst hk
          simp only [stripZext32, evalSymExpr, evalSymUn, A64.State.maskWidth, sextBv,
            show ¬(32 ≥ 64) by omega, ite_false]
          congr 1
          apply BitVec.eq_of_getLsbD_eq
          intro i hi
          simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and,
            ite_eq_left, show i < 64 by omega]
        · simp [stripZext32, hk]
      | w => simp [stripZext32]
    | _ => simp [stripZext32]
  | _ => simp [stripZext32]

private theorem evalSymBin_w_stripZext32 (ρ : SymEnv) (op : SymBin)
    (hop : op ≠ .smulh ∧ op ≠ .umulh) (a b : SymExpr) :
    evalSymBin op .w (evalSymExpr ρ (stripZext32 a)) (evalSymExpr ρ (stripZext32 b)) =
      evalSymBin op .w (evalSymExpr ρ a) (evalSymExpr ρ b) := by
  have ha := maskWidth_w_stripZext32 ρ a
  have hb := maskWidth_w_stripZext32 ρ b
  cases op with
  | smulh => exact absurd rfl hop.1
  | umulh => exact absurd rfl hop.2
  | add | sub | mul | udiv | sdiv | umod | smod | and | or | xor | lsl | lsr | asr | ror =>
    simp only [evalSymBin, ha, hb]

def wordOf : SymExpr → SymExpr
  | .bin op .w lhs rhs =>
    if op != .smulh && op != .umulh then .bin op .w lhs rhs
    else .un (.zext 32) .x (.bin op .w lhs rhs)
  | e => .un (.zext 32) .x e

private theorem evalSymExpr_wordOf (ρ : SymEnv) (e : SymExpr) :
    evalSymExpr ρ (wordOf e) = zextBv 32 (evalSymExpr ρ e) := by
  unfold wordOf
  split
  · rename_i op lhs rhs
    by_cases hc : (op != .smulh && op != .umulh) = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, bne_iff_ne] at hc
      exact (zextBv_32_evalSymBin_w op hc (evalSymExpr ρ lhs) (evalSymExpr ρ rhs)).symm
    · rw [ite_eq_right hc]; rfl
  · rfl

def simpUn : SymUn → A64.Width → SymExpr → SymExpr
  | .zext k, .w, a =>
    if k ≤ 32 then
      match a with
      | .un (.zext m) wd' inner =>
        match wd' with
        | .x => .un (.zext (min k m)) .x inner
        | .w => .un (.zext (min k (min m 32))) .x inner
      | .load mid mw false .w addr =>
        if k == 32 && mw != .x then .load mid mw false .w addr
        else .un (.zext k) .x a
      | .bin op .w lhs rhs =>
        if k == 32 && op != .smulh && op != .umulh then .bin op .w lhs rhs
        else .un (.zext k) .x a
      | _ => .un (.zext k) .x a
    else .un (.zext k) .w a
  | .zext k, .x, .un (.zext m) wd' inner =>
    match wd' with
    | .x => .un (.zext (min k m)) .x inner
    | .w => .un (.zext (min k (min m 32))) .x inner
  | .zext 32, .x, .load mid mw false .w addr =>
    if mw != .x then .load mid mw false .w addr
    else .un (.zext 32) .x (.load mid mw false .w addr)
  | .zext 32, .x, .bin op .w lhs rhs =>
    if op != .smulh && op != .umulh then .bin op .w lhs rhs
    else .un (.zext 32) .x (.bin op .w lhs rhs)
  | .zext 32, .x, .un (.sext 32) .x inner => wordOf inner
  | .sext k, .x, .un (.zext m) wd' inner =>
    match wd' with
    | .x => if k ≤ m then (if k ≥ 64 then inner else .un (.sext k) .x inner) else .un (.sext k) .x (.un (.zext m) .x inner)
    | .w => if k ≤ m && k ≤ 32 then .un (.sext k) .x inner else .un (.sext k) .x (.un (.zext m) .w inner)
  | .zext k, .x, a =>
    if k ≥ 64 then a else .un (.zext k) .x a
  | .sext k, .x, a =>
    if k ≥ 64 then a else .un (.sext k) .x a
  | op, wd, a => .un op wd a

theorem evalSymExpr_simpUn (ρ : SymEnv) (op : SymUn) (wd : A64.Width) (a : SymExpr) :
    evalSymExpr ρ (simpUn op wd a) = evalSymUn op wd (evalSymExpr ρ a) := by
  have hinnerX : ∀ (k m : Nat) (inner : SymExpr),
      zextBv (min k m) (evalSymExpr ρ inner) = zextBv k (zextBv m (evalSymExpr ρ inner)) :=
    fun k m inner => (zextBv_zextBv k m (evalSymExpr ρ inner)).symm
  have hinnerW : ∀ (k m : Nat) (inner : SymExpr),
      zextBv (min k (min m 32)) (evalSymExpr ρ inner) =
        zextBv k (A64.State.maskWidth .w (zextBv m (evalSymExpr ρ inner))) := by
    intro k m inner
    rw [show A64.State.maskWidth .w (zextBv m (evalSymExpr ρ inner)) =
        zextBv 32 (zextBv m (evalSymExpr ρ inner)) by simp [A64.State.maskWidth, zextBv]]
    rw [zextBv_zextBv 32 m, zextBv_zextBv k (min 32 m)]
    congr 1; omega
  unfold simpUn
  split
  · rename_i a' k
    by_cases hk : k ≤ 32
    · rw [ite_eq_left hk]
      have hmw := zextBv_le_32_mask_w k hk (evalSymExpr ρ a)
      split
      · rename_i m wd' inner
        cases wd' with
        | x =>
          change evalSymUn (.zext (min k m)) .x (evalSymExpr ρ inner) =
            evalSymUn (.zext k) .w (evalSymExpr ρ (.un (.zext m) .x inner))
          dsimp only [evalSymUn]
          rw [zextBv_le_32_mask_w k hk]
          exact hinnerX k m inner
        | w =>
          change evalSymUn (.zext (min k (min m 32))) .x (evalSymExpr ρ inner) =
            evalSymUn (.zext k) .w (evalSymExpr ρ (.un (.zext m) .w inner))
          dsimp only [evalSymUn]
          rw [zextBv_le_32_mask_w k hk]
          exact hinnerW k m inner
      · rename_i mid mw addr
        by_cases hc : (k == 32 && mw != .x) = true
        · rw [ite_eq_left hc]
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
          obtain ⟨rfl, hne⟩ := hc
          change evalSymExpr ρ (.load mid mw false .w addr) =
            evalSymUn (.zext 32) .w (evalSymExpr ρ (.load mid mw false .w addr))
          dsimp only [evalSymUn]
          rw [zextBv_le_32_mask_w 32 (by omega)]
          exact (zextBv_32_readMem_unsigned_w (ρ.memAt mid) mw hne (evalSymExpr ρ addr)).symm
        · rw [ite_eq_right hc]
          change evalSymUn (.zext k) .x (evalSymExpr ρ (.load mid mw false .w addr)) =
            evalSymUn (.zext k) .w (evalSymExpr ρ (.load mid mw false .w addr))
          dsimp only [evalSymUn]
          rw [zextBv_le_32_mask_w k hk]
          rfl
      · rename_i bop lhs rhs
        by_cases hc : (k == 32 && bop != .smulh && bop != .umulh) = true
        · rw [ite_eq_left hc]
          simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
          obtain ⟨⟨rfl, h1⟩, h2⟩ := hc
          change evalSymExpr ρ (.bin bop .w lhs rhs) =
            evalSymUn (.zext 32) .w (evalSymExpr ρ (.bin bop .w lhs rhs))
          dsimp only [evalSymUn]
          rw [zextBv_le_32_mask_w 32 (by omega)]
          exact (zextBv_32_evalSymBin_w bop ⟨h1, h2⟩ (evalSymExpr ρ lhs) (evalSymExpr ρ rhs)).symm
        · rw [ite_eq_right hc]
          change evalSymUn (.zext k) .x (evalSymExpr ρ (.bin bop .w lhs rhs)) =
            evalSymUn (.zext k) .w (evalSymExpr ρ (.bin bop .w lhs rhs))
          dsimp only [evalSymUn]
          rw [zextBv_le_32_mask_w k hk]
          rfl
      · change evalSymUn (.zext k) .x (evalSymExpr ρ a) = evalSymUn (.zext k) .w (evalSymExpr ρ a)
        dsimp only [evalSymUn]
        rw [hmw]
        rfl
    · rw [ite_eq_right hk]; rfl
  · rename_i k m wd' inner
    cases wd' with
    | x => exact hinnerX k m inner
    | w => exact hinnerW k m inner
  · rename_i mid mw addr
    by_cases hne : (mw != .x) = true
    · rw [ite_eq_left hne]
      have hne' : mw ≠ .x := bne_iff_ne.mp hne
      simp only [evalSymExpr, evalSymUn, A64.State.maskWidth]
      exact (zextBv_32_readMem_unsigned_w (ρ.memAt mid) mw hne' (evalSymExpr ρ addr)).symm
    · rw [ite_eq_right hne]; rfl
  · rename_i bop lhs rhs
    by_cases hc : (bop != .smulh && bop != .umulh) = true
    · rw [ite_eq_left hc]
      simp only [Bool.and_eq_true, bne_iff_ne] at hc
      simp only [evalSymExpr, evalSymUn, A64.State.maskWidth]
      exact (zextBv_32_evalSymBin_w bop hc (evalSymExpr ρ lhs) (evalSymExpr ρ rhs)).symm
    · rw [ite_eq_right hc]; rfl
  · rename_i inner
    rw [evalSymExpr_wordOf]
    exact maskWidth_w_stripZext32 ρ (.un (.sext 32) .x inner)
  · rename_i k m wd' inner
    cases wd' with
    | x =>
      by_cases hkm : k ≤ m
      · rw [ite_eq_left hkm]
        by_cases hk64 : k ≥ 64
        · rw [ite_eq_left hk64]
          have hm64 : m ≥ 64 := by omega
          simp [evalSymExpr, evalSymUn, sextBv, zextBv, A64.State.maskWidth, hk64, hm64]
        · rw [ite_eq_right hk64]
          simp only [evalSymExpr, evalSymUn, A64.State.maskWidth]
          exact (sextBv_zextBv_le k m hkm (evalSymExpr ρ inner)).symm
      · rw [ite_eq_right hkm]; rfl
    | w =>
      by_cases hc : (k ≤ m && k ≤ 32) = true
      · rw [ite_eq_left hc]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [evalSymExpr, evalSymUn, A64.State.maskWidth]
        have hmw : ((zextBv m (evalSymExpr ρ inner)).setWidth 32).setWidth 64 =
            zextBv (min 32 m) (evalSymExpr ρ inner) := by
          rw [← zextBv_zextBv 32 m]
          simp [zextBv]
        rw [hmw]
        exact (sextBv_zextBv_le k (min 32 m) (by omega) (evalSymExpr ρ inner)).symm
      · rw [ite_eq_right hc]; rfl
  · rename_i k _ _ _ _
    by_cases hk : k ≥ 64
    · rw [ite_eq_left hk]; simp [evalSymUn, zextBv, A64.State.maskWidth, hk]
    · rw [ite_eq_right hk]; rfl
  · rename_i k _
    by_cases hk : k ≥ 64
    · rw [ite_eq_left hk]; simp [evalSymUn, sextBv, A64.State.maskWidth, hk]
    · rw [ite_eq_right hk]; rfl
  · rfl

private def simpBinArg (op : SymBin) (wd : A64.Width) (e : SymExpr) : SymExpr :=
  match wd with
  | .w => if op != SymBin.smulh && op != SymBin.umulh then stripZext32 e else e
  | .x => e

def simpConst : SymExpr → SymExpr
  | .const v => .const v
  | .var id => .var id
  | .bin op wd a b =>
    let a' := simpBinArg op wd (simpConst a)
    let b' := simpBinArg op wd (simpConst b)
    match a', b' with
    | .const x, .const y => .const (evalSymBin op wd x y)
    | _, _ => simpBin op wd a' b'
  | .un op wd a =>
    let a' := simpConst a
    match a' with
    | .const x => .const (evalSymUn op wd x)
    | .ite c (.const x) (.const y) => .ite c (.const (evalSymUn op wd x)) (.const (evalSymUn op wd y))
    | _ => simpUn op wd a'
  | .extr wd a b lsb =>
    let a' := simpConst a
    let b' := simpConst b
    match a', b' with
    | .const x, .const y => .const (evalSymExtr wd x y lsb)
    | _, _ => .extr wd a' b' lsb
  | .ite c t f =>
    let t' := simpConst t
    let f' := simpConst f
    match c with
    | .cmp .ne _ (.ite c0 (.const 1#64) (.const 0#64)) (.const 0#64) => .ite c0 t' f'
    | .cmp .eq _ (.ite c0 (.const 1#64) (.const 0#64)) (.const 0#64) => .ite (simpNot c0) t' f'
    | _ =>
      match t', f' with
      | .const 0#64, .const 1#64 => .ite (simpNot c) (.const 1#64) (.const 0#64)
      | _, _ => .ite c t' f'
  | .load mid mw s wd a => .load mid mw s wd (simpConst a)

private theorem maskWidth_zext32 (v : BitVec 64) :
    A64.State.maskWidth .w v = zextBv 32 v := by
  simp [A64.State.maskWidth, zextBv]

private theorem bv_sub_sub_eq (a c1 c2 : BitVec 64) : (a - c1) - c2 = a - (c1 + c2) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.neg_add, BitVec.sub_eq_add_neg]

private theorem bv_add_sub_eq (a c1 c2 : BitVec 64) : (a + c1) - c2 = a + (c1 - c2) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem bv_sub_add_eq (a c1 c2 : BitVec 64) : (a - c1) + c2 = a + (c2 - c1) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-c1) c2]

theorem evalSymExpr_simpBin (ρ : SymEnv) (op : SymBin) (wd : A64.Width) (a b : SymExpr) :
    evalSymExpr ρ (simpBin op wd a b) = evalSymBin op wd (evalSymExpr ρ a) (evalSymExpr ρ b) := by
  cases wd <;> unfold simpBin <;> split <;> first
    | rfl
    | contradiction
    | (simp only [evalSymExpr, evalSymBin, A64.State.maskWidth]; exact (BitVec.add_assoc _ _ _).symm)
    | (simp only [evalSymExpr, evalSymBin, A64.State.maskWidth]; exact (bv_sub_add_eq _ _ _).symm)
    | (simp only [evalSymExpr, evalSymBin, A64.State.maskWidth]; exact (bv_add_sub_eq _ _ _).symm)
    | (simp only [evalSymExpr, evalSymBin, A64.State.maskWidth]; exact (bv_sub_sub_eq _ _ _).symm)
    | (split <;> simp_all [evalSymExpr, evalSymBin, A64.State.maskWidth] <;> done)
    | (simp [evalSymExpr, evalSymBin, A64.State.maskWidth, evalSymUn, zextBv]; done)

theorem eval_simpConst (ρ : SymEnv) (e : SymExpr) :
    evalSymExpr ρ (simpConst e) = evalSymExpr ρ e := by
  match e with
  | .const _ => rfl
  | .var _ => rfl
  | .bin op wd a b =>
    have iha := eval_simpConst ρ a
    have ihb := eval_simpConst ρ b
    have hbin : evalSymBin op wd
        (evalSymExpr ρ (simpBinArg op wd (simpConst a)))
        (evalSymExpr ρ (simpBinArg op wd (simpConst b))) =
        evalSymBin op wd (evalSymExpr ρ a) (evalSymExpr ρ b) := by
      cases wd with
      | x => simp only [simpBinArg, iha, ihb]
      | w =>
        simp only [simpBinArg]
        by_cases hc : (op != SymBin.smulh && op != SymBin.umulh) = true
        · simp only [hc, ite_true]
          simp only [Bool.and_eq_true, bne_iff_ne] at hc
          rw [evalSymBin_w_stripZext32 ρ op hc, iha, ihb]
        · simp only [hc, Bool.false_eq_true, ite_false, iha, ihb]
    simp only [simpConst]
    split
    · rename_i x y ha hb
      change evalSymExpr ρ (.const (evalSymBin op wd x y)) = evalSymBin op wd (evalSymExpr ρ a) (evalSymExpr ρ b)
      rw [← hbin, ha, hb]
      rfl
    · rw [evalSymExpr_simpBin, hbin]
      rfl
  | .un op wd a =>
    have iha := eval_simpConst ρ a
    simp only [simpConst]
    split
    · rename_i x ha
      change evalSymExpr ρ (.const (evalSymUn op wd x)) = evalSymUn op wd (evalSymExpr ρ a)
      rw [← iha, ha]
      rfl
    · rename_i c x y ha
      change evalSymExpr ρ (.ite c (.const (evalSymUn op wd x)) (.const (evalSymUn op wd y))) = evalSymUn op wd (evalSymExpr ρ a)
      rw [← iha, ha]
      simp only [evalSymExpr]
      cases evalSymCond ρ c <;> rfl
    · rw [evalSymExpr_simpUn, iha]
      rfl
  | .extr wd a b lsb =>
    have iha := eval_simpConst ρ a
    have ihb := eval_simpConst ρ b
    simp only [simpConst]
    split
    · rename_i x y ha hb
      change evalSymExpr ρ (.const (evalSymExtr wd x y lsb)) = evalSymExtr wd (evalSymExpr ρ a) (evalSymExpr ρ b) lsb
      rw [← iha, ← ihb, ha, hb]
      rfl
    · simp only [evalSymExpr, iha, ihb]
  | .ite c t f =>
    have iht := eval_simpConst ρ t
    have ihf := eval_simpConst ρ f
    simp only [simpConst]
    split
    · rename_i wd0 c0
      simp only [evalSymExpr, iht, ihf]
      cases wd0 <;> cases h0 : evalSymCond ρ c0 <;>
        simp [evalSymCond, evalSymCmp, evalSymExpr, h0]
    · rename_i wd0 c0
      simp only [evalSymExpr, iht, ihf, eval_simpNot]
      cases wd0 <;> cases h0 : evalSymCond ρ c0 <;>
        simp [evalSymCond, evalSymCmp, evalSymExpr, h0]
    · split
      · rename_i ht hf
        rw [ht] at iht; rw [hf] at ihf
        simp only [evalSymExpr, eval_simpNot, ← iht, ← ihf]
        cases evalSymCond ρ c <;> rfl
      · simp only [evalSymExpr, iht, ihf]
  | .load mid mw s wd a =>
    have iha := eval_simpConst ρ a
    simp only [simpConst, evalSymExpr, iha]
termination_by e

def CanonIntsOk (ρ : SymEnv) (ci : List (Nat × Bool × Nat)) : Prop :=
  ∀ p ∈ ci,
    if p.2.1 then sextBv p.2.2 (ρ.vars p.1) = ρ.vars p.1
    else zextBv p.2.2 (ρ.vars p.1) = ρ.vars p.1

def simpCanon (ci : List (Nat × Bool × Nat)) : SymExpr → SymExpr
  | .un (.sext k) .x (.var id) =>
    if ci.any (fun p => p.1 == id && p.2.1 && p.2.2 ≤ k) then .var id
    else .un (.sext k) .x (.var id)
  | .un (.zext k) .x (.var id) =>
    if ci.any (fun p => p.1 == id && !p.2.1 && p.2.2 ≤ k) then .var id
    else .un (.zext k) .x (.var id)
  | e => e

private theorem zextBv_mono (bw k : Nat) (hbk : bw ≤ k) (v : BitVec 64)
    (h : zextBv bw v = v) : zextBv k v = v := by
  by_cases hk : k ≥ 64
  · simp [zextBv, hk]
  · have hbw : ¬ bw ≥ 64 := by omega
    simp only [zextBv, hbw, hk, ite_false] at h ⊢
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbit := congrArg (fun x => x.getLsbD i) h
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and] at hbit ⊢
    by_cases hlt : i < k
    · simp [hlt]
    · have hge : ¬ i < bw := by omega
      simp only [hge, decide_false, Bool.false_and] at hbit
      simp [hlt, hbit]

private theorem sextBv_mono (bw k : Nat) (hbk : bw ≤ k) (v : BitVec 64)
    (h : sextBv bw v = v) : sextBv k v = v := by
  by_cases hk : k ≥ 64
  · simp [sextBv, hk]
  · have hbw : ¬ bw ≥ 64 := by omega
    simp only [sextBv, hbw, hk, ite_false] at h ⊢
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbit := congrArg (fun x => x.getLsbD i) h
    simp only [BitVec.getLsbD_signExtend, hi, decide_true, Bool.true_and] at hbit ⊢
    by_cases hlt : i < k
    · simp [hlt]
    · simp only [hlt, ite_false]
      have hbwlt : ¬ i < bw := by omega
      simp only [hbwlt, ite_false] at hbit
      have hmsb : ((v.setWidth k).msb) = ((v.setWidth bw).msb) := by
        cases hkeq : k with
        | zero =>
          have hbz : bw = 0 := by omega
          rw [hbz]
        | succ k' =>
          by_cases hbw0 : bw = 0
          · subst hbw0
            have hz : v = 0#64 := by
              rw [← h, show v.setWidth 0 = 0#0 from by apply BitVec.eq_of_toNat_eq; simp [Nat.mod_one]]
              decide
            subst hz; simp
          · have hkm : k' < 64 := by omega
            have hkm_bit := congrArg (fun x => x.getLsbD k') h
            simp only [BitVec.getLsbD_signExtend, hkm, decide_true, Bool.true_and] at hkm_bit
            have hmsbk : (v.setWidth (k' + 1)).msb = v.getLsbD k' := by
              rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
              have : k' < k' + 1 := by omega
              simp [this]
            rw [hmsbk, ← hkm_bit]
            by_cases hltbw : k' < bw
            · have hbweq : bw = k' + 1 := by omega
              subst hbweq
              rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_setWidth]
              simp
            · simp [hltbw]
      rw [hmsb, hbit]

theorem eval_simpCanon (ρ : SymEnv) (ci : List (Nat × Bool × Nat)) (hci : CanonIntsOk ρ ci)
    (e : SymExpr) : evalSymExpr ρ (simpCanon ci e) = evalSymExpr ρ e := by
  unfold simpCanon
  split
  · rename_i k id
    by_cases hany : ci.any (fun p => p.1 == id && p.2.1 && p.2.2 ≤ k) = true
    · rw [ite_eq_left hany]
      obtain ⟨p, hp, hmatch⟩ := List.any_eq_true.mp hany
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmatch
      obtain ⟨⟨hpid, hsign⟩, hle⟩ := hmatch
      have hok := hci p hp
      simp only [hsign, ite_true, hpid] at hok
      simp only [evalSymExpr, evalSymUn, A64.State.maskWidth]
      exact (sextBv_mono p.2.2 k hle (ρ.vars id) hok).symm
    · rw [ite_eq_right hany]
  · rename_i k id
    by_cases hany : ci.any (fun p => p.1 == id && !p.2.1 && p.2.2 ≤ k) = true
    · rw [ite_eq_left hany]
      obtain ⟨p, hp, hmatch⟩ := List.any_eq_true.mp hany
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hmatch
      obtain ⟨⟨hpid, hsign⟩, hle⟩ := hmatch
      have hok := hci p hp
      simp only [hsign, Bool.false_eq_true, ite_false, hpid] at hok
      simp only [evalSymExpr, evalSymUn, A64.State.maskWidth]
      exact (zextBv_mono p.2.2 k hle (ρ.vars id) hok).symm
    · rw [ite_eq_right hany]
  · rfl

def normSubSignOv (wd : A64.Width) (a b : SymExpr) (idx : Nat) : SymCond → Option Bool
  | .or (.and (.bit wd1 (.bin .sub wd1' a1 b1) idx1) (.subOv wd2 a2 b2))
        (.and (.not (.bit wd3 (.bin .sub wd3' a3 b3) idx3)) (.not (.subOv wd4 a4 b4))) =>
    if wd1 == wd && wd1' == wd && wd2 == wd && wd3 == wd && wd3' == wd && wd4 == wd &&
       a1 == a && a2 == a && a3 == a && a4 == a &&
       b1 == b && b2 == b && b3 == b && b4 == b &&
       idx1 == idx && idx3 == idx && idx == wd.bits - 1 then
      some true
    else none
  | .or (.and (.bit wd1 (.bin .sub wd1' a1 b1) idx1) (.not (.subOv wd2 a2 b2)))
        (.and (.not (.bit wd3 (.bin .sub wd3' a3 b3) idx3)) (.subOv wd4 a4 b4)) =>
    if wd1 == wd && wd1' == wd && wd2 == wd && wd3 == wd && wd3' == wd && wd4 == wd &&
       a1 == a && a2 == a && a3 == a && a4 == a &&
       b1 == b && b2 == b && b3 == b && b4 == b &&
       idx1 == idx && idx3 == idx && idx == wd.bits - 1 then
      some false
    else none
  | _ => none

private theorem bmod_cases (z : Int) (m h : Nat) (hm : m = 2 * h)
    (hlo : -2 * (h : Int) ≤ z) (hhi : z < 2 * (h : Int)) :
    z.bmod m = if z < -(h : Int) then z + m else if (h : Int) ≤ z then z - m else z := by
  subst hm
  have hdiv : (2 * (h : Int) + 1) / 2 = h := by omega
  by_cases h1 : z < -(h : Int)
  · have hm1 : z % (2 * (h : Int)) = z + 2 * (h : Int) := by
      have hz : z = (z + 2 * (h : Int)) + (-1) * (2 * (h : Int)) := by omega
      calc z % (2 * (h : Int))
          = ((z + 2 * (h : Int)) + (-1) * (2 * (h : Int))) % (2 * (h : Int)) := by rw [← hz]
        _ = (z + 2 * (h : Int)) % (2 * (h : Int)) := Int.add_mul_emod_self_right _ _ _
        _ = z + 2 * (h : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [ite_eq_left h1]; simp [Int.bmod, hdiv, hm1]; omega
  · by_cases h2 : (h : Int) ≤ z
    · have hm2 : z % (2 * (h : Int)) = z := Int.emod_eq_of_lt (by omega) (by omega)
      rw [ite_eq_right h1, ite_eq_left h2]; simp [Int.bmod, hdiv, hm2]; omega
    · by_cases h3 : z < 0
      · have hm3 : z % (2 * (h : Int)) = z + 2 * (h : Int) := by
          have hz : z = (z + 2 * (h : Int)) + (-1) * (2 * (h : Int)) := by omega
          calc z % (2 * (h : Int))
              = ((z + 2 * (h : Int)) + (-1) * (2 * (h : Int))) % (2 * (h : Int)) := by rw [← hz]
            _ = (z + 2 * (h : Int)) % (2 * (h : Int)) := Int.add_mul_emod_self_right _ _ _
            _ = z + 2 * (h : Int) := Int.emod_eq_of_lt (by omega) (by omega)
        rw [ite_eq_right h1, ite_eq_right h2]; simp [Int.bmod, hdiv, hm3]; omega
      · have hm4 : z % (2 * (h : Int)) = z := Int.emod_eq_of_lt (by omega) (by omega)
        rw [ite_eq_right h1, ite_eq_right h2]; simp [Int.bmod, hdiv, hm4]; omega

private theorem ov_aux (d : Int) (m h : Nat) (hm : m = 2 * h) (hpos : 0 < h)
    (hlo : -2 * (h : Int) ≤ d) (hhi : d < 2 * (h : Int)) :
    (decide (d.bmod m < 0) != (d.bmod m != d)) = decide (d < 0) := by
  have hbm := bmod_cases d m h hm hlo hhi
  rw [hbm]
  by_cases h1 : d < -(h : Int)
  · rw [ite_eq_left h1]
    have e1 : decide (d + ↑m < 0) = false := decide_eq_false (by omega)
    have e2 : (d + ↑m != d) = true := by simp [bne]; omega
    have e3 : decide (d < 0) = true := decide_eq_true (by omega)
    rw [e1, e2, e3]; rfl
  · by_cases h2 : (h : Int) ≤ d
    · rw [ite_eq_right h1, ite_eq_left h2]
      have e1 : decide (d - ↑m < 0) = true := decide_eq_true (by omega)
      have e2 : (d - ↑m != d) = true := by simp [bne]; omega
      have e3 : decide (d < 0) = false := decide_eq_false (by omega)
      rw [e1, e2, e3]; rfl
    · rw [ite_eq_right h1, ite_eq_right h2]
      have e2 : (d != d) = false := by simp [bne]
      rw [e2]; cases decide (d < 0) <;> rfl

private theorem decide_eq_of_iff {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p = decide q := by
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  exact h

private theorem sub_msb_xor_ov_32 (x y : BitVec 32) :
    ((x - y).getLsbD 31 != ((x - y).toInt != x.toInt - y.toInt)) = decide (x.toInt < y.toInt) := by
  have hx := BitVec.le_toInt x
  have hx' : x.toInt < 2^31 := BitVec.toInt_lt
  have hy := BitVec.le_toInt y
  have hy' : y.toInt < 2^31 := BitVec.toInt_lt
  have hsub : (x - y).toInt = (x.toInt - y.toInt).bmod (2^32) := BitVec.toInt_sub
  have hmsb : (x - y).getLsbD 31 = decide ((x - y).toInt < 0) := by
    have : (x - y).getLsbD 31 = (x - y).msb := by
      rw [BitVec.msb_eq_getLsbD_last]
    rw [this, BitVec.msb_eq_toInt]
  rw [hmsb, hsub, ov_aux (x.toInt - y.toInt) (2^32) (2^31) (by omega) (by omega) (by omega) (by omega)]
  exact decide_eq_of_iff (by omega)

private theorem sub_msb_xor_ov_64 (x y : BitVec 64) :
    ((x - y).getLsbD 63 != ((x - y).toInt != x.toInt - y.toInt)) = decide (x.toInt < y.toInt) := by
  have hx := BitVec.le_toInt x
  have hx' : x.toInt < 2^63 := BitVec.toInt_lt
  have hy := BitVec.le_toInt y
  have hy' : y.toInt < 2^63 := BitVec.toInt_lt
  have hsub : (x - y).toInt = (x.toInt - y.toInt).bmod (2^64) := BitVec.toInt_sub
  have hmsb : (x - y).getLsbD 63 = decide ((x - y).toInt < 0) := by
    have : (x - y).getLsbD 63 = (x - y).msb := by
      rw [BitVec.msb_eq_getLsbD_last]
    rw [this, BitVec.msb_eq_toInt]
  rw [hmsb, hsub, ov_aux (x.toInt - y.toInt) (2^64) (2^63) (by omega) (by omega) (by omega) (by omega)]
  exact decide_eq_of_iff (by omega)

private theorem sub_eq_zero_32 (x y : BitVec 32) : (x - y = 0#32) ↔ (x = y) := by
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_sub] at ht
    have hx := x.isLt; have hy := y.isLt
    exact BitVec.eq_of_toNat_eq (by change _ = 0 at ht; omega)
  · intro h; subst h; exact BitVec.sub_self x

private theorem sub_eq_zero_64 (x y : BitVec 64) : (x - y = 0#64) ↔ (x = y) := by
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_sub] at ht
    have hx := x.isLt; have hy := y.isLt
    exact BitVec.eq_of_toNat_eq (by change _ = 0 at ht; omega)
  · intro h; subst h; exact BitVec.sub_self x

private theorem sub_nv_eq_32 (x y : BitVec 32) :
    (((x - y).getLsbD 31 && ((x - y).toInt != x.toInt - y.toInt)) ||
     (!(x - y).getLsbD 31 && !((x - y).toInt != x.toInt - y.toInt))) = decide (y.toInt ≤ x.toInt) := by
  have hm := sub_msb_xor_ov_32 x y
  rw [show decide (y.toInt ≤ x.toInt) = !decide (x.toInt < y.toInt) by
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; omega]
  rw [← hm]
  cases (x - y).getLsbD 31 <;> cases ((x - y).toInt != x.toInt - y.toInt) <;> rfl

private theorem sub_nv_eq_64 (x y : BitVec 64) :
    (((x - y).getLsbD 63 && ((x - y).toInt != x.toInt - y.toInt)) ||
     (!(x - y).getLsbD 63 && !((x - y).toInt != x.toInt - y.toInt))) = decide (y.toInt ≤ x.toInt) := by
  have hm := sub_msb_xor_ov_64 x y
  rw [show decide (y.toInt ≤ x.toInt) = !decide (x.toInt < y.toInt) by
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; omega]
  rw [← hm]
  cases (x - y).getLsbD 63 <;> cases ((x - y).toInt != x.toInt - y.toInt) <;> rfl

private theorem sub_nv_ne_32 (x y : BitVec 32) :
    (((x - y).getLsbD 31 && !((x - y).toInt != x.toInt - y.toInt)) ||
     (!(x - y).getLsbD 31 && ((x - y).toInt != x.toInt - y.toInt))) = decide (x.toInt < y.toInt) := by
  have hm := sub_msb_xor_ov_32 x y
  rw [← hm]
  cases (x - y).getLsbD 31 <;> cases ((x - y).toInt != x.toInt - y.toInt) <;> rfl

private theorem sub_nv_ne_64 (x y : BitVec 64) :
    (((x - y).getLsbD 63 && !((x - y).toInt != x.toInt - y.toInt)) ||
     (!(x - y).getLsbD 63 && ((x - y).toInt != x.toInt - y.toInt))) = decide (x.toInt < y.toInt) := by
  have hm := sub_msb_xor_ov_64 x y
  rw [← hm]
  cases (x - y).getLsbD 63 <;> cases ((x - y).toInt != x.toInt - y.toInt) <;> rfl

def normCondAnd (c1 c2 : SymCond) : SymCond :=
  match c1, c2 with
  | .subNoBorrow wd a b, .not (.cmp .eq wd' (.bin .sub wd'' a' b') (.const 0#64)) =>
    if wd == wd' && wd == wd'' && a == a' && b == b' then .cmp .ult wd b a else .and c1 c2
  | .not (.cmp .eq wd0 (.bin .sub wd0' a0 b0) (.const 0#64)),
    .or (.and (.bit wd (.bin .sub wd1 a b) idx) (.subOv wd2 a' b'))
        (.and (.not (.bit wd3 (.bin .sub wd4 a'' b'') idx')) (.not (.subOv wd5 a''' b'''))) =>
    if wd0 == wd && wd0' == wd && wd1 == wd && wd2 == wd && wd3 == wd && wd4 == wd && wd5 == wd &&
       a0 == a && a' == a && a'' == a && a''' == a &&
       b0 == b && b' == b && b'' == b && b''' == b &&
       idx == wd.bits - 1 && idx' == wd.bits - 1 then
      .cmp .slt wd b a
    else .and c1 c2
  | _, _ => .and c1 c2

def normCondOr (c1 c2 : SymCond) : SymCond :=
  match c1, c2 with
  | .not (.subNoBorrow wd a b), .cmp .eq wd' (.bin .sub wd'' a' b') (.const 0#64) =>
    if wd == wd' && wd == wd'' && a == a' && b == b' then .cmp .ule wd a b else .or c1 c2
  | .and (.bit wd (.bin .sub wd1 a b) idx) (.subOv wd2 a' b'),
    .and (.not (.bit wd3 (.bin .sub wd4 a'' b'') idx')) (.not (.subOv wd5 a''' b''')) =>
    if wd == wd1 && wd == wd2 && wd == wd3 && wd == wd4 && wd == wd5 &&
       a == a' && a == a'' && a == a''' && b == b' && b == b'' && b == b''' &&
       idx == wd.bits - 1 && idx' == wd.bits - 1 then
      .cmp .sle wd b a
    else .or c1 c2
  | .and (.bit wd (.bin .sub wd1 a b) idx) (.not (.subOv wd2 a' b')),
    .and (.not (.bit wd3 (.bin .sub wd4 a'' b'') idx')) (.subOv wd5 a''' b''') =>
    if wd == wd1 && wd == wd2 && wd == wd3 && wd == wd4 && wd == wd5 &&
       a == a' && a == a'' && a == a''' && b == b' && b == b'' && b == b''' &&
       idx == wd.bits - 1 && idx' == wd.bits - 1 then
      .cmp .slt wd a b
    else .or c1 c2
  | .cmp .eq wd0 (.bin .sub wd0' a0 b0) (.const 0#64),
    .or (.and (.bit wd (.bin .sub wd1 a b) idx) (.not (.subOv wd2 a' b')))
        (.and (.not (.bit wd3 (.bin .sub wd4 a'' b'') idx')) (.subOv wd5 a''' b''')) =>
    if wd0 == wd && wd0' == wd && wd1 == wd && wd2 == wd && wd3 == wd && wd4 == wd && wd5 == wd &&
       a0 == a && a' == a && a'' == a && a''' == a &&
       b0 == b && b' == b && b'' == b && b''' == b &&
       idx == wd.bits - 1 && idx' == wd.bits - 1 then
      .cmp .sle wd a b
    else .or c1 c2
  | _, _ => .or c1 c2

def normCond (c : SymCond) : SymCond :=
  match c with
  | .cmp .eq wd (.bin .sub wd' a b) (.const v) =>
    if v == 0#64 && wd == wd' then .cmp .eq wd a b else c
  | .cmp .ne wd (.bin .sub wd' a b) (.const v) =>
    if v == 0#64 && wd == wd' then .cmp .ne wd a b else c
  | .subNoBorrow wd a b => .cmp .ule wd b a
  | .not (.subNoBorrow wd a b) => .cmp .ult wd a b
  | .and c1 c2 => normCondAnd c1 c2
  | .or c1 c2 => normCondOr c1 c2
  | _ => c

private theorem eval_sub_bin_32 (ρ : SymEnv) (a b : SymExpr) :
    (evalSymExpr ρ (.bin .sub .w a b)).setWidth 32 = (evalSymExpr ρ a).setWidth 32 - (evalSymExpr ρ b).setWidth 32 := by
  simp only [evalSymExpr, evalSymBin, A64.State.maskWidth]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
  omega

private theorem eval_sub_bin_64 (ρ : SymEnv) (a b : SymExpr) :
    evalSymExpr ρ (.bin .sub .x a b) = evalSymExpr ρ a - evalSymExpr ρ b := rfl

private theorem eval_normCond_cmp (ρ : SymEnv) (op : SymCmp) (wd : A64.Width) (lhs rhs : SymExpr) :
    evalSymCond ρ (normCond (.cmp op wd lhs rhs)) = evalSymCond ρ (.cmp op wd lhs rhs) := by
  cases op <;> try rfl
  · cases lhs <;> try rfl
    rename_i op' wd' a b
    cases op' <;> try rfl
    cases rhs <;> try rfl
    rename_i v
    change evalSymCond ρ (if v == 0#64 && wd == wd' then .cmp .eq wd a b else .cmp .eq wd (.bin .sub wd' a b) (.const v)) = _
    by_cases h : (v == 0#64 && wd == wd') = true
    · rw [ite_eq_left h]
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases wd
      · simp only [evalSymCond, evalSymCmp, eval_sub_bin_32]
        exact decide_eq_of_iff (sub_eq_zero_32 _ _).symm
      · simp only [evalSymCond, evalSymCmp, eval_sub_bin_64]
        exact decide_eq_of_iff (sub_eq_zero_64 _ _).symm
    · rw [ite_eq_right h]
  · cases lhs <;> try rfl
    rename_i op' wd' a b
    cases op' <;> try rfl
    cases rhs <;> try rfl
    rename_i v
    change evalSymCond ρ (if v == 0#64 && wd == wd' then .cmp .ne wd a b else .cmp .ne wd (.bin .sub wd' a b) (.const v)) = _
    by_cases h : (v == 0#64 && wd == wd') = true
    · rw [ite_eq_left h]
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases wd
      · simp only [evalSymCond, evalSymCmp, eval_sub_bin_32, bne]
        exact congrArg (!·) (decide_eq_of_iff (sub_eq_zero_32 _ _).symm)
      · simp only [evalSymCond, evalSymCmp, eval_sub_bin_64, bne]
        exact congrArg (!·) (decide_eq_of_iff (sub_eq_zero_64 _ _).symm)
    · rw [ite_eq_right h]

private theorem eval_sub_w_32 (x y : BitVec 64) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x) - BitVec.setWidth 64 (BitVec.setWidth 32 y)))) =
    BitVec.setWidth 32 x - BitVec.setWidth 32 y := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_setWidth, BitVec.toNat_sub]
  omega

private theorem eval_sub_w_bit31 (x y : BitVec 64) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x) - BitVec.setWidth 64 (BitVec.setWidth 32 y)))).getLsbD 31 =
    (BitVec.setWidth 32 x - BitVec.setWidth 32 y).getLsbD 31 := by
  have : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x) - BitVec.setWidth 64 (BitVec.setWidth 32 y)))) =
      BitVec.setWidth 32 x - BitVec.setWidth 32 y := eval_sub_w_32 x y
  rw [← this]; simp

private theorem decide_lt_eq_le_nat {a b : Nat} (h : a ≠ b) :
    decide (b < a) = decide (b ≤ a) :=
  decide_eq_of_iff (by omega)

private theorem decide_le_eq_not_nat {a b : Nat} (h : a ≠ b) :
    decide (a ≤ b) = !decide (b ≤ a) := by
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; omega

private theorem decide_lt_eq_le_int {a b : Int} (h : a ≠ b) :
    decide (b < a) = decide (b ≤ a) :=
  decide_eq_of_iff (by omega)

private theorem decide_le_eq_not_int {a b : Int} (h : a ≠ b) :
    decide (a ≤ b) = !decide (b ≤ a) := by
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; omega

private theorem slt_iff_ne_and_sle_32 (x y : BitVec 32) :
    decide (y.toInt < x.toInt) = (!decide (x = y) && decide (y.toInt ≤ x.toInt)) := by
  by_cases h : x.toInt = y.toInt
  · have : x = y := BitVec.eq_of_toInt_eq h
    simp [this]
  · have hne : x ≠ y := fun he => h (congrArg BitVec.toInt he)
    simp only [hne, decide_false, Bool.not_false, Bool.true_and]
    exact decide_eq_of_iff (by omega)

private theorem sle_iff_eq_or_slt_32 (x y : BitVec 32) :
    decide (x.toInt ≤ y.toInt) = (decide (x = y) || decide (x.toInt < y.toInt)) := by
  by_cases h : x.toInt = y.toInt
  · have : x = y := BitVec.eq_of_toInt_eq h
    simp [this]
  · have hne : x ≠ y := fun he => h (congrArg BitVec.toInt he)
    simp only [hne, decide_false, Bool.false_or]
    exact decide_eq_of_iff (by omega)

private theorem eval_normCond_and (ρ : SymEnv) (c1 c2 : SymCond) :
    evalSymCond ρ (normCondAnd c1 c2) = evalSymCond ρ (.and c1 c2) := by
  unfold normCondAnd
  split
  · rename_i wd a b wd' wd'' a' b'
    by_cases h : (wd == wd' && wd == wd'' && a == a' && b == b') = true
    · rw [ite_eq_left h]
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
      cases wd
      · simp only [evalSymCond, evalSymCmp, evalSubNoBorrow, evalSymExpr, evalSymBin, A64.State.maskWidth]
        have hz := decide_eq_of_iff (sub_eq_zero_32 ((evalSymExpr ρ a).setWidth 32) ((evalSymExpr ρ b).setWidth 32))
        change ((evalSymExpr ρ a).setWidth 32 - (evalSymExpr ρ b).setWidth 32 == 0#32) = _ at hz
        rw [eval_sub_w_32, show BitVec.setWidth 32 0#64 = 0#32 from rfl, hz]
        by_cases h1 : ((evalSymExpr ρ a).setWidth 32).toNat = ((evalSymExpr ρ b).setWidth 32).toNat
        · have heq : (evalSymExpr ρ a).setWidth 32 = (evalSymExpr ρ b).setWidth 32 := BitVec.eq_of_toNat_eq h1
          simp [heq]
        · have hne : (evalSymExpr ρ a).setWidth 32 ≠ (evalSymExpr ρ b).setWidth 32 := fun he => h1 (congrArg BitVec.toNat he)
          simp only [hne, decide_false, Bool.not_false, Bool.and_true]
          exact decide_eq_of_iff (by omega)
      · simp only [evalSymCond, evalSymCmp, evalSubNoBorrow, evalSymExpr, evalSymBin, A64.State.maskWidth]
        have hz := decide_eq_of_iff (sub_eq_zero_64 (evalSymExpr ρ a) (evalSymExpr ρ b))
        change (evalSymExpr ρ a - evalSymExpr ρ b == 0#64) = _ at hz
        rw [hz]
        by_cases h1 : (evalSymExpr ρ a).toNat = (evalSymExpr ρ b).toNat
        · have heq : evalSymExpr ρ a = evalSymExpr ρ b := BitVec.eq_of_toNat_eq h1
          simp [heq]
        · have hne : evalSymExpr ρ a ≠ evalSymExpr ρ b := fun he => h1 (congrArg BitVec.toNat he)
          simp only [hne, decide_false, Bool.not_false, Bool.and_true]
          exact decide_eq_of_iff (by omega)
    · rw [ite_eq_right h]
  · rename_i wd0 wd0' a0 b0 wd wd1 a b idx wd2 a' b' wd3 wd4 a'' b'' idx' wd5 a''' b'''
    by_cases h : (wd0 == wd && wd0' == wd && wd1 == wd && wd2 == wd && wd3 == wd && wd4 == wd && wd5 == wd &&
       a0 == a && a' == a && a'' == a && a''' == a &&
       b0 == b && b' == b && b'' == b && b''' == b &&
       idx == wd.bits - 1 && idx' == wd.bits - 1) = true
    · rw [ite_eq_left h]
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
      cases wd5
      · simp only [evalSymCond, evalSymCmp, evalSubOv, evalSymExpr, evalSymBin, A64.State.maskWidth, A64.Width.bits]
        have hz := decide_eq_of_iff (sub_eq_zero_32 ((evalSymExpr ρ a''').setWidth 32) ((evalSymExpr ρ b''').setWidth 32))
        change ((evalSymExpr ρ a''').setWidth 32 - (evalSymExpr ρ b''').setWidth 32 == 0#32) = _ at hz
        rw [eval_sub_w_32, show BitVec.setWidth 32 0#64 = 0#32 from rfl, hz, sub_nv_eq_32]
        exact slt_iff_ne_and_sle_32 ((evalSymExpr ρ a''').setWidth 32) ((evalSymExpr ρ b''').setWidth 32)
      · simp only [evalSymCond, evalSymCmp, evalSubOv, evalSymExpr, evalSymBin, A64.State.maskWidth, A64.Width.bits]
        have hz := decide_eq_of_iff (sub_eq_zero_64 (evalSymExpr ρ a''') (evalSymExpr ρ b'''))
        change (evalSymExpr ρ a''' - evalSymExpr ρ b''' == 0#64) = _ at hz
        rw [hz, sub_nv_eq_64]
        by_cases h1 : (evalSymExpr ρ a''').toInt = (evalSymExpr ρ b''').toInt
        · have heq : evalSymExpr ρ a''' = evalSymExpr ρ b''' := BitVec.eq_of_toInt_eq h1
          simp [heq]
        · have hne : evalSymExpr ρ a''' ≠ evalSymExpr ρ b''' := fun he => h1 (congrArg BitVec.toInt he)
          simp [hne]; omega
    · rw [ite_eq_right h]
  · rfl

private theorem eval_normCond_or (ρ : SymEnv) (c1 c2 : SymCond) :
    evalSymCond ρ (normCondOr c1 c2) = evalSymCond ρ (.or c1 c2) := by
  unfold normCondOr
  split
  · rename_i wd a b wd' wd'' a' b'
    by_cases h : (wd == wd' && wd == wd'' && a == a' && b == b') = true
    · rw [ite_eq_left h]
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
      cases wd
      · simp only [evalSymCond, evalSymCmp, evalSubNoBorrow, evalSymExpr, evalSymBin, A64.State.maskWidth]
        have hz := decide_eq_of_iff (sub_eq_zero_32 ((evalSymExpr ρ a).setWidth 32) ((evalSymExpr ρ b).setWidth 32))
        change ((evalSymExpr ρ a).setWidth 32 - (evalSymExpr ρ b).setWidth 32 == 0#32) = _ at hz
        rw [eval_sub_w_32, show BitVec.setWidth 32 0#64 = 0#32 from rfl, hz]
        by_cases h1 : ((evalSymExpr ρ a).setWidth 32).toNat = ((evalSymExpr ρ b).setWidth 32).toNat
        · have heq : (evalSymExpr ρ a).setWidth 32 = (evalSymExpr ρ b).setWidth 32 := BitVec.eq_of_toNat_eq h1
          simp [heq]
        · have hne : (evalSymExpr ρ a).setWidth 32 ≠ (evalSymExpr ρ b).setWidth 32 := fun he => h1 (congrArg BitVec.toNat he)
          simp only [hne, decide_false, Bool.or_false]
          exact decide_le_eq_not_nat h1
      · simp only [evalSymCond, evalSymCmp, evalSubNoBorrow, evalSymExpr, evalSymBin, A64.State.maskWidth]
        have hz := decide_eq_of_iff (sub_eq_zero_64 (evalSymExpr ρ a) (evalSymExpr ρ b))
        change (evalSymExpr ρ a - evalSymExpr ρ b == 0#64) = _ at hz
        rw [hz]
        by_cases h1 : (evalSymExpr ρ a).toNat = (evalSymExpr ρ b).toNat
        · have heq : evalSymExpr ρ a = evalSymExpr ρ b := BitVec.eq_of_toNat_eq h1
          simp [heq]
        · have hne : evalSymExpr ρ a ≠ evalSymExpr ρ b := fun he => h1 (congrArg BitVec.toNat he)
          simp only [hne, decide_false, Bool.or_false]
          exact decide_le_eq_not_nat h1
    · rw [ite_eq_right h]
  · rename_i wd wd1 a b idx wd2 a' b' wd3 wd4 a'' b'' idx' wd5 a''' b'''
    by_cases h : (wd == wd1 && wd == wd2 && wd == wd3 && wd == wd4 && wd == wd5 &&
       a == a' && a == a'' && a == a''' && b == b' && b == b'' && b == b''' &&
       idx == wd.bits - 1 && idx' == wd.bits - 1) = true
    · rw [ite_eq_left h]
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
      cases wd
      · simp only [evalSymCond, evalSymCmp, evalSubOv, evalSymExpr, evalSymBin, A64.State.maskWidth, A64.Width.bits]
        rw [eval_sub_w_32]
        exact (sub_nv_eq_32 _ _).symm
      · simp only [evalSymCond, evalSymCmp, evalSubOv, evalSymExpr, evalSymBin, A64.State.maskWidth, A64.Width.bits]
        exact (sub_nv_eq_64 _ _).symm
    · rw [ite_eq_right h]
  · rename_i wd wd1 a b idx wd2 a' b' wd3 wd4 a'' b'' idx' wd5 a''' b'''
    by_cases h : (wd == wd1 && wd == wd2 && wd == wd3 && wd == wd4 && wd == wd5 &&
       a == a' && a == a'' && a == a''' && b == b' && b == b'' && b == b''' &&
       idx == wd.bits - 1 && idx' == wd.bits - 1) = true
    · rw [ite_eq_left h]
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
      cases wd
      · simp only [evalSymCond, evalSymCmp, evalSubOv, evalSymExpr, evalSymBin, A64.State.maskWidth, A64.Width.bits]
        rw [eval_sub_w_32]
        exact (sub_nv_ne_32 _ _).symm
      · simp only [evalSymCond, evalSymCmp, evalSubOv, evalSymExpr, evalSymBin, A64.State.maskWidth, A64.Width.bits]
        exact (sub_nv_ne_64 _ _).symm
    · rw [ite_eq_right h]
  · rename_i wd0 wd0' a0 b0 wd wd1 a b idx wd2 a' b' wd3 wd4 a'' b'' idx' wd5 a''' b'''
    by_cases h : (wd0 == wd && wd0' == wd && wd1 == wd && wd2 == wd && wd3 == wd && wd4 == wd && wd5 == wd &&
       a0 == a && a' == a && a'' == a && a''' == a &&
       b0 == b && b' == b && b'' == b && b''' == b &&
       idx == wd.bits - 1 && idx' == wd.bits - 1) = true
    · rw [ite_eq_left h]
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
      cases wd5
      · simp only [evalSymCond, evalSymCmp, evalSubOv, evalSymExpr, evalSymBin, A64.State.maskWidth, A64.Width.bits]
        have hz := decide_eq_of_iff (sub_eq_zero_32 ((evalSymExpr ρ a''').setWidth 32) ((evalSymExpr ρ b''').setWidth 32))
        change ((evalSymExpr ρ a''').setWidth 32 - (evalSymExpr ρ b''').setWidth 32 == 0#32) = _ at hz
        rw [eval_sub_w_32, show BitVec.setWidth 32 0#64 = 0#32 from rfl, hz, sub_nv_ne_32]
        exact sle_iff_eq_or_slt_32 ((evalSymExpr ρ a''').setWidth 32) ((evalSymExpr ρ b''').setWidth 32)
      · simp only [evalSymCond, evalSymCmp, evalSubOv, evalSymExpr, evalSymBin, A64.State.maskWidth, A64.Width.bits]
        have hz := decide_eq_of_iff (sub_eq_zero_64 (evalSymExpr ρ a''') (evalSymExpr ρ b'''))
        change (evalSymExpr ρ a''' - evalSymExpr ρ b''' == 0#64) = _ at hz
        rw [hz, sub_nv_ne_64]
        by_cases h1 : (evalSymExpr ρ a''').toInt = (evalSymExpr ρ b''').toInt
        · have heq : evalSymExpr ρ a''' = evalSymExpr ρ b''' := BitVec.eq_of_toInt_eq h1
          simp [heq]
        · have hne : evalSymExpr ρ a''' ≠ evalSymExpr ρ b''' := fun he => h1 (congrArg BitVec.toInt he)
          simp [hne]; omega
    · rw [ite_eq_right h]
  · rfl

theorem eval_normCond (ρ : SymEnv) (c : SymCond) :
    evalSymCond ρ (normCond c) = evalSymCond ρ c := by
  cases c with
  | cmp op wd lhs rhs => exact eval_normCond_cmp ρ op wd lhs rhs
  | subNoBorrow wd a b => cases wd <;> rfl
  | not inner =>
    cases inner with
    | subNoBorrow wd a b =>
      cases wd <;> simp only [normCond, evalSymCond, evalSymCmp, evalSubNoBorrow]
      · rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; omega
      · rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]; omega
    | _ => rfl
  | and c1 c2 => exact eval_normCond_and ρ c1 c2
  | or c1 c2 => exact eval_normCond_or ρ c1 c2
  | tt => rfl
  | ff => rfl
  | addOv _ _ _ => rfl
  | subOv _ _ _ => rfl
  | addCarry _ _ _ => rfl
  | mulOv _ _ _ _ => rfl
  | bit _ _ _ => rfl

def plainCond (cc : A64.Cond) (f : SymFlags) : SymCond :=
  match cc with
  | .ge | .lt | .gt | .le => mkCondExpr cc (cmnView f)
  | _ => mkCondExpr cc f

theorem eval_plainCond (ρ : SymEnv) (cc : A64.Cond) (f : SymFlags) :
    evalSymCond ρ (plainCond cc f) = A64.Nzcv.condHolds cc (evalSymFlags ρ f) := by
  unfold plainCond
  split <;> first | rw [eval_mkCondExpr, eval_cmnView] | exact eval_mkCondExpr ρ _ f

def foldCond : SymCond → SymCond
  | .not (.cmp .eq .x (.bin .sub .x (.const a) (.const b)) (.const v)) => if a - b = v then .ff else .tt
  | .cmp .eq .x (.const a) (.const b) => if a = b then .tt else .ff
  | c => c

theorem eval_foldCond (ρ : SymEnv) (c : SymCond) : evalSymCond ρ (foldCond c) = evalSymCond ρ c := by
  unfold foldCond
  split
  · rename_i a b v
    by_cases h : a - b = v <;>
      simp [h, evalSymCond, evalSymCmp, evalSymExpr, evalSymBin, A64.State.maskWidth]
  · rename_i a b
    by_cases h : a = b <;> simp [h, evalSymCond, evalSymCmp, evalSymExpr]
  · rfl

def pick (b : Bool) (c t : SymCond) : SymCond := if b then simpOr (simpNot c) t else simpAnd c t

theorem eval_pick (ρ : SymEnv) (b : Bool) (c t : SymCond) :
    evalSymCond ρ (pick b c t) = if evalSymCond ρ c = true then evalSymCond ρ t else b := by
  unfold pick
  cases b
  · rw [ite_eq_right Bool.false_ne_true, eval_simpAnd]
    cases evalSymCond ρ c <;> simp
  · rw [ite_eq_left rfl, eval_simpOr, eval_simpNot]
    cases evalSymCond ρ c <;> simp

def ccmpFlags (c : SymCond) (t : SymFlags) (z : A64.Nzcv) : SymFlags :=
  { n := pick z.n c t.n
    z := pick z.z c t.z
    c := pick z.c c t.c
    v := pick z.v c t.v }

theorem eval_ccmpFlags (ρ : SymEnv) (c : SymCond) (t : SymFlags) (z : A64.Nzcv) :
    evalSymFlags ρ (ccmpFlags c t z) = if evalSymCond ρ c = true then evalSymFlags ρ t else z := by
  simp only [evalSymFlags, ccmpFlags, eval_pick]
  cases evalSymCond ρ c <;> simp

def isOr : SymCond → Bool
  | .or _ _ => true
  | _ => false

def behind (f : SymFlags) : Option (SymCond × SymFlags) :=
  match f.v with
  | .and c (.subOv wd a b) => some (c, mkSubFlags wd a b)
  | .or c (.subOv wd a b) => some (simpNot c, mkSubFlags wd a b)
  | .and c (.addOv wd a b) => some (c, mkAddFlags wd a b)
  | .or c (.addOv wd a b) => some (simpNot c, mkAddFlags wd a b)
  | _ => none

def condExpr (cc : A64.Cond) (f : SymFlags) : SymCond :=
  match behind f with
  | some (c, t) =>
    let z : A64.Nzcv := { n := isOr f.n, z := isOr f.z, c := isOr f.c, v := isOr f.v }
    if f = ccmpFlags c t z then pick (A64.Nzcv.condHolds cc z) c (normCond (simpNot (simpNot (plainCond cc t))))
    else plainCond cc f
  | none => plainCond cc f

theorem eval_condExpr (ρ : SymEnv) (cc : A64.Cond) (f : SymFlags) :
    evalSymCond ρ (condExpr cc f) = A64.Nzcv.condHolds cc (evalSymFlags ρ f) := by
  unfold condExpr
  split
  · rename_i c t _
    dsimp only
    generalize ({ n := isOr f.n, z := isOr f.z, c := isOr f.c, v := isOr f.v } : A64.Nzcv) = z
    split
    · rename_i h
      rw [h, eval_pick, eval_ccmpFlags, eval_normCond, eval_simpNot, eval_simpNot, Bool.not_not, eval_plainCond]
      cases evalSymCond ρ c <;> simp
    · exact eval_plainCond ρ cc f
  · exact eval_plainCond ρ cc f

def exprEq (a b : SymExpr) : Bool := a == b

def condEqPair : SymCond → SymCond → Bool
  | .cmp .eq wd1 x1 y1, .cmp .eq wd2 x2 y2 => wd1 == wd2 && x1 == y2 && y1 == x2
  | .cmp .ne wd1 x1 y1, .cmp .ne wd2 x2 y2 => wd1 == wd2 && x1 == y2 && y1 == x2
  | .and a1 a2, .and b1 b2 => (a1 == b1 && a2 == b2) || (a1 == b2 && a2 == b1)
  | .or a1 a2, .or b1 b2 => (a1 == b1 && a2 == b2) || (a1 == b2 && a2 == b1)
  | _, _ => false

private theorem condEqPair_sound (a b : SymCond) (h : condEqPair a b = true) (ρ : SymEnv) :
    evalSymCond ρ a = evalSymCond ρ b := by
  unfold condEqPair at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    cases ‹A64.Width› <;> simp only [evalSymCond, evalSymCmp]
    · exact decide_eq_of_iff eq_comm
    · exact decide_eq_of_iff eq_comm
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    cases ‹A64.Width› <;> simp only [evalSymCond, evalSymCmp, bne]
    · exact congrArg (!·) (decide_eq_of_iff eq_comm)
    · exact congrArg (!·) (decide_eq_of_iff eq_comm)
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [evalSymCond, Bool.and_comm]
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [evalSymCond, Bool.or_comm]
  · cases h

def condEq (a b : SymCond) : Bool :=
  let na := normCond a
  let nb := normCond b
  na == nb || condEqPair na nb

theorem condEq_sound (a b : SymCond) (h : condEq a b = true) (ρ : SymEnv) :
    evalSymCond ρ a = evalSymCond ρ b := by
  unfold condEq at h
  dsimp only at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rw [← eval_normCond ρ a, ← eval_normCond ρ b]
  rcases h with heq | hcase
  · rw [heq]
  · exact condEqPair_sound _ _ hcase ρ

def isNegPair (a b : SymCond) : Bool :=
  condEq a (simpNot b) || condEq b (simpNot a)

theorem isNegPair_sound (a b : SymCond) (h : isNegPair a b = true) (ρ : SymEnv) :
    evalSymCond ρ a = !evalSymCond ρ b := by
  unfold isNegPair at h
  simp only [Bool.or_eq_true] at h
  rcases h with h1 | h2
  · rw [condEq_sound _ _ h1 ρ, eval_simpNot]
  · have := condEq_sound _ _ h2 ρ
    rw [eval_simpNot] at this
    rw [this, Bool.not_not]

def entailsFuel : Nat → SymCond → SymCond → Bool
  | 0, _, _ => false
  | fuel + 1, ctx, goal =>
    let c := normCond ctx
    let g := normCond goal
    if c == .ff || g == .tt then true
    else if condEq c g then true
    else match g with
      | .and g1 g2 => entailsFuel fuel c g1 && entailsFuel fuel c g2
      | _ =>
        match c with
        | .and c1 c2 => entailsFuel fuel c1 g || entailsFuel fuel c2 g
        | _ => false

def entails (ctx goal : SymCond) : Bool :=
  entailsFuel 32 ctx goal

theorem entailsFuel_sound : ∀ (fuel : Nat) (ctx goal : SymCond),
    entailsFuel fuel ctx goal = true → ∀ (ρ : SymEnv),
      evalSymCond ρ ctx = true → evalSymCond ρ goal = true
  | 0, _, _, h, _, _ => by cases h
  | fuel + 1, ctx, goal, h, ρ, hctx => by
    unfold entailsFuel at h
    dsimp only at h
    rw [← eval_normCond ρ ctx] at hctx
    rw [← eval_normCond ρ goal]
    split at h
    · rename_i ht
      simp only [Bool.or_eq_true, beq_iff_eq] at ht
      rcases ht with hc | hg
      · rw [hc] at hctx; cases hctx
      · rw [hg]; rfl
    · split at h
      · rename_i heq
        rw [← condEq_sound _ _ heq ρ, hctx]
      · cases hg : normCond goal
        all_goals rw [hg] at h
        all_goals try (
          cases hc : normCond ctx
          all_goals rw [hc] at h hctx
          all_goals try cases h
          rename_i c1 c2
          simp only [evalSymCond, Bool.and_eq_true] at hctx
          simp only [Bool.or_eq_true] at h
          rcases h with h1 | h2
          · exact entailsFuel_sound fuel c1 _ h1 ρ hctx.1
          · exact entailsFuel_sound fuel c2 _ h2 ρ hctx.2)
        rename_i g1 g2
        simp only [Bool.and_eq_true] at h
        have h1 := entailsFuel_sound fuel _ g1 h.1 ρ hctx
        have h2 := entailsFuel_sound fuel _ g2 h.2 ρ hctx
        simp only [evalSymCond, h1, h2, Bool.and_self]

theorem entails_sound (ctx goal : SymCond) (h : entails ctx goal = true) (ρ : SymEnv)
    (hctx : evalSymCond ρ ctx = true) : evalSymCond ρ goal = true :=
  entailsFuel_sound 32 ctx goal h ρ hctx

def unsatFuel : Nat → SymCond → Bool
  | 0, _ => false
  | fuel + 1, c =>
    match normCond c with
    | .ff => true
    | .and a b => isNegPair a b || unsatFuel fuel a || unsatFuel fuel b
    | _ => false

def unsatDirect (c : SymCond) : Bool :=
  unsatFuel 16 c

theorem unsatFuel_sound : ∀ (fuel : Nat) (c : SymCond),
    unsatFuel fuel c = true → ∀ (ρ : SymEnv), evalSymCond ρ c = false
  | 0, _, h, _ => by simp [unsatFuel] at h
  | fuel + 1, c, h, ρ => by
    rw [← eval_normCond ρ c]
    unfold unsatFuel at h
    cases hn : normCond c <;> rw [hn] at h
    · cases h
    · rfl
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · rename_i a b
      simp only [Bool.or_eq_true] at h
      simp only [evalSymCond]
      rcases h with (hneg | ha) | hb
      · have := isNegPair_sound a b hneg ρ
        rw [this]
        cases evalSymCond ρ b <;> rfl
      · rw [unsatFuel_sound fuel a ha ρ]; rfl
      · rw [unsatFuel_sound fuel b hb ρ]; simp
    · cases h

theorem unsatDirect_sound (c : SymCond) (h : unsatDirect c = true) (ρ : SymEnv) :
    evalSymCond ρ c = false :=
  unsatFuel_sound 16 c h ρ

def SymEnv.eqState (ρ : SymEnv) (s : SymState) (a : A64.State) : Prop :=
  a.pc = s.pc ∧
  a.sp = evalSymExpr ρ s.sp ∧
  a.nzcv = evalSymFlags ρ s.flags ∧
  a.mem = ρ.memAt s.memId ∧
  (∀ i : Fin 31, a.gprs i = evalSymExpr ρ (s.regs i))

end A64Leaf

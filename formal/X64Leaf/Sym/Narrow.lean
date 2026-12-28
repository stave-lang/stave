import X64Leaf.Sym.Shift

set_option autoImplicit false

namespace X64Leaf.Narrow

open A64Leaf (SymExpr SymCond SymBin SymUn)

abbrev Ints := List (Nat × Bool × Nat)

def varBits (id : Nat) : Ints → Nat
  | [] => 64
  | p :: ps => if p.1 = id ∧ p.2.1 = false ∧ p.2.2 < varBits id ps then p.2.2 else varBits id ps

def loadBits : A64.MemWidth → Nat
  | .b => 8
  | .h => 16
  | .w => 32
  | .x => 64

def armBits : A64.Width → Nat
  | .w => 32
  | .x => 64

def bits (ci : Ints) : SymExpr → Nat
  | .const v => min 64 (v.toNat.log2 + 1)
  | .var id => varBits id ci
  | .un (.zext k) _ a => min k (bits ci a)
  | .bin op wd a b =>
    match op with
    | .and => min (bits ci a) (bits ci b)
    | .or | .xor => min (armBits wd) (max (bits ci a) (bits ci b))
    | .lsr => match wd with
      | .w => 32
      | .x => bits ci a
    | .smulh | .umulh => 64
    | _ => armBits wd
  | .load _ mw false _ _ => loadBits mw
  | .ite _ t f => max (bits ci t) (bits ci f)
  | _ => 64

def low (op : SymBin) : Bool :=
  match op with
  | .add | .sub | .mul | .and | .or | .xor => true
  | _ => false

def lowE : SymExpr → SymExpr
  | .const v => .const ((v.setWidth 32).setWidth 64)
  | .bin op wd a b =>
    if low op then .bin op .w (lowE a) (lowE b)
    else
      match op, b with
      | .lsl, .const k =>
        if k.toNat < 32 then .bin .lsl .w (lowE a) (.const k) else .bin op wd a b
      | _, _ => .bin op wd a b
  | .un op wd a =>
    match op with
    | .zext k => if 32 ≤ k then lowE a else .un op wd a
    | .sext k => if 32 ≤ k then lowE a else .un op wd a
    | .not => .un .not .w (lowE a)
    | .neg => .un .neg .w (lowE a)
    | _ => .un op wd a
  | e => e

def countE (b : SymExpr) : SymExpr :=
  match b with
  | .bin .and _ n (.const c) => if c = 31#64 then n else b
  | _ => b

def small (b : SymExpr) : Bool :=
  match b with
  | .const k => decide (k.toNat < 32)
  | .bin .and _ _ (.const c) => decide (c.toNat < 32)
  | _ => false

def shifts (op : SymBin) : Bool :=
  match op with
  | .lsl | .lsr | .asr | .ror => true
  | _ => false

def signed (ci : Ints) (e : SymExpr) : Bool := SymShift.isCanon ci true e

def wordE (op : SymBin) (a b : SymExpr) : SymExpr :=
  match op with
  | .smulh | .umulh => .bin op .w a b
  | _ => if shifts op then .bin op .w (lowE a) (lowE (countE b)) else .bin op .w (lowE a) (lowE b)

def node (ci : Ints) (e : SymExpr) : SymExpr :=
  match e with
  | .bin op .w a b => wordE op a b
  | .bin op .x a b =>
    match op with
    | .and =>
      if bits ci a ≤ 32 ∨ bits ci b ≤ 32 then wordE .and a b
      else if signed ci a && signed ci b then .un (.sext 32) .x (wordE .and a b) else e
    | .or =>
      if bits ci a ≤ 32 ∧ bits ci b ≤ 32 then wordE .or a b
      else if signed ci a && signed ci b then .un (.sext 32) .x (wordE .or a b) else e
    | .xor =>
      if bits ci a ≤ 32 ∧ bits ci b ≤ 32 then wordE .xor a b
      else if signed ci a && signed ci b then .un (.sext 32) .x (wordE .xor a b) else e
    | .lsr => if bits ci a ≤ 32 ∧ small b = true then wordE .lsr a b else e
    | .asr => if signed ci a && small b then .un (.sext 32) .x (wordE .asr a b) else e
    | _ => e
  | .un (.zext k) .x a =>
    if bits ci a ≤ k then a else if k ≤ 32 then .un (.zext k) .x (lowE a) else e
  | .un (.sext k) .x a =>
    if bits ci a < k then a else if k ≤ 32 then .un (.sext k) .x (lowE a) else e
  | _ => e

def maskLen (e : SymExpr) : Option Nat :=
  match e with
  | .const c => if c = 255#64 then some 8 else if c = 65535#64 then some 16 else none
  | _ => none

def maskE (e : SymExpr) : SymExpr :=
  match e with
  | .bin .and _ a b =>
    match maskLen b with
    | some k => .un (.zext k) .x a
    | none =>
      match maskLen a with
      | some k => .un (.zext k) .x b
      | none => e
  | _ => e

def dropE (ci : Ints) (e : SymExpr) : SymExpr :=
  match e with
  | .bin .and .x a (.const c) => if c.toNat % 2 ^ bits ci a = 0 then .const 0#64 else e
  | .bin .or .x a b => if a = .const 0#64 then b else e
  | _ => e

def wide (wd : A64.Width) (e : SymExpr) : SymExpr :=
  match wd with
  | .w => lowE e
  | .x => e

mutual

def narrowX (ci : Ints) : SymExpr → SymExpr
  | .const v => .const v
  | .var id => .var id
  | .bin op wd a b => node ci (dropE ci (maskE (.bin op wd (narrowX ci a) (narrowX ci b))))
  | .un op wd a => node ci (.un op wd (narrowX ci a))
  | .extr wd a b lsb => .extr wd (narrowX ci a) (narrowX ci b) lsb
  | .ite c t f => .ite (narrowC ci c) (narrowX ci t) (narrowX ci f)
  | .load mid mw s wd a => .load mid mw s wd (narrowX ci a)

def narrowC (ci : Ints) : SymCond → SymCond
  | .tt => .tt
  | .ff => .ff
  | .cmp op wd a b => .cmp op wd (narrowX ci a) (narrowX ci b)
  | .addOv wd a b => .addOv wd (wide wd (narrowX ci a)) (wide wd (narrowX ci b))
  | .subOv wd a b => .subOv wd (wide wd (narrowX ci a)) (wide wd (narrowX ci b))
  | .addCarry wd a b => .addCarry wd (wide wd (narrowX ci a)) (wide wd (narrowX ci b))
  | .subNoBorrow wd a b => .subNoBorrow wd (narrowX ci a) (narrowX ci b)
  | .mulOv s bits a b => .mulOv s bits (narrowX ci a) (narrowX ci b)
  | .bit wd e idx => .bit wd (wide wd (narrowX ci e)) idx
  | .not c => .not (narrowC ci c)
  | .and a b => .and (narrowC ci a) (narrowC ci b)
  | .or a b => .or (narrowC ci a) (narrowC ci b)

end

end X64Leaf.Narrow

import X64Leaf.Range
import X64Leaf.Sym.Mem
import X64Leaf.Sym.Narrow
import X64Leaf.Sym.Half

set_option autoImplicit false

namespace X64Leaf

open A64Leaf (SymUn SymBin SymExpr SymCond SymWrite SymRead simpConst simpNot simpAnd simpCanon normCond evalSymCmp condEq unsat)

namespace Pairs

def mix (a b : Nat) : Nat := (a * 1000003 + b + 1) % 2305843009213693951

mutual

def codeX : SymExpr → Nat
  | .const v => mix 1 v.toNat
  | .var id => mix 2 id
  | .bin op wd a b => mix (mix 3 (mix op.ctorIdx wd.ctorIdx)) (mix (codeX a) (codeX b))
  | .un op wd a => mix (mix 4 (mix op.ctorIdx wd.ctorIdx)) (codeX a)
  | .extr _ a b lsb => mix (mix 5 lsb) (mix (codeX a) (codeX b))
  | .ite c t f => mix (mix 6 (codeC c)) (mix (codeX t) (codeX f))
  | .load id mw _ _ a => mix (mix 7 (mix id mw.ctorIdx)) (codeX a)

def codeC : SymCond → Nat
  | .tt => 11
  | .ff => 12
  | .cmp op wd a b => mix (mix 13 (mix op.ctorIdx wd.ctorIdx)) (mix (codeX a) (codeX b))
  | .addOv _ a b => mix 14 (mix (codeX a) (codeX b))
  | .subOv _ a b => mix 15 (mix (codeX a) (codeX b))
  | .addCarry _ a b => mix 16 (mix (codeX a) (codeX b))
  | .subNoBorrow _ a b => mix 17 (mix (codeX a) (codeX b))
  | .mulOv _ _ a b => mix 18 (mix (codeX a) (codeX b))
  | .bit _ e idx => mix (mix 19 idx) (codeX e)
  | .not c => mix 20 (codeC c)
  | .and a b => mix 21 (mix (codeC a) (codeC b))
  | .or a b => mix 22 (mix (codeC a) (codeC b))

end

def inOrder : SymExpr → SymExpr → Bool
  | .const _, .const _ => true
  | .const _, _ => false
  | _, .const _ => true
  | a, b => decide (codeX a ≤ codeX b)

def commutes : SymBin → Bool
  | .add | .mul | .and | .or | .xor => true
  | _ => false

def lowOnly : SymBin → Bool
  | .add | .sub | .mul | .and | .or | .xor => true
  | _ => false

def bitwise : SymBin → Bool
  | .and | .or | .xor => true
  | _ => false

def swapB (op : SymBin) (wd : A64.Width) (a b : SymExpr) : SymExpr :=
  if commutes op && !inOrder a b then .bin op wd b a else .bin op wd a b

def termsOf : SymExpr → List SymExpr × BitVec 64
  | .bin .add .x a b => ((termsOf a).1 ++ (termsOf b).1, (termsOf a).2 + (termsOf b).2)
  | .const v => ([], v)
  | e => ([e], 0#64)

def place (e : SymExpr) : List SymExpr → List SymExpr
  | [] => [e]
  | x :: r => if inOrder e x then e :: x :: r else x :: place e r

def joinSum (c : BitVec 64) : List SymExpr → SymExpr
  | [] => .const c
  | [e] => if c = 0#64 then e else .bin .add .x e (.const c)
  | e :: r => .bin .add .x e (joinSum c r)

def sumX (e : SymExpr) : SymExpr := joinSum (termsOf e).2 ((termsOf e).1.foldr place [])

def binX (ci : List (Nat × Bool × Nat)) (op : SymBin) (wd : A64.Width) (a b : SymExpr) : SymExpr :=
  if wd = .w ∧ lowOnly op then swapB op .w (low a) (low b)
  else if wd = .x ∧ bitwise op ∧ isZ32 ci a ∧ isZ32 ci b then swapB op .w (low a) (low b)
  else if wd = .x ∧ bitwise op ∧ isS32 ci a ∧ isS32 ci b then .un (.sext 32) .x (swapB op .w (low a) (low b))
  else swapB op wd a b

def keepBits (op : SymBin) (a b : SymExpr) : SymExpr :=
  match op, a, b with
  | .and, .un (.zext k) .x e, .const c => if c.toNat < 2 ^ k then e else .un (.zext k) .x e
  | _, a, _ => a

def cmpX : SymCond → SymCond
  | .cmp .eq .x (.bin .sub .w a b) (.const v) =>
    if v = 0#64 then .cmp .eq .w (.bin .sub .w a b) (.const v) else .cmp .eq .x (.bin .sub .w a b) (.const v)
  | .cmp .ne .x (.bin .sub .w a b) (.const v) =>
    if v = 0#64 then .cmp .ne .w (.bin .sub .w a b) (.const v) else .cmp .ne .x (.bin .sub .w a b) (.const v)
  | c => c

def lowC : SymCond → SymCond
  | .cmp op .w a b => .cmp op .w (low a) (low b)
  | .addOv .w a b => .addOv .w (low a) (low b)
  | .subOv .w a b => .subOv .w (low a) (low b)
  | .addCarry .w a b => .addCarry .w (low a) (low b)
  | .subNoBorrow .w a b => .subNoBorrow .w (low a) (low b)
  | .not c => .not (lowC c)
  | .and a b => .and (lowC a) (lowC b)
  | .or a b => .or (lowC a) (lowC b)
  | c => c

def orderC : SymCond → SymCond
  | .cmp .eq wd a b => if inOrder a b then .cmp .eq wd a b else .cmp .eq wd b a
  | .cmp .ne wd a b => if inOrder a b then .cmp .ne wd a b else .cmp .ne wd b a
  | .addOv wd a b => if inOrder a b then .addOv wd a b else .addOv wd b a
  | .addCarry wd a b => if inOrder a b then .addCarry wd a b else .addCarry wd b a
  | .mulOv s bits a b => if inOrder a b then .mulOv s bits a b else .mulOv s bits b a
  | c => c

def orderAll : SymCond → SymCond
  | .not c => .not (orderAll c)
  | .and a b => .and (orderAll a) (orderAll b)
  | .or a b => .or (orderAll a) (orderAll b)
  | c => orderC c

def settle (ci : List (Nat × Bool × Nat)) (c : SymCond) : SymCond := orderAll (lowC (tidy ci c))

def unX (ci : List (Nat × Bool × Nat)) (op : SymUn) (wd : A64.Width) (a : SymExpr) : SymExpr :=
  match a with
  | .ite c (.const x) (.const y) => .ite c (simpConst (.un op wd (.const x))) (simpConst (.un op wd (.const y)))
  | a => if op = .zext 32 ∧ isZ32 ci a then a else simpCanon ci (extNorm op wd a)

def normU (ci : List (Nat × Bool × Nat)) (op : SymUn) (wd : A64.Width) (a : SymExpr) : SymExpr :=
  match dropZ ci op wd a with
  | .un op wd a => unX ci op wd a
  | e => e

mutual

def canonX (ci : List (Nat × Bool × Nat)) : SymExpr → SymExpr
  | .const v => .const v
  | .var id => .var id
  | .bin op wd a b => flipX (binX ci op wd (keepBits op (canonX ci a) (canonX ci b)) (canonX ci b))
  | .un op wd a => normU ci op wd (canonX ci a)
  | .extr wd a b lsb => .extr wd (canonX ci a) (canonX ci b) lsb
  | .ite c t f => flipX (.ite (settle ci (canonC ci c)) (canonX ci t) (canonX ci f))
  | .load mid mw s wd a => loadNorm mid mw s wd (sumX (canonX ci a))

def canonC (ci : List (Nat × Bool × Nat)) : SymCond → SymCond
  | .tt => .tt
  | .ff => .ff
  | .cmp op wd a b => orderC (cmpX (.cmp op wd (canonX ci a) (canonX ci b)))
  | .addOv wd a b => orderC (.addOv wd (canonX ci a) (canonX ci b))
  | .subOv wd a b => .subOv wd (canonX ci a) (canonX ci b)
  | .addCarry wd a b => orderC (.addCarry wd (canonX ci a) (canonX ci b))
  | .subNoBorrow wd a b => .subNoBorrow wd (canonX ci a) (canonX ci b)
  | .mulOv s bits a b => orderC (.mulOv s bits (canonX ci a) (canonX ci b))
  | .bit wd e idx => .bit wd (canonX ci e) idx
  | .not c => .not (canonC ci c)
  | .and a b => .and (canonC ci a) (canonC ci b)
  | .or a b => .or (canonC ci a) (canonC ci b)

end

def plainE (ci : List (Nat × Bool × Nat)) (e : SymExpr) : SymExpr :=
  Half.halfX ci (simpConst (canonX ci (Narrow.narrowX ci (simpConst e))))

def negC (wd : A64.Width) (c : BitVec 64) : BitVec 64 := A64.State.maskWidth wd (-c)

def addC (wd : A64.Width) (a : SymExpr) (c : BitVec 64) : SymExpr :=
  match wd, a with
  | .x, .bin .add .x a (.const d) => .bin .add .x a (.const (d + c))
  | .x, .bin .add .x (.const d) a => .bin .add .x a (.const (d + c))
  | wd, a => .bin .add wd a (.const c)

mutual

def plusX : SymExpr → SymExpr
  | .bin .sub wd a (.const c) => addC wd (plusX a) (negC wd c)
  | .bin op wd a b => .bin op wd (plusX a) (plusX b)
  | .un op wd a => .un op wd (plusX a)
  | .extr wd a b lsb => .extr wd (plusX a) (plusX b) lsb
  | .ite c t f => .ite (plusC c) (plusX t) (plusX f)
  | .load mid mw s wd a => .load mid mw s wd (plusX a)
  | .const v => .const v
  | .var id => .var id

def plusC : SymCond → SymCond
  | .cmp op wd a b => .cmp op wd (plusX a) (plusX b)
  | .addOv wd a b => .addOv wd (plusX a) (plusX b)
  | .subOv wd a b => .subOv wd (plusX a) (plusX b)
  | .addCarry wd a b => .addCarry wd (plusX a) (plusX b)
  | .subNoBorrow wd a b => .subNoBorrow wd (plusX a) (plusX b)
  | .mulOv s bits a b => .mulOv s bits (plusX a) (plusX b)
  | .bit wd e idx => .bit wd (plusX e) idx
  | .not c => .not (plusC c)
  | .and a b => .and (plusC a) (plusC b)
  | .or a b => .or (plusC a) (plusC b)
  | .tt => .tt
  | .ff => .ff

end

def plusE (ci : List (Nat × Bool × Nat)) (e : SymExpr) : SymExpr := simpConst (canonX ci (plusX (plainE ci e)))

def plainWrite (ci : List (Nat × Bool × Nat)) (w : SymWrite) : SymWrite :=
  { w with addr := sumX (plainE ci w.addr), val := Half.lowW w.mw (plainE ci w.val) }

def plainRead (ci : List (Nat × Bool × Nat)) (r : SymRead) : SymRead := { r with addr := sumX (plainE ci r.addr) }

def litsOf : Nat → SymCond → List SymCond
  | 0, c => [c]
  | n + 1, c =>
    match normCond c with
    | .and a b => litsOf n a ++ litsOf n b
    | .not (.or a b) => litsOf n (simpNot a) ++ litsOf n (simpNot b)
    | .not (.not a) => litsOf n a
    | .cmp .ne _ (.ite b (.const 1#64) (.const 0#64)) (.const 0#64) => litsOf n b
    | .cmp .eq _ (.ite b (.const 1#64) (.const 0#64)) (.const 0#64) => litsOf n (simpNot b)
    | c' => [c']

def kills : SymCond → SymCond → Bool
  | .cmp .eq .x e (.const v), .cmp op wd (.const w) e' => e == e' && !evalSymCmp op wd w v
  | .cmp .eq .x e (.const v), .cmp op wd e' (.const w) => e == e' && !evalSymCmp op wd v w
  | .cmp .eq .w e (.const v), .cmp op .w (.const w) e' => e == e' && !evalSymCmp op .w w v
  | .cmp .eq .w e (.const v), .cmp op .w e' (.const w) => e == e' && !evalSymCmp op .w v w
  | _, _ => false

def clash (ls : List SymCond) : Bool :=
  let ns := ls.map simpNot
  ls.any (fun a => a == .ff || ns.any (fun b => condEq a b) || ls.any (kills a))

def choice : List SymCond → Option (SymCond × SymCond × List SymCond)
  | [] => none
  | .or a b :: r => some (a, b, r)
  | .not (.and a b) :: r => some (simpNot a, simpNot b, r)
  | c :: r =>
    match choice r with
    | some (a, b, r') => some (a, b, c :: r')
    | none => none

def refute (ci : List (Nat × Bool × Nat)) : Nat → List SymCond → Bool
  | 0, ls => clash ls || Range.clash ci ls
  | n + 1, ls =>
    clash ls ||
    match choice ls with
    | some (a, b, r) => refute ci n (litsOf 64 a ++ r) && refute ci n (litsOf 64 b ++ r)
    | none => Range.clash ci ls

def plusL (ci : List (Nat × Bool × Nat)) (c : SymCond) : SymCond := settle ci (canonC ci (plusC c))

def litsBoth (ci : List (Nat × Bool × Nat)) (a b : SymCond) : List SymCond :=
  litsOf 64 (settle ci (canonC ci (Narrow.narrowC ci a))) ++ litsOf 64 (settle ci (canonC ci (Narrow.narrowC ci b)))

def apart (ci : List (Nat × Bool × Nat)) (a b : SymCond) : Bool :=
  unsat (normCond (simpAnd a b)) || refute ci 5 (litsBoth ci a b) || refute ci 5 ((litsBoth ci a b).map (plusL ci)) ||
    refute ci 5 (Half.joined ((litsBoth ci a b).map (Half.halfC ci)))

end Pairs

end X64Leaf

import X64Leaf.Sym.Cond
import X64Leaf.Sym.Narrow

set_option autoImplicit false

namespace X64Leaf.Half

open A64Leaf (SymExpr SymCond)
open Narrow (Ints)

def low1 (e : SymExpr) : SymExpr :=
  match Narrow.lowE e with
  | .load id .w _ _ a => .load id .w false .w a
  | e => e

def halfC (ci : Ints) : SymCond → SymCond
  | .cmp op .x a b => if widen ci op .w a b = .x then .cmp op .w (low1 a) (low1 b) else .cmp op .x a b
  | .cmp op .w a b => .cmp op .w (low1 a) (low1 b)
  | .not c => .not (halfC ci c)
  | .and a b => andE (halfC ci a) (halfC ci b)
  | .or a b => orE (halfC ci a) (halfC ci b)
  | c => c

def halfX (ci : Ints) : SymExpr → SymExpr
  | .bin op wd a b => .bin op wd (halfX ci a) (halfX ci b)
  | .un op wd a => .un op wd (halfX ci a)
  | .ite c t f => .ite (halfC ci c) (halfX ci t) (halfX ci f)
  | e => e

def lowI (e : SymExpr) : SymExpr :=
  match low1 e with
  | .ite c t f => .ite c (low1 t) (low1 f)
  | e => e

def lowW (mw : A64.MemWidth) (e : SymExpr) : SymExpr :=
  match mw with
  | .w => lowI e
  | _ => e

def joined (ls : List SymCond) : List SymCond :=
  ls ++ ls.flatMap (fun a => ls.filterMap (fun b =>
    match a, b with
    | .cmp .ne .w _ _, .cmp .sle .w _ _ => some (andE a b)
    | _, _ => none))

def sameLow (T : Ir.Types) (ty : Ir.Ty) (a b : SymExpr) : Bool :=
  match T.key ty with
  | .int _ bw => decide (bw.bits ≤ 32) && lowI a == lowI b
  | _ => false

end X64Leaf.Half

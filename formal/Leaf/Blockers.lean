import Leaf.LowerWay

set_option autoImplicit false

namespace Leaf.Blockers

open A64Leaf (isScalarTy isLeafOp)
open Leaf.Agg (flatOf lenOf)

def known : Ir.Op → Bool
  | .total .rotl => false
  | .slot | .call _ | .make | .get | .set | .sliceMake | .sliceLen | .slicePtr | .enumMake _ | .enumTag | .enumGet _ _ => true
  | op => isLeafOp op

def typed (T : Ir.Types) (r : Option (Array Nat)) (t : Ir.Ty) : Bool :=
  isScalarTy T t || (flatOf T t).isSome || r.any fun x => Leaf.Lower.fits T x t

def wide (T : Ir.Types) (t : Ir.Ty) : Bool :=
  match T.key t with
  | .int _ .w32 | .int _ .w64 | .int _ .size => true
  | _ => false

def narrow (T : Ir.Types) (i : Ir.Inst) : Bool :=
  match i.op with
  | .total .not | .total .rotr | .total .reverseBits | .total .bswap =>
    !(i.ty.any fun t => wide T t || (i.op == .total .not && T.key t == .bool))
  | _ => false

def ofFn (M : Ir.Module) (r : Option (Array Nat)) (f : Ir.FnId) (abi : Ir.Head → List String) (op ty : String → String) : List String :=
  let T := M.tab.types
  let tyName := fun t => toString (repr (T.key t))
  let head := match M.head? f with
    | none => []
    | some h =>
      (if h.variadic then ["abi:variadic"] else []) ++ (if h.altstack then ["abi:altstack"] else []) ++ abi h ++
        (h.params.filter (!typed T r ·)).map (fun t => "abi:param:" ++ tyName t) ++
        (h.ret.toList.filter (!typed T r ·)).map (fun t => "abi:return:" ++ tyName t)
  let body := match M.body? f with
    | none => []
    | some bs => bs.toList.flatMap fun b => b.insts.toList.flatMap fun i =>
        (if !known i.op || (i.op == .set && !(i.ty.any fun t => (flatOf T t).isSome)) then [op (toString (repr i.op))]
          else if narrow T i then ["ir:narrow_arith"] else []) ++
          (i.ty.toList.filter (!typed T r ·)).map (fun t => ty (tyName t))
  head ++ body

def manyWords (T : Ir.Types) (regs : Nat) (byRef : Bool) (h : Ir.Head) : Bool :=
  decide (regs < (h.params.map fun t => if byRef && (flatOf T t).isNone then 1 else lenOf T t).sum)

end Leaf.Blockers

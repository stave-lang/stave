import Ir
set_option autoImplicit false

namespace Ir

def Op.copier : Op → Option String
  | .copyBytes => some "std.slice.copy_raw"
  | .fillBytes => some "std.slice.fill_raw"
  | _ => none

def Fn.copyCalls (M : Module) (x : Fn) : Option Fn :=
  if ["std.slice.copy", "std.slice.fill"].any fun p => x.head.path.startsWith p then some x else do
    let body ← x.body.mapM fun bs => bs.mapM fun b => do
      let insts ← b.insts.mapM fun i => match i.op.copier with
        | some p => (M.named p []).map fun f => { i with op := .call f }
        | none => some i
      return { b with insts := insts }
    return { x with body := body }

def Module.copyCalls (M : Module) : Option Module := do
  return { M with fns := ← M.fns.mapM fun f => f.mapM (Fn.copyCalls M) }

def most : Nat := 4194304

def Types.grow (T : Types) (c : Array Nat) : Array Nat :=
  let sum := fun (us : List Ty) => us.foldl (fun n u => n + c.getD u 0) 0
  T.keys.mapIdx fun t k => min (most + 1) (1 + match k with
    | .array u n => n * c.getD u 0
    | .tuple us => sum us
    | .adt _ _ => match T.shape t with
      | .struct us => sum us
      | .enum vs => vs.foldl (fun n us => max n (sum us)) 0
    | _ => 0)

def Types.parts (T : Types) : Nat → Array Nat → Array Nat
  | 0, c => c
  | n + 1, c => let d := T.grow c; if d == c then c else T.parts n d

def Module.tooLarge (M : Module) : Option String :=
  let c := M.tab.types.parts 64 #[]
  M.fns.findSome? fun f => f.bind fun f => f.body.bind fun bs => bs.findSome? fun b =>
    if b.insts.any fun i => match i.ty with | some t => c.getD t 0 > most | none => false then some f.head.path else none

end Ir

import IrWf.Table
set_option autoImplicit false

namespace Ir.Wf

def num (T : Types) (t : Ty) : Bool := (T.key t).isInt
def whole (T : Types) (t : Ty) : Bool := match T.key t with | .int _ _ => true | _ => false
def word (T : Types) (t : Ty) : Bool := match T.key t with | .int false w => w.bits == 64 | _ => false
def thin (T : Types) (t : Ty) : Bool := match T.key t with | .ref _ u | .ptr _ u => !T.wide u | _ => false
def fat (T : Types) (t : Ty) : Bool := match T.key t with | .ref _ u | .ptr _ u => T.wide u | _ => false
def code (T : Types) (t : Ty) : Bool := match T.key t with | .fn _ _ _ => true | _ => false
def record (T : Types) (t : Ty) : Bool :=
  match T.key t with
  | .tuple _ => true
  | .adt _ _ => match T.shape t with | .struct _ => true | .enum _ => false
  | _ => false
def sums (T : Types) (t : Ty) : Bool :=
  match T.key t with
  | .adt _ _ => match T.shape t with | .enum _ => true | .struct _ => false
  | _ => false

def usize (T : Types) (t : Ty) : Bool := T.key t == .int false .size
def isMask (T : Types) (t : Ty) : Bool := match T.key t with | .mask _ _ => true | _ => false
def isFlt : Key → Bool | .float _ => true | _ => false
def isInt : Key → Bool | .int _ _ => true | _ => false

end Ir.Wf

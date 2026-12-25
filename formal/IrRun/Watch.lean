import Ir
set_option autoImplicit false

namespace Ir

def Frame.unfit (T : Types) (fr : Frame) (v : Vid) (t : Option Ty) : Option String :=
  match t, fr.env[v]? with
  | some t, some x => if T.has T.depth t x then none else some s!"%{v} of type {repr (T.key t)} holds {repr x}"
  | _, none => some s!"%{v} was written and has no value"
  | none, _ => some s!"%{v} has no type"

def Frame.watch (M : Module) (fr : Frame) : Option String :=
  match M.block? fr.fn fr.blk with
  | none => some "no such block"
  | some b =>
    let made := match fr.pos with
      | 0 => b.params.findSome? fun p => fr.unfit M.tab.types p.1 (some p.2)
      | p + 1 => (b.insts[p]?).bind fun i => i.res.bind fun r => fr.unfit M.tab.types r i.ty
    made <|> ((b.usesAt fr.pos).find? fun v => (fr.env[v]?).isNone).map fun v => s!"%{v} is read and has no value"

def State.watch (M : Module) (s : State) : Option String :=
  match s.frames with
  | [] => none
  | fr :: _ => (fr.watch M).map fun e => s!"{e} in b{fr.blk}.{fr.pos} of {((M.head? fr.fn).map (·.path)).getD "?"}"

end Ir

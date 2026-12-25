import IrText.Ops
set_option autoImplicit false

namespace Ir.Read

inductive Laid | new | bad (height : Nat) | good (height : Nat) (l : Lay)

def Laid.height : Laid → Nat | .new => 0 | .bad h => h | .good h _ => h

def maxHeight : Nat := 1000

def up (n a : Nat) : Nat := (n + (a - 1)) / a * a

structure Row where
  stop : Nat
  align : Nat
  offs : List Nat

def record : List Lay → Nat → Row
  | [], o => ⟨o, 1, []⟩
  | l :: ls, o =>
    let a := up o l.align
    let r := record ls (a + l.size)
    ⟨r.stop, max l.align r.align, a :: r.offs⟩

def Laid.lay? : Laid → Option Lay | .good _ l => some l | _ => none

def struct (ls : List Lay) : Lay :=
  let r := record ls 0
  ⟨up r.stop r.align, r.align, [r.offs]⟩

def enum (vs : List (List Lay)) : Lay :=
  let rs := vs.map (record · 4)
  let a := rs.foldl (fun a r => max a r.align) 4
  ⟨up (rs.foldl (fun n r => max n r.stop) 4) a, a, rs.map (·.offs)⟩

def scalar (n : Nat) : Lay := ⟨n, n, []⟩

def lanes (l : Lay) (n : Nat) : Lay := ⟨l.size * n, l.size * n, []⟩

def finish (kids : List Laid) (l : Option Lay) : Laid :=
  let h := kids.foldl (fun h k => max h (k.height + 1)) 0
  match l with
  | some l => if h ≤ maxHeight ∧ l.size < 2 ^ 64 then .good h l else .bad h
  | none => .bad h

def layout (T : Types) : Nat → Ty → StateM (Array Laid) Laid
  | 0, _ => return .bad maxHeight
  | n + 1, t => do
    match (← get).getD t .new with
    | .new =>
      let one := fun u l => do let k ← layout T n u; return finish [k] (k.lay?.map l)
      let r ← match T.key t with
        | .int _ w => pure (.good 0 (scalar (w.bits / 8)))
        | .float w => pure (.good 0 (scalar w.bytes))
        | .bool => pure (.good 0 (scalar 1))
        | .char => pure (.good 0 (scalar 4))
        | .str | .slice _ _ => pure (.bad 0)
        | .ref _ u | .ptr _ u => pure (.good 0 (if T.wide u then ⟨16, 8, []⟩ else scalar 8))
        | .fn _ _ _ => pure (.good 0 ⟨16, 8, []⟩)
        | .array u k => one u fun l => ⟨l.size * k, l.align, []⟩
        | .vec u k => one u (lanes · k)
        | .mask w k => pure (.good 0 (lanes (scalar (w / 8)) k))
        | .tuple us => do let ks ← us.mapM (layout T n); pure (finish ks ((ks.mapM Laid.lay?).map struct))
        | .adt _ _ => match T.shapes.getD t none with
          | some (.struct us) => do let ks ← us.mapM (layout T n); pure (finish ks ((ks.mapM Laid.lay?).map struct))
          | some (.enum vs) => do
            let ks ← vs.mapM fun us => us.mapM (layout T n)
            pure (finish ks.flatten ((ks.mapM (List.mapM Laid.lay?)).map enum))
          | none => pure (.bad 0)
      modify fun a => a.setIfInBounds t r
      return r
    | r => return r

def layouts (keys : Array Key) (shapes : Array (Option Shape)) : Array Lay :=
  let T : Types := ⟨keys, shapes, #[]⟩
  let ((), a) := (List.range keys.size).forM (fun t => do let _ ← layout T (keys.size + 1) t) |>.run (.replicate keys.size .new)
  a.map fun r => r.lay?.getD ⟨0, 0, []⟩

end Ir.Read

import A64Stave.FloatKind

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave.Print

open A64 (Width)
open A64Run (E Rhs Prog Callee fbase)

structure Marked where
  cls : Array Cls
  opn : Array Bool

def Marked.push (vs : Marked) (c : Cls) (o : Bool) : Marked := ⟨vs.cls.push c, vs.opn.push (o && c == .dbl)⟩

def oE (opn : Array Bool) : E → Bool
  | .var .x i => opn.getD i false
  | .bin .xor a (.lit _) => oE opn a
  | .bin .and a (.lit _) => oE opn a
  | _ => false

def oR (opn : Array Bool) : Rhs → Bool
  | .val e => oE opn e
  | .sel _ a b => oE opn a || oE opn b

def oCall (w : Width) (g : Nat) : Bool := if g ≥ fbase then opens w (g - fbase) else true

structure Marks where
  heads : List (List Bool)
  cells : List Nat
  deriving DecidableEq, Repr

def Marks.at (ms : Marks) (ks : Kinds) (w : Width) (off : E) : Bool := (ks.area.key w off).any ms.cells.contains

def oFlow (cs : List Callee) (ks : Kinds) (ms : Marks) : Prog → Marked → List (Into × List Bool)
  | .ret _, _ => []
  | .bind w r k, vs => oFlow cs ks ms k (vs.push (kBind vs.cls w r) (oR vs.opn r))
  | .ite _ a b, vs => oFlow cs ks ms a vs ++ oFlow cs ks ms b vs
  | .jump h as, vs => [(.head h, as.map fun p => oE vs.opn p.2)]
  | .callT w g _ k, vs => oFlow cs ks ms k (vs.push (kCall cs w g) (oCall w g))
  | .callP w g _ k, vs => oFlow cs ks ms k (vs.push (kCall cs w g) (oCall w g))
  | .load w o k, vs => oFlow cs ks ms k (vs.push (ks.at w o) (ms.at ks w o))
  | .store w _ o v k, vs => match ks.area.key w o with
    | some c => (.cell c, [oE vs.opn v]) :: oFlow cs ks ms k vs
    | none => oFlow cs ks ms k vs
  | .loadN _ _ k, vs => oFlow cs ks ms k (vs.push .bits false)
  | .storeN _ _ _ _ k, vs => oFlow cs ks ms k vs

def oStep (cs : List Callee) (ks : Kinds) (ps : List Prog) (ms : Marks) : Marks :=
  let js := (ps.zip (ks.heads.zip ms.heads)).flatMap fun (p, k, m) => oFlow cs ks ms p ⟨k.toArray, m.toArray⟩
  { heads := (ks.heads.zip ms.heads).zipIdx.map fun ((k, m), h) =>
      (k.zip m).zipIdx.map fun ((c, b), i) => c == .dbl && (b || js.any fun j => j.1 == .head h && j.2.getD i false)
    cells := ks.dbl.filter fun o => ms.cells.contains o || js.any fun j => j.1 == .cell o && j.2.any id }

def oLoop (cs : List Callee) (ks : Kinds) (ps : List Prog) : Nat → Marks → Marks
  | 0, ms => ms
  | n + 1, ms => let qs := oStep cs ks ps ms; if qs = ms then ms else oLoop cs ks ps n qs

def marksOf (cs : List Callee) (ks : Kinds) (ps : List Prog) (loose : List Bool) : Marks :=
  let first := (ks.heads.headD []).zipIdx.map fun (c, i) => c == .dbl && loose.getD i false
  oLoop cs ks ps ((ks.heads.map List.length).sum + ks.dbl.length + 1) ⟨first :: ks.heads.tail.map (·.map fun _ => false), []⟩

example : marksOf [] ⟨[[.dbl, .dbl], [.dbl, .dbl]], ⟨[], false⟩, []⟩
    [.jump 1 [(.x, .var .x 0), (.x, .var .x 1)],
      .callT .x (fbase + 2) [(.x, .var .x 0), (.x, .var .x 1)] (.jump 1 [(.x, .var .x 2), (.x, .var .x 1)])] [] =
    ⟨[[false, false], [true, false]], []⟩ := by decide

end A64Stave.Print

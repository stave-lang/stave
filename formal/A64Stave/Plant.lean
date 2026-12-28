import A64Stave.Cmd

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open Ir (Module FnId Fn Block Inst Term Vid Bid Ty)
open A64Run (Prog)

namespace Plant

def fn (M : Module) (f : FnId) (g : Fn → Fn) : Module :=
  { M with fns := (M.fns.toList.zipIdx.map fun (x, i) => if i == f then x.map g else x).toArray }

def blocks (g : Nat → Block → Block) (x : Fn) : Fn :=
  { x with body := x.body.map fun bs => (bs.toList.zipIdx.map fun (b, i) => g i b).toArray }

def inst (r : Vid) (g : Inst → List Inst) : Fn → Fn :=
  blocks fun _ b => { b with insts := (b.insts.toList.flatMap fun i => if i.res == some r then g i else [i]).toArray }

def op (r : Vid) (o : Ir.Op) : Fn → Fn := inst r fun i => [{ i with op := o }]

def args (r : Vid) (g : List Ir.Opnd → List Ir.Opnd) : Fn → Fn := inst r fun i => [{ i with args := g i.args }]

def arg (r : Vid) (k : Nat) (o : Ir.Opnd) : Fn → Fn := args r fun as => as.set k o

def term (b : Bid) (g : Term → Term) : Fn → Fn := blocks fun i x => if i == b then { x with term := g x.term } else x

def params (b : Bid) (g : List (Vid × Ty) → List (Vid × Ty)) : Fn → Fn := blocks fun i x => if i == b then { x with params := g x.params } else x

def edge (g : List Ir.Opnd → List Ir.Opnd) : Term → Term
  | .br t => .br { t with args := g t.args }
  | t => t

def goto (b : Bid) : Term → Term
  | .br t => .br { t with blk := b }
  | t => t

def turn : Term → Term
  | .cbr c t u => .cbr c u t
  | t => t

def cond (c : Ir.Opnd) : Term → Term
  | .cbr _ t u => .cbr c t u
  | t => t

def ret (o : Ir.Opnd) : Term → Term
  | .ret _ => .ret (some o)
  | t => t

def head (h : Nat) (g : Prog → Prog) (ps : List Prog) : List Prog := ps.zipIdx.map fun (p, i) => if i == h then g p else p

def down : Nat → (Prog → Prog) → Prog → Prog
  | 0, g, p => g p
  | n + 1, g, .bind w r k => .bind w r (down n g k)
  | n + 1, g, .callT w c as k => .callT w c as (down n g k)
  | n + 1, g, .callP w c as k => .callP w c as (down n g k)
  | n + 1, g, .ite c a b => .ite c a (down n g b)
  | n + 1, g, .load w o k => .load w o (down n g k)
  | n + 1, g, .store w s o v k => .store w s o v (down n g k)
  | _, _, p => p

def yes (g : Prog → Prog) : Prog → Prog
  | .ite c a b => .ite c (g a) b
  | p => p

def rhs (g : A64Run.Rhs → A64Run.Rhs) : Prog → Prog
  | .bind w r k => .bind w (g r) k
  | p => p

def bin (g : A64Run.Bin → A64Run.E → A64Run.E → A64Run.E) : Prog → Prog :=
  rhs fun r => match r with
    | .val (.bin o a b) => .val (g o a b)
    | r => r

def drop : Prog → Prog
  | .bind _ _ k => k
  | .store _ _ _ _ k => k
  | .callT _ _ _ k => k
  | p => p

def call (g : A64.Width → Nat → List (A64.Width × A64Run.E) → Prog → Prog) : Prog → Prog
  | .callT w c as k => g w c as k
  | .callP w c as k => g w c as k
  | p => p

def load (g : A64.Width → A64Run.E → Prog → Prog) : Prog → Prog
  | .load w o k => g w o k
  | p => p

def store (g : A64.Width → Nat → A64Run.E → A64Run.E → Prog → Prog) : Prog → Prog
  | .store w s o v k => g w s o v k
  | p => p

def cnd (g : A64Run.Cnd → A64Run.Cnd) : Prog → Prog
  | .ite c a b => .ite (g c) a b
  | p => p

def swap : Prog → Prog
  | .ite c a b => .ite c b a
  | p => p

def site (h : Nat) (g : Site → Site) (c : Cert) : Cert := { c with sites := c.sites.zipIdx.map fun (s, i) => if i + 1 == h then g s else s }

def cell (h k : Nat) (x : Cl) : Cert → Cert := site h fun s => { s with cells := s.cells.set k x }

def zeros (h : Nat) (zs : List Nat) : Cert → Cert := site h fun s => { s with zs := zs }

def loc (h k : Nat) (g : Vid × Loc → Vid × Loc) : Cert → Cert :=
  site h fun s => { s with locs := s.locs.zipIdx.map fun (l, i) => if i == k then g l else l }

def jump (g : Nat → List (A64.Width × A64Run.E) → Prog) : Prog → Prog
  | .jump h as => g h as
  | p => p

end Plant

open Lean Meta Elab Command

syntax "refused_ir " ident ident term : command
syntax "refused_model " ident ident term : command
syntax "refused_cert " ident ident term : command
syntax "refused_marks " ident ident term : command

structure Plant.Case where
  M : Ir.Module
  f : FnId
  u : A64Run.Fn
  ps : List Prog
  cert : Cert
  marks : Option Marks

def Plant.Case.run (c : Plant.Case) : Except Why Unit :=
  match c.marks with
  | none => A64Stave.run c.M c.f c.u c.ps c.cert
  | some k => do
    let _ ← runK true c.M c.f c.u c.ps c.cert
    if markOk c.u c.ps c.cert.gs.length k.callees k.loose k.heads k.wide then .ok () else .error (.nan (markText c.u c.ps k))

def Plant.names (f : Name) : MetaM (Name × Name) := do
  let some (_, c, _) := (← getConstInfo (.str f "accepted")).type.eq? | throwError "no theorem {f}.accepted"
  let a := c.getAppArgs
  let some M := (a[0]!).constName? | throwError "module"
  let some i := (a[1]!).constName? | throwError "function"
  return (M, i)

unsafe def Plant.caseImpl (f : Name) : MetaM Plant.Case := do
  let (M, i) ← Plant.names f
  let M ← evalConst Ir.Module M
  let i ← evalConst Ir.FnId i
  let u ← evalConst A64Run.Fn (.str f "unit")
  let some c := (← getConstInfo (.str f "cert")).value? | throwError "no certificate"
  let marks ← match (← getEnv).find? (.str f "marks") with
    | some k => match k.value? with
      | some k => some <$> evalExpr Marks (mkConst ``Marks) k
      | none => pure none
    | none => pure none
  return ⟨M, i, u, Cmd.progsOf u, ← evalExpr Cert (mkConst ``Cert) c, marks⟩

@[implemented_by Plant.caseImpl] opaque Plant.case (f : Name) : MetaM Plant.Case

unsafe def Plant.evalImpl (kind : Name) (c : Plant.Case) (g : Expr) : MetaM Plant.Case := do
  match kind with
  | `ir => return { c with M := Plant.fn c.M c.f (← evalExpr (Fn → Fn) (← inferType g) g) }
  | `marks => return { c with marks := c.marks.map (← evalExpr (Marks → Marks) (← inferType g) g) }
  | `model => return { c with ps := (← evalExpr (List Prog → List Prog) (← inferType g) g) c.ps }
  | _ => return { c with cert := (← evalExpr (Cert → Cert) (← inferType g) g) c.cert }

@[implemented_by Plant.evalImpl] opaque Plant.eval (kind : Name) (c : Plant.Case) (g : Expr) : MetaM Plant.Case

def Plant.state (kind : Name) (f n : Ident) (g : Lean.Term) : CommandElabM Unit := do
  let sub (s : String) : Ident := mkIdent (.str f.getId s)
  let (M, i) ← liftTermElabM <| Plant.names f.getId
  let (M, i) := (mkIdent M, mkIdent i)
  let ty ← match kind with
    | `ir => `(Ir.Fn → Ir.Fn)
    | `model => `(List A64Run.Prog → List A64Run.Prog)
    | `marks => `(A64Stave.Marks → A64Stave.Marks)
    | _ => `(A64Stave.Cert → A64Stave.Cert)
  let r ← liftTermElabM do
    let e ← Term.elabTermEnsuringType g (← Term.elabType ty)
    Term.synthesizeSyntheticMVarsNoPostponing
    let c ← Plant.eval kind (← Plant.case f.getId) (← instantiateMVars e)
    return (c.run, c.marks.isSome)
  let nm := mkIdent (f.getId ++ n.getId)
  let (r, fl) := r
  let .error w := r | throwErrorAt n "{nm.getId}: ACCEPTED"
  let goal ← if fl then match kind with
    | `ir => `(A64Stave.checkF (Plant.fn $M $i $g) $i $(sub "unit") $(sub "progs") $(sub "cert") $(sub "marks") = false)
    | `marks => `(A64Stave.checkF $M $i $(sub "unit") $(sub "progs") $(sub "cert") ($g $(sub "marks")) = false)
    | `model => `(A64Stave.checkF $M $i $(sub "unit") ($g $(sub "progs")) $(sub "cert") $(sub "marks") = false)
    | _ => `(A64Stave.checkF $M $i $(sub "unit") $(sub "progs") ($g $(sub "cert")) $(sub "marks") = false)
  else match kind with
    | `ir => `(A64Stave.check (Plant.fn $M $i $g) $i $(sub "unit") $(sub "progs") $(sub "cert") = false)
    | `model => `(A64Stave.check $M $i $(sub "unit") ($g $(sub "progs")) $(sub "cert") = false)
    | _ => `(A64Stave.check $M $i $(sub "unit") $(sub "progs") ($g $(sub "cert")) = false)
  elabCommand (← `(theorem $nm : $goal := by kernel_rfl))
  logInfoAt n m!"{nm.getId}: refused, {w.text}"

elab_rules : command
  | `(refused_ir $f:ident $n:ident $g:term) => Plant.state `ir f n g
  | `(refused_model $f:ident $n:ident $g:term) => Plant.state `model f n g
  | `(refused_cert $f:ident $n:ident $g:term) => Plant.state `cert f n g
  | `(refused_marks $f:ident $n:ident $g:term) => Plant.state `marks f n g

end A64Stave

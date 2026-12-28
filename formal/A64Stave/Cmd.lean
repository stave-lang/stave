import A64Run.Check
import A64Stave.Live
import A64Stave.Loose
import A64Stave.FloatFind
import A64Stave.FloatMeets
import IrCode.Text

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open Lean Meta Elab Command

deriving instance ToExpr for K
deriving instance ToExpr for Loc
deriving instance ToExpr for Cl
deriving instance ToExpr for Site
deriving instance ToExpr for Cert
deriving instance ToExpr for Area8
deriving instance ToExpr for Marks

namespace Cmd

def progsOf (u : A64Run.Fn) : List A64Run.Prog :=
  (List.range u.heads.length).map fun h => match u.block h with
    | .ok p => p
    | .error _ => .ret (.lit 0)

unsafe def verdictImpl (mod fn unit : Name) (gs : List Name) : MetaM (Except Why Cert) := do
  let M ← evalConst Ir.Module mod
  let f ← evalConst Ir.FnId fn
  let u ← evalConst A64Run.Fn unit
  let ps := progsOf u
  let gs ← gs.mapM fun g => evalConst Ir.FnId g
  return match Cert.find false M f u ps gs with
    | .error w => .error w
    | .ok c => match run M f u ps c with
      | .ok _ => .ok c
      | .error w => .error w

@[implemented_by verdictImpl] opaque verdict (mod fn unit : Name) (gs : List Name) : MetaM (Except Why Cert)

unsafe def verdictFImpl (mod fn unit : Name) (gs : List Name) (ls : List (List Bool)) : MetaM (Except Why (Cert × Marks)) := do
  let M ← evalConst Ir.Module mod
  let f ← evalConst Ir.FnId fn
  let u ← evalConst A64Run.Fn unit
  let gs ← gs.mapM fun g => evalConst Ir.FnId g
  return findF M f u (progsOf u) gs ls

@[implemented_by verdictFImpl] opaque verdictF (mod fn unit : Name) (gs : List Name) (ls : List (List Bool)) : MetaM (Except Why (Cert × Marks))

unsafe def looseImpl (g : Name) : MetaM (Option (List Bool)) := do
  if (← getEnv).contains (.str g "ir") then return none
  let some c := (← getConstInfo (.str g "marks")).value? | return none
  return some (← evalExpr Marks (mkConst ``Marks) c).loose

@[implemented_by looseImpl] opaque loose (g : Name) : MetaM (Option (List Bool))

def inputs (ws : List A64.Width) : List (List A64Run.Val) :=
  let row (g : Nat → Nat) : List A64Run.Val := ws.zipIdx.map fun (w, i) => A64Run.Val.mk w (BitVec.ofNat w.bits (g i))
  [row fun _ => 0, row fun _ => 1, row fun i => i + 2, row fun i => 7 - i, row fun _ => 2 ^ 64 - 1, row fun i => 64 * i + 5,
    row fun i => 0x9e3779b97f4a7c15 * (i + 1), row fun i => 0xd1b54a32d192ed03 * (i + 3)]

def valE : A64Run.Val → Expr
  | .w v => mkApp (mkConst ``A64Run.Val.w) (mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 32) (mkRawNatLit v.toNat))
  | .x v => mkApp (mkConst ``A64Run.Val.x) (mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 64) (mkRawNatLit v.toNat))

def findLive (f : Name) (u : A64Run.Fn) : MetaM (Option (Nat × Expr × Nat)) := do
  let val := mkConst ``A64Run.Val
  for k in [4, 32, 200] do
    for as in inputs u.sig.args do
      let asE := as.foldr (fun a l => mkApp3 (mkConst ``List.cons [.zero]) val (valE a) l) (mkApp (mkConst ``List.nil [.zero]) val)
      let q := mkApp2 (mkConst (.str f "quick")) (mkRawNatLit k) asE
      let e := mkApp2 (mkConst ``answer) (A64Run.Check.bitsE (toExpr u.sig.ret)) q
      match Kernel.whnf (← getEnv) {} e with
      | .ok (.lit (.natVal (n + 1))) => return some (k, asE, n)
      | _ => pure ()
  return none

def moduleOf : Name → Option Name
  | .str p "at" => some p
  | .str p _ => moduleOf p
  | _ => none

def callEqs (gs : Array Ident) (u : A64Run.Fn) : CommandElabM (Array Term) := do
  let mut alls : Array Term := #[]
  for j in [0:gs.size] do
    let some c := u.callees[j]? | throwError "stave_check: missing callee"
    let g : Ident := gs[j]!
    let xs := (Array.range c.sig.args.length).map fun k => mkIdent (Name.mkSimple s!"x{k}")
    let ts ← c.sig.args.toArray.mapM fun k => if k == .w then `(BitVec 32) else `(BitVec 64)
    let r ← if c.sig.ret == .w then `(BitVec 32) else `(BitVec 64)
    let call ← `($g $xs*)
    let res ← if c.total then `(some $call) else pure call
    let refl ← `(@Eq.refl (Option $r) $res)
    alls := alls.push (← (xs.zip ts).foldrM (fun (x, t) acc => `(fun ($x : $t) => $acc)) refl)
  return alls

def liveCheck (f : Ident) (gs : Array Ident) (u : A64Run.Fn) (acc : Term) : CommandElabM Unit := do
  let n := f.getId
  let sub (s : String) : Ident := mkIdent (.str n s)
  let alls ← callEqs gs u
  let calls ← if gs.isEmpty then `(A64Run.noCalls) else pure (sub "calls")
  let part := (List.range gs.size).filter fun j => (u.callees[j]?.map fun c => !c.total).getD false
  let qs ← (Array.range gs.size).mapM fun j => do
    let g := gs[j]!.getId
    if part.contains j then `(A64Stave.toWidth ($(mkIdent (.str g "unit"))).sig.ret ($(mkIdent (.str g "quick")) k)) else `(A64Stave.never)
  let calls' ← if part.isEmpty then pure calls else do
    elabCommand (← `(noncomputable def $(sub "callsQuick") (k : Nat) : A64Run.Calls := A64Stave.withQuick $calls [$qs,*]))
    `($(sub "callsQuick") k)
  let below ← if part.isEmpty then `(A64Stave.Below.refl _) else do
    let mut fits ← `(trivial)
    for i in [0:gs.size] do
      let j := gs.size - 1 - i
      let g := gs[j]!.getId
      let one ← if part.contains j then `(A64Stave.fits_quick (fun _ _ h => $(mkIdent (.str g "quick_ok")) h) (by kernel_exact $(alls[j]!)))
        else `(A64Stave.fits_never _ _)
      fits ← `(And.intro $one $fits)
    `(A64Stave.below_of (C := $calls) (qs := [$qs,*]) $fits)
  elabCommand (← `(noncomputable def $(sub "quick") (k : Nat) (as : List A64Run.Val) : Option (BitVec ($(sub "unit")).sig.ret.bits) :=
    A64Stave.quick $(sub "unit") $(sub "progs") $calls' k as))
  elabCommand (← `(theorem $(sub "quick_ok") {k : Nat} {as : List A64Run.Val} {r : BitVec ($(sub "unit")).sig.ret.bits}
    (h : $(sub "quick") k as = some r) : as.map A64Run.Val.wd = ($(sub "unit")).sig.args ∧ $(sub "blocks") 0 as A64Run.noMem = some r :=
    A64Stave.quick_ok (cert := $(sub "cert")) $below $(sub "checked") $acc $(sub "eqs") h))
  match ← liftTermElabM <| findLive n u with
  | none => logWarningAt f m!"{n}: no {n}.live, no test input ends within 200 visits"
  | some (k, as, r) => liftTermElabM do
    let as ← Lean.PrettyPrinter.delab as
    let den ← Term.elabTerm (← `($(sub "blocks") 0 $as A64Run.noMem = some (BitVec.ofNat ($(sub "unit")).sig.ret.bits $(quote r)))) none
    Term.synthesizeSyntheticMVarsNoPostponing
    let prf ← Term.elabTermEnsuringType (← `(A64Stave.live_of (k := $(quote r)) (o := $(sub "quick") $(quote k) $as)
      (fun _ h => ($(sub "quick_ok") h).2) (by kernel_rfl))) (← instantiateMVars den)
    Term.synthesizeSyntheticMVarsNoPostponing
    A64Run.Check.addThm (.str n "live") (← instantiateMVars den) (← instantiateMVars prf)

def accept (n mod fn : Name) (u : A64Run.Fn) (fl : Bool) (res : Name) : MetaM Unit := do
  let base := #[toExpr fl, mkConst mod, mkConst fn, mkConst (.str n "unit"), mkConst (.str n "progs"), mkConst (.str n "cert")]
  let tt := mkConst ``Bool.true
  let H := mkAppN (mkConst ``SiteAt) base
  let hs := List.range u.heads.length
  let nm (h : Nat) : Name := .str n s!"site{h}"
  for h in hs do
    A64Run.Check.addThm (nm h) (mkApp H (mkRawNatLit h)) A64Run.Check.yesE
  A64Run.Check.addThm (.str n "framed") (A64Run.Check.boolE (mkAppN (mkConst ``frameOk) base) tt) A64Run.Check.yesE
  let whole := if fl then mkAppN (mkConst ``checkK) base else mkAppN (mkConst ``check) (base.extract 1 base.size)
  A64Run.Check.addThm res (A64Run.Check.boolE whole tt)
    (mkAppN (mkConst ``accepted_of) (base ++ #[mkConst (.str n "framed"), A64Run.Check.conj H nm hs]))

def floatCheck (f p : Ident) (gs qs : Array Ident) (mod fn : Name) (u : A64Run.Fn) : CommandElabM Unit := do
  let n := f.getId
  let sub (s : String) : Ident := mkIdent (.str n s)
  let qn ← qs.mapM fun q => resolveGlobalConstNoOverload q
  let ls ← gs.mapM fun g => liftTermElabM <| loose g.getId
  let (cert, marks) ← match ← liftTermElabM <| verdictF mod fn (.str n "unit") qn.toList (ls.toList.map (·.getD [])) with
    | .ok c => pure c
    | .error w => throwErrorAt f "the checker refuses {n}: {w.text}"
  liftTermElabM <| A64Run.Check.addDef (.str n "cert") (mkConst ``Cert) (A64Run.Check.rawNats (toExpr cert))
  liftTermElabM <| A64Run.Check.addDef (.str n "marks") (mkConst ``Marks) (A64Run.Check.rawNats (toExpr marks))
  let total := !((← getConstInfo (.str n "blocks")).type.isAppOf ``A64Run.Blocks)
  let den ← if total then `(fun as => some ($(sub "blocks") 0 as)) else `(fun as => $(sub "blocks") 0 as A64Run.noMem)
  let m := mkIdent mod
  liftTermElabM <| accept n mod fn u true (.str n "sites")
  elabCommand (← `(theorem $(sub "marked") : A64Stave.markOk $(sub "unit") $(sub "progs") ($(sub "cert")).gs.length ($(sub "marks")).callees
    ($(sub "marks")).loose ($(sub "marks")).heads ($(sub "marks")).wide = true := by kernel_rfl))
  elabCommand (← `(theorem $(sub "accepted") :
    A64Stave.checkF $m $p $(sub "unit") $(sub "progs") $(sub "cert") $(sub "marks") = true := A64Stave.checkF_of $(sub "sites") $(sub "marked")))
  let alls ← callEqs gs u
  let hg ← if gs.isEmpty then `(A64Stave.calleesF_nil rfl) else do
    let mut parts ← `(trivial)
    for i in [0:gs.size] do
      let j := gs.size - 1 - i
      let g := gs[j]!.getId
      let one ← match ls[j]! with
        | some _ => `($(mkIdent (.str g "irf")) W hf)
        | none => `(A64Stave.meetsF_int (by kernel_rfl) ($(mkIdent (.str g "ir")) W))
      parts ← `(And.intro (A64Stave.MeetsF.congr $one (by kernel_exact $(alls[j]!))) $parts)
    `(A64Stave.calleesF_of $parts)
  let flt ← `(A64Run.floatOk_of (by kernel_exact A64Run.fop_refl .w) (by kernel_exact A64Run.fop_refl .x))
  elabCommand (← `(theorem $(sub "irf") (W : Ir.World) (hf : A64Stave.FloatsOk ($m).tab.types W.toFixed) :
    A64Stave.MeetsF W $m $p ($(sub "unit")).sig ($(sub "marks")).loose $den :=
    A64Stave.meetsF_of (cert := $(sub "cert")) (mk := $(sub "marks")) hf $flt $(sub "checked") $(sub "accepted") $(sub "eqs") $(sub "least") $hg))
  elabCommand (← `(theorem $(sub "same") (W : Ir.World) (hf : A64Stave.FloatsOk ($m).tab.types W.toFixed) {img : A64Run.Mem} {base : BitVec 64}
    (h : $(sub "Loaded") img base) : A64Stave.SameF W $m $p ($(sub "unit")).sig ($(sub "marks")).loose img base $den :=
    A64Stave.sameF_of (cert := $(sub "cert")) (mk := $(sub "marks")) hf $flt $(sub "checked") $(sub "accepted") $(sub "eqs") $(sub "least") $hg
      ($(sub "meets") h)))
  unless total do
    liveCheck f gs u (← `(A64Stave.checkF_ir $(sub "accepted")))
  let l := Loose.of u (progsOf u)
  if l.out + l.raw != 0 then
    logWarningAt f m!"{n}: the theorem is silent on inputs that leave the frame or read a byte never written; {l.text}"

def floats (n : Name) (gs : Array Ident) (u : A64Run.Fn) : CommandElabM Bool := do
  let env ← getEnv
  return needsF u (progsOf u) || gs.any fun g => env.contains (.str g.getId "irf")

end Cmd

syntax "stave_check " ident ident (ppSpace "(" ident ident ")")* : command

elab_rules : command
  | `(stave_check $f:ident $p:ident $[($gs:ident $qs:ident)]*) => do
    let n := f.getId
    let sub (s : String) : Ident := mkIdent (.str n s)
    let fn ← resolveGlobalConstNoOverload p
    let some mod := Cmd.moduleOf fn | throwErrorAt p "the IR function must be named MODULE.at.NAME"
    let u ← liftTermElabM <| A64Run.Check.evalFn (.str n "unit")
    if ← Cmd.floats n gs u then
      Cmd.floatCheck f p gs qs mod fn u
      return
    let qn ← qs.mapM fun q => resolveGlobalConstNoOverload q
    let cert ← match ← liftTermElabM <| Cmd.verdict mod fn (.str n "unit") qn.toList with
      | .ok c => pure c
      | .error w => throwErrorAt f "the checker refuses {n}: {w.text}"
    liftTermElabM <| A64Run.Check.addDef (.str n "cert") (mkConst ``Cert) (A64Run.Check.rawNats (toExpr cert))
    let l := Loose.of u (Cmd.progsOf u)
    if l.out + l.raw != 0 then
      logWarningAt f m!"{n}: the theorem is silent on inputs that leave the frame or read a byte never written; {l.text}"
    let total := !((← getConstInfo (.str n "blocks")).type.isAppOf ``A64Run.Blocks)
    let den ← if total then `(fun as => some ($(sub "blocks") 0 as)) else `(fun as => $(sub "blocks") 0 as A64Run.noMem)
    let m := mkIdent mod
    liftTermElabM <| Cmd.accept n mod fn u false (.str n "accepted")
    let alls ← Cmd.callEqs gs u
    let hg ← if gs.isEmpty then `(A64Stave.irCallees_nil rfl) else do
      let mut parts ← `(trivial)
      for i in [0:gs.size] do
        let j := gs.size - 1 - i
        let g : Ident := gs[j]!
        parts ← `(And.intro (A64Stave.IrMeets.congr ($(mkIdent (.str g.getId "ir")) W) (by kernel_exact $(alls[j]!))) $parts)
      `(A64Stave.irCallees_of $parts)
    elabCommand (← `(theorem $(sub "ir") (W : Ir.World) : A64Stave.IrMeets W $m $p ($(sub "unit")).sig $den :=
      A64Stave.ir_meets (cert := $(sub "cert")) $(sub "checked") $(sub "accepted") $(sub "eqs") $(sub "least") $hg))
    let hg ← if gs.isEmpty then `(A64Stave.irCallees_nil rfl) else pure hg
    let calls ← if gs.isEmpty then `(A64Run.noCalls) else pure (sub "calls")
    elabCommand (← `(theorem $(sub "same") (W : Ir.World) {img : A64Run.Mem} {base : BitVec 64} (h : $(sub "Loaded") img base) :
      A64Stave.Same W $m $p $(sub "unit") $(sub "progs") $calls img base $den :=
      A64Stave.same_of (cert := $(sub "cert")) $(sub "checked") $(sub "accepted") $(sub "eqs") $(sub "least") $hg ($(sub "meets") h)))

    unless total do
      Cmd.liveCheck f gs u (sub "accepted")

end A64Stave

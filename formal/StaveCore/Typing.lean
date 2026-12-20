import StaveCore.Ops

/-!
# Stave Core: static typing

Mirrors the compiler's type checker on the core: literals carry their type, both operands of
a binary operator (shift amounts too) have one type, indices are `usize`, only calls of unit
fns stand alone as statements, `break`/`continue` sit inside a loop, and a non-unit fn passes
the syntactic every-path-returns check (`dvs`).
-/

namespace StaveCore

/-- Static environment, newest binding first: name, type, `mut`. -/
abbrev TyEnv := List (VarId × Ty × Bool)

def lookupTy : TyEnv → VarId → Option (Ty × Bool)
  | [], _ => none
  | (y, τ, m) :: Γ, x => if x = y then some (τ, m) else lookupTy Γ x

/-- Types a `let` may bind and an array may hold: everything but unit. -/
def Ty.isData : Ty → Bool
  | .int _ => true
  | .bool => true
  | .unit => false
  | .arr τ _ => Ty.isData τ

/-- `==` and `!=` are the only comparisons on `bool` in the core. -/
def CmpOp.isEq : CmpOp → Bool
  | .eq => true
  | .ne => true
  | .lt => false
  | .le => false
  | .gt => false
  | .ge => false

/-- The compiled `b[i].len()` yields the static length without checking `i`, where the core
would trap, so `.len` of an indexed operand is outside the core. -/
def Expr.isIndex : Expr → Bool
  | .index _ _ => true
  | _ => false

mutual

/-- `HasTy P Γ e τ`: `e` has type `τ` under `Γ`; calls are typed by the signatures of `P`. -/
inductive HasTy (P : Prog) : TyEnv → Expr → Ty → Prop where
  | lit {Γ : TyEnv} {t : IntTy} {z : Int} :
      inRange t z = true → HasTy P Γ (.lit t z) (.int t)
  | blit {Γ : TyEnv} {b : Bool} :
      HasTy P Γ (.blit b) .bool
  | var {Γ : TyEnv} {x : VarId} {τ : Ty} {m : Bool} :
      lookupTy Γ x = some (τ, m) → HasTy P Γ (.var x) τ
  | neg {Γ : TyEnv} {e : Expr} {t : IntTy} :
      HasTy P Γ e (.int t) → signed t = true → HasTy P Γ (.un .neg e) (.int t)
  | bnot {Γ : TyEnv} {e : Expr} {t : IntTy} :
      HasTy P Γ e (.int t) → HasTy P Γ (.un .bnot e) (.int t)
  | lnot {Γ : TyEnv} {e : Expr} :
      HasTy P Γ e .bool → HasTy P Γ (.un .lnot e) .bool
  | bin {Γ : TyEnv} {op : BinOp} {e1 e2 : Expr} {t : IntTy} :
      HasTy P Γ e1 (.int t) → HasTy P Γ e2 (.int t) → HasTy P Γ (.bin op e1 e2) (.int t)
  | cmpInt {Γ : TyEnv} {op : CmpOp} {e1 e2 : Expr} {t : IntTy} :
      HasTy P Γ e1 (.int t) → HasTy P Γ e2 (.int t) → HasTy P Γ (.cmp op e1 e2) .bool
  | cmpBool {Γ : TyEnv} {op : CmpOp} {e1 e2 : Expr} :
      HasTy P Γ e1 .bool → HasTy P Γ e2 .bool → op.isEq = true →
      HasTy P Γ (.cmp op e1 e2) .bool
  | land {Γ : TyEnv} {e1 e2 : Expr} :
      HasTy P Γ e1 .bool → HasTy P Γ e2 .bool → HasTy P Γ (.land e1 e2) .bool
  | lor {Γ : TyEnv} {e1 e2 : Expr} :
      HasTy P Γ e1 .bool → HasTy P Γ e2 .bool → HasTy P Γ (.lor e1 e2) .bool
  | castInt {Γ : TyEnv} {k : CastK} {e : Expr} {s t : IntTy} :
      HasTy P Γ e (.int s) → castOk k s t = true → HasTy P Γ (.cast k e t) (.int t)
  | castBool {Γ : TyEnv} {k : CastK} {e : Expr} {t : IntTy} :
      HasTy P Γ e .bool → k ≠ .sat → HasTy P Γ (.cast k e t) (.int t)
  | ifte {Γ : TyEnv} {c e1 e2 : Expr} {τ : Ty} :
      HasTy P Γ c .bool → HasTy P Γ e1 τ → HasTy P Γ e2 τ → HasTy P Γ (.ifte c e1 e2) τ
  | call {Γ : TyEnv} {f : FnId} {es : List Expr} {fd : Fn} :
      P.find? f = some fd → HasTys P Γ es (fd.params.map Prod.snd) →
      HasTy P Γ (.call f es) fd.ret
  | arrLit {Γ : TyEnv} {es : List Expr} {τ : Ty} :
      Ty.isData τ = true → es ≠ [] → HasTys P Γ es (List.replicate es.length τ) →
      HasTy P Γ (.arrLit es) (.arr τ es.length)
  | arrRep {Γ : TyEnv} {e : Expr} {τ : Ty} {n : Nat} :
      HasTy P Γ e τ → Ty.isData τ = true → HasTy P Γ (.arrRep e n) (.arr τ n)
  | index {Γ : TyEnv} {a i : Expr} {τ : Ty} {n : Nat} :
      HasTy P Γ a (.arr τ n) → HasTy P Γ i (.int .usize) → HasTy P Γ (.index a i) τ
  | len {Γ : TyEnv} {a : Expr} {τ : Ty} {n : Nat} :
      HasTy P Γ a (.arr τ n) → a.isIndex = false → HasTy P Γ (.len a) (.int .usize)

/-- Pointwise `HasTy`. -/
inductive HasTys (P : Prog) : TyEnv → List Expr → List Ty → Prop where
  | nil {Γ : TyEnv} : HasTys P Γ [] []
  | cons {Γ : TyEnv} {e : Expr} {es : List Expr} {τ : Ty} {τs : List Ty} :
      HasTy P Γ e τ → HasTys P Γ es τs → HasTys P Γ (e :: es) (τ :: τs)

end

/-- `PlaceTy P Γ τ0 idx τ`: indexing a `τ0` by the `usize` expressions `idx`, outermost first,
reaches a `τ`. -/
inductive PlaceTy (P : Prog) (Γ : TyEnv) : Ty → List Expr → Ty → Prop where
  | nil {τ : Ty} : PlaceTy P Γ τ [] τ
  | cons {τ σ : Ty} {n : Nat} {i : Expr} {rest : List Expr} :
      HasTy P Γ i (.int .usize) → PlaceTy P Γ τ rest σ → PlaceTy P Γ (.arr τ n) (i :: rest) σ

mutual

/-- `StmtTy P ρ lp Γ s Γ'`: in a fn returning `ρ`, inside a loop iff `lp`, statement `s` is well
typed under `Γ` and leaves `Γ'`. Nested lists open scopes: their output environment is dropped. -/
inductive StmtTy (P : Prog) (ρ : Ty) : Bool → TyEnv → Stmt → TyEnv → Prop where
  | letS {lp : Bool} {Γ : TyEnv} {x : VarId} {m : Bool} {τ : Ty} {e : Expr} :
      HasTy P Γ e τ → Ty.isData τ = true →
      StmtTy P ρ lp Γ (.letS x m τ e) ((x, τ, m) :: Γ)
  | assign {lp : Bool} {Γ : TyEnv} {x : VarId} {idx : List Expr} {e : Expr} {τ0 τ : Ty} :
      lookupTy Γ x = some (τ0, true) → PlaceTy P Γ τ0 idx τ → HasTy P Γ e τ →
      StmtTy P ρ lp Γ (.assign x idx e) Γ
  | expr {lp : Bool} {Γ : TyEnv} {f : FnId} {es : List Expr} :
      HasTy P Γ (.call f es) .unit → StmtTy P ρ lp Γ (.expr (.call f es)) Γ
  | discard {lp : Bool} {Γ : TyEnv} {e : Expr} {τ : Ty} :
      HasTy P Γ e τ → StmtTy P ρ lp Γ (.discard e) Γ
  | ifte {lp : Bool} {Γ Γ1 Γ2 : TyEnv} {c : Expr} {s1 s2 : List Stmt} :
      HasTy P Γ c .bool → StmtsTy P ρ lp Γ s1 Γ1 → StmtsTy P ρ lp Γ s2 Γ2 →
      StmtTy P ρ lp Γ (.ifte c s1 s2) Γ
  | whileS {lp : Bool} {Γ Γ1 : TyEnv} {c : Expr} {body : List Stmt} :
      HasTy P Γ c .bool → StmtsTy P ρ true Γ body Γ1 →
      StmtTy P ρ lp Γ (.whileS c body) Γ
  | loopS {lp : Bool} {Γ Γ1 : TyEnv} {body : List Stmt} :
      StmtsTy P ρ true Γ body Γ1 → StmtTy P ρ lp Γ (.loopS body) Γ
  | brk {Γ : TyEnv} : StmtTy P ρ true Γ .brk Γ
  | cont {Γ : TyEnv} : StmtTy P ρ true Γ .cont Γ
  | retSome {lp : Bool} {Γ : TyEnv} {e : Expr} :
      HasTy P Γ e ρ → ρ ≠ .unit → StmtTy P ρ lp Γ (.ret (some e)) Γ
  | retNone {lp : Bool} {Γ : TyEnv} :
      ρ = .unit → StmtTy P ρ lp Γ (.ret none) Γ
  | block {lp : Bool} {Γ Γ1 : TyEnv} {ss : List Stmt} :
      StmtsTy P ρ lp Γ ss Γ1 → StmtTy P ρ lp Γ (.block ss) Γ

inductive StmtsTy (P : Prog) (ρ : Ty) : Bool → TyEnv → List Stmt → TyEnv → Prop where
  | nil {lp : Bool} {Γ : TyEnv} : StmtsTy P ρ lp Γ [] Γ
  | cons {lp : Bool} {Γ Γ1 Γ2 : TyEnv} {s : Stmt} {ss : List Stmt} :
      StmtTy P ρ lp Γ s Γ1 → StmtsTy P ρ lp Γ1 ss Γ2 → StmtsTy P ρ lp Γ (s :: ss) Γ2

end

mutual

/-- A `break` that leaves the enclosing loop. One inside a nested loop binds that loop. -/
def hasBreak : Stmt → Bool
  | .brk => true
  | .ifte _ s1 s2 => hasBreaks s1 || hasBreaks s2
  | .block ss => hasBreaks ss
  | .letS _ _ _ _ => false
  | .assign _ _ _ => false
  | .expr _ => false
  | .discard _ => false
  | .whileS _ _ => false
  | .loopS _ => false
  | .cont => false
  | .ret _ => false

def hasBreaks : List Stmt → Bool
  | [] => false
  | s :: ss => hasBreak s || hasBreaks ss

end

mutual

/-- The compiler's syntactic "never falls through": `while` never counts, `loop` counts unless
a `break` leaves it, `if` needs both branches. Stricter than what is semantically true. -/
def dv : Stmt → Bool
  | .ret _ => true
  | .brk => true
  | .cont => true
  | .loopS body => !hasBreaks body
  | .ifte _ s1 s2 => dvs s1 && dvs s2
  | .block ss => dvs ss
  | .letS _ _ _ _ => false
  | .assign _ _ _ => false
  | .expr _ => false
  | .discard _ => false
  | .whileS _ _ => false

def dvs : List Stmt → Bool
  | [] => false
  | s :: ss => dv s || dvs ss

end

/-- Parameters are immutable bindings. -/
def paramEnv (ps : List (VarId × Ty)) : TyEnv :=
  ps.map fun p => (p.1, p.2, false)

def allDistinct : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && allDistinct xs

structure FnTy (P : Prog) (fd : Fn) : Prop where
  params_distinct : allDistinct (fd.params.map Prod.fst) = true
  params_data : ∀ p : VarId × Ty, p ∈ fd.params → Ty.isData p.2 = true
  ret_ok : Ty.isData fd.ret = true ∨ fd.ret = .unit
  req_bool : ∀ c : Expr, c ∈ fd.req → HasTy P (paramEnv fd.params) c .bool
  body_ty : ∃ Γ' : TyEnv, StmtsTy P fd.ret false (paramEnv fd.params) fd.body Γ'
  body_dv : fd.ret ≠ .unit → dvs fd.body = true

/-- Well-typed program. The `rec` marks are not checked: they carry no meaning. -/
structure ProgTy (P : Prog) : Prop where
  names_distinct : allDistinct (P.fns.map Fn.name) = true
  fns_ok : ∀ fd : Fn, fd ∈ P.fns → FnTy P fd
  main_ok : ∃ m : Fn, P.find? P.main = some m ∧ m.params = [] ∧
    (m.ret = .int .i32 ∨ m.ret = .unit)

end StaveCore

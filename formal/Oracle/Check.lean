import StaveCore.Typing
import StaveCore.Safety

/-!
# A decidable type checker for the core

`inferE` computes the type of an expression, `checkS`/`checkSs` the environment a statement
list leaves, `checkProg` decides a whole program. Each is sound for the typing relations of
`StaveCore.Typing`: `checkProg_sound` turns `checkProg P = true` into `ProgTy P`, so
`run_safe` applies to every program the checker accepts.
-/

namespace Oracle

open StaveCore

mutual

def inferE (P : Prog) (Γ : TyEnv) : Expr → Option Ty
  | .lit t z => if inRange t z = true then some (.int t) else none
  | .blit _ => some .bool
  | .var x =>
    match lookupTy Γ x with
    | some (τ, _) => some τ
    | none => none
  | .un .neg e =>
    match inferE P Γ e with
    | some (.int t) => if signed t = true then some (.int t) else none
    | _ => none
  | .un .bnot e =>
    match inferE P Γ e with
    | some (.int t) => some (.int t)
    | _ => none
  | .un .lnot e =>
    match inferE P Γ e with
    | some .bool => some .bool
    | _ => none
  | .bin _ e1 e2 =>
    match inferE P Γ e1 with
    | some (.int t) => if inferE P Γ e2 = some (.int t) then some (.int t) else none
    | _ => none
  | .cmp op e1 e2 =>
    match inferE P Γ e1 with
    | some (.int t) => if inferE P Γ e2 = some (.int t) then some .bool else none
    | some .bool =>
      if inferE P Γ e2 = some .bool ∧ op.isEq = true then some .bool else none
    | _ => none
  | .land e1 e2 =>
    if inferE P Γ e1 = some .bool ∧ inferE P Γ e2 = some .bool then some .bool else none
  | .lor e1 e2 =>
    if inferE P Γ e1 = some .bool ∧ inferE P Γ e2 = some .bool then some .bool else none
  | .cast k e t =>
    match inferE P Γ e with
    | some (.int s) => if castOk k s t = true then some (.int t) else none
    | some .bool => if k = .sat then none else some (.int t)
    | _ => none
  | .ifte c e1 e2 =>
    if inferE P Γ c = some .bool then
      match inferE P Γ e1 with
      | some τ => if inferE P Γ e2 = some τ then some τ else none
      | none => none
    else none
  | .call f es =>
    match P.find? f with
    | some fd => if checkEs P Γ es (fd.params.map Prod.snd) = true then some fd.ret else none
    | none => none
  | .arrLit es =>
    match headTy P Γ es with
    | some τ =>
      if Ty.isData τ = true ∧ checkEs P Γ es (List.replicate es.length τ) = true then
        some (.arr τ es.length)
      else none
    | none => none
  | .arrRep e n =>
    match inferE P Γ e with
    | some τ => if Ty.isData τ = true then some (.arr τ n) else none
    | none => none
  | .index a i =>
    match inferE P Γ a with
    | some (.arr τ _) => if inferE P Γ i = some (.int .usize) then some τ else none
    | _ => none
  | .len a =>
    match inferE P Γ a with
    | some (.arr _ _) => if a.isIndex = true then none else some (.int .usize)
    | _ => none

/-- The type of the first element; an array literal takes its element type from it. -/
def headTy (P : Prog) (Γ : TyEnv) : List Expr → Option Ty
  | [] => none
  | e :: _ => inferE P Γ e

def checkEs (P : Prog) (Γ : TyEnv) : List Expr → List Ty → Bool
  | [], [] => true
  | e :: es, τ :: τs => decide (inferE P Γ e = some τ) && checkEs P Γ es τs
  | [], _ :: _ => false
  | _ :: _, [] => false

end

theorem headTy_ne_nil {P : Prog} {Γ : TyEnv} {es : List Expr} {τ : Ty}
    (h : headTy P Γ es = some τ) : es ≠ [] := by
  cases es with
  | nil => simp [headTy] at h
  | cons _ _ => exact List.cons_ne_nil _ _

mutual

theorem inferE_sound (P : Prog) (Γ : TyEnv) :
    ∀ (e : Expr) (τ : Ty), inferE P Γ e = some τ → HasTy P Γ e τ
  | .lit t z, τ, h => by
    simp only [inferE] at h
    split at h
    · cases h; exact HasTy.lit (by assumption)
    · cases h
  | .blit b, τ, h => by
    simp only [inferE] at h
    cases h; exact HasTy.blit
  | .var x, τ, h => by
    simp only [inferE] at h
    split at h
    · rename_i τ' m hl
      cases h; exact HasTy.var hl
    · cases h
  | .un .neg e, τ, h => by
    simp only [inferE] at h
    split at h
    · rename_i t he
      split at h
      · cases h; exact HasTy.neg (inferE_sound P Γ e _ he) (by assumption)
      · cases h
    · cases h
  | .un .bnot e, τ, h => by
    simp only [inferE] at h
    split at h
    · rename_i t he
      cases h; exact HasTy.bnot (inferE_sound P Γ e _ he)
    · cases h
  | .un .lnot e, τ, h => by
    simp only [inferE] at h
    split at h
    · rename_i he
      cases h; exact HasTy.lnot (inferE_sound P Γ e _ he)
    · cases h
  | .bin op e1 e2, τ, h => by
    simp only [inferE] at h
    split at h
    · rename_i t he1
      split at h
      · rename_i he2
        cases h; exact HasTy.bin (inferE_sound P Γ e1 _ he1) (inferE_sound P Γ e2 _ he2)
      · cases h
    · cases h
  | .cmp op e1 e2, τ, h => by
    simp only [inferE] at h
    split at h
    · rename_i t he1
      split at h
      · rename_i he2
        cases h; exact HasTy.cmpInt (inferE_sound P Γ e1 _ he1) (inferE_sound P Γ e2 _ he2)
      · cases h
    · rename_i he1
      split at h
      · rename_i hc
        cases h
        exact HasTy.cmpBool (inferE_sound P Γ e1 _ he1) (inferE_sound P Γ e2 _ hc.1) hc.2
      · cases h
    · cases h
  | .land e1 e2, τ, h => by
    simp only [inferE] at h
    split at h
    · rename_i hc
      cases h
      exact HasTy.land (inferE_sound P Γ e1 _ hc.1) (inferE_sound P Γ e2 _ hc.2)
    · cases h
  | .lor e1 e2, τ, h => by
    simp only [inferE] at h
    split at h
    · rename_i hc
      cases h
      exact HasTy.lor (inferE_sound P Γ e1 _ hc.1) (inferE_sound P Γ e2 _ hc.2)
    · cases h
  | .cast k e t, τ, h => by
    simp only [inferE] at h
    split at h
    · rename_i s he
      split at h
      · cases h; exact HasTy.castInt (inferE_sound P Γ e _ he) (by assumption)
      · cases h
    · rename_i he
      split at h
      · cases h
      · cases h; exact HasTy.castBool (inferE_sound P Γ e _ he) (by assumption)
    · cases h
  | .ifte c e1 e2, τ, h => by
    simp only [inferE] at h
    split at h
    · rename_i hc
      split at h
      · rename_i τ1 he1
        split at h
        · rename_i he2
          cases h
          exact HasTy.ifte (inferE_sound P Γ c _ hc) (inferE_sound P Γ e1 _ he1)
            (inferE_sound P Γ e2 _ he2)
        · cases h
      · cases h
    · cases h
  | .call f es, τ, h => by
    simp only [inferE] at h
    split at h
    · rename_i fd hf
      split at h
      · rename_i hes
        cases h; exact HasTy.call hf (checkEs_sound P Γ es _ hes)
      · cases h
    · cases h
  | .arrLit es, τ, h => by
    simp only [inferE] at h
    split at h
    · rename_i σ hh
      split at h
      · rename_i hc
        cases h
        exact HasTy.arrLit hc.1 (headTy_ne_nil hh) (checkEs_sound P Γ es _ hc.2)
      · cases h
    · cases h
  | .arrRep e n, τ, h => by
    simp only [inferE] at h
    split at h
    · rename_i σ he
      split at h
      · cases h; exact HasTy.arrRep (inferE_sound P Γ e _ he) (by assumption)
      · cases h
    · cases h
  | .index a i, τ, h => by
    simp only [inferE] at h
    split at h
    · rename_i σ n ha
      split at h
      · rename_i hi
        cases h; exact HasTy.index (inferE_sound P Γ a _ ha) (inferE_sound P Γ i _ hi)
      · cases h
    · cases h
  | .len a, τ, h => by
    simp only [inferE] at h
    split at h
    · rename_i σ n ha
      split at h
      · cases h
      · rename_i hx
        cases h
        exact HasTy.len (inferE_sound P Γ a _ ha) (by simpa using hx)
    · cases h

theorem checkEs_sound (P : Prog) (Γ : TyEnv) :
    ∀ (es : List Expr) (τs : List Ty), checkEs P Γ es τs = true → HasTys P Γ es τs
  | [], [], _ => HasTys.nil
  | e :: es, τ :: τs, h => by
    simp only [checkEs, Bool.and_eq_true, decide_eq_true_eq] at h
    exact HasTys.cons (inferE_sound P Γ e τ h.1) (checkEs_sound P Γ es τs h.2)
  | [], _ :: _, h => by simp [checkEs] at h
  | _ :: _, [], h => by simp [checkEs] at h

end

def checkPlace (P : Prog) (Γ : TyEnv) : Ty → List Expr → Option Ty
  | τ, [] => some τ
  | .arr τ _, i :: rest =>
    if inferE P Γ i = some (.int .usize) then checkPlace P Γ τ rest else none
  | .int _, _ :: _ => none
  | .bool, _ :: _ => none
  | .unit, _ :: _ => none

theorem checkPlace_sound (P : Prog) (Γ : TyEnv) :
    ∀ (τ0 : Ty) (idx : List Expr) (τ : Ty), checkPlace P Γ τ0 idx = some τ →
      PlaceTy P Γ τ0 idx τ
  | τ0, [], τ, h => by
    simp only [checkPlace] at h
    cases h; exact PlaceTy.nil
  | .arr σ n, i :: rest, τ, h => by
    simp only [checkPlace] at h
    split at h
    · rename_i hi
      exact PlaceTy.cons (inferE_sound P Γ i _ hi) (checkPlace_sound P Γ σ rest τ h)
    · cases h
  | .int _, _ :: _, τ, h => by simp [checkPlace] at h
  | .bool, _ :: _, τ, h => by simp [checkPlace] at h
  | .unit, _ :: _, τ, h => by simp [checkPlace] at h

mutual

def checkS (P : Prog) (ρ : Ty) (lp : Bool) (Γ : TyEnv) : Stmt → Option TyEnv
  | .letS x m τ e =>
    if inferE P Γ e = some τ ∧ Ty.isData τ = true then some ((x, τ, m) :: Γ) else none
  | .assign x idx e =>
    match lookupTy Γ x with
    | some (τ0, true) =>
      match checkPlace P Γ τ0 idx with
      | some τ => if inferE P Γ e = some τ then some Γ else none
      | none => none
    | _ => none
  | .expr e =>
    match e with
    | .call f es => if inferE P Γ (.call f es) = some .unit then some Γ else none
    | _ => none
  | .discard e =>
    match inferE P Γ e with
    | some _ => some Γ
    | none => none
  | .ifte c s1 s2 =>
    if inferE P Γ c = some .bool ∧ (checkSs P ρ lp Γ s1).isSome = true ∧
        (checkSs P ρ lp Γ s2).isSome = true then some Γ
    else none
  | .whileS c body =>
    if inferE P Γ c = some .bool ∧ (checkSs P ρ true Γ body).isSome = true then some Γ
    else none
  | .loopS body => if (checkSs P ρ true Γ body).isSome = true then some Γ else none
  | .brk => if lp = true then some Γ else none
  | .cont => if lp = true then some Γ else none
  | .ret (some e) => if inferE P Γ e = some ρ ∧ ρ ≠ .unit then some Γ else none
  | .ret none => if ρ = .unit then some Γ else none
  | .block ss => if (checkSs P ρ lp Γ ss).isSome = true then some Γ else none

def checkSs (P : Prog) (ρ : Ty) (lp : Bool) (Γ : TyEnv) : List Stmt → Option TyEnv
  | [] => some Γ
  | s :: ss =>
    match checkS P ρ lp Γ s with
    | some Γ1 => checkSs P ρ lp Γ1 ss
    | none => none

end

theorem isSome_some {α : Type} {o : Option α} (h : o.isSome = true) : ∃ a, o = some a := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a, rfl⟩

mutual

theorem checkS_sound (P : Prog) (ρ : Ty) :
    ∀ (s : Stmt) (lp : Bool) (Γ Γ' : TyEnv), checkS P ρ lp Γ s = some Γ' →
      StmtTy P ρ lp Γ s Γ'
  | .letS x m τ e, lp, Γ, Γ', h => by
    simp only [checkS] at h
    split at h
    · rename_i hc
      cases h; exact StmtTy.letS (inferE_sound P Γ e _ hc.1) hc.2
    · cases h
  | .assign x idx e, lp, Γ, Γ', h => by
    simp only [checkS] at h
    split at h
    · rename_i τ0 hx
      split at h
      · rename_i τ hp
        split at h
        · rename_i he
          cases h
          exact StmtTy.assign hx (checkPlace_sound P Γ τ0 idx τ hp) (inferE_sound P Γ e _ he)
        · cases h
      · cases h
    · cases h
  | .expr e, lp, Γ, Γ', h => by
    cases e with
    | call f es =>
      simp only [checkS] at h
      split at h
      · rename_i he
        cases h; exact StmtTy.expr (inferE_sound P Γ _ _ he)
      · cases h
    | _ => simp [checkS] at h
  | .discard e, lp, Γ, Γ', h => by
    simp only [checkS] at h
    split at h
    · rename_i τ he
      cases h; exact StmtTy.discard (inferE_sound P Γ e _ he)
    · cases h
  | .ifte c s1 s2, lp, Γ, Γ', h => by
    simp only [checkS] at h
    split at h
    · rename_i hc
      cases h
      obtain ⟨Γ1, h1⟩ := isSome_some hc.2.1
      obtain ⟨Γ2, h2⟩ := isSome_some hc.2.2
      exact StmtTy.ifte (inferE_sound P Γ c _ hc.1) (checkSs_sound P ρ s1 lp Γ Γ1 h1)
        (checkSs_sound P ρ s2 lp Γ Γ2 h2)
    · cases h
  | .whileS c body, lp, Γ, Γ', h => by
    simp only [checkS] at h
    split at h
    · rename_i hc
      cases h
      obtain ⟨Γ1, h1⟩ := isSome_some hc.2
      exact StmtTy.whileS (inferE_sound P Γ c _ hc.1) (checkSs_sound P ρ body true Γ Γ1 h1)
    · cases h
  | .loopS body, lp, Γ, Γ', h => by
    simp only [checkS] at h
    split at h
    · rename_i hc
      cases h
      obtain ⟨Γ1, h1⟩ := isSome_some hc
      exact StmtTy.loopS (checkSs_sound P ρ body true Γ Γ1 h1)
    · cases h
  | .brk, lp, Γ, Γ', h => by
    simp only [checkS] at h
    split at h
    · rename_i hl
      cases h; subst hl; exact StmtTy.brk
    · cases h
  | .cont, lp, Γ, Γ', h => by
    simp only [checkS] at h
    split at h
    · rename_i hl
      cases h; subst hl; exact StmtTy.cont
    · cases h
  | .ret (some e), lp, Γ, Γ', h => by
    simp only [checkS] at h
    split at h
    · rename_i hc
      cases h; exact StmtTy.retSome (inferE_sound P Γ e _ hc.1) hc.2
    · cases h
  | .ret none, lp, Γ, Γ', h => by
    simp only [checkS] at h
    split at h
    · rename_i hc
      cases h; exact StmtTy.retNone hc
    · cases h
  | .block ss, lp, Γ, Γ', h => by
    simp only [checkS] at h
    split at h
    · rename_i hc
      cases h
      obtain ⟨Γ1, h1⟩ := isSome_some hc
      exact StmtTy.block (checkSs_sound P ρ ss lp Γ Γ1 h1)
    · cases h

theorem checkSs_sound (P : Prog) (ρ : Ty) :
    ∀ (ss : List Stmt) (lp : Bool) (Γ Γ' : TyEnv), checkSs P ρ lp Γ ss = some Γ' →
      StmtsTy P ρ lp Γ ss Γ'
  | [], lp, Γ, Γ', h => by
    simp only [checkSs] at h
    cases h; exact StmtsTy.nil
  | s :: ss, lp, Γ, Γ', h => by
    simp only [checkSs] at h
    split at h
    · rename_i Γ1 h1
      exact StmtsTy.cons (checkS_sound P ρ s lp Γ Γ1 h1) (checkSs_sound P ρ ss lp Γ1 Γ' h)
    · cases h

end

def checkFn (P : Prog) (fd : Fn) : Bool :=
  allDistinct (fd.params.map Prod.fst) &&
  fd.params.all (fun p => Ty.isData p.2) &&
  (Ty.isData fd.ret || decide (fd.ret = .unit)) &&
  fd.req.all (fun c => decide (inferE P (paramEnv fd.params) c = some .bool)) &&
  (checkSs P fd.ret false (paramEnv fd.params) fd.body).isSome &&
  (decide (fd.ret = .unit) || dvs fd.body)

theorem checkFn_sound {P : Prog} {fd : Fn} (h : checkFn P fd = true) : FnTy P fd := by
  simp only [checkFn, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
    at h
  obtain ⟨⟨⟨⟨⟨hd, hp⟩, hr⟩, hq⟩, hb⟩, hv⟩ := h
  obtain ⟨Γ', hΓ⟩ := isSome_some hb
  refine ⟨hd, hp, hr, fun c hc => inferE_sound P _ c _ (hq c hc), ⟨Γ', ?_⟩, ?_⟩
  · exact checkSs_sound P fd.ret fd.body false _ Γ' hΓ
  · intro hne
    rcases hv with hu | hv
    · exact absurd hu hne
    · exact hv

def mainOk (P : Prog) : Bool :=
  match P.find? P.main with
  | some m => m.params.isEmpty && (decide (m.ret = .int .i32) || decide (m.ret = .unit))
  | none => false

/-- Decides `ProgTy`, soundly (`checkProg_sound`). -/
def checkProg (P : Prog) : Bool :=
  allDistinct (P.fns.map Fn.name) && P.fns.all (checkFn P) && mainOk P

theorem checkProg_sound {P : Prog} (h : checkProg P = true) : ProgTy P := by
  simp only [checkProg, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hd, hf⟩, hm⟩ := h
  refine ⟨hd, fun fd hfd => checkFn_sound (hf fd hfd), ?_⟩
  simp only [mainOk] at hm
  split at hm
  · rename_i m hfm
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hm
    exact ⟨m, hfm, hm.1, hm.2⟩
  · cases hm

/-- Every program the checker accepts has a meaning at every fuel: it never ends `stuck`. -/
theorem checkProg_run_safe {P : Prog} (h : checkProg P = true) (n : Nat) : run n P ≠ .stuck :=
  run_safe (checkProg_sound h) n

/-! ## Completeness

The typing is syntax directed and gives each expression one type and each statement list one
output environment, so the checker accepts every well-typed program: `checkProg` decides
`ProgTy`.
-/

mutual

theorem inferE_complete (P : Prog) (Γ : TyEnv) :
    ∀ (e : Expr) (τ : Ty), HasTy P Γ e τ → inferE P Γ e = some τ
  | .lit t z, τ, h => by
    cases h with
    | lit hr => simp [inferE, hr]
  | .blit b, τ, h => by
    cases h; rfl
  | .var x, τ, h => by
    cases h with
    | var hl => simp [inferE, hl]
  | .un .neg e, τ, h => by
    cases h with
    | neg he hs => simp [inferE, inferE_complete P Γ e _ he, hs]
  | .un .bnot e, τ, h => by
    cases h with
    | bnot he => simp [inferE, inferE_complete P Γ e _ he]
  | .un .lnot e, τ, h => by
    cases h with
    | lnot he => simp [inferE, inferE_complete P Γ e _ he]
  | .bin op e1 e2, τ, h => by
    cases h with
    | bin h1 h2 => simp [inferE, inferE_complete P Γ e1 _ h1, inferE_complete P Γ e2 _ h2]
  | .cmp op e1 e2, τ, h => by
    cases h with
    | cmpInt h1 h2 => simp [inferE, inferE_complete P Γ e1 _ h1, inferE_complete P Γ e2 _ h2]
    | cmpBool h1 h2 ho =>
      simp [inferE, inferE_complete P Γ e1 _ h1, inferE_complete P Γ e2 _ h2, ho]
  | .land e1 e2, τ, h => by
    cases h with
    | land h1 h2 => simp [inferE, inferE_complete P Γ e1 _ h1, inferE_complete P Γ e2 _ h2]
  | .lor e1 e2, τ, h => by
    cases h with
    | lor h1 h2 => simp [inferE, inferE_complete P Γ e1 _ h1, inferE_complete P Γ e2 _ h2]
  | .cast k e t, τ, h => by
    cases h with
    | castInt he hk => simp [inferE, inferE_complete P Γ e _ he, hk]
    | castBool he hk => simp [inferE, inferE_complete P Γ e _ he, hk]
  | .ifte c e1 e2, τ, h => by
    cases h with
    | ifte hc h1 h2 =>
      simp [inferE, inferE_complete P Γ c _ hc, inferE_complete P Γ e1 _ h1,
        inferE_complete P Γ e2 _ h2]
  | .call f es, τ, h => by
    cases h with
    | call hf hes => simp [inferE, hf, checkEs_complete P Γ es _ hes]
  | .arrLit es, τ, h => by
    cases h with
    | arrLit hd hne hes =>
      have hc := checkEs_complete P Γ es _ hes
      cases es with
      | nil => exact absurd rfl hne
      | cons e rest =>
        cases hes with
        | cons h1 _ =>
          simp only [List.length_cons] at hc
          simp [inferE, headTy, inferE_complete P Γ e _ h1, hd, hc]
  | .arrRep e n, τ, h => by
    cases h with
    | arrRep he hd => simp [inferE, inferE_complete P Γ e _ he, hd]
  | .index a i, τ, h => by
    cases h with
    | index ha hi => simp [inferE, inferE_complete P Γ a _ ha, inferE_complete P Γ i _ hi]
  | .len a, τ, h => by
    cases h with
    | len ha hx => simp [inferE, inferE_complete P Γ a _ ha, hx]

theorem checkEs_complete (P : Prog) (Γ : TyEnv) :
    ∀ (es : List Expr) (τs : List Ty), HasTys P Γ es τs → checkEs P Γ es τs = true
  | [], [], _ => rfl
  | e :: es, τ :: τs, h => by
    cases h with
    | cons h1 h2 =>
      simp [checkEs, inferE_complete P Γ e _ h1, checkEs_complete P Γ es _ h2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

end

theorem checkPlace_complete (P : Prog) (Γ : TyEnv) {τ0 : Ty} {idx : List Expr} {τ : Ty}
    (h : PlaceTy P Γ τ0 idx τ) : checkPlace P Γ τ0 idx = some τ := by
  induction h with
  | nil => simp [checkPlace]
  | cons hi _ ih => simp [checkPlace, inferE_complete P Γ _ _ hi, ih]

mutual

theorem checkS_complete (P : Prog) (ρ : Ty) :
    ∀ (s : Stmt) (lp : Bool) (Γ Γ' : TyEnv), StmtTy P ρ lp Γ s Γ' →
      checkS P ρ lp Γ s = some Γ'
  | .letS x m τ e, lp, Γ, Γ', h => by
    cases h with
    | letS he hd => simp [checkS, inferE_complete P Γ e _ he, hd]
  | .assign x idx e, lp, Γ, Γ', h => by
    cases h with
    | assign hx hp he =>
      simp [checkS, hx, checkPlace_complete P Γ hp, inferE_complete P Γ e _ he]
  | .expr e, lp, Γ, Γ', h => by
    cases h with
    | expr he => simp [checkS, inferE_complete P Γ _ _ he]
  | .discard e, lp, Γ, Γ', h => by
    cases h with
    | discard he => simp [checkS, inferE_complete P Γ e _ he]
  | .ifte c s1 s2, lp, Γ, Γ', h => by
    cases h with
    | ifte hc h1 h2 =>
      simp [checkS, inferE_complete P Γ c _ hc, checkSs_complete P ρ s1 lp Γ _ h1,
        checkSs_complete P ρ s2 lp Γ _ h2]
  | .whileS c body, lp, Γ, Γ', h => by
    cases h with
    | whileS hc hb =>
      simp [checkS, inferE_complete P Γ c _ hc, checkSs_complete P ρ body true Γ _ hb]
  | .loopS body, lp, Γ, Γ', h => by
    cases h with
    | loopS hb => simp [checkS, checkSs_complete P ρ body true Γ _ hb]
  | .brk, lp, Γ, Γ', h => by
    cases h; rfl
  | .cont, lp, Γ, Γ', h => by
    cases h; rfl
  | .ret (some e), lp, Γ, Γ', h => by
    cases h with
    | retSome he hu => simp [checkS, inferE_complete P Γ e _ he, hu]
  | .ret none, lp, Γ, Γ', h => by
    cases h with
    | retNone hu => simp [checkS, hu]
  | .block ss, lp, Γ, Γ', h => by
    cases h with
    | block hb => simp [checkS, checkSs_complete P ρ ss lp Γ _ hb]

theorem checkSs_complete (P : Prog) (ρ : Ty) :
    ∀ (ss : List Stmt) (lp : Bool) (Γ Γ' : TyEnv), StmtsTy P ρ lp Γ ss Γ' →
      checkSs P ρ lp Γ ss = some Γ'
  | [], lp, Γ, Γ', h => by
    cases h; rfl
  | s :: ss, lp, Γ, Γ', h => by
    cases h with
    | cons h1 h2 =>
      simp [checkSs, checkS_complete P ρ s lp Γ _ h1, checkSs_complete P ρ ss lp _ Γ' h2]

end

theorem checkFn_complete {P : Prog} {fd : Fn} (h : FnTy P fd) : checkFn P fd = true := by
  obtain ⟨Γ', hb⟩ := h.body_ty
  have hb' := checkSs_complete P fd.ret fd.body false _ Γ' hb
  simp only [checkFn, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨h.params_distinct, h.params_data⟩, h.ret_ok⟩,
    fun c hc => inferE_complete P _ c _ (h.req_bool c hc)⟩, by simp [hb']⟩, ?_⟩
  by_cases hu : fd.ret = .unit
  · exact Or.inl hu
  · exact Or.inr (h.body_dv hu)

theorem checkProg_complete {P : Prog} (h : ProgTy P) : checkProg P = true := by
  obtain ⟨m, hm, hps, hret⟩ := h.main_ok
  simp only [checkProg, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨h.names_distinct, fun fd hfd => checkFn_complete (h.fns_ok fd hfd)⟩, ?_⟩
  simp only [mainOk, hm, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.isEmpty_iff]
  exact ⟨hps, hret⟩

/-- The checker decides well-typedness exactly. -/
theorem checkProg_iff (P : Prog) : checkProg P = true ↔ ProgTy P :=
  ⟨checkProg_sound, checkProg_complete⟩

instance (P : Prog) : Decidable (ProgTy P) := decidable_of_iff _ (checkProg_iff P)

end Oracle

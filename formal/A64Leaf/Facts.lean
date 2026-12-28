import A64Leaf.SymIrExec

set_option autoImplicit false

namespace A64Leaf

abbrev SymArgs := List (Ir.Vid × Ir.Ty × SymExpr)

def factEnv (e : Ir.Env) : SymEnv := ⟨fun v => (e.val v).word, fun _ _ => none, 0#64⟩

def FactsHold (fs : List SymCond) (e : Ir.Env) : Prop := ∀ φ ∈ fs, evalSymCond (factEnv e) φ = true

namespace Facts

def two {α β γ : Type} (f : α → β → γ) : Option α → Option β → Option γ
  | some a, some b => some (f a b)
  | _, _ => none

theorem two_some {α β γ : Type} {f : α → β → γ} {a : Option α} {b : Option β} {c : γ} (h : two f a b = some c) :
    ∃ x y, a = some x ∧ b = some y ∧ f x y = c := by
  cases a with
  | none => cases h
  | some x =>
    cases b with
    | none => cases h
    | some y => exact ⟨x, y, rfl, rfl, Option.some.inj h⟩

mutual

def overX (args : SymArgs) : SymExpr → Option SymExpr
  | .const v => some (.const v)
  | .var id => (args.find? (fun p => p.1 == id)).map (fun p => p.2.2)
  | .bin op wd a b => two (.bin op wd) (overX args a) (overX args b)
  | .un op wd a => (overX args a).map (.un op wd)
  | .extr wd a b lsb => two (fun a b => .extr wd a b lsb) (overX args a) (overX args b)
  | .ite c t f => two (fun c p => .ite c p.1 p.2) (overC args c) (two Prod.mk (overX args t) (overX args f))
  | .load _ _ _ _ _ => none

def overC (args : SymArgs) : SymCond → Option SymCond
  | .tt => some .tt
  | .ff => some .ff
  | .cmp op wd a b => two (.cmp op wd) (overX args a) (overX args b)
  | .addOv wd a b => two (.addOv wd) (overX args a) (overX args b)
  | .subOv wd a b => two (.subOv wd) (overX args a) (overX args b)
  | .addCarry wd a b => two (.addCarry wd) (overX args a) (overX args b)
  | .subNoBorrow wd a b => two (.subNoBorrow wd) (overX args a) (overX args b)
  | .mulOv s bits a b => two (.mulOv s bits) (overX args a) (overX args b)
  | .bit wd e idx => (overX args e).map (fun e => .bit wd e idx)
  | .not c => (overC args c).map .not
  | .and a b => two .and (overC args a) (overC args b)
  | .or a b => two .or (overC args a) (overC args b)

end

theorem valRep_word {T : Ir.Types} {t : Ir.Ty} {v : Ir.Val} {w : BitVec 64} (h : ValRep T t v w) : v.word = w := by
  unfold ValRep at h
  split at h
  · exact h.2.symm
  · rename_i b _
    rw [h]
    cases b <;> rfl
  · exact h.2.2.symm
  · exact h.2.symm
  · exact h.2.symm
  · exact h.elim

theorem val_of_get {e : Ir.Env} {id : Ir.Vid} {v : Ir.Val} (h : e[id]? = some v) : e.val id = v := by
  unfold Ir.Env.val
  simp [Std.TreeMap.getD_eq_getD_getElem?, h]

mutual

theorem overX_ok {T : Ir.Types} {ρ : SymEnv} {e : Ir.Env} {args : SymArgs} (h : IrEnvFindRel T ρ e args) :
    ∀ (x y : SymExpr), overX args x = some y → evalSymExpr ρ y = evalSymExpr (factEnv e) x
  | .const v, y, hy => by
    simp only [overX, Option.some.injEq] at hy
    subst hy; rfl
  | .var id, y, hy => by
    simp only [overX, Option.map_eq_some_iff] at hy
    obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨v, hv, hr⟩ := h id p hp
    change _ = (e.val id).word
    rw [val_of_get hv, valRep_word hr]
  | .bin op wd a b, y, hy => by
    simp only [overX] at hy
    obtain ⟨a', b', ha, hb, rfl⟩ := two_some hy
    simp only [evalSymExpr, overX_ok h a a' ha, overX_ok h b b' hb]
  | .un op wd a, y, hy => by
    simp only [overX, Option.map_eq_some_iff] at hy
    obtain ⟨a', ha, rfl⟩ := hy
    simp only [evalSymExpr, overX_ok h a a' ha]
  | .extr wd a b lsb, y, hy => by
    simp only [overX] at hy
    obtain ⟨a', b', ha, hb, rfl⟩ := two_some hy
    simp only [evalSymExpr, overX_ok h a a' ha, overX_ok h b b' hb]
  | .ite c t f, y, hy => by
    simp only [overX] at hy
    obtain ⟨c', p, hc, hp, rfl⟩ := two_some hy
    obtain ⟨t', f', ht, hf, rfl⟩ := two_some hp
    simp only [evalSymExpr, overC_ok h c c' hc, overX_ok h t t' ht, overX_ok h f f' hf]
  | .load _ _ _ _ _, y, hy => by simp only [overX] at hy; cases hy

theorem overC_ok {T : Ir.Types} {ρ : SymEnv} {e : Ir.Env} {args : SymArgs} (h : IrEnvFindRel T ρ e args) :
    ∀ (c d : SymCond), overC args c = some d → evalSymCond ρ d = evalSymCond (factEnv e) c
  | .tt, d, hd => by
    simp only [overC, Option.some.injEq] at hd
    subst hd; rfl
  | .ff, d, hd => by
    simp only [overC, Option.some.injEq] at hd
    subst hd; rfl
  | .cmp op wd a b, d, hd => by
    simp only [overC] at hd
    obtain ⟨a', b', ha, hb, rfl⟩ := two_some hd
    simp only [evalSymCond, overX_ok h a a' ha, overX_ok h b b' hb]
  | .addOv wd a b, d, hd => by
    simp only [overC] at hd
    obtain ⟨a', b', ha, hb, rfl⟩ := two_some hd
    simp only [evalSymCond, overX_ok h a a' ha, overX_ok h b b' hb]
  | .subOv wd a b, d, hd => by
    simp only [overC] at hd
    obtain ⟨a', b', ha, hb, rfl⟩ := two_some hd
    simp only [evalSymCond, overX_ok h a a' ha, overX_ok h b b' hb]
  | .addCarry wd a b, d, hd => by
    simp only [overC] at hd
    obtain ⟨a', b', ha, hb, rfl⟩ := two_some hd
    simp only [evalSymCond, overX_ok h a a' ha, overX_ok h b b' hb]
  | .subNoBorrow wd a b, d, hd => by
    simp only [overC] at hd
    obtain ⟨a', b', ha, hb, rfl⟩ := two_some hd
    simp only [evalSymCond, overX_ok h a a' ha, overX_ok h b b' hb]
  | .mulOv s bits a b, d, hd => by
    simp only [overC] at hd
    obtain ⟨a', b', ha, hb, rfl⟩ := two_some hd
    simp only [evalSymCond, overX_ok h a a' ha, overX_ok h b b' hb]
  | .bit wd x idx, d, hd => by
    simp only [overC, Option.map_eq_some_iff] at hd
    obtain ⟨x', hx, rfl⟩ := hd
    cases wd <;> simp only [evalSymCond, overX_ok h x x' hx]
  | .not c, d, hd => by
    simp only [overC, Option.map_eq_some_iff] at hd
    obtain ⟨c', hc, rfl⟩ := hd
    simp only [evalSymCond, overC_ok h c c' hc]
  | .and a b, d, hd => by
    simp only [overC] at hd
    obtain ⟨a', b', ha, hb, rfl⟩ := two_some hd
    simp only [evalSymCond, overC_ok h a a' ha, overC_ok h b b' hb]
  | .or a b, d, hd => by
    simp only [overC] at hd
    obtain ⟨a', b', ha, hb, rfl⟩ := two_some hd
    simp only [evalSymCond, overC_ok h a a' ha, overC_ok h b b' hb]

end

def startPath (env : SymArgs) (fs : List SymCond) : SymCond :=
  fs.foldr (fun φ acc => match overC env φ with | some ψ => simpAnd ψ acc | none => acc) .tt

theorem startPath_ok {T : Ir.Types} {ρ : SymEnv} {e : Ir.Env} {env : SymArgs} (h : IrEnvFindRel T ρ e env) :
    ∀ {fs : List SymCond}, FactsHold fs e → evalSymCond ρ (startPath env fs) = true
  | [], _ => rfl
  | φ :: fs, hf => by
    have ih := startPath_ok h (fs := fs) (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    unfold startPath at ih ⊢
    rw [List.foldr_cons]
    split
    · rename_i ψ hψ
      rw [eval_simpAnd, ih, overC_ok h φ ψ hψ, hf φ List.mem_cons_self]; rfl
    · exact ih

def orArg (args : SymArgs) (x : SymExpr) (r : Option SymExpr) : Option SymExpr :=
  match args.find? (fun p => p.2.2 == x) with
  | some p => some (.var p.1)
  | none => r

mutual

def backX (args : SymArgs) : SymExpr → Option SymExpr
  | .const v => some (.const v)
  | .var id => orArg args (.var id) none
  | .bin op wd a b => orArg args (.bin op wd a b) (two (.bin op wd) (backX args a) (backX args b))
  | .un op wd a => orArg args (.un op wd a) ((backX args a).map (.un op wd))
  | .extr wd a b lsb => orArg args (.extr wd a b lsb) none
  | .ite c t f => orArg args (.ite c t f)
      (two (fun c p => .ite c p.1 p.2) (backC args c) (two Prod.mk (backX args t) (backX args f)))
  | .load id mw s wd a => orArg args (.load id mw s wd a) none

def backC (args : SymArgs) : SymCond → Option SymCond
  | .cmp op wd a b => two (.cmp op wd) (backX args a) (backX args b)
  | .addOv wd a b => two (.addOv wd) (backX args a) (backX args b)
  | .subOv wd a b => two (.subOv wd) (backX args a) (backX args b)
  | .addCarry wd a b => two (.addCarry wd) (backX args a) (backX args b)
  | .subNoBorrow wd a b => two (.subNoBorrow wd) (backX args a) (backX args b)
  | .not c => (backC args c).map .not
  | .and a b => two .and (backC args a) (backC args b)
  | .or a b => two .or (backC args a) (backC args b)
  | _ => none

end

structure Edge where
  src : Ir.Bid
  dst : Ir.Bid
  args : SymArgs
  cond : SymCond
  ci : List (Nat × Bool × Nat)

def nonNegOf (T : Ir.Types) (p : Ir.Vid × Ir.Ty) : Option Nat :=
  match T.key p.2 with
  | .int false bw => if bw.bits < 64 then some p.1 else none
  | .bool | .char => some p.1
  | _ => none

def canonOf (T : Ir.Types) (p : Ir.Vid × Ir.Ty) : Option (Nat × Bool × Nat) :=
  match T.key p.2 with
  | .int s bw => if bw.bits < 64 then some (p.1, s, bw.bits) else none
  | .bool => some (p.1, false, 1)
  | .char => some (p.1, false, 32)
  | _ => none

def edgesOf (M : Ir.Module) (f : Ir.FnId) (blocks : Array Ir.Block) (i : Ir.Bid) : List Edge :=
  match blocks[i]? with
  | none => []
  | some b =>
    let T := M.tab.types
    match runIrInsts M f i blocks (b.params.filterMap (nonNegOf T)) b.insts.toList 0
        (b.params.map fun p => (p.1, p.2, .var p.1)) .tt [] [] 0 with
    | .error _ => []
    | .ok outs => outs.filterMap fun o =>
      match o.end_ with
      | .jump t args => some ⟨i, t, args, o.cond, b.params.filterMap (canonOf T)⟩
      | _ => none

abbrev Table := Array (List SymCond)

def Table.at (t : Table) (i : Ir.Bid) : List SymCond := t.getD i []

def isFact : SymCond → Bool
  | .tt | .ff => false
  | .cmp _ _ (.const _) (.const _) => false
  | _ => true

abbrev Weaker := List (Nat × Bool × Nat) → List SymCond → SymCond → List SymCond

def carried (weaker : Weaker) (e : Edge) (ls : List SymCond) (l : SymCond) : List SymCond :=
  match backC e.args l with
  | some φ => [φ]
  | none => (weaker e.ci ls l).filterMap (backC e.args)

def guess (split : SymCond → List SymCond) (weaker : Weaker) (t : Table) (e : Edge) : Table :=
  let ls := split e.cond ++ t.at e.src
  t.setIfInBounds e.dst (((t.at e.dst ++ (ls.flatMap (carried weaker e ls)).filter isFact).eraseDups).take 24)

def keeps (apart : List (Nat × Bool × Nat) → SymCond → SymCond → Bool) (e : Edge) (path : SymCond) (φ : SymCond) : Bool :=
  match overC e.args φ with
  | some ψ => apart e.ci path (simpNot ψ)
  | none => false

def sift (apart : List (Nat × Bool × Nat) → SymCond → SymCond → Bool) (t : Table) (e : Edge) : Table :=
  if (t.at e.dst).isEmpty then t
  else
    let path := (t.at e.src).foldr simpAnd e.cond
    t.setIfInBounds e.dst ((t.at e.dst).filter (keeps apart e path))

def total (t : Table) : Nat := t.toList.foldl (fun n l => n + l.length) 0

def settle (step : Table → Table) : Nat → Table → Table
  | 0, _ => #[]
  | n + 1, t =>
    let t' := step t
    if total t' == total t then t' else settle step n t'

def infer (split : SymCond → List SymCond) (weaker : Weaker) (apart : List (Nat × Bool × Nat) → SymCond → SymCond → Bool)
    (M : Ir.Module) (f : Ir.FnId) (blocks : Array Ir.Block) : Table :=
  let edges := (List.range blocks.size).flatMap (edgesOf M f blocks)
  let seen := (List.range 4).foldl (fun t _ => edges.foldl (guess split weaker) t) (Array.replicate blocks.size [])
  settle (fun t => edges.foldl (sift apart) t) 64 (seen.setIfInBounds 0 [])

end Facts

end A64Leaf

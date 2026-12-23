import Boundary.Wrapper

open Model

namespace Boundary

section Guard

open Checked

inductive Side where
  | arg (i : Nat)
  | result
  | const (c : Nat)
deriving DecidableEq, Repr

inductive Cmp where
  | lt | le | gt | ge | eq | ne
deriving DecidableEq, Repr

def Side.opnd (k : Nat) : Side → Opnd
  | .arg i => .val i
  | .result => .val k
  | .const c => .const c

def Side.value (fn : Checked.Fn) (ys : List Val) (v : Option Val) : Side → Option Val
  | .arg i => ys[i]?
  | .result => v
  | .const c => evalO fn (fun _ => none) (.const c)

def Side.Within (k : Nat) : Side → Prop
  | .arg i => i < k
  | _ => True

instance (k : Nat) (s : Side) : Decidable (s.Within k) := by cases s <;> unfold Side.Within <;> infer_instance

def Cmp.op : Cmp → Checked.Op
  | .lt => .lt
  | .le => .le
  | .gt => .gt
  | .ge => .ge
  | .eq => .eq
  | .ne => .ne

def Cmp.holds : Cmp → Int → Int → Prop
  | .lt, a, b => a < b
  | .le, a, b => a ≤ b
  | .gt, a, b => a > b
  | .ge, a, b => a ≥ b
  | .eq, a, b => a = b
  | .ne, a, b => a ≠ b

instance (c : Cmp) (a b : Int) : Decidable (c.holds a b) := by cases c <;> unfold Cmp.holds <;> infer_instance

structure Test where
  cmp : Cmp
  left : Side
  right : Side
deriving DecidableEq, Repr

def Test.clause (k d : Nat) (t : Test) : Clause := ⟨[⟨t.cmp.op, [t.left.opnd k, t.right.opnd k], some d, none⟩], d⟩

def Test.Holds (fn : Checked.Fn) (t : Test) (ys : List Val) (v : Option Val) : Prop :=
  ∀ a b, t.left.value fn ys v = some (.int a) → t.right.value fn ys v = some (.int b) → t.cmp.holds a b

theorem side_value {fn : Checked.Fn} {σ : Env} {k : Nat} {ys : List Val} {r : Val} {s : Side} {z : Int} {x : Val}
    (hh : Holding σ k ys r) (hs : s.Within k) (hv : s.value fn (ys.map seen) (some (seen r)) = some (.int z))
    (hx : evalO fn σ (s.opnd k) = some x) : x = .int z := by
  cases s with
  | arg i =>
    have h1 : σ i = some x := hx
    rw [hh.args i hs] at h1
    simp only [Side.value, List.getElem?_map, h1, Option.map_some, Option.some.injEq] at hv
    exact seen_int hv
  | result =>
    have h1 : σ k = some x := hx
    rw [hh.answer] at h1; cases h1
    simp only [Side.value, Option.some.injEq] at hv
    exact seen_int hv
  | const c =>
    have h1 : evalO fn (fun _ => none) (.const c) = some x := hx
    simp only [Side.value, h1, Option.some.injEq] at hv
    exact hv

theorem cmp_sem {M : Module} {fn : Checked.Fn} {I : Inst} {c : Cmp} {a b : Int} (h : I.op = c.op) :
    instSem M fn I [.int a, .int b] = .val (.bool (decide (c.holds a b))) := by
  cases c <;> simp [instSem, h, Cmp.op, Cmp.holds]

theorem ran_one {P : Prog} {C : CallRel} {I : Inst} {σ σ' : Env} (h : Ran P C [I] σ σ') :
    ∃ xs b i, evalArgs P.fn σ I.args = some xs ∧ IStep P C b i σ I xs (.run b (i + 1) σ') := by
  generalize hL : [I] = L at h
  cases h with
  | nil => cases hL
  | snoc h1 h2 h3 =>
    rename_i L' I' xs b i σ₁
    have h4 : [] ++ [I] = L' ++ [I'] := hL
    obtain ⟨h5, h6⟩ := List.append_inj' h4 rfl
    cases h6; subst h5
    generalize hN : ([] : List Inst) = N at h1
    cases h1 with
    | nil => exact ⟨xs, b, i, h2, h3⟩
    | snoc => exact absurd hN.symm (by simp)

theorem test_proves {P : Prog} {C : CallRel} {k d : Nat} (t : Test) (hl : t.left.Within k) (hr : t.right.Within k) :
    (t.clause k d).Proves P C k (t.Holds P.fn) := by
  intro σ σ' ys r hh hran hflag a b ha hb
  obtain ⟨xs, bl, i, hx, hi⟩ := ran_one hran
  have hx' : ∃ x y, evalO P.fn σ (t.left.opnd k) = some x ∧ evalO P.fn σ (t.right.opnd k) = some y ∧ xs = [x, y] := by
    simp only [evalArgs, List.mapM_cons, List.mapM_nil] at hx
    cases h1 : evalO P.fn σ (t.left.opnd k) with
    | none => simp [h1] at hx
    | some x =>
      cases h2 : evalO P.fn σ (t.right.opnd k) with
      | none => simp [h1, h2] at hx
      | some y => exact ⟨x, y, rfl, rfl, by simpa [h1, h2] using hx.symm⟩
  obtain ⟨x, y, h1, h2, rfl⟩ := hx'
  rw [side_value hh hl ha h1, side_value hh hr hb h2] at hi
  have hs := cmp_sem (M := P.M) (fn := P.fn) (I := ⟨t.cmp.op, [t.left.opnd k, t.right.opnd k], some d, none⟩)
    (c := t.cmp) (a := a) (b := b) rfl
  generalize hsr : St.run bl (i + 1) σ' = s at hi
  cases hi with
  | val hv hre _ =>
    rw [hs] at hv; cases hv; cases hre; cases hsr
    have : upd σ d (some (.bool (decide (t.cmp.holds a b)))) d = some (.bool true) := hflag
    rw [upd_same] at this
    simpa using this
  | unit _ hre => cases hre
  | trap => cases hsr
  | anyVal hv => rw [hs] at hv; cases hv
  | anyUnit _ hre => cases hre
  | anyTrap => cases hsr
  | callVal hv => rw [hs] at hv; cases hv
  | callUnit _ _ hre => cases hre
  | callTrap => cases hsr

def askClause (t k d : Nat) : Clause := ⟨[⟨.call, .func t :: (List.range (k + 1)).map .val, some d, none⟩], d⟩

theorem range_eval {fn : Checked.Fn} {σ : Env} {zs : List Val} (h : ∀ i, i < zs.length → σ i = zs[i]?) :
    evalArgs fn σ ((List.range zs.length).map .val) = some zs := by
  suffices hg : ∀ (xs : List Val) (a : Nat), (∀ i, i < xs.length → σ (a + i) = xs[i]?) →
      evalArgs fn σ ((List.range' a xs.length).map .val) = some xs by
    have := hg zs 0 (fun i hi => by rw [Nat.zero_add]; exact h i hi)
    rwa [← List.range_eq_range'] at this
  intro xs
  induction xs with
  | nil => intro a _; rfl
  | cons x xs ih =>
    intro a h
    have h0 : σ a = some x := h 0 (Nat.zero_lt_succ _)
    have h1 := ih (a + 1) (fun i hi => by
      have := h (i + 1) (Nat.succ_lt_succ hi)
      rw [show a + 1 + i = a + (i + 1) by omega, this]; rfl)
    unfold evalArgs at h1 ⊢
    simp only [List.length_cons, List.range'_succ, List.map_cons, List.mapM_cons, h1]
    simp [evalO, h0]

theorem ask_proves {M : Module} {X : Nat → Pact} {P : Prog} {t k d : Nat} {gf : Checked.Fn}
    {E : List Val → Option Val → Prop} (hM : P.M = M) (hg : M.fns[t]? = some gf) (hk : gf.known.contractFailed = false)
    (hE : ∀ ys r, (X t).post (ys ++ [r]) (some (.bool true)) → E ys (some r)) :
    (askClause t k d).Proves P (Keeps X) k E := by
  intro σ σ' ys r hh hran hflag
  obtain ⟨xs, bl, i, hx, hi⟩ := ran_one hran
  have hcount := hh.count
  have hall : evalArgs P.fn σ ((List.range (k + 1)).map .val) = some (ys ++ [r]) := by
    have := range_eval (fn := P.fn) (σ := σ) (zs := ys ++ [r]) (fun i hi => by
      simp only [List.length_append, List.length_cons, List.length_nil, hcount] at hi
      by_cases h : i < k
      · rw [hh.args i h, List.getElem?_append_left (by omega)]
      · have : i = k := by omega
        subst this
        rw [hh.answer, List.getElem?_append_right (by omega), hcount, Nat.sub_self]; rfl)
    simpa [hcount] using this
  have hxs : xs = .fn t :: (ys ++ [r]) := by
    unfold evalArgs at hx hall
    simp only [List.mapM_cons, evalO, hall] at hx
    simpa using hx.symm
  subst hxs
  have hs : instSem P.M P.fn ⟨.call, .func t :: (List.range (k + 1)).map .val, some d, none⟩ (.fn t :: (ys ++ [r])) =
      .call t (ys ++ [r]) := by simp [instSem, hM, hg, hk]
  generalize hsr : St.run bl (i + 1) σ' = s at hi
  cases hi with
  | val hv => rw [hs] at hv; cases hv
  | unit _ hre => cases hre
  | trap => cases hsr
  | anyVal hv => rw [hs] at hv; cases hv
  | anyUnit _ hre => cases hre
  | anyTrap => cases hsr
  | callVal hv hc hre _ =>
    rw [hs] at hv; cases hv; cases hre; cases hsr
    rename_i x _
    have hx : x = .bool true := by
      have : upd σ d (some x) d = some (.bool true) := hflag
      rw [upd_same] at this
      exact Option.some.inj this
    subst hx
    refine hE _ _ ?_
    have : (X t).post ((ys ++ [r]).map seen) (some (.bool true)) := hc
    simpa using this
  | callUnit _ _ hre => cases hre
  | callTrap => cases hsr

theorem wrapper_fn_ok {M : Module} {X : Nat → Pact} {w g fail k : Nat} {P : Prog} {cs : List Clause}
    {E : Clause → List Val → Option Val → Prop} (hb : P.bs = wrapBlocks g fail k cs) (hl : ∀ c ∈ cs, c.Local k)
    (hm : ∀ c ∈ cs, c.Proves P (Keeps X) k (E c)) (hE : ∀ ys r, (∀ c ∈ cs, E c ys (some r)) → (X w).post ys (some r)) :
    FnOk M X {} w P where
  checks := fun _ _ _ _ hq => by cases hq
  jumps := fun _ _ _ _ hp => by cases hp
  calls := fun _ _ _ _ hq => by cases hq
  entryChecks := fun _ _ _ _ _ hq => by cases hq
  entryJumps := fun _ _ _ _ _ hp => by cases hp
  entryCalls := fun _ _ _ _ _ hq => by cases hq
  post := fun args σ₀ v hi hr => by
    obtain ⟨r, rfl, h⟩ := wrapper_post hb hl hm hi hr.reach
    exact hE _ _ h

def guardFn (M : Module) (fail : Nat) (fn : Checked.Fn) (cs : List Clause) (locals : List Nat)
    (consts : List Checked.Const) : Checked.Fn :=
  { fn with
    valTy := fn.params ++ fn.ret.toList ++ locals
    consts := consts
    body := some (wrapBlocks M.fns.length fail fn.params.length cs) }

def guardImport (M : Module) (w fail : Nat) (fn : Checked.Fn) (cs : List Clause) (locals : List Nat)
    (consts : List Checked.Const) : Module :=
  { M with fns := M.fns.set w (guardFn M fail fn cs locals consts) ++ [fn] }

def guardProg (M : Module) (w fail : Nat) (fn : Checked.Fn) (cs : List Clause) (locals : List Nat)
    (consts : List Checked.Const) : Prog :=
  ⟨guardImport M w fail fn cs locals consts, guardFn M fail fn cs locals consts,
    wrapBlocks M.fns.length fail fn.params.length cs⟩

theorem guard_prog {M : Module} {w fail : Nat} {fn : Checked.Fn} {cs : List Clause} {locals : List Nat}
    {consts : List Checked.Const} (hw : w < M.fns.length) :
    progAt (guardImport M w fail fn cs locals consts) w = some (guardProg M w fail fn cs locals consts) := by
  have h : (guardImport M w fail fn cs locals consts).fns[w]? = some (guardFn M fail fn cs locals consts) := by
    simp [guardImport, List.getElem?_append_left, hw]
  unfold progAt
  rw [h]; rfl

theorem progAt_none {M : Module} {h : Nat} : progAt M h = none ↔ (M.fns[h]?).bind (·.body) = none := by
  unfold progAt
  cases M.fns[h]? with
  | none => simp
  | some fn => simp

theorem guarded_import_keeps {M : Module} {w fail : Nat} {fn : Checked.Fn} {cs : List Clause} {locals : List Nat}
    {consts : List Checked.Const} {X : Nat → Pact} {F : Foreign} (hw : w < M.fns.length)
    (hX : ∀ a v, (X M.fns.length).post a v)
    (others : ∀ h ys v, h ≠ w → h ≠ M.fns.length → progAt M h = none → F h ys (.ret v) →
      (X h).post (ys.map seen) (v.map seen)) :
    ForeignKeeps (guardImport M w fail fn cs locals consts) X F := by
  intro h ys v hn hF
  by_cases h1 : h = M.fns.length
  · subst h1; exact hX _ _
  · by_cases h2 : h = w
    · subst h2
      rw [guard_prog hw] at hn; cases hn
    · refine others h ys v h2 h1 ?_ hF
      by_cases h3 : h < M.fns.length
      · rw [progAt_none] at hn ⊢
        have : (guardImport M w fail fn cs locals consts).fns[h]? = M.fns[h]? := by
          unfold guardImport
          rw [List.getElem?_append_left (by simpa using h3), List.getElem?_set_ne (Ne.symm h2)]
        rwa [this] at hn
      · simp [progAt, List.getElem?_eq_none (Nat.le_of_not_lt h3)]

end Guard

end Boundary

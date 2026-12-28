import A64Safe.Final

set_option autoImplicit false

namespace A64Safe

open A64 A64Run

def questAt (u : Fn) (a : Asm) (h : Nat) : Q := match Fn.told u h with
  | .ok p => read a u.size 0 p
  | .error _ => .ret (.lit 0)

def raiseAt (c : Cfg) (h : Nat) (q : Q) : Option Q :=
  if c.cells = [] then some q else
    if (c.cellsAt h).all fun q => decide (q.1 + 8 ≤ 2 ^ 64) then
      raise c (c.base h) (c.cellsAt h).length (seats (c.cellsAt h) (c.base h)) (c.base h) q
    else none

def partOk (u : Fn) (ps : List Prog) (c : Cfg) (a : Asm) (h : Nat) : Bool :=
  let q := questAt u a h
  decide (q.strip = A64Run.body ps h) && (match raiseAt c h q with | some q => headOk c h (split c q) | none => false)

def PartAt (u : Fn) (ps : List Prog) (c : Cfg) (a : Asm) (h : Nat) : Prop := partOk u ps c a h = true

def restOk (u : Fn) (ps : List Prog) (c : Cfg) (pre : Ask) : Bool :=
  decide (ps.length = u.heads.length) && (decide (c.cells = [] ∨ c.cellsAt 0 = []) && (decide (0 < c.ps.length) &&
    ((match c.ps[0]?, c.invs[0]? with
      | some ws, some I => free ws I.bs pre.rs && I.fs.all (fun f => pre.fs.contains f && rankBelow ws.length [(f.w, f.l)]) && decide (I.z = 0 ∧ I.up = [])
      | _, _ => false) && decide (c.ps = widths u c))))

theorem raiseFrom_of {c : Cfg} (f : Nat → Q) (hc : c.cells ≠ []) : ∀ (qs : List Q) (b : Nat), (∀ i q, qs[i]? = some q → raiseAt c (b + i) q = some (f (b + i))) →
    raiseFrom c b qs = some ((List.range qs.length).map fun i => f (b + i))
  | [], _, _ => rfl
  | q :: qs, b, h => by
    have h1 := h 0 q rfl
    unfold raiseAt at h1
    rw [ite_eq_right hc] at h1
    split at h1
    · rename_i h2
      have h3 := raiseFrom_of f hc qs (b + 1) fun i p hp => by
        have h4 := h (i + 1) p hp
        rwa [show b + (i + 1) = b + 1 + i by omega] at h4
      unfold raiseFrom
      rw [Nat.add_zero] at h1 h2
      rw [ite_eq_left h2, h1, h3, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg (fun l => some (f b :: l)) (List.map_congr_left fun i _ => ?_)
      exact congrArg f (by show b + 1 + i = b + (i + 1); omega)
    · cases h1

theorem body_map {n h : Nat} (f : Nat → Q) (hh : h < n) : body ((List.range n).map f) h = f h := by
  unfold body
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hh]
  rfl

theorem quests_eq (u : Fn) (ps : List Prog) (a : Asm) : quests u ps a = (List.range u.heads.length).map (questAt u a) := rfl

theorem certified_of {u : Fn} {ps : List Prog} {c : Cfg} {a : Asm} {pre : Ask} (h0 : restOk u ps c pre = true)
    (hs : AllIn (PartAt u ps c a) (List.range u.heads.length)) : certified u ps c a pre = true := by
  obtain ⟨h1, h0⟩ := Bool.and_eq_true_iff.1 h0
  obtain ⟨h2, h0⟩ := Bool.and_eq_true_iff.1 h0
  obtain ⟨h3, h0⟩ := Bool.and_eq_true_iff.1 h0
  obtain ⟨h4, h5⟩ := Bool.and_eq_true_iff.1 h0
  have h1 := of_decide_eq_true h1
  have h2 := of_decide_eq_true h2
  have hn : c.ps.length = u.heads.length := by
    rw [of_decide_eq_true h5]
    unfold widths
    split
    · rw [List.length_map]
    · rw [List.length_map, List.length_zipIdx]
  have part : ∀ h, h < u.heads.length → (questAt u a h).strip = A64Run.body ps h ∧
      ∃ q, raiseAt c h (questAt u a h) = some q ∧ headOk c h (split c q) = true := by
    intro h hh
    obtain ⟨g1, g2⟩ := Bool.and_eq_true_iff.1 (hs.use (List.mem_range.2 hh))
    refine ⟨of_decide_eq_true g1, ?_⟩
    split at g2
    · rename_i q hq; exact ⟨q, hq, g2⟩
    · cases g2
  have hstrip : (quests u ps a).map Q.strip = ps := by
    rw [quests_eq]
    refine List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range, h1]) fun i i1 i2 => ?_
    have hi : i < u.heads.length := h1 ▸ i2
    have g := (part i hi).1
    unfold A64Run.body at g
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i2] at g
    rw [List.getElem_map, List.getElem_map, List.getElem_range]
    exact g
  let f : Nat → Q := fun h => (raiseAt c h (questAt u a h)).getD (.ret (.lit 0))
  have hf : ∀ h, h < u.heads.length → raiseAt c h (questAt u a h) = some (f h) := by
    intro h hh
    obtain ⟨q, hq, _⟩ := (part h hh).2
    show _ = some ((raiseAt c h (questAt u a h)).getD _)
    rw [hq]
    rfl
  have hr : raised c (quests u ps a) = some ((List.range u.heads.length).map f) := by
    have hq : ∀ i q, (quests u ps a)[i]? = some q → i < u.heads.length ∧ q = questAt u a i := by
      intro i q h
      have hl := (List.getElem?_eq_some_iff.1 h).1
      rw [quests_eq] at hl h
      rw [List.length_map, List.length_range] at hl
      rw [List.getElem?_map, List.getElem?_range hl] at h
      exact ⟨hl, (Option.some.inj h).symm⟩
    unfold raised
    by_cases hc : c.cells = []
    · rw [ite_eq_left hc]
      rw [quests_eq]
      refine congrArg some (List.map_congr_left fun i hi => ?_)
      have g := hf i (List.mem_range.1 hi)
      unfold raiseAt at g
      rw [ite_eq_left hc] at g
      exact Option.some.inj g
    · rw [ite_eq_right hc, ite_eq_left (h2.resolve_left hc), raiseFrom_of f hc (quests u ps a) 0 fun i q h => by
        obtain ⟨h6, h7⟩ := hq i q h
        rw [Nat.zero_add, h7]
        exact hf i h6]
      have hl : (quests u ps a).length = u.heads.length := by rw [quests_eq, List.length_map, List.length_range]
      rw [hl]
      exact congrArg some (List.map_congr_left fun i _ => congrArg f (Nat.zero_add i))
  unfold certified
  dsimp only
  rw [hr, decide_eq_true hstrip, Bool.true_and, h5, Bool.and_true]
  show passes c _ pre = true
  unfold passes
  rw [h3, Bool.true_and]
  refine Bool.and_eq_true_iff.2 ⟨List.all_eq_true.2 fun h hh => ?_, h4⟩
  have hh := hn ▸ List.mem_range.1 hh
  rw [body_map f hh]
  obtain ⟨q, h6, h7⟩ := (part h hh).2
  have h8 := (hf h hh).symm.trans h6
  rw [Option.some.inj h8]
  exact h7

end A64Safe

open Lean Meta Elab Tactic in
@[tactic A64Run.tacticKernel_rfl] def A64Safe.certifiedParts : Tactic := fun _ => do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, e, y) := t.eq? | throwUnsupportedSyntax
  unless y.isConstOf ``Bool.true && e.isAppOfArity ``A64Safe.certified 5 do throwUnsupportedSyntax
  if e.hasFVar || e.hasMVar then throwUnsupportedSyntax
  let #[u, ps, c, a, pre] := e.getAppArgs | throwUnsupportedSyntax
  let mut l ← ofExceptKernelException (Kernel.whnf (← getEnv) {} (mkApp (mkConst ``A64Run.Fn.heads) u))
  let mut n := 0
  while l.isAppOfArity ``List.cons 3 do
    n := n + 1
    l ← ofExceptKernelException (Kernel.whnf (← getEnv) {} l.appArg!)
  if n < 4 then throwUnsupportedSyntax
  let yes := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
  let is (b : Expr) : Expr := mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) b (mkConst ``Bool.true)
  let P := mkAppN (mkConst ``A64Safe.PartAt) #[u, ps, c, a]
  let nat := mkConst ``Nat
  let mut rest := mkApp (mkConst ``List.nil [.zero]) nat
  let mut all := mkConst ``True.intro
  for i in [0:n] do
    let h := mkRawNatLit (n - 1 - i)
    let one ← mkAuxLemma [] (mkApp P h) yes
    all := mkApp4 (mkConst ``And.intro) (mkApp P h) (mkApp2 (mkConst ``A64Run.AllIn) P rest) (mkConst one) all
    rest := mkApp3 (mkConst ``List.cons [.zero]) nat h rest
  let r ← mkAuxLemma [] (is (mkAppN (mkConst ``A64Safe.restOk) #[u, ps, c, pre])) yes
  g.assign (mkAppN (mkConst ``A64Safe.certified_of) #[u, ps, c, a, pre, mkConst r, all])
  replaceMainGoal []

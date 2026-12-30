import Lean
import A64Safe.HeapCut

set_option autoImplicit false

namespace A64Safe.HeapTac

theorem xor_low {w : Nat} (x m : BitVec w) (h : m.toNat + 1 = 2 ^ (m.toNat + 1).log2) :
    (x ^^^ m).toNat = if x.toNat ≤ m.toNat then m.toNat - x.toNat else x.toNat ^^^ m.toNat := by
  rw [BitVec.toNat_xor]
  split
  · next hx =>
    generalize (m.toNat + 1).log2 = k at h
    have hm : m.toNat = 2 ^ k - 1 := by omega
    have hx' : x.toNat < 2 ^ k := by omega
    have hr : m.toNat - x.toNat = 2 ^ k - (x.toNat + 1) := by omega
    rw [hr, hm]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_succ hx']
    by_cases hi : i < k
    · simp only [hi, decide_true, Bool.true_and, Bool.xor_true]
    · have : x.toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx' (Nat.pow_le_pow_right (by decide) (by omega)))
      simp only [hi, decide_false, Bool.false_and, this, Bool.xor_false]
  · rfl

theorem xor_cut {w : Nat} (x m : BitVec w) (h : Nat.beq (m.toNat + 1) (2 ^ (m.toNat + 1).log2) = true) :
    ∃ r : BitVec w, x ^^^ m = r ∧ (x.toNat ≤ m.toNat → r.toNat = m.toNat - x.toNat) :=
  ⟨_, rfl, fun hx => by rw [xor_low x m (Nat.eq_of_beq_eq_true h), ite_eq_left hx]⟩

theorem rem_lt {w : Nat} (x y : BitVec w) : ∃ r : BitVec w, x - x / y * y = r ∧ (0 < y.toNat → r.toNat < y.toNat) ∧ r.toNat ≤ x.toNat := by
  refine ⟨_, rfl, ?_⟩
  have h : x - x / y * y = x % y := by
    have h1 : (x / y * y).toNat = x.toNat / y.toNat * y.toNat := by
      rw [BitVec.toNat_mul, BitVec.toNat_udiv]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) x.isLt)
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1]; exact Nat.div_mul_le_self _ _), h1, BitVec.toNat_umod]
    have := Nat.div_add_mod x.toNat y.toNat
    rw [Nat.mul_comm] at this
    omega
  rw [h, BitVec.toNat_umod]
  exact ⟨fun h => Nat.mod_lt _ h, Nat.mod_le _ _⟩

theorem rem_lt' {w : Nat} (x y : BitVec w) : ∃ r : BitVec w, x - y * (x / y) = r ∧ (0 < y.toNat → r.toNat < y.toNat) ∧ r.toNat ≤ x.toNat := by
  rw [BitVec.mul_comm]
  exact rem_lt x y

theorem and_two {w : Nat} (x y : BitVec w) : ∃ r : BitVec w, x &&& y = r ∧ r.toNat ≤ x.toNat ∧ r.toNat ≤ y.toNat :=
  ⟨_, rfl, by rw [BitVec.toNat_and]; exact Nat.and_le_left, by rw [BitVec.toNat_and]; exact Nat.and_le_right⟩

theorem div_two {w : Nat} (x y : BitVec w) : ∃ r : BitVec w, x / y = r ∧ r.toNat ≤ x.toNat ∧ r.toNat * y.toNat ≤ x.toNat :=
  ⟨_, rfl, by rw [BitVec.toNat_udiv]; exact Nat.div_le_self _ _, by rw [BitVec.toNat_udiv]; exact Nat.div_mul_le_self _ _⟩

theorem bit_iff {w : Nat} (x : BitVec w) (k : Nat) : (x.getLsbD k = true) = (x.toNat / 2 ^ k % 2 = 1) := by
  rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

open Lean Meta Elab Tactic

def objArg? (e : Expr) : Option (Expr × Expr × Expr) :=
  match e with
  | .app (.app f t) a => if f.isFVar then some (f, t, a) else none
  | _ => none

def isObj (e : Expr) : MetaM Bool := do
  match objArg? e with
  | some (f, _, _) => return (← whnfR (← inferType e)).isProp && (← whnfR (← inferType f)).isForall
  | none => return false

inductive Sort1 where
  | obj
  | cond
  | all
  | num
  | other

def sortOf (e : Expr) : MetaM Sort1 := do
  if ← isObj e then return .obj
  match e with
  | .forallE _ x y _ =>
    if y.hasLooseBVars then return .all
    if !(← isProp x) then return .all
    if ← isObj y then return .cond
    return .num
  | _ => if ← isProp e then return .num else return .other

def hyps : TacticM (Array (LocalDecl × Sort1)) := withMainContext do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if !(← isProp t) then continue
    out := out.push (d.setType t, ← sortOf t)
  return out

def tryDo (t : TacticM Unit) : TacticM Bool := do
  let s ← saveState
  try
    t
    return true
  catch _ =>
    s.restore
    return false

def solves (g : Expr) (t : TacticM Unit) : TacticM (Option Expr) := withMainContext do
  let s ← saveState
  let m ← mkFreshExprSyntheticOpaqueMVar g
  let gs ← getGoals
  try
    setGoals [m.mvarId!]
    t
    if !(← getUnsolvedGoals).isEmpty then throwError "left"
    setGoals gs
    return some (← instantiateMVars m)
  catch _ =>
    s.restore
    return none

def clearFor : TacticM Unit := do
  let hs ← hyps
  let mut g ← getMainGoal
  for (d, k) in hs do
    match k with
    | .num | .other => pure ()
    | _ => g ← g.tryClear d.fvarId
  replaceMainGoal [g]

macro "heap_core" : tactic => `(tactic| first
  | bv_omega
  | (simp -implicitDefEqProofs +decide only [A64Safe.and_low, A64Safe.and_high, A64Safe.HeapTac.bit_iff, true_implies, false_implies, not_true_eq_false, not_false_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, bitvec_to_nat, Nat.reducePow, Nat.reduceMod,
      Nat.reduceSub, Nat.reduceAdd] at * <;> omega)
  | ((simp -implicitDefEqProofs +decide only [A64Safe.and_low, A64Safe.and_high, A64Safe.HeapTac.bit_iff, true_implies, false_implies, not_true_eq_false, not_false_eq_true, decide_eq_true_eq, Nat.shiftLeft_eq, bitvec_to_nat, Nat.reducePow, Nat.reduceMod,
      Nat.reduceSub, Nat.reduceAdd] at *) <;>
     (simp (disch := omega) only [Nat.mod_eq_of_lt] at *) <;> omega))

def partsOf (e : Expr) : Option Expr := do
  let lit (x : Expr) : Bool := x.isAppOf ``BitVec.ofNat || x.isAppOf ``OfNat.ofNat || x.isAppOf ``HShiftLeft.hShiftLeft
  match e.getAppFnArgs with
  | (``HSub.hSub, #[t, _, _, _, x, m]) =>
    if !t.isAppOf ``BitVec then none else
    match m.getAppFnArgs with
    | (``HMul.hMul, #[_, _, _, _, a, b]) =>
      match a.getAppFnArgs, b.getAppFnArgs with
      | (``HDiv.hDiv, #[_, _, _, _, x', y]), _ => if x' == x && y == b then some (mkApp3 (.const ``rem_lt []) (t.getArg! 0) x y) else none
      | _, (``HDiv.hDiv, #[_, _, _, _, x', y]) => if x' == x && y == a then some (mkApp3 (.const ``rem_lt' []) (t.getArg! 0) x y) else none
      | _, _ => none
    | _ => none
  | (``HAnd.hAnd, #[t, _, _, _, x, y]) =>
    if t.isAppOf ``BitVec && !lit x && !lit y then some (mkApp3 (.const ``and_two []) (t.getArg! 0) x y) else none
  | (``HDiv.hDiv, #[t, _, _, _, x, y]) =>
    if t.isAppOf ``BitVec && !lit y then some (mkApp3 (.const ``div_two []) (t.getArg! 0) x y) else none
  | _ => none

def cut1 (sub : Bool) : TacticM Bool := withMainContext do
  let mut es := #[← instantiateMVars (← getMainTarget)]
  for (d, _) in ← hyps do es := es.push d.type
  let r ← IO.mkRef (none : Option Expr)
  for e in es do
    if (← r.get).isSome then break
    e.forEach fun x => do
      if (← r.get).isNone && !x.hasLooseBVars && !x.hasExprMVar then
        if sub || !x.isAppOf ``HDiv.hDiv then
          if let some p := partsOf x then r.set (some p)
          if let (``HXor.hXor, #[t, _, _, _, y, m]) := x.getAppFnArgs then
            if let some ⟨_, v⟩ ← getBitVecValue? m then
              if v.toNat + 1 == 2 ^ (v.toNat + 1).log2 then
                r.set (some (mkApp4 (.const ``xor_cut []) (t.getArg! 0) y m (mkApp2 (.const ``Eq.refl [1]) (.const ``Bool []) (.const ``true []))))
          if let some p ← maskOf x then r.set (some p)
  let some p ← r.get | return false
  let t ← inferType p
  liftMetaTactic fun g => do
    let (_, g) ← (← g.assert `cut t p).intro1P
    return [g]
  evalTactic (← `(tactic| (rename_i cut; obtain ⟨r, hr, hr'⟩ := cut; (try rw [hr] at *); clear hr)))
  return true

def cutAll : Nat → TacticM Unit
  | 0 => return
  | n + 1 => do
    if ← cut1 false then cutAll n
    else if ← cut1 true then cutAll n

theorem mul_up {u v w : Nat} (h : u = w + 1) : u * v = w * v + v := by rw [h, Nat.succ_mul]

theorem mul_lt {u v w : Nat} (h : u + 1 ≤ w) : u * v + v ≤ w * v := by
  have := Nat.mul_le_mul_right v h
  rwa [Nat.succ_mul] at this

theorem mul_two {u v w : Nat} (h : u + 2 ≤ w) : u * v + 2 * v ≤ w * v := by
  have := Nat.mul_le_mul_right v h
  rwa [Nat.add_mul] at this

theorem mul_one {u v : Nat} (h : 1 ≤ u) : v ≤ u * v := by
  have := Nat.mul_le_mul_right v h
  rwa [Nat.one_mul] at this

theorem mul_le {u v w : Nat} (h : u ≤ w) : u * v ≤ w * v := Nat.mul_le_mul_right v h

theorem mul_no {u v : Nat} (h : u = 0) : u * v = 0 := by rw [h, Nat.zero_mul]

def prodsOf (es : Array Expr) : TacticM (Array (Expr × Expr)) := do
  let r ← IO.mkRef (#[] : Array (Expr × Expr))
  for e in es do
    e.forEach fun x => do
      if let (``HMul.hMul, #[t, _, _, _, u, v]) := x.getAppFnArgs then
        if t.isConstOf ``Nat && !x.hasLooseBVars && !x.hasExprMVar && u.nat?.isNone && v.nat?.isNone then
          r.modify fun l => if l.contains (u, v) then l else l.push (u, v)
  r.get

def note (p : Expr) : TacticM Unit := withMainContext do
  let t ← instantiateMVars (← inferType p)
  liftMetaTactic fun g => do
    let (_, g) ← (← g.assert `pr t p).intro1P
    return [g]

def plainNum : TacticM Unit := do evalTactic (← `(tactic| first | omega | bv_omega))

def prods : TacticM Unit := withMainContext do
  let mut es := #[← instantiateMVars (← getMainTarget)]
  for (d, _) in ← hyps do es := es.push d.type
  let ps ← prodsOf es
  if ps.size < 1 || ps.size > 8 then return
  let nat (n : Nat) : Expr := mkNatLit n
  for (u, v) in ps do
    if let some p ← solves (← mkEq u (nat 0)) plainNum then note (← mkAppOptM ``mul_no #[none, v, p])
    else if let some p ← solves (← mkAppM ``LE.le #[nat 1, u]) plainNum then note (← mkAppOptM ``mul_one #[none, v, p])
  for (u, v) in ps do
    for (w, v') in ps do
      if v' != v || u == w then continue
      if let some p ← solves (← mkEq u (← mkAppM ``HAdd.hAdd #[w, nat 1])) plainNum then
        note (← mkAppOptM ``mul_up #[none, v, none, p])
      else if let some p ← solves (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[u, nat 2], w]) plainNum then
        note (← mkAppOptM ``mul_two #[none, v, none, p])
      else if let some p ← solves (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[u, nat 1], w]) plainNum then
        note (← mkAppOptM ``mul_lt #[none, v, none, p])
      else if let some p ← solves (← mkAppM ``LE.le #[u, w]) plainNum then
        note (← mkAppOptM ``mul_le #[none, v, none, p])

def num1 : TacticM Unit := do
  clearFor
  cutAll 6
  prods
  evalTactic (← `(tactic| (
    (try simp only [A64Safe.off_back, A64Safe.off_none, A64Safe.off_less, BitVec.add_assoc] at *)
    (try simp only [Nat.lt_irrefl, true_and, and_true, false_or, or_false, and_false, false_and, Nat.zero_add, Nat.add_zero, Nat.one_mul])
    first | done | (with_reducible exact absurd rfl (by assumption)) | omega | heap_core | (heap_cuts; bv_omega) | (heap_cuts_all; bv_omega) | (simp only [not_true_eq_false] at *; done))))

def quick : TacticM Unit := do evalTactic (← `(tactic| with_reducible assumption))

def numGoal (g : Expr) : TacticM (Option Expr) := do
  match ← solves g quick with
  | some p => return some p
  | none => solves g num1

def objNow : Nat → Expr → TacticM Bool
  | 0, _ => return false
  | fuel + 1, g => withMainContext do
  let some (f, t, a) := objArg? g | return false
  let hs ← hyps
  let same (e : Expr) : MetaM (Option Expr) := do
    match objArg? e with
    | some (f', t', a') => if f == f' && (← withReducible (isDefEq t t')) then return some a' else return none
    | none => return none
  let give (x : Expr) : TacticM (Option Expr) := do
    if ← isObj x then solves x (do unless ← objNow fuel x do throwError "no") else numGoal x
  for (d, k) in hs do
    if let .obj := k then
      if let some a' ← same d.type then
        if ← withReducible (isDefEq a a') then
          closeMainGoal `heap_leaf d.toExpr
          return true
  for (d, k) in hs do
    if let .cond := k then
      if let .forallE _ x y _ := d.type then
        if let some a' ← same y then
          if ← withReducible (isDefEq a a') then
            if let some p ← give x then
              closeMainGoal `heap_leaf (mkApp d.toExpr p)
              return true
  for (d, k) in hs do
    if let .all := k then
      let (ms, _, c) ← forallMetaTelescope d.type
      if let some a' ← same c then
        if ← withReducible (isDefEq a a') then
          let mut ok := true
          for m in ms do
            let m' ← instantiateMVars m
            if m'.isMVar then
              match ← give (← instantiateMVars (← inferType m')) with
              | some p => m'.mvarId!.assign p
              | none => ok := false; break
          if ok then
            closeMainGoal `heap_leaf (← instantiateMVars (mkAppN d.toExpr ms))
            return true
  let cast (a' : Expr) (p : Expr) : TacticM Bool := do
    let some q ← solves (← mkEq a' a) num1 | return false
    closeMainGoal `heap_leaf (← mkEqMP (← mkCongrArg (mkApp f t) q) p)
    return true
  for (d, k) in hs do
    if let .obj := k then
      if let some a' ← same d.type then
        if ← cast a' d.toExpr then return true
  for (d, k) in hs do
    if let .cond := k then
      if let .forallE _ x y _ := d.type then
        if let some a' ← same y then
          if let some p ← give x then
            if ← cast a' (mkApp d.toExpr p) then return true
  return false

def ranks (e : Expr) : TacticM (Array Expr) := do
  let r ← IO.mkRef (#[] : Array Expr)
  e.forEach fun x => match x with
    | .app f a => if f.isFVar && !a.hasLooseBVars then r.modify fun l => if l.contains a then l else l.push a else pure ()
    | _ => pure ()
  r.get

def inAll (hs : Array (LocalDecl × Sort1)) (e : Expr) : TacticM (Array (Expr × Expr)) := do
  let mut out := #[]
  for (d, k) in hs do
    if let .all := k then
      let (ms, _, c) ← forallMetaTelescope d.type
      match objArg? c with
      | some (_, _, .mvar m) =>
        if !(← isDefEq (.mvar m) e) then continue
        let mut ok := true
        for m in ms do
          let m' ← instantiateMVars m
          if m'.isMVar then
            match ← numGoal (← instantiateMVars (← inferType m')) with
            | some p => m'.mvarId!.assign p
            | none => ok := false; break
        if ok then out := out.push (← instantiateMVars c, ← instantiateMVars (mkAppN d.toExpr ms))
      | _ => pure ()
  return out

def known : TacticM Bool := withMainContext do
  let hs ← hyps
  let mut objs : Array (Expr × Expr) := #[]
  for (d, k) in hs do
    match k with
    | .obj => objs := objs.push (d.type, d.toExpr)
    | .cond =>
      if let .forallE _ x y _ := d.type then
        if let some p ← numGoal x then objs := objs.push (y, mkApp d.toExpr p)
    | _ => pure ()
  let have1 := objs.filterMap fun (t, _) => (objArg? t).map (·.2.2)
  for e in ← ranks (← instantiateMVars (← getMainTarget)) do
    if !have1.contains e then objs := objs ++ (← inAll hs e)
  let mut seen : Array Expr := hs.map (·.1.type)
  let mut new := false
  for (d, k) in hs do
    if let .all := k then
      for (ty, p) in objs do
        let (ms, _, _) ← forallMetaTelescope d.type
        if ms.size == 0 then continue
        let mut hit := false
        for m in ms do
          let mt ← instantiateMVars (← inferType m)
          if (objArg? mt).isSome && !hit then
            if ← withReducible (isDefEq mt ty) then
              if ← isDefEq m p then hit := true
        if !hit then continue
        let mut ok := true
        for m in ms do
          let m' ← instantiateMVars m
          if m'.hasExprMVar then
            let mt ← instantiateMVars (← inferType m')
            if mt.hasExprMVar || !(← isProp mt) then ok := false; break
            match ← numGoal mt with
            | some q => if !(← isDefEq m' q) then ok := false; break
            | none => ok := false; break
        if ok then
          let v ← instantiateMVars (mkAppN d.toExpr ms)
          let t ← instantiateMVars (← inferType v)
          if !seen.contains t && !v.hasExprMVar then
            seen := seen.push t
            new := true
            liftMetaTactic fun g => do
              let (_, g) ← (← g.assert `kn t v).intro1P
              return [g]
  return new

def knownAll : Nat → TacticM Unit
  | 0 => return
  | n + 1 => do if ← known then knownAll n

def objList : TacticM (Array (Expr × Expr)) := withMainContext do
  let mut objs : Array (Expr × Expr) := #[]
  for (d, k) in ← hyps do
    match k with
    | .obj => objs := objs.push (d.type, d.toExpr)
    | .cond =>
      if let .forallE _ x y _ := d.type then
        if let some p ← numGoal x then objs := objs.push (y, mkApp d.toExpr p)
    | _ => pure ()
  return objs

def numNow (more : Bool) : TacticM Bool := do
  if let some (_, a, b) := (← instantiateMVars (← getMainTarget)).eq? then
    if a == b then
      closeMainGoal `heap_leaf (← withMainContext (mkEqRefl a))
      return true
  if ← tryDo quick then return true
  if ← tryDo num1 then return true
  if !more then return false
  knownAll 3
  tryDo num1

def isLex (e : Expr) : Bool := e.isAppOfArity ``Or 2 && ((e.getArg! 1).isAppOfArity ``And 2 || (e.getArg! 1).isConstOf ``False)

def lexNow (more : Bool) : Nat → TacticM Bool
  | 0 => return false
  | n + 1 => do
    let g ← instantiateMVars (← getMainTarget)
    if !isLex g then return false
    if ← tryDo (do evalTactic (← `(tactic| apply Or.inl)); unless ← numNow more do throwError "no") then return true
    tryDo do
      evalTactic (← `(tactic| (apply Or.inr; apply And.intro)))
      let gs ← getGoals
      match gs with
      | a :: b :: rest =>
        setGoals [a]
        unless ← numNow more do throwError "no"
        setGoals [b]
        unless ← lexNow more n do throwError "no"
        setGoals rest
      | _ => throwError "no"

def blkNow : TacticM Bool := do
  let g ← instantiateMVars (← getMainTarget)
  if !g.isAppOfArity ``Exists 2 then return false
  knownAll 3
  let objs ← objList
  withMainContext do
    let body := g.getArg! 1
    for (ty, p) in objs do
      let some (f, b, n) := objArg? ty | continue
      let want := (mkApp body n).headBeta
      let (x, y) := match want.and? with | some (x, y) => (x, some y) | none => (want, none)
      let some (f', b', n') := objArg? x | continue
      if f != f' then continue
      if !(← withReducible (isDefEq n n')) then continue
      let px ← if ← withReducible (isDefEq b b') then pure (some p) else do
        match ← solves (← mkEq b b') num1 with
        | some q =>
          let fn ← withLocalDeclD `x (← inferType b) fun v => mkLambdaFVars #[v] (mkApp (mkApp f v) n)
          pure (some (← mkEqMP (← mkCongrArg fn q) p))
        | none => pure none
      let some px := px | continue
      match y with
      | none =>
        closeMainGoal `heap_leaf (← mkAppOptM ``Exists.intro #[none, body, n, px])
        return true
      | some y =>
        if let some py ← solves y (do unless ← numNow false do throwError "no") then
          closeMainGoal `heap_leaf (← mkAppOptM ``Exists.intro #[none, body, n, ← mkAppM ``And.intro #[px, py]])
          return true
    return false

elab "heap_leaf" : tactic => do
  let g ← instantiateMVars (← getMainTarget)
  if ← withMainContext (isObj g) then
    if ← objNow 6 g then return
    knownAll 3
    if ← tryDo (withMainContext do evalTactic (← `(tactic| exfalso)); num1) then return
  else
    if ← blkNow then return
    if ← lexNow true 24 then return
    if ← numNow true then return
  throwError m!"open: {(← getMainGoal)}"

macro "heap_off" x:ident a:term : tactic => `(tactic| try (
  obtain ⟨o, ho⟩ := A64Safe.off_of $x $a
  subst ho
  (try simp only [A64Safe.off_back, A64Safe.off_none, A64Safe.off_less, BitVec.add_assoc] at *)))

theorem _root_.A64Safe.mul_w (a b : BitVec 32) : a.toNat * b.toNat < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt_succ (show a.toNat < 4294967295 + 1 from a.isLt)) (Nat.le_of_lt_succ (show b.toNat < 4294967295 + 1 from b.isLt))) (by decide)

def pairOf : TacticM (Option (Expr × Expr × Expr)) := do
  let hs ← hyps
  for (d, _) in hs do
    let .forallE _ c b _ := d.type | continue
    if b.hasLooseBVars then continue
    let some (_, x, e) := b.eq? | continue
    if !x.isFVar || x == e then continue
    let nc := mkNot c
    for (d', _) in hs do
      let .forallE _ c' b' _ := d'.type | continue
      if c' != nc || b'.hasLooseBVars then continue
      let some (_, x', e') := b'.eq? | continue
      if x' == x && x != e' then return some (c, d.toExpr, d'.toExpr)
  return none

def sel : Nat → TacticM Unit
  | 0 => do evalTactic (← `(tactic| heap_leaf))
  | n + 1 => withMainContext do
    let g ← instantiateMVars (← getMainTarget)
    let ranked ← do
      if ← isObj g then pure true else
        let mut r := false
        for e in ← ranks g do if !e.isAppOf ``Nat.succ && (← inferType e).isAppOf ``BitVec then r := true
        pure r
    let p ← if ranked then withMainContext pairOf else pure none
    match p with
    | none => evalTactic (← `(tactic| heap_leaf))
    | some (c, d, d') =>
      let m ← getMainGoal
      let (a, b) ← m.byCases c `hc
      let one (s : ByCasesSubgoal) (d : Expr) : TacticM MVarId := s.mvarId.withContext do
        let p := mkApp d (.fvar s.fvarId)
        let (e, m) ← (← s.mvarId.assert `he (← instantiateMVars (← inferType p)) p).intro1P
        let (_, m) ← substCore m e (symm := false) (clearH := true) <|> substCore m e (symm := true) (clearH := true)
        return m
      for m in [← one a d, ← one b d'] do
        setGoals [m]
        sel n
      setGoals []

elab "heap_sel" : tactic => sel 3

macro "heap_vc" : tactic => `(tactic| (
  repeat' (first | exact True.intro | heap_tag | apply And.intro | (intro h; subst h) | intro _)
  all_goals heap_sel))

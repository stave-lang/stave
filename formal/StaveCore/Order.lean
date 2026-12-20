import StaveCore.Semantics

/-!
# Stave Core: evaluation order of places

A place `x[i1]..[ik]` is evaluated root outwards, one index at a time: each index is evaluated
and checked against the length of the element it selects before the next index runs. An
assignment evaluates its right-hand side only after every index has passed its check. So an
index out of range traps `bounds` before a later index, or the right-hand side, can trap.
`.len()` and `let _ = e;` evaluate their operand, so an index out of range in it traps too.
-/

namespace StaveCore

private theorem nth?_none {α : Type} : ∀ {l : List α} {k : Nat}, l.length ≤ k → nth? l k = none
  | [], _, _ => rfl
  | _ :: _, 0, h => by simp at h
  | _ :: _, _ + 1, h => by
    simp only [nth?]
    exact nth?_none (by simp at h; omega)

theorem indexVal_out {vs : List Val} {b : BitVec (bits .usize)} (hb : vs.length ≤ b.toNat) :
    indexVal (.arr vs) (.int .usize b) = .trap .bounds := by
  simp [indexVal, Val.asIdx, Val.asInt, nth?_none hb]

/-- The first index out of range traps `bounds`; the indices after it are not evaluated. -/
theorem evalPath_bounds {ev : Expr → Res Val} {v k : Val} {i : Expr} (is : List Expr)
    (hi : ev i = .ok k) (hk : indexVal v k = .trap .bounds) :
    evalPath ev v (i :: is) = .trap .bounds := by
  simp only [evalPath, hi, hk, Res.bind_ok, Res.bind_trap]

/-- `g[i]` with `i` out of range traps `bounds`. -/
theorem eval_index_bounds {P : Prog} {n : Nat} {E : Env} {x : VarId} {vs : List Val} {i : Expr}
    {b : BitVec (bits .usize)} (hx : envGet E x = some (.arr vs))
    (hi : eval P (n + 1) E i = .ok (.int .usize b)) (hb : vs.length ≤ b.toNat) :
    eval P (n + 2) E (.index (.var x) i) = .trap .bounds := by
  simp only [eval, idxChain, List.nil_append, varVal, hx, Res.bind_ok,
    evalPath_bounds [] hi (indexVal_out hb), Res.bind_trap]

/-- `g[i][h]` with `i` out of range traps `bounds` whatever `h` would do, a trap included: `h`
is not evaluated. -/
theorem eval_index_bounds_first {P : Prog} {n : Nat} {E : Env} {x : VarId} {vs : List Val}
    {i h : Expr} {b : BitVec (bits .usize)} (hx : envGet E x = some (.arr vs))
    (hi : eval P (n + 1) E i = .ok (.int .usize b)) (hb : vs.length ≤ b.toNat) :
    eval P (n + 2) E (.index (.index (.var x) i) h) = .trap .bounds := by
  simp only [eval, idxChain, List.nil_append, List.singleton_append, varVal, hx, Res.bind_ok,
    evalPath_bounds [h] hi (indexVal_out hb), Res.bind_trap]

/-- `x[i]..[..] = e` with `i` out of range traps `bounds` whatever the later indices and `e`
would do, traps included: none of them is evaluated. -/
theorem execS_assign_bounds_first {P : Prog} {n : Nat} {E : Env} {x : VarId} {vs : List Val}
    {i e : Expr} {is : List Expr} {b : BitVec (bits .usize)} (hx : envGet E x = some (.arr vs))
    (hi : eval P n E i = .ok (.int .usize b)) (hb : vs.length ≤ b.toNat) :
    execS P (n + 1) E (.assign x (i :: is) e) = .trap .bounds := by
  simp only [execS, varVal, hx, Res.bind_ok, evalPath_bounds is hi (indexVal_out hb),
    Res.bind_trap]

/-- `g[i].len()` with `i` out of range traps `bounds`. -/
theorem eval_len_index_bounds {P : Prog} {n : Nat} {E : Env} {x : VarId} {vs : List Val}
    {i : Expr} {b : BitVec (bits .usize)} (hx : envGet E x = some (.arr vs))
    (hi : eval P (n + 1) E i = .ok (.int .usize b)) (hb : vs.length ≤ b.toNat) :
    eval P (n + 3) E (.len (.index (.var x) i)) = .trap .bounds := by
  rw [eval, eval_index_bounds hx hi hb, Res.bind_trap]

/-- `let _ = g[i];` with `i` out of range traps `bounds`. -/
theorem execS_discard_index_bounds {P : Prog} {n : Nat} {E : Env} {x : VarId} {vs : List Val}
    {i : Expr} {b : BitVec (bits .usize)} (hx : envGet E x = some (.arr vs))
    (hi : eval P (n + 1) E i = .ok (.int .usize b)) (hb : vs.length ≤ b.toNat) :
    execS P (n + 3) E (.discard (.index (.var x) i)) = .trap .bounds := by
  rw [execS, eval_index_bounds hx hi hb, Res.bind_trap]

end StaveCore

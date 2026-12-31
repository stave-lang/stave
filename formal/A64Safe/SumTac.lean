import A64Safe.SumOk
import Lean.Elab.Tactic.ElabTerm

set_option autoImplicit false

namespace A64Safe

theorem hint_and {w : Nat} (x y : BitVec w) : (x &&& y).toNat ≤ y.toNat ∧ (x &&& y).toNat ≤ x.toNat := by
  rw [BitVec.toNat_and]
  exact ⟨Nat.and_le_right, Nat.and_le_left⟩

theorem hint_or {w : Nat} (x y : BitVec w) : (x ||| y).toNat ≤ x.toNat + y.toNat ∧ x.toNat ≤ (x ||| y).toNat ∧ y.toNat ≤ (x ||| y).toNat := by
  rw [BitVec.toNat_or]
  exact ⟨Nat.or_le_add, Nat.left_le_or, Nat.right_le_or⟩

theorem hint_div {w : Nat} (x y : BitVec w) : (x / y).toNat ≤ x.toNat ∧ (1 < y.toNat → 0 < x.toNat → (x / y).toNat < x.toNat) := by
  rw [BitVec.toNat_udiv]
  exact ⟨Nat.div_le_self _ _, fun h h' => Nat.div_lt_self h' h⟩

theorem hint_mod {w : Nat} (x y : BitVec w) : (x % y).toNat ≤ x.toNat ∧ (0 < y.toNat → (x % y).toNat < y.toNat) := by
  rw [BitVec.toNat_umod]
  exact ⟨Nat.mod_le _ _, Nat.mod_lt _⟩

theorem hint_mask {w : Nat} (x y : BitVec w) (k : Nat) (h : y.toNat = 2 ^ k - 1) : (x &&& y).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, h, Nat.and_two_pow_sub_one_eq_mod]

theorem hint_xor {w : Nat} (x y : BitVec w) (k : Nat) (h : y.toNat < 2 ^ k) : x.toNat < 2 ^ k → (x ^^^ y).toNat < 2 ^ k := by
  intro hx
  rw [BitVec.toNat_xor]
  exact Nat.xor_lt_two_pow hx h

theorem hint_shr {w v : Nat} (x : BitVec w) (y : BitVec v) : (x >>> y).toNat ≤ x.toNat := by
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_self _ _

theorem hint_rem {w : Nat} (x y q : BitVec w) (h : q = x / y) : (x - q * y).toNat = x.toNat % y.toNat ∧ (x - y * q).toNat = x.toNat % y.toNat ∧
    x.toNat % y.toNat ≤ x.toNat ∧ (0 < y.toNat → x.toNat % y.toNat < y.toNat) := by
  subst h
  have hx := x.isLt
  have h1 : (x / y * y).toNat = x.toNat / y.toNat * y.toNat := by
    rw [BitVec.toNat_mul, BitVec.toNat_udiv, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) hx)]
  have h2 := Nat.div_mul_le_self x.toNat y.toNat
  have h3 := Nat.div_add_mod x.toNat y.toNat
  rw [Nat.mul_comm] at h3
  have h4 : (x - x / y * y).toNat = x.toNat % y.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1]; exact h2), h1]
    generalize x.toNat / y.toNat * y.toNat = m at h2 h3
    omega
  refine ⟨h4, ?_, Nat.mod_le _ _, Nat.mod_lt _⟩
  rw [BitVec.mul_comm, h4]

theorem hint_sx (x : BitVec 32) : (x.toNat < 2147483648 ∧ (x.signExtend 64).toNat = x.toNat) ∨
    (2147483648 ≤ x.toNat ∧ (x.signExtend 64).toNat = x.toNat + 18446744069414584320) := by
  have h := BitVec.toNat_signExtend x (v := 64)
  have hx := x.isLt
  rcases hm : x.msb with _ | _
  · have := BitVec.msb_eq_false_iff_two_mul_lt.mp hm
    rw [hm] at h
    simp at h
    left
    omega
  · have := BitVec.msb_eq_true_iff_two_mul_ge.mp hm
    rw [hm] at h
    simp at h
    right
    omega

theorem hint_sdiv (x y : BitVec 32) (k : Nat) (h : y.toNat = k) (h1 : 1 < k) (h2 : k < 2147483648) :
    (x.toNat < 2147483648 ∧ (A64Run.sdiv x y).toNat = x.toNat / k) ∨
      (2147483648 ≤ x.toNat ∧ (4294967296 - x.toNat) / k = 0 ∧ (A64Run.sdiv x y).toNat = 0) ∨
      (2147483648 ≤ x.toNat ∧ 0 < (4294967296 - x.toNat) / k ∧ (A64Run.sdiv x y).toNat = 4294967296 - (4294967296 - x.toNat) / k) := by
  have hx := x.isLt
  have hy : y.toInt = (k : Int) := by
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), h]
  have hd : A64Run.sdiv x y = BitVec.ofInt 32 (x.toInt.tdiv k) := by
    unfold A64Run.sdiv
    rw [hy, ite_eq_right]
    rw [beq_iff_eq]
    omega
  rw [hd, BitVec.toNat_ofInt]
  rcases Nat.lt_or_ge x.toNat 2147483648 with hs | hs
  · left
    refine ⟨hs, ?_⟩
    have hq : x.toNat / k ≤ x.toNat := Nat.div_le_self _ _
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), ← Int.ofNat_tdiv]
    generalize x.toNat / k = q at hq ⊢
    omega
  · right
    have hi : x.toInt = -((4294967296 - x.toNat : Nat) : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]
      omega
    have hq : (4294967296 - x.toNat) / k ≤ 4294967296 - x.toNat := Nat.div_le_self _ _
    rw [hi, Int.neg_tdiv, ← Int.ofNat_tdiv]
    generalize (4294967296 - x.toNat) / k = q at hq ⊢
    omega

theorem hint_on {w : Nat} {x : BitVec w} {i : Nat} (h : x.getLsbD i = true) : x.toNat / 2 ^ i % 2 = 1 := by
  rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq] at h
  exact of_decide_eq_true h

theorem hint_off {w : Nat} {x : BitVec w} {i : Nat} (h : ¬ x.getLsbD i = true) : x.toNat / 2 ^ i % 2 = 0 := by
  rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq] at h
  have h1 : ¬ x.toNat / 2 ^ i % 2 = 1 := fun h2 => h (decide_eq_true h2)
  omega

theorem hint_still {w : Nat} {x : BitVec w} {i : Nat} (h : ¬ ¬ x.getLsbD i = true) : x.toNat / 2 ^ i % 2 = 1 :=
  hint_on (Classical.not_not.1 h)

theorem with_unwrap {P : Prop} {x a : BitVec 64} (h : a.toNat + (x - a).toNat < 2 ^ 64) (k : x.toNat = a.toNat + (x - a).toNat → P) : P :=
  k (unwrap h)

end A64Safe

open Lean Elab Tactic Meta in
def A64Safe.hintsOf (t : Expr) (quots : Array (Expr × Expr × Expr × Expr)) : MetaM (Array Expr) := do
  let args := t.getAppArgs
  if t.isAppOf ``BitVec.signExtend then return #[← mkAppM ``A64Safe.hint_sx #[args[2]!]]
  if t.isAppOfArity ``A64Run.sdiv 3 then
    let some ⟨w, v⟩ ← getBitVecValue? args[2]! | return #[]
    if w != 32 || v.toNat < 2 || 2147483648 ≤ v.toNat then return #[]
    let k := mkNatLit v.toNat
    return #[← mkAppM ``A64Safe.hint_sdiv #[args[1]!, args[2]!, k, ← mkDecideProof (← mkEq (← mkAppM ``BitVec.toNat #[args[2]!]) k),
      ← mkDecideProof (← mkLt (mkNatLit 1) k), ← mkDecideProof (← mkLt k (mkNatLit 2147483648))]]
  if args.size != 6 then return #[]
  let x := args[4]!
  let y := args[5]!
  if t.isAppOf ``HAnd.hAnd then
    if let some ⟨_, v⟩ ← getBitVecValue? y then
      let n := v.toNat + 1
      if n == 2 ^ n.log2 then
        let k := mkNatLit n.log2
        return #[← mkAppM ``A64Safe.hint_mask #[x, y, k, ← mkDecideProof (← mkEq (← mkAppM ``BitVec.toNat #[y]) (← mkAppM ``HSub.hSub #[← mkAppM ``HPow.hPow #[mkNatLit 2, k], mkNatLit 1]))]]
    return #[← mkAppM ``A64Safe.hint_and #[x, y]]
  if t.isAppOf ``HXor.hXor then
    if let some ⟨_, v⟩ ← getBitVecValue? y then
      let k := mkNatLit (v.toNat.log2 + 1)
      return #[← mkAppM ``A64Safe.hint_xor #[x, y, k, ← mkDecideProof (← mkLt (← mkAppM ``BitVec.toNat #[y]) (← mkAppM ``HPow.hPow #[mkNatLit 2, k]))]]
    return #[]
  if t.isAppOf ``HShiftRight.hShiftRight then
    if (← inferType y).isAppOf ``BitVec && (← getBitVecValue? y).isNone then return #[← mkAppM ``A64Safe.hint_shr #[x, y]]
    return #[]
  if t.isAppOf ``HOr.hOr then return #[← mkAppM ``A64Safe.hint_or #[x, y]]
  if t.isAppOf ``HDiv.hDiv then return #[← mkAppM ``A64Safe.hint_div #[x, y]]
  if t.isAppOf ``HMod.hMod then return #[← mkAppM ``A64Safe.hint_mod #[x, y]]
  if t.isAppOf ``HSub.hSub && y.isAppOfArity ``HMul.hMul 6 then
    for (q, a, b, p) in quots do
      if a == x && (y.getArg! 4 == q && y.getArg! 5 == b || y.getArg! 4 == b && y.getArg! 5 == q) then return #[← mkAppM ``A64Safe.hint_rem #[a, b, q, p]]
  return #[]

open Lean Meta in
def A64Safe.bitOf (t h : Expr) : MetaM (Array Expr) := do
  let on (e : Expr) : Bool := match e.eq? with
    | some (_, l, r) => l.isAppOfArity ``BitVec.getLsbD 3 && r.isConstOf ``Bool.true
    | none => false
  if on t then return #[← mkAppM ``A64Safe.hint_on #[h]]
  match t.not? with
  | none => return #[]
  | some a =>
    if on a then return #[← mkAppM ``A64Safe.hint_off #[h]]
    match a.not? with
    | some b => if on b then return #[← mkAppM ``A64Safe.hint_still #[h]] else return #[]
    | none => return #[]

open Lean Elab Tactic Meta in
elab "sum_hints" : tactic => withMainContext do
  let marks := [``HAnd.hAnd, ``HOr.hOr, ``HDiv.hDiv, ``HMod.hMod, ``BitVec.signExtend, ``HMul.hMul, ``HXor.hXor, ``HShiftRight.hShiftRight, ``A64Run.sdiv]
  let mut es : Array Expr := #[← instantiateMVars (← getMainTarget)]
  let mut quots : Array (Expr × Expr × Expr × Expr) := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail then
      if ← isProp d.type then
        let ty ← instantiateMVars d.type
        es := es.push ty
        if let some (_, l, r) := ty.eq? then
          if r.isAppOfArity ``HDiv.hDiv 6 then quots := quots.push (l, r.getArg! 4, r.getArg! 5, d.toExpr)
  let mut bits : Array Expr := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail then
      let ps ← try A64Safe.bitOf (← instantiateMVars d.type) d.toExpr catch _ => pure #[]
      bits := bits ++ ps
  for p in bits do
    let ty ← inferType p
    liftMetaTactic fun g => do
      let (_, g) ← (← g.assert `bit ty p).intro1P
      return [g]
  let found ← IO.mkRef (#[] : Array Expr)
  for e in es do
    if e.getUsedConstants.any marks.contains then
      Lean.Meta.forEachExpr e fun t => do
        if t.hasLooseBVars then return
        if t.isAppOfArity ``BitVec.signExtend 3 || t.isAppOfArity ``A64Run.sdiv 3 || t.isAppOfArity ``HSub.hSub 6 || marks.any fun c => t.isAppOfArity c 6 then
          if !(← found.get).contains t then
            if (← inferType t).isAppOf ``BitVec then found.modify (·.push t)
  for t in ← found.get do
    let ps ← try A64Safe.hintsOf t quots catch _ => pure #[]
    for p in ps do
      let ty ← inferType p
      liftMetaTactic fun g => do
        let (_, g) ← (← g.assert `hint ty p).intro1P
        return [g]

open Lean Elab Tactic Meta in
elab "sum_same" : tactic => withMainContext do
  for d in ← getLCtx do
    if !d.isImplementationDetail then
      if let .forallE _ p q _ := d.type then
        if !q.hasLooseBVars then
          if let some (_, l, r) := p.eq? then
            if ← withReducible (isDefEq l r) then
              liftMetaTactic fun g => do
                let (_, g) ← (← g.assert `same q (mkApp d.toExpr (← mkEqRefl l))).intro1P
                return [g]

open Lean Elab Tactic Meta in
elab "sum_near" : tactic => withMainContext do
  let size (e : Expr) : MetaM (Array FVarId) := do
    let s := (collectFVars {} (← instantiateMVars e)).fvarIds
    s.filterM fun x => return !(← isProp (← x.getType)) && !(← isType (mkFVar x))
  let mut seen : Array FVarId ← size (← getMainTarget)
  let mut rows : Array (FVarId × Option FVarId × Array FVarId) := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail then
      if ← isProp d.type then
        let own := match (← instantiateMVars d.type).eq? with
          | some (_, l, _) => if l.isFVar then some l.fvarId! else none
          | none => none
        rows := rows.push (d.fvarId, own, ← size d.type)
  for _ in [0:rows.size] do
    let mut more := seen
    for (_, own, vs) in rows do
      if let some v := own then
        if seen.contains v then more := vs.foldl (fun s x => if s.contains x then s else s.push x) more
    if more.size == seen.size then break
    seen := more
  let out := rows.filterMap fun (h, _, vs) => if vs.all seen.contains then none else some h
  if out.isEmpty then throwError "nothing to leave out"
  liftMetaTactic fun g => do return [← g.tryClearMany out]

macro "sum_small" : tactic => `(tactic| try simp only [Nat.lt_irrefl, false_or, true_and, or_false, and_false, and_true, Nat.zero_lt_one, true_or] at ⊢)

macro "sum_core" : tactic => `(tactic| first
  | with_reducible assumption
  | bv_omega
  | (apply A64Safe.apart_of_diff <;> bv_omega)
  | (simp -implicitDefEqProofs +decide only [A64Safe.and_low, A64Safe.and_high, bitvec_to_nat, Nat.reducePow, Nat.reduceMod,
      Nat.reduceSub, Nat.reduceAdd] at *; omega)
  | ((simp -implicitDefEqProofs +decide only [A64Safe.and_low, A64Safe.and_high, bitvec_to_nat, Nat.reducePow, Nat.reduceMod,
      Nat.reduceSub, Nat.reduceAdd] at *)
     (simp (disch := omega) only [Nat.mod_eq_of_lt] at *) <;> omega)
  | (sum_hints; bv_omega)
  | (sum_hints; out_arith))

syntax "sum_or" : tactic
macro_rules
  | `(tactic| sum_or) => `(tactic| first | (with_reducible apply Or.inl; sum_core) | (with_reducible apply Or.inr; sum_or) | sum_core)

macro "sum_open" : tactic => `(tactic| repeat' (first | with_reducible exact True.intro | with_reducible apply And.intro | intro _))

macro "sum_vc" : tactic => `(tactic| (
  sum_open
  all_goals sum_same
  all_goals sum_small
  all_goals (first
    | with_reducible assumption
    | (sum_near; sum_hints; bv_omega)
    | bv_omega
    | (sum_hints; bv_omega)
    | ((try simp only [A64Safe.ApartFields, List.mem_cons, List.not_mem_nil, or_false] at *)
       sum_or))))

macro "sum_vo" : tactic => `(tactic| (
  (repeat' (first | with_reducible exact True.intro | with_reducible apply And.intro | (intro h; subst h) | intro _))
  all_goals sum_same
  all_goals sum_small
  all_goals (try simp only [A64Safe.off_back, A64Safe.off_none, A64Safe.off_less, BitVec.add_assoc, A64Safe.ApartFields, List.mem_cons, List.not_mem_nil, or_false] at *)
  all_goals sum_or))

macro "sum_ptr" x:ident a:ident : tactic => `(tactic| first
  | (refine A64Safe.with_unwrap (x := $x) (a := $a) ?_ ?_
     focus bv_omega
     intro near)
  | skip)

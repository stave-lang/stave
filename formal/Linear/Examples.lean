import Linear.Programs
import Linear.Post
import Linear.Fixed

open Checked Model

namespace Linear

open Checked.Examples (paramsOk_cons paramsOk_nil ok_u64 ok_bool ok_refSlice frozenAll_cons frozenAll_nil frozen_not
  notFrozen init_of ja_nil tys)

section
variable {m : Level} {P : Prog} {C : CallRel} {σ₀ : Env}

theorem reach_inst {b i : Nat} {σ : Env} {B : Block} {I : Inst} {xs : List Val} {x : Val} {r : Nat}
    (h : LReach m P C σ₀ (.run b i σ)) (hB : P.bs[b]? = some B) (hI : B.insts[i]? = some I)
    (hx : evalArgs P.fn σ I.args = some xs) (hs : instSem P.M P.fn I xs = .val x) (hr : I.res = some r)
    (hb : BindOk P r x) : LReach m P C σ₀ (.run b (i + 1) (upd σ r (some x))) := by
  refine .step h (lstep_of ⟨.inst hB hI hx (.val hs hr hb), ?_⟩)
  intro b' i' σ' B' I' _ _ _ _ _ _ e hB' hI' hop
  cases e
  rw [hB] at hB'; cases hB'
  rw [hI] at hI'; cases hI'
  rw [other_any hop] at hs; cases hs

theorem reach_term {b : Nat} {σ : Env} {B : Block} {s : St} (h : LReach m P C σ₀ (.run b B.insts.length σ))
    (hB : P.bs[b]? = some B) (hs : Step P C (.run b B.insts.length σ) s) : LReach m P C σ₀ s := by
  refine .step h (lstep_of ⟨hs, ?_⟩)
  intro b' i' σ' B' I' _ _ _ _ _ _ e hB' hI'
  cases e
  rw [hB] at hB'; cases hB'
  simp at hI'

theorem quiet_no_trap {q b j : Nat} {I : Inst} {σ : Env} {xs : List Val} {k : StaveCore.Trap}
    (hq : (flat P.bs)[q]? = some (b, j, I)) (hr : LReach m P C σ₀ (.run b j σ))
    (hx : evalArgs P.fn σ I.args = some xs) (hs : instSem P.M P.fn I xs = .trap k) : ¬ QuietAt m P C σ₀ q :=
  fun h => by have := h b j I σ xs hq hr hx; rw [hs] at this; cases this

end

def sumArgs (len : Nat) : List Val := [.slice len, .int 2, .int 2, .int 1, .int 1]

def sumEntry (len : Nat) : Env := bindAll [0, 1, 2, 3, 4] (sumArgs len) (fun _ => none)

def sumLast (len : Nat) : Env :=
  upd (upd (upd (upd (sumEntry len) 5 (some (.int len))) 6 (some (.bool true))) 7 (some (.bool true))) 8 (some (.int 2))

theorem small {n : Nat} (h : n ≤ 1000) : inR (false, 64) (n : Int) := by
  constructor
  · simp [W128.loZ]
  · simp [W128.hiZ]; omega

theorem sum_init (len : Nat) : Init sumProg (sumArgs len) (sumEntry len) := by
  have hint : ∀ {p : Nat} {x : Val}, sumProg.fn.valTy[p]? = some 0 → Frozen sumProg p x := fun h =>
    frozen_not h (notFrozen _ rfl rfl 0 (by decide))
  exact init_of (B0 := sumBody[0]) rfl
    (paramsOk_cons ⟨3, rfl, ok_refSlice rfl len⟩ (paramsOk_cons ⟨0, rfl, ok_u64 rfl (by decide)⟩
      (paramsOk_cons ⟨0, rfl, ok_u64 rfl (by decide)⟩ (paramsOk_cons ⟨0, rfl, ok_u64 rfl (by decide)⟩
        (paramsOk_cons ⟨0, rfl, ok_u64 rfl (by decide)⟩ paramsOk_nil)))))
    (frozenAll_cons (frozen_not (t := 3) rfl (notFrozen _ rfl rfl 3 (by decide)))
      (frozenAll_cons (hint rfl) (frozenAll_cons (hint rfl) (frozenAll_cons (hint rfl)
        (frozenAll_cons (hint rfl) frozenAll_nil)))))

theorem sum_reached {len : Nat} (h : len ≤ 1000) (C : CallRel) :
    XReach sumProg C (sumEntry len) (.run 2 1 (sumLast len)) := by
  refine full_iff.mp ?_
  have s1 := reach_inst (m := .full) (P := sumProg) (C := C) (σ₀ := sumEntry len) (B := sumBody[0]) (xs := [.slice len])
    (x := .int len) (r := 5) .init rfl rfl rfl rfl rfl ⟨0, rfl, ok_u64 rfl (small h)⟩
  have s2 := reach_inst (B := sumBody[0]) (xs := [.int 1, .int 2]) (x := .bool true) (r := 6) s1 rfl rfl
    rfl rfl rfl ⟨1, rfl, ok_bool rfl true⟩
  have s3 := reach_term (B := sumBody[0]) s2 rfl (.cbrT rfl rfl rfl ⟨_, [], rfl, ja_nil, paramsOk_nil, rfl⟩)
  have s4 := reach_inst (B := sumBody[1]) (xs := [.int 1, .int 2]) (x := .bool true) (r := 7) s3 rfl rfl
    rfl rfl rfl ⟨1, rfl, ok_bool rfl true⟩
  have s5 := reach_term (B := sumBody[1]) s4 rfl (.cbrT rfl rfl rfl ⟨_, [], rfl, ja_nil, paramsOk_nil, rfl⟩)
  exact reach_inst (B := sumBody[2]) (xs := [.int 1, .int 1]) (x := .int 2) (r := 8) s5 rfl rfl
    rfl rfl rfl ⟨0, rfl, ok_u64 rfl (by decide)⟩

theorem sum_pre_holds {len : Nat} {slack : Int} (h : 4 ≤ len + slack) : RowsHold (sumEntry len) (sumPre slack) := by
  intro r hr
  simp only [sumPre, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  simp only [Row.Holds, Lin.eval]
  have e1 : nodeInt (sumEntry len) (val 1) = 2 := rfl
  have e2 : nodeInt (sumEntry len) (val 2) = 2 := rfl
  have e3 : nodeInt (sumEntry len) (Linear.len 0) = len := rfl
  rw [e1, e2, e3]; omega

theorem sum_too_weak (c : Cert) (h : c.pre = sumPre 2) (hc : 4 ∈ c.checks.map (·.inst)) :
    (accept sumProg c).val = false := by
  cases hv : (accept sumProg c).val with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨k, hk, e⟩ := List.mem_map.mp hc
    have hq := checks_quiet (C := noCall) hv (sum_init 2) (by rw [h]; exact sum_pre_holds (by decide)) k hk
    rw [e] at hq
    exact quiet_no_trap (xs := [.int 2, .int 2]) (k := .bounds) rfl (lreach_of (m := .full) (sum_reached (by decide) noCall))
      rfl rfl (fun b j I σ xs h1 h2 => hq b j I σ xs h1 (full_iff.mp h2))

theorem sum_not_vacuous (C : CallRel) : Init sumProg (sumArgs 4) (sumEntry 4) ∧ RowsHold (sumEntry 4) sumCert.pre ∧
    XReach sumProg C (sumEntry 4) (.run 2 1 (sumLast 4)) ∧ Quiet sumProg C (sumEntry 4) 4 :=
  ⟨sum_init 4, sum_pre_holds (by decide), sum_reached (by decide) C,
    checks_quiet (c := sumCert) (by decide) (sum_init 4) (sum_pre_holds (by decide)) { inst := 4, below := [⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨1, 3⟩] }
      (by decide)⟩

def guardBody : List Block := [
  ⟨[0, 1, 2], [⟨.sliceLen, [.val 0], some 3, none⟩, ⟨.le, [.val 1, .val 3], some 4, none⟩], .cbr (.val 4) 1 [] 4 []⟩,
  ⟨[], [⟨.lt, [.val 2, .val 1], some 5, none⟩], .cbr (.val 5) 2 [] 3 []⟩,
  ⟨[], [⟨.checkBounds, [.val 2, .val 3], none, none⟩], .ret none⟩,
  ⟨[], [], .ret none⟩,
  ⟨[], [], .unreachable⟩]

def guardProg : Prog := progOf [3, 0, 0] [3, 0, 0, 0, 1, 1] [] guardBody

def guardCert : Cert where
  blocks := [
    { inv := [⟨[(1, val 1), (-1, len 0)], 0⟩] },
    { inv := [⟨[(1, val 1), (-1, val 3)], 0⟩] },
    { inv := [⟨[(1, val 1), (-1, val 3)], 0⟩, ⟨[(1, val 2), (-1, val 1)], -1⟩] },
    {}, {}]
  edges := [edge 0 1 [[⟨1, 5⟩]], edge 0 4 [], edge 1 2 [[⟨1, 0⟩], [⟨1, 3⟩]], edge 1 3 []]
  checks := [{ inst := 3, below := [⟨1, 0⟩, ⟨1, 1⟩] }]
  jumps := [(0, [[⟨1, 0⟩, ⟨1, 2⟩]])]

theorem guard_accepted : (accept guardProg guardCert).val = true ∧ guardCert.inside = { entryChecks := [3], entryJumps := [0] } := by
  decide

theorem guard_fnOk (X : Nat → Pact) (hX : X 0 = guardCert.pact guardProg) :
    FnOk guardProg.M X guardCert.inside 0 guardProg := accept_fnOk guard_accepted.1 rfl (by decide) hX

theorem search_fnOk (X : Nat → Pact) (hX : ∀ a v, (X 0).post a v) :
    FnOk searchProg.M X searchCert.always 0 searchProg := accept_fnOk_always search_accepted.1 rfl rfl hX

theorem clamp_fnOk (X : Nat → Pact) (hX : X 0 = clampCert.contract clampProg) :
    FnOk clampProg.M X clampCert.inside 0 clampProg := accept_fnOk_post clamp_accepted.1 hX

def withCheck (c : Cert) (below : List Use) : Cert :=
  { c with checks := c.checks.map (fun k => { k with below }) }

theorem missing_fact_refused : (accept sumProg (withCheck sumCert [⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 3⟩])).val = false := by decide

theorem wrong_factor_refused : (accept pointProg (withCheck pointCert [⟨1, 0⟩, ⟨2, 1⟩, ⟨1, 2⟩, ⟨1, 3⟩, ⟨1, 5⟩])).val = false := by
  decide

theorem unknown_fact_refused : (accept sumProg (withCheck sumCert [⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨1, 99⟩])).val = false := by decide

theorem later_fact_refused : (accept sumProg (withCheck sumCert [⟨1, 5⟩])).val = false ∧
    ((viewOf .plain sumProg noPromises sumCert 2 sumBody[2] sumCert.blocks[2]).facts[5]?).isSome = true := by decide

theorem missing_edge_refused : (accept sumProg { sumCert with edges := sumCert.edges.drop 1 }).val = false := by decide

def slackened (slack : Int) : Cert :=
  let relax : Row → Row := fun q => if q.bound = 0 then { q with bound := slack } else q
  { sumCert with blocks := sumCert.blocks.map (fun B => { B with inv := B.inv.map relax }) }

theorem weaker_pre_accepted : (accept sumProg (slackened 1)).val = true ∧ (slackened 1).pre = sumPre 1 ∧
    (slackened 1).checks.map (·.inst) = [4] := by decide

theorem rows_beyond_pre_refused : (accept sumProg { sumCert with
    blocks := { inv := sumPre 1 } :: sumCert.blocks.drop 1 }).val = false := by decide

def tooStrong : Cert := { compactCert with
  blocks := [{}, { inv := [⟨[(1, val 4), (-1, val 3)], -1⟩] }] ++ compactCert.blocks.drop 2 }

theorem false_at_entry_refused : (accept compactProg tooStrong).val = false := by decide

def rebound : Row := ⟨[(-1, val 9)], 0⟩

theorem rebound_value_refused :
    (blockOk (indexOf compactProg.bs) 4 (viewOf .plain compactProg noPromises { blocks := [], edges := [] } 4 compactBody[4] { inv := [rebound] })).val = false ∧
    (blockOk (indexOf compactProg.bs) 3 (viewOf .plain compactProg noPromises { blocks := [], edges := [] } 3 compactBody[3] { inv := [rebound] })).val = true := by decide

def lateBody : List Block := sumBody.take 1 ++
  [⟨[], [⟨.le, [.val 4, .val 2], some 7, none⟩], .cbr (.val 7) 2 [] 3 []⟩] ++ sumBody.drop 2

theorem wrong_compare_refused : (accept (progOf [3, 0, 0, 0, 0] [3, 0, 0, 0, 0, 0, 1, 1, 0] [] lateBody) sumCert).val = false := by
  decide

theorem wrong_product_refused : (accept gridProg { gridCert with
    checks := gridCert.checks.map (fun k => { k with steps := k.steps.map (fun s => { s with gap := 2 }) }) }).val = false := by
  decide

theorem wide_row_refused : (prove [⟨(List.range 17).map (fun v => (1, val v)), 0⟩] [⟨1, 0⟩]
    ⟨(List.range 17).map (fun v => (1, val v)), 0⟩).val = false := by decide

theorem halves_round_down : (prove [⟨[(2, val 0), (-2, val 1)], -1⟩] [⟨1, 0⟩] ⟨[(1, val 0), (-1, val 1)], -1⟩).val = true := by
  decide

theorem signed_index_passes {M : Module} {fn : Fn} {I : Inst} (h : I.op = .checkBounds) :
    instSem M fn I [.int (-1), .int 3] = .any := by
  rw [instSem_checkBounds h]; rfl

def callerBody : List Block := [
  ⟨[0, 1, 2], [⟨.call, [.func 0, .val 0, .val 1], some 3, none⟩, ⟨.sliceLen, [.val 0], some 4, none⟩,
    ⟨.lt, [.val 2, .val 3], some 5, none⟩], .cbr (.val 5) 1 [] 2 []⟩,
  ⟨[], [⟨.checkBounds, [.val 2, .val 4], none, none⟩], .ret none⟩,
  ⟨[], [], .ret none⟩]

def pairModule : Module where
  fns := [
    { params := [3, 0], ret := some 0, valTy := [3, 0, 0, 1], consts := [], body := some clampBody, known := .none },
    { params := [3, 0, 0], ret := none, valTy := [3, 0, 0, 0, 0, 1], consts := [], body := some callerBody, known := .none }]
  types := tys
  cell := some 9

def calleeProg : Prog := ⟨pairModule, pairModule.fns[0], clampBody⟩
def callerProg : Prog := ⟨pairModule, pairModule.fns[1], callerBody⟩

def callerCert : Cert where
  blocks := [{}, { inv := [⟨[(1, val 2), (-1, val 4)], -1⟩] }, {}]
  edges := [edge 0 1 [[⟨1, 6⟩, ⟨1, 0⟩, ⟨1, 3⟩]], edge 0 2 []]
  checks := [{ inst := 3, below := [⟨1, 0⟩] }]

def pairBook : Nat → Option (Prog × Cert) := fun g =>
  if g = 0 then some (calleeProg, clampCert) else if g = 1 then some (callerProg, callerCert) else none

theorem callee_accepted : (acceptWith calleeProg (promisesOf pairBook) clampCert).val = true := by decide

theorem caller_accepted : (acceptWith callerProg (promisesOf pairBook) callerCert).val = true := by decide

theorem caller_needs_promise : (accept callerProg callerCert).val = false := by decide

def pairPlan : Plan := fun g => if g = 0 then clampCert.alwaysAll else callerCert.alwaysAll

theorem pair_planOk : PlanOk pairModule (pactsOf pairBook) pairPlan := by
  intro g P hP
  match g with
  | 0 => cases hP; exact fnOk_of (own_fnOk callee_accepted rfl rfl (book_agreed _) rfl)
  | 1 => cases hP; exact fnOk_of (own_fnOk caller_accepted rfl rfl (book_agreed _) rfl)
  | g + 2 => simp [progAt, pairModule] at hP

theorem pair_removes : (pairPlan 1).checks = [3] := by decide

def minusTwo : W128 := ⟨W128.ONES, 0xfffffffffffffffe⟩

def doubled : FixedRow := ⟨[(⟨0, 2⟩, val 0), (minusTwo, val 1)], W128.neg1⟩
def below : FixedRow := ⟨[(W128.one, val 0), (W128.neg1, val 1)], W128.neg1⟩
def huge : FixedRow := ⟨[(W128.one, val 0)], ⟨0x4000000000000000, 0⟩⟩

theorem fixed_accepts : proveFixed [doubled] [⟨1, 0⟩] below = true := by decide

theorem fixed_refuses_overflow : proveFixed [huge] [⟨3, 0⟩] huge = false ∧
    (prove [huge.exact] [⟨3, 0⟩] huge.exact).val = true := by decide

end Linear

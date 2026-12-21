import Checked.Retarget
import Checked.WFDec

/-! # Examples: witnesses the checker accepts and rejects, runs that reach the checks, and an
accepted unsound witness

Verdicts and `WF` are computed by `decide`. Types follow the IR: a slice param is `&[T]`
(`ref` to `slice`), a field address is `&<field type>`, and the module declares `UnsafeCell`,
so the shared-reference rule applies. Each accepted example also has a run that reaches the
removed check, so its `NeverFires` is not vacuous; three bodies whose check always traps show
that the model runs a slice param's length, a field read of a shared param, and a `bool`
constant passed to a block param. -/

namespace Checked.Examples

open Checked

def okEq : E Checked → Checked → Bool
  | .ok x, y => x == y
  | .error _, _ => false

def errEq : E Checked → Nat → Bool
  | .ok _, _ => false
  | .error e, k => e == k

theorem okEq_spec {r : E Checked} {o : Checked} (h : okEq r o = true) : r = .ok o := by
  cases r with
  | ok x => simp only [okEq, beq_iff_eq] at h; rw [h]
  | error => simp [okEq] at h

theorem errEq_spec {r : E Checked} {k : Nat} (h : errEq r k = true) : r = .error k := by
  cases r with
  | ok => simp [errEq] at h
  | error e => simp only [errEq, beq_iff_eq] at h; rw [h]

/-! ## Building runs -/

section
variable {P : Prog} {C : CallRel} {σ0 : Env}

theorem valOk_int {M : Module} {t : Nat} {r : TyRow} {z : Int} (ht : M.types[t]? = some r)
    (hr : r.tag = TK_INT) (hz : inR (decide (r.a = 1), W128.intWidth r.b) z) : ValOk M t (.int z) := by
  unfold ValOk; rw [ht]; simp only; rw [iteT hr]; exact ⟨z, rfl, hz⟩

theorem valOk_bool {M : Module} {t : Nat} {r : TyRow} {b : Bool} (ht : M.types[t]? = some r)
    (hr : r.tag = TK_BOOL) : ValOk M t (.bool b) := by
  unfold ValOk; rw [ht]; simp only; rw [iteF (by rw [hr]; decide), iteT hr]; exact ⟨b, rfl⟩

theorem valOk_slice {M : Module} {t : Nat} {r : TyRow} {n : Nat} (ht : M.types[t]? = some r)
    (h1 : ¬ r.tag = TK_INT) (h2 : ¬ r.tag = TK_BOOL)
    (hr : r.tag = TK_SLICE ∨ r.tag = TK_STR ∨ (r.tag = TK_REF ∧ sliceLike M r.b)) : ValOk M t (.slice n) := by
  unfold ValOk; rw [ht]; simp only; rw [iteF h1, iteF h2, iteT hr]; exact ⟨n, rfl⟩

theorem valOk_any {M : Module} {t : Nat} {r : TyRow} {x : Val} (ht : M.types[t]? = some r)
    (h1 : ¬ r.tag = TK_INT) (h2 : ¬ r.tag = TK_BOOL)
    (h3 : ¬ (r.tag = TK_SLICE ∨ r.tag = TK_STR ∨ (r.tag = TK_REF ∧ sliceLike M r.b))) : ValOk M t x := by
  unfold ValOk; rw [ht]; simp only; rw [iteF h1, iteF h2, iteF h3]; trivial

theorem paramsOk_nil : ParamsOk P [] [] := ⟨rfl, fun _ _ _ h _ => by simp at h⟩

theorem paramsOk_cons {p : Nat} {ps : List Nat} {x : Val} {xs : List Val} (h1 : BindOk P p x)
    (h2 : ParamsOk P ps xs) : ParamsOk P (p :: ps) (x :: xs) := by
  refine ⟨by simp [h2.1], fun i q y hq hy => ?_⟩
  cases i with
  | zero => simp at hq hy; subst hq hy; exact h1
  | succ i => exact h2.2 i q y (by simpa using hq) (by simpa using hy)

def FrozenAll (P : Prog) (ps : List Nat) (xs : List Val) : Prop :=
  ∀ (i p : Nat) (x : Val), ps[i]? = some p → xs[i]? = some x → Frozen P p x

theorem frozenAll_nil : FrozenAll P [] [] := fun _ _ _ h _ => by simp at h

theorem frozenAll_cons {p : Nat} {ps : List Nat} {x : Val} {xs : List Val} (h1 : Frozen P p x)
    (h2 : FrozenAll P ps xs) : FrozenAll P (p :: ps) (x :: xs) := by
  intro i q y hq hy
  cases i with
  | zero => simp at hq hy; subst hq hy; exact h1
  | succ i => exact h2 i q y (by simpa using hq) (by simpa using hy)

theorem frozen_not {p t : Nat} {x : Val} (ht : P.fn.valTy[p]? = some t) (hn : ¬ FrozenRef P.M t) :
    Frozen P p x := fun t' ht' hf => by rw [ht] at ht'; cases ht'; exact absurd hf hn

theorem frozen_sref {p : Nat} {fld : Nat → Int} : Frozen P p (.sref fld) := fun _ _ _ => ⟨fld, rfl⟩

theorem init_of {B0 : Block} {args : List Val} (hB : P.bs[0]? = some B0) (hp : ParamsOk P B0.params args)
    (hf : FrozenAll P B0.params args) : Init P args (bindAll B0.params args (fun _ => none)) :=
  ⟨B0, hB, hp, hf, rfl⟩

theorem reach_val {b i : Nat} {σ : Env} {B : Block} {I : Inst} {xs : List Val} {x : Val} {r : Nat}
    (h : Reach P C σ0 (.run b i σ)) (hB : P.bs[b]? = some B) (hI : B.insts[i]? = some I)
    (hx : evalArgs P.fn σ I.args = some xs) (hs : instSem P.M P.fn I xs = .val x) (hr : I.res = some r)
    (hb : BindOk P r x) : Reach P C σ0 (.run b (i + 1) (upd σ r (some x))) :=
  .step h (.inst hB hI hx (.val hs hr hb))

theorem reach_unit {b i : Nat} {σ : Env} {B : Block} {I : Inst} {xs : List Val}
    (h : Reach P C σ0 (.run b i σ)) (hB : P.bs[b]? = some B) (hI : B.insts[i]? = some I)
    (hx : evalArgs P.fn σ I.args = some xs) (hs : instSem P.M P.fn I xs = .unit) (hr : I.res = none) :
    Reach P C σ0 (.run b (i + 1) σ) :=
  .step h (.inst hB hI hx (.unit hs hr))

/-- A check that a run reaches with operands that make it trap does not satisfy `NeverFires`. -/
theorem not_never {q b j : Nat} {I : Inst} {σ : Env} {xs : List Val} {k : StaveCore.Trap}
    (hq : (flat P.bs)[q]? = some (b, j, I)) (hr : Reach P C σ0 (.run b j σ))
    (hx : evalArgs P.fn σ I.args = some xs) (hs : instSem P.M P.fn I xs = .trap k) : ¬ NeverFires P C σ0 q :=
  fun h => by have := h b j I σ xs hq hr hx; rw [hs] at this; cases this

theorem ev_nil {fn : Fn} {σ : Env} : evalArgs fn σ [] = some [] := rfl

theorem ev_cons {fn : Fn} {σ : Env} {o : Opnd} {os : List Opnd} {x : Val} {xs : List Val}
    (h1 : evalO fn σ o = some x) (h2 : evalArgs fn σ os = some xs) : evalArgs fn σ (o :: os) = some (x :: xs) := by
  unfold evalArgs at *; simp [List.mapM_cons, h1, h2]

theorem ev_const {fn : Fn} {σ : Env} {c : Nat} {w : W128} {z : Int} (h : fn.consts[c]? = some (.int w))
    (hz : w.toInt = z) : evalO fn σ (.const c) = some (.int z) := by
  simp [evalO, h, hz]

theorem ja_nil {M : Module} {fn : Fn} {σ : Env} : jumpArgs M fn σ [] [] = some [] := rfl

theorem ja_cons {M : Module} {fn : Fn} {σ : Env} {p : Nat} {ps : List Nat} {o : Opnd} {os : List Opnd}
    {x : Val} {xs : List Val} (h1 : jumpArg M fn σ p o = some x) (h2 : jumpArgs M fn σ ps os = some xs) :
    jumpArgs M fn σ (p :: ps) (o :: os) = some (x :: xs) := by
  simp [jumpArgs, h1, h2]

theorem ja_true {M : Module} {fn : Fn} {σ : Env} {p c : Nat} {w : W128} (hb : isBoolTy M fn p = true)
    (h : fn.consts[c]? = some (.int w)) (hw : w.toInt = 1) : jumpArg M fn σ p (.const c) = some (.bool true) := by
  simp [jumpArg, hb, condVal, evalO, h, hw]

theorem ja_int {M : Module} {fn : Fn} {σ : Env} {p c : Nat} {w : W128} {z : Int} (hb : isBoolTy M fn p = false)
    (h : fn.consts[c]? = some (.int w)) (hz : w.toInt = z) : jumpArg M fn σ p (.const c) = some (.int z) := by
  simp [jumpArg, hb, evalO, h, hz]

end

/-! ## Types -/

def tU64 : TyRow := ⟨TK_INT, 0, 3⟩
def tBool : TyRow := ⟨TK_BOOL, 0, 0⟩
/-- `[u64]`. -/
def tSlice : TyRow := ⟨TK_SLICE, 0, 0⟩
/-- `&[u64]`. -/
def tRefSlice : TyRow := ⟨TK_REF, 0, 2⟩
/-- `std.cell.UnsafeCell` (decl 9). -/
def tCell : TyRow := ⟨TK_ADT, 9, 0⟩
/-- A struct `S` (decl 1) whose field 0 is a `u64`. -/
def tS : TyRow := ⟨TK_ADT, 1, 0⟩
/-- `&S`. -/
def tRefS : TyRow := ⟨TK_REF, 0, 5⟩
/-- `&u64`: the type of `addr.field` of field 0 of `S`. -/
def tRefU64 : TyRow := ⟨TK_REF, 0, 0⟩

/-- Type ids: 0 `u64`, 1 `bool`, 2 `[u64]`, 3 `&[u64]`, 4 `UnsafeCell`, 5 `S`, 6 `&S`, 7 `&u64`. -/
def tys : List TyRow := [tU64, tBool, tSlice, tRefSlice, tCell, tS, tRefS, tRefU64]

/-- The type table and cell decl every example module shares. -/
def MT : Module := ⟨[], tys, some 9⟩

section
variable {M : Module}

theorem valOk_types {M' : Module} (h : M.types = M'.types) {t : Nat} {x : Val} : ValOk M t x ↔ ValOk M' t x := by
  obtain ⟨f1, ty1, c1⟩ := M; obtain ⟨f2, ty2, c2⟩ := M'; cases h; exact Iff.rfl

theorem frozenRef_types {M' : Module} (h1 : M.types = M'.types) (h2 : M.cell = M'.cell) {t : Nat} :
    FrozenRef M t ↔ FrozenRef M' t := by
  obtain ⟨f1, ty1, c1⟩ := M; obtain ⟨f2, ty2, c2⟩ := M'; cases h1; cases h2; exact Iff.rfl

theorem ok_u64 (hM : M.types = MT.types) {z : Int} (hz : inR (false, 64) z) : ValOk M 0 (.int z) :=
  (valOk_types hM).mpr (valOk_int (r := tU64) rfl rfl hz)

theorem ok_bool (hM : M.types = MT.types) (b : Bool) : ValOk M 1 (.bool b) :=
  (valOk_types hM).mpr (valOk_bool (r := tBool) rfl rfl)

theorem ok_refSlice (hM : M.types = MT.types) (n : Nat) : ValOk M 3 (.slice n) :=
  (valOk_types hM).mpr (valOk_slice (r := tRefSlice) rfl (by decide) (by decide) (by decide))

theorem ok_refS (hM : M.types = MT.types) (x : Val) : ValOk M 6 x :=
  (valOk_types hM).mpr (valOk_any (r := tRefS) rfl (by decide) (by decide) (by decide))

theorem ok_refU64 (hM : M.types = MT.types) (x : Val) : ValOk M 7 x :=
  (valOk_types hM).mpr (valOk_any (r := tRefU64) rfl (by decide) (by decide) (by decide))

theorem notFrozen (M : Module) (hM : M.types = MT.types) (hc : M.cell = MT.cell) (t : Nat) (h : ¬ FrozenRef MT t) :
    ¬ FrozenRef M t := fun h' => h ((frozenRef_types hM hc).mp h')

end

/-! ## A bounds check after `i < s.len()` -/

/-- `fn(s: &[u64], i: u64) { if i < s.len() { thenI } else { elseI } }`. -/
def bodyB (thenI elseI : List Inst) : List Block := [
    ⟨[0, 1], [⟨.sliceLen, [.val 0], some 2, none⟩, ⟨.lt, [.val 1, .val 2], some 3, none⟩], .cbr (.val 3) 1 [] 2 []⟩,
    ⟨[], thenI, .ret none⟩,
    ⟨[], elseI, .ret none⟩]

/-- `check.bounds i s.len()`. -/
def chkI : Inst := ⟨.checkBounds, [.val 1, .val 2], none, none⟩
/-- `check.bounds 5 3`: traps whenever it runs. -/
def trapI : Inst := ⟨.checkBounds, [.const 0, .const 1], none, none⟩
def fnB (bs : List Block) : Fn := ⟨[3, 0], none, [3, 0, 0, 1], [.int ⟨0, 5⟩, .int ⟨0, 3⟩], some bs, .none⟩
def bsB : List Block := bodyB [chkI] []
def MB : Module := ⟨[fnB bsB], tys, some 9⟩
def MBelse : Module := ⟨[fnB (bodyB [] [chkI])], tys, some 9⟩

/-- Remove the check at flat index 2: the branch states `[i] - [len] ≤ -1`. -/
def wB : FnWitness := ⟨0, [0, 0, 0], [⟨2, 0, 0, 1, 0, 0⟩], [],
  [⟨ND_VAL, 1, 0, ND_VAL, 2, 0, W128.neg1, SRC_BRANCH, 1, 0, 1⟩], [], [], [], [], [], [], [], []⟩

def outB : Checked := ⟨0, [2], [], [], [], [], [], [], false, [], []⟩

theorem wB_accepted : checkFunc MB wB = .ok outB := okEq_spec (by decide)

theorem bsB_wf : WF bsB := wf_of_wf0 (by decide)

/-- The check never fails, on every run. -/
theorem wB_never (C : CallRel) {args : List Val} {σ0 : Env} (h0 : Init ⟨MB, fnB bsB, bsB⟩ args σ0) :
    NeverFires ⟨MB, fnB bsB, bsB⟩ C σ0 2 :=
  (checkFunc_sound wB_accepted rfl rfl bsB_wf C h0).1 2 (by decide)

/-- The same, for the body with the check deleted: both have the same reachable states. -/
theorem wB_delete (C : CallRel) {args : List Val} {σ0 : Env} (h0 : Init ⟨MB, fnB bsB, bsB⟩ args σ0) (s : St) :
    Reach ⟨MB, fnB bsB, bsB⟩ C σ0 s ↔ Reach (deleteP ⟨MB, fnB bsB, bsB⟩ outB.insts) C σ0 s :=
  checkFunc_delete wB_accepted rfl rfl bsB_wf C h0 s

/-- A wrong weight: the branch does not state `[i] - [len] ≤ 0`. -/
theorem wB_weight_rejected :
    checkFunc MB { wB with e := [⟨ND_VAL, 1, 0, ND_VAL, 2, 0, W128.zero, SRC_BRANCH, 1, 0, 1⟩] } = .error RJ_EDGE :=
  errEq_spec (by decide)

/-- The check in the `else` block: the branch fact does not hold there. -/
theorem wB_region_rejected : checkFunc MBelse wB = .error RJ_REGION := errEq_spec (by decide)

/-- The entry state for `s` of length 10 and `i = 3`. -/
def σB : Env := bindAll [0, 1] [.slice 10, .int 3] (fun _ => none)

/-- From `s` of length 10 and `i = 3`, every body `bodyB thenI elseI` enters the `then` block
with `s.len()` bound to 10. -/
theorem runB (thenI elseI : List Inst) (C : CallRel) :
    let P : Prog := ⟨MB, fnB (bodyB thenI elseI), bodyB thenI elseI⟩
    Init P [.slice 10, .int 3] σB ∧
    Reach P C σB (.run 1 0 (upd (upd σB 2 (some (.int 10))) 3 (some (.bool true)))) := by
  intro P
  have hB0 : P.bs[0]? = some ⟨[0, 1], [⟨.sliceLen, [.val 0], some 2, none⟩, ⟨.lt, [.val 1, .val 2], some 3, none⟩],
    .cbr (.val 3) 1 [] 2 []⟩ := rfl
  refine ⟨init_of hB0
    (paramsOk_cons ⟨3, rfl, ok_refSlice rfl 10⟩ (paramsOk_cons ⟨0, rfl, ok_u64 rfl (by decide)⟩ paramsOk_nil))
    (frozenAll_cons (frozen_not (t := 3) rfl (notFrozen MB rfl rfl 3 (by decide)))
      (frozenAll_cons (frozen_not (t := 0) rfl (notFrozen MB rfl rfl 0 (by decide))) frozenAll_nil)), ?_⟩
  have s1 := reach_val (P := P) (C := C) (σ0 := σB) (xs := [.slice 10]) (x := .int 10) (r := 2) .init hB0 rfl rfl rfl rfl
    ⟨0, rfl, ok_u64 rfl (by decide)⟩
  have s2 := reach_val (xs := [.int 3, .int 10]) (x := .bool true) (r := 3) s1 hB0 rfl rfl (by simp [instSem]) rfl
    ⟨1, rfl, ok_bool rfl true⟩
  exact .step s2 (.cbrT hB0 rfl rfl ⟨_, [], rfl, ja_nil, paramsOk_nil, rfl⟩)

/-- The removed check is reached, with operands 3 and 10: `wB_never` is not vacuous. -/
theorem wB_reached (C : CallRel) : ∃ σ, Reach ⟨MB, fnB bsB, bsB⟩ C σB (.run 1 0 σ) ∧
    evalArgs (fnB bsB) σ chkI.args = some [.int 3, .int 10] :=
  ⟨_, (runB [chkI] [] C).2, rfl⟩

/-- `check.bounds 5 3` in the `then` block traps on that run. -/
theorem sliceLen_runs (C : CallRel) :
    ¬ NeverFires ⟨MB, fnB (bodyB [trapI] []), bodyB [trapI] []⟩ C σB 2 :=
  not_never (I := trapI) (xs := [.int 5, .int 3]) (k := .bounds) (by decide) (runB [trapI] [] C).2
    (ev_cons (ev_const rfl (by decide)) (ev_cons (ev_const rfl (by decide)) ev_nil)) (by simp [instSem, trapI])

/-! ## A bounds check against a field of a shared-reference param -/

/-- `fn(p: &S, i: u64) { if i < p.n { chk } }`, both reads of `p.n` as `addr.field`; `load`. -/
def bodyF (chk : Inst) : List Block := [
    ⟨[0, 1], [⟨.addrField, [.val 0, .const 0], some 2, none⟩, ⟨.load, [.val 2], some 3, none⟩,
      ⟨.lt, [.val 1, .val 3], some 4, none⟩], .cbr (.val 4) 1 [] 2 []⟩,
    ⟨[], [⟨.addrField, [.val 0, .const 0], some 5, none⟩, ⟨.load, [.val 5], some 6, none⟩, chk], .ret none⟩,
    ⟨[], [], .ret none⟩]

/-- `check.bounds i p.n`, with the second read. -/
def chkF : Inst := ⟨.checkBounds, [.val 1, .val 6], none, none⟩
/-- `check.bounds 5 3`. -/
def trapF : Inst := ⟨.checkBounds, [.const 1, .const 2], none, none⟩
def fnF (bs : List Block) : Fn := ⟨[6, 0], none, [6, 0, 7, 0, 1, 7, 0], [.int ⟨0, 0⟩, .int ⟨0, 5⟩, .int ⟨0, 3⟩],
  some bs, .none⟩
def bsF : List Block := bodyF chkF
def MF : Module := ⟨[fnF bsF], tys, some 9⟩

/-- Remove the check at flat index 5: `[i] - [%3] ≤ -1` from the branch, and both loads equal
`FIELD p 0`. -/
def wF : FnWitness := ⟨0, [0, 0, 0], [⟨5, 0, 0, 3, 0, 0⟩], [],
  [⟨ND_VAL, 1, 0, ND_VAL, 3, 0, W128.neg1, SRC_BRANCH, 1, 0, 1⟩,
   ⟨ND_VAL, 3, 0, ND_FIELD, 0, 0, W128.zero, SRC_FIELD_LOAD, 1, 0, 1⟩,
   ⟨ND_FIELD, 0, 0, ND_VAL, 6, 0, W128.zero, SRC_FIELD_LOAD, 4, 0, 1⟩], [], [], [], [], [], [], [], []⟩

def outF : Checked := ⟨0, [5], [], [], [], [], [], [], false, [], []⟩

theorem wF_accepted : checkFunc MF wF = .ok outF := okEq_spec (by decide)

theorem bsF_wf : WF bsF := wf_of_wf0 (by decide)

theorem wF_never (C : CallRel) {args : List Val} {σ0 : Env} (h0 : Init ⟨MF, fnF bsF, bsF⟩ args σ0) :
    NeverFires ⟨MF, fnF bsF, bsF⟩ C σ0 5 :=
  (checkFunc_sound wF_accepted rfl rfl bsF_wf C h0).1 5 (by decide)

/-- Without the cell decl, `p` is no `shared_param`: FIELD_LOAD is refused. -/
theorem wF_nocell_rejected : checkFunc { MF with cell := none } wF = .error RJ_SOURCE := errEq_spec (by decide)

/-- The entry state for `p.n = 10` and `i = 3`. -/
def σF : Env := bindAll [0, 1] [.sref (fun _ => 10), .int 3] (fun _ => none)

/-- From `p.n = 10` and `i = 3`, every body `bodyF chk` reaches `chk` with both loads giving 10. -/
theorem runF (chk : Inst) (C : CallRel) :
    let P : Prog := ⟨MF, fnF (bodyF chk), bodyF chk⟩
    Init P [.sref (fun _ => 10), .int 3] σF ∧
    ∃ σ, Reach P C σF (.run 1 2 σ) ∧ σ 1 = some (.int 3) ∧ σ 6 = some (.int 10) := by
  intro P
  have hB0 : P.bs[0]? = some ⟨[0, 1], [⟨.addrField, [.val 0, .const 0], some 2, none⟩, ⟨.load, [.val 2], some 3, none⟩,
      ⟨.lt, [.val 1, .val 3], some 4, none⟩], .cbr (.val 4) 1 [] 2 []⟩ := rfl
  have hB1 : P.bs[1]? = some ⟨[], [⟨.addrField, [.val 0, .const 0], some 5, none⟩, ⟨.load, [.val 5], some 6, none⟩, chk],
      .ret none⟩ := rfl
  refine ⟨init_of hB0
    (paramsOk_cons ⟨6, rfl, ok_refS rfl _⟩ (paramsOk_cons ⟨0, rfl, ok_u64 rfl (by decide)⟩ paramsOk_nil))
    (frozenAll_cons frozen_sref
      (frozenAll_cons (frozen_not (t := 0) rfl (notFrozen MF rfl rfl 0 (by decide))) frozenAll_nil)), ?_⟩
  have s1 := reach_val (P := P) (C := C) (σ0 := σF) (xs := [.sref (fun _ => 10), .int 0]) (x := .fptr (fun _ => 10) 0) (r := 2)
    .init hB0 rfl (ev_cons rfl (ev_cons (ev_const rfl (by decide)) ev_nil)) (by simp [instSem]) rfl ⟨7, rfl, ok_refU64 rfl _⟩
  have s2 := reach_val (xs := [.fptr (fun _ => 10) 0]) (x := .int 10) (r := 3) s1 hB0 rfl rfl
    (by simp [instSem, resInt, resTy, tyInt, P, MF, fnF, tys, tU64, TK_INT]) rfl ⟨0, rfl, ok_u64 rfl (by decide)⟩
  have s3 := reach_val (xs := [.int 3, .int 10]) (x := .bool true) (r := 4) s2 hB0 rfl rfl (by simp [instSem]) rfl
    ⟨1, rfl, ok_bool rfl true⟩
  have s4 := Reach.step s3 (.cbrT hB0 rfl rfl ⟨_, [], rfl, ja_nil, paramsOk_nil, rfl⟩)
  have s5 := reach_val (xs := [.sref (fun _ => 10), .int 0]) (x := .fptr (fun _ => 10) 0) (r := 5) s4 hB1 rfl
    (ev_cons rfl (ev_cons (ev_const rfl (by decide)) ev_nil)) (by simp [instSem]) rfl ⟨7, rfl, ok_refU64 rfl _⟩
  have s6 := reach_val (xs := [.fptr (fun _ => 10) 0]) (x := .int 10) (r := 6) s5 hB1 rfl rfl
    (by simp [instSem, resInt, resTy, tyInt, P, MF, fnF, tys, tU64, TK_INT]) rfl ⟨0, rfl, ok_u64 rfl (by decide)⟩
  exact ⟨_, s6, rfl, rfl⟩

/-- The removed check is reached, with operands 3 and 10: `wF_never` is not vacuous. -/
theorem wF_reached (C : CallRel) : ∃ σ, Reach ⟨MF, fnF bsF, bsF⟩ C σF (.run 1 2 σ) ∧
    evalArgs (fnF bsF) σ chkF.args = some [.int 3, .int 10] := by
  obtain ⟨σ, hr, h1, h6⟩ := (runF chkF C).2
  exact ⟨σ, hr, ev_cons h1 (ev_cons h6 ev_nil)⟩

/-- `check.bounds 5 3` after the field reads traps on that run. -/
theorem fieldLoad_runs (C : CallRel) : ¬ NeverFires ⟨MF, fnF (bodyF trapF), bodyF trapF⟩ C σF 5 := by
  obtain ⟨σ, hr, _, _⟩ := (runF trapF C).2
  exact not_never (I := trapF) (xs := [.int 5, .int 3]) (k := .bounds) (by decide) hr
    (ev_cons (ev_const rfl (by decide)) (ev_cons (ev_const rfl (by decide)) ev_nil)) (by simp [instSem, trapF])

/-! ## A `bool` constant passed to a block param -/

/-- `b0(): br b1(1); b1(%0: bool): check.bounds 5 3; ret`. -/
def bsJ : List Block := [⟨[], [], .br 1 [.const 0]⟩, ⟨[0], [⟨.checkBounds, [.const 1, .const 2], none, none⟩], .ret none⟩]
def fnJ : Fn := ⟨[], none, [1], [.int ⟨0, 1⟩, .int ⟨0, 5⟩, .int ⟨0, 3⟩], some bsJ, .none⟩
def MJ : Module := ⟨[fnJ], tys, some 9⟩

theorem bsJ_wf : WF bsJ := wf_of_wf0 (by decide)

/-- The jump binds `true`, and the check traps. -/
theorem boolArg_runs (C : CallRel) : ¬ NeverFires ⟨MJ, fnJ, bsJ⟩ C (fun _ => none) 0 := by
  have s1 := Reach.step (Reach.init (P := ⟨MJ, fnJ, bsJ⟩) (C := C) (σ0 := fun _ => none))
    (Step.br (B := ⟨[], [], .br 1 [.const 0]⟩) rfl rfl
      ⟨_, [.bool true], rfl, ja_cons (ja_true rfl rfl (by decide)) ja_nil,
        paramsOk_cons ⟨1, rfl, ok_bool rfl true⟩ paramsOk_nil, rfl⟩)
  exact not_never (I := ⟨.checkBounds, [.const 1, .const 2], none, none⟩) (xs := [.int 5, .int 3]) (k := .bounds) (by decide) s1
    (ev_cons (ev_const rfl (by decide)) (ev_cons (ev_const rfl (by decide)) ev_nil)) (by simp [instSem])

/-- The entry state is the one for no arguments. -/
theorem bsJ_init : Init ⟨MJ, fnJ, bsJ⟩ [] (fun _ => none) :=
  init_of (B0 := ⟨[], [], .br 1 [.const 0]⟩) rfl paramsOk_nil frozenAll_nil

/-! ## A contract call after `x < 5` -/

def failFn : Fn := ⟨[], none, [], [], none, .ensuresFailed⟩

/-- `fn(x: u64) { if x < 5 { if !(x < 10) { ensures_failed() } } }` -/
def bC0 : Block := ⟨[0], [⟨.lt, [.val 0, .const 0], some 1, none⟩], .cbr (.val 1) 1 [] 3 []⟩
def bC1 : Block := ⟨[], [⟨.lt, [.val 0, .const 1], some 2, none⟩], .cbr (.val 2) 3 [] 2 []⟩
def bsC : List Block := [bC0, bC1, ⟨[], [⟨.call, [.func 1], none, none⟩], .unreachable⟩, ⟨[], [], .ret none⟩]
def fnC : Fn := ⟨[0], none, [0, 1, 1], [.int ⟨0, 5⟩, .int ⟨0, 10⟩], some bsC, .none⟩
def MC : Module := ⟨[fnC, failFn], tys, some 9⟩

/-- Remove the call: `[x] - 0 ≤ 4` from the outer branch implies `x < 10`. -/
def wC : FnWitness := ⟨0, [0, 0, 1, 0], [⟨2, 0, 0, 1, 0, 0⟩], [],
  [⟨ND_VAL, 0, 0, ND_ZERO, 0, 0, ⟨0, 4⟩, SRC_BRANCH, 1, 0, 1⟩], [], [], [], [], [], [], [], []⟩

def outC : Checked := ⟨0, [2], [1], [], [], [], [], [], false, [], []⟩

theorem wC_accepted : checkFunc MC wC = .ok outC := okEq_spec (by decide)

theorem bsC_wf : WF bsC := wf_of_wf0 (by decide)

/-- The failure block is never entered. -/
theorem wC_never (C : CallRel) {args : List Val} {σ0 : Env} (h0 : Init ⟨MC, fnC, bsC⟩ args σ0) :
    NeverFires ⟨MC, fnC, bsC⟩ C σ0 2 :=
  (checkFunc_sound wC_accepted rfl rfl bsC_wf C h0).1 2 (by decide)

/-- From `x = 3` the run reaches the inner `cbr` with its condition `x < 10` true, so the
theorem speaks about a run that tests the contract. -/
theorem wC_reached (C : CallRel) :
    Init ⟨MC, fnC, bsC⟩ [.int 3] (bindAll [0] [.int 3] (fun _ => none)) ∧
    ∃ σ, Reach ⟨MC, fnC, bsC⟩ C (bindAll [0] [.int 3] (fun _ => none)) (.run 1 1 σ) ∧
      condVal fnC σ (.val 2) = some true := by
  have hB0 : bsC[0]? = some bC0 := rfl
  have hB1 : bsC[1]? = some bC1 := rfl
  refine ⟨init_of (P := ⟨MC, fnC, bsC⟩) hB0 (paramsOk_cons ⟨0, rfl, ok_u64 (z := 3) rfl (by decide)⟩ paramsOk_nil)
    (frozenAll_cons (frozen_not (t := 0) rfl (notFrozen MC rfl rfl 0 (by decide))) frozenAll_nil), ?_⟩
  have s1 := reach_val (P := ⟨MC, fnC, bsC⟩) (C := C) (σ0 := bindAll [0] [.int 3] (fun _ => none)) (xs := [.int 3, .int 5]) (x := .bool true) (r := 1) .init hB0
    rfl (ev_cons rfl (ev_cons (ev_const rfl (by decide)) ev_nil)) (by simp [instSem]) rfl ⟨1, rfl, ok_bool rfl true⟩
  have s2 := Reach.step s1 (.cbrT (B := bC0) hB0 rfl rfl ⟨bC1, [], hB1, ja_nil, paramsOk_nil, rfl⟩)
  have s3 := reach_val (B := bC1) (xs := [.int 3, .int 10]) (x := .bool true) (r := 2) s2 hB1 rfl
    (ev_cons rfl (ev_cons (ev_const rfl (by decide)) ev_nil)) (by simp [instSem]) rfl ⟨1, rfl, ok_bool rfl true⟩
  exact ⟨_, s3, rfl⟩

theorem bsC_typed : CondsTyped ⟨MC, fnC, bsC⟩ := condsTyped_of (by decide)

/-- The compiler's rewrite for the removed contract turns block 1's `cbr` into `br b3`. -/
theorem wC_rewrite : (blockAt (retargetP (deleteP ⟨MC, fnC, bsC⟩ outC.insts) outC.jumps).bs 1).term = .br 3 [] := by
  decide

/-- The rewritten body has the same reachable states. -/
theorem wC_retarget (C : CallRel) {args : List Val} {σ0 : Env} (h0 : Init ⟨MC, fnC, bsC⟩ args σ0) (s : St) :
    Reach ⟨MC, fnC, bsC⟩ C σ0 s ↔ Reach (retargetP (deleteP ⟨MC, fnC, bsC⟩ outC.insts) outC.jumps) C σ0 s :=
  checkFunc_retarget wC_accepted rfl rfl bsC_wf bsC_typed C h0 s

/-- The same witness when the inner test is `x < 3`: `x < 5` does not imply it. -/
def fnC3 : Fn := { fnC with consts := [.int ⟨0, 5⟩, .int ⟨0, 3⟩] }
def MC3 : Module := ⟨[fnC3, failFn], tys, some 9⟩

theorem wC_weak_rejected : checkFunc MC3 wC = .error RJ_WEAK := errEq_spec (by decide)

/-! ## An edge into the entry block

The checker here does not reject a back edge into block 0, but the summary treats block 0's
params as the entry arguments throughout the body. A loop that rebinds them makes an accepted
post row false. `WF.noEntryPred` excludes such bodies from the theorems above; wcheck's `new_cx`
rejects them (RJ_ENTRY), and so does the IR verifier, which runs before check removal. -/

/-- `fn(p: u64) -> u64 { b0(p): if p == 0 { return p } else { b0(0) } }`: always returns 0. -/
def bR0 : Block := ⟨[0], [⟨.eq, [.val 0, .const 0], some 1, none⟩], .cbr (.val 1) 1 [] 2 []⟩
def bR1 : Block := ⟨[], [], .ret (some (.val 0))⟩
def bR2 : Block := ⟨[], [], .br 0 [.const 0]⟩
def bsR : List Block := [bR0, bR1, bR2]
def fnR : Fn := ⟨[0], some 0, [0, 1], [.int W128.zero], some bsR, .none⟩
def MR : Module := ⟨[fnR], tys, some 9⟩

/-- The post row `p - result ≤ 0`, i.e. the result is at least the argument. -/
def postR : SumRow := ⟨TM_PARAM, 0, TM_RESULT, 0, W128.zero, NONE, 0⟩
def wR : FnWitness := ⟨0, [0, 0, 0], [], [], [], [], [], [], [postR], [⟨0, 1, 0, 0⟩], [], [], []⟩

theorem wR_accepted : checkFunc MR wR = .ok ⟨0, [], [], [], [], [], [], [], true, [], [postR]⟩ := okEq_spec (by decide)

/-- The body meets every field of `WF` but `noEntryPred`. -/
theorem wR_only_entry_pred : bsR ≠ [] ∧ ¬ (∀ u, u < bsR.length → 0 ∉ (blockAt bsR u).term.succs) ∧
    (∀ v s1 s2, IsDef bsR v s1 → IsDef bsR v s2 → s1 = s2) ∧
    (∀ b i I v, Reachable bsR b → b < bsR.length → (blockAt bsR b).insts[i]? = some I →
      Opnd.val v ∈ I.args → ∃ s, IsDef bsR v s ∧ DomUse bsR s b i) ∧
    (∀ b v, Reachable bsR b → b < bsR.length → Opnd.val v ∈ (blockAt bsR b).term.opnds →
      ∃ s, IsDef bsR v s ∧ DomUse bsR s b (blockAt bsR b).insts.length) := by
  have h := wfRest_spec (bs := bsR) (by decide)
  exact ⟨by decide, fun h => h 2 (by decide) (by decide), h.1, h.2.1, h.2.2⟩

theorem wR_not_wf : ¬ WF bsR := fun h => wR_only_entry_pred.2.1 h.noEntryPred

def PR : Prog := ⟨MR, fnR, bsR⟩
def σR : Env := bindAll [0] [.int 5] (fun _ => none)

/-- From argument 5 the body returns 0, so `5 - 0 ≤ 0` fails. -/
theorem wR_run (C : CallRel) : Init PR [.int 5] σR ∧ Reach PR C σR (.ret (some (.int 0))) := by
  have hb : ∀ b, BindOk PR 1 (.bool b) := fun b => ⟨1, rfl, ok_bool rfl b⟩
  refine ⟨init_of (B0 := bR0) rfl (paramsOk_cons ⟨0, rfl, ok_u64 rfl (by decide)⟩ paramsOk_nil)
    (frozenAll_cons (frozen_not (t := 0) rfl (notFrozen MR rfl rfl 0 (by decide))) frozenAll_nil), ?_⟩
  have s1 := reach_val (P := PR) (C := C) (σ0 := σR) (B := bR0) (xs := [.int 5, .int 0]) (x := .bool false) (r := 1) .init rfl rfl
    (ev_cons rfl (ev_cons (ev_const rfl (by decide)) ev_nil)) (by simp [instSem]) rfl (hb false)
  have s2 := Reach.step s1 (Step.cbrF (b := 0) (B := bR0) rfl rfl rfl
    ⟨bR2, [], rfl, ja_nil, paramsOk_nil, rfl⟩)
  have s3 := Reach.step s2 (Step.br (b := 2) (B := bR2) rfl rfl
    ⟨bR0, [.int 0], rfl, ja_cons (ja_int rfl rfl (by decide)) ja_nil,
      paramsOk_cons ⟨0, rfl, ok_u64 rfl (by decide)⟩ paramsOk_nil, rfl⟩)
  have s4 := reach_val (B := bR0) (xs := [.int 0, .int 0]) (x := .bool true) (r := 1) s3 rfl rfl
    (ev_cons rfl (ev_cons (ev_const rfl (by decide)) ev_nil)) (by simp [instSem]) rfl (hb true)
  have s5 := Reach.step s4 (Step.cbrT (b := 0) (B := bR0) rfl rfl rfl
    ⟨bR1, [], rfl, ja_nil, paramsOk_nil, rfl⟩)
  exact Reach.step s5 (Step.ret (b := 1) (B := bR1) rfl rfl rfl)

/-- The accepted post row is false of that run. -/
theorem wR_unsound : ¬ ((5 : Int) - 0 ≤ W128.zero.toInt) := by rw [W128.zero_toInt]; decide

end Checked.Examples

import Ptx

namespace PtxThreads.Kernel

open Ptx

def on (t : Thread) (c : Common) : State := { toThread := t, toCommon := c }

def swap (c : Common) : Out → Out
  | .next s => .next (on s.toThread c)
  | .exit s => .exit (on s.toThread c)
  | .ret s => .ret (on s.toThread c)
  | .ask q s => .ask q (on s.toThread c)
  | .stuck w => .stuck w

def live (s : State) : Option Instr :=
  match s.fetch with
  | some (.instr none i) => if i.typed then some i else none
  | some (.instr (some g) i) =>
    if g.typed then match s.pred g.p with
      | some b => if b != g.neg then (if i.typed then some i else none) else none
      | none => none
    else none
  | _ => none

def common : Space → Bool
  | .glob | .shared => true
  | _ => false

inductive Way where
  | rd | wr | rw
deriving DecidableEq, Repr

structure Access where
  way : Way
  sp : Space
  at_ : BitVec 64
  len : Nat
deriving DecidableEq, Repr

def access (e : Env) (s : State) : Instr → Option Access
  | .ld _ sp t ds a => match place e s sp a (t.bytes * ds.length) with
    | .ok (.space _ w) => if common sp then some ⟨.rd, sp, w, t.bytes * ds.length⟩ else none
    | _ => none
  | .st _ sp t a vs => match place e s sp a (t.bytes * vs.length) with
    | .ok (.space _ w) => if common sp then some ⟨.wr, sp, w, t.bytes * vs.length⟩ else none
    | _ => none
  | .atom _ sp _ t _ a _ _ => match place e s sp a t.bytes with
    | .ok (.space _ w) => if common sp then some ⟨.rw, sp, w, t.bytes⟩ else none
    | _ => none
  | _ => none

section

variable (e : Env) (t : Thread) (c c' : Common)

theorem reg_on (r : Reg) : (on t c').reg r = (on t c).reg r := rfl

theorem pred_on (r : Reg) : (on t c').pred r = (on t c).pred r := rfl

theorem symbol_on (n : String) : (on t c').symbol e n = (on t c).symbol e n := rfl

theorem fn_on : (on t c).fn = t.fn := rfl

theorem callers_on : (on t c).callers = t.callers := rfl

theorem opnd_on (ty : Ty) (a : Opnd) : (on t c').opnd e ty a = (on t c).opnd e ty a := by
  cases a <;> rfl

theorem opnds_on (ty : Ty) (as : List Opnd) : opnds e (on t c') ty as = opnds e (on t c) ty as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp only [opnds, opnd_on e t c c', ih]

theorem base_on (b : Base) : (on t c').base e b = (on t c).base e b := by
  cases b <;> rfl

theorem place_on (sp : Space) (a : Addr) (n : Nat) : place e (on t c') sp a n = place e (on t c) sp a n := by
  unfold place
  simp only [base_on e t c c']

theorem live_on : live (on t c') = live (on t c) := rfl

theorem access_on (i : Instr) : access e (on t c') i = access e (on t c) i := by
  cases i <;> simp only [access, place_on e t c c']

theorem setRegs_on (ds : List Reg) (vs : List (BitVec 64)) :
    setRegs (on t c') ds vs = on (setRegs (on t c) ds vs).toThread c' := by
  induction ds generalizing t vs with
  | nil => rfl
  | cons d ds ih =>
    cases vs with
    | nil => rfl
    | cons v vs => exact ih (((on t c).setReg d v).toThread) vs

theorem put_on (d : Reg) (w : Why) (v : Option (BitVec 64)) : (on t c').put d w v = swap c' ((on t c).put d w v) := by
  cases v <;> rfl

theorem run_quiet (i : Instr) (h1 : ∀ o sp ty ds a, i ≠ .ld o sp ty ds a) (h2 : ∀ o sp ty a vs, i ≠ .st o sp ty a vs) :
    run e (on t c') i = swap c' (run e (on t c) i) := by
  cases i
  case ld => exact absurd rfl (h1 _ _ _ _ _)
  case st => exact absurd rfl (h2 _ _ _ _ _)
  case mov ty d a =>
    cases a <;> simp only [run, withOpnd, opnd_on e t c c'] <;> repeat' split
    all_goals rfl
  case ret =>
    by_cases h : t.callers.isEmpty = true
    · have e1 : ∀ c, run e (on t c) .ret = .ret (on t c) := fun _ => ite_eq_left h
      rw [e1, e1]; rfl
    · have e1 : ∀ c, run e (on t c) .ret = .stuck (.unmodeled "ret") := fun _ => ite_eq_right h
      rw [e1, e1]; rfl
  case call r f as =>
    cases f <;> simp only [run, withOpnd, opnd_on e t c c'] <;> repeat' split
    all_goals rfl
  case barSync i n =>
    cases n <;> simp only [run, withOpnd, opnd_on e t c c'] <;> repeat' split
    all_goals rfl
  all_goals
    simp only [run, withOpnd, withPred, opnd_on e t c c', pred_on t c c', place_on e t c c', fn_on]
    try (repeat' split)
    all_goals first | rfl | exact put_on t c c' _ _ _

end

def pick (sp : Space) (c : Common) : Mem := if sp = .shared then c.shr else c.glob

def place_ (sp : Space) (c : Common) (m : Mem) : Common := if sp = .shared then { c with shr := m } else { c with glob := m }

def Alike (P : BitVec 64 → Prop) (m m' : Mem) : Prop := ∀ x, P x → m'.mapped x = m.mapped x ∧ m'.byte x = m.byte x

def Span (a : BitVec 64) (n : Nat) (x : BitVec 64) : Prop := ∃ k, k < n ∧ x = a + BitVec.ofNat 64 k

theorem span_head {a : BitVec 64} {n : Nat} : Span a (n + 1) a := ⟨0, Nat.succ_pos n, by simp⟩

theorem span_shift {a : BitVec 64} {j k n : Nat} (h : j + n ≤ k) {x : BitVec 64} (hx : Span (a + BitVec.ofNat 64 j) n x) :
    Span a k x := by
  obtain ⟨i, hi, rfl⟩ := hx
  exact ⟨j + i, by omega, by rw [BitVec.add_assoc, ← BitVec.ofNat_add]⟩

theorem span_tail {a : BitVec 64} {n : Nat} {x : BitVec 64} (hx : Span (a + 1#64) n x) : Span a (n + 1) x :=
  span_shift (j := 1) (by omega) hx

section

variable {P : BitVec 64 → Prop} {m m' : Mem}

theorem load_alike (h : Alike P m m') {n : Nat} : ∀ {a : BitVec 64}, (∀ x, Span a n x → P x) → m'.load a n = m.load a n := by
  induction n with
  | zero => intro a _; rfl
  | succ n ih =>
    intro a hp
    obtain ⟨h1, h2⟩ := h a (hp a span_head)
    simp only [Mem.load, Mem.get, h1, h2, ih (fun x hx => hp x (span_tail hx))]

theorem loads_alike (h : Alike P m m') (t : Ty) {n : Nat} : ∀ {a : BitVec 64}, (∀ x, Span a (t.bytes * n) x → P x) →
    loads m' t a n = loads m t a n := by
  induction n with
  | zero => intro a _; rfl
  | succ n ih =>
    intro a hp
    simp only [loads]
    rw [load_alike h (fun x hx => hp x (span_shift (j := 0) (n := t.bytes) (by rw [Nat.mul_succ]; omega) (by simpa using hx))),
      ih (fun x hx => hp x (span_shift (j := t.bytes) (n := t.bytes * n) (by rw [Nat.mul_succ]; omega) hx))]

theorem fits_alike (h : Alike P m m') {n : Nat} : ∀ {a : BitVec 64}, (∀ x, Span a n x → P x) → m'.fits a n = m.fits a n := by
  induction n with
  | zero => intro a _; rfl
  | succ n ih =>
    intro a hp
    simp only [Mem.fits, (h a (hp a span_head)).1, ih (fun x hx => hp x (span_tail hx))]

theorem set_alike (h : Alike P m m') (a : BitVec 64) (b : BitVec 8) : Alike P (m.set a b) (m'.set a b) := by
  intro x hx
  obtain ⟨h1, h2⟩ := h x hx
  exact ⟨h1, by simp only [Mem.set, h2]⟩

theorem put_alike (n : Nat) : ∀ {m m' : Mem}, Alike P m m' → ∀ (a v : BitVec 64), Alike P (m.put a n v) (m'.put a n v) := by
  induction n with
  | zero => intro m m' h a v; exact h
  | succ n ih => intro m m' h a v; exact ih (set_alike h _ _) _ _

theorem store_alike (h : Alike P m m') {a v : BitVec 64} {n : Nat} (hp : ∀ x, Span a n x → P x) {m1 : Mem}
    (hs : m.store a n v = some m1) : ∃ m1', m'.store a n v = some m1' ∧ Alike P m1 m1' := by
  unfold Mem.store at hs ⊢
  rw [fits_alike h hp]
  split at hs
  · rename_i hf
    cases hs
    exact ⟨_, ite_eq_left hf, put_alike n h a v⟩
  · cases hs

theorem stores_alike (t : Ty) (vs : List (BitVec 64)) : ∀ {m m' : Mem}, Alike P m m' → ∀ {a : BitVec 64},
    (∀ x, Span a (t.bytes * vs.length) x → P x) → ∀ {m1 : Mem}, stores m t a vs = some m1 →
      ∃ m1', stores m' t a vs = some m1' ∧ Alike P m1 m1' := by
  induction vs with
  | nil => intro m m' h a _ m1 hs; cases hs; exact ⟨m', rfl, h⟩
  | cons v vs ih =>
    intro m m' h a hp m1 hs
    simp only [stores, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨m2, h2, h3⟩ := hs
    obtain ⟨m2', h2', a2⟩ := store_alike h (fun x hx => hp x (span_shift (j := 0) (n := t.bytes)
      (by rw [List.length_cons, Nat.mul_succ]; omega) (by simpa using hx))) h2
    obtain ⟨m3', h3', a3⟩ := ih a2 (fun x hx => hp x (span_shift (j := t.bytes) (n := t.bytes * vs.length)
      (by rw [List.length_cons, Nat.mul_succ]; omega) hx)) h3
    exact ⟨m3', by simp only [stores, Option.bind_eq_bind, h2', Option.bind_some, h3'], a3⟩

end

def Tidy (m : Mem) : Prop := ∀ x, m.mapped x = false → m.byte x = none

theorem fits_span {m : Mem} {n : Nat} : ∀ {a x : BitVec 64}, m.fits a n = true → Span a n x → m.mapped x = true := by
  induction n with
  | zero => rintro a x _ ⟨k, hk, _⟩; cases hk
  | succ n ih =>
    rintro a x h ⟨k, hk, rfl⟩
    simp only [Mem.fits, Bool.and_eq_true] at h
    cases k with
    | zero => simpa using h.1
    | succ k =>
      refine ih h.2 ⟨k, Nat.lt_of_succ_lt_succ hk, ?_⟩
      rw [BitVec.add_assoc]
      congr 1
      rw [Nat.add_comm k 1, BitVec.ofNat_add]

theorem store_tidy {m m1 : Mem} {a v : BitVec 64} {n : Nat} (h : Tidy m) (hs : m.store a n v = some m1) : Tidy m1 := by
  intro x hx
  rw [Mem.mapped_store hs] at hx
  have hf : m.fits a n = true := by
    unfold Mem.store at hs
    split at hs
    · assumption
    · cases hs
  have no : ¬ Span a n x := fun hy => by rw [fits_span hf hy] at hx; cases hx
  exact (Mem.byte_store_other hs (fun k hk e => no ⟨k, hk, e⟩)).trans (h x hx)

theorem stores_tidy (t : Ty) (vs : List (BitVec 64)) : ∀ {m m1 : Mem} {a : BitVec 64}, Tidy m → stores m t a vs = some m1 →
    Tidy m1 := by
  induction vs with
  | nil => intro m m1 a h hs; cases hs; exact h
  | cons v vs ih =>
    intro m m1 a h hs
    simp only [stores, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨m2, h2, h3⟩ := hs
    exact ih (store_tidy h h2) h3

theorem store_rest {m m1 : Mem} {a v : BitVec 64} {n : Nat} (hs : m.store a n v = some m1) :
    m1.mapped = m.mapped ∧ ∀ x, ¬ Span a n x → m1.byte x = m.byte x :=
  ⟨Mem.mapped_store hs, fun _ hx => Mem.byte_store_other hs (fun k hk e => hx ⟨k, hk, e⟩)⟩

theorem stores_rest (t : Ty) (vs : List (BitVec 64)) : ∀ {m m1 : Mem} {a : BitVec 64}, stores m t a vs = some m1 →
    m1.mapped = m.mapped ∧ ∀ x, ¬ Span a (t.bytes * vs.length) x → m1.byte x = m.byte x := by
  induction vs with
  | nil => intro m m1 a hs; cases hs; exact ⟨rfl, fun _ _ => rfl⟩
  | cons v vs ih =>
    intro m m1 a hs
    simp only [stores, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
    obtain ⟨m2, h2, h3⟩ := hs
    obtain ⟨e1, e2⟩ := store_rest h2
    obtain ⟨e3, e4⟩ := ih h3
    refine ⟨e3.trans e1, fun x hx => ?_⟩
    rw [e4 x (fun h => hx (span_shift (j := t.bytes) (n := t.bytes * vs.length)
        (by rw [List.length_cons, Nat.mul_succ]; omega) h)),
      e2 x (fun h => hx (span_shift (j := 0) (n := t.bytes) (by rw [List.length_cons, Nat.mul_succ]; omega) (by simpa using h)))]

theorem step_live {e : Env} {s : State} {i : Instr} (h : live s = some i) : step e s = run e s i := by
  unfold live at h
  unfold step
  split at h
  · rename_i j hf
    split at h
    · rename_i ht; cases h; rw [hf]; exact ite_eq_left ht
    · cases h
  · rename_i g j hf
    split at h
    · rename_i hg
      split at h
      · rename_i b hp
        split at h
        · rename_i hb
          split at h
          · rename_i ht
            cases h
            rw [hf]
            simp only [hg, withPred, hp, hb, exec, ht, ite_true]
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem step_dead {e : Env} {t : Thread} {c : Common} (h : live (on t c) = none) (c' : Common) :
    step e (on t c') = swap c' (step e (on t c)) := by
  unfold live at h
  unfold step
  have hf' : (on t c').fetch = (on t c).fetch := rfl
  rw [hf']
  split at h
  · rename_i j hf
    split at h
    · cases h
    · rename_i ht
      rw [hf]
      simp only [exec, ht]
      rfl
  · rename_i g j hf
    rw [hf]
    split at h
    · rename_i hg
      simp only [hg, ite_true, withPred, pred_on t c c']
      split at h
      · rename_i b hp
        rw [hp]
        split at h
        · rename_i hb
          split at h
          · cases h
          · rename_i ht
            simp only [hb, ite_true, exec, ht]
            rfl
        · rename_i hb
          simp only [hb]
          rfl
      · rename_i hp
        rw [hp]; rfl
    · rename_i hg
      simp only [hg]
      rfl
  · split <;> first | rfl | (rename_i hf; simp_all) 

structure Env extends Ptx.Env where
  frames : Thread → Func → (String → Option (BitVec 64)) × BitVec 64 :=
    fun t f => stackUp (on t ⟨Mem.empty, Mem.empty⟩) f

instance : Coe Env Ptx.Env := ⟨Env.toEnv⟩

def step (e : Env) (s : State) : Out := deep (fun s f => e.frames s.toThread f) e.toEnv s

def calling : Ask → Bool
  | .call _ _ _ | .callAt _ _ _ => true
  | _ => false

def plain : Instr → Bool
  | .ret | .call _ _ _ => false
  | _ => true

theorem returning_ret {s : State} (h : returning s = true) : live s = some .ret := by
  unfold returning at h
  unfold live
  split at h
  · rename_i hf; rw [hf]; rfl
  · rename_i g hf
    rw [hf]
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    cases hp : s.pred g.p with
    | none => rw [hp] at h2; cases h2
    | some b =>
      rw [hp] at h2
      simp only [Option.any_some] at h2
      simp only [h1, hp, h2, ite_true]
      rfl
  · cases h

theorem run_calls {e : Ptx.Env} {s t : State} {i : Instr} {q : Ask} (h : run e s i = .ask q t) (hq : calling q = true) :
    plain i = false := by
  cases i
  case ret => rfl
  case call => rfl
  case mov ty d a =>
    exfalso
    cases a <;> simp only [run, withOpnd, State.set] at h <;> repeat' split at h
    all_goals cases h
    all_goals cases hq
  case barSync i n =>
    exfalso
    cases n <;> simp only [run, withOpnd] at h <;> repeat' split at h
    all_goals cases h
    all_goals cases hq
  all_goals
    exfalso
    simp only [run, withOpnd, withPred, State.set, State.put, execLd, execSt] at h
    repeat' split at h
    all_goals cases h
    all_goals cases hq

theorem go_live {e : Env} {s : State} {i : Instr} (h : live s = some i) (hp : plain i = true) : step e s = run e s i := by
  have hs := step_live (e := e.toEnv) h
  refine (deep_step ?_ ?_ ?_).trans hs
  · cases hr : returning s with
    | false => rfl
    | true => have := returning_ret hr; rw [h] at this; cases this; cases hp
  · intro f as r t hq
    rw [hs] at hq
    have := run_calls hq rfl
    rw [hp] at this; cases this
  · intro f as r t hq
    rw [hs] at hq
    have := run_calls hq rfl
    rw [hp] at this; cases this

theorem ret_step {e : Ptx.Env} {s : State} (h : returning s = true) :
    Ptx.step e s = if s.callers.isEmpty then .ret s else .stuck (.unmodeled "ret") := step_live (returning_ret h)

theorem step_open {e : Env} {s : State} (h : returning s = false) : step e s = match Ptx.step e s with
    | .ask (.call f as r) t => match e.mod.func? f with
      | some f => enter (fun s f => e.frames s.toThread f) t f as r
      | none => .stuck (.noFunc f)
    | .ask (.callAt a as r) t => match e.func a with
      | some f => enter (fun s f => e.frames s.toThread f) t f as r
      | none => .stuck (.undefined "call: no function at the address")
    | o => o := by
  show deep _ _ _ = _
  unfold deep
  rw [ite_eq_right (by rw [h]; exact Bool.false_ne_true)]
  rfl

theorem step_next {e : Env} {s t : State} (h : Ptx.step e s = .next t) : step e s = .next t := by
  cases hr : returning s with
  | true => rw [ret_step hr] at h; split at h <;> cases h
  | false => rw [step_open hr, h]

theorem step_exit {e : Env} {s t : State} (h : Ptx.step e s = .exit t) : step e s = .exit t := by
  cases hr : returning s with
  | true => rw [ret_step hr] at h; split at h <;> cases h
  | false => rw [step_open hr, h]

theorem step_ret {e : Env} {s t : State} (h : Ptx.step e s = .ret t) : step e s = .ret t := by
  cases hr : returning s with
  | true =>
    rw [ret_step hr] at h
    split at h
    · rename_i hc
      cases h
      show deep _ _ _ = _
      unfold deep
      rw [ite_eq_left hr]
      unfold leave
      cases hs : s.callers with
      | nil => rfl
      | cons c cs => rw [hs] at hc; cases hc
    · cases h
  | false => rw [step_open hr, h]

theorem step_ask {e : Env} {s t : State} {q : Ask} (h : Ptx.step e s = .ask q t) (hq : calling q = false) :
    step e s = .ask q t := by
  cases hr : returning s with
  | true => rw [ret_step hr] at h; split at h <;> cases h
  | false => rw [step_open hr, h]; cases q <;> first | rfl | cases hq

theorem enter_no_ask {L : Ptx.Layout} {s t : State} {f : Func} {as : List String} {r : Option String} {q : Ask} :
    enter L s f as r ≠ .ask q t := by
  unfold enter
  repeat' split
  all_goals exact fun h => by cases h

theorem leave_no_ask {s t : State} {q : Ask} : leave s ≠ .ask q t := by
  unfold leave
  repeat' split
  all_goals exact fun h => by cases h

theorem ask_step {e : Env} {s t : State} {q : Ask} (h : step e s = .ask q t) : Ptx.step e s = .ask q t := by
  cases hr : returning s with
  | true =>
    have : leave s = .ask q t := by
      rw [← h]; show _ = deep _ _ _; unfold deep; rw [ite_eq_left hr]
    exact absurd this leave_no_ask
  | false =>
    rw [step_open hr] at h
    split at h
    · split at h
      · exact absurd h enter_no_ask
      · cases h
    · split at h
      · exact absurd h enter_no_ask
      · cases h
    · exact h

theorem pass_swap {s : State} (c' : Common) : ∀ (as : List String) (ps : List ParamDecl),
    passArgs (on s.toThread c') as ps = passArgs s as ps
  | [], [] => rfl
  | a :: as, p :: ps => by
    unfold passArgs
    rw [pass_swap c' as ps]
    rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl

theorem enter_swap {e : Env} {s : State} {f : Func} {as : List String} {r : Option String} (c' : Common) :
    enter (fun s f => e.frames s.toThread f) (on s.toThread c') f as r =
      swap c' (enter (fun s f => e.frames s.toThread f) s f as r) := by
  have hr : retOk (on s.toThread c') r f.head.rets = retOk s r f.head.rets := by
    cases r <;> rcases f.head.rets with _ | ⟨d, _ | _⟩ <;> rfl
  unfold enter
  rw [pass_swap, hr]
  split
  · cases passArgs s as f.head.params with
    | none => rfl
    | some ps =>
      show (match openVars (e.frames s.toThread f).1 s.loc f.vars with | none => _ | some m => _) = _
      cases openVars (e.frames s.toThread f).1 s.loc f.vars <;> rfl
  · rfl

theorem leave_swap (s : State) (c' : Common) : leave (on s.toThread c') = swap c' (leave s) := by
  unfold leave
  show (match s.callers with | [] => _ | c :: cs => _) = _
  cases s.callers with
  | nil => rfl
  | cons c cs =>
    dsimp only
    split
    · show (if s.fn.head.rets.isEmpty = true then _ else _) = _
      split <;> rfl
    · show (match s.fn.head.rets with | [d] => _ | _ => _) = _
      cases s.fn.head.rets with
      | nil => rfl
      | cons d ds =>
        cases ds with
        | cons _ _ => rfl
        | nil =>
          show (match s.param d.name with | some m => _ | none => _) = swap c' (match s.param d.name with | some m => _ | none => _)
          cases s.param d.name <;> rfl
    · rfl

theorem step_swap {e : Env} {t : Thread} {c : Common}
    (h : ∀ c', Ptx.step e (on t c') = swap c' (Ptx.step e (on t c))) (c' : Common) :
    step e (on t c') = swap c' (step e (on t c)) := by
  cases hr : returning (on t c) with
  | true =>
    show deep _ _ _ = swap c' (deep _ _ _)
    unfold deep
    rw [ite_eq_left hr, ite_eq_left (show returning (on t c') = true from hr)]
    exact leave_swap (on t c) c'
  | false =>
    rw [step_open hr, step_open (show returning (on t c') = false from hr), h c']
    cases Ptx.step e.toEnv (on t c) with
    | ask q s =>
      cases q <;> try rfl
      · rename_i f as r
        show (match e.mod.func? f with | some f => _ | none => _) = swap c' (match e.mod.func? f with | some f => _ | none => _)
        cases e.mod.func? f
        · rfl
        · exact enter_swap c'
      · rename_i a as r
        show (match e.func a with | some f => _ | none => _) = swap c' (match e.func a with | some f => _ | none => _)
        cases e.func a
        · rfl
        · exact enter_swap c'
    | _ => rfl

def both (s : State) : Thread × Common := (s.toThread, s.toCommon)

def serve (q : Ask) (s : State) : Option (Thread × Common) :=
  match q with
  | .fence _ | .nanosleep _ => (s.answer q .ok).map both
  | .atom _ sp op t a b x _ =>
    if common sp then
      ((pick sp s.toCommon).load a t.bytes).bind fun old => (op.eval t old b x).bind fun new =>
        ((pick sp s.toCommon).store a t.bytes new).bind fun m => (s.answer q (.val old)).map fun s' =>
          (s'.toThread, place_ sp s.toCommon m)
    else none
  | _ => none

def act (e : Env) (t : Thread) (c : Common) : Option (Thread × Common) :=
  match step e (on t c) with
  | .next s => some (both s)
  | .ask q s => serve q s
  | _ => none

def dummy : Common := ⟨Mem.empty, Mem.empty⟩

def touch (e : Env) (t : Thread) : Option Access := (live (on t dummy)).bind (access e (on t dummy))

def Hit (a : Access) (sp : Space) (x : BitVec 64) : Prop := a.sp = sp ∧ Span a.at_ a.len x

def Reads (e : Env) (t : Thread) (sp : Space) (x : BitVec 64) : Prop :=
  ∃ a, touch e t = some a ∧ a.way ≠ .wr ∧ Hit a sp x

def Writes (e : Env) (t : Thread) (sp : Space) (x : BitVec 64) : Prop :=
  ∃ a, touch e t = some a ∧ a.way ≠ .rd ∧ Hit a sp x

def Neat (c : Common) : Prop := Tidy c.glob ∧ Tidy c.shr

theorem Neat.pick {c : Common} (h : Neat c) (sp : Space) : Tidy (pick sp c) := by
  cases sp <;> first | exact h.2 | exact h.1

theorem Neat.place {c : Common} (h : Neat c) (sp : Space) {m : Mem} (hm : Tidy m) : Neat (place_ sp c m) := by
  cases sp <;> first | exact ⟨h.1, hm⟩ | exact ⟨hm, h.2⟩

def Agree (P : Space → BitVec 64 → Prop) (c c' : Common) : Prop :=
  Alike (P .glob) c.glob c'.glob ∧ Alike (P .shared) c.shr c'.shr

theorem Agree.pick {P : Space → BitVec 64 → Prop} {c c' : Common} (h : Agree P c c') {sp : Space} (hs : common sp = true) :
    Alike (P sp) (pick sp c) (pick sp c') := by
  cases sp <;> first | exact h.1 | exact h.2 | cases hs

theorem touch_live {e : Env} {t : Thread} {c : Common} {i : Instr} (h : live (on t c) = some i) :
    touch e t = access e (on t c) i := by
  have h' : live (on t dummy) = some i := h
  unfold touch
  rw [h', Option.bind_some, access_on e t c dummy]

theorem touch_dead {e : Env} {t : Thread} {c : Common} (h : live (on t c) = none) : touch e t = none := by
  have h' : live (on t dummy) = none := h
  unfold touch
  rw [h', Option.bind_none]

theorem serve_quiet {q : Ask} {t : Thread} {c c' : Common} (h : ∀ o sp op ty a b x d, q ≠ .atom o sp op ty a b x d) :
    serve q (on t c') = (serve q (on t c)).map fun p => (p.1, c') := by
  cases q
  case atom => exact absurd rfl (h _ _ _ _ _ _ _ _)
  all_goals rfl

end PtxThreads.Kernel

import Wasm.VecPlan

set_option autoImplicit false

namespace Wasm

inductive Tree | flat_ (ps : List Part) | within (ps : List Part)

def Part.closed : Part → Bool
  | .do_ is | .when_ is => is.all Instr.open_
  | .either is js => is.all Instr.open_ && js.all Instr.open_

def Tree.flat : Tree → List Instr
  | .flat_ ps => Wasm.flat ps
  | .within ps => .if_ .empty :: (Wasm.flat ps ++ [.end_])

def Tree.walk (most : Nat) : Tree → Cfg → Option Cfg
  | .flat_ ps, c => run most ps c
  | .within ps, ⟨ls, .i32 v :: st, m⟩ => if ps.all Part.closed then (if v ≠ 0 then run most ps ⟨ls, st, m⟩ else some ⟨ls, st, m⟩) else none
  | .within _, _ => none

def goTrees (most : Nat) : List Tree → Cfg → Option Cfg
  | [], c => some c
  | t :: ts, c => (t.walk most c).bind (goTrees most ts)

def leaves (ts : List Tree) : List Instr := ts.flatMap Tree.flat

theorem walk_append (most : Nat) (xs ys : List Tree) : ∀ c, goTrees most (xs ++ ys) c = (goTrees most xs c).bind (goTrees most ys) := by
  induction xs with
  | nil => intro c; rfl
  | cons x xs ih =>
    intro c
    rw [List.cons_append, goTrees, goTrees]
    cases x.walk most c with
    | none => rfl
    | some c => exact ih c

theorem part_seek (c : Array Instr) (p : Part) (hp : p.closed = true) (n pc d : Nat) (e : Option Nat)
    (hc : ∀ j, j < p.flat.length → c[pc + j]? = p.flat[j]?) : seek c (n + p.flat.length) pc d e = seek c n (pc + p.flat.length) d e := by
  cases p with
  | do_ is => exact seek_open c e d is n pc hp hc
  | when_ is =>
    have e1 : (Part.when_ is).flat = [.if_ .empty] ++ is ++ [.end_] := by simp [Part.flat]
    have h0 : c[pc]? = some (.if_ .empty) := by simpa [Part.flat] using hc 0 (by simp [Part.flat])
    have h1 : ∀ j, j < is.length → c[pc + 1 + j]? = is[j]? := by
      have := code_at (by rw [← e1]; exact hc)
      simpa using this
    have h2 : c[pc + 1 + is.length]? = some .end_ := by
      have := code_at (xs := [.if_ .empty] ++ is) (ys := [.end_]) (zs := []) (by rw [List.append_nil, ← e1]; exact hc) 0 (by simp)
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this
    have hl : (Part.when_ is).flat.length = is.length + 2 := by simp [Part.flat]
    rw [hl, show n + (is.length + 2) = ((n + 1) + is.length) + 1 by omega, seek, h0]
    dsimp only
    rw [seek_open c e (d + 1) is (n + 1) (pc + 1) hp h1, seek, h2]
    dsimp only
    rw [ite_eq_right (Nat.succ_ne_zero d), Nat.add_sub_cancel]
    congr 1; omega
  | either is js =>
    have hp' : is.all Instr.open_ = true ∧ js.all Instr.open_ = true := by simpa [Part.closed, Bool.and_eq_true] using hp
    have h0 : c[pc]? = some (.if_ .empty) := by simpa [Part.flat] using hc 0 (by simp [Part.flat])
    obtain ⟨h1, h2, h3, h4⟩ := either_parts hc
    have hl : (Part.either is js).flat.length = is.length + js.length + 3 := by simp [Part.flat]; omega
    rw [hl, show n + (is.length + js.length + 3) = (((n + 1) + js.length + 1) + is.length) + 1 by omega, seek, h0]
    dsimp only
    rw [seek_open c e (d + 1) is _ (pc + 1) hp'.1 h1, seek, h2]
    dsimp only
    rw [ite_eq_right (Nat.succ_ne_zero d), seek_open c e (d + 1) js (n + 1) _ hp'.2 h3, seek, h4]
    dsimp only
    rw [ite_eq_right (Nat.succ_ne_zero d), Nat.add_sub_cancel]
    congr 1; omega

theorem flat_cons (p : Part) (ps : List Part) : flat (p :: ps) = p.flat ++ flat ps := by simp [flat]

theorem code_left {c : Array Instr} {pc : Nat} {xs ys : List Instr} (h : ∀ j, j < (xs ++ ys).length → c[pc + j]? = (xs ++ ys)[j]?) :
    ∀ j, j < xs.length → c[pc + j]? = xs[j]? := fun j hj => by
  rw [h j (by simp; omega), List.getElem?_append_left hj]

theorem code_right {c : Array Instr} {pc : Nat} {xs ys : List Instr} (h : ∀ j, j < (xs ++ ys).length → c[pc + j]? = (xs ++ ys)[j]?) :
    ∀ j, j < ys.length → c[pc + xs.length + j]? = ys[j]? := fun j hj => by
  rw [Nat.add_assoc, h (xs.length + j) (by simp; omega), List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

theorem parts_seek (c : Array Instr) (d : Nat) (e : Option Nat) : ∀ (ps : List Part) (n pc : Nat), ps.all Part.closed = true →
    (∀ j, j < (flat ps).length → c[pc + j]? = (flat ps)[j]?) → seek c (n + (flat ps).length) pc d e = seek c n (pc + (flat ps).length) d e
  | [], _, _, _, _ => rfl
  | p :: ps, n, pc, hp, hc => by
    rw [List.all_cons, Bool.and_eq_true] at hp
    rw [flat_cons] at hc ⊢
    rw [List.length_append, show n + (p.flat.length + (flat ps).length) = (n + (flat ps).length) + p.flat.length by omega,
      part_seek c p hp.1 _ pc d e (code_left hc), parts_seek c d e ps n _ hp.2 (code_right hc)]
    congr 1; omega

theorem within_parts {c : Array Instr} {pc : Nat} {ps : List Part} (hc : ∀ j, j < (Tree.within ps).flat.length → c[pc + j]? = (Tree.within ps).flat[j]?) :
    c[pc]? = some (.if_ .empty) ∧ (∀ j, j < (flat ps).length → c[pc + 1 + j]? = (flat ps)[j]?) ∧ c[pc + 1 + (flat ps).length]? = some .end_ := by
  have e1 : (Tree.within ps).flat = [.if_ .empty] ++ flat ps ++ [.end_] := by simp [Tree.flat]
  refine ⟨by simpa [Tree.flat] using hc 0 (by simp [Tree.flat]), ?_, ?_⟩
  · have := code_at (by rw [← e1]; exact hc)
    simpa using this
  · have := code_at (xs := [.if_ .empty] ++ flat ps) (ys := [.end_]) (zs := []) (by rw [List.append_nil, ← e1]; exact hc) 0 (by simp)
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this

theorem within_span {b : Body} {pc : Nat} {ps : List Part} (ha : ps.all Part.closed = true)
    (hc : ∀ j, j < (Tree.within ps).flat.length → b.code[pc + j]? = (Tree.within ps).flat[j]?) : b.span pc = some ⟨none, pc + 1 + (flat ps).length⟩ := by
  obtain ⟨_, h1, h2⟩ := within_parts hc
  have h3 := in_size h2
  unfold Body.span
  obtain ⟨n, hn⟩ : ∃ n, b.code.size = (n + 1) + (flat ps).length := ⟨b.code.size - (flat ps).length - 1, by omega⟩
  rw [hn, parts_seek b.code 0 none ps (n + 1) (pc + 1) ha h1, seek, h2]
  rfl

def Frame.into (fr : Frame) (st : List Value) (k : Nat) : Frame :=
  { fr with pc := fr.pc + 1, stack := st, labels := ⟨fr.pc + 1 + k + 1, 0, st.length⟩ :: fr.labels }

theorem within_enter {M : Module} {b : Body} {ps : List Part} (ha : ps.all Part.closed = true) {s : State} {fr : Frame} {rest : List Frame} {v : BitVec 32} {st : List Value}
    (h : s.frames = fr :: rest) (hst : fr.stack = .i32 v :: st) (hb : M.body? fr.fn = some b)
    (hc : ∀ j, j < (Tree.within ps).flat.length → b.code[fr.pc + j]? = (Tree.within ps).flat[j]?) :
    step M s = .next { s with frames := (if v ≠ 0 then fr.into st (flat ps).length
      else { fr with pc := fr.pc + 1 + (flat ps).length + 1, stack := st }) :: rest } := by
  rw [step_eq h hb (within_parts hc).1]
  simp only [exec, hst, within_span ha hc]
  by_cases hv : v ≠ 0
  · rw [ite_eq_left hv, ite_eq_left hv]; rfl
  · rw [ite_eq_right hv, ite_eq_right hv]

theorem tree_steps {M : Module} {b : Body} (t : Tree) {s : State} {fr : Frame} {rest : List Frame} {c : Cfg} (h : s.frames = fr :: rest)
    (hb : M.body? fr.fn = some b) (hc : ∀ j, j < t.flat.length → b.code[fr.pc + j]? = t.flat[j]?)
    (hr : t.walk M.mostPages ⟨fr.locals, fr.stack, s.mem⟩ = some c) :
    Steps M s { s with frames := fr.at_ (fr.pc + t.flat.length) c :: rest, mem := c.mem } := by
  cases t with
  | flat_ ps => exact run_steps ps h hb hc hr
  | within ps =>
    cases hst : fr.stack with
    | nil => rw [hst] at hr; cases hr
    | cons v st =>
    rw [hst] at hr
    cases v with
    | i32 v =>
      simp only [Tree.walk] at hr
      by_cases ha : ps.all Part.closed = true
      · rw [ite_eq_left ha] at hr
        have e1 := within_enter ha h hst hb hc
        obtain ⟨_, h1, h2⟩ := within_parts hc
        have hl : fr.pc + (Tree.within ps).flat.length = fr.pc + 1 + (flat ps).length + 1 := by simp [Tree.flat]; omega
        rw [hl]
        by_cases hv : v ≠ 0
        · rw [ite_eq_left hv] at hr e1
          refine .more e1 ?_
          have k := run_steps (M := M) (b := b) ps
            (s := { s with frames := fr.into st (flat ps).length :: rest }) (c := c) rfl hb h1 hr
          refine k.trans (.more ?_ (.here _))
          rw [step_eq (fr := (fr.into st (flat ps).length).at_ (fr.pc + 1 + (flat ps).length) c) (rest := rest) rfl hb h2]
          rfl
        · rw [ite_eq_right hv] at hr e1
          cases hr
          exact .more e1 (.here _)
      · rw [ite_eq_right ha] at hr; cases hr
    | _ => cases hr

theorem walk_steps {M : Module} {b : Body} : ∀ (ts : List Tree) {s : State} {fr : Frame} {rest : List Frame} {c : Cfg},
    s.frames = fr :: rest → M.body? fr.fn = some b → (∀ j, j < (leaves ts).length → b.code[fr.pc + j]? = (leaves ts)[j]?) →
    goTrees M.mostPages ts ⟨fr.locals, fr.stack, s.mem⟩ = some c →
    Steps M s { s with frames := fr.at_ (fr.pc + (leaves ts).length) c :: rest, mem := c.mem }
  | [], s, fr, rest, c, h, hb, hc, hl => line_steps [] h hb hc hl
  | t :: ts, s, fr, rest, c, h, hb, hc, hl => by
    rw [goTrees] at hl
    have hf : leaves (t :: ts) = t.flat ++ leaves ts := by simp [leaves]
    rw [hf] at hc
    cases ho : t.walk M.mostPages ⟨fr.locals, fr.stack, s.mem⟩ with
    | none => rw [ho] at hl; cases hl
    | some d =>
      rw [ho] at hl
      refine (tree_steps t h hb (code_left hc) ho).trans ?_
      have k := walk_steps ts (s := { s with frames := fr.at_ (fr.pc + t.flat.length) d :: rest, mem := d.mem }) (fr := fr.at_ (fr.pc + t.flat.length) d)
        (rest := rest) (c := c) rfl hb (code_right hc) hl
      have e : fr.pc + (leaves (t :: ts)).length = fr.pc + t.flat.length + (leaves ts).length := by rw [hf]; simp; omega
      rw [e]; exact k

def Tree.Halts (most : Nat) (c : Cfg) (is : List Instr) : Tree → Prop
  | .flat_ ps => Stops most ps c is
  | .within ps => ps.all Part.closed = true ∧ ∃ v st, c.stack = .i32 v :: st ∧ v ≠ 0 ∧ Stops most ps ⟨c.locals, st, c.mem⟩ is

def Halts (most : Nat) (ts : List Tree) (c : Cfg) (is : List Instr) : Prop :=
  ∃ pre t post c', ts = pre ++ t :: post ∧ goTrees most pre c = some c' ∧ t.Halts most c' is

theorem Halts.steps {M : Module} {b : Body} {ts : List Tree} {is : List Instr} (ha : is.all Instr.open_ = true) {s : State} {fr : Frame} {rest : List Frame}
    (h : s.frames = fr :: rest) (hb : M.body? fr.fn = some b) (hc : ∀ j, j < (leaves ts).length → b.code[fr.pc + j]? = (leaves ts)[j]?)
    (hr : Halts M.mostPages ts ⟨fr.locals, fr.stack, s.mem⟩ is) :
    ∃ (t : State) (gr : Frame), Steps M s t ∧ t.frames = gr :: rest ∧ gr.fn = fr.fn ∧ t.globals = s.globals ∧ t.left = s.left ∧
      ∀ j, j < is.length → b.code[gr.pc + j]? = is[j]? := by
  obtain ⟨pre, t, post, c, rfl, h2, h3⟩ := hr
  have hf : leaves (pre ++ t :: post) = leaves pre ++ (t.flat ++ leaves post) := by simp [leaves]
  rw [hf] at hc
  have k := walk_steps pre h hb (code_left hc) h2
  have hw := code_left (code_right hc)
  cases t with
  | flat_ ps =>
    obtain ⟨u, gr, q1, q2, q3, q4, q5, q6⟩ := Stops.steps (s := { s with frames := fr.at_ (fr.pc + (leaves pre).length) c :: rest, mem := c.mem })
      (fr := fr.at_ (fr.pc + (leaves pre).length) c) ha rfl hb hw h3
    exact ⟨u, gr, k.trans q1, q2, q3, q4, q5, q6⟩
  | within ps =>
    obtain ⟨hcl, v, st, e1, e2, e3⟩ := h3
    have e4 := within_enter (s := { s with frames := fr.at_ (fr.pc + (leaves pre).length) c :: rest, mem := c.mem }) (fr := fr.at_ (fr.pc + (leaves pre).length) c) hcl rfl e1 hb hw
    rw [ite_eq_left e2] at e4
    obtain ⟨u, gr, q1, q2, q3, q4, q5, q6⟩ := Stops.steps (b := b) ha (rest := rest)
      (fr := (fr.at_ (fr.pc + (leaves pre).length) c).into st (flat ps).length)
      (s := { s with frames := (fr.at_ (fr.pc + (leaves pre).length) c).into st (flat ps).length :: rest, mem := c.mem }) rfl hb (within_parts hw).2.1 e3
    exact ⟨u, gr, k.trans (.more e4 q1), q2, q3, q4, q5, q6⟩

end Wasm

import Wasm.VecChecked
import Wasm.VecFltCmp

set_option autoImplicit false

namespace Wasm

inductive Nest
  | done
  | do_ (is : List Instr) (k : Nest)
  | when_ (a k : Nest)
  | fork (a b k : Nest)

namespace Nest

def flat : Nest → List Instr
  | .done => []
  | .do_ is k => is ++ k.flat
  | .when_ a k => [.if_ .empty] ++ (a.flat ++ ([.end_] ++ k.flat))
  | .fork a b k => [.if_ .empty] ++ (a.flat ++ ([.else_] ++ (b.flat ++ ([.end_] ++ k.flat))))

def closed : Nest → Bool
  | .done => true
  | .do_ is k => is.all Instr.open_ && k.closed
  | .when_ a k => a.closed && k.closed
  | .fork a b k => a.closed && b.closed && k.closed

def run (most : Nat) : Nest → Cfg → Option Cfg
  | .done, c => some c
  | .do_ is k, c => (line most is c).bind (k.run most)
  | .when_ a k, ⟨ls, .i32 v :: st, m⟩ => if a.closed then (if v ≠ 0 then (a.run most ⟨ls, st, m⟩).bind (k.run most) else k.run most ⟨ls, st, m⟩) else none
  | .when_ _ _, _ => none
  | .fork a b k, ⟨ls, .i32 v :: st, m⟩ => if a.closed && b.closed then (if v ≠ 0 then a.run most ⟨ls, st, m⟩ else b.run most ⟨ls, st, m⟩).bind (k.run most) else none
  | .fork _ _ _, _ => none

def Meets (most : Nat) : Nest → Cfg → (Cfg → Prop) → Prop
  | .done, c, P => P c
  | .do_ is k, c, P => Wasm.Meets most is c fun d => k.Meets most d P
  | .when_ a k, c, P => a.closed = true ∧ ∃ v st, c.stack = .i32 v :: st ∧
      (v ≠ 0 → a.Meets most ⟨c.locals, st, c.mem⟩ fun d => k.Meets most d P) ∧ (v = 0 → k.Meets most ⟨c.locals, st, c.mem⟩ P)
  | .fork a b k, c, P => a.closed = true ∧ b.closed = true ∧ ∃ v st, c.stack = .i32 v :: st ∧
      (v ≠ 0 → a.Meets most ⟨c.locals, st, c.mem⟩ fun d => k.Meets most d P) ∧ (v = 0 → b.Meets most ⟨c.locals, st, c.mem⟩ fun d => k.Meets most d P)

abbrev At (c : Array Instr) (pc : Nat) (xs : List Instr) : Prop := ∀ j, j < xs.length → c[pc + j]? = xs[j]?

theorem one_at {c : Array Instr} {pc : Nat} {i : Instr} (h : At c pc [i]) : c[pc]? = some i := by simpa using h 0 (by simp)

theorem when_at {c : Array Instr} {pc : Nat} {a k : Nest} (h : At c pc (Nest.when_ a k).flat) :
    c[pc]? = some (.if_ .empty) ∧ At c (pc + 1) a.flat ∧ c[pc + 1 + a.flat.length]? = some .end_ ∧ At c (pc + 1 + a.flat.length + 1) k.flat :=
  ⟨one_at (code_left h), code_left (code_right h), one_at (code_left (code_right (code_right h))), code_right (code_right (code_right h))⟩

theorem fork_at {c : Array Instr} {pc : Nat} {a b k : Nest} (h : At c pc (Nest.fork a b k).flat) :
    c[pc]? = some (.if_ .empty) ∧ At c (pc + 1) a.flat ∧ c[pc + 1 + a.flat.length]? = some .else_ ∧ At c (pc + 1 + a.flat.length + 1) b.flat ∧
      c[pc + 1 + a.flat.length + 1 + b.flat.length]? = some .end_ ∧ At c (pc + 1 + a.flat.length + 1 + b.flat.length + 1) k.flat :=
  ⟨one_at (code_left h), code_left (code_right h), one_at (code_left (code_right (code_right h))), code_left (code_right (code_right (code_right h))),
    one_at (code_left (code_right (code_right (code_right (code_right h))))), code_right (code_right (code_right (code_right (code_right h))))⟩

theorem when_len (a k : Nest) : (Nest.when_ a k).flat.length = 1 + a.flat.length + 1 + k.flat.length := by simp [flat]; omega
theorem fork_len (a b k : Nest) : (Nest.fork a b k).flat.length = 1 + a.flat.length + 1 + b.flat.length + 1 + k.flat.length := by simp [flat]; omega

theorem nest_seek (c : Array Instr) (e : Option Nat) : ∀ (t : Nest) (n pc d : Nat), t.closed = true → At c pc t.flat → seek c (n + t.flat.length) pc d e = seek c n (pc + t.flat.length) d e := by
  intro t
  induction t with
  | done => intro n pc d _ _; rfl
  | do_ is k ih =>
    intro n pc d ht hc
    rw [closed, Bool.and_eq_true] at ht
    rw [flat, List.length_append, show n + (is.length + k.flat.length) = (n + k.flat.length) + is.length by omega, seek_open c e d is _ pc ht.1 (code_left hc), ih n _ d ht.2 (code_right hc)]
    congr 1; omega
  | when_ a k iha ihk =>
    intro n pc d ht hc
    rw [closed, Bool.and_eq_true] at ht
    obtain ⟨h0, h1, h2, h3⟩ := when_at hc
    rw [when_len, show n + (1 + a.flat.length + 1 + k.flat.length) = ((n + k.flat.length) + 1 + a.flat.length) + 1 by omega, seek, h0]
    dsimp only
    rw [iha _ _ (d + 1) ht.1 h1, seek, h2]
    dsimp only
    rw [ite_eq_right (Nat.succ_ne_zero d), Nat.add_sub_cancel, ihk n _ d ht.2 h3]
    congr 1; omega
  | fork a b k iha ihb ihk =>
    intro n pc d ht hc
    rw [closed, Bool.and_eq_true, Bool.and_eq_true] at ht
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := fork_at hc
    rw [fork_len, show n + (1 + a.flat.length + 1 + b.flat.length + 1 + k.flat.length) = (((n + k.flat.length) + 1 + b.flat.length) + 1 + a.flat.length) + 1 by omega, seek, h0]
    dsimp only
    rw [iha _ _ (d + 1) ht.1.1 h1, seek, h2]
    dsimp only
    rw [ite_eq_right (Nat.succ_ne_zero d), ihb _ _ (d + 1) ht.1.2 h3, seek, h4]
    dsimp only
    rw [ite_eq_right (Nat.succ_ne_zero d), Nat.add_sub_cancel, ihk n _ d ht.2 h5]
    congr 1; omega

theorem when_span {b : Body} {pc : Nat} {a k : Nest} (ha : a.closed = true) (hc : At b.code pc (Nest.when_ a k).flat) : b.span pc = some ⟨none, pc + 1 + a.flat.length⟩ := by
  obtain ⟨_, h1, h2, _⟩ := when_at hc
  have h3 := in_size h2
  unfold Body.span
  obtain ⟨n, hn⟩ : ∃ n, b.code.size = (n + 1) + a.flat.length := ⟨b.code.size - a.flat.length - 1, by omega⟩
  rw [hn, nest_seek b.code none a (n + 1) (pc + 1) 0 ha h1, seek, h2]
  rfl

theorem fork_span {b : Body} {pc : Nat} {a c k : Nest} (ha : a.closed = true) (hd : c.closed = true) (hc : At b.code pc (Nest.fork a c k).flat) :
    b.span pc = some ⟨some (pc + 1 + a.flat.length), pc + 1 + a.flat.length + 1 + c.flat.length⟩ := by
  obtain ⟨_, h1, h2, h3, h4, _⟩ := fork_at hc
  have h5 := in_size h4
  unfold Body.span
  obtain ⟨n, hn⟩ : ∃ n, b.code.size = ((n + 1) + c.flat.length + 1) + a.flat.length := ⟨b.code.size - a.flat.length - c.flat.length - 2, by omega⟩
  rw [hn, nest_seek b.code none a _ (pc + 1) 0 ha h1, seek, h2]
  dsimp only
  rw [ite_eq_left rfl, nest_seek b.code _ c (n + 1) (pc + 1 + a.flat.length + 1) 0 hd h3, seek, h4]
  rfl

theorem bind_every {M : Module} {P Q : State → Prop} {s : State} (h : Every M P s) (k : ∀ t, P t → Every M Q t) : Every M Q s := by
  induction h with
  | here h => exact k _ h
  | next e _ ih => exact .next e ih
  | ask e hx _ ih => exact .ask e hx fun v t hv => ih v t hv

section

variable {M : Module} {b : Body}

def Ends (P : Cfg → Prop) (s : State) (fr : Frame) (rest : List Frame) (n : Nat) (t : State) : Prop := ∃ c, P c ∧ t = { s with frames := fr.at_ (fr.pc + n) c :: rest, mem := c.mem }

theorem every : ∀ (t : Nest) {P : Cfg → Prop} {s : State} {fr : Frame} {rest : List Frame}, s.frames = fr :: rest → M.body? fr.fn = some b → At b.code fr.pc t.flat →
    t.Meets M.mostPages ⟨fr.locals, fr.stack, s.mem⟩ P → Every M (Ends P s fr rest t.flat.length) s := by
  intro t
  induction t with
  | done => intro P s fr rest h hb hc hm; exact Wasm.Meets.every [] h hb hc hm
  | do_ is k ih =>
    intro P s fr rest h hb hc hm
    refine bind_every (Wasm.Meets.every is h hb (code_left hc) hm) ?_
    rintro _ ⟨c, hk, rfl⟩
    refine bind_every (ih (s := { s with frames := fr.at_ (fr.pc + is.length) c :: rest, mem := c.mem }) (fr := fr.at_ (fr.pc + is.length) c) rfl hb (code_right hc) hk) ?_
    rintro _ ⟨d, hd, rfl⟩
    refine .here ⟨d, hd, ?_⟩
    rw [flat, List.length_append, ← Nat.add_assoc]; rfl
  | when_ a k iha ihk =>
    intro P s fr rest h hb hc hm
    obtain ⟨ha, v, st, hst, h1, h2⟩ := hm
    obtain ⟨c0, c1, c2, c3⟩ := when_at hc
    have hs := when_span ha hc
    obtain ⟨fn, pc, arity, locals, stack, labels⟩ := fr
    dsimp only at *
    subst hst
    have last : ∀ c : Cfg, k.Meets M.mostPages c P → Every M (Ends P s ⟨fn, pc, arity, locals, .i32 v :: st, labels⟩ rest (Nest.when_ a k).flat.length)
        { s with frames := ⟨fn, pc + 1 + a.flat.length + 1, arity, c.locals, c.stack, labels⟩ :: rest, mem := c.mem } := by
      intro c hk
      refine bind_every (ihk (s := { s with frames := ⟨fn, pc + 1 + a.flat.length + 1, arity, c.locals, c.stack, labels⟩ :: rest, mem := c.mem })
        (fr := ⟨fn, pc + 1 + a.flat.length + 1, arity, c.locals, c.stack, labels⟩) rfl hb c3 hk) ?_
      rintro _ ⟨d, hd, rfl⟩
      refine .here ⟨d, hd, ?_⟩
      rw [when_len, show pc + (1 + a.flat.length + 1 + k.flat.length) = pc + 1 + a.flat.length + 1 + k.flat.length by omega]; rfl
    by_cases hv : v ≠ 0
    · have e1 : step M s = .next { s with frames := ⟨fn, pc + 1, arity, locals, st, ⟨pc + 1 + a.flat.length + 1, 0, st.length⟩ :: labels⟩ :: rest } := by
        rw [step_eq h hb c0]
        simp only [exec, hs]
        rw [ite_eq_left hv]; rfl
      refine .next e1 (bind_every (iha (s := { s with frames := ⟨fn, pc + 1, arity, locals, st, ⟨pc + 1 + a.flat.length + 1, 0, st.length⟩ :: labels⟩ :: rest })
        (fr := ⟨fn, pc + 1, arity, locals, st, ⟨pc + 1 + a.flat.length + 1, 0, st.length⟩ :: labels⟩) rfl hb c1 (h1 hv)) ?_)
      rintro _ ⟨c, hk, rfl⟩
      refine .next ?_ (last c hk)
      rw [step_eq rfl hb c2]
      rfl
    · have e1 : step M s = .next { s with frames := ⟨fn, pc + 1 + a.flat.length + 1, arity, locals, st, labels⟩ :: rest } := by
        rw [step_eq h hb c0]
        simp only [exec, hs]
        rw [ite_eq_right hv]
      exact .next e1 (last ⟨locals, st, s.mem⟩ (h2 (by simpa using hv)))
  | fork a c k iha ihc ihk =>
    intro P s fr rest h hb hc hm
    obtain ⟨ha, hd, v, st, hst, h1, h2⟩ := hm
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := fork_at hc
    have hs := fork_span ha hd hc
    obtain ⟨fn, pc, arity, locals, stack, labels⟩ := fr
    dsimp only at *
    subst hst
    let L : Label := ⟨pc + 1 + a.flat.length + 1 + c.flat.length + 1, 0, st.length⟩
    have last : ∀ e : Cfg, k.Meets M.mostPages e P → Every M (Ends P s ⟨fn, pc, arity, locals, .i32 v :: st, labels⟩ rest (Nest.fork a c k).flat.length)
        { s with frames := ⟨fn, pc + 1 + a.flat.length + 1 + c.flat.length + 1, arity, e.locals, e.stack, labels⟩ :: rest, mem := e.mem } := by
      intro e hk
      refine bind_every (ihk (s := { s with frames := ⟨fn, pc + 1 + a.flat.length + 1 + c.flat.length + 1, arity, e.locals, e.stack, labels⟩ :: rest, mem := e.mem })
        (fr := ⟨fn, pc + 1 + a.flat.length + 1 + c.flat.length + 1, arity, e.locals, e.stack, labels⟩) rfl hb c5 hk) ?_
      rintro _ ⟨d, hd, rfl⟩
      refine .here ⟨d, hd, ?_⟩
      rw [fork_len, show pc + (1 + a.flat.length + 1 + c.flat.length + 1 + k.flat.length) = pc + 1 + a.flat.length + 1 + c.flat.length + 1 + k.flat.length by omega]; rfl
    by_cases hv : v ≠ 0
    · have e1 : step M s = .next { s with frames := ⟨fn, pc + 1, arity, locals, st, L :: labels⟩ :: rest } := by
        rw [step_eq h hb c0]
        simp only [exec, hs]
        rw [ite_eq_left hv]; rfl
      refine .next e1 (bind_every (iha (s := { s with frames := ⟨fn, pc + 1, arity, locals, st, L :: labels⟩ :: rest })
        (fr := ⟨fn, pc + 1, arity, locals, st, L :: labels⟩) rfl hb c1 (h1 hv)) ?_)
      rintro _ ⟨e, hk, rfl⟩
      refine .next ?_ (last e hk)
      rw [step_eq rfl hb c2]
      rfl
    · have e1 : step M s = .next { s with frames := ⟨fn, pc + 1 + a.flat.length + 1, arity, locals, st, L :: labels⟩ :: rest } := by
        rw [step_eq h hb c0]
        simp only [exec, hs]
        rw [ite_eq_right hv]; rfl
      refine .next e1 (bind_every (ihc (s := { s with frames := ⟨fn, pc + 1 + a.flat.length + 1, arity, locals, st, L :: labels⟩ :: rest })
        (fr := ⟨fn, pc + 1 + a.flat.length + 1, arity, locals, st, L :: labels⟩) rfl hb c3 (h2 (by simpa using hv))) ?_)
      rintro _ ⟨e, hk, rfl⟩
      refine .next ?_ (last e hk)
      rw [step_eq rfl hb c4]
      rfl

end

end Nest

end Wasm

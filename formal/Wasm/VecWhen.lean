import Wasm.VecMore

set_option autoImplicit false

namespace Wasm

def Instr.open_ : Instr → Bool | .block _ | .loop _ | .if_ _ | .else_ | .end_ => false | _ => true

inductive Part | do_ (is : List Instr) | when_ (is : List Instr) | either (is js : List Instr)

def Part.flat : Part → List Instr
  | .do_ is => is
  | .when_ is => .if_ .empty :: (is ++ [.end_])
  | .either is js => .if_ .empty :: (is ++ .else_ :: (js ++ [.end_]))

def Part.run (most : Nat) : Part → Cfg → Option Cfg
  | .do_ is, c => line most is c
  | .when_ is, ⟨ls, .i32 v :: st, m⟩ => if is.all Instr.open_ then (if v ≠ 0 then line most is ⟨ls, st, m⟩ else some ⟨ls, st, m⟩) else none
  | .when_ _, _ => none
  | .either is js, ⟨ls, .i32 v :: st, m⟩ => if is.all Instr.open_ && js.all Instr.open_ then line most (if v ≠ 0 then is else js) ⟨ls, st, m⟩ else none
  | .either _ _, _ => none

def run (most : Nat) : List Part → Cfg → Option Cfg
  | [], c => some c
  | p :: ps, c => (p.run most c).bind (run most ps)

def flat (ps : List Part) : List Instr := ps.flatMap Part.flat

theorem run_append (most : Nat) (xs ys : List Part) : ∀ c, run most (xs ++ ys) c = (run most xs c).bind (run most ys) := by
  induction xs with
  | nil => intro c; rfl
  | cons x xs ih =>
    intro c
    rw [List.cons_append, run, run]
    cases x.run most c with
    | none => rfl
    | some c => exact ih c

theorem run_cons {most : Nat} {p : Part} {ps : List Part} {c c' : Cfg} (h : p.run most c = some c') : run most (p :: ps) c = run most ps c' := by
  rw [run, h]; rfl

theorem run_do {most : Nat} {is : List Instr} {ps : List Part} {c c' : Cfg} (h : line most is c = some c') : run most (.do_ is :: ps) c = run most ps c' :=
  run_cons h

theorem run_one (most : Nat) (is : List Instr) (c : Cfg) : run most [.do_ is] c = line most is c := by
  show (line most is c).bind (run most []) = _
  cases line most is c <;> rfl

theorem seek_open (c : Array Instr) (e : Option Nat) (d : Nat) : ∀ (is : List Instr) (n pc : Nat), is.all Instr.open_ = true →
    (∀ j, j < is.length → c[pc + j]? = is[j]?) → seek c (n + is.length) pc d e = seek c n (pc + is.length) d e
  | [], n, pc, _, _ => rfl
  | i :: is, n, pc, ha, hc => by
    rw [List.all_cons, Bool.and_eq_true] at ha
    have h0 : c[pc]? = some i := by simpa using hc 0 (by simp)
    have k := seek_open c e d is n (pc + 1) ha.2 (fun j hj => by
      have := hc (j + 1) (by simp; omega)
      rw [show pc + 1 + j = pc + (j + 1) by omega, this]; rfl)
    have e1 : pc + (i :: is).length = pc + 1 + is.length := by simp; omega
    rw [e1, ← k, List.length_cons, ← Nat.add_assoc, seek, h0]
    have h1 := ha.1
    cases i <;> first | rfl | cases h1

theorem when_span {b : Body} {pc : Nat} {is : List Instr} (ha : is.all Instr.open_ = true)
    (hc : ∀ j, j < (Part.when_ is).flat.length → b.code[pc + j]? = (Part.when_ is).flat[j]?) : b.span pc = some ⟨none, pc + 1 + is.length⟩ := by
  have h1 : ∀ j, j < is.length → b.code[pc + 1 + j]? = is[j]? := by
    intro j hj
    have := hc (j + 1) (by simp [Part.flat]; omega)
    rw [show pc + 1 + j = pc + (j + 1) by omega, this]
    simp only [Part.flat, List.getElem?_cons_succ]
    exact List.getElem?_append_left hj
  have h2 : b.code[pc + 1 + is.length]? = some .end_ := by
    have := hc (is.length + 1) (by simp [Part.flat])
    rw [show pc + 1 + is.length = pc + (is.length + 1) by omega, this]
    simp [Part.flat]
  have h3 : pc + 1 + is.length < b.code.size := by
    rcases Nat.lt_or_ge (pc + 1 + is.length) b.code.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at h2; cases h2
  unfold Body.span
  obtain ⟨n, hn⟩ : ∃ n, b.code.size = (n + 1) + is.length := ⟨b.code.size - is.length - 1, by omega⟩
  rw [hn, seek_open b.code none 0 is (n + 1) (pc + 1) ha h1, seek, h2]
  rfl

theorem code_at {c : Array Instr} {pc : Nat} {xs ys zs : List Instr} (h : ∀ j, j < (xs ++ ys ++ zs).length → c[pc + j]? = (xs ++ ys ++ zs)[j]?) :
    ∀ j, j < ys.length → c[pc + xs.length + j]? = ys[j]? := by
  intro j hj
  rw [Nat.add_assoc, h (xs.length + j) (by simp; omega), List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

theorem in_size {c : Array Instr} {i : Nat} {x : Instr} (h : c[i]? = some x) : i < c.size := by
  rcases Nat.lt_or_ge i c.size with k | k
  · exact k
  · rw [Array.getElem?_eq_none k] at h; cases h

theorem either_parts {c : Array Instr} {pc : Nat} {is js : List Instr} (hc : ∀ j, j < (Part.either is js).flat.length → c[pc + j]? = (Part.either is js).flat[j]?) :
    (∀ j, j < is.length → c[pc + 1 + j]? = is[j]?) ∧ c[pc + 1 + is.length]? = some .else_ ∧
      (∀ j, j < js.length → c[pc + 1 + is.length + 1 + j]? = js[j]?) ∧ c[pc + 1 + is.length + 1 + js.length]? = some .end_ := by
  have e : (Part.either is js).flat = [.if_ .empty] ++ is ++ ([.else_] ++ js ++ [.end_]) := by simp [Part.flat]
  have e2 : (Part.either is js).flat = ([.if_ .empty] ++ is) ++ [.else_] ++ (js ++ [.end_]) := by simp [Part.flat]
  have e3 : (Part.either is js).flat = ([.if_ .empty] ++ is ++ [.else_]) ++ js ++ [.end_] := by simp [Part.flat]
  have e4 : (Part.either is js).flat = ([.if_ .empty] ++ is ++ [.else_] ++ js) ++ [.end_] ++ [] := by simp [Part.flat]
  refine ⟨fun j hj => ?_, ?_, fun j hj => ?_, ?_⟩
  · have := code_at (by rw [← e]; exact hc) j hj
    simpa using this
  · have := code_at (by rw [← e2]; exact hc) 0 (by simp)
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this
  · have := code_at (by rw [← e3]; exact hc) j hj
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this
  · have := code_at (by rw [← e4]; exact hc) 0 (by simp)
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using this

theorem either_span {b : Body} {pc : Nat} {is js : List Instr} (ha : is.all Instr.open_ = true) (hj : js.all Instr.open_ = true)
    (hc : ∀ j, j < (Part.either is js).flat.length → b.code[pc + j]? = (Part.either is js).flat[j]?) :
    b.span pc = some ⟨some (pc + 1 + is.length), pc + 1 + is.length + 1 + js.length⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := either_parts hc
  have h5 := in_size h4
  unfold Body.span
  obtain ⟨n, hn⟩ : ∃ n, b.code.size = ((n + 1) + js.length + 1) + is.length := ⟨b.code.size - is.length - js.length - 2, by omega⟩
  rw [hn, seek_open b.code none 0 is _ (pc + 1) ha h1, seek, h2]
  dsimp only
  rw [ite_eq_left rfl, seek_open b.code _ 0 js (n + 1) (pc + 1 + is.length + 1) hj h3, seek, h4]
  rfl

theorem part_steps {M : Module} {b : Body} (p : Part) {s : State} {fr : Frame} {rest : List Frame} {c : Cfg} (h : s.frames = fr :: rest)
    (hb : M.body? fr.fn = some b) (hc : ∀ j, j < p.flat.length → b.code[fr.pc + j]? = p.flat[j]?)
    (hr : p.run M.mostPages ⟨fr.locals, fr.stack, s.mem⟩ = some c) :
    Steps M s { s with frames := fr.at_ (fr.pc + p.flat.length) c :: rest, mem := c.mem } := by
  cases p with
  | do_ is => exact line_steps is h hb hc hr
  | when_ is =>
    obtain ⟨fn, pc, arity, locals, stack, labels⟩ := fr
    dsimp only at *
    cases stack with
    | nil => cases hr
    | cons v st =>
    cases v with
    | i32 v =>
      simp only [Part.run] at hr
      by_cases ha : is.all Instr.open_ = true
      · rw [ite_eq_left ha] at hr
        have hs := when_span ha hc
        have h0 : b.code[pc]? = some (.if_ .empty) := by simpa [Part.flat] using hc 0 (by simp [Part.flat])
        have hl : pc + (Part.when_ is).flat.length = pc + 1 + is.length + 1 := by simp [Part.flat]; omega
        rw [hl]
        by_cases hv : v ≠ 0
        · rw [ite_eq_left hv] at hr
          have e1 : step M s = .next { s with frames := ⟨fn, pc + 1, arity, locals, st, ⟨pc + 1 + is.length + 1, 0, st.length⟩ :: labels⟩ :: rest } := by
            rw [step_eq h hb h0]
            simp only [exec, hs]
            rw [ite_eq_left hv]; rfl
          refine .more e1 ?_
          have k := line_steps (M := M) (b := b) is (s := { s with frames := ⟨fn, pc + 1, arity, locals, st, ⟨pc + 1 + is.length + 1, 0, st.length⟩ :: labels⟩ :: rest })
            (c := c) rfl hb (fun j hj => by
              have := hc (j + 1) (by simp [Part.flat]; omega)
              show b.code[pc + 1 + j]? = _
              rw [show pc + 1 + j = pc + (j + 1) by omega, this]
              simp only [Part.flat, List.getElem?_cons_succ]
              exact List.getElem?_append_left hj) hr
          refine k.trans (.more ?_ (.here _))
          have h2 : b.code[pc + 1 + is.length]? = some .end_ := by
            have := hc (is.length + 1) (by simp [Part.flat])
            rw [show pc + 1 + is.length = pc + (is.length + 1) by omega, this]
            simp [Part.flat]
          rw [step_eq rfl hb h2]
          rfl
        · rw [ite_eq_right hv] at hr
          cases hr
          refine .more ?_ (.here _)
          rw [step_eq h hb h0]
          simp only [exec, hs]
          rw [ite_eq_right hv]
          cases s; cases h; rfl
      · rw [ite_eq_right ha] at hr; cases hr
    | _ => cases hr
  | either is js =>
    obtain ⟨fn, pc, arity, locals, stack, labels⟩ := fr
    dsimp only at *
    cases stack with
    | nil => cases hr
    | cons v st =>
    cases v with
    | i32 v =>
      simp only [Part.run] at hr
      by_cases ha : (is.all Instr.open_ && js.all Instr.open_) = true
      · rw [ite_eq_left ha] at hr
        rw [Bool.and_eq_true] at ha
        have hs := either_span ha.1 ha.2 hc
        obtain ⟨h1, h2, h3, h4⟩ := either_parts hc
        have h0 : b.code[pc]? = some (.if_ .empty) := by simpa [Part.flat] using hc 0 (by simp [Part.flat])
        have hl : pc + (Part.either is js).flat.length = pc + 1 + is.length + 1 + js.length + 1 := by simp [Part.flat]; omega
        rw [hl]
        by_cases hv : v ≠ 0
        · rw [ite_eq_left hv] at hr
          have e1 : step M s = .next { s with frames := ⟨fn, pc + 1, arity, locals, st, ⟨pc + 1 + is.length + 1 + js.length + 1, 0, st.length⟩ :: labels⟩ :: rest } := by
            rw [step_eq h hb h0]
            simp only [exec, hs]
            rw [ite_eq_left hv]; rfl
          refine .more e1 ?_
          have k := line_steps (M := M) (b := b) is
            (s := { s with frames := ⟨fn, pc + 1, arity, locals, st, ⟨pc + 1 + is.length + 1 + js.length + 1, 0, st.length⟩ :: labels⟩ :: rest })
            (c := c) rfl hb h1 hr
          refine k.trans (.more ?_ (.here _))
          rw [step_eq rfl hb h2]
          rfl
        · rw [ite_eq_right hv] at hr
          have e1 : step M s = .next { s with frames := ⟨fn, pc + 1 + is.length + 1, arity, locals, st,
              ⟨pc + 1 + is.length + 1 + js.length + 1, 0, st.length⟩ :: labels⟩ :: rest } := by
            rw [step_eq h hb h0]
            simp only [exec, hs]
            rw [ite_eq_right hv]; rfl
          refine .more e1 ?_
          have k := line_steps (M := M) (b := b) js
            (s := { s with frames := ⟨fn, pc + 1 + is.length + 1, arity, locals, st, ⟨pc + 1 + is.length + 1 + js.length + 1, 0, st.length⟩ :: labels⟩ :: rest })
            (c := c) rfl hb h3 hr
          refine k.trans (.more ?_ (.here _))
          rw [step_eq rfl hb h4]
          rfl
      · rw [ite_eq_right ha] at hr; cases hr
    | _ => cases hr

theorem run_steps {M : Module} {b : Body} : ∀ (ps : List Part) {s : State} {fr : Frame} {rest : List Frame} {c : Cfg},
    s.frames = fr :: rest → M.body? fr.fn = some b → (∀ j, j < (flat ps).length → b.code[fr.pc + j]? = (flat ps)[j]?) →
    run M.mostPages ps ⟨fr.locals, fr.stack, s.mem⟩ = some c →
    Steps M s { s with frames := fr.at_ (fr.pc + (flat ps).length) c :: rest, mem := c.mem }
  | [], s, fr, rest, c, h, hb, hc, hl => line_steps [] h hb hc hl
  | p :: ps, s, fr, rest, c, h, hb, hc, hl => by
    rw [run] at hl
    have hf : flat (p :: ps) = p.flat ++ flat ps := by simp [flat]
    cases ho : p.run M.mostPages ⟨fr.locals, fr.stack, s.mem⟩ with
    | none => rw [ho] at hl; cases hl
    | some d =>
      rw [ho] at hl
      refine (part_steps p h hb (fun j hj => ?_) ho).trans ?_
      · rw [hc j (by rw [hf]; simp; omega), hf]; exact List.getElem?_append_left hj
      · have k := run_steps ps (s := { s with frames := fr.at_ (fr.pc + p.flat.length) d :: rest, mem := d.mem }) (fr := fr.at_ (fr.pc + p.flat.length) d)
          (rest := rest) (c := c) rfl hb (fun j hj => by
            have := hc (p.flat.length + j) (by rw [hf]; simp; omega)
            rw [show (fr.at_ (fr.pc + p.flat.length) d).pc + j = fr.pc + (p.flat.length + j) by simp only [Frame.at_]; omega, this, hf,
              List.getElem?_append_right (by omega)]
            congr 1; omega) hl
        have e : fr.pc + (flat (p :: ps)).length = fr.pc + p.flat.length + (flat ps).length := by rw [hf]; simp; omega
        rw [e]; exact k

end Wasm

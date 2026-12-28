import Wasm.VecCode

set_option autoImplicit false

namespace Wasm

structure Cfg where
  locals : List Value
  stack : List Value
  mem : Memory

def one (most : Nat) (i : Instr) (c : Cfg) : Option Cfg :=
  match i, c.stack with
  | .localGet x, st => (c.locals[x]?).map fun v => { c with stack := v :: st }
  | .localSet x, v :: st => if x < c.locals.length then some { c with stack := st, locals := c.locals.set x v } else none
  | .localTee x, v :: st => if x < c.locals.length then some { c with stack := v :: st, locals := c.locals.set x v } else none
  | i, st => match plain most i st c.mem with
    | .ok st m => some { c with stack := st, mem := m }
    | _ => none

def line (most : Nat) : List Instr → Cfg → Option Cfg
  | [], c => some c
  | i :: is, c => (one most i c).bind (line most is)

theorem line_append (most : Nat) (xs ys : List Instr) : ∀ c, line most (xs ++ ys) c = (line most xs c).bind (line most ys) := by
  induction xs with
  | nil => intro c; rfl
  | cons x xs ih =>
    intro c
    rw [List.cons_append, line, line]
    cases one most x c with
    | none => rfl
    | some c => exact ih c

def Frame.at_ (fr : Frame) (pc : Nat) (c : Cfg) : Frame := { fr with pc := pc, stack := c.stack, locals := c.locals }

def follow (s : State) (fr : Frame) (rest : List Frame) : Eff → Out
  | .ok st m => .next { s with frames := fr.go st :: rest, mem := m }
  | .trap k => .trap k
  | .stuck w => .stuck w
  | .ask q k => .ask q fun v => (k v).map fun p => { s with frames := fr.go p.1 :: rest, mem := p.2 }

theorem one_step {M : Module} {s : State} {fr : Frame} {rest : List Frame} {b : Body} {i : Instr} {c : Cfg}
    (h : s.frames = fr :: rest) (hb : M.body? fr.fn = some b) (hi : b.code[fr.pc]? = some i)
    (ho : one M.mostPages i ⟨fr.locals, fr.stack, s.mem⟩ = some c) :
    step M s = .next { s with frames := fr.at_ (fr.pc + 1) c :: rest, mem := c.mem } := by
  rw [step_eq h hb hi]
  have key : ∀ {st : List Value} {m : Memory}, plain M.mostPages i fr.stack s.mem = .ok st m →
      exec M b s fr rest i = .next { s with frames := fr.go st :: rest, mem := m } := by
    intro st m hp
    cases i <;> first
      | exact Eq.trans (b := follow s fr rest (plain M.mostPages _ fr.stack s.mem)) rfl (congrArg (follow s fr rest) hp)
      | (exfalso; revert hp; generalize fr.stack = t; intro hp; cases t <;> cases hp)
  have rest_ : ∀ {o : Option Cfg}, o = some c → (match plain M.mostPages i fr.stack s.mem with
      | .ok st m => some { locals := fr.locals, stack := st, mem := m } | _ => none) = o →
      exec M b s fr rest i = .next { s with frames := fr.at_ (fr.pc + 1) c :: rest, mem := c.mem } := by
    intro o e1 e2
    subst e1
    cases hp : plain M.mostPages i fr.stack s.mem with
    | ok st m => rw [hp] at e2; cases e2; rw [key hp]; rfl
    | trap k => rw [hp] at e2; cases e2
    | ask q k => rw [hp] at e2; cases e2
    | stuck w => rw [hp] at e2; cases e2
  cases i with
  | localGet x =>
    simp only [one] at ho
    simp only [exec]
    cases hx : fr.locals[x]? with
    | none => rw [hx] at ho; cases ho
    | some v => rw [hx] at ho; cases ho; rfl
  | localSet x =>
    cases hs : fr.stack with
    | nil => rw [hs] at ho; simp only [one, plain] at ho; cases ho
    | cons v st =>
      rw [hs] at ho
      simp only [one] at ho
      simp only [exec, hs]
      split at ho
      · rename_i hx; cases ho; rw [ite_eq_left hx]; rfl
      · cases ho
  | localTee x =>
    cases hs : fr.stack with
    | nil => rw [hs] at ho; simp only [one, plain] at ho; cases ho
    | cons v st =>
      rw [hs] at ho
      simp only [one] at ho
      simp only [exec, hs]
      split at ho
      · rename_i hx; cases ho; rw [ite_eq_left hx]; rfl
      · cases ho
  | _ => exact rest_ ho rfl

theorem line_steps {M : Module} {b : Body} : ∀ (is : List Instr) {s : State} {fr : Frame} {rest : List Frame} {c : Cfg},
    s.frames = fr :: rest → M.body? fr.fn = some b → (∀ j, j < is.length → b.code[fr.pc + j]? = is[j]?) →
    line M.mostPages is ⟨fr.locals, fr.stack, s.mem⟩ = some c →
    Steps M s { s with frames := fr.at_ (fr.pc + is.length) c :: rest, mem := c.mem }
  | [], s, fr, rest, c, h, _, _, hl => by
    cases hl
    have e : { s with frames := fr.at_ (fr.pc + ([] : List Instr).length) ⟨fr.locals, fr.stack, s.mem⟩ :: rest, mem := s.mem } = s := by
      cases s; cases h; rfl
    rw [e]; exact .here s
  | i :: is, s, fr, rest, c, h, hb, hc, hl => by
    rw [line] at hl
    cases ho : one M.mostPages i ⟨fr.locals, fr.stack, s.mem⟩ with
    | none => rw [ho] at hl; cases hl
    | some d =>
      rw [ho] at hl
      have h0 := hc 0 (by simp)
      refine .more (one_step h hb (by simpa using h0) ho) ?_
      have k := line_steps is (s := { s with frames := fr.at_ (fr.pc + 1) d :: rest, mem := d.mem }) (fr := fr.at_ (fr.pc + 1) d)
        (rest := rest) (c := c) rfl hb (fun j hj => by
          have := hc (j + 1) (by simp; omega)
          rw [show (fr.at_ (fr.pc + 1) d).pc + j = fr.pc + (j + 1) by simp only [Frame.at_]; omega, this]; rfl) hl
      have e : fr.pc + (i :: is).length = fr.pc + 1 + is.length := by simp; omega
      rw [e]; exact k

namespace VecIr

open Lanes

def opNumber (op : VecOp) : Option Nat := (List.range 0x115).find? fun n => decide (Vec.plainOp n = some op)

theorem opNumber_plain {op : VecOp} {n : Nat} (h : opNumber op = some n) : Vec.plainOp n = some op := by
  have := List.find?_some h
  exact of_decide_eq_true this

end VecIr

def Term.code (args : Nat → List Instr) : Term → Option (List Instr)
  | .arg i => some (args i)
  | .const v => some [.vec (.const v)]
  | .op1 op a => do
    let x ← a.code args
    let n ← VecIr.opNumber op
    if op.one then some (x ++ [.vec (.plain n)]) else none
  | .op2 op a b => do
    let x ← a.code args
    let y ← b.code args
    let n ← VecIr.opNumber op
    if op.two then some (x ++ y ++ [.vec (.plain n)]) else none
  | .shift s op a k => do
    let x ← a.code args
    let n ← VecIr.opNumber (.shift s op)
    if k < 2 ^ 32 then some (x ++ [.i32Const (BitVec.ofNat 32 k), .vec (.plain n)]) else none
  | .select a b c => do
    let x ← a.code args
    let y ← b.code args
    let z ← c.code args
    some (x ++ y ++ z ++ [.vec (.plain 0x52)])
  | .shuffle ls a b => do
    let x ← a.code args
    let y ← b.code args
    if Vec.lanesOk ls then some (x ++ y ++ [.vec (.shuffle ls)]) else none

theorem line_vec (most : Nat) (v : Vec) (c : Cfg) {st : List Value} {m : Memory} (h : v.exec c.stack c.mem = .ok st m) :
    line most [.vec v] c = some { c with stack := st, mem := m } := by
  simp only [line, one, plain, h, Option.bind_some]

theorem line_get {most : Nat} {x : Nat} {c : Cfg} {v : Value} (h : c.locals[x]? = some v) :
    line most [.localGet x] c = some { c with stack := v :: c.stack } := by
  simp only [line, one, h, Option.map_some, Option.bind_some]

theorem Term.runs (most : Nat) {args : Nat → List Instr} {ρ : Nat → BitVec 128} {ls : List Value} {m : Memory}
    (hargs : ∀ i st, line most (args i) ⟨ls, st, m⟩ = some ⟨ls, .v128 (ρ i) :: st, m⟩) :
    ∀ (t : Term) {is : List Instr} (st : List Value), t.code args = some is →
      line most is ⟨ls, st, m⟩ = some ⟨ls, .v128 (t.eval ρ) :: st, m⟩ := by
  intro t
  induction t with
  | arg i => intro is st h; cases h; exact hargs i st
  | const v => intro is st h; cases h; exact line_vec most _ _ (Term.exec_const (ρ := ρ) v st m)
  | op1 op a ih =>
    intro is st h
    simp only [Term.code, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, n, hn, h⟩ := h
    split at h
    · rename_i ho; cases h
      rw [line_append, ih st hx, Option.bind_some]
      exact line_vec most _ _ (Term.exec_op1 (VecIr.opNumber_plain hn) ho a st m)
    · cases h
  | op2 op a b iha ihb =>
    intro is st h
    simp only [Term.code, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, n, hn, h⟩ := h
    split at h
    · rename_i ho; cases h
      rw [line_append, line_append, iha st hx, Option.bind_some, ihb _ hy, Option.bind_some]
      exact line_vec most _ _ (Term.exec_op2 (VecIr.opNumber_plain hn) ho a b st m)
    · cases h
  | shift s op a k ih =>
    intro is st h
    simp only [Term.code, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, n, hn, h⟩ := h
    split at h
    · rename_i hk; cases h
      rw [line_append, ih st hx, Option.bind_some]
      have e := Term.exec_shift (VecIr.opNumber_plain hn) (ρ := ρ) a (BitVec.ofNat 32 k) st m
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at e
      simp only [line, one, plain, Option.bind_some]
      rw [e]; rfl
    · cases h
  | select a b c iha ihb ihc =>
    intro is st h
    simp only [Term.code, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, z, hz, h⟩ := h
    cases h
    rw [line_append, line_append, line_append, iha st hx, Option.bind_some, ihb _ hy, Option.bind_some, ihc _ hz, Option.bind_some]
    exact line_vec most _ _ (Term.exec_select a b c st m)
  | shuffle ls' a b iha ihb =>
    intro is st h
    simp only [Term.code, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    split at h
    · rename_i ho; cases h
      rw [line_append, line_append, iha st hx, Option.bind_some, ihb _ hy, Option.bind_some]
      exact line_vec most _ _ (Term.exec_shuffle ho a b st m)
    · cases h

end Wasm

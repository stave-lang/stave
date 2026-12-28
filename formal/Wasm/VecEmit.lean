import Wasm.VecRun

set_option autoImplicit false

namespace Wasm

def Term.coded : Term → Bool
  | .arg _ | .const _ => true
  | .op1 op a => a.coded && op.one && (VecIr.opNumber op).isSome
  | .op2 op a b => a.coded && b.coded && op.two && (VecIr.opNumber op).isSome
  | .shift s op a k => a.coded && decide (k < 2 ^ 32) && (VecIr.opNumber (.shift s op)).isSome
  | .select a b c => a.coded && b.coded && c.coded
  | .shuffle ls a b => a.coded && b.coded && Vec.lanesOk ls

theorem Term.coded_code (args : Nat → List Instr) : ∀ t : Term, t.coded = true → ∃ is, t.code args = some is := by
  intro t
  induction t with
  | arg i => intro _; exact ⟨_, rfl⟩
  | const v => intro _; exact ⟨_, rfl⟩
  | op1 op a ih =>
    intro h
    simp only [Term.coded, Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨h1, h2⟩, n, h3⟩ := h
    obtain ⟨x, hx⟩ := ih h1
    exact ⟨_, by simp only [Term.code, hx, h3, h2, ite_true, Option.bind_eq_bind, Option.bind_some]; rfl⟩
  | op2 op a b iha ihb =>
    intro h
    simp only [Term.coded, Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨h1, h4⟩, h2⟩, n, h3⟩ := h
    obtain ⟨x, hx⟩ := iha h1
    obtain ⟨y, hy⟩ := ihb h4
    exact ⟨_, by simp only [Term.code, hx, hy, h3, h2, ite_true, Option.bind_eq_bind, Option.bind_some]; rfl⟩
  | shift s op a k ih =>
    intro h
    simp only [Term.coded, Bool.and_eq_true, Option.isSome_iff_exists, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, n, h3⟩ := h
    obtain ⟨x, hx⟩ := ih h1
    exact ⟨_, by simp only [Term.code, hx, h3, Option.bind_eq_bind, Option.bind_some]; rw [ite_eq_left h2]⟩
  | select a b c iha ihb ihc =>
    intro h
    simp only [Term.coded, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨x, hx⟩ := iha h1
    obtain ⟨y, hy⟩ := ihb h2
    obtain ⟨z, hz⟩ := ihc h3
    exact ⟨_, by simp only [Term.code, hx, hy, hz, Option.bind_eq_bind, Option.bind_some]; rfl⟩
  | shuffle ls a b iha ihb =>
    intro h
    simp only [Term.coded, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨x, hx⟩ := iha h1
    obtain ⟨y, hy⟩ := ihb h2
    exact ⟨_, by simp only [Term.code, hx, hy, h3, ite_true, Option.bind_eq_bind, Option.bind_some]; rfl⟩

namespace VecIr

open Lanes
open Ir (LaneOp TrapKind)

def allCoded : Option Term → Bool | none => true | some t => t.coded

theorem code2_coded (g : Bool) (s : Shape) (o : LaneOp) : allCoded (code2 g s o) = true := by
  cases g <;> cases s <;> cases o <;> decide +kernel

theorem code1_coded (g : Bool) (s : Shape) (o : LaneOp) : allCoded (code1 g s o) = true := by
  cases g <;> cases s <;> cases o <;> decide +kernel

theorem codeCmp_coded (g : Bool) (s : Shape) (o : LaneOp) : allCoded (codeCmp g s o) = true := by
  cases g <;> cases s <;> cases o <;> decide +kernel

theorem codeWide_coded (g : Bool) (s : Shape) (hs : s ≠ .b64) (o : LaneOp) : allCoded (codeWide g s o) = true := by
  cases g <;> cases s <;> first | exact absurd rfl hs | (cases o <;> decide +kernel)

theorem codeMul_coded (g : Bool) (s : Shape) (hs : s ≠ .b64) (o : LaneOp) : allCoded (codeMul g s o) = true := by
  cases g <;> cases s <;> first | exact absurd rfl hs | (cases o <;> decide +kernel)

end VecIr

def Body.has (b : Body) (pc : Nat) (is : List Instr) : Prop := ∀ j, j < is.length → b.code[pc + j]? = is[j]?

theorem Term.steps {M : Module} {b : Body} {args : Nat → List Instr} {ρ : Nat → BitVec 128} {t : Term} (ht : t.coded = true)
    {s : State} {fr : Frame} {rest : List Frame} (h : s.frames = fr :: rest) (hb : M.body? fr.fn = some b)
    (ha : ∀ i st, line M.mostPages (args i) ⟨fr.locals, st, s.mem⟩ = some ⟨fr.locals, .v128 (ρ i) :: st, s.mem⟩) :
    ∃ is, t.code args = some is ∧ (b.has fr.pc is →
      Steps M s { s with frames := { fr with pc := fr.pc + is.length, stack := .v128 (t.eval ρ) :: fr.stack } :: rest }) := by
  obtain ⟨is, hi⟩ := t.coded_code args ht
  exact ⟨is, hi, fun hc => line_steps is h hb hc (t.runs M.mostPages ha fr.stack hi)⟩

namespace VecIr

open Lanes
open Ir (LaneOp TrapKind)

def gets (x y : Nat) (i : Nat) : List Instr := [.localGet (if i = 0 then x else y)]

theorem gets_line {most x y : Nat} {ls : List Value} {a b : BitVec 128} (hx : ls[x]? = some (.v128 a)) (hy : ls[y]? = some (.v128 b))
    (m : Memory) (i : Nat) (st : List Value) : line most (gets x y i) ⟨ls, st, m⟩ = some ⟨ls, .v128 (two a b i) :: st, m⟩ := by
  unfold gets
  cases i with
  | zero => exact line_get hx
  | succ i => exact line_get hy

theorem steps2 {M : Module} {b : Body} {T : Ir.Types} {ks : List Ir.Key} {o : LaneOp} {t : Term} (ht : t.coded = true)
    {s : State} {fr : Frame} {rest : List Frame} (h : s.frames = fr :: rest) (hb : M.body? fr.fn = some b) {x y : Nat} {u v : BitVec 128}
    (hx : fr.locals[x]? = some (.v128 u)) (hy : fr.locals[y]? = some (.v128 v))
    (hs : Ir.Soft.lane T o ks [.bits (bytesOf u), .bits (bytesOf v)] = .ok (bytesOf (t.eval (two u v)))) :
    ∃ is r, t.code (gets x y) = some is ∧ Ir.Soft.lane T o ks [.bits (bytesOf u), .bits (bytesOf v)] = .ok (bytesOf r) ∧
      (b.has fr.pc is → Steps M s { s with frames := { fr with pc := fr.pc + is.length, stack := .v128 r :: fr.stack } :: rest }) := by
  obtain ⟨is, h1, h2⟩ := Term.steps ht h hb (gets_line hx hy s.mem)
  exact ⟨is, _, h1, hs, h2⟩

theorem code2_steps {M : Module} {b : Body} {T : Ir.Types} {k : Ir.Key} {g : Bool} {sh : Shape} {o : LaneOp} {t : Term}
    (ho : code2 g sh o = some t) (hk : Ir.Soft.shape T k = ⟨laneTy g sh, sh.count⟩)
    {s : State} {fr : Frame} {rest : List Frame} (h : s.frames = fr :: rest) (hb : M.body? fr.fn = some b) {x y : Nat} {u v : BitVec 128}
    (hx : fr.locals[x]? = some (.v128 u)) (hy : fr.locals[y]? = some (.v128 v)) :
    ∃ is r, t.code (gets x y) = some is ∧ Ir.Soft.lane T o [k, k, k] [.bits (bytesOf u), .bits (bytesOf v)] = .ok (bytesOf r) ∧
      (b.has fr.pc is → Steps M s { s with frames := { fr with pc := fr.pc + is.length, stack := .v128 r :: fr.stack } :: rest }) :=
  steps2 (by have := code2_coded g sh o; rw [ho] at this; exact this) h hb hx hy (code2_sound ho hk u v)

end VecIr

end Wasm

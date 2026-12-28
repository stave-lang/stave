import Wasm.VecKept

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp)

def Uniform (op : Term → Term → Term) : Prop := ∀ (ρ : Nat → BitVec 128) (a b : Term), (op a b).eval ρ = (op (.arg 0) (.arg 1)).eval (two (a.eval ρ) (b.eval ρ))

theorem uniform_op2 (o : VecOp) : Uniform (.op2 o) := fun _ _ _ => rfl

theorem uniform_minMax (g : Bool) (s : Shape) (less : Bool) : Uniform (minMax g s less) := by
  intro ρ a b
  cases g <;> cases s <;> cases less <;> rfl

theorem reduceTerm_uniform {g : Bool} {s : Shape} {o : LaneOp} {op : Term → Term → Term} (h : reduceTerm g s o = some op) : Uniform op := by
  cases o <;> simp only [reduceTerm] at h <;> first | contradiction | cases h
  all_goals first | exact uniform_op2 _ | exact uniform_minMax _ _ _

theorem fold_eval {s : Shape} {op : Term → Term → Term} (hu : Uniform op) : ∀ (k : Nat) (t : Term) (ρ : Nat → BitVec 128),
    (fold s op k t).eval ρ = (fold s op k (.arg 0)).eval (two (t.eval ρ) (t.eval ρ))
  | 0, _, _ => rfl
  | k + 1, t, ρ => by
    have e : (op t (.shuffle (octets s (turned s (2 ^ k))) t t)).eval ρ = (op (.arg 0) (.shuffle (octets s (turned s (2 ^ k))) (.arg 0) (.arg 0))).eval (two (t.eval ρ) (t.eval ρ)) :=
      (hu ρ t _).trans (hu (two (t.eval ρ) (t.eval ρ)) (.arg 0) (.shuffle (octets s (turned s (2 ^ k))) (.arg 0) (.arg 0))).symm
    rw [fold, fold, fold_eval hu k (op t _) ρ, fold_eval hu k (op (.arg 0) _) (two _ _), e]

def foldList (s : Shape) (op : Term → Term → Term) (x y : Nat) : Nat → Option (List Instr)
  | 0 => some []
  | k + 1 => ((Term.shuffle (octets s (turned s (2 ^ k))) (.arg 0) (.arg 0)).code (gets x x)).bind fun p => ((op (.arg 0) (.arg 1)).code (gets x y)).bind fun q =>
    (foldList s op x y k).map fun r => p ++ ([.localSet y] ++ (q ++ ([.localSet x] ++ r)))

theorem fold_line {most : Nat} {st : List Value} {m : Memory} {s : Shape} {op : Term → Term → Term} (hu : Uniform op) {x y : Nat} (hxy : x ≠ y) : ∀ (k : Nat) {ls : List Value} {v : BitVec 128} {is : List Instr},
    ls[x]? = some (.v128 v) → y < ls.length → foldList s op x y k = some is →
    ∃ ls', line most is ⟨ls, st, m⟩ = some ⟨ls', st, m⟩ ∧ ls'.length = ls.length ∧ ls'[x]? = some (.v128 ((fold s op k (.arg 0)).eval (two v v))) ∧ ∀ i, i ≠ x → i ≠ y → ls'[i]? = ls[i]?
  | 0, ls, v, is, hx, hy, hc => by cases hc; exact ⟨ls, rfl, rfl, hx, fun _ _ _ => rfl⟩
  | k + 1, ls, v, is, hx, hy, hc => by
    simp only [foldList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
    obtain ⟨p, hp, q, hq, r, hr, rfl⟩ := hc
    have hxl : x < ls.length := (List.getElem?_eq_some_iff.mp hx).1
    let w := (Term.shuffle (octets s (turned s (2 ^ k))) (.arg 0) (.arg 0)).eval (two v v)
    let u := (op (.arg 0) (.arg 1)).eval (two v w)
    obtain ⟨ls', h1, h2, h3, h4⟩ := fold_line hu hxy k (ls := (ls.set y (.v128 w)).set x (.v128 u)) (v := u) (is := r) (List.getElem?_set_self (by rw [List.length_set]; exact hxl))
      (by rw [List.length_set, List.length_set]; exact hy) hr
    refine ⟨ls', ?_, by rw [h2, List.length_set, List.length_set], ?_, fun i hi hj => by rw [h4 i hi hj, List.getElem?_set_ne (Ne.symm hi), List.getElem?_set_ne (Ne.symm hj)]⟩
    · rw [line_append, Term.runs most (gets_line hx hx m) _ st hp, Option.bind_some, line_append, line_set hy, Option.bind_some, line_append,
        Term.runs most (gets_line (a := v) (b := w) (by rw [List.getElem?_set_ne hxy.symm]; exact hx) (List.getElem?_set_self hy) m) _ st hq, Option.bind_some, line_append,
        line_set (by rw [List.length_set]; exact hxl), Option.bind_some]
      exact h1
    · have e : u = (op (.arg 0) (.shuffle (octets s (turned s (2 ^ k))) (.arg 0) (.arg 0))).eval (two v v) := (hu (two v v) (.arg 0) (.shuffle (octets s (turned s (2 ^ k))) (.arg 0) (.arg 0))).symm
      rw [h3, fold, fold_eval hu k (op _ _), e]

theorem reduceTerm_line {most : Nat} {ls st : List Value} {m : Memory} {T : Ir.Types} {kr k : Ir.Key} {g : Bool} {s : Shape} {o : LaneOp} {op : Term → Term → Term} (ho : reduceTerm g s o = some op)
    (hr : Ir.Soft.shape T kr = ⟨laneTy g s, 1⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) {x y : Nat} (hxy : x ≠ y) {a : BitVec 128} {is : List Instr} (hx : ls[x]? = some (.v128 a)) (hy : y < ls.length)
    (hc : foldList s op x y (lanesLog s) = some is) :
    ∃ ls' v, line most is ⟨ls, st, m⟩ = some ⟨ls', st, m⟩ ∧ ls'.length = ls.length ∧ ls'[x]? = some (.v128 v) ∧
      Ir.Soft.lane T o [kr, k] [.bits (bytesOf a)] = .ok (Ir.bytes s.bytes (at_ s v 0).toNat) := by
  obtain ⟨ls', h1, h2, h3, _⟩ := fold_line (most := most) (st := st) (m := m) (reduceTerm_uniform ho) hxy (lanesLog s) hx hy hc
  exact ⟨ls', _, h1, h2, h3, reduceTerm_sound ho hr hk a⟩

end Wasm.VecIr

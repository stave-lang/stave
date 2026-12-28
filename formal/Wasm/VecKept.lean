import Wasm.VecPairs
import Wasm.VecProg

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes

section

variable {T : Ir.Types} {k kb : Ir.Key} {g : Bool} {s : Shape} {most : Nat} {ls st : List Value} {m : Memory}

def three (a b r : BitVec 128) : Nat → BitVec 128 | 0 => a | 1 => b | _ => r

def gets3 (x y r : Nat) : Nat → List Instr | 0 => [.localGet x] | 1 => [.localGet y] | _ => [.localGet r]

def bareTerm (add : Bool) (s : Shape) : Term := .op2 (.bin s (if add then .add else .sub)) (.arg 0) (.arg 1)

def keptTerm (g add : Bool) (s : Shape) : Term :=
  if g then
    .select (.op2 .xor (.shift s .shrS (.arg 0) (s.bits - 1)) (.const (splat s (BitVec.ofInt _ (tyOf true s.bits).hi)))) (.arg 2)
      (.shift s .shrS (if add then .op2 .and (.op2 .xor (.arg 0) (.arg 2)) (.op2 .xor (.arg 1) (.arg 2)) else .op2 .and (.op2 .xor (.arg 0) (.arg 1)) (.op2 .xor (.arg 0) (.arg 2))) (s.bits - 1))
  else if add then .op2 .or (.arg 2) (relTerm false s .ltU (.arg 2) (.arg 0)) else .op2 .and (.arg 2) (relTerm false s .geU (.arg 0) (.arg 1))

theorem kept_eval (g add : Bool) (s : Shape) (a b : BitVec 128) :
    (keptTerm g add s).eval (three a b ((bareTerm add s).eval (two a b))) = (carried g add s (.arg 0) (.arg 1)).eval (two a b) := by
  cases g <;> cases add <;> cases s <;> rfl

def keptCode (g add : Bool) (s : Shape) (x y r : Nat) : Option (List Instr) :=
  ((bareTerm add s).code (gets x y)).bind fun p => ((keptTerm g add s).code (gets3 x y r)).map fun q => p ++ (.localSet r :: q)

theorem kept_coded (g add : Bool) (s : Shape) (x y r : Nat) : (keptCode g add s x y r).isSome = true := by
  cases g <;> cases add <;> cases s <;> rfl

theorem gets3_line {x y r : Nat} {a b c : BitVec 128} (hx : ls[x]? = some (.v128 a)) (hy : ls[y]? = some (.v128 b)) (hr : ls[r]? = some (.v128 c)) :
    ∀ i st, line most (gets3 x y r i) ⟨ls, st, m⟩ = some ⟨ls, .v128 (three a b c i) :: st, m⟩
  | 0, st => line_get (c := ⟨ls, st, m⟩) hx
  | 1, st => line_get (c := ⟨ls, st, m⟩) hy
  | _ + 2, st => line_get (c := ⟨ls, st, m⟩) hr

theorem keptSat_line (add : Bool) {x y r : Nat} {a b : BitVec 128} {is : List Instr} (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (hx : ls[x]? = some (.v128 a)) (hy : ls[y]? = some (.v128 b))
    (hr : r < ls.length) (hrx : r ≠ x) (hry : r ≠ y) (hc : keptCode g add s x y r = some is) :
    ∃ w res, line most is ⟨ls, st, m⟩ = some ⟨ls.set r (.v128 w), .v128 res :: st, m⟩ ∧
      Ir.Soft.lane T (if add then .vecAddSat else .vecSubSat) [k, k, k] [.bits (bytesOf a), .bits (bytesOf b)] = .ok (bytesOf res) := by
  unfold keptCode at hc
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hc
  obtain ⟨p, hp, q, hq, rfl⟩ := hc
  refine ⟨(bareTerm add s).eval (two a b), _, ?_, carried_sound add hk a b⟩
  rw [line_append, Term.runs most (gets_line hx hy m) (bareTerm add s) st hp, Option.bind_some]
  show line most ([.localSet r] ++ q) _ = _
  rw [line_append, line_set hr, Option.bind_some, ← kept_eval g add s a b]
  exact Term.runs most (gets3_line (by rw [List.getElem?_set_ne hrx]; exact hx) (by rw [List.getElem?_set_ne hry]; exact hy) (List.getElem?_set_self hr)) (keptTerm g add s) st hq

theorem shiftLocal_line (left : Bool) {x y c : Nat} {a : BitVec 128} {n : BitVec 32} {z : Int} (hn : opNumber (.shift s (shiftOf g left)) = some c) (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩)
    (hb : (Ir.Soft.shape T kb).n = 1) (hx : ls[x]? = some (.v128 a)) (hy : ls[y]? = some (.i32 n)) (h1 : 0 ≤ z) (h2 : z < s.bits) (h3 : n.toNat % s.bits = z.toNat) :
    ∃ res, line most [.localGet x, .localGet y, .vec (.plain c)] ⟨ls, st, m⟩ = some ⟨ls, .v128 res :: st, m⟩ ∧
      Ir.Soft.lane T (if left then .vecShl else .vecShr) [k, k, kb] [.bits (bytesOf a), .int z] = .ok (bytesOf res) := by
  refine ⟨_, ?_, shift_sound left hk hb a z h1 h2 h3⟩
  rw [line_cons (line_get (c := ⟨ls, st, m⟩) hx), line_cons (line_get (c := ⟨ls, _, m⟩) hy)]
  exact line_vec most _ _ (Term.exec_shift (opNumber_plain hn) (ρ := two a a) (.arg 0) n st m)

end

end Wasm.VecIr

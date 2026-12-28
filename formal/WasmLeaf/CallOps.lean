import WasmLeaf.Sem

namespace WasmLeaf.Path
open Ir (IT Types Ty Val Key Op Act Fixed Tables)
open Wasm (Value IntTy)

def countOp : Ir.Total → Option Wasm.IntUn
  | .clz => some .clz
  | .ctz => some .ctz
  | .popcount => some .popcnt
  | _ => none

def countP (T : Types) (t : Ty) (o : Ir.Total) (as : List Arg) : Option (Sh × Tm) :=
  match countOp o, as, kind T t with
  | some u, [(.int it, [s])], some (.int it') =>
    if it = it' ∧ (it.bits = 64 ∨ it.bits = 32) then some (.int it, mkUn (wd it.bits) u s.tm) else none
  | _, _, _ => none

def counted (u : Wasm.IntUn) (n x : Nat) : Nat :=
  match u with
  | .clz => ((Ir.bitsOf n x).reverse.takeWhile (!·)).length
  | .ctz => ((Ir.bitsOf n x).takeWhile (!·)).length
  | .popcnt => ((Ir.bitsOf n x).filter id).length

theorem counted_le (u : Wasm.IntUn) (n x : Nat) : counted u n x ≤ n := by
  have h : (Ir.bitsOf n x).length = n := by simp [Ir.bitsOf]
  cases u with
  | clz => exact Nat.le_trans (List.takeWhile_sublist _).length_le (Nat.le_of_eq (by rw [List.length_reverse, h]))
  | ctz => exact Nat.le_trans (List.takeWhile_sublist _).length_le (Nat.le_of_eq h)
  | popcnt => exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq h)

theorem countP_ok {T : Types} {t ta : Ty} {o : Ir.Total} {as : List Arg} {sh : Sh} {c : Tm} {θ : Env} {xs : List Val}
    (h : countP T t o as = some (sh, c)) (hx : Ars θ as xs) :
    Is θ sh (o.run T t ta (xs.getD 0 (.int 0)) (xs.getD 1 (.int 0))) [⟨sh.vt, c⟩] := by
  unfold countP at h
  split at h
  · rename_i u it s it' hu hk
    split at h
    · rename_i e
      obtain ⟨rfl, hb⟩ := e
      cases h
      obtain ⟨hit, hn, hv⟩ := kind_int hk
      match xs, hx with
      | [x], ⟨⟨z, a, e1, e2, hi, _⟩, _⟩ =>
        cases e2
        subst e1
        have hr : o.run T t ta (.int z) (.int 0) = .int (counted u it.bits (it.rep z)) := by
          have h0 : o.run T t ta (.int z) (.int 0) = (T.key t).val (counted u (T.key t).it.bits ((T.key t).it.rep z)) := by
            cases o <;> simp [countOp] at hu <;> subst hu <;> rfl
          rw [h0, hv, hit]
        refine ⟨_, _, hr, rfl, ⟨?_, ?_⟩, hn⟩
        · have hle := counted_le u it.bits (it.rep z)
          generalize counted u it.bits (it.rep z) = q at hle
          obtain ⟨s, n⟩ := it
          rw [fits_iff]
          unfold IT.lo IT.hi
          rcases hb with e | e <;> (dsimp only at e; subst e; cases s <;> (dsimp only at hle ⊢; constructor <;> simp <;> omega))
        · rw [mkUn_eval, hi.ev]
          obtain ⟨s, n⟩ := it
          rcases hb with e | e <;> (dsimp only at e; subst e)
          · show u.eval (BitVec.ofInt 64 z) = BitVec.ofInt 64 _
            rw [BitVec.ofInt_natCast]
            have : (BitVec.ofInt 64 z).toNat = IT.rep ⟨s, 64⟩ z := BitVec.toNat_ofInt _
            cases u <;> (unfold Wasm.IntUn.eval counted; dsimp only; rw [this])
          · show up (u.eval (lo (up (BitVec.ofInt 32 z)))) = up (BitVec.ofInt 32 _)
            rw [lo_up, BitVec.ofInt_natCast]
            have : (BitVec.ofInt 32 z).toNat = IT.rep ⟨s, 32⟩ z := BitVec.toNat_ofInt _
            cases u <;> (unfold Wasm.IntUn.eval counted; dsimp only; rw [this])
    · cases h
  · cases h

def opQ (T : Types) (L : Where) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Arg) : Option Sem :=
  match op with
  | .total o => match countP T (ty.getD 0) o as with
    | some p => some (some p.1, .val [⟨p.1.vt, p.2⟩])
    | none => opP T L (.total o) ty tys as
  | op => opP T L op ty tys as

theorem opQ_ok {F : Fixed} {B : Tables} {L : Where} (hL : Fits L F) {m : Ir.Mem} {fill : Ir.Raw} {op : Op} {ty : Option Ty}
    {tys : List (Option Ty)} {as : List Arg} {xs : List Val} {θ : Env} {r : Sem} (h : opQ B.types L op ty tys as = some r)
    (hx : Ars θ as xs) (hp : B.types.param op (ty.getD 0) (keysOf B.types tys) = false) :
    Shown θ m (Ir.act F B m fill op ty tys xs) r := by
  unfold opQ at h
  split at h
  · rename_i o
    split at h
    · rename_i p h1
      cases h
      unfold Shown Ir.act
      dsimp only
      generalize hb : B.types.param (.total o) (ty.getD 0) _ = b
      have hb : b = false := hb.symm.trans hp
      subst hb
      simp only [Bool.false_eq_true, ite_false]
      exact .val ⟨_, rfl, _, rfl, countP_ok h1 hx⟩
    · exact opP_ok hL h hx hp
  · exact opP_ok hL h hx hp

end WasmLeaf.Path

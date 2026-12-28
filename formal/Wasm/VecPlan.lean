import Wasm.VecGather

set_option autoImplicit false

namespace Ir

def laneBytes (m : Mem) (fill : Raw) (w : Nat) (k : Nat) : Option Word → List UInt8
  | none => List.replicate w 0
  | some a => (m.raw a fun i => fill (k * w + i)).at 0 w

theorem loadLanes_each (m : Mem) (fill : Raw) (w : Nat) : ∀ (l : List (Option Word)) (c : Nat) (bs : List UInt8), loadLanes m fill w c l = .ok bs →
    bs = (l.zipIdx c).flatMap fun p => laneBytes m fill w p.2 p.1
  | [], c, bs, h => by cases h; rfl
  | none :: r, c, bs, h => by
    rw [loadLanes] at h
    cases ht : loadLanes m fill w (c + 1) r with
    | error e => rw [ht] at h; cases h
    | ok cs =>
      rw [ht] at h; cases h
      rw [loadLanes_each m fill w r (c + 1) cs ht, List.zipIdx_cons, List.flatMap_cons]; rfl
  | some a :: r, c, bs, h => by
    rw [loadLanes] at h
    cases hr : m.reach a w false with
    | some e => rw [hr] at h; cases h
    | none =>
      rw [hr] at h
      dsimp only at h
      cases ht : loadLanes m fill w (c + 1) r with
      | error e => rw [ht] at h; cases h
      | ok cs =>
        rw [ht] at h; cases h
        rw [loadLanes_each m fill w r (c + 1) cs ht, List.zipIdx_cons, List.flatMap_cons]; rfl

theorem any_past {n : Nat} (len : Word) (f : Nat → Option Nat) (a : Word) :
    ((List.range n).map f).any (fun x => match x with | some i => past (.fat a len) i | none => false) = true ↔ ∃ k i, k < n ∧ f k = some i ∧ len.toNat ≤ i := by
  rw [List.any_map, List.any_eq_true]
  constructor
  · rintro ⟨k, hk, h⟩
    simp only [Function.comp] at h
    cases hf : f k with
    | none => rw [hf] at h; cases h
    | some i =>
      rw [hf] at h
      exact ⟨k, i, List.mem_range.mp hk, hf, by simpa [past, Val.count] using h⟩
  · rintro ⟨k, i, hk, hf, h⟩
    refine ⟨k, List.mem_range.mpr hk, ?_⟩
    simp only [Function.comp, hf]
    simpa [past, Val.count] using h

def pickRow (T : Types) (o : VecMem) (tys : List (Option Ty)) (as : List Val) (k : Nat) : Option Nat :=
  let arg := fun k => as.getD k (.int 0)
  let argTy := fun k => (tys.getD k none).getD 0
  match o with
  | .loadMasked => if (arg 2).active (T.lanes (argTy 2)).lane k then some ((arg 1).toInt.toNat + k) else none
  | .storeMasked => if (arg 3).active (T.lanes (argTy 3)).lane k then some ((arg 1).toInt.toNat + k) else none
  | _ => some (nat ((arg 1).lane (T.lanes (argTy 1)).lane k))

theorem plan_tests {T : Types} {o : VecMem} (ho : o.tests = true) {ty : Option Ty} {tys : List (Option Ty)} {a len : Word} {as : List Val} {n w : Nat}
    (hl : T.lanes (if o.loads then ty.getD 0 else (tys.getD 2 none).getD 0) = ⟨n, w⟩) :
    ((∃ k i, k < n ∧ pickRow T o tys (.fat a len :: as) k = some i ∧ len.toNat ≤ i) ∧ vecPlan T o ty tys (.fat a len :: as) = none) ∨
    ((∀ k i, k < n → pickRow T o tys (.fat a len :: as) k = some i → i < len.toNat) ∧
      vecPlan T o ty tys (.fat a len :: as) = some ⟨if o.loads then ty.getD 0 else (tys.getD 2 none).getD 0, w,
        ((List.range n).map (pickRow T o tys (.fat a len :: as))).map (·.map fun i => offset a i w)⟩) := by
  have hal : o.aligned = false := by cases o <;> first | rfl | cases ho
  have key : vecPlan T o ty tys (.fat a len :: as) =
      if ((List.range n).map (pickRow T o tys (.fat a len :: as))).any (fun x => match x with | some i => past (.fat a len) i | none => false) then none
      else some ⟨if o.loads then ty.getD 0 else (tys.getD 2 none).getD 0, w, ((List.range n).map (pickRow T o tys (.fat a len :: as))).map (·.map fun i => offset a i w)⟩ := by
    unfold vecPlan
    simp only [hal, ho, Bool.false_and, Bool.false_eq_true, ite_false, Bool.true_and, hl]
    cases o <;> first | rfl | cases ho
  rw [key]
  by_cases h : ((List.range n).map (pickRow T o tys (.fat a len :: as))).any (fun x => match x with | some i => past (.fat a len) i | none => false) = true
  · rw [ite_eq_left h]; exact .inl ⟨(any_past _ _ _).mp h, rfl⟩
  · rw [ite_eq_right h]
    refine .inr ⟨fun k i hk hp => ?_, rfl⟩
    rcases Nat.lt_or_ge i len.toNat with q | q
    · exact q
    · exact absurd ((any_past _ _ _).mpr ⟨k, i, hk, hp, q⟩) h

theorem tests_load {T : Types} {m : Mem} {fill : Raw} {o : VecMem} (ho : o = .loadMasked ∨ o = .gather) {t : Ty} {tys : List (Option Ty)} {a len : Word} {as : List Val} {n w : Nat}
    (hl : T.lanes t = ⟨n, w⟩) {r : Option Val} {m' : Mem} (h : vecMem T m fill o (some t) tys (.fat a len :: as) = .val r m') :
    m' = m ∧ (∀ k i, k < n → pickRow T o tys (.fat a len :: as) k = some i → i < len.toNat) ∧
      r = some (T.load t fun i => ((List.range n).flatMap fun k => laneBytes m fill w k ((pickRow T o tys (.fat a len :: as) k).map fun i => offset a i w)).getD i 0) := by
  have hlo : o.loads = true := by rcases ho with rfl | rfl <;> rfl
  have hte : o.tests = true := by rcases ho with rfl | rfl <;> rfl
  have hp := plan_tests (T := T) (o := o) hte (ty := some t) (tys := tys) (a := a) (len := len) (as := as) (n := n) (w := w) (by rw [hlo]; exact hl)
  unfold vecMem at h
  rcases hp with ⟨_, e⟩ | ⟨hall, e⟩
  · rw [e] at h; cases h
  · rw [e] at h
    dsimp only at h
    rw [hlo, ite_eq_left rfl] at h
    unfold runLoad at h
    dsimp only at h
    cases hb : loadLanes m fill w 0 (((List.range n).map (pickRow T o tys (.fat a len :: as))).map (·.map fun i => offset a i w)) with
    | error e => rw [hb] at h; cases h
    | ok bs =>
      rw [hb] at h
      cases h
      refine ⟨rfl, hall, ?_⟩
      rw [loadLanes_each m fill w _ 0 bs hb, List.map_map, Wasm.VecIr.zipIdx_range, List.flatMap_map]
      rfl

theorem tests_trap {T : Types} {m : Mem} {fill : Raw} {o : VecMem} (ho : o.tests = true) {ty : Option Ty} {tys : List (Option Ty)} {a len : Word} {as : List Val} {n w : Nat}
    (hl : T.lanes (if o.loads then ty.getD 0 else (tys.getD 2 none).getD 0) = ⟨n, w⟩) :
    vecMem T m fill o ty tys (.fat a len :: as) = .trap .bounds ↔ ∃ k i, k < n ∧ pickRow T o tys (.fat a len :: as) k = some i ∧ len.toNat ≤ i := by
  unfold vecMem
  rcases plan_tests ho hl with ⟨h, e⟩ | ⟨h, e⟩
  · rw [e]; exact ⟨fun _ => h, fun _ => rfl⟩
  · rw [e]
    dsimp only
    constructor
    · intro k
      exfalso
      by_cases hlo : o.loads = true
      · rw [ite_eq_left hlo] at k
        unfold runLoad at k
        split at k <;> cases k
      · rw [ite_eq_right hlo] at k
        unfold runStore at k
        split at k <;> cases k
    · rintro ⟨k, i, hk, hp, hq⟩
      exact absurd (h k i hk hp) (by omega)

theorem storeLanes_none (m : Mem) (w : Nat) (l : List (Option Word × List UInt8)) : ∀ m' : Mem, storeLanes m w l = .ok m' →
    m' = l.foldl (fun m p => match p.1 with | some a => m.write a (fit w (cells p.2)) | none => m) m := by
  induction l generalizing m with
  | nil => intro m' h; cases h; rfl
  | cons p l ih =>
    intro m' h
    obtain ⟨o, bs⟩ := p
    cases o with
    | none => rw [storeLanes] at h; exact ih m m' h
    | some a =>
      rw [storeLanes] at h
      cases hr : m.reach a w true with
      | some e => rw [hr] at h; cases h
      | none => rw [hr] at h; exact ih _ m' h

end Ir

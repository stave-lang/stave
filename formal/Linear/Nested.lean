import Linear.Programs
import Linear.Cost

open Checked Model

namespace Linear

def guardsBody (n : Nat) : List Block :=
  (List.range n).map (fun k => ⟨if k = 0 then List.range (2 * n) else [],
      [⟨.lt, [.val k, .val (n + k)], some (2 * n + k), none⟩], .cbr (.val (2 * n + k)) (k + 1) [] (n + 1) []⟩) ++
    [⟨[], (List.range n).map (fun k => ⟨.checkBounds, [.val k, .val (n + k)], none, none⟩), .ret none⟩, ⟨[], [], .ret none⟩]

def guardsProg (n : Nat) : Prog :=
  progOf (List.replicate (2 * n) 0) (List.replicate (2 * n) 0 ++ List.replicate n 1) [] (guardsBody n)

def guarded (n k : Nat) : Row := ⟨[(1, val k), (-1, val (n + k))], -1⟩

def repeatingCert (n : Nat) : Cert where
  blocks := (List.range (n + 1)).map (fun k => { inv := (List.range k).map (guarded n) }) ++ [{}]
  edges := (List.range n).flatMap (fun k => [
    { src := k, target := k + 1, proofs := (List.range k).map (fun j => [⟨1, j⟩]) ++ [[⟨1, k + 2⟩]] },
    { src := k, target := n + 1, proofs := [] }])
  checks := (List.range n).map (fun k => { inst := n + k, below := [⟨1, k⟩] })

def nestedCert (n : Nat) : Cert where
  blocks := [{}] ++ (List.range n).map (fun k => { up := some k, inv := [guarded n k] }) ++ [{}]
  edges := (List.range n).flatMap (fun k => [
    { src := k, target := k + 1, proofs := [[⟨1, 3 * k + 2⟩]] },
    { src := k, target := n + 1, proofs := [] }])
  checks := (List.range n).map (fun k => { inst := n + k, below := [⟨1, 3 * k + 2⟩] })

theorem repeating_accepted : (accept (guardsProg 4) (repeatingCert 4)).val = true := by decide

theorem nested_accepted : (accept (guardsProg 4) (nestedCert 4)).val = true ∧
    (nestedCert 4).checks.map (·.inst) = [4, 5, 6, 7] := by decide

theorem sum_pairs {α β : Type} (l : List α) (f : α → List β) (g : β → Nat) :
    ((l.flatMap f).map g).sum = (l.map (fun a => ((f a).map g).sum)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem nested_size (n : Nat) : (nestedCert n).size = 10 * n + 3 := by
  have h : (List.map (fun E : EdgeCert => proofsSize E.proofs + E.products.length + 1) (nestedCert n).edges).sum = 4 * n := by
    unfold nestedCert
    rw [sum_pairs]
    simp [proofsSize, const_sum]
  have h2 : (List.map (fun B : BlockCert => rowsSize B.inv + B.typed.length + B.products.length
      + (B.proved.map (fun s => proofsSize s.proofs + 1)).sum + 1) (nestedCert n).blocks).sum = 4 * n + 2 := by
    simp [nestedCert, Function.comp_def, const_sum, rowsSize, guarded]; omega
  have h3 : (List.map (fun K : CheckCert => K.below.length + K.nonneg.length +
      (K.steps.map (fun S => S.uses.length + 1)).sum + 1) (nestedCert n).checks).sum = 2 * n := by
    simp [nestedCert, Function.comp_def, const_sum]
  unfold Cert.size
  rw [h, h2, h3]
  simp [nestedCert, rowsSize]
  omega

theorem repeating_rows (n : Nat) : n * n ≤ 2 * (repeatingCert n).size := by
  have h1 : ∀ m : Nat, ((List.range (m + 1)).map (fun k => k)).sum * 2 = m * (m + 1) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, Nat.add_mul, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.mul_add, Nat.add_mul]
      omega
  have h2 : (List.map (fun k => k) (List.range (n + 1))).sum ≤ (List.map (fun B : BlockCert => rowsSize B.inv + B.typed.length
      + B.products.length + (B.proved.map (fun s => proofsSize s.proofs + 1)).sum + 1) (repeatingCert n).blocks).sum := by
    simp only [repeatingCert, List.map_append, List.map_map, List.sum_append]
    refine Nat.le_trans (sum_le (fun k _ => ?_)) (Nat.le_add_right _ _)
    simp [Function.comp_def, rowsSize, guarded, const_sum]
    omega
  have h3 := h1 n
  rw [Nat.mul_add] at h3
  unfold Cert.size
  omega

theorem guards_body (n : Nat) :
    ((guardsProg n).bs.map (fun B => B.insts.length + B.params.length + 1)).sum ≤ 5 * n + 2 := by
  have h : ∀ m : Nat, ((List.range m).map (fun k => (if k = 0 then List.range (2 * n) else []).length)).sum ≤ 2 * n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m =>
        rw [List.range_succ, List.map_append, List.sum_append]
        simp at ih ⊢
        exact ih
  have := h n
  simp only [guardsProg, progOf, guardsBody, List.map_append, List.map_map, List.sum_append, Function.comp_def, sum_split,
    const_sum, List.length_cons, List.length_nil, List.length_map, List.length_range, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  omega

theorem nested_cost (n : Nat) : (accept (guardsProg n) (nestedCert n)).cost ≤ 1000 * (15 * n + 5) := by
  have h1 := accept_cost (guardsProg n) (nestedCert n)
  have h2 := guards_body n
  rw [nested_size] at h1
  omega

end Linear

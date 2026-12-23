import Invariants.Types

open Checked (upd)

namespace Invariants

def Indexed (x : Obj) : Prop := ∃ n es, x = n :: es ∧ 0 ≤ n ∧ ∀ i ∈ es, 0 ≤ i ∧ i < n

def addNode : Method := { run := fun x _ => .ret (x.set 0 (x.getD 0 0 + 1)) }

def addEdge : Method := { run := fun x a => match a with
  | i :: _ => if 0 ≤ i ∧ i < x.getD 0 0 then .ret (x ++ [i]) else .trap x
  | [] => .trap x }

def graph : TypeDecl := { make := fun _ => some [0], methods := [addNode, addEdge] }

theorem graph_kept : Kept graph Indexed where
  make := by intro a x h; cases h; exact ⟨0, [], rfl, by decide, fun i hi => by cases hi⟩
  methods := by
    intro m hm x a hx
    obtain ⟨n, es, rfl, h0, he⟩ := hx
    simp only [graph, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact .ret ⟨n + 1, es, by simp, by omega, fun i hi => ⟨(he i hi).1, by have := (he i hi).2; omega⟩⟩
    · cases a with
      | nil => exact .trap
      | cons i a =>
        simp only [addEdge]
        split
        · rename_i hi
          refine .ret ⟨n, es ++ [i], by simp, h0, fun j hj => ?_⟩
          rcases List.mem_append.mp hj with hj | hj
          · exact he j hj
          · simp only [List.mem_singleton] at hj; subst hj; simpa using hi
        · exact .trap
  lends := by
    intro m hm f hf
    simp only [graph, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> cases hf
  shown := by intro f hf; cases hf

theorem stored_index_in_range {s : Store} {o : Nat} {n i : Int} {es : List Int}
    (h : Client graph (fun _ => False) (fun _ => none) (.go s)) (hx : s o = some (n :: es)) (hi : i ∈ es) :
    0 ≤ i ∧ i < n := by
  obtain ⟨n', es', e, _, he⟩ := method_sees_invariant graph_kept h hx
  cases e
  exact he i hi

theorem graph_client_runs : ∃ s, Client graph (fun _ => False) (fun _ => none) (.go s) ∧ s 0 = some [1, 0] :=
  ⟨_, .make (o := 0) (x := [0]) (a := []) (fun g => g) rfl rfl
      (.call (o := 0) (x := [0]) (m := addNode) (a := []) (fun g => g) rfl (by simp [graph]) .ret
        (.over (.call (o := 0) (x := [1]) (m := addEdge) (a := [0]) (fun g => g) rfl (by simp [graph]) .ret
          (.over .done)))),
    rfl⟩

def growing : TypeDecl := { make := fun _ => some [0], methods := [addNode] }

theorem handle_outlives_table : ∃ (T : TypeDecl) (s₁ s₂ : Store) (x₁ x₂ : Obj) (i : Int),
    (∀ m ∈ T.methods, ∀ x a y, m.run x a = .ret y → x.getD 0 0 ≤ y.getD 0 0) ∧
    Client T (fun _ => False) (fun _ => none) (.go s₁) ∧ s₁ 0 = some x₁ ∧ i < x₁.getD 0 0 ∧
    Client T (fun _ => False) s₁ (.go s₂) ∧ s₂ 0 = some x₂ ∧ ¬ i < x₂.getD 0 0 := by
  refine ⟨growing, _, _, [1], [0], 0, ?_,
    .make (o := 0) (x := [0]) (a := []) (fun g => g) rfl rfl
      (.make (o := 1) (x := [0]) (a := []) (fun g => g) rfl rfl
        (.call (o := 0) (x := [0]) (m := addNode) (a := []) (fun g => g) rfl (by simp [growing]) .ret (.over .done))),
    rfl, by decide, .swap (o₁ := 0) (o₂ := 1) (fun g => g) (fun g => g) .done, rfl, by decide⟩
  intro m hm x a y h
  simp only [growing, List.mem_singleton] at hm
  subst hm
  simp only [addNode] at h
  cases h
  cases x with
  | nil => simp
  | cons n es => simp; omega

end Invariants

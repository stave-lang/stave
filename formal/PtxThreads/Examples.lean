import PtxThreads.Prog
import PtxThreads.Write

namespace PtxThreads.Examples

def adds : Reds Nat := ⟨Unit, fun _ a b => a + b, fun _ x a b => by omega⟩

abbrev P := Prog 2 Bool Nat Unit Nat Unit Unit

noncomputable abbrev K : Machine 2 := (Prog.core adds (fun _ _ _ => some ()) (fun _ => .free) : Core 2 Bool Nat Nat Unit Unit).machine

def both (a b : P) : Fin 2 → Option P := fun i => if i = 0 then some a else some b

def zero : Bool → Option Nat := fun _ => some 0

theorem block_eq {b b' : Block K} (h0 : b.thr 0 = b'.thr 0) (h1 : b.thr 1 = b'.thr 1) (hm : b.mem = b'.mem) : b = b' := by
  refine ext (funext fun i => ?_) hm
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1

theorem step_own {b b' : Block K} {i : Fin 2} {l l' : P} {m' : Bool → Option Nat} (t : b.thr i = some l)
    (g : Prog.view l = .go) (o : Prog.step adds l b.mem = some (l', m'))
    (e : b' = ⟨over (one i) (fun _ => some l') b.thr, m'⟩) : Step K b (.own i) b' := by
  subst e; exact .own t (Core.stand_go.2 g) o

theorem step_fin {b b' : Block K} {i : Fin 2} {l : P} (t : b.thr i = some l) (g : Prog.view l = .fin)
    (e : b' = ⟨over (one i) (fun _ => none) b.thr, b.mem⟩) : Step K b (.fin i) b' := by
  subst e; exact .fin t (Core.stand_fin.2 g)

theorem run_to {b f g : Block K} {ls : List (Lab 2)} (h : Run K b ls f) (e : f = g) : Run K b ls g := e ▸ h

def racy : Block K := ⟨both (.store true 1 .ret) (.store true 2 .ret), zero⟩

def after (v : Nat) : Block K := ⟨fun _ => none, Prog.set zero true v⟩

theorem racy_first : ∃ ls, Run K racy ls (after 2) := by
  refine ⟨[.own 0, .own 1, .fin 0, .fin 1], run_to (.cons (step_own (l := .store true 1 .ret) rfl rfl rfl rfl)
    (.cons (step_own (l := .store true 2 .ret) rfl rfl rfl rfl) (.cons (step_fin (l := .ret) rfl rfl rfl)
      (.cons (step_fin (l := .ret) rfl rfl rfl) .nil)))) (block_eq rfl rfl ?_)⟩
  exact Prog.set_set zero true 1 2

theorem racy_second : ∃ ls, Run K racy ls (after 1) := by
  refine ⟨[.own 1, .own 0, .fin 0, .fin 1], run_to (.cons (step_own (l := .store true 2 .ret) rfl rfl rfl rfl)
    (.cons (step_own (l := .store true 1 .ret) rfl rfl rfl rfl) (.cons (step_fin (l := .ret) rfl rfl rfl)
      (.cons (step_fin (l := .ret) rfl rfl rfl) .nil)))) (block_eq rfl rfl ?_)⟩
  exact Prog.set_set zero true 2 1

theorem race_shows : ∃ b f g : Block K, (∃ ls, Run K b ls f) ∧ (∃ ls, Run K b ls g) ∧ Final f ∧ Final g ∧ f.mem ≠ g.mem := by
  refine ⟨racy, after 2, after 1, racy_first, racy_second, fun _ => rfl, fun _ => rfl, fun h => ?_⟩
  have := congrFun h true
  simp [after, Prog.set] at this

end PtxThreads.Examples

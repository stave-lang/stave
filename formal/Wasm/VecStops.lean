import Wasm.VecSatCast

set_option autoImplicit false

namespace Wasm

def Stops (most : Nat) (ps : List Part) (c : Cfg) (is : List Instr) : Prop :=
  ∃ pre post c' v st, ps = pre ++ .when_ is :: post ∧ run most pre c = some c' ∧ c'.stack = .i32 v :: st ∧ v ≠ 0

theorem Stops.more {most : Nat} {ps : List Part} {c : Cfg} {is : List Instr} (h : Stops most ps c is) (qs : List Part) : Stops most (ps ++ qs) c is := by
  obtain ⟨pre, post, c', v, st, rfl, h2, h3, h4⟩ := h
  exact ⟨pre, post ++ qs, c', v, st, by simp, h2, h3, h4⟩

theorem Stops.after {most : Nat} {xs ys : List Part} {c d : Cfg} {is : List Instr} (h : run most xs c = some d) (k : Stops most ys d is) :
    Stops most (xs ++ ys) c is := by
  obtain ⟨pre, post, c', v, st, rfl, h2, h3, h4⟩ := k
  exact ⟨xs ++ pre, post, c', v, st, by simp, by rw [run_append, h]; exact h2, h3, h4⟩

theorem Stops.at_ {most : Nat} {is : List Instr} {c c' : Cfg} {xs : List Instr} {v : BitVec 32} {st : List Value} (ps : List Part)
    (h : line most xs c = some c') (hs : c'.stack = .i32 v :: st) (hv : v ≠ 0) : Stops most (.do_ xs :: .when_ is :: ps) c is :=
  ⟨[.do_ xs], ps, c', v, st, rfl, by rw [run_one]; exact h, hs, hv⟩

theorem Stops.steps {M : Module} {b : Body} {ps : List Part} {is : List Instr} (ha : is.all Instr.open_ = true) {s : State} {fr : Frame} {rest : List Frame}
    (h : s.frames = fr :: rest) (hb : M.body? fr.fn = some b) (hc : ∀ j, j < (flat ps).length → b.code[fr.pc + j]? = (flat ps)[j]?)
    (hr : Stops M.mostPages ps ⟨fr.locals, fr.stack, s.mem⟩ is) :
    ∃ (t : State) (gr : Frame), Steps M s t ∧ t.frames = gr :: rest ∧ gr.fn = fr.fn ∧ t.globals = s.globals ∧ t.left = s.left ∧
      ∀ j, j < is.length → b.code[gr.pc + j]? = is[j]? := by
  obtain ⟨pre, post, c, v, st, rfl, h2, h3, h4⟩ := hr
  have hf : flat (pre ++ .when_ is :: post) = flat pre ++ ((Part.when_ is).flat ++ flat post) := by simp [flat]
  have k := run_steps pre h hb (fun j hj => by
    rw [hc j (by rw [hf]; simp; omega), hf]; exact List.getElem?_append_left hj) h2
  have hw : ∀ j, j < (Part.when_ is).flat.length → b.code[fr.pc + (flat pre).length + j]? = (Part.when_ is).flat[j]? := by
    intro j hj
    have := hc ((flat pre).length + j) (by rw [hf]; simp; omega)
    rw [show fr.pc + (flat pre).length + j = fr.pc + ((flat pre).length + j) by omega, this, hf, List.getElem?_append_right (by omega)]
    rw [show (flat pre).length + j - (flat pre).length = j by omega]
    exact List.getElem?_append_left hj
  have hsp := when_span ha hw
  have h0 : b.code[fr.pc + (flat pre).length]? = some (.if_ .empty) := by simpa [Part.flat] using hw 0 (by simp [Part.flat])
  have e1 : step M { s with frames := fr.at_ (fr.pc + (flat pre).length) c :: rest, mem := c.mem } =
      .next { s with frames := { fr.at_ (fr.pc + (flat pre).length + 1) { c with stack := st } with
        labels := ⟨fr.pc + (flat pre).length + 1 + is.length + 1, 0, st.length⟩ :: fr.labels } :: rest, mem := c.mem } := by
    rw [step_eq (fr := fr.at_ (fr.pc + (flat pre).length) c) (rest := rest) rfl hb h0]
    simp only [exec, Frame.at_, h3, hsp]
    rw [ite_eq_left h4]; rfl
  refine ⟨_, _, k.trans (.more e1 (.here _)), rfl, rfl, rfl, rfl, fun j hj => ?_⟩
  have := hw (j + 1) (by simp [Part.flat]; omega)
  show b.code[fr.pc + (flat pre).length + 1 + j]? = _
  rw [show fr.pc + (flat pre).length + 1 + j = fr.pc + (flat pre).length + (j + 1) by omega, this]
  simp only [Part.flat, List.getElem?_cons_succ]
  exact List.getElem?_append_left hj

namespace VecIr

open Lanes

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {w : Value} {ls st : List Value} {m : Memory}

theorem calc_stops {so : StoreOp} {ar b' k : Nat} {calc_ : Nat → List Part} {f : Nat → Nat} {is : List Instr} (hb' : so.bytes = b')
    (ht : ∀ j, j < n → Free R N (R.t j)) (hd : pd.toNat + n * b' ≤ m.size) (hk : k < n)
    (hm : ∀ j, j < k → ∀ ls, Held R N pa w pd ls → ∃ ls' v z, Held R N pa w pd ls' ∧
      run most (calc_ j) ⟨ls, st, m.puts pd.toNat b' f j⟩ = some ⟨ls', v :: st, m.puts pd.toNat b' f j⟩ ∧
      so.number v = some z ∧ z % 256 ^ b' = f j % 256 ^ b')
    (hs : ∀ ls, Held R N pa w pd ls → Stops most (calc_ k) ⟨ls, st, m.puts pd.toNat b' f k⟩ is) (hl : Held R N pa w pd ls) :
    Stops most ((List.range n).flatMap fun j => calc_ j ++ [.do_ (laneOut R so ar b' j)]) ⟨ls, st, m⟩ is := by
  have hk' : k * b' ≤ n * b' := Nat.mul_le_mul_right _ (Nat.le_of_lt hk)
  obtain ⟨l1, h1, e1⟩ := calc_run (R := R) (N := N) (n := k) (ar := ar) hb' (fun j hj => ht j (by omega)) (by omega) hm hl
  have hr : List.range n = List.range k ++ k :: (List.range (n - k - 1)).map (k + 1 + ·) := by
    have e : n = k + (1 + (n - k - 1)) := by omega
    conv => lhs; rw [e, List.range_add, List.range_add]
    rw [List.map_append, List.map_map]
    simp [Function.comp_def, Nat.add_assoc]
  rw [hr, List.flatMap_append, List.flatMap_cons]
  exact Stops.after e1 (((hs l1 h1).more _).more _)

end

end VecIr

end Wasm

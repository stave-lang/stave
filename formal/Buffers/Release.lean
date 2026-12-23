import Buffers.Frame

open Model

namespace Buffers

theorem deed_step {m m' : Mem} {e : Ptr × Nat} (h : deed m e = some m') :
    m'.blocks.length = m.blocks.length ∧ (m.Fresh → m'.Fresh) ∧
      (∀ B i, B ≠ e.1.block → m'.slotAt B i = m.slotAt B i) ∧ ∀ B, alive m B = false → alive m' B = false := by
  have hput : Only m m' e.1.block e.1.off → m'.blocks.length = m.blocks.length ∧ (m.Fresh → m'.Fresh) ∧
      (∀ B i, B ≠ e.1.block → m'.slotAt B i = m.slotAt B i) ∧ ∀ B, alive m B = false → alive m' B = false := fun o =>
    ⟨o.size, o.fresh, fun B i hne => o.other B i (.inl hne), fun B hB => (o.live B).trans hB⟩
  obtain ⟨p, k⟩ := e
  match k with
  | 0 =>
    exact ⟨(free_alive h).1, fun hf => hf.free h, fun B i hne => Mem.free_other h hne, fun B hB => by
      rw [(free_alive h).2]; split
      · rfl
      · exact hB⟩
  | 1 =>
    simp only [deed] at h
    cases hr : m.read p with
    | none => rw [hr] at h; cases h
    | some r => rw [hr] at h; cases h; exact hput (only_read hr)
  | v + 2 => exact hput (only_write h)

theorem deeds_step {home : Nat} : ∀ (es : List (Ptr × Nat)) (m : Mem),
    (deeds home m es).blocks.length = m.blocks.length ∧ (m.Fresh → (deeds home m es).Fresh) ∧
      (∀ i, (deeds home m es).slotAt home i = m.slotAt home i) ∧
      (∀ B i, (∀ e ∈ es, e.1.block ≠ B) → (deeds home m es).slotAt B i = m.slotAt B i) ∧
      ∀ B, alive m B = false → alive (deeds home m es) B = false
  | [], m => ⟨rfl, id, fun _ => rfl, fun _ _ _ => rfl, fun _ h => h⟩
  | e :: es, m => by
    unfold deeds
    by_cases hh : e.1.block = home
    · simp only [hh, ite_true]
      obtain ⟨h1, h2, h3, h4, h5⟩ := deeds_step es m
      exact ⟨h1, h2, h3, fun B i hB => h4 B i (fun e he => hB e (List.mem_cons_of_mem _ he)), h5⟩
    · simp only [hh, ite_false]
      cases hd : deed m e with
      | none =>
        obtain ⟨h1, h2, h3, h4, h5⟩ := deeds_step es m
        exact ⟨h1, h2, h3, fun B i hB => h4 B i (fun e he => hB e (List.mem_cons_of_mem _ he)), h5⟩
      | some m₁ =>
        obtain ⟨g1, g2, g3, g4⟩ := deed_step hd
        obtain ⟨h1, h2, h3, h4, h5⟩ := deeds_step es m₁
        simp only [Option.getD_some]
        refine ⟨h1.trans g1, fun hf => h2 (g2 hf), fun i => (h3 i).trans (g3 _ _ (fun e => hh e.symm)), fun B i hB => ?_,
          fun B hB => h5 B (g4 B hB)⟩
        rw [h4 B i (fun e he => hB e (List.mem_cons_of_mem _ he)), g3 B i (fun e' => hB e List.mem_cons_self e'.symm)]

structure Released (home v : Nat) (w w' : World) : Prop where
  same : ∀ i, w'.mem.slotAt home i = w.mem.slotAt home i
  gone : w'.gone = w.gone ++ [v]
  frame : ∀ b : Buf, b.ptr.block = home → Frame w b w' b

theorem release_ok (home v : Nat) (w : World) :
    Act.Ensures (release home v) w (fun _ w' => Released home v w w') (Released home v w) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := deeds_step (home := home) (w.ask w.time Act.nowhere 0).writes w.mem
  have hf : ∀ b : Buf, b.ptr.block = home → ∀ g t, Frame w b
      { w with mem := deeds home w.mem (w.ask w.time Act.nowhere 0).writes, gone := g, time := t } b := fun b hb g t =>
    ⟨Nat.le_of_eq h1.symm, rfl, h2, fun h => .inl ⟨h, rfl⟩, fun B i _ _ hq => h4 B i (hq _),
      fun B hB hn => hB.elim (fun g => absurd g hn) (h5 B)⟩
  unfold Act.Ensures release
  by_cases hs : (w.ask w.time Act.nowhere 0).stops
  · simp only [hs, ite_true]; exact ⟨h3, rfl, fun b hb => hf b hb _ _⟩
  · simp only [hs, Bool.false_eq_true, ite_false]; exact ⟨h3, rfl, fun b hb => hf b hb _ _⟩

end Buffers

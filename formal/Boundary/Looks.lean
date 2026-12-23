import Boundary.Lend

open Model

namespace Boundary

section Looks

def peek (m : Mem) (p : Ptr) : Option Mem :=
  match m.slotAt p.block p.off with
  | none => none
  | some s => (judge p.tag .read s.perms).map (fun ps => m.putSlot p.block p.off ⟨s.val, ps⟩)

def looks (r : Ptr) : List Nat → Act Unit
  | [] => return ()
  | i :: is => do
    Act.onMem (fun m => (peek m (r.add i)).map (fun m' => ((), m')))
    looks r is

theorem looks_ok {b : Buf} {r : Ptr} {xs : List Nat} : ∀ (is : List Nat) {w : World}, Loan b r xs w.mem → (∀ i ∈ is, i < b.len) →
    Act.Ensures (looks r is) w (fun _ w' => Loan b r xs w'.mem) (fun _ => False)
  | [], _, h, _ => Act.ensures_pure h
  | i :: is, w, h, hi => by
    obtain ⟨v, s, ps, _, hs, hsv, _, hj, hl⟩ := loan_look h (hi i List.mem_cons_self)
    refine Act.ensures_bind (R := fun _ w' => w' = { w with mem := w.mem.putSlot b.ptr.block i ⟨some v, ps⟩ })
      (Act.ensures_onMem (a := ()) (by rw [h.add]; simp only [peek, hs, hj, hsv, Option.map_some]) rfl) ?_
    rintro _ _ rfl
    exact looks_ok is hl (fun j hj => hi j (List.mem_cons_of_mem _ hj))

def sendThen (b : Buf) (early : List Nat) (i v : Nat) : Act Nat := do
  let r ← Act.borrow b.ptr b.len .frozen
  looks r early
  Act.guard (i < b.len)
  Act.write (b.ptr.add i) v
  Act.read (b.ptr.add i)

def sendDropped (b : Buf) (early late : List Nat) (i v : Nat) : Act Nat := do
  let r ← Act.borrow b.ptr b.len .frozen
  looks r early
  Act.guard (i < b.len)
  Act.write (b.ptr.add i) v
  looks r late
  Act.read (b.ptr.add i)

theorem send_waited_ok {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (hf : w.mem.Fresh) (early : List Nat)
    (he : ∀ j ∈ early, j < b.len) (i v : Nat) :
    Act.Ensures (sendThen b early i v) w (fun a w' => a = v ∧ b.Holds w'.mem (xs.set i v)) (fun w' => b.Holds w'.mem xs) := by
  refine Act.ensures_bind (loan_start h hf) ?_
  rintro r w₁ ⟨_, _, h₁⟩
  refine Act.ensures_bind (Act.ensures_mono (looks_ok early h₁ he) (fun _ _ k => k) (fun _ k => k.elim)) ?_
  intro _ w₂ h₂
  refine Act.ensures_bind (R := fun _ w' => w' = w₂ ∧ i < b.len) (Act.ensures_guard (fun hc => ⟨rfl, hc⟩) (fun _ => h₂.owner)) ?_
  rintro _ w₃ ⟨rfl, hi⟩
  refine Act.ensures_bind (R := fun _ w' => b.Holds w'.mem (xs.set i v)) (ensures_write h₂.owner hi (fun _ hh _ => hh)) ?_
  intro _ w₄ h₄
  refine ensures_read h₄ hi (fun a _ ha hh _ => ⟨?_, hh⟩)
  have : i < xs.length := by have := h.len; omega
  simpa [this] using ha.symm

theorem send_dropped_fails : ∃ (w : World) (b : Buf) (xs : List Nat) (late : List Nat) (i v : Nat),
    b.Holds w.mem xs ∧ w.mem.Fresh ∧ (∀ j ∈ late, j < b.len) ∧ sendDropped b [] late i v w = .ub :=
  ⟨{ mem := packed [7] 0 }, packedBuf [7] 0, [7], [0], 0, 1, packed_holds [7] 0, packed_fresh [7] 0, by decide, rfl⟩

def changeAround (b : Buf) (kept : List Nat) (u v : Nat) : Act Nat := do
  let r ← Act.borrow b.ptr b.len .reserved
  Act.write (r.add 0) u
  looks b.ptr kept
  Act.write (r.add 0) v
  Act.read (r.add 0)

theorem kept_look_fails : ∃ (w : World) (b : Buf) (xs : List Nat) (u v : Nat),
    b.Holds w.mem xs ∧ w.mem.Fresh ∧ 0 < b.len ∧ changeAround b [0] u v w = .ub ∧
    ∃ w', changeAround b [] u v w = .ok v w' :=
  ⟨{ mem := packed [7] 0 }, packedBuf [7] 0, [7], 1, 2, packed_holds [7] 0, packed_fresh [7] 0, Nat.zero_lt_one, rfl, _, rfl⟩

end Looks

end Boundary

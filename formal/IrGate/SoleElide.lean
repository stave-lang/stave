import IrGate.SoleStep
set_option autoImplicit false

namespace Ir.Gate.Sole

open Elide (Shown needs rowsOf origin swapped agree Met)

abbrev noOne : FnId → Bool := fun _ => false

section
variable {G : FnId → Bool} {Z : Starts} {W : World} {A B C : Module}

theorem rows_kept (p : Part G A B C) {u : FnId} (h : G u = true) : rowsOf C u = rowsOf B u := by unfold rowsOf; rw [p.kept u h]

theorem needs_kept (p : Part G A B C) {u : FnId} (h : G u = true) : needs noOne A C u = needs noOne A B u := by unfold needs; rw [rows_kept p h]

theorem needs_back (p : Part G A B C) {u : FnId} (h : G u = false) : needs noOne A C u = [] := by
  unfold needs
  cases e : A.fn? u with
  | some x => rfl
  | none =>
    have : rowsOf C u = [] := by unfold rowsOf; rw [← p.back u h, e]; rfl
    rw [this]; split <;> rfl

theorem origin_kept (p : Part G A B C) {u : FnId} (h : G u = true) : origin A C u = origin A B u := by unfold origin; rw [p.kept u h]

theorem swapped_kept (p : Part G A B C) {to : Option FnId} {a b : Inst} (h : swapped A B to a b = true) (cl : ∀ v, b.op = .call v → G v = true) :
    swapped A C to a b = true := by
  unfold swapped at h ⊢
  split at h
  · rename_i u f _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨⟨(origin_kept p (cl u (by rw [h3]))).trans h1, h2⟩, h3⟩
  · cases h

theorem agree_kept (p : Part G A B C) {gone : Nat → Bool} {to : Nat → Option FnId} : ∀ (as bs : List Inst) (k q : Nat), (∀ b ∈ bs, ∀ v, b.op = .call v → G v = true) →
    agree A B gone to k q as bs = true → agree A C gone to k q as bs = true
  | [], [], _, _, _, _ => by simp only [agree]
  | [], _ :: _, _, _, _, h => by simp only [agree] at h; cases h
  | a :: as, bs, k, q, cl, h => by
    unfold agree at h ⊢
    split at h
    · rename_i g
      rw [ite_eq_left g]
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, agree_kept p as bs _ _ cl h.2⟩
    · rename_i g
      rw [ite_eq_right g]
      cases bs with
      | nil => cases h
      | cons b bs =>
        simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
        exact ⟨⟨h.1.1.imp id fun e => swapped_kept p e (cl b (by simp)), h.1.2⟩, agree_kept p as bs _ _ (fun b hb => cl b (by simp [hb])) h.2⟩

theorem shown_kept (p : Part G A B C) (cl : Closed G B) {f u : FnId} {c : Elide.Cert} {x y : Array Block} {bs : List Checked.Block} (hu : G u = true)
    (S : Shown noOne Z W A B f u c x y bs) : Shown noOne Z W A C f u c x y bs where
  left := S.left
  right := (mix_body (p.kept u hu)).2 ▸ S.right
  valid := S.valid
  closed := S.closed
  clear := S.clear
  head e := by subst e; exact (S.head rfl).trans (mix_body (p.kept f hu)).1
  sig := S.sig.trans (by simp only [Module.sig, (mix_body (p.kept u hu)).1])
  lost := S.lost
  first := by rw [needs_kept p hu]; exact S.first
  root := S.root
  block b m q h1 h2 := by
    obtain ⟨h3, h4, h5⟩ := S.block b m q h1 h2
    refine ⟨h3, h4, agree_kept p _ _ _ _ (fun i hi v hv => ?_) h5⟩
    obtain ⟨n, hn⟩ := List.getElem?_of_mem hi
    rw [Array.getElem?_toList] at hn
    have := cl.inst hu (b := c.at b) (k := q) (by simp only [Module.block?, S.right, Option.bind_some, h2]) hn
    unfold enters at this
    rwa [hv] at this
  gap := by rw [needs_kept p hu]; exact S.gap
  test := by rw [needs_kept p hu]; exact S.test
  swap b k v m i h1 h2 h3 args σ0 σ g F e h4 h5 := by
    rw [needs_kept p hu] at h5
    cases hv : G v with
    | true => rw [needs_kept p hv]; exact S.swap b k v m i h1 h2 h3 args σ0 σ g F e h4 h5
    | false => rw [needs_back p hv]; exact fun _ _ _ r hr => by cases hr

theorem settled_kept (p : Part G A B C) (cl : Closed G B) {f : FnId} (hf : G f = true) (h : Elide.Settled noOne Z W A B f) : Elide.Settled noOne Z W A C f := by
  obtain ⟨m1, m2⟩ := mix_body (p.kept f hf)
  cases h with
  | same i h1 h2 => exact .same i (h1.trans m1) (h2.trans m2)
  | shown i S => exact .shown i (shown_kept p cl hf S)
  | copy h1 h2 S => exact .copy ((origin_kept p hf).trans h1) h2 (shown_kept p cl hf S)
  | lax i => cases i

end

theorem lone_elide : Lone Elide.stage := by
  intro G W A B C hA hC tab size part cl ok
  refine Elide.refines_of hA hC (tab.trans part.tab) fun f => ?_
  cases h : G f with
  | false => exact .same rfl (mix_body (part.back f h)).1 (mix_body (part.back f h)).2
  | true =>
    refine settled_kept part cl h ?_
    rcases ok f h with ⟨h1, h2⟩ | ⟨_, h2⟩
    · exact .same rfl h1 h2
    · exact Elide.judged_settled (fun e => by cases e) rfl (Elide.check_judged h2)

end Ir.Gate.Sole

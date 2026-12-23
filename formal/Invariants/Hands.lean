import Invariants.Entry

open Model
open Checked (upd)

namespace Invariants.Flow

inductive Hand where
  | free
  | part (i k : Nat)
  | wild
deriving DecidableEq, Repr

def hand (H : List Hand) (r : Nat) : Hand := (H[r]?).getD .free

def within (S : List (Nat × Nat)) (i e : Nat) : Bool := S.any (fun s => s.1 = i ∧ e ≤ s.2)

def takes (H : List Hand) (d p k : Nat) : Bool :=
  match hand H d with
  | .wild => true
  | .free => hand H p = .free
  | .part i j => k ≤ j ∧ hand H p = .part i (j - k)

def loaded (H : List Hand) (d : Nat) : Bool :=
  match hand H d with
  | .part _ _ => false
  | _ => true

def handStore (H : List Hand) (S : List (Nat × Nat)) (p n : Nat) : Bool :=
  match hand H p with
  | .free => true
  | .part i k => within S i (k + n)
  | .wild => false

def handArg (H : List Hand) (S lent : List (Nat × Nat)) (a : Nat) : Bool :=
  match hand H a with
  | .free => true
  | .part i k => lends lent a && lent.all (fun s => s.1 ≠ a ∨ within S i (k + s.2))
  | .wild => false

def handOp (H : List Hand) (S : List (Nat × Nat)) : Op → Bool
  | .load _ _ _ => true
  | .store p xs => handStore H S p xs.length
  | .fill p => hand H p = .free
  | .shift d p k => takes H d p k
  | .share d p _ _ => takes H d p 0
  | .lend d p _ => takes H d p 0
  | .fresh d _ => loaded H d
  | .fetch d => loaded H d
  | .stash p => hand H p = .free
  | .number _ p => hand H p = .free
  | .free _ => true
  | .call args lent _ => args.all (handArg H S lent)

def hands (P : Prog) (H : List Hand) (S : List (Nat × Nat)) (n : Nat) : Bool :=
  P.all (fun B => B.ops.all (handOp H S)) && (List.range n).all (fun i =>
    match hand H i with
    | .wild => true
    | .free => !lends S i
    | .part j k => j = i ∧ k = 0)

def source (as : List Arg) (i : Nat) : Option Ptr := (as[i]?).map Arg.ptr

def Grips (m₀ m : Mem) (O : Tag → Prop) (src : Nat → Option Ptr) : Hand → Ptr → Prop
  | .wild, _ => True
  | .free, q => Born m₀ m O q.tag
  | .part i k, q => ∃ a, src i = some a ∧ q.block = a.block ∧ q.off = a.off + k ∧ Minted m₀ m a.tag q.tag

structure Handled (m₀ : Mem) (O : Tag → Prop) (src : Nat → Option Ptr) (H : List Hand) (x : Conf) : Prop where
  later : Later m₀ x.mem
  known : ∀ τ, x.known τ → Born m₀ x.mem O τ
  regs : ∀ r q, x.ptrs r = some q → Grips m₀ x.mem O src (hand H r) q

def Has (c : Conf) (τ : Tag) : Prop := c.known τ ∨ Passed c.ptrs τ

theorem within_some {S : List (Nat × Nat)} {i e : Nat} (h : within S i e = true) : ∃ n, (i, n) ∈ S ∧ e ≤ n := by
  obtain ⟨⟨j, n⟩, h1, h2⟩ := List.any_eq_true.mp h
  simp only [decide_eq_true_eq] at h2
  exact ⟨n, h2.1 ▸ h1, h2.2⟩

theorem Grips.later {m₀ m m' : Mem} {O : Tag → Prop} {src : Nat → Option Ptr} {c : Hand} {q : Ptr}
    (h : Grips m₀ m O src c q) (h₀ : Later m₀ m) (hl : Later m m') : Grips m₀ m' O src c q := by
  cases c with
  | wild => trivial
  | free => exact Born.after h (.refl _) h₀.next hl.next
  | part i k =>
    obtain ⟨a, h1, h2, h3, h4⟩ := h
    exact ⟨a, h1, h2, h3, h4.trans (.refl _) h₀.next hl.next⟩

theorem Handled.step {m₀ m m' : Mem} {O : Tag → Prop} {src : Nat → Option Ptr} {H : List Hand} {rest rest' : List Op}
    {next next' : List Nat} {ptrs : Nat → Option Ptr} {vals vals' : Nat → Option Nat} {K F F' : Tag → Prop}
    (g : Handled m₀ O src H ⟨rest, next, m, ptrs, vals, K, F⟩) (h : Later m m') :
    Handled m₀ O src H ⟨rest', next', m', ptrs, vals', K, F'⟩ :=
  ⟨g.later.trans h, fun τ hτ => (g.known τ hτ).after (.refl _) g.later.next h.next,
    fun r q hq => (g.regs r q hq).later g.later h⟩

theorem Handled.put {m₀ m : Mem} {O : Tag → Prop} {src : Nat → Option Ptr} {H : List Hand} {rest rest' : List Op}
    {next next' : List Nat} {ptrs : Nat → Option Ptr} {vals : Nat → Option Nat} {K F F' : Tag → Prop} {d : Nat} {r : Ptr}
    (g : Handled m₀ O src H ⟨rest, next, m, ptrs, vals, K, F⟩) (h : Grips m₀ m O src (hand H d) r) :
    Handled m₀ O src H ⟨rest', next', m, upd ptrs d (some r), vals, K, F'⟩ := by
  refine ⟨g.later, g.known, fun i q hq => ?_⟩
  rcases Decidable.em (i = d) with rfl | hne
  · simp only [upd, ite_true, Option.some.injEq] at hq; subst hq; exact h
  · simp only [upd, hne, ite_false] at hq; exact g.regs i q hq

theorem Grips.moved {m₀ m m' : Mem} {O : Tag → Prop} {src : Nat → Option Ptr} {H : List Hand} {d p k : Nat} {q r : Ptr}
    (h : takes H d p k = true) (hq : Grips m₀ m O src (hand H p) q) (h₀ : Later m₀ m) (hl : m.next ≤ m'.next)
    (hr : Minted m m' q.tag r.tag) (hb : r.block = q.block) (ho : r.off = q.off + k) :
    Grips m₀ m' O src (hand H d) r := by
  unfold takes at h
  split at h
  · rename_i e; rw [e]; trivial
  · rename_i e
    simp only [decide_eq_true_eq] at h
    rw [h] at hq
    rw [e]
    exact Born.after hq hr h₀.next hl
  · rename_i i j e
    simp only [decide_eq_true_eq] at h
    rw [h.2] at hq
    rw [e]
    obtain ⟨a, h1, h2, h3, h4⟩ := hq
    exact ⟨a, h1, hb.trans h2, by omega, h4.trans hr h₀.next hl⟩

theorem loaded_grips {m₀ m : Mem} {O : Tag → Prop} {src : Nat → Option Ptr} {H : List Hand} {d : Nat} {q : Ptr}
    (h : loaded H d = true) (hq : Born m₀ m O q.tag) : Grips m₀ m O src (hand H d) q := by
  unfold loaded at h
  split at h
  · cases h
  · rename_i hn
    cases e : hand H d with
    | wild => trivial
    | free => exact hq
    | part i k => exact absurd e (hn i k)

theorem has_put {K L F : Tag → Prop} {ptrs : Nat → Option Ptr} {d : Nat} {r : Ptr} {rest : List Op} {next : List Nat}
    {m : Mem} {vals : Nat → Option Nat} (hK : ∀ τ, K τ → L τ) (hp : ∀ i q, ptrs i = some q → L q.tag) (hr : L r.tag) :
    ∀ τ, Has ⟨rest, next, m, upd ptrs d (some r), vals, K, F⟩ τ → L τ := by
  rintro τ (h | ⟨i, q, hq, rfl⟩)
  · exact hK τ h
  · rcases Decidable.em (i = d) with rfl | hne
    · simp only [upd, ite_true, Option.some.injEq] at hq; subst hq; exact hr
    · simp only [upd, hne, ite_false] at hq; exact hp i q hq

theorem allowed_tame {F O : Tag → Prop} {src : Nat → Option Ptr} {S : List (Nat × Nat)} {m₀ m : Mem} {e : Event}
    (h : ∀ p, ¬ Writes p e) : Allowed F O src S m₀ m e :=
  ⟨fun p v he => absurd ⟨v, .inr he⟩ (h p), fun p hw => absurd hw (h p)⟩

theorem poured {F G O L : Tag → Prop} {src : Nat → Option Ptr} {S : List (Nat × Nat)} {m₀ m m' : Mem} {q : Ptr}
    {vs : List Nat} (h : Pours F m q vs m') (hF : ∀ u, G u → F u) (h₀ : Later m₀ m) (hL : L q.tag)
    (hS : Born m₀ m O q.tag ∨ ∃ i n a, (i, n) ∈ S ∧ src i = some a ∧ Minted m₀ m a.tag q.tag ∧
      q.block = a.block ∧ a.off ≤ q.off ∧ q.off + vs.length ≤ a.off + n) :
    ∃ L', Roams (Allowed G O src S m₀) L m L' m' ∧ ∀ τ, L τ → L' τ := by
  refine h.roams (m₀ := m) hL (.refl _) (fun hl hf hq => ⟨hf.fewer hF, fun p hw => ?_⟩)
  obtain ⟨j, hj, rfl⟩ := hq p hw
  rcases hS with hS | ⟨i, n, a, h1, h2, h3, h4, h5, h6⟩
  · exact .inl (Born.after hS (.refl _) h₀.next hl.next)
  · refine .inr ⟨i, n, a, h1, h2, h3.trans (.refl _) h₀.next hl.next, h4, ?_, ?_⟩ <;> simp only [Ptr.add] <;> omega

theorem arg_open {K O : Tag → Prop} {src : Nat → Option Ptr} {S lent : List (Nat × Nat)} {H : List Hand}
    {args : List Nat} {m₀ m : Mem} {ptrs : Nat → Option Ptr} (ha : args.all (handArg H S lent) = true)
    (hr : ∀ r q, ptrs r = some q → Grips m₀ m (Rooted O) src (hand H r) q) (hK : ∀ τ, K τ → Born m₀ m (Rooted O) τ) :
    ∀ κ, Openly K (given ptrs args) lent κ → Born m₀ m (Rooted O) κ := by
  rintro κ (hκ | ⟨a, q, hq, hn, rfl⟩)
  · exact hK κ hκ
  · obtain ⟨h1, h2⟩ := given_some hq
    have h3 := List.all_eq_true.mp ha a h1
    have h4 := hr a q h2
    unfold handArg at h3
    split at h3
    · rename_i e; rw [e] at h4; exact h4
    · simp only [Bool.and_eq_true] at h3
      obtain ⟨n, hn'⟩ := lends_iff.mp h3.1
      exact absurd hn' (hn n)
    · cases h3

theorem call_allowed {K F G O : Tag → Prop} {src : Nat → Option Ptr} {S lent : List (Nat × Nat)} {H : List Hand}
    {args : List Nat} {m₀ m m₁ : Mem} {ptrs : Nat → Option Ptr} {e : Event} (ha : args.all (handArg H S lent) = true)
    (hr : ∀ r q, ptrs r = some q → Grips m₀ m (Rooted O) src (hand H r) q) (hK : ∀ τ, K τ → Born m₀ m (Rooted O) τ)
    (hF : ∀ u, G u → F u) (h₀ : Later m₀ m) (hl : Later m m₁)
    (h : Allowed F (Rooted (Openly K (given ptrs args) lent)) (given ptrs args) lent m m₁ e) :
    Allowed G (Rooted O) src S m₀ m₁ e := by
  refine ⟨h.1.fewer hF, fun p hw => ?_⟩
  rcases h.2 p hw with h | ⟨a, n, q, hn, hq, hm, hb, h1, h2⟩
  · exact .inl (h.rooted (arg_open ha hr hK) h₀.next hl.next)
  · obtain ⟨h3, h4⟩ := given_some hq
    have h5 := List.all_eq_true.mp ha a h3
    have h6 := hr a q h4
    unfold handArg at h5
    split at h5
    · rename_i e
      rw [e] at h6
      exact .inl (Born.after h6 hm h₀.next hl.next)
    · rename_i i k e
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h5
      rw [e] at h6
      obtain ⟨b, h7, h8, h9, h10⟩ := h6
      obtain ⟨n', h11, h12⟩ := within_some ((h5.2 _ hn).resolve_left (fun g => g rfl))
      simp only at h12
      exact .inr ⟨i, n', b, h11, h7, h10.trans hm h₀.next hl.next, hb.trans h8, by omega, by omega⟩
    · cases h5

theorem step_hands {P : Prog} {H : List Hand} {S : List (Nat × Nat)} {m₀ : Mem} {O G L : Tag → Prop}
    {src : Nat → Option Ptr} {x y : Conf} (hP : ∀ B ∈ P, B.ops.all (handOp H S) = true) (hs : Step P x y)
    (hx : x.rest.all (handOp H S) = true) (g : Handled m₀ (Rooted O) src H x) (hG : ∀ u, G u → x.fence u)
    (hL : ∀ τ, Has x τ → L τ) (hc : Closed L) :
    ∃ L', Roams (Allowed G (Rooted O) src S m₀) L x.mem L' y.mem ∧ (∀ τ, Has y τ → L' τ) ∧ Handled m₀ (Rooted O) src H y ∧
      y.rest.all (handOp H S) = true := by
  cases hs with
  | @load d p _ _ _ m m' _ _ _ _ q v hq hr =>
    simp only [List.all_cons, Bool.and_eq_true] at hx
    have he := read_event hr
    exact ⟨_, .move (e := .deed (.access (.read q))) (hL _ (.inr ⟨p, q, hq, rfl⟩))
      (allowed_tame (fun _ => quiet_read)) he .stop, fun τ hτ => .inl (hL τ hτ), g.step (.one he), hx.2⟩
  | @store p xs vs _ _ m m' _ _ _ _ q hq hn hw =>
    simp only [List.all_cons, Bool.and_eq_true] at hx
    obtain ⟨L', h1, h2⟩ := poured (S := S) (src := src) (O := Rooted O) hw hG g.later (hL _ (.inr ⟨p, q, hq, rfl⟩)) (by
      have h1 := hx.1
      have h2 := g.regs p q hq
      simp only [handOp, handStore] at h1
      split at h1
      · rename_i e; rw [e] at h2; exact .inl h2
      · rename_i i k e
        rw [e] at h2
        obtain ⟨a, h3, h4, h5, h6⟩ := h2
        obtain ⟨n, h7, h8⟩ := within_some h1
        exact .inr ⟨i, n, a, h7, h3, h6, h4, by omega, by rw [← hn.1]; omega⟩
      · cases h1)
    exact ⟨L', h1, fun τ hτ => h2 τ (hL τ hτ), g.step hw.later, hx.2⟩
  | @fill p vs _ _ m m' _ _ _ _ q hq hw =>
    simp only [List.all_cons, Bool.and_eq_true] at hx
    obtain ⟨L', h1, h2⟩ := poured (S := S) (src := src) (O := Rooted O) hw hG g.later (hL _ (.inr ⟨p, q, hq, rfl⟩)) (by
      have h1 := hx.1
      have h2 := g.regs p q hq
      simp only [handOp, decide_eq_true_eq] at h1
      rw [h1] at h2
      exact .inl h2)
    exact ⟨L', h1, fun τ hτ => h2 τ (hL τ hτ), g.step hw.later, hx.2⟩
  | @shift d p k _ _ _ _ _ _ _ q hq =>
    simp only [List.all_cons, Bool.and_eq_true] at hx
    exact ⟨_, .stop, has_put (fun τ h => hL τ (.inl h)) (fun i q h => hL _ (.inr ⟨i, q, h, rfl⟩))
      (hL _ (.inr ⟨p, q, hq, rfl⟩)), g.put ((g.regs p q hq).moved hx.1 g.later (Nat.le_refl _) (.refl _) rfl rfl), hx.2⟩
  | @share d p n cell _ _ m m' _ _ _ _ q r hq hb =>
    simp only [List.all_cons, Bool.and_eq_true] at hx
    have he := borrow_event hb
    have hp := borrow_ptr hb
    have hn := borrow_next hb
    refine ⟨_, .move (e := .deed (.borrow q n (shareKind cell))) (hL _ (.inr ⟨p, q, hq, rfl⟩))
      (allowed_tame (fun _ => quiet_borrow)) he .stop,
      has_put (fun τ h => .inl (hL τ (.inl h))) (fun i q h => .inl (hL _ (.inr ⟨i, q, h, rfl⟩))) (.inr (by rw [hp])),
      ?_, hx.2⟩
    refine (g.step (rest' := []) (next' := []) (F' := fun _ => False) (.one he)).put
      ((g.regs p q hq).moved hx.1 g.later (show m.next ≤ m'.next by omega)
      (show Minted m m' _ _ by rw [hp]; exact .child (by omega) _)
      (by rw [hp]) (by rw [hp]; rfl))
  | @lend d p n _ _ m m' _ _ _ _ q r hq hb =>
    simp only [List.all_cons, Bool.and_eq_true] at hx
    have he := borrow_event hb
    have hp := borrow_ptr hb
    have hn := borrow_next hb
    refine ⟨_, .move (e := .deed (.borrow q n .reserved)) (hL _ (.inr ⟨p, q, hq, rfl⟩))
      (allowed_tame (fun _ => quiet_borrow)) he .stop,
      has_put (fun τ h => .inl (hL τ (.inl h))) (fun i q h => .inl (hL _ (.inr ⟨i, q, h, rfl⟩))) (.inr (by rw [hp])),
      ?_, hx.2⟩
    refine (g.step (rest' := []) (next' := []) (F' := fun _ => False) (.one he)).put
      ((g.regs p q hq).moved hx.1 g.later (show m.next ≤ m'.next by omega)
      (show Minted m m' _ _ by rw [hp]; exact .child (by omega) _)
      (by rw [hp]) (by rw [hp]; rfl))
  | @fresh d n _ _ m _ _ _ _ =>
    simp only [List.all_cons, Bool.and_eq_true] at hx
    have he : event m (.deed (.alloc n)) = some (m.alloc n).2 := rfl
    refine ⟨_, .move (e := .deed (.alloc n)) trivial (allowed_tame (fun _ => quiet_alloc)) he .stop,
      has_put (fun τ h => .inl (hL τ (.inl h))) (fun i q h => .inl (hL _ (.inr ⟨i, q, h, rfl⟩))) (.inr rfl), ?_, hx.2⟩
    refine (g.step (rest' := []) (next' := []) (F' := fun _ => False) (.one he)).put
      (loaded_grips hx.1 ⟨[], .inr rfl, [m.next], rfl, fun k hk => ?_⟩)
    simp only [List.mem_singleton] at hk
    subst hk
    exact ⟨g.later.next, Nat.lt_succ_self _⟩
  | @fetch d _ _ _ _ _ _ _ q hq =>
    simp only [List.all_cons, Bool.and_eq_true] at hx
    refine ⟨_, .stop, has_put (fun τ h => hL τ (.inl h)) (fun i q h => hL _ (.inr ⟨i, q, h, rfl⟩))
      (hc.rooted (fun τ h => hL τ (.inl h)) _ hq),
      g.put (loaded_grips hx.1 ?_), hx.2⟩
    obtain ⟨κ, h1, h2 | h2⟩ := hq
    · exact h2 ▸ g.known κ h1
    · exact h2 ▸ (g.known κ h1).root_of
  | @stash p _ _ _ _ _ _ _ q hq =>
    simp only [List.all_cons, Bool.and_eq_true] at hx
    refine ⟨_, .stop, ?_, ⟨g.later, ?_, g.regs⟩, hx.2⟩
    · rintro τ ((h | h) | h)
      · exact hL τ (.inl h)
      · exact h ▸ hL _ (.inr ⟨p, q, hq, rfl⟩)
      · exact hL τ (.inr h)
    · rintro τ (h | rfl)
      · exact g.known τ h
      · have h1 := hx.1
        have h2 := g.regs p q hq
        simp only [handOp, decide_eq_true_eq] at h1
        rw [h1] at h2
        exact h2
  | @number d p v _ _ _ _ _ _ _ q hq =>
    simp only [List.all_cons, Bool.and_eq_true] at hx
    refine ⟨_, .stop, ?_, ⟨g.later, ?_, g.regs⟩, hx.2⟩
    · rintro τ ((h | h) | h)
      · exact hL τ (.inl h)
      · exact h ▸ hL _ (.inr ⟨p, q, hq, rfl⟩)
      · exact hL τ (.inr h)
    · rintro τ (h | rfl)
      · exact g.known τ h
      · have h1 := hx.1
        have h2 := g.regs p q hq
        simp only [handOp, decide_eq_true_eq] at h1
        rw [h1] at h2
        exact h2
  | @free p _ _ m m' _ _ _ _ q hq hf =>
    simp only [List.all_cons, Bool.and_eq_true] at hx
    have he : event m (.deed (.free q)) = some m' := hf
    exact ⟨_, .move (e := .deed (.free q)) (hL _ (.inr ⟨p, q, hq, rfl⟩)) (allowed_tame (fun _ => quiet_free)) he .stop,
      fun τ hτ => .inl (hL τ hτ), g.step (.one he), hx.2⟩
  | @call args lent keeps _ _ m m' ptrs _ K F K' K'' hr hp hK' hK =>
    simp only [List.all_cons, Bool.and_eq_true] at hx
    have ha := hx.1
    simp only [handOp] at ha
    obtain ⟨L', h1, h2, h3⟩ := hr.recast (O := Rooted (fun τ => K τ ∨ Passed (given ptrs args) τ)) (L := L)
      (E' := Allowed G (Rooted O) src S m₀) (.refl _) (fun τ hτ => .known hτ) (hc.rooted (by
        rintro τ (h | ⟨a, q, hq, rfl⟩)
        · exact hL τ (.inl h)
        · exact hL _ (.inr ⟨a, q, (given_some hq).2, rfl⟩)))
      (fun hl _ hE => call_allowed ha g.regs g.known hG g.later hl hE)
    refine ⟨L', h1, ?_, ⟨g.later.trans hr.later, fun τ hτ => ?_, fun r q hq => (g.regs r q hq).later g.later hr.later⟩, hx.2⟩
    · rintro τ (h | h)
      · exact h2 τ (hK' τ h)
      · exact h3 τ (hL τ (.inr h))
    · exact (hK τ hτ).rooted (arg_open ha g.regs g.known) g.later.next hr.later.next
  | jump hj hB =>
    exact ⟨_, .stop, hL, ⟨g.later, g.known, g.regs⟩, hP _ (List.mem_of_getElem? hB)⟩

theorem step_fence {P : Prog} {x y : Conf} (h : Step P x y) : ∀ u, x.fence u → y.fence u := by
  cases h <;> first | exact fun _ h => h | exact fun _ => .inl

theorem steps_fence {P : Prog} {x y : Conf} (h : Steps P x y) : ∀ u, x.fence u → y.fence u := by
  induction h with
  | refl => exact fun _ h => h
  | tail _ h2 ih => exact fun u hu => step_fence h2 u (ih u hu)

theorem steps_hands {P : Prog} {H : List Hand} {S : List (Nat × Nat)} {m₀ : Mem} {O G L : Tag → Prop}
    {src : Nat → Option Ptr} {x y : Conf} (hP : ∀ B ∈ P, B.ops.all (handOp H S) = true) (hs : Steps P x y)
    (hx : x.rest.all (handOp H S) = true) (g : Handled m₀ (Rooted O) src H x) (hG : ∀ u, G u → x.fence u)
    (hL : ∀ τ, Has x τ → L τ) (hc : Closed L) :
    ∃ L', Roams (Allowed G (Rooted O) src S m₀) L x.mem L' y.mem ∧ (∀ τ, Has y τ → L' τ) ∧ Handled m₀ (Rooted O) src H y ∧
      y.rest.all (handOp H S) = true := by
  induction hs with
  | refl => exact ⟨_, .stop, hL, g, hx⟩
  | tail h1 h2 ih =>
    obtain ⟨L₁, h3, h4, h5, h6⟩ := ih
    obtain ⟨L₂, h7, h8, h9, h10⟩ := step_hands hP h2 h6 h5 (fun u hu => steps_fence h1 u (hG u hu)) h4 (h3.closed hc)
    exact ⟨L₂, h3.trans h7, h8, h9, h10⟩

end Invariants.Flow

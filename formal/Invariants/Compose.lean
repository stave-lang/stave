import Invariants.Hands

open Model

namespace Invariants.Flow

def wired (args : List Nat) (S : List (Nat × Nat)) : List (Nat × Nat) :=
  S.filterMap (fun s => (args[s.1]?).map (fun a => (a, s.2)))

def Handed (as : List Arg) (args : List Nat) (ptrs : Nat → Option Ptr) : Prop :=
  ∀ (i : Nat) (x : Arg), as[i]? = some x → ∃ a : Nat, args[i]? = some a ∧ ptrs a = some x.ptr

theorem wired_mem {args : List Nat} {S : List (Nat × Nat)} {a n : Nat} :
    (a, n) ∈ wired args S ↔ ∃ i, (i, n) ∈ S ∧ args[i]? = some a := by
  simp only [wired, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨i, k⟩, h1, b, h2, rfl, rfl⟩; exact ⟨i, h1, h2⟩
  · rintro ⟨i, h1, h2⟩; exact ⟨(i, n), h1, a, h2, rfl, rfl⟩

theorem _root_.Invariants.Roams.allow {E E' : Mem → Event → Prop} {K K' : Tag → Prop} {m m' : Mem}
    (h : Roams E K m K' m') (hE : ∀ m e, E m e → E' m e) : Roams E' K m K' m' := by
  induction h with
  | stop => exact .stop
  | move hu he hs _ ih => exact .move hu (hE _ _ he) hs ih

theorem enter_roams {E : Mem → Event → Prop} (hE : ∀ m e, (∀ p, ¬ Writes p e) → E m e) :
    ∀ {as : List Arg} {m m' : Mem} {ps : List Ptr} {L : Tag → Prop}, enter m as = some (ps, m') →
    (∀ x ∈ as, L x.ptr.tag) →
    ∃ L', Roams E L m L' m' ∧ (∀ (i : Nat) (p : Ptr), ps[i]? = some p → L' p.tag) ∧ ∀ τ, L τ → L' τ
  | [], m, m', ps, L, h, hL => by cases h; exact ⟨L, .stop, fun i p hp => by simp at hp, fun _ h => h⟩
  | .raw q :: as, m, m', ps, L, h, hL => by
    obtain ⟨⟨ps', m₁⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    obtain ⟨L', h3, h4, h5⟩ := enter_roams hE h1 (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    refine ⟨L', h3, fun i p hp => ?_, h5⟩
    cases i with
    | zero => cases hp; exact h5 _ (hL _ List.mem_cons_self)
    | succ i => exact h4 i p hp
  | .ref q n k :: as, m, m', ps, L, h, hL => by
    obtain ⟨⟨r, m₁⟩, hb, hmap⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ps', m₂⟩, h1, h2⟩ := Option.map_eq_some_iff.mp hmap
    cases h2
    obtain ⟨L', h3, h4, h5⟩ := enter_roams (L := Learns L m (.deed (.borrow q n k))) hE h1
      (fun x hx => .inl (hL x (List.mem_cons_of_mem _ hx)))
    refine ⟨L', .move (e := .deed (.borrow q n k)) (hL _ List.mem_cons_self) (hE _ _ (fun _ => quiet_borrow))
      (borrow_event hb) h3, fun i p hp => ?_, fun τ hτ => h5 τ (.inl hτ)⟩
    cases i with
    | zero =>
      cases hp
      refine h5 _ (.inr ?_)
      rw [borrow_ptr hb]
    | succ i => exact h4 i p hp

theorem source_some {as : List Arg} {i : Nat} {q : Ptr} (h : source as i = some q) : ∃ x, as[i]? = some x ∧ x.ptr = q :=
  Option.map_eq_some_iff.mp h

theorem hands_start {P : Prog} {H : List Hand} {S : List (Nat × Nat)} {as : List Arg} {ps : List Ptr} {m₀ m₁ : Mem}
    {K F : Tag → Prop} {vals : Nat → Option Nat} {rest : List Op} {next : List Nat}
    (hh : hands P H S as.length = true) (he : enter m₀ as = some (ps, m₁)) :
    Handled m₀ (Rooted (Openly K (source as) S)) (source as) H ⟨rest, next, m₁, arrived ps, vals, K, F⟩ := by
  refine ⟨enter_later he, fun τ hτ => .known (.self (.inl hτ)), fun r q hq => ?_⟩
  obtain ⟨x, h1, h2, h3, h4⟩ := enter_arg he hq
  have hs : source as r = some x.ptr := by simp [source, h1]
  simp only [hands, Bool.and_eq_true] at hh
  have h5 := List.all_eq_true.mp hh.2 r (List.mem_range.mpr (List.getElem?_eq_some_iff.mp h1).1)
  split at h5
  · rename_i e; rw [e]; trivial
  · rename_i e
    rw [e]
    refine ⟨_, .inl (.self (.inr ⟨r, x.ptr, hs, fun n hn => ?_, rfl⟩)), h4⟩
    rw [lends_iff.mpr ⟨n, hn⟩] at h5
    cases h5
  · rename_i j k e
    simp only [decide_eq_true_eq] at h5
    rw [e, h5.1, h5.2]
    exact ⟨_, hs, h2, h3, h4⟩

theorem run_is_a_call {Pc P : Prog} {H : List Hand} {S : List (Nat × Nat)} {as : List Arg} {ps : List Ptr}
    {m₀ m₁ : Mem} {args : List Nat} {ptrs : Nat → Option Ptr} {vals vals₀ : Nat → Option Nat}
    {keeps : Option (Nat × Nat)} {K F F₀ : Tag → Prop} {B : Block} {y : Conf} {rest : List Op} {next : List Nat}
    (hh : hands P H S as.length = true) (hB : P[0]? = some B) (he : enter m₀ as = some (ps, m₁))
    (hargs : Handed as args ptrs) (hn : args.Nodup)
    (hF : ∀ u, F u → F₀ u) (hs : Steps P ⟨B.ops, B.next, m₁, arrived ps, vals₀, K, F₀⟩ y)
    (hp : Promised keeps ptrs m₀ y.mem) :
    Step Pc ⟨.call args (wired args S) keeps :: rest, next, m₀, ptrs, vals, K, F⟩
      ⟨rest, next, y.mem, ptrs, vals, y.known, F⟩ := by
  have hP : ∀ B ∈ P, B.ops.all (handOp H S) = true := by
    simp only [hands, Bool.and_eq_true] at hh
    exact List.all_eq_true.mp hh.1
  have hwire : ∀ i q, source as i = some q → ∃ a, args[i]? = some a ∧ given ptrs args a = some q := by
    intro i q hq
    obtain ⟨x, h1, rfl⟩ := source_some hq
    obtain ⟨a, h2, h3⟩ := hargs i x h1
    exact ⟨a, h2, by simp only [given, List.mem_of_getElem? h2, ite_true]; exact h3⟩
  have hopen : ∀ τ, Openly K (source as) S τ → Openly K (given ptrs args) (wired args S) τ := by
    rintro τ (h | ⟨i, q, hq, hS, rfl⟩)
    · exact .inl h
    · obtain ⟨a, h1, h2⟩ := hwire i q hq
      refine .inr ⟨a, q, h2, fun n hw => ?_, rfl⟩
      obtain ⟨j, h3, h4⟩ := wired_mem.mp hw
      have : i = j := (hn.getElem?_inj (List.getElem?_eq_some_iff.mp h1).1).mp (h1.trans h4.symm)
      exact hS n (this ▸ h3)
  have hborn : ∀ m τ, Born m₀ m (Rooted (Openly K (source as) S)) τ →
      Born m₀ m (Rooted (Openly K (given ptrs args) (wired args S))) τ :=
    fun m τ ⟨κ, h1, h2⟩ => ⟨κ, h1.imp_left (fun h => h.mono hopen), h2⟩
  obtain ⟨L₁, h1, h2, h3⟩ := enter_roams (E := Allowed F (Rooted (Openly K (source as) S)) (source as) S m₀)
    (L := Rooted (fun τ => K τ ∨ Passed (given ptrs args) τ)) (fun _ _ => allowed_tame) he (fun x hx => by
      obtain ⟨i, hi⟩ := List.getElem?_of_mem hx
      obtain ⟨a, _, h⟩ := hwire i x.ptr (by simp [source, hi])
      exact .self (.inr ⟨a, _, h, rfl⟩))
  obtain ⟨L₂, h4, h5, h6, _⟩ := steps_hands hP hs (hP B (List.mem_of_getElem? hB))
    (hands_start (F := F₀) (vals := vals₀) (rest := B.ops) (next := B.next) (K := K) hh he) hF (L := L₁) (by
      rintro τ (h | ⟨i, q, hq, rfl⟩)
      · exact h3 τ (.self (.inl h))
      · exact h2 i q hq) (h1.closed (fun τ h => h.root))
  refine .call ((h1.trans h4).allow (fun m e hE => ⟨hE.1, fun p hw => ?_⟩)) hp (fun τ hτ => h5 τ (.inl hτ))
    (fun τ hτ => hborn _ τ (h6.known τ hτ))
  rcases hE.2 p hw with h | ⟨i, n, q, h7, h8, h9⟩
  · exact .inl (hborn _ _ h)
  · obtain ⟨a, h10, h11⟩ := hwire i q h8
    exact .inr ⟨a, n, q, wired_mem.mpr ⟨i, h7, h10⟩, h11, h9⟩

theorem checked_callee_is_a_call {Pc P : Prog} {c : Cert} {H : List Hand} {S : List (Nat × Nat)} {h n g v a : Nat}
    {shared : Bool} {l : Place} {B : Block} {as : List Arg} {ps : List Ptr} {m₀ m₁ m m' : Mem} {q₀ q : Ptr}
    {args : List Nat} {ptrs ptrs₁ : Nat → Option Ptr} {vals vals₀ vals₁ : Nat → Option Nat}
    {K K₁ F F₀ F₁ : Tag → Prop} {d p w : Nat} {rest rest₁ : List Op} {next next₁ : List Nat}
    (ha : accept P c l.off h (List.range as.length) shared { same := some g } = true)
    (hh : hands P H S as.length = true) (hB : P[0]? = some B)
    (hf : m₀.Fresh) (hold : ∀ x ∈ as, Known m₀ x.ptr.tag) (hK : ∀ τ, K τ → Old m₀ τ)
    (he : enter m₀ as = some (ps, m₁)) (hp : as[h]? = some (.ref q₀ n (entryKind shared)))
    (hb : ps[h]? = some l.base) (hl : l.off < n)
    (hargs : Handed as args ptrs) (hn : args.Nodup)
    (hF : ∀ u, F u → F₀ u) (hv : m₀.valAt q₀.block (q₀.off + l.off) = some v) (hg : vals₀ g = some v)
    (hs : Steps P ⟨B.ops, B.next, m₁, arrived ps, vals₀, K, F₀⟩
      ⟨.load d p (some g) :: rest₁, next₁, m, ptrs₁, vals₁, K₁, F₁⟩)
    (hkeep : ∀ B ∈ P, leaves g B.ops = true) (hq : ptrs₁ p = some q) (hr : m.read q = some (w, m'))
    (hw : args[h]? = some a) :
    Step Pc ⟨.call args (wired args S) (some (a, l.off)) :: rest, next, m₀, ptrs, vals, K, F⟩
      ⟨rest, next, m', ptrs, vals, K₁, F⟩ := by
  have hexit := callee_keeps_promise ha hB hf hold hK he hp hb hl hv hg hs hkeep hq hr
  refine run_is_a_call hh hB he hargs hn hF (.tail hs (.load hq hr)) (fun a' k' hk => ?_)
  cases hk
  obtain ⟨a', h1, h2⟩ := hargs h _ hp
  rw [hw] at h1
  cases h1
  exact ⟨q₀, v, h2, hv, hexit.2⟩

theorem any_callee_is_a_call {Pc P : Prog} {as : List Arg} {ps : List Ptr} {m₀ m₁ : Mem} {args : List Nat}
    {ptrs : Nat → Option Ptr} {vals vals₀ : Nat → Option Nat} {K F F₀ : Tag → Prop} {B : Block} {y : Conf}
    {rest : List Op} {next : List Nat} (hB : P[0]? = some B) (he : enter m₀ as = some (ps, m₁))
    (hargs : Handed as args ptrs) (hn : args.Nodup)
    (hF : ∀ u, F u → F₀ u) (hs : Steps P ⟨B.ops, B.next, m₁, arrived ps, vals₀, K, F₀⟩ y) :
    Step Pc ⟨.call args [] none :: rest, next, m₀, ptrs, vals, K, F⟩ ⟨rest, next, y.mem, ptrs, vals, y.known, F⟩ := by
  have hfree : ∀ r, hand [] r = .free := fun _ => rfl
  refine run_is_a_call (H := []) (S := []) ?_ hB he hargs hn hF hs (fun _ _ h => by cases h)
  simp only [hands, Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun B _ o _ => ?_, fun i _ => by simp [hfree, lends]⟩
  cases o <;> simp [handOp, handStore, takes, loaded, handArg, hfree]

end Invariants.Flow

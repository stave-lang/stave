import IrWf.Act
set_option autoImplicit false

namespace Ir.Wf

theorem shift (p i : Nat) : p + (i + 1) = p + 1 + i := by omega

def Site (k : Block) (p : Nat) (v : Vid) : Prop :=
  (∃ t, k.params[p]? = some (v, t)) ∨ ∃ q i, p = k.params.length + q ∧ k.insts[q]? = some i ∧ i.res = some v

namespace Names

structure Made (S : Nat → Nat → Vid → Prop) (N : Names) : Prop where
  home : N.home.size = N.tys.size
  place : N.place.size = N.tys.size
  site : ∀ v, (N.ty v).isSome = true → S (N.at_ v) (N.pos v) v

variable {S : Nat → Nat → Vid → Prop} {N : Names}

theorem Made.put (h : Made S N) {b p : Nat} {v : Vid} (t : Option Ty) (hs : S b p v) : Made S (N.put b p v t) where
  home := by simp [Names.put, h.home]
  place := by simp [Names.put, h.place]
  site w hw := by
    have old := h.site w
    simp only [Names.put, Names.ty, Names.at_, Names.pos, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds,
      h.home, h.place] at hw old ⊢
    by_cases e : v = w
    · subst e
      by_cases l : v < N.tys.size
      · simpa [l] using hs
      · simp [l] at hw
    · simp only [e, ite_false] at hw ⊢
      exact old hw

theorem Made.putAll {b : Nat} : ∀ {l : List (Vid × Ty)} {N : Names} {p : Nat}, Made S N →
    (∀ i v t, l[i]? = some (v, t) → S b (p + i) v) → Made S (N.putAll b p l)
  | [], _, _, h, _ => h
  | (v, t) :: l, N, p, h, hs => by
    unfold Names.putAll
    refine (h.put (some t) (hs 0 v t rfl)).putAll fun i w u hi => ?_
    have := hs (i + 1) w u hi
    rwa [shift] at this

theorem Made.putInsts {b : Nat} : ∀ {l : List Inst} {N : Names} {p : Nat}, Made S N →
    (∀ i x v, l[i]? = some x → x.res = some v → S b (p + i) v) → Made S (N.putInsts b p l)
  | [], _, _, h, _ => h
  | x :: l, N, p, h, hs => by
    have next : ∀ i y v, l[i]? = some y → y.res = some v → S b (p + 1 + i) v := by
      intro i y v hi hv
      have := hs (i + 1) y v hi hv
      rwa [shift] at this
    unfold Names.putInsts
    split
    · rename_i v hv; exact (h.put x.ty (hs 0 x v rfl hv)).putInsts next
    · exact h.putInsts next

theorem Made.putBlocks : ∀ {l : List Block} {N : Names} {b : Nat}, Made S N →
    (∀ i k p v, l[i]? = some k → Site k p v → S (b + i) p v) → Made S (N.putBlocks b l)
  | [], _, _, h, _ => h
  | k :: l, N, b, h, hs => by
    unfold Names.putBlocks
    refine Made.putBlocks (Made.putInsts (Made.putAll h fun i v t hi => ?_) fun i x v hi hv => ?_) fun i k' p v hi hp => ?_
    · exact hs 0 k _ v rfl (.inl ⟨t, by simpa using hi⟩)
    · exact hs 0 k _ v rfl (.inr ⟨i, x, rfl, by simpa using hi, hv⟩)
    · have := hs (i + 1) k' p v hi hp
      rwa [shift] at this

theorem make_made (bs : Array Block) : Made (fun b p v => ∃ k, bs[b]? = some k ∧ Site k p v) (make bs) := by
  unfold make
  refine Made.putBlocks ⟨by simp, by simp, fun v h => ?_⟩ fun i k p v hi hp => ⟨k, by simpa using hi, hp⟩
  simp only [Names.ty, Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at h
  split at h <;> cases h

theorem is_iff {b p : Nat} {v : Vid} {t : Option Ty} :
    N.is b p v t = true ↔ t.isSome = true ∧ N.ty v = t ∧ N.at_ v = b ∧ N.pos v = p := by
  simp [Names.is, and_assoc]

theorem params_get {b : Nat} : ∀ {l : List (Vid × Ty)} {p i : Nat} {v : Vid} {t : Ty}, N.params b p l = true →
    l[i]? = some (v, t) → N.is b (p + i) v (some t) = true
  | (w, u) :: l, p, i, v, t, h, hi => by
    simp only [Names.params, Bool.and_eq_true] at h
    cases i with
    | zero => cases hi; exact h.1
    | succ i =>
      have := params_get h.2 (i := i) hi
      rwa [← shift] at this

theorem insts_get {b : Nat} : ∀ {l : List Inst} {p i : Nat} {x : Inst} {v : Vid}, N.insts b p l = true →
    l[i]? = some x → x.res = some v → N.is b (p + i) v x.ty = true
  | y :: l, p, i, x, v, h, hi, hv => by
    simp only [Names.insts, Bool.and_eq_true] at h
    cases i with
    | zero => cases hi; rw [hv] at h; exact h.1
    | succ i =>
      have := insts_get h.2 (i := i) hi hv
      rwa [← shift] at this

theorem block_param {b i : Nat} {k : Block} {v : Vid} {t : Ty} (h : N.block b k = true) (hi : k.params[i]? = some (v, t)) :
    N.ty v = some t ∧ N.at_ v = b ∧ N.pos v = i := by
  have := is_iff.mp (params_get (Bool.and_eq_true _ _ ▸ h).1 hi)
  simpa using this.2

theorem block_inst {b i : Nat} {k : Block} {x : Inst} {v : Vid} (h : N.block b k = true) (hi : k.insts[i]? = some x)
    (hv : x.res = some v) : x.ty.isSome = true ∧ N.ty v = x.ty ∧ N.at_ v = b ∧ N.pos v = k.params.length + i :=
  is_iff.mp (insts_get (Bool.and_eq_true _ _ ▸ h).2 (by simpa using hi) hv)

theorem block_def {b : Nat} {k : Block} {v : Vid} {t : Ty} (h : N.block b k = true) (hd : (v, t) ∈ k.defs) :
    N.ty v = some t := by
  unfold Block.defs at hd
  rcases List.mem_append.mp hd with hd | hd
  · obtain ⟨i, hi, he⟩ := List.getElem_of_mem hd
    exact (block_param h (by rw [List.getElem?_eq_getElem hi, he])).1
  · obtain ⟨x, hx, he⟩ := List.mem_filterMap.mp hd
    obtain ⟨i, hi, hg⟩ := List.getElem_of_mem hx
    split at he
    · rename_i r t' h1 h2
      cases he
      have := (block_inst h (i := i) (x := x) (by rw [← hg, ← Array.getElem?_toList, List.getElem?_eq_getElem hi]) h1).2.1
      rw [this, h2]
    · cases he

end Names

theorem lookup_mem {l : List (Vid × Ty)} {v : Vid} {t : Ty} (h : l.lookup v = some t) : (v, t) ∈ l := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    obtain ⟨w, u⟩ := x
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; simp
    · exact List.mem_cons_of_mem _ (ih h)

theorem body_get {M : Module} {r : Array Nat} {N : Names} {D : Dom} {b np : Nat} :
    ∀ {l : List Inst} {front : Bool} {p q : Nat} {i : Inst}, body M r N D b np front p l = .ok () → l[q]? = some i →
      seenAll N D b (np + (p + q)) (i.args.flatMap Opnd.uses) = true ∧ inst M r N i = .ok () ∧
      (i.op = .slot → front = true ∧ b = 0 ∧ ∀ j x, j < q → l[j]? = some x → x.op = .slot)
  | x :: l, front, p, q, i, h, hi => by
    unfold body at h
    split at h
    · cases h
    · rename_i hx
      rw [say_bind, say_bind, need_ok, need_ok] at hx
      simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hx
      obtain ⟨h1, h2, h3⟩ := hx
      cases q with
      | zero =>
        cases hi
        exact ⟨h1, h3, fun e => ⟨(h2.resolve_left (· e)).1, (h2.resolve_left (· e)).2, fun j _ hj => absurd hj (by omega)⟩⟩
      | succ q =>
        obtain ⟨h4, h5, h6⟩ := body_get h (q := q) hi
        refine ⟨by rwa [shift], h5, fun e => ?_⟩
        obtain ⟨h7, h8, h9⟩ := h6 e
        simp only [Bool.and_eq_true, beq_iff_eq] at h7
        refine ⟨h7.1, h8, fun j y hj hy => ?_⟩
        cases j with
        | zero => cases hy; exact h7.2
        | succ j => exact h9 j y (by omega) hy

structure Home (M : Module) (r : Array Nat) (f : FnId) where
  bs : Array Block
  h : Head
  N : Names
  D : Dom
  body : M.body? f = some bs
  head : M.head? f = some h
  dom : D.Ok bs
  first : ∀ k, bs[0]? = some k → k.params.map (·.2) = h.params
  made : ∀ v, (N.ty v).isSome = true → ∃ k, bs[N.at_ v]? = some k ∧ Site k (N.pos v) v
  names : ∀ (b : Nat) k, bs[b]? = some k → N.block b k = true ∧ ∀ p ∈ k.params, solid r p.2 = true
  code : ∀ (b : Nat) k, bs[b]? = some k → D.depth b ≠ 0 → block M r N D bs h.ret b k = .ok ()

theorem blocks_get {M : Module} {r : Array Nat} {N : Names} {D : Dom} {bs : Array Block} {ret : Option Ty} :
    ∀ {l : List Block} {b i : Nat} {k : Block}, blocks M r N D bs ret b l = .ok () → l[i]? = some k →
      (N.block (b + i) k = true ∧ ∀ p ∈ k.params, solid r p.2 = true) ∧ block M r N D bs ret (b + i) k = .ok ()
  | x :: l, b, i, k, h, hi => by
    unfold blocks at h
    split at h
    · rename_i hx
      split at h
      · cases h
      · rename_i hy
        cases i with
        | zero => cases hi; exact ⟨by simpa using hx, hy⟩
        | succ i =>
          have := blocks_get h (i := i) hi
          rwa [← shift] at this
    · cases h

theorem fns_get {M : Module} {r : Array Nat} : ∀ {l : List FnId}, fns M r l = .ok () → ∀ f ∈ l, fnAt M r f = .ok ()
  | g :: l, h, f, hf => by
    unfold fns at h
    split at h
    · rename_i hg
      rcases List.mem_cons.mp hf with rfl | hf
      · exact hg
      · exact fns_get h f hf
    · cases h

structure Checked (M : Module) (r : Array Nat) : Prop where
  flaw : M.flaw = none
  sane : Sane M.tab.types r
  home : ∀ f, (M.body? f).isSome = true → Nonempty (Home M r f)

theorem checked_of {M : Module} (h : check M = .ok ()) : ∃ r, Checked M r := by
  unfold check at h
  split at h
  · cases h
  · rename_i hf
    dsimp only at h
    split at h
    · cases h
    · rename_i ht
      refine ⟨ranks M.tab.types, hf, sane_of ht, fun f hb => ?_⟩
      unfold Module.body? at hb
      cases hx : M.fn? f with
      | none => rw [hx] at hb; cases hb
      | some x =>
        rw [hx] at hb
        obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hb
        simp only [Option.bind_some] at hbs
        have hl : f < M.fns.size := by
          unfold Module.fn? at hx
          cases e : M.fns[f]? with
          | none => rw [e] at hx; cases hx
          | some y => exact (Array.getElem?_eq_some_iff.mp e).1
        have h1 := fns_get h f (List.mem_range.mpr hl)
        unfold fnAt at h1
        rw [hx] at h1
        dsimp only at h1
        split at h1
        · rename_i h2
          unfold fn at h2
          rw [hbs] at h2
          dsimp only at h2
          split at h2
          · rename_i h3
            split at h2
            · rename_i h4
              have h5 := fun (b : Nat) k (hk : bs[b]? = some k) => blocks_get h2 (i := b) (k := k) (by simpa using hk)
              simp only [Nat.zero_add] at h5
              exact ⟨{
                bs := bs, h := x.head, N := Names.make bs, D := Dom.find bs
                body := by rw [Module.body?, hx]; exact hbs
                head := by rw [Module.head?, hx]; rfl
                dom := Dom.ok_of_check h4
                first := fun k hk => by rw [hk] at h3; exact Option.some.inj h3
                made := (Names.make_made bs).site
                names := fun b k hk => (h5 b k hk).1
                code := fun b k hk _ => (h5 b k hk).2 }⟩
            · cases h2
          · cases h2
        · cases h1

end Ir.Wf

import Boundary.Facts

open Model

namespace Boundary

section Counts

def Filled (p : Ptr) (n : Nat) (r : Reply) : Prop :=
  ∀ i : Nat, (i : Int) < r.ret → i < n → ∃ v, (p.add i, v) ∈ r.writes

structure Honest (w : World) : Prop where
  inside : ∀ t p n, Inside p n (w.ask t p n)
  filled : ∀ t p n, Filled p n (w.ask t p n)

structure Fair (w : World) : Prop where
  inside : ∀ t p n, Inside p n (w.ask t p n)
  filled : ∀ t p n, (w.ask t p n).ret ≤ n → Filled p n (w.ask t p n)

theorem Honest.fair {w : World} (h : Honest w) : Fair w := ⟨h.inside, fun t p n _ => h.filled t p n⟩

theorem Fair.same {w w' : World} (h : Fair w) (e : w'.ask = w.ask) : Fair w' :=
  ⟨by rw [e]; exact h.inside, by rw [e]; exact h.filled⟩

structure Tidy (w : World) : Prop where
  inside : ∀ t p n, Inside p n (w.ask t p n)

theorem Tidy.same {w w' : World} (h : Tidy w) (e : w'.ask = w.ask) : Tidy w' := ⟨by rw [e]; exact h.inside⟩

theorem Honest.tidy {w : World} (h : Honest w) : Tidy w := ⟨h.inside⟩

structure Called (p : Ptr) (w w' : World) : Prop where
  ask : w'.ask = w.ask
  other : Untouched p.block w.mem w'.mem
  owns : ∀ i, w.mem.Owns p.block i p.tag → w'.mem.Owns p.block i p.tag
  keeps : ∀ i, (w.mem.valAt p.block i).isSome → (w'.mem.valAt p.block i).isSome

theorem ensures_called {w : World} {p : Ptr} {n : Nat} (ho : ∀ i, p.off ≤ i → i < p.off + n → w.mem.Owns p.block i p.tag)
    (hw : Tidy w) : Act.Ensures (Act.foreign p n) w (fun _ w' => Called p w w') (Called p w) := by
  obtain ⟨m', hp, H⟩ := pokes_owned _ (hw.inside w.time p n) ho
  have h : Called p w { w with mem := m', time := w.time + 1 } :=
    ⟨rfl, ⟨H.shape, fun b o hb => H.other b o (.inl hb)⟩, fun i => H.owns i _ (Above.refl _), H.keeps⟩
  exact ensures_foreign hp h h

def spare (b : Buf) : Ptr := b.ptr.add b.len

def readSome (tested : Bool) (b : Buf) : Act Buf := do
  let r ← Act.foreign (spare b) (b.cap - b.len)
  if r < 0 then return b
  if tested then Act.guard (r.toNat ≤ b.cap - b.len)
  return { b with len := b.len + r.toNat }

inductive Op where
  | read
  | get (i : Nat)
  | set (i v : Nat)
  | clear
deriving DecidableEq, Repr

def step (tested : Bool) (b : Buf) : Op → Act Buf
  | .read => readSome tested b
  | .get i => do
    Act.guard (i < b.len)
    let _ ← Act.read (b.ptr.add i)
    return b
  | .set i v => do
    Act.guard (i < b.len)
    Act.write (b.ptr.add i) v
    return b
  | .clear => return { b with len := 0 }

def script (tested : Bool) (b : Buf) : List Op → Act Buf
  | [] => return b
  | o :: os => do
    let b ← step tested b o
    script tested b os

theorem spare_eq {b : Buf} (h : b.ptr.off = 0) : spare b = ⟨b.ptr.block, b.len, b.ptr.tag⟩ := add_ptr h b.len

theorem Room.grown {m m' : Mem} {b : Buf} {n : Nat} (h : b.Room m) (hn : n ≤ b.cap) (hs : SameShape m m')
    (ho : ∀ i, m.Owns b.ptr.block i b.ptr.tag → m'.Owns b.ptr.block i b.ptr.tag) : Buf.Room m' { b with len := n } :=
  Room.shape (b := { b with len := n })
    { len := hn, off := h.off, root := h.root, owns := h.owns, exact := h.exact } hs ho

theorem ensures_foreign_spare {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs)
    (hi : Inside (spare b) (b.cap - b.len) (w.ask w.time (spare b) (b.cap - b.len)))
    {Q : Int → World → Prop} {S : World → Prop}
    (hq : ∀ m', b.Holds m' xs → Untouched b.ptr.block w.mem m' → (∀ n : Nat, n ≤ b.cap - b.len →
        (∀ i, i < n → ∃ v, ((spare b).add i, v) ∈ (w.ask w.time (spare b) (b.cap - b.len)).writes) →
        ∃ ys, Buf.Holds m' { b with len := b.len + n } ys ∧ ys.take b.len = xs) →
      Q (w.ask w.time (spare b) (b.cap - b.len)).ret { w with mem := m', time := w.time + 1 } ∧
      S { w with mem := m', time := w.time + 1 }) :
    Act.Ensures (Act.foreign (spare b) (b.cap - b.len)) w Q S := by
  have hroom := h.room.len
  rw [spare_eq h.room.off] at hi hq ⊢
  obtain ⟨m', hp, H⟩ := pokes_owned (b := b.ptr.block) (lo := b.len) (n := b.cap - b.len) (t := b.ptr.tag) _ (m := w.mem)
    hi (fun i _ h2 => h.room.owns i (by omega))
  have howns := fun i => H.owns i b.ptr.tag (Above.refl _)
  have hh : b.Holds m' xs := Holds.shape h H.shape howns (fun i hi' => valAt_same (H.other _ _ (.inr (.inl hi'))))
  have key := hq m' hh ⟨H.shape, fun b' o' hb => H.other b' o' (.inl hb)⟩ (fun n hn hf => by
    have hr : Buf.Room m' { b with len := b.len + n } := Room.grown h.room (by omega) H.shape howns
    obtain ⟨ys, hy⟩ := holds_of_some hr (fun i hi' => by
      have hi'' : i < b.len + n := hi'
      by_cases hlt : i < b.len
      · obtain ⟨v, _, hv⟩ := Holds.some hh hlt
        show (m'.valAt b.ptr.block i).isSome
        simp [hv]
      · obtain ⟨v, hv⟩ := hf (i - b.len) (by omega)
        refine H.fills i v ?_
        have : (⟨b.ptr.block, i, b.ptr.tag⟩ : Ptr) = Ptr.add ⟨b.ptr.block, b.len, b.ptr.tag⟩ (i - b.len) := by
          simp only [Ptr.add, Ptr.mk.injEq, true_and, and_true]; omega
        rw [this]; exact hv)
    refine ⟨ys, hy, ?_⟩
    apply List.ext_getElem?
    intro i
    by_cases hlt : i < b.len
    · have h1 := hy.elems i (show i < b.len + n by omega)
      have h2 := hh.elems i hlt
      simp only [List.getElem?_take, hlt, ite_true]
      exact h1.symm.trans h2
    · have h3 := h.len
      rw [List.getElem?_take, ite_eq_right hlt, List.getElem?_eq_none (by omega)])
  exact ensures_foreign hp key.2 key.1

structure Kept (b b' : Buf) (w w' : World) : Prop where
  ask : w'.ask = w.ask
  ptr : b'.ptr = b.ptr
  cap : b'.cap = b.cap
  other : Untouched b.ptr.block w.mem w'.mem
  holds : ∃ ys, b'.Holds w'.mem ys

structure Ended (b : Buf) (w w' : World) : Prop where
  other : Untouched b.ptr.block w.mem w'.mem
  owned : Owned w'.mem b

theorem Holds.ended {w w' : World} {b : Buf} {xs : List Nat} (h : b.Holds w'.mem xs)
    (hu : Untouched b.ptr.block w.mem w'.mem) : Ended b w w' := ⟨hu, Room.owned h.room⟩

theorem read_some_ok {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (hw : Fair w) :
    Act.Ensures (readSome true b) w (fun b' w' => Kept b b' w w') (Ended b w) := by
  unfold readSome
  refine Act.ensures_bind (R := fun r w' => w'.ask = w.ask ∧ b.Holds w'.mem xs ∧ Untouched b.ptr.block w.mem w'.mem ∧
      (r.toNat ≤ b.cap - b.len → 0 ≤ r → ∃ ys, Buf.Holds w'.mem { b with len := b.len + r.toNat } ys)) ?_ ?_
  · refine ensures_foreign_spare h (hw.inside _ _ _)
      (fun m' hh hu hg => ⟨⟨rfl, hh, hu, fun hr h0 => ?_⟩, Holds.ended hh hu⟩)
    obtain ⟨ys, hy, _⟩ := hg _ hr (fun i hi => hw.filled _ _ _ (by omega) i (by omega) (by omega))
    exact ⟨ys, hy⟩
  · intro r w' ⟨ha, hh, hu, hg⟩
    by_cases hr : r < 0
    · simp only [hr, ite_true]
      exact Act.ensures_pure ⟨ha, rfl, rfl, hu, xs, hh⟩
    · simp only [hr, ite_false]
      refine Act.ensures_bind (R := fun _ w₂ => w₂ = w' ∧ r.toNat ≤ b.cap - b.len) ?_ ?_
      · exact Act.ensures_guard (fun hc => ⟨rfl, hc⟩) (fun _ => Holds.ended hh hu)
      · rintro _ _ ⟨rfl, hc⟩
        obtain ⟨ys, hy⟩ := hg hc (by omega)
        exact Act.ensures_pure ⟨ha, rfl, rfl, hu, ys, hy⟩

theorem step_ok {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (hw : Fair w) (o : Op) :
    Act.Ensures (step true b o) w (fun b' w' => Kept b b' w w') (Ended b w) := by
  cases o with
  | read => exact read_some_ok h hw
  | clear => exact Act.ensures_pure ⟨rfl, rfl, rfl, .refl _ _, _, Holds.shorter h (Nat.zero_le _)⟩
  | get i =>
    refine Act.ensures_bind (R := fun _ w₂ => w₂ = w ∧ i < b.len) ?_ ?_
    · exact Act.ensures_guard (fun hc => ⟨rfl, hc⟩) (fun _ => Holds.ended h (.refl _ _))
    · rintro _ w₁ ⟨rfl, hi⟩
      exact Act.ensures_bind (R := fun _ w₂ => Kept b b w₁ w₂)
        (ensures_read h hi (fun v m' _ hh hu => ⟨rfl, rfl, rfl, hu, xs, hh⟩))
        (fun _ w₂ hk => Act.ensures_pure hk)
  | set i v =>
    refine Act.ensures_bind (R := fun _ w₂ => w₂ = w ∧ i < b.len) ?_ ?_
    · exact Act.ensures_guard (fun hc => ⟨rfl, hc⟩) (fun _ => Holds.ended h (.refl _ _))
    · rintro _ w₁ ⟨rfl, hi⟩
      exact Act.ensures_bind (R := fun _ w₂ => Kept b b w₁ w₂)
        (ensures_write h hi (fun m' hh hu => ⟨rfl, rfl, rfl, hu, _, hh⟩))
        (fun _ w₂ hk => Act.ensures_pure hk)

theorem Honest.same {w w' : World} (h : Honest w) (e : w'.ask = w.ask) : Honest w' :=
  ⟨by rw [e]; exact h.inside, by rw [e]; exact h.filled⟩

theorem script_kept {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (hw : Fair w) (ops : List Op) :
    Act.Ensures (script true b ops) w (fun b' w' => Kept b b' w w') (Ended b w) := by
  induction ops generalizing w b xs with
  | nil => exact Act.ensures_pure ⟨rfl, rfl, rfl, .refl _ _, xs, h⟩
  | cons o os ih =>
    refine Act.ensures_bind (step_ok h hw o) ?_
    rintro b' w' ⟨ha, hp, hc, hu, ys, hy⟩
    refine Act.ensures_mono (ih hy (hw.same ha)) ?_ ?_
    · rintro b₂ w₂ ⟨ha₂, hp₂, hc₂, hu₂, hz⟩
      exact ⟨ha₂.trans ha, hp₂.trans hp, hc₂.trans hc, hu.trans (by rw [← hp]; exact hu₂), hz⟩
    · rintro w₂ ⟨hu₂, hz⟩
      exact ⟨hu.trans (by rw [← hp]; exact hu₂), hz.same hp hc⟩

theorem tested_script_ok {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (hw : Honest w)
    (ops : List Op) :
    Act.Ensures (script true b ops) w (fun b' w' => ∃ ys, b'.Holds w'.mem ys ∧ b'.ptr = b.ptr ∧ b'.cap = b.cap)
      (fun w' => ∃ n, n ≤ b.cap ∧ ∃ ys, Buf.Holds w'.mem { b with len := n } ys) :=
  Act.ensures_mono (script_kept h hw.fair ops) (fun _ _ ⟨_, hp, hc, _, ys, hy⟩ => ⟨ys, hy, hp, hc⟩) (fun _ hs => owned_iff.mp hs.owned)

def fill (p : Ptr) (n : Nat) : List (Ptr × Nat) := (List.range n).map (fun i => (p.add i, 0))

theorem fill_inside (p : Ptr) (n : Nat) {r : Reply} (h : r.writes = fill p n) : Inside p n r := by
  intro e he
  rw [h] at he
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  have hi' := List.mem_range.mp hi
  exact ⟨rfl, rfl, Nat.le_add_right _ _, Nat.add_lt_add_left hi' _⟩

theorem fill_filled (p : Ptr) (n : Nat) {r : Reply} (h : r.writes = fill p n) : Filled p n r := by
  intro i _ hi
  exact ⟨0, by rw [h]; exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩⟩

def boasting : World := { mem := packed [] 1, ask := fun _ p n => { ret := n + 5, writes := fill p n } }

theorem boasting_honest : Honest boasting :=
  ⟨fun _ p n => fill_inside p n rfl, fun _ p n => fill_filled p n rfl⟩

theorem untested_count_fails : ∃ (w : World) (b : Buf) (xs : List Nat) (ops : List Op),
    b.Holds w.mem xs ∧ Honest w ∧ script false b ops w = .ub :=
  ⟨boasting, packedBuf [] 1, [], [.read, .get 3], packed_holds [] 1, boasting_honest, rfl⟩

def stray : World := { mem := packed [7] 1, ask := fun _ p _ => { ret := 0, writes := [(⟨p.block, 0, [9]⟩, 0)] } }

theorem count_test_alone_is_not_enough_outside : ∃ (w : World) (b : Buf) (xs : List Nat) (ops : List Op),
    b.Holds w.mem xs ∧ (∀ t p n, Filled p n (w.ask t p n)) ∧ (∀ t p n, (w.ask t p n).ret ≤ n) ∧
    script true b ops w = .ub := by
  refine ⟨stray, packedBuf [7] 1, [7], [.read, .get 0], packed_holds [7] 1, ?_, ?_, rfl⟩
  · intro t p n i hi _
    have : (i : Int) < 0 := hi
    omega
  · intro t p n
    exact Int.natCast_nonneg n

def silent : World := { mem := packed [] 1, ask := fun _ _ n => { ret := n } }

theorem count_test_alone_is_not_enough_unfilled : ∃ (w : World) (b : Buf) (xs : List Nat) (ops : List Op),
    b.Holds w.mem xs ∧ (∀ t p n, Inside p n (w.ask t p n)) ∧ (∀ t p n, (w.ask t p n).ret ≤ n) ∧
    script true b ops w = .ub :=
  ⟨silent, packedBuf [] 1, [], [.read, .get 0], packed_holds [] 1, (fun _ _ _ _ he => by cases he),
    fun _ _ _ => Int.le_refl _, rfl⟩

end Counts

end Boundary

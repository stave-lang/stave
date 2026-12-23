import Boundary.Counts

open Model

namespace Boundary

section Counts

def lendAcross (b : Buf) (i : Nat) : Act Nat := do
  Act.guard (i < b.len)
  let r ← Act.borrow (b.ptr.add i) 1 .frozen
  let _ ← Act.foreign Act.nowhere 0
  Act.read r

theorem honest_nowhere {w : World} (hw : Honest w) (t : Nat) : (w.ask t Act.nowhere 0).writes = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro e he
  obtain ⟨_, _, h1, h2⟩ := hw.inside t Act.nowhere 0 e he
  omega

theorem ensures_foreign_nowhere {w : World} (hw : Honest w) {Q : Int → World → Prop} {S : World → Prop}
    (hs : S { w with time := w.time + 1 })
    (hq : ∀ r, Q r { w with time := w.time + 1 }) : Act.Ensures (Act.foreign Act.nowhere 0) w Q S :=
  ensures_foreign (m' := w.mem) (by rw [honest_nowhere hw]; rfl) hs (hq _)

theorem frozen_read {m : Mem} {b o v n : Nat} {t : Tag} {s : Slot} (hs : m.slotAt b o = some (s.lend (n :: t) .frozen))
    (ho : ∀ e ∈ s.perms, Above e.1 t → (e.2.child .write).isSome) (hf : ∀ e ∈ s.perms, ∀ k ∈ e.1, k < n)
    (hv : s.val = some v) : ∃ m', m.read ⟨b, o, n :: t⟩ = some (v, m') := by
  have hp : (permOf (s.lend (n :: t) .frozen).perms (n :: t)).isSome := by simp [Slot.lend, permOf]
  obtain ⟨ps, hj⟩ := judge_some (t := n :: t) (k := .read) (ps := (s.lend (n :: t) .frozen).perms) (by
    intro e he ha
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · rcases List.suffix_cons_iff.mp ha with h1 | h1
      · have := hf e he n (by rw [h1]; exact List.mem_cons_self)
        omega
      · exact Mem.child_write_read (ho e he h1))
  have ht : (s.lend (n :: t) .frozen).touch (n :: t) .read = some ps := by unfold Slot.touch; rw [ite_eq_left hp, hj]
  have hv' : (s.lend (n :: t) .frozen).val = some v := hv
  exact ⟨m.putSlot b o ⟨some v, ps⟩, by simp only [Mem.read, hs, ht, hv']⟩

theorem lend_across_ok {w : World} {b : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (hf : w.mem.Fresh)
    (hw : Honest w) (i : Nat) : Act.Ensures (lendAcross b i) w (fun v _ => xs[i]? = some v) := by
  refine Act.ensures_bind (R := fun _ w₂ => w₂ = w ∧ i < b.len) ?_ ?_
  · exact Act.ensures_guard (fun hc => ⟨rfl, hc⟩) (fun _ => trivial)
  · rintro _ w₁ ⟨rfl, hi⟩
    obtain ⟨v, hx, hv⟩ := Holds.some h hi
    have howns := h.room.owns i (Nat.lt_of_lt_of_le hi h.room.len)
    obtain ⟨m', hb, _, _, _, _, _, _, hlend, _⟩ := Mem.borrow_owned (p := ⟨b.ptr.block, i, b.ptr.tag⟩) (n := 1)
      (q := .frozen) hf (fun j hj => by
        have : j = 0 := by omega
        subst this; exact howns)
    obtain ⟨s, hs, hs'⟩ := hlend 0 (by omega)
    refine Act.ensures_bind (R := fun r w₂ => w₂ = { w₁ with mem := m' } ∧ r = ⟨b.ptr.block, i, w₁.mem.next :: b.ptr.tag⟩)
      (Act.ensures_onMem (by rw [add_ptr h.room.off]; exact hb) ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine Act.ensures_bind (R := fun _ w₂ => w₂.mem = m')
      (ensures_foreign_nowhere (w := { w₁ with mem := m' }) ⟨hw.inside, hw.filled⟩ trivial (fun _ => rfl)) ?_
    rintro _ w₂ hm
    obtain ⟨s₀, hs₀, _, ha⟩ := howns
    have hss : s₀ = s := by
      have : w₁.mem.slotAt b.ptr.block i = some s := hs
      rw [hs₀] at this; exact Option.some.inj this
    subst hss
    have hval : s₀.val = some v := by simpa [Mem.valAt, hs₀] using hv
    obtain ⟨m₂, hr⟩ := frozen_read hs' ha (fun e he k hk => hf _ _ _ hs₀ e he k hk) hval
    exact Act.ensures_onMem (a := v) (m := m₂) (by rw [hm]; exact hr) hx

theorem empty_call_is_idle {w : World} (hw : Honest w) :
    Act.foreign Act.nowhere 0 w = if (w.ask w.time Act.nowhere 0).stops then .stop { w with time := w.time + 1 }
      else .ok (w.ask w.time Act.nowhere 0).ret { w with time := w.time + 1 } := by
  simp only [Act.foreign, Act.bind_def, Act.reply, Act.onMem, honest_nowhere hw w.time, Act.pokes, Option.map_some]
  cases (w.ask w.time Act.nowhere 0).stops <;> rfl

def Readable (m : Mem) (b o : Nat) (t : Tag) (v : Nat) : Prop :=
  ∃ s, m.slotAt b o = some s ∧ s.val = some v ∧ (permOf s.perms t).isSome ∧
    ∀ e ∈ s.perms, Above e.1 t → (e.2.child .read).isSome

theorem child_read_keeps {p q : Perm} (h : p.child .read = some q) : (q.child .read).isSome := by
  cases p <;> simp [Perm.child] at h <;> subst h <;> rfl

theorem Readable.of_slot {m m' : Mem} {b o v : Nat} {t : Tag} (h : Readable m b o t v) (e : m'.slotAt b o = m.slotAt b o) :
    Readable m' b o t v := by
  obtain ⟨s, hs, h2⟩ := h
  exact ⟨s, e.trans hs, h2⟩

theorem Readable.looked {m : Mem} {b o v : Nat} {t : Tag} (h : Readable m b o t v) :
    ∃ s ps, m.slotAt b o = some s ∧ s.val = some v ∧ s.touch t .read = some ps ∧ judge t .read s.perms = some ps ∧
      Readable (m.putSlot b o ⟨some v, ps⟩) b o t v ∧
      ∀ u, Above u t → m.Owns b o u → (m.putSlot b o ⟨some v, ps⟩).Owns b o u := by
  obtain ⟨s, hs, hv, hp, ha⟩ := h
  obtain ⟨ps, hj⟩ := judge_some ha
  refine ⟨s, ps, hs, hv, by simp [Slot.touch, hp, hj], hj, ?_, fun u hu ho => owns_judged hs hj hu ho⟩
  refine ⟨⟨some v, ps⟩, Mem.slotAt_putSlot_same hs, rfl, ?_, ?_⟩
  · show (permOf ps t).isSome
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hp
    rw [judge_permOf hj, hq]
    simp only [Above.refl t, ite_true, Option.bind_some]
    unfold permOf at hq
    cases hf : s.perms.find? (fun e => e.1 = t) with
    | none => rw [hf] at hq; cases hq
    | some e =>
      rw [hf] at hq; cases hq
      have h1 : e.1 = t := by simpa using List.find?_some hf
      exact ha e (List.mem_of_find?_eq_some hf) (by rw [h1]; exact Above.refl t)
  · intro e' he' hab
    obtain ⟨e, he, h1, h2⟩ := judge_mem hj e' he'
    rw [← h1] at hab
    rcases h2 with ⟨_, hc⟩ | ⟨hn, _⟩
    · exact child_read_keeps hc
    · exact absurd hab hn

structure Loan (b : Buf) (r : Ptr) (xs : List Nat) (m : Mem) : Prop where
  owner : b.Holds m xs
  block : r.block = b.ptr.block
  off : r.off = 0
  above : Above b.ptr.tag r.tag
  reads : ∀ i v, i < b.len → xs[i]? = some v → Readable m b.ptr.block i r.tag v

theorem Loan.same {m m' : Mem} {b : Buf} {r : Ptr} {xs : List Nat} (h : Loan b r xs m) (hs : SameShape m m')
    (he : ∀ i, i < b.cap → m'.slotAt b.ptr.block i = m.slotAt b.ptr.block i) : Loan b r xs m' :=
  { h with
    owner := Holds.same h.owner hs he
    reads := fun i v hi hv => (h.reads i v hi hv).of_slot (he i (Nat.lt_of_lt_of_le hi h.owner.room.len)) }

theorem loan_start {w : World} {b : Buf} {xs : List Nat} {S : World → Prop} (h : b.Holds w.mem xs) (hf : w.mem.Fresh) :
    Act.Ensures (Act.borrow b.ptr b.len .frozen) w (fun r w' => w'.ask = w.ask ∧ Untouched b.ptr.block w.mem w'.mem ∧
      Loan b r xs w'.mem) S := by
  obtain ⟨m', hb, _, _, _, hv, hown, _, hlend, hoth⟩ := Mem.borrow_owned (p := b.ptr) (n := b.len) (q := .frozen) hf
    (fun i hi => by rw [h.room.off, Nat.zero_add]; exact h.room.owns i (Nat.lt_of_lt_of_le hi h.room.len))
  refine Act.ensures_onMem hb ⟨rfl, ⟨SameShape.borrow hb, fun b' o' hne => hoth b' o' (.inl hne)⟩, ?_⟩
  refine ⟨Holds.shape h (.borrow hb) (fun i hi => hown _ _ _ hi) (fun i _ => hv _ _), rfl, h.room.off,
    List.suffix_cons _ _, fun i v hi hx => ?_⟩
  obtain ⟨s, hs, hs'⟩ := hlend i hi
  rw [h.room.off, Nat.zero_add] at hs hs'
  obtain ⟨s₀, hs₀, _, ha⟩ := h.room.owns i (Nat.lt_of_lt_of_le hi h.room.len)
  rw [hs] at hs₀
  cases hs₀
  refine ⟨_, hs', ?_, by simp [Slot.lend, permOf], ?_⟩
  · have := h.elems i hi
    rw [hx] at this
    simpa [Mem.valAt, hs, Slot.lend] using this
  · intro e he hab
    rcases List.mem_cons.mp he with rfl | he
    · rfl
    · rcases List.suffix_cons_iff.mp hab with h1 | h1
      · have := hf _ _ _ hs e he w.mem.next (by rw [h1]; exact List.mem_cons_self)
        omega
      · exact Mem.child_write_read (ha e he h1)

theorem loan_look {m : Mem} {b : Buf} {r : Ptr} {xs : List Nat} (h : Loan b r xs m) {i : Nat} (hi : i < b.len) :
    ∃ v s ps, xs[i]? = some v ∧ m.slotAt b.ptr.block i = some s ∧ s.val = some v ∧ s.touch r.tag .read = some ps ∧
      judge r.tag .read s.perms = some ps ∧ Loan b r xs (m.putSlot b.ptr.block i ⟨some v, ps⟩) := by
  obtain ⟨v, hx, hv⟩ := Holds.some h.owner hi
  obtain ⟨s, ps, hs, hsv, ht, hj, hr, ho⟩ := (h.reads i v hi hx).looked
  refine ⟨v, s, ps, hx, hs, hsv, ht, hj, { h with owner := ?_, reads := ?_ }⟩
  · refine Holds.shape h.owner (.putSlot _ _ _ _) (fun j hj' => ?_) (fun j _ => ?_)
    · by_cases he : j = i
      · subst he; exact ho _ h.above hj'
      · exact hj'.of_slot (Mem.slotAt_putSlot_other (.inr he))
    · by_cases he : j = i
      · subst he; rw [hv]; simp [Mem.valAt, Mem.slotAt_putSlot_same hs]
      · exact valAt_same (Mem.slotAt_putSlot_other (.inr he))
  · intro j u hj' hu
    by_cases he : j = i
    · subst he
      rw [hx] at hu
      cases hu
      exact hr
    · exact (h.reads j u hj' hu).of_slot (Mem.slotAt_putSlot_other (.inr he))

theorem Loan.add {m : Mem} {b : Buf} {r : Ptr} {xs : List Nat} (h : Loan b r xs m) (i : Nat) :
    r.add i = ⟨b.ptr.block, i, r.tag⟩ := by
  simp [Ptr.add, h.off, h.block]

inductive Look where
  | item (i : Nat)
  | call
  | callOnLocal (n : Nat)
deriving DecidableEq, Repr

def lookAround (r : Ptr) (len : Nat) (c : Buf) : List Look → Act (List (Nat × Nat))
  | [] => return []
  | .item i :: ls => do
    Act.guard (i < len)
    let v ← Act.read (r.add i)
    let vs ← lookAround r len c ls
    return (i, v) :: vs
  | .call :: ls => do
    let _ ← Act.foreign c.ptr c.cap
    lookAround r len c ls
  | .callOnLocal n :: ls => do
    let p ← Act.onMem (fun m => some (m.alloc n))
    let _ ← Act.foreign p n
    lookAround r len c ls

def lendAcrossCalls (b c : Buf) (ls : List Look) : Act (List (Nat × Nat)) := do
  let r ← Act.borrow b.ptr b.len .frozen
  lookAround r b.len c ls

theorem look_around_ok {b c : Buf} {r : Ptr} {xs : List Nat} (hne : c.ptr.block ≠ b.ptr.block) :
    ∀ (ls : List Look) {w : World}, Loan b r xs w.mem → c.Room w.mem → Tidy w →
      Act.Ensures (lookAround r b.len c ls) w (fun vs w' => (∀ e ∈ vs, xs[e.1]? = some e.2) ∧ b.Holds w'.mem xs)
        (fun w' => b.Holds w'.mem xs)
  | [], _, h, _, _ => Act.ensures_pure ⟨(fun _ he => by cases he), h.owner⟩
  | .item i :: ls, w, h, hc, hw => by
    refine Act.ensures_bind (R := fun _ w₂ => w₂ = w ∧ i < b.len)
      (Act.ensures_guard (fun hi => ⟨rfl, hi⟩) (fun _ => h.owner)) ?_
    rintro _ w₁ ⟨rfl, hi⟩
    obtain ⟨v, s, ps, hx, hs, hsv, ht, _, hl⟩ := loan_look h hi
    refine Act.ensures_bind (R := fun u w₂ => u = v ∧ w₂ = { w₁ with mem := w₁.mem.putSlot b.ptr.block i ⟨some v, ps⟩ })
      (Act.ensures_onMem (a := v) (by rw [h.add]; simp only [Mem.read, hs, ht, hsv]) ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    refine Act.ensures_bind (look_around_ok hne ls hl
      (Room.same hc (.putSlot _ _ _ _) (fun j _ => Mem.slotAt_putSlot_other (.inl hne))) (hw.same rfl)) ?_
    rintro vs w₃ ⟨hvs, hb⟩
    exact Act.ensures_pure ⟨fun e he => by
      rcases List.mem_cons.mp he with rfl | he
      · exact hx
      · exact hvs e he, hb⟩
  | .call :: ls, w, h, hc, hw => by
    have hb : ∀ {w' : World}, Called c.ptr w w' → Loan b r xs w'.mem := fun k =>
      h.same k.other.shape (fun i _ => k.other.other _ _ hne.symm)
    refine Act.ensures_bind (R := fun _ w' => Called c.ptr w w')
      (Act.ensures_mono (ensures_called (fun i _ hi => hc.owns i (by rw [hc.off] at hi; omega)) hw)
        (fun _ _ k => k) (fun _ k => (hb k).owner)) ?_
    exact fun _ w₁ k => look_around_ok hne ls (hb k) (Room.shape hc k.other.shape k.owns) (hw.same k.ask)
  | .callOnLocal n :: ls, w, h, hc, hw => by
    unfold lookAround
    refine Act.ensures_bind (R := fun p w' => p = (w.mem.alloc n).1 ∧ w' = { w with mem := (w.mem.alloc n).2 })
      (Act.ensures_onMem rfl ⟨rfl, rfl⟩) ?_
    rintro _ _ ⟨rfl, rfl⟩
    have keep : ∀ {a : Buf} {w' : World}, a.Room w.mem → Called (w.mem.alloc n).1 { w with mem := (w.mem.alloc n).2 } w' →
        ∀ i, i < a.cap → w'.mem.slotAt a.ptr.block i = w.mem.slotAt a.ptr.block i := fun ha k i hi =>
      (k.other.other _ i (Nat.ne_of_lt (Room.block ha hi))).trans (Mem.alloc_other (Room.block ha hi))
    have shape : ∀ {w' : World}, Called (w.mem.alloc n).1 { w with mem := (w.mem.alloc n).2 } w' → SameShape w.mem w'.mem :=
      fun k => (alloc_shape w.mem n).trans k.other.shape
    refine Act.ensures_bind (R := fun _ w' => Called (w.mem.alloc n).1 { w with mem := (w.mem.alloc n).2 } w')
      (Act.ensures_mono (ensures_called (fun i _ hi => (Mem.alloc_owns (Nat.lt_of_lt_of_eq hi (Nat.zero_add n))).1) (hw.same rfl))
        (fun _ _ k => k) (fun _ k => Holds.same h.owner (shape k) (keep h.owner.room k))) ?_
    exact fun _ w₁ k => look_around_ok hne ls (h.same (shape k) (keep h.owner.room k)) (Room.same hc (shape k) (keep hc k))
      (hw.same k.ask)

theorem lend_across_calls_ok {w : World} {b c : Buf} {xs : List Nat} (h : b.Holds w.mem xs) (hc : c.Room w.mem)
    (hne : c.ptr.block ≠ b.ptr.block) (hf : w.mem.Fresh) (hw : Tidy w) (ls : List Look) :
    Act.Ensures (lendAcrossCalls b c ls) w (fun vs w' => (∀ e ∈ vs, xs[e.1]? = some e.2) ∧ b.Holds w'.mem xs)
      (fun w' => b.Holds w'.mem xs) := by
  refine Act.ensures_bind (loan_start h hf) ?_
  rintro r w₁ ⟨ha, hu, hl⟩
  exact look_around_ok hne ls hl (Room.same hc hu.shape (fun i _ => hu.other _ _ hne)) (hw.same ha)

def keeping : World := { mem := packed [7] 0, ask := fun _ _ _ => { writes := [(⟨0, 0, [0]⟩, 9)] } }

theorem kept_pointer_fails : ∃ (w : World) (b : Buf) (xs : List Nat) (i : Nat),
    b.Holds w.mem xs ∧ w.mem.Fresh ∧
    (∀ t p n, ∀ e ∈ (w.ask t p n).writes, e.1.block = b.ptr.block ∧ e.1.tag = b.ptr.tag ∧ e.1.off < b.cap) ∧
    lendAcross b i w = .ub := by
  refine ⟨keeping, packedBuf [7] 0, [7], 0, packed_holds [7] 0, packed_fresh [7] 0, ?_, rfl⟩
  intro t p n e he
  have : e = (⟨0, 0, [0]⟩, 9) := List.mem_singleton.mp he
  subst this
  exact ⟨rfl, rfl, Nat.zero_lt_one⟩

end Counts

end Boundary

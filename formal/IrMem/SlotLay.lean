import IrMem.Room
import IrMem.Defs
set_option autoImplicit false

namespace Ir.Opt.Slot

section
variable {α : Type}

def pick : List Bool → List α → List α
  | true :: ms, x :: xs => x :: pick ms xs
  | false :: ms, _ :: xs => pick ms xs
  | _, _ => []

def drop : List Bool → List α → List α
  | false :: ms, x :: xs => x :: drop ms xs
  | true :: ms, _ :: xs => drop ms xs
  | _, _ => []

theorem pick_mem : ∀ {ms : List Bool} {xs : List α} {x : α}, x ∈ pick ms xs → x ∈ xs
  | true :: ms, y :: xs, x, h => (List.mem_cons.mp h).elim (fun e => by simp [e]) fun h => by simp [pick_mem h]
  | false :: ms, y :: xs, x, h => by simp [pick_mem (ms := ms) h]
  | [], _, _, h => by cases h
  | true :: _, [], _, h => by cases h
  | false :: _, [], _, h => by cases h

theorem drop_get : ∀ {ms : List Bool} {xs : List α} {x : α}, x ∈ drop ms xs → ∃ k : Nat, ms[k]? = some false ∧ xs[k]? = some x
  | false :: ms, y :: xs, x, h => (List.mem_cons.mp h).elim (fun e => ⟨0, rfl, by simp [e]⟩) fun h => by
      obtain ⟨k, h1, h2⟩ := drop_get h
      exact ⟨k + 1, by simpa using h1, by simpa using h2⟩
  | true :: ms, y :: xs, x, h => by
      obtain ⟨k, h1, h2⟩ := drop_get (ms := ms) h
      exact ⟨k + 1, by simpa using h1, by simpa using h2⟩
  | [], _, _, h => by cases h
  | true :: _, [], _, h => by cases h
  | false :: _, [], _, h => by cases h

theorem drop_mem {ms : List Bool} {xs : List α} {x : α} (h : x ∈ drop ms xs) : x ∈ xs := by
  obtain ⟨k, _, h⟩ := drop_get h
  exact List.mem_of_getElem? h

theorem drop_of_get : ∀ {ms : List Bool} {xs : List α} {x : α} {k : Nat}, ms[k]? = some false → xs[k]? = some x → x ∈ drop ms xs
  | b :: ms, y :: xs, x, 0, h1, h2 => by cases h1; cases h2; simp [drop]
  | b :: ms, y :: xs, x, k + 1, h1, h2 => by
      have := drop_of_get (ms := ms) (xs := xs) (k := k) (by simpa using h1) (by simpa using h2)
      cases b
      · exact List.mem_cons_of_mem _ this
      · exact this
  | [], _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, _, h => by simp at h

theorem either : ∀ {ms : List Bool} {xs : List α} {x : α}, ms.length = xs.length → x ∈ xs → x ∈ pick ms xs ∨ x ∈ drop ms xs
  | [], [], _, _, h => by cases h
  | b :: ms, y :: xs, x, hl, h => by
      have ih := fun h => either (ms := ms) (xs := xs) (x := x) (by simpa using hl) h
      rcases List.mem_cons.mp h with rfl | h
      · cases b
        · exact .inr (by simp [drop])
        · exact .inl (by simp [pick])
      · cases b
        · exact (ih h).imp id (List.mem_cons_of_mem _)
        · exact (ih h).imp (List.mem_cons_of_mem _) id
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl

theorem pick_at : ∀ {ms : List Bool} {xs : List α} {k : Nat}, ms[k]? = some true → (pick ms xs)[(ms.take k).count true]? = xs[k]?
  | b :: ms, x :: xs, 0, h => by cases h; rfl
  | b :: ms, x :: xs, k + 1, h => by
      have ih := pick_at (ms := ms) (xs := xs) (k := k) (by simpa using h)
      cases b
      · simpa [pick, List.count_cons] using ih
      · simpa [pick, List.count_cons] using ih
  | [], _, _, h => by simp at h
  | b :: ms, [], k, _ => by cases b <;> simp [pick]

theorem pick_all : ∀ {ms : List Bool} {xs : List α}, ms.length = xs.length → (∀ b ∈ ms, b = true) → pick ms xs = xs
  | [], [], _, _ => rfl
  | b :: ms, x :: xs, hl, h => by
      cases h b (by simp)
      show x :: pick ms xs = x :: xs
      rw [pick_all (by simpa using hl) fun b hb => h b (by simp [hb])]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem drop_none : ∀ {ms : List Bool} {xs : List α}, (∀ b ∈ ms, b = true) → drop ms xs = []
  | [], _, _ => rfl
  | b :: ms, [], _ => by cases b <;> rfl
  | b :: ms, x :: xs, h => by
      cases h b (by simp)
      exact drop_none (ms := ms) (xs := xs) fun b hb => h b (by simp [hb])

theorem drop_nil : ∀ {ms : List Bool} {xs : List α}, ms.length = xs.length → drop ms xs = [] → ∀ b ∈ ms, b = true
  | [], _, _, _ => by simp
  | _ :: _, [], hl, _ => by simp at hl
  | false :: _, _ :: _, _, h => by cases h
  | true :: ms, x :: xs, hl, h => by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · rfl
      · exact drop_nil (ms := ms) (xs := xs) (by simpa using hl) h b hb

theorem pick_map {β : Type} (p : α → Bool) (g : α → β) : ∀ xs : List α, pick (xs.map p) (xs.map g) = (xs.filter p).map g
  | [] => rfl
  | x :: xs => by
      have ih := pick_map p g xs
      cases h : p x <;> simp [pick, h, ih]

theorem merge {R : α → α → Prop} : ∀ {ms : List Bool} {xs : List α}, ms.length = xs.length → (pick ms xs).Pairwise R → (drop ms xs).Pairwise R →
    (∀ x ∈ pick ms xs, ∀ y ∈ drop ms xs, R x y ∧ R y x) → xs.Pairwise R
  | [], [], _, _, _, _ => .nil
  | [], _ :: _, hl, _, _, _ => by simp at hl
  | _ :: _, [], hl, _, _, _ => by simp at hl
  | false :: ms, x :: xs, hl, h1, h2, h3 => by
      have hl : ms.length = xs.length := by simpa using hl
      obtain ⟨h4, h5⟩ := List.pairwise_cons.mp h2
      refine List.pairwise_cons.mpr ⟨fun y hy => ?_, merge hl h1 h5 fun a ha b hb => h3 a ha b (List.mem_cons_of_mem _ hb)⟩
      rcases either hl hy with h | h
      · exact (h3 y h x (by simp [drop])).2
      · exact h4 y h
  | true :: ms, x :: xs, hl, h1, h2, h3 => by
      have hl : ms.length = xs.length := by simpa using hl
      obtain ⟨h4, h5⟩ := List.pairwise_cons.mp h1
      refine List.pairwise_cons.mpr ⟨fun y hy => ?_, merge hl h5 h2 fun a ha b hb => h3 a (List.mem_cons_of_mem _ ha) b hb⟩
      rcases either hl hy with h | h
      · exact h4 y h
      · exact (h3 x (by simp [pick]) y h).1

end

def wide : List Lay → Nat
  | [] => 0
  | l :: ls => l.size + l.align + wide ls

theorem spread_from : ∀ (ls : List Lay) (n : Nat), ls.foldl (fun n l => n + l.size + l.align) n = n + wide ls
  | [], n => rfl
  | l :: ls, n => by rw [List.foldl_cons, spread_from ls]; simp only [wide]; omega

theorem spread_wide (ls : List Lay) : spread ls = wide ls := by unfold spread; rw [spread_from]; omega

def up (al c : Nat) : Nat := (c + (al - 1)) / al * al

theorem up_spec {al c : Nat} (h : 1 ≤ al) : c ≤ up al c ∧ up al c ≤ c + al - 1 ∧ up al c % al = 0 := by
  unfold up
  have h1 := Nat.div_add_mod (c + (al - 1)) al
  have h2 := Nat.mod_lt (c + (al - 1)) h
  rw [Nat.mul_comm] at h1
  exact ⟨by omega, by omega, Nat.mul_mod_left _ _⟩

def need : List Bool → List Lay → Nat
  | true :: ms, _ :: ls => need ms ls
  | false :: ms, l :: ls => l.align - 1 + max l.size 1 + need ms ls
  | _, _ => 0

theorem need_wide : ∀ {ms : List Bool} {ls : List Lay}, (∀ l ∈ drop ms ls, 1 ≤ l.align) → need ms ls ≤ wide ls
  | [], _, _ => Nat.zero_le _
  | true :: _, [], _ => Nat.zero_le _
  | false :: _, [], _ => Nat.zero_le _
  | true :: ms, l :: ls, h => by
      have := need_wide (ms := ms) (ls := ls) h
      simp only [need, wide]; omega
  | false :: ms, l :: ls, h => by
      have := need_wide (ms := ms) (ls := ls) fun q hq => h q (List.mem_cons_of_mem _ hq)
      have := h l (by simp [drop])
      simp only [need, wide]; omega

def lodge : List Lay → List Bool → List Region → Nat → List Region
  | _ :: ls, true :: ms, r :: rs, c => r :: lodge ls ms rs c
  | l :: ls, false :: ms, rs, c => ⟨BitVec.ofNat 64 (up l.align c), l.size, .slot⟩ :: lodge ls ms rs (up l.align c + max l.size 1)
  | _, _, _, _ => []

structure Lodged (ls : List Lay) (ms : List Bool) (rs : List Region) (c E : Nat) (out : List Region) : Prop where
  placed : Placeds ls out
  kept : pick ms out = rs
  room : ∀ r ∈ drop ms out, c ≤ r.base.toNat ∧ r.base.toNat + max r.size 1 ≤ E ∧ r.kind = .slot
  alone : (drop ms out).Pairwise fun a b => a.apart b = true

theorem lodge_spec : ∀ {ls : List Lay} {ms : List Bool} {rs : List Region} {c E : Nat}, ms.length = ls.length → Placeds (pick ms ls) rs →
    (∀ l ∈ drop ms ls, 1 ≤ l.align) → c + need ms ls ≤ E → E < 2 ^ 64 → 1 ≤ c → Lodged ls ms rs c E (lodge ls ms rs c)
  | [], [], rs, _, _, _, hp, _, _, _, _ => by cases hp; exact ⟨.nil, rfl, by simp [lodge, drop], .nil⟩
  | [], _ :: _, _, _, _, hl, _, _, _, _, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _, _, _, _, _ => by simp at hl
  | l :: ls, true :: ms, rs, c, E, hl, hp, h, h1, h2, h3 => by
      cases hp with
      | cons p ps =>
        have ih := lodge_spec (ls := ls) (ms := ms) (c := c) (E := E) (by simpa using hl) ps h h1 h2 h3
        exact ⟨.cons p ih.placed, by simp only [lodge, pick, ih.kept], ih.room, ih.alone⟩
  | l :: ls, false :: ms, rs, c, E, hl, hp, h, h1, h2, h3 => by
      have s2 := h l (by simp [drop])
      obtain ⟨u1, u2, u3⟩ := up_spec (c := c) s2
      simp only [need] at h1
      have ih := lodge_spec (ls := ls) (ms := ms) (rs := rs) (c := up l.align c + max l.size 1) (E := E) (by simpa using hl) hp
        (fun q hq => h q (List.mem_cons_of_mem _ hq)) (by omega) h2 (by omega)
      have e : (BitVec.ofNat 64 (up l.align c)).toNat = up l.align c := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      refine ⟨.cons ⟨rfl, rfl, fun z => ?_, by dsimp only; rw [e]; exact u3, by dsimp only; rw [e]; omega⟩ ih.placed, ih.kept, fun r hr => ?_,
        List.pairwise_cons.mpr ⟨fun r hr => ?_, ih.alone⟩⟩
      · have := congrArg BitVec.toNat z
        dsimp only at this
        rw [e] at this
        have : up l.align c = 0 := this
        omega
      · rcases List.mem_cons.mp hr with rfl | hr
        · dsimp only
          rw [e]
          exact ⟨u1, by omega, rfl⟩
        · obtain ⟨a, b⟩ := ih.room r hr
          exact ⟨by omega, b⟩
      · obtain ⟨a, _⟩ := ih.room r hr
        simp only [Region.apart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, e]
        refine ⟨fun z => ?_, .inl (by omega)⟩
        have := congrArg BitVec.toNat z
        rw [e] at this
        omega

def Band (a : Region) (K h : Nat) (r : Region) : Prop :=
  a.base.toNat + h * K ≤ r.base.toNat ∧ r.base.toNat + max r.size 1 ≤ a.base.toNat + (h + 1) * K ∧ r.kind = .slot

theorem Band.far {a : Region} {K h k : Nat} {r s : Region} (hr : Band a K h r) (hs : Band a K k s) (lt : k < h) : r.apart s = true := by
  obtain ⟨r1, r2, _⟩ := hr
  obtain ⟨s1, s2, _⟩ := hs
  have : (k + 1) * K ≤ h * K := Nat.mul_le_mul_right _ lt
  simp only [Region.apart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
  refine ⟨fun z => ?_, .inr (by omega)⟩
  rw [z] at r1
  omega

def Inner (r a : Region) : Prop := within r a = true ∧ r.base.toNat < a.base.toNat + a.size

theorem Band.within {a : Region} {K h d : Nat} {r : Region} (hr : Band a K h r) (hh : h ≤ d) (size : (d + 1) * K ≤ a.size) : Inner r a := by
  obtain ⟨r1, r2, r4⟩ := hr
  have : (h + 1) * K ≤ (d + 1) * K := Nat.mul_le_mul_right _ (by omega)
  refine ⟨?_, by omega⟩
  simp only [Opt.within, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨⟨r4, by omega⟩, by omega⟩

theorem apart_inner {q a r : Region} (h : q.apart a = true) (w : Inner r a) : q.apart r = true ∧ r.apart q = true := by
  have key : q.apart r = true := by
    obtain ⟨w, s⟩ := w
    simp only [Opt.within, Region.apart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h w ⊢
    obtain ⟨h1, h2⟩ := h
    obtain ⟨⟨_, w2⟩, w3⟩ := w
    refine ⟨fun z => ?_, by omega⟩
    have z' := congrArg BitVec.toNat z
    exact h1 (BitVec.eq_of_toNat_eq (by omega))
  exact ⟨key, by rw [Region.apart_comm]; exact key⟩

end Ir.Opt.Slot

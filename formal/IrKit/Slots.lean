import Ir.Less
set_option autoImplicit false

namespace Ir

theorem Env.get_insert (e : Env) (r v : Vid) (x : Val) : (e.insert r x)[v]? = if r = v then some x else e[v]? := by
  rw [Std.TreeMap.getElem?_insert]
  by_cases h : r = v
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right fun e => h (Nat.compare_eq_eq.mp e)]

def SameSlots (m m' : Mem) : Prop := ∀ x : Region, x.kind = .slot → (x ∈ m'.live ↔ x ∈ m.live)

theorem SameSlots.refl (m : Mem) : SameSlots m m := fun _ _ => Iff.rfl

theorem SameSlots.trans {a b c : Mem} (h : SameSlots a b) (k : SameSlots b c) : SameSlots a c :=
  fun x hx => (k x hx).trans (h x hx)

theorem SameSlots.symm {a b : Mem} (h : SameSlots a b) : SameSlots b a := fun x hx => (h x hx).symm

theorem SameSlots.of_live {a b : Mem} (h : b.live = a.live) : SameSlots a b := fun _ _ => by rw [h]

structure Placed (l : Lay) (r : Region) : Prop where
  size : r.size = l.size
  kind : r.kind = .slot
  base : r.base ≠ 0
  align : r.base.toNat % l.align = 0
  fits : r.base.toNat + r.size < 2 ^ 64

inductive Placeds : List Lay → List Region → Prop
  | nil : Placeds [] []
  | cons {l ls r rs} : Placed l r → Placeds ls rs → Placeds (l :: ls) (r :: rs)

theorem Region.apart_comm (a b : Region) : a.apart b = b.apart a := by
  simp only [Region.apart, Bool.or_comm, bne_comm]

theorem Region.apart_ne {a b : Region} (h : a.apart b = true) : a ≠ b := by
  rintro rfl; simp [Region.apart] at h

theorem Region.apart_has {a b : Region} (h : a.apart b = true) {x : Word} (ha : a.has x 1 = true) :
    b.has x 1 = false := by
  simp only [Region.apart, Region.has, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at *
  omega

def lined : List Lay → Nat → List Word
  | [], _ => []
  | l :: ls, a =>
    let b := (a + (l.align - 1)) / l.align * l.align
    BitVec.ofNat 64 b :: lined ls (b + max 1 l.size)

def roomy (ls : List Lay) : Bool := (place ls (lined ls 4096) []).isSome

theorem Starts.of_roomy {M : Module} {f : FnId} {as : List Val} {b : Block} (hb : M.block? f 0 = some b)
    (hl : b.params.length ≤ as.length) (h : roomy (slotLays M.tab.types b) = true) : M.Starts f as := by
  obtain ⟨t, ht⟩ := (start_iff (c := ⟨false, lined (slotLays M.tab.types b) 4096, fun _ => 0⟩) (m := .empty)).mpr ⟨b, hb, hl, h⟩
  exact ⟨_, t, ht⟩

structure Free (rs live : List Region) : Prop where
  own : rs.Pairwise fun a b => a.apart b = true
  rest : ∀ r ∈ rs, ∀ q ∈ live, r.apart q = true

theorem Free.not_live {rs live : List Region} (h : Free rs live) {r : Region} (hr : r ∈ rs) : r ∉ live :=
  fun hl => Region.apart_ne (h.rest r hr r hl) rfl

theorem Free.sub {rs live live' : List Region} (h : Free rs live) (hs : ∀ r ∈ live', r ∈ live) : Free rs live' :=
  ⟨h.own, fun r hr q hq => h.rest r hr q (hs q hq)⟩

theorem place_some : ∀ {ls : List Lay} {as : List Word} {live rs : List Region}, place ls as live = some rs →
    Placeds ls rs ∧ Free rs live ∧ rs.map (·.base) = as := by
  intro ls
  induction ls with
  | nil =>
    intro as live rs h
    cases as with
    | nil => cases h; exact ⟨.nil, ⟨.nil, by simp⟩, rfl⟩
    | cons a as => cases h
  | cons l ls ih =>
    intro as live rs h
    cases as with
    | nil => cases h
    | cons a as =>
      simp only [place] at h
      split at h
      · rename_i hc
        cases hp : place ls as (⟨a, l.size, .slot⟩ :: live) with
        | none => rw [hp] at h; cases h
        | some rs' =>
          rw [hp] at h; cases h
          obtain ⟨h1, h2, h3⟩ := ih hp
          refine ⟨.cons ⟨rfl, rfl, hc.1, hc.2.1, hc.2.2.1⟩ h1, ⟨List.pairwise_cons.mpr ⟨fun q hq => ?_, h2.own⟩, ?_⟩, by simp [h3]⟩
          · rw [Region.apart_comm]; exact h2.rest q hq _ (by simp)
          · intro r hr q hq
            rcases List.mem_cons.mp hr with rfl | hr
            · exact List.all_eq_true.mp hc.2.2.2 q hq
            · exact h2.rest r hr q (by simp [hq])
      · cases h

theorem place_of : ∀ {ls : List Lay} {rs live : List Region}, Placeds ls rs → Free rs live →
    place ls (rs.map (·.base)) live = some rs := by
  intro ls
  induction ls with
  | nil => intro rs live h _; cases h; rfl
  | cons l ls ih =>
    intro rs live h k
    cases h with
    | cons hr hs =>
      rename_i r rs
      obtain ⟨h1, h2⟩ := List.pairwise_cons.mp k.own
      have e : (⟨r.base, l.size, .slot⟩ : Region) = r := by rw [← hr.size, ← hr.kind]
      simp only [List.map_cons, place, e]
      rw [ite_eq_left ⟨hr.base, hr.align, hr.size ▸ hr.fits, List.all_eq_true.mpr (k.rest r (by simp))⟩]
      rw [ih hs ⟨h2, fun q hq x hx => ?_⟩]
      · rfl
      · rcases List.mem_cons.mp hx with rfl | hx
        · rw [Region.apart_comm]; exact h1 q hq
        · exact k.rest q (by simp [hq]) x hx

theorem place_sub {ls : List Lay} {as : List Word} {live live' rs : List Region} (h : place ls as live = some rs)
    (hs : ∀ r ∈ live', r ∈ live) : place ls as live' = some rs := by
  obtain ⟨h1, h2, h3⟩ := place_some h
  exact h3 ▸ place_of h1 (h2.sub hs)

theorem Placeds.get {ls : List Lay} {rs : List Region} (h : Placeds ls rs) : ls.length = rs.length ∧
    ∀ (i : Nat) (l : Lay) (r : Region), ls[i]? = some l → rs[i]? = some r → Placed l r := by
  induction h with
  | nil => exact ⟨rfl, by simp⟩
  | cons hr _ ih =>
    refine ⟨by simp [ih.1], fun i l r h k => ?_⟩
    cases i with
    | zero => cases h; cases k; exact hr
    | succ i => exact ih.2 i l r (by simpa using h) (by simpa using k)

theorem Placeds.of_get : ∀ {ls : List Lay} {rs : List Region}, ls.length = rs.length →
    (∀ (i : Nat) (l : Lay) (r : Region), ls[i]? = some l → rs[i]? = some r → Placed l r) → Placeds ls rs
  | [], [], _, _ => .nil
  | l :: ls, r :: rs, hl, h => .cons (h 0 l r rfl rfl)
      (of_get (by simpa using hl) fun i l r a b => h (i + 1) l r (by simpa using a) (by simpa using b))

theorem Placed.lay {l l' : Lay} {r : Region} (h : Placed l r) (hs : l'.size = l.size) (ha : l'.align = l.align) :
    Placed l' r := ⟨h.size.trans hs.symm, h.kind, h.base, ha ▸ h.align, h.fits⟩

theorem Free.of_ok {m : Mem} (hm : m.Ok) {rs live : List Region} (hn : rs.Nodup) (hr : ∀ r ∈ rs, r ∈ m.live)
    (hl : ∀ r ∈ live, r ∈ m.live) (hd : ∀ r ∈ rs, r ∉ live) : Free rs live := by
  have key : ∀ {l : List Region}, l.Pairwise (fun a b => a.apart b = true) → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → a.apart b = true := by
    intro l h
    induction h with
    | nil => simp
    | cons h1 _ ih =>
      intro a ha b hb hne
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd rfl hne
      · exact h1 b hb'
      · rw [Region.apart_comm]; exact h1 a ha'
      · exact ih a ha' b hb' hne
  refine ⟨?_, fun r h q hq => key hm.apart r (hr r h) q (hl q hq) fun e => hd r h (e ▸ hq)⟩
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    refine List.pairwise_cons.mpr ⟨fun q hq => ?_, ih h2 (fun r h => hr r (by simp [h])) fun r h => hd r (by simp [h])⟩
    exact key hm.apart r (hr r (by simp)) q (hr q (by simp [hq])) fun e => h1 (e ▸ hq)

theorem Mem.open_live (m : Mem) (rs : List Region) : (m.open rs).live = rs ++ m.live := rfl
theorem Mem.open_byte (m : Mem) (rs : List Region) (a : Word) : (m.open rs).byte a = m.byte a := rfl

theorem Mem.open_ok {m : Mem} (h : m.Ok) {ls : List Lay} {rs : List Region} (hp : Placeds ls rs) (hf : Free rs m.live) :
    (m.open rs).Ok where
  apart := List.pairwise_append.mpr ⟨hf.own, h.apart, hf.rest⟩
  fits r hr := by
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
      have hlt : i < ls.length := by
        rw [hp.get.1]
        exact (List.getElem?_eq_some_iff.mp hi).1
      exact Nat.le_of_lt (hp.get.2 i ls[i] r (List.getElem?_eq_getElem hlt) hi).fits
    · exact h.fits r hr
  tidy a b hb := by
    obtain ⟨r, hr, hh⟩ := h.tidy a b hb
    exact ⟨r, List.mem_append_right rs hr, hh⟩

theorem Mem.open_fresh {m : Mem} (h : m.Ok) {rs : List Region} (hf : Free rs m.live) {r : Region} (hr : r ∈ rs)
    {a : Word} (ha : r.has a 1 = true) : m.byte a = none := by
  cases hb : m.byte a with
  | none => rfl
  | some b =>
    obtain ⟨q, hq, hh⟩ := h.tidy a b hb
    rw [Region.apart_has (hf.rest r hr q hq) ha] at hh
    cases hh

theorem erase_range {β : Type} (get : β → Nat → Option UInt8) (erase : β → Nat → β)
    (one : ∀ b a k, get (erase b a) k = if a = k then none else get b k) (r : Region) (n : Nat) (b : β) (k : Nat) :
    get ((List.range n).foldl (fun b i => erase b (r.base.toNat + i)) b) k =
      if r.base.toNat ≤ k ∧ k < r.base.toNat + n then none else get b k := by
  induction n with
  | zero => simp only [List.range_zero, List.foldl_nil]; rw [ite_eq_right (by omega)]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, one, ih]
    by_cases he : r.base.toNat + n = k
    · subst he; simp
    · rw [ite_eq_right he]
      by_cases h : r.base.toNat ≤ k ∧ k < r.base.toNat + n
      · rw [ite_eq_left h, ite_eq_left (by omega)]
      · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem erase_one (b : Std.TreeMap Nat UInt8) (a k : Nat) : (b.erase a)[k]? = if a = k then none else b[k]? := by
  rw [Std.TreeMap.getElem?_erase]
  by_cases h : a = k
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right fun e => h (Nat.compare_eq_eq.mp e)]

theorem Region.has_one (r : Region) (a : Word) :
    r.has a 1 = true ↔ r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat + r.size := by
  simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq]; omega

theorem foldl_cut {β : Type} (get : β → Option UInt8) (cut : β → Region → β) (a : Word)
    (one : ∀ b r, get (cut b r) = if r.has a 1 = true then none else get b) (rs : List Region) :
    ∀ b, get (rs.foldl cut b) = if ∃ r ∈ rs, r.has a 1 = true then none else get b := by
  induction rs with
  | nil => intro b; simp
  | cons r rs ih =>
    intro b
    rw [List.foldl_cons, ih, one]
    by_cases h1 : ∃ q ∈ rs, q.has a 1 = true
    · obtain ⟨q, hq, hh⟩ := h1
      rw [ite_eq_left ⟨q, hq, hh⟩, ite_eq_left ⟨q, by simp [hq], hh⟩]
    · rw [ite_eq_right h1]
      by_cases h2 : r.has a 1 = true
      · rw [ite_eq_left h2, ite_eq_left ⟨r, by simp, h2⟩]
      · rw [ite_eq_right h2, ite_eq_right]
        rintro ⟨q, hq, hh⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact h2 hh
        · exact h1 ⟨q, hq, hh⟩

theorem Mem.close_byte (m : Mem) (rs : List Region) (a : Word) :
    (m.close rs).byte a = if ∃ r ∈ rs, r.has a 1 = true then none else m.byte a := by
  refine foldl_cut (fun b => b[a.toNat]?) _ a (fun b r => ?_) rs m.bytes
  have h := Region.has_one r a
  simp only [h]
  refine erase_range (fun b k => b[k]?) (fun b k => b.erase k) (fun b a k => ?_) r r.size b a.toNat
  first | exact erase_one b a k | exact Bytes.getElem?_erase b a k

theorem Mem.close_live {m : Mem} {rs : List Region} {r : Region} : r ∈ (m.close rs).live ↔ r ∈ m.live ∧ r ∉ rs := by
  simp [Mem.close]

theorem Mem.close_nil (m : Mem) : m.close [] = m := by
  simp only [Mem.close, List.foldl_nil, List.not_mem_nil, not_false_eq_true, decide_true]
  rw [List.filter_eq_self.mpr (by simp)]

theorem Mem.open_nil (m : Mem) : m.open [] = m := rfl

theorem Mem.close_ok {m : Mem} (h : m.Ok) (rs : List Region) : (m.close rs).Ok where
  apart := h.apart.sublist List.filter_sublist
  fits r hr := h.fits r (Mem.close_live.mp hr).1
  tidy a b hb := by
    rw [Mem.close_byte] at hb
    split at hb
    · cases hb
    · rename_i hn
      obtain ⟨r, hr, hh⟩ := h.tidy a b hb
      exact ⟨r, Mem.close_live.mpr ⟨hr, fun hc => hn ⟨r, hc, hh⟩⟩, hh⟩

theorem Mem.close_less {n m : Mem} (h : n.Less m) (rs : List Region) : (n.close rs).Less m where
  left a b hb := by
    rw [Mem.close_byte] at hb
    split at hb
    · cases hb
    · exact h.1 a b hb
  right := ⟨fun r hr => h.2.1 r (Mem.close_live.mp hr).1, h.2.2⟩

theorem Mem.close_both {n m : Mem} (h : n.Less m) (hn : n.Ok) (hm : m.Ok) {rs qs : List Region}
    (hq : ∀ r ∈ qs, r ∈ m.live) (hs : ∀ r ∈ qs, r ∈ n.live → r ∈ rs) : (n.close rs).Less (m.close qs) := by
  refine ⟨fun a b hb => ?_, fun r hr => ?_, h.2.2⟩
  · obtain ⟨q, hq1, hq2⟩ := (Mem.close_ok hn rs).tidy a b hb
    obtain ⟨hl, hr⟩ := Mem.close_live.mp hq1
    rw [Mem.close_byte] at hb ⊢
    split at hb
    · cases hb
    · rw [ite_eq_right]
      · exact h.1 a b hb
      · rintro ⟨r, h1, h2⟩
        have hne : q ≠ r := fun e => hr (hs q (e ▸ h1) hl)
        have : ([q] : List Region).Nodup := by simp
        have hf := Free.of_ok hm (rs := [q]) (live := [r]) this (by simpa using h.2.1 q hl) (by simpa using hq r h1)
          (by simpa using hne)
        rw [Region.apart_has (hf.rest q (by simp) r (by simp)) hq2] at h2
        cases h2
  · obtain ⟨h1, h2⟩ := Mem.close_live.mp hr
    exact Mem.close_live.mpr ⟨h.2.1 r h1, fun hc => h2 (hs r hc h1)⟩

theorem Mem.open_less {n m : Mem} (h : n.Less m) {rs : List Region} (hr : ∀ r ∈ rs, r ∈ m.live) : (n.open rs).Less m :=
  ⟨h.1, fun r hm => (List.mem_append.mp hm).elim (hr r) (h.2.1 r), h.2.2⟩

theorem Mem.open_both {n m : Mem} (h : n.Less m) {rs qs : List Region} (hr : ∀ r ∈ rs, r ∈ qs ∨ r ∈ m.live) :
    (n.open rs).Less (m.open qs) :=
  ⟨h.1, fun r hm => List.mem_append.mpr <| (List.mem_append.mp hm).elim (hr r) fun k => .inr (h.2.1 r k), h.2.2⟩

theorem Mem.open_same {n m : Mem} (h : n.Less m) (rs : List Region) : (n.open rs).Less (m.open rs) :=
  Mem.open_both h fun _ hr => .inl hr

theorem place_again {n m : Mem} (h : n.Less m) (hm : m.Ok) {ls : List Lay} {rs : List Region} (hp : Placeds ls rs)
    (hd : rs.Nodup) (hr : ∀ r ∈ rs, r ∈ m.live) (hn : ∀ r ∈ rs, r ∉ n.live) :
    place ls (rs.map (·.base)) n.live = some rs ∧ (n.open rs).Less m :=
  ⟨place_of hp (Free.of_ok hm hd hr h.2.1 hn), Mem.open_less h hr⟩

end Ir

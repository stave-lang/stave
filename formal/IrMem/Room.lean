import IrKit.Sound
import IrElide.Wide
set_option autoImplicit false

namespace Ir.Opt

def within (r a : Region) : Bool := r.kind == .slot && a.base.toNat ≤ r.base.toNat && r.base.toNat + r.size ≤ a.base.toNat + a.size

def Near (As : List Region) (n m : Mem) : Prop := ∃ ps : List Region, (∀ r ∈ ps, ∃ a ∈ As, within r a = true) ∧ (n.close ps).Less m

def EndNear (As : List Region) : End → End → Prop
  | .ret v n, .ret w m => v = w ∧ n.Less m
  | .trap k s n, .trap l t m => k = l ∧ s = t ∧ Near As n m
  | .wrong _, _ => True
  | _, _ => False

structure FollowsIn (W : World) (As : List Region) (X : List Event → Prop) (I : Module) (s : State) (O : Module) (t : State) : Prop where
  ends : ∀ tr e, Ends W O t tr e → (∃ e', Ends W I s tr e' ∧ EndNear As e' e) ∨ WrongBy W I s tr ∨ X tr
  part : ∀ tr t', Runs W O t tr t' → (∃ s', Runs W I s tr s') ∨ WrongBy W I s tr ∨ X tr
  asks : ∀ tr o as m, Asks W O t tr o as m → (∃ n, Asks W I s tr o as n ∧ Near As n m) ∨ WrongBy W I s tr ∨ X tr
  loops : ∀ tr t', Runs W O t tr t' → Forever W O t' → (∃ s', Runs W I s tr s' ∧ Forever W I s') ∨ WrongBy W I s tr ∨ X tr
  streams : ∀ es, Stream W O t es → Stream W I s es ∨ ∃ n, WrongBy W I s (first es n) ∨ X (first es n)

def Mem.without (m : Mem) (As : List Region) : Mem := { m with live := m.live.filter (· ∉ As) }

def Deep (W : World) (Ms : List Module) (f : FnId) (as : List Val) (m : Mem) (As : List Region) (d : Nat) (tr : List Event) : Prop :=
  ∃ M ∈ Ms, ∃ c Bs s0 s tr', (∀ r ∈ Bs, r ∈ As) ∧ start M c f as (Mem.without m Bs) = some s0 ∧ Runs W M s0 tr' s ∧ tr' <+: tr ∧
    d < s.frames.length

def spread (ls : List Lay) : Nat := ls.foldl (fun n l => n + l.size + l.align) 0

def most (M : Module) : Nat :=
  M.fns.foldl (fun n g => max n (spread (match (g.bind (·.body)).bind (·[0]?) with | some b => slotLays M.tab.types b | none => []))) 0

structure Room (k : Nat) (a : Region) (m : Mem) : Prop where
  live : a ∈ m.live
  heap : a.kind = .heap
  size : k ≤ a.size
  paged : a.base.toNat % 4096 = 0 ∧ a.size % 4096 = 0
  empty : ∀ x, a.has x 1 = true → m.byte x = none

inductive Rooms (d : Nat) (m : Mem) : List Nat → List Region → Prop
  | nil : Rooms d m [] []
  | cons {k ks a as} : Room ((d + 1) * k) a m → a ∉ as → Rooms d m ks as → Rooms d m (k :: ks) (a :: as)

structure RefinesIn (Z : Starts) (W : World) (d : Nat) (Ms : List Module) (ks : List Nat) (I O : Module) : Prop where
  tab : I.tab = O.tab
  head : ∀ f as m h, Z f as m → I.head? f = some h → O.head? f = some h
  starts : ∀ f as m, Z f as m → ArgsOk I f as → I.Starts f as → O.Starts f as
  run : ∀ f as m c t As, (∀ Bs, (∀ r ∈ Bs, r ∈ As) → Z f as (Mem.without m Bs)) → ArgsOk I f as → m.Ok → Rooms d m ks As → start O c f as m = some t →
    ∃ c' s, start I c' f as (Mem.without m As) = some s ∧ FollowsIn W As (Deep W Ms f as m As d) I s O t

theorem Mem.without_nil (m : Mem) : Mem.without m [] = m := by
  show Mem.mk m.bytes (m.live.filter fun x => decide (x ∉ [])) m.thread = m
  rw [List.filter_eq_self.mpr fun x _ => decide_eq_true List.not_mem_nil]

theorem Mem.without_append (m : Mem) (As Bs : List Region) : Mem.without (Mem.without m Bs) As = Mem.without m (As ++ Bs) := by
  unfold Mem.without
  simp only [List.filter_filter, Mem.mk.injEq, true_and, and_true]
  refine List.filter_congr fun x _ => ?_
  by_cases h : x ∈ As <;> by_cases k : x ∈ Bs <;> simp [h, k]

theorem Mem.without_less (m : Mem) (As : List Region) : (Mem.without m As).Less m :=
  ⟨fun _ _ h => h, fun _ h => (List.mem_filter.mp h).1, rfl⟩

theorem Near.of_less {n m : Mem} (h : n.Less m) (As : List Region) : Near As n m :=
  ⟨[], fun _ h => (by cases h), by rw [Mem.close_nil]; exact h⟩

theorem Near.push {n m : Mem} (h : n.Less m) {As rs : List Region} (k : ∀ r ∈ rs, ∃ a ∈ As, within r a = true) : Near As (n.open rs) m := by
  refine ⟨rs, k, fun x y e => ?_, fun r hr => ?_, h.2.2⟩
  · rw [Mem.close_byte] at e
    split at e
    · cases e
    · exact h.1 x y e
  · obtain ⟨h1, h2⟩ := Mem.close_live.mp hr
    exact (List.mem_append.mp h1).elim (fun h => absurd h h2) (h.2.1 r)

theorem Near.trans {As Bs : List Region} {a b c : Mem} (h : Near As a b) (k : Near Bs b c) : Near (As ++ Bs) a c := by
  obtain ⟨ps, h1, h2⟩ := h
  obtain ⟨qs, k1, k2⟩ := k
  refine ⟨ps ++ qs, fun r hr => ?_, ?_, ?_, ?_⟩
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨x, hx, e⟩ := h1 r hr; exact ⟨x, List.mem_append_left _ hx, e⟩
    · obtain ⟨x, hx, e⟩ := k1 r hr; exact ⟨x, List.mem_append_right _ hx, e⟩
  · intro x y e
    rw [Mem.close_byte] at e
    split at e
    · cases e
    · rename_i no
      refine k2.1 x y ?_
      rw [Mem.close_byte, ite_eq_right fun ⟨r, hr, e⟩ => no ⟨r, List.mem_append_right _ hr, e⟩]
      refine h2.1 x y ?_
      rw [Mem.close_byte, ite_eq_right fun ⟨r, hr, e⟩ => no ⟨r, List.mem_append_left _ hr, e⟩]
      exact e
  · intro r hr
    obtain ⟨h3, h4⟩ := Mem.close_live.mp hr
    rw [List.mem_append, not_or] at h4
    exact k2.2.1 r (Mem.close_live.mpr ⟨h2.2.1 r (Mem.close_live.mpr ⟨h3, h4.1⟩), h4.2⟩)
  · exact h2.2.2.trans k2.2.2

theorem EndNear.trans {As Bs : List Region} {a b c : End} (h : EndNear As a b) (k : EndNear Bs b c) : EndNear (As ++ Bs) a c := by
  cases a <;> cases b <;> cases c <;> simp only [EndNear] at h k ⊢ <;> try contradiction
  · exact ⟨h.1.trans k.1, h.2.trans k.2⟩
  · exact ⟨h.1.trans k.1, h.2.1.trans k.2.1, h.2.2.trans k.2.2⟩

theorem EndNear.of_less {a b : End} (h : a.Less b) (As : List Region) : EndNear As a b := by
  cases a <;> cases b <;> simp only [EndNear, End.Less] at h ⊢ <;> try contradiction
  · exact h
  · exact ⟨h.1, h.2.1, .of_less h.2.2 As⟩

theorem EndNear.of_wrong {As : List Region} {e : End} {w : Wrong} (h : EndNear As e (.wrong w)) : ∃ v, e = .wrong v := by
  cases e with
  | wrong v => exact ⟨v, rfl⟩
  | ret v m => simp [EndNear] at h
  | trap => simp [EndNear] at h

variable {W : World} {As Bs : List Region} {X Y : List Event → Prop} {A B C : Module} {r s t : State}

theorem FollowsIn.of_follows (h : Follows W A s B t) (As : List Region) (X : List Event → Prop) : FollowsIn W As X A s B t where
  ends tr e he := (h.ends tr e he).imp (fun ⟨x, a, b⟩ => ⟨x, a, .of_less b As⟩) .inl
  part tr t' ht := (h.part tr t' ht).imp_right .inl
  asks tr o as m ha := (h.asks tr o as m ha).imp (fun ⟨n, a, b⟩ => ⟨n, a, .of_less b As⟩) .inl
  loops tr t' ht hf := (h.loops tr t' ht hf).imp_right .inl
  streams es hs := (h.streams es hs).imp_right fun ⟨n, w⟩ => ⟨n, .inl w⟩

theorem FollowsIn.wrong (h : FollowsIn W As X A s B t) (hX : ∀ a b, a <+: b → X a → X b) {tr : List Event} (k : WrongBy W B t tr) :
    WrongBy W A s tr ∨ X tr := by
  obtain ⟨tr', w, hp, he⟩ := k
  rcases h.ends _ _ he with ⟨e', he', hl⟩ | ⟨tr'', w', hp', hw⟩ | hx
  · obtain ⟨w', rfl⟩ := EndNear.of_wrong hl
    exact .inl ⟨tr', w', hp, he'⟩
  · exact .inl ⟨tr'', w', hp'.trans hp, hw⟩
  · exact .inr (hX _ _ hp hx)

theorem FollowsIn.trans (hX : ∀ a b, a <+: b → X a → X b) (h : FollowsIn W As X A r B s) (k : FollowsIn W Bs Y B s C t) :
    FollowsIn W (As ++ Bs) (fun tr => X tr ∨ Y tr) A r C t where
  ends tr e he := by
    rcases k.ends tr e he with ⟨e', he', hl⟩ | hw | hy
    · rcases h.ends tr e' he' with ⟨e'', he'', hl'⟩ | hw | hx
      · exact .inl ⟨e'', he'', hl'.trans hl⟩
      · exact .inr (.inl hw)
      · exact .inr (.inr (.inl hx))
    · exact .inr ((h.wrong hX hw).imp_right .inl)
    · exact .inr (.inr (.inr hy))
  part tr t' ht := by
    rcases k.part tr t' ht with ⟨s', hs⟩ | hw | hy
    · exact (h.part tr s' hs).imp_right (·.imp_right .inl)
    · exact .inr ((h.wrong hX hw).imp_right .inl)
    · exact .inr (.inr (.inr hy))
  asks tr o as m ha := by
    rcases k.asks tr o as m ha with ⟨n, hn, hl⟩ | hw | hy
    · rcases h.asks tr o as n hn with ⟨n', hn', hl'⟩ | hw | hx
      · exact .inl ⟨n', hn', hl'.trans hl⟩
      · exact .inr (.inl hw)
      · exact .inr (.inr (.inl hx))
    · exact .inr ((h.wrong hX hw).imp_right .inl)
    · exact .inr (.inr (.inr hy))
  loops tr t' ht hf := by
    rcases k.loops tr t' ht hf with ⟨s', hs, hf'⟩ | hw | hy
    · exact (h.loops tr s' hs hf').imp_right (·.imp_right .inl)
    · exact .inr ((h.wrong hX hw).imp_right .inl)
    · exact .inr (.inr (.inr hy))
  streams es hs := by
    rcases k.streams es hs with hs' | ⟨n, hw | hy⟩
    · exact (h.streams es hs').imp_right fun ⟨n, w⟩ => ⟨n, w.imp_right .inl⟩
    · exact .inr ⟨n, (h.wrong hX hw).imp_right .inl⟩
    · exact .inr ⟨n, .inr (.inr hy)⟩

theorem FollowsIn.widen (h : FollowsIn W As X A s B t) (k : ∀ tr, X tr → Y tr) : FollowsIn W As Y A s B t where
  ends tr e he := (h.ends tr e he).imp_right (·.imp_right (k tr))
  part tr t' ht := (h.part tr t' ht).imp_right (·.imp_right (k tr))
  asks tr o as m ha := (h.asks tr o as m ha).imp_right (·.imp_right (k tr))
  loops tr t' ht hf := (h.loops tr t' ht hf).imp_right (·.imp_right (k tr))
  streams es hs := (h.streams es hs).imp_right fun ⟨n, w⟩ => ⟨n, w.imp_right (k _)⟩

theorem Deep.longer {Ms : List Module} {f : FnId} {as : List Val} {m : Mem} {d : Nat} (a b : List Event) (h : a <+: b)
    (k : Deep W Ms f as m As d a) : Deep W Ms f as m As d b := by
  obtain ⟨M, hM, c, Bs, s0, s, tr, h1, h2, h3, h4, h5⟩ := k
  exact ⟨M, hM, c, Bs, s0, s, tr, h1, h2, h3, h4.trans h, h5⟩

theorem Mem.without_ok {m : Mem} (h : m.Ok) {ks : List Nat} {d : Nat} (hr : Rooms d m ks As) : (Mem.without m As).Ok where
  apart := h.apart.sublist List.filter_sublist
  fits r hr := h.fits r (List.mem_filter.mp hr).1
  tidy a b hb := by
    obtain ⟨r, h1, h2⟩ := h.tidy a b hb
    refine ⟨r, List.mem_filter.mpr ⟨h1, decide_eq_true fun hA => ?_⟩, h2⟩
    change m.byte a = some b at hb
    have : m.byte a = none := by
      clear h1 hb
      induction hr with
      | nil => cases hA
      | cons x _ _ ih => rcases List.mem_cons.mp hA with rfl | hA
                         · exact x.empty a h2
                         · exact ih hA
    rw [hb] at this
    cases this

theorem Rooms.append {d : Nat} {m : Mem} {ks ls : List Nat} : ∀ {Cs : List Region}, Rooms d m (ks ++ ls) Cs →
    ∃ As Bs, Cs = As ++ Bs ∧ Rooms d m ks As ∧ Rooms d m ls Bs ∧ ∀ a ∈ As, a ∉ Bs := by
  induction ks with
  | nil => exact fun h => ⟨[], _, rfl, .nil, h, fun _ h => by cases h⟩
  | cons k ks ih =>
    intro Cs h
    cases h with
    | cons x y z =>
      obtain ⟨As, Bs, rfl, h1, h2, h3⟩ := ih z
      rw [List.mem_append, not_or] at y
      exact ⟨_ :: As, Bs, rfl, .cons x y.1 h1, h2, fun a ha => (List.mem_cons.mp ha).elim (fun e => e ▸ y.2) (h3 a)⟩

theorem Rooms.without {d : Nat} {m : Mem} {ks : List Nat} (h : Rooms d m ks As) (k : ∀ a ∈ As, a ∉ Bs) : Rooms d (Mem.without m Bs) ks As := by
  induction h with
  | nil => exact .nil
  | cons x y _ ih =>
    exact .cons ⟨List.mem_filter.mpr ⟨x.live, decide_eq_true (k _ (by simp))⟩, x.heap, x.size, x.paged, x.empty⟩ y (ih fun a ha => k a (by simp [ha]))

theorem RefinesIn.trans {Z : Starts} {d : Nat} {Ms Ns : List Module} {ks ls : List Nat} (h : RefinesIn Z W d Ms ks A B)
    (k : RefinesIn Z W d Ns ls B C) : RefinesIn Z W d (Ms ++ Ns) (ks ++ ls) A C where
  tab := h.tab.trans k.tab
  head f as m x z hx := k.head f as m x z (h.head f as m x z hx)
  starts f as m z ha hs := by
    refine k.starts f as m z ?_ (h.starts f as m z ha hs)
    obtain ⟨x, hx, hl, ht⟩ := ha
    exact ⟨x, h.head f as m x z hx, hl, h.tab ▸ ht⟩
  run f as m c t Cs z ha hm hr ht := by
    obtain ⟨As, Bs, rfl, r1, r2, r3⟩ := hr.append
    have zm : Z f as m := Mem.without_nil m ▸ z [] (fun _ h => by cases h)
    have hb : ArgsOk B f as := by
      obtain ⟨x, hx, hl, ht⟩ := ha
      exact ⟨x, h.head f as m x zm hx, hl, h.tab ▸ ht⟩
    obtain ⟨c1, s, hs, h1⟩ := k.run f as m c t Bs (fun Ds hD => z Ds fun r hr => List.mem_append_right _ (hD r hr)) hb hm r2 ht
    obtain ⟨c2, r, hr, h2⟩ := h.run f as (Mem.without m Bs) c1 s As (fun Ds hD => by
      rw [Mem.without_append]
      exact z _ fun r hr => (List.mem_append.mp hr).elim (fun h => List.mem_append_left _ (hD r h)) (List.mem_append_right _))
      ha (Mem.without_ok hm r2) (r1.without r3) hs
    rw [Mem.without_append] at hr
    refine ⟨c2, r, hr, (h2.trans Deep.longer h1).widen fun tr x => ?_⟩
    rcases x with ⟨M, hM, c, Ds, s0, s, tr', e1, e2, e⟩ | ⟨M, hM, c, Ds, s0, s, tr', e1, e⟩
    · rw [Mem.without_append] at e2
      exact ⟨M, List.mem_append_left _ hM, c, _, s0, s, tr', fun r hr => (List.mem_append.mp hr).elim (fun h => List.mem_append_left _ (e1 r h))
        (List.mem_append_right _), e2, e⟩
    · exact ⟨M, List.mem_append_right _ hM, c, Ds, s0, s, tr', fun r hr => List.mem_append_right _ (e1 r hr), e⟩

theorem RefinesIn.of_from {Z : Starts} (h : RefinesFrom Z W A B) (d : Nat) : RefinesIn Z W d [] [] A B where
  tab := h.tab
  head := h.head
  starts := h.starts
  run f as m c t As z ha hm hr ht := by
    cases hr
    have zm : Z f as m := Mem.without_nil m ▸ z [] (fun _ h => by cases h)
    obtain ⟨c', s, hs, hf⟩ := h.run f as m c t zm ha hm ht
    exact ⟨c', s, by rw [Mem.without_nil]; exact hs, .of_follows hf _ _⟩

theorem Near.plain {n m : Mem} (h : Near [] n m) : n.Less m := by
  obtain ⟨ps, h1, h2⟩ := h
  obtain rfl : ps = [] := List.eq_nil_iff_forall_not_mem.mpr fun r hr => by
    obtain ⟨_, h, _⟩ := h1 r hr
    cases h
  rwa [Mem.close_nil] at h2

theorem EndNear.plain {a b : End} (h : EndNear [] a b) : a.Less b := by
  cases a <;> cases b <;> simp only [EndNear, End.Less] at h ⊢ <;> try contradiction
  · exact h
  · exact ⟨h.1, h.2.1, h.2.2.plain⟩

theorem FollowsIn.plain (h : FollowsIn W [] X A s B t) (no : ∀ tr, ¬ X tr) : Follows W A s B t where
  ends tr e he := (h.ends tr e he).imp (fun ⟨x, a, b⟩ => ⟨x, a, b.plain⟩) (·.resolve_right (no tr))
  part tr t' ht := (h.part tr t' ht).imp_right (·.resolve_right (no tr))
  asks tr o as m ha := (h.asks tr o as m ha).imp (fun ⟨n, a, b⟩ => ⟨n, a, b.plain⟩) (·.resolve_right (no tr))
  loops tr t' ht hf := (h.loops tr t' ht hf).imp_right (·.resolve_right (no tr))
  streams es hs := (h.streams es hs).imp_right fun ⟨n, w⟩ => ⟨n, w.resolve_right (no _)⟩

theorem RefinesIn.to_from {Z : Starts} {d : Nat} (h : RefinesIn Z W d [] [] A B) : RefinesFrom Z W A B where
  tab := h.tab
  head := h.head
  starts := h.starts
  run f as m c t z ha hm ht := by
    obtain ⟨c', s, hs, hf⟩ := h.run f as m c t [] (fun Bs hB => by
      obtain rfl : Bs = [] := List.eq_nil_iff_forall_not_mem.mpr fun r hr => by cases hB r hr
      rwa [Mem.without_nil]) ha hm .nil ht
    rw [Mem.without_nil] at hs
    exact ⟨c', s, hs, hf.plain fun tr ⟨_, hM, _⟩ => by cases hM⟩

theorem Deep.shallow {Ms : List Module} {f : FnId} {as : List Val} {m : Mem} {d : Nat} {tr : List Event}
    (h : ∀ M ∈ Ms, ∀ c Bs s0 s tr', (∀ r ∈ Bs, r ∈ As) → start M c f as (Mem.without m Bs) = some s0 → Runs W M s0 tr' s → s.frames.length ≤ d) :
    ¬ Deep W Ms f as m As d tr :=
  fun ⟨M, hM, c, Bs, s0, s, tr', h1, h2, h3, _, h5⟩ => Nat.not_lt.mpr (h M hM c Bs s0 s tr' h1 h2 h3) h5

end Ir.Opt

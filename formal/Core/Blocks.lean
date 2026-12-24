namespace Core.Blocks

structure Blk where
  at_ : Nat
  cls : Nat
deriving DecidableEq

variable (size : Nat → Nat)

def Blk.has (b : Blk) (x : Nat) : Prop := b.at_ ≤ x ∧ x < b.at_ + size b.cls

def Apart (a b : Blk) : Prop := ∀ x, a.has size x → b.has size x → False

def put (m : Nat → Nat) (a v : Nat) : Nat → Nat := fun x => if x = a then v else m x

def Chain (m : Nat → Nat) : Nat → List Nat → Prop
  | h, [] => h = 0
  | h, a :: t => h = a ∧ a ≠ 0 ∧ Chain m (m a) t

structure State where
  mem : Nat → Nat
  heads : Nat → Nat
  free : Nat → List Nat
  live : Blk → Prop

def State.idle (s : State) (b : Blk) : Prop := b.at_ ∈ s.free b.cls

def State.known (s : State) (b : Blk) : Prop := s.live b ∨ s.idle b

structure Inv (s : State) : Prop where
  chains : ∀ c, Chain s.mem (s.heads c) (s.free c)
  once : ∀ c, (s.free c).Nodup
  sides : ∀ b, s.live b → ¬ s.idle b
  above : ∀ b, s.known b → b.at_ ≠ 0
  apart : ∀ a b, s.known a → s.known b → a ≠ b → Apart size a b

def push (s : State) (b : Blk) : State where
  mem := put s.mem b.at_ (s.heads b.cls)
  heads := put s.heads b.cls b.at_
  free := fun c => if c = b.cls then b.at_ :: s.free c else s.free c
  live := fun x => s.live x ∧ x ≠ b

def pop (s : State) (c : Nat) : State where
  mem := s.mem
  heads := put s.heads c (s.mem (s.heads c))
  free := fun d => if d = c then (s.free d).tail else s.free d
  live := fun x => s.live x ∨ x = ⟨s.heads c, c⟩

def store (s : State) (x v : Nat) : State := { s with mem := put s.mem x v }

def grant (s : State) (b : Blk) : State := { s with live := fun x => s.live x ∨ x = b }

theorem chain_put {m : Nat → Nat} {a v : Nat} : ∀ {l : List Nat} {h : Nat}, a ∉ l → Chain m h l → Chain (put m a v) h l
  | [], _, _, hc => hc
  | b :: t, _, hn, ⟨h1, h2, h3⟩ => by
    have hb : b ≠ a := fun e => hn (by simp [e])
    have ht : a ∉ t := fun e => hn (by simp [e])
    refine ⟨h1, h2, ?_⟩
    have : put m a v b = m b := by simp [put, hb]
    rw [this]
    exact chain_put ht h3

theorem at_has (pos : ∀ c, 0 < size c) (b : Blk) : b.has size b.at_ :=
  ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (pos _)⟩

theorem free_other {s : State} (h : Inv size s) {b : Blk} (hb : s.live b) (pos : ∀ c, 0 < size c) {x c : Nat}
    (hx : b.has size x) : x ∉ s.free c := by
  intro hm
  have hk : s.known ⟨x, c⟩ := Or.inr hm
  have hne : b ≠ ⟨x, c⟩ := fun e => h.sides b hb (by rw [e]; exact hm)
  exact h.apart b ⟨x, c⟩ (Or.inl hb) hk hne x hx (at_has size pos ⟨x, c⟩)

theorem push_keeps (pos : ∀ c, 0 < size c) {s : State} (h : Inv size s) {b : Blk} (hb : s.live b) : Inv size (push s b) := by
  have hf : ∀ c, b.at_ ∉ s.free c := fun c => free_other size h hb pos (at_has size pos b)
  have hidle : ∀ x, (push s b).idle x → x = b ∨ s.idle x := by
    intro x hx
    simp only [State.idle, push] at hx
    split at hx
    · next e =>
      cases List.mem_cons.mp hx with
      | inl e' => left; cases x; cases b; simp_all
      | inr e' => right; exact e'
    · right; exact hx
  have hknown : ∀ x, (push s b).known x → s.known x := by
    intro x hx
    cases hx with
    | inl hl => exact Or.inl hl.1
    | inr hi =>
      cases hidle x hi with
      | inl e => rw [e]; exact Or.inl hb
      | inr e => exact Or.inr e
  refine ⟨?_, ?_, ?_, fun x hx => h.above x (hknown x hx), fun x y hx hy => h.apart x y (hknown x hx) (hknown y hy)⟩
  · intro c
    by_cases e : c = b.cls
    · subst e
      have h1 : (push s b).heads b.cls = b.at_ := by simp [push, put]
      have h2 : (push s b).free b.cls = b.at_ :: s.free b.cls := by simp [push]
      rw [h1, h2]
      refine ⟨rfl, h.above b (Or.inl hb), ?_⟩
      have h3 : (push s b).mem b.at_ = s.heads b.cls := by simp [push, put]
      rw [h3]
      exact chain_put (hf _) (h.chains _)
    · have h1 : (push s b).heads c = s.heads c := by simp [push, put, e]
      have h2 : (push s b).free c = s.free c := by simp [push, e]
      rw [h1, h2]
      exact chain_put (hf _) (h.chains _)
  · intro c
    simp only [push]
    split
    · exact List.nodup_cons.mpr ⟨hf c, h.once c⟩
    · exact h.once c
  · intro x hx hi
    cases hidle x hi with
    | inl e => exact hx.2 e
    | inr e => exact h.sides x hx.1 e

theorem push_frame {s : State} {b : Blk} (pos : ∀ c, 0 < size c) {x : Nat} (hx : ¬ b.has size x) : (push s b).mem x = s.mem x := by
  have : x ≠ b.at_ := fun e => hx (by rw [e]; exact at_has size pos b)
  simp [push, put, this]

theorem head_free {s : State} (h : Inv size s) {c : Nat} (hc : s.heads c ≠ 0) : ∃ t, s.free c = s.heads c :: t := by
  have := h.chains c
  cases hl : s.free c with
  | nil => rw [hl] at this; exact absurd this hc
  | cons a t => rw [hl] at this; exact ⟨t, by rw [this.1]⟩

theorem empty_free {s : State} (h : Inv size s) {c : Nat} (hc : s.heads c = 0) : s.free c = [] := by
  have := h.chains c
  cases hl : s.free c with
  | nil => rfl
  | cons a t => rw [hl] at this; exact absurd (this.1.symm.trans hc) this.2.1

theorem pop_fresh {s : State} (h : Inv size s) {c : Nat} (hc : s.heads c ≠ 0) {b : Blk} (hb : s.live b) :
    Apart size b ⟨s.heads c, c⟩ := by
  obtain ⟨t, ht⟩ := head_free size h hc
  have hi : s.idle ⟨s.heads c, c⟩ := by simp [State.idle, ht]
  exact h.apart b _ (Or.inl hb) (Or.inr hi) (fun e => h.sides b hb (e ▸ hi))

theorem pop_keeps {s : State} (h : Inv size s) {c : Nat} (hc : s.heads c ≠ 0) : Inv size (pop s c) := by
  obtain ⟨t, ht⟩ := head_free size h hc
  have hi : s.idle ⟨s.heads c, c⟩ := by simp [State.idle, ht]
  have hn : s.heads c ∉ t := by
    have := h.once c
    rw [ht] at this
    exact (List.nodup_cons.mp this).1
  have hidle : ∀ x, (pop s c).idle x → s.idle x ∧ x ≠ ⟨s.heads c, c⟩ := by
    intro x hx
    simp only [State.idle, pop] at hx ⊢
    split at hx
    · next e =>
      rw [e, ht] at hx
      simp only [List.tail_cons] at hx
      refine ⟨by rw [e, ht]; exact List.mem_cons_of_mem _ hx, fun e' => hn ?_⟩
      rw [e'] at hx
      exact hx
    · next e => exact ⟨hx, fun e' => e (by rw [e'])⟩
  have hknown : ∀ x, (pop s c).known x → s.known x := by
    intro x hx
    cases hx with
    | inl hl =>
      cases hl with
      | inl hl => exact Or.inl hl
      | inr e => rw [e]; exact Or.inr hi
    | inr hx => exact Or.inr (hidle x hx).1
  refine ⟨?_, ?_, ?_, fun x hx => h.above x (hknown x hx), fun x y hx hy => h.apart x y (hknown x hx) (hknown y hy)⟩
  · intro d
    by_cases e : d = c
    · subst e
      have h1 : (pop s d).heads d = s.mem (s.heads d) := by simp [pop, put]
      have h2 : (pop s d).free d = t := by simp [pop, ht]
      have h3 := h.chains d
      rw [ht] at h3
      rw [h1, h2]
      exact h3.2.2
    · have h1 : (pop s c).heads d = s.heads d := by simp [pop, put, e]
      have h2 : (pop s c).free d = s.free d := by simp [pop, e]
      rw [h1, h2]
      exact h.chains d
  · intro d
    simp only [pop]
    split
    · next e =>
      have := h.once d
      rw [e, ht] at this
      rw [e, ht]
      exact (List.nodup_cons.mp this).2
    · exact h.once d
  · intro x hx hid
    cases hx with
    | inl hl => exact h.sides x hl (hidle x hid).1
    | inr e => exact (hidle x hid).2 e

theorem store_keeps (pos : ∀ c, 0 < size c) {s : State} (h : Inv size s) {b : Blk} (hb : s.live b) {x v : Nat}
    (hx : b.has size x) : Inv size (store s x v) :=
  ⟨fun c => chain_put (free_other size h hb pos hx) (h.chains c), h.once, h.sides, h.above, h.apart⟩

theorem grant_keeps {s : State} (h : Inv size s) {b : Blk} (hz : b.at_ ≠ 0) (hi : ¬ s.idle b)
    (hn : ∀ x, s.known x → x ≠ b → Apart size x b) : Inv size (grant s b) := by
  have hknown : ∀ x, (grant s b).known x → s.known x ∨ x = b := by
    intro x hx
    cases hx with
    | inl hl =>
      cases hl with
      | inl hl => exact Or.inl (Or.inl hl)
      | inr e => exact Or.inr e
    | inr hx => exact Or.inl (Or.inr hx)
  refine ⟨h.chains, h.once, ?_, ?_, ?_⟩
  · intro x hx hid
    cases hx with
    | inl hl => exact h.sides x hl hid
    | inr e => exact hi (e ▸ hid)
  · intro x hx
    cases hknown x hx with
    | inl hk => exact h.above x hk
    | inr e => rw [e]; exact hz
  · intro x y hx hy hne z hxz hyz
    cases hknown x hx with
    | inl hk =>
      cases hknown y hy with
      | inl hk' => exact h.apart x y hk hk' hne z hxz hyz
      | inr e => exact hn x hk (e ▸ hne) z hxz (e ▸ hyz)
    | inr e =>
      cases hknown y hy with
      | inl hk' => exact hn y hk' (fun e' => hne (e.trans e'.symm)) z hyz (e ▸ hxz)
      | inr e' => exact hne (e.trans e'.symm)

def part (lo c k : Nat) : Blk := ⟨lo + k * size c, c⟩

theorem part_inside {lo len c k : Nat} (hk : k < len / size c) {x : Nat} (hx : (part size lo c k).has size x) :
    lo ≤ x ∧ x < lo + len := by
  obtain ⟨h1, h2⟩ := hx
  simp only [part] at h1 h2
  have h3 : (k + 1) * size c ≤ len := Nat.le_trans (Nat.mul_le_mul_right _ hk) (Nat.div_mul_le_self _ _)
  rw [Nat.succ_mul] at h3
  omega

theorem parts_apart {lo c j k : Nat} (h : j < k) : Apart size (part size lo c j) (part size lo c k) := by
  intro x ⟨_, h2⟩ ⟨h3, _⟩
  simp only [part] at h2 h3
  have : (j + 1) * size c ≤ k * size c := Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at this
  omega

def cut (s : State) (lo c : Nat) : Nat → State
  | 0 => s
  | k + 1 => cut (push (grant s (part size lo c (k + 1))) (part size lo c (k + 1))) lo c k

structure Clear (s : State) (lo len c n : Nat) : Prop where
  parts : ∀ x, s.known x → ∀ k, k ≤ n → Apart size x (part size lo c k)
  low : lo ≠ 0
  room : n < len / size c

theorem cut_keeps (pos : ∀ c, 0 < size c) {lo len c : Nat} : ∀ {n : Nat} {s : State}, Inv size s → Clear size s lo len c n →
    Inv size (cut size s lo c n) ∧ Clear size (cut size s lo c n) lo len c 0
  | 0, _, h, hc => ⟨h, hc⟩
  | n + 1, s, h, hc => by
    let b := part size lo c (n + 1)
    have hfresh : ∀ x, s.known x → Apart size x b := fun x hx => hc.parts x hx (n + 1) (Nat.le_refl _)
    have hb : ¬ s.idle b := fun hi => hfresh b (Or.inr hi) b.at_ (at_has size pos b) (at_has size pos b)
    have hz : b.at_ ≠ 0 := by have := hc.low; simp only [b, part]; omega
    have hg : Inv size (grant s b) := grant_keeps size h hz hb (fun x hx _ => hfresh x hx)
    have hp : Inv size (push (grant s b) b) := push_keeps size pos hg (Or.inr rfl)
    suffices key : ∀ x, (push (grant s b) b).known x → ∀ k, k ≤ n → Apart size x (part size lo c k) from
      cut_keeps (n := n) (s := push (grant s b) b) pos hp ⟨key, hc.low, Nat.lt_of_succ_lt hc.room⟩
    intro x hx k hk
    have hxk : s.known x ∨ x = b := by
      cases hx with
      | inl hl =>
        cases hl.1 with
        | inl hl => exact Or.inl (Or.inl hl)
        | inr e => exact Or.inr e
      | inr hi =>
        simp only [State.idle, push, grant] at hi
        split at hi
        · next e =>
          cases List.mem_cons.mp hi with
          | inl e' => right; cases x; simp_all
          | inr e' => exact Or.inl (Or.inr e')
        · exact Or.inl (Or.inr hi)
    cases hxk with
    | inl hk' => exact hc.parts x hk' k (Nat.le_succ_of_le hk)
    | inr e =>
      rw [e]
      intro y hy hy'
      exact parts_apart size (Nat.lt_succ_of_le hk) y hy' hy

theorem cut_first (pos : ∀ c, 0 < size c) {s : State} {lo len c n : Nat} (h : Inv size s) (hc : Clear size s lo len c n) :
    Inv size (grant (cut size s lo c n) (part size lo c 0)) := by
  obtain ⟨h1, h2⟩ := cut_keeps size pos h hc
  refine grant_keeps size h1 (by have := hc.low; simp [part, this]) ?_ (fun x hx _ => h2.parts x hx 0 (Nat.le_refl _))
  intro hi
  exact h2.parts _ (Or.inr hi) 0 (Nat.le_refl _) _ (at_has size pos _) (at_has size pos _)

theorem cut_writes_inside (pos : ∀ c, 0 < size c) {lo len c : Nat} : ∀ {n : Nat} {s : State}, n < len / size c →
    ∀ x, ¬ (lo ≤ x ∧ x < lo + len) → (cut size s lo c n).mem x = s.mem x
  | 0, _, _, _, _ => rfl
  | n + 1, s, hn, x, hx => by
    rw [cut, cut_writes_inside pos (Nat.lt_of_succ_lt hn) x hx]
    exact push_frame size pos (fun hh => hx (part_inside size hn hh))

def start : State := ⟨fun _ => 0, fun _ => 0, fun _ => [], fun _ => False⟩

theorem start_holds : Inv size start :=
  ⟨fun _ => rfl, fun _ => List.nodup_nil, fun _ h _ => h, fun _ h => h.elim False.elim (fun h => absurd h List.not_mem_nil),
    fun _ _ h => h.elim False.elim (fun h => absurd h List.not_mem_nil)⟩

inductive Step : State → State → Prop where
  | give {s b} : s.live b → Step s (push s b)
  | take {s c} : s.heads c ≠ 0 → Step s (pop s c)
  | write {s b x v} : s.live b → b.has size x → Step s (store s x v)
  | region {s lo len c} : Clear size s lo len c (len / size c - 1) →
      Step s (grant (cut size s lo c (len / size c - 1)) (part size lo c 0))

inductive Steps : State → State → Prop where
  | refl {s} : Steps s s
  | step {s t u} : Steps s t → Step size t u → Steps s u

theorem runs_keep (pos : ∀ c, 0 < size c) {s t : State} (h : Inv size s) (hr : Steps size s t) : Inv size t := by
  induction hr with
  | refl => exact h
  | step _ hs ih =>
    cases hs with
    | give hb => exact push_keeps size pos ih hb
    | take hc => exact pop_keeps size ih hc
    | write hb hx => exact store_keeps size pos ih hb hx
    | region hc => exact cut_first size pos ih hc

theorem never_twice (pos : ∀ c, 0 < size c) {t : State} (hr : Steps size start t) {a b : Blk} (ha : t.live a)
    (hb : t.live b) (hne : a ≠ b) : Apart size a b :=
  (runs_keep size pos (start_holds size) hr).apart a b (Or.inl ha) (Or.inl hb) hne

theorem taken_is_new (pos : ∀ c, 0 < size c) {t : State} (hr : Steps size start t) {c : Nat} (hc : t.heads c ≠ 0) {b : Blk}
    (hb : t.live b) : Apart size b ⟨t.heads c, c⟩ :=
  pop_fresh size (runs_keep size pos (start_holds size) hr) hc hb

structure Rest where
  lo : Nat
  len : Nat

def Rest.take (r : Rest) (n : Nat) : Option Nat × Rest := if n > r.len then (none, r) else (some r.lo, ⟨r.lo + n, r.len - n⟩)

def takes (r : Rest) : List Nat → List (Nat × Nat)
  | [] => []
  | n :: ns => match r.take n with
    | (none, r) => takes r ns
    | (some a, r) => (a, n) :: takes r ns

theorem takes_inside : ∀ (ns : List Nat) (r : Rest), ∀ b ∈ takes r ns, r.lo ≤ b.1 ∧ b.1 + b.2 ≤ r.lo + r.len
  | [], _, b, hb => by simp [takes] at hb
  | n :: ns, r, b, hb => by
    unfold takes Rest.take at hb
    split at hb
    · rename_i h
      split at h
      · cases h; exact takes_inside ns r b hb
      · cases h
    · rename_i h
      split at h
      · cases h
      · cases h
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨Nat.le_refl _, by simp only; omega⟩
        · have := takes_inside ns _ b hb
          simp only at this
          omega

theorem takes_apart : ∀ (ns : List Nat) (r : Rest), (takes r ns).Pairwise fun a b => a.1 + a.2 ≤ b.1
  | [], _ => by simp [takes]
  | n :: ns, r => by
    unfold takes Rest.take
    split
    · exact takes_apart ns _
    · rename_i h
      split at h
      · cases h
      · cases h
        exact List.pairwise_cons.mpr ⟨fun b hb => (takes_inside ns _ b hb).1, takes_apart ns _⟩

end Core.Blocks

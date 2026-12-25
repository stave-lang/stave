import Ir
set_option autoImplicit false

namespace Ir

inductive Do
  | put (a : Word) (bs : List UInt8)
  | map (a : Word) (n : Nat)
  | unmap (a : Word) (n : Nat)
  | copy (to src : Word) (n : Nat)
  | thread (a : Word)
deriving DecidableEq, Repr

def range (a : Word) (n : Nat) : Span := ⟨a.toNat, a.toNat + n⟩

def Region.without (s : Span) (r : Region) : List Region :=
  if r.kind = .heap then
    let hi := r.base.toNat + r.size
    let top := max r.base.toNat s.hi
    (if r.base.toNat < min hi s.lo then [⟨r.base, min hi s.lo - r.base.toNat, .heap⟩] else []) ++
      if top < hi then [⟨BitVec.ofNat 64 top, hi - top, .heap⟩] else []
  else [r]

def Do.fits (m : Mem) : Do → Bool
  | .map a n => decide (0 < n) && decide (a.toNat + n ≤ 2 ^ 64) && m.live.all ((⟨a, n, .heap⟩ : Region).apart ·)
  | _ => true

def Do.run (m : Mem) : Do → Mem
  | .put a bs => m.write a (if m.reach a bs.length true = none then cells bs else List.replicate bs.length none)
  | .map a n => ⟨m.bytes.clear (range a n), ⟨a, n, .heap⟩ :: m.live, m.thread⟩
  | .unmap a n => ⟨m.bytes.cut (range a n), m.live.flatMap (·.without (range a n)), m.thread⟩
  | .copy a b n => m.write a (if m.reach a n true = none then m.cells b n else List.replicate n none)
  | .thread a => { m with thread := a }

def Do.all : Mem → List Do → Option Mem
  | m, [] => some m
  | m, d :: ds => if d.fits m then Do.all (d.run m) ds else none

def holds (m : Mem) (c : Word × List UInt8) : Bool :=
  (List.range c.2.length).all fun i => match m.byte (c.1 + BitVec.ofNat 64 i) with
    | some b => c.2[i]? == some b
    | none => true

theorem holds_less {n m : Mem} (h : n.Less m) {c : Word × List UInt8} (hm : holds m c = true) : holds n c = true := by
  simp only [holds, List.all_eq_true] at hm ⊢
  intro i hi
  have := hm i hi
  cases hb : n.byte (c.1 + BitVec.ofNat 64 i) with
  | none => rfl
  | some b => rwa [h.1 _ _ hb] at this

theorem Do.fits_less {n m : Mem} (h : n.Less m) {d : Do} (hm : d.fits m = true) : d.fits n = true := by
  cases d with
  | map a k =>
    simp only [Do.fits, Bool.and_eq_true, List.all_eq_true] at hm ⊢
    exact ⟨hm.1, fun r hr => hm.2 r (h.2.1 r hr)⟩
  | _ => rfl

theorem write_none_less (cs : Cells) : ∀ {n m : Mem} (_ : n.Less m) (a : Word) (k : Nat), cs.length = k →
    (n.write a (List.replicate k none)).Less (m.write a cs) := by
  induction cs with
  | nil => intro n m h a k hk; subst hk; exact h
  | cons c cs ih =>
    intro n m h a k hk
    subst hk
    exact ih (Mem.poke_less h a fun _ h => by cases h) (a + 1) _ rfl

theorem Do.run_less {n m : Mem} (h : n.Less m) (d : Do) : (d.run n).Less (d.run m) := by
  cases d with
  | put a bs =>
    simp only [Do.run]
    by_cases hn : n.reach a bs.length true = none
    · rw [ite_eq_left hn, ite_eq_left (Mem.reach_less h hn)]
      exact Mem.write_less h _ _
    · rw [ite_eq_right hn]
      exact write_none_less _ h _ _ (by split <;> simp [cells])
  | copy a b k =>
    simp only [Do.run]
    by_cases hn : n.reach a k true = none
    · rw [ite_eq_left hn, ite_eq_left (Mem.reach_less h hn)]
      exact Mem.copy_less h _ _ _
    · rw [ite_eq_right hn]
      exact write_none_less _ h _ _ (by split <;> simp [Mem.cells])
  | map a k =>
    refine ⟨fun x b hx => ?_, fun r hr => ?_, h.2.2⟩
    · simp only [Do.run, Mem.byte, Bytes.getElem?_clear] at hx ⊢
      split at hx
      · rename_i hs; rw [ite_eq_left hs]; exact hx
      · rename_i hs; rw [ite_eq_right hs]; exact h.1 x b hx
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h.2.1 r hr)
  | unmap a k =>
    refine ⟨fun x b hx => ?_, fun r hr => ?_, h.2.2⟩
    · simp only [Do.run, Mem.byte, Bytes.getElem?_cut] at hx ⊢
      split at hx
      · cases hx
      · rename_i hs; rw [ite_eq_right hs]; exact h.1 x b hx
    · obtain ⟨q, hq, hr⟩ := List.mem_flatMap.mp hr
      exact List.mem_flatMap.mpr ⟨q, h.2.1 q hq, hr⟩
  | thread a => exact ⟨h.1, h.2.1, rfl⟩

theorem Do.all_less : ∀ {ds : List Do} {n m m' : Mem}, n.Less m → Do.all m ds = some m' →
    ∃ n', Do.all n ds = some n' ∧ n'.Less m'
  | [], n, m, m', h, hm => by cases hm; exact ⟨n, rfl, h⟩
  | d :: ds, n, m, m', h, hm => by
    simp only [Do.all] at hm ⊢
    split at hm
    · rename_i hf
      rw [ite_eq_left (Do.fits_less h hf)]
      exact Do.all_less (Do.run_less h d) hm
    · cases hm

theorem Region.without_slot (s : Span) (l : List Region) (x : Region) (hx : x.kind = .slot) :
    x ∈ l.flatMap (·.without s) ↔ x ∈ l := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r, hr, h⟩
    unfold Region.without at h
    split at h
    · rcases List.mem_append.mp h with h | h <;> (split at h <;> simp at h; subst h; cases hx)
    · simp only [List.mem_singleton] at h
      exact h ▸ hr
  · intro h
    refine ⟨x, h, ?_⟩
    unfold Region.without
    rw [ite_eq_right (by rw [hx]; decide)]
    exact List.mem_singleton_self x

theorem Do.run_slots (m : Mem) (d : Do) (x : Region) (hx : x.kind = .slot) : x ∈ (d.run m).live ↔ x ∈ m.live := by
  cases d with
  | put => simp only [Do.run, Mem.write_live]
  | copy => simp only [Do.run, Mem.write_live]
  | map a n =>
    simp only [Do.run, List.mem_cons, or_iff_right_iff_imp]
    rintro rfl
    cases hx
  | unmap a n => exact Region.without_slot _ _ _ hx
  | thread => rfl

theorem Do.all_slots : ∀ {ds : List Do} {m m' : Mem}, Do.all m ds = some m' → ∀ x : Region, x.kind = .slot →
    (x ∈ m'.live ↔ x ∈ m.live)
  | [], _, _, h, _, _ => by cases h; rfl
  | d :: ds, m, m', h, x, hx => by
    simp only [Do.all] at h
    split at h
    · exact (Do.all_slots h x hx).trans (Do.run_slots m d x hx)
    · cases h

theorem Region.apart_iff (a b : Region) : a.apart b = true ↔
    a.base ≠ b.base ∧ (a.base.toNat + a.size ≤ b.base.toNat ∨ b.base.toNat + b.size ≤ a.base.toNat) := by
  simp [Region.apart]

theorem Region.without_part {s : Span} {r x : Region} (hr : r.base.toNat + r.size ≤ 2 ^ 64) (h : x ∈ r.without s) :
    r.base.toNat ≤ x.base.toNat ∧ x.base.toNat + x.size ≤ r.base.toNat + r.size ∧ (x = r ∨ 0 < x.size) ∧
      (r.kind = .heap → 0 < x.size) := by
  unfold Region.without at h
  split at h
  · rename_i hk
    rcases List.mem_append.mp h with h | h
    · split at h
      · simp only [List.mem_singleton] at h
        subst h
        simp only
        omega
      · cases h
    · split at h
      · simp only [List.mem_singleton] at h
        subst h
        have := r.base.isLt
        simp only [BitVec.toNat_ofNat]
        omega
      · cases h
  · rename_i hk
    simp only [List.mem_singleton] at h
    subst h
    exact ⟨Nat.le_refl _, Nat.le_refl _, .inl rfl, fun h => absurd h hk⟩

theorem Region.without_apart {s : Span} {a b x y : Region} (ha : a.base.toNat + a.size ≤ 2 ^ 64)
    (hb : b.base.toNat + b.size ≤ 2 ^ 64) (h : a.apart b = true) (hx : x ∈ a.without s) (hy : y ∈ b.without s) :
    x.apart y = true := by
  have ⟨x1, x2, x3, _⟩ := Region.without_part ha hx
  have ⟨y1, y2, y3, _⟩ := Region.without_part hb hy
  rw [Region.apart_iff] at h ⊢
  obtain ⟨hne, hd⟩ := h
  refine ⟨fun he => ?_, by omega⟩
  have hn : a.base.toNat ≠ b.base.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
  have he' : x.base.toNat = y.base.toNat := by rw [he]
  rcases x3 with rfl | x3 <;> rcases y3 with rfl | y3 <;> omega

theorem Region.without_self {s : Span} {r : Region} (hr : r.base.toNat + r.size ≤ 2 ^ 64) (hw : s.lo ≤ s.hi) :
    (r.without s).Pairwise fun a b => a.apart b = true := by
  unfold Region.without
  split
  · dsimp only
    split <;> split <;> simp only [List.nil_append, List.append_nil, List.cons_append, List.pairwise_cons,
      List.Pairwise.nil, List.mem_singleton, List.not_mem_nil, forall_eq, and_true, false_implies, implies_true]
    rename_i h1 h2
    rw [Region.apart_iff]
    have := r.base.isLt
    have ht : (BitVec.ofNat 64 (max r.base.toNat s.hi)).toNat = max r.base.toNat s.hi := by
      rw [BitVec.toNat_ofNat]; omega
    refine ⟨fun he => ?_, ?_⟩
    · have he : r.base.toNat = _ := congrArg BitVec.toNat he
      rw [ht] at he
      omega
    · simp only [ht]; omega
  · simp

theorem Region.without_has {s : Span} {r : Region} {a : Word}
    (h : r.has a 1 = true) (hs : s.has a.toNat = false) : ∃ x ∈ r.without s, x.has a 1 = true := by
  unfold Region.without
  split
  · simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Span.has, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hs
    dsimp only
    by_cases hc : a.toNat < s.lo
    · refine ⟨⟨r.base, min (r.base.toNat + r.size) s.lo - r.base.toNat, .heap⟩, ?_, ?_⟩
      · rw [ite_eq_left (by omega)]
        simp
      · simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq]
        omega
    · have ht : (BitVec.ofNat 64 (max r.base.toNat s.hi)).toNat = max r.base.toNat s.hi := by
        rw [BitVec.toNat_ofNat]; omega
      refine ⟨⟨BitVec.ofNat 64 (max r.base.toNat s.hi), r.base.toNat + r.size - max r.base.toNat s.hi, .heap⟩, ?_, ?_⟩
      · rw [List.mem_append]
        right
        rw [ite_eq_left (by omega)]
        simp
      · simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq, ht]
        omega
  · exact ⟨r, List.mem_singleton_self r, h⟩

theorem write_none (k : Nat) : ∀ (m : Mem) (a : Word), (m.write a (List.replicate k none)).Less m := by
  induction k with
  | zero => exact fun m _ => .refl m
  | succ k ih =>
    intro m a
    refine (ih (m.poke a none) (a + 1)).trans ⟨fun x b hx => ?_, by rw [Mem.poke_live]; exact fun _ h => h, Mem.poke_thread _ _ _⟩
    rw [Mem.poke_byte] at hx
    split at hx
    · cases hx
    · exact hx

theorem write_none_ok {m : Mem} (h : m.Ok) (k : Nat) (a : Word) : (m.write a (List.replicate k none)).Ok := by
  refine ⟨by rw [Mem.write_live]; exact h.apart, by rw [Mem.write_live]; exact h.fits, fun x b hx => ?_⟩
  rw [Mem.write_live]
  exact h.tidy x b ((write_none k m a).1 x b hx)

theorem Do.run_ok {m : Mem} (h : m.Ok) {d : Do} (hf : d.fits m = true) : (d.run m).Ok := by
  cases d with
  | put a bs =>
    simp only [Do.run]
    split
    · rename_i hr; exact Mem.reach_write h hr (by simp [cells])
    · exact write_none_ok h _ _
  | copy a b n =>
    simp only [Do.run]
    split
    · rename_i hr; exact Mem.reach_write h hr (by simp [Mem.cells])
    · exact write_none_ok h _ _
  | map a n =>
    simp only [Do.fits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hf
    refine ⟨List.pairwise_cons.mpr ⟨hf.2, h.apart⟩, fun r hr => ?_, fun x b hx => ?_⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact hf.1.2
      · exact h.fits r hr
    · simp only [Do.run, Mem.byte, Bytes.getElem?_clear] at hx
      split at hx
      · rename_i hs
        refine ⟨_, List.mem_cons_self, ?_⟩
        have hs : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + n := (Span.has_iff _ _).mp hs
        simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq]
        omega
      · obtain ⟨r, hr, hp⟩ := h.tidy x b hx
        exact ⟨r, List.mem_cons_of_mem _ hr, hp⟩
  | unmap a n =>
    refine ⟨?_, fun r hr => ?_, fun x b hx => ?_⟩
    · refine List.pairwise_flatMap.mpr ⟨fun r hr => Region.without_self (h.fits r hr) (by simp [range]), ?_⟩
      exact h.apart.imp_of_mem fun ha hb hab x hx y hy => Region.without_apart (h.fits _ ha) (h.fits _ hb) hab hx hy
    · obtain ⟨q, hq, hr⟩ := List.mem_flatMap.mp hr
      have := Region.without_part (h.fits q hq) hr
      have := h.fits q hq
      omega
    · simp only [Do.run, Mem.byte, Bytes.getElem?_cut] at hx
      split at hx
      · cases hx
      · rename_i hs
        obtain ⟨r, hr, hp⟩ := h.tidy x b hx
        obtain ⟨y, hy, hq⟩ := Region.without_has hp (Bool.eq_false_iff.mpr hs)
        exact ⟨y, List.mem_flatMap.mpr ⟨r, hr, hy⟩, hq⟩
  | thread a => exact ⟨h.apart, h.fits, h.tidy⟩

theorem Do.all_ok : ∀ {ds : List Do} {m m' : Mem}, m.Ok → Do.all m ds = some m' → m'.Ok
  | [], _, _, h, hm => by cases hm; exact h
  | d :: ds, m, m', h, hm => by
    simp only [Do.all] at hm
    split at hm
    · rename_i hf; exact Do.all_ok (Do.run_ok h hf) hm
    · cases hm

end Ir

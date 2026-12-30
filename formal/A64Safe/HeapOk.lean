import A64Safe.HeapVc
import A64Safe.OutEnd

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Heap

open A64 A64Run A64Safe

def Disj (p : BitVec 64) (n : Nat) (q : BitVec 64) (m : Nat) : Prop := ∀ x : BitVec 64, (x - p).toNat < n → ¬ (x - q).toNat < m

def Mapped (M : Mem) (p : BitVec 64) (n : Nat) : Prop := ∀ x : BitVec 64, (x - p).toNat < n → (M x).isSome = true

def readAs (M : Mem) (mw : MemWidth) (a : BitVec 64) : Option (BitVec 64) := readMem { State.empty with mem := M } mw a

def CellP (E1 : Env1) (M : Mem) (a : BitVec 64) (p : Nat × Cell) : Prop :=
  match p.2 with
  | .link u null chain g => ∃ v, dwordAt M (a + BitVec.ofNat 64 p.1) = some v ∧ (∀ j, g = some j → v = E1.g j a) ∧ (null = false → ¬ v = 0#64) ∧ E1.rk v < edge E1 chain a ∧ (¬ v = 0#64 → E1.T u v)
  | .val mw j => readAs M mw (a + BitVec.ofNat 64 p.1) = some (E1.g j a)

def tidyShape (s : Shape) : Bool := decide (0 < s.size ∧ s.size < 2 ^ 64) && (s.cells.all fun p => decide (p.1 + p.2.bytes ≤ s.size)) &&
  s.cells.all fun p => s.cells.all fun q => decide (p = q) || decide (p.1 + p.2.bytes ≤ q.1) || decide (q.1 + q.2.bytes ≤ p.1)

structure Fixed (E1 : Env1) : Prop where
  rank : ∀ t a, E1.T t a → E1.rk a < E1.top
  apart : ∀ t a u b, E1.T t a → E1.T u b → (t = u ∧ a = b) ∨ Disj a (shapeAt E1.S t).size b (shapeAt E1.S u).size
  far : ∀ t a u b, E1.T t a → E1.T u b → ∀ i, Disj (farAt E1 t i a).1 (farAt E1 t i a).2 b (shapeAt E1.S u).size
  buf : ∀ i t a, E1.T t a → Disj (bufAt E1 i).1 (bufAt E1 i).2 a (shapeAt E1.S t).size
  tidy : ∀ t, tidyShape (shapeAt E1.S t) = true
  zero : E1.rk 0#64 = 0
  pos : ∀ t a, E1.T t a → 0 < E1.rk a

structure Good (E1 : Env1) (L A : Nat) (N : Blocks1) (M : Mem) (H : HeapB) : Prop where
  bufs : ∀ i, Mapped M (bufAt E1 i).1 (bufAt E1 i).2
  objs : ∀ t a, E1.T t a → E1.rk a < A → Mapped M a (shapeAt E1.S t).size
  fars : ∀ t a, E1.T t a → E1.rk a < A → ∀ i, ((farOf E1 t i).null = true → ¬ (farAt E1 t i a).1 = 0#64) → Mapped M (farAt E1 t i a).1 (farAt E1 t i a).2
  news : ∀ b n, N b n → Mapped M b n
  off : ∀ b n, N b n → ∀ t a, E1.T t a → E1.rk a < A → Disj b n a (shapeAt E1.S t).size
  cells : ∀ t a, E1.T t a → E1.rk a < L → ∀ p, p ∈ (shapeAt E1.S t).cells → CellP E1 M a p
  le : L ≤ A
  blk : ∀ b n, N b n → ¬ b = 0#64 ∧ ∃ m, m ≤ n ∧ blockOf H b = some m
  two : ∀ b n c m, N b n → N c m → (b = c ∧ n = m) ∨ Disj b n c m
  nbuf : ∀ b n, N b n → ∀ i, Disj b n (bufAt E1 i).1 (bufAt E1 i).2
  nfar : ∀ b n, N b n → ∀ t a, E1.T t a → E1.rk a < A → ∀ i, ((farOf E1 t i).null = true → ¬ (farAt E1 t i a).1 = 0#64) → Disj b n (farAt E1 t i a).1 (farAt E1 t i a).2
  heap : ∀ t a, E1.T t a → E1.rk a < A → (shapeAt E1.S t).heap = true → ∃ m, m ≤ (shapeAt E1.S t).size ∧ blockOf H a = some m

theorem sub_shift (a r : BitVec 64) (i : Nat) : a + BitVec.ofNat 64 i - r = (a - r) + BitVec.ofNat 64 i := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 i)]

theorem in_span {a r : BitVec 64} {k m i : Nat} (h : (a - r).toNat + k ≤ m) (hi : i < k) : (a + BitVec.ofNat 64 i - r).toNat < m := by
  rw [sub_shift, BitVec.toNat_add, BitVec.toNat_ofNat]
  have h2 := Nat.mod_le ((a - r).toNat + i % 2 ^ 64) (2 ^ 64)
  have h3 := Nat.mod_le i (2 ^ 64)
  omega

theorem read_congr {M M' : Mem} {mw : MemWidth} {p : BitVec 64} (h : ∀ j, j < mw.bytes → M (p + BitVec.ofNat 64 j) = M' (p + BitVec.ofNat 64 j)) :
    readAs M mw p = readAs M' mw p := by
  have b0 : M p = M' p := by
    have := h 0 (by cases mw <;> decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
  cases mw with
  | b => simp only [readAs, readMem, State.readU8, b0]
  | h =>
    have b1 : M (p + 1#64) = M' (p + 1#64) := h 1 (by decide)
    simp only [readAs, readMem, State.readU16, b0, b1]
  | w =>
    have b1 : M (p + 1#64) = M' (p + 1#64) := h 1 (by decide)
    have b2 : M (p + 2#64) = M' (p + 2#64) := h 2 (by decide)
    have b3 : M (p + 3#64) = M' (p + 3#64) := h 3 (by decide)
    simp only [readAs, readMem, State.readU32, b0, b1, b2, b3]
  | x =>
    have b1 : M (p + 1#64) = M' (p + 1#64) := h 1 (by decide)
    have b2 : M (p + 2#64) = M' (p + 2#64) := h 2 (by decide)
    have b3 : M (p + 3#64) = M' (p + 3#64) := h 3 (by decide)
    have b4 : M (p + 4#64) = M' (p + 4#64) := h 4 (by decide)
    have b5 : M (p + 5#64) = M' (p + 5#64) := h 5 (by decide)
    have b6 : M (p + 6#64) = M' (p + 6#64) := h 6 (by decide)
    have b7 : M (p + 7#64) = M' (p + 7#64) := h 7 (by decide)
    have e5 : p + 4#64 + 1#64 = p + 5#64 := by rw [BitVec.add_assoc]; rfl
    have e6 : p + 4#64 + 2#64 = p + 6#64 := by rw [BitVec.add_assoc]; rfl
    have e7 : p + 4#64 + 3#64 = p + 7#64 := by rw [BitVec.add_assoc]; rfl
    simp only [readAs, readMem, State.readU64, State.readU32, e5, e6, e7, b0, b1, b2, b3, b4, b5, b6, b7]

theorem read_apart {M : Mem} {mw mw' : MemWidth} {a p v : BitVec 64}
    (h : ∀ i, i < mw.bytes → ∀ j, j < mw'.bytes → a + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j) :
    readAs (wr M a mw.bytes v) mw' p = readAs M mw' p :=
  read_congr fun j hj => wr_out fun i hi => (h i hi j hj).symm

theorem cell_apart {E1 : Env1} {M : Mem} {mw : MemWidth} {a v b : BitVec 64} {p : Nat × Cell}
    (h : ∀ i, i < mw.bytes → ∀ j, j < p.2.bytes → a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 j)
    (hc : CellP E1 M b p) : CellP E1 (wr M a mw.bytes v) b p := by
  obtain ⟨o, c⟩ := p
  cases c with
  | link u null chain g =>
    obtain ⟨x, h1, h2⟩ := hc
    refine ⟨x, ?_, h2⟩
    have := read_apart (M := M) (v := v) (mw' := .x) h
    exact this.trans h1
  | val mw' j => exact (read_apart (M := M) (v := v) h).trans hc

theorem far_use {null : Bool} {v : BitVec 64} {k : Prop} (h : there null v k) : (null = true → ¬ v = 0#64) ∧ k := by
  cases null with
  | true => exact ⟨fun _ => h.1, h.2⟩
  | false => exact ⟨fun h => (nomatch h), h⟩

theorem place_ok {E1 : Env1} {A L : Nat} {N : Blocks1} {ρ : Env} {Z : List (BitVec 64)} {k : Nat} {a : BitVec 64} {M : Mem} {H : HeapB} {nt : Note}
    (hg : Good E1 L A N M H) (h : AtP E1 A N Z ρ k a nt) : ∃ r m, Mapped M r m ∧ (a - r).toNat + k ≤ m := by
  cases nt with
  | buf i => exact ⟨_, _, hg.bufs i, h⟩
  | obj t b c => exact ⟨_, _, hg.objs t _ h.1.1 h.1.2, h.2⟩
  | far t i b => exact ⟨_, _, hg.fars t _ h.1.1 h.1.2 i (far_use h.2).1, (far_use h.2).2⟩
  | new b => obtain ⟨n, h1, h2⟩ := h; exact ⟨_, _, hg.news _ _ h1, h2⟩
  | any t b _ _ _ _ => exact ⟨_, _, hg.objs t _ h.1.1 h.1.2, h.2⟩

theorem at_mapped {E1 : Env1} {A L : Nat} {N : Blocks1} {ρ : Env} {Z : List (BitVec 64)} {k : Nat} {a : BitVec 64} {M : Mem} {H : HeapB} {nt : Note}
    (hg : Good E1 L A N M H) (h : AtP E1 A N Z ρ k a nt) : ∀ i, i < k → (M (a + BitVec.ofNat 64 i)).isSome = true := by
  obtain ⟨r, m, h1, h2⟩ := place_ok hg h
  exact fun i hi => h1 _ (in_span h2 hi)

theorem mapped_wr {M : Mem} {a v p : BitVec 64} {k n : Nat} (h : ∀ i, i < k → (M (a + BitVec.ofNat 64 i)).isSome = true)
    (hm : Mapped M p n) : Mapped (wr M a k v) p n := fun x hx => by
  rw [wr_isSome h]
  exact hm x hx

theorem good_wr {E1 : Env1} {L L' A : Nat} {N : Blocks1} {M : Mem} {H : HeapB} {a v : BitVec 64} {k : Nat} (hg : Good E1 L A N M H)
    (h : ∀ i, i < k → (M (a + BitVec.ofNat 64 i)).isSome = true) (hl : L' ≤ L)
    (hc : ∀ t b, E1.T t b → E1.rk b < L' → ∀ p, p ∈ (shapeAt E1.S t).cells → CellP E1 (wr M a k v) b p) :
    Good E1 L' A N (wr M a k v) H where
  bufs i := mapped_wr h (hg.bufs i)
  objs t b h1 h2 := mapped_wr h (hg.objs t b h1 h2)
  fars t b h1 h2 i h3 := mapped_wr h (hg.fars t b h1 h2 i h3)
  news b n h1 := mapped_wr h (hg.news b n h1)
  off := hg.off
  cells := hc
  le := Nat.le_trans hl hg.le
  blk := hg.blk
  two := hg.two
  nbuf := hg.nbuf
  nfar := hg.nfar
  heap := hg.heap

theorem tidy_cell {s : Shape} (h : tidyShape s = true) {p : Nat × Cell} (hp : p ∈ s.cells) : s.size < 2 ^ 64 ∧ p.1 + p.2.bytes ≤ s.size := by
  unfold tidyShape at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at h
  exact ⟨h.1.1.2, of_decide_eq_true (h.1.2 p hp)⟩

theorem tidy_two {s : Shape} (h : tidyShape s = true) {p q : Nat × Cell} (hp : p ∈ s.cells) (hq : q ∈ s.cells) :
    p = q ∨ p.1 + p.2.bytes ≤ q.1 ∨ q.1 + q.2.bytes ≤ p.1 := by
  unfold tidyShape at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.2 p hp
  rw [List.all_eq_true] at h1
  have h2 := h1 q hq
  rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, or_assoc] at h2
  exact h2

theorem dword_wr (M : Mem) (a v : BitVec 64) : dwordAt (wr M a 8 v) a = some v := by
  refine read64 _ a v fun i hi => ?_
  have h : (a + BitVec.ofNat 64 i - a).toNat = i := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  show (if _ then _ else _) = _
  rw [h, ite_eq_left hi]

theorem cell_in {b : BitVec 64} {o j n m : Nat} (hj : j < n) (h : o + n ≤ m) (hm : m < 2 ^ 64) :
    (b + BitVec.ofNat 64 o + BitVec.ofNat 64 j - b).toNat = o + j := by
  rw [BitVec.add_assoc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show o < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]

theorem cell_disj {E1 : Env1} (hf : Fixed E1) {M : Mem} {mw : MemWidth} {a v r b : BitVec 64} {m t : Nat} (h : (a - r).toNat + mw.bytes ≤ m)
    (hd : Disj r m b (shapeAt E1.S t).size) {p : Nat × Cell} (hp : p ∈ (shapeAt E1.S t).cells) (hc : CellP E1 M b p) :
    CellP E1 (wr M a mw.bytes v) b p := by
  obtain ⟨h1, h2⟩ := tidy_cell (hf.tidy t) hp
  refine cell_apart (fun i hi j hj he => ?_) hc
  have h3 := hd _ (in_span h hi)
  rw [he, cell_in hj h2 h1] at h3
  omega

theorem clear_use {l : List (Nat × Cell)} {d n : Nat} {k : Prop} (h : clearP l d n k) :
    k ∧ ∀ p, p ∈ l → d + n ≤ p.1 ∨ p.1 + p.2.bytes ≤ d := by
  induction l with
  | nil => exact ⟨h, fun p hp => nomatch hp⟩
  | cons c t ih =>
    obtain ⟨o, c⟩ := c
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h3, h4⟩ := ih h2
    refine ⟨h3, fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · exact h1
    · exact h4 p hp

theorem ofNat_lt {i : Nat} (h : i < 2 ^ 64) : (BitVec.ofNat 64 i).toNat = i := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem bytes_le (mw : MemWidth) : mw.bytes ≤ 8 := by cases mw <;> decide

theorem store_ok {E1 : Env1} (hf : Fixed E1) {L A : Nat} {N : Blocks1} {ρ : Env} {Z : List (BitVec 64)} {mw : MemWidth} {a v : BitVec 64} {M : Mem} {H : HeapB} {nt : Note} {how : Keep}
    {k : Nat → Prop} (hg : Good E1 L A N M H) (h : AtP E1 A N Z ρ mw.bytes a nt) (hp : PutP E1 L Z ρ mw a v k nt how) :
    ∃ L', push M mw a v = some (wr M a mw.bytes v) ∧ Good E1 L' A N (wr M a mw.bytes v) H ∧ k L' := by
  have hm := at_mapped hg h
  have hpush : push M mw a v = some (wr M a mw.bytes v) := by
    unfold push
    refine ite_eq_left ?_
    rw [List.all_eq_true]
    exact fun i hi => hm i (List.mem_range.1 hi)
  have other {t : Nat} {b : BitVec 64} (ht : E1.T t b) (hs : (a - b).toNat + mw.bytes ≤ (shapeAt E1.S t).size) {u : Nat} {c : BitVec 64} (hu : E1.T u c)
      (hne : ¬ (t = u ∧ b = c)) {p : Nat × Cell} (hp : p ∈ (shapeAt E1.S u).cells) (hc : CellP E1 M c p) : CellP E1 (wr M a mw.bytes v) c p :=
    cell_disj hf hs ((hf.apart t b u c ht hu).resolve_left hne) hp hc
  cases how with
  | safe =>
    cases nt with
    | any _ _ _ _ _ _ => exact hp.elim
    | buf i => exact ⟨L, hpush, good_wr hg hm (Nat.le_refl _) fun t b h1 h2 p h3 => cell_disj hf h (hf.buf i t b h1) h3 (hg.cells t b h1 h2 p h3), hp⟩
    | far t i e => exact ⟨L, hpush, good_wr hg hm (Nat.le_refl _) fun u b h1 h2 p h3 => cell_disj hf (far_use h.2).2 (hf.far t _ u b h.1.1 h1 i) h3 (hg.cells u b h1 h2 p h3), hp⟩
    | new e =>
      obtain ⟨n, h4, h5⟩ := h
      exact ⟨L, hpush, good_wr hg hm (Nat.le_refl _) fun u b h1 h2 p h3 =>
        cell_disj hf h5 (hg.off _ _ h4 u b h1 (Nat.lt_of_lt_of_le h2 hg.le)) h3 (hg.cells u b h1 h2 p h3), hp⟩
    | obj t e c =>
      obtain ⟨h1, h2⟩ := clear_use hp
      refine ⟨L, hpush, good_wr hg hm (Nat.le_refl _) fun u b h3 h4 p h5 => ?_, h1⟩
      by_cases hb : t = u ∧ refAt E1 Z ρ e = b
      · obtain ⟨rfl, rfl⟩ := hb
        obtain ⟨h6, h7⟩ := tidy_cell (hf.tidy t) h5
        refine cell_apart (fun i hi j hj he => ?_) (hg.cells t _ h3 h4 p h5)
        have h8 := congrArg (fun x => (x - refAt E1 Z ρ e).toNat) he
        simp only [cell_in hj h7 h6] at h8
        rw [sub_shift, BitVec.toNat_add, BitVec.toNat_ofNat] at h8
        have h9 := h.2
        have h10 := h2 p h5
        have h11 := bytes_le mw
        rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)] at h8
        omega
      · exact other h.1.1 h.2 h3 hb h5 (hg.cells u b h3 h4 p h5)
  | drop =>
    cases nt with
    | any _ _ _ _ _ _ => exact hp.elim
    | buf i => exact hp.elim
    | far t i e => exact hp.elim
    | new e => exact hp.elim
    | obj t e c =>
      have hk : k (min L (E1.rk (refAt E1 Z ρ e))) := hp _ (by omega) (by omega) (by omega)
      refine ⟨_, hpush, good_wr hg hm (Nat.min_le_left _ _) fun u b h3 h4 p h5 => ?_, hk⟩
      have h6 : E1.rk b < L := by omega
      refine other h.1.1 h.2 h3 (fun hb => ?_) h5 (hg.cells u b h3 h6 p h5)
      rw [hb.2] at h4
      omega
  | put =>
    cases nt with
    | any _ _ _ _ _ _ => exact hp.elim
    | buf i => exact hp.elim
    | far t i e => exact hp.elim
    | new e => exact hp.elim
    | obj t e c =>
      cases c with
      | none => exact hp.elim
      | some c =>
        unfold PutP at hp
        dsimp only at hp
        split at hp
        · rename_i o u null chain hc
          obtain ⟨ha, hn⟩ := hp
          have hn' : (null = false → ¬ v = 0#64) ∧ (E1.rk v < edge E1 chain (refAt E1 Z ρ e) ∧ (¬ v = 0#64 → E1.T u v)) ∧ k L := by
            cases null with
            | true => exact ⟨fun h => (nomatch h), ⟨hn.1, hn.2.1⟩, hn.2.2⟩
            | false => exact ⟨fun _ => hn.1, ⟨hn.2.1, hn.2.2.1⟩, hn.2.2.2⟩
          refine ⟨L, hpush, good_wr hg hm (Nat.le_refl _) fun w b h3 h4 p h5 => ?_, hn'.2.2⟩
          have h6 : (o, Cell.link u null chain none) ∈ (shapeAt E1.S t).cells := List.mem_of_getElem? hc
          have h7 : MemWidth.bytes .x = 8 := rfl
          by_cases hb : t = w ∧ refAt E1 Z ρ e = b
          · obtain ⟨rfl, rfl⟩ := hb
            rcases tidy_two (hf.tidy t) h6 h5 with rfl | hd
            · refine ⟨v, ?_, fun _ h => (nomatch h), hn'.1, hn'.2.1⟩
              rw [ha]
              exact dword_wr M _ v
            · obtain ⟨h8, h9⟩ := tidy_cell (hf.tidy t) h5
              obtain ⟨_, h10⟩ := tidy_cell (hf.tidy t) h6
              refine cell_apart (fun i hi j hj he => ?_) (hg.cells t _ h3 h4 p h5)
              have h11 := congrArg (fun x => (x - refAt E1 Z ρ e).toNat) he
              rw [ha] at h11
              simp only [cell_in hj h9 h8, cell_in (n := 8) hi h10 h8] at h11
              have h12 : (Cell.link u null chain none).bytes = 8 := rfl
              rw [h12] at hd
              omega
          · exact other h.1.1 h.2 h3 hb h5 (hg.cells w b h3 h4 p h5)
        · exact hp.elim

theorem trapE_and (ρ : Env) (e : E) : ∀ (w : Width) (k : Prop), trapE ρ e w k ↔ trapE ρ e w True ∧ k := by
  induction e with
  | lit n => exact fun w k => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | var a i => exact fun w k => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | bin o a b iha ihb =>
    intro w k
    have hb (x y : BitVec w.bits) (k : Prop) : trapB o x y k ↔ trapB o x y True ∧ k := by
      cases o <;> simp only [trapB, true_and, and_true, and_assoc]
    unfold trapE
    rw [iha w (trapE ρ b w (trapB o (a.ev ρ w) (b.ev ρ w) k)), ihb w (trapB o (a.ev ρ w) (b.ev ρ w) k), hb _ _ k,
      iha w (trapE ρ b w (trapB o (a.ev ρ w) (b.ev ρ w) True)), ihb w (trapB o (a.ev ρ w) (b.ev ρ w) True)]
    simp only [and_assoc]
  | shi o a k ih => exact fun w k => ih w k
  | not a ih => exact fun w k => ih w k
  | low a ih => exact fun w k => ih .w k
  | sx a ih => exact fun w k => ih .w k
  | mulh s a b iha ihb =>
    intro w k
    unfold trapE
    rw [iha .x (trapE ρ b .x k), ihb .x k, iha .x (trapE ρ b .x True)]
    simp only [and_assoc]
  | bit o a ih => exact fun w k => ih w k

theorem trapC_and (ρ : Env) (c : Cnd) : ∀ k : Prop, trapC ρ c k ↔ trapC ρ c True ∧ k := by
  have two (a b : E) (w : Width) (k : Prop) : trapE ρ a w (trapE ρ b w k) ↔ trapE ρ a w (trapE ρ b w True) ∧ k := by
    rw [trapE_and ρ a w (trapE ρ b w k), trapE_and ρ b w k, trapE_and ρ a w (trapE ρ b w True)]
    simp only [and_assoc]
  induction c with
  | tt => exact fun k => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | ff => exact fun k => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cmp o w a b => exact fun k => two a b w k
  | bit w a i => exact fun k => trapE_and ρ a w k
  | carry w a b => exact fun k => two a b w k
  | addOv w a b => exact fun k => two a b w k
  | subOv w a b => exact fun k => two a b w k
  | not c ih => exact ih
  | and a b iha ihb =>
    intro k
    unfold trapC
    rw [iha (trapC ρ b k), ihb k, iha (trapC ρ b True)]
    simp only [and_assoc]
  | or a b iha ihb =>
    intro k
    unfold trapC
    rw [iha (trapC ρ b k), ihb k, iha (trapC ρ b True)]
    simp only [and_assoc]

theorem trapR_and (ρ : Env) (w : Width) (r : Rhs) (k : Prop) : trapR ρ w r k ↔ trapR ρ w r True ∧ k := by
  cases r with
  | val e => exact trapE_and ρ e w k
  | sel c a b =>
    show trapC ρ c (trapE ρ a w (trapE ρ b w k)) ↔ trapC ρ c (trapE ρ a w (trapE ρ b w True)) ∧ k
    rw [trapC_and ρ c (trapE ρ a w (trapE ρ b w k)), trapE_and ρ a w (trapE ρ b w k), trapE_and ρ b w k,
      trapC_and ρ c (trapE ρ a w (trapE ρ b w True)), trapE_and ρ a w (trapE ρ b w True)]
    simp only [and_assoc]

theorem trapL_and (ρ : Env) (l : List (Width × E)) (k : Prop) : trapL ρ l k ↔ trapL ρ l True ∧ k := by
  induction l with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons a t ih =>
    unfold trapL
    rw [trapE_and ρ a.2 a.1 (trapL ρ t k), ih, trapE_and ρ a.2 a.1 (trapL ρ t True)]
    simp only [and_assoc]

theorem trapG_and (ρ : Env) (l : List Given) (k : Prop) : trapG ρ l k ↔ trapG ρ l True ∧ k := by
  induction l with
  | nil => exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  | cons a t ih =>
    cases a with
    | val w e =>
      unfold trapG
      rw [trapE_and ρ e w (trapG ρ t k), ih, trapE_and ρ e w (trapG ρ t True)]
      simp only [and_assoc]
    | own n e =>
      unfold trapG
      rw [trapE_and ρ e .x (trapG ρ t k), ih, trapE_and ρ e .x (trapG ρ t True)]
      simp only [and_assoc]

theorem asked_use {s : Bool} {t : Prop → Prop} {k : Prop} (ht : t k ↔ t True ∧ k) (h : asked s t k) : (s = true → t True) ∧ k := by
  cases s with
  | false => exact ⟨fun h => (nomatch h), h⟩
  | true => exact ⟨fun _ => (ht.1 h).1, (ht.1 h).2⟩

theorem trapEE_and (ρ : Env) (a b : E) (w w' : Width) (k : Prop) : trapE ρ a w (trapE ρ b w' k) ↔ trapE ρ a w (trapE ρ b w' True) ∧ k := by
  rw [trapE_and ρ a w (trapE ρ b w' k), trapE_and ρ b w' k, trapE_and ρ a w (trapE ρ b w' True)]
  simp only [and_assoc]

def calmMove (ρ : Env) : Move → Prop
  | .bind w r => trapR ρ w r True
  | .load _ _ a => trapE ρ a .x True
  | .store _ _ a w v => trapE ρ a .x (trapE ρ v w True)
  | .ask _ _ => True
  | .deal _ _ _ _ as => trapG ρ as True
  | .live _ a => trapE ρ a .x True
  | .fop _ _ as => trapL ρ as True
  | .free => True

def calmMoves : List Move → Now → Prop
  | [], _ => True
  | s :: t, q => calmMove q.ρ s ∧ match s.run q with
    | .ok q' => calmMoves t q'
    | .error _ => True

def calmBody (rw : Width) (C : Calls) : Prog → Nat → Env → Mem → Prop
  | .ret e, _, ρ, _ => trapE ρ e rw True
  | .bind w r k, n, ρ, m => trapR ρ w r True ∧ calmBody rw C k (n + 1) (ρ.set n (Val.mk w (r.ev ρ w))) m
  | .ite c t f, n, ρ, m => trapC ρ c True ∧ if c.ev ρ then calmBody rw C t n ρ m else calmBody rw C f n ρ m
  | .jump _ as, _, ρ, _ => trapL ρ as True
  | .callT w g as k, n, ρ, m => trapL ρ as True ∧ calmBody rw C k (n + 1) (ρ.set n (Val.mk w (C.t w g (argVals ρ as)))) m
  | .callP w g as k, n, ρ, m => match as with
    | (_, a) :: _ => trapE ρ a .x True ∧ match C.p w g (argVals ρ as) with
      | some v => calmBody rw C k (n + 1) (ρ.set n (Val.mk w v)) m
      | none => True
    | [] => True
  | .load w off k, n, ρ, m => match ldW m (off.ev ρ .x) w with
    | some v => calmBody rw C k (n + 1) (ρ.set n (Val.mk w v)) m
    | none => True
  | .store w size off v k, n, ρ, m => match stW size m (off.ev ρ .x) w (v.ev ρ w) with
    | some m' => calmBody rw C k n ρ m'
    | none => True
  | .loadN h off k, n, ρ, m => match ldN m (off.ev ρ .x) h with
    | some v => calmBody rw C k (n + 1) (ρ.set n (Val.mk .w v)) m
    | none => True
  | .storeN h size off v k, n, ρ, m => match stN size m (off.ev ρ .x) h (v.ev ρ .w) with
    | some m' => calmBody rw C k n ρ m'
    | none => True

def Calm (rw : Width) (C : Calls) (bs : List Blk) : Nat → Nat → List Val → Mem → Mem → List Answer → HeapB → Prop
  | 0, _, _, _, _, _, _ => True
  | k + 1, h, as, m, M, ans, H =>
    calmMoves (blockAt bs h).moves ⟨as.length, envOf as, M, ans, m, H⟩ ∧
    match runs (blockAt bs h).moves ⟨as.length, envOf as, M, ans, m, H⟩ with
    | .error _ => True
    | .ok q => calmBody rw (C.on q.M) (blockAt bs h).body q.n q.ρ q.z ∧
      match (blockAt bs h).body.go (rw := rw) (C.on q.M) q.n q.ρ q.z with
      | .ok (.jump h' as' m') => Calm rw C bs k h' as' m' q.M q.ans q.hp
      | _ => True

theorem read_lt {M : Mem} {mw : MemWidth} {a v : BitVec 64} (h : readAs M mw a = some v) : v.toNat < 2 ^ (8 * mw.bytes) := by
  cases mw with
  | b =>
    simp only [readAs, readMem, Option.map_eq_some_iff] at h
    obtain ⟨r, _, rfl⟩ := h
    have := r.isLt
    rw [BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) this
  | h =>
    simp only [readAs, readMem, Option.map_eq_some_iff] at h
    obtain ⟨r, _, rfl⟩ := h
    have := r.isLt
    rw [BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) this
  | w =>
    simp only [readAs, readMem, Option.map_eq_some_iff] at h
    obtain ⟨r, _, rfl⟩ := h
    have := r.isLt
    rw [BitVec.toNat_setWidth]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) this
  | x => exact v.isLt

theorem raw_read {M : Mem} {l : Pull} {a g : BitVec 64} {w : Width} (h : readAs M l.mw a = some g) :
    (l.raw { State.empty with mem := M } a).map (of64 w) = some (wideOf l w g) := by
  obtain ⟨mw, sg, wd⟩ := l
  cases sg with
  | false =>
    have h1 : wideOf ⟨mw, false, wd⟩ w g = of64 w g := by cases mw <;> rfl
    rw [h1]
    show (readMem _ mw a).map _ = _
    unfold readAs at h
    rw [h]
    rfl
  | true =>
    cases mw with
    | x =>
      show (State.readU64 _ a).map _ = _
      have h2 : State.readU64 { State.empty with mem := M } a = some g := h
      rw [h2]
      rfl
    | b =>
      simp only [readAs, readMem, Option.map_eq_some_iff] at h
      obtain ⟨r, h1, rfl⟩ := h
      simp only [Pull.raw, ite_true, readMemSigned, h1, Option.map_some, wideOf]
      congr 4
      simp
    | h =>
      simp only [readAs, readMem, Option.map_eq_some_iff] at h
      obtain ⟨r, h1, rfl⟩ := h
      simp only [Pull.raw, ite_true, readMemSigned, h1, Option.map_some, wideOf]
      congr 4
      simp
    | w =>
      simp only [readAs, readMem, Option.map_eq_some_iff] at h
      obtain ⟨r, h1, rfl⟩ := h
      simp only [Pull.raw, ite_true, readMemSigned, h1, Option.map_some, wideOf]
      congr 4
      simp

theorem any_cell {E1 : Env1} {t u : Nat} {null chain : Bool} {a b : BitVec 64} (cs : List Nat) (h : anyOff E1 t u null chain a b cs) :
    ∃ o g, (o, Cell.link u null chain g) ∈ (shapeAt E1.S t).cells ∧ a = b + BitVec.ofNat 64 o := by
  induction cs with
  | nil => exact h.elim
  | cons c cs ih =>
    unfold anyOff at h
    split at h
    · rename_i o u' null' chain' g hc
      split at h
      · rename_i hd
        obtain ⟨rfl, rfl, rfl⟩ := of_decide_eq_true hd
        rcases h with h | h
        · exact ⟨o, g, List.mem_of_getElem? hc, h⟩
        · exact ih h
      · exact h.elim
    · exact h.elim

theorem got_use {E1 : Env1} {A L : Nat} {N : Blocks1} {ρ : Env} {Z : List (BitVec 64)} {a : BitVec 64} {M : Mem} {H : HeapB} {nt : Note} {l : Pull} {w : Width} {v : BitVec w.bits}
    {k : Prop} (hg : Good E1 L A N M H) (h : AtP E1 A N Z ρ l.mw.bytes a nt) (hv : (l.raw { State.empty with mem := M } a).map (of64 w) = some v)
    (hp : GotP E1 L Z ρ l a v k nt) : k := by
  unfold GotP at hp
  split at hp
  · rename_i t e c
    split at hp
    · rename_i o u null chain g v hc
      split at hp
      · rename_i hx
        obtain ⟨⟨h1, h2⟩, h3⟩ := hp
        obtain ⟨x, h4, h0, h5, h6⟩ := hg.cells t _ h.1.1 h1 _ (List.mem_of_getElem? hc)
        have h7 : readAs M l.mw a = some x := by rw [hx, h2]; exact h4
        have h8 := raw_read (w := .x) h7
        rw [hv] at h8
        have h9 : v = x := by
          rw [Option.some.inj h8]
          unfold wideOf
          rw [hx]
          cases l.sg <;> rfl
        rw [h9] at h3
        have h10 : notNull null x k := by
          cases g with
          | none => exact h3 h6.1 h6.2
          | some j => exact h3 (h0 j rfl) h6.1 h6.2
        cases null with
        | true => exact h10
        | false => exact h10 (h5 rfl)
      · exact hp.elim
    · rename_i o mw j hc
      split at hp
      · rename_i hx
        obtain ⟨⟨h1, h2⟩, h3⟩ := hp
        have h4 := hg.cells t _ h.1.1 h1 _ (List.mem_of_getElem? hc)
        have hx := of_decide_eq_true hx
        have h7 : readAs M l.mw a = some (E1.g j (refAt E1 Z ρ e)) := by rw [hx, h2]; exact h4
        exact h3 (Option.some.inj (hv.symm.trans (raw_read h7))) (hx ▸ read_lt h7)
      · exact hp.elim
    · exact hp.elim
  · rename_i t e u null chain cs
    split at hp
    · rename_i v hx
      obtain ⟨⟨h1, h2⟩, h3⟩ := hp
      obtain ⟨o, g, hc, ha⟩ := any_cell cs h2
      obtain ⟨x, h4, _, h5, h6⟩ := hg.cells t _ h.1.1 h1 _ hc
      have h7 : readAs M l.mw a = some x := by rw [hx, ha]; exact h4
      have h8 := raw_read (w := .x) h7
      rw [hv] at h8
      have h9 : v = x := by
        rw [Option.some.inj h8]
        unfold wideOf
        rw [hx]
        cases l.sg <;> rfl
      rw [h9] at h3
      have h10 : notNull null x k := h3 h6.1 h6.2
      cases null with
      | true => exact h10
      | false => exact h10 (h5 rfl)
    · exact hp.elim
  · exact hp

theorem asked_iff {s : Bool} {t : Prop → Prop} {k : Prop} (ht : t k ↔ t True ∧ k) : asked s t k ↔ (s = true → t True) ∧ k := by
  cases s with
  | false => exact ⟨fun h => ⟨fun h => (nomatch h), h⟩, fun h => h.2⟩
  | true => exact ⟨fun h => ⟨fun _ => (ht.1 h).1, (ht.1 h).2⟩, fun h => ht.2 ⟨h.1 rfl, h.2⟩⟩

theorem good_ask {E1 : Env1} {L A : Nat} {N : Blocks1} {M : Mem} {H : HeapB} (hg : Good E1 L A N M H) (a : Answer) : Good E1 0 A N (a.on M) H := by
  have h (p : BitVec 64) (n : Nat) (hm : Mapped M p n) : Mapped (a.on M) p n := fun x hx => by
    unfold Answer.on
    rw [Option.isSome_map]
    exact hm x hx
  exact ⟨fun i => h _ _ (hg.bufs i), fun t b h1 h2 => h _ _ (hg.objs t b h1 h2), fun t b h1 h2 i h3 => h _ _ (hg.fars t b h1 h2 i h3),
    fun b n h1 => h _ _ (hg.news b n h1), hg.off, fun t b _ h2 => absurd h2 (Nat.not_lt_zero _), Nat.zero_le _, hg.blk, hg.two, hg.nbuf, hg.nfar, hg.heap⟩

end A64Safe.Heap

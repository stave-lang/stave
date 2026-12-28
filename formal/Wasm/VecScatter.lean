import Wasm.VecMasked

set_option autoImplicit false

namespace Wasm.VecIr

open Ir (TrapKind)

structure Keeps (T : Nat → Prop) (ls ls' : List Value) : Prop where
  size : ls'.length = ls.length
  same : ∀ i, ¬ T i → ls'[i]? = ls[i]?

theorem Keeps.refl (T : Nat → Prop) (ls : List Value) : Keeps T ls ls := ⟨rfl, fun _ _ => rfl⟩

theorem Keeps.set {T : Nat → Prop} {ls ls' : List Value} (h : Keeps T ls ls') {i : Nat} (hi : T i) (v : Value) : Keeps T ls (ls'.set i v) :=
  ⟨by rw [List.length_set]; exact h.size, fun j hj => by rw [List.getElem?_set_ne (fun e : i = j => hj (e ▸ hi))]; exact h.same j hj⟩

theorem Keeps.trans {T : Nat → Prop} {a b c : List Value} (h : Keeps T a b) (k : Keeps T b c) : Keeps T a c :=
  ⟨k.size.trans h.size, fun i hi => (k.same i hi).trans (h.same i hi)⟩

theorem Keeps.get {T : Nat → Prop} {ls ls' : List Value} (h : Keeps T ls ls') {i : Nat} (hi : ¬ T i) {v : Value} (e : ls[i]? = some v) : ls'[i]? = some v := (h.same i hi).trans e

def scattered (b : Nat) (ad : Nat → Option Nat) (f : Nat → Nat) (m : Memory) : Nat → Memory
  | 0 => m
  | k + 1 => match ad k with
    | some a => (scattered b ad f m k).put a (Ir.bytes b (f k))
    | none => scattered b ad f m k

theorem scattered_size (b : Nat) (ad : Nat → Option Nat) (f : Nat → Nat) (m : Memory) : ∀ k, (scattered b ad f m k).size = m.size
  | 0 => rfl
  | k + 1 => by
    rw [scattered]
    split
    · rw [Memory.put_size]; exact scattered_size b ad f m k
    · exact scattered_size b ad f m k

theorem scattered_apart {b : Nat} {ad : Nat → Option Nat} {f : Nat → Nat} {m : Memory} {p w : Nat} : ∀ k, (∀ i a, i < k → ad i = some a → p + w ≤ a ∨ a + b ≤ p) →
    (scattered b ad f m k).slice p w = m.slice p w
  | 0, _ => rfl
  | k + 1, h => by
    rw [scattered]
    have ih := scattered_apart (f := f) (m := m) k fun i a hi => h i a (by omega)
    split
    · rename_i a ha
      rw [Memory.slice_put_out (by rw [bytes_len]; exact h k a (by omega) ha)]; exact ih
    · exact ih

theorem scattered_congr {b : Nat} {ad ad' : Nat → Option Nat} {f f' : Nat → Nat} {m : Memory} : ∀ k, (∀ i, i < k → ad i = ad' i ∧ ((ad i).isSome → f i = f' i)) →
    scattered b ad f m k = scattered b ad' f' m k
  | 0, _ => rfl
  | k + 1, h => by
    have ih := scattered_congr (b := b) (m := m) k fun i hi => h i (by omega)
    obtain ⟨h1, h2⟩ := h k (by omega)
    rw [scattered, scattered, ih, ← h1]
    cases ha : ad k with
    | none => rfl
    | some a => rw [h2 (by rw [ha]; rfl)]

theorem scattered_row {b n : Nat} (hb : 0 < b) {q : Nat} {p : Nat → Bool} {f g : Nat → Nat} {m m1 : Memory} (h : m.Wrote m1 q (row n b g)) : ∀ k, k ≤ n →
    m.Wrote (scattered b (fun i => if p i then some (q + i * b) else none) f m1 k) q (row n b fun i => if i < k ∧ p i = true then f i else g i)
  | 0, _ => by
    have e : (fun i => if i < 0 ∧ p i = true then f i else g i) = g := by funext i; rw [ite_eq_right (fun h => absurd h.1 (Nat.not_lt_zero _))]
    rw [e]; exact h
  | k + 1, hk => by
    have ih := scattered_row hb (p := p) (f := f) h k (by omega)
    rw [scattered]
    cases hp : p k with
    | false =>
      have e : (fun i => if i < k + 1 ∧ p i = true then f i else g i) = fun i => if i < k ∧ p i = true then f i else g i := by
        funext i
        by_cases hi : i = k
        · subst hi; rw [ite_eq_right (fun h => by rw [hp] at h; cases h.2), ite_eq_right (fun h => absurd h.1 (Nat.lt_irrefl _))]
        · have : (i < k + 1 ∧ p i = true) ↔ (i < k ∧ p i = true) := ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
          simp only [this]
      rw [e]; exact ih
    | true =>
      have e : (fun i => if i < k + 1 ∧ p i = true then f i else g i) = fun i => if i = k then f k else if i < k ∧ p i = true then f i else g i := by
        funext i
        by_cases hi : i = k
        · subst hi; rw [ite_eq_left ⟨Nat.lt_succ_self _, hp⟩, ite_eq_left rfl]
        · have : (i < k + 1 ∧ p i = true) ↔ (i < k ∧ p i = true) := ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨by omega, h.2⟩⟩
          simp only [this, ite_eq_right hi]
      rw [e]; exact ih.set hb (by omega) (f k)

def number (m : Memory) (a b : Nat) : Nat := Ir.nat (m.slice a b)

theorem number_cell (m : Memory) (a : Nat) {n b j : Nat} (hj : j < n) : number m (a + j * b) b = cell b (m.slice a (n * b)) j := by
  have hj1 : j * b + b ≤ n * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  unfold number cell
  rw [Memory.slice_part _ _ hj1]

section

variable {most n : Nat} {ls st : List Value} {m : Memory} {long : Bool} {p : Nat → Bool}

def putCode (d t : Nat) (so : StoreOp) (ar b j : Nat) : List Instr := [.localSet t, .localGet d, .localGet t, .store so ⟨ar, j * b⟩]

theorem put_line {lo : LoadOp} {so : StoreOp} {b : Nat} (hc : Copies lo so b) {r d t al ar o j : Nat} {x y : BitVec 32} (hr : ls[r]? = some (.i32 x)) (hd : ls[d]? = some (.i32 y))
    (ht : t < ls.length) (hdt : t ≠ d) (h1 : x.toNat + o * b + b ≤ m.size) (h2 : y.toNat + j * b + b ≤ m.size) :
    ∃ v, line most (laneIn r lo al b o ++ putCode d t so ar b j) ⟨ls, st, m⟩ = some ⟨ls.set t v, st, m.put (y.toNat + j * b) (Ir.bytes b (number m (x.toNat + o * b) b))⟩ := by
  have hz : number m (x.toNat + o * b) b < 256 ^ b := by
    have := cell_lt (b := b) (i := 0) (bs := m.slice (x.toNat + o * b) b)
    unfold cell at this
    rwa [Nat.zero_mul, List.drop_zero, List.take_of_length_le (by rw [Memory.slice_len]; exact Nat.le_refl _)] at this
  obtain ⟨z', e1, e2⟩ := hc.same _ hz
  have hload : m.load (x.toNat + o * b) b = some (number m (x.toNat + o * b) b) := by unfold Memory.load number; rw [ite_eq_left h1]
  have hst : m.store (y.toNat + j * b) so.bytes z' = some (m.put (y.toNat + j * b) (Ir.bytes b (number m (x.toNat + o * b) b))) := by
    rw [hc.store]; unfold Memory.store
    rw [ite_eq_left h2, Memory.put_congr e2]
  refine ⟨lo.value (number m (x.toNat + o * b) b), ?_⟩
  unfold laneIn putCode
  rw [List.cons_append, List.cons_append, List.nil_append, line_cons (line_get (c := ⟨ls, st, m⟩) hr), line_cons (line_load (by rw [hc.load]; exact hload)), line_cons (line_set ht),
    line_cons (line_get (c := ⟨_, st, _⟩) (by rw [List.getElem?_set_ne hdt]; exact hd)),
    line_cons (line_get (c := ⟨_, .i32 y :: st, _⟩) (v := lo.value (number m (x.toNat + o * b) b)) (by rw [List.getElem?_set_self ht]))]
  exact line_store e1 hst

def testCode (bits : Nat) (long : Bool) (j : Nat) : List Instr :=
  if long then [.localGet bits, .i64Const (1 <<< j), .intBin .i64 .and, .i64Const 0, .intRel .i64 .ne] else [.localGet bits, .i32Const (1 <<< j), .intBin .i32 .and]

theorem bit_test {u : Nat} (x : BitVec u) {j : Nat} (hj : j < u) : x &&& ((1 : BitVec u) <<< j) = 0 ↔ x.getLsbD j = false := by
  have h1 : ∀ i, i < u → (x &&& ((1 : BitVec u) <<< j)).getLsbD i = (x.getLsbD i && decide (i = j)) := by
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
    congr 1
    rw [show (1 : BitVec u) = 1#u from rfl, BitVec.getLsbD_one]
    by_cases h : i = j
    · subst h; simp [hi]; omega
    · simp [h]; omega
  constructor
  · intro h
    have := h1 j hj
    rw [h] at this
    simpa using this.symm
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [h1 i hi]
    by_cases e : i = j
    · subst e; rw [h]; simp
    · simp [e]

theorem test_line {bits : Nat} (hb : ls[bits]? = some (packed long p n)) (hn : n ≤ if long then 64 else 32) {j : Nat} (hj : j < n) :
    ∃ v : BitVec 32, (v = 0 ↔ p j = false) ∧ line most (testCode bits long j) ⟨ls, st, m⟩ = some ⟨ls, .i32 v :: st, m⟩ := by
  have key : ∀ u, n ≤ u → ((gather p u n &&& ((1 : BitVec u) <<< j)) = 0 ↔ p j = false) := fun u hu => by
    rw [bit_test _ (by omega), gather_bit p u j n hu, decide_eq_true hj, Bool.true_and]
  cases long
  · refine ⟨_, key 32 hn, ?_⟩
    show line most [.localGet bits, .i32Const (1 <<< j), .intBin .i32 .and] _ = _
    rw [line_cons (line_get (c := ⟨ls, st, m⟩) hb)]; rfl
  · refine ⟨if (gather p 64 n &&& ((1 : BitVec 64) <<< j)) = 0 then 0 else 1, ?_, ?_⟩
    · rw [← key 64 hn]
      by_cases h : (gather p 64 n &&& ((1 : BitVec 64) <<< j)) = 0
      · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => rfl⟩
      · rw [ite_eq_right h]; exact ⟨fun k => absurd k (by decide), fun k => absurd k h⟩
    · show line most [.localGet bits, .i64Const (1 <<< j), .intBin .i64 .and, .i64Const 0, .intRel .i64 .ne] _ = _
      rw [line_cons (line_get (c := ⟨ls, st, m⟩) hb)]
      show some (Cfg.mk ls (bool ((gather p 64 n &&& ((1 : BitVec 64) <<< j)) != 0) :: st) m) = _
      by_cases h : (gather p 64 n &&& ((1 : BitVec 64) <<< j)) = 0
      · rw [ite_eq_left h, h]; rfl
      · rw [ite_eq_right h, show ((gather p 64 n &&& ((1 : BitVec 64) <<< j)) != 0) = true by simpa using h]; rfl

def someLane (bits : Nat) (long : Bool) (r d : Nat) (t : Nat → Nat) (lo : LoadOp) (so : StoreOp) (al ar b j : Nat) : List Part :=
  [.do_ (testCode bits long j), .when_ (laneIn r lo al b j ++ putCode d (t j) so ar b j)]

def someTree (bits : Nat) (long : Bool) (r d : Nat) (t : Nat → Nat) (lo : LoadOp) (so : StoreOp) (al ar b n : Nat) : List Tree :=
  [.flat_ [.do_ (busyCode bits long)], .within ((List.range n).flatMap (someLane bits long r d t lo so al ar b))]

theorem closed_some (bits : Nat) (long : Bool) (r d : Nat) (t : Nat → Nat) (lo : LoadOp) (so : StoreOp) (al ar b n : Nat) :
    ((List.range n).flatMap (someLane bits long r d t lo so al ar b)).all Part.closed = true := by
  rw [List.all_flatMap, List.all_eq_true]
  intro j _
  cases long <;> rfl

theorem some_walk {lo : LoadOp} {so : StoreOp} {b : Nat} (hc : Copies lo so b) {T : Nat → Prop} {bits r d : Nat} {t : Nat → Nat} {al ar : Nat} {x y : BitVec 32}
    (hT : ∀ j, j < n → T (t j) ∧ t j < ls.length) (h1 : ¬ T bits) (h2 : ¬ T r) (h3 : ¬ T d) (hn : n ≤ if long then 64 else 32)
    (hb : ls[bits]? = some (packed long p n)) (hr : ls[r]? = some (.i32 x)) (hd : ls[d]? = some (.i32 y))
    (hx : ∀ j, j < n → p j = true → x.toNat + j * b + b ≤ m.size) (hy : ∀ j, j < n → p j = true → y.toNat + j * b + b ≤ m.size)
    (hap : ∀ j k, j < n → k < n → p j = true → p k = true → x.toNat + j * b + b ≤ y.toNat + k * b ∨ y.toNat + k * b + b ≤ x.toNat + j * b) :
    ∃ ls', Keeps T ls ls' ∧ goTrees most (someTree bits long r d t lo so al ar b n) ⟨ls, st, m⟩ =
      some ⟨ls', st, scattered b (fun j => if p j then some (y.toNat + j * b) else none) (fun j => number m (x.toNat + j * b) b) m n⟩ := by
  let ad : Nat → Option Nat := fun j => if p j then some (y.toNat + j * b) else none
  let f : Nat → Nat := fun j => number m (x.toNat + j * b) b
  let I := fun (j : Nat) (l : List Value) (m' : Memory) => Keeps T ls l ∧ m' = scattered b ad f m j
  obtain ⟨v, hv, e⟩ := busy_line (most := most) (st := st) (m := m) hb hn
  have start : ∀ ts, goTrees most (.flat_ [.do_ (busyCode bits long)] :: ts) ⟨ls, st, m⟩ = goTrees most ts ⟨ls, .i32 v :: st, m⟩ := fun ts => walk_flat (by rw [run_one]; exact e) ts
  by_cases h0 : v = 0
  · refine ⟨ls, Keeps.refl _ _, ?_⟩
    have none_ : ∀ k, k ≤ n → scattered b ad f m k = m := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        rw [scattered]
        have : ad k = none := by show (if p k then _ else none) = _; rw [hv.mp h0 k (by omega)]; rfl
        rw [this]; exact ih (by omega)
    unfold someTree
    rw [start, h0, walk_out (closed_some ..), none_ n (Nat.le_refl n)]; rfl
  · obtain ⟨ls', m', ⟨k1, k2⟩, k3⟩ := loop_run (most := most) (st := st) (n := n) (I := I) (code := someLane bits long r d t lo so al ar b) (fun j hj l m1 hi => by
      obtain ⟨hk, rfl⟩ := hi
      obtain ⟨u, hu, e1⟩ := test_line (most := most) (st := st) (m := scattered b ad f m j) (hk.get h1 hb) hn hj
      have ha : (laneIn r lo al b j ++ putCode d (t j) so ar b j).all Instr.open_ = true := rfl
      unfold someLane
      cases hp : p j with
      | false =>
        have : ad j = none := by show (if p j then _ else none) = _; rw [hp]; rfl
        refine ⟨l, _, ⟨hk, rfl⟩, ?_⟩
        rw [run_do e1, hu.mpr hp, scattered, this]
        refine (run_cons (c' := ⟨l, st, scattered b ad f m j⟩) ?_).trans rfl
        show (if (laneIn r lo al b j ++ putCode d (t j) so ar b j).all Instr.open_ then _ else none) = _
        rw [ite_eq_left ha]; rfl
      | true =>
        have hu' : u ≠ 0 := fun h => by have := hu.mp h; rw [hp] at this; cases this
        have : ad j = some (y.toNat + j * b) := by show (if p j then _ else none) = _; rw [hp]; rfl
        have hsz := scattered_size b ad f m j
        obtain ⟨z, e2⟩ := put_line (most := most) (st := st) (m := scattered b ad f m j) (al := al) (ar := ar) (o := j) (j := j) (t := t j) hc (hk.get h2 hr) (hk.get h3 hd)
          (by rw [hk.size]; exact (hT j hj).2) (fun h => h3 (h ▸ (hT j hj).1)) (by rw [hsz]; exact hx j hj hp) (by rw [hsz]; exact hy j hj hp)
        refine ⟨l.set (t j) z, _, ⟨hk.set (hT j hj).1 z, rfl⟩, ?_⟩
        rw [run_do e1, scattered, this]
        have same : number (scattered b ad f m j) (x.toNat + j * b) b = f j := by
          show Ir.nat _ = Ir.nat _
          rw [scattered_apart j]
          intro i a hi hai
          cases hpi : p i with
          | false => have : ad i = none := by show (if p i then _ else none) = _; rw [hpi]; rfl
                     rw [this] at hai; cases hai
          | true =>
            have : ad i = some (y.toNat + i * b) := by show (if p i then _ else none) = _; rw [hpi]; rfl
            rw [this] at hai; cases hai
            exact hap j i hj (by omega) hp hpi
        rw [same] at e2
        refine (run_cons (c' := ⟨l.set (t j) z, st, _⟩) ?_).trans rfl
        show (if (laneIn r lo al b j ++ putCode d (t j) so ar b j).all Instr.open_ then (if u ≠ 0 then _ else _) else none) = _
        rw [ite_eq_left ha, ite_eq_left hu']; exact e2) n (Nat.le_refl n) ls m ⟨Keeps.refl _ _, rfl⟩
    refine ⟨ls', k1, ?_⟩
    unfold someTree
    rw [start, walk_in (closed_some ..) h0, k3, k2]; rfl

end

end Wasm.VecIr

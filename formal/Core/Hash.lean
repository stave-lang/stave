import Core.Update

namespace Core.Hash

inductive Fault where
  | undefined
  | endless
deriving DecidableEq, Repr

structure Tab (K V : Type) where
  own : Bool
  mask : Nat
  hash : Nat → Nat
  entry : Nat → Option (K × V)
  len : Nat

variable {K V : Type}

abbrev Tab.size (t : Tab K V) : Nat := t.mask + 1

def Tab.capacity (t : Tab K V) : Nat := t.mask - t.mask / 4

def Tab.mark (t : Tab K V) (i h : Nat) : Except Fault (Tab K V) :=
  if t.own = true ∧ i ≤ t.mask then .ok { t with hash := set t.hash i h } else .error .undefined

def Tab.put (t : Tab K V) (i : Nat) (e : K × V) : Except Fault (Tab K V) :=
  if t.own = true ∧ i ≤ t.mask ∧ (t.hash i = 0 ∨ t.entry i = none) then .ok { t with entry := set t.entry i (some e) }
  else .error .undefined

def Tab.take (t : Tab K V) (i : Nat) : Except Fault ((K × V) × Tab K V) :=
  if t.own = true ∧ i ≤ t.mask then match t.entry i with
    | some e => .ok (e, { t with entry := set t.entry i none })
    | none => .error .undefined
  else .error .undefined

def Tab.trade (t : Tab K V) (i : Nat) (v : V) : Except Fault (V × Tab K V) :=
  if t.own = true ∧ i ≤ t.mask then match t.entry i with
    | some e => .ok (e.2, { t with entry := set t.entry i (some (e.1, v)) })
    | none => .error .undefined
  else .error .undefined

def probe (t : Tab K V) (h : Nat) (is : Nat → K → Bool) : Nat → Nat → Except Fault (Bool × Nat)
  | 0, _ => .error .endless
  | f + 1, n =>
    if t.hash (n % t.size) = 0 then .ok (false, n % t.size)
    else if t.hash (n % t.size) = h then match t.entry (n % t.size) with
      | none => .error .undefined
      | some e => if is n e.1 then .ok (true, n % t.size) else probe t h is f (n + 1)
    else probe t h is f (n + 1)

def seek (t : Tab K V) : Nat → Nat → Except Fault Nat
  | 0, _ => .error .endless
  | f + 1, n => if t.hash (n % t.size) = 0 then .ok (n % t.size) else seek t f (n + 1)

def dist (N a b : Nat) : Nat := (b + (N - a % N)) % N

def close : Nat → Tab K V → Nat → Nat → Except Fault (Tab K V)
  | 0, _, _, _ => .error .endless
  | f + 1, t, hole, n =>
    if t.hash (n % t.size) = 0 then .ok t
    else if dist t.size (t.hash (n % t.size)) hole < dist t.size (t.hash (n % t.size)) n then do
      let (e, u) ← t.take (n % t.size)
      let u ← u.put hole e
      let u ← u.mark hole (t.hash (n % t.size))
      let u ← u.mark (n % t.size) 0
      close f u (n % t.size) (n + 1)
    else close f t hole (n + 1)

def store (t : Tab K V) (i h : Nat) (e : K × V) : Except Fault (Tab K V) := do
  let t ← t.put i e
  let t ← t.mark i h
  return { t with len := t.len + 1 }

def fresh (cap : Nat) : Tab K V := ⟨true, cap - 1, fun _ => 0, fun _ => none, 0⟩

def refill : Nat → Tab K V → Tab K V → Except Fault (Tab K V × Tab K V)
  | 0, o, s => .ok (o, s)
  | i + 1, o, s => do
    let (o, s) ← refill i o s
    if o.hash i = 0 then return (o, s) else do
      let p ← seek s s.size (o.hash i)
      let (e, o) ← o.take i
      let s ← store s p (o.hash i) e
      return (o, s)

def rehash (t : Tab K V) (cap : Nat) : Except Fault (Tab K V × Tab K V) :=
  if t.mask = 0 then .ok (t, { fresh cap with len := t.len }) else do
    let (o, s) ← refill t.size t (fresh cap)
    return (o, { s with len := t.len })

def maxLoad (c : Nat) : Nat := c - c / 4

def grown (need : Nat) : Nat → Nat → Nat
  | 0, c => c
  | f + 1, c => if maxLoad c < need then grown need f (2 * c) else c

def Tab.next (t : Tab K V) (need : Nat) : Nat := grown need need (if t.mask = 0 then 8 else t.size)

def reserve (t : Tab K V) (extra : Nat) (room : Bool) : Except Fault (Bool × Tab K V) :=
  if t.len + extra ≤ t.capacity then .ok (true, t)
  else if room = true then do
    let (_, s) ← rehash t (t.next (t.len + extra))
    return (true, s)
  else .ok (false, t)

def insert (t : Tab K V) (k : K) (v : V) (h : Nat) (is : Nat → K → Bool) (room : Bool) : Except Fault (Option (Option V) × Tab K V) := do
  let (found, i) ← probe t h is t.size h
  if found = true then
    let (old, t) ← t.trade i v
    return (some (some old), t)
  else if t.capacity ≤ t.len then
    let (ok, t) ← reserve t 1 room
    if ok = true then
      let i ← seek t t.size h
      let t ← store t i h (k, v)
      return (some none, t)
    else return (none, t)
  else
    let t ← store t i h (k, v)
    return (some none, t)

def get (t : Tab K V) (h : Nat) (is : Nat → K → Bool) : Except Fault (Option V) :=
  if t.len = 0 then .ok none else do
    let (found, i) ← probe t h is t.size h
    if found = true then match t.entry i with
      | some e => return some e.2
      | none => .error .undefined
    else return none

def remove (t : Tab K V) (h : Nat) (is : Nat → K → Bool) : Except Fault (Option (K × V) × Tab K V) :=
  if t.len = 0 then .ok (none, t) else do
    let (found, i) ← probe t h is t.size h
    if found = true then
      let (e, t) ← t.take i
      let t ← t.mark i 0
      let t ← close t.size { t with len := t.len - 1 } i (i + 1)
      return (some e, t)
    else return (none, t)

def sweep : Nat → Tab K V → Except Fault (List (K × V) × Tab K V)
  | 0, t => .ok ([], t)
  | i + 1, t => do
    let (out, t) ← sweep i t
    if t.hash i = 0 then return (out, t) else do
      let t ← t.mark i 0
      let (e, t) ← t.take i
      return (out ++ [e], t)

def clear (t : Tab K V) : Except Fault (List (K × V) × Tab K V) :=
  if t.len = 0 then .ok ([], t) else do
    let (out, t) ← sweep t.size t
    return (out, { t with len := 0 })

def empty : Tab K V := ⟨false, 0, fun _ => 0, fun _ => none, 0⟩

theorem wrap {N a d : Nat} (ha : a < N) (hd : d ≤ N) : (a + d) % N = if a + d < N then a + d else a + d - N := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem step_cancel {N a d e : Nat} (hd : d < N) (he : e < N) (h : (a + d) % N = (a + e) % N) : d = e := by
  rw [← Nat.mod_add_mod a N d, ← Nat.mod_add_mod a N e] at h
  have ha := Nat.mod_lt a (show 0 < N by omega)
  rw [wrap ha (by omega), wrap ha (by omega)] at h
  split at h <;> split at h <;> omega

theorem dist_lt {N : Nat} (hN : 0 < N) (a b : Nat) : dist N a b < N := Nat.mod_lt _ hN

theorem dist_to {N : Nat} (hN : 0 < N) (a b : Nat) : (a + dist N a b) % N = b % N := by
  unfold dist
  rw [Nat.add_mod_mod, ← Nat.mod_add_mod a N]
  have := Nat.mod_lt a hN
  rw [show a % N + (b + (N - a % N)) = b + N by omega, Nat.add_mod_right]

theorem dist_is {N a b d : Nat} (hd : d < N) (h : (a + d) % N = b % N) : dist N a b = d :=
  step_cancel (dist_lt (by omega) a b) hd ((dist_to (by omega) a b).trans h.symm)

theorem walk_to {N j : Nat} (hj : j < N) (n : Nat) : ∃ r, r < N ∧ (n + r) % N = j :=
  ⟨dist N n j, dist_lt (by omega) n j, by rw [dist_to (by omega), Nat.mod_eq_of_lt hj]⟩

theorem slot_is_mod (x : BitVec 64) {b : Nat} (hb : b ≤ 64) : (x &&& BitVec.ofNat 64 (2 ^ b - 1)).toNat = x.toNat % 2 ^ b := by
  have h1 := Nat.pow_le_pow_right (show 0 < 2 by decide) hb
  have h2 := Nat.two_pow_pos b
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := 2 ^ b - 1) (by omega), Nat.and_two_pow_sub_one_eq_mod]

theorem next_slot_is_mod (x : BitVec 64) {b : Nat} (hb : b ≤ 64) : ((x + 1) &&& BitVec.ofNat 64 (2 ^ b - 1)).toNat = (x.toNat + 1) % 2 ^ b := by
  rw [slot_is_mod _ hb, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hb)]
  rfl

theorem gap_is_dist (a i : BitVec 64) {b : Nat} (hb : b ≤ 64) :
    ((a - i) &&& BitVec.ofNat 64 (2 ^ b - 1)).toNat = dist (2 ^ b) i.toNat a.toNat := by
  rw [slot_is_mod _ hb, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hb)]
  have hp := Nat.two_pow_pos b
  symm
  refine dist_is (Nat.mod_lt _ hp) ?_
  have hi := i.isLt
  rw [Nat.add_mod_mod, show i.toNat + (2 ^ 64 - i.toNat + a.toNat) = a.toNat + 2 ^ 64 by omega]
  obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 hb
  rw [hc, Nat.add_mul_mod_self_left]

def cnt (H : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cnt H n + if H n = 0 then 0 else 1

theorem cnt_same {H H' : Nat → Nat} : ∀ {n : Nat}, (∀ i, i < n → (H i = 0 ↔ H' i = 0)) → cnt H n = cnt H' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [cnt, cnt_same (n := n) (fun i hi => h i (by omega)), h n (by omega)]

theorem cnt_set {H : Nat → Nat} {i : Nat} (x : Nat) : ∀ {n : Nat}, i < n →
    cnt (set H i x) n + (if H i = 0 then 0 else 1) = cnt H n + if x = 0 then 0 else 1
  | n + 1, h => by
    simp only [cnt]
    by_cases hn : i = n
    · subst hn
      rw [set_same, cnt_same (H := set H i x) (H' := H) (fun j hj => by rw [set_other _ (by omega)])]
      omega
    · have := cnt_set (H := H) x (n := n) (i := i) (by omega)
      rw [set_other (f := H) x (show n ≠ i by omega)]
      omega

theorem cnt_free {H : Nat → Nat} : ∀ {n : Nat}, cnt H n < n → ∃ i, i < n ∧ H i = 0
  | n + 1, h => by
    simp only [cnt] at h
    by_cases hn : H n = 0
    · exact ⟨n, by omega, hn⟩
    · simp only [hn, ite_false] at h
      obtain ⟨i, h1, h2⟩ := cnt_free (H := H) (n := n) (by omega)
      exact ⟨i, by omega, h2⟩

theorem cnt_zero {H : Nat → Nat} : ∀ {n : Nat}, (cnt H n = 0 ↔ ∀ i, i < n → H i = 0)
  | 0 => by simp [cnt]
  | n + 1 => by
    simp only [cnt]
    constructor
    · intro h i hi
      by_cases hn : H n = 0
      · by_cases e : i = n
        · exact e ▸ hn
        · exact (cnt_zero (H := H) (n := n)).mp (by simp only [hn, ite_true] at h; omega) i (by omega)
      · simp only [hn, ite_false] at h; omega
    · intro h
      rw [(cnt_zero (H := H) (n := n)).mpr fun i hi => h i (by omega), h n (by omega)]; rfl

def Reach (N : Nat) (H : Nat → Nat) (h i : Nat) : Prop := ∃ d, d < N ∧ (h + d) % N = i ∧ ∀ c, c < d → H ((h + c) % N) ≠ 0

structure Sound (t : Tab K V) : Prop where
  full : ∀ i, i ≤ t.mask → t.hash i ≠ 0 → ∃ e, t.entry i = some e
  free : ∃ i, i ≤ t.mask ∧ t.hash i = 0

structure Good (t : Tab K V) : Prop where
  shape : (t.own = false ∧ t.mask = 0) ∨ (t.own = true ∧ ∃ b, 3 ≤ b ∧ t.mask + 1 = 2 ^ b)
  full : ∀ i, i ≤ t.mask → t.hash i ≠ 0 → ∃ e, t.entry i = some e
  path : ∀ i, i ≤ t.mask → t.hash i ≠ 0 → Reach t.size t.hash (t.hash i) i
  count : cnt t.hash t.size = t.len
  room : t.len ≤ t.capacity

structure Loose (t : Tab K V) : Prop where
  shape : (t.own = false ∧ t.mask = 0) ∨ (t.own = true ∧ ∃ b, 3 ≤ b ∧ t.mask + 1 = 2 ^ b)
  full : ∀ i, i ≤ t.mask → t.hash i ≠ 0 → ∃ e, t.entry i = some e
  count : cnt t.hash t.size ≤ t.len
  room : t.len ≤ t.capacity

def Exact (t : Tab K V) : Prop := ∀ i, i ≤ t.mask → t.hash i = 0 → t.entry i = none

theorem Good.loose {t : Tab K V} (g : Good t) : Loose t := ⟨g.shape, g.full, Nat.le_of_eq g.count, g.room⟩

theorem Loose.sound {t : Tab K V} (g : Loose t) : Sound t := by
  refine ⟨g.full, ?_⟩
  have h1 := g.count
  have h2 := g.room
  unfold Tab.capacity at h2
  obtain ⟨i, h3, h4⟩ := cnt_free (H := t.hash) (n := t.size) (by show _ < t.mask + 1; omega)
  exact ⟨i, Nat.le_of_lt_succ h3, h4⟩

theorem Good.sound {t : Tab K V} (g : Good t) : Sound t := g.loose.sound

theorem Loose.none_shown {t : Tab K V} (g : Loose t) (h : t.len = 0) {i : Nat} (hi : i ≤ t.mask) : t.hash i = 0 :=
  cnt_zero.mp (Nat.le_zero.mp (h ▸ g.count)) i (Nat.lt_succ_of_le hi)

theorem a_map_without_a_table_shows_nothing {t : Tab K V} (g : Loose t) (h : t.own = false) : t.len = 0 ∧ ∀ i, i ≤ t.mask → t.hash i = 0 := by
  have hm : t.mask = 0 := by
    rcases g.shape with h1 | h1
    · exact h1.2
    · rw [h] at h1; cases h1.1
  have hl := g.room
  simp only [Tab.capacity, hm] at hl
  exact ⟨by omega, fun _ hi => g.none_shown (by omega) hi⟩

theorem Loose.owned {t : Tab K V} (g : Loose t) {i : Nat} (hi : i ≤ t.mask) (h : t.hash i ≠ 0) : t.own = true := by
  cases ho : t.own with
  | true => rfl
  | false => exact absurd ((a_map_without_a_table_shows_nothing g ho).2 i hi) h

theorem Good.owned {t : Tab K V} (g : Good t) {i : Nat} (hi : i ≤ t.mask) (h : t.hash i ≠ 0) : t.own = true := g.loose.owned hi h

theorem Loose.owned_of_room {t : Tab K V} (g : Loose t) (h : t.len < t.capacity) : t.own = true := by
  rcases g.shape with ⟨_, h2⟩ | h1
  · simp only [Tab.capacity, h2] at h; omega
  · exact h1.1

theorem Good.owned_of_room {t : Tab K V} (g : Good t) (h : t.len < t.capacity) : t.own = true := g.loose.owned_of_room h

theorem good_empty : Good (empty : Tab K V) := by
  refine ⟨.inl ⟨rfl, rfl⟩, fun i _ h => absurd rfl h, fun i _ h => absurd rfl h, rfl, Nat.zero_le _⟩

theorem exact_empty : Exact (empty : Tab K V) := fun _ _ _ => rfl

structure Stop (t : Tab K V) (h : Nat) (is : Nat → K → Bool) (n : Nat) (b : Bool) (d : Nat) : Prop where
  past : ∀ c, c < d → t.hash ((n + c) % t.size) ≠ 0 ∧
    (t.hash ((n + c) % t.size) = h → ∀ e, t.entry ((n + c) % t.size) = some e → is (n + c) e.1 = false)
  empty : b = false → t.hash ((n + d) % t.size) = 0
  found : b = true → t.hash ((n + d) % t.size) ≠ 0 ∧ t.hash ((n + d) % t.size) = h ∧
    ∃ e, t.entry ((n + d) % t.size) = some e ∧ is (n + d) e.1 = true

theorem probe_walk {t : Tab K V} (h : Nat) (is : Nat → K → Bool) (hf : ∀ i, i ≤ t.mask → t.hash i ≠ 0 → ∃ e, t.entry i = some e) :
    ∀ (r f n : Nat), t.hash ((n + r) % t.size) = 0 → r < f →
      ∃ b d, probe t h is f n = .ok (b, (n + d) % t.size) ∧ d ≤ r ∧ Stop t h is n b d := by
  intro r
  induction r with
  | zero =>
    intro f n h0 hr
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    refine ⟨false, 0, ?_, Nat.le_refl _, fun c hc => absurd hc (by omega), fun _ => h0, fun h => by cases h⟩
    rw [Nat.add_zero] at h0
    simp only [probe, h0, ite_true, Nat.add_zero]
  | succ r ih =>
    intro f n h0 hr
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hm : n % t.size ≤ t.mask := Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos _))
    by_cases h1 : t.hash (n % t.size) = 0
    · exact ⟨false, 0, by simp only [probe, h1, ite_true, Nat.add_zero], by omega, fun c hc => absurd hc (by omega), fun _ => h1, fun h => by cases h⟩
    · have go : (t.hash (n % t.size) = h → ∀ e, t.entry (n % t.size) = some e → is n e.1 = false) →
          ∃ b d, probe t h is (f + 1) n = .ok (b, (n + d) % t.size) ∧ d ≤ r + 1 ∧ Stop t h is n b d := by
        intro h2
        have next : probe t h is (f + 1) n = probe t h is f (n + 1) := by
          simp only [probe, h1, ite_false]
          split
          · obtain ⟨e, he⟩ := hf _ hm h1
            simp only [he, h2 ‹_› e he, Bool.false_eq_true, ite_false]
          · rfl
        obtain ⟨b, d, g1, g2, g3, g4, g5⟩ := ih f (n + 1) (by rw [← h0]; congr 2; omega) (by omega)
        rw [show n + 1 + d = n + (d + 1) by omega] at g1 g4 g5
        refine ⟨b, d + 1, next.trans g1, by omega, fun c hc => ?_, g4, g5⟩
        cases c with
        | zero => exact ⟨h1, h2⟩
        | succ c =>
          have := g3 c (by omega)
          rwa [show n + 1 + c = n + (c + 1) by omega] at this
      by_cases h3 : t.hash (n % t.size) = h
      · obtain ⟨e, he⟩ := hf _ hm h1
        by_cases h4 : is n e.1 = true
        · refine ⟨true, 0, ?_, by omega, fun c hc => absurd hc (by omega), fun h => (by cases h), fun _ => ⟨h1, h3, e, he, h4⟩⟩
          simp only [probe, h3, show h ≠ 0 from h3 ▸ h1, ite_false, ite_true, he, h4, Nat.add_zero]
        · exact go fun _ e' he' => by rw [he] at he'; cases he'; simpa using h4
      · exact go fun h => absurd h h3

theorem probe_ends {t : Tab K V} (s : Sound t) (h : Nat) (is : Nat → K → Bool) (n : Nat) :
    ∃ b d, probe t h is t.size n = .ok (b, (n + d) % t.size) ∧ d ≤ t.mask ∧ Stop t h is n b d := by
  obtain ⟨i, h1, h2⟩ := s.free
  obtain ⟨r, h3, h4⟩ := walk_to (N := t.size) (j := i) (Nat.lt_succ_of_le h1) n
  obtain ⟨b, d, g1, g2, g⟩ := probe_walk h is s.full r t.size n (by rw [h4, h2]) h3
  exact ⟨b, d, g1, Nat.le_trans g2 (Nat.le_of_lt_succ h3), g⟩

theorem seek_walk {t : Tab K V} : ∀ (r f n : Nat), t.hash ((n + r) % t.size) = 0 → r < f →
    ∃ d, seek t f n = .ok ((n + d) % t.size) ∧ d ≤ r ∧ (∀ c, c < d → t.hash ((n + c) % t.size) ≠ 0) ∧ t.hash ((n + d) % t.size) = 0 := by
  intro r
  induction r with
  | zero =>
    intro f n h0 hr
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    refine ⟨0, ?_, Nat.le_refl _, fun c hc => absurd hc (by omega), h0⟩
    rw [Nat.add_zero] at h0
    simp only [seek, h0, ite_true, Nat.add_zero]
  | succ r ih =>
    intro f n h0 hr
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    by_cases h1 : t.hash (n % t.size) = 0
    · exact ⟨0, by simp only [seek, h1, ite_true, Nat.add_zero], by omega, fun c hc => absurd hc (by omega), h1⟩
    · obtain ⟨d, g1, g2, g3, g4⟩ := ih f (n + 1) (by rw [← h0]; congr 2; omega) (by omega)
      rw [show n + 1 + d = n + (d + 1) by omega] at g1 g4
      refine ⟨d + 1, by simp only [seek, h1, ite_false, g1], by omega, fun c hc => ?_, g4⟩
      cases c with
      | zero => exact h1
      | succ c =>
        have := g3 c (by omega)
        rwa [show n + 1 + c = n + (c + 1) by omega] at this

theorem seek_ends {t : Tab K V} (hf : ∃ i, i ≤ t.mask ∧ t.hash i = 0) (n : Nat) :
    ∃ p, seek t t.size n = .ok p ∧ p ≤ t.mask ∧ t.hash p = 0 ∧ Reach t.size t.hash n p := by
  obtain ⟨i, h1, h2⟩ := hf
  obtain ⟨r, h3, h4⟩ := walk_to (N := t.size) (j := i) (Nat.lt_succ_of_le h1) n
  obtain ⟨d, g1, g2, g3, g4⟩ := seek_walk r t.size n (by rw [h4, h2]) h3
  exact ⟨_, g1, Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)), g4, d, by omega, rfl, g3⟩

theorem reach_fill {N : Nat} {H : Nat → Nat} {h p : Nat} (hp : H p = 0) (hr : Reach N H h p) (hh : h ≠ 0)
    (all : ∀ i, i < N → H i ≠ 0 → Reach N H (H i) i) : ∀ i, i < N → set H p h i ≠ 0 → Reach N (set H p h) (set H p h i) i := by
  have keep : ∀ a, H a ≠ 0 → set H p h a ≠ 0 := by
    intro a ha
    by_cases e : a = p
    · rw [e, set_same]; exact hh
    · rwa [set_other _ e]
  intro i hi h0
  by_cases e : i = p
  · subst e
    obtain ⟨d, h1, h2, h3⟩ := hr
    rw [set_same]
    exact ⟨d, h1, h2, fun c hc => keep _ (h3 c hc)⟩
  · rw [set_other _ e] at h0 ⊢
    obtain ⟨d, h1, h2, h3⟩ := all i hi h0
    exact ⟨d, h1, h2, fun c hc => keep _ (h3 c hc)⟩

def Tab.with (t : Tab K V) (i h : Nat) (e : K × V) : Tab K V := { t with hash := set t.hash i h, entry := set t.entry i (some e), len := t.len + 1 }

theorem store_is {t : Tab K V} (ho : t.own = true) {i : Nat} (hi : i ≤ t.mask) (h0 : t.hash i = 0) (h : Nat) (e : K × V) :
    store t i h e = .ok (t.with i h e) := by
  simp [store, Tab.put, Tab.mark, ho, hi, h0, Tab.with, bind, Except.bind, pure, Except.pure]

theorem with_good {t : Tab K V} (g : Good t) {i h : Nat} (hi : i ≤ t.mask) (h0 : t.hash i = 0) (hh : h ≠ 0) (hr : Reach t.size t.hash h i)
    (hl : t.len < t.capacity) (e : K × V) : Good (t.with i h e) := by
  refine ⟨g.shape, fun j hj h1 => ?_, fun j hj h1 => reach_fill h0 hr hh (fun a ha => g.path a (Nat.le_of_lt_succ ha)) j (Nat.lt_succ_of_le hj) h1, ?_, hl⟩
  · by_cases hj' : j = i
    · exact ⟨e, by simp [Tab.with, set, hj']⟩
    · simp only [Tab.with, set, hj', ite_false] at h1 ⊢; exact g.full j hj h1
  · have := cnt_set (H := t.hash) h (i := i) (n := t.size) (Nat.lt_succ_of_le hi)
    rw [ite_eq_left h0, ite_eq_right hh, g.count] at this
    exact this

theorem with_exact {t : Tab K V} (x : Exact t) {i h : Nat} (hh : h ≠ 0) (e : K × V) : Exact (t.with i h e) := by
  intro j hj h1
  by_cases hj' : j = i
  · simp only [Tab.with, set, hj', ite_true] at h1; exact absurd h1 hh
  · simp only [Tab.with, set, hj', ite_false] at h1 ⊢; exact x j hj h1

theorem a_cut_before_the_hash_leaves_a_good_table {t t' : Tab K V} (g : Good t) {i : Nat} (h0 : t.hash i = 0) {e : K × V} (h : t.put i e = .ok t') : Good t' := by
  unfold Tab.put at h
  split at h
  · cases h
    refine ⟨g.shape, fun j hj h1 => ?_, g.path, g.count, g.room⟩
    obtain ⟨e', he⟩ := g.full j hj h1
    exact ⟨e', by simp only [set]; rw [ite_eq_right (by rintro rfl; exact h1 h0)]; exact he⟩
  · cases h

theorem a_cut_before_the_count_leaves_every_probe_an_end {t t₁ t₂ : Tab K V} (g : Good t) {i h : Nat} (h0 : t.hash i = 0) (hl : t.len < t.capacity)
    {e : K × V} (h1 : t.put i e = .ok t₁) (h2 : t₁.mark i h = .ok t₂) : Sound t₂ := by
  unfold Tab.put at h1
  split at h1
  · rename_i hc
    cases h1
    unfold Tab.mark at h2
    split at h2
    · cases h2
      refine ⟨fun j hj h3 => ?_, ?_⟩
      · by_cases hj' : j = i
        · exact ⟨e, by simp [set, hj']⟩
        · simp only [set, hj', ite_false] at h3 ⊢; exact g.full j hj h3
      · have h4 := cnt_set (H := t.hash) h (i := i) (n := t.size) (Nat.lt_succ_of_le hc.2.1)
        rw [ite_eq_left h0, g.count] at h4
        have h5 : t.len < t.mask - t.mask / 4 := hl
        obtain ⟨j, h6, h7⟩ := cnt_free (H := set t.hash i h) (n := t.size) (by show _ < t.mask + 1; split at h4 <;> omega)
        exact ⟨j, Nat.le_of_lt_succ h6, h7⟩
    · cases h2
  · cases h1

def ReachOver (N : Nat) (H : Nat → Nat) (hole h i : Nat) : Prop :=
  ∃ d, d < N ∧ (h + d) % N = i ∧ ∀ c, c < d → H ((h + c) % N) ≠ 0 ∨ (h + c) % N = hole

structure Gap (N : Nat) (H : Nat → Nat) (hole k r : Nat) : Prop where
  inside : hole < N
  bare : H hole = 0
  one : 1 ≤ k
  near : ∀ c, 1 ≤ c → c < k → H ((hole + c) % N) ≠ 0
  past : ∀ c, 1 ≤ c → c < k → Reach N H (H ((hole + c) % N)) ((hole + c) % N)
  path : ∀ i, i < N → H i ≠ 0 → ReachOver N H hole (H i) i
  stop : H ((hole + k + r) % N) = 0
  short : k + r < N

theorem off_hole {N hole c : Nat} (hi : hole < N) (h1 : 1 ≤ c) (h2 : c < N) : (hole + c) % N ≠ hole := by
  rw [wrap hi (by omega)]; split <;> omega

theorem from_hole {N hole h c d : Nat} (hc : (h + c) % N = hole) (h1 : c ≤ d) : (h + d) % N = (hole + (d - c)) % N := by
  rw [← hc, Nat.mod_add_mod]; congr 1; omega

theorem gap_done {N : Nat} {H : Nat → Nat} {hole k r : Nat} (g : Gap N H hole k r) (h0 : H ((hole + k) % N) = 0) :
    ∀ i, i < N → H i ≠ 0 → Reach N H (H i) i := by
  intro i hi h1
  obtain ⟨d, h2, h3, h4⟩ := g.path i hi h1
  by_cases hc : ∃ c, c < d ∧ (H i + c) % N = hole
  · obtain ⟨c, hc, h5⟩ := hc
    have h6 := from_hole h5 (Nat.le_of_lt hc)
    rw [h3] at h6
    have hs := g.short
    by_cases h7 : d - c < k
    · have := g.past (d - c) (by omega) h7
      rwa [← h6] at this
    · by_cases h8 : d - c = k
      · rw [h8] at h6; rw [← h6] at h0; exact absurd h0 h1
      · have h9 := from_hole h5 (show c ≤ c + k by omega)
        rw [show c + k - c = k by omega] at h9
        rcases h4 (c + k) (by omega) with h | h
        · rw [h9] at h; exact absurd h0 h
        · rw [h9] at h; exact absurd h (off_hole g.inside g.one (by omega))
  · exact ⟨d, h2, h3, fun c hc' => (h4 c hc').resolve_right fun h => hc ⟨c, hc', h⟩⟩

theorem gap_pass {N : Nat} {H : Nat → Nat} {hole k r : Nat} (g : Gap N H hole k r) (h0 : H ((hole + k) % N) ≠ 0)
    (hd : ¬ dist N (H ((hole + k) % N)) hole < dist N (H ((hole + k) % N)) (hole + k)) : 1 ≤ r ∧ Gap N H hole (k + 1) (r - 1) := by
  have hs := g.short
  have hr : 1 ≤ r := by
    by_cases h : r = 0
    · subst h; exact absurd g.stop h0
    · omega
  have hN : 0 < N := by omega
  have hp : Reach N H (H ((hole + k) % N)) ((hole + k) % N) := by
    obtain ⟨d, h2, h3, h4⟩ := g.path _ (Nat.mod_lt _ hN) h0
    refine ⟨d, h2, h3, fun c hc => (h4 c hc).resolve_right fun h => hd ?_⟩
    rw [dist_is (d := c) (by omega) (by rw [h, Nat.mod_eq_of_lt g.inside]), dist_is h2 h3]
    exact hc
  refine ⟨hr, g.inside, g.bare, by omega, fun c h1 h2 => ?_, fun c h1 h2 => ?_, g.path, ?_, by omega⟩
  · by_cases h : c = k
    · exact h ▸ h0
    · exact g.near c h1 (by omega)
  · by_cases h : c = k
    · exact h ▸ hp
    · exact g.past c h1 (by omega)
  · rw [show hole + (k + 1) + (r - 1) = hole + k + r by omega]; exact g.stop

def shifted (H : Nat → Nat) (hole p : Nat) : Nat → Nat := set (set H hole (H p)) p 0

theorem gap_shift {N : Nat} {H : Nat → Nat} {hole k r : Nat} (g : Gap N H hole k r) (h0 : H ((hole + k) % N) ≠ 0)
    (hd : dist N (H ((hole + k) % N)) hole < dist N (H ((hole + k) % N)) (hole + k)) :
    1 ≤ r ∧ Gap N (shifted H hole ((hole + k) % N)) ((hole + k) % N) 1 (r - 1) := by
  have hs := g.short
  have hr : 1 ≤ r := by
    by_cases h : r = 0
    · subst h; exact absurd g.stop h0
    · omega
  have hN : 0 < N := by omega
  have hne := off_hole g.inside g.one (show k < N by omega)
  generalize hp : (hole + k) % N = p at *
  have hpN : p < N := hp ▸ Nat.mod_lt _ hN
  have keep : ∀ a, H a ≠ 0 ∨ a = hole → a ≠ p → shifted H hole p a ≠ 0 := by
    intro a ha hap
    simp only [shifted, set, hap, ite_false]
    split
    · exact h0
    · exact ha.resolve_right ‹_›
  refine ⟨hr, hpN, by simp [shifted, set], Nat.le_refl _, fun c h1 h2 => absurd h1 (by omega), fun c h1 h2 => absurd h1 (by omega), fun i hi h1 => ?_, ?_, by omega⟩
  · have hip : i ≠ p := by rintro rfl; simp [shifted, set] at h1
    by_cases hih : i = hole
    · subst hih
      have h2 : shifted H i p i = H p := by simp only [shifted, set, hip, ite_false, ite_true]
      rw [h2]
      have e1 := dist_to hN (H p) i
      rw [Nat.mod_eq_of_lt hi] at e1
      refine ⟨dist N (H p) i, dist_lt hN _ _, e1, fun c hc => .inl ?_⟩
      obtain ⟨d, h3, h4, h5⟩ := g.path p hpN h0
      have e2 : dist N (H p) (i + k) = d := dist_is h3 (h4.trans hp.symm)
      rw [e2] at hd
      refine keep _ (h5 c (by omega)) fun h => ?_
      have := step_cancel (show c < N by omega) h3 (h.trans h4.symm)
      omega
    · have h2 : shifted H hole p i = H i := by simp only [shifted, set, hip, hih, ite_false]
      rw [h2] at h1 ⊢
      obtain ⟨d, h3, h4, h5⟩ := g.path i hi h1
      refine ⟨d, h3, h4, fun c hc => ?_⟩
      by_cases h : (H i + c) % N = p
      · exact .inr h
      · exact .inl (keep _ (h5 c hc) h)
  · have h1 := g.stop
    have h2 : (hole + k + r) % N ≠ p := by
      rw [← Nat.mod_add_mod (hole + k), hp]
      exact off_hole hpN hr (by omega)
    have h3 : (hole + k + r) % N ≠ hole := by
      rw [Nat.add_assoc]; exact off_hole g.inside (by omega) hs
    have h4 : (p + 1 + (r - 1)) % N = (hole + k + r) % N := by
      rw [show p + 1 + (r - 1) = p + r by omega, ← hp, Nat.mod_add_mod]
    unfold shifted
    rw [h4, set_other _ h2, set_other _ h3]
    exact h1

def Holds (t : Tab K V) (i h : Nat) (e : K × V) : Prop := i ≤ t.mask ∧ h ≠ 0 ∧ t.hash i = h ∧ t.entry i = some e

def Once (t : Tab K V) : Prop := ∀ i j h h' e e', Holds t i h e → Holds t j h' e' → e.1 = e'.1 → i = j

structure Same (t u : Tab K V) : Prop where
  own : u.own = t.own
  mask : u.mask = t.mask
  len : u.len = t.len
  cnt : cnt u.hash u.size = cnt t.hash t.size
  exact : Exact t → Exact u
  once : Once t → Once u
  holds : ∀ h e, (∃ i, Holds u i h e) ↔ ∃ i, Holds t i h e

theorem Same.refl (t : Tab K V) : Same t t := ⟨rfl, rfl, rfl, rfl, id, id, fun _ _ => .rfl⟩

theorem Same.trans {t u w : Tab K V} (a : Same t u) (b : Same u w) : Same t w :=
  ⟨b.own.trans a.own, b.mask.trans a.mask, b.len.trans a.len, b.cnt.trans a.cnt, b.exact ∘ a.exact, b.once ∘ a.once, fun h e => (b.holds h e).trans (a.holds h e)⟩

def Tab.shift (t : Tab K V) (hole p : Nat) (e : K × V) : Tab K V :=
  { t with hash := shifted t.hash hole p, entry := set (set t.entry p none) hole (some e) }

theorem shift_same {t : Tab K V} {hole p : Nat} {e : K × V} (h1 : hole ≤ t.mask) (h2 : p ≤ t.mask) (h3 : t.hash hole = 0) (h4 : t.hash p ≠ 0)
    (h5 : t.entry p = some e) : Same t (t.shift hole p e) := by
  have hne : p ≠ hole := by rintro rfl; exact h4 h3
  have key : ∀ i h e', Holds (t.shift hole p e) i h e' ↔ (i = hole ∧ Holds t p h e') ∨ (i ≠ hole ∧ i ≠ p ∧ Holds t i h e') := by
    intro i h e'
    simp only [Holds, Tab.shift, shifted, set]
    by_cases hi : i = hole
    · subst hi
      simp only [Ne.symm hne, ite_false, ite_true, h1, h2, h5, true_and, ne_eq, not_true_eq_false, false_and, or_false]
    · by_cases hj : i = p
      · subst hj
        simp only [hi, ite_false, ite_true, ne_eq, not_true_eq_false, false_and, and_false, or_false]
        constructor
        · rintro ⟨_, a, b, _⟩; exact absurd b.symm a
        · exact fun h => h.elim
      · simp only [hi, hj, ite_false, ne_eq, not_false_eq_true, true_and, false_and, false_or]
  refine ⟨rfl, rfl, rfl, ?_, fun x i hi h => ?_, fun x i j h h' e₁ e₂ a b c => ?_, fun h e' => ?_⟩
  · have a := cnt_set (H := t.hash) (t.hash p) (Nat.lt_succ_of_le h1)
    have b := cnt_set (H := set t.hash hole (t.hash p)) 0 (Nat.lt_succ_of_le h2)
    simp only [Nat.succ_eq_add_one] at a b
    rw [set_other _ hne] at b
    simp only [h3, h4, ite_true, ite_false] at a b
    show cnt (shifted t.hash hole p) (t.mask + 1) = cnt t.hash (t.mask + 1)
    unfold shifted
    omega
  · simp only [Tab.shift, shifted, set] at h ⊢
    by_cases hj : i = hole
    · subst hj; simp only [Ne.symm hne, ite_false, ite_true] at h; exact absurd h h4
    · by_cases hp : i = p
      · simp only [hp, hne, ite_false, ite_true]
      · simp only [hj, hp, ite_false] at h ⊢; exact x i hi h
  · rw [key] at a b
    rcases a with ⟨a, a'⟩ | ⟨a, a', a''⟩ <;> rcases b with ⟨b, b'⟩ | ⟨b, b', b''⟩
    · rw [a, b]
    · exact absurd (x _ _ _ _ _ _ a' b'' c).symm b'
    · exact absurd (x _ _ _ _ _ _ a'' b' c) a'
    · exact x _ _ _ _ _ _ a'' b'' c
  · simp only [key]
    constructor
    · rintro ⟨i, ⟨_, h⟩ | ⟨_, _, h⟩⟩ <;> exact ⟨_, h⟩
    · rintro ⟨i, h⟩
      by_cases hi : i = p
      · exact ⟨hole, .inl ⟨rfl, hi ▸ h⟩⟩
      · exact ⟨i, .inr ⟨by rintro rfl; exact h.2.1 (h.2.2.1.symm.trans h3), hi, h⟩⟩

theorem close_ok : ∀ (r f : Nat) {t : Tab K V} {hole k n : Nat}, t.own = true → (∀ i, i ≤ t.mask → t.hash i ≠ 0 → ∃ e, t.entry i = some e) →
    Gap t.size t.hash hole k r → n % t.size = (hole + k) % t.size → r < f →
    ∃ u, close f t hole n = .ok u ∧ Same t u ∧ (∀ i, i ≤ u.mask → u.hash i ≠ 0 → ∃ e, u.entry i = some e) ∧
      ∀ i, i ≤ u.mask → u.hash i ≠ 0 → Reach u.size u.hash (u.hash i) i := by
  intro r
  induction r with
  | zero =>
    intro f t hole k n ho hf g hn hr
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have h0 := g.stop
    rw [Nat.add_zero] at h0
    exact ⟨t, by simp only [close, hn, h0, ite_true], .refl t, hf, fun i hi => gap_done g h0 i (Nat.lt_succ_of_le hi)⟩
  | succ r ih =>
    intro f t hole k n ho hf g hn hr
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    by_cases h0 : t.hash ((hole + k) % t.size) = 0
    · exact ⟨t, by simp only [close, hn, h0, ite_true], .refl t, hf, fun i hi => gap_done g h0 i (Nat.lt_succ_of_le hi)⟩
    · have hp : (hole + k) % t.size ≤ t.mask := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
      have hh : hole ≤ t.mask := Nat.le_of_lt_succ g.inside
      have hn' : (n + 1) % t.size = (hole + (k + 1)) % t.size := by rw [← Nat.mod_add_mod, hn, Nat.mod_add_mod, Nat.add_assoc]
      have hdn : ∀ a, dist t.size a n = dist t.size a (hole + k) := fun a => by unfold dist; rw [← Nat.mod_add_mod, hn, Nat.mod_add_mod]
      by_cases hd : dist t.size (t.hash ((hole + k) % t.size)) hole < dist t.size (t.hash ((hole + k) % t.size)) (hole + k)
      · obtain ⟨_, g'⟩ := gap_shift g h0 hd
        obtain ⟨e, he⟩ := hf _ hp h0
        have hs := shift_same hh hp g.bare h0 he
        have hc : close (f + 1) t hole n = close f (t.shift hole ((hole + k) % t.size) e) ((hole + k) % t.size) (n + 1) := by
          have hne : (hole + k) % t.size ≠ hole := fun h => h0 (by rw [h]; exact g.bare)
          simp only [close, hn, hdn, h0, hd, ite_false, ite_true, Tab.take, Tab.put, Tab.mark, ho, hp, he, hh, g.bare, true_and, true_or, bind, Except.bind, Tab.shift, shifted]
        have hf' : ∀ i, i ≤ t.mask → (t.shift hole ((hole + k) % t.size) e).hash i ≠ 0 → ∃ e', (t.shift hole ((hole + k) % t.size) e).entry i = some e' := by
          intro i hi h
          simp only [Tab.shift, shifted, set] at h ⊢
          by_cases h1 : i = hole
          · exact ⟨e, by simp only [h1, ite_true]⟩
          · by_cases h2 : i = (hole + k) % t.size
            · exact absurd (ite_eq_left h2) h
            · simp only [h1, h2, ite_false] at h ⊢; exact hf i hi h
        obtain ⟨u, u1, u2, u3, u4⟩ := ih f (t := t.shift hole ((hole + k) % t.size) e) (hole := (hole + k) % t.size) (k := 1) (n := n + 1) ho hf'
          (by rw [Nat.add_sub_cancel] at g'; exact g') (by show (n + 1) % t.size = ((hole + k) % t.size + 1) % t.size; rw [hn', Nat.mod_add_mod, Nat.add_assoc]) (by omega)
        exact ⟨u, hc.trans u1, hs.trans u2, u3, u4⟩
      · obtain ⟨_, g'⟩ := gap_pass g h0 hd
        have hc : close (f + 1) t hole n = close f t hole (n + 1) := by
          simp only [close, hn, hdn, h0, hd, ite_false]
        obtain ⟨u, u1, u2⟩ := ih f ho hf (by rw [Nat.add_sub_cancel] at g'; exact g') hn' (by omega)
        exact ⟨u, hc.trans u1, u2⟩

theorem gap_open {t : Tab K V} (g : Good t) {i : Nat} (hi : i ≤ t.mask) (h : t.hash i ≠ 0) : ∃ r, Gap t.size (set t.hash i 0) i 1 r := by
  obtain ⟨j, h1, h2⟩ := g.sound.free
  have hN : i < t.size := Nat.lt_succ_of_le hi
  obtain ⟨r, h3, h4⟩ : ∃ r, r < t.size ∧ (i + r) % t.size = j := walk_to (Nat.lt_succ_of_le h1) i
  have hji : j ≠ i := by rintro rfl; exact h h2
  have hr : r ≠ 0 := by
    rintro rfl
    rw [Nat.add_zero, Nat.mod_eq_of_lt hN] at h4
    exact hji h4.symm
  refine ⟨r - 1, hN, set_same _ _ _, Nat.le_refl _, fun c h1 h2 => absurd h1 (by omega), fun c h1 h2 => absurd h1 (by omega), fun a ha h5 => ?_, ?_, by omega⟩
  · have hai : a ≠ i := by rintro rfl; exact h5 (set_same _ _ _)
    rw [set_other _ hai] at h5 ⊢
    obtain ⟨d, h6, h7, h8⟩ := g.path a (Nat.le_of_lt_succ ha) h5
    refine ⟨d, h6, h7, fun c hc => ?_⟩
    by_cases h9 : (t.hash a + c) % t.size = i
    · exact .inr h9
    · exact .inl (by rw [set_other _ h9]; exact h8 c hc)
  · rw [show i + 1 + (r - 1) = i + r by omega, h4, set_other _ hji]; exact h2

def Miss (t : Tab K V) (h : Nat) (is : Nat → K → Bool) : Prop := ∀ i e, Holds t i h e → ∃ n, is n e.1 = false

theorem look_up {t : Tab K V} (g : Good t) (h : Nat) (is : Nat → K → Bool) : ∃ b i, probe t h is t.size h = .ok (b, i) ∧ i ≤ t.mask ∧
    (b = true → ∃ e, Holds t i h e ∧ ∃ n, is n e.1 = true) ∧ (b = false → t.hash i = 0 ∧ Reach t.size t.hash h i ∧ Miss t h is) := by
  obtain ⟨b, d, h1, h2, s⟩ := probe_ends g.sound h is h
  have hi : (h + d) % t.size ≤ t.mask := Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))
  refine ⟨b, _, h1, hi, fun hb => ?_, fun hb => ⟨s.empty hb, ⟨d, Nat.lt_succ_of_le h2, rfl, fun c hc => (s.past c hc).1⟩, fun i e he => ?_⟩⟩
  · obtain ⟨a1, a2, e, a3, a4⟩ := s.found hb
    exact ⟨e, ⟨hi, a2 ▸ a1, a2, a3⟩, _, a4⟩
  · obtain ⟨e1, e2, e3, e4⟩ := he
    obtain ⟨c, c1, c2, c3⟩ := g.path i e1 (e3 ▸ e2)
    rw [e3] at c2 c3
    rcases Nat.lt_trichotomy c d with l | l | l
    · exact ⟨_, (s.past c l).2 (by rw [c2, e3]) e (by rw [c2, e4])⟩
    · subst l
      have := s.empty hb
      rw [c2, e3] at this; exact absurd this e2
    · exact absurd (s.empty hb) (c3 d l)

theorem holds_none {t : Tab K V} (g : Good t) (h0 : t.len = 0) {i h : Nat} {e : K × V} : ¬ Holds t i h e := by
  rintro ⟨h1, h2, h3, _⟩
  exact h2 (h3.symm.trans ((cnt_zero.mp (g.count.trans h0)) i (Nat.lt_succ_of_le h1)))

theorem get_ok {t : Tab K V} (g : Good t) (h : Nat) (is : Nat → K → Bool) : ∃ r, get t h is = .ok r ∧
    (r = none → Miss t h is) ∧ ∀ v, r = some v → ∃ i k, Holds t i h (k, v) ∧ ∃ n, is n k = true := by
  unfold get
  by_cases h0 : t.len = 0
  · exact ⟨none, by rw [ite_eq_left h0], fun _ i e he => absurd he (holds_none g h0), fun _ hv => by cases hv⟩
  · obtain ⟨b, i, h1, h2, h3, h4⟩ := look_up g h is
    rw [ite_eq_right h0]
    cases b with
    | false => exact ⟨none, by simp [h1, bind, Except.bind, pure, Except.pure], fun _ => (h4 rfl).2.2, fun _ hv => by cases hv⟩
    | true =>
      obtain ⟨e, he, n, hn⟩ := h3 rfl
      refine ⟨some e.2, by simp [h1, bind, Except.bind, pure, Except.pure, he.2.2.2], fun hv => (by cases hv), fun v hv => ?_⟩
      cases hv
      exact ⟨i, e.1, he, n, hn⟩

theorem with_holds {t : Tab K V} {i h : Nat} (hi : i ≤ t.mask) (h0 : t.hash i = 0) (hh : h ≠ 0) (e : K × V) (j h' : Nat) (e' : K × V) :
    Holds (t.with i h e) j h' e' ↔ (j = i ∧ h' = h ∧ e' = e) ∨ Holds t j h' e' := by
  simp only [Holds, Tab.with, set]
  by_cases hj : j = i
  · subst hj
    simp only [ite_true, true_and, Option.some.injEq, h0, hi]
    constructor
    · rintro ⟨_, a, b⟩; exact .inl ⟨a.symm, b.symm⟩
    · rintro (⟨a, b⟩ | ⟨a, b, _⟩)
      · exact ⟨a ▸ hh, a.symm, b.symm⟩
      · exact absurd b.symm a
  · simp only [hj, ite_false, false_and, false_or]

theorem with_once {t : Tab K V} (o : Once t) {i h : Nat} (hi : i ≤ t.mask) (h0 : t.hash i = 0) (hh : h ≠ 0) {e : K × V}
    (new : ∀ j h' e', Holds t j h' e' → e'.1 ≠ e.1) : Once (t.with i h e) := by
  intro a b ha hb ea eb x y z
  rw [with_holds hi h0 hh] at x y
  rcases x with ⟨x, _, x'⟩ | x <;> rcases y with ⟨y, _, y'⟩ | y
  · rw [x, y]
  · exact absurd (by rw [← z, x']) (new _ _ _ y)
  · exact absurd (by rw [z, y']) (new _ _ _ x)
  · exact o _ _ _ _ _ _ x y z

theorem cnt_le {H : Nat → Nat} {i : Nat} : ∀ {n : Nat}, i ≤ n → cnt H i ≤ cnt H n
  | 0, h => by rw [Nat.le_zero.mp h]; exact Nat.le_refl _
  | n + 1, h => by
    by_cases e : i = n + 1
    · rw [e]; exact Nat.le_refl _
    · exact Nat.le_trans (cnt_le (H := H) (n := n) (by omega)) (Nat.le_add_right _ _)

theorem cap_is_load {b : Nat} (hb : 3 ≤ b) : (fresh (2 ^ b) : Tab K V).capacity = maxLoad (2 ^ b) ∧ 8 ≤ 2 ^ b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 3 := ⟨b - 3, by omega⟩
  have := Nat.two_pow_pos c
  simp only [Tab.capacity, fresh, maxLoad, Nat.pow_add]
  omega

theorem good_fresh {b : Nat} (hb : 3 ≤ b) : Good (fresh (2 ^ b) : Tab K V) :=
  ⟨.inr ⟨rfl, b, hb, by have := (cap_is_load (K := K) (V := V) hb).2; show 2 ^ b - 1 + 1 = _; omega⟩, fun _ _ h => absurd rfl h, fun _ _ h => absurd rfl h,
    cnt_zero.mpr fun _ _ => rfl, Nat.zero_le _⟩

def Tab.left (t : Tab K V) (i : Nat) : Tab K V := { t with entry := fun j => if j < i ∧ t.hash j ≠ 0 then none else t.entry j }

theorem refill_ok {t : Tab K V} (g : Loose t) {b : Nat} (hb : 3 ≤ b) (hl : t.len ≤ maxLoad (2 ^ b)) : ∀ i, i ≤ t.size →
    ∃ s, refill i t (fresh (2 ^ b)) = .ok (t.left i, s) ∧ Good s ∧ Exact s ∧ s.own = true ∧ s.len = cnt t.hash i ∧ s.mask = 2 ^ b - 1 ∧
      (Once t → Once s) ∧ ∀ h e, (∃ p, Holds s p h e) ↔ ∃ j, j < i ∧ Holds t j h e := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨fresh (2 ^ b), ?_, good_fresh hb, fun _ _ _ => rfl, rfl, rfl, rfl, fun _ => ?_, fun h e => ?_⟩
    · simp [refill, Tab.left]
    · rintro _ _ _ _ _ _ ⟨_, a, a', _⟩; exact absurd a'.symm a
    · constructor
      · rintro ⟨_, _, a, a', _⟩; exact absurd a'.symm a
      · rintro ⟨_, a, _⟩; omega
  | succ i ih =>
    intro hi
    have hm : i ≤ t.mask := by have : i + 1 ≤ t.mask + 1 := hi; omega
    obtain ⟨s, r1, r2, r3, r4, r5, r6, r7, r8⟩ := ih (by omega)
    by_cases h0 : t.hash i = 0
    · have hs : t.left i = t.left (i + 1) := by
        unfold Tab.left
        congr 1
        funext j
        by_cases hj : j = i
        · subst hj; simp [h0]
        · simp only [show j < i + 1 ↔ j < i by omega]
      refine ⟨s, ?_, r2, r3, r4, by simp only [cnt, h0, ite_true]; exact r5, r6, r7, fun h e => (r8 h e).trans ⟨fun ⟨j, a, a'⟩ => ⟨j, by omega, a'⟩, fun ⟨j, a, a'⟩ => ⟨j, ?_, a'⟩⟩⟩
      · rw [hs] at r1
        simp only [refill, r1, bind, Except.bind, show (t.left (i + 1)).hash i = 0 from h0, ite_true, pure, Except.pure]
      · by_cases hj : j = i
        · subst hj; exact absurd (a'.2.2.1.symm.trans h0) a'.2.1
        · omega
    · obtain ⟨p, p1, p2, p3, p4⟩ := seek_ends r2.sound.free (t.hash i)
      obtain ⟨e, he⟩ := g.full i hm h0
      have hlt : s.len < s.capacity := by
        have c1 : cnt t.hash (i + 1) ≤ t.len := Nat.le_trans (cnt_le hi) g.count
        have c2 : s.capacity = maxLoad (2 ^ b) := by rw [← (cap_is_load (K := K) (V := V) hb).1]; simp only [Tab.capacity, r6, fresh]
        simp only [cnt, h0, ite_false] at c1
        omega
      have ht : (t.left i).take i = .ok (e, t.left (i + 1)) := by
        have h1 : (t.left i).entry i = some e := by simp [Tab.left, he]
        have h2 : { t.left i with entry := set (t.left i).entry i none } = t.left (i + 1) := by
          refine congrArg (fun x => Tab.mk t.own t.mask t.hash x t.len) (funext fun j => ?_)
          simp only [set, Tab.left]
          by_cases hj : j = i
          · subst hj; simp [h0]
          · simp only [hj, ite_false, show j < i + 1 ↔ j < i by omega]
        unfold Tab.take
        rw [ite_eq_left ⟨g.owned hm h0, hm⟩, h1, ← h2]
      have w := with_holds (e := e) p2 p3 h0
      refine ⟨s.with p (t.hash i) e, ?_, with_good r2 p2 p3 h0 p4 hlt e, with_exact r3 h0 e, r4, ?_, r6, fun o => with_once (r7 o) p2 p3 h0 fun j h' e' hj he' => ?_, fun h e' => ?_⟩
      · have h1 : (t.left i).hash i = t.hash i := rfl
        have h2 : (t.left (i + 1)).hash i = t.hash i := rfl
        simp only [refill, r1, bind, Except.bind, h1, h2, h0, ite_false, p1, ht, store_is r4 p2 p3, pure, Except.pure]
      · simp only [cnt, h0, ite_false, Tab.with, r5]
      · obtain ⟨a, a1, a2⟩ := (r8 h' e').mp ⟨j, hj⟩
        have := o _ _ _ _ _ _ a2 ⟨hm, h0, rfl, he⟩ he'
        omega
      · constructor
        · rintro ⟨a, ha⟩
          rcases (w a h e').mp ha with ⟨_, rfl, rfl⟩ | ha
          · exact ⟨i, by omega, hm, h0, rfl, he⟩
          · obtain ⟨j, j1, j2⟩ := (r8 h e').mp ⟨a, ha⟩; exact ⟨j, by omega, j2⟩
        · rintro ⟨j, j1, j2⟩
          by_cases hj : j = i
          · subst hj
            refine ⟨p, (w _ _ _).mpr (.inl ⟨rfl, j2.2.2.1.symm, ?_⟩)⟩
            have := j2.2.2.2.symm.trans he
            cases this; rfl
          · obtain ⟨a, ha⟩ := (r8 h e').mpr ⟨j, by omega, j2⟩
            exact ⟨a, (w _ _ _).mpr (.inr ha)⟩

structure Keeps (t u : Tab K V) : Prop where
  good : Good u
  exact : Exact t → Exact u
  once : Once t → Once u
  len : u.len = t.len
  holds : ∀ h e, (∃ i, Holds u i h e) ↔ ∃ i, Holds t i h e

theorem rehash_ok {t : Tab K V} (g : Good t) {b : Nat} (hb : 3 ≤ b) (hl : t.len ≤ maxLoad (2 ^ b)) :
    ∃ o s, rehash t (2 ^ b) = .ok (o, s) ∧ Keeps t s ∧ s.own = true ∧ s.capacity = maxLoad (2 ^ b) ∧ ∀ i, i ≤ t.mask → t.hash i ≠ 0 → o.entry i = none := by
  have hc : ∀ s : Tab K V, s.mask = 2 ^ b - 1 → s.capacity = maxLoad (2 ^ b) := fun s hs => by
    rw [← (cap_is_load (K := K) (V := V) hb).1]; simp only [Tab.capacity, hs, fresh]
  unfold rehash
  by_cases h0 : t.mask = 0
  · have hn : t.len = 0 := by have := g.room; simp only [Tab.capacity, h0] at this; omega
    have hz := fun i hi => cnt_zero.mp (g.count.trans hn) i hi
    refine ⟨_, _, ite_eq_left h0, ⟨?_, fun _ _ _ _ => rfl, fun _ => ?_, rfl, fun h e => ?_⟩, rfl, hc _ rfl, fun i hi h1 => absurd (hz i (Nat.lt_succ_of_le hi)) h1⟩
    · have := good_fresh (K := K) (V := V) hb
      rw [hn]; exact this
    · rintro _ _ _ _ _ _ ⟨_, a, a', _⟩; exact absurd a'.symm a
    · constructor
      · rintro ⟨_, _, a, a', _⟩; exact absurd a'.symm a
      · rintro ⟨i, a⟩; exact absurd a (holds_none g hn)
  · obtain ⟨s, r1, r2, r3, r4, r5, r6, r7, r8⟩ := refill_ok g.loose hb hl t.size (Nat.le_refl _)
    have hs : s.len = t.len := r5.trans g.count
    refine ⟨t.left t.size, s, ?_, ⟨r2, fun _ => r3, r7, hs, fun h e => (r8 h e).trans ⟨fun ⟨j, _, a⟩ => ⟨j, a⟩, fun ⟨j, a⟩ => ⟨j, Nat.lt_succ_of_le a.1, a⟩⟩⟩,
      r4, hc _ r6, fun i hi h1 => ?_⟩
    · rw [ite_eq_right h0]
      simp only [r1, bind, Except.bind, pure, Except.pure, ← hs]
    · simp only [Tab.left]
      exact ite_eq_left ⟨Nat.lt_succ_of_le hi, h1⟩

theorem grown_ok (need : Nat) : ∀ (f : Nat) {b : Nat}, 3 ≤ b → need ≤ maxLoad (2 ^ b) + f →
    ∃ b', 3 ≤ b' ∧ grown need f (2 ^ b) = 2 ^ b' ∧ need ≤ maxLoad (2 ^ b')
  | 0, b, hb, hn => ⟨b, hb, rfl, hn⟩
  | f + 1, b, hb, hn => by
    unfold grown
    by_cases h : maxLoad (2 ^ b) < need
    · rw [ite_eq_left h, show 2 * 2 ^ b = 2 ^ (b + 1) by rw [Nat.pow_succ, Nat.mul_comm]]
      refine grown_ok need f (by omega) ?_
      have := (cap_is_load (K := Unit) (V := Unit) hb).2
      simp only [maxLoad, Nat.pow_succ] at hn ⊢
      omega
    · exact ⟨b, hb, ite_eq_right h, by omega⟩

theorem next_ok {t : Tab K V} (g : Loose t) (need : Nat) : ∃ b, 3 ≤ b ∧ t.next need = 2 ^ b ∧ need ≤ maxLoad (2 ^ b) := by
  unfold Tab.next
  by_cases h : t.mask = 0
  · rw [ite_eq_left h]; exact grown_ok need need (b := 3) (Nat.le_refl _) (by omega)
  · rw [ite_eq_right h]
    rcases g.shape with ⟨_, h'⟩ | ⟨_, b, h1, h2⟩
    · exact absurd h' h
    · rw [show t.size = 2 ^ b from h2]; exact grown_ok need need h1 (by omega)

theorem Keeps.refl {t : Tab K V} (g : Good t) : Keeps t t := ⟨g, id, id, rfl, fun _ _ => .rfl⟩

theorem reserve_ok {t : Tab K V} (g : Good t) (n : Nat) (room : Bool) : ∃ ok u, reserve t n room = .ok (ok, u) ∧ Keeps t u ∧
    (ok = true → t.len + n ≤ u.capacity) ∧ (ok = false → u = t ∧ room = false) := by
  unfold reserve
  by_cases h : t.len + n ≤ t.capacity
  · exact ⟨true, t, ite_eq_left h, .refl g, fun _ => h, fun h => by cases h⟩
  · rw [ite_eq_right h]
    cases room with
    | false => exact ⟨false, t, rfl, .refl g, fun h => (by cases h), fun _ => ⟨rfl, rfl⟩⟩
    | true =>
      obtain ⟨b, b1, b2, b3⟩ := next_ok g.loose (t.len + n)
      obtain ⟨o, s, s1, s2, _, s4, _⟩ := rehash_ok g b1 (by omega)
      exact ⟨true, s, by simp only [ite_true, b2, s1, bind, Except.bind, pure, Except.pure], s2, fun _ => by rw [s4]; exact b3, fun h => by cases h⟩

inductive Inserted (t : Tab K V) (k : K) (v : V) (h : Nat) (is : Nat → K → Bool) (room : Bool) : Option (Option V) → Tab K V → Prop
  | refused : room = false → t.capacity ≤ t.len → Miss t h is → Inserted t k v h is room none t
  | traded {i k₀ old u} : Holds t i h (k₀, old) → (∃ n, is n k₀ = true) → u.len = t.len → (Once t → Once u) →
      (∀ h' e', (∃ j, Holds u j h' e') ↔ (h' = h ∧ e' = (k₀, v)) ∨ ∃ j, j ≠ i ∧ Holds t j h' e') → Inserted t k v h is room (some (some old)) u
  | added {u} : Miss t h is → u.len = t.len + 1 → (Once t → (∀ j h' e', Holds t j h' e' → e'.1 ≠ k) → Once u) →
      (∀ h' e', (∃ j, Holds u j h' e') ↔ (h' = h ∧ e' = (k, v)) ∨ ∃ j, Holds t j h' e') → Inserted t k v h is room (some none) u

def Tab.paid (t : Tab K V) (i : Nat) (e : K × V) : Tab K V := { t with entry := set t.entry i (some e) }

theorem insert_ok {t : Tab K V} (g : Good t) (k : K) (v : V) {h : Nat} (hh : h ≠ 0) (is : Nat → K → Bool) (room : Bool) :
    ∃ r u, insert t k v h is room = .ok (r, u) ∧ Good u ∧ (Exact t → Exact u) ∧ Inserted t k v h is room r u := by
  obtain ⟨b, i, h1, h2, h3, h4⟩ := look_up g h is
  unfold insert
  cases b with
  | true =>
    obtain ⟨⟨k₀, old⟩, he, hn⟩ := h3 rfl
    have hi := he.2.2.1
    have h0 : t.hash i ≠ 0 := hi ▸ he.2.1
    have ht : t.trade i v = .ok (old, t.paid i (k₀, v)) := by
      unfold Tab.trade; rw [ite_eq_left ⟨g.owned h2 h0, h2⟩, he.2.2.2]; rfl
    have hw : ∀ j h' e', Holds (t.paid i (k₀, v)) j h' e' ↔ (j = i ∧ h' = h ∧ e' = (k₀, v)) ∨ (j ≠ i ∧ Holds t j h' e') := by
      intro j h' e'
      simp only [Holds, Tab.paid, set]
      by_cases hj : j = i
      · subst hj
        simp only [ite_true, true_and, Option.some.injEq, hi, h2, ne_eq, not_true_eq_false, false_and, or_false]
        exact ⟨fun ⟨_, a, b⟩ => ⟨a.symm, b.symm⟩, fun ⟨a, b⟩ => ⟨a ▸ hh, a.symm, b.symm⟩⟩
      · simp only [hj, ite_false, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    refine ⟨some (some old), t.paid i (k₀, v), by simp only [h1, bind, Except.bind, ite_true, ht, pure, Except.pure], ⟨g.shape, fun j hj h5 => ?_, g.path, g.count, g.room⟩,
      fun x j hj h5 => ?_, .traded he hn rfl (fun o a b _ _ _ _ x y z => ?_) fun h' e' => ?_⟩
    · simp only [Tab.paid, set]
      split
      · exact ⟨_, rfl⟩
      · exact g.full j hj h5
    · simp only [Tab.paid, set]
      rw [ite_eq_right (by rintro rfl; exact h0 h5)]
      exact x j hj h5
    · rw [hw] at x y
      rcases x with ⟨x, _, x'⟩ | ⟨x, x'⟩ <;> rcases y with ⟨y, _, y'⟩ | ⟨y, y'⟩
      · rw [x, y]
      · exact absurd (o _ _ _ _ _ _ he y' (by rw [← z, x'])).symm y
      · exact absurd (o _ _ _ _ _ _ x' he (by rw [z, y'])) x
      · exact o _ _ _ _ _ _ x' y' z
    · simp only [hw]
      constructor
      · rintro ⟨j, ⟨_, a⟩ | a⟩
        · exact .inl a
        · exact .inr ⟨j, a⟩
      · rintro (a | ⟨j, a⟩)
        · exact ⟨i, .inl ⟨rfl, a⟩⟩
        · exact ⟨j, .inr a⟩
  | false =>
    obtain ⟨h5, h6, h7⟩ := h4 rfl
    have put_in : ∀ {u : Tab K V} {p}, Keeps t u → p ≤ u.mask → u.hash p = 0 → Reach u.size u.hash h p → u.len < u.capacity →
        store u p h (k, v) = .ok (u.with p h (k, v)) ∧ Good (u.with p h (k, v)) ∧ (Exact t → Exact (u.with p h (k, v))) ∧
          Inserted t k v h is room (some none) (u.with p h (k, v)) := by
      intro u p q q1 q2 q3 q4
      have w := with_holds (e := (k, v)) q1 q2 hh
      refine ⟨store_is (q.good.owned_of_room q4) q1 q2 _ _, with_good q.good q1 q2 hh q3 q4 _, fun x => with_exact (q.exact x) hh _,
        .added h7 (congrArg (· + 1) q.len) (fun o new => with_once (q.once o) q1 q2 hh fun j h' e' hj => ?_) fun h' e' => ?_⟩
      · obtain ⟨a, ha⟩ := (q.holds h' e').mp ⟨j, hj⟩
        exact new _ _ _ ha
      · simp only [w, ← q.holds]
        constructor
        · rintro ⟨j, ⟨_, a⟩ | a⟩
          · exact .inl a
          · exact .inr ⟨j, a⟩
        · rintro (a | ⟨j, a⟩)
          · exact ⟨p, .inl ⟨rfl, a⟩⟩
          · exact ⟨j, .inr a⟩
    by_cases hf : t.capacity ≤ t.len
    · obtain ⟨ok, u, r1, r2, r3, r4⟩ := reserve_ok g 1 room
      cases ok with
      | false =>
        obtain ⟨rfl, r5⟩ := r4 rfl
        exact ⟨none, u, by simp only [h1, bind, Except.bind, Bool.false_eq_true, ite_false, hf, ite_true, r1, pure, Except.pure], g, id, .refused r5 hf h7⟩
      | true =>
        obtain ⟨p, p1, p2, p3, p4⟩ := seek_ends r2.good.sound.free h
        obtain ⟨s1, s⟩ := put_in r2 p2 p3 p4 (by have := r3 rfl; have := r2.len; omega)
        exact ⟨some none, _, by simp only [h1, bind, Except.bind, Bool.false_eq_true, ite_false, hf, ite_true, r1, p1, s1, pure, Except.pure], s⟩
    · obtain ⟨s1, s⟩ := put_in (.refl g) h2 h5 h6 (by omega)
      exact ⟨some none, _, by simp only [h1, bind, Except.bind, Bool.false_eq_true, ite_false, hf, s1, pure, Except.pure], s⟩

inductive Removed (t : Tab K V) (h : Nat) (is : Nat → K → Bool) : Option (K × V) → Tab K V → Prop
  | absent : Miss t h is → Removed t h is none t
  | gone {i e u} : Holds t i h e → (∃ n, is n e.1 = true) → u.len + 1 = t.len → (Once t → Once u) →
      (∀ h' e', (∃ j, Holds u j h' e') ↔ ∃ j, j ≠ i ∧ Holds t j h' e') → Removed t h is (some e) u

def Tab.without (t : Tab K V) (i : Nat) : Tab K V := { t with hash := set t.hash i 0, entry := set t.entry i none, len := t.len - 1 }

theorem remove_ok {t : Tab K V} (g : Good t) (h : Nat) (is : Nat → K → Bool) :
    ∃ r u, remove t h is = .ok (r, u) ∧ Good u ∧ (Exact t → Exact u) ∧ Removed t h is r u := by
  unfold remove
  by_cases hl : t.len = 0
  · exact ⟨none, t, ite_eq_left hl, g, id, .absent fun i e he => absurd he (holds_none g hl)⟩
  · rw [ite_eq_right hl]
    obtain ⟨b, i, h1, h2, h3, h4⟩ := look_up g h is
    cases b with
    | false => exact ⟨none, t, by simp only [h1, bind, Except.bind, Bool.false_eq_true, ite_false, pure, Except.pure], g, id, .absent (h4 rfl).2.2⟩
    | true =>
      obtain ⟨e, he, hn⟩ := h3 rfl
      have h0 : t.hash i ≠ 0 := he.2.2.1 ▸ he.2.1
      have ho := g.owned h2 h0
      obtain ⟨r, gap⟩ := gap_open g h2 h0
      have hw : ∀ j h' e', Holds (t.without i) j h' e' ↔ j ≠ i ∧ Holds t j h' e' := by
        intro j h' e'
        simp only [Holds, Tab.without, set]
        by_cases hj : j = i
        · simp only [hj, ite_true, reduceCtorEq, and_false, ne_eq, not_true_eq_false, false_and]
        · simp only [hj, ite_false, ne_eq, not_false_eq_true, true_and]
      have hf : ∀ j, j ≤ (t.without i).mask → (t.without i).hash j ≠ 0 → ∃ e, (t.without i).entry j = some e := by
        intro j hj h5
        simp only [Tab.without, set] at h5 ⊢
        by_cases hji : j = i
        · exact absurd (ite_eq_left hji) h5
        · simp only [hji, ite_false] at h5 ⊢; exact g.full j hj h5
      obtain ⟨u, u1, u2, u3, u4⟩ := close_ok r (t.without i).size (t := t.without i) (n := i + 1) ho hf gap rfl (by have := gap.short; show r < t.size; omega)
      have hc := cnt_set (H := t.hash) 0 (i := i) (n := t.size) (Nat.lt_succ_of_le h2)
      rw [ite_eq_right h0, ite_eq_left rfl, g.count] at hc
      have hul : u.len = t.len - 1 := u2.len
      refine ⟨some e, u, ?_, ⟨?_, u3, u4, ?_, ?_⟩, fun x => u2.exact fun j hj h5 => ?_, .gone (i := i) he hn (by omega) (fun o => u2.once fun a b _ _ _ _ x y z => ?_) fun h' e' => ?_⟩
      · simp only [h1, bind, Except.bind, ite_true, Tab.take, Tab.mark, ho, h2, he.2.2.2, true_and, pure, Except.pure]
        have hu : close (t.without i).size (t.without i) i (i + 1) = .ok u := u1
        simp only [Tab.without, ho] at hu
        rw [hu]
      · have a : u.own = t.own := u2.own
        have b : u.mask = t.mask := u2.mask
        rw [a, b]; exact g.shape
      · rw [u2.cnt, hul]
        show cnt (set t.hash i 0) t.size = _
        omega
      · have a : u.mask = t.mask := u2.mask
        have := g.room
        simp only [Tab.capacity, a] at this ⊢
        omega
      · simp only [Tab.without, set] at h5 ⊢
        by_cases hji : j = i
        · exact ite_eq_left hji
        · simp only [hji, ite_false] at h5 ⊢; exact x j hj h5
      · rw [hw] at x y; exact o _ _ _ _ _ _ x.2 y.2 z
      · rw [u2.holds]; simp only [hw]

theorem either_order_leaves_the_same (t : Tab K V) (i : Nat) :
    (do let (e, u) ← t.take i; let u ← u.mark i 0; return (e, u)) = (do let u ← t.mark i 0; u.take i) := by
  unfold Tab.take Tab.mark
  by_cases h : t.own = true ∧ i ≤ t.mask
  · simp only [ite_eq_left h, bind, Except.bind]
    cases t.entry i with
    | none => rfl
    | some e => simp only [ite_eq_left h]; rfl
  · simp only [ite_eq_right h, bind, Except.bind]

def Tab.swept (t : Tab K V) (i : Nat) : Tab K V :=
  { t with hash := fun j => if j < i then 0 else t.hash j, entry := fun j => if j < i ∧ t.hash j ≠ 0 then none else t.entry j }

theorem sweep_ok {t : Tab K V} (g : Loose t) : ∀ i, i ≤ t.size → ∃ out, sweep i t = .ok (out, t.swept i) ∧ Sound (t.swept i) ∧
    out.length = cnt t.hash i ∧ ∀ e, e ∈ out ↔ ∃ j h, j < i ∧ Holds t j h e := by
  intro i
  induction i with
  | zero =>
    intro _
    have : t.swept 0 = t := by simp [Tab.swept]
    exact ⟨[], by simp only [sweep, this], by rw [this]; exact g.sound, rfl, fun e => ⟨fun h => (by cases h), fun ⟨_, _, h, _⟩ => absurd h (by omega)⟩⟩
  | succ i ih =>
    intro hi
    have hm : i ≤ t.mask := by have : i + 1 ≤ t.mask + 1 := hi; omega
    obtain ⟨out, s1, _, s3, s4⟩ := ih (by omega)
    have hs : Sound (t.swept (i + 1)) := by
      refine ⟨fun j hj h => ?_, i, hm, ite_eq_left (by omega)⟩
      by_cases hji : j < i + 1
      · exact absurd (ite_eq_left hji) h
      · simp only [Tab.swept, hji, ite_false, false_and] at h ⊢; exact g.full j hj h
    have hi0 : (t.swept i).hash i = t.hash i := ite_eq_right (by omega)
    by_cases h0 : t.hash i = 0
    · have he : t.swept i = t.swept (i + 1) := by
        have a : (t.swept i).hash = (t.swept (i + 1)).hash := funext fun j => by
          simp only [Tab.swept]
          by_cases hj : j = i
          · subst hj; simp [h0]
          · simp only [show j < i + 1 ↔ j < i by omega]
        have b : (t.swept i).entry = (t.swept (i + 1)).entry := funext fun j => by
          simp only [Tab.swept]
          by_cases hj : j = i
          · subst hj; simp [h0]
          · simp only [show j < i + 1 ↔ j < i by omega]
        show Tab.mk t.own t.mask (t.swept i).hash (t.swept i).entry t.len = Tab.mk t.own t.mask (t.swept (i + 1)).hash (t.swept (i + 1)).entry t.len
        rw [a, b]
      refine ⟨out, ?_, hs, by simp only [cnt, h0, ite_true]; exact s3, fun e => (s4 e).trans ⟨fun ⟨j, h, a, b⟩ => ⟨j, h, by omega, b⟩, fun ⟨j, h, a, b⟩ => ⟨j, h, ?_, b⟩⟩⟩
      · rw [he] at s1 hi0
        simp only [sweep, s1, bind, Except.bind, hi0, h0, ite_true, pure, Except.pure]
      · by_cases hj : j = i
        · subst hj; exact absurd (b.2.2.1.symm.trans h0) b.2.1
        · omega
    · obtain ⟨e, he⟩ := g.full i hm h0
      have a : set (t.swept i).hash i 0 = (t.swept (i + 1)).hash := funext fun j => by
        simp only [set, Tab.swept]
        by_cases hj : j = i
        · subst hj; simp
        · simp only [hj, ite_false, show j < i + 1 ↔ j < i by omega]
      have b : set (t.swept i).entry i none = (t.swept (i + 1)).entry := funext fun j => by
        simp only [set, Tab.swept]
        by_cases hj : j = i
        · subst hj; simp [h0]
        · simp only [hj, ite_false, show j < i + 1 ↔ j < i by omega]
      have c : (t.swept i).entry i = some e := by simp [Tab.swept, he]
      have ho : t.own = true ∧ i ≤ t.mask := ⟨g.owned hm h0, hm⟩
      refine ⟨out ++ [e], ?_, hs, by simp only [cnt, h0, ite_false, List.length_append, s3]; rfl, fun e' => ?_⟩
      · have h1 : (t.swept i).mark i 0 = .ok (Tab.mk t.own t.mask (t.swept (i + 1)).hash (t.swept i).entry t.len) := by rw [← a]; exact ite_eq_left ho
        have h2 : (Tab.mk t.own t.mask (t.swept (i + 1)).hash (t.swept i).entry t.len).take i = .ok (e, t.swept (i + 1)) := by
          unfold Tab.take
          simp only [ite_eq_left ho, c, b]
          rfl
        simp only [sweep, s1, bind, Except.bind, hi0, h0, ite_false, h1, h2, pure, Except.pure]
      · rw [List.mem_append, s4, List.mem_singleton]
        constructor
        · rintro (⟨j, h, a, b⟩ | rfl)
          · exact ⟨j, h, by omega, b⟩
          · exact ⟨i, _, by omega, hm, h0, rfl, he⟩
        · rintro ⟨j, h, l, q⟩
          by_cases hj : j = i
          · subst hj; exact .inr (Option.some.inj (q.2.2.2.symm.trans he))
          · exact .inl ⟨j, h, by omega, q⟩

theorem clear_ok {t : Tab K V} (g : Good t) : ∃ out u, clear t = .ok (out, u) ∧ Good u ∧ (Exact t → Exact u) ∧ u.len = 0 ∧ (∀ i h e, ¬ Holds u i h e) ∧
    out.length = t.len ∧ ∀ e, e ∈ out ↔ ∃ i h, Holds t i h e := by
  unfold clear
  by_cases h0 : t.len = 0
  · exact ⟨[], t, ite_eq_left h0, g, id, h0, fun _ _ _ => holds_none g h0, h0.symm, fun e => ⟨fun h => (by cases h), fun ⟨_, _, h⟩ => absurd h (holds_none g h0)⟩⟩
  · obtain ⟨out, s1, _, s3, s4⟩ := sweep_ok g.loose t.size (Nat.le_refl _)
    have hz : ∀ i, i ≤ t.mask → (t.swept t.size).hash i = 0 := fun i hi => ite_eq_left (Nat.lt_succ_of_le hi)
    refine ⟨out, { t.swept t.size with len := 0 }, by rw [ite_eq_right h0]; simp only [s1, bind, Except.bind, pure, Except.pure],
      ⟨g.shape, fun i hi h => absurd (hz i hi) h, fun i hi h => absurd (hz i hi) h, cnt_zero.mpr fun i hi => hz i (Nat.le_of_lt_succ hi), Nat.zero_le _⟩,
      fun x i hi _ => ?_, rfl, fun i h e he => he.2.1 (he.2.2.1.symm.trans (hz i he.1)), s3.trans g.count,
      fun e => (s4 e).trans ⟨fun ⟨j, h, _, a⟩ => ⟨j, h, a⟩, fun ⟨j, h, a⟩ => ⟨j, h, Nat.lt_succ_of_le a.1, a⟩⟩⟩
    simp only [Tab.swept]
    by_cases h : t.hash i = 0
    · rw [ite_eq_right (by simp [h])]; exact x i hi h
    · exact ite_eq_left ⟨Nat.lt_succ_of_le hi, h⟩

inductive Op (K V : Type) where
  | insert (k : K) (v : V) (h : Nat) (is : Nat → K → Bool) (room : Bool)
  | remove (h : Nat) (is : Nat → K → Bool)
  | get (h : Nat) (is : Nat → K → Bool)
  | reserve (n : Nat) (room : Bool)
  | clear

inductive Reply (K V : Type) where
  | old (v : Option V)
  | gone (e : Option (K × V))
  | value (v : Option V)
  | made
  | refused
  | dropped (out : List (K × V))

def norm (h : Nat) : Nat := if h = 0 then 1 else h

theorem norm_ne (h : Nat) : norm h ≠ 0 := by unfold norm; split <;> omega

def Op.run (t : Tab K V) : Op K V → Except Fault (Reply K V × Tab K V)
  | .insert k v h is room => do match ← Hash.insert t k v (norm h) is room with
    | (some old, t) => return (.old old, t)
    | (none, t) => return (.refused, t)
  | .remove h is => do let (e, t) ← Hash.remove t (norm h) is; return (.gone e, t)
  | .get h is => do let v ← Hash.get t (norm h) is; return (.value v, t)
  | .reserve n room => do let (ok, t) ← Hash.reserve t n room; return (if ok = true then .made else .refused, t)
  | .clear => do let (out, t) ← Hash.clear t; return (.dropped out, t)

def runAll : List (Op K V) → Tab K V → Except Fault (List (Reply K V) × Tab K V)
  | [], t => .ok ([], t)
  | o :: os, t => do
    let (r, t) ← o.run t
    let (rs, t) ← runAll os t
    return (r :: rs, t)

theorem op_ok {t : Tab K V} (g : Good t) (x : Exact t) (o : Op K V) : ∃ r u, o.run t = .ok (r, u) ∧ Good u ∧ Exact u := by
  cases o with
  | insert k v h is room =>
    obtain ⟨r, u, h1, h2, h3, _⟩ := insert_ok g k v (norm_ne h) is room
    cases r with
    | none => exact ⟨_, u, by simp only [Op.run, h1, bind, Except.bind]; rfl, h2, h3 x⟩
    | some r => exact ⟨_, u, by simp only [Op.run, h1, bind, Except.bind]; rfl, h2, h3 x⟩
  | remove h is =>
    obtain ⟨r, u, h1, h2, h3, _⟩ := remove_ok g (norm h) is
    exact ⟨_, u, by simp only [Op.run, h1, bind, Except.bind]; rfl, h2, h3 x⟩
  | get h is =>
    obtain ⟨r, h1, _⟩ := get_ok g (norm h) is
    exact ⟨_, t, by simp only [Op.run, h1, bind, Except.bind]; rfl, g, x⟩
  | reserve n room =>
    obtain ⟨ok, u, h1, h2, _⟩ := reserve_ok g n room
    exact ⟨_, u, by simp only [Op.run, h1, bind, Except.bind]; rfl, h2.good, h2.exact x⟩
  | clear =>
    obtain ⟨out, u, h1, h2, h3, _⟩ := clear_ok g
    exact ⟨_, u, by simp only [Op.run, h1, bind, Except.bind]; rfl, h2, h3 x⟩

theorem all_ok : ∀ (os : List (Op K V)) {t : Tab K V}, Good t → Exact t → ∃ rs u, runAll os t = .ok (rs, u) ∧ Good u ∧ Exact u
  | [], t, g, x => ⟨[], t, rfl, g, x⟩
  | o :: os, t, g, x => by
    obtain ⟨r, u, h1, h2, h3⟩ := op_ok g x o
    obtain ⟨rs, w, h4, h5⟩ := all_ok os h2 h3
    exact ⟨r :: rs, w, by simp only [runAll, h1, h4, bind, Except.bind, pure, Except.pure], h5⟩

theorem any_run_is_defined_and_ends (os : List (Op K V)) : ∃ rs t, runAll os empty = .ok (rs, t) ∧ Good t ∧ Exact t := all_ok os good_empty exact_empty

theorem a_slot_holds_an_entry_exactly_when_its_hash_is_not_0 {os : List (Op K V)} {rs : List (Reply K V)} {t : Tab K V} (h : runAll os empty = .ok (rs, t))
    {i : Nat} (hi : i ≤ t.mask) : (t.entry i).isSome ↔ t.hash i ≠ 0 := by
  obtain ⟨_, _, h1, g, x⟩ := any_run_is_defined_and_ends os
  rw [h] at h1; cases h1
  constructor
  · intro h2 h3; rw [x i hi h3] at h2; cases h2
  · intro h2; obtain ⟨e, he⟩ := g.full i hi h2; rw [he]; rfl

theorem a_slot_is_empty {os : List (Op K V)} {rs : List (Reply K V)} {t : Tab K V} (h : runAll os empty = .ok (rs, t)) : ∃ i, i ≤ t.mask ∧ t.hash i = 0 := by
  obtain ⟨_, _, h1, g, _⟩ := any_run_is_defined_and_ends os
  rw [h] at h1; cases h1
  exact g.sound.free

theorem no_empty_slot_between_home_and_entry {os : List (Op K V)} {rs : List (Reply K V)} {t : Tab K V} (h : runAll os empty = .ok (rs, t))
    {i : Nat} (hi : i ≤ t.mask) (h0 : t.hash i ≠ 0) : ∀ c, c < dist t.size (t.hash i) i → t.hash ((t.hash i + c) % t.size) ≠ 0 := by
  obtain ⟨_, _, h1, g, _⟩ := any_run_is_defined_and_ends os
  rw [h] at h1; cases h1
  obtain ⟨d, h2, h3, h4⟩ := g.path i hi h0
  rw [dist_is h2 (h3.trans (Nat.mod_eq_of_lt (Nat.lt_succ_of_le hi)).symm)]
  exact h4

theorem the_empty_map_is_never_written {t : Tab K V} (h : t.own = false) (i : Nat) :
    (∀ x, t.mark i x = .error .undefined) ∧ (∀ e, t.put i e = .error .undefined) ∧ (∀ v, t.trade i v = .error .undefined) ∧ t.take i = .error .undefined := by
  simp [Tab.mark, Tab.put, Tab.trade, Tab.take, h]

section Lawful

variable [DecidableEq K]

def same (k : K) : Nat → K → Bool := fun _ k' => decide (k' = k)

def upd (M : K → Option V) (k : K) (x : Option V) : K → Option V := fun j => if j = k then x else M j

structure Stands (H : K → Nat) (t : Tab K V) (M : K → Option V) : Prop where
  good : Good t
  exact : Exact t
  once : Once t
  shows : ∀ h k v, (∃ i, Holds t i h (k, v)) ↔ h = norm (H k) ∧ M k = some v

variable {H : K → Nat} {t : Tab K V} {M : K → Option V}

omit [DecidableEq K] in
theorem empty_stands : Stands H (empty : Tab K V) (fun _ => none) := by
  refine ⟨good_empty, exact_empty, ?_, fun h k v => ⟨?_, fun ⟨_, h⟩ => by cases h⟩⟩
  · rintro _ _ _ _ _ _ ⟨_, a, a', _⟩; exact absurd a'.symm a
  · rintro ⟨_, _, a, a', _⟩; exact absurd a'.symm a

theorem miss_none (s : Stands H t M) {k : K} (h : Miss t (norm (H k)) (same k)) : M k = none := by
  cases hm : M k with
  | none => rfl
  | some v =>
    obtain ⟨i, hi⟩ := (s.shows (norm (H k)) k v).mpr ⟨rfl, hm⟩
    obtain ⟨n, hn⟩ := h i _ hi
    simp [same] at hn

theorem get_is (s : Stands H t M) (k : K) : get t (norm (H k)) (same k) = .ok (M k) := by
  obtain ⟨r, h1, h2, h3⟩ := get_ok s.good (norm (H k)) (same k)
  rw [h1]
  cases r with
  | none => rw [miss_none s (h2 rfl)]
  | some v =>
    obtain ⟨i, k', h4, n, h5⟩ := h3 v rfl
    have : k' = k := by simpa [same] using h5
    subst this
    rw [((s.shows _ _ _).mp ⟨i, h4⟩).2]

theorem insert_is (s : Stands H t M) (k : K) (v : V) (room : Bool) : ∃ r u, insert t k v (norm (H k)) (same k) room = .ok (r, u) ∧
    ((r = none ∧ u = t ∧ room = false ∧ M k = none) ∨ (r = some (M k) ∧ Stands H u (upd M k (some v)))) := by
  obtain ⟨r, u, h1, h2, h3, h4⟩ := insert_ok s.good k v (norm_ne (H k)) (same k) room
  refine ⟨r, u, h1, ?_⟩
  cases h4 with
  | refused a _ c => exact .inl ⟨rfl, rfl, a, miss_none s c⟩
  | @traded i k₀ old _ a b c d e =>
    obtain ⟨n, b⟩ := b
    have : k₀ = k := by simpa [same] using b
    subst this
    refine .inr ⟨by rw [((s.shows _ _ _).mp ⟨i, a⟩).2], h2, h3 s.exact, d s.once, fun h k' v' => ?_⟩
    rw [e]
    simp only [upd, Prod.mk.injEq]
    by_cases hk : k' = k₀
    · subst hk
      simp only [true_and, ite_true, Option.some.injEq]
      constructor
      · rintro (⟨a1, a2⟩ | ⟨j, a1, a2⟩)
        · exact ⟨a1, a2.symm⟩
        · exact absurd (s.once _ _ _ _ _ _ a2 a rfl) a1
      · rintro ⟨a1, a2⟩; exact .inl ⟨a1, a2.symm⟩
    · simp only [hk, false_and, and_false, false_or, ite_false]
      rw [← s.shows]
      constructor
      · rintro ⟨j, _, a2⟩; exact ⟨j, a2⟩
      · rintro ⟨j, a2⟩
        refine ⟨j, ?_, a2⟩
        rintro rfl
        have := a2.2.2.2.symm.trans a.2.2.2
        cases this; exact hk rfl
  | added a b c d =>
    have hm := miss_none s a
    refine .inr ⟨by rw [hm], h2, h3 s.exact, c s.once fun j h' e' hj hk => ?_, fun h k' v' => ?_⟩
    · have := ((s.shows h' e'.1 e'.2).mp ⟨j, hj⟩).2
      rw [hk, hm] at this; cases this
    · rw [d, s.shows]
      simp only [upd, Prod.mk.injEq]
      by_cases hk : k' = k
      · subst hk
        simp only [true_and, ite_true, Option.some.injEq, hm, reduceCtorEq, and_false, or_false]
        exact and_congr_right fun _ => eq_comm
      · simp only [hk, false_and, and_false, false_or, ite_false]

theorem remove_is (s : Stands H t M) (k : K) : ∃ u, remove t (norm (H k)) (same k) = .ok ((M k).map (k, ·), u) ∧ Stands H u (upd M k none) := by
  obtain ⟨r, u, h1, h2, h3, h4⟩ := remove_ok s.good (norm (H k)) (same k)
  cases h4 with
  | absent a =>
    have hm := miss_none s a
    refine ⟨t, by rw [h1, hm]; rfl, s.good, s.exact, s.once, fun h k' v' => ?_⟩
    rw [s.shows, upd]
    by_cases hk : k' = k
    · subst hk; simp only [ite_true, hm]
    · simp only [hk, ite_false]
  | @gone i e _ a b c d f =>
    obtain ⟨n, b⟩ := b
    obtain ⟨k₀, v⟩ := e
    have : k₀ = k := by simpa [same] using b
    subst this
    have hm := ((s.shows _ _ _).mp ⟨i, a⟩).2
    refine ⟨u, by rw [h1, hm]; rfl, h2, h3 s.exact, d s.once, fun h k' v' => ?_⟩
    rw [f, upd]
    by_cases hk : k' = k₀
    · subst hk
      simp only [ite_true, reduceCtorEq, and_false, iff_false]
      rintro ⟨j, a1, a2⟩
      exact a1 (s.once _ _ _ _ _ _ a2 a rfl)
    · simp only [hk, ite_false]
      rw [← s.shows]
      constructor
      · rintro ⟨j, _, a2⟩; exact ⟨j, a2⟩
      · rintro ⟨j, a2⟩
        refine ⟨j, ?_, a2⟩
        rintro rfl
        have := a2.2.2.2.symm.trans a.2.2.2
        cases this; exact hk rfl

omit [DecidableEq K] in
theorem keeps_is {u : Tab K V} (s : Stands H t M) (h : Keeps t u) : Stands H u M :=
  ⟨h.good, h.exact s.exact, h.once s.once, fun a k v => (h.holds a (k, v)).trans (s.shows a k v)⟩

omit [DecidableEq K] in
theorem clear_is (s : Stands H t M) : ∃ out u, clear t = .ok (out, u) ∧ Stands H u (fun _ => none) ∧ out.length = t.len ∧
    ∀ k v, (k, v) ∈ out ↔ M k = some v := by
  obtain ⟨out, u, h1, h2, h3, _, h5, h6, h7⟩ := clear_ok s.good
  refine ⟨out, u, h1, ⟨h2, h3 s.exact, fun _ _ _ _ _ _ a => absurd a (h5 _ _ _), fun h k v => ⟨fun ⟨i, a⟩ => absurd a (h5 _ _ _), fun ⟨_, a⟩ => by cases a⟩⟩, h6, fun k v => ?_⟩
  rw [h7]
  constructor
  · rintro ⟨i, h, a⟩; exact ((s.shows _ _ _).mp ⟨i, a⟩).2
  · intro a; obtain ⟨i, hi⟩ := (s.shows _ _ _).mpr ⟨rfl, a⟩; exact ⟨i, _, hi⟩

theorem get_after_insert (s : Stands H t M) {k : K} {v : V} {room : Bool} {old : Option V} {u : Tab K V}
    (h : insert t k v (norm (H k)) (same k) room = .ok (some old, u)) (k' : K) :
    get u (norm (H k')) (same k') = .ok (if k' = k then some v else M k') := by
  obtain ⟨r, w, h1, h2⟩ := insert_is s k v room
  rw [h] at h1; cases h1
  rcases h2 with ⟨h2, _⟩ | ⟨_, h2⟩
  · cases h2
  · exact get_is h2 k'

theorem get_after_remove (s : Stands H t M) {k : K} {e : Option (K × V)} {u : Tab K V} (h : remove t (norm (H k)) (same k) = .ok (e, u)) (k' : K) :
    get u (norm (H k')) (same k') = .ok (if k' = k then none else M k') := by
  obtain ⟨w, h1, h2⟩ := remove_is s k
  rw [h] at h1; cases h1
  exact get_is h2 k'

theorem get_after_rehash (s : Stands H t M) {b : Nat} (hb : 3 ≤ b) (hl : t.len ≤ maxLoad (2 ^ b)) : ∃ o u, rehash t (2 ^ b) = .ok (o, u) ∧
    ∀ k, get u (norm (H k)) (same k) = .ok (M k) := by
  obtain ⟨o, u, h1, h2, _⟩ := rehash_ok s.good hb hl
  exact ⟨o, u, h1, get_is (keeps_is s h2)⟩

inductive Call (K V : Type) where
  | insert (k : K) (v : V) (room : Bool)
  | remove (k : K)
  | get (k : K)
  | reserve (n : Nat) (room : Bool)
  | clear

def Call.op (H : K → Nat) : Call K V → Op K V
  | .insert k v room => .insert k v (H k) (same k) room
  | .remove k => .remove (H k) (same k)
  | .get k => .get (H k) (same k)
  | .reserve n room => .reserve n room
  | .clear => .clear

inductive Does : Call K V → (K → Option V) → Reply K V → (K → Option V) → Prop
  | insert {k v room} {A : K → Option V} : Does (.insert k v room) A (.old (A k)) (upd A k (some v))
  | full {k v} {A : K → Option V} : A k = none → Does (.insert k v false) A .refused A
  | remove {k} {A : K → Option V} : Does (.remove k) A (.gone ((A k).map (k, ·))) (upd A k none)
  | get {k} {A : K → Option V} : Does (.get k) A (.value (A k)) A
  | reserve {n room} {A : K → Option V} : Does (.reserve n room) A .made A
  | small {n} {A : K → Option V} : Does (.reserve n false) A .refused A
  | clear {out} {A : K → Option V} : (∀ k v, (k, v) ∈ out ↔ A k = some v) → Does .clear A (.dropped out) (fun _ => none)

inductive DoesAll : List (Call K V) → (K → Option V) → List (Reply K V) → (K → Option V) → Prop
  | nil {A : K → Option V} : DoesAll [] A [] A
  | cons {c : Call K V} {cs r rs} {A B C : K → Option V} : Does c A r B → DoesAll cs B rs C → DoesAll (c :: cs) A (r :: rs) C

theorem call_is (s : Stands H t M) (c : Call K V) : ∃ r u M', (c.op H).run t = .ok (r, u) ∧ Does c M r M' ∧ Stands H u M' := by
  cases c with
  | insert k v room =>
    obtain ⟨r, u, h1, h2⟩ := insert_is s k v room
    rcases h2 with ⟨rfl, rfl, rfl, h2⟩ | ⟨rfl, h2⟩
    · exact ⟨_, u, _, by simp only [Call.op, Op.run, h1, bind, Except.bind]; rfl, .full h2, s⟩
    · exact ⟨_, u, _, by simp only [Call.op, Op.run, h1, bind, Except.bind]; rfl, .insert, h2⟩
  | remove k =>
    obtain ⟨u, h1, h2⟩ := remove_is s k
    exact ⟨_, u, _, by simp only [Call.op, Op.run, h1, bind, Except.bind]; rfl, .remove, h2⟩
  | get k => exact ⟨_, t, _, by simp only [Call.op, Op.run, get_is s k, bind, Except.bind]; rfl, .get, s⟩
  | reserve n room =>
    obtain ⟨ok, u, h1, h2, _, h4⟩ := reserve_ok s.good n room
    cases ok with
    | true => exact ⟨.made, u, _, by simp only [Call.op, Op.run, h1, bind, Except.bind]; rfl, .reserve, keeps_is s h2⟩
    | false =>
      obtain ⟨rfl, rfl⟩ := h4 rfl
      exact ⟨.refused, u, _, by simp only [Call.op, Op.run, h1, bind, Except.bind]; rfl, .small, s⟩
  | clear =>
    obtain ⟨out, u, h1, h2, _, h4⟩ := clear_is s
    exact ⟨_, u, _, by simp only [Call.op, Op.run, h1, bind, Except.bind]; rfl, .clear h4, h2⟩

theorem calls_are : ∀ (cs : List (Call K V)) {t : Tab K V} {M : K → Option V}, Stands H t M →
    ∃ rs u M', runAll (cs.map (Call.op H)) t = .ok (rs, u) ∧ DoesAll cs M rs M' ∧ Stands H u M'
  | [], t, M, s => ⟨[], t, M, rfl, .nil, s⟩
  | c :: cs, t, M, s => by
    obtain ⟨r, u, M', h1, h2, h3⟩ := call_is s c
    obtain ⟨rs, w, M'', h4, h5, h6⟩ := calls_are cs h3
    exact ⟨r :: rs, w, M'', by simp only [List.map_cons, runAll, h1, h4, bind, Except.bind, pure, Except.pure], .cons h2 h5, h6⟩

theorem the_table_is_the_map (H : K → Nat) (cs : List (Call K V)) :
    ∃ rs t M, runAll (cs.map (Call.op H)) empty = .ok (rs, t) ∧ DoesAll cs (fun _ => none) rs M ∧ Stands H t M := calls_are cs empty_stands

end Lawful

end Core.Hash

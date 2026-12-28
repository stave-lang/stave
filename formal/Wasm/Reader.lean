set_option autoImplicit false

namespace Wasm

structure Fault where
  place : Nat
  why : String
deriving Repr, DecidableEq

def Reader (α : Type) : Type := ByteArray → Nat → Except Fault (α × Nat)

namespace Reader

variable {α β : Type}

@[inline] protected def pure (a : α) : Reader α := fun _ p => .ok (a, p)

@[inline] protected def bind (r : Reader α) (f : α → Reader β) : Reader β := fun b p =>
  match r b p with
  | .ok (a, q) => f a b q
  | .error e => .error e

instance : Monad Reader where
  pure := Reader.pure
  bind := Reader.bind

def fail (why : String) : Reader α := fun _ p => .error ⟨p, why⟩

def failAt (p : Nat) (why : String) : Reader α := fun _ _ => .error ⟨p, why⟩

def place : Reader Nat := fun _ p => .ok (p, p)

@[inline] def byte : Reader UInt8 := fun b p =>
  if h : p < b.size then .ok (b[p], p + 1) else .error ⟨p, "the file ends here"⟩

def bytes (n : Nat) : Reader ByteArray := fun b p =>
  if n = 0 ∨ p + n ≤ b.size then .ok (b.extract p (p + n), p + n) else .error ⟨p, "the file ends before the bytes counted here"⟩

def exactly (x : UInt8) (what : String) : Reader Unit := do
  let p ← place
  let y ← byte
  if y = x then pure () else failAt p s!"byte {y} where {what} is expected"

def unsigned : Nat → Nat → Reader Nat
  | 0, _ => fail "a number with too many bytes"
  | k + 1, w => do
    let p ← place
    let c ← byte
    let c := c.toNat
    if c < 128 then if c < 2 ^ w then pure c else failAt p "a number with unused bits set"
    else if w ≤ 7 then failAt p "a number with too many bytes"
    else do
      let m ← unsigned k (w - 7)
      pure (128 * m + (c - 128))

def signed : Nat → Nat → Reader Int
  | 0, _ => fail "a number with too many bytes"
  | k + 1, w => do
    let p ← place
    let c ← byte
    let c := c.toNat
    if c < 64 then if c < 2 ^ (w - 1) then pure (c : Int) else failAt p "a number with unused bits set"
    else if c < 128 then if 128 - 2 ^ (w - 1) ≤ c then pure ((c : Int) - 128) else failAt p "a number with unused bits set"
    else if w ≤ 7 then failAt p "a number with too many bytes"
    else do
      let m ← signed k (w - 7)
      pure (128 * m + ((c : Int) - 128))

def u32 : Reader Nat := unsigned 5 32

def little : Nat → Reader Nat
  | 0 => pure 0
  | n + 1 => do
    let c ← byte
    let m ← little n
    pure (c.toNat + 256 * m)

def many (r : Reader α) : Nat → Array α → Reader (Array α)
  | 0, acc => pure acc
  | n + 1, acc => do
    let a ← r
    many r n (acc.push a)

def vec (r : Reader α) : Reader (Array α) := do
  let n ← u32
  many r n #[]

def upTo (r : Reader α) (stop : Nat) : Nat → Array α → Reader (Array α)
  | 0, acc => fun _ p => if p = stop then .ok (acc, p) else .error ⟨p, "the code is longer than its size"⟩
  | n + 1, acc => fun b p =>
    if p = stop then .ok (acc, p)
    else match r b p with
      | .ok (a, q) => upTo r stop n (acc.push a) b q
      | .error e => .error e

def sized (r : Nat → Reader α) : Reader α := fun b p =>
  match u32 b p with
  | .error e => .error e
  | .ok (n, q) =>
    if q + n ≤ b.size then
      match r (q + n) b q with
      | .error e => .error e
      | .ok (a, e) => if e = q + n then .ok (a, e) else .error ⟨p, "the size does not fit the contents"⟩
    else .error ⟨p, "the size goes past the end of the file"⟩

def part (id : UInt8) (r : Nat → Reader α) : Reader (Option α) := fun b p =>
  if h : p < b.size then
    if b[p] = id then
      match sized r b (p + 1) with
      | .ok (a, q) => .ok (some a, q)
      | .error e => .error e
    else .ok (none, p)
  else .ok (none, p)

end Reader

namespace Writer

def unsigned : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => if n < 128 then [UInt8.ofNat n] else UInt8.ofNat (n % 128 + 128) :: unsigned k (n / 128)

def signed : Nat → Int → List UInt8
  | 0, _ => []
  | k + 1, z =>
    if -64 ≤ z ∧ z < 64 then [UInt8.ofNat (z % 128).toNat]
    else UInt8.ofNat ((z % 128).toNat + 128) :: signed k (z / 128)

def u32 (n : Nat) : List UInt8 := unsigned 5 n

def little : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => UInt8.ofNat (n % 256) :: little k (n / 256)

def vec {α : Type} (f : α → List UInt8) (xs : List α) : List UInt8 := u32 xs.length ++ xs.flatMap f

def sized (bs : List UInt8) : List UInt8 := u32 bs.length ++ bs

def part (id : UInt8) : Option (List UInt8) → List UInt8
  | none => []
  | some bs => id :: sized bs

end Writer

def At (b : ByteArray) (p : Nat) (bs : List UInt8) : Prop := bs <+: b.data.toList.drop p

theorem At.append {b : ByteArray} {p : Nat} {xs ys : List UInt8} (h : At b p (xs ++ ys)) :
    At b p xs ∧ At b (p + xs.length) ys := by
  obtain ⟨t, ht⟩ := h
  refine ⟨⟨ys ++ t, by rw [← ht, List.append_assoc]⟩, ⟨t, ?_⟩⟩
  rw [← List.drop_drop, ← ht, List.append_assoc, List.drop_left]

theorem At.cons {b : ByteArray} {p : Nat} {x : UInt8} {xs : List UInt8} (h : At b p (x :: xs)) :
    At b p [x] ∧ At b (p + 1) xs := At.append (xs := [x]) h

theorem At.lt {b : ByteArray} {p : Nat} {bs : List UInt8} (h : At b p bs) (hn : bs ≠ []) : p + bs.length ≤ b.size := by
  have := h.length_le
  rw [List.length_drop, Array.length_toList (xs := b.data)] at this
  have hp : 0 < bs.length := List.length_pos_iff.mpr hn
  change _ ≤ b.data.size
  omega

theorem At.get {b : ByteArray} {p : Nat} {x : UInt8} (h : At b p [x]) (hp : p < b.size) : b[p] = x := by
  obtain ⟨t, ht⟩ := h
  have : (b.data.toList.drop p)[0]? = some x := by rw [← ht]; rfl
  rw [List.getElem?_drop] at this
  simp only [Nat.add_zero, Array.getElem?_toList] at this
  rw [Array.getElem?_eq_some_iff] at this
  exact this.2

def Reads {α : Type} (r : Reader α) (bs : List UInt8) (a : α) : Prop :=
  ∀ b p, At b p bs → r b p = .ok (a, p + bs.length)

namespace Reads

variable {α β : Type}

theorem pure (a : α) : Reads (Pure.pure a) [] a := fun _ _ _ => rfl

theorem bind {r : Reader α} {f : α → Reader β} {xs ys : List UInt8} {a : α} {c : β}
    (h : Reads r xs a) (k : Reads (f a) ys c) : Reads (r >>= f) (xs ++ ys) c := by
  intro b p hb
  have hb := hb.append
  show Reader.bind r f b p = _
  unfold Reader.bind
  rw [h b p hb.1]
  dsimp only
  rw [k b _ hb.2, List.length_append, Nat.add_assoc]

theorem last {r : Reader α} {f : α → Reader β} {xs : List UInt8} {a : α} {c : β}
    (h : Reads r xs a) (k : Reads (f a) [] c) : Reads (r >>= f) xs c := by
  have := h.bind k
  rwa [List.append_nil] at this

theorem place {f : Nat → Reader β} {bs : List UInt8} {c : β} (h : ∀ p, Reads (f p) bs c) :
    Reads (Reader.place >>= f) bs c := fun b p hb => h p b p hb

theorem byte (x : UInt8) : Reads Reader.byte [x] x := by
  intro b p h
  have hp : p < b.size := by exact h.lt (by simp)
  unfold Reader.byte
  rw [dite_eq_left hp, h.get hp]
  rfl

theorem head {f : UInt8 → Reader β} {x : UInt8} {ys : List UInt8} {c : β} (k : Reads (f x) ys c) :
    Reads (Reader.byte >>= f) (x :: ys) c := (byte x).bind k

theorem exactly (x : UInt8) (what : String) : Reads (Reader.exactly x what) [x] () := by
  unfold Reader.exactly
  refine .place fun p => .last (.byte x) ?_
  rw [ite_eq_left rfl]
  exact .pure ()

theorem bytes (bs : List UInt8) : Reads (Reader.bytes bs.length) bs ⟨bs.toArray⟩ := by
  intro b p h
  unfold Reader.bytes
  have hs : bs.length = 0 ∨ p + bs.length ≤ b.size := by
    by_cases hn : bs = []
    · exact .inl (by simp [hn])
    · exact .inr (h.lt hn)
  rw [ite_eq_left hs]
  obtain ⟨t, ht⟩ := h
  have : b.extract p (p + bs.length) = ⟨bs.toArray⟩ := by
    apply ByteArray.ext
    rw [ByteArray.data_extract]
    apply Array.ext'
    rw [Array.toList_extract]
    show List.extract _ _ _ = _
    rw [List.extract_eq_take_drop, ← ht]
    simp
  rw [this]

theorem unsigned (k : Nat) : ∀ (w n : Nat), n < 2 ^ w → w ≤ 7 * k → 0 < k → Reads (Reader.unsigned k w) (Writer.unsigned k n) n := by
  induction k with
  | zero => intro w n _ _ h; omega
  | succ k ih =>
    intro w n hn hw _
    unfold Reader.unsigned Writer.unsigned
    refine .place fun p => ?_
    by_cases h : n < 128
    · rw [ite_eq_left h]
      refine .last (.byte _) ?_
      have e : (UInt8.ofNat n).toNat = n := by rw [UInt8.toNat_ofNat']; omega
      simp only [e, ite_eq_left h, ite_eq_left hn]
      exact .pure n
    · rw [ite_eq_right h]
      refine .head ?_
      have e : (UInt8.ofNat (n % 128 + 128)).toNat = n % 128 + 128 := by rw [UInt8.toNat_ofNat']; omega
      have h7 : 7 < w := by
        rcases Nat.lt_or_ge 7 w with h7 | h7
        · exact h7
        · have := Nat.pow_le_pow_right (show 0 < 2 by omega) h7
          omega
      have hk : 0 < k := by omega
      have hp : 2 ^ w = 128 * 2 ^ (w - 7) := by
        rw [show w = 7 + (w - 7) by omega, Nat.pow_add]; simp
      simp only [e, ite_eq_right (show ¬ n % 128 + 128 < 128 by omega), ite_eq_right (show ¬ w ≤ 7 by omega)]
      refine .last (ih (w - 7) (n / 128) (by omega) (by omega) hk) ?_
      have : 128 * (n / 128) + (n % 128 + 128 - 128) = n := by omega
      rw [this]
      exact .pure n

theorem signed (k : Nat) : ∀ (w : Nat) (z : Int), -(2 ^ (w - 1) : Nat) ≤ z → z < (2 ^ (w - 1) : Nat) → w ≤ 7 * k → 0 < k → 0 < w →
    Reads (Reader.signed k w) (Writer.signed k z) z := by
  induction k with
  | zero => intro w n _ _ _ h; omega
  | succ k ih =>
    intro w z h1 h2 hw _ h0
    unfold Reader.signed Writer.signed
    refine .place fun p => ?_
    by_cases h : -64 ≤ z ∧ z < 64
    · rw [ite_eq_left h]
      refine .last (.byte _) ?_
      have e : (UInt8.ofNat (z % 128).toNat).toNat = (z % 128).toNat := by rw [UInt8.toNat_ofNat']; omega
      simp only [e]
      by_cases hz : 0 ≤ z
      · rw [ite_eq_left (show (z % 128).toNat < 64 by omega), ite_eq_left (show (z % 128).toNat < 2 ^ (w - 1) by omega)]
        have : (((z % 128).toNat : Nat) : Int) = z := by omega
        rw [this]
        exact .pure z
      · rw [ite_eq_right (show ¬ (z % 128).toNat < 64 by omega), ite_eq_left (show (z % 128).toNat < 128 by omega),
          ite_eq_left (show 128 - 2 ^ (w - 1) ≤ (z % 128).toNat by omega)]
        have : (((z % 128).toNat : Nat) : Int) - 128 = z := by omega
        rw [this]
        exact .pure z
    · rw [ite_eq_right h]
      refine .head ?_
      have e : (UInt8.ofNat ((z % 128).toNat + 128)).toNat = (z % 128).toNat + 128 := by rw [UInt8.toNat_ofNat']; omega
      have h7 : 7 < w := by
        rcases Nat.lt_or_ge 7 w with h7 | h7
        · exact h7
        · have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show w - 1 ≤ 6 by omega)
          omega
      have hk : 0 < k := by omega
      have hp : 2 ^ (w - 1) = 128 * 2 ^ (w - 7 - 1) := by
        rw [show w - 1 = 7 + (w - 7 - 1) by omega, Nat.pow_add]
      simp only [e, ite_eq_right (show ¬ (z % 128).toNat + 128 < 64 by omega),
        ite_eq_right (show ¬ (z % 128).toNat + 128 < 128 by omega), ite_eq_right (show ¬ w ≤ 7 by omega)]
      refine .last (ih (w - 7) (z / 128) (by omega) (by omega) (by omega) hk (by omega)) ?_
      have : 128 * (z / 128) + ((((z % 128).toNat + 128 : Nat) : Int) - 128) = z := by omega
      rw [this]
      exact .pure z

theorem u32 {n : Nat} (h : n < 2 ^ 32) : Reads Reader.u32 (Writer.u32 n) n :=
  unsigned 5 32 n h (by omega) (by omega)

theorem little (k : Nat) : ∀ n, n < 256 ^ k → Reads (Reader.little k) (Writer.little k n) n := by
  induction k with
  | zero => intro n h; have : n = 0 := by simpa using h
            subst this; exact .pure 0
  | succ k ih =>
    intro n h
    unfold Reader.little Writer.little
    refine .head ?_
    have e : (UInt8.ofNat (n % 256)).toNat = n % 256 := by rw [UInt8.toNat_ofNat']; omega
    have hp : 256 ^ (k + 1) = 256 * 256 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    refine .last (ih (n / 256) (by omega)) ?_
    rw [e, show n % 256 + 256 * (n / 256) = n by omega]
    exact .pure n

theorem many {r : Reader α} {f : α → List UInt8} (xs : List α) (h : ∀ x ∈ xs, Reads r (f x) x) :
    ∀ acc : Array α, Reads (Reader.many r xs.length acc) (xs.flatMap f) (acc ++ xs.toArray) := by
  induction xs with
  | nil => intro acc; rw [show acc ++ ([] : List α).toArray = acc by simp]; exact .pure acc
  | cons x xs ih =>
    intro acc
    unfold Reader.many
    rw [List.flatMap_cons]
    refine (h x (by simp)).bind ?_
    have := ih (fun y hy => h y (by simp [hy])) (acc.push x)
    rwa [show acc.push x ++ xs.toArray = acc ++ (x :: xs).toArray by simp] at this

theorem vec {r : Reader α} {f : α → List UInt8} (xs : List α) (hn : xs.length < 2 ^ 32) (h : ∀ x ∈ xs, Reads r (f x) x) :
    Reads (Reader.vec r) (Writer.vec f xs) xs.toArray := by
  refine (u32 hn).bind ?_
  have := many xs h #[]
  rwa [show #[] ++ xs.toArray = xs.toArray by simp] at this

theorem upTo {r : Reader α} {f : α → List UInt8} (xs : List α) (h : ∀ x ∈ xs, Reads r (f x) x) (hf : ∀ x ∈ xs, f x ≠ []) :
    ∀ (n : Nat) (acc : Array α) (b : ByteArray) (p : Nat), At b p (xs.flatMap f) → xs.length ≤ n →
      Reader.upTo r (p + (xs.flatMap f).length) n acc b p = .ok (acc ++ xs.toArray, p + (xs.flatMap f).length) := by
  induction xs with
  | nil =>
    intro n acc b p _ _
    cases n <;> simp [Reader.upTo]
  | cons x xs ih =>
    intro n acc b p hb hn
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [List.flatMap_cons] at hb ⊢
      have hx : 0 < (f x).length := List.length_pos_iff.mpr (hf x (by simp))
      have hb := hb.append
      unfold Reader.upTo
      rw [ite_eq_right (by rw [List.length_append]; omega), h x (by simp) b p hb.1]
      dsimp only
      have := ih (fun y hy => h y (by simp [hy])) (fun y hy => hf y (by simp [hy])) n (acc.push x) b _ hb.2 (by simpa using hn)
      rw [List.length_append, ← Nat.add_assoc, this]
      simp

theorem sized {r : Nat → Reader α} {bs : List UInt8} {a : α} (hn : bs.length < 2 ^ 32)
    (h : ∀ b p, At b p bs → r (p + bs.length) b p = .ok (a, p + bs.length)) : Reads (Reader.sized r) (Writer.sized bs) a := by
  intro b p hb
  unfold Writer.sized at hb ⊢
  have hne : Writer.u32 bs.length ++ bs ≠ [] := by
    unfold Writer.u32 Writer.unsigned
    split <;> simp
  have hl := hb.lt hne
  rw [List.length_append] at hl ⊢
  have hb := hb.append
  unfold Reader.sized
  rw [u32 hn b p hb.1]
  dsimp only
  rw [ite_eq_left (by omega), h b _ hb.2]
  dsimp only
  rw [ite_eq_left rfl, Nat.add_assoc]

end Reads

def Ends (b : ByteArray) (p : Nat) (bs : List UInt8) : Prop := p ≤ b.size ∧ b.data.toList.drop p = bs

theorem Ends.at {b : ByteArray} {p : Nat} {bs cs : List UInt8} (h : Ends b p (bs ++ cs)) : At b p bs := ⟨cs, h.2.symm⟩

theorem Ends.size {b : ByteArray} {p : Nat} {bs : List UInt8} (h : Ends b p bs) : p + bs.length = b.size := by
  have := congrArg List.length h.2
  rw [List.length_drop, Array.length_toList (xs := b.data)] at this
  have hp := h.1
  change _ = b.data.size
  change p ≤ b.data.size at hp
  omega

theorem Ends.skip {b : ByteArray} {p : Nat} {bs cs : List UInt8} (h : Ends b p (bs ++ cs)) : Ends b (p + bs.length) cs := by
  refine ⟨by have := h.size; rw [List.length_append] at this; omega, ?_⟩
  rw [← List.drop_drop, h.2, List.drop_left]

theorem Reads.ends {α : Type} {r : Reader α} {bs cs : List UInt8} {a : α} {b : ByteArray} {p : Nat} (h : Reads r bs a)
    (hb : Ends b p (bs ++ cs)) : r b p = .ok (a, p + bs.length) ∧ Ends b (p + bs.length) cs := ⟨h b p hb.at, hb.skip⟩

def Writer.parts : List (UInt8 × Option (List UInt8)) → List UInt8
  | [] => []
  | (id, w) :: l => Writer.part id w ++ parts l

theorem Writer.parts_head (l : List (UInt8 × Option (List UInt8))) (x : UInt8) (xs : List UInt8)
    (h : Writer.parts l = x :: xs) : x ∈ l.map (·.1) := by
  induction l with
  | nil => simp [Writer.parts] at h
  | cons c l ih =>
    obtain ⟨id, w⟩ := c
    cases w with
    | none => simp only [Writer.parts, Writer.part, List.nil_append] at h; simp [ih h]
    | some w => simp only [Writer.parts, Writer.part, List.cons_append, List.cons.injEq] at h; simp [h.1]

def PartOf {α : Type} (r : Nat → Reader α) : Option (List UInt8) → Option α → Prop
  | none, none => True
  | some bs, some a => Reads (Reader.sized r) (Writer.sized bs) a
  | _, _ => False

theorem Reads.part {α : Type} {r : Nat → Reader α} {id : UInt8} {w : Option (List UInt8)} {a : Option α}
    {l : List (UInt8 × Option (List UInt8))} {b : ByteArray} {p : Nat}
    (hb : Ends b p (Writer.parts ((id, w) :: l))) (hid : id ∉ l.map (·.1))
    (hw : PartOf r w a) :
    ∃ q, Reader.part id r b p = .ok (a, q) ∧ Ends b q (Writer.parts l) := by
  unfold Reader.part
  match w, a, hw with
  | none, none, _ =>
    refine ⟨p, ?_, hb⟩
    have hb : Ends b p (Writer.parts l) := hb
    by_cases hp : p < b.size
    · rw [dite_eq_left hp]
      cases hl : Writer.parts l with
      | nil => have := hb.size; rw [hl] at this; simp at this; omega
      | cons x xs =>
        have hx := Writer.parts_head l x xs hl
        rw [hl] at hb
        have : b[p] = x := (Ends.at (bs := [x]) hb).get hp
        have hne : ¬ x = id := by rintro rfl; exact hid hx
        rw [this, ite_eq_right hne]
    · rw [dite_eq_right hp]
  | some bs, some a, h =>
    have hb : Ends b p ([id] ++ (Writer.sized bs ++ Writer.parts l)) := hb
    have hp : p < b.size := hb.at.lt (by simp)
    rw [dite_eq_left hp, hb.at.get hp, ite_eq_left rfl]
    have := Reads.ends (r := Reader.sized r) h hb.skip
    have e : Reader.sized r b (p + 1) = .ok (a, p + 1 + (Writer.sized bs).length) := this.1
    exact ⟨p + 1 + (Writer.sized bs).length, by simp only [e], this.2⟩

end Wasm

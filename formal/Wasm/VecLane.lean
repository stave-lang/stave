import Wasm.State

set_option autoImplicit false

namespace Wasm

inductive Shape | b8 | b16 | b32 | b64 deriving DecidableEq, Repr

def Shape.bits : Shape → Nat | .b8 => 8 | .b16 => 16 | .b32 => 32 | .b64 => 64
def Shape.count : Shape → Nat | .b8 => 16 | .b16 => 8 | .b32 => 4 | .b64 => 2
def Shape.bytes : Shape → Nat | .b8 => 1 | .b16 => 2 | .b32 => 4 | .b64 => 8
def Shape.wide : Shape → Shape | .b8 => .b16 | .b16 => .b32 | .b32 => .b64 | .b64 => .b64
def Shape.half : Shape → Shape | .b8 => .b8 | .b16 => .b8 | .b32 => .b16 | .b64 => .b32

theorem Shape.full (s : Shape) : s.count * s.bits = 128 := by cases s <;> rfl
theorem Shape.pos (s : Shape) : 0 < s.bits := by cases s <;> decide
theorem Shape.octets (s : Shape) : s.bits = 8 * s.bytes := by cases s <;> rfl
theorem Shape.span (s : Shape) : s.count * s.bytes = 16 := by cases s <;> rfl

namespace Lanes

def get (w : Nat) (v : BitVec 128) (i : Nat) : BitVec w := v.extractLsb' (i * w) w

def gen (w : Nat) (f : Nat → BitVec w) : Nat → BitVec 128
  | 0 => 0
  | n + 1 => gen w f n ||| ((f n).setWidth 128 <<< (n * w))

theorem get_bit (w : Nat) (v : BitVec 128) (i k : Nat) :
    (get w v i).getLsbD k = (decide (k < w) && v.getLsbD (i * w + k)) := by
  simp [get]

theorem gen_bit (w : Nat) (hw : 0 < w) (f : Nat → BitVec w) : ∀ (n k : Nat),
    (gen w f n).getLsbD k = (decide (k < 128) && decide (k < n * w) && (f (k / w)).getLsbD (k % w)) := by
  intro n
  induction n with
  | zero => intro k; simp [gen]
  | succ n ih =>
    intro k
    simp only [gen, BitVec.getLsbD_or, ih, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    have hs : (n + 1) * w = n * w + w := Nat.succ_mul n w
    rcases Nat.lt_or_ge k (n * w) with h | h
    · have h2 : k < (n + 1) * w := by omega
      simp [h, h2]
    · by_cases h2 : k < n * w + w
      · obtain ⟨j, rfl⟩ : ∃ j, k = n * w + j := ⟨k - n * w, by omega⟩
        have hj : j < w := by omega
        have e1 : (n * w + j) / w = n := by
          rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hj, Nat.add_zero]
        have e2 : (n * w + j) % w = j := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        rw [e1, e2, hs]
        by_cases h3 : n * w + j < 128
        · have h4 : j < 128 := by omega
          have h5 : ¬ n * w + j < n * w := by omega
          simp [h3, h4, hj, h5]
        · simp [h3]
      · have h3 : ¬ k < n * w := by omega
        have h4 : (f n).getLsbD (k - n * w) = false := BitVec.getLsbD_of_ge _ _ (by omega)
        rw [hs]
        simp [h3, h2, h4]

theorem get_gen {w n i : Nat} (hw : 0 < w) (f : Nat → BitVec w) (hn : n * w ≤ 128) (hi : i < n) :
    get w (gen w f n) i = f i := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have h1 : i * w + w ≤ n * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hi
  have e1 : (i * w + k) / w = i := by
    rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hk, Nat.add_zero]
  have e2 : (i * w + k) % w = k := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  rw [get_bit, gen_bit w hw, e1, e2]
  simp [hk, show i * w + k < 128 by omega, show i * w + k < n * w by omega]

theorem ext {w n : Nat} (hw : 0 < w) (hn : n * w = 128) {a b : BitVec 128}
    (h : ∀ i, i < n → get w a i = get w b i) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hq : k / w < n := by rw [Nat.div_lt_iff_lt_mul hw, hn]; exact hk
  have e := congrArg (fun v : BitVec w => v.getLsbD (k % w)) (h _ hq)
  simp only [get_bit, Nat.mod_lt _ hw, decide_true, Bool.true_and] at e
  rw [show k / w * w + k % w = k by rw [Nat.mul_comm]; exact Nat.div_add_mod k w] at e
  exact e

theorem gen_congr {w : Nat} {f g : Nat → BitVec w} : ∀ {n : Nat}, (∀ i, i < n → f i = g i) → gen w f n = gen w g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [gen]
    rw [gen_congr fun i hi => h i (Nat.lt_succ_of_lt hi), h n (Nat.lt_succ_self n)]

theorem gen_get {w n : Nat} (hw : 0 < w) (hn : n * w = 128) (v : BitVec 128) : gen w (get w v) n = v :=
  ext hw hn fun _ hi => get_gen hw _ (Nat.le_of_eq hn) hi

def of (s : Shape) (f : Nat → BitVec s.bits) : BitVec 128 := gen s.bits f s.count
def at_ (s : Shape) (v : BitVec 128) (i : Nat) : BitVec s.bits := get s.bits v i

theorem at_of (s : Shape) (f : Nat → BitVec s.bits) {i : Nat} (hi : i < s.count) : at_ s (of s f) i = f i :=
  get_gen s.pos f (Nat.le_of_eq s.full) hi

theorem of_at (s : Shape) (v : BitVec 128) : of s (at_ s v) = v := gen_get s.pos s.full v

theorem eq_of (s : Shape) {a b : BitVec 128} (h : ∀ i, i < s.count → at_ s a i = at_ s b i) : a = b :=
  ext s.pos s.full h

theorem of_congr (s : Shape) {f g : Nat → BitVec s.bits} (h : ∀ i, i < s.count → f i = g i) : of s f = of s g :=
  gen_congr h

end Lanes

end Wasm

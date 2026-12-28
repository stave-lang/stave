import Wasm.VecFold

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

def sumTo (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo x n + x n

theorem sum_congr {x y : Nat → Nat} : ∀ {n : Nat}, (∀ i, i < n → x i = y i) → sumTo x n = sumTo y n
  | 0, _ => rfl
  | n + 1, h => by rw [sumTo, sumTo, sum_congr fun i hi => h i (by omega), h n (by omega)]

theorem sum_pairs (x : Nat → Nat) : ∀ n, sumTo (fun i => x (2 * i) + x (2 * i + 1)) n = sumTo x (2 * n)
  | 0 => rfl
  | n + 1 => by rw [sumTo, sum_pairs x n, show 2 * (n + 1) = 2 * n + 1 + 1 by omega, sumTo, sumTo]; omega

theorem sum_split (x : Nat → Nat) (n : Nat) : ∀ k, sumTo x (n + k) = sumTo x n + sumTo (fun i => x (n + i)) k
  | 0 => rfl
  | k + 1 => by rw [← Nat.add_assoc, sumTo, sum_split x n k, sumTo]; omega

theorem sum_zip (x y : Nat → Nat) : ∀ n, sumTo (fun i => x i + y i) n = sumTo x n + sumTo y n
  | 0 => rfl
  | n + 1 => by rw [sumTo, sum_zip x y n, sumTo, sumTo]; omega

theorem sum_mod (x : Nat → Nat) (M : Nat) : ∀ n, sumTo (fun i => x i % M) n % M = sumTo x n % M
  | 0 => rfl
  | n + 1 => by rw [sumTo, Nat.add_mod, sum_mod x M n, Nat.mod_mod, ← Nat.add_mod, sumTo]

theorem tree_sum {f : Nat → Nat → Nat} {M : Nat} (hM : 0 < M) (hf : ∀ a b, a < M → b < M → f a b = (a + b) % M) :
    ∀ (k d : Nat) (x : Nat → Nat), (∀ i, x i < M) → Ir.Soft.tree f (k + d) ((List.range (2 ^ k)).map x) = sumTo x (2 ^ k) % M := by
  intro k
  induction k with
  | zero => intro d x hx; exact (tree_one f _ _).trans (by simp [sumTo, Nat.mod_eq_of_lt (hx 0)])
  | succ k ih =>
    intro d x hx
    have e : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [show k + 1 + d = (k + d) + 1 by omega, e, tree_step f _ _ (Nat.two_pow_pos k),
      map_range_congr (g := fun i => (x i + x (2 ^ k + i)) % M) fun i _ => hf _ _ (hx _) (hx _),
      ih d _ fun i => Nat.mod_lt _ hM, sum_mod (fun i => x i + x (2 ^ k + i)) M, sum_zip, sum_split]

theorem addWrap_nat {w : Nat} (hw : 0 < w) (g : Bool) {a b : Nat} (ha : a < 2 ^ w) (hb : b < 2 ^ w) :
    Ir.Soft.total (.int (tyOf g w)) .addWrap a b = (a + b) % 2 ^ w := by
  have h := total_add hw g (BitVec.ofNat w a) (BitVec.ofNat w b)
  rw [BitVec.toNat_add] at h
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h
  exact h

def total (s : Shape) (v : BitVec 128) : Nat := sumTo (fun i => (at_ s v i).toNat) s.count

theorem total_pairs {s : Shape} (hs : s ≠ .b64) (ρ : Nat → BitVec 128) (t : Term) :
    total s.wide ((Term.op1 (.pairs s false) t).eval ρ) = total s (t.eval ρ) := by
  unfold total
  rw [show s.count = 2 * s.wide.count by rw [wide_count hs]; omega, ← sum_pairs]
  refine sum_congr fun i hi => ?_
  rw [at_pairs s false ρ t hi]
  have h1 := (at_ s (t.eval ρ) (2 * i)).isLt
  have h2 := (at_ s (t.eval ρ) (2 * i + 1)).isLt
  have h3 : 2 ^ s.bits + 2 ^ s.bits ≤ 2 ^ s.wide.bits := by cases s <;> first | exact absurd rfl hs | decide
  simp only [Vec.ext, Bool.false_eq_true, ite_false, BitVec.toNat_add, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (show (at_ s (t.eval ρ) (2 * i)).toNat < _ by omega), Nat.mod_eq_of_lt (show (at_ s (t.eval ρ) (2 * i + 1)).toNat < _ by omega),
    Nat.mod_eq_of_lt (by omega)]

def words (s : Shape) (t : Term) : Term :=
  match s with
  | .b8 => .op1 (.pairs .b16 false) (.op1 (.pairs .b8 false) t)
  | .b16 => .op1 (.pairs .b16 false) t
  | _ => t

theorem total_words {s : Shape} (hs : s = .b8 ∨ s = .b16) (ρ : Nat → BitVec 128) (t : Term) :
    total .b32 ((words s t).eval ρ) = total s (t.eval ρ) := by
  rcases hs with rfl | rfl
  · exact (total_pairs (s := .b16) (by decide) ρ _).trans (total_pairs (s := .b8) (by decide) ρ t)
  · exact total_pairs (s := .b16) (by decide) ρ t

section

variable {T : Ir.Types} {kr k : Ir.Key} {g : Bool} {s : Shape}

theorem reduceAdd_sound (hs : s = .b8 ∨ s = .b16) (hr : Ir.Soft.shape T kr = ⟨laneTy g s, 1⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩)
    (a : BitVec 128) :
    Ir.Soft.lane T .vecReduceAddWrap [kr, k] [.bits (bytesOf a)] =
      .ok (Ir.bytes s.bytes (at_ .b32 ((fold .b32 (.op2 (.bin .b32 .add)) 2 (words s (.arg 0))).eval (two a a)) 0).toNat) := by
  have hl := log_small s
  rw [lane_reduce rfl hr hk, laneTy_bytes, map_range_congr fun i hi => cell_of s a hi, ← lanes_log, show 7 = lanesLog s + (7 - lanesLog s) by omega,
    tree_sum (f := Ir.Soft.total (laneTy g s) .addWrap) (M := 2 ^ s.bits) (Nat.two_pow_pos _) (fun a b ha hb => addWrap_nat s.pos g ha hb) _ _ _ fun i => (at_ s a i).isLt, lanes_log]
  have h := fold_tree (s := .b32) (f := Ir.Soft.total (.int (tyOf false 32)) .addWrap) (op := .op2 (.bin .b32 .add)) (ρ := two a a)
    (fun x y i hi => by rw [at_bin .b32 .add _ _ _ hi]; exact total_add (Shape.pos .b32) false _ _) 2 0 (words s (.arg 0)) (by decide)
  rw [firsts, tree_sum (f := Ir.Soft.total (.int (tyOf false 32)) .addWrap) (M := 2 ^ 32) (Nat.two_pow_pos _) (fun a b ha hb => addWrap_nat (by decide) false ha hb) 2 0 _
    fun i => (at_ .b32 _ i).isLt] at h
  rw [← h]
  have e := total_words hs (two a a) (.arg 0)
  unfold total at e
  rw [show 2 ^ 2 = Shape.b32.count from rfl, e]
  refine congrArg _ (bytes_congr _ ?_)
  rw [octet_pow, Nat.mod_mod, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by rcases hs with rfl | rfl <;> decide))]
  rfl

theorem reduce_two {e er : El} {o : LaneOp} {f : Nat → Nat → Nat} (he : e.bytes = 8) (ho : reduceOf e o = some f)
    (hr : Ir.Soft.shape T kr = ⟨er, 1⟩) (hk : Ir.Soft.shape T k = ⟨e, 2⟩) (a : BitVec 128) :
    Ir.Soft.lane T o [kr, k] [.bits (bytesOf a)] = .ok (Ir.bytes er.bytes (f (at_ .b64 a 0).toNat (at_ .b64 a 1).toNat)) := by
  rw [lane_reduce ho hr hk, he, map_range_congr (n := 2) (f := cell 8 (bytesOf a)) (g := fun i => (at_ .b64 a i).toNat)
    fun i hi => cell_of .b64 a hi]
  exact congrArg _ (congrArg _ ((tree_step f 6 1 (by decide) _).trans (tree_one f 6 _)))

end

end Wasm.VecIr

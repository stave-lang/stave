import Wasm.VecMask

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

def firsts (s : Shape) (n : Nat) (v : BitVec 128) : List Nat := (List.range n).map fun i => (at_ s v i).toNat

theorem tree_one (f : Nat → Nat → Nat) (k : Nat) (x : Nat) : Ir.Soft.tree f k [x] = x := by cases k <;> simp [Ir.Soft.tree]

theorem tree_step (f : Nat → Nat → Nat) (k n : Nat) (hn : 0 < n) (x : Nat → Nat) :
    Ir.Soft.tree f (k + 1) ((List.range (n + n)).map x) = Ir.Soft.tree f k ((List.range n).map fun i => f (x i) (x (n + i))) := by
  have hl : (n + n) / 2 = n := by omega
  rw [Ir.Soft.tree, List.length_map, List.length_range, ite_eq_right (by omega), hl, take_range (by omega), drop_range, zip_range]

def turned (s : Shape) (n : Nat) : List Nat := (List.range s.count).map fun i => (i + n) % s.count

theorem turned_table (s : Shape) {n : Nat} (hn : n < s.count) :
    octets s (turned s n) = (List.range 16).map fun i => (i + n * s.bytes) % 16 := by
  revert n
  cases s <;> decide

theorem at_turned (s : Shape) (n : Nat) (v : BitVec 128) {i : Nat} (hi : i < s.count) (hn : i + n < s.count) :
    at_ s (Vec.shuffled (octets s (turned s n)) v v) i = at_ s v (n + i) := by
  have hl : ∀ i, i < s.count → (turned s n).getD i 0 = (i + n) % s.count := fun i hi => getD_range hi _ _
  have hp : ∀ i, (i + n) % s.count < s.count := fun i => Nat.mod_lt _ (by cases s <;> decide)
  rw [at_octets (fun i hi => by rw [hl i hi]; have := hp i; omega) v v hi, hl i hi, ite_eq_left (hp i), Nat.mod_eq_of_lt hn, Nat.add_comm]

def fold (s : Shape) (op : Term → Term → Term) : Nat → Term → Term
  | 0, v => v
  | k + 1, v => fold s op k (op v (.shuffle (octets s (turned s (2 ^ k))) v v))

theorem fold_tree {s : Shape} {f : Nat → Nat → Nat} {op : Term → Term → Term} {ρ : Nat → BitVec 128}
    (h : ∀ a b i, i < s.count → f (at_ s (a.eval ρ) i).toNat (at_ s (b.eval ρ) i).toNat = (at_ s ((op a b).eval ρ) i).toNat) :
    ∀ (k d : Nat) (v : Term), 2 ^ k ≤ s.count →
      Ir.Soft.tree f (k + d) (firsts s (2 ^ k) (v.eval ρ)) = (at_ s ((fold s op k v).eval ρ) 0).toNat := by
  intro k
  induction k with
  | zero => intro d v _; exact tree_one f _ _
  | succ k ih =>
    intro d v hk
    have e : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hp := Nat.two_pow_pos k
    rw [show k + 1 + d = (k + d) + 1 by omega, firsts, e, tree_step f _ _ hp, fold]
    refine Eq.trans ?_ (ih d (op v (.shuffle (octets s (turned s (2 ^ k))) v v)) (by omega))
    refine congrArg _ (map_range_congr fun i hi => ?_)
    rw [← h _ _ i (by omega)]
    congr 2
    exact (at_turned s (2 ^ k) (v.eval ρ) (by omega) (by omega)).symm

def lanesLog : Shape → Nat | .b8 => 4 | .b16 => 3 | .b32 => 2 | .b64 => 1

theorem lanes_log (s : Shape) : 2 ^ lanesLog s = s.count := by cases s <;> rfl

theorem log_small (s : Shape) : lanesLog s ≤ 7 := by cases s <;> decide

section

variable {T : Ir.Types} {kr k : Ir.Key} {g : Bool} {s : Shape}

theorem reduce_sound {o : LaneOp} {f : Nat → Nat → Nat} {op : Term → Term → Term} (ho : reduceOf (laneTy g s) o = some f)
    (hr : Ir.Soft.shape T kr = ⟨laneTy g s, 1⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (a : BitVec 128)
    (h : ∀ x y i, i < s.count → f (at_ s (x.eval (two a a)) i).toNat (at_ s (y.eval (two a a)) i).toNat =
      (at_ s ((op x y).eval (two a a)) i).toNat) :
    Ir.Soft.lane T o [kr, k] [.bits (bytesOf a)] =
      .ok (Ir.bytes s.bytes (at_ s ((fold s op (lanesLog s) (.arg 0)).eval (two a a)) 0).toNat) := by
  have hl := log_small s
  rw [lane_reduce ho hr hk, laneTy_bytes, ← fold_tree h (lanesLog s) (7 - lanesLog s) (.arg 0) (by rw [lanes_log]; exact Nat.le_refl _),
    show lanesLog s + (7 - lanesLog s) = 7 by omega, firsts, lanes_log]
  rw [map_range_congr fun i hi => cell_of s a hi]
  rfl

def reduceTerm (g : Bool) (s : Shape) : LaneOp → Option (Term → Term → Term)
  | .vecReduceAddWrap => some (.op2 (.bin s .add))
  | .vecReduceAnd => some (.op2 .and)
  | .vecReduceOr => some (.op2 .or)
  | .vecReduceMin => some (minMax g s true)
  | .vecReduceMax => some (minMax g s false)
  | _ => none

theorem reduceTerm_sound {o : LaneOp} {op : Term → Term → Term} (ho : reduceTerm g s o = some op)
    (hr : Ir.Soft.shape T kr = ⟨laneTy g s, 1⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (a : BitVec 128) :
    Ir.Soft.lane T o [kr, k] [.bits (bytesOf a)] =
      .ok (Ir.bytes s.bytes (at_ s ((fold s op (lanesLog s) (.arg 0)).eval (two a a)) 0).toNat) := by
  cases o <;> simp only [reduceTerm] at ho <;> first | contradiction | skip
  all_goals
    cases ho
    refine reduce_sound rfl hr hk a fun x y i hi => ?_
  · rw [laneTy, total_add s.pos, at_bin s _ _ _ _ hi]; rfl
  · rw [laneTy, least_of s.pos, minMax_at g s true _ _ _ hi]; rfl
  · rw [laneTy, most_of s.pos, minMax_at g s false _ _ _ hi]; rfl
  · rw [laneTy, total_and s.pos, at_andT]
  · rw [laneTy, total_or s.pos, at_orT]

end

end Wasm.VecIr

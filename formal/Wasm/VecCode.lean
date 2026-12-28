import Wasm.VecSteps

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

def small (s : Shape) : Bool := s == .b8 || s == .b16

theorem small_iff {s : Shape} : small s = true ↔ s = .b8 ∨ s = .b16 := by cases s <;> decide

def code2 (g : Bool) (s : Shape) (o : LaneOp) : Option Term :=
  match o with
  | .vecMulWrap => if s = .b8 then some (products .b8 false false (.arg 0) (.arg 1)) else easy g s o
  | .vecAddSat => if small s then easy g s o else some (carried g true s (.arg 0) (.arg 1))
  | .vecSubSat => if small s then easy g s o else some (carried g false s (.arg 0) (.arg 1))
  | .vecMulSat =>
    if small s then some (narrowed s g (.op2 (.extmul s false g) (.arg 0) (.arg 1)) (.op2 (.extmul s true g) (.arg 0) (.arg 1)))
    else if s = .b32 then some (.shuffle (octets .b32 (everyOther false .b32)) (clamp64 g (.op2 (.extmul .b32 false g) (.arg 0) (.arg 1)))
        (clamp64 g (.op2 (.extmul .b32 true g) (.arg 0) (.arg 1))))
    else none
  | .vecMulHi => if s = .b64 then none else some (products s true g (.arg 0) (.arg 1))
  | o => easy g s o

def code1 (g : Bool) (s : Shape) : LaneOp → Option Term
  | .vecPopcount => some (popTerm s (.arg 0))
  | .vecNot => some (.op1 .not (.arg 0))
  | .vecAbsWrap => some (if g then .op1 (.un s .abs) (.arg 0) else .arg 0)
  | .vecBswap => some (if s = .b8 then .arg 0 else .shuffle (swapped s) (.arg 0) (.arg 0))
  | _ => none

section

variable {T : Ir.Types} {kr k : Ir.Key} {g : Bool} {s : Shape}

theorem code2_sound {o : LaneOp} {t : Term} (ho : code2 g s o = some t) (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (a b : BitVec 128) :
    Ir.Soft.lane T o [k, k, k] [.bits (bytesOf a), .bits (bytesOf b)] = .ok (bytesOf (t.eval (two a b))) := by
  unfold code2 at ho
  split at ho
  · split at ho
    · rename_i hs; subst hs; cases ho; exact mulWrap8_sound hk a b
    · exact easy_sound ho hk a b
  · split at ho
    · exact easy_sound ho hk a b
    · cases ho; exact carried_sound true hk a b
  · split at ho
    · exact easy_sound ho hk a b
    · cases ho; exact carried_sound false hk a b
  · split at ho
    · rename_i hs; cases ho; exact mulSat_sound (small_iff.mp hs) hk a b
    · split at ho
      · rename_i hs; subst hs; cases ho; exact mulSat32_sound hk a b
      · cases ho
  · split at ho
    · cases ho
    · rename_i hs; cases ho; exact mulHi_sound hs hk a b
  · exact easy_sound ho hk a b

theorem code1_sound {o : LaneOp} {t : Term} (ho : code1 g s o = some t) (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (a : BitVec 128) :
    Ir.Soft.lane T o [k, k] [.bits (bytesOf a)] = .ok (bytesOf (t.eval (two a a))) := by
  cases o <;> simp only [code1] at ho <;> first | contradiction | cases ho
  · cases g
    · exact absU_sound hk a
    · exact abs_sound hk a
  · exact popcount_sound hk a
  · exact not_sound hk a
  · split
    · rename_i hs; subst hs; exact bswap_byte hk a
    · exact bswap_sound hk a

def codeCmp (g : Bool) (s : Shape) (o : LaneOp) : Option Term :=
  (cmpOf o).bind fun c => (relOf g c).map fun r => relTerm g s r (.arg 0) (.arg 1)

theorem codeCmp_sound {o : LaneOp} {t : Term} (ho : codeCmp g s o = some t) (hm : Ir.Soft.shape T kr = ⟨laneTy false s, s.count⟩)
    (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (a b : BitVec 128) :
    Ir.Soft.lane T o [kr, k, k] [.bits (bytesOf a), .bits (bytesOf b)] = .ok (bytesOf (t.eval (two a b))) := by
  unfold codeCmp at ho
  cases hc : cmpOf o with
  | none => rw [hc] at ho; cases ho
  | some c =>
    rw [hc] at ho
    cases hr : relOf g c with
    | none => simp [hr] at ho
    | some r =>
      simp only [Option.bind_some, hr, Option.map_some, Option.some.injEq] at ho
      subst ho
      exact cmp_sound hc hr hm hk a b

def codeWide (g : Bool) (s : Shape) : LaneOp → Option Term
  | .vecWidenLo => some (.op1 (.extend s false g) (.arg 0))
  | .vecWidenHi => some (.op1 (.extend s true g) (.arg 0))
  | .vecAddPairs => if small s then some (.op1 (.pairs s g) (.arg 0)) else none
  | _ => none

theorem codeWide_sound {h : Bool} {o : LaneOp} {t : Term} (ho : codeWide g s o = some t) (hs : s ≠ .b64)
    (hr : Ir.Soft.shape T kr = ⟨laneTy h s.wide, s.wide.count⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (a : BitVec 128) :
    Ir.Soft.lane T o [kr, k] [.bits (bytesOf a)] = .ok (bytesOf (t.eval (two a a))) := by
  cases o <;> simp only [codeWide] at ho <;> first | contradiction | skip
  · cases ho; exact widenLo_sound hs hr hk a
  · cases ho; exact widenHi_sound hs hr hk a
  · split at ho
    · cases ho; exact addPairs_sound hs hr hk a
    · cases ho

def codeMul (g : Bool) (s : Shape) : LaneOp → Option Term
  | .vecMulWideLo => some (.op2 (.extmul s false g) (.arg 0) (.arg 1))
  | .vecMulWideHi => some (.op2 (.extmul s true g) (.arg 0) (.arg 1))
  | _ => none

theorem codeMul_sound {h : Bool} {o : LaneOp} {t : Term} (ho : codeMul g s o = some t) (hs : s ≠ .b64)
    (hr : Ir.Soft.shape T kr = ⟨laneTy h s.wide, s.wide.count⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, s.count⟩) (a b : BitVec 128) :
    Ir.Soft.lane T o [kr, k, k] [.bits (bytesOf a), .bits (bytesOf b)] = .ok (bytesOf (t.eval (two a b))) := by
  cases o <;> simp only [codeMul] at ho <;> first | contradiction | cases ho
  · exact mulWideLo_sound hs hr hk a b
  · exact mulWideHi_sound hs hr hk a b

end

def chain (f : Nat → Nat → Nat) (x : Nat → Nat) : Nat → Nat
  | 0 => x 0
  | n + 1 => f (chain f x n) (x (n + 1))

structure Merges (f : Nat → Nat → Nat) (P : Nat → Prop) : Prop where
  keep : ∀ a b, P a → P b → P (f a b)
  comm : ∀ a b, P a → P b → f a b = f b a
  assoc : ∀ a b c, P a → P b → P c → f (f a b) c = f a (f b c)

section

variable {f : Nat → Nat → Nat} {P : Nat → Prop}

theorem chain_keep (h : Merges f P) {x : Nat → Nat} (hx : ∀ i, P (x i)) : ∀ n, P (chain f x n)
  | 0 => hx 0
  | n + 1 => h.keep _ _ (chain_keep h hx n) (hx _)

theorem chain_split (h : Merges f P) {x : Nat → Nat} (hx : ∀ i, P (x i)) (n : Nat) :
    ∀ k, chain f x (n + 1 + k) = f (chain f x n) (chain f (fun i => x (n + 1 + i)) k)
  | 0 => rfl
  | k + 1 => by
    rw [← Nat.add_assoc, chain, chain_split h hx n k, chain,
      h.assoc _ _ _ (chain_keep h hx n) (chain_keep h (fun i => hx (n + 1 + i)) k) (hx _), Nat.add_assoc]

theorem chain_zip (h : Merges f P) {x y : Nat → Nat} (hx : ∀ i, P (x i)) (hy : ∀ i, P (y i)) :
    ∀ n, chain f (fun i => f (x i) (y i)) n = f (chain f x n) (chain f y n)
  | 0 => rfl
  | n + 1 => by
    have px := chain_keep h hx n
    have py := chain_keep h hy n
    have a := hx (n + 1)
    have b := hy (n + 1)
    rw [chain, chain_zip h hx hy n, chain, chain, h.assoc _ _ _ px py (h.keep _ _ a b), ← h.assoc _ _ _ py a b, h.comm _ _ py a,
      h.assoc _ _ _ a py b, ← h.assoc _ _ _ px a (h.keep _ _ py b)]

theorem tree_chain (h : Merges f P) : ∀ (k d : Nat) (x : Nat → Nat), (∀ i, P (x i)) →
    Ir.Soft.tree f (k + d) ((List.range (2 ^ k)).map x) = chain f x (2 ^ k - 1) := by
  intro k
  induction k with
  | zero => intro d x _; exact tree_one f _ _
  | succ k ih =>
    intro d x hx
    have e : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hp := Nat.two_pow_pos k
    rw [show k + 1 + d = (k + d) + 1 by omega, e, tree_step f _ _ hp, ih d _ fun i => h.keep _ _ (hx _) (hx _),
      chain_zip h hx fun i => hx (2 ^ k + i), show 2 ^ k + 2 ^ k - 1 = (2 ^ k - 1) + 1 + (2 ^ k - 1) by omega, chain_split h hx]
    simp only [show 2 ^ k - 1 + 1 = 2 ^ k by omega]

end

theorem merges_of {w : Nat} {f : Nat → Nat → Nat} {o : BitVec w → BitVec w → BitVec w} (hf : ∀ a b, f a.toNat b.toNat = (o a b).toNat)
    (hc : ∀ a b, o a b = o b a) (ha : ∀ a b c, o (o a b) c = o a (o b c)) : Merges f (· < 2 ^ w) := by
  have key : ∀ {x : Nat}, x < 2 ^ w → ∃ v : BitVec w, v.toNat = x := fun {x} h => ⟨BitVec.ofNat w x, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]⟩
  constructor
  · intro a b h1 h2
    obtain ⟨a, rfl⟩ := key h1; obtain ⟨b, rfl⟩ := key h2
    rw [hf]; exact BitVec.isLt _
  · intro a b h1 h2
    obtain ⟨a, rfl⟩ := key h1; obtain ⟨b, rfl⟩ := key h2
    rw [hf, hf, hc]
  · intro a b c h1 h2 h3
    obtain ⟨a, rfl⟩ := key h1; obtain ⟨b, rfl⟩ := key h2; obtain ⟨c, rfl⟩ := key h3
    rw [hf, hf, hf, hf, ha]

def intJoin : LaneOp → Bool
  | .vecReduceAddWrap | .vecReduceAnd | .vecReduceOr | .vecReduceMin | .vecReduceMax => true
  | _ => false

theorem reduce_merges (g : Bool) (s : Shape) {o : LaneOp} (ho : intJoin o = true) {f : Nat → Nat → Nat} (hf : reduceOf (laneTy g s) o = some f) :
    Merges f (· < 2 ^ s.bits) := by
  have hp := s.pos
  cases o <;> simp only [intJoin] at ho <;> first | contradiction | cases hf
  · exact merges_of (fun a b => total_add hp g a b) BitVec.add_comm BitVec.add_assoc
  · refine merges_of (fun a b => least_of hp g a b) (fun a b => ?_) fun a b c => ?_
    · rw [min_ofInt hp, min_ofInt hp, Int.min_comm]
    · rw [min_ofInt hp, min_ofInt hp, min_ofInt hp, min_ofInt hp, num_ofInt hp g, num_ofInt hp g, Int.min_assoc]
      all_goals
        have h1 := num_range hp g a
        have h2 := num_range hp g b
        have h3 := num_range hp g c
        omega
  · refine merges_of (fun a b => most_of hp g a b) (fun a b => ?_) fun a b c => ?_
    · rw [max_ofInt hp, max_ofInt hp, Int.max_comm]
    · rw [max_ofInt hp, max_ofInt hp, max_ofInt hp, max_ofInt hp, num_ofInt hp g, num_ofInt hp g, Int.max_assoc]
      all_goals
        have h1 := num_range hp g a
        have h2 := num_range hp g b
        have h3 := num_range hp g c
        omega
  · exact merges_of (fun a b => total_and hp g a b) BitVec.and_comm BitVec.and_assoc
  · exact merges_of (fun a b => total_or hp g a b) BitVec.or_comm BitVec.or_assoc

theorem lanes_reduce {T : Ir.Types} {kr ka : Ir.Key} {g : Bool} {s : Shape} {er : El} {j : Nat} (hj : j ≤ 7) {o : LaneOp}
    (ho : intJoin o = true) {f : Nat → Nat → Nat} (hf : reduceOf (laneTy g s) o = some f) (hr : Ir.Soft.shape T kr = ⟨er, 1⟩)
    (hk : Ir.Soft.shape T ka = ⟨laneTy g s, 2 ^ j⟩) (a : List UInt8) :
    Ir.Soft.lane T o [kr, ka] [.bits a] = .ok (Ir.bytes er.bytes (chain f (cell s.bytes a) (2 ^ j - 1))) := by
  rw [lane_reduce hf hr hk, laneTy_bytes, show 7 = j + (7 - j) by omega,
    tree_chain (reduce_merges g s ho hf) j (7 - j) _ fun i => by have h := cell_lt (b := s.bytes) (i := i) (bs := a); rwa [octet_pow] at h]

end Wasm.VecIr

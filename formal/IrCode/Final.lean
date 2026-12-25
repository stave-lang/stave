import IrCode.Has
import IrCode.Reasons
import IrCode.Meets
set_option autoImplicit false

namespace Ir.Code

open Checked (W128 Node ValOff Triple)

def Returns (name : String) (as : List Val) (ok : Mem → Prop) (post : World → Mem → Option Val → Mem → Prop) : Prop :=
  ∃ f, wcheck.named name [] = some f ∧ ∀ (W : World) (m : Mem), ok m → Gives W wcheck f as m (post W m)

def Pure (name : String) (as : List Val) (v : World → Val) : Prop :=
  Returns name as (fun _ => True) fun W m r n => r = some (v W) ∧ n = m

theorem Pure.of {name : String} {f : FnId} {as : List Val} {v : World → Val} (h : wcheck.named name [] = some f)
    (s : ∀ (W : World) (m : Mem), Spec W wcheck f as m fun r n => r = some (v W) ∧ n = m) : Pure name as v :=
  ⟨f, h, fun W m _ => (s W m).gives⟩

theorem w_add_raw_code (a b : W128) : Pure "ir.wcheck.w_add_raw" [w128 a, w128 b] fun _ => w128 (a.addRaw b) :=
  .of (by decide +kernel) fun _ _ => w_add_raw.spec a b
theorem w_neg_raw_code (a : W128) : Pure "ir.wcheck.w_neg_raw" [w128 a] fun _ => w128 a.negRaw :=
  .of (by decide +kernel) fun _ _ => w_neg_raw.spec a
theorem w_sub_raw_code (a b : W128) : Pure "ir.wcheck.w_sub_raw" [w128 a, w128 b] fun _ => w128 (a.subRaw b) :=
  .of (by decide +kernel) fun _ _ => w_sub_raw.spec a b
theorem w_neg_bit_code (a : W128) : Pure "ir.wcheck.w_neg_bit" [w128 a] fun _ => .bool a.negBit :=
  .of (by decide +kernel) fun _ _ => w_neg_bit.spec a
theorem w_lt_code (a b : W128) : Pure "ir.wcheck.w_lt" [w128 a, w128 b] fun _ => .bool (a.lt b) :=
  .of (by decide +kernel) fun _ _ => w_lt.spec a b
theorem int_width_code (c : Nat) : Pure "ir.wcheck.int_width" [num c] fun _ => num (W128.intWidth c) :=
  .of (by decide +kernel) fun _ _ => int_width.spec c
theorem int_range_code (s : Bool) (b : Nat) (hs : s = true → 1 ≤ b ∧ b ≤ 64) (hb : b < 2 ^ 32) :
    Pure "ir.wcheck.int_range" [.bool s, num b] fun _ => .agg [w128 (W128.intRange s b).1, w128 (W128.intRange s b).2] :=
  .of (by decide +kernel) fun _ _ => int_range.spec s b hs hb
theorem w_fits_code (s : Bool) (b : Nat) (c : W128) (hs : s = true → 1 ≤ b ∧ b ≤ 64) (hb : b < 2 ^ 32) :
    Pure "ir.wcheck.w_fits" [.bool s, num b, w128 c] fun _ => .bool (W128.fits s b c) :=
  .of (by decide +kernel) fun _ _ => w_fits.spec s b c hs hb
theorem int_range_of_width_code (s : Bool) (c : Nat) : Pure "ir.wcheck.int_range" [.bool s, num (W128.intWidth c)]
    fun _ => .agg [w128 (W128.intRange s (W128.intWidth c)).1, w128 (W128.intRange s (W128.intWidth c)).2] :=
  int_range_code s _ (fun _ => (widths_meet c).1) (widths_meet c).2
theorem w_fits_of_width_code (s : Bool) (c : Nat) (x : W128) : Pure "ir.wcheck.w_fits" [.bool s, num (W128.intWidth c), w128 x]
    fun _ => .bool (W128.fits s (W128.intWidth c) x) :=
  w_fits_code s _ x (fun _ => (widths_meet c).1) (widths_meet c).2
theorem node_eq_code (x y : Node) : Pure "ir.wcheck.node_eq" [node x, node y] fun _ => .bool (x == y) :=
  .of (by decide +kernel) fun _ _ => node_eq.spec x y
theorem node_val_code (v : Nat) : Pure "ir.wcheck.node_val" [num v] fun _ => node (Checked.nodeVal v) :=
  .of (by decide +kernel) fun _ _ => node_val.spec v
theorem node_len_code (v : Nat) : Pure "ir.wcheck.node_len" [num v] fun _ => node (Checked.nodeLen v) :=
  .of (by decide +kernel) fun _ _ => node_len.spec v
theorem reject_text_code (why : Nat) : Pure "ir.wcheck.reject_text" [num why] fun W => reason W.toFixed (min why 14) :=
  .of (by decide +kernel) fun _ _ => reject_text.spec why

theorem w_add_sub_code (a b : W128) (sub : Bool) (why : Nat) :
    Returns "ir.wcheck.w_add_sub" [w128 a, w128 b, .bool sub, num why] InThread
      fun _ m v n => v = some (result w128 (a.addSub b sub why)) ∧ Kept (a.addSub b sub why) m n :=
  ⟨_, by decide +kernel, fun _ _ h => (w_add_sub.spec a b sub why h).gives⟩
theorem w_mul_u32_code (a : W128) (mul why : Nat) :
    Returns "ir.wcheck.w_mul_u32" [w128 a, num mul, num why] InThread
      fun _ m v n => v = some (result w128 (a.mulU32 mul why)) ∧ Kept (a.mulU32 mul why) m n :=
  ⟨_, by decide +kernel, fun _ _ h => (w_mul_u32.spec a mul why h).gives⟩
theorem le_goal_code (a b : ValOff) (s : W128) :
    Returns "ir.wcheck.le_goal" [valOff a, valOff b, w128 s] InThread
      fun _ m v n => v = some (result goal (Checked.leGoal a b s)) ∧ Kept (Checked.leGoal a b s) m n :=
  ⟨_, by decide +kernel, fun _ _ h => (le_goal.spec a b s h).gives⟩

theorem push_eq_k_code (cx p : Word) (st : List Triple) (a : Node) (o : ValOff) (c : W128) (sub : Bool) (ha : Small a) (ho : Small o.n) :
    Returns "ir.wcheck.Cx.push_eq_k" [.addr cx, node a, valOff o, w128 c, .bool sub, .addr p] (StatedAt · p st)
      fun _ m v n => v = none ∧ StatedAt n p (Checked.pushEqK st a o c sub) ∧ Only p Stated.size m n :=
  ⟨_, by decide +kernel, fun _ _ h => (Cx.push_eq_k.spec cx st a o c sub h ha ho).gives⟩
theorem push_pair_eq_code (cx p : Word) (st : List Triple) (a b : Node) (ha : Small a) (hb : Small b) :
    Returns "ir.wcheck.Cx.push_pair_eq" [.addr cx, node a, node b, .addr p] (StatedAt · p st)
      fun _ m v n => v = none ∧ StatedAt n p (Checked.pushPairEq st a b) ∧ Only p Stated.size m n :=
  ⟨_, by decide +kernel, fun _ _ h => (Cx.push_pair_eq.spec cx st a b h ha hb).gives⟩
theorem push_code (p : Word) (st : List Triple) (f t : Node) (w : W128) :
    Returns "ir.wcheck.Stated.push" [.addr p, node f, node t, w128 w] (StatedAt · p st)
      fun _ m v n => v = none ∧ StatedAt n p (Checked.push st f t w) ∧ Only p Stated.size m n :=
  ⟨_, by decide +kernel, fun _ _ h => (Stated.push.spec st f t w h).gives⟩
theorem has_code (p : Word) (st : List Triple) (f t : Node) (w : W128) (hs : Smalls st) (hf : Small f) (ht : Small t) :
    Returns "ir.wcheck.Stated.has" [.addr p, node f, node t, w128 w] (StatedAt · p st)
      fun _ m v n => v = some (.bool (Checked.has st f t w)) ∧ n = m :=
  ⟨_, by decide +kernel, fun _ _ h => (Stated.has.spec st f t w h hs hf ht).gives⟩

end Ir.Code

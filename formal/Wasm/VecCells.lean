import Wasm.VecCell

set_option autoImplicit false

namespace Wasm.VecIr

open Ir (LaneOp TrapKind Val)
open Ir.Soft (El fmt)

theorem take_range {n m : Nat} (h : n ≤ m) {α : Type} (f : Nat → α) : ((List.range m).map f).take n = (List.range n).map f := by
  rw [← List.map_take, List.take_range, Nat.min_eq_left h]

theorem drop_range (n k : Nat) {α : Type} (f : Nat → α) : ((List.range (n + k)).map f).drop n = (List.range k).map fun i => f (n + i) := by
  rw [List.range_add, List.map_append, List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp), List.nil_append,
    List.map_map]
  rfl

theorem getD_range {n i : Nat} (h : i < n) (f : Nat → Nat) (d : Nat) : ((List.range n).map f).getD i d = f i := by
  simp [List.getD, h]

theorem getD_past {n i : Nat} (h : n ≤ i) (f : Nat → Nat) (d : Nat) : ((List.range n).map f).getD i d = d := by
  simp [List.getD, h]

theorem append_range (n k : Nat) {α : Type} (f g : Nat → α) :
    (List.range n).map f ++ (List.range k).map g = (List.range (n + k)).map fun i => if i < n then f i else g (i - n) := by
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    rw [ite_eq_left (List.mem_range.mp hi)]
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem map_range_congr {n : Nat} {α : Type} {f g : Nat → α} (h : ∀ i, i < n → f i = g i) :
    (List.range n).map f = (List.range n).map g :=
  List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem row_congr {n b : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) : row n b f = row n b g := by
  unfold row
  rw [List.flatMap_def, List.flatMap_def, map_range_congr fun i hi => by rw [h i hi]]

def conv (o : LaneOp) (e r : El) (a : Nat) : Nat :=
  match o with
  | .vecNarrowSat => (Ir.Soft.convert .sat e r a).getD 0
  | .vecNarrowWrap => (Ir.Soft.convert .wrap e r a).getD 0
  | _ => (Ir.Soft.convert .exact e r a).getD 0

def wide (e : El) (a : Nat) : Int := match e with | .int t => t.wrap a | _ => 0
def put (r : El) (z : Int) : Nat := match r with | .int t => t.rep z | _ => 0

section

variable {T : Ir.Types} {kr ka kb kc : Ir.Key} {e er eb : El} {n m : Nat}

theorem lane_widenLo (hr : Ir.Soft.shape T kr = ⟨er, n⟩) (ha : Ir.Soft.shape T ka = ⟨e, n + n⟩) (a : List UInt8) :
    Ir.Soft.lane T .vecWidenLo [kr, ka] [.bits a] = .ok (row n er.bytes fun i => conv .vecWidenLo e er (cell e.bytes a i)) := by
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, ha, lanes_cell]
  rw [take_range (by omega), List.map_map]
  exact congrArg Except.ok (pack_row er n _)

theorem lane_widenHi (hr : Ir.Soft.shape T kr = ⟨er, n⟩) (ha : Ir.Soft.shape T ka = ⟨e, n + n⟩) (a : List UInt8) :
    Ir.Soft.lane T .vecWidenHi [kr, ka] [.bits a] = .ok (row n er.bytes fun i => conv .vecWidenHi e er (cell e.bytes a (n + i))) := by
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, ha, lanes_cell]
  rw [drop_range, List.map_map]
  exact congrArg Except.ok (pack_row er n _)

theorem lane_narrow {o : LaneOp} (ho : o = .vecNarrowSat ∨ o = .vecNarrowWrap) (hr : Ir.Soft.shape T kr = ⟨er, n + n⟩)
    (ha : Ir.Soft.shape T ka = ⟨e, n⟩) (a b : List UInt8) :
    Ir.Soft.lane T o [kr, ka, ka] [.bits a, .bits b] =
      .ok (row (n + n) er.bytes fun i => conv o e er (if i < n then cell e.bytes a i else cell e.bytes b (i - n))) := by
  rcases ho with rfl | rfl
  all_goals
    simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, ha, lanes_cell]
    rw [append_range, List.map_map]
    exact congrArg Except.ok (pack_row er _ _)

theorem lane_mulWideLo (hr : Ir.Soft.shape T kr = ⟨er, n⟩) (ha : Ir.Soft.shape T ka = ⟨e, n + n⟩) (a b : List UInt8) :
    Ir.Soft.lane T .vecMulWideLo [kr, ka, ka] [.bits a, .bits b] =
      .ok (row n er.bytes fun i => put er (wide e (cell e.bytes a i) * wide e (cell e.bytes b i))) := by
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, ha, lanes_cell]
  rw [map_range_congr (g := fun i => put er (wide e (cell e.bytes a i) * wide e (cell e.bytes b i))) fun i hi => by
    rw [getD_range (by omega), getD_range (by omega)]; rfl]
  exact congrArg Except.ok (pack_row er n _)

theorem lane_mulWideHi (hr : Ir.Soft.shape T kr = ⟨er, n⟩) (ha : Ir.Soft.shape T ka = ⟨e, n + n⟩) (a b : List UInt8) :
    Ir.Soft.lane T .vecMulWideHi [kr, ka, ka] [.bits a, .bits b] =
      .ok (row n er.bytes fun i => put er (wide e (cell e.bytes a (n + i)) * wide e (cell e.bytes b (n + i)))) := by
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, ha, lanes_cell]
  rw [map_range_congr (g := fun i => put er (wide e (cell e.bytes a (n + i)) * wide e (cell e.bytes b (n + i)))) fun i hi => by
    rw [getD_range (by omega), getD_range (by omega)]; rfl]
  exact congrArg Except.ok (pack_row er n _)

theorem lane_addPairs (hr : Ir.Soft.shape T kr = ⟨er, n⟩) (ha : Ir.Soft.shape T ka = ⟨e, n + n⟩) (a : List UInt8) :
    Ir.Soft.lane T .vecAddPairs [kr, ka] [.bits a] =
      .ok (row n er.bytes fun i => put er (wide e (cell e.bytes a (2 * i)) + wide e (cell e.bytes a (2 * i + 1)))) := by
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, ha, lanes_cell]
  rw [map_range_congr (g := fun i => put er (wide e (cell e.bytes a (2 * i)) + wide e (cell e.bytes a (2 * i + 1)))) fun i hi => by
    rw [getD_range (by omega), getD_range (by omega)]; rfl]
  exact congrArg Except.ok (pack_row er n _)

theorem lane_dot (hr : Ir.Soft.shape T kr = ⟨er, n⟩) (ha : Ir.Soft.shape T ka = ⟨e, n + n⟩) (a b : List UInt8) :
    Ir.Soft.lane T .vecDotPairsWrap [kr, ka, ka] [.bits a, .bits b] =
      .ok (row n er.bytes fun i => put er (wide e (cell e.bytes a (2 * i)) * wide e (cell e.bytes b (2 * i)) +
        wide e (cell e.bytes a (2 * i + 1)) * wide e (cell e.bytes b (2 * i + 1)))) := by
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, ha, lanes_cell]
  rw [map_range_congr (g := fun i => put er (wide e (cell e.bytes a (2 * i)) * wide e (cell e.bytes b (2 * i)) +
        wide e (cell e.bytes a (2 * i + 1)) * wide e (cell e.bytes b (2 * i + 1)))) fun i hi => by
    rw [getD_range (by omega), getD_range (by omega), getD_range (by omega), getD_range (by omega)]; rfl]
  exact congrArg Except.ok (pack_row er n _)

theorem lane_join (hr : Ir.Soft.shape T kr = ⟨e, n + n⟩) (ha : Ir.Soft.shape T ka = ⟨e, n⟩) (a b : List UInt8) :
    Ir.Soft.lane T .vecJoin [kr, ka, ka] [.bits a, .bits b] =
      .ok (row (n + n) e.bytes fun i => if i < n then cell e.bytes a i else cell e.bytes b (i - n)) := by
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, ha, lanes_cell]
  rw [append_range]
  exact congrArg Except.ok (pack_row e _ _)

theorem lane_splat {t : Ir.IT} (hr : Ir.Soft.shape T kr = ⟨.int t, n⟩) (x : Val) (hx : ∀ bs, x ≠ .bits bs) :
    Ir.Soft.lane T .vecSplat [kr, ka] [x] = .ok (row n (El.int t).bytes fun _ => t.rep x.toInt) := by
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, hr]
  rw [show List.replicate n (t.rep x.toInt) = (List.range n).map fun _ => t.rep x.toInt by rw [List.map_const', List.length_range]]
  exact congrArg Except.ok (pack_row _ n _)

theorem lane_splatBits (hr : Ir.Soft.shape T kr = ⟨er, n⟩) (bs : List UInt8) :
    Ir.Soft.lane T .vecSplat [kr, ka] [.bits bs] = .ok (row n er.bytes fun _ => Ir.nat bs) := by
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, hr]
  rw [show List.replicate n (Ir.nat bs) = (List.range n).map fun _ => Ir.nat bs by rw [List.map_const', List.length_range]]
  exact congrArg Except.ok (pack_row _ n _)

theorem lane_extract (hr : Ir.Soft.shape T kr = ⟨er, 1⟩) (ha : Ir.Soft.shape T ka = ⟨e, m⟩) (a : List UInt8) (k : Int)
    (hk : k.toNat < m) : Ir.Soft.lane T .vecExtract [kr, ka, kb] [.bits a, .int k] = .ok (Ir.bytes er.bytes (cell e.bytes a k.toNat)) := by
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, ha, lanes_cell, Val.toInt]
  rw [getD_range hk]
  simp [Ir.Soft.pack]

theorem lane_select (hr : Ir.Soft.shape T kr = ⟨er, n⟩) (hm : Ir.Soft.shape T ka = ⟨e, n⟩) (hb : Ir.Soft.shape T kb = ⟨er, n⟩)
    (c a b : List UInt8) :
    Ir.Soft.lane T .maskSelect [kr, ka, kb, kb] [.bits c, .bits a, .bits b] =
      .ok (row n er.bytes fun i => if cell e.bytes c i != 0 then cell er.bytes a i else cell er.bytes b i) := by
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, hm, hb, lanes_cell, List.map_map, List.zip,
    zip_range]
  exact congrArg Except.ok (pack_row er n _)

theorem lane_permute (hr : Ir.Soft.shape T kr = ⟨er, n⟩) (ha : Ir.Soft.shape T ka = ⟨er, m⟩) (ks : List Ir.Key) (a : List UInt8)
    (ix : Nat → Nat) (hx : ∀ i, i < n → ix i < m) :
    Ir.Soft.lane T .vecPermute (kr :: ka :: ks) (.bits a :: (List.range n).map fun i => .int (ix i)) =
      .ok (row n er.bytes fun i => cell er.bytes a (ix i)) := by
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, ha, lanes_cell, List.drop_succ_cons,
    List.drop_zero, List.map_map]
  rw [map_range_congr (g := fun i => cell er.bytes a (ix i)) fun i hi => by
    simp only [Function.comp, Val.toInt, Int.toNat_natCast]
    exact getD_range (hx i hi) _ _]
  exact congrArg Except.ok (pack_row er n _)

theorem lane_lookup (hr : Ir.Soft.shape T kr = ⟨er, n⟩) (ha : Ir.Soft.shape T ka = ⟨er, n⟩) (hb : Ir.Soft.shape T kb = ⟨eb, n⟩)
    (a b : List UInt8) :
    Ir.Soft.lane T .vecLookup [kr, ka, kb] [.bits a, .bits b] =
      .ok (row n er.bytes fun i => if cell eb.bytes b i < n then cell er.bytes a (cell eb.bytes b i) else 0) := by
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, ha, hb, lanes_cell, List.map_map]
  rw [map_range_congr (g := fun i => if cell eb.bytes b i < n then cell er.bytes a (cell eb.bytes b i) else 0) fun i _ => by
    simp only [Function.comp]
    split
    · exact getD_range (by assumption) _ _
    · exact getD_past (by omega) _ _]
  exact congrArg Except.ok (pack_row er n _)

theorem zipIdx_range {α : Type} (f : Nat → α) (n : Nat) : ((List.range n).map f).zipIdx = (List.range n).map fun i => (f i, i) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

theorem lane_lookup16 (hr : Ir.Soft.shape T kr = ⟨er, n⟩) (ha : Ir.Soft.shape T ka = ⟨er, n⟩) (hn : n % 16 = 0) (a b : List UInt8) :
    Ir.Soft.lane T .vecLookup16 [kr, ka, ka] [.bits a, .bits b] =
      .ok (row n er.bytes fun i => if (cell er.bytes b i).testBit 7 then 0
        else cell er.bytes a (i / 16 * 16 + cell er.bytes b i % 16)) := by
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, ha, lanes_cell, zipIdx_range, List.map_map]
  rw [map_range_congr (g := fun i => if (cell er.bytes b i).testBit 7 then 0
        else cell er.bytes a (i / 16 * 16 + cell er.bytes b i % 16)) fun i hi => by
    simp only [Function.comp]
    split
    · rfl
    · exact getD_range (by omega) _ _]
  exact congrArg Except.ok (pack_row er n _)

theorem lane_toBits (hr : Ir.Soft.shape T kr = ⟨er, 1⟩) (ha : Ir.Soft.shape T ka = ⟨e, m⟩) (a : List UInt8) :
    Ir.Soft.lane T .maskToBits [kr, ka] [.bits a] =
      .ok (Ir.bytes er.bytes (Ir.ofBits ((List.range m).map fun i => cell e.bytes a i != 0))) := by
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, ha, lanes_cell, List.map_map]
  simp [Ir.Soft.pack, Function.comp_def]

theorem lane_maskAll (hr : Ir.Soft.shape T kr = ⟨er, n⟩) : Ir.Soft.lane T .maskAll [kr] [] = .ok (row n er.bytes fun _ => flag er true) := by
  simp only [Ir.Soft.lane, List.headD_cons, hr]
  rw [show List.replicate n true = (List.range n).map fun _ => true by rw [List.map_const', List.length_range]]
  exact congrArg Except.ok (flags_row er n _)

theorem lane_maskNone (hr : Ir.Soft.shape T kr = ⟨er, n⟩) : Ir.Soft.lane T .maskNone [kr] [] = .ok (row n er.bytes fun _ => flag er false) := by
  simp only [Ir.Soft.lane, List.headD_cons, hr]
  rw [show List.replicate n false = (List.range n).map fun _ => false by rw [List.map_const', List.length_range]]
  exact congrArg Except.ok (flags_row er n _)

theorem lane_firstN (hr : Ir.Soft.shape T kr = ⟨er, n⟩) (z : Int) :
    Ir.Soft.lane T .maskFirstN [kr, ka] [.int z] = .ok (row n er.bytes fun i => flag er (decide ((i : Int) < z))) := by
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, hr, Val.toInt]
  exact congrArg Except.ok (flags_row er n _)

theorem lane_same {o : LaneOp} (ho : o = .vecBitcast ∨ o = .vecSplit) (a : List UInt8) (ks : List Ir.Key) :
    Ir.Soft.lane T o ks [.bits a] = .ok a := by
  rcases ho with rfl | rfl <;> rfl

theorem mapM_ok {α ε : Type} {f : Nat → Except ε α} {g : Nat → α} : ∀ {l : List Nat}, (∀ i, i ∈ l → f i = .ok (g i)) →
    l.mapM f = .ok (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.mapM_cons, h x (List.mem_cons_self), mapM_ok fun i hi => h i (List.mem_cons_of_mem _ hi)]
    rfl

theorem mapM_error {α ε : Type} {f : Nat → Except ε α} {n k : Nat} {x : ε} (hk : k < n) (hx : f k = .error x)
    (h : ∀ i, i < k → ∃ y, f i = .ok y) : (List.range n).mapM f = .error x := by
  have hn : n = k + (1 + (n - k - 1)) := by omega
  have hg : ∀ l : List Nat, (∀ i, i ∈ l → ∃ y, f i = .ok y) → ∀ r : List Nat, r.mapM f = .error x → (l ++ r).mapM f = .error x := by
    intro l
    induction l with
    | nil => intro _ r hr; exact hr
    | cons a l ih =>
      intro hl r hr
      obtain ⟨y, hy⟩ := hl a List.mem_cons_self
      rw [List.cons_append, List.mapM_cons, hy, ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) r hr]
      rfl
  rw [hn, List.range_add]
  refine hg _ (fun i hi => h i (List.mem_range.mp hi)) _ ?_
  rw [Nat.add_comm 1, List.range_succ_eq_map, List.map_cons, List.mapM_cons, Nat.add_zero, hx]
  rfl

def div (e : El) (a b : Nat) : Except TrapKind Nat := Ir.Soft.arith e .div a b

theorem lane_div_ok (hr : Ir.Soft.shape T kr = ⟨er, n⟩) (ha : Ir.Soft.shape T ka = ⟨e, n⟩) (a b : List UInt8) {g : Nat → Nat}
    (h : ∀ i, i < n → div e (cell e.bytes a i) (cell e.bytes b i) = .ok (g i)) :
    Ir.Soft.lane T .vecDivLanes [kr, ka, ka] [.bits a, .bits b] = .ok (row n er.bytes g) := by
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, ha, lanes_cell, List.zip, zip_range, List.mapM_map]
  exact (congrArg (Except.map _) (mapM_ok (g := g) fun i hi => h i (List.mem_range.mp hi))).trans (congrArg Except.ok (pack_row er n _))

theorem lane_div_trap (hr : Ir.Soft.shape T kr = ⟨er, n⟩) (ha : Ir.Soft.shape T ka = ⟨e, n⟩) (a b : List UInt8) {k : Nat} {x : TrapKind}
    (hk : k < n) (hx : div e (cell e.bytes a k) (cell e.bytes b k) = .error x)
    (h : ∀ i, i < k → ∃ y, div e (cell e.bytes a i) (cell e.bytes b i) = .ok y) :
    Ir.Soft.lane T .vecDivLanes [kr, ka, ka] [.bits a, .bits b] = .error x := by
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, ha, lanes_cell, List.zip, zip_range, List.mapM_map]
  exact congrArg (Except.map _) (mapM_error hk hx h)

theorem lane_shiftWrap {t : Ir.IT} {o : LaneOp} {p : Ir.Total} (ho : (o = .vecShlWrap ∧ p = .shlWrap) ∨ (o = .vecShrWrap ∧ p = .shrWrap))
    (hr : Ir.Soft.shape T kr = ⟨er, n⟩) (ha : Ir.Soft.shape T ka = ⟨.int t, n⟩) (hb : (Ir.Soft.shape T kb).n = 1) (a : List UInt8) (z : Int) :
    Ir.Soft.lane T o [kr, ka, kb] [.bits a, .int z] =
      .ok (row n er.bytes fun i => Ir.Soft.total (.int t) p (cell (El.int t).bytes a i) (t.rep z)) := by
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, ha, hb, lanes_cell, zipIdx_range, List.map_map,
      ite_true, Val.toInt]
    exact congrArg Except.ok (pack_row er n _)

theorem lane_shiftWrapEach {t : Ir.IT} {o : LaneOp} {p : Ir.Total} (ho : (o = .vecShlWrap ∧ p = .shlWrap) ∨ (o = .vecShrWrap ∧ p = .shrWrap))
    (hr : Ir.Soft.shape T kr = ⟨er, n⟩) (ha : Ir.Soft.shape T ka = ⟨.int t, n⟩) (hn : n ≠ 1) (a b : List UInt8) :
    Ir.Soft.lane T o [kr, ka, ka] [.bits a, .bits b] =
      .ok (row n er.bytes fun i => Ir.Soft.total (.int t) p (cell (El.int t).bytes a i) (cell (El.int t).bytes b i)) := by
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, ha, lanes_cell, zipIdx_range, List.map_map,
      hn, ite_false]
    rw [map_range_congr fun i hi => by simp only [Function.comp]; rw [getD_range hi]]
    exact congrArg Except.ok (pack_row er n _)

theorem lane_shift {t : Ir.IT} {o : LaneOp} {p : Ir.Arith} (ho : (o = .vecShl ∧ p = .shl) ∨ (o = .vecShr ∧ p = .shr))
    (hr : Ir.Soft.shape T kr = ⟨er, n⟩) (ha : Ir.Soft.shape T ka = ⟨.int t, n⟩) (hb : (Ir.Soft.shape T kb).n = 1) (a : List UInt8) (z : Int)
    (h1 : 0 ≤ z) (h2 : z < (8 * (El.int t).bytes : Nat)) {g : Nat → Nat}
    (h : ∀ i, i < n → Ir.Soft.arith (.int t) p (cell (El.int t).bytes a i) (t.rep z) = .ok (g i)) :
    Ir.Soft.lane T o [kr, ka, kb] [.bits a, .int z] = .ok (row n er.bytes g) := by
  rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, ha, hb, lanes_cell, zipIdx_range, List.mapM_map,
      ite_true, Val.toInt, h1, h2, decide_true, Bool.and_self, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
    exact (congrArg (Except.map _) (mapM_ok (g := g) fun i hi => h i (List.mem_range.mp hi))).trans (congrArg Except.ok (pack_row er n _))

theorem lane_shift_trap {t : Ir.IT} {o : LaneOp} (ho : o = .vecShl ∨ o = .vecShr) (hr : Ir.Soft.shape T kr = ⟨er, n⟩)
    (ha : Ir.Soft.shape T ka = ⟨.int t, n⟩) (hb : (Ir.Soft.shape T kb).n = 1) (hn : 0 < n) (a : List UInt8) (z : Int)
    (h : ¬ (0 ≤ z ∧ z < (8 * (El.int t).bytes : Nat))) : Ir.Soft.lane T o [kr, ka, kb] [.bits a, .int z] = .error .overflow := by
  have hd : (!(decide (0 ≤ z) && decide (z < (8 * (El.int t).bytes : Nat)))) = true := by
    rw [← Bool.decide_and, Bool.not_eq_true', decide_eq_false_iff_not]; exact h
  rcases ho with rfl | rfl
  all_goals
    simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, ha, hb, lanes_cell, zipIdx_range, List.mapM_map,
      Val.toInt, hd, decide_true, Bool.and_self, ite_true]
    exact congrArg (Except.map _) (mapM_error (k := 0) (x := TrapKind.overflow) hn rfl (fun i hi => absurd hi (Nat.not_lt_zero i)))

def reduceOf (e : El) : LaneOp → Option (Nat → Nat → Nat)
  | .vecReduceAdd => some fun a b => or0 (Ir.Soft.arith e .add a b)
  | .vecReduceAddWrap => some (Ir.Soft.total e .addWrap)
  | .vecReduceMin => some (Ir.Soft.least e)
  | .vecReduceMax => some (Ir.Soft.most e)
  | .vecReduceAnd => some (Ir.Soft.total e .and)
  | .vecReduceOr => some (Ir.Soft.total e .or)
  | _ => none

theorem lane_reduce {o : LaneOp} {f : Nat → Nat → Nat} (hf : reduceOf e o = some f) (hr : Ir.Soft.shape T kr = ⟨er, 1⟩)
    (ha : Ir.Soft.shape T ka = ⟨e, m⟩) (a : List UInt8) :
    Ir.Soft.lane T o [kr, ka] [.bits a] = .ok (Ir.bytes er.bytes (Ir.Soft.tree f 7 ((List.range m).map (cell e.bytes a)))) := by
  cases o <;> simp only [reduceOf] at hf <;> first | contradiction | skip
  all_goals
    cases hf
    simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, ha, lanes_cell]
    first
      | (simp [Ir.Soft.pack]; done)
      | (simp [Ir.Soft.pack]; rfl)

end

end Wasm.VecIr

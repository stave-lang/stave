import Wasm.VecLookupSmall
import Wasm.VecMaskMem

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir.Soft (El)

def cnt (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | j + 1 => cnt p j + if p j then 1 else 0

theorem cnt_le (p : Nat → Bool) : ∀ j, cnt p j ≤ j
  | 0 => Nat.le_refl 0
  | j + 1 => by have := cnt_le p j; unfold cnt; split <;> omega

def chosen (p : Nat → Bool) (x : Nat → Nat) (j : Nat) : List Nat := (List.range j).filterMap fun i => if p i then some (x i) else none

theorem chosen_next (p : Nat → Bool) (x : Nat → Nat) (j : Nat) : chosen p x (j + 1) = chosen p x j ++ if p j then [x j] else [] := by
  unfold chosen
  rw [List.range_succ, List.filterMap_append]
  cases h : p j <;> simp [h]

theorem chosen_len (p : Nat → Bool) (x : Nat → Nat) : ∀ j, (chosen p x j).length = cnt p j
  | 0 => rfl
  | j + 1 => by rw [chosen_next, List.length_append, chosen_len p x j, cnt]; split <;> rfl

theorem pad_range {l : List Nat} {n : Nat} (h : l.length ≤ n) : l ++ List.replicate (n - l.length) 0 = (List.range n).map fun i => l.getD i 0 := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_map, List.length_range] at h2
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
    by_cases q : i < l.length
    · rw [List.getElem_append_left q, List.getElem?_eq_getElem q]; rfl
    · rw [List.getElem_append_right (by omega), List.getElem_replicate, List.getElem?_eq_none (by omega)]; rfl

theorem flag_on {b : Nat} (hb : 0 < b) (p : Bool) : ((if p then 256 ^ b - 1 else 0) != 0) = p := by
  cases p
  · rfl
  · have h1 : 256 ^ 1 ≤ 256 ^ b := Nat.pow_le_pow_right (by decide) hb
    simp only [ite_true, bne_iff_ne, ne_eq]
    omega

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {w : Value} {T : Ir.Types} {k kr km : Ir.Key} {g : Bool} {sm : Shape} {ls st : List Value} {m : Memory}

theorem flags_on {l : List UInt8} {p : Nat → Bool} (h : Flags sm.bytes n l p) : ((List.range n).map (cell sm.bytes l)).map (· != 0) = (List.range n).map p := by
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  show (cell sm.bytes l i != 0) = p i
  rw [h i (List.mem_range.mp hi), flag_on (bytes_pos sm)]

theorem lane_compress {e : El} (hr : Ir.Soft.shape T kr = ⟨e, n⟩) (hk : Ir.Soft.shape T k = ⟨e, n⟩) (hm : Ir.Soft.shape T km = ⟨laneTy g sm, n⟩) (a : List UInt8) {l : List UInt8} {p : Nat → Bool}
    (h : Flags sm.bytes n l p) :
    Ir.Soft.lane T .vecCompress [kr, k, km] [.bits a, .bits l] = .ok (row n e.bytes fun i => (chosen p (cell e.bytes a) n).getD i 0) := by
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, hk, hm, lanes_cell, laneTy_bytes]
  have e1 : ((List.range n).map (cell sm.bytes l)).map (fun x => x != 0) = (List.range n).map p := flags_on h
  rw [e1, List.zip_map', List.filterMap_map]
  show Except.ok (Ir.Soft.pack ⟨e, n⟩ (chosen p (cell e.bytes a) n ++ List.replicate (n - (chosen p (cell e.bytes a) n).length) 0)) = _
  rw [pad_range (by rw [chosen_len]; exact cnt_le p n), pack_row]

theorem lane_expand {e : El} (hr : Ir.Soft.shape T kr = ⟨e, n⟩) (hk : Ir.Soft.shape T k = ⟨e, n⟩) (hm : Ir.Soft.shape T km = ⟨laneTy g sm, n⟩) (a : List UInt8) {l : List UInt8} {p : Nat → Bool}
    (h : Flags sm.bytes n l p) :
    Ir.Soft.lane T .vecExpand [kr, k, km] [.bits a, .bits l] = .ok (row n e.bytes fun i => if p i then cell e.bytes a (cnt p i) else 0) := by
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, hk, hm, lanes_cell, laneTy_bytes]
  have e1 : ((List.range n).map (cell sm.bytes l)).map (fun x => x != 0) = (List.range n).map p := flags_on h
  rw [e1]
  have key : ∀ j, j ≤ n → ((List.range j).map p).foldl (fun (q : List Nat × Nat) b => if b then (((List.range n).map (cell e.bytes a)).getD q.2 0 :: q.1, q.2 + 1) else (0 :: q.1, q.2)) ([], 0) =
      (((List.range j).map fun i => if p i then cell e.bytes a (cnt p i) else 0).reverse, cnt p j) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega), List.map_append, List.reverse_append]
      have hc := cnt_le p j
      cases hp : p j
      · simp [hp, cnt]
      · simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, hp, ite_true, cnt, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
        rw [getD_range (show cnt p j < n by omega)]
  have e2 := key n (Nat.le_refl n)
  refine congrArg Except.ok ?_
  rw [show ((List.range n).map p).foldl _ (([] : List Nat), 0) = _ from e2, List.reverse_reverse, pack_row]

def packTest (R : Regs) (mb j : Nat) : List Instr := [.localGet R.b, .load .u8 ⟨0, j * mb⟩, .i32Const 1, .intBin .i32 .and]
def packStep (o b : Nat) : List Instr := [.localGet o, .i32Const (BitVec.ofNat 32 b), .intBin .i32 .add, .localSet o]
def packAt (base o p : Nat) : List Instr := [.localGet base, .localGet o, .intBin .i32 .add, .localSet p]

theorem packTest_line {p : Nat → Bool} {f : Nat → Nat} {b j : Nat} {m1 : Memory} (hl : Held R N pa (.i32 pb) pd ls) (hw : m.Wrote m1 pd.toNat (row n b f)) (hbm : Room m pb pd (n * sm.bytes) (n * b))
    (hfl : Flags sm.bytes n (m.slice pb.toNat (n * sm.bytes)) p) (hj : j < n) : line most (packTest R sm.bytes j) ⟨ls, st, m1⟩ = some ⟨ls, .i32 (if p j then 1 else 0) :: st, m1⟩ := by
  have hj1 : j * sm.bytes + sm.bytes ≤ n * sm.bytes := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  have hsb := bytes_pos sm
  have hload : m1.load (pb.toNat + j * sm.bytes) 1 = some ((if p j then 256 ^ sm.bytes - 1 else 0) % 256) := by
    unfold Memory.load
    have hq := hbm.a
    rw [ite_eq_left (by have := hw.2.1; omega), hw.apart, ← Memory.slice_part m pb.toNat (n := n * sm.bytes) (by omega), first_byte hsb _ _ (by rw [Memory.slice_len]; exact hj1), hfl j hj]
    rw [row_len]
    rcases hbm.apart with q | q
    · left; omega
    · right; omega
  have hbit : BitVec.ofNat 32 ((if p j then 256 ^ sm.bytes - 1 else 0) % 256) &&& 1#32 = if p j then 1 else 0 := by
    apply BitVec.eq_of_toNat_eq
    have h9 := flag_first hsb (p j)
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)), show (1#32).toNat = 1 from rfl, Nat.and_one_is_mod, h9]
    cases p j <;> rfl
  unfold packTest
  rw [line_cons (line_get (c := ⟨ls, st, m1⟩) hl.b), line_cons (line_load (op := .u8) (ma := ⟨0, j * sm.bytes⟩) hload), byte_value (Nat.mod_lt _ (by decide)),
    line_cons (c' := ⟨ls, .i32 1 :: .i32 (BitVec.ofNat 32 ((if p j then 256 ^ sm.bytes - 1 else 0) % 256)) :: st, m1⟩) rfl]
  exact line_do rfl (by simp only [plain, IntBin.eval]; rw [← hbit]; rfl)

theorem packAt_line {base o q c b : Nat} {x : BitVec 32} (h1 : ls[base]? = some (.i32 x)) (h2 : ls[o]? = some (.i32 (BitVec.ofNat 32 (c * b)))) (hq : q < ls.length) :
    line most (packAt base o q) ⟨ls, st, m⟩ = some ⟨ls.set q (.i32 (x + BitVec.ofNat 32 (c * b))), st, m⟩ := by
  unfold packAt
  rw [line_cons (line_get (c := ⟨ls, st, m⟩) h1), line_cons (line_get (c := ⟨ls, _, m⟩) h2), line_cons (c' := ⟨ls, .i32 (x + BitVec.ofNat 32 (c * b)) :: st, m⟩) rfl]
  exact line_set hq

theorem packStep_line {o c b : Nat} (h2 : ls[o]? = some (.i32 (BitVec.ofNat 32 (c * b)))) (hq : o < ls.length) :
    line most (packStep o b) ⟨ls, st, m⟩ = some ⟨ls.set o (.i32 (BitVec.ofNat 32 ((c + 1) * b))), st, m⟩ := by
  unfold packStep
  rw [line_cons (line_get (c := ⟨ls, st, m⟩) h2), line_cons (c' := ⟨ls, .i32 (BitVec.ofNat 32 b) :: .i32 (BitVec.ofNat 32 (c * b)) :: st, m⟩) rfl,
    line_cons (c' := ⟨ls, .i32 (BitVec.ofNat 32 (c * b) + BitVec.ofNat 32 b) :: st, m⟩) rfl, ← BitVec.ofNat_add, ← Nat.succ_mul]
  exact line_set hq

theorem when_run (c : Bool) {is : List Instr} (ho : is.all Instr.open_ = true) (ps : List Part) :
    run most (.when_ is :: ps) ⟨ls, .i32 (if c then 1 else 0) :: st, m⟩ = if c then (line most is ⟨ls, st, m⟩).bind (run most ps) else run most ps ⟨ls, st, m⟩ := by
  cases c
  · show (if _ then some _ else none).bind _ = _
    rw [ite_eq_left ho]; rfl
  · show (if _ then line most is _ else none).bind _ = _
    rw [ite_eq_left ho]; rfl

def expandLane (R : Regs) (o : Nat) (q : Nat → Nat) (lo : LoadOp) (so : StoreOp) (mb b al ar j : Nat) : List Part :=
  [.do_ (packTest R mb j), .when_ (packAt R.a o (q j) ++ ((laneIn (q j) lo al b 0 ++ laneOut R so ar b j) ++ packStep o b))]

def compressLane (R : Regs) (o : Nat) (q : Nat → Nat) (lo : LoadOp) (so : StoreOp) (mb b al ar j : Nat) : List Part :=
  [.do_ (packTest R mb j), .when_ (packAt R.d o (q j) ++ (laneIn R.a lo al b j ++ ([.localSet (R.t j), .localGet (q j), .localGet (R.t j), .store so ⟨ar, 0⟩] ++ packStep o b)))]

theorem expand_plain {e : El} {p : Nat → Bool} {lo : LoadOp} {so : StoreOp} (hc : Copies lo so e.bytes) (hb0 : 0 < e.bytes) (hr : Ir.Soft.shape T kr = ⟨e, n⟩) (hk : Ir.Soft.shape T k = ⟨e, n⟩)
    (hm : Ir.Soft.shape T km = ⟨laneTy g sm, n⟩) (hf : Fits R N n) {o al ar : Nat} {q : Nat → Nat} (hof : Free R N o) (hq : ∀ j, j < n → Free R N (q j) ∧ q j ≠ o ∧ R.t j ≠ o)
    (hms : m.size < 2 ^ 32) (ha : Room m pa pd (n * e.bytes) (n * e.bytes)) (hbm : Room m pb pd (n * sm.bytes) (n * e.bytes)) (hfl : Flags sm.bytes n (m.slice pb.toNat (n * sm.bytes)) p)
    (hl : Held R N pa (.i32 pb) pd ls) :
    ∃ ls' m' bs, Held R N pa (.i32 pb) pd ls' ∧
      run most (.do_ (fillCode R.d 0 (n * e.bytes) ++ [.i32Const 0, .localSet o]) :: (List.range n).flatMap (expandLane R o q lo so sm.bytes e.bytes al ar)) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧
      m.Wrote m' pd.toNat bs ∧ Ir.Soft.lane T .vecExpand [kr, k, km] [.bits (m.slice pa.toNat (n * e.bytes)), .bits (m.slice pb.toNat (n * sm.bytes))] = .ok bs := by
  let A := cell e.bytes (m.slice pa.toNat (n * e.bytes))
  let I := fun (j : Nat) (ls : List Value) (m' : Memory) => Held R N pa (.i32 pb) pd ls ∧ ls[o]? = some (.i32 (BitVec.ofNat 32 (cnt p j * e.bytes))) ∧
    m.Wrote m' pd.toNat (row n e.bytes fun i => if i < j ∧ p i then A (cnt p i) else 0)
  have so_ : o < ls.length := by rw [hl.size]; exact hof.size
  have ham := ha.a
  have hdm := ha.d
  obtain ⟨ls', m', ⟨h1, _, h2⟩, h3⟩ := loop_run (most := most) (st := st) (n := n) (I := I) (code := expandLane R o q lo so sm.bytes e.bytes al ar) (fun j hj ls m1 hi => by
      obtain ⟨hl, ho, hw⟩ := hi
      obtain ⟨q1, q2, q3⟩ := hq j hj
      have hcj := cnt_le p j
      have hc1 : cnt p j * e.bytes + e.bytes ≤ n * e.bytes := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have so1 : o < ls.length := by rw [hl.size]; exact hof.size
      unfold expandLane
      rw [run_do (packTest_line hl hw hbm hfl hj), when_run _ rfl]
      cases hp : p j with
      | false =>
        refine ⟨ls, m1, ⟨hl, ?_, ?_⟩, rfl⟩
        · rw [cnt, hp]; exact ho
        · have e : (row n e.bytes fun i => if i < j + 1 ∧ p i then A (cnt p i) else 0) = row n e.bytes fun i => if i < j ∧ p i then A (cnt p i) else 0 := by
            refine row_congr fun i hi => ?_
            by_cases h : i = j
            · subst h; simp [hp]
            · have : (i < j + 1 ∧ p i = true) ↔ (i < j ∧ p i = true) := by constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩)
              simp only [this]
          rw [e]; exact hw
      | true =>
        let u := pa + BitVec.ofNat 32 (cnt p j * e.bytes)
        have hu : u.toNat = pa.toNat + cnt p j * e.bytes := by
          show (pa + BitVec.ofNat 32 (cnt p j * e.bytes)).toNat = _
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := cnt p j * e.bytes) (by omega), Nat.mod_eq_of_lt (by omega)]
        have k1 := hl.set q1 (.i32 u)
        have sq : q j < ls.length := by rw [hl.size]; exact q1.size
        have hj1 : j * e.bytes + e.bytes ≤ n * e.bytes := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
        have hs := hw.2.1
        have hr1 := read_line (most := most) (st := st) (al := al) (j := 0) (r := q j) (p := u) (n := 1) (m := m) (m' := m1) hc.load (List.getElem?_set_self sq) (by decide)
          (by rw [hu]; omega) (q := pd.toNat) (k := n * e.bytes) ⟨hw.2.1, fun a b h => hw.apart (by rw [row_len]; exact h)⟩ (by
            rw [hu]
            rcases ha.apart with x | x
            · left; omega
            · right; omega)
        have hz : cell e.bytes (m.slice u.toNat (1 * e.bytes)) 0 = A (cnt p j) := by
          show Ir.nat (((m.slice u.toNat (1 * e.bytes)).drop (0 * e.bytes)).take e.bytes) = Ir.nat (((m.slice pa.toNat (n * e.bytes)).drop (cnt p j * e.bytes)).take e.bytes)
          rw [Memory.slice_part _ _ (by omega), Memory.slice_part _ _ hc1, hu, Nat.zero_mul, Nat.add_zero]
        rw [hz] at hr1
        obtain ⟨z', e1, e2⟩ := hc.same _ (cell_lt (b := e.bytes) (i := cnt p j) (bs := m.slice pa.toNat (n * e.bytes)))
        have k2 := k1.set (hf.t j hj) (lo.value (A (cnt p j)))
        have go : ((ls.set (q j) (.i32 u)).set (R.t j) (lo.value (A (cnt p j))))[o]? = some (.i32 (BitVec.ofNat 32 (cnt p j * e.bytes))) := by
          rw [List.getElem?_set_ne q3, List.getElem?_set_ne q2]; exact ho
        have st1 : R.t j < (ls.set (q j) (.i32 u)).length := by rw [k1.size]; exact (hf.t j hj).size
        have hout : line most (laneOut R so ar e.bytes j) ⟨ls.set (q j) (.i32 u), lo.value (A (cnt p j)) :: st, m1⟩ =
            some ⟨(ls.set (q j) (.i32 u)).set (R.t j) (lo.value (A (cnt p j))), st, m1.put (pd.toNat + j * e.bytes) (Ir.bytes e.bytes (A (cnt p j)))⟩ := by
          unfold laneOut
          rw [line_cons (line_set st1), line_cons (line_get (c := ⟨_, st, m1⟩) k2.d), line_cons (line_get (c := ⟨_, _, m1⟩) (List.getElem?_set_self st1))]
          refine line_store e1 ?_
          rw [hc.store]
          show m1.store (pd.toNat + j * e.bytes) e.bytes z' = _
          unfold Memory.store
          rw [ite_eq_left (by omega), Memory.put_congr e2]
        refine ⟨_, m1.put (pd.toNat + j * e.bytes) (Ir.bytes e.bytes (A (cnt p j))), ⟨k2.set hof (.i32 (BitVec.ofNat 32 ((cnt p j + 1) * e.bytes))), ?_, ?_⟩, ?_⟩
        · rw [cnt, hp]; exact List.getElem?_set_self (by rw [k2.size]; exact hof.size)
        · have e : (row n e.bytes fun i => if i < j + 1 ∧ p i then A (cnt p i) else 0) =
              row n e.bytes fun i => if i = j then A (cnt p j) else if i < j ∧ p i then A (cnt p i) else 0 := by
            refine row_congr fun i hi => ?_
            by_cases h : i = j
            · subst h; simp [hp]
            · have : (i < j + 1 ∧ p i = true) ↔ (i < j ∧ p i = true) := by constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩)
              rw [ite_eq_right h]; simp only [this]
          rw [e]; exact hw.set hb0 hj _
        · rw [ite_eq_left rfl, line_append, packAt_line hl.a ho sq, Option.bind_some, line_append, line_append, hr1, Option.bind_some, hout, Option.bind_some,
            packStep_line go (by rw [k2.size]; exact hof.size)]
          rfl) n (Nat.le_refl n) (ls.set o (.i32 0)) (m.put pd.toNat (row n e.bytes fun _ => 0))
      ⟨hl.set hof _, by rw [List.getElem?_set_self so_, cnt, Nat.zero_mul]; rfl, by simpa using m.put_wrote pd.toNat (row n e.bytes fun _ => 0)⟩
  refine ⟨ls', m', _, h1, ?_, h2, ?_⟩
  · refine Eq.trans (run_do (c' := ⟨ls.set o (.i32 0), st, m.put pd.toNat (row n e.bytes fun _ => 0)⟩) ?_) h3
    rw [line_append, fill_line hl.d (by omega) (by decide) hdm, zero_cells, Option.bind_some, line_cons (c' := ⟨ls, .i32 0 :: st, _⟩) rfl]
    exact line_set so_
  · rw [lane_expand hr hk hm _ hfl]
    refine congrArg _ (row_congr fun i hi => ?_)
    simp only [hi, true_and]
    rfl

theorem chosen_get (p : Nat → Bool) (x : Nat → Nat) (j i : Nat) (hp : p j = true) : (chosen p x (j + 1)).getD i 0 = if i = cnt p j then x j else (chosen p x j).getD i 0 := by
  rw [chosen_next, hp, getD_app, chosen_len]
  by_cases h : i < cnt p j
  · rw [ite_eq_left h, ite_eq_right (by omega)]
  · rw [ite_eq_right h]
    by_cases h2 : i = cnt p j
    · subst h2; simp
    · rw [ite_eq_right h2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by rw [chosen_len]; omega)]

theorem compress_plain {e : El} {p : Nat → Bool} {lo : LoadOp} {so : StoreOp} (hc : Copies lo so e.bytes) (hb0 : 0 < e.bytes) (hr : Ir.Soft.shape T kr = ⟨e, n⟩) (hk : Ir.Soft.shape T k = ⟨e, n⟩)
    (hm : Ir.Soft.shape T km = ⟨laneTy g sm, n⟩) (hf : Fits R N n) {o al ar : Nat} {q : Nat → Nat} (hof : Free R N o) (hq : ∀ j, j < n → Free R N (q j) ∧ q j ≠ o ∧ R.t j ≠ o ∧ R.t j ≠ q j)
    (hms : m.size < 2 ^ 32) (ha : Room m pa pd (n * e.bytes) (n * e.bytes)) (hbm : Room m pb pd (n * sm.bytes) (n * e.bytes)) (hfl : Flags sm.bytes n (m.slice pb.toNat (n * sm.bytes)) p)
    (hl : Held R N pa (.i32 pb) pd ls) :
    ∃ ls' m' bs, Held R N pa (.i32 pb) pd ls' ∧
      run most (.do_ (fillCode R.d 0 (n * e.bytes) ++ [.i32Const 0, .localSet o]) :: (List.range n).flatMap (compressLane R o q lo so sm.bytes e.bytes al ar)) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧
      m.Wrote m' pd.toNat bs ∧ Ir.Soft.lane T .vecCompress [kr, k, km] [.bits (m.slice pa.toNat (n * e.bytes)), .bits (m.slice pb.toNat (n * sm.bytes))] = .ok bs := by
  let A := cell e.bytes (m.slice pa.toNat (n * e.bytes))
  let I := fun (j : Nat) (ls : List Value) (m' : Memory) => Held R N pa (.i32 pb) pd ls ∧ ls[o]? = some (.i32 (BitVec.ofNat 32 (cnt p j * e.bytes))) ∧
    m.Wrote m' pd.toNat (row n e.bytes fun i => (chosen p A j).getD i 0)
  have so_ : o < ls.length := by rw [hl.size]; exact hof.size
  have ham := ha.a
  have hdm := ha.d
  obtain ⟨ls', m', ⟨h1, _, h2⟩, h3⟩ := loop_run (most := most) (st := st) (n := n) (I := I) (code := compressLane R o q lo so sm.bytes e.bytes al ar) (fun j hj ls m1 hi => by
      obtain ⟨hl, ho, hw⟩ := hi
      obtain ⟨q1, q2, q3, q4⟩ := hq j hj
      have hcj := cnt_le p j
      have hc1 : cnt p j * e.bytes + e.bytes ≤ n * e.bytes := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      unfold compressLane
      rw [run_do (packTest_line hl hw hbm hfl hj), when_run _ rfl]
      cases hp : p j with
      | false =>
        refine ⟨ls, m1, ⟨hl, ?_, ?_⟩, rfl⟩
        · rw [cnt, hp]; exact ho
        · rw [chosen_next, hp]
          simp only [Bool.false_eq_true, ite_false, List.append_nil]
          exact hw
      | true =>
        let u := pd + BitVec.ofNat 32 (cnt p j * e.bytes)
        have hu : u.toNat = pd.toNat + cnt p j * e.bytes := by
          show (pd + BitVec.ofNat 32 (cnt p j * e.bytes)).toNat = _
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := cnt p j * e.bytes) (by omega), Nat.mod_eq_of_lt (by omega)]
        have k1 := hl.set q1 (.i32 u)
        have sq : q j < ls.length := by rw [hl.size]; exact q1.size
        have hs := hw.2.1
        have hr1 := read_line (most := most) (st := st) (al := al) (j := j) (r := R.a) (p := pa) (n := n) (m := m) (m' := m1) hc.load k1.a hj ham (q := pd.toNat) (k := n * e.bytes)
          ⟨hw.2.1, fun a b h => hw.apart (by rw [row_len]; exact h)⟩ ha.apart
        obtain ⟨z', e1, e2⟩ := hc.same _ (cell_lt (b := e.bytes) (i := j) (bs := m.slice pa.toNat (n * e.bytes)))
        have k2 := k1.set (hf.t j hj) (lo.value (A j))
        have go : ((ls.set (q j) (.i32 u)).set (R.t j) (lo.value (A j)))[o]? = some (.i32 (BitVec.ofNat 32 (cnt p j * e.bytes))) := by
          rw [List.getElem?_set_ne q3, List.getElem?_set_ne q2]; exact ho
        have st1 : R.t j < (ls.set (q j) (.i32 u)).length := by rw [k1.size]; exact (hf.t j hj).size
        have hout : line most [.localSet (R.t j), .localGet (q j), .localGet (R.t j), .store so ⟨ar, 0⟩] ⟨ls.set (q j) (.i32 u), lo.value (A j) :: st, m1⟩ =
            some ⟨(ls.set (q j) (.i32 u)).set (R.t j) (lo.value (A j)), st, m1.put (pd.toNat + cnt p j * e.bytes) (Ir.bytes e.bytes (A j))⟩ := by
          rw [line_cons (line_set st1), line_cons (line_get (c := ⟨_, st, m1⟩) (by rw [List.getElem?_set_ne q4]; exact List.getElem?_set_self sq)),
            line_cons (line_get (c := ⟨_, _, m1⟩) (List.getElem?_set_self st1))]
          refine line_store e1 ?_
          rw [hc.store]
          show m1.store (u.toNat + 0) e.bytes z' = _
          unfold Memory.store
          rw [hu, Nat.add_zero, ite_eq_left (by omega), Memory.put_congr e2]
        refine ⟨_, m1.put (pd.toNat + cnt p j * e.bytes) (Ir.bytes e.bytes (A j)), ⟨k2.set hof (.i32 (BitVec.ofNat 32 ((cnt p j + 1) * e.bytes))), ?_, ?_⟩, ?_⟩
        · rw [cnt, hp]; exact List.getElem?_set_self (by rw [k2.size]; exact hof.size)
        · have e3 : (row n e.bytes fun i => (chosen p A (j + 1)).getD i 0) = row n e.bytes fun i => if i = cnt p j then A j else (chosen p A j).getD i 0 :=
            row_congr fun i _ => chosen_get p A j i hp
          rw [e3]; exact hw.set hb0 (by omega) _
        · rw [ite_eq_left rfl, line_append, packAt_line hl.d ho sq, Option.bind_some, line_append, hr1, Option.bind_some, line_append, hout, Option.bind_some,
            packStep_line go (by rw [k2.size]; exact hof.size)]
          rfl) n (Nat.le_refl n) (ls.set o (.i32 0)) (m.put pd.toNat (row n e.bytes fun _ => 0))
      ⟨hl.set hof _, by rw [List.getElem?_set_self so_, cnt, Nat.zero_mul]; rfl, by
        have e4 : (row n e.bytes fun i => (chosen p A 0).getD i 0) = row n e.bytes fun _ => 0 := row_congr fun i _ => rfl
        rw [e4]; exact m.put_wrote pd.toNat (row n e.bytes fun _ => 0)⟩
  refine ⟨ls', m', _, h1, ?_, h2, lane_compress hr hk hm _ hfl⟩
  refine Eq.trans (run_do (c' := ⟨ls.set o (.i32 0), st, m.put pd.toNat (row n e.bytes fun _ => 0)⟩) ?_) h3
  rw [line_append, fill_line hl.d (by omega) (by decide) hdm, zero_cells, Option.bind_some, line_cons (c' := ⟨ls, .i32 0 :: st, _⟩) rfl]
  exact line_set so_

end

end Wasm.VecIr

import Wasm.VecScatterLane

set_option autoImplicit false

namespace Wasm

def Meets (most : Nat) : List Instr → Cfg → (Cfg → Prop) → Prop
  | [], c, P => P c
  | i :: is, c, P => match one most i c with
    | some c' => Meets most is c' P
    | none => match plain most i c.stack c.mem with
      | .ask _ k => (∃ v p, k v = some p) ∧ ∀ v p, k v = some p → Meets most is ⟨c.locals, p.1, p.2⟩ P
      | _ => False

theorem Meets.imp {most : Nat} {P Q : Cfg → Prop} (h : ∀ c, P c → Q c) : ∀ (is : List Instr) (c : Cfg), Meets most is c P → Meets most is c Q
  | [], c, k => h c k
  | i :: is, c, k => by
    unfold Meets at k ⊢
    split at k
    · exact Meets.imp h is _ k
    · split at k
      · exact ⟨k.1, fun v p e => Meets.imp h is _ (k.2 v p e)⟩
      · exact k

theorem Meets.append {most : Nat} {P : Cfg → Prop} (ys : List Instr) : ∀ (xs : List Instr) (c : Cfg), Meets most xs c (fun d => Meets most ys d P) → Meets most (xs ++ ys) c P
  | [], c, k => k
  | i :: is, c, k => by
    rw [List.cons_append]
    unfold Meets at k ⊢
    split at k
    · exact Meets.append ys is _ k
    · split at k
      · exact ⟨k.1, fun v p e => Meets.append ys is _ (k.2 v p e)⟩
      · exact k

theorem Meets.line {most : Nat} {P : Cfg → Prop} : ∀ {is : List Instr} {c d : Cfg}, Wasm.line most is c = some d → P d → Meets most is c P
  | [], c, d, h, k => by cases h; exact k
  | i :: is, c, d, h, k => by
    rw [Wasm.line] at h
    unfold Meets
    cases ho : one most i c with
    | none => rw [ho] at h; cases h
    | some e => rw [ho] at h; exact Meets.line h k

inductive Every (M : Module) (P : State → Prop) : State → Prop
  | here {s : State} : P s → Every M P s
  | next {s t : State} : step M s = .next t → Every M P t → Every M P s
  | ask {s : State} {q : Ask} {k : Value → Option State} : step M s = .ask q k → (∃ v t, k v = some t) → (∀ v t, k v = some t → Every M P t) → Every M P s

theorem Every.goes {M : Module} {P : State → Prop} {s : State} (h : Every M P s) : ∃ t, Goes M s t ∧ P t := by
  induction h with
  | here h => exact ⟨_, .here _, h⟩
  | next e _ ih => obtain ⟨t, h1, h2⟩ := ih; exact ⟨t, .next e h1, h2⟩
  | ask e hx _ ih => obtain ⟨v, t, hv⟩ := hx; obtain ⟨u, h1, h2⟩ := ih v t hv; exact ⟨u, .reply v e hv h1, h2⟩

theorem ask_step {M : Module} {s : State} {fr : Frame} {rest : List Frame} {b : Body} {i : Instr} {q : Ask} {k : Value → Option (List Value × Memory)}
    (h : s.frames = fr :: rest) (hb : M.body? fr.fn = some b) (hi : b.code[fr.pc]? = some i) (hp : plain M.mostPages i fr.stack s.mem = .ask q k) :
    step M s = .ask q fun v => (k v).map fun p => { s with frames := fr.go p.1 :: rest, mem := p.2 } := by
  rw [step_eq h hb hi]
  cases i <;> first
    | exact Eq.trans (b := follow s fr rest (plain M.mostPages _ fr.stack s.mem)) rfl (congrArg (follow s fr rest) hp)
    | (exfalso; revert hp; generalize fr.stack = t; intro hp; cases t <;> cases hp)

theorem Meets.every {M : Module} {b : Body} {P : Cfg → Prop} : ∀ (is : List Instr) {s : State} {fr : Frame} {rest : List Frame}, s.frames = fr :: rest → M.body? fr.fn = some b →
    (∀ j, j < is.length → b.code[fr.pc + j]? = is[j]?) → Meets M.mostPages is ⟨fr.locals, fr.stack, s.mem⟩ P →
    Every M (fun t => ∃ c, P c ∧ t = { s with frames := fr.at_ (fr.pc + is.length) c :: rest, mem := c.mem }) s
  | [], s, fr, rest, h, _, _, k => by
    refine .here ⟨_, k, ?_⟩
    cases s; cases h; rfl
  | i :: is, s, fr, rest, h, hb, hc, k => by
    have h0 := hc 0 (by simp)
    have tail : ∀ (d : Cfg), Meets M.mostPages is d P → Every M (fun t => ∃ c, P c ∧ t = { s with frames := fr.at_ (fr.pc + (i :: is).length) c :: rest, mem := c.mem })
        { s with frames := fr.at_ (fr.pc + 1) d :: rest, mem := d.mem } := by
      intro d hd
      have r := Meets.every is (s := { s with frames := fr.at_ (fr.pc + 1) d :: rest, mem := d.mem }) (fr := fr.at_ (fr.pc + 1) d) (rest := rest) rfl hb (fun j hj => by
        have := hc (j + 1) (by simp; omega)
        rw [show (fr.at_ (fr.pc + 1) d).pc + j = fr.pc + (j + 1) by simp only [Frame.at_]; omega, this]; rfl) hd
      have e : fr.pc + (i :: is).length = fr.pc + 1 + is.length := by simp; omega
      rw [e]; exact r
    unfold Meets at k
    split at k
    · rename_i d hd
      exact .next (one_step h hb (by simpa using h0) hd) (tail d k)
    · split at k
      · rename_i q f hp
        refine .ask (ask_step h hb (by simpa using h0) hp) ?_ ?_
        · obtain ⟨v, p, e⟩ := k.1
          exact ⟨v, _, by rw [e]; rfl⟩
        · intro v t e
          cases hf : f v with
          | none => rw [hf] at e; cases e
          | some p => rw [hf] at e; cases e; exact tail ⟨fr.locals, p.1, p.2⟩ (k.2 v p hf)
      · exact k.elim

namespace VecIr

open Lanes
open Ir (LaneOp)

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {w : Value} {ls st : List Value} {m : Memory} {t : FltTy} {T : Ir.Types} {kr k ka : Ir.Key}

def FltTy.ld : FltTy → LoadOp | .f32 => .f32 | .f64 => .f64
def FltTy.sd : FltTy → StoreOp | .f32 => .f32 | .f64 => .f64

theorem number_value (t : FltTy) {x : Nat} (hx : x < 2 ^ t.shape.bits) : t.number? (t.value x) = some x := by
  cases t
  · exact congrArg some (by show (BitVec.ofNat 32 x).toNat = x; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hx)
  · exact congrArg some (by show (BitVec.ofNat 64 x).toNat = x; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hx)

theorem value_mod (t : FltTy) (x : Nat) : t.value x = t.value (x % 2 ^ t.shape.bits) := by
  cases t
  · exact congrArg Value.f32 (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; exact (Nat.mod_mod ..).symm))
  · exact congrArg Value.f64 (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]; exact (Nat.mod_mod ..).symm))

theorem number_of {t : FltTy} {v : Value} {x : Nat} (h : t.number? v = some x) : v = t.value x ∧ x < 2 ^ t.shape.bits := by
  cases t <;> cases v <;> simp only [FltTy.number?, reduceCtorEq, Option.some.injEq] at h
  · subst h; rename_i b; exact ⟨congrArg Value.f32 (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.isLt])), b.isLt⟩
  · subst h; rename_i b; exact ⟨congrArg Value.f64 (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.isLt])), b.isLt⟩

theorem result_meets {i : Instr} {stk : List Value} {keeps loose : Bool} {x : Nat} {P : Cfg → Prop} (hp : plain most i stk m = t.result keeps loose x st m)
    (h1 : ∀ c : Cfg, c.stack = stk → c.mem = m → one most i c = match plain most i c.stack c.mem with | .ok st m => some { c with stack := st, mem := m } | _ => none)
    (hP : ∀ y, y < 2 ^ t.shape.bits → Near t x y → P ⟨ls, t.value y :: st, m⟩) : Meets most [i] ⟨ls, stk, m⟩ P := by
  have h2 := h1 ⟨ls, stk, m⟩ rfl rfl
  have low : P ⟨ls, t.value x :: st, m⟩ := by
    rw [value_mod]; exact hP _ (Nat.mod_lt _ (Nat.two_pow_pos _)) (.inl rfl)
  unfold Meets
  dsimp only at h2 ⊢
  rw [h2, hp]
  unfold FltTy.result
  by_cases hk : keeps = true
  · rw [ite_eq_left hk]; exact low
  · rw [ite_eq_right hk]
    by_cases hn : t.fmt.isNan x = true
    · rw [ite_eq_left hn]
      refine ⟨⟨t.nan, _, FltTy.reply_nan t loose st m⟩, fun v p e => ?_⟩
      unfold FltTy.reply at e
      split at e
      · rename_i y hy
        split at e
        · rename_i ha
          cases e
          obtain ⟨rfl, hlt⟩ := number_of hy
          refine hP y hlt (.inr ⟨hn, ?_⟩)
          unfold Ir.Soft.Fmt.allowed at ha
          split at ha
          · unfold Ir.Soft.Fmt.arithmetic at ha; rw [Bool.and_eq_true] at ha; exact ha.1
          · unfold Ir.Soft.Fmt.canonical at ha; rw [Bool.and_eq_true] at ha; exact ha.1
        · cases e
      · cases e
    · rw [ite_eq_right hn]; exact low

theorem fltBin_meets (op : FltBin) {x y : Nat} (hx : x < 2 ^ t.shape.bits) (hy : y < 2 ^ t.shape.bits) {P : Cfg → Prop}
    (hP : ∀ z, z < 2 ^ t.shape.bits → Near t (op.eval t.fmt x y) z → P ⟨ls, t.value z :: st, m⟩) : Meets most [.fltBin t op] ⟨ls, t.value y :: t.value x :: st, m⟩ P := by
  refine result_meets (t := t) (keeps := op.keeps) (loose := t.fmt.loose [x, y]) ?_ (fun _ _ _ => rfl) hP
  show (match t.number? (t.value x), t.number? (t.value y) with | some x, some y => t.result op.keeps (t.fmt.loose [x, y]) (op.eval t.fmt x y) st m | _, _ => .stuck .badStack) = _
  rw [number_value t hx, number_value t hy]

theorem fltUn_meets (op : FltUn) {x : Nat} (hx : x < 2 ^ t.shape.bits) {P : Cfg → Prop}
    (hP : ∀ z, z < 2 ^ t.shape.bits → Near t (op.eval t.fmt x) z → P ⟨ls, t.value z :: st, m⟩) : Meets most [.fltUn t op] ⟨ls, t.value x :: st, m⟩ P := by
  refine result_meets (t := t) (keeps := op.keeps) (loose := t.fmt.loose [x]) ?_ (fun _ _ _ => rfl) hP
  show (match t.number? (t.value x) with | some x => t.result op.keeps (t.fmt.loose [x]) (op.eval t.fmt x) st m | none => .stuck .badStack) = _
  rw [number_value t hx]

theorem meets_loop {I : Nat → List Value → Memory → Prop} {code : Nat → List Instr}
    (h : ∀ j, j < n → ∀ ls m, I j ls m → Meets most (code j) ⟨ls, st, m⟩ fun c => c.stack = st ∧ I (j + 1) c.locals c.mem) :
    ∀ k, k ≤ n → ∀ ls m, I 0 ls m → Meets most ((List.range k).flatMap code) ⟨ls, st, m⟩ fun c => c.stack = st ∧ I k c.locals c.mem
  | 0, _, ls, m, hi => ⟨rfl, hi⟩
  | k + 1, hk, ls, m, hi => by
    rw [List.range_succ, List.flatMap_append]
    refine Meets.append _ _ _ ((meets_loop h k (by omega) ls m hi).imp ?_)
    rintro ⟨l, s, m'⟩ ⟨rfl, hi'⟩
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact h k (by omega) l m' hi'

def Reads (m m' : Memory) (p k : Nat) : Prop := m'.size = m.size ∧ ∀ q w, q + w ≤ p ∨ p + k ≤ q → m'.slice q w = m.slice q w

theorem floats_more {J : Nat → List Value → Prop} {mid : Nat → List Instr} {g : Nat → Nat} {ar : Nat} (hf : ∀ j, j < n → Free R N (R.t j)) (hd : pd.toNat + n * t.shape.bytes ≤ m.size) (hl : Held R N pa w pd ls) (h0 : J 0 ls)
    (h : ∀ j, j < n → ∀ ls m', Held R N pa w pd ls → J j ls → Reads m m' pd.toNat (n * t.shape.bytes) →
      Meets most (mid j) ⟨ls, st, m'⟩ fun c => ∃ l y, Held R N pa w pd l ∧ c = ⟨l, t.value y :: st, m'⟩ ∧ y < 2 ^ t.shape.bits ∧ Near t (g j) y ∧ J (j + 1) (l.set (R.t j) (t.value y))) :
    Meets most ((List.range n).flatMap fun j => mid j ++ laneOut R (FltTy.sd t) ar t.shape.bytes j) ⟨ls, st, m⟩ fun c =>
      c.stack = st ∧ Held R N pa w pd c.locals ∧ J n c.locals ∧ ∃ f, m.Wrote c.mem pd.toNat (row n t.shape.bytes f) ∧ ∀ i, i < n → Near t (g i) (f i) := by
  let I := fun (j : Nat) (ls : List Value) (m' : Memory) => Held R N pa w pd ls ∧ J j ls ∧ ∃ f, m.Wrote m' pd.toNat (row n t.shape.bytes f) ∧ ∀ i, i < n → i < j → Near t (g i) (f i)
  have hb0 : 0 < t.shape.bytes := by cases t <;> decide
  have hc : Copies (FltTy.ld t) (FltTy.sd t) t.shape.bytes := by cases t; exact copies_f32; exact copies_f64
  have start : I 0 ls m := by
    refine ⟨hl, h0, cell t.shape.bytes (m.slice pd.toNat (n * t.shape.bytes)), ?_, fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩
    rw [row_cells hb0 (Memory.slice_len _ _ _)]
    exact ⟨by rw [Memory.slice_len], rfl, fun _ _ => rfl⟩
  refine (meets_loop (I := I) (fun j hj ls m1 hi => ?_) n (Nat.le_refl n) ls m start).imp ?_
  · obtain ⟨hl, hJ, f, hw, hf'⟩ := hi
    refine Meets.append _ _ _ ((h j hj ls m1 hl hJ ⟨hw.2.1, fun q w ho => hw.apart (by rw [row_len]; exact ho)⟩).imp ?_)
    rintro _ ⟨ls, y, hl, rfl, hy, hn, hJ'⟩
    have hj1 : j * t.shape.bytes + t.shape.bytes ≤ n * t.shape.bytes := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    have hs := hw.2.1
    have k1 := hl.set (hf j hj) (t.value y)
    have st1 : m1.store (pd.toNat + j * t.shape.bytes) (FltTy.sd t).bytes y = some (m1.put (pd.toNat + j * t.shape.bytes) (Ir.bytes t.shape.bytes y)) := by
      rw [hc.store]; unfold Memory.store; rw [ite_eq_left (by omega)]
    have num_ : (FltTy.sd t).number (t.value y) = some y := by
      have := number_value t hy
      cases t <;> exact this
    refine Meets.line (d := ⟨ls.set (R.t j) (t.value y), st, m1.put (pd.toNat + j * t.shape.bytes) (Ir.bytes t.shape.bytes y)⟩) ?_ ⟨rfl, k1, hJ', fun i => if i = j then y else f i, hw.set hb0 hj y, ?_⟩
    · unfold laneOut
      rw [line_cons (line_set (by rw [hl.size]; exact (hf j hj).size)), line_cons (line_get (c := ⟨_, st, _⟩) k1.d),
        line_cons (line_get (c := ⟨_, .i32 pd :: st, _⟩) (v := t.value y) (by rw [List.getElem?_set_self (by rw [hl.size]; exact (hf j hj).size)]))]
      exact line_store num_ st1
    · intro i hi hij
      dsimp only
      by_cases e : i = j
      · subst e; rw [ite_eq_left rfl]; exact hn
      · rw [ite_eq_right e]; exact hf' i hi (by omega)
  · rintro c ⟨h1, h2, h5, f, h3, h4⟩
    exact ⟨h1, h2, h5, f, h3, fun i hi => h4 i hi hi⟩

theorem floats_plain {mid : Nat → List Instr} {g : Nat → Nat} {ar : Nat} (hf : ∀ j, j < n → Free R N (R.t j)) (hd : pd.toNat + n * t.shape.bytes ≤ m.size) (hl : Held R N pa w pd ls)
    (h : ∀ j, j < n → ∀ ls m', Held R N pa w pd ls → Reads m m' pd.toNat (n * t.shape.bytes) →
      Meets most (mid j) ⟨ls, st, m'⟩ fun c => ∃ l y, Held R N pa w pd l ∧ c = ⟨l, t.value y :: st, m'⟩ ∧ y < 2 ^ t.shape.bits ∧ Near t (g j) y) :
    Meets most ((List.range n).flatMap fun j => mid j ++ laneOut R (FltTy.sd t) ar t.shape.bytes j) ⟨ls, st, m⟩ fun c =>
      c.stack = st ∧ Held R N pa w pd c.locals ∧ ∃ f, m.Wrote c.mem pd.toNat (row n t.shape.bytes f) ∧ ∀ i, i < n → Near t (g i) (f i) := by
  refine (floats_more (g := g) (J := fun _ _ => True) hf hd hl trivial fun j hj ls m' hh _ hr => (h j hj ls m' hh hr).imp ?_).imp ?_
  · rintro c ⟨l, y, h1, h2, h3, h4⟩; exact ⟨l, y, h1, h2, h3, h4, trivial⟩
  · rintro c ⟨h1, h2, _, h3⟩; exact ⟨h1, h2, h3⟩

theorem read_line {lo : LoadOp} {r al b j : Nat} {p : BitVec 32} {m' : Memory} (hb : lo.bytes = b) (hr : ls[r]? = some (.i32 p)) (hj : j < n) (hs : p.toNat + n * b ≤ m.size)
    {q k : Nat} (h : Reads m m' q k) (hap : Apart p.toNat (n * b) q k) : line most (laneIn r lo al b j) ⟨ls, st, m'⟩ = some ⟨ls, lo.value (cell b (m.slice p.toNat (n * b)) j) :: st, m'⟩ := by
  have hj1 : j * b + b ≤ n * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  have far : p.toNat + j * b + b ≤ q ∨ q + k ≤ p.toNat + j * b := by
    rcases hap with x | x
    · left; omega
    · right; omega
  have hload : m'.load (p.toNat + j * b) b = some (cell b (m.slice p.toNat (n * b)) j) := by
    unfold Memory.load cell
    rw [ite_eq_left (by rw [h.1]; omega), h.2 _ _ far, Memory.slice_part _ _ hj1]
  unfold laneIn
  rw [line_cons (line_get (c := ⟨ls, st, m'⟩) hr)]
  exact line_load (by rw [hb]; exact hload)

def Nears (t : FltTy) (n : Nat) (o : Except Ir.TrapKind (List UInt8)) (bs : List UInt8) : Prop :=
  ∃ g f, o = .ok (row n t.shape.bytes g) ∧ bs = row n t.shape.bytes f ∧ ∀ i, i < n → Near t (g i) (f i)

def scalarBin : LaneOp → Option FltBin
  | .vecAdd => some .add | .vecSub => some .sub | .vecMul => some .mul | .vecDiv => some .div | .vecCopysign => some .copysign
  | _ => none

theorem ld_value (t : FltTy) (x : Nat) : (FltTy.ld t).value x = t.value x := by cases t <;> rfl
theorem ld_bytes (t : FltTy) : (FltTy.ld t).bytes = t.shape.bytes := by cases t <;> rfl

theorem cell_flt (t : FltTy) (l : List UInt8) (i : Nat) : cell t.shape.bytes l i < 2 ^ t.shape.bits := by
  have := cell_lt (b := t.shape.bytes) (i := i) (bs := l)
  rwa [octet_pow] at this

theorem fltBin_plain {o : LaneOp} {op : FltBin} (ho : scalarBin o = some op) (hk : Ir.Soft.shape T k = ⟨fltEl t, n⟩) {al ar : Nat} (hf : ∀ j, j < n → Free R N (R.t j))
    (ha : Room m pa pd (n * t.shape.bytes) (n * t.shape.bytes)) (hb : Room m pb pd (n * t.shape.bytes) (n * t.shape.bytes)) (hl : Held R N pa (.i32 pb) pd ls) :
    Meets most ((List.range n).flatMap fun j => (laneIn R.a (FltTy.ld t) al t.shape.bytes j ++ (laneIn R.b (FltTy.ld t) al t.shape.bytes j ++ [.fltBin t op])) ++ laneOut R (FltTy.sd t) ar t.shape.bytes j) ⟨ls, st, m⟩
      fun c => c.stack = st ∧ Held R N pa (.i32 pb) pd c.locals ∧ ∃ bs, m.Wrote c.mem pd.toNat bs ∧
        Nears t n (Ir.Soft.lane T o [k, k, k] [.bits (m.slice pa.toNat (n * t.shape.bytes)), .bits (m.slice pb.toNat (n * t.shape.bytes))]) bs := by
  let A := cell t.shape.bytes (m.slice pa.toNat (n * t.shape.bytes))
  let B := cell t.shape.bytes (m.slice pb.toNat (n * t.shape.bytes))
  refine (floats_plain (g := fun i => op.eval t.fmt (A i) (B i)) hf ha.d hl fun j hj ls m' hh hr => ?_).imp ?_
  · refine Meets.append _ _ _ (Meets.line (read_line (ld_bytes t) hh.a hj ha.a hr ha.apart) ?_)
    refine Meets.append _ _ _ (Meets.line (read_line (ld_bytes t) hh.b hj hb.a hr hb.apart) ?_)
    rw [ld_value, ld_value]
    exact fltBin_meets op (cell_flt t _ _) (cell_flt t _ _) fun z hz hn => ⟨ls, z, hh, rfl, hz, hn⟩
  · rintro c ⟨h1, h2, f, h3, h4⟩
    refine ⟨h1, h2, _, h3, fun i => op.eval t.fmt (A i) (B i), f, ?_, rfl, h4⟩
    cases o <;> simp only [scalarBin] at ho <;> first | contradiction | skip
    all_goals
      cases ho
      rw [lane_cell2 rfl hk hk hk, fltEl_bytes]
      rfl

theorem fltUn_plain {o : LaneOp} {op : FltUn} (ho : fltUn o = some op) (hk : Ir.Soft.shape T k = ⟨fltEl t, n⟩) {al ar : Nat} (hf : ∀ j, j < n → Free R N (R.t j))
    (ha : Room m pa pd (n * t.shape.bytes) (n * t.shape.bytes)) (hl : Held R N pa w pd ls) :
    Meets most ((List.range n).flatMap fun j => (laneIn R.a (FltTy.ld t) al t.shape.bytes j ++ [.fltUn t op]) ++ laneOut R (FltTy.sd t) ar t.shape.bytes j) ⟨ls, st, m⟩
      fun c => c.stack = st ∧ Held R N pa w pd c.locals ∧ ∃ bs, m.Wrote c.mem pd.toNat bs ∧
        Nears t n (Ir.Soft.lane T o [k, k] [.bits (m.slice pa.toNat (n * t.shape.bytes))]) bs := by
  let A := cell t.shape.bytes (m.slice pa.toNat (n * t.shape.bytes))
  refine (floats_plain (g := fun i => op.eval t.fmt (A i)) hf ha.d hl fun j hj ls m' hh hr => ?_).imp ?_
  · refine Meets.append _ _ _ (Meets.line (read_line (ld_bytes t) hh.a hj ha.a hr ha.apart) ?_)
    rw [ld_value]
    exact fltUn_meets op (cell_flt t _ _) fun z hz hn => ⟨ls, z, hh, rfl, hz, hn⟩
  · rintro c ⟨h1, h2, f, h3, h4⟩
    refine ⟨h1, h2, _, h3, fun i => op.eval t.fmt (A i), f, ?_, rfl, h4⟩
    cases o <;> simp only [fltUn] at ho <;> first | contradiction | skip
    all_goals
      cases ho
      rw [lane_cell1 rfl hk hk, fltEl_bytes]
      rfl

end

end VecIr

end Wasm

import Wasm.VecNest

set_option autoImplicit false

namespace Wasm

namespace Nest

def join : Nest → Nest → Nest
  | .done, u => u
  | .do_ is k, u => .do_ is (k.join u)
  | .when_ a k, u => .when_ a (k.join u)
  | .fork a b k, u => .fork a b (k.join u)

def all : List Nest → Nest := List.foldr join .done

theorem join_flat : ∀ t u : Nest, (t.join u).flat = t.flat ++ u.flat
  | .done, u => rfl
  | .do_ is k, u => by rw [join, flat, join_flat k u, flat, List.append_assoc]
  | .when_ a k, u => by rw [join, flat, join_flat k u, flat]; simp only [List.append_assoc]
  | .fork a b k, u => by rw [join, flat, join_flat k u, flat]; simp only [List.append_assoc]

theorem all_flat : ∀ ts : List Nest, (all ts).flat = ts.flatMap flat
  | [] => rfl
  | t :: ts => by rw [List.flatMap_cons, ← all_flat ts]; exact join_flat t (all ts)

theorem Meets.imp {most : Nat} : ∀ (t : Nest) {P Q : Cfg → Prop} (_ : ∀ c, P c → Q c) (c : Cfg), t.Meets most c P → t.Meets most c Q := by
  intro t
  induction t with
  | done => intro P Q h c k; exact h c k
  | do_ is k ih => intro P Q h c m; exact Wasm.Meets.imp (fun d => ih h d) is c m
  | when_ a k iha ihk =>
    rintro P Q h c ⟨h1, v, st, h2, h3, h4⟩
    exact ⟨h1, v, st, h2, fun hv => iha (fun d => ihk h d) _ (h3 hv), fun hv => ihk h _ (h4 hv)⟩
  | fork a b k iha ihb ihk =>
    rintro P Q h c ⟨h0, h1, v, st, h2, h3, h4⟩
    exact ⟨h0, h1, v, st, h2, fun hv => iha (fun d => ihk h d) _ (h3 hv), fun hv => ihb (fun d => ihk h d) _ (h4 hv)⟩

theorem Meets.join {most : Nat} : ∀ (t u : Nest) {P : Cfg → Prop} (c : Cfg), t.Meets most c (fun d => u.Meets most d P) → (t.join u).Meets most c P := by
  intro t
  induction t with
  | done => intro u P c k; exact k
  | do_ is k ih => intro u P c m; exact Wasm.Meets.imp (fun d => ih u d) is c m
  | when_ a k iha ihk =>
    rintro u P c ⟨h1, v, st, h2, h3, h4⟩
    exact ⟨h1, v, st, h2, fun hv => Meets.imp a (fun d => ihk u d) _ (h3 hv), fun hv => ihk u _ (h4 hv)⟩
  | fork a b k iha ihb ihk =>
    rintro u P c ⟨h0, h1, v, st, h2, h3, h4⟩
    exact ⟨h0, h1, v, st, h2, fun hv => Meets.imp a (fun d => ihk u d) _ (h3 hv), fun hv => Meets.imp b (fun d => ihk u d) _ (h4 hv)⟩

theorem lanes_meet {most n : Nat} {st : List Value} {code : Nat → Nest} {I : Nat → List Value → Memory → Prop}
    (h : ∀ j, j < n → ∀ ls m, I j ls m → (code j).Meets most ⟨ls, st, m⟩ fun c => c.stack = st ∧ I (j + 1) c.locals c.mem) :
    ∀ k j, j + k = n → ∀ ls m, I j ls m → (all ((List.range' j k).map code)).Meets most ⟨ls, st, m⟩ fun c => c.stack = st ∧ I n c.locals c.mem
  | 0, j, hj, ls, m, hi => by cases hj; exact ⟨rfl, hi⟩
  | k + 1, j, hj, ls, m, hi => by
    refine Meets.join _ _ _ (Meets.imp _ ?_ _ (h j (by omega) ls m hi))
    rintro ⟨l, s, m'⟩ ⟨rfl, hi'⟩
    exact lanes_meet h k (j + 1) (by omega) l m' hi'

end Nest

namespace VecIr

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {w : Value} {ls st : List Value} {m : Memory} {t : FltTy} {T : Ir.Types} {kr k ka : Ir.Key}

def keepCode (R : Regs) (t : FltTy) (ar j r : Nat) : List Instr := [.localGet R.d, .localGet r, .store (FltTy.sd t) ⟨ar, j * t.shape.bytes⟩]

def pickCode (R : Regs) (t : FltTy) (less : Bool) (ar j r : Nat) : List Instr :=
  [.localGet (R.x j), .localGet (R.y j)] ++ ([.fltBin t (if less then .min else .max)] ++ [.localSet r, .localGet R.d, .localGet r, .store (FltTy.sd t) ⟨ar, j * t.shape.bytes⟩])

def selfCode (t : FltTy) (r : Nat) : List Instr := [.localGet r, .localGet r, .fltRel t .eq]

def numLane (R : Regs) (t : FltTy) (less : Bool) (q : Nat → Nat) (al ar j : Nat) : Nest :=
  .do_ (twoF R t al j (selfCode t (R.x j)))
    (.fork (.do_ (selfCode t (R.y j)) (.fork (.do_ (pickCode R t less ar j (R.t j)) .done) (.do_ (keepCode R t ar j (R.x j)) .done) .done))
      (.do_ (selfCode t (R.y j)) (.fork (.do_ (keepCode R t ar j (R.y j)) .done) (.do_ (pickCode R t less ar j (q j)) .done) .done)) .done)

theorem self_line {x r : Nat} (hx : x < 2 ^ t.shape.bits) (hr : ls[r]? = some (t.value x)) : line most (selfCode t r) ⟨ls, st, m⟩ = some ⟨ls, bool (!t.fmt.isNan x) :: st, m⟩ := by
  unfold selfCode
  rw [line_cons (line_get (c := ⟨ls, st, m⟩) hr), line_cons (line_get (c := ⟨ls, _, m⟩) hr), rel_line _ hx hx]
  have e : FltRel.eval .eq t.fmt x x = !t.fmt.isNan x := by
    rw [← order_self]; unfold FltRel.eval
    cases t.fmt.order x x <;> rfl
  rw [e]

def Laid (R : Regs) (N : Nat) (pa pb pd : BitVec 32) (m : Memory) (t : FltTy) (n : Nat) (g : Nat → Nat) (j : Nat) (ls : List Value) (m' : Memory) : Prop :=
  Held R N pa (.i32 pb) pd ls ∧ ∃ f, m.Wrote m' pd.toNat (row n t.shape.bytes f) ∧ ∀ i, i < n → i < j → Near t (g i) (f i)

theorem Laid.put {g : Nat → Nat} {j : Nat} {m' : Memory} (h : Laid R N pa pb pd m t n g j ls m') (hj : j < n) (hd : pd.toNat + n * t.shape.bytes ≤ m.size) {y : Nat} (hy : y < 2 ^ t.shape.bits) (hn : Near t (g j) y) :
    ∃ m2, (∀ (l : List Value) (ar : Nat), line most [.store (FltTy.sd t) ⟨ar, j * t.shape.bytes⟩] ⟨l, t.value y :: .i32 pd :: st, m'⟩ = some ⟨l, st, m2⟩) ∧ Laid R N pa pb pd m t n g (j + 1) ls m2 := by
  obtain ⟨hl, f, hw, hf'⟩ := h
  have hb0 : 0 < t.shape.bytes := by cases t <;> decide
  have hc : Copies (FltTy.ld t) (FltTy.sd t) t.shape.bytes := by cases t; exact copies_f32; exact copies_f64
  have hj1 : j * t.shape.bytes + t.shape.bytes ≤ n * t.shape.bytes := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  have hs := hw.2.1
  have num_ : (FltTy.sd t).number (t.value y) = some y := by
    have := number_value t hy
    cases t <;> exact this
  refine ⟨m'.put (pd.toNat + j * t.shape.bytes) (Ir.bytes t.shape.bytes y), fun l ar => line_store num_ ?_, hl, fun i => if i = j then y else f i, hw.set hb0 hj y, ?_⟩
  · rw [hc.store]; unfold Memory.store; rw [ite_eq_left (by dsimp only; omega)]
  · intro i hi hij
    dsimp only
    by_cases e : i = j
    · subst e; rw [ite_eq_left rfl]; exact hn
    · rw [ite_eq_right e]; exact hf' i hi (by omega)

theorem num_plain (less : Bool) (hk : Ir.Soft.shape T k = ⟨fltEl t, n⟩) {al ar : Nat} (hf : Fits R N n) {q : Nat → Nat} (hq : ∀ j, j < n → Free R N (q j))
    (ha : Room m pa pd (n * t.shape.bytes) (n * t.shape.bytes)) (hb : Room m pb pd (n * t.shape.bytes) (n * t.shape.bytes)) (hl : Held R N pa (.i32 pb) pd ls) :
    (Nest.all ((List.range n).map (numLane R t less q al ar))).Meets most ⟨ls, st, m⟩
      fun c => c.stack = st ∧ Held R N pa (.i32 pb) pd c.locals ∧ ∃ bs, m.Wrote c.mem pd.toNat bs ∧
        Nears t n (Ir.Soft.lane T (if less then .vecMinNum else .vecMaxNum) [k, k, k] [.bits (m.slice pa.toNat (n * t.shape.bytes)), .bits (m.slice pb.toNat (n * t.shape.bytes))]) bs := by
  let A := cell t.shape.bytes (m.slice pa.toNat (n * t.shape.bytes))
  let B := cell t.shape.bytes (m.slice pb.toNat (n * t.shape.bytes))
  let g := fun i => t.fmt.bin (if less then .minNum else .maxNum) (A i) (B i)
  have hb0 : 0 < t.shape.bytes := by cases t <;> decide
  have start : Laid R N pa pb pd m t n g 0 ls m := by
    refine ⟨hl, cell t.shape.bytes (m.slice pd.toNat (n * t.shape.bytes)), ?_, fun i _ hi => absurd hi (Nat.not_lt_zero _)⟩
    rw [row_cells hb0 (Memory.slice_len _ _ _)]
    exact ⟨by rw [Memory.slice_len], rfl, fun _ _ => rfl⟩
  have main := Nest.lanes_meet (most := most) (st := st) (n := n) (code := numLane R t less q al ar) (I := Laid R N pa pb pd m t n g) (fun j hj ls m1 hi => ?_) n 0 (Nat.zero_add n) ls m start
  · rw [List.range_eq_range']
    refine Nest.Meets.imp _ ?_ _ main
    rintro c ⟨h1, h2, f, h3, h4⟩
    refine ⟨h1, h2, _, h3, g, f, ?_, rfl, fun i hi => h4 i hi hi⟩
    cases less
    all_goals
      rw [lane_cell2 rfl hk hk hk, fltEl_bytes]
      rfl
  · have hA : A j < 2 ^ t.shape.bits := cell_flt t _ _
    have hB : B j < 2 ^ t.shape.bits := cell_flt t _ _
    have hr : Reads m m1 pd.toNat (n * t.shape.bytes) := by
      obtain ⟨_, f, hw, _⟩ := hi
      exact ⟨hw.2.1, fun q w ho => hw.apart (by rw [row_len]; exact ho)⟩
    obtain ⟨k1, gx, gy, e⟩ := twoF_line (most := most) (st := st) (al := al) (is := selfCode t (R.x j)) hf hj hi.1 ha hb hr
    generalize hL : ((ls.set (R.x j) (t.value (A j))).set (R.y j) (t.value (B j))) = L at *
    have hi' : Laid R N pa pb pd m t n g j L m1 := ⟨k1, hi.2⟩
    have keep : ∀ (r y : Nat), L[r]? = some (t.value y) → y < 2 ^ t.shape.bits → Near t (g j) y →
        Wasm.Meets most (keepCode R t ar j r) ⟨L, st, m1⟩ fun c => c.stack = st ∧ Laid R N pa pb pd m t n g (j + 1) c.locals c.mem := by
      intro r y h1 h2 h3
      obtain ⟨m2, e2, i2⟩ := hi'.put (most := most) (st := st) hj ha.d h2 h3
      refine Wasm.Meets.line (d := ⟨L, st, m2⟩) ?_ ⟨rfl, i2⟩
      unfold keepCode
      rw [line_cons (line_get (c := ⟨L, st, m1⟩) k1.d), line_cons (line_get (c := ⟨L, _, m1⟩) h1)]
      exact e2 L ar
    have pick : ∀ r, Free R N r → (∀ z, Near t (FltBin.eval (if less then .min else .max) t.fmt (A j) (B j)) z → Near t (g j) z) →
        Wasm.Meets most (pickCode R t less ar j r) ⟨L, st, m1⟩ fun c => c.stack = st ∧ Laid R N pa pb pd m t n g (j + 1) c.locals c.mem := by
      intro r hr h1
      unfold pickCode
      refine Wasm.Meets.append _ _ _ (Wasm.Meets.line (d := ⟨L, t.value (B j) :: t.value (A j) :: st, m1⟩) ?_ ?_)
      · rw [line_cons (line_get (c := ⟨L, st, m1⟩) gx), line_get (c := ⟨L, _, m1⟩) gy]
      · refine Wasm.Meets.append _ _ _ (fltBin_meets _ hA hB fun z hz hn => ?_)
        have k2 := k1.set hr (t.value z)
        have hi2 : Laid R N pa pb pd m t n g j (L.set r (t.value z)) m1 := ⟨k2, hi.2⟩
        obtain ⟨m2, e2, i2⟩ := hi2.put (most := most) (st := st) hj ha.d hz (h1 z hn)
        have sT : r < L.length := by rw [k1.size]; exact hr.size
        refine Wasm.Meets.line (d := ⟨L.set r (t.value z), st, m2⟩) ?_ ⟨rfl, i2⟩
        rw [line_cons (line_set sT), line_cons (line_get (c := ⟨_, st, m1⟩) k2.d), line_cons (line_get (c := ⟨_, _, m1⟩) (List.getElem?_set_self sT))]
        exact e2 _ ar
    have yes : ∀ {b : Bool}, (if b = true then (1 : BitVec 32) else 0) ≠ 0 → b = true := fun {b} h => by cases b; exact absurd rfl h; rfl
    have no : ∀ {b : Bool}, (if b = true then (1 : BitVec 32) else 0) = 0 → b = false := fun {b} h => by cases b; rfl; exact absurd h (by decide)
    have gj : g j = if t.fmt.isNan (A j) && t.fmt.isNan (B j) then t.fmt.pick (A j) (B j) else if t.fmt.isNan (A j) then B j else if t.fmt.isNan (B j) then A j
        else FltBin.eval (if less then .min else .max) t.fmt (A j) (B j) := by
      show t.fmt.bin (if less then .minNum else .maxNum) (A j) (B j) = _
      cases h1 : t.fmt.isNan (A j) <;> cases h2 : t.fmt.isNan (B j) <;> cases less <;> simp [Ir.Soft.Fmt.bin, FltBin.eval, h1, h2]
    have ej : t.fmt.isNan (A j) = true → t.fmt.isNan (B j) = true → FltBin.eval (if less then .min else .max) t.fmt (A j) (B j) = t.fmt.pick (A j) (B j) := by
      intro h1 h2
      cases less <;> simp [Ir.Soft.Fmt.bin, FltBin.eval, h1, h2]
    have self_ : ∀ {x : Nat}, x < 2 ^ t.shape.bits → Near t x x := fun h => .inl (Nat.mod_eq_of_lt h).symm
    refine Wasm.Meets.line (e.trans (self_line hA gx)) ?_
    refine ⟨rfl, rfl, _, st, rfl, ?_, ?_⟩
    · intro h1
      have n1 : t.fmt.isNan (A j) = false := by simpa using yes h1
      refine Wasm.Meets.line (self_line hB gy) ⟨rfl, rfl, _, st, rfl, fun h2 => ?_, fun h2 => ?_⟩
      · have n2 : t.fmt.isNan (B j) = false := by simpa using yes h2
        rw [n1, n2] at gj
        exact pick _ (hf.t j hj) fun z h => by rw [gj]; exact h
      · have n2 : t.fmt.isNan (B j) = true := by simpa using no h2
        rw [n1, n2] at gj
        exact keep _ _ gx hA (by rw [gj]; exact self_ hA)
    · intro h1
      have n1 : t.fmt.isNan (A j) = true := by simpa using no h1
      refine Wasm.Meets.line (self_line hB gy) ⟨rfl, rfl, _, st, rfl, fun h2 => ?_, fun h2 => ?_⟩
      · have n2 : t.fmt.isNan (B j) = false := by simpa using yes h2
        rw [n1, n2] at gj
        exact keep _ _ gy hB (by rw [gj]; exact self_ hB)
      · have n2 : t.fmt.isNan (B j) = true := by simpa using no h2
        rw [n1, n2] at gj
        exact pick _ (hq j hj) fun z h => by rw [gj]; rw [ej n1 n2] at h; exact h

end

end VecIr

end Wasm

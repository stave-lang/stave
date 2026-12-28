import Wasm.VecMaskMem

set_option autoImplicit false

namespace Wasm.VecIr

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {si : Shape} {ls st : List Value} {m : Memory}

def scatterLane (R : Regs) (tb tl iv el ai al ar b : Nat) (si : Shape) (lo : LoadOp) (so : StoreOp) (trap : List Instr) (j : Nat) : List Part :=
  indexCode R tl iv ai si trap j ++
    [.do_ (addrCode [.localGet tb, .cvt .wrap] [.localGet iv, .cvt .wrap] b el ++ (laneIn R.a lo al b j ++ putCode el (R.t j) so ar b 0))]

theorem scatter_plain {lo : LoadOp} {so : StoreOp} {b : Nat} (hc : Copies lo so b) {tb tl iv el ai al ar : Nat} {ptr len : BitVec 64} {trap : List Instr}
    (ht : trap.all Instr.open_ = true) (hf : Fits R N n) (hiv : Free R N iv) (hel : Free R N el) (htb : ∀ j, j < n → R.t j ≠ tb ∧ R.t j ≠ tl ∧ R.t j ≠ el) (h1 : iv ≠ tb ∧ iv ≠ tl)
    (h2 : el ≠ tb ∧ el ≠ tl) (hms : m.size < 2 ^ 32) (hi : pb.toNat + n * si.bytes ≤ m.size) (hia : Apart pb.toNat (n * si.bytes) ptr.toNat (len.toNat * b))
    (hta : ptr.toNat + len.toNat * b ≤ m.size) (hv : pa.toNat + n * b ≤ m.size) (hap : Apart pa.toNat (n * b) ptr.toNat (len.toNat * b))
    (hl : Held R N pa (.i32 pb) pd ls) (hsl : Slice tb tl ptr len ls) :
    let I := cell si.bytes (m.slice pb.toNat (n * si.bytes))
    let code := (List.range n).flatMap (scatterLane R tb tl iv el ai al ar b si lo so trap)
    ((∀ j, j < n → I j < len.toNat) ∧ ∃ ls', Held R N pa (.i32 pb) pd ls' ∧ Slice tb tl ptr len ls' ∧ run most code ⟨ls, st, m⟩ =
      some ⟨ls', st, scattered b (fun j => some (ptr.toNat + I j * b)) (cell b (m.slice pa.toNat (n * b))) m n⟩) ∨
    ((∃ j, j < n ∧ len.toNat ≤ I j) ∧ Stops most code ⟨ls, st, m⟩ trap) := by
  dsimp only
  let I := cell si.bytes (m.slice pb.toNat (n * si.bytes))
  let ad : Nat → Option Nat := fun j => some (ptr.toNat + I j * b)
  let f := cell b (m.slice pa.toNat (n * b))
  let J := fun (k : Nat) (j : Nat) (ls : List Value) (m' : Memory) =>
    (Held R N pa (.i32 pb) pd ls ∧ Slice tb tl ptr len ls) ∧ m' = scattered b ad f m j ∧ (j ≤ k → ∀ i, i < j → I i < len.toNat)
  have inside : ∀ i, I i < len.toNat → ptr.toNat + I i * b + b ≤ ptr.toNat + len.toNat * b := fun i h => by
    have : I i * b + b ≤ len.toNat * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
    omega
  have far : ∀ (j q w : Nat), (∀ i, i < j → I i < len.toNat) → (q + w ≤ ptr.toNat ∨ ptr.toNat + len.toNat * b ≤ q) → (scattered b ad f m j).slice q w = m.slice q w := by
    intro j q w hall ho
    refine scattered_apart j fun i a hij ha => ?_
    cases ha
    have := inside i (hall i hij)
    have r : ptr.toNat ≤ ptr.toNat + I i * b := Nat.le_add_right _ _
    rcases ho with x | x
    · left; omega
    · right; omega
  have idx : ∀ j, j < n → (∀ i, i < j → I i < len.toNat) → ∀ ls, Held R N pa (.i32 pb) pd ls ∧ Slice tb tl ptr len ls → ∀ ps, ∃ v : BitVec 64, v.toNat = I j ∧
      if v.toNat < len.toNat then run most (indexCode R tl iv ai si trap j ++ ps) ⟨ls, st, scattered b ad f m j⟩ = run most ps ⟨ls.set iv (.i64 v), st, scattered b ad f m j⟩
      else Stops most (indexCode R tl iv ai si trap j ++ ps) ⟨ls, st, scattered b ad f m j⟩ trap := by
    intro j hj hall ls ⟨hl, hsl⟩ ps
    have hj1 : j * si.bytes + si.bytes ≤ n * si.bytes := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    refine index_run ht hl.b hsl h1.1 h1.2 hj (by rw [hl.size]; exact hiv.size) hi (scattered_size ..) (far j _ _ hall ?_) ps
    rcases hia with x | x
    · left; omega
    · right; omega
  have good : ∀ k j, j < n → I j < len.toNat → (∀ i, i < j → I i < len.toNat) → ∀ ls m1, J k j ls m1 → ∃ ls' m', J k (j + 1) ls' m' ∧
      run most (scatterLane R tb tl iv el ai al ar b si lo so trap j) ⟨ls, st, m1⟩ = some ⟨ls', st, m'⟩ := by
    intro k j hj hlt hall ls m1 ⟨hh, hm, _⟩
    subst hm
    obtain ⟨v, hv', e⟩ := idx j hj hall ls hh [.do_ (addrCode [.localGet tb, .cvt .wrap] [.localGet iv, .cvt .wrap] b el ++ (laneIn R.a lo al b j ++ putCode el (R.t j) so ar b 0))]
    rw [ite_eq_left (by rw [hv']; exact hlt)] at e
    obtain ⟨hl, hsl⟩ := hh
    have hI := inside j hlt
    have hj2 : j * b + b ≤ n * b := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    have k1 := hl.set hiv (.i64 v)
    have s1 := hsl.set h1.1 h1.2 (.i64 v)
    let u := BitVec.ofNat 32 (ptr.toNat + I j * b)
    have hu : u.toNat = ptr.toNat + I j * b := by
      show (BitVec.ofNat 32 (ptr.toNat + I j * b)).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have k2 := k1.set hel (.i32 u)
    have s2 := s1.set h2.1 h2.2 (.i32 u)
    have sel : el < (ls.set iv (.i64 v)).length := by rw [k1.size]; exact hel.size
    have siv : iv < ls.length := by rw [hl.size]; exact hiv.size
    have a1 := addr_line (most := most) (st := st) (m := scattered b ad f m j) (base := [.localGet tb, .cvt .wrap]) (idx := [.localGet iv, .cvt .wrap]) (p := ptr.toNat) (i := I j) (b := b) sel
      (fun st m => wrapped s1.base) (fun st m => by rw [← hv']; exact wrapped (List.getElem?_set_self siv))
    obtain ⟨z, e2⟩ := put_line (most := most) (st := st) (m := scattered b ad f m j) (al := al) (ar := ar) (o := j) (j := 0) (t := R.t j) hc k2.a (List.getElem?_set_self sel)
      (by rw [k2.size]; exact (hf.t j hj).size) (htb j hj).2.2 (by rw [scattered_size]; omega) (by rw [scattered_size, hu]; omega)
    refine ⟨_, scattered b ad f m (j + 1), ⟨⟨k2.set (hf.t j hj) z, s2.set (htb j hj).1 (htb j hj).2.1 z⟩, rfl, ?_⟩, ?_⟩
    · intro _ i hij
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with q | q
      · exact hall i q
      · rw [q]; exact hlt
    · unfold scatterLane
      rw [e, run_one, line_append, a1, Option.bind_some, e2, hu, Nat.zero_mul, Nat.add_zero]
      have : number (scattered b ad f m j) (pa.toNat + j * b) b = f j := by
        refine Eq.trans ?_ (number_cell m pa.toNat hj)
        show Ir.nat _ = Ir.nat _
        rw [far j _ _ hall]
        rcases hap with x | x
        · left; omega
        · right; omega
      rw [this]; rfl
  have start : ∀ k, J k 0 ls m := fun k => ⟨⟨hl, hsl⟩, rfl, fun _ i hi => absurd hi (Nat.not_lt_zero _)⟩
  rcases first_error (fun j => if I j < len.toNat then Except.ok (ε := Unit) () else .error ()) n with hok | ⟨c, _, hc', he, hok⟩
  · have hall : ∀ j, j < n → I j < len.toNat := fun j hj => by
      obtain ⟨y, hy⟩ := hok j hj
      by_cases h : I j < len.toNat
      · exact h
      · rw [ite_eq_right h] at hy; cases hy
    obtain ⟨ls', m', ⟨⟨r1, r2⟩, r3, _⟩, r4⟩ := loop_run (most := most) (st := st) (I := J n) (fun j hj => good n j hj (hall j hj) fun i hi => hall i (by omega)) n (Nat.le_refl n) ls m (start n)
    exact .inl ⟨hall, ls', r1, r2, by rw [r4, r3]⟩
  · have hbad : ¬ I c < len.toNat := by
      intro h; rw [ite_eq_left h] at he; cases he
    have hall : ∀ j, j < c → I j < len.toNat := fun j hj => by
      obtain ⟨y, hy⟩ := hok j hj
      by_cases h : I j < len.toNat
      · exact h
      · rw [ite_eq_right h] at hy; cases hy
    refine .inr ⟨⟨c, hc', Nat.not_lt.mp hbad⟩, ?_⟩
    refine loop_stops (I := J c) hc' (fun j hj => good c j (by omega) (hall j hj) fun i hi => hall i (by omega)) (fun ls m1 hJ => ?_) (start c)
    obtain ⟨hh, hm, _⟩ := hJ
    subst hm
    obtain ⟨v, hv', e⟩ := idx c hc' hall ls hh [.do_ (addrCode [.localGet tb, .cvt .wrap] [.localGet iv, .cvt .wrap] b el ++ (laneIn R.a lo al b c ++ putCode el (R.t c) so ar b 0))]
    rw [ite_eq_right (by rw [hv']; exact hbad)] at e
    exact e

end

end Wasm.VecIr

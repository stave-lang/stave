import Wasm.VecFltCmp

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp)

theorem scan_chain (f : Nat → Nat → Nat) (x : Nat → Nat) (n : Nat) : Ir.Soft.scan f ((List.range (n + 1)).map x) = (List.range (n + 1)).map (chain f x) := by
  have key : ∀ k, ((List.range k).map fun i => x (i + 1)).foldl (fun (p : Nat × List Nat) y => let z := f p.1 y; (z, z :: p.2)) (x 0, [x 0]) =
      (chain f x k, ((List.range (k + 1)).map (chain f x)).reverse) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.foldl_append, ih, List.range_succ (n := k + 1), List.map_append, List.reverse_append]
      rfl
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  show (List.foldl (fun (p : Nat × List Nat) y => let z := f p.1 y; (z, z :: p.2)) (x 0, [x 0]) ((List.range n).map fun i => x (i + 1))).2.reverse = _
  rw [key n, List.reverse_reverse, List.range_succ_eq_map]

section

variable {R : Regs} {most N n : Nat} {pa pd : BitVec 32} {w : Value} {T : Ir.Types} {kr k ks : Ir.Key} {g : Bool} {s : Shape} {ls st : List Value} {m : Memory} {t : FltTy}

theorem laneOut_set (h : Held R N pa w pd ls) {so : StoreOp} {al b n j : Nat} {f : Nat → Nat} {v : Value} {z : Nat} (ht : Free R N (R.t j)) (hb : so.bytes = b) (hj : j < n)
    (hs : pd.toNat + n * b ≤ m.size) (hv : so.number v = some z) (hz : z % 256 ^ b = f j % 256 ^ b) :
    line most (laneOut R so al b j) ⟨ls, v :: st, m.puts pd.toNat b f j⟩ = some ⟨ls.set (R.t j) v, st, m.puts pd.toNat b f (j + 1)⟩ := by
  have h' := h.set ht v
  unfold laneOut
  rw [line_cons (line_set (by rw [h.size]; exact ht.size)), line_cons (line_get (c := ⟨_, st, _⟩) h'.d),
    line_cons (line_get (c := ⟨_, .i32 pd :: st, _⟩) (v := v) (by rw [List.getElem?_set_self (by rw [h.size]; exact ht.size)]))]
  exact line_store hv (by rw [hb]; exact Memory.store_puts hs hj hz)

def stepIn (R : Regs) (lo : LoadOp) (op : Instr) (c q al b j : Nat) : List Instr :=
  laneIn R.a lo al b j ++ if j = 0 then [] else [.localSet q, .localGet c, .localGet q, op]

theorem scan_plain (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (h0 : 0 < n) {c q al ar : Nat} (hR : ∀ j, R.t j = c) (hc : Free R N c) (hq : Free R N q) (hcq : c ≠ q)
    (ha : Room m pa pd (n * s.bytes) (n * s.bytes)) (hl : Held R N pa w pd ls) :
    ∃ ls' m' bs, Held R N pa w pd ls' ∧
      line most ((List.range n).flatMap fun j => stepIn R (laneLoad false s) (.intBin (wordTy s) .add) c q al s.bytes j ++ laneOut R (laneStore s) ar s.bytes j) ⟨ls, st, m⟩ =
        some ⟨ls', st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧ Ir.Soft.lane T .vecScanAddWrap [k, k] [.bits (m.slice pa.toNat (n * s.bytes))] = .ok bs := by
  obtain ⟨u, mk, W⟩ := wide_any s
  have hu := W.low
  have hp := s.pos
  let x := cell s.bytes (m.slice pa.toNat (n * s.bytes))
  let f := Ir.Soft.total (laneTy g s) .addWrap
  let P := chain f x
  have hx : ∀ i, x i < 2 ^ s.bits := fun i => by have h := cell_lt (b := s.bytes) (i := i) (bs := m.slice pa.toNat (n * s.bytes)); rwa [octet_pow] at h
  have hf : ∀ a b, a < 2 ^ s.bits → b < 2 ^ s.bits → f a b = (BitVec.ofNat s.bits a + BitVec.ofNat s.bits b).toNat := fun a b h1 h2 => by
    have e := total_add hp g (BitVec.ofNat s.bits a) (BitVec.ofNat s.bits b)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at e
    exact e
  have hP : ∀ j, P j < 2 ^ s.bits := fun j => by
    induction j with
    | zero => exact hx 0
    | succ j ih => show f (P j) (x (j + 1)) < _; rw [hf _ _ ih (hx _)]; exact BitVec.isLt _
  have key : ∀ j, j ≤ n → ∃ ls', Held R N pa w pd ls' ∧ (0 < j → ∃ y : BitVec u, ls'[c]? = some (mk y) ∧ y.setWidth s.bits = BitVec.ofNat s.bits (P (j - 1))) ∧
      line most ((List.range j).flatMap fun j => stepIn R (laneLoad false s) (.intBin (wordTy s) .add) c q al s.bytes j ++ laneOut R (laneStore s) ar s.bytes j) ⟨ls, st, m⟩ =
        some ⟨ls', st, m.puts pd.toNat s.bytes P j⟩ := by
    intro j
    induction j with
    | zero => intro _; exact ⟨ls, hl, fun h => absurd h (Nat.lt_irrefl _), rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨l1, k1, ky, e1⟩ := ih (by omega)
      have out : ∀ (l : List Value) (y : BitVec u), Held R N pa w pd l → y.setWidth s.bits = BitVec.ofNat s.bits (P j) →
          line most (laneOut R (laneStore s) ar s.bytes j) ⟨l, mk y :: st, m.puts pd.toNat s.bytes P j⟩ = some ⟨l.set c (mk y), st, m.puts pd.toNat s.bytes P (j + 1)⟩ := by
        intro l y hl hy
        have := laneOut_set (most := most) (al := ar) (st := st) (m := m) hl (by rw [hR]; exact hc) (laneStore_bytes s) (show j < n by omega) ha.d (f := P) (W.store y) (by
          rw [octet_pow, low_same _ _ hy, BitVec.toNat_ofNat])
        rw [hR] at this; exact this
      have inn := laneIn_line (most := most) (st := st) (al := al) (f := P) k1.a (laneLoad_bytes false s) (show j < n by omega) ha.a (ha.apart.part (show j ≤ n by omega))
      rw [W.load] at inn
      rw [List.range_succ, List.flatMap_append, line_append, e1, Option.bind_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, line_append]
      unfold stepIn
      rw [line_append, inn, Option.bind_some]
      by_cases hz : j = 0
      · subst hz
        rw [ite_eq_left rfl]
        have hy : (lift false u s.bits (x 0)).setWidth s.bits = BitVec.ofNat s.bits (P 0) := ext_low false hu _
        exact ⟨_, k1.set hc _, fun _ => ⟨_, List.getElem?_set_self (by rw [k1.size]; exact hc.size), hy⟩, out l1 _ k1 hy⟩
      · obtain ⟨y, g1, g2⟩ := ky (by omega)
        have k2 := k1.set hq (mk (lift false u s.bits (x j)))
        have sq : q < l1.length := by rw [k1.size]; exact hq.size
        have hy : (y + lift false u s.bits (x j)).setWidth s.bits = BitVec.ofNat s.bits (P j) := by
          have hj' : P j = f (P (j - 1)) (x j) := by
            obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
            rfl
          rw [BitVec.setWidth_add _ _ hu, g2, hj', hf _ _ (hP _) (hx _), BitVec.ofNat_toNat, BitVec.setWidth_eq]
          exact congrArg _ (ext_low false hu _)
        rw [ite_eq_right hz, line_cons (line_set sq), line_cons (line_get (c := ⟨_, st, _⟩) (by rw [List.getElem?_set_ne hcq.symm]; exact g1)),
          line_cons (line_get (c := ⟨_, _, _⟩) (List.getElem?_set_self sq)), line_do rfl (W.bin most .add _ _ _ st _ rfl), Option.bind_some]
        exact ⟨_, k2.set hc _, fun _ => ⟨_, List.getElem?_set_self (by rw [k2.size]; exact hc.size), hy⟩, out _ _ k2 hy⟩
  obtain ⟨ls', k1, _, e⟩ := key n (Nat.le_refl n)
  refine ⟨ls', _, _, k1, e, m.puts_wrote _ n (bytes_pos s) _, ?_⟩
  obtain ⟨n, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hk, lanes_cell, laneTy_bytes, pack_lane]
  rw [scan_chain, List.flatMap_map]; rfl

theorem add_meets {op : FltBin} {c q : Nat} {x y : Nat} (hx : x < 2 ^ t.shape.bits) (hy : y < 2 ^ t.shape.bits) (h1 : ls[c]? = some (t.value x)) (hq : q < ls.length) (hcq : c ≠ q)
    {P : Cfg → Prop} (hP : ∀ z, z < 2 ^ t.shape.bits → Near t (op.eval t.fmt x y) z → P ⟨ls.set q (t.value y), t.value z :: st, m⟩) :
    Meets most [.localSet q, .localGet c, .localGet q, .fltBin t op] ⟨ls, t.value y :: st, m⟩ P := by
  refine Meets.append [.fltBin t op] [.localSet q, .localGet c, .localGet q] _ (Meets.line (d := ⟨ls.set q (t.value y), t.value y :: t.value x :: st, m⟩) ?_ (fltBin_meets op hx hy hP))
  rw [line_cons (line_set hq), line_cons (line_get (c := ⟨_, st, _⟩) (by rw [List.getElem?_set_ne hcq.symm]; exact h1))]
  exact line_get (c := ⟨_, _, _⟩) (List.getElem?_set_self hq)

theorem scanF_plain (hk : Ir.Soft.shape T k = ⟨fltEl t, n⟩) (h0 : 0 < n) {c q al ar : Nat} (hR : ∀ j, R.t j = c) (hc : Free R N c) (hq : Free R N q) (hcq : c ≠ q)
    (ha : Room m pa pd (n * t.shape.bytes) (n * t.shape.bytes)) (hl : Held R N pa w pd ls) :
    Meets most ((List.range n).flatMap fun j => stepIn R (FltTy.ld t) (.fltBin t .add) c q al t.shape.bytes j ++ laneOut R (FltTy.sd t) ar t.shape.bytes j) ⟨ls, st, m⟩ fun c =>
      c.stack = st ∧ Held R N pa w pd c.locals ∧ ∃ bs, m.Wrote c.mem pd.toNat bs ∧ Nears t n (Ir.Soft.lane T .vecScanAdd [k, k] [.bits (m.slice pa.toNat (n * t.shape.bytes))]) bs := by
  let x := cell t.shape.bytes (m.slice pa.toNat (n * t.shape.bytes))
  let P := chain t.fmt.add x
  let J := fun (j : Nat) (ls : List Value) => 0 < j → ∃ y, ls[c]? = some (t.value y) ∧ y < 2 ^ t.shape.bits ∧ Near t (P (j - 1)) y
  refine (floats_more (J := J) (g := P) (fun j _ => by rw [hR]; exact hc) ha.d hl (fun h => absurd h (Nat.lt_irrefl _)) fun j hj ls m' hh hJ hr => ?_).imp ?_
  · have hx := cell_flt t (m.slice pa.toNat (n * t.shape.bytes))
    unfold stepIn
    refine Meets.append _ _ _ (Meets.line (read_line (ld_bytes t) hh.a hj ha.a hr ha.apart) ?_)
    rw [ld_value, hR]
    by_cases hz : j = 0
    · subst hz
      rw [ite_eq_left rfl]
      exact ⟨ls, x 0, hh, rfl, hx 0, near_self t (hx 0), fun _ => ⟨_, List.getElem?_set_self (by rw [hh.size]; exact hc.size), hx 0, near_self t (hx 0)⟩⟩
    · obtain ⟨y, g1, g2, g3⟩ := hJ (by omega)
      rw [ite_eq_right hz]
      refine add_meets g2 (hx j) g1 (by rw [hh.size]; exact hq.size) hcq fun z hz1 hz2 => ?_
      have hj' : P j = t.fmt.add (P (j - 1)) (x j) := by
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rfl
      have hn : Near t (P j) z := by rw [hj']; exact (add_joins t).near g3 (near_self t (hx j)) hz2
      have k2 := hh.set hq (t.value (x j))
      exact ⟨_, z, k2, rfl, hz1, hn, fun _ => ⟨z, List.getElem?_set_self (by rw [k2.size]; exact hc.size), hz1, hn⟩⟩
  · rintro c ⟨h1, h2, _, f, h3, h4⟩
    refine ⟨h1, h2, _, h3, P, f, ?_, rfl, h4⟩
    obtain ⟨n, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hk, lanes_cell]
    refine congrArg _ ?_
    rw [scan_chain, pack_row, fltEl_bytes]; rfl

end

end Wasm.VecIr

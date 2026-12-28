import WasmLeaf.Agg

set_option autoImplicit false

namespace WasmLeaf

open Wasm (IntTy IntRel IntUn IntBin LoadOp StoreOp Memory Value ValTy Instr Label)
open Ir (IT Types Ty Val Key Op Act Tables Fixed Mem Region World Raw)

theorem MemO.out {P : Prog} {top : Nat} {sl : List Region} {O : W64 → Prop} {m0 m : Mem} {g0 g g' : Memory} (h : MemO P top sl O m0 g0 m g)
    (hs : ∀ r ∈ sl, ∀ x : W64, r.has x 1 = true → Below P top x) (hz : g'.size = g.size)
    (ho : ∀ x : W64, ¬ O x → g'.fn x = g.fn x) (hO : ∀ x, O x → ¬ Below P top x ∧ ∀ r ∈ m0.live, r.has x 1 = false) :
    MemO P top sl O m0 g0 m g' := by
  refine ⟨h.ok, fun r hr i hi => ?_, h.live, hz.trans h.size, fun x b h1 h3 h4 h5 => ?_⟩
  · have hx : r.has (r.base + BitVec.ofNat 64 i) 1 = true := by
      have := h.ok.fits r hr
      rw [has_iff, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [ho _ fun k => ?_]
    · exact h.agree r hr i hi
    · obtain ⟨k1, k2⟩ := hO _ k
      rcases List.mem_append.mp (h.live ▸ hr) with hr | hr
      · exact k1 (hs r hr _ hx)
      · rw [k2 r hr] at hx; cases hx
  · rw [ho x h5]
    exact h.kept x b h1 h3 h4 h5

def fills (T : Types) (t : Ty) (as : List Arg) : Bool :=
  let ok := fun (u : Ty) (a : Arg) => decide (kind T u = some a.1)
  match T.key t with
  | .array u k => as.length == k && as.all (ok u)
  | .tuple us => Ir.all2 ok us as
  | .adt _ _ => match T.shape t with | .struct us => Ir.all2 ok us as | .enum _ => false
  | _ => false

theorem has_scalar {T : Types} {u : Ty} {a : Arg} (hk : kind T u = some a.1) (n : Nat) {θ : Env} {x : Val} (hx : Is θ a.1 x a.2) : T.has (n + 1) u x = true := by
  have h := kind_ok hk hx
  rw [← h]
  unfold kind at hk
  unfold Types.depth Types.has
  split at hk <;> first | (cases hk; done) | (rename_i h; simp only [h]; done) | (rename_i h; simp only [h]; cases x <;> rfl)

theorem Ars.len {θ : Env} : ∀ {as : List Arg} {xs : List Val}, Ars θ as xs → xs.length = as.length := by
  intro as
  induction as with
  | nil => intro xs h; cases xs with | nil => rfl | cons _ _ => exact h.elim
  | cons a as ih => intro xs h; cases xs with | nil => exact h.elim | cons x xs => exact congrArg (· + 1) (ih h.2)

theorem fills_deep {T : Types} {t : Ty} {as : List Arg} {xs : List Val} {θ : Env} (h : fills T t as = true) (n : Nat) (hx : Ars θ as xs) :
    T.has (n + 2) t (.agg xs) = true := by
  have two : ∀ {us : List Ty} {as : List Arg} {xs : List Val}, Ir.all2 (fun (u : Ty) (a : Arg) => decide (kind T u = some a.1)) us as = true →
      Ars θ as xs → Ir.all2 (T.has (n + 1)) us xs = true := by
    intro us
    induction us with
    | nil => intro as xs h hx; cases as with
      | nil => cases xs with | nil => rfl | cons _ _ => exact hx.elim
      | cons _ _ => cases h
    | cons u us ih => intro as xs h hx; cases as with
      | nil => cases h
      | cons a as => cases xs with
        | nil => exact hx.elim
        | cons x xs =>
          unfold Ir.all2 at h ⊢
          rw [Bool.and_eq_true, decide_eq_true_eq] at h
          rw [has_scalar h.1 n hx.1, ih h.2 hx.2]; rfl
  have all : ∀ {u : Ty} {as : List Arg} {xs : List Val}, as.all (fun (a : Arg) => decide (kind T u = some a.1)) = true → Ars θ as xs → xs.all (T.has (n + 1) u) = true := by
    intro u as
    induction as with
    | nil => intro xs h hx; cases xs with | nil => rfl | cons _ _ => exact hx.elim
    | cons a as ih => intro xs h hx; cases xs with
      | nil => exact hx.elim
      | cons x xs =>
        rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
        rw [List.all_cons, has_scalar h.1 n hx.1, ih h.2 hx.2]; rfl
  unfold fills at h
  unfold Types.has
  dsimp only at h
  split at h
  · rename_i u k hk
    rw [Bool.and_eq_true] at h
    simp only [hk]
    rw [hx.len, h.1, all h.2 hx]; rfl
  · rename_i us hk
    simp only [hk]
    exact two h hx
  · rename_i hk
    split at h
    · rename_i us hh
      simp only [hk, hh]
      exact two h hx
    · cases h
  · cases h

theorem bytes_back : ∀ bs : List UInt8, Ir.bytes bs.length (Ir.nat bs) = bs := by
  intro bs
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb : b.toNat < 256 := b.toNat_lt
    show UInt8.ofNat (b.toNat + 256 * Ir.nat bs) :: Ir.bytes bs.length ((b.toNat + 256 * Ir.nat bs) / 256) = _
    rw [show (b.toNat + 256 * Ir.nat bs) / 256 = Ir.nat bs by omega, ih]
    congr 1
    apply UInt8.toNat_inj.mp
    simp

def flat (T : Types) (t : Ty) : Bool :=
  match T.key t with
  | .array u k => match T.key u with
    | .int _ w => decide ((T.lay u).size = w.bits / 8 ∧ (T.lay t).size = k * (T.lay u).size)
    | _ => false
  | _ => false

theorem rep_wrap {it : IT} {x : Nat} (h : x < 2 ^ it.bits) : it.rep (it.wrap x) = x := by
  obtain ⟨k, hk⟩ := wrap_cong it x
  unfold IT.rep
  rw [hk, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast h)]
  rfl

theorem at_len (r : Raw) (o n : Nat) : (r.at o n).length = n := by simp [Raw.at]

def plain (T : Types) (u : Ty) : Bool :=
  match kind T u with
  | some sh => decide (sh ≠ .bool ∧ (T.lay u).size = sh.size)
  | none => false

theorem at_get (r : Raw) {o n i : Nat} {b : UInt8} (h : (Ir.cells (r.at o n))[i]? = some (some b)) : b = r (o + i) := by
  rw [Ir.cells, List.getElem?_map, Raw.at, List.getElem?_map] at h
  rcases Nat.lt_or_ge i n with l | l
  · rw [List.getElem?_range l] at h
    cases h
    rfl
  · rw [List.getElem?_eq_none (by simpa using l)] at h
    cases h

theorem word_bytes (r : Raw) (o : Nat) : Ir.bytes 8 (r.word o).toNat = r.at o 8 := by
  have h := nat_lt (r.at o 8)
  rw [at_len] at h
  have := bytes_back (r.at o 8)
  rw [at_len] at this
  unfold Raw.word Raw.nat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact this

theorem fit_same {n : Nat} {c : Ir.Cells} (h : c.length = n) : Ir.fit n c = c := by
  unfold Ir.fit
  rw [h, Nat.sub_self, List.replicate_zero, List.append_nil]
  exact List.take_of_length_le (Nat.le_of_eq h)

theorem at_two (r : Raw) (o a b : Nat) : r.at o a ++ r.at (o + a) b = r.at o (a + b) := by
  unfold Raw.at
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  show r (o + a + i) = r (o + (a + i))
  rw [Nat.add_assoc]

theorem plain_ok {T : Types} {u : Ty} (h : plain T u = true) (n : Nat) (r : Raw) (o : Nat) :
    T.has (n + 1) u (T.decode (n + 1) u r o) = true ∧ T.encode (n + 1) u (T.decode (n + 1) u r o) = Ir.cells (r.at o (T.lay u).size) := by
  unfold plain at h
  split at h <;> try (cases h; done)
  rename_i sh hk
  obtain ⟨h1, h2⟩ := of_decide_eq_true h
  have hc : ∀ m, (Ir.cells (r.at o m)).length = m := fun m => by simp [Ir.cells, at_len]
  unfold kind at hk
  unfold Types.has Types.encode Types.decode
  split at hk <;> first | (cases hk; done) | skip
  · rename_i sg w hu
    cases hk
    have hs := bits_size w
    have hw : 8 * (w.bits / 8) = w.bits := by rcases hs with h | h | h | h <;> omega
    have hz : (T.lay u).size = w.bits / 8 := h2
    have hx : r.nat o (w.bits / 8) < 2 ^ (IT.mk sg w.bits).bits := by
      have := nat_lt (r.at o (w.bits / 8))
      rw [at_len] at this
      refine Nat.lt_of_lt_of_eq this ?_
      show 256 ^ (w.bits / 8) = 2 ^ w.bits
      calc 256 ^ (w.bits / 8) = 2 ^ (8 * (w.bits / 8)) := (Nat.pow_mul 2 8 (w.bits / 8)).symm
        _ = 2 ^ w.bits := by rw [hw]
    simp only [hu, hz, Key.isInt, Key.it, Val.toInt, ite_true]
    refine ⟨wrap_fits hs _, ?_⟩
    rw [rep_wrap hx]
    have := bytes_back (r.at o (w.bits / 8))
    rw [at_len] at this
    rw [show Ir.bytes (w.bits / 8) (r.nat o (w.bits / 8)) = r.at o (w.bits / 8) from this]
    exact fit_same (hc _)
  · cases hk; exact absurd rfl h1
  · rename_i hu
    cases hk
    have hz : (T.lay u).size = 4 := h2
    have hx : r.nat o 4 < 2 ^ 32 := by
      have := nat_lt (r.at o 4)
      rw [at_len] at this
      exact this
    simp only [hu, hz, Key.isInt, Key.it, Val.toInt, ite_true]
    refine ⟨by rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact ⟨Int.natCast_nonneg _, by exact_mod_cast hx⟩, ?_⟩
    have e : (IT.mk false 32).rep (r.nat o 4 : Nat) = r.nat o 4 := by
      unfold IT.rep
      show ((r.nat o 4 : Int) % (2 ^ 32 : Nat)).toNat = _
      omega
    rw [e]
    have := bytes_back (r.at o 4)
    rw [at_len] at this
    rw [show Ir.bytes 4 (r.nat o 4) = r.at o 4 from this]
    exact fit_same (hc _)
  · rename_i wr v hu
    split at hk
    · rename_i hv
      cases hk
      have hz : (T.lay u).size = 16 := h2
      simp only [hu, hv, hz, ite_true]
      refine ⟨trivial, ?_⟩
      rw [word_bytes, word_bytes, at_two]
      exact fit_same (hc _)
    · rename_i hv
      cases hk
      have hz : (T.lay u).size = 8 := h2
      simp only [hu, hv, hz, ite_false, Bool.false_eq_true]
      refine ⟨rfl, ?_⟩
      show Ir.fit 8 (Ir.cells (Ir.bytes 8 (r.word o).toNat)) = _
      rw [word_bytes]
      exact fit_same (hc _)
  · rename_i wr v hu
    split at hk
    · rename_i hv
      cases hk
      have hz : (T.lay u).size = 16 := h2
      simp only [hu, hv, hz, ite_true]
      refine ⟨trivial, ?_⟩
      rw [word_bytes, word_bytes, at_two]
      exact fit_same (hc _)
    · rename_i hv
      cases hk
      have hz : (T.lay u).size = 8 := h2
      simp only [hu, hv, hz, ite_false, Bool.false_eq_true]
      refine ⟨rfl, ?_⟩
      show Ir.fit 8 (Ir.cells (Ir.bytes 8 (r.word o).toNat)) = _
      rw [word_bytes]
      exact fit_same (hc _)
  · rename_i hu
    cases hk
    have hz : (T.lay u).size = 16 := h2
    simp only [hu, hz]
    refine ⟨trivial, ?_⟩
    rw [word_bytes, word_bytes, at_two]
    exact fit_same (hc _)

def spaced (T : Types) : Nat → List (Ty × Nat) → Bool
  | _, [] => true
  | c, (u, o) :: l => plain T u && decide (c ≤ o) && spaced T (o + (T.lay u).size) l

theorem spaced_ok {T : Types} (n : Nat) (r : Raw) : ∀ {l : List (Ty × Nat)} {c : Nat}, spaced T c l = true →
    ∀ (i : Nat) (b : UInt8), (Ir.fields (T.encode (n + 1)) c (l.zip (l.map fun p => T.decode (n + 1) p.1 r (0 + p.2))))[i]? = some (some b) → b = r (c + i) := by
  intro l
  induction l with
  | nil => intro c _ i b hb; simp [Ir.fields] at hb
  | cons p l ih =>
    intro c h i b hb
    obtain ⟨u, o⟩ := p
    unfold spaced at h
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hl : (Ir.cells (r.at o (T.lay u).size)).length = (T.lay u).size := by simp [Ir.cells, at_len]
    rw [List.map_cons, List.zip_cons_cons, fields_cons] at hb
    dsimp only at hb
    rw [Nat.zero_add, (plain_ok h1 n r o).2, hl] at hb
    rcases Nat.lt_or_ge i (o - c) with l1 | l1
    · rw [List.append_assoc, List.getElem?_append_left (by simpa using l1), List.getElem?_replicate, ite_eq_left l1] at hb
      cases hb
    · rw [List.append_assoc, List.getElem?_append_right (by simpa using l1), List.length_replicate] at hb
      rcases Nat.lt_or_ge (i - (o - c)) (T.lay u).size with l2 | l2
      · rw [List.getElem?_append_left (by rw [hl]; exact l2)] at hb
        rw [at_get r hb]
        congr 1
        omega
      · rw [List.getElem?_append_right (by rw [hl]; exact l2), hl] at hb
        rw [ih h3 _ b hb]
        congr 1
        omega

theorem spaced_has {T : Types} (n : Nat) (r : Raw) : ∀ {us : List Ty} {os : List Nat} {c : Nat}, us.length = os.length → spaced T c (us.zip os) = true →
    Ir.all2 (T.has (n + 1)) us ((us.zip os).map fun p => T.decode (n + 1) p.1 r (0 + p.2)) = true := by
  intro us
  induction us with
  | nil => intro os c _ _; rfl
  | cons u us ih =>
    intro os c h1 h2
    cases os with
    | nil => cases h1
    | cons o os =>
      rw [List.zip_cons_cons] at h2
      unfold spaced at h2
      rw [Bool.and_eq_true, Bool.and_eq_true] at h2
      rw [List.zip_cons_cons, List.map_cons]
      unfold Ir.all2
      rw [(plain_ok h2.1.1 n r _).1, ih (Nat.succ.inj h1) h2.2]
      rfl

def flatS (T : Types) (t : Ty) : Bool :=
  let os := (T.lay t).offs.headD []
  match T.key t with
  | .tuple us => us.length == os.length && spaced T 0 (us.zip os)
  | .adt _ _ => match T.shape t with
    | .struct us => us.length == os.length && spaced T 0 (us.zip os)
    | .enum _ => false
  | _ => false

theorem flatS_ok {T : Types} {t : Ty} (h : flatS T t = true) (hd : 0 < T.keys.size) (r : Raw) :
    T.ok t (T.load t r) ∧ (T.store t (T.load t r)).length = (T.lay t).size ∧ ∀ i b, (T.store t (T.load t r))[i]? = some (some b) → b = r i := by
  obtain ⟨n, hn⟩ : ∃ n, T.keys.size = n + 1 := ⟨T.keys.size - 1, by omega⟩
  have main : ∀ us : List Ty, (us.length == ((T.lay t).offs.headD []).length && spaced T 0 (us.zip ((T.lay t).offs.headD []))) = true →
      Ir.all2 (T.has (n + 1)) us ((us.zip ((T.lay t).offs.headD [])).map fun p => T.decode (n + 1) p.1 r (0 + p.2)) = true ∧
      ∀ i b, (Ir.fit (T.lay t).size (Ir.fields (T.encode (n + 1)) 0 ((us.zip ((T.lay t).offs.headD [])).zip
        ((us.zip ((T.lay t).offs.headD [])).map fun p => T.decode (n + 1) p.1 r (0 + p.2)))))[i]? = some (some b) → b = r i := by
    intro us h
    rw [Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨spaced_has n r h.1 h.2, fun i b hb => ?_⟩
    have := spaced_ok n r h.2 i b (fit_get hb)
    rwa [Nat.zero_add] at this
  unfold flatS at h
  dsimp only at h
  have hlen : ∀ v, (T.store t v).length = (T.lay t).size := fun v => by unfold Types.store Types.depth Types.encode; exact fit_len _ _
  refine ⟨?_, hlen _, ?_⟩
  · unfold Types.ok Types.load Types.depth
    rw [hn]
    unfold Types.has Types.decode
    split at h
    · rename_i us hk
      simp only [hk]
      exact (main us h).1
    · rename_i hk
      split at h
      · rename_i us hh
        simp only [hk, hh]
        exact (main us h).1
      · cases h
    · cases h
  · intro i b hb
    unfold Types.store Types.load Types.depth at hb
    rw [hn] at hb
    unfold Types.encode Types.decode at hb
    split at h
    · rename_i us hk
      simp only [hk] at hb
      exact (main us h).2 i b hb
    · rename_i hk
      split at h
      · rename_i us hh
        simp only [hk, hh] at hb
        exact (main us h).2 i b hb
      · cases h
    · cases h

theorem rows (r : Raw) (z : Nat) : ∀ k : Nat, ((List.range k).flatMap fun i => Ir.cells (r.at (i * z) z)).length = k * z ∧
    ∀ i b, ((List.range k).flatMap fun i => Ir.cells (r.at (i * z) z))[i]? = some (some b) → b = r i := by
  intro k
  induction k with
  | zero => exact ⟨by simp, fun i b h => by simp at h⟩
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have hc : (Ir.cells (r.at (k * z) z)).length = z := by simp [Ir.cells, at_len]
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨by rw [List.length_append, h1, hc, Nat.succ_mul], fun i b h => ?_⟩
    rcases Nat.lt_or_ge i (k * z) with l | l
    · rw [List.getElem?_append_left (by omega)] at h
      exact h2 i b h
    · rw [List.getElem?_append_right (by omega), h1, Ir.cells, List.getElem?_map, Raw.at, List.getElem?_map] at h
      rcases Nat.lt_or_ge (i - k * z) z with l2 | l2
      · rw [List.getElem?_range l2] at h
        cases h
        show r (k * z + (i - k * z)) = r i
        rw [Nat.add_sub_cancel' l]
      · rw [List.getElem?_eq_none (by simpa using l2)] at h
        cases h

theorem flat_ok {T : Types} {t : Ty} (h : flat T t = true) (hd : 0 < T.keys.size) (r : Raw) :
    T.ok t (T.load t r) ∧ (T.store t (T.load t r)).length = (T.lay t).size ∧ ∀ i b, (T.store t (T.load t r))[i]? = some (some b) → b = r i := by
  obtain ⟨n, hn⟩ : ∃ n, T.keys.size = n + 1 := ⟨T.keys.size - 1, by omega⟩
  unfold flat at h
  split at h <;> try (cases h; done)
  rename_i u k hk
  split at h <;> try (cases h; done)
  rename_i sg w hu
  rw [decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hs := bits_size w
  have hw : 8 * (w.bits / 8) = w.bits := by rcases hs with h | h | h | h <;> omega
  have hx : ∀ i, r.nat (i * (w.bits / 8)) (w.bits / 8) < 2 ^ (IT.mk sg w.bits).bits := by
    intro i
    have := nat_lt (r.at (i * (w.bits / 8)) (w.bits / 8))
    rw [at_len] at this
    refine Nat.lt_of_lt_of_eq this ?_
    show 256 ^ (w.bits / 8) = 2 ^ w.bits
    calc 256 ^ (w.bits / 8) = 2 ^ (8 * (w.bits / 8)) := (Nat.pow_mul 2 8 (w.bits / 8)).symm
      _ = 2 ^ w.bits := by rw [hw]
  have hl : T.load t r = .agg ((List.range k).map fun i => .int ((IT.mk sg w.bits).wrap (r.nat (i * (w.bits / 8)) (w.bits / 8)))) := by
    unfold Types.load Types.depth Types.decode
    rw [hn]
    simp only [hk]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    unfold Types.decode
    simp only [hu, h1, Nat.zero_add]
  have he : T.store t (T.load t r) = Ir.fit (T.lay t).size ((List.range k).flatMap fun i => Ir.cells (r.at (i * (w.bits / 8)) (w.bits / 8))) := by
    rw [hl]
    unfold Types.store Types.depth Types.encode
    rw [hn]
    simp only [hk]
    congr 1
    rw [List.flatMap_map]
    congr 1
    funext i
    unfold Types.encode
    simp only [hu, h1, Key.isInt, Key.it, Val.toInt, ite_true]
    rw [rep_wrap (hx i)]
    have hb : Ir.bytes (w.bits / 8) (r.nat (i * (w.bits / 8)) (w.bits / 8)) = r.at (i * (w.bits / 8)) (w.bits / 8) := by
      have := bytes_back (r.at (i * (w.bits / 8)) (w.bits / 8))
      rw [at_len] at this
      exact this
    rw [hb]
    unfold Ir.fit
    have hc : (Ir.cells (r.at (i * (w.bits / 8)) (w.bits / 8))).length = w.bits / 8 := by simp [Ir.cells, at_len]
    rw [hc, Nat.sub_self, List.replicate_zero, List.append_nil]
    exact List.take_of_length_le (Nat.le_of_eq hc)
  refine ⟨?_, by rw [he, fit_len], fun i b k' => ?_⟩
  · rw [hl]
    unfold Types.ok Types.depth Types.has
    rw [hn]
    simp only [hk, List.length_map, List.length_range, beq_self_eq_true, Bool.true_and, List.all_map]
    refine List.all_eq_true.mpr fun i _ => ?_
    show T.has (n + 1) u _ = true
    unfold Types.has
    simp only [hu]
    exact wrap_fits hs _
  · rw [he] at k'
    exact (rows r (w.bits / 8) k).2 i b (fit_get k')

def flatE (T : Types) (t : Ty) : Bool :=
  match T.key t with
  | .adt _ _ => match T.shape t with
    | .struct _ => false
    | .enum ts => (List.range ts.length).all fun k => (ts.getD k []).length == ((T.lay t).offs.getD k []).length && spaced T 4 ((ts.getD k []).zip ((T.lay t).offs.getD k []))
  | _ => false

theorem flatE_ok {T : Types} {t : Ty} (h : flatE T t = true) (hd : 0 < T.keys.size) (r : Raw) :
    T.ok t (T.load t r) ∧ (T.store t (T.load t r)).length = (T.lay t).size ∧ ∀ i b, (T.store t (T.load t r))[i]? = some (some b) → b = r i := by
  obtain ⟨n, hn⟩ : ∃ n, T.keys.size = n + 1 := ⟨T.keys.size - 1, by omega⟩
  have hlen : ∀ v, (T.store t v).length = (T.lay t).size := fun v => by unfold Types.store Types.depth Types.encode; exact fit_len _ _
  unfold flatE at h
  split at h <;> try (cases h; done)
  rename_i hk
  split at h <;> try (cases h; done)
  rename_i ts hh
  have hx : r.nat 0 4 < 2 ^ 32 := by
    have := nat_lt (r.at 0 4)
    rw [at_len] at this
    exact this
  generalize hq : r.nat 0 4 = q at hx
  have hv : (ts.getD q []).length = ((T.lay t).offs.getD q []).length ∧ spaced T 4 ((ts.getD q []).zip ((T.lay t).offs.getD q [])) = true ∨ ts.getD q [] = [] := by
    rcases Nat.lt_or_ge q ts.length with l | l
    · have := List.all_eq_true.mp h q (List.mem_range.mpr l)
      rw [Bool.and_eq_true, beq_iff_eq] at this
      exact .inl this
    · exact .inr (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none l]; rfl)
  have hl : T.load t r = .enm q (((ts.getD q []).zip ((T.lay t).offs.getD q [])).map fun p => T.decode (n + 1) p.1 r (0 + p.2)) := by
    unfold Types.load Types.depth
    rw [hn]
    conv => lhs; unfold Types.decode
    simp only [hk, hh, hq]
  refine ⟨?_, hlen _, ?_⟩
  · rw [hl]
    unfold Types.ok Types.depth
    rw [hn]
    unfold Types.has
    simp only [hk, hh]
    rw [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hx, ?_⟩
    rcases hv with ⟨h1, h2⟩ | h1
    · exact spaced_has n r h1 h2
    · rw [h1]; rfl
  · intro i b hb
    rw [hl] at hb
    unfold Types.store Types.depth at hb
    rw [hn] at hb
    unfold Types.encode at hb
    simp only [hk, hh] at hb
    have hb := fit_get hb
    have e4 : (Ir.cells (Ir.bytes 4 q)).length = 4 := by simp [Ir.cells, bytes_len]
    have eq : Ir.bytes 4 q = r.at 0 4 := by
      have := bytes_back (r.at 0 4)
      rw [at_len] at this
      rw [← hq]
      exact this
    rcases Nat.lt_or_ge i 4 with l | l
    · rw [List.getElem?_append_left (by rw [e4]; exact l), eq] at hb
      rw [at_get r hb, Nat.zero_add]
    · rw [List.getElem?_append_right (by rw [e4]; exact l), e4] at hb
      rcases hv with ⟨h1, h2⟩ | h1
      · rw [spaced_ok n r h2 _ b hb]
        congr 1
        omega
      · rw [h1] at hb
        simp [Ir.fields] at hb

def even (T : Types) (t : Ty) : Bool := flat T t || (flatS T t || flatE T t)

theorem even_ok {T : Types} {t : Ty} (h : even T t = true) (hd : 0 < T.keys.size) (r : Raw) :
    T.ok t (T.load t r) ∧ (T.store t (T.load t r)).length = (T.lay t).size ∧ ∀ i b, (T.store t (T.load t r))[i]? = some (some b) → b = r i := by
  unfold even at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact flat_ok h hd r
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · exact flatS_ok h hd r
    · exact flatE_ok h hd r

theorem encode_make {T : Types} {t : Ty} {fs : List (Ty × Nat)} (hf : fieldsOf T t = some fs) {A : Tm} {θ : Env} {as : List Arg} {xs : List Val}
    {r : List Pend × List (Tm × Nat)} (hN : (T.lay t).size ≤ 2 ^ 32) (g : Memory)
    (hs : spread T A (T.lay t).size 0 fs as = some r) (hx : Ars θ as xs) (n : Nat) :
    T.encode (n + 2) t (.agg xs) = Ir.fit (T.lay t).size (Ir.fields (T.encode (n + 1)) 0 (fs.zip xs)) := by
  unfold fieldsOf at hf
  conv => lhs; unfold Types.encode
  dsimp only
  split at hf
  · rename_i u k hk
    cases hf
    simp only [hk]
    rw [ladder_ok hN g n hs hx]
  · rename_i us hk
    cases hf
    simp only [hk]
  · rename_i hk
    split at hf
    · rename_i us hh
      cases hf
      simp only [hk, hh]
    · cases hf
  · cases hf

def wraps (T : Types) (w t : Ty) : Bool :=
  match T.key w with
  | .adt _ _ => match T.shape w with
    | .struct us => decide (us = [t] ∧ (T.lay w).offs.headD [] = [0] ∧ (T.lay w).size = (T.lay t).size)
    | .enum _ => false
  | _ => false

theorem wraps_ok {T : Types} {w t : Ty} (h : wraps T w t = true) (n : Nat) (v : Val) :
    T.has (n + 1) w (.agg [v]) = T.has n t v ∧
    ∀ (i : Nat) (b : UInt8), (T.encode (n + 1) w (.agg [v]))[i]? = some (some b) → (T.encode n t v)[i]? = some (some b) := by
  unfold wraps at h
  split at h <;> try (cases h; done)
  rename_i hk
  split at h <;> try (cases h; done)
  rename_i us hh
  obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h
  subst h1
  constructor
  · conv => lhs; unfold Types.has
    simp only [hk, hh, Ir.all2, Bool.and_true]
  · intro i b hb
    unfold Types.encode at hb
    simp only [hk, hh, h2, List.zip_cons_cons, List.zip_nil_right] at hb
    have := fit_get hb
    rw [fields_cons] at this
    simpa [Ir.fields] using this

theorem slice_at (g : Memory) {b n i : Nat} (h : i < n) : (g.slice b n)[i]? = some (g.get (b + i)) := by
  unfold Memory.slice
  rw [List.getElem?_map, List.getElem?_range h]
  rfl

theorem slice_len (g : Memory) (b n : Nat) : (g.slice b n).length = n := by simp [Memory.slice]

def roomy (T : Types) (cs : Array Ir.Block) (low cap k N : Nat) (S : Sym) : Bool :=
  decide (N ≠ 0 ∧ cap ≤ low ∧ N ≤ k ∧ k < 2 ^ 32 ∧ k + low ≤ lbF S.facts spT) && match cs[0]? with
    | some b0 => clears (lbF S.facts spT) k N S.slots ((Ir.slotLays T b0).map (·.size))
    | none => false

variable {C : Ctx} {cs : Array Ir.Block} {θ : Env} {S : Sym} {s : Ir.State} {a : Wasm.State}

theorem roomy_ok (hC : C.Ok) (hb : C.M.body? C.f = some cs) (h : Rel C θ S s a) {k N : Nat} (hr : roomy C.M.tab.types cs C.P.lo C.cap k N S = true) :
    (eval θ (adr (nookT k))).toNat = sp C.a0 - k ∧ (eval θ (nookT k)).toNat = sp C.a0 - k ∧ C.P.lo ≤ sp C.a0 - k ∧ C.cap ≤ sp C.a0 - k ∧
      sp C.a0 - k + N ≤ sp C.a0 ∧ sp C.a0 ≤ C.a0.mem.size ∧
      ∀ r ∈ C.sl ++ C.m0.live, ∀ x : W64, r.has x 1 = true → x.toNat < sp C.a0 - k ∨ sp C.a0 - k + N ≤ x.toNat := by
  unfold roomy at hr
  rw [Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨n1, n2, n3, n4, n5⟩, n6⟩ := hr
  split at n6 <;> try (cases n6; done)
  rename_i b0 k6
  have hhi := hC.entry.size
  have hspm : sp C.a0 ≤ C.a0.mem.size := Nat.le_trans hC.top hhi.1
  have hsz := hC.size
  have hv32 : (eval θ spT).toNat = sp C.a0 := by
    show (up (lo (θ.atom 0))).toNat = _
    rw [h.base.1, up_toNat, lo_toNat, BitVec.toNat_ofNat]
    have : sp C.a0 < 2 ^ 32 := by unfold sp; exact (C.a0.sp?.getD 0).isLt
    omega
  have hl := lbF_le h.facts spT
  have hk : (eval θ (nookT k)).toNat = sp C.a0 - k := by
    have e : (BitVec.ofNat 64 (2 ^ 32 - k)).toNat = 2 ^ 32 - k := by rw [BitVec.toNat_ofNat]; omega
    unfold nookT
    rw [down_ok (by rw [e]; omega) (by rw [e]; omega), e, hv32]
    omega
  refine ⟨by rw [low_addr rfl (by omega), hk], hk, by omega, by omega, by omega, hspm, fun r hr x hx => ?_⟩
  rcases List.mem_append.mp hr with hr | hr
  · have := clears_ok hl (by omega) n6 h.slots (hC.sizes cs b0 hb k6) r hr x hx
    rwa [hv32] at this
  · have := hC.entry.apart r hr x hx
    unfold Below at this
    omega

theorem hop_ok (hC : C.Ok) (hb : C.M.body? C.f = some cs) (h : Rel C θ S s a) {m : Mem} {G : Memory}
    (hM : MemO C.P (sp C.a0) C.sl (OutArea C.M C.f C.a0) C.m0 C.a0.mem m G)
    {k N : Nat} (hr : roomy C.M.tab.types cs C.P.lo C.cap k N S = true) {src : Tm} :
    MemO C.P (sp C.a0) C.sl (OutArea C.M C.f C.a0) C.m0 C.a0.mem m (doS θ [.cp (adr (nookT k)) src N] G) ∧
      ∀ i < N, (doS θ [.cp (adr (nookT k)) src N] G).get ((eval θ (adr (nookT k))).toNat + i) = G.get ((eval θ src).toNat + i) := by
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := roomy_ok hC hb h hr
  have hGs : G.size = C.a0.mem.size := hM.size
  have hd : doS θ [.cp (adr (nookT k)) src N] G = G.put (sp C.a0 - k) (G.slice (eval θ src).toNat N) := by rw [← r1]; rfl
  rw [hd, r1]
  refine ⟨hM.below (A := sp C.a0 - k) (N := N) (Memory.put_size _ _ _) (fun x hx => ?_) ⟨r3, r5⟩ r7, fun i hi => ?_⟩
  · unfold Memory.fn
    rw [Memory.put_size, Memory.get_put]
    split
    · split
      · rw [List.getElem?_eq_none (by rw [slice_len]; omega)]; rfl
      · rfl
    · rfl
  · rw [Memory.get_put, ite_eq_left (by omega), show sp C.a0 - k + i - (sp C.a0 - k) = i by omega, slice_at G hi]
    rfl

def doneS (S : Sym) (ps : List Pend) (src : Tm) (N : Nat) (ms : List (Tm × Nat)) : Sym :=
  { S with at_ := .done, env := [], pend := S.pend ++ (ps ++ [.cp (adr (.atom 1)) src N]), mapd := (adr (.atom 1), N) :: ms ++ S.mapd, im := true, held := [] }

theorem done_rel (hC : C.Ok) (h : Rel C θ S s a) {s' : Ir.State} (hm : s'.mem = s.mem) {ps : List Pend} {G : Memory}
    (hG : doS θ ps (doS θ S.pend a.mem) = G) (hM : MemO C.P (sp C.a0) C.sl (OutArea C.M C.f C.a0) C.m0 C.a0.mem s.mem G)
    {N : Nat} {t : Ty} {v : Val} {src : Tm} {c : Ir.Choice} (ht : C.h.ret = some t)
    (hby : byArea C.M.tab.types (some t) = true) (hN : (C.M.tab.types.lay t).size = N) (h0 : N ≠ 0)
    (hst : C.step c s' = .fin (.ret (some v) (s'.mem.close C.sl))) (hok : C.M.tab.types.ok t v)
    (hlen : (C.M.tab.types.store t v).length = N) (himg : ∀ (i : Nat) (b : UInt8), (C.M.tab.types.store t v)[i]? = some (some b) → G.get ((eval θ src).toNat + i) = b)
    {ms : List (Tm × Nat)} (hms : Mapped θ C.a0.mem.size C.cap ms) : Rel C θ (doneS S ps src N ms) s' a := by
  have hsz := hC.size
  have hGs : G.size = C.a0.mem.size := hM.size
  obtain ⟨fr0, hfr, hfo⟩ := hC.frames
  have hfo := hfo (ht ▸ hby)
  have ho : ∀ i < N, OutArea C.M C.f C.a0 (C.o + BitVec.ofNat 64 i) := fun i hi =>
    ⟨C.h, fr0, _, C.o, hC.head, ht ▸ hby, hfr, hfo, i, by rw [ht]; show i < (C.M.tab.types.lay t).size; omega, rfl⟩
  have in0 : ∀ n ≤ N, C.o.toNat + n ≤ C.a0.mem.size := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨b, hb⟩ := (hC.area _ (ho 0 (by omega))).1
      have := Memory.fn_some hb
      rw [show C.o + BitVec.ofNat 64 0 = C.o from BitVec.add_zero _] at this
      omega
    | succ n ih =>
      intro hn
      have := ih (by omega)
      obtain ⟨b, hb⟩ := (hC.area _ (ho n (by omega))).1
      have := Memory.fn_some hb
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
  have hin := in0 N (Nat.le_refl _)
  have hcap : C.cap ≤ C.o.toNat := by
    have := (hC.area _ (ho 0 (by omega))).2.2.2
    rwa [show C.o + BitVec.ofNat 64 0 = C.o from BitVec.add_zero _] at this
  have hq : (eval θ (adr (.atom 1))).toNat = C.o.toNat := by rw [low_addr (a := .atom 1) (x := C.o) h.base.2 (by omega)]
  have hd1 : doS θ (S.pend ++ (ps ++ [.cp (adr (.atom 1)) src N])) a.mem = G.put C.o.toNat (G.slice (eval θ src).toNat N) := by
    rw [doS_append, doS_append, hG, ← hq]
    rfl
  have hf : C.o.toNat + (G.slice (eval θ src).toNat N).length ≤ G.size := by rw [slice_len, hGs]; exact hin
  have hM2 := hM.ghost hC.mine (a := C.o) (bs := G.slice (eval θ src).toNat N) hf (by omega) (fun i hi => ho i (by rwa [slice_len] at hi))
    fun x hx => ⟨(hC.area x hx).2.1, (hC.area x hx).2.2.1⟩
  unfold doneS
  refine ⟨?_, h.frames, h.globals, h.left, h.ver, h.slots, ?_, h.facts, ?_, h.base, HeldOk.nil⟩
  · refine .done c hst ht hok fun j b hj => ?_
    dsimp only
    rw [hd1]
    have hjn : j < N := by
      rcases Nat.lt_or_ge j (C.M.tab.types.store t v).length with l | l
      · omega
      · rw [List.getElem?_eq_none l] at hj; cases hj
    refine (put_fn hf (by omega)).1 j b ?_
    rw [slice_at G hjn, himg j b hj]
  · dsimp only
    rw [hd1, hm]
    exact hM2
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · dsimp only; rw [hq]; exact ⟨hin, hcap⟩
    · exact hms.append h.mapd z hz

def retOf (blk : Ir.Block) (p : Nat) : Option Ir.Vid :=
  match blk.insts[p]?, blk.term with
  | none, .ret (some (.val r)) => some r
  | _, _ => none

theorem step_ret (hb : C.M.body? C.f = some cs) {fr : Ir.Frame} (e0 : s.frames = [fr]) (e1 : fr.fn = C.f) (e2 : fr.slots = C.sl) {blk : Ir.Block}
    (hn : cs[fr.blk]? = some blk) {r : Ir.Vid} (ht : retOf blk fr.pos = some r) {v : Val} (hv : fr.env[r]? = some v) (c : Ir.Choice) :
    C.step c s = .fin (.ret (some v) (s.mem.close C.sl)) := by
  unfold retOf at ht
  split at ht <;> try (cases ht; done)
  rename_i hi hr
  cases ht
  rw [step_term hb e0 e1 hn hi c, hr, ← e2]
  have hv : Ir.opnd C.W.toFixed C.M.tab fr.env (.val r) = v := by
    show Ir.Env.val _ _ = _
    unfold Ir.Env.val
    rw [Std.TreeMap.getD_eq_getD_getElem?, hv]
    rfl
  unfold Ir.stepTerm
  dsimp only [Option.map]
  rw [hv]

theorem step_make (hb : C.M.body? C.f = some cs) {fr : Ir.Frame} (e0 : s.frames = [fr]) (e1 : fr.fn = C.f) {blk : Ir.Block}
    (hn : cs[fr.blk]? = some blk) {i : Ir.Inst} (hi : blk.insts[fr.pos]? = some i) {r : Ir.Vid} (m1 : i.op = .make) (m3 : i.res = some r)
    (m6 : C.M.tab.types.param i.op (i.ty.getD 0) (keysOf C.M.tab.types i.tys) = false) (c0 : Ir.Choice) :
    ∃ f1 : Ir.Frame, C.step c0 s = .next ⟨[f1], s.mem⟩ ∧ f1.env = fr.env.insert r (.agg (i.args.map (Ir.opnd C.W.toFixed C.M.tab fr.env))) ∧
      f1.pos = fr.pos + 1 ∧ f1.fn = fr.fn ∧ f1.blk = fr.blk ∧ f1.slots = fr.slots := by
  refine ⟨fr.after (some r) (some (.agg (i.args.map (Ir.opnd C.W.toFixed C.M.tab fr.env)))), ?_, rfl, rfl, rfl, rfl, rfl⟩
  rw [step_inst hb e0 e1 hn hi c0]
  unfold Ir.stepInst
  rw [ite_eq_right (by rw [m1]; exact fun k => nomatch k), m1]
  generalize i.args.map (Ir.opnd C.W.toFixed C.M.tab fr.env) = xs
  have : Ir.act C.W.toFixed C.M.tab s.mem c0.fill .make i.ty i.tys xs = .val (some (.agg xs)) s.mem := by
    unfold Ir.act
    dsimp only
    rw [ite_eq_right]
    rw [m1] at m6
    exact fun k => nomatch k.symm.trans m6
  rw [this]
  show Ir.Out.next ⟨[fr.after i.res _], _⟩ = _
  rw [m3]

def giveMake (B : Tables) (cs : Array Ir.Block) (L : Where) (low cap k : Nat) (rooms : List (Ir.Vid × Nat)) (S : Sym) (blk : Ir.Block) (p : Nat) (i : Ir.Inst) (r : Ir.Vid) (t : Ty) :
    Option Sym :=
  let T := B.types
  let N := (T.lay t).size
  (opndsP T L B.strs S.env i.args).bind fun as =>
    if i.op = .make ∧ roomy T cs low cap k N S = true then
      match retOf blk (p + 1) with
      | some r' => if r' = r ∧ fills T t as = true then
          (fieldsOf T t).bind fun fs => (spread T (nookT k) N 0 fs as).map fun w => doneS S w.1 (adr (nookT k)) N ((adr (nookT k), N) :: w.2)
        else none
      | none => (blk.insts[p + 1]?).bind fun j => j.res.bind fun r2 => j.ty.bind fun _ => i.ty.bind fun u => (rooms.lookup r2).bind fun k2 =>
        if j.op = .make ∧ j.args = [.val r] ∧ T.param j.op (j.ty.getD 0) (keysOf T j.tys) = false ∧ retOf blk (p + 2) = some r2 ∧ wraps T t u = true ∧
            1 < T.keys.size ∧ (T.lay u).size = N ∧ fills T u as = true ∧ roomy T cs low cap k2 N S = true then
          (fieldsOf T u).bind fun fs => (spread T (nookT k) N 0 fs as).map fun w =>
            doneS S (w.1 ++ [.cp (adr (nookT k2)) (adr (nookT k)) N]) (adr (nookT k2)) N ((adr (nookT k2), N) :: (adr (nookT k), N) :: w.2)
        else none
    else none

def give (B : Tables) (cs : Array Ir.Block) (L : Where) (hd : Ir.Head) (low cap : Nat) (rooms : List (Ir.Vid × Nat)) (S : Sym) : Option (List Sym) :=
  match S.at_ with
  | .run b p => (cs[b]?).bind fun blk => (blk.insts[p]?).bind fun i => i.res.bind fun r => (rooms.lookup r).bind fun k => hd.ret.bind fun t =>
      if byArea B.types (some t) = true ∧ 0 < B.types.keys.size ∧ B.types.param i.op (i.ty.getD 0) (keysOf B.types i.tys) = false then
        (giveMake B cs L low cap k rooms S blk p i r t).map ([·])
      else none
  | _ => none

theorem step_load (hb : C.M.body? C.f = some cs) {fr : Ir.Frame} (e0 : s.frames = [fr]) (e1 : fr.fn = C.f) {blk : Ir.Block}
    (hn : cs[fr.blk]? = some blk) {i : Ir.Inst} (hi : blk.insts[fr.pos]? = some i) {q : Ir.Opnd} {t : Ty} (hq : i.args = [q]) (m1 : i.op = .load)
    (m2 : i.ty = some t) (hpar : C.M.tab.types.param i.op (i.ty.getD 0) (keysOf C.M.tab.types i.tys) = false) (c0 : Ir.Choice) :
    C.step c0 s = Ir.stepAct C.M c0 fr [] s.mem i (Ir.loadAt C.M.tab.types s.mem c0.fill (Ir.opnd C.W.toFixed C.M.tab fr.env q).word t) := by
  rw [step_inst hb e0 e1 hn hi c0]
  unfold Ir.stepInst
  rw [ite_eq_right (by rw [m1]; exact fun k => nomatch k), hq]
  simp only [List.map_cons, List.map_nil]
  generalize Ir.opnd C.W.toFixed C.M.tab fr.env q = y
  rw [m1, m2]
  have : Ir.act C.W.toFixed C.M.tab s.mem c0.fill .load (some t) i.tys [y] = Ir.loadAt C.M.tab.types s.mem c0.fill y.word t := by
    unfold Ir.act
    dsimp only
    rw [ite_eq_right]
    · rfl
    · rw [m1, m2] at hpar
      exact fun k => nomatch k.symm.trans hpar
  rw [this]

theorem step_store (hb : C.M.body? C.f = some cs) {fr : Ir.Frame} (e0 : s.frames = [fr]) (e1 : fr.fn = C.f) {blk : Ir.Block}
    (hn : cs[fr.blk]? = some blk) {j : Ir.Inst} (hj : blk.insts[fr.pos]? = some j) {q : Ir.Opnd} {r : Ir.Vid} (m5 : j.args = [q, .val r]) (m2 : j.op = .store)
    (m7 : C.M.tab.types.param j.op (j.ty.getD 0) (keysOf C.M.tab.types j.tys) = false) {v : Val} (hv : fr.env[r]? = some v) (c0 : Ir.Choice) :
    C.step c0 s = Ir.stepAct C.M c0 fr [] s.mem j
      (Ir.storeAt C.M.tab.types s.mem (Ir.opnd C.W.toFixed C.M.tab fr.env q).word (C.M.tab.types.pointee ((j.tys.getD 0 none).getD 0)) v) := by
  have hv : Ir.opnd C.W.toFixed C.M.tab fr.env (.val r) = v := by
    show Ir.Env.val _ _ = _
    unfold Ir.Env.val
    rw [Std.TreeMap.getD_eq_getD_getElem?, hv]
    rfl
  rw [step_inst hb e0 e1 hn hj c0]
  unfold Ir.stepInst
  rw [ite_eq_right (by rw [m2]; exact fun k => nomatch k), m5]
  simp only [List.map_cons, List.map_nil]
  rw [hv, m2]
  generalize Ir.opnd C.W.toFixed C.M.tab fr.env q = y
  have : Ir.act C.W.toFixed C.M.tab s.mem c0.fill .store j.ty j.tys [y, v] =
      Ir.storeAt C.M.tab.types s.mem y.word (C.M.tab.types.pointee ((j.tys.getD 0 none).getD 0)) v := by
    unfold Ir.act
    dsimp only
    rw [ite_eq_right]
    · rfl
    · rw [m2] at m7
      exact fun k => nomatch k.symm.trans m7
  rw [this]

theorem giveMake_ok (hC : C.Ok) (hb : C.M.body? C.f = some cs) (h : Rel C θ S s a) {rooms : List (Ir.Vid × Nat)} {b p k : Nat} {blk : Ir.Block} {i : Ir.Inst}
    {r : Ir.Vid} {t : Ty} {S' : Sym} (hat : S.at_ = .run b p) (hn : cs[b]? = some blk) (hi : blk.insts[p]? = some i) (hres : i.res = some r)
    (ht : C.h.ret = some t) (hby : byArea C.M.tab.types (some t) = true) (hd : 0 < C.M.tab.types.keys.size)
    (hpar : C.M.tab.types.param i.op (i.ty.getD 0) (keysOf C.M.tab.types i.tys) = false)
    (hg : giveMake C.M.tab cs C.P.places C.P.lo C.cap k rooms S blk p i r t = some S') : Adv C S s a [S'] := by
  unfold giveMake at hg
  dsimp only at hg
  obtain ⟨as, k1, hg⟩ := Option.bind_eq_some_iff.mp hg
  split at hg <;> try (cases hg; done)
  rename_i hc
  obtain ⟨m1, m2⟩ := hc
  have hA := h.at_
  rw [hat] at hA
  cases hA with
  | run e0 e1 e2 e3 e4 e5 =>
  rename_i fr
  rw [← e3] at hn
  rw [← e4] at hi
  have c0 : Ir.Choice := ⟨true, [], fun _ => 0⟩
  have hx := opndsP_ok (F := C.W.toFixed) hC.placed.fits e5 k1
  obtain ⟨f1, hs1, f0, f2, f3, f4, f5⟩ := step_make hb e0 e1 hn hi m1 hres hpar c0
  generalize hxs : i.args.map (Ir.opnd C.W.toFixed C.M.tab fr.env) = xs at hx f0
  have hN0 : (C.M.tab.types.lay t).size ≠ 0 := by
    unfold roomy at m2
    rw [Bool.and_eq_true, decide_eq_true_eq] at m2
    exact m2.1.1
  have hsz := hC.size
  obtain ⟨r1, r2, r3, r4, r5, r6, r7⟩ := roomy_ok hC hb h m2
  have hg0 : (doS θ S.pend a.mem).size = C.a0.mem.size := h.mem.size
  have near : ∀ {ps : List Pend}, (∀ y : Nat, y < (eval θ (nookT k)).toNat ∨ (eval θ (nookT k)).toNat + (C.M.tab.types.lay t).size ≤ y →
      (doS θ ps (doS θ S.pend a.mem)).get y = (doS θ S.pend a.mem).get y) →
      MemO C.P (sp C.a0) C.sl (OutArea C.M C.f C.a0) C.m0 C.a0.mem s.mem (doS θ ps (doS θ S.pend a.mem)) := by
    intro ps g1
    refine h.mem.below (A := sp C.a0 - k) (N := (C.M.tab.types.lay t).size) (doS_size _ _ _) (fun x hx => ?_) ⟨r3, r5⟩ r7
    unfold Memory.fn
    rw [doS_size, g1 x.toNat (by rw [r2]; exact hx)]
  split at hg
  · rename_i r' hr'
    split at hg <;> try (cases hg; done)
    rename_i hq
    obtain ⟨q1, q2⟩ := hq
    rw [q1] at hr'
    obtain ⟨fs, k4, hg⟩ := Option.bind_eq_some_iff.mp hg
    obtain ⟨w, k5, hg⟩ := Option.map_eq_some_iff.mp hg
    subst hg
    obtain ⟨g1, g2, g3, g4⟩ := make_ok (g := doS θ S.pend a.mem) (cap := C.cap) (A := nookT k) rfl (by omega) hd k4 k5 hx (by omega) (by omega)
    obtain ⟨n, hkn⟩ : ∃ n, C.M.tab.types.keys.size = n + 1 := ⟨C.M.tab.types.keys.size - 1, by omega⟩
    refine .inr ⟨_, List.mem_singleton.mpr rfl, θ, _, a, ?_, .inr ⟨⟨c0, .inl hs1⟩, rfl⟩, .inl ⟨rfl, rfl⟩⟩
    refine done_rel (s' := ⟨[f1], s.mem⟩) hC h rfl rfl (near g1) ht hby rfl hN0 (step_ret (s := ⟨[f1], s.mem⟩) (fr := f1) hb rfl (f3.trans e1) (f5.trans e2) (by rw [f4]; exact hn) (by rw [f2, e4]; exact hr') (by rw [f0, Std.TreeMap.getElem?_insert_self]) c0)
      ?_ g2 (fun i b hb => ?_) ?_
    · unfold Types.ok Types.depth
      rw [hkn]
      exact fills_deep q2 n hx
    · rw [r1, ← r2]
      exact g3 i b hb
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · dsimp only; rw [r1]; omega
      · rw [hg0] at g4; exact g4 z hz
  · rename_i hr'
    obtain ⟨j, hj, hg⟩ := Option.bind_eq_some_iff.mp hg
    obtain ⟨r2', j2, hg⟩ := Option.bind_eq_some_iff.mp hg
    obtain ⟨_, _, hg⟩ := Option.bind_eq_some_iff.mp hg
    obtain ⟨u, _, hg⟩ := Option.bind_eq_some_iff.mp hg
    obtain ⟨k2, _, hg⟩ := Option.bind_eq_some_iff.mp hg
    split at hg <;> try (cases hg; done)
    rename_i hq
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9⟩ := hq
    obtain ⟨fs, k4, hg⟩ := Option.bind_eq_some_iff.mp hg
    obtain ⟨w, k5, hg⟩ := Option.map_eq_some_iff.mp hg
    subst hg
    rw [← q7] at k5
    obtain ⟨g1, g2, g3, g4⟩ := make_ok (g := doS θ S.pend a.mem) (cap := C.cap) (A := nookT k) rfl (by omega) hd k4 k5 hx (by omega) (by omega)
    have gd := fun n => encode_make (n := n) k4 (A := nookT k) (by omega) (doS θ S.pend a.mem) k5 hx
    obtain ⟨n, hkn⟩ : ∃ n, C.M.tab.types.keys.size = n + 2 := ⟨C.M.tab.types.keys.size - 2, by omega⟩
    obtain ⟨_, sp2, _, _⟩ := spread_ok (cap := C.cap) (g := doS θ S.pend a.mem) (x := eval θ (nookT k)) rfl (by omega) k5 hx (by omega) (by omega)
    rw [q7] at g1
    obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := roomy_ok hC hb h q9
    obtain ⟨o1, o2⟩ := hop_ok hC hb h (near g1) q9 (src := adr (nookT k))
    obtain ⟨f1', hs2, f0', f2', f3', f4', f5'⟩ := step_make (s := ⟨[f1], s.mem⟩) hb rfl (f3.trans e1) (by rw [f4]; exact hn) (by rw [f2, e4]; exact hj) q1 j2 q3 c0
    have hv : j.args.map (Ir.opnd C.W.toFixed C.M.tab f1.env) = [.agg xs] := by
      rw [q2]
      show [Ir.Env.val _ _] = _
      rw [f0]
      unfold Ir.Env.val
      simp
    rw [hv] at f0'
    obtain ⟨w1, w2⟩ := wraps_ok q5 (n + 2) (.agg xs)
    refine .inr ⟨_, List.mem_singleton.mpr rfl, θ, _, a, ?_, .inr ⟨⟨c0, .inr ⟨_, c0, hs1, hs2⟩⟩, rfl⟩, .inl ⟨rfl, rfl⟩⟩
    refine done_rel (s' := ⟨[f1'], s.mem⟩) hC h rfl (doS_append _ _ _ _) o1 ht hby rfl hN0 (step_ret (s := ⟨[f1'], s.mem⟩) (fr := f1') hb rfl (f3'.trans (f3.trans e1)) (f5'.trans (f5.trans e2)) (by rw [f4', f4]; exact hn)
      (by rw [f2', f2, e4]; exact q4) (by rw [f0', Std.TreeMap.getElem?_insert_self]) c0) ?_ ?_ (fun i b hb => ?_) ?_
    · unfold Types.ok Types.depth
      rw [hkn, w1]
      exact fills_deep q8 n hx
    · unfold Types.store Types.depth
      conv => lhs; unfold Types.encode
      exact fit_len _ _
    · have hi : i < (C.M.tab.types.lay t).size := by
        have e : (C.M.tab.types.store t (.agg [.agg xs])).length = (C.M.tab.types.lay t).size := by
          unfold Types.store Types.depth
          conv => lhs; unfold Types.encode
          exact fit_len _ _
        rcases Nat.lt_or_ge i (C.M.tab.types.store t (.agg [.agg xs])).length with l | l
        · omega
        · rw [List.getElem?_eq_none l] at hb; cases hb
      rw [o2 i hi, r1, ← r2]
      unfold Types.store Types.depth at hb
      rw [hkn] at hb
      have hb := w2 i b hb
      rw [gd n] at hb
      exact sp2 n i b (fit_get hb)
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · dsimp only; rw [p1]; omega
      · rcases List.mem_cons.mp hz with rfl | hz
        · dsimp only; rw [r1]; omega
        · rw [hg0] at g4; exact g4 z hz

theorem give_ok (hC : C.Ok) (hb : C.M.body? C.f = some cs) (h : Rel C θ S s a) {rooms : List (Ir.Vid × Nat)} {l : List Sym}
    (hg : give C.M.tab cs C.P.places C.h C.P.lo C.cap rooms S = some l) : Adv C S s a l := by
  unfold give at hg
  split at hg <;> try (cases hg; done)
  rename_i b p hat
  obtain ⟨blk, hn, hg⟩ := Option.bind_eq_some_iff.mp hg
  obtain ⟨i, hi, hg⟩ := Option.bind_eq_some_iff.mp hg
  obtain ⟨r, hr, hg⟩ := Option.bind_eq_some_iff.mp hg
  obtain ⟨k, _, hg⟩ := Option.bind_eq_some_iff.mp hg
  obtain ⟨t, ht, hg⟩ := Option.bind_eq_some_iff.mp hg
  split at hg <;> try (cases hg; done)
  rename_i hq
  obtain ⟨S', hg2, hl⟩ := Option.map_eq_some_iff.mp hg
  subst hl
  exact giveMake_ok hC hb h hat hn hi hr ht hq.1 hq.2.1 hq.2.2 hg2

end WasmLeaf

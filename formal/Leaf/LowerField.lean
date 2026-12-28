import Leaf.LowerWords

set_option autoImplicit false

namespace Leaf.Lower

open A64Leaf (isScalarTy scalarByteWidth ValRep)
open Leaf (Image bytes_length bytes_get)
open Leaf.Agg (Kit ev ev_opnd Does LoadOk castTo inst splitInst Filled ByteIn image_iff fit_get)
open Ir.Wf (Sane solid rankAt inner)

variable {T : Ir.Types}

theorem bytes_low {x y : BitVec 64} {s : Nat} (h : ∀ j, j < s → byteAt x j = byteAt y j) : x.setWidth (8 * s) = y.setWidth (8 * s) := by
  refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
  have h1 := congrArg (fun z => z.getLsbD (i % 8)) (h (i / 8) (by omega))
  simp only [byteAt_bit, show i % 8 < 8 by omega, decide_true, Bool.true_and, show 8 * (i / 8) + i % 8 = i by omega] at h1
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, h1]

theorem fit_cell {n j : Nat} {c : Ir.Cells} (h : ∃ b, c[j]? = some (some b)) (hj : j < n) : ∃ b, (Ir.fit n c)[j]? = some (some b) := by
  obtain ⟨b, hb⟩ := h
  exact ⟨b, fit_get.mpr ⟨hj, hb⟩⟩

theorem byte_cell {k z j : Nat} (h : j < k) : ∃ b, (Ir.cells (Ir.bytes k z))[j]? = some (some b) :=
  ⟨UInt8.ofNat (z / 256 ^ j), by unfold Ir.cells; rw [List.getElem?_map, bytes_get _ _ _ h]; rfl⟩

theorem scalar_cell {t : Ir.Ty} (hs : isScalarTy T t = true) (hw : scalarByteWidth T t = some (T.lay t).size) (v : Ir.Val) {j : Nat}
    (hj : j < (T.lay t).size) : ∃ b, (T.store t v)[j]? = some (some b) := by
  have h8 := width_cases hw
  unfold isScalarTy at hs
  unfold Ir.Types.store Ir.Types.depth Ir.Types.encode
  dsimp only
  refine fit_cell ?_ hj
  cases hk : T.key t <;> simp only [hk] at hs ⊢ <;> try cases hs
  · rw [ite_eq_left (by rfl)]; exact byte_cell hj
  · rw [ite_eq_left (by rfl)]; exact byte_cell hj
  · rw [ite_eq_left (by rfl)]; exact byte_cell hj
  · rename_i b u
    have hu : T.wide u = false := by simpa using hs
    rw [hu, ite_eq_right (by decide)]
    exact byte_cell (by omega)
  · rename_i b u
    have hu : T.wide u = false := by simpa using hs
    rw [hu, ite_eq_right (by decide)]
    exact byte_cell (by omega)

theorem scalar_low {t : Ir.Ty} (hs : isScalarTy T t = true) (hw : scalarByteWidth T t = some (T.lay t).size) {v : Ir.Val} {w : BitVec 64}
    (hv : T.ok t v) (hi : Image (T.store t v) [w]) : w.setWidth (8 * (T.lay t).size) = v.word.setWidth (8 * (T.lay t).size) := by
  have h8 := width_cases hw
  refine bytes_low fun j hj => ?_
  obtain ⟨b, hb⟩ := scalar_cell hs hw v hj
  have h1 := (image_iff.mp hi).2 j b hb w (by rw [Nat.div_eq_of_lt (by omega)]; rfl)
  have h2 := (image_iff.mp (image_word hs hw hv)).2 j b hb v.word (by rw [Nat.div_eq_of_lt (by omega)]; rfl)
  rw [Nat.mod_eq_of_lt (by omega)] at h1 h2
  exact h1.trans h2.symm

theorem wrap_rep {t : Ir.IT} {a b : Int} (h : t.rep a = t.rep b) : t.wrap a = t.wrap b := by
  unfold Ir.IT.wrap
  rw [h]

theorem wrap_back {s : Bool} {n : Nat} (h0 : 0 < n) (hn : n ≤ 64) {z : Int} {w : BitVec 64} (hz : (Ir.IT.mk s n).fits z = true)
    (h : w.setWidth n = (BitVec.ofInt 64 z).setWidth n) : (Ir.IT.mk s n).wrap (w.toNat : Int) = z := by
  have h1 : (Ir.IT.mk s n).rep (w.toNat : Int) = (Ir.IT.mk s n).rep z := by
    rw [← A64Leaf.it_rep_mod_bv s n hn, ← A64Leaf.it_rep_mod_bv s n hn]
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth] at this
    rw [BitVec.ofInt_natCast]
    simpa using this
  rw [wrap_rep h1]
  exact A64Leaf.it_wrap_eq_of_fits h0 hz

theorem byte_num {K : Ir.Ty} (h : Leaf.Agg.isByte T K = true) : isNum T 1 K = true := by
  unfold Leaf.Agg.isByte at h
  exact h

section Field

variable {F : Ir.Fixed} {B : Ir.Tables} {K : Tools}

theorem kit_byte (hK : K.Ok B.types) : Leaf.Agg.isByte B.types K.kit.byte = true := by
  have h := hK.kit
  unfold Leaf.Agg.Kit.ok at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1

theorem step_flag (hK : K.Ok B.types) {t : Ir.Ty} {r : Ir.Vid} {a : Ir.Opnd} {y : BitVec 64} {e : Ir.Env} {m : Ir.Mem}
    (hk : B.types.key t = .bool) (ha : ev B.types e a = some (.int ((y.setWidth (8 * 1)).toNat : Nat))) {b : Bool}
    (hb : y.setWidth (8 * 1) = (Ir.Val.bool b).word.setWidth (8 * 1)) :
    Does F B [inst (some r) (.total .ne) (some t) [a, .int 0 none] [some K.kit.byte, some K.kit.byte]] e m
      (e.set (some r) (some (.bool b))) m := by
  refine Leaf.Agg.do_ne hk (Leaf.Agg.byte_key (kit_byte hK)).1 ha (y := .int 0) rfl ?_
  rw [hb]
  cases b <;> exact .nil

theorem emits_one (hK : K.Ok B.types) {nm : Nat → Ir.Vid} (hi : ∀ i j, nm i = nm j → i = j) {m : Ir.Mem} {N : Nat} {e : Ir.Env}
    {k : Nat} {o : Ir.Opnd} {w : BitVec 64} (ho : Far nm N o) (hw : ev B.types e o = some (.int (w.toNat : Int))) {js : List Ir.Inst}
    {x : Ir.Opnd} {n : Nat} (h : emit K nm (.shr (.word o) k) 0 = some (js, x, n)) (hN : n ≤ N) :
    ∃ e1, Does F B js e m e1 m ∧ ev B.types e1 x = some (.int ((w >>> (8 * k)).toNat : Int)) := by
  obtain ⟨e1, d, _, _, _, v⟩ := emit_ok (F := F) (m := m) hK hi h hN (e0 := e) (e := e) (fun p hp => by
    simp only [Calc.opnds, List.mem_singleton] at hp; subst hp; exact ⟨ho, by rw [hw]; rfl⟩) (fun _ _ => rfl)
  refine ⟨e1, d, v.trans ?_⟩
  have : wordOf B.types e o = w := by unfold wordOf; rw [hw]; exact int_word _ _ rfl
  simp only [Calc.val, this]

theorem scalar_field (hK : K.Ok B.types) {r c : Ir.Vid} {u : Ir.Ty} (hs : isScalarTy B.types u = true)
    (hw : scalarByteWidth B.types u = some (B.types.lay u).size) {v : Ir.Val} (hv : B.types.ok u v) {x : Ir.Opnd} {w : BitVec 64} {e : Ir.Env}
    {m : Ir.Mem} (hx : ev B.types e x = some (.int (w.toNat : Int))) (hi : Image (B.types.store u v) [w]) :
    ∃ e1, Does F B (match B.types.key u with
        | .bool => [wrapTo c K.kit.byte x, inst (some r) (.total .ne) (some u) [.val c, .int 0 none] [some K.kit.byte, some K.kit.byte]]
        | .ref _ _ | .ptr _ _ => [castTo r u x]
        | _ => [wrapTo r u x]) e m e1 m ∧ ev B.types e1 (.val r) = some v := by
  have low := scalar_low hs hw hv hi
  have h8 := width_cases hw
  have hiw : (Ir.Val.int (w.toNat : Int)).word = w := int_word _ _ rfl
  unfold scalarByteWidth at hw
  have hs' := hs
  unfold isScalarTy at hs
  have hv' := hv
  unfold Ir.Types.ok Ir.Types.depth Ir.Types.has at hv
  cases hk : B.types.key u <;> simp only [hk] at hs hw hv ⊢ <;> try cases hs
  · rename_i s bw
    cases v <;> simp only at hv <;> try cases hv
    rename_i z
    refine ⟨_, step_wrap (by rw [hk]; rfl) hx, ?_⟩
    rw [Leaf.Agg.ev_set]
    unfold Ir.Cast.run
    dsimp only
    rw [hk]
    change some (Ir.Val.int ((Ir.IT.mk s bw.bits).wrap (w.toNat : Int))) = _
    have hz : 8 * (B.types.lay u).size = bw.bits := by have := Option.some.inj hw; cases bw <;> simp only [Ir.IntW.bits] at this ⊢ <;> omega
    rw [hz] at low
    rw [wrap_back (by cases bw <;> decide) (by cases bw <;> decide) hv low]
  · cases v <;> simp only at hv <;> try cases hv
    rename_i b
    have hz : (B.types.lay u).size = 1 := (Option.some.inj hw).symm
    rw [hz] at low
    have d1 := step_wrap (F := F) (r := c) (m := m) (t := K.kit.byte) (by rw [(Leaf.Agg.byte_key (kit_byte hK)).1]; rfl) hx
    rw [wrap_low (byte_num (kit_byte hK)), hiw] at d1
    refine ⟨_, Does.append (is := [_]) (js := [_]) d1 (step_flag hK hk Leaf.Agg.ev_set low), Leaf.Agg.ev_set⟩
  · cases v <;> simp only at hv <;> try cases hv
    rename_i z
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    refine ⟨_, step_wrap (by rw [hk]; rfl) hx, ?_⟩
    rw [Leaf.Agg.ev_set]
    unfold Ir.Cast.run
    dsimp only
    rw [hk]
    change some (Ir.Val.int ((Ir.IT.mk false 32).wrap (w.toNat : Int))) = _
    have hz : 8 * (B.types.lay u).size = 32 := by have := Option.some.inj hw; omega
    rw [hz] at low
    rw [wrap_back (z := z) (by decide) (by decide) (by rw [Ir.Wf.IT.fits_iff]; simp [Ir.IT.lo, Ir.IT.hi]; omega) low]
  · rename_i b q
    have hq : B.types.wide q = false := by simpa using hs
    rw [hs] at hw
    have hz : (B.types.lay u).size = 8 := (Option.some.inj ((ite_eq_left (by rfl)).symm.trans hw)).symm
    cases v <;> simp only at hv <;> first | cases hv | (rw [hq] at hv; cases hv) | skip
    rename_i a
    refine ⟨_, Leaf.Agg.do_cast (by rw [hk]; rfl) hx .nil, ?_⟩
    rw [Leaf.Agg.ev_set, Leaf.Agg.cast_thin (.inl hk) hq, hiw]
    rw [hz] at low
    have : w = (Ir.Val.addr a).word := by simpa using low
    rw [this]
    rfl
  · rename_i b q
    have hq : B.types.wide q = false := by simpa using hs
    rw [hs] at hw
    have hz : (B.types.lay u).size = 8 := (Option.some.inj ((ite_eq_left (by rfl)).symm.trans hw)).symm
    cases v <;> simp only at hv <;> first | cases hv | (rw [hq] at hv; cases hv) | skip
    rename_i a
    refine ⟨_, Leaf.Agg.do_cast (by rw [hk]; rfl) hx .nil, ?_⟩
    rw [Leaf.Agg.ev_set, Leaf.Agg.cast_thin (.inr hk) hq, hiw]
    rw [hz] at low
    have : w = (Ir.Val.addr a).word := by simpa using low
    rw [this]
    rfl

theorem has_scalar {e : Ir.Env} {t : Ir.Ty} {o : Ir.Opnd} {v : Ir.Val} (hs : isScalarTy T t = true) (hv : T.ok t v)
    (h : ev T e o = some v) : Has T e (t, [o]) v :=
  ⟨hv, fun _ => ⟨o, rfl, h⟩, fun h1 => by rw [show isScalarTy T (t, [o]).1 = isScalarTy T t from rfl, hs] at h1; cases h1⟩

theorem has_words {e : Ir.Env} {t : Ir.Ty} {os : List Ir.Opnd} {v : Ir.Val} {ws : List (BitVec 64)} (hs : isScalarTy T t = false)
    (hv : T.ok t v) (h : os.map (ev T e) = ints ws) (hi : Image (T.store t v) ws) : Has T e (t, os) v :=
  ⟨hv, fun h1 => (by rw [show isScalarTy T (t, os).1 = isScalarTy T t from rfl, hs] at h1; cases h1), fun _ => ⟨ws, h, hi⟩⟩

theorem across_opnds {os : List Ir.Opnd} {k a : Nat} {c : Calc} (h : across os k a = some c) : ∀ o ∈ c.opnds, o ∈ os := by
  intro o ho
  unfold across at h
  split at h
  · cases h
  · rename_i w hw
    split at h
    · cases h
      simp only [Calc.opnds, List.mem_singleton] at ho
      subst ho
      exact List.mem_of_getElem? hw
    · rename_i w' hw'
      cases h
      simp only [Calc.opnds, List.mem_append, List.mem_singleton] at ho
      rcases ho with rfl | rfl
      · exact List.mem_of_getElem? hw
      · exact List.mem_of_getElem? hw'

theorem across_byte {e : Ir.Env} {os : List Ir.Opnd} {ws : List (BitVec 64)} (hev : os.map (ev T e) = ints ws) {q j : Nat} {c : Calc}
    {b : UInt8} (hk : 0 < q % 8) (hk8 : q % 8 < 8) (hj : q + j < 8 * os.length)
    (h : across os (q % 8) (q / 8 + j / 8) = some c) (hb : ByteIn ws (q + j) b) : byteAt (c.val (wordOf T e)) (j % 8) = BitVec.ofNat 8 b.toNat := by
  unfold across at h
  split at h
  · cases h
  · rename_i w hw
    obtain ⟨y, y1, _, y3⟩ := ints_at hev hw
    have low : byteAt (wordOf T e w >>> (8 * (q % 8))) (j % 8) = byteAt y (q % 8 + j % 8) := by rw [y3]; exact byteAt_shr
    by_cases hc : q % 8 + j % 8 < 8
    · have h1 : byteAt y (q % 8 + j % 8) = BitVec.ofNat 8 b.toNat := by
        have := hb y (by rw [show (q + j) / 8 = q / 8 + j / 8 by omega]; exact y1)
        rwa [show (q + j) % 8 = q % 8 + j % 8 by omega] at this
      split at h
      · cases h; exact low.trans h1
      · cases h; exact (byteAt_cat_low (by omega)).trans (low.trans h1)
    · split at h
      · rename_i hn
        have := List.getElem?_eq_none_iff.mp hn
        omega
      · rename_i w' hw'
        cases h
        obtain ⟨z, z1, _, z3⟩ := ints_at hev hw'
        refine (byteAt_cat_high (by omega) (by omega) ?_).trans ?_
        · refine byte_ext fun i hi => ?_
          rw [show byteAt ((Calc.shr (.word w) (q % 8)).val (wordOf T e)) (j % 8) = _ from low, byteAt_bit, BitVec.getLsbD_of_ge _ _ (by omega)]
          simp
        · have := hb z (by rw [show (q + j) / 8 = q / 8 + j / 8 + 1 by omega]; exact z1)
          rw [show (q + j) % 8 = j % 8 - (8 - q % 8) by omega] at this
          exact (congrArg (fun v => byteAt v _) z3).trans this

theorem field_ok (hK : K.Ok B.types) {nm : Nat → Ir.Vid} (hi : ∀ i j, nm i = nm j → i = j) {m : Ir.Mem} {N : Nat} {r : Ir.Vid}
    {u : Ir.Ty} {q : Nat} {os : List Ir.Opnd} {ws : List (BitVec 64)} {e : Ir.Env} (hos : ∀ o ∈ os, Far nm N o)
    (hev : os.map (ev B.types e) = ints ws) {v : Ir.Val} (hv : B.types.ok u v)
    (hf : ∀ (j : Nat) (b : UInt8), (B.types.store u v)[j]? = some (some b) → ByteIn ws (q + j) b) {js : List Ir.Inst} {xs : List Ir.Opnd} {n : Nat}
    (h : field B.types K nm r u q os = some (js, xs, n)) (hn : n ≤ N) :
    ∃ e1, Does F B js e m e1 m ∧ Has B.types e1 (u, xs) v := by
  have fill : Filled B.types.store [((u, q), v)] ws := by
    intro i t o x hx j b hj
    cases i with
    | zero => cases hx; exact hf j b hj
    | succ i => cases hx
  have hl := ints_len hev
  have hsl := Ir.store_length B.types u v
  unfold field at h
  dsimp only at h
  split at h
  · rename_i hs
    split at h
    · rename_i hc
      have h8 := width_cases hc.2
      split at h
      · cases h
      · rename_i w hw
        obtain ⟨y, y1, y2, _⟩ := ints_at hev hw
        have him := fill.word (i := 0) rfl (by rw [hsl]; omega) (by rw [hsl]; exact hc.1) y1
        split at h
        · cases h
        · rename_i is x k hx
          have hkn : k ≤ n := by
            revert h
            generalize B.types.key u = kk
            intro h
            cases kk <;> cases h <;> omega
          have key : ∃ e1, Does F B is e m e1 m ∧ ev B.types e1 x = some (.int ((y >>> (8 * (q % 8))).toNat : Int)) := by
            split at hx
            · rename_i h0
              cases hx
              rw [h0]
              exact ⟨e, .nil, by simpa using y2⟩
            · exact emits_one hK hi (hos w (List.mem_of_getElem? hw)) y2 hx (by omega)
          obtain ⟨e1, d1, v1⟩ := key
          obtain ⟨e2, d2, v2⟩ := scalar_field (F := F) (m := m) (r := r) (c := nm k) hK hs hc.2 hv v1 him
          have hj : js = is ++ (match B.types.key u with
              | .bool => [wrapTo (nm k) K.kit.byte x,
                  inst (some r) (.total .ne) (some u) [.val (nm k), .int 0 none] [some K.kit.byte, some K.kit.byte]]
              | .ref _ _ | .ptr _ _ => [castTo r u x]
              | _ => [wrapTo r u x]) ∧ xs = [.val r] := by
            revert h
            generalize B.types.key u = kk
            intro h
            cases kk <;> cases h <;> exact ⟨rfl, rfl⟩
          obtain ⟨rfl, rfl⟩ := hj
          exact ⟨e2, Does.append d1 d2, has_scalar hs hv v2⟩
    · cases h
  · rename_i hs
    have hs : isScalarTy B.types u = false := by simpa using hs
    split at h
    · cases h
    · rename_i h0
      split at h
      · rename_i hq
        split at h
        · rename_i hsz
          cases h
          refine ⟨e, .nil, has_words hs hv ?_ (by
            have := fill.part (i := 0) rfl hq (by rw [hsl, ← hl]; exact hsz)
            rwa [hsl] at this)⟩
          rw [List.map_take, List.map_drop, hev]
          simp [ints, List.map_take, List.map_drop]
        · cases h
      · split at h
        · rename_i hq
          split at h
          · cases h
          · rename_i w hw
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨⟨is, x, k⟩, hx, he⟩ := h
            cases he
            obtain ⟨y, y1, y2, _⟩ := ints_at hev hw
            obtain ⟨e1, d1, v1⟩ := emits_one (F := F) (m := m) hK hi (hos w (List.mem_of_getElem? hw)) y2 hx hn
            exact ⟨e1, d1, has_words hs hv (ws := [_]) (by rw [List.map_cons, v1]; rfl)
              (fill.word (i := 0) rfl (by rw [hsl]; omega) (by rw [hsl]; exact hq) y1)⟩
        · split at h
          · rename_i hq0 _ hsz
            split at h
            · cases h
            · rename_i cs hc
              have hlen := allOf_len hc
              rw [List.length_range] at hlen
              have at' : ∀ i c, cs[i]? = some c → across os (q % 8) (q / 8 + i) = some c := fun i c hi => by
                have h1 := (List.getElem?_eq_some_iff.mp hi).1
                obtain ⟨c', h2, h3⟩ := Leaf.Agg.all_at hc i i (by rw [List.getElem?_range (by omega)])
                cases hi.symm.trans h2
                exact h3
              have some_ev : ∀ o ∈ os, (ev B.types e o).isSome = true := fun o ho => by
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
                obtain ⟨y, _, y2, _⟩ := ints_at hev (List.getElem?_eq_getElem hi)
                rw [y2]; rfl
              obtain ⟨e1, d, _, vv⟩ := emits_ok (F := F) (m := m) hK hi h hn (e0 := e) (e := e) (fun c hcm o hoc => by
                obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcm
                have h1 := across_opnds (at' i _ (List.getElem?_eq_getElem hi)) o hoc
                exact ⟨hos o h1, some_ev o h1⟩) (fun _ _ => rfl)
              refine ⟨e1, d, has_words hs hv vv (image_iff.mpr ⟨by rw [hsl, List.length_map]; omega, fun j b hj w hw => ?_⟩)⟩
              have hjs := (List.getElem?_eq_some_iff.mp hj).1
              rw [hsl] at hjs
              rw [List.getElem?_map] at hw
              cases hcj : cs[j / 8]? with
              | none => rw [hcj] at hw; cases hw
              | some c =>
                rw [hcj] at hw
                cases hw
                exact across_byte hev (by omega) (by omega) (by omega) (at' _ _ hcj) (hf j b hj)
          · cases h

theorem build_ok (hK : K.Ok B.types) {nm : Nat → Ir.Vid} (hi : ∀ i j, nm i = nm j → i = j) {m : Ir.Mem} {N n : Nat} {ps : List Piece}
    {e : Ir.Env} (ho : ∀ p ∈ ps, Far nm N p.2.2 ∧ (ev B.types e p.2.2).isSome = true) {js : List Ir.Inst} {os : List Ir.Opnd} {n1 : Nat}
    (h : build K nm n ps = some (js, os, n1)) (hn : n1 ≤ N) : ∃ e1 ws, Does F B js e m e1 m ∧ os.map (ev B.types e1) = ints ws ∧
      ws.length = n ∧ ∀ p ∈ ps, ∀ d, d < p.2.1 → ∀ b : UInt8, byteAt (wordOf B.types e p.2.2) d = BitVec.ofNat 8 b.toNat →
        ByteIn ws (p.1 + d) b := by
  unfold build at h
  split at h
  · rename_i ha
    split at h
    · cases h
    · rename_i cs hc
      obtain ⟨e1, d, _, v⟩ := emits_ok (F := F) (m := m) hK hi h hn (e0 := e) (e := e) (fun c hcm o hoc => by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hcm
        have hlen := allOf_len hc
        rw [List.length_range] at hlen
        obtain ⟨c', h1, h2⟩ := Leaf.Agg.all_at hc k k (by rw [List.getElem?_range (by omega)])
        rw [List.getElem?_eq_getElem hk] at h1
        cases h1
        obtain ⟨p, hp, rfl⟩ := part_opnds h2 o hoc
        exact ho p hp) (fun _ _ => rfl)
      refine ⟨e1, _, d, v, by rw [List.length_map, allOf_len hc, List.length_range], fun p hp d hd b hb => build_fill ha _ hc hp hd hb⟩
  · cases h

theorem selects_ok {nm : Nat → Ir.Vid} (hi : ∀ i j, nm i = nm j → i = j) {m : Ir.Mem} {N : Nat} {c : Ir.Opnd} {z : Ir.Val} {e0 : Ir.Env}
    (hc : ev B.types e0 c = some z) (hcf : Far nm N c) : ∀ {as bs : List Ir.Opnd} {wa wb : List (BitVec 64)} {n n1 : Nat} {js : List Ir.Inst}
      {xs : List Ir.Opnd} {e : Ir.Env}, selects K nm c as bs n = some (js, xs, n1) → n1 ≤ N → (∀ o ∈ as, Far nm N o) → (∀ o ∈ bs, Far nm N o) →
        (∀ o, Far nm N o → ev B.types e o = ev B.types e0 o) → as.map (ev B.types e0) = ints wa → bs.map (ev B.types e0) = ints wb →
        ∃ e1, Does F B js e m e1 m ∧ Keeps nm n n1 e e1 ∧ n ≤ n1 ∧ xs.map (ev B.types e1) = ints (if z.isTrue then wa else wb)
  | [], [], wa, wb, n, n1, _, _, e, h, _, _, _, _, h1, h2 => by
    cases h
    have h1 : wa = [] := by simpa [ints] using h1.symm
    have h2 : wb = [] := by simpa [ints] using h2.symm
    subst h1 h2
    exact ⟨e, .nil, .refl, Nat.le_refl _, by split <;> rfl⟩
  | [], _ :: _, _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by cases h
  | _ :: _, [], _, _, _, _, _, _, _, h, _, _, _, _, _, _ => by cases h
  | a :: as, b :: bs, [], _, _, _, _, _, _, _, _, _, _, _, h1, _ => by cases h1
  | a :: as, b :: bs, _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, h2 => by cases h2
  | a :: as, b :: bs, x :: wa, y :: wb, n, n1, _, _, e, h, hN, ha, hb, he, h1, h2 => by
    unfold selects at h
    split at h
    · rename_i js xs n2 h3
      cases h
      simp only [List.map_cons, ints, List.cons.injEq] at h1 h2
      have d1 : Does F B [inst (some (nm n)) .select (some K.kit.len) [c, a, b] []] e m
          (e.set (some (nm n)) (some (.int ((if z.isTrue then x else y).toNat : Int)))) m := by
        refine Leaf.Agg.do_select ((he c hcf).trans hc) ((he a (ha a (by simp))).trans h1.1) ((he b (hb b (by simp))).trans h2.1) ?_
        cases z.isTrue <;> exact .nil
      have hle : n + 1 ≤ n1 := by
        clear d1 he h1 h2
        revert h3
        exact fun h3 => selects_mono h3
      obtain ⟨e1, d2, k2, l2, v2⟩ := selects_ok hi hc hcf h3 hN (fun o ho => ha o (by simp [ho])) (fun o ho => hb o (by simp [ho]))
        (e := e.set (some (nm n)) (some (.int ((if z.isTrue then x else y).toNat : Int))))
        (fun o ho => (Keeps.set.ev fun v hv k _ hk => ho v hv k (by omega)).trans (he o ho)) h1.2 h2.2
      refine ⟨e1, Does.append (is := [_]) d1 d2, Keeps.set.trans k2 (by omega) l2, by omega, ?_⟩
      rw [List.map_cons, v2, (k2.ev fun v hv k hk _ hx => by cases hv; have := hi _ _ hx; omega).trans Leaf.Agg.ev_set]
      cases z.isTrue <;> rfl
    · cases h
where
  selects_mono : ∀ {as bs : List Ir.Opnd} {n n1 : Nat} {js : List Ir.Inst} {xs : List Ir.Opnd},
      selects K nm c as bs n = some (js, xs, n1) → n ≤ n1
    | [], [], _, _, _, _, h => by cases h; exact Nat.le_refl _
    | [], _ :: _, _, _, _, _, h => by cases h
    | _ :: _, [], _, _, _, _, h => by cases h
    | _ :: _, _ :: _, _, _, _, _, h => by
      unfold selects at h
      split at h
      · rename_i h1; cases h; have := selects_mono h1; omega
      · cases h

theorem guard_ok (hK : K.Ok B.types) {nm : Nat → Ir.Vid} {m : Ir.Mem} {w : Ir.Opnd} {v k : Nat} {g : List Ir.Inst} {e : Ir.Env}
    {W : BitVec 64} (h : guard K nm w v = some g) (hw : ev B.types e w = some (.int (W.toNat : Int))) (hk : k < 2 ^ 32)
    (ht : W.setWidth 32 = BitVec.ofNat 32 k) :
    (k = v → ∃ e1, Does F B g e m e1 m ∧ Keeps nm 0 4 e e1) ∧
      (k ≠ v → ∃ e1 g3 j, g = g3 ++ [j] ∧ Does F B g3 e m e1 m ∧ j.op ≠ .slot ∧ LoadOk B j e1 m ∧ j.site = none ∧
        ∀ fill, Ir.act F B m fill j.op j.ty j.tys (j.args.map (Ir.opnd F B e1)) = .trap .divByZero) := by
  unfold guard at h
  split at h
  · cases h
  · rename_i u hu
    split at h
    · rename_i hv
      cases h
      have hnum := hK.num 4 u hu
      obtain ⟨b, kk, hb, _⟩ := num_key hnum
      have hiw : (Ir.Val.int (W.toNat : Int)).word = W := int_word _ _ rfl
      have d1 : Does F B _ e m _ m := step_low hK hu (r := nm 0) hw
      rw [hiw, show 8 * 4 = 32 from rfl, ht, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at d1
      have hsame : (Ir.Val.int (k : Int)).same (.int (v : Int)) = decide (k = v) := by
        unfold Ir.Val.same Ir.Val.toInt
        rw [Bool.eq_iff_iff]
        simp only [beq_iff_eq, decide_eq_true_eq]
        omega
      let e1 := e.set (some (nm 0)) (some (.int (k : Int)))
      have d2 : Does F B [inst (some (nm 1)) (.total .eq) (some K.flag) [.val (nm 0), .int v none] [some u, some u]] e1 m
          (e1.set (some (nm 1)) (some (.bool (decide (k = v))))) m := by
        refine .cons (fill := fun _ => 0) (v := some (.bool (decide (k = v)))) nofun ?_ ⟨nofun, nofun⟩ .nil
        change Ir.act F B m _ (.total .eq) (some K.flag) [some u, some u] [Ir.opnd F B e1 (.val (nm 0)), .int v] = _
        rw [ev_opnd (B := B) (Leaf.Agg.ev_set (T := B.types)) F]
        have hp : B.types.param (.total .eq) K.flag [B.types.key u, B.types.key u] = false := by
          unfold Ir.Types.param; rw [hK.flag, kk]; rfl
        unfold Ir.act
        refine (ite_eq_right (fun hx => by have := hp.symm.trans hx; cases this)).trans ?_
        change Ir.Act.val (some (.bool ((Ir.Val.int (k : Int)).same (.int (v : Int))))) m = _
        rw [hsame]
      let e2 := e1.set (some (nm 1)) (some (.bool (decide (k = v))))
      have d3 : Does F B _ e2 m _ m := step_len hK (r := nm 2) (Leaf.Agg.ev_set (T := B.types))
      let e3 := e2.set (some (nm 2)) (some (.int ((Ir.Val.bool (decide (k = v))).word.toNat : Int)))
      have dd : Does F B [wrapTo (nm 0) u w, inst (some (nm 1)) (.total .eq) (some K.flag) [.val (nm 0), .int v none] [some u, some u],
          castTo (nm 2) K.kit.len (.val (nm 1))] e m e3 m :=
        Does.append (is := [_]) d1 (Does.append (is := [_]) d2 d3)
      have hlk := (Leaf.Agg.len_key (kit_len hK)).1
      have hp : B.types.param (.arith .div) K.kit.len [B.types.key K.kit.len, B.types.key K.kit.len] = false := by
        unfold Ir.Types.param; rw [hlk]; rfl
      have act4 : ∀ fill, Ir.act F B m fill (.arith .div) (some K.kit.len) [some K.kit.len, some K.kit.len]
          ([Ir.Opnd.int 1 none, .val (nm 2)].map (Ir.opnd F B e3)) =
          match Ir.Arith.run ⟨false, 64⟩ .div 1 ((Ir.Val.bool (decide (k = v))).word.toNat : Int) with
          | .ok z => .val (some (.int z)) m
          | .trap k => .trap k := by
        intro fill
        change Ir.act F B m fill (.arith .div) (some K.kit.len) [some K.kit.len, some K.kit.len] [.int 1, Ir.opnd F B e3 (.val (nm 2))] = _
        rw [ev_opnd (B := B) (Leaf.Agg.ev_set (T := B.types)) F]
        unfold Ir.act
        refine (ite_eq_right (fun hx => by have := hp.symm.trans hx; cases this)).trans ?_
        dsimp only [Option.getD_some]
        rw [hlk]
        rfl
      constructor
      · intro he
        rw [decide_eq_true he] at act4
        refine ⟨_, Does.append (is := [_, _, _]) dd (.cons (fill := fun _ => 0) (v := some (.int 1)) nofun (act4 _) ⟨nofun, nofun⟩ .nil), ?_⟩
        exact (Keeps.set (nm := nm) (n := 0)).trans ((Keeps.set (nm := nm) (n := 1)).trans ((Keeps.set (nm := nm) (n := 2)).trans
          (Keeps.set (nm := nm) (n := 3)) (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)
      · intro he
        rw [decide_eq_false he] at act4
        exact ⟨e3, _, _, rfl, dd, nofun, ⟨nofun, nofun⟩, rfl, act4⟩
    · cases h

end Field

end Leaf.Lower

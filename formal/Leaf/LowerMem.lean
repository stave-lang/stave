import Leaf.LowerWords

set_option autoImplicit false

namespace Leaf.Lower

open A64Leaf (isScalarTy scalarByteWidth ValRep)
open Leaf (Image bytes_length bytes_get)
open Leaf.Agg (Kit ev ev_opnd Does LoadOk castTo inst)
open Ir.Wf (Sane solid rankAt inner)

theorem reach_part {m : Ir.Mem} (hf : Leaf.Agg.Fits m) {a : Ir.Word} {n o k : Nat} {w : Bool} (h : m.reach a n w = none) (hk : 0 < k)
    (ho : o + k ≤ n) : m.reach (a + BitVec.ofNat 64 o) k w = none := by
  unfold Ir.Mem.reach at h ⊢
  rw [ite_eq_right (by omega)] at h ⊢
  have hany : (m.live.any fun q => q.has a n && (!w || q.kind != .text)) = true := by
    cases hx : (m.live.any fun q => q.has a n && (!w || q.kind != .text)) with
    | true => rfl
    | false => rw [hx, ite_eq_right (by decide)] at h; split at h <;> cases h
  obtain ⟨q, hq, hb⟩ := List.any_eq_true.mp hany
  have hz := hf q hq
  refine ite_eq_left (List.any_eq_true.mpr ⟨q, hq, ?_⟩)
  unfold Ir.Region.has at hb ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat] at hb ⊢
  refine ⟨?_, hb.2⟩
  omega

section Mem

variable {F : Ir.Fixed} {B : Ir.Tables} {K : Tools}

theorem step_next (hK : K.Ok B.types) {r : Ir.Vid} {a : Ir.Opnd} {x : Ir.Val} {o : Nat} {e : Ir.Env} {m : Ir.Mem}
    (ha : ev B.types e a = some x) :
    Does F B [nextBy r K.kit.ptr a o] e m (e.set (some r) (some (.addr (x.word + BitVec.ofNat 64 o)))) m := by
  obtain ⟨_, _, _, _, h, _⟩ := Leaf.Agg.ptr_key (kit_ptr hK)
  exact Leaf.Agg.do_elem h ha .nil

theorem step_ptr (hK : K.Ok B.types) {r : Ir.Vid} {a : Ir.Opnd} {x : Ir.Val} {e : Ir.Env} {m : Ir.Mem} (ha : ev B.types e a = some x) :
    Does F B [castTo r K.kit.ptr a] e m (e.set (some r) (some (.addr x.word))) m := by
  obtain ⟨_, _, h1, h2, _⟩ := Leaf.Agg.ptr_key (kit_ptr hK)
  refine Leaf.Agg.do_cast (by rw [h1]; rfl) ha ?_
  rw [Leaf.Agg.cast_thin (.inr h1) h2]
  exact .nil

theorem load_num {T : Ir.Types} {s : Nat} {u : Ir.Ty} (h : isNum T s u = true) (w : Ir.Raw) : T.load u w = .int (w.nat 0 s : Nat) := by
  obtain ⟨b, hk, hb, h0, h8, hc, _⟩ := num_key h
  unfold Ir.Types.load Ir.Types.depth Ir.Types.decode
  rw [hk]
  dsimp only
  have hs : b.bits / 8 = s := by omega
  rw [hs]
  have hn := Ir.Wf.raw_nat_lt w 0 s
  have hp : 256 ^ s = 2 ^ b.bits := by rw [hb, Nat.pow_mul]
  unfold Ir.IT.wrap
  rw [ite_eq_right (by rintro ⟨h, _⟩; cases h)]
  unfold Ir.IT.rep
  dsimp only
  rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt (by rw [← hp]; exact hn)]

theorem nat_byte (w : Ir.Raw) {s j : Nat} (h : j < s) (h8 : s ≤ 8) :
    byteAt (Ir.Val.int (w.nat 0 s : Nat)).word j = BitVec.ofNat 8 (w j).toNat := by
  have h1 := raw_get w 0 s h
  rw [Nat.zero_add] at h1
  rw [← h1]
  have hn := Ir.Wf.raw_nat_lt w 0 s
  have hp : (256 : Nat) ^ s ≤ 2 ^ 64 := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have := Leaf.byte_of_word (BitVec.ofNat 64 (w.nat 0 s)) j
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
  rw [← this]
  unfold byteAt
  rw [int_word _ (BitVec.ofNat 64 (w.nat 0 s)) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])]

theorem step_load {s : Nat} {u : Ir.Ty} (hu : isNum B.types s u = true) {r : Ir.Vid} {a : Ir.Opnd} {x : Ir.Val}
    {tys : List (Option Ir.Ty)} {e : Ir.Env} {m : Ir.Mem} (ha : ev B.types e a = some x) (hr : m.reach x.word s false = none)
    (hd : ∀ j, j < s → (m.byte (x.word + BitVec.ofNat 64 j)).isSome = true) :
    ∃ z : Nat, Does F B [inst (some r) .load (some u) [a] tys] e m (e.set (some r) (some (.int (z : Int)))) m ∧
      ∀ j, j < s → m.byte (x.word + BitVec.ofNat 64 j) = some (UInt8.ofNat (byteAt (Ir.Val.int (z : Int)).word j).toNat) := by
  have hz : (B.types.lay u).size = s := (num_key hu).choose_spec.2.2.2.2.2
  have h8 : s ≤ 8 := (num_key hu).choose_spec.2.2.2.1
  refine ⟨(m.raw x.word fun _ => 0).nat 0 s, ?_, fun j hj => ?_⟩
  · have := Leaf.Agg.do_load (F := F) (B := B) (t := u) (r := r) (tys := tys) (e' := e) (m := m) (fun _ => 0) ha (by rw [hz]; exact hr)
      (by rw [hz]; exact hd) .nil
    rwa [load_num hu] at this
  · rw [nat_byte _ hj h8]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hd j hj)
    unfold Ir.Mem.raw
    rw [hb]
    simp

theorem num_pos (hK : K.Ok B.types) {s : Nat} {u : Ir.Ty} (h : K.num s = some u) : 0 < s := (num_key (hK.num s u h)).choose_spec.2.2.1

theorem loads_mono {nm : Nat → Ir.Vid} {a : Ir.Opnd} {size : Nat} : ∀ {c o n n1 : Nat} {is : List Ir.Inst} {xs : List Ir.Opnd},
    loadAll K nm a size o c n = some (is, xs, n1) → n ≤ n1
  | 0, _, n, n1, _, _, h => by cases h; exact Nat.le_refl _
  | c + 1, o, n, n1, _, _, h => by
    unfold loadAll at h
    split at h
    · rename_i h1 h2
      cases h
      have := loads_mono h2
      omega
    · cases h

theorem loads_ok (hK : K.Ok B.types) {nm : Nat → Ir.Vid} (hi : ∀ i j, nm i = nm j → i = j) {m : Ir.Mem} (hf : Leaf.Agg.Fits m) {N : Nat}
    {e0 : Ir.Env} {a : Ir.Opnd} {x : Ir.Val} (ha : ev B.types e0 a = some x) (hfar : Far nm N a) {size : Nat}
    (hr : m.reach x.word size false = none) (hd : ∀ j, j < size → (m.byte (x.word + BitVec.ofNat 64 j)).isSome = true) :
    ∀ {c o n n1 : Nat} {is : List Ir.Inst} {xs : List Ir.Opnd} {e : Ir.Env}, loadAll K nm a size o c n = some (is, xs, n1) → n1 ≤ N →
      ev B.types e a = some x → ∃ e1 ws, Does F B is e m e1 m ∧ Keeps nm n n1 e e1 ∧ xs.map (ev B.types e1) = ints ws ∧ ws.length = c ∧
        ∀ i w, ws[i]? = some w → ∀ d, d < 8 → o + 8 * i + d < size →
          m.byte (x.word + BitVec.ofNat 64 (o + 8 * i + d)) = some (UInt8.ofNat (byteAt w d).toNat)
  | 0, o, n, n1, _, _, e, h, _, _ => by cases h; exact ⟨e, [], .nil, .refl, rfl, rfl, nofun⟩
  | c + 1, o, n, n1, _, _, e, h, hN, he => by
    unfold loadAll at h
    split at h
    · rename_i u js ys n2 h1 h2
      cases h
      have hm := loads_mono h2
      have hs := num_pos hK h1
      have d1 : Does F B _ e m _ m := step_ptr hK (r := nm n) he
      have d2 : Does F B _ _ m _ m := step_next hK (r := nm (n + 1)) (o := o) (Leaf.Agg.ev_set (T := B.types) (e := e) (r := nm n) (x := .addr x.word))
      obtain ⟨z, d3, h3⟩ := step_load (F := F) (hK.num _ u h1) (r := nm (n + 2)) (tys := [some K.kit.ptr]) (m := m)
        (Leaf.Agg.ev_set (T := B.types) (e := e.set (some (nm n)) (some (.addr x.word))) (r := nm (n + 1))
          (x := .addr (x.word + BitVec.ofNat 64 o)))
        (reach_part hf hr hs (by omega)) (fun j hj => by
          have := hd (o + j) (by omega)
          rw [BitVec.ofNat_add, ← BitVec.add_assoc] at this
          exact this)
      have d4 : Does F B _ _ m _ m := step_len hK (r := nm (n + 3)) (Leaf.Agg.ev_set (T := B.types)
        (e := (e.set (some (nm n)) (some (.addr x.word))).set (some (nm (n + 1))) (some (.addr (x.word + BitVec.ofNat 64 o))))
        (r := nm (n + 2)) (x := .int (z : Int)))
      have k4 : Keeps nm n (n + 4) e _ := (Keeps.set (nm := nm) (n := n) (e := e) (x := .addr x.word)).trans
        ((Keeps.set (nm := nm) (n := n + 1) (x := .addr (x.word + BitVec.ofNat 64 o))).trans
          ((Keeps.set (nm := nm) (n := n + 2) (x := .int (z : Int))).trans
            (Keeps.set (nm := nm) (n := n + 3) (x := .int ((Ir.Val.int (z : Int)).word.toNat : Int))) (by omega) (by omega)) (by omega) (by omega))
        (by omega) (by omega)
      obtain ⟨e1, ws, d5, k5, h5, h6, h7⟩ := loads_ok hK hi hf ha hfar hr hd h2 hN
        ((k4.ev fun v hv k _ hk => hfar v hv k (by omega)).trans he)
      refine ⟨e1, (Ir.Val.int (z : Int)).word :: ws, Does.append (is := [_, _, _, _]) (Does.append (is := [_]) d1 (Does.append (is := [_]) d2
        (Does.append (is := [_]) d3 d4))) d5, k4.trans k5 (by omega) (by omega), ?_, by rw [List.length_cons, h6], ?_⟩
      · rw [List.map_cons, h5]
        refine congrArg (· :: _) ((k5.ev fun v hv k hk _ hx => ?_).trans Leaf.Agg.ev_set)
        cases hv
        have := hi _ _ hx
        omega
      · intro i w hw d hd8 hsz
        cases i with
        | zero =>
          cases hw
          have := h3 d (by omega)
          change m.byte (x.word + BitVec.ofNat 64 o + BitVec.ofNat 64 d) = _ at this
          rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this
          exact this
        | succ i =>
          have := h7 i w hw d hd8 (by omega)
          rw [show o + 8 * (i + 1) + d = o + 8 + 8 * i + d by omega]
          exact this
    · cases h

theorem stores_mono {nm : Nat → Ir.Vid} {a : Ir.Opnd} {size : Nat} : ∀ {xs : List Ir.Opnd} {o n n1 : Nat} {is : List Ir.Inst},
    storeAll K nm a size o xs n = some (is, n1) → n ≤ n1
  | [], _, n, n1, _, h => by cases h; exact Nat.le_refl _
  | x :: xs, o, n, n1, _, h => by
    unfold storeAll at h
    split at h
    · rename_i h1 h2 h3
      cases h
      have := stores_mono h3
      omega
    · cases h

theorem store_num {T : Ir.Types} {s : Nat} {u : Ir.Ty} (h : isNum T s u = true) (y : BitVec 64) :
    T.store u (.int ((y.setWidth (8 * s)).toNat : Nat)) = Ir.cells (Ir.bytes s (y.setWidth (8 * s)).toNat) := by
  obtain ⟨b, hk, hb, h0, h8, hc, hz⟩ := num_key h
  unfold Ir.Types.store Ir.Types.depth Ir.Types.encode
  dsimp only
  rw [hk]
  dsimp only
  rw [ite_eq_left (by rfl), hz]
  change Ir.fit s (Ir.cells (Ir.bytes s ((Ir.IT.mk false b.bits).rep ((y.setWidth (8 * s)).toNat : Int)))) = _
  have h1 : (Ir.IT.mk false b.bits).rep ((y.setWidth (8 * s)).toNat : Int) = (y.setWidth (8 * s)).toNat := by
    unfold Ir.IT.rep
    dsimp only
    rw [← Int.natCast_emod, Int.toNat_natCast, hb, Nat.mod_eq_of_lt (y.setWidth (8 * s)).isLt]
  rw [h1]
  unfold Ir.fit
  have hl : (Ir.cells (Ir.bytes s (y.setWidth (8 * s)).toNat)).length = s := by simp [Ir.cells, bytes_length]
  rw [hl, Nat.sub_self, List.replicate_zero, List.append_nil, List.take_of_length_le (by omega)]

theorem u8_back (b : UInt8) : UInt8.ofNat (BitVec.ofNat 8 b.toNat).toNat = b := by
  apply UInt8.toNat_inj.mp
  simp

theorem num_cell {s j : Nat} {y : BitVec 64} (h : j < s) (h8 : s ≤ 8) :
    (Ir.cells (Ir.bytes s (y.setWidth (8 * s)).toNat))[j]? = some (some (UInt8.ofNat (byteAt y j).toNat)) := by
  unfold Ir.cells
  rw [List.getElem?_map, bytes_get _ _ _ h, Option.map_some]
  have h1 := Leaf.byte_of_word ((y.setWidth (8 * s)).setWidth 64) j
  have h2 : ((y.setWidth (8 * s)).setWidth 64).toNat = (y.setWidth (8 * s)).toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
    exact Nat.lt_of_lt_of_le (y.setWidth (8 * s)).isLt (Nat.pow_le_pow_right (n := 2) (by omega) (show 8 * s ≤ 64 by omega))
  rw [h2] at h1
  have h3 : byteAt y j = BitVec.ofNat 8 (UInt8.ofNat ((y.setWidth (8 * s)).toNat / 256 ^ j)).toNat := by
    rw [← h1]
    exact (byteAt_low (w := y) h).symm
  rw [h3, u8_back]

theorem stores_ok (hK : K.Ok B.types) {nm : Nat → Ir.Vid} (hi : ∀ i j, nm i = nm j → i = j) {N : Nat} {e0 : Ir.Env} {a : Ir.Opnd}
    {A : BitVec 64} {size : Nat} (hsz : size < 2 ^ 64) :
    ∀ {xs : List Ir.Opnd} {ws : List (BitVec 64)} {o n n1 : Nat} {is : List Ir.Inst} {e : Ir.Env} {m : Ir.Mem},
      storeAll K nm a size o xs n = some (is, n1) → n1 ≤ N → (∀ y ∈ a :: xs, Far nm N y) →
      (∀ y, Far nm N y → ev B.types e y = ev B.types e0 y) → (∃ x, ev B.types e0 a = some x ∧ x.word = A) →
      xs.map (ev B.types e0) = ints ws → Leaf.Agg.Fits m → m.reach A size true = none →
      ∃ e1 m1, Does F B is e m e1 m1 ∧ Keeps nm n n1 e e1 ∧ m1.live = m.live ∧ m1.thread = m.thread ∧
        (∀ p : BitVec 64, (∀ j, o ≤ j → j < size → p ≠ A + BitVec.ofNat 64 j) → m1.byte p = m.byte p) ∧
        ∀ i w, ws[i]? = some w → ∀ d, d < 8 → o + 8 * i + d < size →
          m1.byte (A + BitVec.ofNat 64 (o + 8 * i + d)) = some (UInt8.ofNat (byteAt w d).toNat)
  | [], ws, o, n, n1, is, e, m, h, _, _, _, _, hw, _, _ => by
    cases h
    cases ws with
    | nil => exact ⟨e, m, .nil, .refl, rfl, rfl, fun _ _ => rfl, nofun⟩
    | cons => cases hw
  | y :: ys, [], o, n, n1, is, e, m, h, _, _, _, _, hw, _, _ => by cases hw
  | y :: ys, w :: ws, o, n, n1, is, e, m, h, hN, hfar, he, ⟨x, hx, hA⟩, hw, hf, hr => by
    unfold storeAll at h
    split at h
    · rename_i u q js n2 h1 h2 h3
      cases h
      have hmo := stores_mono h3
      have hs := num_pos hK h1
      have hnum := hK.num _ u h1
      obtain ⟨hq1, hq2⟩ := hK.place _ u q h1 h2
      simp only [List.map_cons, ints, List.cons.injEq] at hw
      obtain ⟨hw1, hw2⟩ := hw
      have hsize : min 8 (size - o) ≤ 8 := Nat.min_le_left _ _
      have ey : ev B.types e y = some (.int (w.toNat : Int)) := (he y (hfar y (by simp))).trans hw1
      have ea : ev B.types e a = some x := (he a (hfar a (by simp))).trans hx
      have d1 : Does F B _ e m _ m := step_ptr hK (r := nm n) ea
      have d2 : Does F B _ _ m _ m := step_next hK (r := nm (n + 1)) (o := o)
        (Leaf.Agg.ev_set (T := B.types) (e := e) (r := nm n) (x := .addr x.word))
      let e2 := (e.set (some (nm n)) (some (.addr x.word))).set (some (nm (n + 1))) (some (.addr (x.word + BitVec.ofNat 64 o)))
      have d3 : Does F B [castTo (nm (n + 2)) q (.val (nm (n + 1)))] e2 m (e2.set (some (nm (n + 2))) (some (.addr (x.word + BitVec.ofNat 64 o)))) m := by
        refine Leaf.Agg.do_cast (Leaf.Agg.cast_ptr hq1 (.int 0)).2 (Leaf.Agg.ev_set (T := B.types)) ?_
        rw [(Leaf.Agg.cast_ptr hq1 _).1]
        exact .nil
      let e3 := e2.set (some (nm (n + 2))) (some (.addr (x.word + BitVec.ofNat 64 o)))
      have k3 : Keeps nm n (n + 3) e e3 := (Keeps.set (nm := nm) (n := n) (e := e) (x := .addr x.word)).trans
        ((Keeps.set (nm := nm) (n := n + 1) (x := .addr (x.word + BitVec.ofNat 64 o))).trans
          (Keeps.set (nm := nm) (n := n + 2) (x := .addr (x.word + BitVec.ofNat 64 o))) (by omega) (by omega)) (by omega) (by omega)
      have e3y : ev B.types e3 y = some (.int (w.toNat : Int)) := (k3.ev fun v hv k _ hk => hfar y (by simp) v hv k (by omega)).trans ey
      have d4 : Does F B _ e3 m _ m := step_low hK h1 (r := nm (n + 3)) e3y
      let e4 := e3.set (some (nm (n + 3))) (some (.int (((Ir.Val.int (w.toNat : Int)).word.setWidth (8 * min 8 (size - o))).toNat : Nat)))
      have k4 : Keeps nm n (n + 4) e e4 := k3.trans (Keeps.set (nm := nm) (n := n + 3)) (by omega) (by omega)
      let m2 := m.write (A + BitVec.ofNat 64 o) (Ir.cells (Ir.bytes (min 8 (size - o)) (w.setWidth (8 * min 8 (size - o))).toNat))
      have hcl : (Ir.cells (Ir.bytes (min 8 (size - o)) (w.setWidth (8 * min 8 (size - o))).toNat)).length = min 8 (size - o) := by
        simp [Ir.cells, bytes_length]
      have d5 : Does F B [inst none .store none [.val (nm (n + 2)), .val (nm (n + 3))] [some q, some u]] e4 m e4 m2 := by
        obtain ⟨b, hk, hb, h0, h8, hc, hz⟩ := num_key hnum
        have hqk : (B.types.key q).opaque = false := (Leaf.Agg.cast_ptr hq1 (.int 0)).2
        refine Leaf.Agg.do_store hq2 (by unfold Ir.Types.param; rfl) (x := .addr (x.word + BitVec.ofNat 64 o))
          ((Leaf.Agg.ev_unset fun v hv hx => ?_).trans (Leaf.Agg.ev_set (T := B.types))) (Leaf.Agg.ev_set (T := B.types)) ?_ ?_
        · cases hv
          have := hi _ _ hx
          omega
        · rw [hz]
          change m.reach (x.word + BitVec.ofNat 64 o) _ true = none
          rw [hA]
          exact reach_part hf hr hs (by omega)
        · rw [int_word _ w rfl, store_num hnum]
          change Does F B [] e4 (m.write (x.word + BitVec.ofNat 64 o) _) e4 m2
          rw [hA]
          exact .nil
      have l2 : m2.live = m.live := A64Leaf.mem_live_write ..
      obtain ⟨e1, m1, d6, k6, l6, t6, o6, b6⟩ := stores_ok hK hi hsz h3 hN (fun z hz => hfar z (by
          rcases List.mem_cons.mp hz with rfl | hz
          · simp
          · simp [hz]))
        (e := e4) (m := m2) (fun z hz => (k4.ev fun v hv k _ hk => hz v hv k (by omega)).trans (he z hz)) ⟨x, hx, hA⟩ hw2
        (by unfold Leaf.Agg.Fits; rw [l2]; exact hf) (by unfold Ir.Mem.reach; rw [l2]; exact hr)
      refine ⟨e1, m1, Does.append (is := [_, _, _, _, _]) (Does.append (is := [_]) d1 (Does.append (is := [_]) d2
        (Does.append (is := [_]) d3 (Does.append (is := [_]) d4 d5)))) d6, k4.trans k6 (by omega) hmo, l6.trans l2,
        t6.trans (Leaf.Agg.write_thread ..), fun p hp => ?_, fun i v hv d hd hlt => ?_⟩
      · rw [o6 p fun j h1 h2 => hp j (by omega) h2]
        refine A64Leaf.mem_byte_write_other _ _ _ _ fun j hj => ?_
        rw [hcl] at hj
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hp _ (by omega) (by omega)
      · cases i with
        | zero =>
          cases hv
          rw [o6 _ fun j h1 h2 h4 => by
            have := congrArg BitVec.toNat h4
            simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
            have := A.isLt
            omega]
          have hj : d < min 8 (size - o) := by omega
          have := A64Leaf.mem_byte_write_at m (A + BitVec.ofNat 64 o)
            (Ir.cells (Ir.bytes (min 8 (size - o)) (w.setWidth (8 * min 8 (size - o))).toNat)) d (by rw [hcl]; exact hj) (by rw [hcl]; omega)
          rw [show o + 8 * 0 + d = o + d by omega, BitVec.ofNat_add, ← BitVec.add_assoc]
          refine this.trans ?_
          have h7 := num_cell (y := w) hj hsize
          rw [List.getElem?_eq_getElem (by rw [hcl]; exact hj)] at h7
          exact Option.some.inj h7
        | succ i =>
          have := b6 i v hv d hd (by omega)
          rw [show o + 8 * (i + 1) + d = o + 8 + 8 * i + d by omega]
          exact this
    · cases h

end Mem

end Leaf.Lower

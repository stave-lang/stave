import WasmLeaf.CallWalk

set_option autoImplicit false

namespace WasmLeaf.Path

open Wasm (LoadOp Memory Value ValTy)
open Ir (World Mem Val FnId Ty Types Region Vid Dest IT)

theorem reach_ok {m : Mem} {a : Ir.Word} {n : Nat} {w : Bool} (h : m.reach a n w = none) (hn : 0 < n) :
    ∃ r ∈ m.live, r.has a n = true := by
  unfold Ir.Mem.reach at h
  rw [ite_eq_right (Nat.ne_of_gt hn)] at h
  split at h
  · rename_i h1
    obtain ⟨r, h2, h3⟩ := List.any_eq_true.mp h1
    rw [Bool.and_eq_true] at h3
    exact ⟨r, h2, h3.1⟩
  · split at h <;> cases h

theorem has_part {r : Region} {a : Ir.Word} {n i : Nat} (h : r.has a n = true) (hf : r.base.toNat + r.size ≤ 2 ^ 64) (hi : i < n) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i ∧ r.has (a + BitVec.ofNat 64 i) 1 = true := by
  unfold Region.has at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e]
  omega

theorem has_at {r : Region} {x : Ir.Word} (h : r.has x 1 = true) :
    ∃ i, i < r.size ∧ x = r.base + BitVec.ofNat 64 i := by
  unfold Region.has at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨x.toNat - r.base.toNat, by omega, BitVec.eq_of_toNat_eq ?_⟩
  have := x.isLt
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

structure Landed (m : Mem) (g : Memory) (a : Ir.Word) (n : Nat) : Prop where
  inside : a.toNat + n ≤ g.size
  same : ∀ i, i < n → m.raw a (fun i => g.get (a.toNat + i)) i = g.get (a.toNat + i)

theorem landed {m : Mem} {g : Memory} {a : Ir.Word} {n : Nat} {w : Bool} (A : Agree m g) (O : m.Ok) (h : m.reach a n w = none)
    (hn : 0 < n) : Landed m g a n := by
  obtain ⟨r, h1, h2⟩ := reach_ok h hn
  have key : ∀ i, i < n → (a + BitVec.ofNat 64 i).toNat = a.toNat + i ∧ a.toNat + i < g.size ∧
      ∀ b : UInt8, m.byte (a + BitVec.ofNat 64 i) = some b → g.get (a.toNat + i) = b := by
    intro i hi
    obtain ⟨h3, h4⟩ := has_part h2 (O.fits r h1) hi
    obtain ⟨j, h5, h6⟩ := has_at h4
    obtain ⟨⟨c, h7⟩, h8⟩ := A r h1 j h5
    rw [← h6] at h7 h8
    have h9 := Wasm.Memory.fn_some h7
    rw [h3] at h9
    refine ⟨h3, h9, fun b hb => ?_⟩
    have h10 := h8 b hb
    unfold Wasm.Memory.fn at h10
    rw [h3, ite_eq_left h9] at h10
    have h11 := congrArg BitVec.toNat (Option.some.inj h10)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt8.toNat_lt _), Nat.mod_eq_of_lt (UInt8.toNat_lt _)] at h11
    exact UInt8.toNat_inj.mp h11
  refine ⟨?_, fun i hi => ?_⟩
  · have := (key (n - 1) (by omega)).2.1
    omega
  · obtain ⟨h3, _, h4⟩ := key i hi
    unfold Ir.Mem.raw
    cases hb : m.byte (a + BitVec.ofNat 64 i) with
    | none => rfl
    | some b => exact (h4 b hb).symm

def Clear (θ : Env) (k : Know) (m : Mem) : Prop :=
  ∀ r ∈ m.live, ∀ x : Ir.Word, r.has x 1 = true → ¬ Scr θ k.need k.offs x.toNat ∧ k.cap ≤ x.toNat

theorem get_fn {g h : Memory} (hz : g.size = h.size) {x : Ir.Word} (e : g.get x.toNat = h.get x.toNat) : g.fn x = h.fn x := by
  unfold Wasm.Memory.fn
  rw [hz, e]

theorem Clear.agree {θ : Env} {k : Know} {m : Mem} {g : Memory} (C : Clear θ k m) (V : View θ g k) (O : m.Ok) (A : Agree m g) :
    Agree m (θ.mem k.ver) := by
  intro r hr i hi
  have key : (θ.mem k.ver).fn (r.base + BitVec.ofNat 64 i) = g.fn (r.base + BitVec.ofNat 64 i) := by
    have h : r.has r.base r.size = true := by
      unfold Region.has
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    exact get_fn V.size (V.get _ (C r hr _ (has_part h (O.fits r hr) hi).2).1)
  rw [key]
  exact A r hr i hi

theorem Clear.range {θ : Env} {k : Know} {m : Mem} (C : Clear θ k m) (O : m.Ok) {a : Ir.Word} {n : Nat} {w : Bool}
    (h : m.reach a n w = none) (hn : 0 < n) : k.cap ≤ a.toNat ∧ ∀ i, i < n → ¬ Scr θ k.need k.offs (a.toNat + i) := by
  obtain ⟨r, h1, h2⟩ := reach_ok h hn
  have key : ∀ i, i < n → ¬ Scr θ k.need k.offs (a.toNat + i) ∧ k.cap ≤ a.toNat + i := by
    intro i hi
    obtain ⟨h3, h4⟩ := has_part h2 (O.fits r h1) hi
    have := C r h1 _ h4
    rwa [h3] at this
  exact ⟨(key 0 hn).2, fun i hi => (key i hi).1⟩

theorem raw_nat {m : Mem} {g : Memory} {a : Ir.Word} {n : Nat} (L : Landed m g a n) {o k : Nat} (h : o + k ≤ n) :
    (m.raw a (fun i => g.get (a.toNat + i))).nat o k = Ir.nat (g.slice (a.toNat + o) k) := by
  unfold Ir.Raw.nat Ir.Raw.at Wasm.Memory.slice
  congr 1
  refine List.map_congr_left fun i hi => ?_
  have := List.mem_range.mp hi
  rw [L.same (o + i) (by omega), Nat.add_assoc]

theorem slice_len (g : Memory) (a n : Nat) : (g.slice a n).length = n := by unfold Wasm.Memory.slice; simp

theorem nat_lt : ∀ bs : List UInt8, Ir.nat bs < 256 ^ bs.length
  | [] => by decide
  | b :: bs => by
    have h1 := nat_lt bs
    have h2 := UInt8.toNat_lt b
    show b.toNat + 256 * Ir.nat bs < 256 ^ (bs.length + 1)
    rw [Nat.pow_succ]
    omega

theorem canon_wrap {it : IT} (h : Size it.bits) (z : Int) : canon it.bits (it.wrap z) = lift it.signed it.bits (BitVec.ofInt it.bits z) := by
  rw [canon_lift h (wrap_fits h z), ofInt_wrap]

theorem read_int {it : IT} {op : LoadOp} (h : readOp (.int it) = some op) (hn : Size it.bits) {g : Memory} {a : Nat} :
    op.bytes = it.bits / 8 ∧ loadTy op = vt it.bits ∧
      loadV op g a = canon it.bits (it.wrap (Ir.nat (g.slice a (it.bits / 8)))) := by
  rw [canon_wrap hn]
  obtain ⟨s, n⟩ := it
  unfold loadV
  rw [BitVec.ofInt_natCast]
  rcases hn with hn | hn | hn | hn <;> dsimp only at hn <;> subst hn <;> cases s <;> cases h <;> refine ⟨rfl, rfl, ?_⟩ <;>
    first | rfl | simp [lift, LoadOp.value, bitsV, LoadOp.bytes]

theorem depth_eq (T : Types) (t : Ty) (r : Ir.Raw) : T.load t r = T.decode (T.keys.size + 1) t r 0 := rfl

theorem readS_ok {T : Types} {t : Ty} {sh : Sh} (hk : kind T t = some sh) {θ : Env} {k : Know} {g : Memory} (hm : θ.mem k.ver = g)
    {p : Tm} {r : List (Tm × Nat) × List SV} (h : readS k sh p = some r) {m : Mem} (hz : g.size ≤ 2 ^ 32)
    (L : Landed m g (eval θ p) (wide sh)) :
    Is θ sh (T.load t (m.raw (eval θ p) fun i => g.get ((eval θ p).toNat + i))) r.2 ∧
      ∀ q ∈ r.1, 0 < q.2 ∧ (eval θ p).toNat ≤ (eval θ q.1).toNat ∧ (eval θ q.1).toNat + q.2 ≤ (eval θ p).toNat + wide sh := by
  rw [depth_eq]
  unfold Ir.Types.decode
  have hin := L.inside
  cases sh with
  | int it =>
    obtain ⟨hit, hn, hv⟩ := kind_int hk
    unfold readS at h
    obtain ⟨op, h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    obtain ⟨h3, h4, h5⟩ := read_int h1 hn (g := g) (a := (eval θ p).toNat)
    have hw : 0 < it.bits / 8 := by rcases hn with e | e | e | e <;> rw [e] <;> decide
    have hd : (match T.key t with
        | .int s w => Val.int ((IT.mk s w.bits).wrap ((m.raw (eval θ p) fun i => g.get ((eval θ p).toNat + i)).nat 0 (w.bits / 8)))
        | .char => .int ((m.raw (eval θ p) fun i => g.get ((eval θ p).toNat + i)).nat 0 4)
        | _ => .int 0) = .int (it.wrap (Ir.nat (g.slice (eval θ p).toNat (it.bits / 8)))) := by
      rcases kind_key hk with ⟨s, w, e⟩ | e
      · rw [e] at hit ⊢
        cases hit
        dsimp only
        rw [raw_nat L (by show 0 + _ ≤ w.bits / 8; omega)]
        rfl
      · rw [e] at hit ⊢
        cases hit
        dsimp only
        rw [raw_nat L (by show 0 + 4 ≤ 32 / 8; decide)]
        congr 1
        rw [Nat.add_zero]
        have := nat_lt (g.slice (eval θ p).toNat 4)
        rw [slice_len] at this
        refine (wrap_id (it := ⟨false, 32⟩) (by decide) ?_).symm
        rw [fits_iff]
        unfold IT.lo IT.hi
        simp only [Bool.false_eq_true, ite_false, Int.reducePow]
        omega
    refine ⟨⟨it.wrap (Ir.nat (g.slice (eval θ p).toNat (it.bits / 8))), .load op k.ver p, ?_, by rw [h4], ⟨wrap_fits hn _, ?_⟩, hn⟩, ?_⟩
    · rw [← hd]
      rcases kind_key hk with ⟨s, w, e⟩ | e <;> rw [e]
    · show loadV op (θ.mem k.ver) _ = _
      rw [hm, h5]
    · intro q hq
      cases List.mem_singleton.mp hq
      dsimp only
      rw [h3]
      exact ⟨hw, Nat.le_refl _, Nat.le_refl _⟩
  | bool =>
    cases h
    rw [kind_bool hk]
    dsimp only
    refine ⟨⟨_, _, rfl, rfl, ?_⟩, fun q hq => by cases List.mem_singleton.mp hq; exact ⟨Nat.zero_lt_succ _, Nat.le_refl _, Nat.le_refl _⟩⟩
    rw [L.same 0 (by decide), mkNot_eval, mkNot_eval]
    show relV .i32 .eq (relV .i32 .eq (loadV .u8 (θ.mem k.ver) _) 0) 0 = _
    rw [hm]
    have e : Ir.nat (g.slice (eval θ p).toNat 1) = (g.get (eval θ p).toNat).toNat := by
      show (g.get ((eval θ p).toNat + 0)).toNat + 256 * 0 = _
      rw [Nat.add_zero]; rfl
    unfold loadV LoadOp.value bitsV
    dsimp only [LoadOp.bytes]
    rw [e, Nat.add_zero]
    generalize g.get (eval θ p).toNat = c
    have hx : ((BitVec.ofNat 8 c.toNat).setWidth 32 == 0) = (c == 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      constructor
      · intro h
        have h1 := congrArg BitVec.toNat h
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
        have h2 := UInt8.toNat_lt c
        have h3 : (0 : BitVec 32).toNat = 0 := rfl
        have h4 : (0 : UInt8).toNat = 0 := rfl
        exact UInt8.toNat_inj.mp (by omega)
      · intro h; rw [h]; rfl
    show b2 (lo (b2 (lo (up _) == 0)) == 0) = b2 (!(c == 0))
    rw [lo_up, hx]
    cases c == 0 <;> rfl
  | ptr =>
    cases h
    obtain ⟨w, u, h3, h4⟩ := kind_ptr hk
    have hd : (m.raw (eval θ p) fun i => g.get ((eval θ p).toNat + i)).word 0 = eval θ (.load .i64 k.ver p) := by
      unfold Ir.Raw.word
      rw [raw_nat L (by decide)]
      show _ = loadV .i64 (θ.mem k.ver) _
      rw [hm]; rfl
    refine ⟨?_, fun q hq => by cases List.mem_singleton.mp hq; exact ⟨Nat.zero_lt_succ _, Nat.le_refl _, Nat.le_refl _⟩⟩
    rcases h3 with h3 | h3 <;> rw [h3] <;> dsimp only <;> rw [h4] <;> exact ⟨_, _, rfl, rfl, hd.symm⟩
  | fat =>
    cases h
    obtain ⟨w, u, h3, h4⟩ := kind_fat hk
    have hd : (m.raw (eval θ p) fun i => g.get ((eval θ p).toNat + i)).word 0 = eval θ (.load .i64 k.ver p) := by
      unfold Ir.Raw.word
      rw [raw_nat L (by decide)]
      show _ = loadV .i64 (θ.mem k.ver) _
      rw [hm]; rfl
    have hin : (eval θ p).toNat + 16 ≤ g.size := hin
    have he : (eval θ (mkAdd .i64 p (.const 8))).toNat = (eval θ p).toNat + 8 := by
      rw [mkAdd_eval]
      show (eval θ p + 8#64).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hd' : (m.raw (eval θ p) fun i => g.get ((eval θ p).toNat + i)).word (0 + 8) = eval θ (.load .i64 k.ver (mkAdd .i64 p (.const 8))) := by
      unfold Ir.Raw.word
      rw [raw_nat L (by decide)]
      show _ = loadV .i64 (θ.mem k.ver) (eval θ (mkAdd .i64 p (.const 8))).toNat
      rw [hm, he]; rfl
    refine ⟨?_, fun q hq => ?_⟩
    · rcases h3 with h3 | h3 <;> rw [h3] <;> dsimp only <;> rw [ite_eq_left h4] <;> exact ⟨_, _, _, _, rfl, rfl, hd.symm, hd'.symm⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · dsimp only; rw [he]; exact ⟨by decide, by omega, by show _ + 8 + 8 ≤ _ + 16; omega⟩
      · cases List.mem_singleton.mp hq; exact ⟨Nat.zero_lt_succ _, Nat.le_refl _, Nat.le_refl _⟩
  | code =>
    cases h
    obtain ⟨ps, rt, n, h3⟩ := kind_code hk
    have hd : (m.raw (eval θ p) fun i => g.get ((eval θ p).toNat + i)).word 0 = eval θ (.load .i64 k.ver p) := by
      unfold Ir.Raw.word
      rw [raw_nat L (by decide)]
      show _ = loadV .i64 (θ.mem k.ver) _
      rw [hm]; rfl
    have hin : (eval θ p).toNat + 16 ≤ g.size := hin
    have he : (eval θ (mkAdd .i64 p (.const 8))).toNat = (eval θ p).toNat + 8 := by
      rw [mkAdd_eval]
      show (eval θ p + 8#64).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hd' : (m.raw (eval θ p) fun i => g.get ((eval θ p).toNat + i)).word (0 + 8) = eval θ (.load .i64 k.ver (mkAdd .i64 p (.const 8))) := by
      unfold Ir.Raw.word
      rw [raw_nat L (by decide)]
      show _ = loadV .i64 (θ.mem k.ver) (eval θ (mkAdd .i64 p (.const 8))).toNat
      rw [hm, he]; rfl
    refine ⟨?_, fun q hq => ?_⟩
    · rw [h3]; exact ⟨_, _, _, _, rfl, rfl, hd.symm, hd'.symm⟩
    · rcases List.mem_cons.mp hq with rfl | hq
      · dsimp only; rw [he]; exact ⟨by decide, by omega, by show _ + 8 + 8 ≤ _ + 16; omega⟩
      · cases List.mem_singleton.mp hq; exact ⟨Nat.zero_lt_succ _, Nat.le_refl _, Nat.le_refl _⟩

end WasmLeaf.Path

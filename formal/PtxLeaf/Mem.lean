import PtxLeaf.LowOk
import Ptx.Step
set_option autoImplicit false

namespace PtxLeaf

open Ptx (keep)

def Cover (m : Ir.Mem) (a : BitVec 64) : Prop := ∃ r ∈ m.live, r.has a 1 = true

structure MemRel (g0 : Ptx.Mem) (m : Ir.Mem) (g : Ptx.Mem) : Prop where
  mapped : g.mapped = g0.mapped
  inside : ∀ a, Cover m a → g.mapped a = true ∧ ∃ b : UInt8, m.byte a = some b ∧ g.byte a = some b.toBitVec
  outside : ∀ a, ¬Cover m a → g.byte a = g0.byte a

theorem reach_cover {m : Ir.Mem} (ok : m.Ok) {a : BitVec 64} {n : Nat} {w : Bool} (h : m.reach a n w = none) (hn : 0 < n) :
    ∀ k, k < n → Cover m (a + BitVec.ofNat 64 k) := by
  have : ∃ r ∈ m.live, r.has a n = true := by
    unfold Ir.Mem.reach at h
    rw [ite_eq_right (by omega)] at h
    split at h
    · rename_i h1
      rw [List.any_eq_true] at h1
      obtain ⟨r, hr, h2⟩ := h1
      rw [Bool.and_eq_true] at h2
      exact ⟨r, hr, h2.1⟩
    · split at h <;> cases h
  obtain ⟨r, hr, h1⟩ := this
  intro k hk
  refine ⟨r, hr, ?_⟩
  have hf := ok.fits r hr
  unfold Ir.Region.has at h1 ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
  have : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  omega

theorem add_shift (a : BitVec 64) (k : Nat) : a + 1#64 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem raw_nat (r : Ir.Raw) (n : Nat) : r.nat 0 n = Ir.nat ((List.range n).map r) := by
  unfold Ir.Raw.nat Ir.Raw.at
  congr 1
  apply List.map_congr_left
  intro i _
  rw [Nat.zero_add]

theorem nat_lt (n : Nat) : ∀ (f : Nat → UInt8), Ir.nat ((List.range n).map f) < 256 ^ n := by
  induction n with
  | zero => intro f; exact Nat.zero_lt_one
  | succ n ih =>
    intro f
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    show (f 0).toNat + 256 * Ir.nat _ < _
    have := ih (f ∘ Nat.succ)
    have := (f 0).toNat_lt
    rw [Nat.pow_succ]
    omega

theorem join_byte (b : UInt8) (n : Nat) :
    ((BitVec.ofNat 64 n) <<< 8) ||| (b.toBitVec.setWidth 64) = BitVec.ofNat 64 (b.toNat + 256 * n) := by
  have hb := b.toNat_lt
  have h1 : (b.toBitVec.setWidth 64).toNat = b.toNat := by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have : b.toBitVec.toNat = b.toNat := rfl; omega)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, h1, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h2 : n % 2 ^ 64 * 2 ^ 8 % 2 ^ 64 = 2 ^ 8 * (n % 2 ^ 56) := by omega
  rw [h2, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
  omega

theorem load_rel {g0 g : Ptx.Mem} {m : Ir.Mem} (h : MemRel g0 m g) (fill : Ir.Raw) (n : Nat) : ∀ (a : BitVec 64) (d : Nat),
    (∀ k, k < n → Cover m (a + BitVec.ofNat 64 k)) →
    g.load a n = some (BitVec.ofNat 64 (Ir.nat ((List.range n).map fun i => (m.byte (a + BitVec.ofNat 64 i)).getD (fill (i + d))))) := by
  induction n with
  | zero => intro a _ _; rfl
  | succ n ih =>
    intro a d hc
    have h0 := hc 0 (Nat.succ_pos n)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    obtain ⟨h1, b, h2, h3⟩ := h.inside a h0
    have hr := ih (a + 1#64) (d + 1) (fun k hk => by rw [add_shift]; exact hc (k + 1) (Nat.succ_lt_succ hk))
    unfold Ptx.Mem.load
    rw [hr]
    simp only [Ptx.Mem.get, h1, ite_true, h3, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
    rw [join_byte, List.range_succ_eq_map, List.map_cons, List.map_map]
    show BitVec.ofNat 64 _ = BitVec.ofNat 64 (UInt8.toNat ((m.byte (a + BitVec.ofNat 64 0)).getD (fill (0 + d))) + 256 * Ir.nat _)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h2]
    congr 4
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, add_shift, Nat.succ_eq_add_one]
    congr 2
    omega

theorem load_raw {g0 g : Ptx.Mem} {m : Ir.Mem} (h : MemRel g0 m g) (fill : Ir.Raw) {n : Nat} {a : BitVec 64}
    (hc : ∀ k, k < n → Cover m (a + BitVec.ofNat 64 k)) :
    g.load a n = some (BitVec.ofNat 64 ((m.raw a fill).nat 0 n)) := by
  rw [raw_nat]; exact load_rel h fill n a 0 hc

theorem raw_lt (r : Ir.Raw) (n : Nat) : r.nat 0 n < 256 ^ n := by rw [raw_nat]; exact nat_lt n r

theorem byte_poke (m : Ir.Mem) (a x : BitVec 64) (b : UInt8) : (m.poke a (some b)).byte x = if x = a then some b else m.byte x := by
  unfold Ir.Mem.byte Ir.Mem.poke
  simp only
  rw [Ir.Bytes.getElem?_insert]
  by_cases h : x = a
  · subst h; simp
  · have : ¬a.toNat = x.toNat := fun e => h (BitVec.eq_of_toNat_eq e.symm)
    rw [ite_eq_right h, ite_eq_right this]

theorem poke_rel {g0 g : Ptx.Mem} {m : Ir.Mem} (h : MemRel g0 m g) {a : BitVec 64} (hc : Cover m a) (b : UInt8) :
    MemRel g0 (m.poke a (some b)) (g.set a b.toBitVec) := by
  refine ⟨h.mapped, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨h1, c, h2, h3⟩ := h.inside x hx
    refine ⟨h1, ?_⟩
    rw [byte_poke]
    unfold Ptx.Mem.set
    by_cases e : x = a
    · exact ⟨b, by rw [ite_eq_left e], by simp only [e, ite_true]⟩
    · exact ⟨c, by rw [ite_eq_right e, h2], by simp only [e, ite_false, h3]⟩
  · have e : x ≠ a := fun e => hx (e ▸ hc)
    unfold Ptx.Mem.set
    simp only [e, ite_false]
    exact h.outside x hx

theorem live_write (cs : Ir.Cells) : ∀ (m : Ir.Mem) (a : BitVec 64), (m.write a cs).live = m.live := by
  induction cs with
  | nil => intro m a; rfl
  | cons c cs ih => intro m a; rw [Ir.Mem.write, ih]; cases c <;> rfl

theorem put_rel {g0 : Ptx.Mem} (n : Nat) : ∀ {g : Ptx.Mem} {m : Ir.Mem} {a v : BitVec 64} {z : Nat}, MemRel g0 m g →
    (∀ k, k < n → Cover m (a + BitVec.ofNat 64 k)) → v.toNat % 256 ^ n = z % 256 ^ n →
    MemRel g0 (m.write a (Ir.cells (Ir.bytes n z))) (g.put a n v) := by
  induction n with
  | zero => intro g m a v z h _ _; exact h
  | succ n ih =>
    intro g m a v z h hc hv
    have h0 := hc 0 (Nat.succ_pos n)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    have hp : 256 ^ (n + 1) = 256 * 256 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have e1 : v.toNat % 256 = z % 256 := by
      have := congrArg (· % 256) hv
      simp only [hp, Nat.mod_mul_right_mod] at this
      exact this
    have e2 : (v >>> 8).toNat % 256 ^ n = z / 256 % 256 ^ n := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have := congrArg (· / 256) hv
      simp only [hp, Nat.mod_mul_right_div_self] at this
      exact this
    have e3 : v.setWidth 8 = (UInt8.ofNat z).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth]
      show _ = (UInt8.ofNat z).toNat
      rw [UInt8.toNat_ofNat']
      exact e1
    show MemRel g0 ((m.poke a (some (UInt8.ofNat z))).write (a + 1) (Ir.cells (Ir.bytes n (z / 256)))) ((g.set a (v.setWidth 8)).put (a + 1#64) n (v >>> 8))
    rw [e3]
    exact ih (poke_rel h h0 _) (fun k hk => by
      show Cover m (a + 1#64 + BitVec.ofNat 64 k)
      rw [add_shift]; exact hc (k + 1) (Nat.succ_lt_succ hk)) e2

theorem fits_rel {g0 g : Ptx.Mem} {m : Ir.Mem} (h : MemRel g0 m g) (n : Nat) : ∀ {a : BitVec 64},
    (∀ k, k < n → Cover m (a + BitVec.ofNat 64 k)) → g.fits a n = true := by
  induction n with
  | zero => intro a _; rfl
  | succ n ih =>
    intro a hc
    have h0 := hc 0 (Nat.succ_pos n)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    unfold Ptx.Mem.fits
    rw [(h.inside a h0).1, ih (fun k hk => by rw [add_shift]; exact hc (k + 1) (Nat.succ_lt_succ hk))]
    rfl

theorem store_rel {g0 g : Ptx.Mem} {m : Ir.Mem} (h : MemRel g0 m g) {n : Nat} {a v : BitVec 64} {z : Nat}
    (hc : ∀ k, k < n → Cover m (a + BitVec.ofNat 64 k)) (hv : v.toNat % 256 ^ n = z % 256 ^ n) :
    ∃ g', g.store a n v = some g' ∧ MemRel g0 (m.write a (Ir.cells (Ir.bytes n z))) g' :=
  ⟨_, by unfold Ptx.Mem.store; rw [ite_eq_left (fits_rel h n hc)], put_rel n h hc hv⟩

theorem length_bytes (n : Nat) : ∀ z, (Ir.bytes n z).length = n := by
  induction n with
  | zero => intro z; rfl
  | succ n ih => intro z; simp only [Ir.bytes, List.length_cons, ih]

theorem fit_cells {n : Nat} {bs : List UInt8} (h : bs.length = n) : Ir.fit n (Ir.cells bs) = Ir.cells bs := by
  unfold Ir.fit Ir.cells
  rw [List.length_map, h, Nat.sub_self, List.replicate_zero, List.append_nil]
  exact List.take_of_length_le (by rw [List.length_map]; omega)

theorem bytes_nat : ∀ (bs : List UInt8), Ir.bytes bs.length (Ir.nat bs) = bs
  | [] => rfl
  | b :: bs => by
    have hb := b.toNat_lt
    show UInt8.ofNat (b.toNat + 256 * Ir.nat bs) :: Ir.bytes bs.length ((b.toNat + 256 * Ir.nat bs) / 256) = _
    have e1 : (b.toNat + 256 * Ir.nat bs) / 256 = Ir.nat bs := by omega
    rw [e1, bytes_nat bs]
    congr 1
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat']
    omega

theorem ok_write {m : Ir.Mem} (ok : m.Ok) (n : Nat) : ∀ {a : BitVec 64} {z : Nat}, (∀ k, k < n → Cover m (a + BitVec.ofNat 64 k)) →
    (m.write a (Ir.cells (Ir.bytes n z))).Ok := by
  induction n generalizing m with
  | zero => intro a z _; exact ok
  | succ n ih =>
    intro a z hc
    have h0 := hc 0 (Nat.succ_pos n)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
    show ((m.poke a (some (UInt8.ofNat z))).write (a + 1) (Ir.cells (Ir.bytes n (z / 256)))).Ok
    refine ih (m := m.poke a (some (UInt8.ofNat z))) ⟨ok.apart, ok.fits, fun x b hx => ?_⟩ (fun k hk => ?_)
    · rw [byte_poke] at hx
      split at hx
      · rename_i e; subst e; exact h0
      · exact ok.tidy x b hx
    · show Cover m (a + 1#64 + BitVec.ofNat 64 k)
      rw [add_shift]; exact hc (k + 1) (Nat.succ_lt_succ hk)

end PtxLeaf

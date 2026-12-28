import WasmLeaf.Sem
import Ir.Less

set_option autoImplicit false

namespace WasmLeaf

open Wasm (IntTy IntRel IntUn IntBin LoadOp StoreOp Memory Value ValTy)
open Ir (IT Types Ty Val Key Op Act Tables Fixed Mem Region)

structure MemR (P : Prog) (top : Nat) (sl : List Region) (m0 : Mem) (g0 : Memory) (m : Mem) (g : Memory) : Prop where
  ok : m.Ok
  agree : Agree m g
  live : m.live = sl ++ m0.live
  size : g.size = g0.size
  kept : ∀ (x : W64) (b : BitVec 8), g0.fn x = some b → ¬ Below P top x → (∀ r ∈ m0.live, r.has x 1 = false) → g.fn x = some b

theorem has_iff {r : Region} {a : W64} {n : Nat} : r.has a n = true ↔ r.base.toNat ≤ a.toNat ∧ a.toNat + n ≤ r.base.toNat + r.size := by
  simp [Region.has]

theorem agree_byte {m : Mem} {g : Memory} (h : Agree m g) (ok : m.Ok) {r : Region} (hr : r ∈ m.live) {x : W64} (hx : r.has x 1 = true) :
    x.toNat < g.size ∧ ∀ b : UInt8, m.byte x = some b → g.get x.toNat = b := by
  rw [has_iff] at hx
  have hi : x.toNat - r.base.toNat < r.size := by omega
  have hf := ok.fits r hr
  have e : r.base + BitVec.ofNat 64 (x.toNat - r.base.toNat) = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨⟨b, h1⟩, h2⟩ := h r hr _ hi
  rw [e] at h1 h2
  refine ⟨Memory.fn_some h1, fun b' hb => ?_⟩
  have := h2 b' hb
  unfold Memory.fn at this
  split at this
  · have := Option.some.inj this
    have := congrArg BitVec.toNat this
    simp only [BitVec.toNat_ofNat] at this
    have h3 := (g.get x.toNat).toNat_lt
    have h4 := b'.toNat_lt
    exact UInt8.toNat_inj.mp (by omega)
  · cases this

theorem reach_at {m : Mem} {g : Memory} (h : Agree m g) (ok : m.Ok) {a : W64} {n : Nat} {w : Bool} (hr : m.reach a n w = none) (hn : n ≠ 0) :
    a.toNat + n ≤ g.size ∧ ∃ r ∈ m.live, r.has a n = true := by
  obtain ⟨r, h1, h2⟩ := Ir.Mem.reach_region hr hn
  have h2 : r.has a n = true := by first | exact h2 | exact h2.1
  refine ⟨?_, r, h1, h2⟩
  have hf := ok.fits r h1
  have h3 := has_iff.mp h2
  have e : (a + BitVec.ofNat 64 (n - 1)).toNat = a.toNat + (n - 1) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have := (agree_byte h ok h1 (x := a + BitVec.ofNat 64 (n - 1)) (by rw [has_iff, e]; omega)).1
  omega

theorem raw_get {m : Mem} {g : Memory} (h : Agree m g) (ok : m.Ok) {a : W64} {n : Nat} {w : Bool} (hr : m.reach a n w = none) {i : Nat} (hi : i < n) :
    m.raw a (fun i => g.get (a.toNat + i)) i = g.get (a.toNat + i) := by
  obtain ⟨_, r, h1, h2⟩ := reach_at h ok hr (by omega)
  have hf := ok.fits r h1
  have h3 := has_iff.mp h2
  have e : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  unfold Mem.raw
  cases hb : m.byte (a + BitVec.ofNat 64 i) with
  | none => rfl
  | some b =>
    have := (agree_byte h ok h1 (x := a + BitVec.ofNat 64 i) (by rw [has_iff, e]; omega)).2 b hb
    rw [e] at this
    exact this.symm

theorem poke_byte (m : Mem) (a x : W64) (c : Option UInt8) : (m.poke a c).byte x = if x = a then c else m.byte x := by
  unfold Ir.Mem.poke Ir.Mem.byte
  have h : a.toNat = x.toNat ↔ x = a := ⟨fun h => (BitVec.eq_of_toNat_eq h).symm, fun h => by rw [h]⟩
  cases c with
  | none => simp only [Ir.Bytes.getElem?_erase, h]
  | some b => simp only [Ir.Bytes.getElem?_insert, h]

theorem write_out (cs : Ir.Cells) : ∀ (m : Mem) (a x : W64), (∀ j < cs.length, x ≠ a + BitVec.ofNat 64 j) →
    (m.write a cs).byte x = m.byte x := by
  induction cs with
  | nil => intro m a x _; rfl
  | cons c cs ih =>
    intro m a x h
    rw [Ir.Mem.write, ih, poke_byte, ite_eq_right]
    · have := h 0 (by simp)
      simpa using this
    · intro j hj e
      refine h (j + 1) (by simp; omega) ?_
      rw [e, BitVec.add_assoc, Nat.add_comm j 1, BitVec.ofNat_add]
      rfl

theorem write_in (cs : Ir.Cells) : ∀ (m : Mem) (a : W64) (i : Nat), a.toNat + cs.length ≤ 2 ^ 64 → i < cs.length →
    (m.write a cs).byte (a + BitVec.ofNat 64 i) = (cs[i]?).join := by
  induction cs with
  | nil => intro m a i _ h; simp at h
  | cons c cs ih =>
    intro m a i h hi
    rw [List.length_cons] at h hi
    rw [Ir.Mem.write]
    cases i with
    | zero =>
      rw [write_out, poke_byte, ite_eq_left (by simp)]
      · simp
      · intro j hj e
        have := congrArg BitVec.toNat e
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add] at this
        simp only [BitVec.toNat_ofNat] at this
        have h1 : (1 : W64).toNat = 1 := rfl
        rw [h1] at this
        omega
    | succ i =>
      have e : a + BitVec.ofNat 64 (i + 1) = a + 1 + BitVec.ofNat 64 i := by
        rw [BitVec.add_assoc, Nat.add_comm i 1, BitVec.ofNat_add]; rfl
      by_cases hc : cs.length = 0
      · omega
      rw [e, ih (m.poke a c) (a + 1) i (by
        rw [BitVec.toNat_add]
        show (a.toNat + 1) % 2 ^ 64 + _ ≤ _
        omega) (by omega)]
      rfl

theorem MemR.writeC {P : Prog} {top : Nat} {sl : List Region} {m0 m : Mem} {g0 g : Memory} (h : MemR P top sl m0 g0 m g)
    (hs : ∀ r ∈ sl, ∀ x : W64, r.has x 1 = true → Below P top x)
    {a : W64} {bs : List UInt8} {cs : Ir.Cells} (hcs : cs.length = bs.length) (hcb : ∀ (i : Nat) (b : UInt8), cs[i]? = some (some b) → bs[i]? = some b)
    (hr : m.reach a bs.length true = none) (hn : bs.length ≠ 0) :
    MemR P top sl m0 g0 (m.write a cs) (g.put a.toNat bs) := by
  obtain ⟨h1, r, h2, h3⟩ := reach_at h.agree h.ok hr hn
  have hf := h.ok.fits r h2
  have h4 := has_iff.mp h3
  have hlen := hcs
  have hl : (m.write a cs).live = m.live := Ir.Mem.write_live _ _ _
  have hin : ∀ x : W64, a.toNat ≤ x.toNat → x.toNat < a.toNat + bs.length → x = a + BitVec.ofNat 64 (x.toNat - a.toNat) := by
    intro x l1 l2
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  refine ⟨Ir.Mem.reach_write h.ok hr (by omega), ?_, hl.trans h.live, (Memory.put_size _ _ _).trans h.size, ?_⟩
  · intro q hq i hi
    rw [hl] at hq
    obtain ⟨⟨b, h5⟩, h6⟩ := h.agree q hq i hi
    generalize q.base + BitVec.ofNat 64 i = x at *
    have hx := Memory.fn_some h5
    unfold Memory.fn
    rw [Memory.put_size, ite_eq_left hx]
    refine ⟨⟨_, rfl⟩, fun b' hb => ?_⟩
    rw [Memory.get_put]
    by_cases hc : a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + bs.length
    · rw [ite_eq_left hc.1]
      have e := hin x hc.1 hc.2
      rw [e, write_in _ _ _ _ (by omega) (by omega)] at hb
      have : bs[x.toNat - a.toNat]? = some b' := by
        cases hq : cs[x.toNat - a.toNat]? with
        | none => rw [hq] at hb; cases hb
        | some c => rw [hq] at hb; exact hcb _ _ (hq.trans (congrArg some hb))
      rw [this]
      rfl
    · rw [write_out _ _ _ _ (fun j hj e => hc (by
        rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega))] at hb
      have := h6 b' hb
      unfold Memory.fn at this
      rw [ite_eq_left hx] at this
      rw [← this]
      congr 1
      by_cases l1 : a.toNat ≤ x.toNat
      · rw [ite_eq_left l1, List.getElem?_eq_none (by omega)]; rfl
      · rw [ite_eq_right l1]
  · intro x b h5 h6 h7
    have h8 := h.kept x b h5 h6 h7
    have hx := Memory.fn_some h8
    unfold Memory.fn at h8 ⊢
    rw [Memory.put_size, ite_eq_left hx]
    rw [ite_eq_left hx] at h8
    rw [← h8]
    congr 1
    rw [Memory.get_put]
    by_cases l1 : a.toNat ≤ x.toNat
    · by_cases l2 : x.toNat < a.toNat + bs.length
      · exfalso
        have hx : r.has x 1 = true := by rw [has_iff]; omega
        rw [h.live] at h2
        rcases List.mem_append.mp h2 with h2 | h2
        · exact h6 (hs r h2 x hx)
        · rw [h7 r h2] at hx; cases hx
      · rw [ite_eq_left l1, List.getElem?_eq_none (by omega)]; rfl
    · rw [ite_eq_right l1]

theorem MemR.write {P : Prog} {top : Nat} {sl : List Region} {m0 m : Mem} {g0 g : Memory} (h : MemR P top sl m0 g0 m g)
    (hs : ∀ r ∈ sl, ∀ x : W64, r.has x 1 = true → Below P top x)
    {a : W64} {bs : List UInt8} (hr : m.reach a bs.length true = none) (hn : bs.length ≠ 0) :
    MemR P top sl m0 g0 (m.write a (Ir.cells bs)) (g.put a.toNat bs) :=
  h.writeC hs (by simp [Ir.cells]) (fun i b hb => by
    rw [Ir.cells, List.getElem?_map] at hb
    cases hq : bs[i]? with
    | none => rw [hq] at hb; cases hb
    | some c => rw [hq] at hb; cases hb; rfl) hr hn

structure MemO (P : Prog) (top : Nat) (sl : List Region) (O : W64 → Prop) (m0 : Mem) (g0 : Memory) (m : Mem) (g : Memory) : Prop where
  ok : m.Ok
  agree : Agree m g
  live : m.live = sl ++ m0.live
  size : g.size = g0.size
  kept : ∀ (x : W64) (b : BitVec 8), g0.fn x = some b → ¬ Below P top x → (∀ r ∈ m0.live, r.has x 1 = false) → ¬ O x → g.fn x = some b

theorem MemO.write {P : Prog} {top : Nat} {sl : List Region} {O : W64 → Prop} {m0 m : Mem} {g0 g : Memory} (h : MemO P top sl O m0 g0 m g)
    (hs : ∀ r ∈ sl, ∀ x : W64, r.has x 1 = true → Below P top x)
    {a : W64} {bs : List UInt8} (hr : m.reach a bs.length true = none) (hn : bs.length ≠ 0) :
    MemO P top sl O m0 g0 (m.write a (Ir.cells bs)) (g.put a.toNat bs) := by
  have k := MemR.write (P := P) (top := top) (sl := sl) (m0 := m0) (g0 := g) (g := g) ⟨h.ok, h.agree, h.live, rfl, fun _ _ h _ _ => h⟩ hs hr hn
  exact ⟨k.ok, k.agree, k.live, k.size.trans h.size, fun x b h1 h2 h3 h4 => k.kept x b (h.kept x b h1 h2 h3 h4) h2 h3⟩

theorem MemO.writeC {P : Prog} {top : Nat} {sl : List Region} {O : W64 → Prop} {m0 m : Mem} {g0 g : Memory} (h : MemO P top sl O m0 g0 m g)
    (hs : ∀ r ∈ sl, ∀ x : W64, r.has x 1 = true → Below P top x)
    {a : W64} {bs : List UInt8} {cs : Ir.Cells} (hcs : cs.length = bs.length) (hcb : ∀ (i : Nat) (b : UInt8), cs[i]? = some (some b) → bs[i]? = some b)
    (hr : m.reach a bs.length true = none) (hn : bs.length ≠ 0) :
    MemO P top sl O m0 g0 (m.write a cs) (g.put a.toNat bs) := by
  have k := MemR.writeC (P := P) (top := top) (sl := sl) (m0 := m0) (g0 := g) (g := g) ⟨h.ok, h.agree, h.live, rfl, fun _ _ h _ _ => h⟩ hs hcs hcb hr hn
  exact ⟨k.ok, k.agree, k.live, k.size.trans h.size, fun x b h1 h2 h3 h4 => k.kept x b (h.kept x b h1 h2 h3 h4) h2 h3⟩

theorem MemO.below {P : Prog} {top : Nat} {sl : List Region} {O : W64 → Prop} {m0 m : Mem} {g0 g g' : Memory} (h : MemO P top sl O m0 g0 m g)
    {A N : Nat} (hz : g'.size = g.size) (ho : ∀ x : W64, x.toNat < A ∨ A + N ≤ x.toNat → g'.fn x = g.fn x)
    (hb : P.lo ≤ A ∧ A + N ≤ top) (hl : ∀ r ∈ sl ++ m0.live, ∀ x : W64, r.has x 1 = true → x.toNat < A ∨ A + N ≤ x.toNat) :
    MemO P top sl O m0 g0 m g' := by
  refine ⟨h.ok, fun r hr i hi => ?_, h.live, hz.trans h.size, fun x b h1 h3 h4 h5 => ?_⟩
  · have hx : r.has (r.base + BitVec.ofNat 64 i) 1 = true := by
      have := h.ok.fits r hr
      rw [has_iff, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [ho _ (hl r (h.live ▸ hr) _ hx)]
    exact h.agree r hr i hi
  · rw [ho x (Decidable.byContradiction fun k => h3 ⟨by omega, by omega⟩)]
    exact h.kept x b h1 h3 h4 h5

theorem put_fn {g : Memory} {a : W64} {bs : List UInt8} (hf : a.toNat + bs.length ≤ g.size) (hz : g.size ≤ 2 ^ 64) :
    (∀ j b, bs[j]? = some b → (g.put a.toNat bs).fn (a + BitVec.ofNat 64 j) = some (BitVec.ofNat 8 b.toNat)) ∧
    ∀ x : W64, (∀ i < bs.length, x ≠ a + BitVec.ofNat 64 i) → (g.put a.toNat bs).fn x = g.fn x := by
  constructor
  · intro j b hj
    have hl : j < bs.length := by
      rcases Nat.lt_or_ge j bs.length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hj; cases hj
    have e : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    unfold Memory.fn
    rw [Memory.put_size, e, ite_eq_left (by omega), Memory.get_put, ite_eq_left (by omega), show a.toNat + j - a.toNat = j by omega, hj]
    rfl
  · intro x hx
    unfold Memory.fn
    rw [Memory.put_size]
    split
    · rw [Memory.get_put]
      split
      · rename_i h1 h2
        have : ¬ x.toNat - a.toNat < bs.length := by
          intro h3
          refine hx _ h3 (BitVec.eq_of_toNat_eq ?_)
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        rw [List.getElem?_eq_none (by omega)]
        rfl
      · rfl
    · rfl

theorem MemO.ghost {P : Prog} {top : Nat} {sl : List Region} {O : W64 → Prop} {m0 m : Mem} {g0 g : Memory} (h : MemO P top sl O m0 g0 m g)
    (hs : ∀ r ∈ sl, ∀ x : W64, r.has x 1 = true → Below P top x)
    {a : W64} {bs : List UInt8} (hf : a.toNat + bs.length ≤ g.size) (hz : g.size ≤ 2 ^ 64)
    (ho : ∀ i < bs.length, O (a + BitVec.ofNat 64 i))
    (hO : ∀ x, O x → ¬ Below P top x ∧ ∀ r ∈ m0.live, r.has x 1 = false) : MemO P top sl O m0 g0 m (g.put a.toNat bs) := by
  obtain ⟨_, h2⟩ := put_fn (bs := bs) hf hz
  refine ⟨h.ok, fun r hr i hi => ?_, h.live, (Memory.put_size _ _ _).trans h.size, fun x b h1 h3 h4 h5 => ?_⟩
  · have hx : r.has (r.base + BitVec.ofNat 64 i) 1 = true := by
      have := h.ok.fits r hr
      rw [has_iff, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [h2 _ fun j hj e => ?_]
    · exact h.agree r hr i hi
    · obtain ⟨k1, k2⟩ := hO _ (ho j hj)
      rw [← e] at k1 k2
      rcases List.mem_append.mp (h.live ▸ hr) with hr | hr
      · exact k1 (hs r hr _ hx)
      · rw [k2 r hr] at hx; cases hx
  · rw [h2 x fun j hj e => h5 (e ▸ ho j hj)]
    exact h.kept x b h1 h3 h4 h5

theorem bytes_len : ∀ (n z : Nat), (Ir.bytes n z).length = n := by
  intro n
  induction n with
  | zero => intro z; rfl
  | succ n ih => intro z; simp [Ir.bytes, ih]

theorem bytes_mod : ∀ (n z : Nat), Ir.bytes n z = Ir.bytes n (z % 256 ^ n) := by
  intro n
  induction n with
  | zero => intro z; rfl
  | succ n ih =>
    intro z
    unfold Ir.bytes
    have h1 : z % 256 ^ (n + 1) % 256 = z % 256 := Nat.mod_mod_of_dvd _ ⟨256 ^ n, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    have h2 : z % 256 ^ (n + 1) / 256 = z / 256 % 256 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
    rw [ih (z / 256), h2]
    congr 1
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat']
    exact h1.symm

theorem bytes_same {n a b : Nat} (h : a % 256 ^ n = b % 256 ^ n) : Ir.bytes n a = Ir.bytes n b := by
  rw [bytes_mod n a, bytes_mod n b, h]

theorem put_append (bs cs : List UInt8) : ∀ (g : Memory) (a : Nat), (g.put a bs).put (a + bs.length) cs = g.put a (bs ++ cs) := by
  induction bs with
  | nil => intro g a; rfl
  | cons b bs ih =>
    intro g a
    rw [List.cons_append, Memory.put, Memory.put, ← ih, List.length_cons]
    congr 1
    omega

theorem nat_lt (l : List UInt8) : Ir.nat l < 256 ^ l.length := by
  induction l with
  | nil => simp [Ir.nat]
  | cons b l ih =>
    show b.toNat + 256 * Ir.nat l < _
    have := b.toNat_lt
    rw [List.length_cons, Nat.pow_succ]
    omega

end WasmLeaf

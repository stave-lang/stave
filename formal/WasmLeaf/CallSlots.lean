import IrKit.Slots
import WasmLeaf.CallAt
import WasmLeaf.CallTable

set_option autoImplicit false

namespace WasmLeaf.Path

open Wasm (LoadOp StoreOp Memory Value ValTy Instr)
open Ir (World Mem Val FnId Ty Types Region Vid Dest IT Lay)

def Above (P : Prog) (M : Ir.Module) (f : FnId) : Prop := ∀ args m0 a0, Enter P M f args m0 a0 →
  ∀ r ∈ m0.live, sp a0 ≤ r.base.toNat ∧ r.base.toNat + r.size ≤ a0.mem.size

theorem above_all (P : Prog) (M : Ir.Module) (f : FnId) : Above P M f := fun _ _ _ E => E.mem.off

def regs (B : Nat) (offs : List (Nat × Nat)) : List Region := offs.map fun o => ⟨BitVec.ofNat 64 (B + o.1), o.2, .slot⟩

def layOut : List Lay → Nat → List (Nat × Nat)
  | [], _ => []
  | l :: ls, n => let o := (n + (l.align - 1)) / l.align * l.align; (o, l.size) :: layOut ls (o + max 1 l.size)

def layOk (need : Nat) : List Lay → List (Nat × Nat) → Nat → Bool
  | [], [], _ => true
  | l :: ls, o :: os, n => o.2 == l.size && decide (n ≤ o.1) && o.1 % l.align == 0 && 16 % l.align == 0 &&
      decide (o.1 + max 1 o.2 ≤ need) && layOk need ls os (o.1 + max 1 o.2)
  | _, _, _ => false

theorem regs_mem {B : Nat} {offs : List (Nat × Nat)} {r : Region} (h : r ∈ regs B offs) :
    ∃ o ∈ offs, r = ⟨BitVec.ofNat 64 (B + o.1), o.2, .slot⟩ := by
  obtain ⟨o, h1, h2⟩ := List.mem_map.mp h
  exact ⟨o, h1, h2.symm⟩

theorem layOk_bounds {need : Nat} : ∀ {ls : List Lay} {os : List (Nat × Nat)} {n : Nat}, layOk need ls os n = true →
    ∀ o ∈ os, n ≤ o.1 ∧ o.1 + max 1 o.2 ≤ need
  | [], [], _, _, _, h => by cases h
  | l :: ls, o :: os, n, h, x, hx => by
    simp only [layOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have := layOk_bounds h.2 x hx
      omega
  | [], _ :: _, _, h, _, _ => by cases h
  | _ :: _, [], _, h, _, _ => by cases h

theorem layOk_placed {need B : Nat} (h16 : B % 16 = 0) (h0 : 0 < B) (hB : B + need < 2 ^ 64) : ∀ {ls : List Lay} {os : List (Nat × Nat)}
    {n : Nat}, layOk need ls os n = true → Ir.Placeds ls (regs B os) ∧ (regs B os).Pairwise fun a b => a.apart b = true
  | [], [], _, _ => ⟨.nil, .nil⟩
  | l :: ls, o :: os, n, h => by
    have hb := layOk_bounds h o (List.mem_cons_self ..)
    simp only [layOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    obtain ⟨k1, k2⟩ := layOk_placed h16 h0 hB h6
    have e : (BitVec.ofNat 64 (B + o.1)).toNat = B + o.1 := by rw [BitVec.toNat_ofNat]; omega
    refine ⟨.cons ⟨h1, rfl, fun e0 => ?_, ?_, ?_⟩ k1, List.pairwise_cons.mpr ⟨fun q hq => ?_, k2⟩⟩
    · have := congrArg BitVec.toNat e0
      rw [e] at this
      have h0' : (0 : Ir.Word).toNat = 0 := rfl
      omega
    · rw [e]
      have d1 := Nat.dvd_of_mod_eq_zero h3
      have d2 := Nat.dvd_trans (Nat.dvd_of_mod_eq_zero h4) (Nat.dvd_of_mod_eq_zero h16)
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add d2 d1)
    · show (BitVec.ofNat 64 (B + o.1)).toNat + o.2 < 2 ^ 64
      rw [e]; omega
    · obtain ⟨x, hx, rfl⟩ := regs_mem hq
      have := layOk_bounds h6 x hx
      have e2 : (BitVec.ofNat 64 (B + x.1)).toNat = B + x.1 := by rw [BitVec.toNat_ofNat]; omega
      unfold Region.apart
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq]
      rw [e, e2]
      refine ⟨fun e3 => ?_, by omega⟩
      have := congrArg BitVec.toNat e3
      rw [e, e2] at this
      omega
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h

theorem regs_free {need B n : Nat} {ls : List Lay} {os : List (Nat × Nat)} (h16 : B % 16 = 0) (h0 : 0 < B) (hB : B + need < 2 ^ 64)
    (h : layOk need ls os n = true) {live : List Region} (hl : ∀ q ∈ live, q.base.toNat + q.size ≤ B ∨ B + need ≤ q.base.toNat)
    (hs : ∀ q ∈ live, q.base.toNat < B ∨ B + need ≤ q.base.toNat) : Ir.Free (regs B os) live := by
  refine ⟨(layOk_placed h16 h0 hB h).2, fun r hr q hq => ?_⟩
  obtain ⟨x, hx, rfl⟩ := regs_mem hr
  have := layOk_bounds h x hx
  have e2 : (BitVec.ofNat 64 (B + x.1)).toNat = B + x.1 := by rw [BitVec.toNat_ofNat]; omega
  have h1 := hl q hq
  have h2 := hs q hq
  unfold Region.apart
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq]
  rw [e2]
  refine ⟨fun e3 => ?_, by omega⟩
  have := congrArg BitVec.toNat e3
  rw [e2] at this
  omega

section Keep

variable {P : Prog} {M : Ir.Module} {f : FnId} {args : List Val} {m0 m : Mem} {a0 a b : Wasm.State} {own : List Region}

theorem _root_.WasmLeaf.Keeps.floor (E : Enter P M f args m0 a0) (K : Keeps P M f own m0 a0 m a) (H : Above P M f) :
    ∀ r ∈ m.live, ∀ x : Ir.Word, r.has x 1 = true → P.lo ≤ x.toNat := by
  intro r hr x hx
  have hl := E.low
  have hh := E.high
  have hz := E.mem.size.1
  have low : ∀ q ∈ m0.live, q.has x 1 = true → P.lo ≤ x.toNat := by
    intro q hq hx
    have := (H args m0 a0 E q hq).1
    rw [Ir.Region.has_one] at hx
    omega
  rcases K.live r hr with h | h | h
  · exact low r h hx
  · exact Nat.le_trans K.low ((K.mine r h).2.2 x hx).1
  · rcases h.2 x hx with h | ⟨q, hq, h⟩
    · have := fn_none.mp h
      omega
    · exact low q hq h

theorem _root_.WasmLeaf.Keeps.shut (E : Enter P M f args m0 a0) (K : Keeps P M f own m0 a0 m a) (H : Above P M f)
    (hs : ∀ r ∈ own, r.base.toNat < sp a0) :
    MemOk P (sp a0) (m.close own) a.mem ∧ Fresh P m0 a0.mem (m.close own) ∧ ∀ r ∈ m0.live, r.kind = .slot → r ∈ (m.close own).live := by
  have hh := E.high
  have hz := E.mem.size.1
  have hf : Fresh P m0 a0.mem (m.close own) := by
    intro r hr
    obtain ⟨h1, h2⟩ := Ir.Mem.close_live.mp hr
    rcases K.live r h1 with h | h | h
    · exact .inl h
    · exact absurd h h2
    · exact .inr h
  refine ⟨⟨Ir.Mem.close_ok K.mem.ok own, ?_, K.mem.size, ?_⟩, hf, fun r hr hk => Ir.Mem.close_live.mpr ⟨K.slots r hr hk, fun h => ?_⟩⟩
  · intro r hr i hi
    obtain ⟨h1, h2⟩ := K.mem.agree r (Ir.Mem.close_live.mp hr).1 i hi
    refine ⟨h1, fun c hc => h2 c ?_⟩
    rw [Ir.Mem.close_byte] at hc
    split at hc
    · cases hc
    · exact hc
  · intro r hr
    refine ⟨?_, (K.mem.off r (Ir.Mem.close_live.mp hr).1).2⟩
    rcases hf r hr with h | h
    · exact (E.mem.off r h).1
    · by_cases h0 : r.size = 0
      · exact Nat.le_trans hh (h.1 h0)
      · have hx : r.has r.base 1 = true := by
          simp only [Ir.Region.has, Bool.and_eq_true, decide_eq_true_eq]
          omega
        rcases h.2 _ hx with h | ⟨q, hq, h⟩
        · have := fn_none.mp h
          omega
        · exact E.mem.above hq h
  · have h1 := hs r h
    have h2 := (H args m0 a0 E r hr).1
    omega

theorem _root_.WasmLeaf.Keeps.scratch (E : Enter P M f args m0 a0) (K : Keeps P M f own m0 a0 m a) {x : Nat} {bs : List UInt8}
    (hx : sp a ≤ x ∧ x + bs.length ≤ sp a0) (hc : ∀ r ∈ own, ∀ y : Ir.Word, x ≤ y.toNat → y.toNat < x + bs.length → r.has y 1 = false)
    (hg : b.globals = a.globals) (hm : b.mem = a.mem.put x bs) : Keeps P M f own m0 a0 m b := by
  have hs : sp b = sp a := sp_congr hg
  have hz : b.mem.size = a.mem.size := by rw [hm]; exact Wasm.Memory.put_size _ _ _
  have key : ∀ y : Ir.Word, y.toNat < x ∨ x + bs.length ≤ y.toNat → b.mem.fn y = a.mem.fn y := by
    intro y hy
    refine get_fn hz ?_
    rw [hm, Wasm.Memory.get_put]
    split
    · rw [List.getElem?_eq_none (by omega)]; rfl
    · rfl
  refine ⟨by rw [hg]; exact K.globals, by rw [hs]; exact K.align, by rw [hs]; exact K.low, by rw [hs]; exact K.down, ?_, by rw [hs]; exact K.mine,
    K.live, K.slots, by rw [hz]; exact K.size, ?_⟩
  · refine ⟨K.mem.ok, ?_, by rw [hz]; exact K.mem.size, by rw [hs, hz]; exact K.mem.off⟩
    intro r hr i hi
    have h1 : r.has r.base r.size = true := by
      unfold Region.has
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    have h2 := (has_part h1 (K.mem.ok.fits r hr) hi).2
    rw [key]
    · exact K.mem.agree r hr i hi
    · refine Classical.byContradiction fun h3 => ?_
      have h4 := K.clear E (x := r.base + BitVec.ofNat 64 i) ⟨by omega, by omega⟩ (fun q hq => hc q hq _ (by omega) (by omega)) r hr
      rw [h2] at h4
      cases h4
  · intro y c h1 h2 h3 h4
    rw [key]
    · exact K.kept y c h1 h2 h3 h4
    · refine Classical.byContradiction fun h5 => h2 ⟨?_, by omega⟩
      have := K.low
      omega

theorem _root_.WasmLeaf.Enter.keeps {rs : List Region} {ls : List Lay} (E : Enter P M f args m0 a0) (hp : Ir.Placeds ls rs) (hf : Ir.Free rs m0.live)
    (hg : ∃ v w gs, a0.globals = .i32 v :: gs ∧ a.globals = .i32 w :: gs) (h16 : sp a % 16 = 0) (hl : P.lo ≤ sp a) (hd : sp a ≤ sp a0)
    (hm : a.mem = a0.mem) (ho : ∀ r ∈ rs, sp a ≤ r.base.toNat ∧ r.base.toNat + r.size ≤ sp a0) :
    Keeps P M f rs m0 a0 (m0.open rs) a := by
  have hr : ∀ r ∈ rs, ∀ x : Ir.Word, r.has x 1 = true → Home (sp a) (sp a0) x := fun r h x hx => by
    have := ho r h
    rw [Ir.Region.has_one] at hx
    unfold Home
    omega
  have hh := E.high
  have hz := E.mem.size
  have hk : ∀ r ∈ rs, r.kind = .slot := by
    intro r hr
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    have hlt : i < ls.length := by rw [hp.get.1]; exact (List.getElem?_eq_some_iff.mp hi).1
    exact (hp.get.2 i ls[i] r (List.getElem?_eq_getElem hlt) hi).kind
  refine ⟨hg, h16, hl, hd, ⟨Ir.Mem.open_ok E.mem.ok hp hf, ?_, by rw [hm]; exact hz, ?_⟩, fun r h => ⟨List.mem_append_left _ h, hk r h, hr r h⟩, ?_,
    fun r h _ => List.mem_append_right _ h, by rw [hm]; exact Nat.le_refl _, fun x c h _ _ _ => by rw [hm]; exact h⟩
  · intro r h i hi
    rw [hm]
    rcases List.mem_append.mp h with h | h
    · have h1 : r.has r.base r.size = true := by
        unfold Region.has
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      have h2 := (has_part h1 ((Ir.Mem.open_ok E.mem.ok hp hf).fits r (List.mem_append_left _ h)) hi).2
      have h3 := hr r h _ h2
      refine ⟨fn_mapped (by have := h3.2; omega), fun c hc => ?_⟩
      rw [Ir.Mem.open_byte, Ir.Mem.open_fresh E.mem.ok hf h h2] at hc
      cases hc
    · exact E.mem.agree r h i hi
  · intro r h
    rw [hm]
    rcases List.mem_append.mp h with h | h
    · have := ho r h
      omega
    · have := E.mem.off r h
      omega
  · intro r h
    rcases List.mem_append.mp h with h | h
    · exact .inr (.inl h)
    · exact .inl h

end Keep

end WasmLeaf.Path

import Leaf.SlotCopy
import A64Leaf.SymIrMem
import A64Leaf.SymIrExec

set_option autoImplicit false

namespace Leaf

open Ir (Mem Val Region)
open A64Leaf (ValRep scalarByteWidth mwOfSize applyMemWrite readMemFromFn)

variable {Reg : Type} {P : Prog Reg}

theorem Wrote.of_put {top : Nat} {m : Mem} {g g' : X64.MemFn} {a : BitVec 64} {cs : Ir.Cells} (h : MemOk P top m g)
    (hd : m.reach a cs.length true = none)
    (hp : ∀ (j : Nat) (hj : j < cs.length), (∃ c : BitVec 8, g' (a + BitVec.ofNat 64 j) = some c) ∧
      ∀ c : UInt8, cs[j] = some c → g' (a + BitVec.ofNat 64 j) = some (A64Leaf.u8ToBv c))
    (hr : ∀ x, (∀ j, j < cs.length → x ≠ a + BitVec.ofNat 64 j) → g' x = g x) : Wrote P 0 a cs g g' where
  put := hp
  rest x hx _ := hr x hx
  low _ _ h := absurd h (Nat.not_lt_zero _)
  guard x hx := by
    rw [hr x fun j hj e => ?_]
    · exact h.guard x hx
    · obtain ⟨r, h1, h2, _⟩ := reach_kind hd (by omega)
      obtain ⟨c, hc⟩ := h.live_mapped h1 (part_has h.ok h1 h2 hj).1
      rw [← e, h.guard x hx] at hc
      cases hc

theorem mw_bytes {sz : Nat} {mw : A64.MemWidth} (h : mwOfSize sz = some mw) : mw.bytes = sz := by
  unfold mwOfSize at h
  match sz, h with
  | 1, h => cases h; rfl
  | 2, h => cases h; rfl
  | 4, h => cases h; rfl
  | 8, h => cases h; rfl

theorem store_wrote {T : Ir.Types} {t : Ir.Ty} {v : Val} {w a : BitVec 64} {sz top : Nat} {mw : A64.MemWidth} {m : Mem}
    {g : X64.MemFn} (h : MemOk P top m g) (hv : ValRep T t v w) (hsz : (T.lay t).size = sz)
    (hsw : scalarByteWidth T t = some sz) (hmw : mwOfSize sz = some mw) (hd : m.reach a sz true = none) :
    (T.store t v).length = sz ∧ Wrote P 0 a (T.store t v) g (applyMemWrite g mw a w) := by
  obtain ⟨h1, h2⟩ := A64Leaf.store_scalar_cells_eq hv hsz hsw hmw
  have hl : ((Ir.bytes sz w.toNat).map some).length = sz := by rw [List.length_map, A64Leaf.bytes_length]
  rw [h2]
  refine ⟨hl, .of_put h (by rw [hl]; exact hd) (fun j hj => ?_) fun x hx => ?_⟩
  · have hj' : j < sz := by rwa [hl] at hj
    have e := A64Leaf.applyMemWrite_byte_at g mw a w j (by rw [h1]; exact hj')
    refine ⟨⟨_, e⟩, fun c hc => ?_⟩
    rw [List.getElem_map] at hc
    rw [e, ← A64Leaf.u8ToBv_bytes_eq w sz j hj', Option.some.inj hc]
  · exact A64Leaf.applyMemWrite_byte_other _ _ _ _ _ fun j hj => hx j (by rw [hl]; omega)

theorem load_held {T : Ir.Types} {t : Ir.Ty} {a : BitVec 64} {sz top : Nat} {mw : A64.MemWidth} {signed : Bool}
    {lwd : A64.Width} {m : Mem} {g : X64.MemFn} (h : MemOk P top m g) (hsz : (T.lay t).size = sz)
    (hsw : scalarByteWidth T t = some sz) (hmw : mwOfSize sz = some mw) (hn : T.key t ≠ .bool)
    (hl : match T.key t with
      | .int s bw => signed = s ∧ lwd = (if s || bw.bits == 64 then .x else .w)
      | .char => signed = false ∧ lwd = .w
      | .ref _ _ | .ptr _ _ => signed = false ∧ lwd = .x
      | _ => False)
    (hs : m.reach a sz false = none) :
    ∃ w fill, readMemFromFn g mw signed lwd a = some w ∧ ValRep T t (T.load t (m.raw a fill)) w := by
  have hpos : sz ≠ 0 := by
    rintro rfl
    cases hmw
  obtain ⟨r, hr, h1⟩ := Ir.Mem.reach_region hs hpos
  let s : A64.State := { A64.State.empty with mem := g }
  let ρ : A64Leaf.SymEnv := ⟨fun _ => 0#64, fun _ => g, 0#64⟩
  have hfill := A64Leaf.memAgree_reach_filled (m := m) (memFn := g) (aTpl := s) (a := a) (sz := sz) (r := r) h.agree hr
    fun j hj => by
      have h2 := has_one.mp (part_has h.ok hr h1 hj).1
      have h3 := h.ok.fits r hr
      unfold A64Leaf.Span.contains A64Leaf.regionSpan
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, by omega, rfl⟩
  obtain ⟨w, h2, h3⟩ := A64Leaf.load_scalar_eq_sym (ρ := ρ) (a := s) (mid := 0) (fun _ _ => rfl) hfill hsz hsw hmw hn hl
  exact ⟨w, _, h2, h3⟩

end Leaf

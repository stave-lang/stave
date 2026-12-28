import Leaf.CallCheckA64
import Leaf.CallSegA64

set_option autoImplicit false

namespace Leaf.CallA

open Ir (World Module Mem Val FnId Vid Ty Block Env)
open A64Leaf (Code TrapEnv CutSpec CutBinding CutRel FrameMode Known Layout EntryAt BlockStepRes RunLen IrEndsInitN initLeafIrState
  init_frame readReg readPlace checkPrologue checkPrologue_leafFrame_sound factsAt heldAt irEndsInitN_step_jump leafStop)
open Leaf.Split (Piece sited)

theorem bind_past : ∀ (ps : List (Vid × Ty)) (vs : List Val) (e : Env) (v : Vid), v ∉ ps.map Prod.fst → (Ir.bind ps vs e)[v]? = e[v]?
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | q :: ps, w :: vs, e, v, h => by
    obtain ⟨h1, h2⟩ := not_or.mp (fun x => h (List.mem_cons.mpr x))
    rw [Leaf.Live.bind_cons, bind_past ps vs _ v h2, Std.TreeMap.getElem?_insert, ite_eq_right]
    intro h3
    exact h1 (Std.LawfulEqCmp.eq_of_compare h3).symm

theorem bind_has : ∀ (ps : List (Vid × Ty)) (vs : List Val) (e : Env) (j : Nat) (p : Vid × Ty) (v : Val),
    (ps.map Prod.fst).Nodup → ps[j]? = some p → vs[j]? = some v → (Ir.bind ps vs e)[p.1]? = some v
  | [], _, _, _, _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, _, _, _, _, h => by cases h
  | q :: ps, w :: vs, e, 0, p, v, hn, h1, h2 => by
    cases h1; cases h2
    rw [Leaf.Live.bind_cons, bind_past _ _ _ _ (List.nodup_cons.mp hn).1]
    exact Std.TreeMap.getElem?_insert_self
  | q :: ps, w :: vs, e, j + 1, p, v, hn, h1, h2 => by
    rw [Leaf.Live.bind_cons]
    exact bind_has ps vs _ j p v (List.nodup_cons.mp hn).2 h1 h2

theorem firstBinds_mem {qs ps : List (Vid × Ty)} {as : List Ir.Opnd} {q : CutBinding} (h : q ∈ firstBinds qs ps as) :
    ∃ (j k : Nat) (v : Vid), ps[j]? = some (q.vid, q.ty) ∧ as[j]? = some (Ir.Opnd.val v) ∧ k < 9 ∧ qs[k]? = some (v, q.ty) ∧ q.place = .reg (BitVec.ofNat 5 k) ∧
      q.mode = .canon := by
  obtain ⟨⟨p, o⟩, h1, h2⟩ := List.mem_filterMap.mp h
  obtain ⟨j, hj⟩ := List.getElem?_of_mem h1
  obtain ⟨h3, h4⟩ := List.getElem?_zip_eq_some.mp hj
  dsimp only at h2
  split at h2
  case h_2 => cases h2
  rename_i v
  obtain ⟨k, h5, h6⟩ := List.exists_of_findSome?_eq_some h2
  split at h6
  · rename_i h7
    cases h6
    exact ⟨j, k, v, h3, h4, by have := List.mem_range.mp h5; omega, h7, rfl, rfl⟩
  · cases h6

theorem first_run {W : World} {M : Module} {f : FnId} {L : Layout} {c : Code} {tenv : TrapEnv} {cuts : List CutSpec} {setup : Bool}
    {tbl : Known} {args : List Val} {big : Mem} {a0 : A64.State} {fm : FrameMode} {blocks : Array Block} {src : Array Piece}
    {cut0 K : CutSpec} {after : BitVec 64} (hE : EntryAt M f L c args big a0) (hbody : M.body? f = some blocks)
    (hnd : ∀ (b : Nat) (B : Block), blocks[b]? = some B → (B.params.map Prod.fst).Nodup) (hfm : L.frameMode = fm)
    (hpro : checkPrologue c fm cut0 = .ok after) (hK : firstCall fm tbl cuts blocks src cut0 after = some K) {E : Ir.End → Prop} {n : RunLen}
    (h : IrEndsInitN W M n (initLeafIrState M f args big) E) :
    K.blk ≠ 0 ∧ sited src K.blk = true ∧ ∃ k, 0 < k ∧ BlockStepRes W M f L c tenv [K] setup tbl a0 n E k a0 := by
  unfold firstCall at hK
  split at hK
  case h_2 => cases hK
  rename_i locals B hB
  split at hK
  case h_2 => cases hK
  rename_i t ht
  split at hK
  case h_2 => cases hK
  rename_i C hC
  split at hK
  case isFalse => cases hK
  rename_i hall
  obtain ⟨g1, g2, g3, g4, _, g6, g7, g8⟩ := hall
  cases hK
  refine ⟨g4, g2, ?_⟩
  obtain ⟨hd, b0, _, hb0, _, _, _, hp, _, hlen, _, _, _, hok, hL, hdis, hcode, htext, hframe, hag, hpc, hsp, harg⟩ := hE
  have hblk : ∀ b, M.block? f b = blocks[b]? := fun b => by unfold Ir.Module.block?; rw [hbody]; rfl
  rw [hblk 0, hB] at hb0; cases hb0
  obtain ⟨k, b, hst, x1, x2, x3, x4, x5, x6, x7, x8, x9⟩ := checkPrologue_leafFrame_sound (tenv := tenv) hfm hL hok hdis hpc hsp hcode hframe hag hpro
  have hm := hL.2.2.2.2.2.2.2.2.2.2
  rw [hfm] at hm
  obtain ⟨y1, y2, y3, y4, y5, _⟩ := hm
  have hspn : b.sp.toNat = L.entrySp.toNat - (16 + locals) := by rw [x2]; exact Leaf.X.sub_toNat y5
  have hk : 0 < k := by
    cases hst with
    | zero => rw [hsp] at hspn; omega
    | succ _ _ _ => exact Nat.succ_pos _
  rw [init_frame (by rw [hblk 0]; exact hB)] at h
  have hstep : ∀ c, Ir.step W.toFixed M c ⟨[⟨f, 0, 0, Ir.bind B.params args ∅, [], .none⟩], big⟩ =
      .next ⟨[⟨f, t.blk, 0, Ir.bind C.params (t.args.map (Ir.opnd W.toFixed M.tab (Ir.bind B.params args ∅))) (Ir.bind B.params args ∅), [],
        .none⟩], big⟩ := by
    intro c
    unfold Ir.step
    dsimp only
    rw [hblk 0, hB]
    dsimp only
    rw [g1]
    dsimp only [Array.getElem?_empty]
    rw [ht]
    unfold Ir.stepTerm Ir.jump
    dsimp only
    rw [hblk t.blk, hC]
  obtain ⟨n', hn, hrest⟩ := irEndsInitN_step_jump h hstep
  have hgpr : ∀ r : A64.Reg, r.toNat < 31 → r.toNat ≠ 29 → readReg b r = readReg a0 r := by
    intro r h1 h2
    have h3 := x9 ⟨r.toNat, h1⟩ h2
    unfold readReg A64.State.readGpr
    split
    · exact congrArg _ h3
    · exact congrArg _ h3
  refine ⟨k, hk, .jump _ _ big b n' (List.mem_singleton_self _) (fun h => absurd h g4) hn hst
    ⟨rfl, rfl, rfl, rfl, rfl, x1, ?_, ?_, hL, hok, hdis, x6, htext, x7, x8, ?_, ?_⟩ hrest ?_⟩
  · show (L.entrySp.toNat : Int) + -((16 + locals : Nat) : Int) = (b.sp.toNat : Int)
    omega
  · have := hL.2.2.2.2.2.2.2.2.1
    omega
  · intro r hr
    rw [hfm]
    dsimp only
    by_cases h5 : (r == A64.Reg.fp) = true
    · rw [ite_eq_left h5]
      exact ⟨x4, x3⟩
    · rw [ite_eq_right h5]
      by_cases h6 : (r == A64.Reg.lr) = true
      · rw [ite_eq_left h6]
        exact x5
      · rw [ite_eq_right h6]
        show readReg b r = readReg a0 r
        have h7 : ∀ r ∈ A64Leaf.calleeSavedRegs, ¬ (r == A64.Reg.fp) = true → r.toNat < 31 ∧ r.toNat ≠ 29 := by decide
        exact hgpr r (h7 r hr h5).1 (h7 r hr h5).2
  · intro q hq
    obtain ⟨j, i, v, h1, h2, h3, h4, h5, h6⟩ := firstBinds_mem hq
    have h7 : (BitVec.ofNat 5 i).toNat = i := by rw [BitVec.toNat_ofNat]; omega
    have h8 : i < B.params.length := (List.getElem?_eq_some_iff.mp h4).1
    have h9 := congrArg List.length hp
    rw [List.length_map] at h9
    have h10 : args[i]? = some (args[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
    have h11 : hd.params[i]? = some q.ty := by rw [← hp, List.getElem?_map, h4]; rfl
    have h12 : (Ir.bind B.params args ∅)[v]? = some (args[i]'(by omega)) := bind_has _ _ _ i (v, q.ty) _ (hnd 0 B hB) h4 h10
    refine ⟨by unfold A64Leaf.CutPlaceOk; rw [h5]; show (BitVec.ofNat 5 i).toNat < 31; omega, _, readReg b (BitVec.ofNat 5 i),
      bind_has _ _ _ j (q.vid, q.ty) _ (hnd t.blk C hC) h1 (by rw [List.getElem?_map, h2]; rfl), ?_, ?_⟩
    · rw [h5]
      show (if (BitVec.ofNat 5 i).toNat < 31 then some (readReg b (BitVec.ofNat 5 i)) else none) = _
      rw [ite_eq_left (by omega)]
    · rw [h6]
      show A64Leaf.ValRep M.tab.types q.ty ((Ir.bind B.params args ∅).val v) (readReg b (BitVec.ofNat 5 i))
      have h13 : (Ir.bind B.params args ∅).val v = args[i]'(by omega) := by
        unfold Ir.Env.val
        rw [Std.TreeMap.getD_eq_getD_getElem?, h12]
        rfl
      rw [h13, hgpr _ (by omega) (by omega)]
      have h14 := harg i q.ty _ h11 h10
      rw [A64Leaf.argWord_plain (congrArg FrameMode.holes hfm)] at h14
      exact h14
  · show A64Leaf.FactsHold _ _ ∧ A64Leaf.RegsHold _ _
    rw [g6, g7]
    exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

end Leaf.CallA

import WasmLeaf.CallSound

set_option autoImplicit false

namespace WasmLeaf.Path

open Wasm (LoadOp StoreOp Memory Value ValTy Instr)
open Ir (World Mem Val FnId Ty Types Region Vid Dest IT)
open Leaf (Turn Goes FnSim)

variable {C : Ctx} {W : World} {own : List Region} {m0 : Mem} {a0 : Wasm.State} {rest : List Wasm.Frame} {θ : Env} {k : Know} {p : Pt} {w : Spot}
variable {s : Ir.State} {a : Wasm.State}

theorem pick_ok {l : Nat} (hl : 2 ≤ l) (hL : Placed C.P W) {args : List Val} {Q : Ir.State → Wasm.State → Prop} {e : Know × Pt × Spot} {fi : Ir.Frame}
    {calls : FnId → List FnId} (E : Enter C.P C.M C.f args m0 a0) (F : Above C.P C.M C.f) (hb : C.P.mod.body? C.wf = some C.body)
    (hq : (C.P.asks C.wf w.pc).isNone = true) (R : Rel C own m0 a0 rest θ k p w s a) (hs : s.frames = [fi]) (H : Here C.f own θ p fi)
    (h : overV C k p w = some e) (hc : hasInd C.M C.f = true → ∀ g ∈ takenBy C.P C.M, g ∈ calls C.f)
    (hQ : ∀ θ' s' a', Rel C own m0 a0 rest θ' e.1 e.2.1 e.2.2 s' a' → Q s' a') :
    Turn (sized C.P C.M l) W C.M calls C.f args m0 a0 (Late (sized C.P C.M 2) Q) s a := by
  have hs : s = ⟨[fi], s.mem⟩ := by cases s; cases hs; rfl
  unfold overV at h
  split at h
  · cases h
  · rename_i b h1
    split at h
    · cases h
    · rename_i i h2
      split at h
      · rename_i o os h3 h4
        split at h
        · rename_i c1 c2 as ty s1 s2 st0 k1 k2 k3 k4
          split at h
          · rename_i st h7
            by_cases hg : hasInd C.M C.f = true ∧ sameS k.need s1 ⟨.i32, c1.tm⟩ = true ∧ sameS k.need s2 c2 = true ∧
              takeK C.M.tab.types ((i.tys.drop 1).map (·.getD 0)) as = true ∧ byArea C.M.tab.types i.ty = false ∧ closed k p w = true ∧
              siteOk C.P C.M ((i.tys.drop 1).map (·.getD 0)) i.ty ty = true ∧ (i.res.isSome = true → i.ty.isSome = true) ∧ inS k.atoms k.ver st = true
            · rw [ite_eq_left hg] at h
              obtain ⟨g0, g1, g2, g3, g4, g5, g7, g8, g9⟩ := hg
              rw [← H.fn, ← H.blk] at h1
              rw [← H.pos] at h2
              have hf := opndP_ok (F := W.toFixed) hL.fits H.env k1
              have ha := opndsP_ok (F := W.toFixed) hL.fits H.env k2
              obtain ⟨fv, ev, t1, t2, u1, u2, u3, u4⟩ := hf
              cases u2
              have v1 := sameS_ok R.knows.based g1
              have v2 := sameS_ok R.knows.based g2
              have hstk := popS_ok R.knows.based h7
              refine turn_resized hl (turn_value hL E (by rw [← hs]; exact .here _) H.fn h1 h2 h3 h4 u1 (.here _) R.keeps R.left (R.at hb hq k3) (vs := (flat as).map (val θ))
                (st := st.map (val θ)) ?_ g7 (fun g hg => hc g0 g hg) ?_ ?_ ?_)
              · show w.stack.map (val θ) = _
                rw [k4, List.map_cons, List.map_cons, v1, v2, hstk, List.map_reverse, ← u3, ← u4]
                rfl
              · rw [ite_eq_right (by rw [g4]; decide)]
                exact takeK_ok g3 ha
              · rintro g hd hh hr vs' x _ ⟨hd2, _, z1, z2, _⟩
                rw [hh] at z1
                cases z1
                rw [hr, g4] at z2
                cases z2
              · intro g hd vs' v m' b' hh hr _ B
                exact back_core E F R H rfl hh (by rw [hr]; exact g4) g5 (by rw [hr]; exact g8) g9 (by rw [hr]; exact h) hQ B
            · rw [ite_eq_right hg] at h
              cases h
          · cases h
        · cases h
      · cases h

end WasmLeaf.Path

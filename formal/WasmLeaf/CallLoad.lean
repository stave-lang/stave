import WasmLeaf.CallHand

set_option autoImplicit false

namespace WasmLeaf.Path

open Wasm (LoadOp StoreOp Memory Value ValTy Instr)
open Ir (World Mem Val FnId Ty Types Region Vid Dest IT)

variable {θ : Env} {C : Ctx} {W : World} {own : List Region} {p : Pt} {k : Know}

theorem at_shift (r : Ir.Raw) (o q n : Nat) : Ir.Raw.at (fun i => r (o + i)) q n = Ir.Raw.at r (o + q) n := by
  unfold Ir.Raw.at
  refine List.map_congr_left fun i _ => ?_
  show r (o + (q + i)) = r (o + q + i)
  rw [Nat.add_assoc]

theorem decode_shift {T : Types} {u : Ty} {sh : Sh} (hk : kind T u = some sh) (r : Ir.Raw) (o a b : Nat) :
    T.decode (a + 1) u (fun i => r (o + i)) 0 = T.decode (b + 1) u r (0 + o) := by
  unfold Ir.Types.decode
  unfold kind at hk
  unfold Ir.Raw.word Ir.Raw.nat
  have h8 : o + (0 + 8) = 0 + o + 8 := by omega
  split at hk <;> rename_i hq <;> first | (cases hk; done) | skip
  all_goals (rw [hq]; dsimp only; simp only [at_shift, h8, Nat.add_zero, Nat.zero_add])

theorem fields_ok {T : Types} {g : Memory} {m : Mem} {a : Tm} {size n : Nat} (hm : θ.mem k.ver = g) (hz : g.size ≤ 2 ^ 32)
    (L : Landed m g (eval θ a) size) : ∀ {us : List Ty} {os : List Nat} {q : List (Tm × Nat) × List Arg}, loadF T k a size us os = some q →
      Ars θ q.2 ((us.zip os).map fun e => T.decode (n + 1) e.1 (m.raw (eval θ a) fun i => g.get ((eval θ a).toNat + i)) (0 + e.2)) ∧
        ∀ x ∈ q.1, 0 < x.2 ∧ (eval θ a).toNat ≤ (eval θ x.1).toNat ∧ (eval θ x.1).toNat + x.2 ≤ (eval θ a).toNat + size
  | [], [], _, h => by cases h; exact ⟨trivial, fun _ h => nomatch h⟩
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | u :: us, o :: os, q, h => by
    unfold loadF at h
    split at h
    · rename_i sh hk
      by_cases hg : 0 < wide sh ∧ o + wide sh ≤ size
      · rw [ite_eq_left hg] at h
        obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨q', h3, rfl⟩ := Option.map_eq_some_iff.mp h2
        obtain ⟨h4, h5⟩ := fields_ok (n := n) hm hz L h3
        have hin := L.inside
        have e0 : eval θ (mkAdd .i64 a (.const (BitVec.ofNat 64 o))) = eval θ a + BitVec.ofNat 64 o := by rw [mkAdd_eval]; rfl
        have e1 : (eval θ a + BitVec.ofNat 64 o).toNat = (eval θ a).toNat + o := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have e2 : ∀ i, (m.raw (eval θ a + BitVec.ofNat 64 o) fun i => g.get ((eval θ a + BitVec.ofNat 64 o).toNat + i)) i =
            (m.raw (eval θ a) fun i => g.get ((eval θ a).toNat + i)) (o + i) := by
          intro i
          unfold Ir.Mem.raw
          rw [e1, BitVec.add_assoc, ← BitVec.ofNat_add]
          dsimp only
          rw [Nat.add_assoc]
        have L' : Landed m g (eval θ a + BitVec.ofNat 64 o) (wide sh) := by
          refine ⟨by rw [e1]; omega, fun i hi => ?_⟩
          rw [e2, L.same (o + i) (by omega), e1, Nat.add_assoc]
        obtain ⟨h6, h7⟩ := readS_ok hk hm h1 (m := m) hz (by rw [e0]; exact L')
        rw [e0] at h6 h7
        refine ⟨⟨?_, h4⟩, fun x hx => ?_⟩
        · rw [funext e2, depth_eq, decode_shift hk _ o T.keys.size n] at h6
          exact h6
        · rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨y1, y2, y3⟩ := h7 x hx
            rw [e1] at y2 y3
            exact ⟨y1, by omega, by omega⟩
          · exact h5 x hx
      · rw [ite_eq_right hg] at h
        cases h
    · cases h

theorem load_struct {T : Types} {t : Ty} {fs : List Ty × List Nat} (h : loadParts T t = some fs) (r : Ir.Raw) (n : Nat) :
    T.decode (n + 1) t r 0 = .agg ((fs.1.zip fs.2).map fun e => T.decode n e.1 r (0 + e.2)) := by
  conv => lhs; unfold Ir.Types.decode
  unfold loadParts at h
  split at h
  · cases h
  · rename_i hne
    unfold fieldsOf at h
    split at h
    · rename_i us hq
      cases h
      rw [hq]
    · rename_i hq
      split at h
      · rename_i us hs
        cases h
        rw [hq]
        dsimp only
        rw [hs]
      · cases h
    · rename_i u n' hq
      exact absurd hq (hne u n')
    · cases h

theorem bigLoad_same {y : Know × Pt} (h : bigLoad C k p = some y) : y.1 = { k with spans := y.1.spans } := by
  unfold bigLoad at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · obtain ⟨_, h⟩ := of_guard2 h
          obtain ⟨q, _, rfl⟩ := Option.map_eq_some_iff.mp h
          rfl
        · cases h
      · cases h

theorem bigLoad_ok (hL : Placed C.P W) {fi : Ir.Frame} {m : Mem} {g : Memory} (H : Here C.f own θ p fi) (K : Knows θ g k) (A : Agree m g) (O : m.Ok)
    (Z : Clear θ k m) {y : Know × Pt} (h : bigLoad C k p = some y) :
    (∃ q, Ir.Ends W C.M ⟨[fi], m⟩ [] (.wrong q)) ∨
      ∃ fi', Ir.Runs W C.M ⟨[fi], m⟩ [] ⟨[fi'], m⟩ ∧ Here C.f own θ y.2 fi' ∧ Knows θ g y.1 := by
  unfold bigLoad at h
  split at h
  · cases h
  · rename_i b hb
    split at h
    · cases h
    · rename_i i hi
      rw [← H.fn, ← H.blk] at hb
      rw [← H.pos] at hi
      split at h
      · rename_i r x h1 h2 h3
        split at h
        · rename_i t fs h4 h5
          obtain ⟨⟨g1, g2⟩, h⟩ := of_guard2 h
          obtain ⟨q, h6, rfl⟩ := Option.map_eq_some_iff.mp h
          have ha := opndsP_ok (F := W.toFixed) hL.fits H.env h3
          have hw := word_ok (word_getD ha) h4
          have hne : i.op ≠ .slot := by rw [h1]; exact fun e => (nomatch e)
          have hl : ∀ r, Ir.act W.toFixed C.M.tab m r i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed C.M.tab fi.env)) =
              Ir.loadAt C.M.tab.types m r (eval θ t) (i.ty.getD 0) := by
            intro r
            rw [h1, hw]
            rfl
          cases hc : m.reach (eval θ t) (C.M.tab.types.lay (i.ty.getD 0)).size false with
          | some q =>
            refine .inl ⟨q, wrong_inst (r := fun _ => 0) hb hi hne ?_⟩
            rw [hl]
            unfold Ir.loadAt
            rw [hc]
          | none =>
            obtain ⟨n, hn⟩ : ∃ n, C.M.tab.types.keys.size = n + 1 := ⟨C.M.tab.types.keys.size - 1, by omega⟩
            have L := landed (Z.agree K.view O A) O hc g1
            obtain ⟨h7, h8⟩ := fields_ok (n := n) rfl (by rw [K.view.size]; exact K.size) L h6
            obtain ⟨z1, z2⟩ := Z.range O hc g1
            have hrun := runs_inst (W := W) (M := C.M) (rest := []) (m := m) (m' := m) hb hi hne (r := fun i => (θ.mem k.ver).get ((eval θ t).toNat + i)) (v := some _) (by
              rw [hl]
              unfold Ir.loadAt
              rw [hc, depth_eq, load_struct h5, hn])
            rw [h2] at hrun
            refine .inr ⟨_, hrun, ⟨H.fn, H.blk, ?_, H.slots, envOk_drop H.env r _, ?_⟩, ⟨K.facts, ⟨K.view.size, K.view.get⟩, ?_, K.size, K.base, K.cells⟩⟩
            · show fi.pos + 1 = p.pos + 1
              rw [H.pos]
            · intro e he
              rcases List.mem_cons.mp he with rfl | he
              · refine ⟨_, ?_, _, rfl, h7⟩
                show (fi.env.insert r _)[r]? = _
                simp
              · exact H.big.drop r _ e he
            · intro q' hq
              rcases List.mem_append.mp hq with hq | hq
              · obtain ⟨y1, y2, y3⟩ := h8 q' hq
                have y4 := L.inside
                rw [K.view.size] at y4
                refine ⟨y1, by omega, by show k.cap ≤ _; omega, fun j hj => ?_⟩
                have := z2 ((eval θ q'.1).toNat + j - (eval θ t).toNat) (by omega)
                rwa [show (eval θ t).toNat + ((eval θ q'.1).toNat + j - (eval θ t).toNat) = (eval θ q'.1).toNat + j by omega] at this
              · exact K.spans q' hq
        · cases h
      · cases h

end WasmLeaf.Path

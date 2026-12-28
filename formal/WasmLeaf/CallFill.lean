import WasmLeaf.CallSound

set_option autoImplicit false

namespace WasmLeaf.Path

open Wasm (LoadOp StoreOp Memory Value ValTy Instr)
open Ir (World Mem Val FnId Ty Types Region Vid Dest IT)

variable {C : Ctx} {own : List Region} {m0 : Mem} {a0 : Wasm.State} {rest : List Wasm.Frame} {θ : Env} {k : Know} {p : Pt} {w : Spot}
variable {s : Ir.State} {a : Wasm.State}

theorem fill_ok {args : List Val} {y : Know × Spot} (E : Enter C.P C.M C.f args m0 a0) (hb : C.P.mod.body? C.wf = some C.body)
    (R : Rel C own m0 a0 rest θ k p w s a) (h : fills C k w = some y) :
    ∃ a', move C.P a = some a' ∧ Rel C own m0 a0 rest θ y.1 p y.2 s a' := by
  unfold fills at h
  split at h
  · rename_i c v d st hi hst
    split at h
    · rename_i j z hfo hz
      obtain ⟨⟨t1, t2, t3, hq, g1, g2, g3⟩, rfl⟩ := of_guard h
      have K := R.knows
      have hbs := K.base
      have hsp := R.at_sp
      have htp := R.top
      let bs : List UInt8 := List.replicate z.toNat (UInt8.ofNat (lo (eval θ v.tm)).toNat)
      have hl : bs.length = z.toNat := List.length_replicate ..
      have hdst : (lo (eval θ d.tm)).toNat = (θ.atom 0).toNat - k.need + j := by
        have := (fo_ok hbs.1 hbs.2.2 hfo).1
        rw [lo_toNat, this]
        omega
      let g' := a.mem.put ((θ.atom 0).toNat - k.need + j) bs
      have hzg : g'.size = a.mem.size := Wasm.Memory.put_size _ _ _
      have hstep : Wasm.step C.P.mod a = .next { a with frames := frameOf θ C.wf C.ar (w.go st) :: rest, mem := g' } := by
        refine (R.at hb hq hi).step fun b' _ => ?_
        have e1 : frameOf θ C.wf C.ar w = { frameOf θ C.wf C.ar w with stack := Value.i32 (BitVec.ofNat 32 z.toNat) :: Value.i32 (lo (eval θ v.tm)) :: Value.i32 (lo (eval θ d.tm)) :: st.map (val θ) } := by
          unfold frameOf; rw [hst, List.map_cons, List.map_cons, List.map_cons, val32 t1, val32 t2, val32 t3, lo_const hz θ]
        rw [e1]
        show settled a _ rest (Wasm.plain _ _ _ _) = _
        unfold Wasm.plain
        dsimp only
        rw [hdst, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show z.toNat < 2 ^ 32 from g1), ite_eq_left (by omega)]
        rfl
      have ha : askAt C.P a = none := by
        unfold askAt Wasm.State.at?
        rw [R.frames]
        exact Option.isNone_iff_eq_none.mp hq
      refine ⟨_, move_of ha hstep, R.ir, rfl, R.left, R.top, R.area, R.globals, R.mine, R.offs, R.cap, ?_, ?_⟩
      · refine R.keeps.scratch E (x := (θ.atom 0).toNat - k.need + j) (bs := bs) (by rw [hl]; omega) (fun r hr x h5 h6 => ?_) rfl rfl
        rw [hl] at h6
        exact R.outside (j := x.toNat - ((θ.atom 0).toNat - k.need + j)) g2 g3 (by omega) (by omega) r hr
      · refine ⟨K.facts, ⟨K.view.size.trans hzg.symm, fun x hx => ?_⟩, fun q hq => ?_, by show g'.size ≤ _; rw [hzg]; exact K.size, by show _ ∧ _ ≤ g'.size ∧ _; rw [hzg]; exact hbs, ?_⟩
        · show (θ.mem k.ver).get x = g'.get x
          rw [K.view.get x hx, Wasm.Memory.get_put]
          split
          · rename_i hy0
            by_cases h3 : x - ((θ.atom 0).toNat - k.need + j) < z.toNat
            · refine absurd (show Scr θ k.need k.offs x from ⟨by omega, by omega, fun o ho => ?_⟩) hx
              have := List.all_eq_true.mp g3 o ho
              simp only [Bool.or_eq_true, decide_eq_true_eq] at this
              omega
            · rw [List.getElem?_eq_none (by omega)]; rfl
          · rfl
        · obtain ⟨p1, p2, p3⟩ := K.spans q hq
          exact ⟨p1, by show _ ≤ g'.size; rw [hzg]; exact p2, p3⟩
        · intro c hc'
          obtain ⟨c1, c2⟩ := List.mem_filter.mp hc'
          simp only [Bool.or_eq_true, decide_eq_true_eq] at c2
          obtain ⟨c3, c4, c5⟩ := K.cells c c1
          refine ⟨c3, c4, ?_⟩
          show c.2.1.value (Ir.nat (Memory.slice g' ((θ.atom 0).toNat - k.need + c.1) c.2.1.bytes)) = _
          rw [slice_apart (by rw [hl]; omega)]
          exact c5
    · cases h
  · cases h

theorem chunks_ok {g : Memory} (K : Knows θ g k) {op : LoadOp} {s : Tm} {j : Nat} : ∀ {m : Nat} {cs : List (Nat × LoadOp × SV)}, chunks k op s j m = some cs →
    (∀ c ∈ cs, ∃ q, q < m ∧ c.1 = j + op.bytes * q ∧ c.2.1 = op ∧
      op.value (Ir.nat (g.slice ((lo (eval θ s)).toNat + op.bytes * q) op.bytes)) = val θ c.2.2) ∧ (0 < m → (lo (eval θ s)).toNat + op.bytes * m ≤ g.size)
  | 0, _, h => by cases h; exact ⟨fun _ h => (nomatch h), fun h => absurd h (Nat.lt_irrefl 0)⟩
  | m + 1, cs, h => by
    unfold chunks at h
    obtain ⟨cs', h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v, h3, rfl⟩ := Option.map_eq_some_iff.mp h2
    obtain ⟨h4, h5⟩ := loadS_ok K h3
    refine ⟨fun c hc => ?_, fun _ => ?_⟩
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨m, Nat.lt_succ_self m, rfl, rfl, h5⟩
      · obtain ⟨q, q1, q2⟩ := (chunks_ok K h1).1 c hc
        exact ⟨q, Nat.lt_succ_of_lt q1, q2⟩
    · unfold Memory.load at h4
      split at h4
      · rename_i h6
        rw [Nat.mul_succ]
        omega
      · cases h4

theorem slice_within {g : Memory} {a b o n N : Nat} (h : o + n ≤ N) : (g.put a (g.slice b N)).slice (a + o) n = g.slice (b + o) n := by
  unfold Memory.slice
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.mp hi
  rw [Wasm.Memory.get_put, ite_eq_left (by omega), List.getElem?_map, List.getElem?_range (by omega)]
  show g.get (b + (a + o + i - a)) = _
  rw [show b + (a + o + i - a) = b + o + i by omega]

theorem copy_ok {args : List Val} {y : Know × Spot} (E : Enter C.P C.M C.f args m0 a0) (hb : C.P.mod.body? C.wf = some C.body)
    (R : Rel C own m0 a0 rest θ k p w s a) (h : copies C k w = some y) :
    ∃ a', move C.P a = some a' ∧ Rel C own m0 a0 rest θ y.1 p y.2 s a' := by
  unfold copies at h
  split at h
  · rename_i c v d st hi hst
    dsimp only at h
    split at h
    · rename_i j z hfo hz
      generalize hop : (if z.toNat % 8 = 0 then LoadOp.i64 else .i32) = op at h
      split at h
      case h_2 => cases h
      rename_i cs hcs
      obtain ⟨⟨t1, t2, t3, hq, g1, g2, g3, g4, g5, g6⟩, rfl⟩ := of_guard h
      obtain ⟨k1, k2⟩ := chunks_ok R.knows hcs
      have k2 := k2 g4
      rw [← g5] at k2
      have K := R.knows
      have hbs := K.base
      have hsp := R.at_sp
      have htp := R.top
      let bs : List UInt8 := a.mem.slice (lo (eval θ v.tm)).toNat z.toNat
      have hl : bs.length = z.toNat := slice_len ..
      have hdst : (lo (eval θ d.tm)).toNat = (θ.atom 0).toNat - k.need + j := by
        have := (fo_ok hbs.1 hbs.2.2 hfo).1
        rw [lo_toNat, this]
        omega
      let g' := a.mem.put ((θ.atom 0).toNat - k.need + j) bs
      have hzg : g'.size = a.mem.size := Wasm.Memory.put_size _ _ _
      have hstep : Wasm.step C.P.mod a = .next { a with frames := frameOf θ C.wf C.ar (w.go st) :: rest, mem := g' } := by
        refine (R.at hb hq hi).step fun b' _ => ?_
        have e1 : frameOf θ C.wf C.ar w = { frameOf θ C.wf C.ar w with stack := Value.i32 (BitVec.ofNat 32 z.toNat) :: Value.i32 (lo (eval θ v.tm)) :: Value.i32 (lo (eval θ d.tm)) :: st.map (val θ) } := by
          unfold frameOf; rw [hst, List.map_cons, List.map_cons, List.map_cons, val32 t1, val32 t2, val32 t3, lo_const hz θ]
        rw [e1]
        show settled a _ rest (Wasm.plain _ _ _ _) = _
        unfold Wasm.plain
        dsimp only
        rw [hdst, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show z.toNat < 2 ^ 32 from g1), ite_eq_left ⟨by omega, by omega⟩]
        rfl
      have ha : askAt C.P a = none := by
        unfold askAt Wasm.State.at?
        rw [R.frames]
        exact Option.isNone_iff_eq_none.mp hq
      refine ⟨_, move_of ha hstep, R.ir, rfl, R.left, R.top, R.area, R.globals, R.mine, R.offs, R.cap, ?_, ?_⟩
      · refine R.keeps.scratch E (x := (θ.atom 0).toNat - k.need + j) (bs := bs) (by rw [hl]; omega) (fun r hr x h5 h6 => ?_) rfl rfl
        rw [hl] at h6
        exact R.outside (j := x.toNat - ((θ.atom 0).toNat - k.need + j)) g2 g3 (by omega) (by omega) r hr
      · refine ⟨K.facts, ⟨K.view.size.trans hzg.symm, fun x hx => ?_⟩, fun q hq => ?_, by show g'.size ≤ _; rw [hzg]; exact K.size, by show _ ∧ _ ≤ g'.size ∧ _; rw [hzg]; exact hbs, ?_⟩
        · show (θ.mem k.ver).get x = g'.get x
          rw [K.view.get x hx, Wasm.Memory.get_put]
          split
          · rename_i hy0
            by_cases h3 : x - ((θ.atom 0).toNat - k.need + j) < z.toNat
            · refine absurd (show Scr θ k.need k.offs x from ⟨by omega, by omega, fun o ho => ?_⟩) hx
              have := List.all_eq_true.mp g3 o ho
              simp only [Bool.or_eq_true, decide_eq_true_eq] at this
              omega
            · rw [List.getElem?_eq_none (by omega)]; rfl
          · rfl
        · obtain ⟨p1, p2, p3⟩ := K.spans q hq
          exact ⟨p1, by show _ ≤ g'.size; rw [hzg]; exact p2, p3⟩
        · intro c hc'
          rcases List.mem_append.mp hc' with hc' | hc'
          · obtain ⟨q, q1, q2, q3, q4⟩ := k1 c hc'
            have q5 := List.all_eq_true.mp g6 c hc'
            have q6 : op.bytes * q + op.bytes ≤ op.bytes * (z.toNat / op.bytes) := by
              rw [← Nat.mul_succ]
              exact Nat.mul_le_mul_left _ q1
            refine ⟨by show c.1 + c.2.1.bytes ≤ k.need; rw [q2, q3]; omega, q5, ?_⟩
            show c.2.1.value (Ir.nat (Memory.slice g' ((θ.atom 0).toNat - k.need + c.1) c.2.1.bytes)) = _
            rw [q2, q3, ← Nat.add_assoc, slice_within (by omega)]
            exact q4
          obtain ⟨c1, c2⟩ := List.mem_filter.mp hc'
          simp only [Bool.or_eq_true, decide_eq_true_eq] at c2
          obtain ⟨c3, c4, c5⟩ := K.cells c c1
          refine ⟨c3, c4, ?_⟩
          show c.2.1.value (Ir.nat (Memory.slice g' ((θ.atom 0).toNat - k.need + c.1) c.2.1.bytes)) = _
          rw [slice_apart (by rw [hl]; omega)]
          exact c5
    · cases h
  · cases h

theorem shift_ok {args : List Val} {y : Know × Spot} (E : Enter C.P C.M C.f args m0 a0) (hb : C.P.mod.body? C.wf = some C.body)
    (R : Rel C own m0 a0 rest θ k p w s a) (h : shifts C k w = some y) :
    ∃ a', move C.P a = some a' ∧ Rel C own m0 a0 rest θ y.1 p y.2 s a' := by
  unfold shifts at h
  split at h
  · rename_i c v d st hi hst
    dsimp only at h
    split at h
    · rename_i j z i hfo hz hfs
      obtain ⟨⟨t1, t2, t3, hq, g1, g2, g3, g4, g6⟩, rfl⟩ := of_guard h
      have K := R.knows
      have hbs := K.base
      have hsp := R.at_sp
      have htp := R.top
      let bs : List UInt8 := a.mem.slice (lo (eval θ v.tm)).toNat z.toNat
      have hl : bs.length = z.toNat := slice_len ..
      have hdst : (lo (eval θ d.tm)).toNat = (θ.atom 0).toNat - k.need + j := by
        have := (fo_ok hbs.1 hbs.2.2 hfo).1
        rw [lo_toNat, this]
        omega
      have hsrc : (lo (eval θ v.tm)).toNat = (θ.atom 0).toNat - k.need + i := by
        have := (fo_ok hbs.1 hbs.2.2 hfs).1
        rw [lo_toNat, this]
        omega
      let g' := a.mem.put ((θ.atom 0).toNat - k.need + j) bs
      have hzg : g'.size = a.mem.size := Wasm.Memory.put_size _ _ _
      have hstep : Wasm.step C.P.mod a = .next { a with frames := frameOf θ C.wf C.ar (w.go st) :: rest, mem := g' } := by
        refine (R.at hb hq hi).step fun b' _ => ?_
        have e1 : frameOf θ C.wf C.ar w = { frameOf θ C.wf C.ar w with stack := Value.i32 (BitVec.ofNat 32 z.toNat) :: Value.i32 (lo (eval θ v.tm)) :: Value.i32 (lo (eval θ d.tm)) :: st.map (val θ) } := by
          unfold frameOf; rw [hst, List.map_cons, List.map_cons, List.map_cons, val32 t1, val32 t2, val32 t3, lo_const hz θ]
        rw [e1]
        show settled a _ rest (Wasm.plain _ _ _ _) = _
        unfold Wasm.plain
        dsimp only
        rw [hdst, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show z.toNat < 2 ^ 32 from g1), ite_eq_left ⟨by omega, by omega⟩]
        rfl
      have ha : askAt C.P a = none := by
        unfold askAt Wasm.State.at?
        rw [R.frames]
        exact Option.isNone_iff_eq_none.mp hq
      refine ⟨_, move_of ha hstep, R.ir, rfl, R.left, R.top, R.area, R.globals, R.mine, R.offs, R.cap, ?_, ?_⟩
      · refine R.keeps.scratch E (x := (θ.atom 0).toNat - k.need + j) (bs := bs) (by rw [hl]; omega) (fun r hr x h5 h6 => ?_) rfl rfl
        rw [hl] at h6
        exact R.outside (j := x.toNat - ((θ.atom 0).toNat - k.need + j)) g2 g3 (by omega) (by omega) r hr
      · refine ⟨K.facts, ⟨K.view.size.trans hzg.symm, fun x hx => ?_⟩, fun q hq => ?_, by show g'.size ≤ _; rw [hzg]; exact K.size, by show _ ∧ _ ≤ g'.size ∧ _; rw [hzg]; exact hbs, ?_⟩
        · show (θ.mem k.ver).get x = g'.get x
          rw [K.view.get x hx, Wasm.Memory.get_put]
          split
          · rename_i hy0
            by_cases h3 : x - ((θ.atom 0).toNat - k.need + j) < z.toNat
            · refine absurd (show Scr θ k.need k.offs x from ⟨by omega, by omega, fun o ho => ?_⟩) hx
              have := List.all_eq_true.mp g3 o ho
              simp only [Bool.or_eq_true, decide_eq_true_eq] at this
              omega
            · rw [List.getElem?_eq_none (by omega)]; rfl
          · rfl
        · obtain ⟨p1, p2, p3⟩ := K.spans q hq
          exact ⟨p1, by show _ ≤ g'.size; rw [hzg]; exact p2, p3⟩
        · intro c hc'
          rcases List.mem_append.mp hc' with hc' | hc'
          · have q5 := List.all_eq_true.mp g6 c hc'
            obtain ⟨c0, q1, rfl⟩ := List.mem_map.mp hc'
            obtain ⟨q2, q3⟩ := List.mem_filter.mp q1
            have q3 := of_decide_eq_true q3
            obtain ⟨_, _, q4⟩ := K.cells c0 q2
            refine ⟨by show j + (c0.1 - i) + c0.2.1.bytes ≤ k.need; omega, q5, ?_⟩
            show c0.2.1.value (Ir.nat (Memory.slice g' ((θ.atom 0).toNat - k.need + (j + (c0.1 - i))) c0.2.1.bytes)) = _
            rw [← Nat.add_assoc, slice_within (by omega), hsrc, show (θ.atom 0).toNat - k.need + i + (c0.1 - i) = (θ.atom 0).toNat - k.need + c0.1 by omega]
            exact q4
          obtain ⟨c1, c2⟩ := List.mem_filter.mp hc'
          simp only [Bool.or_eq_true, decide_eq_true_eq] at c2
          obtain ⟨c3, c4, c5⟩ := K.cells c c1
          refine ⟨c3, c4, ?_⟩
          show c.2.1.value (Ir.nat (Memory.slice g' ((θ.atom 0).toNat - k.need + c.1) c.2.1.bytes)) = _
          rw [slice_apart (by rw [hl]; omega)]
          exact c5
    · cases h
  · cases h

theorem bulk_ok {args : List Val} {y : Know × Spot} (E : Enter C.P C.M C.f args m0 a0) (hb : C.P.mod.body? C.wf = some C.body)
    (R : Rel C own m0 a0 rest θ k p w s a) (h : bulk C k w = some y) :
    ∃ a', move C.P a = some a' ∧ Rel C own m0 a0 rest θ y.1 p y.2 s a' := by
  unfold bulk at h
  split at h
  · rename_i h1
    cases h
    exact fill_ok E hb R h1
  · cases h1 : copies C k w with
    | some z => rw [h1] at h; cases h; exact copy_ok E hb R h1
    | none => rw [h1] at h; exact shift_ok E hb R h

end WasmLeaf.Path

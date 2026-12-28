import WasmLeaf.CallSound
import WasmLeaf.CallHeld

set_option autoImplicit false

namespace WasmLeaf.Path

open Wasm (LoadOp StoreOp Memory Value ValTy Instr)
open Ir (World Mem Val FnId Ty Types Region Vid Dest IT)
open Leaf (Turn Goes FnSim)

theorem Knows.fresh {θ θ' : Env} {g g' : Memory} {k : Know} (K : Knows θ g k) (S : Same k.atoms k.ver θ θ') (c : inK k = true)
    (hz : g.size ≤ g'.size) (h32 : g'.size ≤ 2 ^ 32) (hm : θ'.mem (k.ver + 1) = g') (n : Nat) (cs : List (Nat × LoadOp × SV))
    (hc : ∀ c ∈ cs, c.1 + c.2.1.bytes ≤ k.need ∧ apartFrom k.offs c.1 c.2.1.bytes = true ∧
      c.2.1.value (Ir.nat (g'.slice ((θ.atom 0).toNat - k.need + c.1) c.2.1.bytes)) = val θ' c.2.2) :
    Knows θ' g' { k with ver := k.ver + 1, atoms := n, cells := cs } := by
  unfold inK at c
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  obtain ⟨⟨⟨c0, c1⟩, c2⟩, c3⟩ := c
  have hb := K.base
  refine ⟨S.facts c1 K.facts, ⟨by show (θ'.mem (k.ver + 1)).size = _; rw [hm], fun x _ => by show (θ'.mem (k.ver + 1)).get x = _; rw [hm]⟩,
    S.spans c0 c2 hz K.spans, h32, ?_, ?_⟩
  · show k.need ≤ (θ'.atom 0).toNat ∧ (θ'.atom 0).toNat ≤ g'.size ∧ (θ'.atom 0).toNat < 2 ^ 32
    rw [S.atom 0 c0]
    exact ⟨hb.1, Nat.le_trans hb.2.1 hz, hb.2.2⟩
  · intro c hc'
    obtain ⟨h1, h2, h3⟩ := hc c hc'
    refine ⟨h1, h2, ?_⟩
    show c.2.1.value (Ir.nat (g'.slice ((θ'.atom 0).toNat - k.need + c.1) c.2.1.bytes)) = _
    rw [S.atom 0 c0]
    exact h3

theorem load_slice {g : Memory} {a n v : Nat} (h : g.load a n = some v) : Ir.nat (g.slice a n) = v := by
  unfold Wasm.Memory.load at h
  split at h
  · exact Option.some.inj h
  · cases h

variable {C : Ctx} {W : World} {own : List Region} {m0 : Mem} {a0 : Wasm.State} {rest : List Wasm.Frame} {θ : Env} {k : Know} {p : Pt} {w : Spot}
variable {s : Ir.State} {a : Wasm.State}

theorem callB_ok {n : Nat} (hn : 1 ≤ n) {args : List Val} {Q : Ir.State → Wasm.State → Prop} {e : Know × Pt × Spot} {fi : Ir.Frame}
    {g : FnId} {res : Option Vid} {as : List Arg} (E : Enter C.P C.M C.f args m0 a0)
    (F : Above C.P C.M C.f) (hb : C.P.mod.body? C.wf = some C.body)
    (hq : (C.P.asks C.wf w.pc).isNone = true) (R : Rel C own m0 a0 rest θ k p w s a) (hs : s.frames = [fi]) (H : Here C.f own θ p fi)
    (he : EffAt W C.M own θ fi s.mem (.call g res as)) (h : overB C k p w (.call g res as) = some e)
    (hQ : ∀ θ' s' a', Rel C own m0 a0 rest θ' e.1 e.2.1 e.2.2 s' a' → Q s' a') :
    Turn (sized C.P C.M n) W C.M (callsOf C.M) C.f args m0 a0 Q s a := by
  have hs : s = ⟨[fi], s.mem⟩ := by cases s; cases hs; rfl
  obtain ⟨b, i, h1, h2, h3, h4, h5, h6⟩ := he
  unfold overB at h
  dsimp only at h
  split at h
  · rename_i wg hd hi hh
    split at h
    · rename_i t0 st t h7 hr
      split at h
      · rename_i j sh hfo h9
        obtain ⟨⟨g1, g2, g3, g4, g5, g7, g8, g9, g10, g11, g12, g13, g14, c5'⟩, rfl⟩ := of_guard h
        obtain ⟨hd', b0, tf, c0, Cal⟩ := callee_sound g1
        have e0 : hd' = hd := by have := Cal.head; rw [hh] at this; exact (Option.some.inj this).symm
        subst e0
        rcases ir_call (W := W) (rest := []) (m := s.mem) h1 h2 h3 hh Cal.block (by rw [← h5, g2]) with ⟨q, hw⟩ | ⟨hA, hO⟩
        · rw [← hs] at hw
          exact .wrong (C := sized C.P C.M n) q a hw (.here _)
        · have hbs := R.knows.base
          have hsp := R.at_sp
          have htp := R.top
          have hstk := popS_ok R.knows.based h7
          have hargs : Args C.P C.M.tab.types a.mem (sp a) hd'.params (i.args.map (Ir.opnd W.toFixed C.M.tab fi.env)) ((flat as).map (val θ)) := takeK_ok g3 h6
          have hadr := (fo_ok hbs.1 hbs.2.2 hfo).1
          have hout : eval θ t0.tm = BitVec.ofNat 64 (sp a + j) := by
            refine BitVec.eq_of_toNat_eq ?_
            rw [BitVec.toNat_ofNat, hadr, hsp]
            omega
          let vs : List Value := .i64 (BitVec.ofNat 64 (sp a + j)) :: (flat as).map (val θ)
          have hret : byArea C.M.tab.types hd'.ret = true := by rw [hr]; exact g4
          have hosz : outSize C.M.tab.types hd'.ret = 16 := by rw [hr]; exact g9
          have hsent : Sent C.P C.M.tab.types a.mem (sp a) hd' (i.args.map (Ir.opnd W.toFixed C.M.tab fi.env)) vs := by
            unfold Sent
            rw [ite_eq_left hret]
            exact ⟨_, _, rfl, hargs⟩
          obtain ⟨new, T⟩ := Cal.target hsent
          have hpl : ∀ r ∈ own, ∃ p ∈ k.offs, r.base.toNat = sp a + p.1 ∧ r.size = p.2 := by
            intro r hr'
            rw [R.mine] at hr'
            obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hr'
            have := R.offs o ho
            refine ⟨o, ho, ?_, rfl⟩
            show (BitVec.ofNat 64 _).toNat = _
            rw [BitVec.toNat_ofNat, hsp]
            omega
          have S := Cal.sends (f := C.f) (m := s.mem) (a0 := a0) hsent hO
            (out_home E R.keeps hh hpl (by rw [hosz]; exact g11) (by rw [hosz, hsp]; omega))
          have hst : (frameOf θ C.wf C.ar w).stack = vs.reverse ++ st.map (val θ) := by
            show w.stack.map (val θ) = _
            rw [hstk, List.map_cons, val64 g7, hout, List.reverse_cons, List.map_reverse, List.append_assoc]
            rfl
          rw [← hs] at hA
          refine turn_call hn E (.here _) hA H.fn ?_ (.here _) R.keeps R.left S Cal.fn (R.at hb hq hi) T hst ?_
          · refine Array.mem_toList_iff.mpr ?_
            have := calleesOf_mem h1 h2 h3
            rwa [H.fn] at this
          · intro v m' b' B
            have B1 := B.result hh
            have hbz : b'.mem.size ≤ 2 ^ 32 := B.keeps.mem.size.2
            unfold closed at g5
            simp only [Bool.and_eq_true] at g5
            obtain ⟨⟨⟨c1, c3⟩, c4⟩, c5⟩ := g5
            have hk0 : 0 < k.atoms := by
              unfold inK at c1
              simp only [Bool.and_eq_true, decide_eq_true_eq] at c1
              exact c1.1.1.1
            have hhome : ∀ y, Scr θ k.need k.offs y → (y < sp a + j ∨ sp a + j + 16 ≤ y) → b'.mem.get y = a.mem.get y := by
              intro y hy hy2
              have e1 : (BitVec.ofNat 64 y).toNat = y := by rw [BitVec.toNat_ofNat]; have := hy.2.1; omega
              have e2 : b'.mem.fn (BitVec.ofNat 64 y) = a.mem.fn (BitVec.ofNat 64 y) := by
                refine B.home _ ⟨by rw [e1]; have := hy.1; omega, by rw [e1]; have := hy.2.1; omega⟩ (fun r hr => ?_) ?_
                · cases h11 : r.has (BitVec.ofNat 64 y) 1 with
                  | false => rfl
                  | true => have := (R.clear E F r hr _ h11).1; rw [e1] at this; exact absurd hy this
                · rintro ⟨hd2, o, k1, k2, k3, i, hi, k4⟩
                  rw [hh] at k1
                  cases k1
                  cases k3
                  rw [hosz] at hi
                  have k5 := congrArg BitVec.toNat k4
                  rw [e1, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at k5
                  omega
              have hz := B.size
              unfold Wasm.Memory.fn at e2
              rw [e1, ite_eq_left (by have := hy.2.1; omega), ite_eq_left (by have := hy.2.1; omega)] at e2
              have e3 := congrArg BitVec.toNat (Option.some.inj e2)
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt8.toNat_lt _), Nat.mod_eq_of_lt (UInt8.toNat_lt _)] at e3
              exact UInt8.toNat_inj.mp e3
            have B2 := B.left.trans R.left
            have B3 : ∃ v gs, a0.globals = .i32 v :: gs ∧ b'.globals = .i32 (lo (eval θ (frT k.need 0))) :: gs := by
              obtain ⟨v, gs, x1, x2⟩ := R.globals
              exact ⟨v, gs, x1, B.globals.trans x2⟩
            rw [hr] at B1
            cases v with
            | none => exact B1.elim
            | some x =>
              have B1 : if _ then _ else _ := B1
              rw [ite_eq_left g4] at B1
              obtain ⟨B4, xa, B5, B6⟩ := B1
              cases B5
              have hxa : (BitVec.ofNat 64 (sp a + j)).toNat = sp a + j := by rw [BitVec.toNat_ofNat, hsp]; omega
              have hbig := B.size
              obtain ⟨u1, u2, l1, l2, hrep⟩ := B6.pair g8 g9 (by rw [hxa, hsp]; omega) hbz
              rw [hxa] at l1 l2
              let ws : List Value := [.i64 u1, .i64 u2]
              let θ' : Env := ⟨fun n => if n < k.atoms then θ.atom n else bitsV (ws.getD (n - k.atoms) (.i32 0)),
                fun v => if v = k.ver + 1 then b'.mem else θ.mem v⟩
              have S : Same k.atoms k.ver θ θ' := ⟨fun n hn => by
                show (if n < k.atoms then θ.atom n else _) = _
                rw [ite_eq_left hn], fun v hv => by
                show (if v = k.ver + 1 then b'.mem else θ.mem v) = _
                rw [ite_eq_right (by omega)]⟩
              have hat : Atoms θ' k.atoms ws := atoms_ok fun j y hy => by
                show (if k.atoms + j < k.atoms then _ else bitsV (ws.getD (k.atoms + j - k.atoms) (.i32 0))) = _
                rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, hy]
                rfl
              obtain ⟨B7, _⟩ := rep_is h9 hrep hat
              have h00 : θ'.atom 0 = θ.atom 0 := S.atom 0 hk0
              have hfi : ({ fi.after none none with env := Ir.give (fi.after none none).env (Ir.dest i.res false) (some x) } : Ir.Frame) = fi.after res (some x) := by
                rw [h4]
                cases res <;> rfl
              refine hQ θ' _ b' ⟨⟨_, rfl, ?_⟩, ?_, B2, by rw [h00]; exact R.top, fun hb => ⟨Nat.lt_of_lt_of_le (R.area hb).1 (Nat.le_add_right _ _), fun fr hf => by rw [S.atom 1 (R.area hb).1]; exact (R.area hb).2 fr hf⟩, globals_same h00 B3, by rw [R.mine]; unfold slotsAt; dsimp only; rw [h00], R.offs, R.cap, B.keeps, ?_⟩
              · rw [hfi]
                have H' : Here C.f own θ' { p with big := [] } fi := ⟨H.fn, H.blk, H.pos, H.slots, S.env c3 H.env, bigNone⟩
                exact H'.next (d := res) (a := some (sh, _)) (v := some x) B7
              · refine B4.trans ?_
                unfold frameOf Spot.go
                dsimp only
                rw [S.vals c4, S.vals c5']
              · refine R.knows.fresh S c1 B.size hbz ?_ _ _ ?_
                · show (if k.ver + 1 = k.ver + 1 then b'.mem else _) = _
                  rw [ite_eq_left rfl]
                · intro c hc
                  rw [← hsp]
                  rcases List.mem_cons.mp hc with rfl | hc
                  · refine ⟨by show j + 8 ≤ _; omega, g12, ?_⟩
                    show Value.i64 (BitVec.ofNat 64 (Ir.nat (b'.mem.slice (sp a + j) 8))) = .i64 (θ'.atom k.atoms)
                    rw [load_slice l1, BitVec.ofNat_toNat, BitVec.setWidth_eq, hat.1]
                    rfl
                  · rcases List.mem_cons.mp hc with rfl | hc
                    · refine ⟨by show j + 8 + 8 ≤ _; omega, g13, ?_⟩
                      show Value.i64 (BitVec.ofNat 64 (Ir.nat (b'.mem.slice (sp a + (j + 8)) 8))) = .i64 (θ'.atom (k.atoms + 1))
                      rw [← Nat.add_assoc, load_slice l2, BitVec.ofNat_toNat, BitVec.setWidth_eq, hat.2.1]
                      rfl
                    · unfold spared at hc
                      obtain ⟨hc1, hc2⟩ := List.mem_filter.mp hc
                      have hc2 := of_decide_eq_true hc2
                      obtain ⟨z1, z2, z3⟩ := R.knows.cells c hc1
                      refine ⟨z1, z2, ?_⟩
                      have e : b'.mem.slice (sp a + c.1) c.2.1.bytes = a.mem.slice (sp a + c.1) c.2.1.bytes := by
                        unfold Memory.slice
                        refine List.map_congr_left fun q hq => ?_
                        have hq := List.mem_range.mp hq
                        have := cell_scr hbs.1 z1 z2 hq
                        rw [← hsp] at this
                        exact hhome _ this (by omega)
                      rw [e, hsp, z3]
                      have c8 := c1
                      unfold inK at c8
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at c8
                      unfold val
                      rw [S.eval (List.all_eq_true.mp c8.2 c hc1)]
      · cases h
    · cases h
  · cases h

end WasmLeaf.Path

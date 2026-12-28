import WasmLeaf.CallMake

set_option autoImplicit false

namespace WasmLeaf.Path

open Wasm (LoadOp StoreOp Memory Value ValTy Instr)
open Ir (World Mem Val FnId Ty Types Region Vid Dest IT)
open Leaf (Turn Goes FnSim)

variable {θ : Env}

theorem of_guard2 {α : Type} {p : Prop} [Decidable p] {x : Option α} {y : α} (h : (if p then x else none) = some y) : p ∧ x = some y := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; exact ⟨hp, h⟩
  · rw [ite_eq_right hp] at h; cases h

theorem image_slice {g : Memory} {bs : List UInt8} {x : BitVec 64} (h : g.slice x.toNat bs.length = bs) (hz : x.toNat + bs.length ≤ g.size)
    (h32 : g.size ≤ 2 ^ 32) : ImageAt g (Ir.cells bs) x := by
  intro j b hj
  unfold Ir.cells at hj
  rw [List.getElem?_map] at hj
  obtain ⟨c, h1, h2⟩ := Option.map_eq_some_iff.mp hj
  cases h2
  have hlt : j < bs.length := (List.getElem?_eq_some_iff.mp h1).1
  have e1 : (x + BitVec.ofNat 64 j).toNat = x.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  unfold Wasm.Memory.fn
  rw [e1, ite_eq_left (by omega)]
  have h3 := h1
  rw [← h] at h3
  unfold Memory.slice at h3
  rw [List.getElem?_map, List.getElem?_range hlt] at h3
  cases h3
  rfl

theorem sameL_ok {n : Nat} (B : Based θ n) : ∀ {as bs : List SV}, sameL n as bs = true → as.map (val θ) = bs.map (val θ)
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: as, b :: bs, h => by
    unfold sameL at h
    rw [Bool.and_eq_true] at h
    rw [List.map_cons, List.map_cons, sameS_ok B h.1, sameL_ok B h.2]

variable {C : Ctx} {W : World} {own : List Region} {m0 : Mem} {a0 : Wasm.State} {rest : List Wasm.Frame} {k : Know} {p : Pt} {w : Spot}
variable {s : Ir.State} {a : Wasm.State}

theorem made_rep {T : Types} {P : Prog} {g : Memory} (K : Knows θ g k) {t : Ty} {as : List Arg} {xs : List Val} {s : SV} {top : Nat}
    (ht : top = (θ.atom 0).toNat - k.need) (h : madeOk T k t as s = true) (hx : Ars θ as xs) (hok : T.ok t (.agg xs)) :
    Rep T g t (.agg xs) [val θ s] ∧ Apart P T top t [val θ s] := by
  unfold madeOk at h
  split at h
  · rename_i j fs hfo hfs
    rw [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h, hp⟩ := h
    obtain ⟨g1, g2, g3, g4, g5⟩ := of_decide_eq_true h
    have hbs := K.base
    have hz := K.size
    have hadr := (fo_ok hbs.1 hbs.2.2 hfo).1
    obtain ⟨bs, e1, e2, e3⟩ := struct_bytes (g := g) (A := (θ.atom 0).toNat - k.need) K.based (fun c hc => (K.cells c hc).2.2) g5 hfs hp hx
    refine ⟨⟨hok, ?_⟩, ?_⟩
    · rw [g2]
      refine ⟨_, by rw [val64 g1], by omega, ?_⟩
      rw [e2]
      exact image_slice (by rw [hadr]; exact e3) (by omega) hz
    · intro x _ hv i hi
      rw [val64 g1] at hv
      cases hv
      intro hb
      have := hb.2
      rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega
  · cases h

theorem takeM_ok (hL : Placed C.P W) {g : Memory} (K : Knows θ g k) {top : Nat} (ht : top = (θ.atom 0).toNat - k.need) {h : Held} {r : Ir.Env} {xs : List Val}
    (hE : EnvOk θ h.pt.env r) (hr : r[h.reg]? = some (.agg xs)) (hx : Ars θ h.parts xs) :
    ∀ {ts : List Ty} {os : List Ir.Opnd} {vs : List SV}, takeM C k h ts os vs = true →
      (∀ (i t : Nat) (v : Val), ts[i]? = some t → (os.map (Ir.opnd W.toFixed C.M.tab r))[i]? = some v → C.M.tab.types.ok t v) →
      Args C.P C.M.tab.types g top ts (os.map (Ir.opnd W.toFixed C.M.tab r)) (vs.map (val θ)) := by
  intro ts
  induction ts with
  | nil =>
    intro os vs h1 _
    cases os with
    | cons _ _ => cases h1
    | nil => cases vs with
      | cons _ _ => cases h1
      | nil => rfl
  | cons t ts ih =>
    intro os vs h1 h2
    cases os with
    | nil => cases h1
    | cons o os =>
      have h3 := h2 0 t _ rfl rfl
      have h4 : ∀ (i t : Nat) (v : Val), ts[i]? = some t → (os.map (Ir.opnd W.toFixed C.M.tab r))[i]? = some v → C.M.tab.types.ok t v :=
        fun i t v h5 h6 => h2 (i + 1) t v h5 h6
      unfold takeM at h1
      split at h1
      · rename_i ho
        cases vs with
        | nil => cases h1
        | cons s vs =>
          dsimp only at h1
          rw [Bool.and_eq_true] at h1
          have e : Ir.opnd W.toFixed C.M.tab r o = .agg xs := by
            rw [ho]
            show Ir.Env.val r h.reg = _
            unfold Ir.Env.val
            rw [Std.TreeMap.getD_eq_getD_getElem?, hr]
            rfl
          rw [e] at h3
          obtain ⟨h5, h6⟩ := made_rep (P := C.P) K ht h1.1 hx h3
          refine ⟨[val θ s], vs.map (val θ), rfl, ?_, h6, ih h1.2 h4⟩
          show Rep _ _ _ (Ir.opnd W.toFixed C.M.tab r o) _
          rw [e]
          exact h5
      · split at h1
        · rename_i y hy
          rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
          obtain ⟨⟨h5, h6⟩, h7⟩ := h1
          have h8 := opndP_ok (F := W.toFixed) hL.fits hE hy
          refine ⟨y.2.map (val θ), (vs.drop y.2.length).map (val θ), ?_, kind_rep h5 h8 g, ?_, ih h7 h4⟩
          · rw [sameL_ok K.based h6, ← List.map_append, List.take_append_drop]
          · intro x hx'
            rw [kind_shape h5] at hx'
            exact absurd hx' not_area
        · cases h1

theorem held_ok (hL : Placed C.P W) {fi : Ir.Frame} {m : Mem} (H : Here C.f own θ p fi) {h : Held} (hh : held C p = some h) :
    ∃ fi1 xs b i, Ir.Runs W C.M ⟨[fi], m⟩ [] ⟨[fi1], m⟩ ∧ Ars θ h.parts xs ∧ fi1.env[h.reg]? = some (.agg xs) ∧ Here C.f own θ h.pt fi1 ∧
      C.M.block? fi1.fn fi1.blk = some b ∧ b.insts[fi1.pos]? = some i ∧ i.op = .call h.callee ∧ i.res = h.res ∧ i.args = h.args := by
  unfold held at hh
  split at hh
  · cases hh
  · rename_i b hb
    split at hh
    · rename_i i i2 hi hi2
      split at hh
      · rename_i g r as h1 h2 h3 h6
        cases hh
        rw [← H.fn, ← H.blk] at hb
        rw [← H.pos] at hi hi2
        have ha := opndsP_ok (F := W.toFixed) hL.fits H.env h6
        let xs := i.args.map (Ir.opnd W.toFixed C.M.tab fi.env)
        have hne : i.op ≠ .slot := by rw [h1]; exact fun e => (nomatch e)
        have hrun := runs_inst (W := W) (rest := []) (m := m) (r := fun _ => 0) (v := some (.agg xs)) (m' := m) hb hi hne (by rw [h1]; rfl)
        rw [h3] at hrun
        refine ⟨_, xs, b, i2, hrun, ha, ?_, ⟨H.fn, H.blk, ?_, H.slots, envOk_drop H.env r _, bigNone⟩, hb, hi2, h2, rfl, rfl⟩
        · show (fi.env.insert r (.agg xs))[r]? = _
          simp
        · show fi.pos + 1 = p.pos + 1
          rw [H.pos]
      · cases hh
    · cases hh

theorem hand_ok {n : Nat} (hn : 1 ≤ n) (hL : Placed C.P W) {args : List Val} {Q : Ir.State → Wasm.State → Prop} {e : Know × Pt × Spot} {fi : Ir.Frame}
    {h : Held} (E : Enter C.P C.M C.f args m0 a0) (F : Above C.P C.M C.f) (hb : C.P.mod.body? C.wf = some C.body)
    (hq : (C.P.asks C.wf w.pc).isNone = true) (R : Rel C own m0 a0 rest θ k p w s a) (hs : s.frames = [fi]) (H : Here C.f own θ p fi)
    (hh : held C p = some h) (hx : overM C k w h = some e)
    (hQ : ∀ θ' s' a', Rel C own m0 a0 rest θ' e.1 e.2.1 e.2.2 s' a' → Q s' a') :
    Turn (sized C.P C.M n) W C.M (callsOf C.M) C.f args m0 a0 Q s a := by
  have hs : s = ⟨[fi], s.mem⟩ := by cases s; cases hs; rfl
  obtain ⟨fi1, xs, b, i, hrun, hars, hreg, H1, h1, h2, h3, h4, h5⟩ := held_ok (m := s.mem) hL H hh
  rw [← hs] at hrun
  unfold overM at hx
  split at hx
  · rename_i wg hd hi hhd
    split at hx
    · rename_i n0 _
      obtain ⟨⟨g1, g2, g3, g4, g5, g6⟩, h8⟩ := of_guard2 hx
      have R1 : Rel C own m0 a0 rest θ k h.pt w ⟨[fi1], s.mem⟩ a :=
        ⟨⟨fi1, rfl, H1⟩, R.frames, R.left, R.top, R.area, R.globals, R.mine, R.offs, R.cap, R.keeps, R.knows⟩
      refine turn_before (C := sized C.P C.M n) hrun (.here _) ?_
      refine call_core hn E F hb hq R1 rfl H1 h1 h2 h3 h4 hi hhd g1 (by rw [h5]; exact g2) g4 g5 g6 (vs := (w.stack.take n0).reverse) (st := w.stack.drop n0) ?_ ?_ ?_ h8 hQ
      · rw [List.map_reverse, List.reverse_reverse, ← List.map_append, List.take_append_drop]
      · rintro ⟨hd2, k1, _, k2⟩
        rw [hhd] at k1
        cases k1
        rw [h5] at k2 ⊢
        exact takeM_ok hL R.knows R.at_sp H1.env hreg hars g3 k2
      · have c5 : inS k.atoms k.ver w.stack = true := by
          unfold closed at g5; simp only [Bool.and_eq_true] at g5; exact g5.2
        exact List.all_eq_true.mpr fun z hz => List.all_eq_true.mp c5 z (List.mem_of_mem_drop hz)
    · cases hx
  · cases hx

end WasmLeaf.Path

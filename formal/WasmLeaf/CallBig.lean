import WasmLeaf.CallHand

set_option autoImplicit false

namespace WasmLeaf.Path

open Ir (World Mem Val FnId Ty Types Region Vid Dest IT)

variable {θ : Env} {C : Ctx} {W : World} {own : List Region} {p : Pt}

theorem bigOf_ok {r : Ir.Env} (B : BigOk θ p.big r) {v : Vid} {b : Big} (h : bigOf p v = some b) : IsBig θ b (r.val v) := by
  unfold bigOf at h
  obtain ⟨e, h1, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨x, h2, h3⟩ := B e (List.mem_of_find?_eq_some h1)
  have h4 := List.find?_some h1
  rw [beq_iff_eq] at h4
  rw [h4] at h2
  unfold Ir.Env.val
  rw [Std.TreeMap.getD_eq_getD_getElem?, h2]
  exact h3

theorem ars_at : ∀ {as : List Arg} {xs : List Val} {n : Nat} {a : Arg}, Ars θ as xs → as[n]? = some a → ∃ x, xs[n]? = some x ∧ Is θ a.1 x a.2
  | [], _, _, _, _, h => by cases h
  | _ :: _, [], _, _, h, _ => h.elim
  | _ :: _, x :: _, 0, _, h, e => by cases e; exact ⟨x, rfl, h.1⟩
  | _ :: as, _ :: xs, n + 1, _, h, e => ars_at (as := as) (xs := xs) (n := n) h.2 (by rw [List.getElem?_cons_succ] at e; exact e)

theorem index_ok {F : Ir.Fixed} {B : Ir.Tables} {r : Ir.Env} {o : Ir.Opnd} {n : Nat} (h : index B.types o = some n) : (Ir.opnd F B r o).toInt.toNat = n := by
  unfold index at h
  split at h
  · cases h; rfl
  · rename_i z t
    split at h
    · rename_i it hk
      cases h
      show ((B.types.key t).val z).toInt.toNat = _
      rw [(kind_int hk).2.2 z]
      rfl
    · cases h
  · cases h

theorem split_wide {al ah bl bh : Nat} (h1 : al < 2 ^ 32) (h2 : ah < 2 ^ 32) (h3 : bl < 2 ^ 32) (h4 : bh < 2 ^ 32) :
    (((ah * bh % 2 ^ 64 + al * bh % 2 ^ 64 / 2 ^ 32) % 2 ^ 64 + ah * bl % 2 ^ 64 / 2 ^ 32) % 2 ^ 64 +
      ((al * bl % 2 ^ 64 / 2 ^ 32 + al * bh % 2 ^ 64 % 2 ^ 32) % 2 ^ 64 + ah * bl % 2 ^ 64 % 2 ^ 32) % 2 ^ 64 / 2 ^ 32) % 2 ^ 64 =
      (ah * 2 ^ 32 + al) * (bh * 2 ^ 32 + bl) / 2 ^ 64 := by
  have e : (ah * 2 ^ 32 + al) * (bh * 2 ^ 32 + bl) = ah * bh * 2 ^ 64 + (al * bh + ah * bl) * 2 ^ 32 + al * bl := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.add_mul, show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by decide]
    ac_rfl
  have b : ∀ {x y : Nat}, x < 2 ^ 32 → y < 2 ^ 32 → x * y ≤ (2 ^ 32 - 1) * (2 ^ 32 - 1) := fun hx hy => Nat.mul_le_mul (by omega) (by omega)
  have b0 := b h1 h3
  have b1 := b h1 h4
  have b2 := b h2 h3
  have b3 := b h2 h4
  rw [e]
  generalize al * bl = p0 at *
  generalize al * bh = p1 at *
  generalize ah * bl = p2 at *
  generalize ah * bh = p3 at *
  omega

theorem low_mask (x : W64) : (x &&& 0xffffffff#64).toNat = x.toNat % 2 ^ 32 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

theorem wide_eval (a b : Tm) : (eval θ (wideHi a b)).toNat = (eval θ a).toNat * (eval θ b).toNat / 2 ^ 64 := by
  have hA := (eval θ a).isLt
  have hB := (eval θ b).isLt
  have sh : ∀ x : W64, (x >>> ((32#64).toNat % 64)).toNat = x.toNat / 2 ^ 32 := fun x => by
    rw [BitVec.toNat_ushiftRight]
    exact Nat.shiftRight_eq_div_pow ..
  unfold wideHi
  simp only [mkBin_eval, binV, tot, Wasm.IntBin.eval, eval, BitVec.toNat_add, BitVec.toNat_mul, low_mask, sh]
  rw [split_wide (Nat.mod_lt _ (by decide)) (by omega) (Nat.mod_lt _ (by decide)) (by omega)]
  congr 2 <;> omega

theorem wide_ok {a b : Tm} {x y : Int} (ha : IsInt ⟨false, 64⟩ θ a x) (hb : IsInt ⟨false, 64⟩ θ b y) :
    IsInt ⟨false, 64⟩ θ (wideHi a b) ((IT.mk false 64).wrap (x * y / 2 ^ 64)) ∧ IsInt ⟨false, 64⟩ θ (mkBin .i64 .mul a b) ((IT.mk false 64).wrap (x * y)) := by
  have hx := (fits_range (.inr (.inr (.inr rfl))) ha.fits).2 rfl
  have hy := (fits_range (.inr (.inr (.inr rfl))) hb.fits).2 rfl
  simp only [ite_true] at hx hy
  have ea : eval θ a = BitVec.ofInt 64 x := ha.ev
  have eb : eval θ b = BitVec.ofInt 64 y := hb.ev
  obtain ⟨X, rfl⟩ := Int.eq_ofNat_of_zero_le hx.1
  obtain ⟨Y, rfl⟩ := Int.eq_ofNat_of_zero_le hy.1
  have hX : X < 2 ^ 64 := by omega
  have hY : Y < 2 ^ 64 := by omega
  rw [BitVec.ofInt_natCast] at ea eb
  have ta : (eval θ a).toNat = X := by rw [ea, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hX]
  have tb : (eval θ b).toNat = Y := by rw [eb, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hY]
  have h64 : Size (IT.mk false 64).bits := .inr (.inr (.inr rfl))
  have cg : ∀ n : Nat, canon 64 ((IT.mk false 64).wrap (n : Int)) = BitVec.ofNat 64 n := by
    intro n
    unfold canon IT.wrap IT.rep
    simp only [Bool.false_eq_true, false_and, ite_false, ite_true]
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  refine ⟨⟨wrap_fits h64 _, ?_⟩, ⟨wrap_fits h64 _, ?_⟩⟩
  · have e : (X : Int) * Y / 2 ^ 64 = ((X * Y / 2 ^ 64 : Nat) : Int) := by rw [Int.natCast_ediv, Int.natCast_mul]; rfl
    rw [e]
    show _ = canon 64 _
    rw [cg]
    refine BitVec.eq_of_toNat_eq ?_
    rw [wide_eval, ta, tb, BitVec.toNat_ofNat]
    have h1 : X * Y < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hX hY
    exact (Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul h1)).symm
  · have e : (X : Int) * Y = ((X * Y : Nat) : Int) := by rw [Int.natCast_mul]
    rw [e]
    show _ = canon 64 _
    rw [cg, mkBin_eval]
    refine BitVec.eq_of_toNat_eq ?_
    show (eval θ a * eval θ b).toNat = _
    rw [BitVec.toNat_mul, ta, tb, BitVec.toNat_ofNat]

theorem part_ok (hL : Placed C.P W) {fi : Ir.Frame} {m : Mem} (H : Here C.f own θ p fi) {i : Ir.Inst} {q : Sum Big Arg} (h : part C p i = some q) :
    i.op ≠ .slot ∧ ∃ x, (∀ r, Ir.act W.toFixed C.M.tab m r i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed C.M.tab fi.env)) = .val (some x) m) ∧
      match q with | .inl b => IsBig θ b x | .inr a => Is θ a.1 x a.2 := by
  unfold part at h
  split at h
  · rename_i h1
    obtain ⟨as, h2, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨by rw [h1]; exact fun e => (nomatch e), _, fun r => by rw [h1]; rfl, _, rfl, opndsP_ok (F := W.toFixed) hL.fits H.env h2⟩
  · rename_i h1
    obtain ⟨as, h2, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨by rw [h1]; exact fun e => (nomatch e), _, fun r => by rw [h1]; rfl, _, rfl, opndsP_ok (F := W.toFixed) hL.fits H.env h2⟩
  · rename_i x o h1 h2
    split at h
    · rename_i as n h3 hn
      obtain ⟨a, h4, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨xs, h5, h6⟩ := bigOf_ok H.big h3
      obtain ⟨y, h7, h8⟩ := ars_at h6 h4
      refine ⟨by rw [h1]; exact fun e => (nomatch e), y, fun r => ?_, h8⟩
      rw [h1, h2]
      show (match Ir.Env.val fi.env x with
        | .agg vs => match vs[(Ir.opnd W.toFixed C.M.tab fi.env o).toInt.toNat]? with
          | some v => Ir.Act.val (some v) m
          | none => .trap .bounds
        | _ => .wrong .stuck) = _
      rw [h5, index_ok hn]
      dsimp only
      rw [h7]
    · cases h
  · rename_i o1 o2 h1 h2
    split at h
    · rename_i x y h l h3 h4 h5
      obtain ⟨⟨g1, g2, g3, g4⟩, rfl⟩ := of_guard h
      obtain ⟨z1, a1, x1, x2, x3, _⟩ := opndP_ok (F := W.toFixed) hL.fits H.env h3
      obtain ⟨z2, a2, y1, y2, y3, _⟩ := opndP_ok (F := W.toFixed) hL.fits H.env h4
      cases x2
      cases y2
      obtain ⟨w1, w2⟩ := wide_ok x3 y3
      refine ⟨by rw [h1]; exact fun e => (nomatch e), _, fun r => ?_, [.int _, .int _], rfl, ⟨_, _, rfl, rfl, w1, .inr (.inr (.inr rfl))⟩, ⟨_, _, rfl, rfl, w2, .inr (.inr (.inr rfl))⟩, trivial⟩
      rw [h1, h2]
      unfold Ir.act
      dsimp only
      rw [ite_eq_right (fun e => Bool.noConfusion (e.symm.trans g4))]
      show Ir.Act.val (some (Ir.Total.run C.M.tab.types (i.ty.getD 0) ((i.tys.getD 0 none).getD 0) .mulWide (Ir.opnd W.toFixed C.M.tab fi.env o1) (Ir.opnd W.toFixed C.M.tab fi.env o2))) m = _
      rw [x1, y1]
      unfold Ir.Total.run
      dsimp only
      rw [h5]
      dsimp only
      rw [(kind_int g1).1, (kind_int g2).1, (kind_int g3).1]
      rfl
    · cases h
  · rename_i x h1 h2
    split at h
    · rename_i v as it h3 h4
      obtain ⟨hfit, rfl⟩ := of_guard h
      obtain ⟨xs, h5, h6⟩ := bigOf_ok H.big h3
      refine ⟨by rw [h1]; exact fun e => (nomatch e), .int (v : Int), fun r => ?_, v, _, rfl, rfl, lit_ok hfit, (kind_int h4).2.1⟩
      rw [h1, h2]
      show Ir.Act.val (some (Val.int (Ir.Env.val fi.env x).toInt)) m = _
      rw [h5]
      rfl
    · cases h
  · rename_i v f x h1 h2
    split at h
    · rename_i k as h3
      split at h
      · rename_i hk
        subst hk
        obtain ⟨a, h4, rfl⟩ := Option.map_eq_some_iff.mp h
        obtain ⟨xs, h5, h6⟩ := bigOf_ok H.big h3
        obtain ⟨y, h7, h8⟩ := ars_at h6 h4
        refine ⟨by rw [h1]; exact fun e => (nomatch e), y, fun r => ?_, h8⟩
        rw [h1, h2]
        unfold Ir.act
        dsimp only
        show (match Ir.Env.val fi.env x with
          | .enm k' vs => if k' = k then match vs[f]? with
              | some x => Ir.Act.val (some x) m
              | none => .wrong .stuck
            else _
          | _ => .wrong .stuck) = _
        rw [h5]
        dsimp only
        rw [ite_eq_left rfl, h7]
      · cases h
    · cases h
  · cases h

def IsPart (θ : Env) : Sum Big Arg → Val → Prop
  | .inl b, x => IsBig θ b x
  | .inr a, x => Is θ a.1 x a.2

def Parts (θ : Env) : List (Sum Big Arg) → List Val → Prop
  | [], [] => True
  | q :: qs, x :: xs => IsPart θ q x ∧ Parts θ qs xs
  | _, _ => False

theorem argB_ok (hL : Placed C.P W) {fi : Ir.Frame} (H : Here C.f own θ p fi) {o : Ir.Opnd} {q : Sum Big Arg} (h : argB C p o = some q) :
    IsPart θ q (Ir.opnd W.toFixed C.M.tab fi.env o) := by
  unfold argB at h
  split at h
  · rename_i b h1
    cases h
    split at h1
    · exact bigOf_ok H.big h1
    · cases h1
  · obtain ⟨a, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    exact opndP_ok (F := W.toFixed) hL.fits H.env h1

theorem argsB_ok (hL : Placed C.P W) {fi : Ir.Frame} (H : Here C.f own θ p fi) : ∀ {os : List Ir.Opnd} {qs : List (Sum Big Arg)}, argsB C p os = some qs →
    Parts θ qs (os.map (Ir.opnd W.toFixed C.M.tab fi.env))
  | [], _, h => by cases h; trivial
  | o :: os, _, h => by
    unfold argsB at h
    obtain ⟨q, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨qs, h3, rfl⟩ := Option.map_eq_some_iff.mp h2
    exact ⟨argB_ok hL H h1, argsB_ok hL H h3⟩

theorem bindB_ok : ∀ {ps : List (Vid × Ty)} {qs : List (Sum Big Arg)} {xs : List Val} {e : VEnv × List (Vid × Big)} {r : Ir.Env}, Parts θ qs xs →
    EnvOk θ e.1 r → BigOk θ e.2 r → EnvOk θ (bindB ps qs e).1 (Ir.bind ps xs r) ∧ BigOk θ (bindB ps qs e).2 (Ir.bind ps xs r)
  | [], qs, xs, e, r, _, h1, h2 => by unfold bindB; exact ⟨h1, h2⟩
  | _ :: _, [], [], e, r, _, h1, h2 => ⟨h1, h2⟩
  | _ :: _, [], _ :: _, _, _, h, _, _ => h.elim
  | _ :: _, _ :: _, [], _, _, h, _, _ => h.elim
  | p :: ps, .inl b :: qs, x :: xs, e, r, h, h1, h2 => by
    unfold bindB
    refine bindB_ok (ps := ps) (qs := qs) (xs := xs) (r := r.insert p.1 x) h.2 (envOk_drop h1 p.1 x) fun y hy => ?_
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x, by simp, h.1⟩
    · exact h2.drop p.1 x y hy
  | p :: ps, .inr a :: qs, x :: xs, e, r, h, h1, h2 => by
    unfold bindB
    exact bindB_ok (ps := ps) (qs := qs) (xs := xs) (r := r.insert p.1 x) h.2 (h1.insert h.1) (h2.drop p.1 x)

theorem bigJump_ok (hL : Placed C.P W) {fi : Ir.Frame} {m : Mem} (H : Here C.f own θ p fi) {p' : Pt} {b : Ir.Block}
    (hb : C.M.block? fi.fn fi.blk = some b) (hi : b.insts[fi.pos]? = none) (h : bigJump C p b.term = some p') :
    ∃ fi', Ir.Runs W C.M ⟨[fi], m⟩ [] ⟨[fi'], m⟩ ∧ Here C.f own θ p' fi' := by
  have hs := fun c => at_term (W := W) (rest := []) (m := m) hb hi c
  unfold bigJump at h
  split at h
  · rename_i t e
    split at h
    · cases h
    · split at h
      · rename_i b' qs h1 h2
        cases h
        obtain ⟨h3, h4⟩ := bindB_ok (ps := b'.params) (e := (p.env, p.big)) (argsB_ok hL H h2) H.env H.big
        have hj : ∀ c, Ir.step W.toFixed C.M c ⟨[fi], m⟩ =
            .next ⟨[{ fi with blk := t.blk, pos := 0, env := Ir.bind b'.params (t.args.map (Ir.opnd W.toFixed C.M.tab fi.env)) fi.env }], m⟩ := by
          intro c
          rw [hs c, e]
          show Ir.jump W.toFixed C.M fi [] m t = _
          unfold Ir.jump
          rw [H.fn, h1]
        exact ⟨_, .one (.silent (hj (filled fun _ => 0))), H.fn, rfl, rfl, H.slots, h3, h4⟩
      · cases h
  · cases h

theorem bigStep_ok (hL : Placed C.P W) {fi : Ir.Frame} {m : Mem} (H : Here C.f own θ p fi) {p' : Pt} (h : bigStep C p = some p') :
    ∃ fi', Ir.Runs W C.M ⟨[fi], m⟩ [] ⟨[fi'], m⟩ ∧ Here C.f own θ p' fi' := by
  unfold bigStep at h
  split at h
  · cases h
  · rename_i b hb
    split at h
    · rename_i hi
      rw [← H.fn, ← H.blk] at hb
      rw [← H.pos] at hi
      exact bigJump_ok hL H hb hi h
    · rename_i i hi
      rw [← H.fn, ← H.blk] at hb
      rw [← H.pos] at hi
      split at h
      · rename_i r b hr hp
        cases h
        obtain ⟨h1, x, h2, h3⟩ := part_ok (m := m) hL H hp
        have hrun := runs_inst (W := W) (rest := []) hb hi h1 (h2 fun _ => 0)
        rw [hr] at hrun
        refine ⟨_, hrun, H.fn, H.blk, ?_, H.slots, envOk_drop H.env r x, ?_⟩
        · show fi.pos + 1 = p.pos + 1
          rw [H.pos]
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · refine ⟨x, ?_, h3⟩
            show (fi.env.insert r x)[r]? = _
            simp
          · exact H.big.drop r x e he
      · rename_i r a hr hp
        cases h
        obtain ⟨h1, x, h2, h3⟩ := part_ok (m := m) hL H hp
        have hrun := runs_inst (W := W) (rest := []) hb hi h1 (h2 fun _ => 0)
        rw [hr] at hrun
        exact ⟨_, hrun, H.keep (d := some r) (a := some a) (v := some x) h3⟩
      · cases h

end WasmLeaf.Path

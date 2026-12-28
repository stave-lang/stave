import X64Leaf.Sim.MemBase
import X64Leaf.Sim.Accept

set_option autoImplicit false

namespace X64Leaf.Sim

open X64 (MemFn Width Exec)
open A64Leaf (SymExpr SymCond SymEnv SymWrite SymRead SymWriteIr evalSymExpr evalSymCond simpConst applyMemWrite
  CanonIntsOk)

theorem irCount_frame {w : SymWrite} {ws : List SymWrite} (h : w.space = .frame) :
    irCount (w :: ws) = irCount ws := by
  unfold irCount; rw [A64Leaf.symWriteIr_cons_frame w ws h]

theorem irCount_ir {w : SymWrite} {ws : List SymWrite} (h : w.space = .irMem) :
    irCount (w :: ws) = irCount ws + 1 := by
  unfold irCount; rw [A64Leaf.symWriteIr_cons_irMem w ws h]; rfl

theorem writesOk_ir {X : Ctx} {ρ : SymEnv} {w : SymWrite} {ws : List SymWrite} (hs : w.space = .irMem)
    (h : WritesOk X ρ (w :: ws)) : WritesOk X ρ ws ∧ IrWriteOk X ρ w (irCount ws) := by
  simp only [WritesOk, hs] at h; exact h

theorem writesOk_frame {X : Ctx} {ρ : SymEnv} {w : SymWrite} {ws : List SymWrite} (hs : w.space = .frame)
    (h : WritesOk X ρ (w :: ws)) :
    WritesOk X ρ ws ∧ X.L.frameSpan.contains (evalSymExpr ρ w.addr) w.mw.bytes = true := by
  simp only [WritesOk, hs] at h; exact h

theorem writesOk_suffix {X : Ctx} {ρ : SymEnv} {ws ws' : List SymWrite} (h : ws <:+ ws')
    (hw : WritesOk X ρ ws') : WritesOk X ρ ws := by
  obtain ⟨t, rfl⟩ := h
  induction t with
  | nil => exact hw
  | cons w t ih => exact ih hw.1

theorem LogOk.mono {X : Ctx} {ρ : SymEnv} {ss ss' : SymState} (h : LogOk X ρ ss')
    (hw : ss.writes <:+ ss'.writes) (hr : ss.reads <:+ ss'.reads) : LogOk X ρ ss :=
  ⟨writesOk_suffix hw h.writes, fun r hm => h.reads r (hr.mem hm)⟩

theorem LogOk.same {X : Ctx} {ρ : SymEnv} {ss ss' : SymState} (h : LogOk X ρ ss')
    (hw : ss'.writes = ss.writes) (hr : ss'.reads = ss.reads) : LogOk X ρ ss :=
  ⟨hw ▸ h.writes, hr ▸ h.reads⟩

theorem mem_keep : KeepMem := by
  intro X ρ base ws henv
  induction ws with
  | nil =>
    intro _
    refine ⟨henv.code, henv.frame, fun x _ => ?_⟩
    change base x = ρ.memAt 0 x
    rw [henv.zero]
  | cons w ws ih =>
    intro hw
    cases hs : w.space with
    | irMem =>
      obtain ⟨hws, hok⟩ := writesOk_ir hs hw
      have hk := ih hws
      refine ⟨fun i hi => ?_, fun i hi => apply_mapped _ _ _ (hk.frame i hi), fun x hx => ?_⟩
      · rw [← hk.code i hi]
        exact A64Leaf.applyMemWrite_byte_other _ _ _ _ _ (fun j hj => hok.code j hj i hi)
      · rw [irCount_ir hs, hok.next]
        exact apply_at_congr _ _ _ (hk.off x hx)
    | frame =>
      obtain ⟨hws, hin⟩ := writesOk_frame hs hw
      have hk := ih hws
      have hoff : ∀ x, X.L.frameSpan.contains x 1 = false →
          applySymWrites ρ base (w :: ws) x = applySymWrites ρ base ws x := fun x hx =>
        A64Leaf.applyMemWrite_byte_other _ _ _ _ _ (fun j hj he => by
          rw [he, contains_byte hin hj] at hx; cases hx)
      refine ⟨fun i hi => ?_, fun i hi => apply_mapped _ _ _ (hk.frame i hi), fun x hx => ?_⟩
      · rw [← hk.code i hi]
        exact hoff _ (code_not_frame henv.layout hi)
      · rw [irCount_frame hs, ← hk.off x hx]
        exact hoff x hx

theorem frame_addr {X : Ctx} {ρ : SymEnv} {base : MemFn} (henv : BlockEnv X ρ base) {e : SymExpr} {rel : Int}
    (h : frameOff e = some rel) : evalSymExpr ρ e = X.L.at rel := by
  rw [frameOff_eval h, henv.entry]; rfl

theorem frame_write_range {X : Ctx} {ρ : SymEnv} {base : MemFn} (henv : BlockEnv X ρ base) {e : SymExpr} {rel : Int}
    {n : Nat} (hn : 0 < n) (h : frameOff e = some rel) (hc : X.L.frameSpan.contains (evalSymExpr ρ e) n = true) :
    X.L.frame.low ≤ rel ∧ rel + (n : Int) ≤ X.L.frame.high ∧ X.L.frame.clear rel n = true := by
  rw [frame_addr henv h] at hc
  exact at_rel_of_contains henv.layout hn (frameOff_range h) hc

theorem mwBytes_pos (mw : A64.MemWidth) : 0 < mw.bytes := by cases mw <;> decide

theorem mwBytes_le (mw : A64.MemWidth) : mw.bytes ≤ 8 := by cases mw <;> decide

theorem readFrame_ok {X : Ctx} {ρ : SymEnv} {base : MemFn} (henv : BlockEnv X ρ base) {ws : List SymWrite}
    {rel : Int} {wd : Width} {e : SymExpr} (hw : WritesOk X ρ ws) (h : readFrame ws rel wd = some e) :
    X.L.frame.low ≤ rel ∧ rel + (wd.bytes : Int) ≤ X.L.frame.high ∧ X.L.frame.clear rel wd.bytes = true ∧
      X64.load (applySymWrites ρ base ws) wd (X.L.at rel) = some (evalSymExpr ρ e) := by
  induction ws with
  | nil => cases h
  | cons w ws ih =>
    unfold readFrame at h
    cases hs : w.space with
    | irMem =>
      obtain ⟨hws, hok⟩ := writesOk_ir hs hw
      rw [hs] at h
      obtain ⟨h1, h2, h4, h3⟩ := ih hws h
      refine ⟨h1, h2, h4, ?_⟩
      rw [← h3]
      refine load_congr fun j hj => ?_
      refine A64Leaf.applyMemWrite_byte_other _ _ _ _ _ (fun i hi he => ?_)
      have ha := hok.reach.frame i hi
      rw [← he, contains_byte (at_contains henv.layout (bytes_pos wd) h1 h2 h4) hj] at ha
      cases ha
    | frame =>
      obtain ⟨hws, hin⟩ := writesOk_frame hs hw
      rw [hs] at h
      dsimp only at h
      cases ho : frameOff w.addr with
      | none => rw [ho] at h; cases h
      | some rw' =>
        rw [ho] at h
        dsimp only at h
        obtain ⟨hr1, hr2, hr3⟩ := frame_write_range henv (mwBytes_pos _) ho hin
        have hwa := frame_addr henv ho
        have hb8 := mwBytes_le w.mw
        have hwp := bytes_pos wd
        split at h
        · rename_i hc
          cases h
          refine ⟨by omega, by omega, A64Leaf.Holes.apart_part hr3 (by omega) (by omega), ?_⟩
          rw [eval_cutE ρ _ (by omega)]
          refine load_of_bytes fun j hj => ?_
          rw [at_add]
          change applyMemWrite _ _ _ _ _ = _
          have hx : X.L.at (rel + (j : Int)) = evalSymExpr ρ w.addr + BitVec.ofNat 64 ((rel - rw').toNat + j) := by
            rw [hwa, at_add]; congr 1; omega
          rw [hx, A64Leaf.applyMemWrite_byte_at _ _ _ _ _ (by omega), Nat.mul_add, BitVec.shiftRight_add]
        · split at h
          · rename_i hd
            obtain ⟨h1, h2, h4, h3⟩ := ih hws h
            refine ⟨h1, h2, h4, ?_⟩
            rw [← h3]
            refine load_congr fun j hj => ?_
            refine A64Leaf.applyMemWrite_byte_other _ _ _ _ _ (fun i hi he => ?_)
            rw [hwa, at_add, at_add] at he
            have := at_inj henv.layout (by omega) (by omega) (by omega) (by omega) he
            omega
          · cases h

theorem mem_known : FrameKnown := by
  intro X ρ base ss a rel wd e henv hlog hm h
  rw [hm.mem]
  exact (readFrame_ok henv hlog.writes h).2.2.2

theorem eval_loadE (ρ : SymEnv) (id : Nat) (wd : Width) (signed : Bool) (addr : SymExpr) {v : BitVec 64}
    (h : X64.load (ρ.memAt id) wd (evalSymExpr ρ addr) = some v) :
    evalSymExpr ρ (loadE id wd signed addr) = extV signed wd v := by
  cases wd with
  | q =>
    simp only [loadE, evalSymExpr, extV, X64.sext, X64.trunc, ite_self]
    rw [load_eq_read] at h
    change (A64Leaf.readMemFromFn _ (mwOf .q) false .x _).getD 0#64 = v
    rw [h]; rfl
  | b =>
    change (Option.map _ (ρ.memAt id (evalSymExpr ρ addr))).getD 0#64 = _
    change Option.map _ (ρ.memAt id (evalSymExpr ρ addr)) = _ at h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [hb]
    cases signed <;> simp [extV, X64.sext, X64.trunc, A64.State.maskWidth]
  | w =>
    change (Option.map _ (X64.load16 (ρ.memAt id) (evalSymExpr ρ addr))).getD 0#64 = _
    change Option.map _ (X64.load16 (ρ.memAt id) (evalSymExpr ρ addr)) = _ at h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [hb]
    cases signed <;> simp [extV, X64.sext, X64.trunc, A64.State.maskWidth]
  | d =>
    change (Option.map _ (X64.load32 (ρ.memAt id) (evalSymExpr ρ addr))).getD 0#64 = _
    change Option.map _ (X64.load32 (ρ.memAt id) (evalSymExpr ρ addr)) = _ at h
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [hb]
    cases signed <;> simp [extV, X64.sext, X64.trunc, A64.State.maskWidth]

theorem load_trunc {m : MemFn} {wd : Width} {p v : BitVec 64} (h : X64.load m wd p = some v) : X64.trunc wd v = v := by
  cases wd with
  | q => rfl
  | b => obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp h; simp [X64.trunc]
  | w => obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp h; simp [X64.trunc]
  | d => obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp h; simp [X64.trunc]

theorem extV_of_trunc {signed : Bool} {wd : Width} {v w : BitVec 64} (h : X64.trunc wd v = X64.trunc wd w) :
    extV signed wd v = extV signed wd w := by
  cases signed
  · exact h
  · exact sext_of_trunc h

theorem has_range {fr : Frame} {rel : Int} {n : Nat} (h : fr.has rel n = true) :
    fr.low ≤ rel ∧ rel + (n : Int) ≤ fr.high ∧ fr.clear rel n = true := by
  simp only [Frame.has, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem untouched_ok {X : Ctx} {ρ : SymEnv} {base : MemFn} (henv : BlockEnv X ρ base) {ws : List SymWrite}
    {rel : Int} {n : Nat} (h1 : X.L.frame.low ≤ rel) (h2 : rel + (n : Int) ≤ X.L.frame.high) (h3 : X.L.frame.clear rel n = true) (hw : WritesOk X ρ ws)
    (h : untouched ws rel n = true) (j : Nat) (hj : j < n) :
    applySymWrites ρ base ws (X.L.at rel + BitVec.ofNat 64 j) = base (X.L.at rel + BitVec.ofNat 64 j) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    unfold untouched at h
    cases hs : w.space with
    | irMem =>
      obtain ⟨hws, hok⟩ := writesOk_ir hs hw
      rw [hs] at h
      rw [← ih hws h]
      refine A64Leaf.applyMemWrite_byte_other _ _ _ _ _ (fun i hi he => ?_)
      have ha := hok.reach.frame i hi
      rw [← he, contains_byte (at_contains henv.layout (by omega) h1 h2 h3) hj] at ha
      cases ha
    | frame =>
      obtain ⟨hws, hin⟩ := writesOk_frame hs hw
      rw [hs] at h
      dsimp only at h
      cases ho : frameOff w.addr with
      | none => rw [ho] at h; cases h
      | some rw' =>
        rw [ho] at h
        simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
        obtain ⟨hr1, hr2, _⟩ := frame_write_range henv (mwBytes_pos _) ho hin
        have hwa := frame_addr henv ho
        rw [← ih hws h.2]
        refine A64Leaf.applyMemWrite_byte_other _ _ _ _ _ (fun i hi he => ?_)
        rw [hwa, at_add, at_add] at he
        have := at_inj henv.layout (by omega) (by omega) (by omega) (by omega) he
        omega

theorem pieceE_ok {X : Ctx} {ρ : SymEnv} {base : MemFn} (henv : BlockEnv X ρ base) {ws : List SymWrite}
    {rel : Int} {wd : Width} {e : SymExpr} (hw : WritesOk X ρ ws) (h : pieceE X.fr ws rel wd = some e) :
    X64.load (applySymWrites ρ base ws) wd (X.L.at rel) = some (evalSymExpr ρ e) := by
  unfold pieceE at h
  split at h
  · rename_i x hx
    cases h
    exact (readFrame_ok henv hw hx).2.2.2
  · split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true] at hc
      obtain ⟨h1, h2, h3⟩ := has_range hc.1
      have hu := untouched_ok henv h1 h2 h3 hw hc.2
      have hin := at_contains henv.layout (bytes_pos wd) h1 h2 h3
      obtain ⟨v, hv, ht⟩ := load_some (m := base) (wd := wd) (a := X.L.at rel) (fun j hj => by
        obtain ⟨i, hi, he⟩ := in_frame_offset (contains_byte hin hj)
        rw [he]; exact henv.frame i hi)
      rw [load_congr hu, hv]
      have hs : evalSymExpr ρ (slotE rel) = X.L.at rel := by rw [eval_slotE, henv.entry]; rfl
      rw [eval_loadE ρ 0 wd false (slotE rel) (v := v) (by rw [hs, henv.zero]; exact hv)]
      exact congrArg some ht.symm
    · cases h

theorem or_shift_load (k : Nat) (hk : k < 64) (ρ : SymEnv) (a b : SymExpr) :
    evalSymExpr ρ (simpConst (.bin .or .x a (.bin .lsl .x b (.const (BitVec.ofNat 64 k))))) =
      evalSymExpr ρ a ||| evalSymExpr ρ b <<< k := by
  rw [A64Leaf.eval_simpConst]
  have : (BitVec.ofNat 64 k).toNat % 64 = k := by rw [BitVec.toNat_ofNat]; omega
  simp only [evalSymExpr, A64Leaf.evalSymBin, A64.State.maskWidth, this]

theorem join_w {m : MemFn} {p x y : BitVec 64} (hx : X64.load m .b p = some x)
    (hy : X64.load m .b (p + 1#64) = some y) : X64.load m .w p = some (x ||| y <<< 8) := by
  obtain ⟨b0, h0, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨b1, h1, rfl⟩ := Option.map_eq_some_iff.mp hy
  simp only [X64.load, X64.load16, h0, h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
    Option.some.injEq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega]
  · by_cases h16 : i < 16
    · simp [h8, h16, show i - 8 < 64 by omega, show i - 8 < 16 by omega, BitVec.getLsbD_of_ge b0 i (by omega)]
    · simp [h8, h16, show i - 8 < 64 by omega, BitVec.getLsbD_of_ge b0 i (by omega),
        BitVec.getLsbD_of_ge b1 (i - 8) (by omega)]

theorem load16_inv {m : MemFn} {p : BitVec 64} {v : BitVec 16} (h : X64.load16 m p = some v) :
    ∃ b0 b1, m p = some b0 ∧ m (p + 1#64) = some b1 ∧ v = (b1.setWidth 16 <<< 8) ||| b0.setWidth 16 := by
  unfold X64.load16 at h
  cases h0 : m p with
  | none => rw [h0] at h; cases h
  | some b0 =>
    cases h1 : m (p + 1#64) with
    | none => rw [h0, h1] at h; cases h
    | some b1 => rw [h0, h1] at h; exact ⟨b0, b1, rfl, rfl, (Option.some.inj h).symm⟩

theorem join_d {m : MemFn} {p x y : BitVec 64} (hx : X64.load m .w p = some x)
    (hy : X64.load m .w (p + 2#64) = some y) : X64.load m .d p = some (x ||| y <<< 16) := by
  obtain ⟨u0, hu, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨u1, hv, rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨b0, b1, h0, h1, rfl⟩ := load16_inv hu
  obtain ⟨b2, b3, h2, h3, rfl⟩ := load16_inv hv
  have e3 : p + 2#64 + 1#64 = p + 3#64 := by rw [BitVec.add_assoc]; rfl
  rw [e3] at h3
  simp only [X64.load, X64.load32, h0, h1, h2, h3, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    Option.map_some, Option.some.injEq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
  by_cases h8 : i < 8
  · simp [h8, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega]
  · have g0 := BitVec.getLsbD_of_ge b0 i (by omega)
    by_cases h16 : i < 16
    · simp [h8, h16, g0, show i < 24 by omega, show i < 32 by omega, show i - 8 < 32 by omega,
        show i - 8 < 16 by omega]
    · have g1 := BitVec.getLsbD_of_ge b1 (i - 8) (by omega)
      by_cases h24 : i < 24
      · simp [h8, h16, h24, g0, g1, show i < 32 by omega, show i - 16 < 8 by omega, show i - 16 < 16 by omega,
          show i - 16 < 32 by omega, show i - 16 < 64 by omega]
      · have g2 := BitVec.getLsbD_of_ge b2 (i - 16) (by omega)
        by_cases h32 : i < 32
        · simp [h8, h16, h24, h32, g0, g1, g2, show i - 24 < 32 by omega, show ¬ i - 16 < 8 by omega,
            show i - 16 < 16 by omega, show i - 16 < 64 by omega, show i - 16 - 8 = i - 24 by omega,
            show i - 24 < 16 by omega]
        · simp [h8, h16, h24, h32, g0, g1, g2, show ¬ i - 16 < 16 by omega]

theorem join_q {m : MemFn} {p x y : BitVec 64} (hx : X64.load m .d p = some x)
    (hy : X64.load m .d (p + 4#64) = some y) : X64.load m .q p = some (x ||| y <<< 32) := by
  obtain ⟨u0, hu, rfl⟩ := Option.map_eq_some_iff.mp hx
  obtain ⟨u1, hv, rfl⟩ := Option.map_eq_some_iff.mp hy
  simp only [X64.load, X64.load64, hu, hv, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  rw [BitVec.or_comm]

theorem joinE_ok {m : MemFn} {ρ : SymEnv} {k : Nat} (hk : k < 64) {whole lo hi : Option SymExpr} {e : SymExpr}
    {wd wd' : Width} {p q : BitVec 64} (hw : ∀ x, whole = some x → X64.load m wd p = some (evalSymExpr ρ x))
    (hl : ∀ x, lo = some x → X64.load m wd' p = some (evalSymExpr ρ x))
    (hh : ∀ x, hi = some x → X64.load m wd' q = some (evalSymExpr ρ x))
    (hj : ∀ x y, X64.load m wd' p = some x → X64.load m wd' q = some y → X64.load m wd p = some (x ||| y <<< k))
    (h : joinE k whole lo hi = some e) : X64.load m wd p = some (evalSymExpr ρ e) := by
  unfold joinE at h
  split at h
  · cases h; exact hw _ rfl
  · cases h
    rw [or_shift_load k hk]
    exact hj _ _ (hl _ rfl) (hh _ rfl)
  · cases h

theorem frameLoad_ok {X : Ctx} {ρ : SymEnv} {base : MemFn} (henv : BlockEnv X ρ base) {ws : List SymWrite}
    {rel : Int} {wd : Width} {e : SymExpr} (hw : WritesOk X ρ ws) (h : frameLoad X.fr ws rel wd = some e) :
    X64.load (applySymWrites ρ base ws) wd (X.L.at rel) = some (evalSymExpr ρ e) := by
  have hp : ∀ (r : Int) (z : Width) (x : SymExpr), pieceE X.fr ws r z = some x →
      X64.load (applySymWrites ρ base ws) z (X.L.at r) = some (evalSymExpr ρ x) := fun r z x hx => pieceE_ok henv hw hx
  have h16 : ∀ (r : Int) (x : SymExpr), wideW X.fr ws r = some x →
      X64.load (applySymWrites ρ base ws) .w (X.L.at r) = some (evalSymExpr ρ x) := fun r x hx =>
    joinE_ok (by decide) (hp r .w) (hp r .b) (hp (r + 1) .b)
      (fun _ _ a b => join_w a (by rw [show (1#64) = BitVec.ofNat 64 1 from rfl, at_add]; exact b)) hx
  have h32 : ∀ (r : Int) (x : SymExpr), wideD X.fr ws r = some x →
      X64.load (applySymWrites ρ base ws) .d (X.L.at r) = some (evalSymExpr ρ x) := fun r x hx =>
    joinE_ok (by decide) (hp r .d) (h16 r) (h16 (r + 2))
      (fun _ _ a b => join_d a (by rw [show (2#64) = BitVec.ofNat 64 2 from rfl, at_add]; exact b)) hx
  cases wd with
  | b => exact hp rel .b e h
  | w => exact h16 rel e h
  | d => exact h32 rel e h
  | q =>
    exact joinE_ok (by decide) (hp rel .q) (h32 rel) (h32 (rel + 4))
      (fun _ _ a b => join_q a (by rw [show (4#64) = BitVec.ofNat 64 4 from rfl, at_add]; exact b)) h

theorem eval_readE (ρ : SymEnv) (signed : Bool) (wd : Width) (e : SymExpr) :
    evalSymExpr ρ (readE signed wd e) = extV signed wd (evalSymExpr ρ e) := by
  cases signed
  · exact eval_narrowE ρ wd e
  · exact eval_widenE ρ wd e

theorem symLoad_shape {fr : Frame} {ss ss' : SymState} {wd : Width} {signed : Bool} {addr e : SymExpr}
    (h : symLoad fr ss wd signed addr = .ok (e, ss')) : ReadsMore ss ss' := by
  unfold symLoad at h
  split at h
  · split at h
    · split at h
      · cases h; exact ⟨[_], rfl⟩
      · split at h
        · cases h; exact ⟨[], rfl⟩
        · cases h
    · cases h
  · cases h; exact ⟨[_], rfl⟩

theorem symLoad_real {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss ss' : SymState} {a : X64.State}
    {wd : Width} {signed : Bool} {addr e : SymExpr} (henv : BlockEnv X ρ base)
    (h : symLoad X.fr ss wd signed addr = .ok (e, ss')) (hlog : LogOk X ρ ss') (hm : MachRel ρ base ss a) :
    ∃ v, X64.load a.mem wd (evalSymExpr ρ addr) = some v ∧ X64.trunc wd v = v ∧ evalSymExpr ρ e = extV signed wd v := by
  have far : (.ok (loadE ss.memId wd signed (simpConst addr),
      { ss with reads := ⟨ss.memId, simpConst addr, mwOf wd⟩ :: ss.reads }) : Except Refusal (SymExpr × SymState)) = .ok (e, ss') →
      ∃ v, X64.load a.mem wd (evalSymExpr ρ addr) = some v ∧ X64.trunc wd v = v ∧ evalSymExpr ρ e = extV signed wd v := by
    intro h
    cases h
    have hr := hlog.reads ⟨ss.memId, simpConst addr, mwOf wd⟩ (List.mem_cons_self ..)
    have hk := mem_keep X ρ base ss.writes henv hlog.writes
    simp only [mwOf_bytes, A64Leaf.eval_simpConst] at hr
    obtain ⟨v, hv, ht⟩ := load_some hr.mapped
    refine ⟨v, ?_, ht, ?_⟩
    · rw [← hv, hm.mem]
      refine load_congr fun j hj => ?_
      rw [hk.off _ (hr.frame j hj), hm.memId]
    · exact eval_loadE ρ _ _ _ _ (by rw [A64Leaf.eval_simpConst]; exact hv)
  unfold symLoad at h
  split at h
  · rename_i rel ho
    split at h
    · split at h
      · exact far h
      · split at h
        · rename_i x hx
          cases h
          have hl := frameLoad_ok henv hlog.writes hx
          rw [← hm.mem] at hl
          rw [frame_addr henv ho]
          exact ⟨_, hl, load_trunc hl, eval_readE ρ signed wd x⟩
        · cases h
    · cases h
  · exact far h


theorem symStore_shape {fr : Frame} {ss ss' : SymState} {wd : Width} {addr val : SymExpr}
    (h : symStore fr ss wd addr val = .ok ss') : WritesMore ss ss' := by
  unfold symStore at h
  split at h
  · split at h
    · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.suffix_cons ..⟩
    · split at h
      · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.suffix_cons ..⟩
      · cases h
  · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.suffix_cons ..⟩

theorem held_real {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss : SymState} {a : X64.State} {rel : Int}
    (henv : BlockEnv X ρ base) (hm : MachRel ρ base ss a) (h : held ss rel = true) :
    ∃ sp : Int, a.gprs X64.Reg.rsp = X.L.at sp ∧ sp - 128 ≤ rel := by
  unfold held at h
  split at h
  · rename_i sp hs
    exact ⟨sp, (hm.regs _).trans (frame_addr henv hs), of_decide_eq_true h⟩
  · cases h

theorem symLoad_not_below_red_zone {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss ss' : SymState} {a : X64.State}
    {wd : Width} {signed : Bool} {addr e : SymExpr} {rel : Int} (henv : BlockEnv X ρ base)
    (hm : MachRel ρ base ss a) (h : symLoad X.fr ss wd signed addr = .ok (e, ss'))
    (ho : frameOff addr = some rel) :
    evalSymExpr ρ addr = X.L.at rel ∧ ∃ sp : Int, a.gprs X64.Reg.rsp = X.L.at sp ∧ sp - 128 ≤ rel := by
  simp only [symLoad, ho] at h
  split at h
  · rename_i hh; exact ⟨frame_addr henv ho, held_real henv hm hh⟩
  · cases h

theorem symStore_not_below_red_zone {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss ss' : SymState} {a : X64.State}
    {wd : Width} {addr val : SymExpr} {rel : Int} (henv : BlockEnv X ρ base)
    (hm : MachRel ρ base ss a) (h : symStore X.fr ss wd addr val = .ok ss')
    (ho : frameOff addr = some rel) :
    evalSymExpr ρ addr = X.L.at rel ∧ ∃ sp : Int, a.gprs X64.Reg.rsp = X.L.at sp ∧ sp - 128 ≤ rel := by
  simp only [symStore, ho] at h
  split at h
  · rename_i hh; exact ⟨frame_addr henv ho, held_real henv hm (Bool.and_eq_true _ _ ▸ hh).2⟩
  · split at h
    · rename_i hh; exact ⟨frame_addr henv ho, held_real henv hm (Bool.and_eq_true _ _ ▸ hh).2⟩
    · cases h

theorem ReadsMore.log {X : Ctx} {ρ : SymEnv} {ss ss' : SymState} (h : ReadsMore ss ss') (hl : LogOk X ρ ss') :
    LogOk X ρ ss := by
  obtain ⟨rs, rfl⟩ := h
  exact hl.mono (List.suffix_refl _) (List.suffix_append ..)

theorem ReadsMore.mach {ρ : SymEnv} {base : MemFn} {ss ss' : SymState} {a : X64.State} (h : ReadsMore ss ss')
    (hm : MachRel ρ base ss a) : MachRel ρ base ss' a := by
  obtain ⟨rs, rfl⟩ := h
  exact ⟨hm.pc, hm.regs, hm.xmm, hm.flags, hm.mem, hm.memId, hm.junk, hm.fs⟩

theorem WritesMore.log {X : Ctx} {ρ : SymEnv} {ss ss' : SymState} (h : WritesMore ss ss') (hl : LogOk X ρ ss') :
    LogOk X ρ ss := hl.mono h.writes (by rw [h.reads]; exact List.suffix_refl _)

theorem kept_mapped {X : Ctx} {ρ : SymEnv} {ws : List SymWrite} {g : MemFn} (h : MemKept X ρ ws g) {p : BitVec 64}
    {n : Nat} (hc : X.L.frameSpan.contains p n = true) : X64.mapped g p n = true := by
  refine mapped_iff.mpr fun j hj => ?_
  obtain ⟨i, hi, he⟩ := in_frame_offset (contains_byte hc hj)
  rw [he]
  exact h.frame i hi

theorem symStore_real {X : Ctx} {ρ : SymEnv} {base : MemFn} {fr : Frame} {ss ss' : SymState} {a : X64.State}
    {wd : Width} {addr e : SymExpr} {v : BitVec 64} (henv : BlockEnv X ρ base)
    (h : symStore fr ss wd addr e = .ok ss') (hlog : LogOk X ρ ss') (hm : MachRel ρ base ss a)
    (hv : X64.trunc wd (evalSymExpr ρ e) = X64.trunc wd v) :
    X64.mapped a.mem (evalSymExpr ρ addr) wd.bytes = true ∧
      MachRel ρ base ss' { a with mem := X64.storeRaw a.mem wd (evalSymExpr ρ addr) v } := by
  have hk := mem_keep X ρ base ss.writes henv ((symStore_shape h).log hlog).writes
  rw [← hm.mem] at hk
  have hmem : ∀ (id : Nat) (sp : A64Leaf.SymSpace), X64.storeRaw a.mem wd (evalSymExpr ρ addr) v =
      applySymWrites ρ base (⟨id, sp, simpConst addr, mwOf wd, narrowE wd e⟩ :: ss.writes) := fun id sp => by
    rw [storeRaw_eq, hm.mem]
    change _ = applyMemWrite _ (mwOf wd) (evalSymExpr ρ (simpConst addr)) (evalSymExpr ρ (narrowE wd e))
    rw [A64Leaf.eval_simpConst, eval_narrowE]
    exact apply_of_trunc _ _ (by rw [trunc_trunc, hv])
  have far : (.ok { ss with
        memId := ss.memId + 1
        writes := ⟨ss.memId, .irMem, simpConst addr, mwOf wd, narrowE wd e⟩ :: ss.writes } : Except Refusal SymState) = .ok ss' →
      X64.mapped a.mem (evalSymExpr ρ addr) wd.bytes = true ∧
      MachRel ρ base ss' { a with mem := X64.storeRaw a.mem wd (evalSymExpr ρ addr) v } := by
    intro h
    cases h
    have hr := (writesOk_ir rfl hlog.writes).2.reach
    simp only [mwOf_bytes, A64Leaf.eval_simpConst] at hr
    refine ⟨mapped_iff.mpr fun j hj => ?_, hm.pc, hm.regs, hm.xmm, hm.flags, hmem _ _, ?_, hm.junk, hm.fs⟩
    · rw [hk.off _ (hr.frame j hj)]; exact hr.mapped j hj
    · exact (congrArg (· + 1) hm.memId).trans (irCount_ir rfl).symm
  unfold symStore at h
  split at h
  · split at h
    · cases h
      have hin := (writesOk_frame rfl hlog.writes).2
      simp only [mwOf_bytes, A64Leaf.eval_simpConst] at hin
      exact ⟨kept_mapped hk hin, hm.pc, hm.regs, hm.xmm, hm.flags, hmem _ _,
        hm.memId.trans (irCount_frame rfl).symm, hm.junk, hm.fs⟩
    · split at h
      · exact far h
      · cases h
  · exact far h

theorem mem_opdSym : OpdSym := by
  constructor
  · intro fr ss ss' next wd signed o e h
    cases o with
    | reg r => cases h; exact ⟨[], rfl⟩
    | imm v => cases h; exact ⟨[], rfl⟩
    | mem x => exact symLoad_shape  h
    | high r => cases h
  · intro fr ss ss' next wd o e h
    cases o with
    | reg r => cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, List.suffix_refl _⟩
    | mem x => exact symStore_shape h
    | imm v => cases h
    | high r => cases h

theorem eval_extE (ρ : SymEnv) (signed : Bool) (wd : Width) (e : SymExpr) :
    evalSymExpr ρ (extE signed wd e) = extV signed wd (evalSymExpr ρ e) := by
  cases signed
  · exact eval_zextE ρ wd e
  · exact eval_sextE ρ wd e

theorem mem_opdRead : OpdRead := by
  intro X ρ base ss ss' a next wd signed o e henv h hlog hm
  cases o with
  | reg r =>
    cases h
    refine ⟨_, rfl, ?_⟩
    rw [eval_readE, ← hm.regs r]
    exact extV_of_trunc (trunc_trunc wd _).symm
  | imm v =>
    cases h
    refine ⟨_, rfl, ?_⟩
    rw [A64Leaf.eval_simpConst, eval_extE]
    exact extV_of_trunc (trunc_trunc wd _).symm
  | mem x =>
    obtain ⟨v, h1, _, h3⟩ := symLoad_real henv h hlog hm
    rw [eval_symEa next x hm.regs] at h1
    refine ⟨v, ?_, h3⟩
    simp only [X64.State.readOpd, X64.State.readMem, h1]
  | high r => cases h

theorem machRel_setReg {ρ : SymEnv} {base : MemFn} {ss : SymState} {a : X64.State} (hm : MachRel ρ base ss a)
    (r : X64.Reg) {e : SymExpr} {v : BitVec 64} (h : v = evalSymExpr ρ e) :
    MachRel ρ base (ss.setReg r e) (a.setReg r v) := by
  refine ⟨hm.pc, fun i => ?_, hm.xmm, hm.flags, hm.mem, hm.memId, hm.junk, hm.fs⟩
  simp only [X64.State.setReg, SymState.setReg]
  split
  · exact h
  · exact hm.regs i

theorem machRel_setX {ρ : SymEnv} {base : MemFn} {ss : SymState} {a : X64.State} (hm : MachRel ρ base ss a)
    (r : X64.XReg) {e : SymExpr × SymExpr} {v : BitVec 128}
    (h : v = X64.joinX (evalSymExpr ρ e.2) (evalSymExpr ρ e.1)) :
    MachRel ρ base (ss.setX r e) (a.setX r v) := by
  refine ⟨hm.pc, hm.regs, fun i => ?_, hm.flags, hm.mem, hm.memId, hm.junk, hm.fs⟩
  simp only [X64.State.setX, SymState.setX]
  split
  · exact h
  · exact hm.xmm i

theorem machRel_go {ρ : SymEnv} {base : MemFn} {ss : SymState} {a : X64.State} (hm : MachRel ρ base ss a)
    (next : BitVec 64) : MachRel ρ base (ss.go next) (a.go next) :=
  ⟨rfl, hm.regs, hm.xmm, hm.flags, hm.mem, hm.memId, hm.junk, hm.fs⟩

theorem mem_opdWrite : OpdWrite := by
  intro X ρ base ss ss' a next wd o e v henv h hlog hm hv
  cases o with
  | reg r =>
    cases h
    refine ⟨_, rfl, machRel_setReg hm r ?_, rfl, rfl⟩
    rw [A64Leaf.eval_simpConst, eval_mergeE, ← hm.regs r]
    exact merge_of_trunc hv.symm
  | mem x =>
    obtain ⟨h1, h2⟩ := symStore_real henv h hlog hm hv
    rw [eval_symEa next x hm.regs] at h1 h2
    refine ⟨_, ?_, h2, rfl, rfl⟩
    simp only [X64.State.writeOpd, X64.State.writeMem, h1, ite_true]
  | imm v => cases h
  | high r => cases h

structure Grows (ss ss' : SymState) : Prop where
  path : ss'.path = ss.path
  steps : ss'.steps = ss.steps
  ci : ss'.ci = ss.ci
  writes : ss.writes <:+ ss'.writes
  reads : ss.reads <:+ ss'.reads

theorem Grows.refl (ss : SymState) : Grows ss ss := ⟨rfl, rfl, rfl, List.suffix_refl _, List.suffix_refl _⟩

theorem Grows.trans {a b c : SymState} (h1 : Grows a b) (h2 : Grows b c) : Grows a c :=
  ⟨h2.path.trans h1.path, h2.steps.trans h1.steps, h2.ci.trans h1.ci, h1.writes.trans h2.writes,
    h1.reads.trans h2.reads⟩

theorem Grows.log {X : Ctx} {ρ : SymEnv} {ss ss' : SymState} (h : Grows ss ss') (hl : LogOk X ρ ss') : LogOk X ρ ss :=
  hl.mono h.writes h.reads

theorem ReadsMore.grows {ss ss' : SymState} (h : ReadsMore ss ss') : Grows ss ss' := by
  obtain ⟨rs, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, List.suffix_refl _, List.suffix_append ..⟩

theorem WritesMore.grows {ss ss' : SymState} (h : WritesMore ss ss') : Grows ss ss' :=
  ⟨h.path, h.steps, h.ci, h.writes, by rw [h.reads]; exact List.suffix_refl _⟩

theorem Grows.setReg {ss ss' : SymState} (h : Grows ss ss') (r : X64.Reg) (e : SymExpr) : Grows ss (ss'.setReg r e) :=
  ⟨h.path, h.steps, h.ci, h.writes, h.reads⟩

theorem Grows.setX {ss ss' : SymState} (h : Grows ss ss') (r : X64.XReg) (e : SymExpr × SymExpr) :
    Grows ss (ss'.setX r e) := ⟨h.path, h.steps, h.ci, h.writes, h.reads⟩

theorem Grows.go {ss ss' : SymState} (h : Grows ss ss') (next : BitVec 64) : SymNext ss (ss'.go next) next :=
  ⟨rfl, h.path, congrArg (· + 1) h.steps, h.ci, h.writes, h.reads⟩

theorem ReadsMore.trans {a b c : SymState} (h1 : ReadsMore a b) (h2 : ReadsMore b c) : ReadsMore a c := by
  obtain ⟨rs, rfl⟩ := h1
  obtain ⟨ts, rfl⟩ := h2
  exact ⟨ts ++ rs, by simp⟩

theorem ReadsMore.refl (a : SymState) : ReadsMore a a := ⟨[], rfl⟩

theorem except_map_ok {ε α β : Type} {f : α → β} {x : Except ε α} {y : β} (h : x.map f = .ok y) :
    ∃ z, x = .ok z ∧ f z = y := by
  cases x with
  | error e => cases h
  | ok z => exact ⟨z, rfl, Except.ok.inj h⟩

theorem symLoadX_shape {fr : Frame} {ss ss' : SymState} {al : Bool} {addr : SymExpr} {v : SymExpr × SymExpr}
    (h : symLoadX fr ss al addr = .ok (v, ss')) : ReadsMore ss ss' := by
  unfold symLoadX at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i lo s1 h1
      split at h
      · cases h
      · rename_i hi s2 h2
        cases h
        exact (symLoad_shape h1).trans (symLoad_shape h2)

theorem symStoreX_shape {fr : Frame} {ss ss' : SymState} {al : Bool} {addr : SymExpr} {v : SymExpr × SymExpr}
    (h : symStoreX fr ss al addr v = .ok ss') : Grows ss ss' := by
  unfold symStoreX at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i s1 h1
      exact (symStore_shape h1).grows.trans (symStore_shape h).grows

theorem eval_offE (ρ : SymEnv) (e : SymExpr) (d : BitVec 64) : evalSymExpr ρ (offE e d) = evalSymExpr ρ e + d := by
  unfold offE
  rw [A64Leaf.eval_simpConst]
  rfl

theorem alignedE_ok {X : Ctx} {ρ : SymEnv} {base : MemFn} (henv : BlockEnv X ρ base) {al : Bool} {addr : SymExpr}
    (h : ¬ (al && !alignedE addr) = true) : X64.State.badAlign al (evalSymExpr ρ addr) = false := by
  cases al with
  | false => rfl
  | true =>
    simp only [Bool.true_and, Bool.not_eq_true', Bool.not_eq_false] at h
    unfold alignedE at h
    split at h
    · rename_i rel ho
      rw [frame_addr henv ho]
      have ha := henv.layout.align
      have hr : rel % 16 = 8 := by simpa using h
      have : (X.L.at rel).toNat % 16 = 0 := by
        simp only [Layout.at, BitVec.toNat_add, BitVec.toNat_ofInt]
        omega
      simp [X64.State.badAlign, this]
    · cases h

theorem symLoadX_real {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss ss' : SymState} {a : X64.State}
    {al : Bool} {addr : SymExpr} {v : SymExpr × SymExpr} (henv : BlockEnv X ρ base)
    (h : symLoadX X.fr ss al addr = .ok (v, ss')) (hlog : LogOk X ρ ss') (hm : MachRel ρ base ss a) :
    a.readX al (evalSymExpr ρ addr) = .ok (X64.joinX (evalSymExpr ρ v.2) (evalSymExpr ρ v.1)) := by
  unfold symLoadX at h
  split at h
  · cases h
  · rename_i hal
    split at h
    · cases h
    · rename_i lo s1 h1
      split at h
      · cases h
      · rename_i hi s2 h2
        cases h
        have r1 := symLoad_shape h1
        have r2 := symLoad_shape h2
        obtain ⟨x, hx, _, ex⟩ := symLoad_real henv h1 (r2.log hlog) hm
        obtain ⟨y, hy, _, ey⟩ := symLoad_real henv h2 hlog (r1.mach hm)
        rw [eval_offE] at hy
        simp only [X64.State.readX, alignedE_ok henv hal, X64.State.readMem, hx, hy, Bool.false_eq_true, ite_false]
        rw [ex, ey]
        rfl

theorem join_bit (hi lo : BitVec 64) (i : Nat) :
    (X64.joinX hi lo).getLsbD i = if i < 64 then lo.getLsbD i else hi.getLsbD (i - 64) :=
  BitVec.getLsbD_append (x := hi) (y := lo) (i := i)

theorem lowX_join (hi lo : BitVec 64) : X64.lowX (X64.joinX hi lo) = lo := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  rw [X64.lowX, BitVec.getLsbD_setWidth, join_bit]
  simp [hi']

theorem highX_join (hi lo : BitVec 64) : X64.highX (X64.joinX hi lo) = hi := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi'
  rw [X64.highX, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, join_bit]
  simp [hi']

theorem join_xor (a b c d : BitVec 64) : X64.joinX a b ^^^ X64.joinX c d = X64.joinX (a ^^^ c) (b ^^^ d) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  rw [BitVec.getLsbD_xor, join_bit, join_bit, join_bit]
  split <;> rw [BitVec.getLsbD_xor]

theorem mapped_back {m : MemFn} {p v : BitVec 64} (h1 : X64.mapped m p 8 = true)
    (h2 : X64.mapped (X64.storeRaw m .q p v) (p + 8#64) 8 = true) : X64.mapped m p 16 = true := by
  rw [mapped_iff] at h1 h2 ⊢
  intro j hj
  by_cases h : j < 8
  · exact h1 j h
  · obtain ⟨b, hb⟩ := h2 (j - 8) (by omega)
    have he : p + 8#64 + BitVec.ofNat 64 (j - 8) = p + BitVec.ofNat 64 j := by
      change p + BitVec.ofNat 64 8 + _ = _
      rw [ofNat_add_sub]; congr 2; omega
    rw [he, storeRaw_eq, A64Leaf.applyMemWrite_byte_other _ _ _ _ _ (fun i hi hx => ?_)] at hb
    · exact ⟨b, hb⟩
    · have hi8 : i < 8 := hi
      have := congrArg BitVec.toNat hx
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
      omega

theorem symStoreX_real {X : Ctx} {ρ : SymEnv} {base : MemFn} {fr : Frame} {ss ss' : SymState} {a : X64.State}
    {al : Bool} {addr : SymExpr} {e : SymExpr × SymExpr} {v : BitVec 128} (henv : BlockEnv X ρ base)
    (h : symStoreX fr ss al addr e = .ok ss') (hlog : LogOk X ρ ss') (hm : MachRel ρ base ss a)
    (hv : v = X64.joinX (evalSymExpr ρ e.2) (evalSymExpr ρ e.1)) :
    ∃ a', a.writeX al (evalSymExpr ρ addr) v = .ok a' ∧ MachRel ρ base ss' a' := by
  unfold symStoreX at h
  split at h
  · cases h
  · rename_i hal
    split at h
    · cases h
    · rename_i s1 h1
      have w2 := symStore_shape h
      obtain ⟨p1, m1⟩ := symStore_real henv h1 (w2.log hlog) hm rfl
      obtain ⟨p2, m2⟩ := symStore_real henv h hlog m1 rfl
      rw [eval_offE] at p2 m2
      refine ⟨_, ?_, m2⟩
      have hmap := mapped_back p1 p2
      simp only [X64.State.writeX, alignedE_ok henv hal, hmap, Bool.false_eq_true, ite_false, ite_true, hv,
        lowX_join, highX_join]

theorem symReadX_real {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss ss' : SymState} {a : X64.State}
    {next : BitVec 64} {src : X64.XOpd} {v : SymExpr × SymExpr} (henv : BlockEnv X ρ base)
    (h : symReadX X.fr ss next src = .ok (v, ss')) (hlog : LogOk X ρ ss') (hm : MachRel ρ base ss a) :
    ReadsMore ss ss' ∧ a.readXOpd next src = .ok (X64.joinX (evalSymExpr ρ v.2) (evalSymExpr ρ v.1)) := by
  cases src with
  | reg r => cases h; exact ⟨.refl _, congrArg Except.ok (hm.xmm r)⟩
  | mem x =>
    refine ⟨symLoadX_shape  h, ?_⟩
    have := symLoadX_real henv h hlog hm
    rw [eval_symEa next x hm.regs] at this
    exact this

theorem eval_xorE (ρ : SymEnv) (a b : SymExpr) : evalSymExpr ρ (xorE a b) = evalSymExpr ρ a ^^^ evalSymExpr ρ b := by
  unfold xorE
  rw [A64Leaf.eval_simpConst]
  rfl

theorem push_sym {fr : Frame} {ss ss' : SymState} {next : BitVec 64} {src : X64.Opd}
    (h : symPush fr ss next src = .ok ss') : SymNext ss ss' next := by
  unfold symPush at h
  split at h
  · cases h
  · rename_i v s1 h1
    split at h
    · cases h
    · rename_i s2 h2
      cases h
      exact (((mem_opdSym.1 _ _ _ _ _ _ _ _ h1).grows.trans (symStore_shape h2).grows).setReg _ _).go _

theorem push_real {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss ss' : SymState} {a : X64.State} {next : BitVec 64}
    {src : X64.Opd} (henv : BlockEnv X ρ base) (h : symPush X.fr ss next src = .ok ss') (hlog : LogOk X ρ ss')
    (hm : MachRel ρ base ss a) : ∃ a', X64.execMem a next (.push src) = .ok a' ∧ MachRel ρ base ss' a' := by
  unfold symPush at h
  split at h
  · cases h
  · rename_i e s1 h1
    split at h
    · cases h
    · rename_i s2 h2
      cases h
      have r1 := mem_opdSym.1 _ _ _ _ _ _ _ _ h1
      have hl2 : LogOk X ρ s2 := hlog.same rfl rfl
      obtain ⟨v, hv, ev⟩ := mem_opdRead X ρ base ss s1 a next .q false src e henv h1 ((symStore_shape h2).log hl2) hm
      obtain ⟨p2, m2⟩ := symStore_real henv h2 hl2 (r1.mach hm) (v := v) (by rw [ev]; rfl)
      have hsp : evalSymExpr ρ (offE (ss.regs X64.Reg.rsp) (-8#64)) = a.gprs X64.Reg.rsp - 8#64 := by
        rw [eval_offE, ← hm.regs, BitVec.sub_eq_add_neg]
      rw [hsp] at p2 m2
      refine ⟨_, ?_, machRel_go (machRel_setReg m2 X64.Reg.rsp hsp.symm) next⟩
      simp only [X64.execMem, hv, X64.State.push64, X64.State.writeMem, p2, ite_true, Except.map]

theorem pop_sym {fr : Frame} {ss ss' : SymState} {next : BitVec 64} {dst : X64.Opd}
    (h : symPop fr ss next dst = .ok ss') : SymNext ss ss' next := by
  unfold symPop at h
  split at h
  · cases h
  · rename_i v s1 h1
    obtain ⟨s2, h2, rfl⟩ := except_map_ok h
    exact (((symLoad_shape h1).grows.setReg _ _).trans (mem_opdSym.2 _ _ _ _ _ _ _ h2).grows).go _

theorem pop_real {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss ss' : SymState} {a : X64.State} {next : BitVec 64}
    {dst : X64.Opd} (henv : BlockEnv X ρ base) (h : symPop X.fr ss next dst = .ok ss') (hlog : LogOk X ρ ss')
    (hm : MachRel ρ base ss a) : ∃ a', X64.execMem a next (.pop dst) = .ok a' ∧ MachRel ρ base ss' a' := by
  unfold symPop at h
  split at h
  · cases h
  · rename_i e s1 h1
    obtain ⟨s2, h2, rfl⟩ := except_map_ok h
    have r1 := symLoad_shape h1
    have hl2 : LogOk X ρ s2 := hlog.same rfl rfl
    have w2 := mem_opdSym.2 _ _ _ _ _ _ _ h2
    have hl1 : LogOk X ρ s1 := (w2.log hl2).same rfl rfl
    obtain ⟨v, hv, _, ev⟩ := symLoad_real henv h1 hl1 hm
    rw [← hm.regs] at hv
    have hsp : a.gprs X64.Reg.rsp + 8#64 = evalSymExpr ρ (offE (ss.regs X64.Reg.rsp) 8#64) := by
      rw [eval_offE, ← hm.regs]
    obtain ⟨a', ha, ma, _, _⟩ := mem_opdWrite X ρ base _ s2 _ next .q dst e v henv h2 hl2
      (machRel_setReg (r1.mach hm) X64.Reg.rsp hsp) (by rw [ev]; rfl)
    refine ⟨_, ?_, machRel_go ma next⟩
    simp only [X64.execMem, X64.State.readMem, hv, ha, Except.map]

theorem leave_sym {fr : Frame} {ss ss' : SymState} {next : BitVec 64}
    (h : symLeave fr ss next = .ok ss') : SymNext ss ss' next := by
  unfold symLeave at h
  split at h
  · cases h
  · rename_i v s1 h1
    cases h
    exact (((symLoad_shape h1).grows.setReg _ _).setReg _ _).go _

theorem leave_real {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss ss' : SymState} {a : X64.State} {next : BitVec 64}
    (henv : BlockEnv X ρ base) (h : symLeave X.fr ss next = .ok ss') (hlog : LogOk X ρ ss')
    (hm : MachRel ρ base ss a) : ∃ a', X64.execMem a next .leave = .ok a' ∧ MachRel ρ base ss' a' := by
  unfold symLeave at h
  split at h
  · cases h
  · rename_i e s1 h1
    cases h
    have r1 := symLoad_shape h1
    have hl1 : LogOk X ρ s1 := hlog.same rfl rfl
    obtain ⟨v, hv, _, ev⟩ := symLoad_real henv h1 hl1 hm
    rw [← hm.regs] at hv
    have hsp : a.gprs X64.Reg.rbp + 8#64 = evalSymExpr ρ (offE (ss.regs X64.Reg.rbp) 8#64) := by
      rw [eval_offE, ← hm.regs]
    refine ⟨_, ?_, machRel_go (machRel_setReg (machRel_setReg (r1.mach hm) X64.Reg.rsp hsp) X64.Reg.rbp
      (show v = _ from ev.symm)) next⟩
    simp only [X64.execMem, X64.State.readMem, hv]

theorem pxor_sym {fr : Frame} {ss ss' : SymState} {next : BitVec 64} {dst : X64.XReg} {src : X64.XOpd}
    (h : symPxor fr ss next dst src = .ok ss') : SymNext ss ss' next := by
  unfold symPxor at h
  split at h
  · cases h; exact ((Grows.refl _).setX _ _).go _
  · split at h
    · cases h
    · rename_i v s1 h1
      cases h
      have : ReadsMore ss s1 := by
        cases src with
        | reg r => cases h1; exact .refl _
        | mem x => exact symLoadX_shape  h1
      exact (this.grows.setX _ _).go _

theorem pxor_real {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss ss' : SymState} {a : X64.State} {next : BitVec 64}
    {dst : X64.XReg} {src : X64.XOpd} (henv : BlockEnv X ρ base) (h : symPxor X.fr ss next dst src = .ok ss')
    (hlog : LogOk X ρ ss') (hm : MachRel ρ base ss a) :
    ∃ a', X64.execMem a next (.pxor dst src) = .ok a' ∧ MachRel ρ base ss' a' := by
  unfold symPxor at h
  split at h
  · rename_i he
    cases h
    subst he
    refine ⟨_, rfl, machRel_go (machRel_setX hm dst ?_) next⟩
    rw [BitVec.xor_self]
    change 0#128 = X64.joinX 0#64 0#64
    decide
  · split at h
    · cases h
    · rename_i v s1 h1
      cases h
      obtain ⟨r1, hr⟩ := symReadX_real henv h1 (hlog.same rfl rfl) hm
      refine ⟨_, ?_, machRel_go (machRel_setX (r1.mach hm) dst
        (v := a.xmm dst ^^^ X64.joinX (evalSymExpr ρ v.2) (evalSymExpr ρ v.1)) ?_) next⟩
      · simp only [X64.execMem, hr, Except.map]
      · rw [hm.xmm, join_xor, eval_xorE, eval_xorE]

theorem readOpd_trunc {a : X64.State} {next : BitVec 64} {wd : Width} {o : X64.Opd} {v : BitVec 64}
    (h : a.readOpd next wd o = .ok v) : X64.trunc wd v = v := by
  cases o with
  | reg r => cases h; exact trunc_trunc _ _
  | imm v => cases h; exact trunc_trunc _ _
  | high r =>
    simp only [X64.State.readOpd] at h
    split at h
    · rename_i hb; subst hb; cases h; exact trunc_trunc _ _
    · cases h
  | mem x =>
    simp only [X64.State.readOpd, X64.State.readMem] at h
    split at h
    · rename_i hv; cases h; exact load_trunc hv
    · cases h

theorem toX_sym {fr : Frame} {ss ss' : SymState} {next : BitVec 64} {wd : Width} {dst : X64.XReg} {src : X64.Opd}
    (h : symToX fr ss next wd dst src = .ok ss') : SymNext ss ss' next := by
  unfold symToX at h
  split at h
  · split at h
    · cases h
    · rename_i v s1 h1
      cases h
      exact ((mem_opdSym.1 _ _ _ _ _ _ _ _ h1).grows.setX _ _).go _
  · cases h

theorem toX_real {X : Ctx} {ρ : SymEnv} {base : MemFn} {ss ss' : SymState} {a : X64.State} {next : BitVec 64}
    {wd : Width} {dst : X64.XReg} {src : X64.Opd} (henv : BlockEnv X ρ base)
    (h : symToX X.fr ss next wd dst src = .ok ss') (hlog : LogOk X ρ ss') (hm : MachRel ρ base ss a) :
    ∃ a', X64.execMem a next (.toX wd dst src) = .ok a' ∧ MachRel ρ base ss' a' := by
  unfold symToX at h
  split at h
  · rename_i hw
    split at h
    · cases h
    · rename_i e s1 h1
      cases h
      have r1 := mem_opdSym.1 _ _ _ _ _ _ _ _ h1
      obtain ⟨v, hv, ev⟩ := mem_opdRead X ρ base ss s1 a next wd false src e henv h1 (hlog.same rfl rfl) hm
      refine ⟨_, ?_, machRel_go (machRel_setX (r1.mach hm) dst (v := X64.joinX 0#64 v) ?_) next⟩
      · simp only [X64.execMem, hw, hv, ite_true, Except.map]
      · rw [ev]
        change _ = X64.joinX 0#64 (X64.trunc wd v)
        rw [readOpd_trunc hv]
  · cases h

theorem mem_sym : FamilySym symMem := by
  intro fr ss ss' next i h
  cases i with
  | push src => exact push_sym h
  | pop dst => exact pop_sym h
  | leave => exact leave_sym h
  | xload al dst x =>
    simp only [symMem] at h
    split at h
    · cases h
    · rename_i v s1 h1
      cases h
      exact ((symLoadX_shape h1).grows.setX _ _).go _
  | xstore al x src =>
    obtain ⟨s1, h1, rfl⟩ := except_map_ok h
    exact (symStoreX_shape h1).go _
  | xmov dst src => cases h; exact ((Grows.refl _).setX _ _).go _
  | pxor dst src => exact pxor_sym h
  | toX wd dst src => exact toX_sym h
  | ofX wd dst src =>
    simp only [symMem] at h
    split at h
    · obtain ⟨s1, h1, rfl⟩ := except_map_ok h
      exact (mem_opdSym.2 _ _ _ _ _ _ _ h1).grows.go _
    · cases h
  | xmovLow dst src => cases h; exact ((Grows.refl _).setX _ _).go _
  | fsLoad dst disp =>
    simp only [symMem] at h
    split at h
    · cases h
    · rename_i v s1 h1
      cases h
      exact ((symLoad_shape h1).grows.setReg _ _).go _

theorem mem_real : FamilyReal symMem X64.execMem := by
  intro X ρ base ss ss' a next i henv h hlog _ _ hm
  cases i with
  | push src => exact push_real henv h hlog hm
  | pop dst => exact pop_real henv h hlog hm
  | leave => exact leave_real henv h hlog hm
  | xload al dst x =>
    simp only [symMem] at h
    split at h
    · cases h
    · rename_i v s1 h1
      cases h
      have r1 := symLoadX_shape h1
      have hr := symLoadX_real henv h1 (hlog.same rfl rfl) hm
      rw [eval_symEa next x hm.regs] at hr
      refine ⟨_, ?_, machRel_go (machRel_setX (r1.mach hm) dst rfl) next⟩
      simp only [X64.execMem, hr, Except.map]
  | xstore al x src =>
    obtain ⟨s1, h1, rfl⟩ := except_map_ok h
    obtain ⟨a', ha, ma⟩ := symStoreX_real henv h1 (hlog.same rfl rfl) hm (hm.xmm src)
    rw [eval_symEa next x hm.regs] at ha
    refine ⟨_, ?_, machRel_go ma next⟩
    simp only [X64.execMem, ha, Except.map]
  | xmov dst src => cases h; exact ⟨_, rfl, machRel_go (machRel_setX hm dst (hm.xmm src)) next⟩
  | pxor dst src => exact pxor_real henv h hlog hm
  | toX wd dst src => exact toX_real henv h hlog hm
  | ofX wd dst src =>
    simp only [symMem] at h
    split at h
    · rename_i hw
      obtain ⟨s1, h1, rfl⟩ := except_map_ok h
      obtain ⟨a', ha, ma, _, _⟩ := mem_opdWrite X ρ base ss s1 a next wd dst _ (X64.lowX (a.xmm src)) henv h1 (hlog.same rfl rfl) hm
        (by rw [hm.xmm, lowX_join])
      refine ⟨_, ?_, machRel_go ma next⟩
      simp only [X64.execMem, hw, ha, ite_true, Except.map]
    · cases h
  | xmovLow dst src =>
    cases h
    refine ⟨_, rfl, machRel_go (machRel_setX hm dst ?_) next⟩
    rw [hm.xmm, lowX_join]; rfl
  | fsLoad dst disp =>
    simp only [symMem] at h
    split at h
    · cases h
    · rename_i e s1 h1
      cases h
      have r1 := symLoad_shape h1
      obtain ⟨v, hv, _, ev⟩ := symLoad_real henv h1 (hlog.same rfl rfl) hm
      rw [eval_offE, evalSymExpr, ← hm.fs] at hv
      refine ⟨_, ?_, machRel_go (machRel_setReg (r1.mach hm) dst (v := v) ?_) next⟩
      · simp only [X64.execMem, X64.State.readMem, hv, Except.map]
      · rw [ev]; rfl

theorem memGoal : MemGoal := ⟨mem_opdSym, mem_opdRead, mem_opdWrite, mem_sym, mem_real, mem_known, mem_keep⟩

def memMore : List X64.MemInstr := [
  .xload false 0 ⟨.reg 5, none, -24#64⟩, .xload false 0 ⟨.reg 3, none, 0#64⟩, .xload true 0 ⟨.reg 5, none, -32#64⟩,
  .xstore false ⟨.reg 5, none, -24#64⟩ 0, .xstore false ⟨.reg 3, none, 8#64⟩ 0, .xstore true ⟨.reg 5, none, -32#64⟩ 0,
  .xmov 1 0, .pxor 0 (.reg 0), .pxor 0 (.reg 1), .toX .q 0 (.reg 0), .ofX .q (.reg 0) 0, .push (.imm 7#64),
  .push (rbpSlot (-24#64)), .pop (rbpSlot (-24#64)), .xmovLow 0 1,
  .fsLoad 0 0#64, .fsLoad 9 8#64]

theorem accepts_of_all {ι : Type} {sym : Frame → SymState → BitVec 64 → ι → Except Refusal SymState} {ss : SymState}
    {is : List ι} (h : is.all (fun i => (sym frame0 ss 0x1004#64 i).toOption.isSome) = true) : Accepts sym ss is :=
  fun i hi => List.all_eq_true.mp h i hi

theorem mem_accept : Accepts symMem bodyState memSome := accepts_of_all (by decide +kernel)

theorem mem_acceptMore : Accepts symMem bodyState memMore := accepts_of_all (by decide +kernel)

theorem mem_prologue : Accepts symMem entryState [.push (.reg 5)] := accepts_of_all (by decide +kernel)

theorem simpConst_un (op : A64Leaf.SymUn) (wd : A64.Width) (a : SymExpr) :
    simpConst (.un op wd a) = match simpConst a with
      | .const x => .const (A64Leaf.evalSymUn op wd x)
      | .ite c (.const x) (.const y) => .ite c (.const (A64Leaf.evalSymUn op wd x)) (.const (A64Leaf.evalSymUn op wd y))
      | a' => A64Leaf.simpUn op wd a' := by
  rw [simpConst]
  generalize simpConst a = e
  cases e with
  | ite c t f => cases t <;> cases f <;> rfl
  | _ => rfl

theorem simpConst_or (a b : SymExpr) :
    simpConst (.bin .or .x a b) = match simpConst a, simpConst b with
      | .const x, .const y => .const (A64Leaf.evalSymBin .or .x x y)
      | a', b' => A64Leaf.simpBin .or .x a' b' := by
  rw [simpConst]
  cases simpConst a <;> cases simpConst b <;> rfl

theorem mem_boolRead (next : BitVec 64) (ss : SymState) (e : SymExpr) (c : SymCond)
    (hc : simpConst (.ite c (.const 1#64) (.const 0#64)) = .ite c (.const 1#64) (.const 0#64))
    (h : symReadOpd frame0 (bodyState.writeReg 0 .b (.ite c (.const 1#64) (.const 0#64))) next .b false (.reg 0) =
      .ok (e, ss)) : e = .ite c (.const 1#64) (.const 0#64) := by
  have h1 : simpConst (.un (.zext 8) .x (.ite c (.const 1#64) (.const 0#64))) = .ite c (.const 1#64) (.const 0#64) := by
    rw [simpConst_un, hc]; rfl
  obtain ⟨m, hm⟩ : ∃ m, simpConst (mergeE .b (.var (regVar 0)) (.ite c (.const 1#64) (.const 0#64))) =
      .bin .or .x (.bin .and .x (.var (regVar 0)) (.const m)) (.ite c (.const 1#64) (.const 0#64)) ∧ lowZero 8 m = true ∧
      simpConst (.bin .and .x (.var (regVar 0)) (.const m)) = .bin .and .x (.var (regVar 0)) (.const m) := by
    refine ⟨0xffff_ffff_ffff_ff00#64, ?_, rfl, rfl⟩
    change simpConst (.bin .or .x _ (.un (.zext 8) .x _)) = _
    rw [simpConst_or, h1]; rfl
  obtain ⟨h2, h4, h5⟩ := hm
  have h3 : (bodyState.writeReg 0 .b (.ite c (.const 1#64) (.const 0#64))).regs 0 =
      .bin .or .x (.bin .and .x (.var (regVar 0)) (.const m)) (.ite c (.const 1#64) (.const 0#64)) := h2
  have h6 : simpConst (.bin .or .x (.bin .and .x (.var (regVar 0)) (.const m)) (.ite c (.const 1#64) (.const 0#64))) =
      .bin .or .x (.bin .and .x (.var (regVar 0)) (.const m)) (.ite c (.const 1#64) (.const 0#64)) := by
    rw [simpConst_or, h5, hc]; rfl
  simp only [symReadOpd, h3, readE] at h
  cases h
  simp only [narrowE, Bool.false_eq_true, ite_false, h6, X64.Width.bits, lowE, lowZeroE, h4, ite_true]
  rfl

end X64Leaf.Sim

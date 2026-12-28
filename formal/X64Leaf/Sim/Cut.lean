import X64Leaf.Sim.Goal

set_option autoImplicit false

namespace X64Leaf.Sim.Cut

open X64Leaf.Cuts
open X64 (MemFn)
open A64Leaf (Code TrapEnv SymExpr SymEnv SymWrite SymWriteIr evalSymExpr evalSymCond applyMemWrite applyByteAt
  initLeafIrState ValRep ValRepAt canonizeExpr IrEnvFindRel IrEnvMemLe NonNegVarsOk CanonIntsOk exprMemLe)

theorem byte_same {m : MemFn} {a : BitVec 64} {b : BitVec 8} (h : m a = some b) : applyByteAt m a b = m := by
  funext x
  unfold applyByteAt
  split
  · rename_i e; rw [e, h]
  · rfl

theorem lt8 {i : Nat} (h : i < 8) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega

theorem join16 (b0 b1 : BitVec 8) :
    ((b1.setWidth 16 <<< 8) ||| b0.setWidth 16).setWidth 8 = b0 ∧
    (((b1.setWidth 16 <<< 8) ||| b0.setWidth 16) >>> 8).setWidth 8 = b1 := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    rcases lt8 hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]

theorem join32 (b0 b1 b2 b3 : BitVec 8) :
    let v := ((b3.setWidth 32 <<< 24) ||| (b2.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8) ||| b0.setWidth 32)
    v.setWidth 8 = b0 ∧ (v >>> 8).setWidth 8 = b1 ∧ (v >>> 16).setWidth 8 = b2 ∧ (v >>> 24).setWidth 8 = b3 := by
  intro v
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    rcases lt8 hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [v, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]

theorem join64 (lo hi : BitVec 32) :
    ((hi.setWidth 64 <<< 32) ||| lo.setWidth 64).setWidth 32 = lo ∧
    (((hi.setWidth 64 <<< 32) ||| lo.setWidth 64) >>> 32).setWidth 32 = hi := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i h
  · simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, h, show i < 64 by omega]
  · simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, h,
      show 32 + i < 64 by omega, show ¬ 32 + i < 32 by omega, show i < 64 by omega]

theorem load32_bytes {m : MemFn} {a : BitVec 64} {v : BitVec 32} (h : X64.load32 m a = some v) :
    m a = some (v.setWidth 8) ∧ m (a + 1#64) = some ((v >>> 8).setWidth 8) ∧
    m (a + 2#64) = some ((v >>> 16).setWidth 8) ∧ m (a + 3#64) = some ((v >>> 24).setWidth 8) := by
  unfold X64.load32 at h
  cases h0 : m a with
  | none => simp [h0] at h
  | some b0 => cases h1 : m (a + 1#64) with
    | none => simp [h0, h1] at h
    | some b1 => cases h2 : m (a + 2#64) with
      | none => simp [h0, h1, h2] at h
      | some b2 => cases h3 : m (a + 3#64) with
        | none => simp [h0, h1, h2, h3] at h
        | some b3 =>
          simp only [h0, h1, h2, h3, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
          subst h
          obtain ⟨j0, j1, j2, j3⟩ := join32 b0 b1 b2 b3
          exact ⟨congrArg some j0.symm, congrArg some j1.symm, congrArg some j2.symm, congrArg some j3.symm⟩

theorem load64_words {m : MemFn} {a v : BitVec 64} (h : X64.load64 m a = some v) :
    X64.load32 m a = some (v.setWidth 32) ∧ X64.load32 m (a + 4#64) = some ((v >>> 32).setWidth 32) := by
  unfold X64.load64 at h
  cases h0 : X64.load32 m a with
  | none => simp [h0] at h
  | some lo => cases h1 : X64.load32 m (a + 4#64) with
    | none => simp [h0, h1] at h
    | some hi =>
      simp only [h0, h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      subst h
      obtain ⟨j0, j1⟩ := join64 lo hi
      exact ⟨congrArg some j0.symm, congrArg some j1.symm⟩

theorem add4 (a : BitVec 64) : a + 4#64 + 1#64 = a + 5#64 ∧ a + 4#64 + 2#64 = a + 6#64 ∧ a + 4#64 + 3#64 = a + 7#64 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [BitVec.add_assoc] <;> rfl

theorem store_back {m : MemFn} {wd : X64.Width} {a v : BitVec 64} (h : X64.load m wd a = some v) :
    applyMemWrite m (mwOf wd) a v = m := by
  cases wd with
  | b =>
    simp only [X64.load, Option.map_eq_some_iff] at h
    obtain ⟨b, hb, rfl⟩ := h
    simp only [mwOf, applyMemWrite]
    rw [show (b.setWidth 64).setWidth 8 = b by simp]
    exact byte_same hb
  | w =>
    simp only [X64.load, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    unfold X64.load16 at hx
    cases h0 : m a with
    | none => simp [h0] at hx
    | some b0 => cases h1 : m (a + 1#64) with
      | none => simp [h0, h1] at hx
      | some b1 =>
        simp only [h0, h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hx
        subst hx
        obtain ⟨j0, j1⟩ := join16 b0 b1
        generalize (b1.setWidth 16 <<< 8) ||| b0.setWidth 16 = x at j0 j1 ⊢
        have e : (x.setWidth 64).setWidth 16 = x := by simp
        change applyByteAt (applyByteAt m a (((x.setWidth 64).setWidth 16).setWidth 8)) (a + 1#64)
          ((((x.setWidth 64).setWidth 16) >>> 8).setWidth 8) = m
        rw [e, j0, j1, byte_same h0, byte_same h1]
  | d =>
    simp only [X64.load, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    obtain ⟨h0, h1, h2, h3⟩ := load32_bytes hx
    have e : (x.setWidth 64).setWidth 32 = x := by simp
    change applyByteAt (applyByteAt (applyByteAt (applyByteAt m a (((x.setWidth 64).setWidth 32).setWidth 8))
      (a + 1#64) ((((x.setWidth 64).setWidth 32) >>> 8).setWidth 8))
      (a + 2#64) ((((x.setWidth 64).setWidth 32) >>> 16).setWidth 8))
      (a + 3#64) ((((x.setWidth 64).setWidth 32) >>> 24).setWidth 8) = m
    rw [e, byte_same h0, byte_same h1, byte_same h2, byte_same h3]
  | q =>
    simp only [X64.load] at h
    obtain ⟨hl, hh⟩ := load64_words h
    obtain ⟨h0, h1, h2, h3⟩ := load32_bytes hl
    obtain ⟨h4, h5, h6, h7⟩ := load32_bytes hh
    obtain ⟨e5, e6, e7⟩ := add4 a
    rw [e5] at h5; rw [e6] at h6; rw [e7] at h7
    simp only [mwOf, applyMemWrite]
    rw [byte_same h0, byte_same h1, byte_same h2, byte_same h3, byte_same h4, byte_same h5, byte_same h6, byte_same h7]

theorem writes_back {ρ : SymEnv} {m : MemFn} {ws : List SymWrite}
    (h : ∀ w ∈ ws, ∃ wd, w.mw = mwOf wd ∧ X64.load m wd (evalSymExpr ρ w.addr) = some (evalSymExpr ρ w.val)) :
    applySymWrites ρ m ws = m := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨wd, hw, hl⟩ := h w List.mem_cons_self
    simp only [applySymWrites]
    rw [ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), hw]
    exact store_back hl

theorem at_toNat {L : Layout} {c : Code} (hL : L.Ok c) {rel : Int} (h1 : L.frame.low ≤ rel) (h2 : rel ≤ L.frame.high) :
    ((L.at rel).toNat : Int) = (L.entrySp.toNat : Int) + rel := by
  have hb := hL.base
  have ht := hL.top
  simp only [Frame.low] at h1
  simp only [Frame.high] at h2
  unfold Layout.at
  rw [BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

theorem at_in_frame {L : Layout} {c : Code} (hL : L.Ok c) {rel : Int} {n : Nat} (h1 : L.frame.low ≤ rel)
    (h2 : rel + (n : Int) ≤ L.frame.high) (h3 : L.frame.clear rel n = true) : L.frameSpan.contains (L.at rel) n = true := by
  have ha := at_toNat hL h1 (by omega)
  have hb := hL.base
  have ht := hL.top
  have hs := hL.size
  have h1' := h1
  simp only [Frame.low, Frame.high, Frame.bytes] at h1 h2 hs
  unfold A64Leaf.Span.contains
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by omega, by omega, ?_⟩
  rw [hL.holes]
  refine A64Leaf.Holes.apart_move h3 ?_
  simp only [Frame.low] at h1' ⊢
  omega

theorem eval_relE {ρ : SymEnv} {L : Layout} (h : ρ.vars entryVar = L.entrySp) (rel : Int) :
    evalSymExpr ρ (relE rel) = L.at rel := by
  simp only [relE, evalSymExpr, A64Leaf.evalSymBin, A64.State.maskWidth, h, Layout.at]

def startVars (L : Layout) (a0 a : X64.State) (id : Nat) : BitVec 64 :=
  if id = entryVar then L.entrySp
  else if id = retVar then retAddr L a0
  else if id = A64Leaf.threadVar then L.thread
  else if id < 10200 then a0.gprs (Fin.ofNat 16 (id - 10100))
  else if id < 20000 then a.junk (id - 10200)
  else if id < 30000 then a.gprs (Fin.ofNat 16 (id - 20000))
  else if id < 40000 then
    if (id - 30000) % 2 = 0 then X64.lowX (a.xmm (Fin.ofNat 16 ((id - 30000) / 2)))
    else X64.highX (a.xmm (Fin.ofNat 16 ((id - 30000) / 2)))
  else if (id - 40000) % 8 < 4 then
    (X64.load a.mem (widOf ((id - 40000) % 8)) (L.at (Frame.slot ((id - 40000) / 8)))).getD 0#64
  else (X64.load a.mem (widOf ((id - 40000) % 8 - 4)) (L.at (Frame.arg ((id - 40000) / 8)))).getD 0#64

section Vars

variable (L : Layout) (a0 a : X64.State)

theorem vars_entry : startVars L a0 a entryVar = L.entrySp := rfl

theorem vars_ret : startVars L a0 a retVar = retAddr L a0 := rfl

theorem vars_thread : startVars L a0 a A64Leaf.threadVar = L.thread := rfl

theorem vars_orig (r : X64.Reg) : startVars L a0 a (origVar r) = a0.gprs r := by
  revert r; intro r
  have hr := r.isLt
  have e : Fin.ofNat 16 (origVar r - 10100) = r := by
    apply Fin.ext; simp only [origVar, Fin.ofNat]; omega
  unfold startVars
  rw [if_neg (by simp only [origVar, entryVar]; omega), if_neg (by simp only [origVar, retVar]; omega),
    if_neg (by simp only [origVar, A64Leaf.threadVar]; omega),
    if_pos (by simp only [origVar]; omega), e]

theorem vars_junk (n : Nat) (hn : n < junkMax) : startVars L a0 a (junkVar n) = a.junk n := by
  simp only [junkMax] at hn
  have h : ∀ j, j = 10200 + n → startVars L a0 a j = a.junk n := by
    intro j hj
    unfold startVars
    rw [if_neg (by simp only [entryVar]; omega), if_neg (by simp only [retVar]; omega),
    if_neg (by simp only [A64Leaf.threadVar]; omega), if_neg (by omega), if_pos (by omega),
      show j - 10200 = n by omega]
  exact h _ rfl

theorem vars_reg (r : X64.Reg) : startVars L a0 a (regVar r) = a.gprs r := by
  have hr := r.isLt
  have e : Fin.ofNat 16 (regVar r - 20000) = r := by
    apply Fin.ext; simp only [regVar, Fin.ofNat]; omega
  unfold startVars
  rw [if_neg (by simp only [regVar, entryVar]; omega), if_neg (by simp only [regVar, retVar]; omega),
    if_neg (by simp only [regVar, A64Leaf.threadVar]; omega),
    if_neg (by simp only [regVar]; omega), if_neg (by simp only [regVar]; omega), if_pos (by simp only [regVar]; omega), e]

theorem vars_low (r : X64.XReg) : startVars L a0 a (xmmVar r false) = X64.lowX (a.xmm r) := by
  have hr := r.isLt
  have hx : xmmVar r false = 30000 + 2 * r.val := rfl
  have e : Fin.ofNat 16 ((xmmVar r false - 30000) / 2) = r := by
    apply Fin.ext; rw [hx]; simp only [Fin.ofNat]; omega
  unfold startVars
  rw [if_neg (by rw [hx]; simp only [entryVar]; omega), if_neg (by rw [hx]; simp only [retVar]; omega),
    if_neg (by rw [hx]; simp only [A64Leaf.threadVar]; omega),
    if_neg (by rw [hx]; omega), if_neg (by rw [hx]; omega), if_neg (by rw [hx]; omega), if_pos (by rw [hx]; omega),
    if_pos (by rw [hx]; omega), e]

theorem vars_high (r : X64.XReg) : startVars L a0 a (xmmVar r true) = X64.highX (a.xmm r) := by
  have hr := r.isLt
  have hx : xmmVar r true = 30000 + 2 * r.val + 1 := rfl
  have e : Fin.ofNat 16 ((xmmVar r true - 30000) / 2) = r := by
    apply Fin.ext; rw [hx]; simp only [Fin.ofNat]; omega
  unfold startVars
  rw [if_neg (by rw [hx]; simp only [entryVar]; omega), if_neg (by rw [hx]; simp only [retVar]; omega),
    if_neg (by rw [hx]; simp only [A64Leaf.threadVar]; omega),
    if_neg (by rw [hx]; omega), if_neg (by rw [hx]; omega), if_neg (by rw [hx]; omega), if_pos (by rw [hx]; omega),
    if_neg (by rw [hx]; omega), e]

theorem vars_slot (below : Nat) (wd : X64.Width) : startVars L a0 a (slotVar below wd) =
    (X64.load a.mem wd (L.at (Frame.slot below))).getD 0#64 := by
  have hw : widIdx wd < 4 := by cases wd <;> decide
  have e1 : (slotVar below wd - 40000) % 8 = widIdx wd := by simp only [slotVar]; omega
  have e2 : (slotVar below wd - 40000) / 8 = below := by simp only [slotVar]; omega
  have e3 : widOf (widIdx wd) = wd := by cases wd <;> rfl
  unfold startVars
  rw [if_neg (by simp only [slotVar, entryVar]; omega), if_neg (by simp only [slotVar, retVar]; omega),
    if_neg (by simp only [slotVar, A64Leaf.threadVar]; omega),
    if_neg (by simp only [slotVar]; omega), if_neg (by simp only [slotVar]; omega),
    if_neg (by simp only [slotVar]; omega), if_neg (by simp only [slotVar]; omega), e1, if_pos hw, e2, e3]

theorem vars_arg (off : Nat) (wd : X64.Width) : startVars L a0 a (argVar off wd) =
    (X64.load a.mem wd (L.at (Frame.arg off))).getD 0#64 := by
  have hw : widIdx wd < 4 := by cases wd <;> decide
  have e1 : (argVar off wd - 40000) % 8 = 4 + widIdx wd := by simp only [argVar]; omega
  have e2 : (argVar off wd - 40000) / 8 = off := by simp only [argVar]; omega
  have e3 : widOf (widIdx wd) = wd := by cases wd <;> rfl
  unfold startVars
  rw [if_neg (by simp only [argVar, entryVar]; omega), if_neg (by simp only [argVar, retVar]; omega),
    if_neg (by simp only [argVar, A64Leaf.threadVar]; omega),
    if_neg (by simp only [argVar]; omega), if_neg (by simp only [argVar]; omega),
    if_neg (by simp only [argVar]; omega), if_neg (by simp only [argVar]; omega), e1, if_neg (by omega), e2,
    show 4 + widIdx wd - 4 = widIdx wd by omega, e3]

end Vars

theorem join_split (v : BitVec 128) : v = X64.joinX (X64.highX v) (X64.lowX v) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [X64.joinX, X64.highX, X64.lowX, BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 64
  · simp [h]
  · simp [h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

theorem place_eval {L : Layout} {a : X64.State} {ρ : SymEnv} {regs : X64.Reg → SymExpr} {a0 : X64.State}
    (hv : ρ.vars = startVars L a0 a) (hr : ∀ r, a.gprs r = evalSymExpr ρ (regs r)) {p : CutPlace} {x : BitVec 64}
    (h : readPlace L a p = some x) : evalSymExpr ρ (placeExpr regs p) = x := by
  cases p with
  | reg r => cases h; exact (hr r).symm
  | const v => cases h; rfl
  | addr rel =>
    cases h
    unfold placeExpr slotE
    rw [A64Leaf.eval_simpConst]
    exact eval_relE (by rw [hv]; rfl) rel
  | slot below wd =>
    simp only [readPlace] at h
    simp only [placeExpr, evalSymExpr, hv, vars_slot, h, Option.getD_some]
  | arg off wd =>
    simp only [readPlace] at h
    simp only [placeExpr, evalSymExpr, hv, vars_arg, h, Option.getD_some]

theorem place_memLe {regs : X64.Reg → SymExpr} (hr : ∀ r, exprMemLe 0 (regs r)) (p : CutPlace) :
    exprMemLe 0 (placeExpr regs p) := by
  cases p with
  | reg r => exact hr r
  | const v => exact A64Leaf.exprMemLe_const _
  | addr rel => exact A64Leaf.exprMemLe_simpConst (A64Leaf.exprMemLe_bin _ _ (A64Leaf.exprMemLe_var _) (A64Leaf.exprMemLe_const _))
  | slot below wd => exact A64Leaf.exprMemLe_var _
  | arg off wd => exact A64Leaf.exprMemLe_var _

theorem canonize_memLe {T : Ir.Types} {t : Ir.Ty} {mode : A64Leaf.RepMode} {e : SymExpr} (h : exprMemLe 0 e) :
    exprMemLe 0 (canonizeExpr T t mode e) := by
  unfold canonizeExpr
  split
  · split
    · exact A64Leaf.exprMemLe_un _ _ h
    · exact h
  · split
    · exact A64Leaf.exprMemLe_un _ _ h
    · exact h
  · exact A64Leaf.exprMemLe_un _ _ h
  · exact A64Leaf.exprMemLe_un _ _ h
  · exact h

theorem env_rel {T : Ir.Types} {L : Layout} {a : X64.State} {ρ : SymEnv} {regs : X64.Reg → SymExpr} {e : Ir.Env}
    {bs : List CutBinding}
    (hx : ∀ (p : CutPlace) (x : BitVec 64), readPlace L a p = some x → evalSymExpr ρ (placeExpr regs p) = x)
    (hb : ∀ b ∈ bs, BindingHolds T L a e b) : IrEnvFindRel T ρ e (bs.map (bindEnv T regs)) := by
  intro vid p hf
  obtain ⟨b, hbm, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
  have hid : b.vid = vid := by simpa [bindEnv] using List.find?_some hf
  obtain ⟨v, x, hv, hp, hr⟩ := hb b hbm
  exact ⟨v, by rw [← hid]; exact hv, A64Leaf.canonize_valRepAt (hx _ _ hp) hr⟩

theorem nn_ok {T : Ir.Types} {L : Layout} {a : X64.State} {ρ : SymEnv} {regs : X64.Reg → SymExpr} {e : Ir.Env}
    {bs : List CutBinding}
    (hx : ∀ (p : CutPlace) (x : BitVec 64), readPlace L a p = some x → evalSymExpr ρ (placeExpr regs p) = x)
    (hb : ∀ b ∈ bs, BindingHolds T L a e b) : NonNegVarsOk ρ (bs.filterMap (bindNn T regs)) := by
  intro id hid
  obtain ⟨b, hbm, hbn⟩ := List.mem_filterMap.mp hid
  obtain ⟨v, x, hv, hp, hr⟩ := hb b hbm
  have hxe := hx _ _ hp
  unfold bindNn at hbn
  split at hbn
  · rename_i id' bw he hm hk
    split at hbn
    · rename_i hlt
      cases hbn
      rw [he] at hxe; rw [hm] at hr
      have := A64Leaf.ValRep_nonNeg T b.ty v x hr (by rw [hk]; exact hlt)
      rw [← hxe] at this; exact this.1
    · cases hbn
  · rename_i id' he hm hk
    cases hbn
    rw [he] at hxe; rw [hm] at hr
    have := A64Leaf.ValRep_nonNeg T b.ty v x hr (by rw [hk]; trivial)
    rw [← hxe] at this; exact this.1
  · rename_i id' he hm hk
    cases hbn
    rw [he] at hxe; rw [hm] at hr
    have := A64Leaf.ValRep_nonNeg T b.ty v x hr (by rw [hk]; trivial)
    rw [← hxe] at this; exact this.1
  · cases hbn

theorem zext32_small {z : Int} (h0 : 0 ≤ z) (h1 : z < 2 ^ 32) :
    A64Leaf.zextBv 32 (BitVec.ofInt 64 z) = BitVec.ofInt 64 z := by
  simp only [A64Leaf.zextBv, show ¬ (32 ≥ 64) by omega, ite_false]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  omega

theorem ci_ok {T : Ir.Types} {L : Layout} {a : X64.State} {ρ : SymEnv} {regs : X64.Reg → SymExpr} {e : Ir.Env}
    {bs : List CutBinding}
    (hx : ∀ (p : CutPlace) (x : BitVec 64), readPlace L a p = some x → evalSymExpr ρ (placeExpr regs p) = x)
    (hb : ∀ b ∈ bs, BindingHolds T L a e b) : CanonIntsOk ρ (bs.filterMap (bindCi T regs)) := by
  intro q hq
  obtain ⟨b, hbm, hbn⟩ := List.mem_filterMap.mp hq
  obtain ⟨v, x, hv, hp, hr⟩ := hb b hbm
  have hxe := hx _ _ hp
  unfold bindCi at hbn
  split at hbn
  · rename_i id s bw he hm hk
    split at hbn
    · rename_i hlt
      cases hbn
      rw [he] at hxe; rw [hm] at hr
      change ρ.vars id = x at hxe
      have hr' : ValRep T b.ty v x := hr
      cases v with
      | int z =>
        cases s
        · simpa [hxe] using A64Leaf.valRep_int_zext_eq T b.ty bw z x hk hlt hr'
        · simpa [hxe] using A64Leaf.valRep_int_sext_eq T b.ty bw z x hk hlt hr'
      | _ => unfold ValRep at hr'; rw [hk] at hr'; exact hr'.elim
    · cases hbn
  · rename_i id he hm hk
    cases hbn
    rw [he] at hxe; rw [hm] at hr
    change ρ.vars id = x at hxe
    have hr' : ValRep T b.ty v x := hr
    unfold ValRep at hr'; rw [hk] at hr'
    cases v with
    | bool y => simp only at hr'; subst hr'; simp only [hxe]; cases y <;> decide
    | _ => exact hr'.elim
  · rename_i id he hm hk
    cases hbn
    rw [he] at hxe; rw [hm] at hr
    change ρ.vars id = x at hxe
    have hr' : ValRep T b.ty v x := hr
    unfold ValRep at hr'; rw [hk] at hr'
    cases v with
    | int z =>
      obtain ⟨h0, h1, rfl⟩ := hr'
      simp only [hxe, Bool.false_eq_true, ite_false]
      exact zext32_small h0 h1
    | _ => exact hr'.elim
  · cases hbn

theorem start_regs {T : Ir.Types} {L : Layout} {c : Code} {f : Ir.FnId} {cs : CutSpec} {a0 a : X64.State}
    {s : Ir.State} {ρ : SymEnv} (h : CutRelX64 T L c f cs a0 s a) (hv : ρ.vars = startVars L a0 a) (r : X64.Reg) :
    a.gprs r = evalSymExpr ρ ((startState T L.frame cs).regs r) := by
  have he : ρ.vars entryVar = L.entrySp := by rw [hv]; rfl
  simp only [startState]
  by_cases h0 : cs.blk = 0
  · have E := h.entry h0
    simp only [h0, ite_true]
    unfold entryRegs
    by_cases h1 : r = X64.Reg.rsp
    · subst h1; rw [if_pos rfl]; exact E.sp.trans he.symm
    · rw [if_neg h1]
      by_cases h2 : r ∈ calleeSaved
      · rw [if_pos h2]; simp only [evalSymExpr, hv, vars_orig]; exact E.regs r h2
      · rw [if_neg h2]; simp only [evalSymExpr, hv, vars_reg]
  · have B := h.body h0
    simp only [h0, ite_false]
    unfold bodyRegs
    by_cases h1 : r = X64.Reg.rsp
    · subst h1; rw [if_pos rfl, eval_relE he]; exact B.sp
    · rw [if_neg h1]
      by_cases h2 : r = X64.Reg.rbp
      · subst h2; rw [if_pos rfl, eval_relE he]; exact B.saved.rbp
      · rw [if_neg h2]
        by_cases h3 : r ∈ savable ∧ r ∉ L.frame.saved.map Prod.fst
        · rw [if_pos h3]; simp only [evalSymExpr, hv, vars_orig]; exact B.saved.kept r h3.1 h3.2
        · rw [if_neg h3]; simp only [evalSymExpr, hv, vars_reg]

theorem at_zero (L : Layout) : L.at 0 = L.entrySp := by simp [Layout.at]

theorem start_writes {T : Ir.Types} {L : Layout} {c : Code} {f : Ir.FnId} {cs : CutSpec} {a0 a : X64.State}
    {s : Ir.State} {ρ : SymEnv} (h : CutRelX64 T L c f cs a0 s a) (hv : ρ.vars = startVars L a0 a) :
    ∀ w ∈ (startState T L.frame cs).writes, w.space = .frame ∧
      ∃ wd, w.mw = mwOf wd ∧ X64.load a.mem wd (evalSymExpr ρ w.addr) = some (evalSymExpr ρ w.val) := by
  have he : ρ.vars entryVar = L.entrySp := by rw [hv]; rfl
  obtain ⟨e, hfr, hb⟩ := h.frame
  have hent : X64.load64 a.mem L.entrySp = some (retAddr L a0) →
      ∀ w ∈ entryWrites, w.space = .frame ∧
        ∃ wd, w.mw = mwOf wd ∧ X64.load a.mem wd (evalSymExpr ρ w.addr) = some (evalSymExpr ρ w.val) := by
    intro hl w hw
    simp only [entryWrites, List.mem_singleton] at hw
    subst hw
    refine ⟨rfl, .q, rfl, ?_⟩
    simp only [Cuts.frameW]
    rw [eval_relE he, at_zero]
    simp only [evalSymExpr, hv, vars_ret]
    exact hl
  intro w hw
  simp only [startState] at hw
  rcases List.mem_append.mp hw with hw | hw
  · obtain ⟨b, hbm, hbw⟩ := List.mem_filterMap.mp hw
    unfold slotWrite at hbw
    split at hbw
    · rename_i below wd hp
      cases hbw
      obtain ⟨v, x, _, hr, _⟩ := hb b hbm
      rw [hp] at hr
      simp only [readPlace] at hr
      refine ⟨rfl, wd, rfl, ?_⟩
      simp only [Cuts.frameW]
      rw [eval_relE he]
      simp only [evalSymExpr, hv, vars_slot, hr, Option.getD_some]
    · rename_i off wd hp
      cases hbw
      obtain ⟨v, x, _, hr, _⟩ := hb b hbm
      rw [hp] at hr
      simp only [readPlace] at hr
      refine ⟨rfl, wd, rfl, ?_⟩
      simp only [Cuts.frameW]
      rw [eval_relE he]
      simp only [evalSymExpr, hv, vars_arg, hr, Option.getD_some]
    · cases hbw
  · by_cases h0 : cs.blk = 0
    · rw [if_pos h0] at hw
      exact hent (h.entry h0).ret w hw
    · rw [if_neg h0] at hw
      have S := (h.body h0).saved
      simp only [bodyWrites] at hw
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
        refine ⟨rfl, .q, rfl, ?_⟩
        simp only [Cuts.frameW]
        rw [eval_relE he]
        simp only [evalSymExpr, hv, vars_orig]
        exact S.saved p hp
      · rcases List.mem_cons.mp hw with rfl | hw
        · refine ⟨rfl, .q, rfl, ?_⟩
          simp only [Cuts.frameW]
          rw [eval_relE he]
          simp only [evalSymExpr, hv, vars_orig]
          exact S.rbpSlot
        · exact hent S.ret w hw

theorem irWrites_none {ws : List SymWrite} (h : ∀ w ∈ ws, w.space = .frame) : SymWriteIr ws = [] := by
  unfold SymWriteIr
  rw [List.filter_eq_nil_iff]
  intro w hw
  rw [h w hw]
  decide

theorem start_memLe (T : Ir.Types) (fr : Frame) (cs : CutSpec) (r : X64.Reg) :
    exprMemLe 0 ((startState T fr cs).regs r) := by
  have hrel : ∀ rel, exprMemLe 0 (relE rel) := fun rel =>
    A64Leaf.exprMemLe_bin _ _ (A64Leaf.exprMemLe_var _) (A64Leaf.exprMemLe_const _)
  simp only [startState]
  split
  · unfold entryRegs
    repeat' split
    all_goals exact A64Leaf.exprMemLe_var _
  · unfold bodyRegs
    repeat' split
    all_goals first | exact hrel _ | exact A64Leaf.exprMemLe_var _

theorem block_starts : BlockStarts := by
  intro X cs s a st hX hcs hcut hst
  simp only [startBlock, Except.ok.injEq] at hst
  subst hst
  obtain ⟨e, hfr, hb⟩ := hcut.frame
  refine ⟨startVars X.L X.a0 a, rfl, rfl, ?_, rfl, ?_, ?_⟩
  · exact irWrites_none (fun w hw => (start_writes hcut (ρ := ⟨startVars X.L X.a0 a, fun _ => a.mem, 0#64⟩) rfl w hw).1)
  · intro p hp
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
    exact canonize_memLe (place_memLe (start_memLe _ _ _) _)
  · intro ρ hv h0
    have hregs := start_regs hcut hv
    have hx : ∀ (p : CutPlace) (x : BitVec 64), readPlace X.L a p = some x →
        evalSymExpr ρ (placeExpr (startState X.T X.L.frame cs).regs p) = x := fun p x => place_eval hv hregs
    have hw := start_writes hcut hv
    refine ⟨⟨hX.layout, hX.retOut, ?_, ?_, ?_, h0, hcut.mem.code, hcut.mem.frame, by rw [hv]; rfl⟩,
      ⟨hcut.pc, hregs, ?_, ?_, ?_, ?_, ?_, by rw [hv]; exact hcut.fs⟩, ?_, nn_ok hx hb, ci_ok hx hb,
      A64Leaf.Facts.startPath_ok (env_rel hx hb) (hcut.facts _ (by rw [hfr]; exact List.mem_singleton_self _))⟩
    · rw [hv]; rfl
    · rw [hv]; rfl
    · intro r _; rw [hv, vars_orig]
    · intro r
      simp only [startState, evalSymExpr, hv, vars_low, vars_high]
      exact join_split _
    · exact ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
    · exact (writes_back (fun w h => (hw w h).2)).symm
    · simp only [irCount, startBlock]
      rw [irWrites_none (fun w h => (hw w h).1)]; rfl
    · intro n hn
      have hn : 0 + n < junkMax := hn
      show a.junk n = ρ.vars (junkVar (0 + n))
      rw [hv, Nat.zero_add, vars_junk _ _ _ _ (by omega)]
    · intro fr hfrm
      rw [hfr, List.mem_singleton] at hfrm
      subst hfrm
      exact env_rel hx hb

structure Resolved (M : Ir.Module) (c : Code) (hint : A64Leaf.FnHint) (f : Ir.FnId) (fr : Frame)
    (cuts : List CutSpec) (inn : Nat := 0) : Prop where
  frame : fr = { frameOfHint hint with inn := inn }
  ok : fr.ok = true
  target : isLeafTarget M.tab.target = true
  align : c.base.toNat % 16 = 0
  climb : 4096 ≤ fr.locals → fr.climbed c = true
  entry : ∃ blocks b0, M.body? f = some blocks ∧ blocks[0]? = some b0 ∧ (b0.params.map Prod.fst).Nodup ∧
    { blk := 0, pc := c.base, bindings := entryBinds fr b0.params ++ stackBinds inn b0.params } ∈ cuts

theorem resolved {M : Ir.Module} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv} {f : Ir.FnId} {fr : Frame}
    {cuts : List CutSpec} {inn : Nat} (h : resolveCuts M c hint tenv f inn = .ok (fr, cuts)) : Resolved M c hint f fr cuts inn := by
  unfold resolveCuts at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hok
  split at h
  · cases h
  rename_i hcl
  split at h
  · cases h
  rename_i ht
  split at h
  · cases h
  rename_i hal
  split at h
  · cases h
  rename_i blocks hb
  split at h
  · cases h
  rename_i b0 hb0
  split at h
  · cases h
  rename_i hnd
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, by simpa using hok, by simpa using ht, by simpa using hal, fun h4 => by simpa [h4] using hcl,
    blocks, b0, hb, hb0, by simpa using hnd, List.mem_cons_self⟩

theorem frame_is_hint : FrameIsHint := by
  intro M c hint tenv f fr cuts inn h
  have R := resolved h
  exact ⟨R.frame, R.ok, R.target, R.align, R.climb⟩

theorem bind_skip (ps : List (Ir.Vid × Ir.Ty)) : ∀ (vs : List Ir.Val) (e : Ir.Env) (vid : Ir.Vid),
    vid ∉ ps.map Prod.fst → (Ir.bind ps vs e)[vid]? = e[vid]? := by
  induction ps with
  | nil => intro _ _ _ _; rfl
  | cons q ps ih =>
    intro vs e vid hn
    cases vs with
    | nil => rfl
    | cons y vs =>
      simp only [List.map_cons, List.mem_cons, not_or] at hn
      unfold Ir.bind at ih ⊢
      simp only [List.zip_cons_cons, List.foldl_cons]
      have hne : q.1 ≠ vid := fun he => hn.1 he.symm
      rw [ih vs _ vid hn.2, Std.TreeMap.getElem?_insert]
      simp [hne]

theorem bind_get (ps : List (Ir.Vid × Ir.Ty)) : ∀ (vs : List Ir.Val) (e : Ir.Env) (k : Nat) (p : Ir.Vid × Ir.Ty)
    (v : Ir.Val), (ps.map Prod.fst).Nodup → ps[k]? = some p → vs[k]? = some v →
    (Ir.bind ps vs e)[p.1]? = some v := by
  induction ps with
  | nil => intro _ _ _ _ _ _ hk _; simp at hk
  | cons q ps ih =>
    intro vs e k p v hnd hk hv
    cases vs with
    | nil => simp at hv
    | cons w ws =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk hv
        subst hk; subst hv
        have := bind_skip ps ws (e.insert q.1 w) q.1 hnd.1
        unfold Ir.bind at this ⊢
        simp only [List.zip_cons_cons, List.foldl_cons]
        rw [this, Std.TreeMap.getElem?_insert]
        simp
      | succ k =>
        simp only [List.getElem?_cons_succ] at hk hv
        exact ih ws _ k p v hnd.2 hk hv

theorem load64_some {m : MemFn} {a : BitVec 64} (h : ∀ i : Nat, i < 8 → ∃ b : BitVec 8, m (a + BitVec.ofNat 64 i) = some b) :
    ∃ v, X64.load64 m a = some v := by
  obtain ⟨b0, h0⟩ := h 0 (by omega)
  obtain ⟨b1, h1⟩ := h 1 (by omega)
  obtain ⟨b2, h2⟩ := h 2 (by omega)
  obtain ⟨b3, h3⟩ := h 3 (by omega)
  obtain ⟨b4, h4⟩ := h 4 (by omega)
  obtain ⟨b5, h5⟩ := h 5 (by omega)
  obtain ⟨b6, h6⟩ := h 6 (by omega)
  obtain ⟨b7, h7⟩ := h 7 (by omega)
  obtain ⟨e5, e6, e7⟩ := add4 a
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0 h1 h2 h3 h4 h5 h6 h7
  unfold X64.load64 X64.load32
  rw [e5, e6, e7, h0, h1, h2, h3, h4, h5, h6, h7]
  exact ⟨_, rfl⟩

theorem ret_there {L : Layout} {c : Code} {m : MemFn} (hL : L.Ok c) (hf : FrameMapped L m) :
    X64.load64 m L.entrySp = some ((X64.load64 m L.entrySp).getD 0#64) := by
  have hb := hL.base
  have hs := hL.size
  have ht := hL.top
  simp only [Frame.bytes] at hs
  obtain ⟨v, hv⟩ := load64_some (m := m) (a := L.entrySp) (by
    intro i hi
    obtain ⟨b, h⟩ := hf (24 + L.frame.locals + i) (by omega)
    refine ⟨b, ?_⟩
    rw [← h]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega)
  rw [hv]; rfl

theorem entry_cut : EntryCut := by
  intro X args m0 hX hE
  have R := resolved hX.cuts
  obtain ⟨blocks, b0, hbody, hb0, hnd, hin⟩ := R.entry
  obtain ⟨h, b, H⟩ := hE.head
  have hbb : b = b0 := by
    have := H.block
    unfold Ir.Module.block? at this
    rw [hbody] at this
    simp only [Option.bind_some] at this
    rw [hb0] at this
    exact (Option.some.inj this).symm
  subst hbb
  refine ⟨_, hin, hE.layout, ?_, fun _ _ _ h => (nomatch h), hE.pc, ?_, ?_, fun h => absurd rfl h, hE.fs⟩
  · refine ⟨Ir.bind b.params args ∅, ?_, ?_⟩
    · unfold initLeafIrState; rw [H.block]
    · intro bd hbd
      have hbd := (List.mem_append.mp hbd).resolve_right fun hbd => by
        unfold stackBinds at hbd
        obtain ⟨k, hr, hk⟩ := List.mem_filterMap.mp hbd
        have h1 := congrArg List.length H.params
        have h2 := H.few
        rw [List.length_map] at h1
        cases frame_ok_one hE.layout.frame with
        | inl hh =>
          rw [hh, List.length_nil] at h2
          rw [List.getElem?_eq_none (by omega)] at hk
          cases hk
        | inr hi =>
          rw [hi] at hr
          exact absurd (List.mem_range.mp hr) (Nat.not_lt_zero k)
      simp only [entryBinds] at hbd
      obtain ⟨⟨pr, k⟩, hpr, hbd⟩ := List.mem_filterMap.mp hbd
      obtain ⟨pl, hpl, rfl⟩ := Option.map_eq_some_iff.mp hbd
      have hk1 : b.params[k]? = some pr := by simpa using List.mem_zipIdx_iff_getElem?.mp hpr
      have hty : h.params[k]? = some pr.2 := by
        rw [← H.params, List.getElem?_map, hk1]; rfl
      have hlt : k < args.length := by
        rw [← H.count]
        exact (List.getElem?_eq_some_iff.mp hty).1
      obtain ⟨v, hv⟩ : ∃ v, args[k]? = some v := ⟨args[k], List.getElem?_eq_getElem hlt⟩
      have hn : b.params.length = h.params.length := by rw [← H.params, List.length_map]
      have hw : ∃ w, readPlace X.L X.a0 pl = some w ∧ X.L.argWord X.a0 h.params.length k = some w := by
        dsimp only at hpl
        rw [hn] at hpl
        unfold Frame.argPlace at hpl
        unfold Layout.argWord
        cases ho : X.L.frame.argHole h.params.length k with
        | some off => rw [ho] at hpl; cases hpl; exact ⟨_, rfl, rfl⟩
        | none =>
          rw [ho] at hpl
          obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hpl
          exact ⟨_, rfl, by rw [hr]; rfl⟩
      obtain ⟨w, hw1, hw2⟩ := hw
      exact ⟨v, w, bind_get _ _ _ k _ v hnd hk1 hv, hw1, H.args k _ v w hty hv hw2⟩
  · unfold initLeafIrState; rw [H.block]; exact hE.mem
  · intro _
    exact ⟨hE.sp, ret_there hE.layout hE.mem.frame, fun _ _ => rfl⟩

end X64Leaf.Sim.Cut

namespace X64Leaf.Sim

theorem cut_goal : CutGoal := ⟨Cut.frame_is_hint, Cut.entry_cut, Cut.block_starts⟩

end X64Leaf.Sim

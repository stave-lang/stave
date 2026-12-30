import A64Run.KnowCall
import A64Run.Tried
import A64Run.VMemO
import A64Leaf.FrameSound

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

section

variable {img : Mem} {u : Fn} {s0 : State} {mj M : Mem}

theorem var_at (ρ : Env) (n : Nat) (w : Width) (x : BitVec w.bits) : (E.var w n).ev (ρ.set n (Val.mk w x)) w = x := by
  have h : (ρ.set n (Val.mk w x)) n = Val.mk w x := (Agree.set (Agree.refl _ _)).2
  generalize ρ.set n (Val.mk w x) = ρ' at h ⊢
  cases w <;> simp only [E.ev, h, Val.mk, Val.at32, Val.at64, of32, of64]

theorem var_agree {ρ ρ' : Env} {n i : Nat} (h : Agree n ρ' ρ) (hi : i < n) (k w : Width) : (E.var k i).ev ρ' w = (E.var k i).ev ρ w := by
  cases k <;> simp only [E.ev, h i hi]

theorem msb_or_neg {n : Nat} (d : BitVec n) (h : d ≠ 0#n) : (d ||| (0#n - d)).msb = true := by
  rw [BitVec.msb_or, Bool.or_eq_true]
  have hd : d.toNat ≠ 0 := fun c => h (BitVec.eq_of_toNat_eq (by rw [c]; exact (Nat.zero_mod _).symm))
  have hlt := d.isLt
  have hs : (0#n - d).toNat = 2 ^ n - d.toNat := by
    rw [BitVec.toNat_sub]
    show (2 ^ n - d.toNat + 0 % 2 ^ n) % 2 ^ n = _
    rw [Nat.zero_mod, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.msb_eq_decide, BitVec.msb_eq_decide, hs, decide_eq_true_iff, decide_eq_true_iff]
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.add_sub_cancel, Nat.pow_succ] at *
    omega

theorem mask_ne {n : Nat} (d : BitVec n) (h : d ≠ 0#n) : (d ||| (0#n - d)).sshiftRight (n - 1) = BitVec.allOnes n := by
  have hm := msb_or_neg d h
  generalize d ||| (0#n - d) = x at hm ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight, BitVec.getLsbD_allOnes, decide_eq_true hi, decide_eq_false (by omega : ¬ n ≤ i), Bool.not_false, Bool.true_and]
  split
  · rw [show n - 1 + i = n - 1 by omega, ← BitVec.msb_eq_getLsbD_last]
    exact hm
  · exact hm

theorem pick_ev (ρ : Env) (w : Width) (d a b : E) :
    (pickE w d a b).ev ρ w = if d.ev ρ w = 0#w.bits then b.ev ρ w else a.ev ρ w := by
  show (a.ev ρ w &&& evShi .asr (d.ev ρ w ||| (BitVec.ofNat w.bits 0 - d.ev ρ w)) (w.bits - 1)) |||
    (b.ev ρ w &&& ~~~(evShi .asr (d.ev ρ w ||| (BitVec.ofNat w.bits 0 - d.ev ρ w)) (w.bits - 1))) = _
  have hs (x : BitVec w.bits) : evShi .asr x (w.bits - 1) = x.sshiftRight (w.bits - 1) := by
    cases w <;> rfl
  rw [hs]
  split
  · rename_i h
    rw [h]
    simp
  · rename_i h
    rw [mask_ne _ h]
    simp

theorem rmw_ev (ρ : Env) (w : Width) (op : Rmw) (a b : E) : (rmwE op a b).ev ρ w = rmwF op (a.ev ρ w) (b.ev ρ w) := by
  cases op <;> rfl

theorem narrow_ev (ρ : Env) (w : Width) (mw : MemWidth) (a : E) : (partE mw a).ev ρ w = narrow mw (a.ev ρ w) := by
  cases mw <;> rfl

theorem xor_zero_iff {n : Nat} (a b : BitVec n) : a ^^^ b = 0#n ↔ a = b := by
  constructor
  · intro h
    have := congrArg (· ^^^ b) h
    simpa [BitVec.xor_assoc] using this
  · intro h
    rw [h, BitVec.xor_self]

theorem at_ok {ρ : Env} {st : St} {s : State} (h : Core u ρ s0 st s) {b : Reg} {x : E} (hb : ¬ b = 31#5) (hx : rdE st b .x = some x) :
    baseOf s b = some (ev64 ρ x) := by
  unfold baseOf
  dsimp only
  rw [show (b == Reg.sp) = false from beq_eq_false_iff_ne.2 hb, Bool.false_and, ite_eq_right Bool.false_ne_true, read_base h hb hx]

theorem read_reg (s : State) (r : Reg) (w : Width) (x : BitVec 64) (mw : MemWidth) (a : BitVec 64) : readMem (s.writeGpr r w x) mw a = readMem s mw a :=
  readMem_congr (write_mem _ _ _ _) mw a

theorem v_ok {ρ : Env} {st : St} {s : State} (h : Core u ρ s0 st s) {r : Reg} {w : Width} {v : E} (hv : rvE w (rvOf st r w) = some v) :
    v.ev ρ w = of64 w (s.readGpr r w) := (rvE_ok hv (rvOf_ok h.regs r w)).symm

theorem fail_load {pc : Nat} {mw : MemWidth} {a : E} {l : List Move} {ρ : Env} {n : Nat}
    (hg : (⟨mw, false, mw.toWidth⟩ : Pull).get M (ev64 ρ a) = none) : Fails M ρ n (.load pc ⟨mw, false, mw.toWidth⟩ a :: l) :=
  fun ans z hp => ⟨pc, by simp only [runs, Move.run, hg]⟩

theorem push_ok {mw : MemWidth} {a : BitVec 64} {v : BitVec mw.toWidth.bits} (h : (⟨mw, false, mw.toWidth⟩ : Pull).get M a = some v) (z : BitVec 64) :
    ∃ M1, push M mw a z = some M1 := by
  have h0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  have h32 {b : BitVec 64} {x : BitVec 32} (h : State.readU32 { State.empty with mem := M } b = some x) :
      (M b).isSome = true ∧ (M (b + 1#64)).isSome = true ∧ (M (b + 2#64)).isSome = true ∧ (M (b + 3#64)).isSome = true := by
    simp only [State.readU32, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b0, g0, b1, g1, b2, g2, b3, g3, _⟩ := h
    exact ⟨by rw [g0]; rfl, by rw [g1]; rfl, by rw [g2]; rfl, by rw [g3]; rfl⟩
  have all (h : ∀ i, i < mw.bytes → (M (a + BitVec.ofNat 64 i)).isSome = true) : ∃ M1, push M mw a z = some M1 :=
    ⟨_, ite_eq_left (List.all_eq_true.2 fun i hi => h i (List.mem_range.1 hi))⟩
  obtain ⟨x, h, _⟩ := Option.map_eq_some_iff.1 h
  cases mw with
  | b =>
    obtain ⟨y, h, _⟩ := Option.map_eq_some_iff.1 h
    refine all fun i hi => ?_
    obtain rfl : i = 0 := by have : i < 1 := hi; omega
    rw [h0, show M a = some y from h]
    rfl
  | h =>
    obtain ⟨y, h, _⟩ := Option.map_eq_some_iff.1 h
    simp only [State.readU16, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨b0, g0, b1, g1, _⟩ := h
    refine all fun i hi => ?_
    have : i < 2 := hi
    match i, this with
    | 0, _ => rw [h0, show M a = some b0 from g0]; rfl
    | 1, _ => rw [show M (a + BitVec.ofNat 64 1) = some b1 from g1]; rfl
  | w =>
    obtain ⟨y, h, _⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨g0, g1, g2, g3⟩ := h32 h
    refine all fun i hi => ?_
    have : i < 4 := hi
    match i, this with
    | 0, _ => rw [h0]; exact g0
    | 1, _ => exact g1
    | 2, _ => exact g2
    | 3, _ => exact g3
  | x =>
    have h : State.readU64 { State.empty with mem := M } a = some x := h
    simp only [State.readU64, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨lo, h1, hi', h2, _⟩ := h
    obtain ⟨g0, g1, g2, g3⟩ := h32 h1
    obtain ⟨g4, g5, g6, g7⟩ := h32 h2
    rw [BitVec.add_assoc] at g5 g6 g7
    refine all fun i hi => ?_
    have : i < 8 := hi
    match i, this with
    | 0, _ => rw [h0]; exact g0
    | 1, _ => exact g1
    | 2, _ => exact g2
    | 3, _ => exact g3
    | 4, _ => exact g4
    | 5, _ => exact g5
    | 6, _ => exact g6
    | 7, _ => exact g7

theorem swap_ok (hw : World u (onMem s0 mj)) (hl : Lent img s0.sp u.sig.depth M mj) (free : Loose) {ρ : Env} {st : St} {m : Mem}
    {s : State} (hr : Rel u (onMem s0 mj) ρ st m s) {pc : Nat} {mw : MemWidth} {rn rt : Reg} {a e : E} (hb : ¬ rn = 31#5)
    (ha : rdE st rn .x = some a) (hp : noPage (got st rt mw.toWidth) = true) (hsy : Spots img s0.pc (got st rt mw.toWidth)) (f : BitVec mw.toWidth.bits → BitVec mw.toWidth.bits)
    (he : ∀ x, e.ev (ρ.set st.n (Val.mk mw.toWidth x)) mw.toWidth = f x) :
    (∃ old s', readMem s mw (ev64 ρ a) = some old ∧
      s' = writeMem (s.writeGpr rt mw.toWidth old) mw (ev64 ρ a) (zx mw.toWidth (f (of64 mw.toWidth old))) ∧ s'.pc = s.pc ∧
      Moved img u s0 free mj M ρ st m [.load pc ⟨mw, false, mw.toWidth⟩ a, .store pc mw a mw.toWidth e] (got st rt mw.toWidth) s') ∨
    Fails M ρ st.n [.load pc ⟨mw, false, mw.toWidth⟩ a, .store pc mw a mw.toWidth e] := by
  cases hg : (⟨mw, false, mw.toWidth⟩ : Pull).get M (ev64 ρ a) with
  | none => exact .inr (fail_load hg)
  | some v =>
    obtain ⟨x, h1, h2⟩ := get_raw hg (lent_reads hl hr)
    have h1 : readMem s mw (ev64 ρ a) = some x := h1
    have hr1 := got_ok hr rt mw.toWidth x
    have h2 : of64 mw.toWidth x = v := h2
    rw [h2] at hr1
    have hag : Agree st.n (ρ.set st.n (Val.mk mw.toWidth v)) ρ := Agree.put _ _ _
    have hsame : ev64 (ρ.set st.n (Val.mk mw.toWidth v)) a = (ev64 ρ a : BitVec 64) := by
      have g1 := at_ok (hr.core _ hag) hb ha
      have g2 := at_ok (hr.core ρ (Agree.refl _ _)) hb ha
      rw [g1] at g2
      injection g2
    cases hpu : push M mw (ev64 ρ a) (zx mw.toWidth (f v)) with
    | none => exact .inr fun ans z hp => ⟨pc, by simp only [runs, Move.run, hg, hsame, he, hpu]⟩
    | some M1 =>
      obtain ⟨p1, p2, p3, _⟩ := poke_ok hw hl free hr1 hp hsy hpu
      refine .inl ⟨x, _, h1, rfl, (writeMem_pc _ _ _ _).trans (write_pc _ _ _ _), _, M1, _, _, fun ans hp => ?_, by rw [h2]; exact p1, p2, p3⟩
      simp only [runs, Move.run, hg, hsame, he, hpu]
      rfl

def Atom.drops : Atom → Bool
  | .stx _ rs _ _ => rs == 31#5
  | _ => false

def dropsAt (w : BitVec 32) : Bool :=
  match decode w with
  | some i => (atomOf i).any Atom.drops
  | none => (relaxed w).any Atom.drops

theorem drops_word {w : BitVec 32} {i : Instr} {a : Atom} (h : decode w = some i) (ha : atomOf i = some a) (ht : a.drops = true) : dropsAt w = true := by
  unfold dropsAt
  rw [h]
  dsimp only
  rw [ha]
  exact ht

theorem drops_lax {w : BitVec 32} {a : Atom} (h : decode w = none) (ha : relaxed w = some a) (ht : a.drops = true) : dropsAt w = true := by
  unfold dropsAt
  rw [h]
  dsimp only
  rw [ha]
  exact ht

def Dropped (v : BitVec 64) (t : State) : Prop :=
  v = 1#64 ∧ ∃ s w, t = advance s ∧ spare s = true ∧ s.readU32 s.pc = some w ∧ dropsAt w = true

def Shown (a : Answer) (t : State) : Prop :=
  (((∃ r : Reg, a.r = t.readGpr r .x ∨ a.r = (vreg t r).setWidth 64 ∨ a.r = (vreg t r >>> 64).setWidth 64) ∨ a.r = t.nzcv.toBitVec.setWidth 64) ∨ Dropped a.r t) ∧
    (∀ x b, t.mem x = some b → a.m x = b) ∧ ∀ x b, t.mem (t.sp + x) = some b → a.z x = b

def shown (t : State) (v : BitVec 64) : Answer := { heard t with r := v, d := 0#64 }

theorem shown_ok {t : State} {v : BitVec 64}
    (h : (∃ r : Reg, v = t.readGpr r .x ∨ v = (vreg t r).setWidth 64 ∨ v = (vreg t r >>> 64).setWidth 64) ∨ v = t.nzcv.toBitVec.setWidth 64) :
    Shown (shown t v) t := ⟨.inl h, (heard_said t).2.2⟩

theorem dropped_ok {t : State} (h : Dropped 1#64 t) : Shown (shown t 1#64) t := ⟨.inr h, (heard_said t).2.2⟩

theorem stx_ok (hw : World u (onMem s0 mj)) (hl : Lent img s0.sp u.sig.depth M mj) (free : Loose) {ρ : Env} {st : St} {m : Mem}
    {s : State} (hr : Rel u (onMem s0 mj) ρ st m s) {pc : Nat} {mw : MemWidth} {rs rt rn : Reg} {a v : E} (hb : ¬ rn = 31#5) (hdr : rs = 31#5 → ∃ w, s.readU32 s.pc = some w ∧ dropsAt w = true)
    (ha : rdE st rn .x = some a) (hv : rvE mw.toWidth (rvOf st rt mw.toWidth) = some v)
    (hp : noPage (got { st with n := st.n + 1 } rs .x) = true) (hsy : Spots img s0.pc (got { st with n := st.n + 1 } rs .x)) (hbase : baseOf s rn = some (ev64 ρ a)) {l : List Move}
    (hl0 : l = [.load pc ⟨mw, false, mw.toWidth⟩ a, .free (k := true),
      .store pc mw a mw.toWidth (pickE mw.toWidth (.var .x (st.n + 1)) (.var mw.toWidth st.n) v)]) :
    (∃ s' as0, execAtom s (.stx mw rs rt rn) = some (advance s') ∧ s'.pc = s.pc ∧ Fits (spare s = true) l as0 ∧
      (as0 = [] ∨ ∃ b, as0 = [b] ∧ Shown b (advance s')) ∧
      ∃ ρ' M' mj' m', (∀ t hp, runs l ⟨st.n, ρ, M, as0 ++ t, m, hp⟩ = .ok ⟨(got { st with n := st.n + 1 } rs .x).n, ρ', M', t, m', hp⟩) ∧
        Rel u (onMem s0 mj') ρ' (got { st with n := st.n + 1 } rs .x) m' s' ∧ Lent img s0.sp u.sig.depth M' mj' ∧ ∀ W, Same W free M mj M' mj') ∨
    Fails M ρ st.n l := by
  have hq (b : Answer) (h : b.r = 0#64 ∨ spare s = true) : Fits (spare s = true) l [b] := by
    subst hl0
    exact .inr (.inr ⟨b, [], rfl, fun _ => h, .inl rfl⟩)
  cases hg : (⟨mw, false, mw.toWidth⟩ : Pull).get M (ev64 ρ a) with
  | none =>
    refine .inr fun t z hp => ⟨pc, ?_⟩
    subst hl0
    simp only [runs, Move.run, hg]
  | some x =>
    obtain ⟨old, h1, h2⟩ := get_raw hg (lent_reads hl hr)
    have h1 : readMem s mw (ev64 ρ a) = some old := h1
    have h2 : of64 mw.toWidth old = x := h2
    have main (y : BitVec 64) (z : BitVec 64) (t0 : State) (hz : zx mw.toWidth ((if of64 mw.toWidth y = 0#mw.toWidth.bits then of64 mw.toWidth (s.readGpr rt mw.toWidth) else x)) = z) :
        ∃ M1 mj', push M mw (ev64 ρ a) z = some M1 ∧
          (∀ t hp, runs l ⟨st.n, ρ, M, [shown t0 y] ++ t, m, hp⟩ =
            .ok ⟨st.n + 1 + 1, (ρ.set st.n (Val.mk mw.toWidth x)).set (st.n + 1) (.x y), M1, t, m, hp⟩) ∧
          Rel u (onMem s0 mj') ((ρ.set st.n (Val.mk mw.toWidth x)).set (st.n + 1) (.x y)) (got { st with n := st.n + 1 } rs .x) m
            (writeMem (s.writeGpr rs .x y) mw (ev64 ρ a) z) ∧ Lent img s0.sp u.sig.depth M1 mj' ∧ ∀ W, Same W free M mj M1 mj' := by
      have hr0 : Rel u (onMem s0 mj) (ρ.set st.n (Val.mk mw.toWidth x)) { st with n := st.n + 1 } m s :=
        ⟨fun ρ' hρ => have h := hr.core ρ' (Agree.set hρ).1; h.of_same h.regs h.fl h.vec h.sp h.spLe rfl rfl, hr.zone⟩
      have hr1 := got_ok hr0 rs .x y
      have hag : Agree st.n ((ρ.set st.n (Val.mk mw.toWidth x)).set (st.n + 1) (.x y)) ρ :=
        ((Agree.put _ _ _).le (Nat.le_succ _)).trans (Agree.put _ _ _)
      have hsame : ev64 ((ρ.set st.n (Val.mk mw.toWidth x)).set (st.n + 1) (.x y)) a = (ev64 ρ a : BitVec 64) := by
        have g1 := at_ok (hr.core _ hag) hb ha
        rw [hbase] at g1
        injection g1 with g1
        exact g1.symm
      have hval : (pickE mw.toWidth (.var .x (st.n + 1)) (.var mw.toWidth st.n) v).ev ((ρ.set st.n (Val.mk mw.toWidth x)).set (st.n + 1) (.x y)) mw.toWidth =
          if of64 mw.toWidth y = 0#mw.toWidth.bits then of64 mw.toWidth (s.readGpr rt mw.toWidth) else x := by
        rw [pick_ev, v_ok (hr.core _ hag) hv]
        have e1 : (E.var mw.toWidth st.n).ev ((ρ.set st.n (Val.mk mw.toWidth x)).set (st.n + 1) (.x y)) mw.toWidth = x := by
          exact (var_agree (Agree.put (st.n + 1) _ _) (Nat.lt_succ_self _) _ _).trans (var_at ρ st.n mw.toWidth x)
        have e2 : (E.var .x (st.n + 1)).ev ((ρ.set st.n (Val.mk mw.toWidth x)).set (st.n + 1) (.x y)) mw.toWidth = of64 mw.toWidth y := by
          have h : ((ρ.set st.n (Val.mk mw.toWidth x)).set (st.n + 1) (.x y)) (st.n + 1) = .x y := (Agree.set (Agree.refl _ _)).2
          show of64 _ (Val.at64 _) = _
          rw [h]
          rfl
        rw [e1, e2]
      obtain ⟨M1, hpu⟩ := push_ok hg z
      obtain ⟨p1, p2, p3, _⟩ := poke_ok hw hl free hr1 hp hsy hpu
      refine ⟨M1, _, hpu, fun t hp => ?_, p1, p2, p3⟩
      subst hl0
      simp only [List.cons_append, List.nil_append, runs, Move.run, hg, shown, hsame, hval, hz, hpu]
    have hmap {z : BitVec 64} {M1 : Mem} (h : push M mw (ev64 ρ a) z = some M1) : checkMapped s (ev64 ρ a) mw.bytes = true := checked hl hr (push_some h).1
    have hreg (hrs : rs ≠ 31#5) (s1 : State) (y : BitVec 64) (hs : s1 = s.writeGpr rs .x y) (z : BitVec 64) :
        (writeMem s1 mw (ev64 ρ a) z).readGpr rs .x = y := by
      have : gpr (writeMem s1 mw (ev64 ρ a) z) rs.toNat = gpr s1 rs.toNat := (same_writeMem _ _ _ _).gpr _
      rw [readGpr_eq, this, hs]
      exact gpr_write_self s rs .x y hrs
    have hexec : execAtom s (.stx mw rs rt rn) = if checkMapped s (ev64 ρ a) mw.bytes then
        if spare s then some (advance (s.writeGpr rs .x 1#64))
        else some (advance (writeMem (s.writeGpr rs .x 0#64) mw (ev64 ρ a) (s.readGpr rt mw.toWidth))) else none := by
      unfold execAtom
      dsimp only
      rw [hbase, Option.bind_some]
    cases hsp : spare s with
    | true =>
      have h01 : of64 mw.toWidth 1#64 ≠ 0#mw.toWidth.bits := by cases mw <;> decide
      have hwb : writeMem (s.writeGpr rs .x 1#64) mw (ev64 ρ a) old = s.writeGpr rs .x 1#64 := A64Leaf.writeMem_same (by rw [read_reg]; exact h1)
      have hsh : Shown (shown (advance (writeMem (s.writeGpr rs .x 1#64) mw (ev64 ρ a) old)) 1#64) (advance (writeMem (s.writeGpr rs .x 1#64) mw (ev64 ρ a) old)) := by
        by_cases hrs : rs = 31#5
        · obtain ⟨w, k1, k2⟩ := hdr hrs
          have hs : s.writeGpr rs .x 1#64 = s := by
            rw [hrs]
            rfl
          exact dropped_ok ⟨rfl, s, w, by rw [hwb, hs], hsp, k1, k2⟩
        · exact shown_ok (.inl ⟨rs, .inl (hreg hrs (s.writeGpr rs .x 1#64) 1#64 rfl old).symm⟩)
      obtain ⟨M1, mj', g1, g2, g3, g4, g5⟩ := main 1#64 old _ (by rw [ite_eq_right h01, ← h2]; exact readMem_fit h1)
      · refine .inl ⟨writeMem (s.writeGpr rs .x 1#64) mw (ev64 ρ a) old, _, ?_, ?_, fits_mono (fun _ => rfl) (hq _ (.inr hsp)), .inr ⟨_, rfl, hsh⟩, _, M1, mj', m, g2, g3, g4, g5⟩
        · rw [hexec, hmap g1, hsp, hwb]
          rfl
        · rw [writeMem_pc, write_pc]
    | false =>
      have h00 : of64 mw.toWidth 0#64 = 0#mw.toWidth.bits := by cases mw <;> rfl
      have hsh (z : BitVec 64) : Shown (shown (advance (writeMem (s.writeGpr rs .x 0#64) mw (ev64 ρ a) z)) 0#64) (advance (writeMem (s.writeGpr rs .x 0#64) mw (ev64 ρ a) z)) := by
        by_cases hrs : rs = 31#5
        · exact shown_ok (.inl ⟨31#5, .inl rfl⟩)
        · exact shown_ok (.inl ⟨rs, .inl (hreg hrs (s.writeGpr rs .x 0#64) 0#64 rfl z).symm⟩)
      obtain ⟨M1, mj', g1, g2, g3, g4, g5⟩ := main 0#64 _ _ rfl
      · refine .inl ⟨writeMem (s.writeGpr rs .x 0#64) mw (ev64 ρ a) _, _, ?_, ?_, fits_mono (fun h => hsp.symm.trans h) (hq (shown _ 0#64) (.inl rfl)), .inr ⟨_, rfl, hsh _⟩, _, M1, mj', m, g2, g3, g4, g5⟩
        · rw [hexec, hmap g1, hsp, ite_eq_left h00, writeMem_zx]
          rfl
        · rw [writeMem_pc, write_pc]

theorem atom_sp {s t : State} {a : Atom} (h : execAtom s a = some t) : (a.at_ == Reg.sp && !isAligned (s.readGprSp a.at_ .x) 16) = false := by
  refine Bool.eq_false_iff.2 fun hb => ?_
  have hn : execAtom s a = none := by
    cases a <;> simp only [Atom.at_] at hb <;>
      simp only [execAtom, execInstr, evalAddr, baseOf, Bool.true_and, hb, ite_true, Option.bind_none]
  rw [hn] at h
  cases h

theorem next1_atom {s t : State} {w : BitVec 32} {i : Instr} {a : Atom} (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w)
    (hd : decode w = some i) (hi : atomOf i = some a) (he : execAtom s a = some t) : runN 1 s = some t := by
  have hs : stepAtom s = some t := by
    unfold stepAtom
    rw [hw, Option.bind_some, hd, Option.bind_some, hi, Option.bind_some, he]
  have hb := atom_sp he
  have hn := next1_word ha hw hd
  have h : next1 s = stepAtom s := by
    unfold next1
    rw [hn]
    cases i <;> try (cases hi; done)
    case stlxr mw rs rt rn =>
      unfold atomOf at hi
      dsimp only at hi
      split at hi
      · cases hi
      · rename_i hr
        cases hi
        simp only [Atom.at_] at hb
        cases hal : isAligned (s.readGprSp rn .x) mw.bytes <;>
          simp only [execInstr, hb, hr, hal, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
    case ldar mw rt rn =>
      cases hi
      simp only [Atom.at_] at hb
      cases hal : isAligned (s.readGprSp rn .x) mw.bytes <;>
        simp only [execInstr, hb, hal, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
    case stlr mw rt rn =>
      cases hi
      simp only [Atom.at_] at hb
      cases hal : isAligned (s.readGprSp rn .x) mw.bytes <;>
        simp only [execInstr, hb, hal, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
    case ldaxr mw rt rn =>
      cases hi
      simp only [Atom.at_] at hb
      cases hal : isAligned (s.readGprSp rn .x) mw.bytes <;>
        simp only [execInstr, hb, hal, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
    case lse op mw ord rs rt rn =>
      cases hi
      simp only [Atom.at_] at hb
      cases hal : isAligned (s.readGprSp rn .x) mw.bytes <;>
        simp only [execInstr, hb, hal, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
    case cas mw ord rs rt rn =>
      cases hi
      simp only [Atom.at_] at hb
      cases hal : isAligned (s.readGprSp rn .x) mw.bytes <;>
        simp only [execInstr, hb, hal, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]
  show (next1 s).bind (runN 0) = _
  rw [h, hs]
  rfl

theorem next1_relaxed {s t : State} {w : BitVec 32} {a : Atom} (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w)
    (hd : decode w = none) (hm : decodeDM w = none) (hv : decodeV w = none) (hf : decodeFp w = none) (hy : decodeAny w = none)
    (hi : relaxed w = some a) (he : execAtom s a = some t) : runN 1 s = some t := by
  have h1 : step s = .unmodeled w s := by
    unfold step
    rw [hw]
    simp only [isAligned, beq_iff_eq.2 ha, Bool.not_true, Bool.false_eq_true, ite_false, hd]
  have hx : execX w s = none := by
    unfold execX
    rw [hm, hv, hf, hy]
    rfl
  have h : next1 s = some t := by
    unfold next1
    rw [h1]
    show execY w s = _
    unfold execY
    rw [hx, hm, hv, hf, hy, hi]
    exact he
  show (next1 s).bind (runN 0) = _
  rw [h]
  rfl

theorem movesA_ok (hw : World u (onMem s0 mj)) (hl : Lent img s0.sp u.sig.depth M mj) (free : Loose) {ρ : Env} {st : St} {m : Mem}
    {s : State} (hr : Rel u (onMem s0 mj) ρ st m s) {pc : Nat} {a : Atom} {st' : St} {l : List Move} (h : movesA u.zone pc st a = some (st', l)) (hsy : Spots img s0.pc st')
    (hdr : a.drops = true → ∃ w, s.readU32 s.pc = some w ∧ dropsAt w = true) :
    (∃ s' as0, execAtom s a = some (advance s') ∧ s'.pc = s.pc ∧ Fits (spare s = true ∧ a.tries = true) l as0 ∧
      (as0 = [] ∨ ∃ b, as0 = [b] ∧ Shown b (advance s')) ∧
      ∃ ρ' M' mj' m', (∀ t hp, runs l ⟨st.n, ρ, M, as0 ++ t, m, hp⟩ = .ok ⟨st'.n, ρ', M', t, m', hp⟩) ∧ Rel u (onMem s0 mj') ρ' st' m' s' ∧
        Lent img s0.sp u.sig.depth M' mj' ∧ ∀ W, Same W free M mj M' mj') ∨
    Fails M ρ st.n l := by
  have hcore := hr.core ρ (Agree.refl _ _)
  have plain {i : Instr} {st1 : St} {l1 : List Move} (h : movesOf u.zone pc st i = some (st1, l1)) (hsy : Spots img s0.pc st1)
      (he : ∀ t, execInstr s 0 i = .next t → execAtom s a = some t) :
      (∃ s' as0, execAtom s a = some (advance s') ∧ s'.pc = s.pc ∧ Fits (spare s = true ∧ a.tries = true) l1 as0 ∧
        (as0 = [] ∨ ∃ b, as0 = [b] ∧ Shown b (advance s')) ∧
        ∃ ρ' M' mj' m', (∀ t hp, runs l1 ⟨st.n, ρ, M, as0 ++ t, m, hp⟩ = .ok ⟨st1.n, ρ', M', t, m', hp⟩) ∧ Rel u (onMem s0 mj') ρ' st1 m' s' ∧
          Lent img s0.sp u.sig.depth M' mj' ∧ ∀ W, Same W free M mj M' mj') ∨
      Fails M ρ st.n l1 := by
    rcases movesOf_ok hw hl free hr h hsy 0 with ⟨s', h1, h2, h3⟩ | h1
    · exact .inl ⟨s', [], he _ h1, h2, fits_nil, .inl rfl, h3⟩
    · exact .inr h1
  cases a with
  | ld mw rt rn => exact plain (i := .ldr mw rt (.unsignedOff rn 0)) h hsy fun t ht => by unfold execAtom; dsimp only; rw [ht]
  | st mw rt rn => exact plain (i := .str mw rt (.unsignedOff rn 0)) h hsy fun t ht => by unfold execAtom; dsimp only; rw [ht]
  | rmw op mw rs rt rn =>
    unfold movesA at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hb
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, v, hv, h⟩ := h
      split at h
      · rename_i hp
        cases h
        have hbase := at_ok hcore hb ha
        rcases swap_ok (e := rmwE op (.var mw.toWidth st.n) v) hw hl free hr (pc := pc) hb ha hp hsy
          (fun x => rmwF op x (of64 mw.toWidth (s.readGpr rs mw.toWidth))) (fun x => by
            rw [rmw_ev, v_ok (hr.core _ (Agree.put _ _ _)) hv, var_at]) with ⟨old, s', h1, rfl, h3, h4⟩ | h1
        · refine .inl ⟨_, [], ?_, h3, fits_nil, .inl rfl, h4⟩
          unfold execAtom
          dsimp only
          rw [hbase, Option.bind_some, h1]
          rfl
        · exact .inr h1
      · cases h
  | cas mw rs rt rn =>
    unfold movesA at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hb
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, c, hc, v, hv, h⟩ := h
      split at h
      · rename_i hp
        cases h
        have hbase := at_ok hcore hb ha
        rcases swap_ok (e := pickE mw.toWidth (.bin .xor (.var mw.toWidth st.n) (partE mw c)) (.var mw.toWidth st.n) v) hw hl free hr (pc := pc) hb ha hp hsy
          (fun x => if x = narrow mw (of64 mw.toWidth (s.readGpr rs mw.toWidth)) then of64 mw.toWidth (s.readGpr rt mw.toWidth) else x) (fun x => by
            rw [pick_ev, v_ok (hr.core _ (Agree.put _ _ _)) hv]
            show (if (E.var mw.toWidth st.n).ev _ _ ^^^ (partE mw c).ev _ _ = _ then _ else _) = _
            have hn : (partE mw c).ev (ρ.set st.n (Val.mk mw.toWidth x)) mw.toWidth = narrow mw (of64 mw.toWidth (s.readGpr rs mw.toWidth)) :=
              (narrow_ev _ _ _ _).trans (congrArg _ (v_ok (hr.core _ (Agree.put _ _ _)) hc))
            simp only [hn, var_at, xor_zero_iff]) with ⟨old, s', h1, rfl, h3, h4⟩ | h1
        · refine .inl ⟨_, [], ?_, h3, fits_nil, .inl rfl, h4⟩
          unfold execAtom
          dsimp only
          rw [hbase, Option.bind_some, h1]
          rfl
        · exact .inr h1
      · cases h
  | stx mw rs rt rn =>
    unfold movesA at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hb
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨a, ha, v, hv, h⟩ := h
      split at h
      · rename_i hp
        cases h
        have hbase := at_ok hcore hb ha
        rcases stx_ok hw hl free hr hb (fun h => hdr (beq_iff_eq.2 h)) ha hv hp hsy hbase rfl with ⟨s', as0, h1, h2, h3, h4⟩ | h1
        · exact .inl ⟨s', as0, h1, h2, fits_mono (fun h => ⟨h, rfl⟩) h3, h4⟩
        · exact .inr h1
      · cases h

end

end A64Run

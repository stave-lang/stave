import A64Run.MemP
import A64Run.Block
import A64Run.Forms

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

theorem read16_mono {img : Mem} {s : State} (hs : ∀ a b, img a = some b → s.mem a = some b) {a : BitVec 64} {v : BitVec 16}
    (h : State.readU16 { State.empty with mem := img } a = some v) : s.readU16 a = some v := by
  unfold State.readU16 at h ⊢
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨b0, h0, b1, h1, h2⟩ := h
  exact ⟨b0, hs _ _ h0, b1, hs _ _ h1, h2⟩

theorem read32_mono {img : Mem} {s : State} (hs : ∀ a b, img a = some b → s.mem a = some b) {a : BitVec 64} {v : BitVec 32}
    (h : wordAt img a = some v) : s.readU32 a = some v := word_loaded h hs

theorem read64_mono {img : Mem} {s : State} (hs : ∀ a b, img a = some b → s.mem a = some b) {a : BitVec 64} {v : BitVec 64}
    (h : dwordAt img a = some v) : s.readU64 a = some v := by
  unfold dwordAt State.readU64 at h
  unfold State.readU64
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
  obtain ⟨b0, h0, b1, h1, h2⟩ := h
  exact ⟨b0, word_loaded h0 hs, b1, word_loaded h1 hs, h2⟩

theorem small_back {n : Nat} {v : BitVec 64} (h : v.toNat < 2 ^ n) : (v.setWidth n).setWidth 64 = v := by
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt this]

theorem entry_read {img : Mem} {s : State} (hs : ∀ a b, img a = some b → s.mem a = some b) {mw : MemWidth} {a v : BitVec 64}
    (h : EntryAt img mw a v) : readMem s mw a = some v := by
  cases mw with
  | b =>
    show (s.mem a).map _ = _
    rw [hs _ _ h.1]
    exact congrArg some (small_back h.2)
  | h =>
    show (s.readU16 a).map _ = _
    rw [read16_mono hs h.1]
    exact congrArg some (small_back h.2)
  | w =>
    show (s.readU32 a).map _ = _
    rw [read32_mono hs h.1]
    exact congrArg some (small_back h.2)
  | x => exact read64_mono hs h

theorem entry_signed {img : Mem} {s : State} (hs : ∀ a b, img a = some b → s.mem a = some b) {mw : MemWidth} {wd : Width} {a : BitVec 64} {e : Nat}
    (h : EntryAt img mw a (BitVec.ofNat 64 e)) : readMemSigned s mw wd a = some (entVal mw true wd e) := by
  cases mw with
  | b =>
    show (s.mem a).map _ = _
    rw [hs _ _ h.1, nat_mod_ofNat 64 8 (by decide)]
    rfl
  | h =>
    show (s.readU16 a).map _ = _
    rw [read16_mono hs h.1, nat_mod_ofNat 64 16 (by decide)]
    rfl
  | w =>
    show (s.readU32 a).map _ = _
    rw [read32_mono hs h.1, nat_mod_ofNat 64 32 (by decide)]
    rfl
  | x => exact read64_mono hs h

theorem pick_ok {rw : Width} {C : Calls} {i : E} {bad : Prog} {go : Nat → Res} {n : Nat} {ρ : Env} {m : Mem} :
    ∀ (l : List Nat) (j : Nat) (p : Prog), pick i bad go j l = .ok p → j + l.length ≤ 2 ^ 64 →
      (∃ e q, l[(ev64 ρ i).toNat - j]? = some e ∧ go e = .ok q ∧ ∀ F : Blocks rw, p.run C F n ρ m = q.run C F n ρ m) ∨
      (l.length ≤ (ev64 ρ i).toNat - j ∧ ∀ F : Blocks rw, p.run C F n ρ m = bad.run C F n ρ m)
  | [], j, p, h, _ => by
    cases h
    exact .inr ⟨Nat.zero_le _, fun _ => rfl⟩
  | e :: t, j, p, h, hj => by
    rw [List.length_cons] at hj
    unfold pick at h
    split at h
    · rename_i hd
      rcases pick_ok t (j + 1) p h (by omega) with ⟨e', q, h1, h2, h3⟩ | ⟨h1, h2⟩
      · refine .inl ⟨e', q, ?_, h2, h3⟩
        by_cases hv : (ev64 ρ i).toNat ≤ j
        · rw [show (ev64 ρ i).toNat - (j + 1) = 0 by omega] at h1
          rw [show (ev64 ρ i).toNat - j = 0 by omega]
          rw [List.head?_eq_getElem?, h1] at hd
          exact hd.symm
        · rw [show (ev64 ρ i).toNat - j = ((ev64 ρ i).toNat - (j + 1)) + 1 by omega]
          exact h1
      · refine .inr ⟨?_, h2⟩
        rw [List.length_cons]
        cases t with
        | nil => cases hd
        | cons _ _ => rw [List.length_cons] at h1 ⊢; omega
    · obtain ⟨x, y, h1, h2, rfl⟩ := branch_inv h
      have hc : (Cnd.cmp .ule .x i (.lit j)).ev ρ = decide ((ev64 ρ i).toNat ≤ j) := by
        show (ev64 ρ i).ule (BitVec.ofNat 64 j) = _
        unfold BitVec.ule
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      by_cases hv : (ev64 ρ i).toNat ≤ j
      · refine .inl ⟨e, x, ?_, h1, fun F => ?_⟩
        · rw [show (ev64 ρ i).toNat - j = 0 by omega]; rfl
        · simp only [Prog.run, hc, hv, decide_true, ite_true]
      · have hrun (F : Blocks rw) : (Prog.ite (.cmp .ule .x i (.lit j)) x y).run C F n ρ m = y.run C F n ρ m := by
          simp only [Prog.run, hc, hv, decide_false, Bool.false_eq_true, ite_false]
        rcases pick_ok t (j + 1) y h2 (by omega) with ⟨e', q, g1, g2, g3⟩ | ⟨g1, g2⟩
        · refine .inl ⟨e', q, ?_, g2, fun F => (hrun F).trans (g3 F)⟩
          rw [show (ev64 ρ i).toNat - j = ((ev64 ρ i).toNat - (j + 1)) + 1 by omega]
          exact g1
        · refine .inr ⟨?_, fun F => (hrun F).trans (g2 F)⟩
          rw [List.length_cons]
          omega

theorem put_rv {u : Fn} {s0 : State} {rbase : Nat → BitVec 64} {ρ : Env} {st : St} {m : Mem} {s : State} {rd : Reg} {wd : Width} {rv : RV} {x : BitVec 64}
    (hr : Rel u s0 ρ st m s rbase) (hv : ∀ ρ', RVok ρ' s0 (bot u s0) rv (State.maskWidth wd x) rbase) :
    Rel u s0 ρ { st with regs := putR st.regs rd.toNat rv } m (s.writeGpr rd wd x) rbase := by
  refine ⟨fun ρ' hρ => ?_, hr.zone.of_mem (write_mem _ _ _ _)⟩
  have hcore := hr.core ρ' hρ
  refine hcore.of_same ?_ ?_ (hcore.vec.put (write_vregs _ _ _ _) _ _) ((write_sp _ _ _ _).trans hcore.sp) hcore.spLe
    (write_mem _ _ _ _) rfl
  · exact regs_put hcore.regs (fun _ => hv ρ') (fun k => gpr_write _ _ _ _ _)
  · show FlagsNz _ _ (s.writeGpr _ _ _).nzcv
    rw [write_nzcv]
    exact hcore.fl

theorem lost_none {rw : Width} {C : Calls} {n : Nat} {ρ : Env} {m : Mem} (F : Blocks rw) : lost.run C F n ρ m = none := by
  show ((stW 0 m _ .x _).bind _ : Option _) = none
  rfl

section

variable {img : Mem} {base : BitVec 64} {callee data : Nat → BitVec 64} {rbase : Nat → BitVec 64} {u : Fn} {C : Calls} {s0 : State}

theorem pageAt_key (hentry : s0.pc = base) (hcode : ∀ a b, img a = some b → s0.mem a = some b)
    (hpl : Placed img base u.code callee data) {i key : Nat} (h : pageKey u i = some key) : pageAt s0 i = pageOf (data key) := by
  unfold pageKey at h
  split at h
  · rename_i rd k' hs
    cases h
    obtain ⟨w', imm', g1, g2, g3⟩ := hpl i _ hs
    unfold pageAt
    rw [hentry, word_loaded g1 hcode, Option.bind_some, g2]
    exact g3
  · cases h

theorem lowAt_key (hentry : s0.pc = base) (hcode : ∀ a b, img a = some b → s0.mem a = some b)
    (hpl : Placed img base u.code callee data) {j key : Nat} {rd rn : Reg} {mw : MemWidth} {rel : Bool} {es : List Nat}
    (h : u.code[j]? = some (.tabLo rd rn key mw rel es)) : lowAt s0 j = data key &&& 0xfff#64 := by
  obtain ⟨⟨w, imm, g1, g2, g3⟩, _⟩ := hpl j _ h
  unfold lowAt
  rw [hentry, word_loaded g1 hcode, Option.bind_some, g2]
  exact g3

theorem page_low' (a : BitVec 64) : pageOf a + (a &&& 0xfff#64) = a := by
  unfold pageOf
  rw [BitVec.add_eq_or_of_and_eq_zero]
  · rw [← BitVec.and_or_distrib_left]
    show a &&& BitVec.allOnes 64 = a
    exact BitVec.and_allOnes
  · rw [BitVec.and_assoc, ← BitVec.and_assoc (~~~0xfff#64), BitVec.and_comm (~~~0xfff#64), BitVec.and_assoc a]
    simp

theorem tabOf_ok (hentry : s0.pc = base) (hcode : ∀ a b, img a = some b → s0.mem a = some b)
    (hpl : Placed img base u.code callee data) {i j : Nat} {t : Tab} (h : tabOf u i j = some t) :
    TableAt img (pcOf base j) (spotV s0 (.tab i j)) t.mw t.rel t.ents := by
  unfold tabOf at h
  split at h
  · rename_i k rd rn k' mw rel es hk hj
    split at h
    · rename_i he
      subst he
      cases h
      have h1 : spotV s0 (.tab i j) = data k := by
        show pageAt s0 i + lowAt s0 j = _
        rw [pageAt_key hentry hcode hpl hk, lowAt_key hentry hcode hpl hj, page_low']
      rw [h1]
      exact (hpl j _ hj).2
    · cases h
  · cases h

theorem spotOf_ok {ρ : Env} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase) {r : Reg} {a : Spot}
    (h : spotOf st r = some a) : r ≠ 31#5 ∧ s.readGpr r .x = spotV s0 a := by
  unfold spotOf at h
  split at h
  · cases h
  · rename_i h31
    split at h
    · rename_i a' ha
      cases h
      have h1 := (hr r.toNat (toNat_lt h31)).1
      rw [ha] at h1
      refine ⟨h31, ?_⟩
      rw [readGpr_eq]
      exact h1
    · cases h

theorem regLit_ok {ρ : Env} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase) {r : Reg} {v : BitVec 64}
    (h : regLit st r = some v) : s.readGpr r .x = v := by
  unfold regLit at h
  split at h
  · rename_i n hn
    cases h
    exact rdE_ok hr hn
  · cases h

theorem spotAdd_ok (hentry : s0.pc = base) {len : Nat} {a b : Option Spot} {d : Option (BitVec 64)} {c : Spot} {x y : BitVec 64}
    (h : spotAdd len a b d = some c) (ha : ∀ a', a = some a' → x = spotV s0 a') (hb : ∀ b', b = some b' → y = spotV s0 b')
    (hd : ∀ d', d = some d' → y = d') : x + y = spotV s0 c := by
  unfold spotAdd at h
  split at h
  · rename_i t _ d'
    rw [Option.map_eq_some_iff] at h
    obtain ⟨t', h1, rfl⟩ := h
    rw [ha _ rfl, hd _ rfl]
    exact target_ok h1 s0.pc
  · rename_i i j i' j' t _
    split at h
    · rename_i he
      obtain ⟨rfl, rfl⟩ := he
      cases h
      rw [ha _ rfl, hb _ rfl]
      rw [BitVec.add_comm]
      exact BitVec.sub_add_cancel _ _
    · cases h
  · rename_i i j t i' j' _
    split at h
    · rename_i he
      obtain ⟨rfl, rfl⟩ := he
      cases h
      rw [ha _ rfl, hb _ rfl]
      exact BitVec.sub_add_cancel _ _
    · cases h
  · cases h

theorem codeI_ok (hentry : s0.pc = base) {pc : Nat} {st st' : St} {i : Instr} {ρ : Env} {m : Mem} {s : State} {w : BitVec 32}
    (h : codeI u.code.length pc st i = some st') (hr : Rel u s0 ρ st m s rbase) (hpc : s.pc = pcOf base pc) :
    ∃ s', execInstr s w i = .next (advance s') ∧ s'.pc = s.pc ∧ Rel u s0 ρ st' m s' rbase ∧ st'.n = st.n := by
  have hregs := (hr.core ρ (Agree.refl _ _)).regs
  have fin (rd : Reg) (a : Spot) (x : BitVec 64) (hx : x = spotV s0 a) :
      Rel u s0 ρ { st with regs := putR st.regs rd.toNat (.spot a) } m (s.writeGpr rd .x x) rbase := put_rv hr fun _ => hx
  unfold codeI at h
  split at h
  · rename_i rd imm
    split at h
    · cases h
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨t, h1, rfl⟩ := h
      refine ⟨_, rfl, write_pc _ _ _ _, fin rd _ _ ?_, rfl⟩
      rw [hpc, target_ok h1]
      show _ = pcOf s0.pc t
      rw [hentry]
  · rename_i rd rn rm sh k
    split at h
    · cases h
    · dsimp only at h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨a, h1, rfl⟩ := h
      refine ⟨_, rfl, write_pc _ _ _ _, fin rd _ _ ?_, rfl⟩
      show s.readGpr rn .x + applyShift .x sh (s.readGpr rm .x) k.toNat = _
      have flat (hf : sh = .lsl ∧ k = 0#6) : applyShift .x sh (s.readGpr rm .x) k.toNat = s.readGpr rm .x := by
        rw [hf.1, hf.2]
        exact BitVec.shiftLeft_zero _
      rw [Option.or_eq_some_iff] at h1
      rcases h1 with h1 | ⟨_, h1⟩
      · refine spotAdd_ok hentry h1 (fun a' ha => (spotOf_ok hregs ha).2) (fun b' hb => ?_) (fun d' hd => ?_)
        · split at hb
          · rename_i hf
            rw [flat hf]
            exact (spotOf_ok hregs hb).2
          · cases hb
        · rw [Option.map_eq_some_iff] at hd
          obtain ⟨v, hv, rfl⟩ := hd
          rw [regLit_ok hregs hv]
      · split at h1
        · rename_i hf
          rw [flat hf, BitVec.add_comm]
          exact spotAdd_ok hentry h1 (fun a' ha => (spotOf_ok hregs ha).2) (fun b' hb => by cases hb) (fun d' hd => regLit_ok hregs hd)
        · cases h1
  · rename_i rd rn rm ext k
    split at h
    · cases h
    · rename_i hrd
      rw [Option.map_eq_some_iff] at h
      obtain ⟨a, h1, rfl⟩ := h
      have hrn : rn ≠ 31#5 := by
        intro c
        rw [c] at h1
        simp [spotOf, spotAdd] at h1
      have hset : execInstr s w (.addSubExt .add .x rd rn rm ext k) =
          .next (advance (s.writeGpr rd .x (s.readGpr rn .x + applyExtend (s.readGpr rm .x) ext k.toNat))) := by
        show StepOut.next (advance (s.writeGprSp rd .x (s.readGprSp rn .x + applyExtend (s.readGpr rm .x) ext k.toNat))) = _
        rw [readGprSp_eq _ _ _ hrn, writeGprSp_eq _ _ _ _ hrd]
      refine ⟨_, hset, write_pc _ _ _ _, fin rd _ _ ?_, rfl⟩
      refine spotAdd_ok hentry h1 (fun a' ha => (spotOf_ok hregs ha).2) (fun b' hb => by cases hb) (fun d' hd => ?_)
      rw [Option.map_eq_some_iff] at hd
      obtain ⟨v, hv, rfl⟩ := hd
      rw [regLit_ok hregs hv]
  · cases h

theorem mask_mask (w : Width) (v : BitVec 64) : State.maskWidth w (State.maskWidth w v) = State.maskWidth w v := by
  rw [maskWidth_eq w v, mask_zx]

theorem tabRV_ok (hentry : s0.pc = base) (hcode : ∀ a b, img a = some b → s0.mem a = some b)
    (hpl : Placed img base u.code callee data) {s : State} (hs : ∀ a b, img a = some b → s.mem a = some b)
    {i j : Nat} {t : Tab} (ht : tabOf u i j = some t) {n e : Nat} (hn : t.ents[n]? = some e) {sg : Bool} {wd : Width} {v : RV}
    (hw : sg = false → wd = t.mw.toWidth) (hsx : sg = true → t.mw ≠ .x) (hrel : t.rel = true → t.mw = .w ∧ sg = true ∧ wd = .x)
    (h : tabRV u.code.length t i j sg wd e = some v) :
    ∃ x, (if sg then readMemSigned s t.mw wd (spotV s0 (.tab i j) + BitVec.ofNat 64 (t.mw.bytes * n))
        else readMem s t.mw (spotV s0 (.tab i j) + BitVec.ofNat 64 (t.mw.bytes * n))) = some x ∧
      ∀ ρ bt, RVok ρ s0 bt v (State.maskWidth wd x) rbase := by
  have hat := tabOf_ok hentry hcode hpl ht n e hn
  unfold tabRV at h
  split at h
  · rename_i hr
    obtain ⟨hmw, rfl, rfl⟩ := hrel hr
    rw [ite_eq_left hr] at hat
    obtain ⟨x, h1, h2⟩ := hat
    rw [Option.map_eq_some_iff] at h
    obtain ⟨t', h3, rfl⟩ := h
    refine ⟨x.signExtend 64, ?_, fun ρ bt => ?_⟩
    · rw [ite_eq_left rfl, hmw]
      show (s.readU32 (spotV s0 (.tab i j) + BitVec.ofNat 64 (4 * n))).map _ = _
      rw [read32_mono hs h1]
      rfl
    · show x.signExtend 64 = pcOf s0.pc t' - (pageAt s0 i + lowAt s0 j)
      rw [target_ok h3] at h2
      rw [hentry, ← h2]
      show _ = spotV s0 (.tab i j) + _ - spotV s0 (.tab i j)
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
  · rename_i hr
    rw [ite_eq_right hr] at hat
    cases h
    refine ⟨entVal t.mw sg wd e, ?_, fun ρ bt => ?_⟩
    · cases sg with
      | true => exact entry_signed hs hat
      | false => exact entry_read hs hat
    · have hm : State.maskWidth wd (entVal t.mw sg wd e) = entVal t.mw sg wd e := by
        cases sg with
        | true =>
          have h9 := hsx rfl
          revert h9
          cases t.mw <;> intro h9
          · exact mask_mask _ _
          · exact mask_mask _ _
          · exact mask_mask _ _
          · exact absurd rfl h9
        | false =>
          have h9 := hw rfl
          subst h9
          revert hat
          cases t.mw <;> intro hat
          · exact small_back (n := 32) (Nat.lt_trans hat.2 (by decide))
          · exact small_back (n := 32) (Nat.lt_trans hat.2 (by decide))
          · exact small_back (n := 32) hat.2
          · rfl
      rw [hm]
      refine ⟨?_, ?_⟩
      · show _ = BitVec.ofNat 64 _
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · show _ = BitVec.ofNat 32 _
        rw [BitVec.ofNat_toNat]

theorem index_addr (mw : MemWidth) (sc : Bool) (hsc : sc = true ∨ mw = .b) (x : BitVec 64) (ext : ExtendKind) :
    applyExtend x ext (if sc then mw.scale else 0) = BitVec.ofNat 64 (mw.bytes * (applyExtend x ext 0).toNat) := by
  have h (k : Nat) : applyExtend x ext k = applyExtend x ext 0 <<< k := by
    unfold applyExtend
    dsimp only
    rw [BitVec.shiftLeft_zero]
  generalize hk : (if sc then mw.scale else 0) = k
  rw [h k]
  have hb : mw.bytes = 2 ^ k := by
    subst hk
    rcases hsc with rfl | rfl
    · cases mw <;> rfl
    · cases sc <;> rfl
  rw [hb]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mul_comm]

theorem tabRead_ok {rw : Width} (hentry : s0.pc = base) (hcode : ∀ a b, img a = some b → s0.mem a = some b)
    (hpl : Placed img base u.code callee data) {pc : Nat} {st : St} {bad : Prog} {mw : MemWidth} {sg : Bool} {wd : Width} {rt b x : Reg}
    {ext : ExtendKind} {sc : Bool} {go : St → Res} {p : Prog} {ρ : Env} {m : Mem} {s : State}
    (hs : ∀ a b, img a = some b → s.mem a = some b) (hw : sg = false → wd = mw.toWidth)
    (h : tabRead u pc st bad mw sg wd rt b x ext sc go = some (.ok p)) (hr : Rel u s0 ρ st m s rbase) :
    (∃ v st' q, (if sg then readMemSigned s mw wd (s.readGprSp b .x + applyExtend (s.readGpr x .x) ext (if sc then mw.scale else 0))
          else readMem s mw (s.readGprSp b .x + applyExtend (s.readGpr x .x) ext (if sc then mw.scale else 0))) = some v ∧
        go st' = .ok q ∧ Rel u s0 ρ st' m (s.writeGpr rt wd v) rbase ∧ st'.n = st.n ∧
        ∀ F : Blocks rw, p.run C F st.n ρ m = q.run C F st.n ρ m) ∨
      ∀ F : Blocks rw, p.run C F st.n ρ m = bad.run C F st.n ρ m := by
  have hregs := (hr.core ρ (Agree.refl _ _)).regs
  unfold tabRead at h
  split at h
  · rename_i i j e hb he
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨t, ht, h⟩ := h
    split at h
    · rename_i hc
      obtain ⟨rfl, _, hsc, hrel, hsx, hlen⟩ := hc
      injection h with h
      obtain ⟨hb31, hbv⟩ := spotOf_ok hregs hb
      have hidx : applyExtend (s.readGpr x .x) ext 0 = ev64 ρ e := ext_ok hregs he
      rcases pick_ok (rw := rw) (C := C) (n := st.n) (ρ := ρ) (m := m) t.ents 0 p h (by omega) with ⟨v, q, h1, h2, h3⟩ | ⟨_, h2⟩
      · left
        rw [Nat.sub_zero] at h1
        unfold tabGo at h2
        split at h2
        · rename_i rv hrv
          obtain ⟨y, g1, g2⟩ := tabRV_ok (rbase := rbase) hentry hcode hpl hs ht h1 hw hsx hrel hrv
          refine ⟨y, _, q, ?_, h2, put_rv hr fun ρ' => g2 ρ' _, rfl, h3⟩
          rw [readGprSp_eq _ _ _ hb31, hbv, index_addr _ _ hsc, hidx]
          exact g1
        · cases h2
      · exact .inr h2
    · cases h
  · cases h

theorem tabI_ok {rw : Width} (hentry : s0.pc = base) (hcode : ∀ a b, img a = some b → s0.mem a = some b)
    (hpl : Placed img base u.code callee data) {pc : Nat} {st : St} {bad : Prog} {i : Instr} {k : Nat → St → Res} {p : Prog} {ρ : Env} {m : Mem} {s : State}
    {w : BitVec 32} (hs : ∀ a b, img a = some b → s.mem a = some b)
    (hbad : ∀ F : Blocks rw, bad.run C F st.n ρ m = none)
    (h : tabI u bad pc st i k = some (.ok p)) (hr : Rel u s0 ρ st m s rbase) (hpc : s.pc = pcOf base pc) :
    (∃ s' pc' st' q, execInstr s w i = .next s' ∧ k pc' st' = .ok q ∧ Rel u s0 ρ st' m s' rbase ∧ s'.pc = pcOf base pc' ∧ st'.n = st.n ∧
        ∀ F : Blocks rw, p.run C F st.n ρ m = q.run C F st'.n ρ m) ∨
      ((∀ F : Blocks rw, p.run C F st.n ρ m = none) ∧ u.sig.exact = false) := by
  have next (r : Reg) (w : Width) (v : BitVec 64) : (advance (s.writeGpr r w v)).pc = pcOf base (pc + 1) := by
    show (s.writeGpr _ _ _).pc + 4#64 = _
    rw [write_pc, hpc, pc_next]
  have sp_ (b : Reg) (st : St) (a : Spot) (hb : spotOf st b = some a) : (b == Reg.sp) = false := by
    unfold spotOf at hb
    split at hb
    · cases hb
    · rename_i h31
      exact beq_eq_false_iff_ne.2 h31
  unfold tabI at h
  split at h
  · rename_i mw rt b x ext sc
    split at h
    · cases h
    · rename_i hx
      have hb : (b == Reg.sp) = false := by
        cases hq : spotOf st b with
        | none => unfold tabRead at h; rw [hq] at h; cases h
        | some a => exact sp_ b st a hq
      rcases tabRead_ok (rw := rw) (C := C) hentry hcode hpl hs (fun _ => rfl) h hr with ⟨v, st', q, h1, h2, h3, h4, h5⟩ | h1
      · left
        refine ⟨_, pc + 1, st', q, ldr_exec (eff := s.readGprSp b .x + applyExtend (s.readGpr x .x) ext (if sc then mw.scale else 0)) (wb := none) ?_ rfl h1 w,
          h2, h3.pc _, next _ _ _, h4, fun F => by rw [h4]; exact h5 F⟩
        simp only [evalAddr, hb, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
      · exact .inr ⟨fun F => (h1 F).trans (hbad F), by simpa using hx⟩
  · rename_i mw wd rt b x ext sc
    split at h
    · cases h
    · rename_i hx
      have hb : (b == Reg.sp) = false := by
        cases hq : spotOf st b with
        | none => unfold tabRead at h; rw [hq] at h; cases h
        | some a => exact sp_ b st a hq
      rcases tabRead_ok (rw := rw) (C := C) hentry hcode hpl hs (fun c => by cases c) h hr with ⟨v, st', q, h1, h2, h3, h4, h5⟩ | h1
      · left
        have hev : evalAddr s mw (.regOff b x ext sc) = .ok (s.readGprSp b .x + applyExtend (s.readGpr x .x) ext (if sc then mw.scale else 0), none) := by
          simp only [evalAddr, hb, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
        have h1 : readMemSigned s mw wd (s.readGprSp b .x + applyExtend (s.readGpr x .x) ext (if sc then mw.scale else 0)) = some v := h1
        refine ⟨advance (s.writeGpr rt wd v), pc + 1, st', q, ?_, h2, h3.pc _, next _ _ _, h4, fun F => by rw [h4]; exact h5 F⟩
        simp only [execInstr, hev, wbHasAlias, h1, Bool.false_eq_true, ite_false]
        rfl
      · exact .inr ⟨fun F => (h1 F).trans (hbad F), by simpa using hx⟩
  · rename_i rn
    split at h
    · rename_i t ht
      injection h with h
      left
      refine ⟨s.setPc (s.readGpr rn .x), t, st, p, rfl, h, hr.pc _, ?_, rfl, fun _ => rfl⟩
      show s.readGpr rn .x = _
      rw [(spotOf_ok (hr.core ρ (Agree.refl _ _)).regs ht).2]
      show pcOf s0.pc t = _
      rw [hentry]
    · cases h
  · rw [Option.map_eq_some_iff] at h
    obtain ⟨st', h1, h2⟩ := h
    obtain ⟨s', g1, g2, g3, g4⟩ := codeI_ok (w := w) hentry h1 hr hpc
    left
    refine ⟨advance s', pc + 1, st', p, g1, h2, g3.pc _, ?_, g4, fun F => by rw [g4]⟩
    show s'.pc + 4#64 = _
    rw [g2, hpc, pc_next]

theorem tabLo_ok (hentry : s0.pc = base) (hcode : ∀ a b, img a = some b → s0.mem a = some b)
    (hpl : Placed img base u.code callee data) {pc : Nat} {st : St} {rd rn : Reg} {k : Nat} {mw : MemWidth} {rel : Bool} {es : List Nat} {go : St → Res} {p : Prog}
    {ρ : Env} {m : Mem} {s : State} (hs : ∀ a b, img a = some b → s.mem a = some b) (hal : base.toNat % 4 = 0)
    (hslot : u.code[pc]? = some (.tabLo rd rn k mw rel es))
    (h : tabLo u pc st rd rn k go = .ok p) (hr : Rel u s0 ρ st m s rbase) (hpc : s.pc = pcOf base pc) :
    ∃ s' st', step s = .next s' ∧ go st' = .ok p ∧ Rel u s0 ρ st' m s' rbase ∧ s'.pc = pcOf base (pc + 1) ∧ st'.n = st.n := by
  unfold tabLo at h
  split at h
  · rename_i i hi
    split at h
    · rename_i hc
      obtain ⟨hkey, hrn, hrd⟩ := hc
      obtain ⟨⟨w, imm, g1, g2, g3⟩, _⟩ := hpl pc _ hslot
      have hload := word_loaded g1 hs
      rw [← hpc] at hload
      have hreg := ((hr.core ρ (Agree.refl _ _)).regs rn.toNat (toNat_lt hrn)).1
      have hreg : gpr s rn.toNat = pageAt s0 i := by
        unfold pgOf at hi
        split at hi <;> rename_i hv <;> first | (cases hi; rw [hv] at hreg; exact hreg) | cases hi
      have hval : s.readGpr rn .x + imm.setWidth 64 = spotV s0 (.tab i pc) := by
        rw [readGpr_eq, g3, ← lowAt_key hentry hcode hpl hslot]
        show gpr s rn.toNat + _ = pageAt s0 i + _
        rw [hreg]
      have hset : execInstr s w (.addSubImm .add .x rd rn imm false) = .next (advance (s.writeGpr rd .x (s.readGpr rn .x + imm.setWidth 64))) := by
        show StepOut.next (advance (s.writeGprSp rd .x (s.readGprSp rn .x + imm.setWidth 64))) = _
        rw [readGprSp_eq _ _ _ hrn, writeGprSp_eq _ _ _ _ hrd]
      refine ⟨_, _, (next1_word (by rw [hpc]; exact pc_aligned hal pc) hload g2).trans hset, h, (put_rv hr fun _ => ?_).pc _, ?_, rfl⟩
      · exact hval
      · show (s.writeGpr _ _ _).pc + 4#64 = _
        rw [write_pc, hpc, pc_next]
    · cases h
  · cases h

end

end A64Run

import A64Run.Sound

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

section

variable {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {u : Fn} {C : Calls} {s0 : State}

theorem goes_ro {rbase : Nat → BitVec 64} {k : Nat → St → Res} (hk : ContRo u base rbase C s0 k) {ρ : Env} {st : St} {m : Mem} {s s' : State}
    {pc : Nat} {p : Prog} (hs : step s = .next (advance s')) (hp : s'.pc = s.pc) (hpc : s.pc = pcOf base pc)
    (hg : Goes u s0 (k (pc + 1)) ρ st m p s' rbase) : OutRo u base rbase C s0 1 ρ st.n m p s := by
  obtain ⟨st', ρ', p', m', h1, h2, h3⟩ := hg
  exact goes_ok_ro hk hs hp hpc h1 h2 fun F => h3 C F

theorem rest_ok_ro {rbase : Nat → BitVec 64} (hu : RoSetup img base callee rbase u C s0) {k : Nat → St → Res} (hk : ContRo u base rbase C s0 k)
    {ρ : Env} {st : St} {m : Mem} {s : State} {pc : Nat} {i : Instr} {p : Prog} {w : BitVec 32}
    (h : (match valX st i with
      | some v => commit st v (k (pc + 1))
      | none =>
        match frameI u.sig.depth st i with
        | some st' => k (pc + 1) st'
        | none =>
          match ptrRes u.zone pc st i (k (pc + 1)) with
          | some r => r
          | none => memI u.zone pc st i (k (pc + 1))) = .ok p)
    (hr : Rel u s0 ρ st m s rbase) (hpc : s.pc = pcOf base pc) (hs : step s = execInstr s w i) : OutRo u base rbase C s0 1 ρ st.n m p s := by
  split at h
  · rename_i v hv
    have hval (ρ' : Env) (hρ : Agree st.n ρ' ρ) := valX_sound (hr.core ρ' hρ).regs (hr.core ρ' hρ).fl hv w
    obtain ⟨nz, h1, h2⟩ := hval ρ (Agree.refl _ _)
    obtain ⟨st', ρ', p', g1, g2, g3⟩ := commit_ok (s' := wrt s v (v.r.ev ρ v.w) nz) h hr fun ρ' hρ => by
      obtain ⟨nz', h1', h2'⟩ := hval ρ' hρ
      refine ⟨nz', ?_, h2'⟩
      have h3 := h1.symm.trans h1'
      injection h3 with h3
      have h4 := congrArg (fun t : State => t.setPc s.pc) h3
      have h5 (x : BitVec v.w.bits) (z : Nzcv) : (done s v x z).setPc s.pc = wrt s v x z := by
        have : (wrt s v x z).pc = s.pc := write_pc _ _ _ _
        show { wrt s v x z with pc := s.pc } = _
        rw [← this]
      simp only [h5] at h4
      exact h4
    exact goes_ro hk (hs.trans h1) (write_pc _ _ _ _) hpc ⟨st', ρ', p', m, g1, g2, fun C F => g3 C F m⟩
  · split at h
    · rename_i st' hf
      obtain ⟨s', h1, h2, h3, h4⟩ := frameI_ok hf hr w
      exact goes_ro hk (hs.trans h1) h2 hpc ⟨st', ρ, p, m, h, h3, fun _ _ => by rw [h4]⟩
    · split at h
      · rename_i r hq
        subst h
        rcases ptrRes_ok hu.world hq hr w with ⟨s', h1, h2, h3⟩ | ⟨h1, h2⟩
        · exact goes_ro hk (hs.trans h1) h2 hpc h3
        · exact .inr ⟨fun F => h1 C F, fun hx => absurd (hu.world.exact hx) h2⟩
      · rcases memI_ok hu.world h hr w with ⟨s', h1, h2, h3⟩ | ⟨h1, h2⟩
        · exact goes_ro hk (hs.trans h1) h2 hpc h3
        · exact .inr ⟨fun F => h1 C F, fun hx => absurd (hu.world.exact hx) h2⟩

theorem branch_ok_ro {rbase : Nat → BitVec 64} {k : Nat → St → Res} (hk : ContRo u base rbase C s0 k) {ρ : Env} {st : St} {m : Mem} {s : State} {pc : Nat}
    {c : Option Cnd} {d : BitVec 64} {p : Prog} {b : Bool} {e1 e2 : Stop}
    (h : (match c, targetI u.code.length pc d with
      | some c, some t => branch c (k t st) (k (pc + 1) st)
      | none, _ => .error e1
      | _, none => .error e2) = .ok p)
    (hr : Rel u s0 ρ st m s rbase) (hpc : s.pc = pcOf base pc)
    (hc : ∀ g, c = some g → g.ev ρ = b)
    (hs : step s = if b = true then .next (s.setPc (s.pc + d)) else .next (advance s)) : OutRo u base rbase C s0 1 ρ st.n m p s := by
  split at h
  · rename_i g t ht
    obtain ⟨x, y, h1, h2, rfl⟩ := branch_inv h
    have hg := hc g rfl
    cases b
    · refine OutRo.after (a := 1) (one hs) (hk (pc + 1) st y ρ m (advance s) h2 (hr.pc _) ?_) fun F => ?_
      · show s.pc + 4#64 = _
        rw [hpc, pc_next]
      · simp only [Prog.run, hg, Bool.false_eq_true, ite_false]
    · refine OutRo.after (a := 1) (one hs) (hk t st x ρ m (s.setPc (s.pc + d)) h1 (hr.pc _) ?_) fun F => ?_
      · show s.pc + d = _
        rw [hpc, target_ok ht]
      · simp only [Prog.run, hg, ite_true]
  · cases h
  · cases h

theorem instr_ok_ro {rbase : Nat → BitVec 64} (hu : RoSetup img base callee rbase u C s0) {k : Nat → St → Res} (hk : ContRo u base rbase C s0 k)
    {ρ : Env} {st : St} {m : Mem} {s : State} {pc : Nat} {i : Instr} {p : Prog} {w : BitVec 32}
    (h : instrI u pc st i k = .ok p) (hr : Rel u s0 ρ st m s rbase) (hpc : s.pc = pcOf base pc) (hs : step s = execInstr s w i) :
    OutRo u base rbase C s0 1 ρ st.n m p s := by
  have hcore := hr.core ρ (Agree.refl _ _)
  cases i
  case ret rn =>
    obtain ⟨t, h1, h2⟩ := ret_done C h hr hs
    exact .inl ⟨1, t, Nat.le_refl _, h1, .inl h2⟩
  case b imm =>
    simp only [instrI] at h
    split at h
    · rename_i t ht
      refine OutRo.after (a := 1) (one hs) (hk t st p ρ m _ h (hr.pc _) ?_) fun F => rfl
      show s.pc + _ = _
      rw [hpc, target_ok ht]
    · cases h
  case bCond c imm =>
    refine branch_ok_ro (b := Nzcv.condHolds c s.nzcv) hk h hr hpc (fun g hg => known_ok hcore.fl hg) hs
  case cbz w' rt imm =>
    refine branch_ok_ro (b := s.readGpr rt w' == 0#64) hk h hr hpc (fun g hg => ?_) hs
    simp only [Option.map_eq_some_iff] at hg
    obtain ⟨a, ha, rfl⟩ := hg
    rw [near_ok hu.world hcore.regs ha]
    rfl
  case cbnz w' rt imm =>
    refine branch_ok_ro (b := s.readGpr rt w' != 0#64) hk h hr hpc (fun g hg => ?_) hs
    simp only [Option.map_eq_some_iff] at hg
    obtain ⟨a, ha, rfl⟩ := hg
    rw [bne, near_ok hu.world hcore.regs ha]
    rfl
  case tbz rt b imm =>
    refine branch_ok_ro (b := !(s.readGpr rt .x).getLsbD b.toNat) hk h hr hpc (fun g hg => ?_) hs
    simp only [Option.map_eq_some_iff] at hg
    obtain ⟨a, ha, rfl⟩ := hg
    show (!(a.ev ρ _).getLsbD b.toNat) = _
    rw [near_bit_ok hu.world hcore.regs ha]
  case tbnz rt b imm =>
    refine branch_ok_ro (b := (s.readGpr rt .x).getLsbD b.toNat) hk h hr hpc (fun g hg => ?_) hs
    simp only [Option.map_eq_some_iff] at hg
    obtain ⟨a, ha, rfl⟩ := hg
    exact near_bit_ok hu.world hcore.regs ha
  case pac kd =>
    cases kd
    case bti t | paciasp | autiasp =>
      have h1 : runN 1 s = some (advance s) := by
        simp only [runN, next1, hs, execInstr, Option.bind_some]
      refine OutRo.after (a := 1) h1 (hk (pc + 1) st p ρ m _ h (hr.pc _) ?_) fun F => rfl
      show s.pc + 4#64 = _
      rw [hpc, pc_next]
    all_goals
      refine rest_ok_ro hu hk ?_ hr hpc hs
      exact h
  all_goals
    refine rest_ok_ro hu hk ?_ hr hpc hs
    exact h

theorem instrIRo_ok {rbase : Nat → BitVec 64} (hu : RoSetup img base callee rbase u C s0) {k : Nat → St → Res} (hk : ContRo u base rbase C s0 k)
    {ρ : Env} {st : St} {m : Mem} {s : State} {pc : Nat} {i : Instr} {p : Prog} {w : BitVec 32}
    (h : instrIRo u pc st i k = .ok p) (hr : Rel u s0 ρ st m s rbase) (hpc : s.pc = pcOf base pc) (hs : step s = execInstr s w i) :
    OutRo u base rbase C s0 1 ρ st.n m p s := by
  unfold instrIRo at h
  split at h
  · rename_i r hq
    unfold roRes at hq
    split at hq
    · cases hq
    · split at hq
      · rename_i st' ha
        cases hq
        obtain ⟨s', h1, h2, h3, h4⟩ := roArith_ok ha hr w
        exact goes_ok_ro hk (hs.trans h1) h2 hpc h h3 fun F => by rw [h4]
      · exact roMem_ok hu hk hq h hr hpc hs
  · exact instr_ok_ro hu hk h hr hpc hs

theorem addLoI_ok {rbase : Nat → BitVec 64} (hu : RoSetup img base callee rbase u C s0) {data : Nat → BitVec 64}
    (hrmap : RMapOk u.blobs img rbase u.rmap data) {k : Nat → St → Res} (hk : ContRo u base rbase C s0 k)
    {ρ : Env} {st : St} {m : Mem} {s : State} {pc key : Nat} {rd rn : Reg} {p : Prog}
    (h : addLoI u pc st rd rn key (k (pc + 1)) = .ok p) (hr : Rel u s0 ρ st m s rbase) (hpc : s.pc = pcOf base pc)
    (hslot : SlotAt img callee data (pcOf base pc) (.addLo rd rn key)) : OutRo u base rbase C s0 1 ρ st.n m p s := by
  have h0 := hr.core ρ (Agree.refl _ _)
  have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
  obtain ⟨w, imm, h1, h2, h3⟩ := hslot
  have hload := word_loaded h1 (hu.loaded h0)
  rw [← hpc] at hload
  unfold addLoI at h
  split at h
  · rename_i b' off' k' b off hm hreg
    split at h
    · rename_i hc
      obtain ⟨c1, c2, c3, hrn, hrd⟩ := hc
      obtain ⟨g1, g2⟩ := roPage_base hrmap h0 hm hreg ⟨c1, c2, c3⟩ hrn
      have hset : execInstr s w (.addSubImm .add .x rd rn imm false) = .next (advance (s.writeGpr rd .x (data key))) := by
        show StepOut.next (advance (s.writeGprSp rd .x (s.readGprSp rn .x + imm.setWidth 64))) = _
        rw [g1, h3, page_low, writeGprSp_eq _ _ _ _ hrd]
      exact goes_ok_ro hk ((next1_word hal hload h2).trans hset) (write_pc _ _ _ _) hpc h
        (putReg_ro hr rd fun _ _ => g2) fun _ => rfl
    · cases h
  · cases h

theorem adrAtI_ok {rbase : Nat → BitVec 64} (hu : RoSetup img base callee rbase u C s0) {data : Nat → BitVec 64}
    (hrmap : RMapOk u.blobs img rbase u.rmap data) {k : Nat → St → Res} (hk : ContRo u base rbase C s0 k)
    {ρ : Env} {st : St} {m : Mem} {s : State} {pc key : Nat} {rd : Reg} {p : Prog}
    (h : adrAtI u pc st rd key (k (pc + 1)) = .ok p) (hr : Rel u s0 ρ st m s rbase) (hpc : s.pc = pcOf base pc)
    (hslot : SlotAt img callee data (pcOf base pc) (.adrAt rd key)) : OutRo u base rbase C s0 1 ρ st.n m p s := by
  have h0 := hr.core ρ (Agree.refl _ _)
  have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
  obtain ⟨w, imm, h1, h2, h3⟩ := hslot
  have hload := word_loaded h1 (hu.loaded h0)
  rw [← hpc] at hload h3
  unfold adrAtI at h
  split at h
  · rename_i b off hm
    split at h
    · have hset : execInstr s w (.adr rd imm) = .next (advance (s.writeGpr rd .x (data key))) := by
        rw [← h3]
        rfl
      exact goes_ok_ro hk ((next1_word hal hload h2).trans hset) (write_pc _ _ _ _) hpc h
        (putReg_ro hr rd fun _ _ => hrmap.2 key b off (lookupRMap_mem hm)) fun _ => rfl
    · cases h
  · cases h

theorem lift_ok_ro {rbase : Nat → BitVec 64} (hu : RoSetup img base callee rbase u C s0) (f : Nat) :
    ∀ (first : Bool) (pc : Nat) (st : St) (p : Prog) (ρ : Env) (m : Mem) (s : State),
      liftCore u (jumpToRo u.heads) f first pc st = .ok p → Rel u s0 ρ st m s rbase → s.pc = pcOf base pc →
      OutRo u base rbase C s0 (if first = true then 1 else 0) ρ st.n m p s := by
  induction f with
  | zero => intro first pc st p ρ m s h; cases h
  | succ f ih =>
    intro first pc st p ρ m s h hr hpc
    have weak {p : Prog} (ho : OutRo u base rbase C s0 1 ρ st.n m p s) :
        OutRo u base rbase C s0 (if first = true then 1 else 0) ρ st.n m p s := by
      rcases ho with ⟨k, t, h1, h2⟩ | h1
      · exact .inl ⟨k, t, by split <;> omega, h2⟩
      · exact .inr h1
    have hk : ContRo u base rbase C s0 (liftCore u (jumpToRo u.heads) f false) :=
      fun pc st p ρ m s h hr hpc => ih false pc st p ρ m s h hr hpc
    have hcore := hr.core ρ (Agree.refl _ _)
    obtain ⟨data, hpl, hval, hrmap⟩ := hu.placed
    unfold liftCore at h
    split at h
    · rename_i j hj
      cases first with
      | true => simp at hj
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hj
        obtain ⟨t, h1, h2⟩ := lift_ok.findHead_ok hj
        rw [Nat.sub_zero] at h1
        subst h2
        exact jump_ok_ro hu h1 h hr hpc
    · split at h
      · cases h
      · rename_i g hg
        exact weak (callI_ok_ro hu hk h hr hpc (hpl pc _ hg))
      · rename_i rd k' hg
        exact weak (page_ok_ro hu hk hrmap h hr hpc (hpl pc _ hg))
      · rename_i rt rn k' hg
        exact weak (dataI_ok_ro hu hpl hval hk h hr hpc (hpl pc _ hg))
      · rename_i rt rn k' hg
        exact weak (dataQ_ok_ro hu hpl hval hk h hr hpc (hpl pc _ hg))
      · rename_i g hg
        exact weak (tail_ok_ro hu h hr hpc (hpl pc _ hg))
      · rename_i rd rn k' hg
        exact weak (addLoI_ok hu hrmap hk h hr hpc (hpl pc _ hg))
      · rename_i rd rn k' _ _ _ hg
        obtain ⟨s', st', h1, h2, h3, h4, h5⟩ := tabLo_ok hu.entry hu.code hpl (hu.loaded hcore) hu.al hg h hr hpc
        exact weak (OutRo.after (a := 1) (one h1) (hk (pc + 1) st' p ρ m s' h2 h3 h4) fun F => by rw [h5])
      · rename_i rd k' hg
        exact weak (adrAtI_ok hu hrmap hk h hr hpc (hpl pc _ hg))
      · rename_i op rt rn k' hg
        exact weak (memLoI_ok hu hk hrmap h hr hpc (hpl pc _ hg))
      · rename_i op rt k' hg
        exact weak (litAtI_ok hu hk hrmap h hr hpc (hpl pc _ hg))
      · cases h
      · cases h
      · rename_i w hw
        have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
        have hload := word_loaded (show wordAt img (pcOf base pc) = some w from hpl pc _ hw) (hu.loaded hcore)
        rw [← hpc] at hload
        split at h
        · rename_i st' he
          obtain ⟨t, h1, h2, h3, h4⟩ := effAt_ok he hr hal hload
          exact weak (OutRo.after (a := 1) h1 (hk (pc + 1) st' p ρ m t h h4 (by rw [h2, hpc, pc_next])) fun F => by rw [h3])
        split at h
        · rename_i hd
          split at h
          · rename_i d hdm
            split at h
            · rename_i r hq
              exact weak (roDM_ok hu hk hal hload hd hdm hq h hr hpc)
            · rcases dmI_ok hu.world h hr with ⟨s', h1, h2, st', ρ', p', m', h3, h4, h5⟩ | ⟨h1, h2⟩
              · refine weak (OutRo.after (a := 1) (next1_dm hal hload hd hdm h1) (hk (pc + 1) st' p' ρ' m' _ h3 (h4.pc _) ?_)
                  fun F => h5 C F)
                show s'.pc + 4#64 = _
                rw [h2, hpc, pc_next]
              · exact weak (.inr ⟨fun F => h1 C F, fun hx => absurd (hu.world.exact hx) h2⟩)
          · rename_i hdm
            split at h
            · rename_i hv
              obtain ⟨s', h1, h2, st', ρ', p', h3, h4, h5⟩ := floatI_ok hu.flt h hr
              refine weak (OutRo.after (a := 1) (next1_fp hal hload hd hdm hv h1) (hk (pc + 1) st' p' ρ' m _ h3 (h4.pc _) ?_) h5)
              show s'.pc + 4#64 = _
              rw [h2, hpc, pc_next]
            · rename_i rd rn j hv
              obtain ⟨s', h1, h2, st', ρ', p', h3, h4, h5⟩ := fixI_ok hu.flt h hr
              refine weak (OutRo.after (a := 1) (next1_vec hal hload hd hdm hv h1) (hk (pc + 1) st' p' ρ' m _ h3 (h4.pc _) ?_) h5)
              show s'.pc + 4#64 = _
              rw [h2, hpc, pc_next]
            · rename_i gt rd rn rm hv
              obtain ⟨s', h1, h2, st', ρ', p', h3, h4, h5⟩ := maskI_ok hu.flt h hr
              refine weak (OutRo.after (a := 1) (next1_vec hal hload hd hdm hv h1) (hk (pc + 1) st' p' ρ' m _ h3 (h4.pc _) ?_) h5)
              show s'.pc + 4#64 = _
              rw [h2, hpc, pc_next]
            · rename_i v _ _ hv
              rcases vecJ_ok hu.world h hr with ⟨s', h1, h2, st', ρ', p', m', h3, h4, h5⟩ | ⟨h1, h2⟩
              · refine weak (OutRo.after (a := 1) (next1_vec hal hload hd hdm hv h1) (hk (pc + 1) st' p' ρ' m' _ h3 (h4.pc _) ?_)
                  fun F => h5 C F)
                show s'.pc + 4#64 = _
                rw [h2, hpc, pc_next]
              · exact weak (.inr ⟨fun F => h1 C F, fun hx => absurd (hu.world.exact hx) h2⟩)
        · rename_i i hi
          split at h
          · rename_i r hq
            subst h
            rcases tabI_ok (rw := u.sig.ret) (C := C) hu.entry hu.code hpl (hu.loaded hcore) lost_none hq hr hpc with
              ⟨s', pc', st', q, h1, h2, h3, h4, _, h6⟩ | ⟨h1, h2⟩
            · exact weak (OutRo.after (a := 1) (one ((next1_word hal hload hi).trans h1)) (hk pc' st' q ρ m s' h2 h3 h4) h6)
            · exact weak (.inr ⟨h1, fun hx => by rw [h2] at hx; cases hx⟩)
          · exact weak (instrIRo_ok hu hk h hr hpc (next1_word hal hload hi))

end

end A64Run

#print axioms A64Run.lift_ok_ro

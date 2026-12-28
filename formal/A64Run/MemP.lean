import A64Run.MemS

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

def NoneAt (u : Fn) (ρ : Env) (n : Nat) (m : Mem) (p : Prog) : Prop :=
  (∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F n ρ m = none) ∧ u.size ≠ 0

def Goes (u : Fn) (s0 : State) (k : St → Res) (ρ : Env) (st : St) (m : Mem) (p : Prog) (s' : State) : Prop :=
  ∃ st' ρ' p' m', k st' = .ok p' ∧ Rel u s0 ρ' st' m' s' ∧
    ∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = p'.run C F st'.n ρ' m'

theorem writeMem_pc (s : State) (mw : MemWidth) (a v : BitVec 64) : (writeMem s mw a v).pc = s.pc :=
  A64Leaf.writeMem_preserves_pc _ _ _ _

theorem str_exec {s : State} {mw : MemWidth} {rt : Reg} {addr : AddrMode} {eff : BitVec 64} {wb : Option (Reg × BitVec 64)}
    (h : evalAddr s mw addr = .ok (eff, wb)) (ha : wbHasAlias rt wb = false) (hm : checkMapped s eff mw.bytes = true)
    (raw : BitVec 32) : execInstr s raw (.str mw rt addr) =
      .next (advance (writeMem (applyWb s wb) mw eff (s.readGpr rt mw.toWidth))) := by
  simp only [execInstr, h, ha, hm, Bool.false_eq_true, ite_false, Bool.not_true]

theorem ldr_exec {s : State} {mw : MemWidth} {rt : Reg} {addr : AddrMode} {eff v : BitVec 64} {wb : Option (Reg × BitVec 64)}
    (h : evalAddr s mw addr = .ok (eff, wb)) (ha : wbHasAlias rt wb = false) (hm : readMem s mw eff = some v)
    (raw : BitVec 32) : execInstr s raw (.ldr mw rt addr) =
      .next (advance ((applyWb s wb).writeGpr rt mw.toWidth v)) := by
  simp only [execInstr, h, ha, hm, Bool.false_eq_true, ite_false]

theorem stp_exec {s : State} {w : Width} {r1 r2 : Reg} {addr : PairAddrMode} {eff : BitVec 64} {wb : Option (Reg × BitVec 64)}
    (h : evalPairAddr s w addr = .ok (eff, wb)) (h1 : wbHasAlias r1 wb = false) (h2 : wbHasAlias r2 wb = false)
    (m1 : checkMapped s eff (bytesOf w) = true) (m2 : checkMapped s (eff + BitVec.ofNat 64 (bytesOf w)) (bytesOf w) = true)
    (raw : BitVec 32) : execInstr s raw (.stp w r1 r2 addr) =
      .next (advance (writeMem (writeMem (applyWb s wb) (mwOf w) eff (s.readGpr r1 w)) (mwOf w)
        (eff + BitVec.ofNat 64 (bytesOf w)) (s.readGpr r2 w))) := by
  cases w
  · simp only [execInstr, h, h1, h2, Bool.or_self, Bool.false_eq_true, ite_false]
    rw [show checkMapped s eff MemWidth.w.bytes = true from m1, show checkMapped s (eff + 4#64) MemWidth.w.bytes = true from m2]
    rfl
  · simp only [execInstr, h, h1, h2, Bool.or_self, Bool.false_eq_true, ite_false]
    rw [show checkMapped s eff MemWidth.x.bytes = true from m1, show checkMapped s (eff + 8#64) MemWidth.x.bytes = true from m2]
    rfl

theorem ldp_exec {s : State} {w : Width} {r1 r2 : Reg} {addr : PairAddrMode} {eff v1 v2 : BitVec 64}
    {wb : Option (Reg × BitVec 64)} (hne : r1 ≠ r2)
    (h : evalPairAddr s w addr = .ok (eff, wb)) (h1 : wbHasAlias r1 wb = false) (h2 : wbHasAlias r2 wb = false)
    (m1 : readMem s (mwOf w) eff = some v1) (m2 : readMem s (mwOf w) (eff + BitVec.ofNat 64 (bytesOf w)) = some v2)
    (raw : BitVec 32) : execInstr s raw (.ldp w r1 r2 addr) =
      .next (advance (((applyWb s wb).writeGpr r1 w v1).writeGpr r2 w v2)) := by
  have hb : (r1 == r2) = false := beq_eq_false_iff_ne.2 hne
  cases w
  · simp only [execInstr, hb, h, h1, h2, Bool.or_self, Bool.false_eq_true, ite_false]
    rw [show readMem s MemWidth.w eff = some v1 from m1]
    dsimp only
    rw [show readMem s MemWidth.w (eff + 4#64) = some v2 from m2]
  · simp only [execInstr, hb, h, h1, h2, Bool.or_self, Bool.false_eq_true, ite_false]
    rw [show readMem s MemWidth.x eff = some v1 from m1]
    dsimp only
    rw [show readMem s MemWidth.x (eff + 8#64) = some v2 from m2]

theorem readMem_congr {s s' : State} (h : s'.mem = s.mem) (mw : MemWidth) (a : BitVec 64) : readMem s' mw a = readMem s mw a := by
  cases mw <;> simp only [readMem, State.readU8, State.readU16, State.readU32, State.readU64, h]

theorem next_at {u : Fn} {s0 : State} {o : Nat} (w : Width) :
    bot u s0 + BitVec.ofNat 64 o + BitVec.ofNat 64 (bytesOf w) = bot u s0 + BitVec.ofNat 64 (o + bytesOf w) := add_off _ _ _

theorem st1n {depth : Nat} {st st1 : St} {w : Width} {addr : AddrMode} {a : Where} (h : addrI depth st w addr = some (a, st1)) :
    st1.n = st.n := by
  cases addr <;> simp only [addrI] at h
  case preIdx => 
    have h := (spOnly_some h).2
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    cases h
    exact setBase_n _ _ _
  case postIdx => 
    have h := (spOnly_some h).2
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    cases h
    exact setBase_n _ _ _
  all_goals
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    cases h
    rfl

theorem st1np {depth : Nat} {st st1 : St} {w : Width} {addr : PairAddrMode} {o : Nat} (h : pairI depth st w addr = some (o, st1)) :
    st1.n = st.n := by
  cases addr <;> simp only [pairI] at h
  case preIdx => 
    have h := (spOnly_some h).2
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    cases h
    exact setBase_n _ _ _
  case postIdx => 
    have h := (spOnly_some h).2
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    cases h
    exact setBase_n _ _ _
  all_goals
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, _, _, h⟩ := h
    cases h
    rfl

theorem spotI_ok {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st : St} {m : Mem} {s : State} {mw : MemWidth}
    {addr : AddrMode} {o : Nat} (h : spotI u.sig.depth st mw addr = some o) (hr : Rel u s0 ρ st m s) (hs : st.sp % 16 = 0) :
    evalAddr s mw addr = .ok (bot u s0 + BitVec.ofNat 64 o, none) := by
  have hcore := hr.core ρ (Agree.refl _ _)
  have al (b : Reg) := sp_aligned hw hcore hs b true
  cases addr with
  | unsignedOff b imm =>
    simp only [spotI, Option.bind_eq_some_iff] at h
    obtain ⟨k, hb, ho⟩ := h
    obtain ⟨h1, _⟩ := move_ok ho (bot u s0)
    unfold evalAddr
    dsimp only
    rw [al b, base_ok hcore hb, ← h1]
    rfl
  | unscaledOff b imm =>
    simp only [spotI, Option.bind_eq_some_iff] at h
    obtain ⟨k, hb, ho⟩ := h
    obtain ⟨h1, _⟩ := move_ok ho (bot u s0)
    unfold evalAddr
    dsimp only
    rw [al b, base_ok hcore hb, ← h1]
    rfl
  | _ => cases h

theorem partI_ok {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st : St} {m : Mem} {s : State} {mw : MemWidth} {rt : Reg}
    {addr : AddrMode} {pc : Nat} {k : St → Res} {p : Prog} (h : partI u.zone pc st mw rt addr k = .ok p) (hr : Rel u s0 ρ st m s)
    (raw : BitVec 32) : ∃ s', execInstr s raw (.ldr mw rt addr) = .next (advance s') ∧ s'.pc = s.pc ∧ Goes u s0 k ρ st m p s' := by
  unfold partI at h
  split at h
  · rename_i n e hn he
    simp only [Option.bind_eq_some_iff] at he
    obtain ⟨o, ho, he⟩ := he
    split at h
    · rename_i hs
      have hrr := Agree.refl st.n ρ
      have hw32 : mw.toWidth = .w := by cases mw <;> first | rfl | cases hn
      have h2 := narrow_read hn he (hr.core ρ hrr)
      have hval : ∀ ρ', Agree st.n ρ' ρ → (E.bin .and e (.lit n)).ev ρ .w = (E.bin .and e (.lit n)).ev ρ' .w := by
        intro ρ' hρ
        have h3 := congrArg (of64 .w) (Option.some.inj ((narrow_read hn he (hr.core ρ' hρ)).symm.trans h2))
        rw [of64_zx, of64_zx] at h3
        exact h3.symm
      obtain ⟨st', ρ', p', h3, h4, h5⟩ := commit_ok (s' := s.writeGpr rt .w (zx .w ((E.bin .and e (.lit n)).ev ρ .w))) h hr fun ρ' hρ =>
        ⟨s.nzcv, wrt_keep s rt .w _ _ _ (by rw [mask_zx, hval ρ' hρ]; rfl), rfl⟩
      have hc := ldr_exec (rt := rt) (spotI_ok hw ho hr hs.1) rfl h2 raw
      rw [hw32] at hc
      exact ⟨_, hc, write_pc _ _ _ _, st', ρ', p', m, h3, h4, fun C F => h5 C F m⟩
    · cases h
  · cases h

theorem memI_ok {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st : St} {m : Mem} {s : State} {i : Instr} {pc : Nat}
    {k : St → Res} {p : Prog} (h : memI u.zone pc st i k = .ok p) (hr : Rel u s0 ρ st m s) (raw : BitVec 32) :
    (∃ s', execInstr s raw i = .next (advance s') ∧ s'.pc = s.pc ∧ Goes u s0 k ρ st m p s') ∨ NoneAt u ρ st.n m p := by
  unfold memI at h
  split at h
  · rename_i mw rt addr
    split at h
    · cases h
    · rename_i w hwd
      have := widthOf_eq hwd
      subst this
      split at h
      · cases h
      · rename_i a st1 ha
        split at h
        · rename_i hs
          have hn := st1n ha
          obtain ⟨eff, wb, hok⟩ := addrI_ok hw ha hr hs
          rcases putCell_ok (x := s.readGpr rt w) (eff := eff) hw h hok.rel
            (fun ρ' hρ => rvOf_ok (hr.core ρ' (by rwa [hn] at hρ)).regs rt w) hok.addr with
            ⟨st', p', m', h1, h2, h3, h4, h5⟩ | h1
          · left
            have hc := str_exec hok.eq (hok.alias rt)
              (by rw [mw_bytes]; exact frame_mapped hw (hr.core ρ (Agree.refl _ _)) h3) raw
            rw [mw_width] at hc
            exact ⟨_, hc, by rw [writeMem_pc, applyWb_pc], st', ρ, p', m', h1, h2, fun C F => by rw [← hn]; exact h5 C F⟩
          · right
            rw [hn] at h1
            exact h1
        · cases h
  · rename_i mw rt addr
    split at h
    · exact .inl (partI_ok hw h hr raw)
    · rename_i w hwd
      have := widthOf_eq hwd
      subst this
      split at h
      · cases h
      · rename_i a st1 ha
        split at h
        · rename_i hs
          have hn := st1n ha
          obtain ⟨eff, wb, hok⟩ := addrI_ok hw ha hr hs.1
          rcases getCell_ok (eff := eff) h hok.rel hok.addr with ⟨v, st', ρ', p', h1, h2, h3, h4⟩ | h1
          · left
            rw [readMem_congr hok.mem] at h1
            have hc := ldr_exec hok.eq (hok.alias rt) h1 raw
            rw [mw_width] at hc
            exact ⟨_, hc, by rw [write_pc, applyWb_pc], st', ρ', p', m, h2, h3, fun C F => by rw [← hn]; exact h4 C F⟩
          · right
            rw [hn] at h1
            exact h1
        · cases h
  · rename_i w r1 r2 addr
    split at h
    · cases h
    · rename_i o st1 ha
      split at h
      · rename_i hs
        have hn := st1np ha
        obtain ⟨eff, wb, hok⟩ := pairI_ok hw ha hr hs
        have hcore := hr.core ρ (Agree.refl _ _)
        rcases putCell_ok (x := s.readGpr r1 w) (eff := eff) hw h hok.rel
          (fun ρ' hρ => rvOf_ok (hr.core ρ' (by rwa [hn] at hρ)).regs r1 w) hok.addr with
          ⟨st2, p2, m2, h1, h2, h3, h4, h5⟩ | h1
        · rcases putCell_ok (x := s.readGpr r2 w) (eff := eff + BitVec.ofNat 64 (bytesOf w)) hw h1 h2
            (fun ρ' hρ => rvOf_ok (hr.core ρ' (by rwa [h4, hn] at hρ)).regs r2 w)
            (fun ρ' hρ => by rw [hok.addr ρ (Agree.refl _ _)]; exact next_at w) with
            ⟨st3, p3, m3, g1, g2, g3, g4, g5⟩ | g1
          · left
            have hc := stp_exec hok.eq (hok.alias r1) (hok.alias r2) (frame_mapped hw hcore h3) (frame_mapped hw hcore g3) raw
            exact ⟨_, hc, by rw [writeMem_pc, writeMem_pc, applyWb_pc], st3, ρ, p3, m3, g1, g2,
              fun C F => by rw [← hn, h5 C F, g5 C F]⟩
          · right
            exact ⟨fun C F => by rw [← hn, h5 C F, g1.1 C F], g1.2⟩
        · right
          rw [hn] at h1
          exact h1
      · cases h
  · rename_i w r1 r2 addr
    split at h
    · cases h
    · rename_i o st1 ha
      split at h
      · rename_i hs
        have hn := st1np ha
        obtain ⟨eff, wb, hok⟩ := pairI_ok hw ha hr hs.1
        rcases getCell_ok (eff := eff) h hok.rel hok.addr with ⟨v1, st2, ρ2, p2, h1, h2, h3, h4⟩ | h1
        · rcases getCell_ok (eff := eff + BitVec.ofNat 64 (bytesOf w)) h2 h3
            (fun ρ' hρ => by rw [hok.addr ρ (Agree.refl _ _)]; exact next_at w) with ⟨v2, st3, ρ3, p3, g1, g2, g3, g4⟩ | g1
          · left
            rw [readMem_congr hok.mem] at h1
            rw [readMem_congr ((write_mem _ _ _ _).trans hok.mem)] at g1
            have hc := ldp_exec hs.2.2.2 hok.eq (hok.alias r1) (hok.alias r2) h1 g1 raw
            exact ⟨_, hc, by rw [write_pc, write_pc, applyWb_pc], st3, ρ3, p3, m, g2, g3,
              fun C F => by rw [← hn, h4 C F, g4 C F]⟩
          · right
            exact ⟨fun C F => by rw [← hn, h4 C F, g1.1 C F], g1.2⟩
        · right
          rw [hn] at h1
          exact h1
      · cases h
  · cases h

end A64Run

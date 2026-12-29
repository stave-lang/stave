import A64Run.MemS

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

def NoneAt (u : Fn) (ρ : Env) (n : Nat) (m : Mem) (p : Prog) : Prop :=
  (∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F n ρ m = none) ∧ u.size ≠ 0

def Goes (u : Fn) (s0 : State) (k : St → Res) (ρ : Env) (st : St) (m : Mem) (p : Prog) (s' : State)
    (rbase : Nat → BitVec 64 := fun _ => 0#64) : Prop :=
  ∃ st' ρ' p' m', k st' = .ok p' ∧ Rel u s0 ρ' st' m' s' rbase ∧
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

theorem st1n {depth : Nat} {st st1 : St} {w : MemWidth} {addr : AddrMode} {a : Where} (h : addrI depth st w addr = some (a, st1)) :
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

def sextV : MemWidth → BitVec 64 → BitVec 64
  | .b, v => (v.setWidth 8).signExtend 64
  | .h, v => (v.setWidth 16).signExtend 64
  | _, v => (v.setWidth 32).signExtend 64

theorem low_back {n : Nat} (b : BitVec n) (h : n ≤ 64) : (b.setWidth 64).setWidth n = b := by
  rw [BitVec.setWidth_setWidth_of_le b h, BitVec.setWidth_eq]

theorem signed_read {s : State} {mw : MemWidth} {wd : Width} {a v : BitVec 64} (hw : mw ≠ .x) (h : readMem s mw a = some v) :
    readMemSigned s mw wd a = some (State.maskWidth wd (sextV mw v)) := by
  cases mw with
  | b =>
    simp only [readMem, Option.map_eq_some_iff] at h
    obtain ⟨b, h0, rfl⟩ := h
    simp only [readMemSigned, h0, Option.map_some, sextV]
    rw [low_back b (by decide)]
  | h =>
    simp only [readMem, Option.map_eq_some_iff] at h
    obtain ⟨b, h0, rfl⟩ := h
    simp only [readMemSigned, h0, Option.map_some, sextV]
    rw [low_back b (by decide)]
  | w =>
    simp only [readMem, Option.map_eq_some_iff] at h
    obtain ⟨b, h0, rfl⟩ := h
    simp only [readMemSigned, h0, Option.map_some, sextV]
    rw [low_back b (by decide)]
  | x => exact absurd rfl hw

theorem widen_low {ρ : Env} {wd : Width} {e : E} {v : BitVec 64} (h : v.setWidth 32 = e.ev ρ .w) :
    (widen wd e).ev ρ wd = of64 wd (zx .w (v.setWidth 32)) := by
  rw [h]
  cases wd with
  | w => exact (of64_zx .w _).symm
  | x => exact mkLow_ev ρ e

theorem sextE_ok {ρ : Env} {mw : MemWidth} (hw : mw ≠ .x) (wd : Width) {e : E} {v : BitVec 64} (h : v.setWidth 32 = e.ev ρ .w) :
    of64 wd (sextV mw v) = (sextE mw wd e).ev ρ wd := by
  cases mw with
  | b =>
    have hx : (priv_step% applyExtend) v .sxtb 0 = (v.setWidth 8).signExtend 64 := by
      priv_delta applyExtend
      dsimp only
      rw [BitVec.shiftLeft_zero]
    have h1 := narrow_ok (w := wd) .sxtb 0 (widen_low h) (fun _ => rfl)
    rw [hx] at h1
    exact h1
  | h =>
    have hx : (priv_step% applyExtend) v .sxth 0 = (v.setWidth 16).signExtend 64 := by
      priv_delta applyExtend
      dsimp only
      rw [BitVec.shiftLeft_zero]
    have h1 := narrow_ok (w := wd) .sxth 0 (widen_low h) (fun _ => rfl)
    rw [hx] at h1
    exact h1
  | w => exact (of64_sext wd (by decide) (v.setWidth 32)).trans (congrArg (BitVec.signExtend wd.bits) h)
  | x => exact absurd rfl hw

theorem write_twice (s : State) (r : Reg) (w w' : Width) (v v' : BitVec 64) :
    (s.writeGpr r w v).writeGpr r w' v' = s.writeGpr r w' v' := by
  unfold State.writeGpr
  split
  · dsimp only
    congr 1
    funext i
    split <;> rfl
  · rfl

theorem signed_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} {ρ : Env} {st : St} {m : Mem} {s : State} {mw : MemWidth} {wd : Width} {rt : Reg} {v : BitVec 64}
    {k : St → Res} {bad : Stop} {p : Prog} (h : signed mw wd rt k bad st = .ok p) (hr : Rel u s0 ρ st m (s.writeGpr rt mw.toWidth v) rbase)
    (h31 : rt ≠ 31#5) (hw : mw ≠ .x) : Goes u s0 k ρ st m p (s.writeGpr rt wd (State.maskWidth wd (sextV mw v))) rbase := by
  unfold signed at h
  split at h
  · rename_i e he
    have hw32 : mw.toWidth = .w := by cases mw <;> first | rfl | exact absurd rfl hw
    rw [hw32] at hr
    have hval : ∀ ρ', Agree st.n ρ' ρ → v.setWidth 32 = e.ev ρ' .w := by
      intro ρ' hρ
      have h1 := congrArg (of64 .w) (rdE_ok (hr.core ρ' hρ).regs he)
      rw [readGpr_eq, of64_zx, of64_zx] at h1
      rw [← h1]
      have h2 : gpr (s.writeGpr rt .w v) rt.toNat = State.maskWidth .w v := by
        rw [gpr_write, ite_eq_left ⟨rfl, toNat_lt h31⟩]
      rw [h2, maskWidth_eq]
      exact (of64_zx .w _).symm
    obtain ⟨st', ρ', p', h3, h4, h5⟩ := commit_ok (s' := s.writeGpr rt wd (State.maskWidth wd (sextV mw v))) h hr fun ρ' hρ => by
      refine ⟨(s.writeGpr rt .w v).nzcv, ?_, rfl⟩
      rw [← write_twice s rt .w wd v]
      refine wrt_keep _ rt wd _ _ _ ?_
      rw [maskWidth_eq, maskWidth_eq, of64_zx, sextE_ok hw wd (hval ρ' hρ)]
      rfl
    exact ⟨st', ρ', p', m, h3, h4, fun C F => h5 C F m⟩
  · cases h

theorem ldrs_exec {s : State} {mw : MemWidth} {wd : Width} {rt : Reg} {addr : AddrMode} {eff v : BitVec 64} {wb : Option (Reg × BitVec 64)}
    (h : evalAddr s mw addr = .ok (eff, wb)) (ha : wbHasAlias rt wb = false) (hm : readMemSigned s mw wd eff = some v)
    (raw : BitVec 32) : execInstr s raw (.ldrs mw wd rt addr) = .next (advance ((applyWb s wb).writeGpr rt wd v)) := by
  simp only [execInstr, h, ha, hm, Bool.false_eq_true, ite_false]

section Go

variable {u : Fn} {s0 : State} {ρ : Env} {st st1 : St} {m : Mem} {s : State} {k : St → Res} {bad : Stop} {p : Prog}
  {eff : BitVec 64} {wb : Option (Reg × BitVec 64)}

theorem str_go {rbase : Nat → BitVec 64} (hw : World u s0) {mw : MemWidth} {rt : Reg} {addr : AddrMode} {a : Where}
    (h : putCell u.zone st1 mw a (rvOf st rt mw.toWidth) k bad = .ok p) (hr : Rel u s0 ρ st m s rbase)
    (he : evalAddr s mw addr = .ok (eff, wb)) (ha : wbHasAlias rt wb = false) (hd : ∀ ρ', Agree st1.n ρ' ρ → eff = whereA u s0 ρ' a)
    (h1 : Rel u s0 ρ st1 m (applyWb s wb) rbase) (hn : st1.n = st.n) (raw : BitVec 32) :
    (∃ s', execInstr s raw (.str mw rt addr) = .next (advance s') ∧ s'.pc = s.pc ∧ Goes u s0 k ρ st m p s' rbase) ∨ NoneAt u ρ st.n m p := by
  rcases putCell_ok (x := s.readGpr rt mw.toWidth) (eff := eff) hw h h1
    (fun ρ' hρ => rvOf_ok (hr.core ρ' (by rwa [hn] at hρ)).regs rt mw.toWidth) hd with
    ⟨st', p', m', h1, h2, h3, h4, h5⟩ | h1
  · exact .inl ⟨_, str_exec he ha (frame_mapped hw (hr.core ρ (Agree.refl _ _)) h3) raw, by rw [writeMem_pc, applyWb_pc],
      st', ρ, p', m', h1, h2, fun C F => by rw [← hn]; exact h5 C F⟩
  · right
    rw [hn] at h1
    exact h1

theorem ldr_go {rbase : Nat → BitVec 64} {mw : MemWidth} {rt : Reg} {addr : AddrMode} {a : Where}
    (h : getCell u.zone st1 mw a rt k bad = .ok p)
    (he : evalAddr s mw addr = .ok (eff, wb)) (ha : wbHasAlias rt wb = false) (hd : ∀ ρ', Agree st1.n ρ' ρ → eff = whereA u s0 ρ' a)
    (h1 : Rel u s0 ρ st1 m (applyWb s wb) rbase) (hn : st1.n = st.n) (raw : BitVec 32) :
    (∃ s', execInstr s raw (.ldr mw rt addr) = .next (advance s') ∧ s'.pc = s.pc ∧ Goes u s0 k ρ st m p s' rbase) ∨ NoneAt u ρ st.n m p := by
  rcases getCell_ok (eff := eff) h h1 hd with ⟨v, st', ρ', p', h1, h2, h3, _, h4⟩ | h1
  · rw [readMem_congr (applyWb_mem s wb)] at h1
    exact .inl ⟨_, ldr_exec he ha h1 raw, by rw [write_pc, applyWb_pc], st', ρ', p', m, h2, h3,
      fun C F => by rw [← hn]; exact h4 C F⟩
  · right
    rw [hn] at h1
    exact h1

theorem ldrs_go {rbase : Nat → BitVec 64} {mw : MemWidth} {wd : Width} {rt : Reg} {addr : AddrMode} {a : Where} (h31 : rt ≠ 31#5) (hx : mw ≠ .x)
    (h : getCell u.zone st1 mw a rt (signed mw wd rt k bad) bad = .ok p)
    (he : evalAddr s mw addr = .ok (eff, wb)) (ha : wbHasAlias rt wb = false) (hd : ∀ ρ', Agree st1.n ρ' ρ → eff = whereA u s0 ρ' a)
    (h1 : Rel u s0 ρ st1 m (applyWb s wb) rbase) (hn : st1.n = st.n) (raw : BitVec 32) :
    (∃ s', execInstr s raw (.ldrs mw wd rt addr) = .next (advance s') ∧ s'.pc = s.pc ∧ Goes u s0 k ρ st m p s' rbase) ∨ NoneAt u ρ st.n m p := by
  rcases getCell_ok (eff := eff) h h1 hd with ⟨v, st', ρ', p', h1, h2, h3, _, h4⟩ | h1
  · rw [readMem_congr (applyWb_mem s wb)] at h1
    obtain ⟨st2, ρ2, p2, m2, g1, g2, g3⟩ := signed_ok (wd := wd) h2 h3 h31 hx
    exact .inl ⟨_, ldrs_exec he ha (signed_read hx h1) raw, by rw [write_pc, applyWb_pc], st2, ρ2, p2, m2, g1, g2,
      fun C F => by rw [← hn, h4 C F, g3 C F]⟩
  · right
    rw [hn] at h1
    exact h1

theorem stp_go {rbase : Nat → BitVec 64} (hw : World u s0) {w : Width} {r1 r2 : Reg} {addr : PairAddrMode} {a b : Where}
    (h : putCell u.zone st1 (mwOf w) a (rvOf st r1 w) (fun st2 => putCell u.zone st2 (mwOf w) b (rvOf st r2 w) k bad) bad = .ok p)
    (hr : Rel u s0 ρ st m s rbase) (he : evalPairAddr s w addr = .ok (eff, wb)) (ha1 : wbHasAlias r1 wb = false) (ha2 : wbHasAlias r2 wb = false)
    (hd : ∀ ρ', Agree st1.n ρ' ρ → eff = whereA u s0 ρ' a) (hd2 : ∀ ρ', Agree st1.n ρ' ρ → eff + BitVec.ofNat 64 (bytesOf w) = whereA u s0 ρ' b)
    (h1 : Rel u s0 ρ st1 m (applyWb s wb) rbase) (hn : st1.n = st.n) (raw : BitVec 32) :
    (∃ s', execInstr s raw (.stp w r1 r2 addr) = .next (advance s') ∧ s'.pc = s.pc ∧ Goes u s0 k ρ st m p s' rbase) ∨ NoneAt u ρ st.n m p := by
  have hcore := hr.core ρ (Agree.refl _ _)
  have hrv (r : Reg) (ρ' : Env) (hρ : Agree st.n ρ' ρ) : RVok ρ' s0 (bot u s0) (rvOf st r w) (s.readGpr r w) rbase :=
    rvOf_ok (hr.core ρ' hρ).regs r w
  rcases putCell_ok (x := s.readGpr r1 w) (eff := eff) hw h h1 (fun ρ' hρ => hrv r1 ρ' (by rwa [hn] at hρ)) hd with
    ⟨st2, p2, m2, h1, h2, h3, h4, h5⟩ | h1
  · rcases putCell_ok (x := s.readGpr r2 w) (eff := eff + BitVec.ofNat 64 (bytesOf w)) hw h1 h2
      (fun ρ' hρ => hrv r2 ρ' (by rwa [h4, hn] at hρ)) (fun ρ' hρ => hd2 ρ' (by rwa [h4] at hρ)) with
      ⟨st3, p3, m3, g1, g2, g3, g4, g5⟩ | g1
    · left
      rw [mw_bytes] at h3 g3
      exact ⟨_, stp_exec he ha1 ha2 (frame_mapped hw hcore h3) (frame_mapped hw hcore g3) raw,
        by rw [writeMem_pc, writeMem_pc, applyWb_pc], st3, ρ, p3, m3, g1, g2, fun C F => by rw [← hn, h5 C F, g5 C F]⟩
    · right
      exact ⟨fun C F => by rw [← hn, h5 C F, g1.1 C F], g1.2⟩
  · right
    rw [hn] at h1
    exact h1

theorem ldp_go {rbase : Nat → BitVec 64} {w : Width} {r1 r2 : Reg} {addr : PairAddrMode} {a b : Where} (hne : r1 ≠ r2)
    (h : getCell u.zone st1 (mwOf w) a r1 (fun st2 => getCell u.zone st2 (mwOf w) b r2 k bad) bad = .ok p)
    (he : evalPairAddr s w addr = .ok (eff, wb)) (ha1 : wbHasAlias r1 wb = false) (ha2 : wbHasAlias r2 wb = false)
    (hd : ∀ ρ', Agree st1.n ρ' ρ → eff = whereA u s0 ρ' a) (hd2 : ∀ ρ', Agree st1.n ρ' ρ → eff + BitVec.ofNat 64 (bytesOf w) = whereA u s0 ρ' b)
    (h1 : Rel u s0 ρ st1 m (applyWb s wb) rbase) (hn : st1.n = st.n) (raw : BitVec 32) :
    (∃ s', execInstr s raw (.ldp w r1 r2 addr) = .next (advance s') ∧ s'.pc = s.pc ∧ Goes u s0 k ρ st m p s' rbase) ∨ NoneAt u ρ st.n m p := by
  rcases getCell_ok (eff := eff) h h1 hd with ⟨v1, st2, ρ2, p2, h1, h2, h3, ⟨ha, hle⟩, h4⟩ | h1
  · rcases getCell_ok (eff := eff + BitVec.ofNat 64 (bytesOf w)) h2 h3
      (fun ρ' hρ => hd2 ρ' fun i hi => (hρ i (Nat.lt_of_lt_of_le hi hle)).trans (ha i hi)) with ⟨v2, st3, ρ3, p3, g1, g2, g3, _, g4⟩ | g1
    · left
      rw [readMem_congr (applyWb_mem s wb)] at h1
      rw [readMem_congr ((write_mem _ _ _ _).trans (applyWb_mem s wb))] at g1
      have hc := ldp_exec hne he ha1 ha2 h1 g1 raw
      rw [mw_width] at g3
      exact ⟨_, hc, by rw [write_pc, write_pc, applyWb_pc], st3, ρ3, p3, m, g2, g3, fun C F => by rw [← hn, h4 C F, g4 C F]⟩
    · right
      exact ⟨fun C F => by rw [← hn, h4 C F, g1.1 C F], g1.2⟩
  · right
    rw [hn] at h1
    exact h1

end Go

theorem memI_ok {rbase : Nat → BitVec 64} {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st : St} {m : Mem} {s : State} {i : Instr} {pc : Nat}
    {k : St → Res} {p : Prog} (h : memI u.zone pc st i k = .ok p) (hr : Rel u s0 ρ st m s rbase) (raw : BitVec 32) :
    (∃ s', execInstr s raw i = .next (advance s') ∧ s'.pc = s.pc ∧ Goes u s0 k ρ st m p s' rbase) ∨ NoneAt u ρ st.n m p := by
  unfold memI at h
  split at h
  · rename_i mw rt addr
    split at h
    · cases h
    · rename_i a st1 ha
      split at h
      · rename_i hs
        obtain ⟨eff, wb, hok⟩ := addrI_ok hw ha hr hs
        exact str_go hw h hr hok.eq (hok.alias rt) hok.addr hok.rel (st1n ha) raw
      · cases h
  · rename_i mw rt addr
    split at h
    · cases h
    · rename_i a st1 ha
      split at h
      · rename_i hs
        obtain ⟨eff, wb, hok⟩ := addrI_ok hw ha hr hs.1
        exact ldr_go h hok.eq (hok.alias rt) hok.addr hok.rel (st1n ha) raw
      · cases h
  · rename_i mw wd rt addr
    split at h
    · cases h
    · rename_i a st1 ha
      split at h
      · rename_i hs
        obtain ⟨eff, wb, hok⟩ := addrI_ok hw ha hr hs.1
        exact ldrs_go hs.2.1 hs.2.2 h hok.eq (hok.alias rt) hok.addr hok.rel (st1n ha) raw
      · cases h
  · rename_i w r1 r2 addr
    split at h
    · cases h
    · rename_i o st1 ha
      split at h
      · rename_i hs
        obtain ⟨eff, wb, hok⟩ := pairI_ok hw ha hr hs
        exact stp_go hw h hr hok.eq (hok.alias r1) (hok.alias r2) hok.addr
          (fun ρ' _ => by rw [hok.addr ρ (Agree.refl _ _)]; exact next_at w) hok.rel (st1np ha) raw
      · cases h
  · rename_i w r1 r2 addr
    split at h
    · cases h
    · rename_i o st1 ha
      split at h
      · rename_i hs
        obtain ⟨eff, wb, hok⟩ := pairI_ok hw ha hr hs.1
        exact ldp_go hs.2.2.2 h hok.eq (hok.alias r1) (hok.alias r2) hok.addr
          (fun ρ' _ => by rw [hok.addr ρ (Agree.refl _ _)]; exact next_at w) hok.rel (st1np ha) raw
      · cases h
  · cases h

end A64Run

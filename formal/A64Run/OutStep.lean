import A64Run.Out

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

def onMem (s0 : State) (mj : Mem) : State := { s0 with mem := mj }

theorem push_some {M M' : Mem} {mw : MemWidth} {a v : BitVec 64} (h : push M mw a v = some M') :
    (∀ i, i < mw.bytes → (M (a + BitVec.ofNat 64 i)).isSome = true) ∧ M' = wr M a mw.bytes v := by
  unfold push at h
  split at h
  · rename_i h1
    cases h
    rw [List.all_eq_true] at h1
    exact ⟨fun i hi => h1 i (List.mem_range.2 hi), rfl⟩
  · cases h

structure Lent (img : Mem) (sp : BitVec 64) (depth : Nat) (M mj : Mem) : Prop where
  sub : ∀ a b, M a = some b → mj a = some b
  code : ∀ a b, img a = some b → mj a = some b
  off : ∀ a, (M a).isSome = true → ¬ InStack sp depth a ∧ img a = none

structure Loose where
  f : Bool
  h : Bool

structure Same (W : BitVec 64 → Prop) (free : Loose) (M mj M' mj' : Mem) : Prop where
  dom : free.h = false → ∀ a, (M' a).isSome = (M a).isSome
  rest : free.f = false → free.h = false → ∀ a, M a = none → mj' a = mj a
  mapped : ∀ a, (mj a).isSome = true → (mj' a).isSome = true
  grow : ∀ a, (M' a).isSome = true → (M a).isSome = true ∨ W a

theorem Same.refl {W : BitVec 64 → Prop} (free : Loose) (M mj : Mem) : Same W free M mj M mj :=
  ⟨fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ h => h, fun _ h => .inl h⟩

theorem Same.up {W W' : BitVec 64 → Prop} {free : Loose} {M mj M' mj' : Mem} (h : Same W free M mj M' mj') (hw : ∀ a, W a → W' a) :
    Same W' free M mj M' mj' := ⟨h.dom, h.rest, h.mapped, fun a ha => (h.grow a ha).imp id (hw a)⟩

theorem Same.trans {W W' : BitVec 64 → Prop} {free : Loose} {M mj M' mj' M'' mj'' : Mem} (h : Same W free M mj M' mj') (h' : Same W' free M' mj' M'' mj'')
    (hw : ∀ a, W a → W' a) : Same W' free M mj M'' mj'' := by
  refine ⟨fun hh a => (h'.dom hh a).trans (h.dom hh a), fun hf hh a ha => ?_, fun a ha => h'.mapped a (h.mapped a ha), fun a ha => ?_⟩
  · rw [h'.rest hf hh a, h.rest hf hh a ha]
    have := h.dom hh a
    rw [ha] at this
    exact Option.isSome_eq_false_iff.1 this |> Option.isNone_iff_eq_none.1
  · rcases h'.grow a ha with h1 | h1
    · exact (h.grow a h1).imp id (hw a)
    · exact .inr h1

theorem wr_isSome {M : Mem} {a v : BitVec 64} {n : Nat} (h : ∀ i, i < n → (M (a + BitVec.ofNat 64 i)).isSome = true) (x : BitVec 64) :
    (wr M a n v x).isSome = (M x).isSome := by
  unfold wr
  split
  · rename_i hx
    have := h _ hx
    rw [← add_of_sub x a] at this
    rw [this]
    rfl
  · rfl

theorem lent_push {W : BitVec 64 → Prop} {img : Mem} {sp : BitVec 64} {depth : Nat} {M mj M' : Mem} {mw : MemWidth} {a v : BitVec 64}
    (hl : Lent img sp depth M mj) (h : push M mw a v = some M') (free : Loose) :
    Lent img sp depth M' (wr mj a mw.bytes v) ∧ Same W free M mj M' (wr mj a mw.bytes v) ∧
      ∀ i, i < mw.bytes → ¬ InStack sp depth (a + BitVec.ofNat 64 i) := by
  obtain ⟨h1, rfl⟩ := push_some h
  have hin (x : BitVec 64) (hx : (x - a).toNat < mw.bytes) : (M x).isSome = true := by
    have := h1 _ hx
    rwa [← add_of_sub x a] at this
  refine ⟨⟨fun x b hb => ?_, fun x b hb => ?_, fun x hx => hl.off x (by rwa [wr_isSome h1] at hx)⟩,
    ⟨fun _ x => wr_isSome h1 x, fun _ _ x hx => ?_, fun x hx => isSome_wr _ _ _ _ _ hx, fun x hx => .inl (by rwa [wr_isSome h1] at hx)⟩, fun i hi => (hl.off _ (h1 i hi)).1⟩
  · unfold wr at hb ⊢
    split
    · rename_i hc; rwa [ite_eq_left hc] at hb
    · rename_i hc; rw [ite_eq_right hc] at hb; exact hl.sub x b hb
  · unfold wr
    rw [ite_eq_right]
    · exact hl.code x b hb
    · intro hc
      have := (hl.off x (hin x hc)).2
      rw [hb] at this
      cases this
  · unfold wr
    rw [ite_eq_right]
    intro hc
    have := hin x hc
    rw [hx] at this
    cases this

def plain : RV → Bool
  | .page _ => false
  | _ => true

def Fast (img : Mem) (base : BitVec 64) : RV → Prop
  | .spot (.tab i j) | .spot (.rel i j _) => (wordAt img (pcOf base i)).isSome = true ∧ (wordAt img (pcOf base j)).isSome = true
  | .spot (.tpHi i) | .spot (.pg i) => (wordAt img (pcOf base i)).isSome = true
  | _ => True

def Spots (img : Mem) (base : BitVec 64) (st : St) : Prop :=
  (∀ r, Fast img base (getR st.regs r)) ∧ ∀ c ∈ st.cells, Fast img base c.rv

theorem read_both {img mj mj' : Mem} {s0 : State} (h1 : ∀ a b, img a = some b → mj a = some b) (h2 : ∀ a b, img a = some b → mj' a = some b)
    {a : BitVec 64} (h : (wordAt img a).isSome = true) : (onMem s0 mj).readU32 a = (onMem s0 mj').readU32 a := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
  rw [word_loaded (s := onMem s0 mj) hw h1, word_loaded (s := onMem s0 mj') hw h2]

theorem rv_on {ρ : Env} {img : Mem} {s0 : State} {mj mj' : Mem} {bt : BitVec 64} {rv : RV} {v : BitVec 64}
    (h1 : ∀ a b, img a = some b → mj a = some b) (h2 : ∀ a b, img a = some b → mj' a = some b) (hp : plain rv = true)
    (hf : Fast img s0.pc rv) (h : RVok ρ (onMem s0 mj) bt rv v) : RVok ρ (onMem s0 mj') bt rv v := by
  have hpage {i : Nat} (hi : (wordAt img (pcOf s0.pc i)).isSome = true) : pageAt (onMem s0 mj) i = pageAt (onMem s0 mj') i := by
    unfold pageAt
    rw [show (onMem s0 mj).pc = s0.pc from rfl, show (onMem s0 mj').pc = s0.pc from rfl, read_both h1 h2 hi]
  have hlow {i : Nat} (hi : (wordAt img (pcOf s0.pc i)).isSome = true) : lowAt (onMem s0 mj) i = lowAt (onMem s0 mj') i := by
    unfold lowAt
    rw [show (onMem s0 mj).pc = s0.pc from rfl, show (onMem s0 mj').pc = s0.pc from rfl, read_both h1 h2 hi]
  cases rv with
  | page i => cases hp
  | spot a =>
    have h : v = spotV (onMem s0 mj) a := h
    show v = spotV (onMem s0 mj') a
    rw [h]
    cases a with
    | code t => rfl
    | tab i j => unfold spotV; dsimp only; rw [hpage hf.1, hlow hf.2]
    | rel i j t => unfold spotV; dsimp only; rw [hpage hf.1, hlow hf.2]; rfl
    | tp => rfl
    | tpHi i => unfold spotV; dsimp only; rw [hlow hf]; rfl
    | pg i => unfold spotV; dsimp only; rw [hpage hf]
  | _ => exact h

theorem v_on {ρ : Env} {s0 : State} {mj mj' : Mem} {rv : RV} {v : BitVec 128}
    (h : VOk ρ (onMem s0 mj) rv v) : VOk ρ (onMem s0 mj') rv v := by
  cases rv with
  | full e => cases e <;> exact h
  | _ => exact h

theorem getR_plain {st : St} (h : noPage st = true) (r : Nat) : plain (getR st.regs r) = true := by
  by_cases h1 : getR st.regs r = .init r
  · rw [h1]; rfl
  · have h2 := getR_mem rfl h1
    unfold noPage at h
    rw [Bool.and_eq_true, List.all_eq_true] at h
    have h3 := h.1 _ h2
    dsimp only at h3
    revert h3
    cases getR st.regs r <;> intro h3 <;> first | rfl | exact h3

theorem cell_plain {st : St} (h : noPage st = true) {c : Cell} (hc : c ∈ st.cells) : plain c.rv = true := by
  unfold noPage at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  have h3 := h.2 _ hc
  revert h3
  cases c.rv <;> intro h3 <;> first | rfl | exact h3

theorem rel_swap {u : Fn} {s0 : State} {mj mj' : Mem} {ρ : Env} {st : St} {m : Mem} {s s' : State} (hw : World u (onMem s0 mj))
    {img : Mem} (h1 : ∀ a b, img a = some b → mj a = some b) (h2 : ∀ a b, img a = some b → mj' a = some b) (hst : Spots img s0.pc st)
    (hr : Rel u (onMem s0 mj) ρ st m s) (hp : noPage st = true) (hs : SameRest s s')
    (hin : ∀ a, InStack s0.sp u.sig.depth a → s'.mem a = s.mem a) (hout : ∀ a, ¬ InStack s0.sp u.sig.depth a → s'.mem a = mj' a)
    (hmap : ∀ a, (mj' a).isSome = true → (s'.mem a).isSome = true) : Rel u (onMem s0 mj') ρ st m s' := by
  refine ⟨fun ρ' hρ => ?_, fun o b ho => ?_⟩
  · have hc := hr.core ρ' hρ
    refine ⟨fun r hr31 => ?_, fun c g hk => ?_, fun r => ?_, ?_, hc.spLe, fun c hcc => ?_, hout, hmap⟩
    · rw [hs.gpr]
      exact ⟨rv_on h1 h2 (getR_plain hp r) (hst.1 r) (hc.regs r hr31).1, (hc.regs r hr31).2⟩
    · rw [hs.nzcv]; exact hc.fl c g hk
    · have h1 := hc.vec r
      have h2 : vreg s' r = vreg s r := by unfold vreg; rw [hs.vregs]
      rw [h2]
      exact ⟨v_on h1.1, h1.2⟩
    · rw [hs.sp]; exact hc.sp
    · obtain ⟨⟨v, h7, h8⟩, h3, h4⟩ := hc.cells c hcc
      refine ⟨⟨v, rv_on h1 h2 (cell_plain hp hcc) (hst.2 c hcc) h7, fun i hi => ?_⟩, h3, h4⟩
      have h5 := h8 i hi
      rw [← h5]
      exact hin _ (inStack hw (by omega))
  · obtain ⟨h1, h2⟩ := hr.zone o b ho
    refine ⟨h1, ?_⟩
    have h6 : o = BitVec.ofNat 64 o.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have h7 : bot u (onMem s0 mj) + BitVec.ofNat 64 u.lo + o = bot u (onMem s0 mj) + BitVec.ofNat 64 (u.lo + o.toNat) := by
      rw [← add_off, ← h6]
    have h8 := hw.zoneLe
    rw [← h2]
    apply hin
    show InStack s0.sp u.sig.depth (bot u (onMem s0 mj) + BitVec.ofNat 64 u.lo + o)
    rw [h7]
    exact inStack hw (by omega)

theorem commitSt_ok {u : Fn} {s0 : State} {ρ : Env} {st : St} {m : Mem} {s s' : State} {v : VI} (hr : Rel u s0 ρ st m s)
    (H : ∀ ρ', Agree st.n ρ' ρ → ∃ nz, s' = wrt s v (v.r.ev ρ' v.w) nz ∧ FlOk ρ' s v nz) :
    ∃ ρ', (∀ M ans z hp, runs (commitSt st v).2 ⟨st.n, ρ, M, ans, z, hp⟩ = .ok ⟨(commitSt st v).1.n, ρ', M, ans, z, hp⟩) ∧
      Rel u s0 ρ' (commitSt st v).1 m s' ∧ Agree st.n ρ' ρ := by
  have hmem : s'.mem = s.mem := by
    obtain ⟨nz, rfl, _⟩ := H ρ (Agree.refl _ _)
    exact write_mem _ _ _ _
  have hsp : s'.sp = s.sp := by
    obtain ⟨nz, rfl, _⟩ := H ρ (Agree.refl _ _)
    exact write_sp _ _ _ _
  have hvr : s'.vregs = s.vregs := by
    obtain ⟨nz, rfl, _⟩ := H ρ (Agree.refl _ _)
    exact write_vregs _ _ _ _
  unfold commitSt
  split
  · rename_i hc
    refine ⟨ρ, fun _ _ _ _ => rfl, ⟨fun ρ' hρ => ?_, hr.zone.of_mem hmem⟩, Agree.refl _ _⟩
    have hcore := hr.core ρ' hρ
    obtain ⟨nz, h1, h2⟩ := H ρ' hρ
    refine hcore.of_same ?_ ?_ (hcore.vec.keep hvr fun _ => ⟨rfl, id, fun _ => id⟩) (hsp.trans hcore.sp) hcore.spLe hmem rfl
    · intro r hr31
      have : gpr s' r = gpr s r := by
        rw [h1, gpr_wrt, ite_eq_right]
        rintro ⟨h3, h4⟩
        rw [hc.1] at h3
        exact absurd h3 (by change r ≠ 31; omega)
      rw [this]
      exact hcore.regs r hr31
    · rw [h1]
      exact ruleFlags hcore.fl h2 _ (fun c => by rw [hc.2] at c; cases c)
  · dsimp only
    split
    · rename_i e he
      refine ⟨ρ, fun _ _ _ _ => rfl, ⟨fun ρ' hρ => ?_, hr.zone.of_mem hmem⟩, Agree.refl _ _⟩
      have hcore := hr.core ρ' hρ
      obtain ⟨nz, h1, h2⟩ := H ρ' hρ
      have hat : e.atom v.w = true ∧ v.r.ev ρ' v.w = e.ev ρ' v.w := by
        have h3 := rhsSimp_ev ρ' v.r v.w
        unfold Rhs.atom? at he
        split at he
        · rename_i e' heq
          split at he
          · rename_i ha
            cases he
            rw [heq] at h3
            exact ⟨ha, h3.symm⟩
          · cases he
        · cases he
      refine hcore.of_same ?_ ?_ (hcore.vec.put hvr _ _) (hsp.trans hcore.sp) hcore.spLe hmem rfl
      · refine regs_put (x := zx v.w (v.r.ev ρ' v.w)) hcore.regs (fun _ => ?_) (fun k => ?_)
        · exact atom_ev hat.1 _ hat.2
        · rw [h1, gpr_wrt]
      · rw [h1]
        exact ruleFlags hcore.fl h2 _ (fun _ => hat.2.symm)
    · have hset : Agree st.n (ρ.set st.n (Val.mk v.w (v.r.ev ρ v.w))) ρ := (Agree.set (Agree.refl _ _)).1
      refine ⟨ρ.set st.n (Val.mk v.w (v.r.ev ρ v.w)), fun M ans z hp => ?_, ⟨fun ρ' hρ => ?_, hr.zone.of_mem hmem⟩, hset⟩
      · simp only [runs, Move.run, rhsSimp_ev]
      · obtain ⟨hag, hn⟩ := Agree.set hρ
        have hcore := hr.core ρ' hag
        obtain ⟨nz, h1, h2⟩ := H ρ' hag
        obtain ⟨nz', h1', h2'⟩ := H ρ (Agree.refl _ _)
        have hvar : (E.var v.w st.n).ev ρ' v.w = v.r.ev ρ v.w := by
          have : ∀ (w : Width) (x : BitVec w.bits), ρ' st.n = Val.mk w x → (E.var w st.n).ev ρ' w = x := by
            intro w x hx
            cases w <;> simp only [E.ev, hx, Val.mk, Val.at32, Val.at64, of32, of64]
          exact this _ _ hn
        have hnz : nz' = nz := by
          have := congrArg State.nzcv (h1'.symm.trans h1)
          exact this
        refine hcore.of_same ?_ ?_ ((hcore.vec.put hvr v.rd (.full (.var v.w st.n))).keep rfl fun r => ?_) (hsp.trans hcore.sp) hcore.spLe hmem rfl
        rotate_right
        · dsimp only
          have := v.rd.isLt
          refine ⟨capR_at _ _ _ _ (by unfold vkey; omega), fun c => ?_, fun k c => ?_⟩
          · rwa [capR_at _ _ _ _ (by unfold vkey; omega)] at c
          · rwa [capR_at _ _ _ _ (by unfold vkey; omega)] at c
        · refine regs_cap (regs_put (x := zx v.w (v.r.ev ρ v.w)) hcore.regs (fun _ => ?_) (fun k => ?_)) fun b hb hlt => ?_
          rotate_right
          · rw [h1', gpr_wrt, ite_eq_left ⟨rfl, hlt⟩, ← rhsSimp_ev]
            exact capOf_ok hb
          · refine atom_ev ?_ _ hvar.symm
            cases hw : v.w <;> simp [E.atom]
          · rw [h1', gpr_wrt]
        · rw [h1]
          show FlagsNz _ _ nz
          by_cases hl : v.fl.isLog = true
          · have hfl : v.fl = .log := by
              cases hfl : v.fl <;> rw [hfl] at hl <;> first | rfl | cases hl
            rw [hfl]
            refine flags_of (fun _ => ?_) (fun _ _ => by simp [flOf])
            show nz = logFlags _
            rw [hvar, ← hnz]
            unfold FlOk at h2'
            rw [hfl] at h2'
            exact h2'
          · exact ruleFlags hcore.fl h2 _ (fun c => absurd c hl)

theorem commitSt_n (st : St) (v : VI) : st.n ≤ (commitSt st v).1.n := by
  unfold commitSt
  split
  · exact Nat.le_refl _
  · dsimp only
    split
    · exact Nat.le_refl _
    · exact Nat.le_succ _

theorem plus_ev (ρ : Env) (a : E) (d : BitVec 64) : ev64 ρ (plus a d) = (ev64 ρ a : BitVec 64) + d := by
  unfold plus ev64
  rw [trim_ev]
  exact congrArg (fun y : BitVec 64 => ev64 ρ a + y) (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] : BitVec.ofNat 64 d.toNat = d)

def wbVal (ρ : Env) : Option (Reg × E) → Option (Reg × BitVec 64)
  | some (b, e) => some (b, ev64 ρ e)
  | none => none

theorem read_base {u : Fn} {ρ : Env} {s0 : State} {st : St} {s : State} (h : Core u ρ s0 st s) {b : Reg} {a : E}
    (hb : b ≠ 31#5) (ha : rdE st b .x = some a) : s.readGprSp b .x = ev64 ρ a := by
  rw [readGprSp_eq _ _ _ hb]
  exact rdE_ok h.regs ha

theorem no_sp {b : Reg} (hb : b ≠ 31#5) (c d : Bool) : (c && b == Reg.sp && d) = false := by
  have : (b == Reg.sp) = false := beq_eq_false_iff_ne.2 hb
  rw [this]
  simp

theorem no_sp' {b : Reg} (hb : b ≠ 31#5) (d : Bool) : (b == Reg.sp && d) = false := by
  have : (b == Reg.sp) = false := beq_eq_false_iff_ne.2 hb
  rw [this]
  simp

theorem outAddr_ok {u : Fn} {ρ : Env} {s0 : State} {st : St} {s : State} (h : Core u ρ s0 st s) {mw : MemWidth} {addr : AddrMode}
    {a : E} {wb : Option (Reg × E)} (ho : outAddr st mw.scale addr = some (a, wb)) :
    evalAddr s mw addr = .ok (ev64 ρ a, wbVal ρ wb) ∧ ∀ b e, wb = some (b, e) → b ≠ 31#5 := by
  cases addr <;> simp only [outAddr] at ho <;> split at ho <;> try (cases ho; done)
  all_goals
    rename_i hb
    simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at ho
  · obtain ⟨x, hx, ho⟩ := ho
    cases ho
    refine ⟨?_, fun _ _ e => by cases e⟩
    unfold evalAddr
    dsimp only
    rw [no_sp hb, read_base h hb hx, plus_ev]
    rfl
  · obtain ⟨x, hx, ho⟩ := ho
    cases ho
    refine ⟨?_, fun _ _ e => by cases e⟩
    unfold evalAddr
    dsimp only
    rw [no_sp hb, read_base h hb hx, plus_ev]
    rfl
  · obtain ⟨x, hx, ho⟩ := ho
    cases ho
    refine ⟨?_, fun _ _ e => by cases e; exact hb⟩
    unfold evalAddr wbVal
    dsimp only
    rw [no_sp hb, read_base h hb hx, plus_ev]
    rfl
  · obtain ⟨x, hx, ho⟩ := ho
    cases ho
    refine ⟨?_, fun _ _ e => by cases e; exact hb⟩
    unfold evalAddr wbVal
    dsimp only
    rw [no_sp hb, read_base h hb hx, plus_ev]
    rfl
  · obtain ⟨x, hx, e, he, ho⟩ := ho
    cases ho
    refine ⟨?_, fun _ _ e => by cases e⟩
    unfold evalAddr
    dsimp only
    rw [no_sp hb, read_base h hb hx]
    have he' := ext_ok h.regs he
    exact congrArg (fun y => Except.ok (ev64 ρ x + y, none)) he'

theorem outPair_ok {u : Fn} {ρ : Env} {s0 : State} {st : St} {s : State} (h : Core u ρ s0 st s) {w : Width} {addr : PairAddrMode}
    {a : E} {wb : Option (Reg × E)} (ho : outPair st w addr = some (a, wb)) :
    evalPairAddr s w addr = .ok (ev64 ρ a, wbVal ρ wb) ∧ ∀ b e, wb = some (b, e) → b ≠ 31#5 := by
  cases addr <;> simp only [outPair] at ho <;> split at ho <;> try (cases ho; done)
  all_goals
    rename_i hb
    simp only [Option.map_eq_some_iff] at ho
    obtain ⟨x, hx, ho⟩ := ho
    cases ho
  · refine ⟨?_, fun _ _ e => by cases e⟩
    unfold evalPairAddr
    dsimp only
    rw [no_sp' hb, read_base h hb hx, plus_ev]
    cases w <;> rfl
  · refine ⟨?_, fun _ _ e => by cases e; exact hb⟩
    unfold evalPairAddr wbVal
    dsimp only
    rw [no_sp' hb, read_base h hb hx, plus_ev]
    cases w <;> rfl
  · refine ⟨?_, fun _ _ e => by cases e; exact hb⟩
    unfold evalPairAddr wbVal
    dsimp only
    rw [no_sp' hb, read_base h hb hx, plus_ev]
    cases w <;> rfl

theorem no_clash {rt : Reg} {wb : Option (Reg × E)} (h : clash rt wb = false) (ρ : Env) : wbHasAlias rt (wbVal ρ wb) = false := by
  cases wb with
  | none => rfl
  | some p =>
    obtain ⟨b, e⟩ := p
    unfold clash at h
    show (b != Reg.sp && rt == b) = false
    dsimp only at h
    rw [h]
    simp

theorem wb_wrt {s : State} {ρ : Env} {b : Reg} {e : E} (hb : b ≠ 31#5) :
    applyWb s (some (b, ev64 ρ e)) = wrt s ⟨b, .x, .val e, .keep⟩ (e.ev ρ .x) s.nzcv := by
  show s.writeGprSp b .x _ = _
  rw [writeGprSp_eq _ _ _ _ hb]
  exact wrt_keep s b .x _ _ _ rfl

theorem commits_ok {u : Fn} {s0 : State} {ρ : Env} {st : St} {m : Mem} {s : State} {wb : Option (Reg × E)} (hr : Rel u s0 ρ st m s)
    (hb : ∀ b e, wb = some (b, e) → b ≠ 31#5) (he : ∀ ρ', Agree st.n ρ' ρ → wbVal ρ' wb = wbVal ρ wb) :
    ∃ ρ', (∀ M ans z hp, runs (commits st (wbVI wb)).2 ⟨st.n, ρ, M, ans, z, hp⟩ = .ok ⟨(commits st (wbVI wb)).1.n, ρ', M, ans, z, hp⟩) ∧
      Rel u s0 ρ' (commits st (wbVI wb)).1 m (applyWb s (wbVal ρ wb)) ∧ Agree st.n ρ' ρ := by
  cases wb with
  | none => exact ⟨ρ, fun _ _ _ _ => rfl, hr, Agree.refl _ _⟩
  | some p =>
    obtain ⟨b, e⟩ := p
    have hb := hb b e rfl
    obtain ⟨ρ', h1, h2, h3⟩ := commitSt_ok (s' := applyWb s (wbVal ρ (some (b, e)))) (v := ⟨b, .x, .val e, .keep⟩) hr fun ρ' hρ => by
      refine ⟨s.nzcv, ?_, rfl⟩
      rw [← he ρ' hρ]
      exact wb_wrt hb
    refine ⟨ρ', fun M ans z hp => ?_, h2, h3⟩
    show runs ((commitSt st _).2 ++ []) _ = _
    rw [List.append_nil]
    exact h1 M ans z hp

theorem runs_append (l l' : List Move) (q : Now) : runs (l ++ l') q = match runs l q with
    | .ok q' => runs l' q'
    | .error e => .error e := by
  induction l generalizing q with
  | nil => rfl
  | cons a t ih =>
    simp only [List.cons_append, runs]
    cases a.run q with
    | error e => rfl
    | ok q' => exact ih q'

theorem raw_of {l : Pull} {M : Mem} {s : State} {a v : BitVec 64} (h : l.raw { State.empty with mem := M } a = some v)
    (hm : ∀ x b, M x = some b → s.mem x = some b) : l.raw s a = some v := by
  have hz (x : BitVec 64) (b : BitVec 8) (hx : M x = some b) : s.mem (0#64 + x) = some b := by rw [BitVec.zero_add]; exact hm x b hx
  have h32 (v : BitVec 32) (h : State.readU32 { State.empty with mem := M } a = some v) : s.readU32 a = some v := by
    have := ld32_shift M s 0#64 a v h hz
    rwa [BitVec.zero_add] at this
  have h64 (v : BitVec 64) (h : State.readU64 { State.empty with mem := M } a = some v) : s.readU64 a = some v := by
    have := ld64_shift M s 0#64 a v h hz
    rwa [BitVec.zero_add] at this
  have h8 (v : BitVec 8) (h : State.readU8 { State.empty with mem := M } a = some v) : s.readU8 a = some v := hm a v h
  have h16 (v : BitVec 16) (h : State.readU16 { State.empty with mem := M } a = some v) : s.readU16 a = some v := by
    unfold State.readU16 at h ⊢
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
    obtain ⟨b0, g0, b1, g1, h⟩ := h
    exact ⟨b0, hm _ _ g0, b1, hm _ _ g1, h⟩
  obtain ⟨mw, sg, wd⟩ := l
  cases sg <;> cases mw <;>
    simp only [Pull.raw, Bool.false_eq_true, ite_false, ite_true, readMem, readMemSigned, Option.map_eq_some_iff] at h ⊢ <;>
    first
    | exact h64 v h
    | (obtain ⟨x, h1, h2⟩ := h
       first
       | exact ⟨x, h8 x h1, h2⟩
       | exact ⟨x, h16 x h1, h2⟩
       | exact ⟨x, h32 x h1, h2⟩)

theorem raw_mem {l : Pull} {s s' : State} (h : s'.mem = s.mem) (a : BitVec 64) : l.raw s' a = l.raw s a := by
  obtain ⟨mw, sg, wd⟩ := l
  cases sg <;> cases mw <;> simp only [Pull.raw, readMem, readMemSigned, State.readU8, State.readU16, State.readU32, State.readU64, h]

theorem get_raw {l : Pull} {M : Mem} {s : State} {a : BitVec 64} {v : BitVec l.wd.bits} (h : l.get M a = some v)
    (hm : ∀ x b, M x = some b → s.mem x = some b) : ∃ x, l.raw s a = some x ∧ of64 l.wd x = v := by
  unfold Pull.get at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨x, h1, h2⟩ := h
  exact ⟨x, raw_of h1 hm, h2⟩

theorem got_ok {u : Fn} {s0 : State} {ρ : Env} {st : St} {m : Mem} {s : State} (hr : Rel u s0 ρ st m s) (rt : Reg) (w : Width)
    (x : BitVec 64) : Rel u s0 (ρ.set st.n (Val.mk w (of64 w x))) (got st rt w) m (s.writeGpr rt w x) := by
  refine ⟨fun ρ' hρ => ?_, hr.zone.of_mem (write_mem _ _ _ _)⟩
  obtain ⟨h1, h2⟩ := Agree.set hρ
  refine reg_write (hr.core ρ' h1) ?_ _
  rw [maskWidth_eq]
  exact var_ev h2

def TlsAt (u : Fn) (gs : List (BitVec 64)) (gmap : List (Nat × Nat × Nat)) (s : State) : Prop :=
  ∀ i j rd rn rd' rn' k m off, u.code[i]? = some (.tls true rd rn k) → u.code[j]? = some (.tls false rd' rn' k) → (k, m, off) ∈ gmap →
    tpOf s + (lowAt s i <<< 12) + lowAt s j = gs.getD m 0#64 + BitVec.ofNat 64 off

theorem TlsAt.nil (u : Fn) (gs : List (BitVec 64)) (s : State) : TlsAt u gs [] s := fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h

theorem TlsAt.none_ {u : Fn} (h : noTls u.code = true) (gs : List (BitVec 64)) (gmap : List (Nat × Nat × Nat)) (s : State) : TlsAt u gs gmap s := by
  intro i j rd rn rd' rn' k m off h1
  unfold noTls at h
  rw [List.all_eq_true] at h
  cases h _ (List.mem_of_getElem? h1)

def GMapOk (o : OFn) (gs : List (BitVec 64)) (data : Nat → BitVec 64) : Prop :=
  gs.length = o.globs.length ∧
    ∀ k m off, (k, m, off) ∈ o.gmap → data k = gs.getD m 0#64 + BitVec.ofNat 64 off

def GData (gs : List (BitVec 64)) (gmap : List (Nat × Nat × Nat)) (data : Nat → BitVec 64) : Prop :=
  ∀ k m off, (k, m, off) ∈ gmap → data k = gs.getD m 0#64 + BitVec.ofNat 64 off

def GAt (g0 : Nat) (gs : List (BitVec 64)) (gmap : List (Nat × Nat × Nat)) (n : Nat) (ρ : Env) : Prop :=
  ∀ k m off, (k, m, off) ∈ gmap → g0 + m < n ∧ ρ (g0 + m) = .x (gs.getD m 0#64)

theorem GAt.nil (g0 : Nat) (gs : List (BitVec 64)) (n : Nat) (ρ : Env) : GAt g0 gs [] n ρ :=
  fun _ _ _ h => by cases h

theorem GData.nil (gs : List (BitVec 64)) (data : Nat → BitVec 64) : GData gs [] data :=
  fun _ _ _ h => by cases h

theorem GAt.agree {g0 : Nat} {gs : List (BitVec 64)} {gmap : List (Nat × Nat × Nat)} {n n' : Nat} {ρ ρ' : Env}
    (ha : GAt g0 gs gmap n ρ) (hg : Agree n ρ' ρ) (hle : n ≤ n') : GAt g0 gs gmap n' ρ' := by
  intro k m off hm
  obtain ⟨h1, h2⟩ := ha k m off hm
  exact ⟨by omega, (hg (g0 + m) h1).trans h2⟩

theorem GAt.set {g0 : Nat} {gs : List (BitVec 64)} {gmap : List (Nat × Nat × Nat)} {n : Nat} {ρ : Env} {v : Val}
    (ha : GAt g0 gs gmap n ρ) : GAt g0 gs gmap (n + 1) (ρ.set n v) := by
  intro k m off hm
  obtain ⟨h1, h2⟩ := ha k m off hm
  refine ⟨by omega, ?_⟩
  have hne : Nat.beq (g0 + m) n = false := Bool.eq_false_iff.2 fun c => by
    have := Nat.eq_of_beq_eq_true c
    omega
  simp only [Env.set, hne]
  exact h2

theorem GAt.entry (g0 : Nat) (as : List Val) (gs : List (BitVec 64)) (gmap : List (Nat × Nat × Nat))
    (h0 : as.length = g0) (hbound : ∀ k m off, (k, m, off) ∈ gmap → m < gs.length) :
    GAt g0 gs gmap (as ++ gs.map Val.x).length (envOf (as ++ gs.map Val.x)) := by
  intro k m off hm
  have hlt := hbound k m off hm
  refine ⟨by rw [List.length_append, List.length_map]; omega, ?_⟩
  unfold envOf
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), h0, Nat.add_sub_cancel_left,
    List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]

theorem plus_var_ev_w (ρ : Env) (idx : Nat) (d : BitVec 64) :
    (plus (.var .x idx) d).ev ρ .w = ((ρ idx).at64 + d).setWidth 32 := by
  unfold plus
  rw [trim_ev]
  have h1 : (E.var .x idx).ev ρ .w = (ρ idx).at64.setWidth 32 := by
    cases h : ρ idx <;> simp [E.ev, h, Val.at64, of64] <;> rfl
  have h2 : (E.lit d.toNat).ev ρ .w = d.setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [E.ev, BitVec.toNat_ofNat, BitVec.toNat_setWidth, Width.bits]
  show evBin .add ((E.var .x idx).ev ρ .w) ((E.lit d.toNat).ev ρ .w) = ((ρ idx).at64 + d).setWidth 32
  rw [h1, h2]
  exact BitVec.eq_of_toNat_eq (by
    show ((ρ idx).at64.toNat % 2 ^ 32 + d.toNat % 2 ^ 32) % 2 ^ 32 = ((ρ idx).at64.toNat + d.toNat) % 2 ^ 64 % 2 ^ 32
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
    exact (Nat.add_mod _ _ _).symm)

theorem gmapFind_mem {gmap : List (Nat × Nat × Nat)} {k m off : Nat} (h : gmapFind gmap k = some (m, off)) :
    (k, m, off) ∈ gmap := by
  unfold gmapFind at h
  split at h
  · rename_i k' m' off' hf
    cases h
    have hm := List.mem_of_find?_eq_some hf
    have heq := List.find?_some hf
    simp only [beq_iff_eq] at heq
    rwa [heq] at hm
  · cases h

theorem gmapExpr_ok {g0 : Nat} {gs : List (BitVec 64)} {gmap : List (Nat × Nat × Nat)} {data : Nat → BitVec 64}
    {n : Nat} {ρ : Env} (hd : GData gs gmap data) (ha : GAt g0 gs gmap n ρ) {k : Nat} {e : E}
    (he : gmapExpr g0 gmap k = some e) {ρ' : Env} (hρ : Agree n ρ' ρ) :
    e.ev ρ' .x = data k ∧ e.ev ρ' .w = (data k).setWidth 32 := by
  unfold gmapExpr at he
  rw [Option.map_eq_some_iff] at he
  obtain ⟨⟨m, off⟩, hf, rfl⟩ := he
  have hmem := gmapFind_mem hf
  obtain ⟨h1, h2⟩ := ha k m off hmem
  have hv : ρ' (g0 + m) = .x (gs.getD m 0#64) := (hρ (g0 + m) h1).trans h2
  have hx : ev64 ρ' (plus (.var .x (g0 + m)) (BitVec.ofNat 64 off)) = data k := by
    rw [plus_ev]
    show (ρ' (g0 + m)).at64 + BitVec.ofNat 64 off = data k
    rw [hv]
    exact (hd k m off hmem).symm
  refine ⟨hx, ?_⟩
  rw [plus_var_ev_w, hv]
  exact congrArg (BitVec.setWidth 32) (hd k m off hmem).symm

theorem gpage_base {u : Fn} {ρ : Env} {s0 : State} {st : St} {s : State} {data : Nat → BitVec 64}
    (hcore : Core u ρ s0 st s) {rn : Reg} {k : Nat} {e : E}
    (hreg : getR st.regs rn.toNat = .gpage k e) (hrn : rn ≠ 31#5) (hev : e.ev ρ .x = data k) :
    s.readGprSp rn .x = pageOf (data k) := by
  have hrn' : rn.toNat < 31 := toNat_lt hrn
  have h5 := (hcore.regs rn.toNat hrn').1
  rw [hreg] at h5
  have h6 : gpr s rn.toNat = pageOf (data k) := by rw [h5, hev]
  rw [← h6]
  unfold State.readGprSp gpr
  rw [dite_eq_left hrn', dite_eq_left hrn']
  rfl

theorem runN1_pac {s : State} {w : BitVec 32} {i : Instr} (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w)
    (hd : decode w = some i) (hk : isPac i = true) : runN 1 s = some (advance s) := by
  have h1 := next1_word ha hw hd
  cases i <;> simp only [isPac] at hk <;> try cases hk
  rename_i k
  cases k <;> simp at hk <;> try cases hk
  all_goals simp only [runN, next1, h1, execInstr, Option.bind_some]

theorem gpr_put_rv {u : Fn} {s0 : State} {ρ : Env} {st : St} {m : Mem} {s : State} {rd : Reg} {rv : RV} {x : BitVec 64}
    (hr : Rel u s0 ρ st m s) (hv : ∀ ρ', Agree st.n ρ' ρ → RVok ρ' s0 (bot u s0) rv x) :
    Rel u s0 ρ { st with regs := putR st.regs rd.toNat rv } m (s.writeGpr rd .x x) := by
  refine ⟨fun ρ' hρ => ?_, hr.zone.of_mem (write_mem _ _ _ _)⟩
  have hcore := hr.core ρ' hρ
  refine hcore.of_same ?_ ?_ (hcore.vec.put (write_vregs _ _ _ _) _ _) ((write_sp _ _ _ _).trans hcore.sp) hcore.spLe
    (write_mem _ _ _ _) rfl
  · exact regs_put hcore.regs (fun _ => hv ρ' hρ) (fun k => gpr_write _ _ _ _ _)
  · show FlagsNz _ _ (s.writeGpr _ _ _).nzcv
    rw [write_nzcv]
    exact hcore.fl

theorem adr_exec {s : State} {w : BitVec 32} {rd : Reg} {imm : BitVec 21} :
    execInstr s w (.adr rd imm) = .next (advance (s.writeGpr rd .x (s.pc + imm.signExtend 64))) := rfl

theorem ldrLit_exec {s : State} {w : BitVec 32} {wd : Width} {rt : Reg} {imm : BitVec 19} {v : BitVec 64}
    (hm : readMem s (match wd with | .w => MemWidth.w | .x => MemWidth.x) (s.pc + (imm.signExtend 64 <<< 2)) = some v) :
    execInstr s w (.ldrLit wd rt imm) = .next (advance (s.writeGpr rt wd v)) := by
  cases wd <;> simp only [execInstr] at * <;> rw [hm]

theorem ldrswLit_exec {s : State} {w : BitVec 32} {rt : Reg} {imm : BitVec 19} {v : BitVec 64}
    (hm : readMemSigned s .w .x (s.pc + (imm.signExtend 64 <<< 2)) = some v) :
    execInstr s w (.ldrswLit rt imm) = .next (advance (s.writeGpr rt .x v)) := by
  simp only [execInstr]
  rw [hm]

end A64Run

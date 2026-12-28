import A64Run.MemI

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

theorem mw_bytes (w : Width) : (mwOf w).bytes = bytesOf w := by cases w <;> rfl

theorem mw_width (w : Width) : (mwOf w).toWidth = w := by cases w <;> rfl

theorem bytes_pos (w : Width) : 0 < bytesOf w ∧ bytesOf w ≤ 8 := by cases w <;> decide

def Frame (u : Fn) (s0 : State) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i, i < n → InStack s0.sp u.sig.depth (a + BitVec.ofNat 64 i)

theorem frame_at {u : Fn} {s0 : State} (hw : World u s0) {o n : Nat} (h : o + n ≤ u.sig.depth) :
    Frame u s0 (bot u s0 + BitVec.ofNat 64 o) n := by
  intro i hi
  rw [add_off]
  exact inStack hw (by omega)

theorem frame_mapped {u : Fn} {ρ : Env} {s0 : State} {st : St} {s : State} (hw : World u s0) (h : Core u ρ s0 st s)
    {a : BitVec 64} {n : Nat} (hf : Frame u s0 a n) : checkMapped s a n = true :=
  mapped_ok s a n fun i hi => h.mapped _ (hw.stack _ (hf i hi))

theorem wr_out {m : Mem} {a : BitVec 64} {n : Nat} {v x : BitVec 64} (h : ∀ i, i < n → x ≠ a + BitVec.ofNat 64 i) :
    wr m a n v x = m x := by
  unfold wr
  rw [ite_eq_right]
  intro hlt
  exact h _ hlt (add_of_sub x a)

theorem at_ne {u : Fn} {s0 : State} {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) (h : i ≠ j) :
    bot u s0 + BitVec.ofNat 64 i ≠ bot u s0 + BitVec.ofNat 64 j := by
  intro c
  have h1 := depth_wrap (u := u) (s0 := s0) hi
  rw [c, depth_wrap hj] at h1
  exact h h1.symm

theorem apart_spec {a n b m i j : Nat} (h : apart a n b m = true) (hi : i < n) (hj : j < m) : a + i ≠ b + j := by
  unfold apart at h
  rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  omega

structure SameRest (s s' : State) : Prop where
  gpr : ∀ r, gpr s' r = gpr s r
  nzcv : s'.nzcv = s.nzcv
  vregs : s'.vregs = s.vregs
  sp : s'.sp = s.sp

theorem core_write {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st : St} {s s' : State} (h : Core u ρ s0 st s)
    (hs : SameRest s s') {o n : Nat} {x : BitVec 64} (ho : o + n ≤ u.sig.depth)
    (hm : s'.mem = wr s.mem (bot u s0 + BitVec.ofNat 64 o) n x) (cells : List Cell)
    (hc : ∀ c, c ∈ cells → CellOk u ρ s0 s' c) : Core u ρ s0 { st with cells := cells } s' where
  regs := fun r hr => by rw [hs.gpr]; exact h.regs r hr
  fl := fun c g hk => by rw [hs.nzcv]; exact h.fl c g hk
  vec := h.vec.keep hs.vregs fun _ => ⟨rfl, id, fun _ => id⟩
  sp := by rw [hs.sp]; exact h.sp
  spLe := h.spLe
  cells := hc
  out := by
    intro a ha
    rw [hm, wr_out, h.out a ha]
    rintro i hi rfl
    exact ha (frame_at hw ho i hi)
  mapped := fun a ha => by rw [hm]; exact isSome_wr _ _ _ _ _ (h.mapped a ha)

theorem cell_keep {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {s s' : State} {c : Cell} (hc : CellOk u ρ s0 s c)
    {o n : Nat} {x : BitVec 64} (ho : o + n ≤ u.sig.depth) (hm : s'.mem = wr s.mem (bot u s0 + BitVec.ofNat 64 o) n x)
    (ha : ∀ i j, i < n → j < bytesOf c.wd → o + i ≠ c.off + j) : CellOk u ρ s0 s' c := by
  obtain ⟨⟨v, h1, h2⟩, h3, h4⟩ := hc
  refine ⟨⟨v, h1, fun j hj => ?_⟩, h3, h4⟩
  have hd := hw.depthLt
  rw [hm, wr_out, h2 j hj]
  intro i hi
  rw [add_off]
  exact at_ne (by omega) (by omega) (fun e => ha i j hi hj e.symm)

theorem rvOf_ok {ρ : Env} {s0 : State} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s) (r : Reg)
    (w : Width) : RVok ρ s0 bt (rvOf st r w) (s.readGpr r w) := by
  have hx : s.readGpr r .x = gpr s r.toNat := readGpr_eq s r .x
  have hlo : (s.readGpr r .w).setWidth 32 = (gpr s r.toNat).setWidth 32 := by
    rw [readGpr_eq]
    exact of64_zx .w _
  unfold rvOf
  split
  · rename_i h31
    subst h31
    cases w
    · rfl
    · exact ⟨rfl, rfl⟩
  · rename_i h31
    have hv := (hr r.toNat (toNat_lt h31)).1
    cases hg : getR st.regs r.toNat with
    | full e =>
      rw [hg] at hv
      cases w
      · exact hlo.trans hv.2
      · show s.readGpr r .x = _ ∧ _
        rw [hx]
        exact hv
    | low e =>
      rw [hg] at hv
      cases w
      · exact hlo.trans hv
      · trivial
    | init k =>
      rw [hg] at hv
      cases w
      · trivial
      · exact hx.trans hv
    | frame k =>
      rw [hg] at hv
      cases w
      · trivial
      · exact hx.trans hv
    | ptr k p e =>
      rw [hg] at hv
      cases w
      · trivial
      · exact hx.trans hv
    | page i => cases w <;> trivial
    | roPage _ _ _ => cases w <;> trivial
    | ro _ _ => cases w <;> trivial
    | gpage _ _ => cases w <;> trivial
    | junk => cases w <;> trivial

theorem rvE_ok {ρ : Env} {s0 : State} {bt : BitVec 64} {w : Width} {rv : RV} {e : E} {x : BitVec 64}
    (h : rvE w rv = some e) (hv : RVok ρ s0 bt rv x) : of64 w x = e.ev ρ w := by
  cases rv with
  | full e' =>
    cases h
    cases w
    · exact hv.2
    · exact hv.1
  | low e' =>
    cases w
    · cases h; exact hv
    · cases h
  | _ => cases h

theorem byteOf_zx (w : Width) (x : BitVec 64) (i : Nat) (h : i < bytesOf w) : byteOf (zx w (of64 w x)) i = byteOf x i := by
  cases w
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have h : i < 4 := h
    rw [getLsbD_byteOf _ _ _ hj, getLsbD_byteOf _ _ _ hj]
    show ((x.setWidth 32).setWidth 64).getLsbD _ = _
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, decide_eq_true (by omega : 8 * i + j < 64),
      decide_eq_true (by omega : 8 * i + j < 32), Bool.true_and, Bool.true_and]
  · rfl

theorem zoneOff {u : Fn} {s0 : State} {o : Nat} (h : u.lo ≤ o) :
    bot u s0 + BitVec.ofNat 64 u.lo + BitVec.ofNat 64 (o - u.lo) = bot u s0 + BitVec.ofNat 64 o := by
  rw [add_off, show u.lo + (o - u.lo) = o by omega]

theorem dynOff (ρ : Env) (b lo : Nat) (i : E) (h : lo ≤ b) (d : BitVec 64) :
    d + BitVec.ofNat 64 lo + ev64 ρ (E.trim (.bin .add (.lit (b - lo)) i)) =
      d + BitVec.ofNat 64 b + ev64 ρ i := by
  have h1 : ev64 ρ (E.trim (.bin .add (.lit (b - lo)) i)) = BitVec.ofNat 64 (b - lo) + ev64 ρ i := trim_ev ρ _ .x
  rw [h1]
  rw [← BitVec.add_assoc, add_off, show lo + (b - lo) = b by omega]

theorem zone_write {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st : St} {m m' : Mem} {s s' : State} {w : Width}
    {off v : BitVec 64} {x : BitVec w.bits} (hr : Rel u s0 ρ st m s) (hs : SameRest s s')
    (hst : stW u.size m off w x = some m') (hx : of64 w v = x)
    (hm : s'.mem = wr s.mem (bot u s0 + BitVec.ofNat 64 u.lo + off) (bytesOf w) v) :
    Rel u s0 ρ st m' s' ∧ Frame u s0 (bot u s0 + BitVec.ofNat 64 u.lo + off) (bytesOf w) := by
  obtain ⟨h1, h2⟩ := st_wr w u.size m m' off x hst
  have hz := hw.zoneLe
  have hd := hw.depthLt
  have hb := bytes_pos w
  have hoff : off = BitVec.ofNat 64 off.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have heff : bot u s0 + BitVec.ofNat 64 u.lo + off = bot u s0 + BitVec.ofNat 64 (u.lo + off.toNat) := by
    rw [hoff, add_off, ← hoff]
  have hle : u.lo + off.toNat + bytesOf w ≤ u.sig.depth := by omega
  refine ⟨⟨fun ρ' hρ => ?_, ?_⟩, by rw [heff]; exact frame_at hw hle⟩
  · have hcore := hr.core ρ' hρ
    rw [heff] at hm
    refine core_write hw hcore hs hle hm st.cells fun c hc => ?_
    have hck := hcore.cells c hc
    refine cell_keep hw hck hle hm fun i j hi hj e => ?_
    exact apart_spec hck.2.2 hj (show off.toNat + i < u.size by omega) (by omega)
  · intro o b ho
    rw [h2] at ho
    unfold wr at ho
    split at ho
    · rename_i hlt
      have ho' := add_of_sub o off
      generalize (o - off).toNat = d at hlt ho ho'
      cases ho
      subst ho'
      refine ⟨?_, ?_⟩
      · rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      · rw [hm, ← BitVec.add_assoc]
        unfold wr
        rw [sub_self_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left hlt, ← hx, byteOf_zx w v d hlt]
    · rename_i hlt
      obtain ⟨h3, h4⟩ := hr.zone o b ho
      refine ⟨h3, ?_⟩
      rw [hm, ← h4]
      unfold wr
      rw [ite_eq_right]
      rw [show bot u s0 + BitVec.ofNat 64 u.lo + o - (bot u s0 + BitVec.ofNat 64 u.lo + off) = o - off by
        rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg o off]
        generalize bot u s0 + BitVec.ofNat 64 u.lo = q
        rw [BitVec.sub_eq_add_neg, BitVec.add_comm q o, BitVec.add_assoc, ← BitVec.add_assoc q, ← BitVec.sub_eq_add_neg q q,
          BitVec.sub_self, BitVec.zero_add]]
      exact hlt

theorem same_writeMem (s : State) (mw : MemWidth) (a v : BitVec 64) : SameRest s (writeMem s mw a v) := by
  obtain ⟨_, h2, h3, h4⟩ := writeMem_rest s mw a v
  refine ⟨h4, h3, ?_, h2⟩
  cases mw <;> simp [writeMem, State.writeU8, State.writeU16, State.writeU32, State.writeU64, State.writeByte]

theorem writeMem_eq (s : State) (w : Width) (a v : BitVec 64) :
    (writeMem s (mwOf w) a v).mem = wr s.mem a (bytesOf w) v := by
  rw [writeMem_wr s (mwOf w) (by cases w <;> simp [mwOf]), mw_bytes]

theorem putCell_ok {u : Fn} {s0 : State} (hw : World u s0) {ρ : Env} {st : St} {m : Mem} {s : State} {w : Width}
    {a : Where} {rv : RV} {k : St → Res} {bad : Stop} {p : Prog} {x eff : BitVec 64}
    (h : putCell u.zone st w a rv k bad = .ok p) (hr : Rel u s0 ρ st m s)
    (hv : ∀ ρ', Agree st.n ρ' ρ → RVok ρ' s0 (bot u s0) rv x)
    (heff : ∀ ρ', Agree st.n ρ' ρ → eff = whereA u s0 ρ' a) :
    (∃ st' p' m', k st' = .ok p' ∧ Rel u s0 ρ st' m' (writeMem s (mwOf w) eff x) ∧ Frame u s0 eff (bytesOf w) ∧
      st'.n = st.n ∧ ∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = p'.run C F st'.n ρ m') ∨
    ((∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = none) ∧ u.size ≠ 0) := by
  have hrr := Agree.refl st.n ρ
  have hmem := writeMem_eq s w eff x
  have hsame := same_writeMem s (mwOf w) eff x
  have store (off : E) (e : E) (hoff : eff = bot u s0 + BitVec.ofNat 64 u.lo + ev64 ρ off)
      (he : rvE w rv = some e) (hz : u.size ≠ 0) (h : (k st).map (.store w u.size off e) = .ok p) : 
      (∃ st' p' m', k st' = .ok p' ∧ Rel u s0 ρ st' m' (writeMem s (mwOf w) eff x) ∧ Frame u s0 eff (bytesOf w) ∧
        st'.n = st.n ∧ ∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = p'.run C F st'.n ρ m') ∨
      ((∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = none) ∧ u.size ≠ 0) := by
    obtain ⟨q, hq, rfl⟩ := map_ok h
    cases hs : stW u.size m (off.ev ρ .x) w (e.ev ρ w) with
    | none =>
      right
      refine ⟨fun C F => ?_, hz⟩
      simp only [Prog.run, hs, Option.bind_none]
    | some m' =>
      left
      have hmem := hmem.trans (congrArg (fun a => wr s.mem a (bytesOf w) x) hoff)
      obtain ⟨h1, h2⟩ := zone_write hw hr hsame hs (rvE_ok he (hv ρ hrr)) hmem
      refine ⟨st, q, m', hq, h1, by rw [hoff]; exact h2, rfl, fun C F => ?_⟩
      simp only [Prog.run, hs, Option.bind_some]
  unfold putCell at h
  split at h
  · rename_i o
    have heff' : eff = bot u s0 + BitVec.ofNat 64 o := heff ρ hrr
    split at h
    · rename_i hap
      split at h
      · rename_i hle
        left
        have hle : o + bytesOf w ≤ u.sig.depth := hle
        have hmem := hmem.trans (congrArg (fun a => wr s.mem a (bytesOf w) x) heff')
        refine ⟨_, p, m, h, ⟨fun ρ' hρ => ?_, ?_⟩, by rw [heff']; exact frame_at hw hle, rfl, fun _ _ => rfl⟩
        · have hcore := hr.core ρ' hρ
          refine core_write hw hcore hsame hle hmem _ fun c hc => ?_
          rw [List.mem_cons] at hc
          rcases hc with rfl | hc
          · refine ⟨⟨x, hv ρ' hρ, fun i hi => ?_⟩, hle, hap⟩
            have hi : i < bytesOf w := hi
            have := (bytes_pos w).2
            rw [hmem, ← add_off]
            unfold wr
            rw [sub_self_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left hi]
          · rw [List.mem_filter] at hc
            exact cell_keep hw (hcore.cells c hc.1) hle hmem fun i j hi hj => apart_spec hc.2 hi hj
        · intro o' b ho
          obtain ⟨h1, h2⟩ := hr.zone o' b ho
          refine ⟨h1, ?_⟩
          rw [hmem, wr_out, h2]
          intro i hi e
          have hz := hw.zoneLe
          have hd := hw.depthLt
          have h3 : o' = BitVec.ofNat 64 o'.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
          rw [h3, add_off, add_off] at e
          exact at_ne (by omega) (by omega) (fun e' => apart_spec (show apart o (bytesOf w) u.lo u.size = true from hap) hi h1 e') e.symm
      · cases h
    · split at h
      · rename_i e he
        split at h
        · rename_i hz
          refine store (.lit (o - u.lo)) e ?_ he hz.2 h
          rw [heff']
          exact (zoneOff hz.1).symm
        · cases h
      · cases h
  · rename_i b i
    split at h
    · rename_i e he
      split at h
      · rename_i hz
        refine store (E.trim (.bin .add (.lit (b - u.lo)) i)) e ?_ he hz.2 h
        rw [heff ρ hrr]
        exact (dynOff ρ b u.lo i hz.1 _).symm
      · cases h
    · cases h

theorem cell_read {u : Fn} {ρ : Env} {s0 s : State} {c : Cell} (h : CellOk u ρ s0 s c) :
    ∃ v : BitVec 64, RVok ρ s0 (bot u s0) c.rv v ∧
      readMem s (mwOf c.wd) (bot u s0 + BitVec.ofNat 64 c.off) = some (zx c.wd (of64 c.wd v)) := by
  obtain ⟨⟨v, h1, h2⟩, _, _⟩ := h
  refine ⟨v, h1, ?_⟩
  cases hw : c.wd with
  | w =>
    have := read32 s (bot u s0 + BitVec.ofNat 64 c.off) v fun i hi => by
      rw [add_off]
      exact h2 i (by rw [hw]; exact hi)
    show (s.readU32 _).map _ = _
    rw [this]
    rfl
  | x =>
    exact read64 s (bot u s0 + BitVec.ofNat 64 c.off) v fun i hi => by
      rw [add_off]
      exact h2 i (by rw [hw]; exact hi)

theorem zone_read {u : Fn} {s0 : State} {m : Mem} {s : State} (h : ZoneOk u s0 m s) {w : Width} {off : BitVec 64}
    {v : BitVec w.bits} (hl : ldW m off w = some v) :
    readMem s (mwOf w) (bot u s0 + BitVec.ofNat 64 u.lo + off) = some (zx w v) := by
  cases w
  · have := ld32_shift m s _ off v hl fun x b hx => (h x b hx).2
    show (s.readU32 _).map _ = _
    rw [this]
    rfl
  · exact ld64_shift m s _ off v hl fun x b hx => (h x b hx).2

theorem findCell_mem {o : Nat} {w : Width} {cs : List Cell} {v : RV} (h : findCell o w cs = some v) :
    ⟨o, w, v⟩ ∈ cs := by
  induction cs with
  | nil => cases h
  | cons c t ih =>
    unfold findCell at h
    split at h
    · rename_i hc
      cases h
      obtain ⟨rfl, rfl⟩ := hc
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem partCell_mem {o : Nat} {cs : List Cell} {e : E} (h : partCell o cs = some e) :
    ∃ w, ⟨o, w, .full e⟩ ∈ cs ∨ ⟨o, w, .low e⟩ ∈ cs := by
  have key : ∀ v, (findCell o .x cs).or (findCell o .w cs) = some v → ∃ w, ⟨o, w, v⟩ ∈ cs := by
    intro v hv
    cases hx : findCell o .x cs with
    | some v' =>
      rw [hx] at hv
      cases hv
      exact ⟨.x, findCell_mem hx⟩
    | none =>
      rw [hx] at hv
      exact ⟨.w, findCell_mem hv⟩
  unfold partCell at h
  split at h
  · rename_i e' he
    cases h
    obtain ⟨w, hw⟩ := key _ he
    exact ⟨w, .inl hw⟩
  · rename_i e' he
    cases h
    obtain ⟨w, hw⟩ := key _ he
    exact ⟨w, .inr hw⟩
  · cases h

theorem part_bytes {u : Fn} {ρ : Env} {s0 : State} {st : St} {s : State} {o : Nat} {e : E} (h : partCell o st.cells = some e)
    (hc : Core u ρ s0 st s) : ∃ v : BitVec 64, v.setWidth 32 = e.ev ρ .w ∧
      ∀ i, i < 4 → s.mem (bot u s0 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = some (byteOf v i) := by
  obtain ⟨w, hw⟩ := partCell_mem h
  have h4 : 4 ≤ bytesOf w := by cases w <;> decide
  rcases hw with hw | hw
  · obtain ⟨⟨v, h1, h2⟩, _, _⟩ := hc.cells _ hw
    refine ⟨v, h1.2, fun i hi => ?_⟩
    rw [add_off]
    exact h2 i (Nat.lt_of_lt_of_le hi h4)
  · obtain ⟨⟨v, h1, h2⟩, _, _⟩ := hc.cells _ hw
    refine ⟨v, h1, fun i hi => ?_⟩
    rw [add_off]
    exact h2 i (Nat.lt_of_lt_of_le hi h4)

theorem part_read {u : Fn} {ρ : Env} {s0 : State} {st : St} {s : State} {o : Nat} {e : E} (h : partCell o st.cells = some e)
    (hc : Core u ρ s0 st s) : readMem s .w (bot u s0 + BitVec.ofNat 64 o) = some (zx .w (e.ev ρ .w)) := by
  obtain ⟨v, h1, h2⟩ := part_bytes h hc
  have := read32 s _ v h2
  show (s.readU32 _).map _ = _
  rw [this, h1]
  rfl

theorem read16 (s : State) (a v : BitVec 64) (h : ∀ i, i < 4 → s.mem (a + BitVec.ofNat 64 i) = some (byteOf v i)) :
    s.readU16 a = some (v.setWidth 16) := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  rw [show a + BitVec.ofNat 64 0 = a by simp] at h0
  unfold State.readU16
  rw [h0]
  simp only [h1, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have big (k j : Nat) (h : 8 ≤ j) : (byteOf v k).getLsbD j = false := BitVec.getLsbD_of_ge _ _ h
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h : i < 8
  · rw [getLsbD_byteOf v 0 i h]
    simp [h]
  · rw [big 0 i (by omega), getLsbD_byteOf v 1 (i - 8) (by omega), show 8 * 1 + (i - 8) = i by omega]
    simp [h, show i - 8 < 16 by omega]

theorem cut_and (v : BitVec 64) (x : BitVec 32) (h : v.setWidth 32 = x) (n : Nat) (hn : n ≤ 32) :
    (v.setWidth n).setWidth 64 = (x &&& BitVec.ofNat 32 (2 ^ n - 1)).setWidth 64 := by
  subst h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and, Nat.testBit_two_pow_sub_one]
  by_cases h1 : i < n
  · simp [h1, show i < 32 by omega]
  · simp [h1]

theorem narrow_read {u : Fn} {ρ : Env} {s0 : State} {st : St} {s : State} {o n : Nat} {e : E} {mw : MemWidth}
    (hm : lowMask mw = some n) (h : partCell o st.cells = some e) (hc : Core u ρ s0 st s) :
    readMem s mw (bot u s0 + BitVec.ofNat 64 o) = some (zx .w ((E.bin .and e (.lit n)).ev ρ .w)) := by
  obtain ⟨v, h1, h2⟩ := part_bytes h hc
  cases mw with
  | b =>
    cases hm
    have h0 := h2 0 (by decide)
    rw [show bot u s0 + BitVec.ofNat 64 o + BitVec.ofNat 64 0 = bot u s0 + BitVec.ofNat 64 o by simp] at h0
    show (s.mem _).map _ = _
    rw [h0]
    exact congrArg some (cut_and v _ h1 8 (by decide))
  | h =>
    cases hm
    show (s.readU16 _).map _ = _
    rw [read16 s _ v h2]
    exact congrArg some (cut_and v _ h1 16 (by decide))
  | w => cases hm
  | x => cases hm

theorem var_ev {ρ : Env} {n : Nat} {w : Width} {x : BitVec w.bits} (h : ρ n = Val.mk w x) :
    zx w x = (E.var w n).ev ρ .x ∧ (zx w x).setWidth 32 = (E.var w n).ev ρ .w := by
  have hv : x = (E.var w n).ev ρ w := by
    cases w <;> simp only [E.ev, h, Val.mk, Val.at32, Val.at64, of32, of64]
  refine atom_ev ?_ x hv
  cases w <;> simp [E.atom]

theorem reg_write {u : Fn} {s0 : State} {ρ : Env} {st : St} {s : State} {rt : Reg} {w : Width} {v : BitVec 64} {rv : RV}
    (h : Core u ρ s0 st s) (hv : RVok ρ s0 (bot u s0) rv (State.maskWidth w v)) (n : Nat) :
    Core u ρ s0 { st with n := n, regs := putR st.regs rt.toNat rv } (s.writeGpr rt w v) := by
  refine h.of_same ?_ ?_ (h.vec.put (write_vregs _ _ _ _) _ _) ?_ h.spLe (write_mem _ _ _ _) rfl
  · exact regs_put h.regs (fun _ => hv) (fun k => gpr_write s rt w v k)
  · intro c g hk
    rw [write_nzcv]
    exact h.fl c g hk
  · rw [write_sp]
    exact h.sp

theorem getCell_ok {u : Fn} {s0 : State} {ρ : Env} {st : St} {m : Mem} {s : State} {w : Width}
    {a : Where} {rt : Reg} {k : St → Res} {bad : Stop} {p : Prog} {eff : BitVec 64}
    (h : getCell u.zone st w a rt k bad = .ok p) (hr : Rel u s0 ρ st m s)
    (heff : ∀ ρ', Agree st.n ρ' ρ → eff = whereA u s0 ρ' a) :
    (∃ v st' ρ' p', readMem s (mwOf w) eff = some v ∧ k st' = .ok p' ∧ Rel u s0 ρ' st' m (s.writeGpr rt w v) ∧
      ∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = p'.run C F st'.n ρ' m) ∨
    ((∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = none) ∧ u.size ≠ 0) := by
  have hrr := Agree.refl st.n ρ
  have load (off : E) (hoff : eff = bot u s0 + BitVec.ofNat 64 u.lo + ev64 ρ off) (hz : u.size ≠ 0)
      (h : (k (fromZone st w rt)).map (.load w off) = .ok p) :
      (∃ v st' ρ' p', readMem s (mwOf w) eff = some v ∧ k st' = .ok p' ∧ Rel u s0 ρ' st' m (s.writeGpr rt w v) ∧
        ∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = p'.run C F st'.n ρ' m) ∨
      ((∀ {rw : Width} (C : Calls) (F : Blocks rw), p.run C F st.n ρ m = none) ∧ u.size ≠ 0) := by
    obtain ⟨q, hq, rfl⟩ := map_ok h
    cases hs : ldW m (off.ev ρ .x) w with
    | none =>
      right
      refine ⟨fun C F => ?_, hz⟩
      simp only [Prog.run, hs, Option.bind_none]
    | some v =>
      left
      refine ⟨zx w v, _, ρ.set st.n (Val.mk w v), q, ?_, hq, ⟨fun ρ' hρ => ?_, ?_⟩, fun C F => ?_⟩
      · rw [hoff]
        exact zone_read hr.zone hs
      · obtain ⟨h1, h2⟩ := Agree.set hρ
        refine reg_write (hr.core ρ' h1) ?_ _
        rw [mask_zx]
        exact var_ev h2
      · exact hr.zone.of_mem (write_mem _ _ _ _)
      · simp only [Prog.run, hs, Option.bind_some]
        rfl
  unfold getCell at h
  split at h
  · rename_i o
    have heff' : eff = bot u s0 + BitVec.ofNat 64 o := heff ρ hrr
    split at h
    · split at h
      · rename_i v hf
        have hin := findCell_mem hf
        split at h
        · left
          obtain ⟨x, h1, h2⟩ := cell_read ((hr.core ρ hrr).cells _ hin)
          refine ⟨x, _, ρ, p, by rw [heff']; exact h2, h, ⟨fun ρ' hρ => ?_, hr.zone.of_mem (write_mem _ _ _ _)⟩, fun _ _ => rfl⟩
          have hcore := hr.core ρ' hρ
          obtain ⟨x', h1', h2'⟩ := cell_read (hcore.cells _ hin)
          have : x' = x := Option.some.inj (h2'.symm.trans h2)
          subst this
          exact reg_write hcore h1' st.n
        · rename_i e _
          left
          obtain ⟨x, h1, h2⟩ := cell_read ((hr.core ρ hrr).cells _ hin)
          have hval : ∀ ρ', Agree st.n ρ' ρ → of64 .w x = e.ev ρ' .w := by
            intro ρ' hρ
            obtain ⟨x', h1', h2'⟩ := cell_read ((hr.core ρ' hρ).cells _ hin)
            have h3 := congrArg (of64 .w) (Option.some.inj (h2'.symm.trans h2))
            rw [of64_zx, of64_zx] at h3
            rw [← h3]
            exact h1'
          obtain ⟨st', ρ', p', h3, h4, h5⟩ := commit_ok (s' := s.writeGpr rt .w (zx .w (of64 .w x))) h hr fun ρ' hρ =>
            ⟨s.nzcv, wrt_keep s rt .w _ _ _ (by rw [mask_zx, hval ρ' hρ]; rfl), rfl⟩
          exact ⟨_, st', ρ', p', by rw [heff']; exact h2, h3, h4, fun C F => h5 C F m⟩
        · cases h
      · clear load
        cases w with
        | x => cases h
        | w =>
          cases hf : partCell o st.cells with
          | none => rw [hf] at h; cases h
          | some e =>
          rw [hf] at h
          left
          have h2 := part_read hf (hr.core ρ hrr)
          have hval : ∀ ρ', Agree st.n ρ' ρ → e.ev ρ .w = e.ev ρ' .w := by
            intro ρ' hρ
            have h3 := congrArg (of64 .w) (Option.some.inj ((part_read hf (hr.core ρ' hρ)).symm.trans h2))
            rw [of64_zx, of64_zx] at h3
            exact h3.symm
          obtain ⟨st', ρ', p', h3, h4, h5⟩ := commit_ok (s' := s.writeGpr rt .w (zx .w (e.ev ρ .w))) h hr fun ρ' hρ =>
            ⟨s.nzcv, wrt_keep s rt .w _ _ _ (by rw [mask_zx, hval ρ' hρ]; rfl), rfl⟩
          exact ⟨_, st', ρ', p', by rw [heff']; exact h2, h3, h4, fun C F => h5 C F m⟩
    · split at h
      · rename_i hz
        refine load (.lit (o - u.lo)) ?_ hz.2 h
        rw [heff']
        exact (zoneOff hz.1).symm
      · cases h
  · rename_i b i
    split at h
    · rename_i hz
      refine load (E.trim (.bin .add (.lit (b - u.lo)) i)) ?_ hz.2 h
      rw [heff ρ hrr]
      exact (dynOff ρ b u.lo i hz.1 _).symm
    · cases h

end A64Run

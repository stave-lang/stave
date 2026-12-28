import A64Run.OutRule

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

structure Comes (img : Mem) (room : Nat) (s t : State) : Prop where
  pc : t.pc = gpr s 30
  sp : t.sp = s.sp
  regs : ∀ r, r ∈ strangers → gpr t r = gpr s r
  fregs : ∀ r, r ∈ strangers → 64 ≤ r → r < 96 → low64 t (r - 64) = low64 s (r - 64)
  frame : ∀ a, (a - s.sp).toNat < room → t.mem a = s.mem a
  code : ∀ a b, img a = some b → s.mem a = some b → t.mem a = some b
  mapped : ∀ a, (s.mem a).isSome = true → (t.mem a).isSome = true

def Obeys (img : Mem) (entry : BitVec 64) (room : Nat) (s0 : State) : Prop :=
  ∀ i s, runN i s0 = some s → s.pc = entry → ∃ k t, runN k s = some t ∧ Comes img room s t

def Said (a : Answer) (t : State) : Prop := a.r = gpr t 0 ∧ a.d = low64 t 0 ∧ ∀ x b, t.mem x = some b → a.m x = b

def Trace (u : Fn) (base : BitVec 64) : State → List Answer → State → Prop
  | s, [], v => ∃ i, runN i s = some v
  | s, a :: l, v => ∃ i t pc g, runN i s = some t ∧
      ((u.code[pc]? = some (.call g) ∧ t.pc = pcOf base (pc + 1)) ∨ u.code[pc]? = some (.tail g)) ∧
      u.callees[g]? = none ∧ Said a t ∧ Trace u base t l v

def Heard (u : Fn) (base : BitVec 64) (s : State) (l : List Answer) : Prop := ∃ v, Trace u base s l v

theorem Trace.late {u : Fn} {base : BitVec 64} {l : List Answer} {s v w : State} {i : Nat} (hi : runN i s = some v) (h : Trace u base v l w) :
    Trace u base s l w := by
  cases l with
  | nil =>
    obtain ⟨j, hj⟩ := h
    exact ⟨i + j, by rw [runN_of hi]; exact hj⟩
  | cons a l =>
    obtain ⟨j, t, pc, g, hj, h⟩ := h
    exact ⟨i + j, t, pc, g, by rw [runN_of hi]; exact hj, h⟩

theorem Trace.trans {u : Fn} {base : BitVec 64} {l l' : List Answer} : ∀ {s v w : State}, Trace u base s l v → Trace u base v l' w →
    Trace u base s (l ++ l') w := by
  induction l with
  | nil =>
    intro s v w h h'
    obtain ⟨i, hi⟩ := h
    exact h'.late hi
  | cons a l ih =>
    intro s v w h h'
    obtain ⟨j, t, pc, g, hj, h1, h2, h3, h4⟩ := h
    exact ⟨j, t, pc, g, hj, h1, h2, h3, ih h4 h'⟩

theorem Trace.run {u : Fn} {base : BitVec 64} {l : List Answer} {s v w : State} {i : Nat} (h : Trace u base s l v) (hi : runN i v = some w) :
    Trace u base s l w := by
  have := h.trans (l' := []) ⟨i, hi⟩
  rwa [List.append_nil] at this

theorem heard_nil {u : Fn} {base : BitVec 64} {s : State} : Heard u base s [] := ⟨s, 0, rfl⟩

theorem one_step {u : Fn} {base : BitVec 64} {s t : State} (h : runN 1 s = some t) :
    (∃ i, 1 ≤ i ∧ runN i s = some t) ∧ Trace u base s [] t := ⟨⟨1, Nat.le_refl _, h⟩, 1, h⟩

theorem ask_ok {img : Mem} {u : Fn} {s0 : State} {mj M : Mem} (hw : World u (onMem s0 mj)) (hl : Lent img s0.sp u.sig.depth M mj)
    {ρ : Env} {st st' : St} {m : Mem} {s s1 t : State} {room : Nat} (hr : Rel u (onMem s0 mj) ρ st m s) (hp : noPage st = true)
    (ha : askSt u.zone room st = some st') (hmem : s1.mem = s.mem) (hsp : s1.sp = s.sp) (hreg : ∀ r, r ≠ 30 → gpr s1 r = gpr s r)
    (hlow : ∀ r, low64 s1 r = low64 s r) (hc : Comes img room s1 t) :
    ∃ (a : Answer) (mj' : Mem), Said a t ∧ st'.n = st.n + 1 ∧ Rel u (onMem s0 mj') (ρ.set st.n (.x a.r)) st' m t ∧
      Lent img s0.sp u.sig.depth (a.on M) mj' ∧ Same true M mj (a.on M) mj' := by
  unfold askSt at ha
  split at ha
  · rename_i hcond
    obtain ⟨_, hroom, hzone, _⟩ := hcond
    have hroom : u.sig.depth ≤ st.sp + room := hroom
    have hzone : u.size = 0 ∨ st.sp ≤ u.lo := hzone
    cases ha
    have hdl := hw.depthLt
    have hcore := hr.core ρ (Agree.refl _ _)
    have hspe : s1.sp = bot u (onMem s0 mj) + BitVec.ofNat 64 st.sp := by rw [hsp]; exact hcore.sp
    have hhigh (i : Nat) (h1 : st.sp ≤ i) (h2 : i < u.sig.depth) :
        t.mem (bot u (onMem s0 mj) + BitVec.ofNat 64 i) = s.mem (bot u (onMem s0 mj) + BitVec.ofNat 64 i) := by
      rw [hc.frame, hmem]
      rw [hspe, show i = st.sp + (i - st.sp) by omega, ← add_off, sub_self_add, BitVec.toNat_ofNat]
      omega
    have hout (x : BitVec 64) (b : BitVec 8) (hx : M x = some b) : s1.mem x = some b := by
      rw [hmem]; exact lent_reads hl hr x b hx
    have hz : ∀ x : BitVec 64, (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth ↔ InStack s0.sp u.sig.depth x := fun _ => Iff.rfl
    refine ⟨⟨gpr t 0, low64 t 0, fun x => (t.mem x).getD 0⟩, fun x => if (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x,
      ⟨rfl, rfl, fun x b h => by show (t.mem x).getD 0 = b; rw [h]; rfl⟩, rfl, ⟨fun ρ' hρ => ?_, fun o b ho => ?_⟩, ⟨fun x b hb => ?_, fun x b hb => ?_, fun x hx => ?_⟩,
      ⟨fun x => ?_, fun h => (by cases h), fun x hx => ?_⟩⟩
    · obtain ⟨hag, hn⟩ := Agree.set hρ
      have hc' := hr.core ρ' hag
      refine ⟨fun r' hr' => ⟨?_, fun hh => ?_, fun b hh => (havoc_cap (getR_cap (havoc strangers st.regs) 0 (resRV st.n .x) r' b (by decide) hh).1).elim⟩, fun _ _ hx => (by cases hx),
        fun r' => ⟨?_, fun hh => ?_, fun b hh => (havoc_cap (getR_cap (havoc strangers st.regs) 0 (resRV st.n .x) (vkey r') b (by decide) hh).1).elim⟩, ?_, hc'.spLe, fun d hd => ?_, fun a ha => ?_, fun a ha => ?_⟩
      · show RVok _ _ _ (getR (putR (havoc strangers st.regs) 0 (resRV st.n .x)) r') _
        rw [getR_put _ _ _ _ (by omega)]
        by_cases h0 : r' = 0
        · subst h0
          rw [ite_eq_left ⟨rfl, by decide⟩]
          exact res_ok (w := .x) (r := gpr t 0) rfl hn
        · rw [ite_eq_right (fun c => h0 c.1)]
          unfold havoc
          rw [getR_map _ _ _ _ (List.mem_append_left _ (List.mem_range.2 hr')), ite_eq_left (by omega)]
          split
          · rename_i hkeep
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at hkeep
            rw [hc.regs r' hkeep.2, hreg r' hkeep.1]
            exact rv_on (getR_plain hp r') (hc'.regs r' hr').1
          · trivial
      · obtain ⟨h9, h10, h11⟩ := havoc_held (getR_held (havoc strangers st.regs) 0 (resRV st.n .x) r' (by decide) hh).1
        rw [hc.regs r' h10, hreg r' h11]
        exact (hc'.regs r' hr').2.1 h9
      · show VOk _ _ (getR (putR (havoc strangers st.regs) 0 (resRV st.n .x)) (vkey r')) _
        rw [getR_put _ _ _ _ (by unfold vkey; omega), ite_eq_right (by unfold vkey; omega)]
        unfold havoc
        have h64 : 64 ≤ vkey r' ∧ vkey r' < 96 := by unfold vkey; omega
        have hm : vkey r' ∈ List.range 31 ++ (List.range 32).map (64 + ·) :=
          List.mem_append_right _ (List.mem_map.2 ⟨r'.toNat, List.mem_range.2 (by omega), rfl⟩)
        rw [getR_map _ _ _ _ hm, ite_eq_right (by omega)]
        split
        · rename_i hkeep
          rw [List.contains_iff_mem] at hkeep
          have h7 := hc.fregs _ hkeep h64.1 h64.2
          rw [hlow, low64_key, low64_key] at h7
          exact v_on (lowOf_ok h7 (hc'.vec r').1)
        · trivial
      · obtain ⟨h9, h10, _⟩ := havoc_held (getR_held (havoc strangers st.regs) 0 (resRV st.n .x) (vkey r') (by decide) hh).1
        have h7 := hc.fregs _ h10 (by unfold vkey; omega) (by unfold vkey; omega)
        rw [hlow, low64_key, low64_key] at h7
        exact h7.trans ((hc'.vec r').2.1 h9)
      · rw [hc.sp]; exact hspe
      · have hd : d ∈ st.cells.filter fun c => decide (st.sp ≤ c.off) := hd
        rw [List.mem_filter, decide_eq_true_eq] at hd
        obtain ⟨⟨x, h4, h5⟩, h6, h7⟩ := hc'.cells d hd.1
        refine ⟨⟨x, rv_on (cell_plain hp hd.1) h4, fun i hi => ?_⟩, h6, h7⟩
        have := hhigh (d.off + i) (by omega) (by omega)
        exact this.trans (h5 i hi)
      · exact (ite_eq_right (fun h => ha h)).symm
      · by_cases hi : (a - bottom s0.sp u.sig.depth).toNat < u.sig.depth
        · have ha : ((if (a - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj a else t.mem a)).isSome = true := ha
          rw [ite_eq_left hi] at ha
          exact hc.mapped a (by rw [hmem]; exact hcore.mapped a ha)
        · have ha : ((if (a - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj a else t.mem a)).isSome = true := ha
          rwa [ite_eq_right hi] at ha
    · obtain ⟨h4, h5⟩ := hr.zone o b ho
      refine ⟨h4, ?_⟩
      have h6 : o = BitVec.ofNat 64 o.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have h7 : bot u (onMem s0 mj) + BitVec.ofNat 64 u.lo + o = bot u (onMem s0 mj) + BitVec.ofNat 64 (u.lo + o.toNat) := by
        rw [← add_off, ← h6]
      have h8 := hw.zoneLe
      rw [← h5]
      show t.mem (bot u (onMem s0 mj) + BitVec.ofNat 64 u.lo + o) = _
      rw [h7]
      exact hhigh _ (by omega) (by omega)
    · unfold Answer.on at hb
      rw [Option.map_eq_some_iff] at hb
      obtain ⟨y, h1, rfl⟩ := hb
      have h2 := (hl.off x (by rw [h1]; rfl)).1
      have h3 := hc.mapped x (by rw [hout x y h1]; rfl)
      obtain ⟨z, h4⟩ := Option.isSome_iff_exists.1 h3
      show (if (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x) = _
      have h5 : ¬ (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth := h2
      rw [ite_eq_right h5, h4]
      show some z = some ((t.mem x).getD 0)
      rw [h4]
      rfl
    · show (if (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x) = _
      have h1 := hl.code x b hb
      split
      · exact h1
      · rename_i h2
        refine hc.code x b hb ?_
        rw [hmem, hcore.out x (fun h => h2 h)]
        exact h1
    · refine hl.off x ?_
      unfold Answer.on at hx
      rwa [Option.isSome_map] at hx
    · unfold Answer.on
      rw [Option.isSome_map]
    · show (if (x - bottom s0.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x).isSome = true
      split
      · exact hx
      · rename_i h2
        refine hc.mapped x ?_
        rw [hmem, hcore.out x (fun h => h2 h)]
        exact hx
  · cases ha

structure Host (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (u : Fn) (C : Calls) (room : Nat) (free : Bool) (sS : State) : Prop where
  su : Setup img base callee u C sS
  asks : ∀ g, (.call g ∈ u.code ∨ .tail g ∈ u.code) → u.callees[g]? = none → free = true ∧ Obeys img (callee g) room sS
  few : u.callees.length ≤ outBase
  loose : u.sig.exact = false

theorem move_mono {s : Move} {q q' : Now} (h : s.run q = .ok q') : q.n ≤ q'.n ∧ Agree q.n q'.ρ q.ρ := by
  cases s with
  | bind w r =>
    simp only [Move.run, Except.ok.injEq] at h; subst h
    exact ⟨Nat.le_succ _, (Agree.set (Agree.refl _ _)).1⟩
  | load pc l a =>
    simp only [Move.run] at h
    split at h
    · simp only [Except.ok.injEq] at h; subst h
      exact ⟨Nat.le_succ _, (Agree.set (Agree.refl _ _)).1⟩
    · cases h
  | store pc mw a w v =>
    simp only [Move.run] at h
    split at h
    · simp only [Except.ok.injEq] at h; subst h
      exact ⟨Nat.le_refl _, Agree.refl _ _⟩
    · cases h
  | ask pc g =>
    simp only [Move.run] at h
    split at h
    · cases h
    · simp only [Except.ok.injEq] at h; subst h
      exact ⟨Nat.le_add_right _ _, ((Agree.set (Agree.refl _ _)).1.le (Nat.le_succ _)).trans (Agree.set (Agree.refl _ _)).1⟩
  | fop w g as =>
    simp only [Move.run, Except.ok.injEq] at h; subst h
    exact ⟨Nat.le_succ _, (Agree.set (Agree.refl _ _)).1⟩

theorem runs_mono {l : List Move} : ∀ {q q' : Now}, runs l q = .ok q' → q.n ≤ q'.n ∧ Agree q.n q'.ρ q.ρ := by
  induction l with
  | nil =>
    intro q q' h
    cases h
    exact ⟨Nat.le_refl _, Agree.refl _ _⟩
  | cons s t ih =>
    intro q q' h
    simp only [runs] at h
    cases hs : s.run q with
    | error e => rw [hs] at h; cases h
    | ok q1 =>
      rw [hs] at h
      obtain ⟨h1, h2⟩ := move_mono hs
      obtain ⟨h3, h4⟩ := ih h
      exact ⟨Nat.le_trans h1 h3, (h4.le h1).trans h2⟩

section

variable {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {u : Fn} {C : Calls} {room : Nat} {free : Bool} {sS : State}

theorem Host.on (h : Host img base callee u C room free sS) {M mj : Mem} (hl : Lent img sS.sp u.sig.depth M mj)
    (hm : ∀ a, InStack sS.sp u.sig.depth a → (mj a).isSome = true) : Setup img base callee u (C.on M) (onMem sS mj) := by
  refine ⟨h.su.placed, h.su.entry, hl.code, h.su.apart, h.su.al, h.su.codeLt, h.su.heads, fun g c hc => ?_,
    ⟨h.su.world.spAl, hm, h.su.world.depthLt, h.su.world.depthAl, h.su.world.zoneLe, h.su.world.exact⟩, h.su.flt⟩
  have h1 := h.su.calls g c hc
  have h2 : g < outBase := by
    have := h.few
    rcases Nat.lt_or_ge g u.callees.length with h3 | h3
    · omega
    · rw [List.getElem?_eq_none h3] at hc; cases hc
  have h3 : (C.on M).p c.sig.ret g = C.p c.sig.ret g := by
    funext as
    show (if g < outBase then _ else _) = _
    rw [ite_eq_left h2]
  rw [h3]
  exact h1

theorem world_on {s0 : State} {mj mj' M M' : Mem} (hw : World u (onMem s0 mj)) (hs : Same free M mj M' mj') : World u (onMem s0 mj') :=
  ⟨hw.spAl, fun x hx => hs.mapped x (hw.stack x hx), hw.depthLt, hw.depthAl, hw.zoneLe, hw.exact⟩

theorem tailAsk_ok {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {u : Fn} {C : Calls} {room : Nat} {free : Bool} {sS : State}
    (hh : Host img base callee u C room free sS) {M mj : Mem} (hl : Lent img sS.sp u.sig.depth M mj)
    (hw : World u (onMem sS mj)) {pc g : Nat} {st : St} {ρ : Env} {m : Mem} {s : State}
    (hcode : u.code[pc]? = some (.tail g)) (hnone : u.callees[g]? = none) (htok : tailAskOk u st = true)
    (hr : Rel u (onMem sS mj) ρ st m s) (hpc : s.pc = pcOf base pc) (hre : ∃ i, runN i sS = some s) :
    ∃ (a : Answer) (mj' : Mem) (i : Nat) (t : State),
      free = true ∧ 1 ≤ i ∧ Said a t ∧ runN i s = some t ∧ Trace u base s [a] t ∧
      Done u (onMem sS mj') t (of64 u.sig.ret (if u.sig.fret then a.d else a.r)) ∧
      Lent img sS.sp u.sig.depth (a.on M) mj' ∧ Same true M mj (a.on M) mj' := by
  have hu := hh.on hl hw.stack
  have hcore := hr.core ρ (Agree.refl _ _)
  have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
  obtain ⟨data, hpl, _⟩ := hu.placed
  obtain ⟨hfree, hob⟩ := hh.asks g (.inr (List.mem_of_getElem? hcode)) hnone
  obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hcode
  have hload := word_loaded g1 (loaded hu hcore)
  rw [← hpc] at hload g3
  have hs := next1_word hal hload g2
  generalize hs1 : s.setPc (callee g) = s1
  have hstep : runN 1 s = some s1 := by
    refine one (hs.trans ?_)
    show StepOut.next (s.setPc (s.pc + (imm.signExtend 64 <<< 2))) = _
    rw [g3, hs1]
  have hmem : s1.mem = s.mem := by rw [← hs1]; rfl
  have hsp : s1.sp = s.sp := by rw [← hs1]; rfl
  have hgpr (r : Nat) : gpr s1 r = gpr s r := by rw [← hs1]; rfl
  have hlow (r : Nat) : low64 s1 r = low64 s r := by rw [← hs1]; rfl
  obtain ⟨i, hi⟩ := hre
  obtain ⟨k, t, hk, hc⟩ := hob (i + 1) s1 (by rw [runN_of hi]; exact hstep) (by rw [← hs1]; rfl)
  simp only [tailAskOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at htok
  obtain ⟨⟨⟨⟨⟨hdep, hsp16⟩, hzone⟩, hr30⟩, hkeep⟩, _⟩ := htok
  have hspe : s1.sp = sS.sp := by
    rw [hsp, hcore.sp, hdep]
    unfold bot bottom
    exact BitVec.sub_add_cancel _ _
  have h30 : gpr s1 30 = gpr sS 30 := by
    rw [hgpr]
    have := (hcore.regs 30 (by decide)).1
    rw [hr30] at this
    exact this.trans (keyReg_lt _ (by decide))
  have hout (x : BitVec 64) (b : BitVec 8) (hx : M x = some b) : s1.mem x = some b := by
    rw [hmem]; exact lent_reads hl hr x b hx
  let a : Answer := ⟨gpr t 0, low64 t 0, fun x => (t.mem x).getD 0⟩
  let mj' : Mem := fun x => if (x - bottom sS.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x
  have hres : ResAt t u.sig.ret (of64 u.sig.ret (if u.sig.fret then a.d else a.r)) u.sig.fret := by
    cases u.sig.ret <;> cases u.sig.fret <;> rfl
  have hpost : Post u.sig.depth u.sig.keep (onMem sS mj') t := by
    refine ⟨hc.pc.trans h30, hc.sp.trans hspe, fun r hrk => ?_, fun r hrk h64 h96 => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨hstr, hrr⟩ := hkeep r hrk
      have hstr : r ∈ strangers := by simpa [List.contains_iff_mem] using hstr
      rw [hc.regs r hstr, hgpr]
      by_cases hlt : r < 31
      · rcases hrr with hrr | hrr
        · have h1 := (hcore.regs r hlt).1
          rw [hrr] at h1
          exact h1.trans (keyReg_lt _ (by omega))
        · exact (hcore.regs r hlt).2.1 hrr
      · rw [gpr_ge _ _ (by omega), gpr_ge _ _ (by omega)]
    · obtain ⟨hstr, hrr⟩ := hkeep r hrk
      have hstr : r ∈ strangers := by simpa [List.contains_iff_mem] using hstr
      rw [hc.fregs r hstr h64 h96, hlow]
      let vr : Reg := BitVec.ofNat 5 (r - 64)
      have hvkey : vkey vr = r := by
        unfold vkey
        show 64 + (BitVec.ofNat 5 (r - 64)).toNat = r
        rw [BitVec.toNat_ofNat]
        omega
      rcases hrr with hrr | hrr
      · have h1 := (hcore.vec vr).1
        rw [hvkey, hrr] at h1
        show (vreg s vr).setWidth 64 = low64 sS (r - 64)
        exact h1
      · have h1 := (hcore.vec vr).2.1 (by rw [hvkey]; exact hrr)
        show (vreg s vr).setWidth 64 = (vreg sS vr).setWidth 64
        exact h1
    · show t.mem x = if (x - bottom sS.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x
      rw [ite_eq_right (show ¬ (x - bottom sS.sp u.sig.depth).toNat < u.sig.depth from fun h => hx h)]
    · show (t.mem x).isSome = true
      have hx : ((if (x - bottom sS.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x)).isSome = true := hx
      by_cases hi : (x - bottom sS.sp u.sig.depth).toNat < u.sig.depth
      · rw [ite_eq_left hi] at hx
        exact hc.mapped x (by rw [hmem]; exact hcore.mapped x hx)
      · rwa [ite_eq_right hi] at hx
  have hl' : Lent img sS.sp u.sig.depth (a.on M) mj' := by
    refine ⟨fun x b hb => ?_, fun x b hb => ?_, fun x hx => ?_⟩
    · unfold Answer.on at hb
      rw [Option.map_eq_some_iff] at hb
      obtain ⟨y, h1, rfl⟩ := hb
      have h2 : ¬ (x - bottom sS.sp u.sig.depth).toNat < u.sig.depth := (hl.off x (by rw [h1]; rfl)).1
      have h3 := hc.mapped x (by rw [hout x y h1]; rfl)
      obtain ⟨z, h4⟩ := Option.isSome_iff_exists.1 h3
      show (if (x - bottom sS.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x) = _
      rw [ite_eq_right h2, h4]
      show some z = some ((t.mem x).getD 0)
      rw [h4]
      rfl
    · show (if (x - bottom sS.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x) = _
      have h1 := hl.code x b hb
      split
      · exact h1
      · rename_i h2
        refine hc.code x b hb ?_
        rw [hmem, hcore.out x (fun h => h2 h)]
        exact h1
    · refine hl.off x ?_
      unfold Answer.on at hx
      rwa [Option.isSome_map] at hx
  have hsame : Same true M mj (a.on M) mj' := by
    refine ⟨fun x => by unfold Answer.on; rw [Option.isSome_map], fun h => (by cases h), fun x hx => ?_⟩
    show (if (x - bottom sS.sp u.sig.depth).toNat < u.sig.depth then mj x else t.mem x).isSome = true
    split
    · exact hx
    · rename_i h2
      refine hc.mapped x ?_
      rw [hmem, hcore.out x (fun h => h2 h)]
      exact hx
  have hsaid : Said a t := ⟨rfl, rfl, fun x b h => by show (t.mem x).getD 0 = b; rw [h]; rfl⟩
  have hrun : runN (1 + k) s = some t := by rw [runN_of hstep]; exact hk
  exact ⟨a, mj', 1 + k, t, hfree, by omega, hsaid, hrun, ⟨1 + k, t, pc, g, hrun, .inr hcode, hnone, hsaid, 0, rfl⟩, ⟨hres, hpost⟩, hl', hsame⟩

theorem step_okG (hh : Host img base callee u C room free sS) {data : Nat → BitVec 64}
    (hpl : Placed img base u.code callee data) {g0 : Nat} {gs : List (BitVec 64)} {gmap : List (Nat × Nat × Nat)}
    (hd : GData gs gmap data) {M mj : Mem} (hl : Lent img sS.sp u.sig.depth M mj)
    (hw : World u (onMem sS mj)) {pc : Nat} {st st' : St} {l : List Move} {ρ : Env} {m : Mem} {s : State}
    (h : stepOutG u room g0 gmap pc st = some (st', l)) (hr : Rel u (onMem sS mj) ρ st m s) (hgat : GAt g0 gs gmap st.n ρ)
    (hpc : s.pc = pcOf base pc) (hre : ∃ i, runN i sS = some s) :
    ∃ as0 : List Answer, (free = false → as0 = []) ∧ ((∃ ρ' M' mj' s', (∀ t, runs l ⟨st.n, ρ, M, as0 ++ t⟩ = .ok ⟨st'.n, ρ', M', t⟩) ∧ ((∃ i, 1 ≤ i ∧ runN i s = some s') ∧ Trace u base s as0 s') ∧
      Rel u (onMem sS mj') ρ' st' m s' ∧ Lent img sS.sp u.sig.depth M' mj' ∧ Same free M mj M' mj' ∧ s'.pc = pcOf base (pc + 1)) ∨
      (Heard u base s as0 ∧ ∀ t, ∃ e, runs l ⟨st.n, ρ, M, as0 ++ t⟩ = .error (.outside e))) := by
  have hu := hh.on hl hw.stack
  have hcore := hr.core ρ (Agree.refl _ _)
  have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
  unfold stepOutG at h
  split at h
  · rename_i hp
    split at h
    · rename_i w hcode
      have hload := word_loaded (show wordAt img (pcOf base pc) = some w from hpl pc _ hcode) (loaded hu hcore)
      rw [← hpc] at hload
      refine ⟨[], fun _ => rfl, ?_⟩
      split at h
      · rename_i i hd'
        split at h
        · rename_i hpac
          cases h
          left
          refine ⟨ρ, M, mj, advance s, fun _ => rfl, one_step (runN1_pac hal hload hd' hpac), hr.pc _, hl, Same.refl _ _ _, ?_⟩
          show s.pc + 4#64 = _
          rw [hpc, pc_next]
        · rcases movesOf_ok hw hl free hr h w with ⟨s', h1, h2, ρ', M', mj', h3, h4, h5, h6⟩ | h1
          · left
            refine ⟨ρ', M', mj', advance s', h3, one_step (one ((next1_word hal hload hd').trans h1)), h4.pc _, h5, h6, ?_⟩
            show s'.pc + 4#64 = _
            rw [h2, hpc, pc_next]
          · exact .inr ⟨heard_nil, h1⟩
      · rename_i hd'
        split at h
        · rename_i d hdm
          rcases movesD_ok hw hl free hr h with ⟨s', h1, h2, ρ', M', mj', h3, h4, h5, h6⟩ | h1
          · left
            refine ⟨ρ', M', mj', advance s', h3, one_step (next1_dm hal hload hd' hdm h1), h4.pc _, h5, h6, ?_⟩
            show s'.pc + 4#64 = _
            rw [h2, hpc, pc_next]
          · exact .inr ⟨heard_nil, h1⟩
        · rename_i hdm
          split at h
          · cases h
          · rename_i hv
            obtain ⟨s', h1, h2, ρ', M', mj', h3, h4, h5, h6⟩ := movesF_ok hl free hr h
            left
            refine ⟨ρ', M', mj', advance s', h3,
              one_step (next1_fp hal hload hd' hdm (Option.not_isSome_iff_eq_none.1 hv) h1), h4.pc _, h5, h6, ?_⟩
            show s'.pc + 4#64 = _
            rw [h2, hpc, pc_next]
    · rename_i g hcode
      split at h
      · rename_i hnone
        rw [Option.map_eq_some_iff] at h
        obtain ⟨st1, h1, h⟩ := h
        cases h
        obtain ⟨hfree, hob⟩ := hh.asks g (.inl (List.mem_of_getElem? hcode)) hnone
        subst hfree
        obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hcode
        have hload := word_loaded g1 (loaded hu hcore)
        rw [← hpc] at hload g3
        have hs := next1_word hal hload g2
        generalize hs1 : (s.writeGpr Reg.lr .x (s.pc + 4#64)).setPc (callee g) = s1
        have hstep : runN 1 s = some s1 := by
          refine one (hs.trans ?_)
          show StepOut.next ((s.writeGpr Reg.lr .x (s.pc + 4#64)).setPc (s.pc + (imm.signExtend 64 <<< 2))) = _
          rw [g3, hs1]
        have g30 : gpr s1 30 = s.pc + 4#64 := by
          rw [← hs1]
          exact gpr_write_self s 30#5 .x _ (by decide)
        have gne (r : Nat) (hr30 : r ≠ 30) : gpr s1 r = gpr s r := by
          rw [← hs1]
          exact gpr_write_ne s 30#5 .x _ r hr30
        have hmem : s1.mem = s.mem := by rw [← hs1]; exact write_mem _ _ _ _
        have hsp : s1.sp = s.sp := by rw [← hs1]; exact write_sp _ _ _ _
        have hlow (r : Nat) : low64 s1 r = low64 s r := by
          have hvr : s1.vregs = s.vregs := by rw [← hs1]; exact write_vregs _ _ _ _
          unfold low64 vreg
          rw [hvr]
        obtain ⟨i, hi⟩ := hre
        obtain ⟨k, t, hk, hc⟩ := hob (i + 1) s1 (by rw [runN_of hi]; exact hstep) (by rw [← hs1]; rfl)
        obtain ⟨a, mj', n0, n1, k1, k2, k3⟩ := ask_ok hw hl hr hp h1 hmem hsp gne hlow hc
        refine ⟨[a], fun h => (by cases h), .inl ⟨_, _, mj', t, fun t => ?_, ⟨⟨1 + k, by omega, by rw [runN_of hstep]; exact hk⟩, 1 + k, t, pc, g, by rw [runN_of hstep]; exact hk, .inl ⟨hcode, by rw [hc.pc, g30, hpc, pc_next]⟩, hnone, n0, 0, rfl⟩, know_ok k1 0#5, k2, k3, ?_⟩⟩
        · have h9 := n0.2.1
          simp only [runs, Move.run, List.singleton_append, n1, gotD, h9]
          rfl
        · rw [hc.pc, g30, hpc, pc_next]
      · cases h
    · rename_i rd k hcode
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨e, he, h⟩ := h
      split at h
      · cases h
      · rename_i hrd
        cases h
        obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hcode
        have hload := word_loaded g1 (loaded hu hcore)
        rw [← hpc] at hload g3
        have hrel := gpr_put_rv (rd := rd) (rv := .gpage k e) (x := pageOf s.pc + (imm.signExtend 64 <<< 12)) hr fun ρ' hρ => by
          show pageOf s.pc + (imm.signExtend 64 <<< 12) = pageOf (e.ev ρ' .x)
          rw [g3, (gmapExpr_ok hd hgat he hρ).1]
        refine ⟨[], fun _ => rfl, .inl ⟨ρ, M, mj, advance (s.writeGpr rd .x (pageOf s.pc + (imm.signExtend 64 <<< 12))),
          fun _ => rfl, one_step (one (next1_word hal hload g2)), hrel.pc _, hl, Same.refl _ _ _, ?_⟩⟩
        show (s.writeGpr _ _ _).pc + 4#64 = _
        rw [write_pc, hpc, pc_next]
    · rename_i rd rn k hcode
      split at h
      · rename_i k' e hreg
        split at h
        · rename_i hcond
          obtain ⟨rfl, he, hrd, hrn⟩ := hcond
          cases h
          obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hcode
          have hload := word_loaded g1 (loaded hu hcore)
          rw [← hpc] at hload
          have hev := (gmapExpr_ok hd hgat he (Agree.refl _ _)).1
          have hbase := gpage_base hcore hreg hrn hev
          have hres : evalAddSub .add .x (s.readGprSp rn .x) (imm.setWidth 64) = (data k', none) := by
            rw [hbase, g3]
            show (pageOf (data k') + (data k' &&& 0xfff#64), none) = (data k', none)
            rw [page_low]
          have hstep : runN 1 s = some (advance (s.writeGpr rd .x (data k'))) := by
            refine one ((next1_word hal hload g2).trans ?_)
            simp only [execInstr, hres, AddSubOp.setsFlags, Bool.false_eq_true, ite_false]
            rw [writeGprSp_eq _ _ _ _ hrd]
          have hrel := gpr_put_rv (rd := rd) (rv := .full e) (x := data k') hr fun ρ' hρ => by
            obtain ⟨hx, hw'⟩ := gmapExpr_ok hd hgat he hρ
            exact ⟨hx.symm, hw'.symm⟩
          refine ⟨[], fun _ => rfl, .inl ⟨ρ, M, mj, advance (s.writeGpr rd .x (data k')),
            fun _ => rfl, one_step hstep, hrel.pc _, hl, Same.refl _ _ _, ?_⟩⟩
          show (s.writeGpr _ _ _).pc + 4#64 = _
          rw [write_pc, hpc, pc_next]
        · cases h
      · cases h
    · rename_i rd k hcode
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨e, he, h⟩ := h
      split at h
      · cases h
      · rename_i hrd
        cases h
        obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hcode
        have hload := word_loaded g1 (loaded hu hcore)
        rw [← hpc] at hload g3
        have hrel := gpr_put_rv (rd := rd) (rv := .full e) (x := data k) hr fun ρ' hρ => by
          obtain ⟨hx, hw'⟩ := gmapExpr_ok hd hgat he hρ
          exact ⟨hx.symm, hw'.symm⟩
        refine ⟨[], fun _ => rfl, .inl ⟨ρ, M, mj, advance (s.writeGpr rd .x (data k)),
          fun _ => rfl, one_step (one ((next1_word hal hload g2).trans (by rw [adr_exec, g3]))), hrel.pc _, hl, Same.refl _ _ _, ?_⟩⟩
        show (s.writeGpr _ _ _).pc + 4#64 = _
        rw [write_pc, hpc, pc_next]
    · rename_i op rt rn k hcode
      split at h
      · rename_i k' e hreg
        split at h
        · rename_i hcond
          obtain ⟨rfl, he, hrn⟩ := hcond
          have hne : (rn == Reg.sp) = false := beq_eq_false_iff_ne.2 hrn
          have hev0 := (gmapExpr_ok hd hgat he (Agree.refl _ _)).1
          have hev : ∀ ρ', Agree st.n ρ' ρ → ev64 ρ' e = ev64 ρ e ∧ wbVal ρ' none = wbVal ρ none :=
            fun ρ' hρ => ⟨(gmapExpr_ok hd hgat he hρ).1.trans hev0.symm, rfl⟩
          have hbase := gpage_base hcore hreg hrn hev0
          cases op with
          | ldr mw sg wd =>
            cases sg with
            | false =>
              dsimp only at h
              split at h
              · rename_i hwd
                have hwd : wd = mw.toWidth := by simpa [beq_iff_eq] using hwd
                subst hwd
                cases h
                obtain ⟨w, imm, g1, g2, g3⟩ := (hpl pc _ hcode).2
                have hload := word_loaded g1 (loaded hu hcore)
                rw [← hpc] at hload
                have haddr : evalAddr s mw (.unsignedOff rn imm) = .ok (ev64 ρ e, none) := by
                  simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, hbase, g3, page_low]; exact congrArg (fun x => Except.ok (x, none)) hev0.symm
                rcases load_one (l := ⟨mw, false, mw.toWidth⟩) (rt := rt) (wb := none) hl free hr pc (fun _ _ e => by cases e) hev with
                  ⟨x, h2, ρ', M', mj', h3, h4, h5, h6⟩ | h2
                · refine ⟨[], fun _ => rfl, .inl ⟨ρ', M', mj', advance (s.writeGpr rt mw.toWidth x), h3,
                    one_step (one ((next1_word hal hload g2).trans (ldr_exec haddr rfl h2 w))), h4.pc _, h5, h6, ?_⟩⟩
                  show (s.writeGpr _ _ _).pc + 4#64 = _
                  rw [write_pc, hpc, pc_next]
                · exact ⟨[], fun _ => rfl, .inr ⟨heard_nil, h2⟩⟩
              · cases h
            | true =>
              cases h
              obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hcode
              have hload := word_loaded g1 (loaded hu hcore)
              rw [← hpc] at hload
              have haddr : evalAddr s mw (.unsignedOff rn imm) = .ok (ev64 ρ e, none) := by
                simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, hbase, g3, page_low]; exact congrArg (fun x => Except.ok (x, none)) hev0.symm
              rcases load_one (l := ⟨mw, true, wd⟩) (rt := rt) (wb := none) hl free hr pc (fun _ _ e => by cases e) hev with
                ⟨x, h2, ρ', M', mj', h3, h4, h5, h6⟩ | h2
              · refine ⟨[], fun _ => rfl, .inl ⟨ρ', M', mj', advance (s.writeGpr rt wd x), h3,
                  one_step (one ((next1_word hal hload g2).trans (ldrs_exec haddr rfl h2 w))), h4.pc _, h5, h6, ?_⟩⟩
                show (s.writeGpr _ _ _).pc + 4#64 = _
                rw [write_pc, hpc, pc_next]
              · exact ⟨[], fun _ => rfl, .inr ⟨heard_nil, h2⟩⟩
          | str mw wd =>
            dsimp only at h
            split at h
            · rename_i hwd
              have hwd : wd = mw.toWidth := by simpa [beq_iff_eq] using hwd
              subst hwd
              simp only [Option.map_eq_some_iff] at h
              obtain ⟨v, hv, h⟩ := h
              cases h
              obtain ⟨w, imm, g1, g2, g3⟩ := (hpl pc _ hcode).2
              have hload := word_loaded g1 (loaded hu hcore)
              rw [← hpc] at hload
              have haddr : evalAddr s mw (.unsignedOff rn imm) = .ok (ev64 ρ e, none) := by
                simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, hbase, g3, page_low]; exact congrArg (fun x => Except.ok (x, none)) hev0.symm
              have hval := store_reg hr hv
              cases hpu : push M mw (ev64 ρ e) (zx mw.toWidth (v.ev ρ mw.toWidth)) with
              | none => exact ⟨[], fun _ => rfl, .inr ⟨heard_nil, fun ans => ⟨pc, by simp only [runs, Move.run, hpu]⟩⟩⟩
              | some M' =>
                have hmap := (push_some hpu).1
                obtain ⟨p1, p2, p3, _⟩ := poke_ok hw hl free hr hp hpu
                refine ⟨[], fun _ => rfl, .inl ⟨ρ, M', _, advance (writeMem s mw (ev64 ρ e) (s.readGpr rt mw.toWidth)),
                  fun ans => by simp only [runs, Move.run, hpu]; rfl,
                  one_step (one ((next1_word hal hload g2).trans (str_exec haddr rfl (checked hl hr hmap) w))),
                  ?_, p2, p3, ?_⟩⟩
                · rw [← hval]; exact p1.pc _
                · show (writeMem _ _ _ _).pc + 4#64 = _
                  rw [writeMem_pc, hpc, pc_next]
            · cases h
          | fldr =>
            cases h
            obtain ⟨w, imm, g1, g2, g3, g4⟩ := hpl pc _ hcode
            have hload := word_loaded g1 (loaded hu hcore)
            rw [← hpc] at hload
            have haddr : evalAddr s .x (.unsignedOff rn imm) = .ok (ev64 ρ e, none) := by
              simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, hbase]
              rw [show imm.setWidth 64 <<< MemWidth.scale .x = data k' &&& 0xfff#64 from g4, page_low]; exact congrArg (fun x => Except.ok (x, none)) hev0.symm
            rcases load_oneD (rt := rt) (wb := none) hl free hr pc (fun _ _ e => by cases e) hev with
              ⟨x, h2, ρ', M', mj', h3, h4, h5, h6⟩ | h2
            · have h2 : readMem s .x (ev64 ρ e) = some x := h2
              refine ⟨[], fun _ => rfl, .inl ⟨ρ', M', mj', advance (putD s rt x), h3,
                one_step (next1_dm hal hload g2 g3 (by simp only [execDM, haddr, h2, Option.map_some]; rfl)), h4.pc _, h5, h6, ?_⟩⟩
              show s.pc + 4#64 = _
              rw [hpc, pc_next]
            · exact ⟨[], fun _ => rfl, .inr ⟨heard_nil, h2⟩⟩
          | fstr =>
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨v, hv, h⟩ := h
            cases h
            obtain ⟨w, imm, g1, g2, g3, g4⟩ := hpl pc _ hcode
            have hload := word_loaded g1 (loaded hu hcore)
            rw [← hpc] at hload
            have haddr : evalAddr s .x (.unsignedOff rn imm) = .ok (ev64 ρ e, none) := by
              simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, hbase]
              rw [show imm.setWidth 64 <<< MemWidth.scale .x = data k' &&& 0xfff#64 from g4, page_low]; exact congrArg (fun x => Except.ok (x, none)) hev0.symm
            have hval := store_d hr hv
            cases hpu : push M .x (ev64 ρ e) (zx .x (v.ev ρ .x)) with
            | none => exact ⟨[], fun _ => rfl, .inr ⟨heard_nil, fun ans => ⟨pc, by simp only [runs, Move.run, hpu]⟩⟩⟩
            | some M' =>
              have hmap := (push_some hpu).1
              obtain ⟨p1, p2, p3, _⟩ := poke_ok hw hl free hr hp hpu
              have hck : checkMapped s (ev64 ρ e) 8 = true := checked hl hr hmap
              refine ⟨[], fun _ => rfl, .inl ⟨ρ, M', _, advance (writeMem s .x (ev64 ρ e) (getD64 s rt)),
                fun ans => by simp only [runs, Move.run, hpu]; rfl,
                one_step (next1_dm hal hload g2 g3 (by simp only [execDM, haddr, hck, ite_true]; rfl)),
                ?_, p2, p3, ?_⟩⟩
              · rw [← hval]; exact p1.pc _
              · show (writeMem _ _ _ _).pc + 4#64 = _
                rw [writeMem_pc, hpc, pc_next]
        · cases h
      · cases h
    · rename_i op rt k hcode
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨e, he, h⟩ := h
      have hev0 := (gmapExpr_ok hd hgat he (Agree.refl _ _)).1
      have hev : ∀ ρ', Agree st.n ρ' ρ → ev64 ρ' e = ev64 ρ e ∧ wbVal ρ' none = wbVal ρ none :=
        fun ρ' hρ => ⟨(gmapExpr_ok hd hgat he hρ).1.trans hev0.symm, rfl⟩
      cases op with
      | ldr mw sg wd =>
        cases mw <;> cases sg <;> cases wd <;> try (cases h; done)
        · cases h
          obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hcode
          have hload := word_loaded g1 (loaded hu hcore)
          rw [← hpc] at hload g3
          rcases load_one (l := ⟨.w, false, .w⟩) (rt := rt) (wb := none) hl free hr pc (fun _ _ e => by cases e) hev with
            ⟨x, h2, ρ', M', mj', h3, h4, h5, h6⟩ | h2
          · have h2 : readMem s .w (s.pc + (imm.signExtend 64 <<< 2)) = some x := by rw [g3, ← hev0]; exact h2
            refine ⟨[], fun _ => rfl, .inl ⟨ρ', M', mj', advance (s.writeGpr rt .w x), h3,
              one_step (one ((next1_word hal hload g2).trans (ldrLit_exec h2))), h4.pc _, h5, h6, ?_⟩⟩
            show (s.writeGpr _ _ _).pc + 4#64 = _
            rw [write_pc, hpc, pc_next]
          · exact ⟨[], fun _ => rfl, .inr ⟨heard_nil, h2⟩⟩
        · cases h
          obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hcode
          have hload := word_loaded g1 (loaded hu hcore)
          rw [← hpc] at hload g3
          rcases load_one (l := ⟨.w, true, .x⟩) (rt := rt) (wb := none) hl free hr pc (fun _ _ e => by cases e) hev with
            ⟨x, h2, ρ', M', mj', h3, h4, h5, h6⟩ | h2
          · have h2 : readMemSigned s .w .x (s.pc + (imm.signExtend 64 <<< 2)) = some x := by rw [g3, ← hev0]; exact h2
            refine ⟨[], fun _ => rfl, .inl ⟨ρ', M', mj', advance (s.writeGpr rt .x x), h3,
              one_step (one ((next1_word hal hload g2).trans (ldrswLit_exec h2))), h4.pc _, h5, h6, ?_⟩⟩
            show (s.writeGpr _ _ _).pc + 4#64 = _
            rw [write_pc, hpc, pc_next]
          · exact ⟨[], fun _ => rfl, .inr ⟨heard_nil, h2⟩⟩
        · cases h
          obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hcode
          have hload := word_loaded g1 (loaded hu hcore)
          rw [← hpc] at hload g3
          rcases load_one (l := ⟨.x, false, .x⟩) (rt := rt) (wb := none) hl free hr pc (fun _ _ e => by cases e) hev with
            ⟨x, h2, ρ', M', mj', h3, h4, h5, h6⟩ | h2
          · have h2 : readMem s .x (s.pc + (imm.signExtend 64 <<< 2)) = some x := by rw [g3, ← hev0]; exact h2
            refine ⟨[], fun _ => rfl, .inl ⟨ρ', M', mj', advance (s.writeGpr rt .x x), h3,
              one_step (one ((next1_word hal hload g2).trans (ldrLit_exec h2))), h4.pc _, h5, h6, ?_⟩⟩
            show (s.writeGpr _ _ _).pc + 4#64 = _
            rw [write_pc, hpc, pc_next]
          · exact ⟨[], fun _ => rfl, .inr ⟨heard_nil, h2⟩⟩
      | _ => cases h
    · cases h
  · cases h

theorem step_ok (hh : Host img base callee u C room free sS) {M mj : Mem} (hl : Lent img sS.sp u.sig.depth M mj)
    (hw : World u (onMem sS mj)) {pc : Nat} {st st' : St} {l : List Move} {ρ : Env} {m : Mem} {s : State}
    (h : stepOut u room pc st = some (st', l)) (hr : Rel u (onMem sS mj) ρ st m s) (hpc : s.pc = pcOf base pc)
    (hre : ∃ i, runN i sS = some s) :
    ∃ as0 : List Answer, (free = false → as0 = []) ∧ ((∃ ρ' M' mj' s', (∀ t, runs l ⟨st.n, ρ, M, as0 ++ t⟩ = .ok ⟨st'.n, ρ', M', t⟩) ∧ ((∃ i, 1 ≤ i ∧ runN i s = some s') ∧ Trace u base s as0 s') ∧
      Rel u (onMem sS mj') ρ' st' m s' ∧ Lent img sS.sp u.sig.depth M' mj' ∧ Same free M mj M' mj' ∧ s'.pc = pcOf base (pc + 1)) ∨
      (Heard u base s as0 ∧ ∀ t, ∃ e, runs l ⟨st.n, ρ, M, as0 ++ t⟩ = .error (.outside e))) := by
  obtain ⟨data, hpl, _⟩ := hh.su.placed
  exact step_okG hh hpl (GData.nil [] data) hl hw h hr (GAt.nil 0 [] st.n ρ) hpc hre

theorem walk_okG (hh : Host img base callee u C room free sS) {data : Nat → BitVec 64}
    (hpl : Placed img base u.code callee data) {g0 : Nat} {gs : List (BitVec 64)} {gmap : List (Nat × Nat × Nat)}
    (hd : GData gs gmap data) (j : Nat) : ∀ {M mj : Mem}, Lent img sS.sp u.sig.depth M mj →
    World u (onMem sS mj) → ∀ {pc : Nat} {st st' : St} {l : List Move} {ρ : Env} {m : Mem} {s : State},
    walkG u room g0 gmap j pc st = some (st', l) → Rel u (onMem sS mj) ρ st m s → GAt g0 gs gmap st.n ρ → s.pc = pcOf base pc → (∃ i, runN i sS = some s) →
    ∃ as0 : List Answer, (free = false → as0 = []) ∧ ((∃ ρ' M' mj' s', (∀ t, runs l ⟨st.n, ρ, M, as0 ++ t⟩ = .ok ⟨st'.n, ρ', M', t⟩) ∧ ((∃ i, j ≤ i ∧ runN i s = some s') ∧ Trace u base s as0 s') ∧
      Rel u (onMem sS mj') ρ' st' m s' ∧ Lent img sS.sp u.sig.depth M' mj' ∧ Same free M mj M' mj' ∧ s'.pc = pcOf base (pc + j)) ∨
      (Heard u base s as0 ∧ ∀ t, ∃ e, runs l ⟨st.n, ρ, M, as0 ++ t⟩ = .error (.outside e))) := by
  induction j with
  | zero =>
    intro M mj hl _ pc st st' l ρ m s h hr _ hpc _
    cases h
    exact ⟨[], fun _ => rfl, .inl ⟨ρ, M, mj, s, fun _ => rfl, ⟨⟨0, Nat.le_refl _, rfl⟩, 0, rfl⟩, hr, hl, Same.refl _ _ _, hpc⟩⟩
  | succ j ih =>
    intro M mj hl hw pc st st' l ρ m s h hr hgat hpc hre
    unfold walkG at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨st1, l1⟩, h1, ⟨st2, l2⟩, h2, h⟩ := h
    cases h
    obtain ⟨as0, h0, h3⟩ := step_okG hh hpl hd hl hw h1 hr hgat hpc hre
    rcases h3 with ⟨ρ1, M1, mj1, s1, g1, ⟨⟨i1, gi, g2⟩, gt⟩, g3, g4, g5, g6⟩ | h3
    · obtain ⟨hle, hag⟩ := runs_mono (g1 [])
      obtain ⟨as1, h0', h4⟩ := ih g4 (world_on hw g5) h2 g3 (hgat.agree hag hle) g6 (by obtain ⟨i, hi⟩ := hre; exact ⟨i + i1, by rw [runN_of hi]; exact g2⟩)
      refine ⟨as0 ++ as1, fun h => by rw [h0 h, h0' h]; rfl, ?_⟩
      rcases h4 with ⟨ρ2, M2, mj2, s2, k1, ⟨⟨i2, ki, k2⟩, kt⟩, k3, k4, k5, k6⟩ | ⟨kt, h4⟩
      · refine .inl ⟨ρ2, M2, mj2, s2, fun t => ?_, ⟨⟨i1 + i2, by omega, by rw [runN_of g2]; exact k2⟩, gt.trans kt⟩, k3, k4, g5.trans k5, ?_⟩
        · rw [runs_append, List.append_assoc, g1]
          exact k1 t
        · rw [k6, show pc + 1 + j = pc + (j + 1) by omega]
      · refine .inr ⟨by obtain ⟨v, kt⟩ := kt; exact ⟨v, gt.trans kt⟩, fun t => ?_⟩
        rw [runs_append, List.append_assoc, g1]
        exact h4 t
    · refine ⟨as0, h0, .inr ⟨h3.1, fun t => ?_⟩⟩
      have h3 := h3.2
      obtain ⟨e, he⟩ := h3 t
      exact ⟨e, by rw [runs_append, he]⟩

theorem walk_ok (hh : Host img base callee u C room free sS) (j : Nat) : ∀ {M mj : Mem}, Lent img sS.sp u.sig.depth M mj →
    World u (onMem sS mj) → ∀ {pc : Nat} {st st' : St} {l : List Move} {ρ : Env} {m : Mem} {s : State},
    walk u room j pc st = some (st', l) → Rel u (onMem sS mj) ρ st m s → s.pc = pcOf base pc → (∃ i, runN i sS = some s) →
    ∃ as0 : List Answer, (free = false → as0 = []) ∧ ((∃ ρ' M' mj' s', (∀ t, runs l ⟨st.n, ρ, M, as0 ++ t⟩ = .ok ⟨st'.n, ρ', M', t⟩) ∧ ((∃ i, j ≤ i ∧ runN i s = some s') ∧ Trace u base s as0 s') ∧
      Rel u (onMem sS mj') ρ' st' m s' ∧ Lent img sS.sp u.sig.depth M' mj' ∧ Same free M mj M' mj' ∧ s'.pc = pcOf base (pc + j)) ∨
      (Heard u base s as0 ∧ ∀ t, ∃ e, runs l ⟨st.n, ρ, M, as0 ++ t⟩ = .error (.outside e))) := by
  obtain ⟨data, hpl, _⟩ := hh.su.placed
  intro M mj hl hw pc st st' l ρ m s h hr hpc hre
  exact walk_okG hh hpl (GData.nil [] data) j hl hw h hr (GAt.nil 0 [] st.n ρ) hpc hre

end

theorem pull_no (l : Pull) : pullOf l.wd (l.no - outBase) = l := by
  obtain ⟨mw, sg, wd⟩ := l
  unfold Pull.no
  rw [Nat.add_sub_cancel_left]
  cases mw <;> cases sg <;> rfl

theorem on_pull (C : Calls) (M : Mem) (l : Pull) (a b : BitVec 64) : (C.on M).p l.wd l.no [.x a, .x b] = l.get M a := by
  show (if l.no < outBase then _ else _) = _
  rw [ite_eq_right (by unfold Pull.no; omega), pull_no]
  rfl

section

variable {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {u : Fn} {C : Calls} {s0 : State} {M mj : Mem}

theorem pull_ok (hl : Lent img s0.sp u.sig.depth M mj) {pc : Nat} {l : Pull} {a : E} {rt : Reg} {g : St → Res} {st : St} {p : Prog}
    {ρ : Env} {m : Mem} {s : State} (h : pull pc l a rt g st = .ok p) (hr : Rel u (onMem s0 mj) ρ st m s) :
    (∃ x q ρ', l.raw s (ev64 ρ a) = some x ∧ g (got st rt l.wd) = .ok q ∧ Rel u (onMem s0 mj) ρ' (got st rt l.wd) m (s.writeGpr rt l.wd x) ∧
      Agree st.n ρ' ρ ∧ ∀ F : Blocks u.sig.ret, p.run (C.on M) F st.n ρ m = q.run (C.on M) F (st.n + 1) ρ' m) ∨
    ∀ F : Blocks u.sig.ret, p.run (C.on M) F st.n ρ m = none := by
  unfold pull at h
  obtain ⟨q, hq, rfl⟩ := map_ok h
  have hrun (F : Blocks u.sig.ret) : (Prog.callP l.wd l.no [(.x, a), (.x, .lit pc)] q).run (C.on M) F st.n ρ m =
      (l.get M (ev64 ρ a)).bind fun v => q.run (C.on M) F (st.n + 1) (ρ.set st.n (Val.mk l.wd v)) m := by
    rw [← on_pull C M l (ev64 ρ a) ((E.lit pc).ev ρ .x)]
    simp only [Prog.run, onTop_eq]
    rfl
  cases hg : l.get M (ev64 ρ a) with
  | none => exact .inr fun F => by rw [hrun, hg]; rfl
  | some v =>
    obtain ⟨x, h5, h6⟩ := get_raw hg (lent_reads hl hr)
    refine .inl ⟨x, q, _, h5, hq, got_ok hr rt l.wd x, (Agree.set (Agree.refl _ _)).1, fun F => ?_⟩
    rw [hrun, hg, h6]
    rfl

theorem pullF_ok (hl : Lent img s0.sp u.sig.depth M mj) {pc : Nat} {a : E} {rt : Reg} {g : St → Res} {st : St} {p : Prog}
    {ρ : Env} {m : Mem} {s : State} (h : pullF pc a rt g st = .ok p) (hr : Rel u (onMem s0 mj) ρ st m s) :
    (∃ x q ρ', bits8.raw s (ev64 ρ a) = some x ∧ g (gotD st rt) = .ok q ∧ Rel u (onMem s0 mj) ρ' (gotD st rt) m (putD s rt x) ∧
      Agree st.n ρ' ρ ∧ ∀ F : Blocks u.sig.ret, p.run (C.on M) F st.n ρ m = q.run (C.on M) F (st.n + 1) ρ' m) ∨
    ∀ F : Blocks u.sig.ret, p.run (C.on M) F st.n ρ m = none := by
  unfold pullF at h
  obtain ⟨q, hq, rfl⟩ := map_ok h
  have hrun (F : Blocks u.sig.ret) : (Prog.callP .x bits8.no [(.x, a), (.x, .lit pc)] q).run (C.on M) F st.n ρ m =
      (bits8.get M (ev64 ρ a)).bind fun v => q.run (C.on M) F (st.n + 1) (ρ.set st.n (Val.mk .x v)) m := by
    rw [← on_pull C M bits8 (ev64 ρ a) ((E.lit pc).ev ρ .x)]
    simp only [Prog.run, onTop_eq]
    rfl
  cases hg : bits8.get M (ev64 ρ a) with
  | none => exact .inr fun F => by rw [hrun, hg]; rfl
  | some v =>
    obtain ⟨x, h5, h6⟩ := get_raw hg (lent_reads hl hr)
    refine .inl ⟨x, q, _, h5, hq, gotD_ok hr rt x, (Agree.set (Agree.refl _ _)).1, fun F => ?_⟩
    rw [hrun, hg, ← h6]
    rfl

theorem commit_split {st : St} {v : VI} {k : St → Res} {p : Prog} (h : commit st v k = .ok p) :
    ∃ p', k (commitSt st v).1 = .ok p' ∧ ∀ {rw : Width} (C : Calls) (F : Blocks rw) (ρ ρ' : Env) (m M : Mem),
      runs (commitSt st v).2 ⟨st.n, ρ, M, []⟩ = .ok ⟨(commitSt st v).1.n, ρ', M, []⟩ →
      p.run C F st.n ρ m = p'.run C F (commitSt st v).1.n ρ' m := by
  unfold commit at h
  unfold commitSt
  split at h
  · rename_i hc
    rw [ite_eq_left hc]
    refine ⟨p, h, fun C F ρ ρ' m M hr => ?_⟩
    simp only [runs, Except.ok.injEq, Now.mk.injEq] at hr
    rw [hr.2.1]
  · rename_i hc
    rw [ite_eq_right hc]
    dsimp only at h ⊢
    split at h
    · rename_i e he
      rw [he]
      refine ⟨p, h, fun C F ρ ρ' m M hr => ?_⟩
      simp only [runs, Except.ok.injEq, Now.mk.injEq] at hr
      rw [hr.2.1]
    · rename_i he
      rw [he]
      obtain ⟨q, hq, rfl⟩ := map_ok h
      refine ⟨q, hq, fun C F ρ ρ' m M hr => ?_⟩
      simp only [runs, Move.run, Except.ok.injEq, Now.mk.injEq] at hr
      rw [← hr.2.1]
      rfl

theorem based_ok {st : St} {ρ : Env} {m : Mem} {s : State} {wb : Option (Reg × E)} {g : St → Res} {p : Prog}
    (h : based st wb g = .ok p) (hr : Rel u s0 ρ st m s) (hb : ∀ b e, wb = some (b, e) → b ≠ 31#5)
    (hs : ∀ ρ', Agree st.n ρ' ρ → wbVal ρ' wb = wbVal ρ wb) :
    ∃ st' ρ' p', g st' = .ok p' ∧ Rel u s0 ρ' st' m (applyWb s (wbVal ρ wb)) ∧ st.n ≤ st'.n ∧ Agree st.n ρ' ρ ∧
      (∀ (C : Calls) (F : Blocks u.sig.ret), p.run C F st.n ρ m = p'.run C F st'.n ρ' m) := by
  cases wb with
  | none => exact ⟨st, ρ, p, h, hr, Nat.le_refl _, Agree.refl _ _, fun _ _ => rfl⟩
  | some q =>
    obtain ⟨b, e⟩ := q
    have hb := hb b e rfl
    obtain ⟨p', h1, h2⟩ := commit_split h
    obtain ⟨ρ', k1, k2, k3⟩ := commitSt_ok (s' := applyWb s (wbVal ρ (some (b, e)))) (v := ⟨b, .x, .val e, .keep⟩) hr fun ρ' hρ => by
      refine ⟨s.nzcv, ?_, rfl⟩
      rw [← hs ρ' hρ]
      exact wb_wrt hb
    exact ⟨_, ρ', p', h1, k2, commitSt_n _ _, k3, fun C F => h2 C F ρ ρ' m noMem (k1 noMem [])⟩

theorem raw_wb (l : Pull) (s : State) (wb : Option (Reg × BitVec 64)) (a : BitVec 64) : l.raw (applyWb s wb) a = l.raw s a :=
  raw_mem (applyWb_mem s wb) a

theorem pullAt_ok (hl : Lent img s0.sp u.sig.depth M mj) (hx : u.sig.exact = false) {k : Nat → St → Res}
    (hk : Cont u base (C.on M) (onMem s0 mj) k) {pc : Nat} {i : Instr} {st : St} {p : Prog} {ρ : Env} {m : Mem} {s : State}
    {w : BitVec 32} (h : pullAt st pc i (k (pc + 1)) = some (.ok p)) (hr : Rel u (onMem s0 mj) ρ st m s) (hpc : s.pc = pcOf base pc)
    (hs : step s = execInstr s w i) : Out u base (C.on M) (onMem s0 mj) 1 ρ st.n m p s := by
  have hcore := hr.core ρ (Agree.refl _ _)
  have none_ (h : ∀ F : Blocks u.sig.ret, p.run (C.on M) F st.n ρ m = none) : Out u base (C.on M) (onMem s0 mj) 1 ρ st.n m p s :=
    .inr ⟨h, fun c => by rw [hx] at c; cases c⟩
  have go_ {st' : St} {ρ' : Env} {p' : Prog} {s' : State} (h1 : step s = .next (advance s')) (h2 : s'.pc = s.pc) (h3 : k (pc + 1) st' = .ok p')
      (h4 : Rel u (onMem s0 mj) ρ' st' m s') (h5 : ∀ F : Blocks u.sig.ret, p.run (C.on M) F st.n ρ m = p'.run (C.on M) F st'.n ρ' m) :
      Out u base (C.on M) (onMem s0 mj) 1 ρ st.n m p s := by
    refine Out.after (a := 1) (one h1) (hk (pc + 1) st' p' ρ' m (advance s') h3 (h4.pc _) ?_) h5
    show s'.pc + 4#64 = _
    rw [h2, hpc, pc_next]
  have wpc (b : Option (Reg × BitVec 64)) (r : Reg) (w : Width) (x : BitVec 64) : ((applyWb s b).writeGpr r w x).pc = s.pc :=
    (write_pc _ _ _ _).trans (applyWb_pc _ _)
  unfold pullAt at h
  split at h
  · rename_i mw rt addr
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, wb⟩, h1, h⟩ := h
    dsimp only at h
    split at h
    · cases h
    · rename_i hcl
      injection h with h
      obtain ⟨g1, g2⟩ := outAddr_ok hcore h1
      obtain ⟨st1, ρ1, p1, k1, k2, _, k3, k4⟩ := based_ok h hr g2 fun ρ' h => (addr_same hr h1 ρ' h).2
      rcases pull_ok (C := C) hl k1 k2 with ⟨x, q, ρ2, j1, j2, j3, _, j4⟩ | j
      · rw [raw_wb, (addr_same hr h1 ρ1 k3).1] at j1
        exact go_ (hs.trans (ldr_exec g1 (no_clash (Bool.eq_false_iff.2 hcl) ρ) j1 w)) (wpc _ _ _ _) j2 j3 fun F => (k4 _ F).trans (j4 F)
      · exact none_ fun F => (k4 _ F).trans (j F)
  · rename_i mw wd rt addr
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, wb⟩, h1, h⟩ := h
    dsimp only at h
    split at h
    · cases h
    · rename_i hcl
      injection h with h
      obtain ⟨g1, g2⟩ := outAddr_ok hcore h1
      obtain ⟨st1, ρ1, p1, k1, k2, _, k3, k4⟩ := based_ok h hr g2 fun ρ' h => (addr_same hr h1 ρ' h).2
      rcases pull_ok (C := C) hl k1 k2 with ⟨x, q, ρ2, j1, j2, j3, _, j4⟩ | j
      · rw [raw_wb, (addr_same hr h1 ρ1 k3).1] at j1
        exact go_ (hs.trans (ldrs_exec g1 (no_clash (Bool.eq_false_iff.2 hcl) ρ) j1 w)) (wpc _ _ _ _) j2 j3 fun F => (k4 _ F).trans (j4 F)
      · exact none_ fun F => (k4 _ F).trans (j F)
  · rename_i wd r1 r2 addr
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, wb⟩, h1, h⟩ := h
    dsimp only at h
    split at h
    · cases h
    · rename_i hcl
      injection h with h
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, beq_eq_false_iff_ne, ne_eq] at hcl
      obtain ⟨g1, g2⟩ := outPair_ok hcore h1
      have hmw : (⟨pairW wd, false, wd⟩ : Pull) = ⟨mwOf wd, false, wd⟩ := by cases wd <;> rfl
      rw [hmw] at h
      obtain ⟨st1, ρ1, p1, k1, k2, k0, k3, k4⟩ := based_ok h hr g2 fun ρ' h => (pair_same hr h1 ρ' h).2
      rcases pull_ok (C := C) hl k1 k2 with ⟨x, q, ρ2, j1, j2, j3, j0, j4⟩ | j
      · rw [raw_wb, (pair_same hr h1 ρ1 k3).1] at j1
        rcases pull_ok (C := C) hl j2 j3 with ⟨y, q', ρ3, i1, i2, i3, _, i4⟩ | j
        · rw [raw_mem (write_mem _ _ _ _), raw_wb, plus_ev, (pair_same hr h1 ρ2 ((j0.le k0).trans k3)).1] at i1
          exact go_ (hs.trans (ldp_exec hcl.2 g1 (no_clash hcl.1.1 ρ) (no_clash hcl.1.2 ρ) j1 i1 w)) ((write_pc _ _ _ _).trans (wpc _ _ _ _))
            i2 i3 fun F => ((k4 _ F).trans (j4 F)).trans (i4 F)
        · exact none_ fun F => ((k4 _ F).trans (j4 F)).trans (j F)
      · exact none_ fun F => (k4 _ F).trans (j F)
  · cases h

theorem pullD_ok (hl : Lent img s0.sp u.sig.depth M mj) (hx : u.sig.exact = false) {k : Nat → St → Res}
    (hk : Cont u base (C.on M) (onMem s0 mj) k) {pc : Nat} {d : DM} {st : St} {p : Prog} {ρ : Env} {m : Mem} {s : State}
    (h : pullD st pc d (k (pc + 1)) = some (.ok p)) (hr : Rel u (onMem s0 mj) ρ st m s) (hpc : s.pc = pcOf base pc)
    (hs : ∀ s', execDM s d = some s' → runN 1 s = some s') : Out u base (C.on M) (onMem s0 mj) 1 ρ st.n m p s := by
  have hcore := hr.core ρ (Agree.refl _ _)
  have none_ (h : ∀ F : Blocks u.sig.ret, p.run (C.on M) F st.n ρ m = none) : Out u base (C.on M) (onMem s0 mj) 1 ρ st.n m p s :=
    .inr ⟨h, fun c => by rw [hx] at c; cases c⟩
  have go_ {st' : St} {ρ' : Env} {p' : Prog} {s' : State} (h1 : execDM s d = some (advance s')) (h2 : s'.pc = s.pc) (h3 : k (pc + 1) st' = .ok p')
      (h4 : Rel u (onMem s0 mj) ρ' st' m s') (h5 : ∀ F : Blocks u.sig.ret, p.run (C.on M) F st.n ρ m = p'.run (C.on M) F st'.n ρ' m) :
      Out u base (C.on M) (onMem s0 mj) 1 ρ st.n m p s := by
    refine Out.after (a := 1) (hs _ h1) (hk (pc + 1) st' p' ρ' m (advance s') h3 (h4.pc _) ?_) h5
    show s'.pc + 4#64 = _
    rw [h2, hpc, pc_next]
  cases d with
  | ldr r addr =>
    simp only [pullD, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, wb⟩, h1, h⟩ := h
    injection h with h
    obtain ⟨g1, g2⟩ := outAddr_ok (mw := .x) hcore h1
    obtain ⟨st1, ρ1, p1, k1, k2, _, k3, k4⟩ := based_ok h hr g2 fun ρ' h => (addr_same (mw := .x) hr h1 ρ' h).2
    rcases pullF_ok (C := C) hl k1 k2 with ⟨x, q, ρ2, j1, j2, j3, _, j4⟩ | j
    · rw [raw_wb, (addr_same (mw := .x) hr h1 ρ1 k3).1] at j1
      have j1 : readMem s .x (ev64 ρ a) = some x := j1
      refine go_ (s' := putD (applyWb s (wbVal ρ wb)) r x) ?_ (applyWb_pc _ _) j2 j3 fun F => (k4 _ F).trans (j4 F)
      simp only [execDM, g1, j1, Option.map_some]
    · exact none_ fun F => (k4 _ F).trans (j F)
  | ldp r1 r2 addr =>
    simp only [pullD, Option.bind_eq_some_iff] at h
    obtain ⟨⟨a, wb⟩, h1, h⟩ := h
    dsimp only at h
    split at h
    · cases h
    · rename_i hne
      injection h with h
      obtain ⟨g1, g2⟩ := outPair_ok hcore h1
      obtain ⟨st1, ρ1, p1, k1, k2, k0, k3, k4⟩ := based_ok h hr g2 fun ρ' h => (pair_same hr h1 ρ' h).2
      rcases pullF_ok (C := C) hl k1 k2 with ⟨x, q, ρ2, j1, j2, j3, j0, j4⟩ | j
      · rw [raw_wb, (pair_same hr h1 ρ1 k3).1] at j1
        rcases pullF_ok (C := C) hl j2 j3 with ⟨y, q', ρ3, i1, i2, i3, _, i4⟩ | j
        · rw [raw_mem (show (putD (applyWb s (wbVal ρ wb)) r1 x).mem = (applyWb s (wbVal ρ wb)).mem from rfl), raw_wb, plus_ev,
            (pair_same hr h1 ρ2 ((j0.le k0).trans k3)).1] at i1
          have j1 : readMem s .x (ev64 ρ a) = some x := j1
          have i1 : readMem s .x (ev64 ρ a + 8#64) = some y := i1
          refine go_ (s' := putD (putD (applyWb s (wbVal ρ wb)) r1 x) r2 y) ?_ (applyWb_pc _ _) i2 i3
            fun F => ((k4 _ F).trans (j4 F)).trans (i4 F)
          simp only [execDM, ite_eq_right hne, g1, j1, i1, Option.map_some, Option.bind_some]
        · exact none_ fun F => ((k4 _ F).trans (j4 F)).trans (j F)
      · exact none_ fun F => (k4 _ F).trans (j F)
  | str r addr => cases h
  | stp r1 r2 addr => cases h

theorem gArgs_wd (g0 ng : Nat) : (gArgs g0 ng).map Prod.fst = List.replicate ng .x := by
  unfold gArgs
  simp [List.map_map, Function.comp_def, List.map_const']

theorem jumpToG_ok {g0 ng : Nat} (hu : Setup img base callee u C s0) {ρ : Env} {st : St} {m : Mem} {s : State}
    {h pc : Nat} {p : Prog} {t : Head} (ht : u.heads[h]? = some t) (hj : jumpToG g0 ng u.heads h pc st = .ok p)
    (hr : Rel u s0 ρ st m s) (hpc : s.pc = pcOf base t.pc) : Out u base C s0 0 ρ st.n m p s := by
  unfold jumpToG at hj
  split at hj
  · exact jump_ok hu ht hj hr hpc
  · rw [ht] at hj
    dsimp only at hj
    split at hj
    · cases hj
    · rename_i rest hrest
      split at hj
      · rename_i hok
        cases hj
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        obtain ⟨htk, hok⟩ := hok
        let as := gArgs g0 ng ++ rest
        have hwd : as.map Prod.fst = t.params := by
          rw [show as.map Prod.fst = (gArgs g0 ng).map Prod.fst ++ rest.map Prod.fst from List.map_append ..,
            gArgs_wd, argsFor_wd hrest, ← htk, List.take_append_drop]
        left
        refine ⟨0, s, Nat.le_refl _, rfl, .inr ⟨h, argVals ρ as, m, ⟨t, ht, ?_, ⟨fun ρ' hρ => ?_, hr.zone⟩, hpc⟩, fun _ => rfl⟩⟩
        · rw [argVals_wd, hwd]
        · have hcore := hr.core ρ (Agree.refl _ _)
          obtain ⟨hf, _⟩ := hu.heads h t ht
          have hlen : as.length = t.params.length := by rw [← hwd, List.length_map]
          have ha : ∀ (j : Nat) (w : Width) (e : E), as[j]? = some (w, e) → ρ' j = Val.mk w (e.ev ρ w) := by
            intro j w e hj
            have hlt : j < as.length := by
              rcases Nat.lt_or_ge j as.length with h | h
              · exact h
              · rw [List.getElem?_eq_none h] at hj; cases hj
            rw [hρ j (by omega)]
            simp only [envOf, argVals, List.getD_eq_getElem?_getD, List.getElem?_map, hj, Option.map_some, Option.getD_some]
          simp only [okHead, Bool.and_eq_true, beq_iff_eq] at hok
          obtain ⟨⟨⟨h1, h0⟩, h2⟩, h3⟩ := hok
          simp only [List.all_eq_true, List.mem_range] at h2 h3
          refine ⟨fun r hr31 => ⟨okRV_ok (h2 r hr31) (hcore.regs r hr31).1 ha, fun c => (hcore.regs r hr31).2.1 (okVec_held h0 (by omega) c), fun b c => absurd c (okVec_cap h0)⟩, fun c g hk => ?_, okVec_ok h0 hcore.vec ha, ?_, ?_, fun c hc => ?_, hcore.out, hcore.mapped⟩
          · rw [hf] at hk; cases hk
          · rw [h1]; exact hcore.sp
          · rw [h1]; exact hcore.spLe
          · have h4 := h3 c hc
            split at h4
            · rename_i v hv
              obtain ⟨⟨x, h5, h6⟩, h7, h8⟩ := hcore.cells _ (findCell_mem hv)
              exact ⟨⟨x, okRV_ok h4 h5 ha, h6⟩, h7, h8⟩
            · cases h4
      · cases hj

theorem liftO_okG {data : Nat → BitVec 64} (hpl : Placed img base u.code callee data) (hval : Holds img u.data data)
    (hl : Lent img s0.sp u.sig.depth M mj) (hx : u.sig.exact = false)
    (hu : Setup img base callee u (C.on M) (onMem s0 mj)) (gA ng : Nat) (f : Nat) :
    ∀ (g0 : Nat) (gs : List (BitVec 64)) (gmap : List (Nat × Nat × Nat)), GData gs gmap data →
    ∀ (first : Bool) (pc : Nat) (st : St) (p : Prog) (ρ : Env) (m : Mem)
    (s : State), liftOG u g0 gmap (jumpToG gA ng u.heads) f first pc st = .ok p → Rel u (onMem s0 mj) ρ st m s → GAt g0 gs gmap st.n ρ → s.pc = pcOf base pc →
    Out u base (C.on M) (onMem s0 mj) (if first = true then 1 else 0) ρ st.n m p s := by
  induction f with
  | zero => intro g0 gs gmap _ first pc st p ρ m s h; cases h
  | succ f ih =>
    intro g0 gs gmap hd first pc st p ρ m s h hr hgat hpc
    have ih' := ih g0 gs gmap hd
    have weak {p : Prog} (ho : Out u base (C.on M) (onMem s0 mj) 1 ρ st.n m p s) :
        Out u base (C.on M) (onMem s0 mj) (if first = true then 1 else 0) ρ st.n m p s := by
      rcases ho with ⟨k, t, h1, h2⟩ | h1
      · exact .inl ⟨k, t, by split <;> omega, h2⟩
      · exact .inr h1
    have none_ (h : ∀ F : Blocks u.sig.ret, p.run (C.on M) F st.n ρ m = none) :
        Out u base (C.on M) (onMem s0 mj) (if first = true then 1 else 0) ρ st.n m p s :=
      .inr ⟨h, fun c => by rw [hx] at c; cases c⟩
    have hk : Cont u base (C.on M) (onMem s0 mj) (liftOG u 0 [] (jumpToG gA ng u.heads) f false) :=
      fun pc st p ρ m s h hr hpc => ih 0 [] [] (GData.nil [] data) false pc st p ρ m s h hr (GAt.nil 0 [] st.n ρ) hpc
    have hcore := hr.core ρ (Agree.refl _ _)
    unfold liftOG at h
    split at h
    · rename_i j hj
      cases first with
      | true => simp at hj
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hj
        obtain ⟨t, h1, h2⟩ := lift_ok.findHead_ok hj
        rw [Nat.sub_zero] at h1
        subst h2
        exact jumpToG_ok hu h1 h hr hpc
    · split at h
      · cases h
      · rename_i g hg
        exact weak (callI_ok hu hk h hr hpc (hpl pc _ hg))
      · rename_i rd k' hg
        split at h
        · rename_i e he
          split at h
          · cases h
          · rename_i hrd
            obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hg
            have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
            have hload := word_loaded g1 (loaded hu hcore)
            rw [← hpc] at hload g3
            have hrel := gpr_put_rv (rd := rd) (rv := .gpage k' e) (x := pageOf s.pc + (imm.signExtend 64 <<< 12)) hr fun ρ' hρ => by
              show pageOf s.pc + (imm.signExtend 64 <<< 12) = pageOf (e.ev ρ' .x)
              rw [g3, (gmapExpr_ok hd hgat he hρ).1]
            refine weak (Out.after (a := 1) (one (next1_word hal hload g2))
              (ih' false (pc + 1) _ p ρ m _ h (hrel.pc _) hgat (by show (s.writeGpr _ _ _).pc + 4#64 = _; rw [write_pc, hpc, pc_next]))
              fun _ => rfl)
        · exact weak (page_ok hu hk h hr hpc (hpl pc _ hg))
      · rename_i rd rn k' hg
        split at h
        · rename_i k'' e hreg
          split at h
          · rename_i hcond
            obtain ⟨rfl, he, hrd, hrn⟩ := hcond
            obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hg
            have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
            have hload := word_loaded g1 (loaded hu hcore)
            rw [← hpc] at hload
            have hev := (gmapExpr_ok hd hgat he (Agree.refl _ _)).1
            have hbase := gpage_base hcore hreg hrn hev
            have hres : evalAddSub .add .x (s.readGprSp rn .x) (imm.setWidth 64) = (data k'', none) := by
              rw [hbase, g3]
              show (pageOf (data k'') + (data k'' &&& 0xfff#64), none) = (data k'', none)
              rw [page_low]
            have hstep : runN 1 s = some (advance (s.writeGpr rd .x (data k''))) := by
              refine one ((next1_word hal hload g2).trans ?_)
              simp only [execInstr, hres, AddSubOp.setsFlags, Bool.false_eq_true, ite_false]
              rw [writeGprSp_eq _ _ _ _ hrd]
            have hrel := gpr_put_rv (rd := rd) (rv := .full e) (x := data k'') hr fun ρ' hρ => by
              obtain ⟨hx, hw'⟩ := gmapExpr_ok hd hgat he hρ
              exact ⟨hx.symm, hw'.symm⟩
            refine weak (Out.after (a := 1) hstep
              (ih' false (pc + 1) _ p ρ m _ h (hrel.pc _) hgat (by show (s.writeGpr _ _ _).pc + 4#64 = _; rw [write_pc, hpc, pc_next]))
              fun _ => rfl)
          · cases h
        · cases h
      · rename_i rd k' hg
        split at h
        · rename_i e he
          split at h
          · cases h
          · rename_i hrd
            obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hg
            have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
            have hload := word_loaded g1 (loaded hu hcore)
            rw [← hpc] at hload g3
            have hrel := gpr_put_rv (rd := rd) (rv := .full e) (x := data k') hr fun ρ' hρ => by
              obtain ⟨hx, hw'⟩ := gmapExpr_ok hd hgat he hρ
              exact ⟨hx.symm, hw'.symm⟩
            refine weak (Out.after (a := 1) (s' := advance (s.writeGpr rd .x (data k')))
              (one ((next1_word hal hload g2).trans (by rw [adr_exec, g3])))
              (ih' false (pc + 1) _ p ρ m _ h (hrel.pc _) hgat (by show (s.writeGpr _ _ _).pc + 4#64 = _; rw [write_pc, hpc, pc_next]))
              fun _ => rfl)
        · cases h
      · rename_i op rt rn k' hg
        have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
        split at h
        · rename_i k'' e hreg
          split at h
          · rename_i hcond
            obtain ⟨rfl, he, hrn⟩ := hcond
            have hne : (rn == Reg.sp) = false := beq_eq_false_iff_ne.2 hrn
            have hev0 := (gmapExpr_ok hd hgat he (Agree.refl _ _)).1
            have hbase := gpage_base hcore hreg hrn hev0
            cases op with
            | ldr mw sg wd =>
              cases sg with
              | false =>
                dsimp only at h
                split at h
                · rename_i hwd
                  have hwd : wd = mw.toWidth := by simpa [beq_iff_eq] using hwd
                  subst hwd
                  obtain ⟨w, imm, g1, g2, g3⟩ := (hpl pc _ hg).2
                  have hload := word_loaded g1 (loaded hu hcore)
                  rw [← hpc] at hload
                  have haddr : evalAddr s mw (.unsignedOff rn imm) = .ok (ev64 ρ e, none) := by
                    simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, hbase, g3, page_low]; exact congrArg (fun x => Except.ok (x, none)) hev0.symm
                  rcases pull_ok (C := C) hl h hr with ⟨x, q, ρ', j1, j2, j3, j0, j4⟩ | j
                  · refine weak (Out.after (a := 1) (one ((next1_word hal hload g2).trans (ldr_exec haddr rfl j1 w)))
                      (ih' false (pc + 1) _ q ρ' m _ j2 (j3.pc _) (hgat.agree j0 (Nat.le_succ _)) (by show (s.writeGpr _ _ _).pc + 4#64 = _; rw [write_pc, hpc, pc_next]))
                      j4)
                  · exact none_ j
                · cases h
              | true =>
                obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hg
                have hload := word_loaded g1 (loaded hu hcore)
                rw [← hpc] at hload
                have haddr : evalAddr s mw (.unsignedOff rn imm) = .ok (ev64 ρ e, none) := by
                  simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, hbase, g3, page_low]; exact congrArg (fun x => Except.ok (x, none)) hev0.symm
                rcases pull_ok (C := C) hl h hr with ⟨x, q, ρ', j1, j2, j3, j0, j4⟩ | j
                · refine weak (Out.after (a := 1) (one ((next1_word hal hload g2).trans (ldrs_exec haddr rfl j1 w)))
                    (ih' false (pc + 1) _ q ρ' m _ j2 (j3.pc _) (hgat.agree j0 (Nat.le_succ _)) (by show (s.writeGpr _ _ _).pc + 4#64 = _; rw [write_pc, hpc, pc_next]))
                    j4)
                · exact none_ j
            | fldr =>
              obtain ⟨w, imm, g1, g2, g3, g4⟩ := hpl pc _ hg
              have hload := word_loaded g1 (loaded hu hcore)
              rw [← hpc] at hload
              have haddr : evalAddr s .x (.unsignedOff rn imm) = .ok (ev64 ρ e, none) := by
                simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, hbase]
                rw [show imm.setWidth 64 <<< MemWidth.scale .x = data k'' &&& 0xfff#64 from g4, page_low]; exact congrArg (fun x => Except.ok (x, none)) hev0.symm
              rcases pullF_ok (C := C) hl h hr with ⟨x, q, ρ', j1, j2, j3, j0, j4⟩ | j
              · have j1 : readMem s .x (ev64 ρ e) = some x := j1
                refine weak (Out.after (a := 1) (s' := advance (putD s rt x))
                  (next1_dm hal hload g2 g3 (by simp only [execDM, haddr, j1, Option.map_some]; rfl))
                  (ih' false (pc + 1) _ q ρ' m _ j2 (j3.pc _) (hgat.agree j0 (Nat.le_succ _)) (by show s.pc + 4#64 = _; rw [hpc, pc_next]))
                  j4)
              · exact none_ j
            | str _ _ => cases h
            | fstr => cases h
          · cases h
        · cases h
      · rename_i op rt k' hg
        have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
        split at h
        · rename_i e he
          have hev0 := (gmapExpr_ok hd hgat he (Agree.refl _ _)).1
          cases op with
          | ldr mw sg wd =>
            cases mw <;> cases sg <;> cases wd <;> try (cases h; done)
            · obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hg
              have hload := word_loaded g1 (loaded hu hcore)
              rw [← hpc] at hload g3
              rcases pull_ok (C := C) hl h hr with ⟨x, q, ρ', j1, j2, j3, j0, j4⟩ | j
              · have j1 : readMem s .w (s.pc + (imm.signExtend 64 <<< 2)) = some x := by rw [g3, ← hev0]; exact j1
                refine weak (Out.after (a := 1) (one ((next1_word hal hload g2).trans (ldrLit_exec j1)))
                  (ih' false (pc + 1) _ q ρ' m _ j2 (j3.pc _) (hgat.agree j0 (Nat.le_succ _)) (by show (s.writeGpr _ _ _).pc + 4#64 = _; rw [write_pc, hpc, pc_next]))
                  j4)
              · exact none_ j
            · obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hg
              have hload := word_loaded g1 (loaded hu hcore)
              rw [← hpc] at hload g3
              rcases pull_ok (C := C) hl h hr with ⟨x, q, ρ', j1, j2, j3, j0, j4⟩ | j
              · have j1 : readMemSigned s .w .x (s.pc + (imm.signExtend 64 <<< 2)) = some x := by rw [g3, ← hev0]; exact j1
                refine weak (Out.after (a := 1) (one ((next1_word hal hload g2).trans (ldrswLit_exec j1)))
                  (ih' false (pc + 1) _ q ρ' m _ j2 (j3.pc _) (hgat.agree j0 (Nat.le_succ _)) (by show (s.writeGpr _ _ _).pc + 4#64 = _; rw [write_pc, hpc, pc_next]))
                  j4)
              · exact none_ j
            · obtain ⟨w, imm, g1, g2, g3⟩ := hpl pc _ hg
              have hload := word_loaded g1 (loaded hu hcore)
              rw [← hpc] at hload g3
              rcases pull_ok (C := C) hl h hr with ⟨x, q, ρ', j1, j2, j3, j0, j4⟩ | j
              · have j1 : readMem s .x (s.pc + (imm.signExtend 64 <<< 2)) = some x := by rw [g3, ← hev0]; exact j1
                refine weak (Out.after (a := 1) (one ((next1_word hal hload g2).trans (ldrLit_exec j1)))
                  (ih' false (pc + 1) _ q ρ' m _ j2 (j3.pc _) (hgat.agree j0 (Nat.le_succ _)) (by show (s.writeGpr _ _ _).pc + 4#64 = _; rw [write_pc, hpc, pc_next]))
                  j4)
              · exact none_ j
          | _ => cases h
        · cases h
      · rename_i rt rn k' hg
        exact weak (dataI_ok hu hpl hval hk h hr hpc (hpl pc _ hg))
      · rename_i rt rn k' hg
        exact weak (dataQ_ok hu hpl hval hk h hr hpc (hpl pc _ hg))
      · cases h
      · rename_i w hw
        have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
        have hload := word_loaded (show wordAt img (pcOf base pc) = some w from hpl pc _ hw) (loaded hu hcore)
        rw [← hpc] at hload
        split at h
        · rename_i hd'
          split at h
          · rename_i d hdm
            split at h
            · rename_i r hq
              subst h
              exact weak (pullD_ok hl hx hk hq hr hpc fun s' h1 => next1_dm hal hload hd' hdm h1)
            · rcases dmI_ok hu.world h hr with ⟨s', h1, h2, st', ρ', p', m', h3, h4, h5⟩ | ⟨h1, h2⟩
              · refine weak (Out.after (a := 1) (next1_dm hal hload hd' hdm h1) (hk (pc + 1) st' p' ρ' m' _ h3 (h4.pc _) ?_)
                  fun F => h5 _ F)
                show s'.pc + 4#64 = _
                rw [h2, hpc, pc_next]
              · exact weak (.inr ⟨fun F => h1 _ F, fun hx => absurd (hu.world.exact hx) h2⟩)
          · rename_i hdm
            split at h
            · rename_i hv
              obtain ⟨s', h1, h2, st', ρ', p', h3, h4, h5⟩ := floatI_ok hu.flt h hr
              refine weak (Out.after (a := 1) (next1_fp hal hload hd' hdm hv h1) (hk (pc + 1) st' p' ρ' m _ h3 (h4.pc _) ?_) h5)
              show s'.pc + 4#64 = _
              rw [h2, hpc, pc_next]
            · rename_i rd rn j hv
              obtain ⟨s', h1, h2, st', ρ', p', h3, h4, h5⟩ := fixI_ok hu.flt h hr
              refine weak (Out.after (a := 1) (next1_vec hal hload hd' hdm hv h1) (hk (pc + 1) st' p' ρ' m _ h3 (h4.pc _) ?_) h5)
              show s'.pc + 4#64 = _
              rw [h2, hpc, pc_next]
            · rename_i gt rd rn rm hv
              obtain ⟨s', h1, h2, st', ρ', p', h3, h4, h5⟩ := maskI_ok hu.flt h hr
              refine weak (Out.after (a := 1) (next1_vec hal hload hd' hdm hv h1) (hk (pc + 1) st' p' ρ' m _ h3 (h4.pc _) ?_) h5)
              show s'.pc + 4#64 = _
              rw [h2, hpc, pc_next]
            · rename_i v _ _ hv
              rcases vecI_ok hu.world h hr with ⟨s', h1, h2, st', p', m', h3, h4, h5⟩ | ⟨h1, h2⟩
              · refine weak (Out.after (a := 1) (next1_vec hal hload hd' hdm hv h1) (hk (pc + 1) st' p' ρ m' _ h3 (h4.pc _) ?_)
                  fun F => h5 _ F)
                show s'.pc + 4#64 = _
                rw [h2, hpc, pc_next]
              · exact weak (.inr ⟨fun F => h1 _ F, fun hx => absurd (hu.world.exact hx) h2⟩)
        · rename_i i hi
          split at h
          · rename_i hpac
            refine weak (Out.after (a := 1) (runN1_pac hal hload hi hpac) (ih' false (pc + 1) st p ρ m (advance s) h (hr.pc _) hgat ?_) fun _ => rfl)
            show s.pc + 4#64 = _
            rw [hpc, pc_next]
          · split at h
            · rename_i r hq
              subst h
              exact weak (pullAt_ok hl hx hk hq hr hpc (next1_word hal hload hi))
            · exact weak (instr_ok hu hk h hr hpc (next1_word hal hload hi))

theorem liftO_ok (hl : Lent img s0.sp u.sig.depth M mj) (hx : u.sig.exact = false)
    (hu : Setup img base callee u (C.on M) (onMem s0 mj)) (f : Nat) : ∀ (first : Bool) (pc : Nat) (st : St) (p : Prog) (ρ : Env) (m : Mem)
    (s : State), liftO u (jumpTo u.heads) f first pc st = .ok p → Rel u (onMem s0 mj) ρ st m s → s.pc = pcOf base pc →
    Out u base (C.on M) (onMem s0 mj) (if first = true then 1 else 0) ρ st.n m p s := by
  obtain ⟨data, hpl, hval⟩ := hu.placed
  intro first pc st p ρ m s h hr hpc
  exact liftO_okG hpl hval hl hx hu 0 0 f 0 [] [] (GData.nil [] data) first pc st p ρ m s h hr (GAt.nil 0 [] st.n ρ) hpc

end

end A64Run

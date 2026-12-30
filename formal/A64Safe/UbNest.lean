import A64Safe.UbKinds

set_option autoImplicit false

namespace A64Safe.Ub

open A64 A64Run

structure Family where
  base : Nat → BitVec 64
  callee : Nat → Nat → BitVec 64
  data : Nat → Nat → BitVec 64
  img : Mem

def Family.world (E : Family) (f : Nat) (s : State) : World := { base := E.base f, callee := E.callee f, data := E.data f, img := E.img, s0 := s }

structure FamilyOk (E : Family) (cs : List Cfg) (L : List (Nat × Nat × Nat)) : Prop where
  align : ∀ f, (E.base f).toNat % 4 = 0
  placed : ∀ f c, cs[f]? = some c → Placed E.img (E.base f) c.code (E.callee f) (E.data f)
  known : ∀ f c s, cs[f]? = some c → ∀ k m r : Nat, (k, m, r) ∈ c.al → (m : Int) ∣ (E.world f s).R (.dat k) - r
  made : ∀ f c i k, cs[f]? = some c → (i, k) ∈ c.news → E.data f k ≠ 0#64
  links : ∀ f k g, (f, k, g) ∈ L → E.callee f k = E.base g

structure Enter (E : Family) (f : Nat) (s : State) : Prop where
  pc : s.pc = E.base f
  sp : 16 ∣ s.sp.toNat
  loaded : ∀ a b, E.img a = some b → s.mem a = some b

inductive Nest (E : Family) (cs : List Cfg) (L : List (Nat × Nat × Nat)) (f0 : Nat) (s0 : State) : Nat → Nat → State → Prop
  | top : Nest E cs L f0 s0 0 f0 s0
  | deeper {d f k g i : Nat} {c : Cfg} {s t u : State} : Nest E cs L f0 s0 d f s → cs[f]? = some c → Goes c (E.world f s) t → t.pc = pcOf (E.base f) i → c.code[i]? = some (.call k) →
      (f, k, g) ∈ L → next1 t = some u → Nest E cs L f0 s0 (d + 1) g u

def bounded (c : Cfg) (r lo hi : Nat) : Cfg := { c with ents := [(r, lo, hi, 1, 0)], al := (4 * r + 3, 4294967296, 0) :: c.al }

def lessThan (m : Nat) (a : AV) : Bool := decide (a.root = .num ∧ 0 ≤ a.lo ∧ a.hi < m)

def nestChk (c : Cfg) (L : List (Nat × Nat × Nat)) (n D m r f : Nat) (i : Nat) (A : St) : Bool :=
  stackChk D A && match c.code[i]? with
    | some (.call k) => L.all fun q => !(q.1 == f && q.2.1 == k) || (decide (q.2.2 < n) && dvdA c.al 16 A.sp && lessThan m ((at_ A.x r).zext c.al 32))
    | _ => true

def nestRun (cs : List Cfg) (L : List (Nat × Nat × Nat)) (D r fuel f m lo hi : Nat) : Bool :=
  match cs[f]? with
  | some c => check (bounded c r lo hi) [] (nestChk (bounded c r lo hi) L cs.length D m r f) fuel
  | none => false

def nestAll (cs : List Cfg) (L : List (Nat × Nat × Nat)) (D K r fuel : Nat) : Bool :=
  decide (r < 30) && (List.range cs.length).all fun f =>
    nestRun cs L D r fuel f 0 (K + 1) 4294967295 && (List.range (K + 1)).all fun k => nestRun cs L D r fuel f k k k

def nestPart (cs : List Cfg) (L : List (Nat × Nat × Nat)) (D r fuel f a n : Nat) : Bool := (List.range n).all fun k => nestRun cs L D r fuel f (a + k) (a + k) (a + k)

theorem part_none {P : Nat → Prop} : ∀ k, k < 0 → P k := fun _ h => absurd h (Nat.not_lt_zero _)

theorem part_more {cs : List Cfg} {L : List (Nat × Nat × Nat)} {D r fuel f a n : Nat} (h : ∀ k, k < a → nestRun cs L D r fuel f k k k = true) (h' : nestPart cs L D r fuel f a n = true) :
    ∀ k, k < a + n → nestRun cs L D r fuel f k k k = true := by
  intro k hk
  by_cases hl : k < a
  · exact h k hl
  · have := List.all_eq_true.mp h' (k - a) (List.mem_range.mpr (by omega))
    simp only [show a + (k - a) = k by omega] at this
    exact this

def NestOk (cs : List Cfg) (L : List (Nat × Nat × Nat)) (D K r fuel f : Nat) : Prop := nestRun cs L D r fuel f 0 (K + 1) 4294967295 = true ∧ ∀ k, k < K + 1 → nestRun cs L D r fuel f k k k = true

theorem nest_more {P : Nat → Prop} {n : Nat} (h : ∀ f, f < n → P f) (h' : P n) : ∀ f, f < n + 1 → P f := by
  intro f hf
  by_cases e : f = n
  · exact e ▸ h'
  · exact h f (by omega)

theorem nestAll_of {cs : List Cfg} {L : List (Nat × Nat × Nat)} {D K r fuel : Nat} (hr : decide (r < 30) = true) (h : ∀ f, f < cs.length → NestOk cs L D K r fuel f) : nestAll cs L D K r fuel = true := by
  unfold nestAll
  rw [hr, Bool.true_and, List.all_eq_true]
  intro f hf
  have q := h f (List.mem_range.mp hf)
  rw [Bool.and_eq_true, List.all_eq_true]
  exact ⟨q.1, fun k hk => q.2 k (List.mem_range.mp hk)⟩

theorem goes_with {c : Cfg} {al : Als} {ents : List (Nat × Nat × Nat × Nat × Nat)} {W : World} {t : State} (h : Goes c W t) : Goes { c with al := al, ents := ents } W t := by
  induction h with
  | start => exact .start
  | step _ h1 h2 h3 h4 h5 h6 ih => exact .step ih h1 h2 h3 h4 h5 ⟨h6.img, h6.far, h6.loads, h6.news⟩
  | call _ h1 h2 h3 h4 h5 h6 ih => exact .call ih h1 h2 h3 h4 ⟨h5.pc, h5.sp, h5.regs, h5.keep⟩ ⟨h6.img, h6.far, h6.loads, h6.news⟩

theorem starts_at {E : Family} {cs : List Cfg} {L : List (Nat × Nat × Nat)} (hE : FamilyOk E cs L) {f : Nat} {c : Cfg} (hc : cs[f]? = some c) {s : State} (hs : Enter E f s) {r lo hi : Nat}
    (hb : lo ≤ (gpr s r).toNat % 4294967296 ∧ (gpr s r).toNat % 4294967296 ≤ hi) : Starts (bounded c r lo hi) (E.world f s) where
  align := hE.align f
  pc := hs.pc
  sp := hs.sp
  placed := hE.placed f c hc
  loaded := hs.loaded
  known := by
    intro k m q hq
    rcases List.mem_cons.mp hq with e | e
    · cases e
      show _ ∣ rootsOf (E.data f) s (highR r) - _
      rw [root_high, show ((0 : Nat) : Int) = 0 from rfl, Int.sub_zero]
      exact Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ _)
    · exact hE.known f c s hc k m q e
  made := fun i k => hE.made f c i k hc
  small := by
    intro q a b m k hq
    have := List.mem_singleton.mp hq
    cases this
    exact ⟨hb.1, hb.2, ⟨_, (Int.one_mul _).symm⟩⟩

theorem goes_bounded {c : Cfg} {r lo hi : Nat} {W : World} {t : State} (h : Goes c W t) : Goes (bounded c r lo hi) W t := goes_with h

def covers : Nat → List (Nat × Nat) → Bool
  | a, [] => decide (4294967296 ≤ a)
  | a, (lo, hi) :: t => decide (lo ≤ a) && covers (max a (hi + 1)) t

theorem covers_ok {l : List (Nat × Nat)} : ∀ {a v : Nat}, covers a l = true → a ≤ v → v < 4294967296 → ∃ p, p ∈ l ∧ p.1 ≤ v ∧ v ≤ p.2 := by
  induction l with
  | nil =>
    intro a v h h1 h2
    have := of_decide_eq_true h
    omega
  | cons p t ih =>
    intro a v h h1 h2
    unfold covers at h
    rw [Bool.and_eq_true] at h
    have h3 := of_decide_eq_true h.1
    by_cases h4 : v ≤ p.2
    · exact ⟨p, List.mem_cons_self .., by omega, h4⟩
    · obtain ⟨q, h5, h6⟩ := ih h.2 (by omega) h2
      exact ⟨q, List.mem_cons_of_mem _ h5, h6⟩

def checkS (c : Cfg) (r : Nat) (ps : List (Nat × Nat × List (Nat × St))) (chk : Cfg → Nat → St → Bool) (fuel : Nat) : Bool :=
  covers 0 (ps.map fun p => (p.1, p.2.1)) && ps.all fun p => check (bounded c r p.1 p.2.1) p.2.2 (chk (bounded c r p.1 p.2.1)) fuel

theorem Starts.bounded {c : Cfg} {W : World} (h : Starts c W) {r lo hi : Nat} (hb : lo ≤ (gpr W.s0 r).toNat % 4294967296 ∧ (gpr W.s0 r).toNat % 4294967296 ≤ hi) : Starts (bounded c r lo hi) W where
  align := h.align
  pc := h.pc
  sp := h.sp
  placed := h.placed
  loaded := h.loaded
  known := by
    intro k m q hq
    rcases List.mem_cons.mp hq with e | e
    · cases e
      show _ ∣ rootsOf W.data W.s0 (highR r) - _
      rw [root_high, show ((0 : Nat) : Int) = 0 from rfl, Int.sub_zero]
      exact Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ _)
    · exact h.known k m q e
  made := h.made
  small := by
    intro q a b m k hq
    have := List.mem_singleton.mp hq
    cases this
    exact ⟨hb.1, hb.2, ⟨_, (Int.one_mul _).symm⟩⟩

theorem split_ok {c : Cfg} {r : Nat} {ps : List (Nat × Nat × List (Nat × St))} {chk : Cfg → Nat → St → Bool} {fuel : Nat} (hc : checkS c r ps chk fuel = true) {W : World} (h : Starts c W) {t : State}
    (hg : Goes c W t) : ∃ lo hi inv, check (bounded c r lo hi) inv (chk (bounded c r lo hi)) fuel = true ∧ Starts (bounded c r lo hi) W ∧ Goes (bounded c r lo hi) W t := by
  unfold checkS at hc
  rw [Bool.and_eq_true] at hc
  obtain ⟨p, h1, h2⟩ := covers_ok hc.1 (Nat.zero_le _) (Nat.mod_lt (gpr W.s0 r).toNat (by decide))
  obtain ⟨q, h3, rfl⟩ := List.mem_map.mp h1
  exact ⟨q.1, q.2.1, q.2.2, List.all_eq_true.mp hc.2 q h3, h.bounded h2, goes_bounded hg⟩

def classed (c : Cfg) (p r n : Nat) : Cfg :=
  { c with ents := [(r, 0, 4294967295, 8, n % 8)], al := (4 * p + 2, 8, n / 8) :: (4 * r + 3, 4294967296, 0) :: c.al }

def checkC (c : Cfg) (p r : Nat) (inv : List (List (Nat × St))) (chk : Cfg → Nat → St → Bool) (fuel : Nat) : Bool :=
  (List.range 64).all fun n => check (classed c p r n) (inv.getD n []) (chk (classed c p r n)) fuel

theorem class_ok {c : Cfg} {p r : Nat} {inv : List (List (Nat × St))} {chk : Cfg → Nat → St → Bool} {fuel : Nat} (hc : checkC c p r inv chk fuel = true) {W : World} (h : Starts c W) {t : State}
    (hg : Goes c W t) : ∃ n inv, check (classed c p r n) inv (chk (classed c p r n)) fuel = true ∧ Starts (classed c p r n) W ∧ Goes (classed c p r n) W t := by
  let n := 8 * ((gpr W.s0 p).toNat % 8) + (gpr W.s0 r).toNat % 4294967296 % 8
  have h1 : n / 8 = (gpr W.s0 p).toNat % 8 := by omega
  have h2 : n % 8 = (gpr W.s0 r).toNat % 4294967296 % 8 := by omega
  refine ⟨n, _, List.all_eq_true.mp hc n (List.mem_range.mpr (by omega)), ?_, goes_with hg⟩
  refine ⟨h.align, h.pc, h.sp, h.placed, h.loaded, ?_, h.made, ?_⟩
  · intro k m q hq
    rcases List.mem_cons.mp hq with e | e
    · cases e
      show _ ∣ rootsOf W.data W.s0 (argR p) - _
      rw [root_arg, h1]
      exact ⟨((gpr W.s0 p).toNat / 8 : Nat), by omega⟩
    · rcases List.mem_cons.mp e with e | e
      · cases e
        show _ ∣ rootsOf W.data W.s0 (highR r) - _
        rw [root_high, show ((0 : Nat) : Int) = 0 from rfl, Int.sub_zero]
        exact Int.ofNat_dvd.mpr (Nat.dvd_mul_right _ _)
      · exact h.known k m q e
  · intro q a b m k hq
    have := List.mem_singleton.mp hq
    cases this
    refine ⟨Nat.zero_le _, by omega, ?_⟩
    rw [h2]
    exact ⟨((gpr W.s0 r).toNat % 4294967296 / 8 : Nat), by omega⟩

theorem bl_step {W : World} {i k : Nat} {t u : State} (hb : W.base.toNat % 4 = 0) (hat : SlotAt W.img W.callee W.data (pcOf W.base i) (.call k)) (hp : t.pc = pcOf W.base i)
    (him : ∀ a b, W.img a = some b → t.mem a = some b) (hn : next1 t = some u) : u.pc = W.callee k ∧ u.sp = t.sp ∧ u.mem = t.mem ∧ ∀ r, r < 30 → gpr u r = gpr t r := by
  obtain ⟨w, imm, h1, h2, h3⟩ := hat
  have ha : t.pc.toNat % 4 = 0 := by rw [hp]; exact pc_aligned hb _
  have hw : t.readU32 t.pc = some w := by rw [hp]; exact word_loaded h1 him
  unfold next1 at hn
  rw [next1_word ha hw h2] at hn
  unfold execInstr at hn
  simp only [Option.some.injEq] at hn
  subst hn
  refine ⟨?_, ?_, ?_, fun r hr => ?_⟩
  · rw [← h3, ← hp]
    rfl
  · rfl
  · rfl
  · unfold gpr
    rw [dite_eq_left (by omega : r < 31), dite_eq_left (by omega : r < 31)]
    show (if r = BitVec.toNat Reg.lr then State.maskWidth Width.x (t.pc + 4#64) else t.gprs ⟨r, _⟩) = _
    rw [ite_eq_right]
    intro e
    have : BitVec.toNat Reg.lr = 30 := rfl
    omega

theorem nestChk_call {c : Cfg} {L : List (Nat × Nat × Nat)} {n D m r f i k g : Nat} {A : St} (h : nestChk c L n D m r f i A = true) (hs : c.code[i]? = some (.call k)) (hl : (f, k, g) ∈ L) :
    g < n ∧ dvdA c.al 16 A.sp = true ∧ lessThan m ((at_ A.x r).zext c.al 32) = true := by
  unfold nestChk at h
  rw [Bool.and_eq_true, hs] at h
  have k3 := List.all_eq_true.mp h.2 _ hl
  simp only [beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at k3
  exact ⟨of_decide_eq_true k3.1.1, k3.1.2, k3.2⟩

theorem nestChk_low {c : Cfg} {L : List (Nat × Nat × Nat)} {n D m r f i : Nat} {A : St} (h : nestChk c L n D m r f i A = true) : stackChk D A = true := by
  unfold nestChk at h
  rw [Bool.and_eq_true] at h
  exact h.1

theorem lessThan_ok {al : Als} {R : Roots} (hR : ROk al R) {a : AV} {v : BitVec 64} {m : Nat} (ha : a.Has R v) (h : lessThan m (a.zext al 32) = true) : v.toNat % 4294967296 < m := by
  have hz := zext_ok hR ha 32 (v := BitVec.ofNat 64 (v.toNat % 4294967296)) (by rw [BitVec.toNat_ofNat]; omega)
  have c1 := of_decide_eq_true h
  obtain ⟨o, b1, b2, _, b4⟩ := hz
  rw [c1.1, hR.num, BitVec.toNat_ofNat] at b4
  have c2 := c1.2.1
  have c3 := c1.2.2
  have hx : v.toNat % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (by omega : v.toNat % 4294967296 < 2 ^ 64)] at b4
  generalize v.toNat % 4294967296 = x at b4 hx ⊢
  by_cases hm : m < 4294967296 <;> omega

theorem check_len {c : Cfg} {inv : List (Nat × St)} {chk : Nat → St → Bool} {fuel : Nat} (h : check c inv chk fuel = true) : c.code.length < 4294967296 := by
  unfold check at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  exact (of_decide_eq_true h.1.1).1

theorem one_walk {c : Cfg} {W : World} {L : List (Nat × Nat × Nat)} {n D m r f fuel : Nat} (hrun : check c [] (nestChk c L n D m r f) fuel = true) (hst : Starts c W) {t : State} (hg : Goes c W t)
    (hr : r < 30) {i k g : Nat} (hp : t.pc = pcOf W.base i) (hs : c.code[i]? = some (.call k)) (hl : (f, k, g) ∈ L) :
    g < n ∧ 16 ∣ t.sp.toNat ∧ (∃ n, n ≤ D ∧ t.sp = W.s0.sp - BitVec.ofNat 64 n) ∧ (gpr t r).toNat % 4294967296 < m := by
  obtain ⟨j, A, _, _, a1, a2, a3, a4, _⟩ := walk_sound hrun hst hg
  have hij : i = j := pcOf_inj (List.getElem?_eq_some_iff.mp hs).1 (next_len a4) (check_len hrun) (hp.symm.trans a1)
  subst hij
  have k3 := nestChk_call a3 hs hl
  exact ⟨k3.1, dvdA_ok hst.ok k3.2.1 a2.sp, stack_low (L := D) hrun (fun _ _ h => nestChk_low h) hst hg, lessThan_ok hst.ok (a2.x r (by omega)) k3.2.2⟩

theorem one_nest {E : Family} {cs : List Cfg} {L : List (Nat × Nat × Nat)} (hE : FamilyOk E cs L) {f : Nat} {c : Cfg} (hcf : cs[f]? = some c) {s t : State} (h2 : Enter E f s) {D r fuel m lo hi : Nat} (hr : r < 30)
    (hrun : nestRun cs L D r fuel f m lo hi = true) (hb : lo ≤ (gpr s r).toNat % 4294967296 ∧ (gpr s r).toNat % 4294967296 ≤ hi) (hg : Goes c (E.world f s) t) {i k g : Nat}
    (hp : t.pc = pcOf (E.base f) i) (hs : c.code[i]? = some (.call k)) (hl : (f, k, g) ∈ L) :
    g < cs.length ∧ 16 ∣ t.sp.toNat ∧ (∃ n, n ≤ D ∧ t.sp = s.sp - BitVec.ofNat 64 n) ∧ (gpr t r).toNat % 4294967296 < m := by
  have h1 : check (bounded c r lo hi) [] (nestChk (bounded c r lo hi) L cs.length D m r f) fuel = true := by
    unfold nestRun at hrun
    rw [hcf] at hrun
    exact hrun
  exact one_walk h1 (starts_at hE hcf h2 hb) (goes_bounded hg) hr hp hs hl

theorem nest_ok {E : Family} {cs : List Cfg} {L : List (Nat × Nat × Nat)} {D K r fuel f0 : Nat} {s0 : State} (hc : nestAll cs L D K r fuel = true) (hE : FamilyOk E cs L) (h0 : Enter E f0 s0) (hf : f0 < cs.length)
    {d f : Nat} {s : State} (hn : Nest E cs L f0 s0 d f s) :
    f < cs.length ∧ Enter E f s ∧ (∃ n, n ≤ d * D ∧ s.sp = s0.sp - BitVec.ofNat 64 n) ∧ (d = 0 ∨ (gpr s r).toNat % 4294967296 + d ≤ K) := by
  unfold nestAll at hc
  rw [Bool.and_eq_true] at hc
  have hr := of_decide_eq_true hc.1
  induction hn with
  | top => exact ⟨hf, h0, ⟨0, by omega, by simp⟩, Or.inl rfl⟩
  | @deeper d f k g i c s t u _ hcf hg hp hs hl hx ih =>
    obtain ⟨h1, h2, ⟨n, h3, h4⟩, h5⟩ := ih
    have q := List.all_eq_true.mp hc.2 f (List.mem_range.mpr h1)
    rw [Bool.and_eq_true] at q
    obtain ⟨q1, q2⟩ := q
    have himg := goes_img (starts_at (r := r) (lo := 0) (hi := 4294967296) hE hcf h2 ⟨Nat.zero_le _, by omega⟩) (goes_bounded hg)
    have key := fun m lo hi (h : nestRun cs L D r fuel f m lo hi = true) hb => one_nest hE hcf h2 hr h hb hg hp hs hl
    have bl := bl_step (W := E.world f s) (hE.align f) (hE.placed f c hcf _ _ hs) hp himg hx
    have fin : (gpr t r).toNat % 4294967296 + (d + 1) ≤ K → g < cs.length → 16 ∣ t.sp.toNat → (∃ n, n ≤ D ∧ t.sp = s.sp - BitVec.ofNat 64 n) →
        g < cs.length ∧ Enter E g u ∧ (∃ n, n ≤ (d + 1) * D ∧ u.sp = s0.sp - BitVec.ofNat 64 n) ∧ (d + 1 = 0 ∨ (gpr u r).toNat % 4294967296 + (d + 1) ≤ K) := by
      intro hm k1 k2 ⟨n', k3, k4⟩
      refine ⟨k1, ⟨bl.1.trans (hE.links _ _ _ hl), by rw [bl.2.1]; exact k2, ?_⟩, ⟨n + n', ?_, ?_⟩, Or.inr ?_⟩
      · rw [bl.2.2.1]
        exact himg
      · rw [Nat.succ_mul]; omega
      · rw [bl.2.1, k4, h4, BitVec.sub_sub, ← BitVec.ofNat_add]
      · rw [bl.2.2.2 r hr]; exact hm
    by_cases hv : (gpr s r).toNat % 4294967296 ≤ K
    · obtain ⟨k1, k2, k3, k4⟩ := key _ _ _ (List.all_eq_true.mp q2 _ (List.mem_range.mpr (Nat.lt_succ_of_le hv))) ⟨Nat.le_refl _, Nat.le_refl _⟩
      refine fin ?_ k1 k2 k3
      rcases h5 with h5 | h5 <;> omega
    · obtain ⟨_, _, _, k4⟩ := key _ _ _ q1 ⟨by omega, by omega⟩
      omega

theorem nest_stack {E : Family} {cs : List Cfg} {L : List (Nat × Nat × Nat)} {D K r fuel f0 : Nat} {s0 : State} (hc : nestAll cs L D K r fuel = true) (hE : FamilyOk E cs L) (h0 : Enter E f0 s0) (hf : f0 < cs.length)
    {d f : Nat} {s : State} (hn : Nest E cs L f0 s0 d f s) {c : Cfg} (hcf : cs[f]? = some c) {t : State} (hg : Goes c (E.world f s) t) :
    d ≤ K ∧ ∃ n, n ≤ (K + 1) * D ∧ t.sp = s0.sp - BitVec.ofNat 64 n := by
  obtain ⟨h1, h2, ⟨n, h3, h4⟩, h5⟩ := nest_ok hc hE h0 hf hn
  unfold nestAll at hc
  rw [Bool.and_eq_true] at hc
  have q := List.all_eq_true.mp hc.2 f (List.mem_range.mpr h1)
  rw [Bool.and_eq_true] at q
  have hd : d ≤ K := by omega
  have key : ∀ m lo hi : Nat, nestRun cs L D r fuel f m lo hi = true → lo ≤ (gpr s r).toNat % 4294967296 ∧ (gpr s r).toNat % 4294967296 ≤ hi → ∃ n, n ≤ D ∧ t.sp = s.sp - BitVec.ofNat 64 n := by
    intro m lo hi hrun hb
    unfold nestRun at hrun
    rw [hcf] at hrun
    exact stack_low (L := D) hrun (fun _ _ h => nestChk_low h) (starts_at hE hcf h2 hb) (goes_bounded hg)
  have low : ∃ n, n ≤ D ∧ t.sp = s.sp - BitVec.ofNat 64 n := by
    by_cases hv : (gpr s r).toNat % 4294967296 ≤ K
    · exact key _ _ _ (List.all_eq_true.mp q.2 _ (List.mem_range.mpr (Nat.lt_succ_of_le hv))) ⟨Nat.le_refl _, Nat.le_refl _⟩
    · exact key _ _ _ q.1 ⟨by omega, by omega⟩
  obtain ⟨n', k3, k4⟩ := low
  refine ⟨hd, n + n', ?_, ?_⟩
  · have := Nat.mul_le_mul_right D hd
    rw [Nat.succ_mul]
    omega
  · rw [k4, h4, BitVec.sub_sub, ← BitVec.ofNat_add]

end A64Safe.Ub

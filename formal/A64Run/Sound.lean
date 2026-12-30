import A64Run.FloatSound
import A64Run.AnyOk
import A64Run.Forms
import A64Run.PtrI
import A64Run.VMemI
import A64Run.SignSound
import A64Run.TableSound

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

section

variable {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {u : Fn} {C : Calls} {s0 : State}

def Cont (u : Fn) (base : BitVec 64) (C : Calls) (s0 : State) (k : Nat → St → Res) : Prop :=
  ∀ (pc : Nat) (st : St) (p : Prog) (ρ : Env) (m : Mem) (s : State), k pc st = .ok p → Rel u s0 ρ st m s →
    s.pc = pcOf base pc → Out u base C s0 0 ρ st.n m p s

theorem goes_ok {k : Nat → St → Res} (hk : Cont u base C s0 k) {ρ : Env} {st : St} {m : Mem} {s s' : State} {pc : Nat} {p : Prog}
    (hs : step s = .next (advance s')) (hp : s'.pc = s.pc) (hpc : s.pc = pcOf base pc)
    (hg : Goes u s0 (k (pc + 1)) ρ st m p s') : Out u base C s0 1 ρ st.n m p s := by
  obtain ⟨st', ρ', p', m', h1, h2, h3⟩ := hg
  refine Out.after (a := 1) (one hs) (hk (pc + 1) st' p' ρ' m' (advance s') h1 (h2.pc _) ?_) (fun F => h3 C F)
  show s'.pc + 4#64 = _
  rw [hp, hpc, pc_next]

theorem rest_ok (hu : Setup img base callee u C s0) {k : Nat → St → Res} (hk : Cont u base C s0 k)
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
    (hr : Rel u s0 ρ st m s) (hpc : s.pc = pcOf base pc) (hs : step s = execInstr s w i) : Out u base C s0 1 ρ st.n m p s := by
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
    exact goes_ok hk (hs.trans h1) (write_pc _ _ _ _) hpc ⟨st', ρ', p', m, g1, g2, fun C F => g3 C F m⟩
  · split at h
    · rename_i st' hf
      obtain ⟨s', h1, h2, h3, h4⟩ := frameI_ok hf hr w
      exact goes_ok hk (hs.trans h1) h2 hpc ⟨st', ρ, p, m, h, h3, fun _ _ => by rw [h4]⟩
    · split at h
      · rename_i r hq
        subst h
        rcases ptrRes_ok hu.world hq hr w with ⟨s', h1, h2, h3⟩ | ⟨h1, h2⟩
        · exact goes_ok hk (hs.trans h1) h2 hpc h3
        · exact .inr ⟨fun F => h1 C F, fun hx => absurd (hu.world.exact hx) h2⟩
      · rcases memI_ok hu.world h hr w with ⟨s', h1, h2, h3⟩ | ⟨h1, h2⟩
        · exact goes_ok hk (hs.trans h1) h2 hpc h3
        · exact .inr ⟨fun F => h1 C F, fun hx => absurd (hu.world.exact hx) h2⟩

theorem branch_ok {k : Nat → St → Res} (hk : Cont u base C s0 k) {ρ : Env} {st : St} {m : Mem} {s : State} {pc : Nat}
    {c : Option Cnd} {d : BitVec 64} {p : Prog} {b : Bool} {e1 e2 : Stop}
    (h : (match c, targetI u.code.length pc d with
      | some c, some t => branch c (k t st) (k (pc + 1) st)
      | none, _ => .error e1
      | _, none => .error e2) = .ok p)
    (hr : Rel u s0 ρ st m s) (hpc : s.pc = pcOf base pc)
    (hc : ∀ g, c = some g → g.ev ρ = b)
    (hs : step s = if b = true then .next (s.setPc (s.pc + d)) else .next (advance s)) : Out u base C s0 1 ρ st.n m p s := by
  split at h
  · rename_i g t ht
    obtain ⟨x, y, h1, h2, rfl⟩ := branch_inv h
    have hg := hc g rfl
    cases b
    · refine Out.after (a := 1) (one hs) (hk (pc + 1) st y ρ m (advance s) h2 (hr.pc _) ?_) fun F => ?_
      · show s.pc + 4#64 = _
        rw [hpc, pc_next]
      · simp only [Prog.run, hg, Bool.false_eq_true, ite_false]
    · refine Out.after (a := 1) (one hs) (hk t st x ρ m (s.setPc (s.pc + d)) h1 (hr.pc _) ?_) fun F => ?_
      · show s.pc + d = _
        rw [hpc, target_ok ht]
      · simp only [Prog.run, hg, ite_true]
  · cases h
  · cases h

theorem beq_zx (w : Width) (a : BitVec w.bits) : (zx w a == 0#64) = (a == 0#w.bits) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · intro h
    apply zx_inj w
    rw [h]
    cases w <;> rfl
  · rintro rfl
    cases w <;> rfl

theorem bit_ok {rbase : Nat → BitVec 64} {ρ : Env} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s rbase) {rt : Reg} {b : BitVec 6} {a : E}
    (ha : rdE st rt (if b.toNat < 32 then Width.w else Width.x) = some a) :
    (a.ev ρ (if b.toNat < 32 then Width.w else Width.x)).getLsbD b.toNat = (s.readGpr rt .x).getLsbD b.toNat := by
  have key (w : Width) (hw : w = .w → b.toNat < 32) (ha : rdE st rt w = some a) :
      (a.ev ρ w).getLsbD b.toNat = (s.readGpr rt .x).getLsbD b.toNat := by
    have h1 := rdE_ok hr ha
    rw [readGpr_eq] at h1
    have h2 := congrArg (of64 w) h1
    rw [of64_zx, of64_zx] at h2
    rw [← h2, show s.readGpr rt .x = gpr s rt.toNat from readGpr_eq s rt .x]
    cases w
    · show ((gpr s rt.toNat).setWidth 32).getLsbD b.toNat = _
      rw [BitVec.getLsbD_setWidth, decide_eq_true (hw rfl), Bool.true_and]
    · rfl
  refine key _ (fun hw => ?_) ha
  split at hw
  · assumption
  · cases hw

theorem frame_low (hw : World u s0) (k : Nat) : (bot u s0 + BitVec.ofNat 64 k).toNat % 16 = k % 16 := by
  have h : (bot u s0).toNat % 2 ^ 4 = 0 := bot_low hw (Nat.le_refl 4)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem frame_held {rbase : Nat → BitVec 64} {ρ : Env} {st : St} {s : State} {rt : Reg} {w : Width} {k : Nat} (hr : RegsOk ρ s0 (bot u s0) st.regs s rbase)
    (hn : rdE st rt w = none) (hk : getR st.regs rt.toNat = .frame k) : gpr s rt.toNat = bot u s0 + BitVec.ofNat 64 k := by
  have h31 : rt ≠ 31#5 := fun h => by
    unfold rdE at hn
    rw [ite_eq_left h] at hn
    cases hn
  have hv := (hr rt.toNat (toNat_lt h31)).1
  rw [hk] at hv
  exact hv

theorem near_ok (hw : World u s0) {rbase : Nat → BitVec 64} {ρ : Env} {st : St} {s : State} {rt : Reg} {w : Width} {a : E}
    (hr : RegsOk ρ s0 (bot u s0) st.regs s rbase) (ha : nearE st rt w = some a) : (s.readGpr rt w == 0#64) = (a.ev ρ w == 0#w.bits) := by
  unfold nearE at ha
  split at ha
  · rename_i e he
    cases ha
    rw [rdE_ok hr he, beq_zx]
  · rename_i hn
    split at ha
    · rename_i k hk
      split at ha
      · cases ha
      · rename_i h0
        cases ha
        have hb := frame_low hw k
        rw [readGpr_eq, frame_held hr hn hk, beq_zx]
        generalize bot u s0 + BitVec.ofNat 64 k = v at hb
        have h1 : (of64 w v == 0#w.bits) = false := by
          rw [beq_eq_false_iff_ne]
          intro h
          have h2 := congrArg BitVec.toNat h
          cases w
          · change (v.setWidth 32).toNat = 0 at h2
            rw [BitVec.toNat_setWidth] at h2
            omega
          · change v.toNat = 0 at h2
            omega
        have h3 : ((E.lit (k % 16)).ev ρ w == 0#w.bits) = false := by
          rw [beq_eq_false_iff_ne]
          intro h
          have h2 := congrArg BitVec.toNat h
          cases w
          · change (BitVec.ofNat 32 (k % 16)).toNat = 0 at h2
            rw [BitVec.toNat_ofNat] at h2
            omega
          · change (BitVec.ofNat 64 (k % 16)).toNat = 0 at h2
            rw [BitVec.toNat_ofNat] at h2
            omega
        rw [h1, h3]
    · cases ha

theorem near_bit_ok (hw : World u s0) {rbase : Nat → BitVec 64} {ρ : Env} {st : St} {s : State} {rt : Reg} {b : BitVec 6} {a : E}
    (hr : RegsOk ρ s0 (bot u s0) st.regs s rbase) (ha : nearBit st rt (if b.toNat < 32 then Width.w else Width.x) b.toNat = some a) :
    (a.ev ρ (if b.toNat < 32 then Width.w else Width.x)).getLsbD b.toNat = (s.readGpr rt .x).getLsbD b.toNat := by
  unfold nearBit at ha
  split at ha
  · rename_i e he
    cases ha
    exact bit_ok hr he
  · rename_i hn
    split at ha
    · rename_i k hk
      split at ha
      · rename_i h4
        cases ha
        have hb := frame_low hw k
        rw [show s.readGpr rt .x = gpr s rt.toNat from readGpr_eq s rt .x, frame_held hr hn hk, ite_eq_left (by omega : b.toNat < 32)]
        change (BitVec.ofNat 32 (k % 16)).getLsbD b.toNat = _
        rw [BitVec.getLsbD_ofNat, decide_eq_true (by omega : b.toNat < 32), Bool.true_and, ← hb, BitVec.getLsbD, show (16 : Nat) = 2 ^ 4 from rfl,
          Nat.testBit_mod_two_pow, decide_eq_true h4, Bool.true_and]
      · cases ha
    · cases ha

theorem instr_ok (hu : Setup img base callee u C s0) {k : Nat → St → Res} (hk : Cont u base C s0 k)
    {ρ : Env} {st : St} {m : Mem} {s : State} {pc : Nat} {i : Instr} {p : Prog} {w : BitVec 32}
    (h : instrI u pc st i k = .ok p) (hr : Rel u s0 ρ st m s) (hpc : s.pc = pcOf base pc) (hs : step s = execInstr s w i) :
    Out u base C s0 1 ρ st.n m p s := by
  have hcore := hr.core ρ (Agree.refl _ _)
  cases i
  case ret rn => exact ret_ok hu h hr hs
  case b imm =>
    simp only [instrI] at h
    split at h
    · rename_i t ht
      refine Out.after (a := 1) (one hs) (hk t st p ρ m _ h (hr.pc _) ?_) fun F => rfl
      show s.pc + _ = _
      rw [hpc, target_ok ht]
    · cases h
  case bCond c imm =>
    refine branch_ok (b := Nzcv.condHolds c s.nzcv) hk h hr hpc (fun g hg => known_ok hcore.fl hg) hs
  case cbz w' rt imm =>
    refine branch_ok (b := s.readGpr rt w' == 0#64) hk h hr hpc (fun g hg => ?_) hs
    simp only [Option.map_eq_some_iff] at hg
    obtain ⟨a, ha, rfl⟩ := hg
    rw [near_ok hu.world hcore.regs ha]
    rfl
  case cbnz w' rt imm =>
    refine branch_ok (b := s.readGpr rt w' != 0#64) hk h hr hpc (fun g hg => ?_) hs
    simp only [Option.map_eq_some_iff] at hg
    obtain ⟨a, ha, rfl⟩ := hg
    rw [bne, near_ok hu.world hcore.regs ha]
    rfl
  case tbz rt b imm =>
    refine branch_ok (b := !(s.readGpr rt .x).getLsbD b.toNat) hk h hr hpc (fun g hg => ?_) hs
    simp only [Option.map_eq_some_iff] at hg
    obtain ⟨a, ha, rfl⟩ := hg
    show (!(a.ev ρ _).getLsbD b.toNat) = _
    rw [near_bit_ok hu.world hcore.regs ha]
  case tbnz rt b imm =>
    refine branch_ok (b := (s.readGpr rt .x).getLsbD b.toNat) hk h hr hpc (fun g hg => ?_) hs
    simp only [Option.map_eq_some_iff] at hg
    obtain ⟨a, ha, rfl⟩ := hg
    exact near_bit_ok hu.world hcore.regs ha
  case pac kd =>
    cases kd
    case bti t | paciasp | autiasp =>
      have h1 : runN 1 s = some (advance s) := by
        simp only [runN, next1, hs, execInstr, Option.bind_some]
      refine Out.after (a := 1) h1 (hk (pc + 1) st p ρ m _ h (hr.pc _) ?_) fun F => rfl
      show s.pc + 4#64 = _
      rw [hpc, pc_next]
    all_goals
      refine rest_ok hu hk ?_ hr hpc hs
      exact h
  all_goals
    refine rest_ok hu hk ?_ hr hpc hs
    exact h

theorem getR_map (f : Nat → RV) (l : List Nat) (k : Nat) (b : List (Nat × RV)) (h : k ∈ l) :
    getR ((l.map fun r => (r, f r)) ++ b) k = f k := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [List.map_cons, List.cons_append, getR]
    split
    · rename_i e; rw [e]
    · rename_i e
      rw [List.mem_cons] at h
      rcases h with rfl | h
      · exact absurd rfl e
      · exact ih h

theorem getR_map_none (f : Nat → RV) (l : List Nat) (k : Nat) (b : List (Nat × RV)) (h : k ∉ l) :
    getR ((l.map fun r => (r, f r)) ++ b) k = getR b k := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.mem_cons, not_or] at h
    simp only [List.map_cons, List.cons_append, getR]
    rw [ite_eq_right (fun e => h.1 e.symm)]
    exact ih h.2

theorem havoc_held {keep : List Nat} {regs : List (Nat × RV)} {k : Nat} (h : getR (havoc keep regs) (k + 128) = .init k) :
    getR regs (k + 128) = .init k ∧ k ∈ keep ∧ k ≠ 30 := by
  unfold havoc at h
  rw [getR_map_none] at h
  · unfold heldIn at h
    rw [getR_filter fun a => Nat.ble 128 a && Nat.blt a 256 && a != 158 && keep.contains (a - 128)] at h
    split at h
    · rename_i hq
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem, Nat.add_sub_cancel] at hq
      exact ⟨h, hq.2, by omega⟩
    · simp only [RV.init.injEq] at h
      omega
  · simp only [List.mem_append, List.mem_range, List.mem_map, not_or, not_exists, not_and]
    exact ⟨by omega, fun a ha => by omega⟩

theorem havoc_cap {keep : List Nat} {regs : List (Nat × RV)} {k b : Nat} : getR (havoc keep regs) (k + 256) ≠ .low (.lit b) := by
  intro h
  unfold havoc at h
  rw [getR_map_none] at h
  · unfold heldIn at h
    rw [getR_filter fun a => Nat.ble 128 a && Nat.blt a 256 && a != 158 && keep.contains (a - 128)] at h
    split at h
    · rename_i hq
      simp only [Bool.and_eq_true] at hq
      have := Nat.le_of_ble_eq_true hq.1.1.2
      omega
    · cases h
  · simp only [List.mem_append, List.mem_range, List.mem_map, not_or, not_exists, not_and]
    exact ⟨by omega, fun a ha => by omega⟩

theorem callArgs_ok {ρ : Env} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s)
    (hv : VecOk ρ s0 st.regs s) {locs : List Nat} {ws : List Width} {j : Nat} {as : List (Width × E)}
    (h : callArgs st locs ws j = some as) :
    as.map Prod.fst = ws ∧ ∀ i v, (argVals ρ as)[i]? = some v →
      ArgAt s (locs.getD (j + i) (j + i)) v ∧ (locs.getD (j + i) (j + i) < 30 ∨ 64 ≤ locs.getD (j + i) (j + i)) := by
  induction ws generalizing j as with
  | nil =>
    cases h
    exact ⟨rfl, fun i v hi => by simp [argVals] at hi⟩
  | cons w ws ih =>
    simp only [callArgs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨e, he, es, h1, rfl⟩ := h
    obtain ⟨h2, h3⟩ := ih h1
    refine ⟨by simp only [List.map_cons, h2], fun i v hi => ?_⟩
    cases i with
    | zero =>
      simp only [argVals, List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact rdK_ok hr hv he
    | succ i =>
      have h6 := h3 i v (by simpa [argVals] using hi)
      rwa [show j + 1 + i = j + (i + 1) by omega] at h6

theorem res_ok {ρ : Env} {bt : BitVec 64} {n : Nat} {t : State} {w : Width} {r : BitVec w.bits} (h : ResAt t w r)
    (hn : ρ n = Val.mk w r) : RVok ρ s0 bt (resRV n w) (gpr t 0) := by
  have hv := var_ev hn
  cases w
  · show (gpr t 0).setWidth 32 = _
    rw [show (gpr t 0).setWidth 32 = r from h, ← hv.2]
    exact (of64_zx .w _).symm
  · show gpr t 0 = _ ∧ _
    rw [show gpr t 0 = r from h]
    exact hv

theorem lowOf_ok {ρ : Env} {rv : RV} {v v' : BitVec 128} (h : v'.setWidth 64 = v.setWidth 64) (hv : VOk ρ s0 rv v) :
    VOk ρ s0 (lowOf rv) v' := by
  cases rv with
  | full e =>
    cases e with
    | lit n =>
      show v'.setWidth 64 = BitVec.ofNat 64 (n % 2 ^ 64)
      rw [h, show v = BitVec.ofNat 128 n from hv, nat_mod_ofNat 128 64 (by decide)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod]
    | _ => trivial
  | low e => exact h.trans hv
  | init k => exact h.trans hv
  | frame k => trivial
  | ptr k s e => trivial
  | page i => trivial
  | roPage _ _ _ => trivial
  | ro _ _ => trivial
  | gpage _ _ => trivial
  | quad _ _ => trivial
  | spot _ => trivial
  | junk => trivial

theorem fres_ok {ρ : Env} {n : Nat} {t : State} {w : Width} {r : BitVec w.bits} {v : BitVec 128}
    (hv : v.setWidth 64 = low64 t 0) (h : ResAt t w r true) (hn : ρ n = Val.mk w r) : VOk ρ s0 (fresRV n w) v := by
  cases w
  · trivial
  · show v.setWidth 64 = (ρ n).at64
    rw [hv, hn]
    exact h

theorem enter_ok (hu : Setup img base callee u C s0) {ρ : Env} {st : St} {s s1 : State} {g : Nat} {c : Callee} {as : List (Width × E)}
    (hcore : Core u ρ s0 st s) (hc : u.callees[g]? = some c) (hsp : st.sp % 16 = 0) (hdep : c.sig.depth ≤ st.sp)
    (has : callArgs st c.sig.locs c.sig.args 0 = some as) (hpc : s1.pc = callee g) (hal : (callee g).toNat % 4 = 0)
    (hmem : s1.mem = s.mem) (hse : s1.sp = s.sp) (hvr : s1.vregs = s.vregs) (gne : ∀ r, r ≠ 30 → gpr s1 r = gpr s r) :
    (∀ a, InStack s1.sp c.sig.depth a → ∃ i, i < st.sp ∧ a = bot u s0 + BitVec.ofNat 64 i) ∧
      (∀ r, (if c.total then fun as => some (C.t c.sig.ret g as) else C.p c.sig.ret g) (argVals ρ as) = some r →
        Returns c.sig.depth c.sig.keep c.sig.ret s1 r c.sig.fret) ∧
      (c.sig.exact = true → (if c.total then fun as => some (C.t c.sig.ret g as) else C.p c.sig.ret g) (argVals ρ as) = none → Forever s1) := by
  have hdl := hu.world.depthLt
  have hle := hcore.spLe
  have hspe : s1.sp = bot u s0 + BitVec.ofNat 64 st.sp := hse.trans hcore.sp
  have hbot : bottom s1.sp c.sig.depth = bot u s0 + BitVec.ofNat 64 (st.sp - c.sig.depth) := by
    unfold bottom
    rw [hspe, show st.sp = (st.sp - c.sig.depth) + c.sig.depth by omega, ← ofNat_add64, ← BitVec.add_assoc,
      BitVec.add_sub_cancel, show st.sp - c.sig.depth + c.sig.depth - c.sig.depth = st.sp - c.sig.depth by omega]
  have hin (a : BitVec 64) (ha : InStack s1.sp c.sig.depth a) :
      ∃ i, i < st.sp ∧ a = bot u s0 + BitVec.ofNat 64 i := by
    unfold InStack at ha
    rw [hbot] at ha
    refine ⟨st.sp - c.sig.depth + (a - (bot u s0 + BitVec.ofNat 64 (st.sp - c.sig.depth))).toNat, by omega, ?_⟩
    rw [← add_off]
    exact add_of_sub _ _
  have hsub (a : BitVec 64) (ha : InStack s1.sp c.sig.depth a) : InStack s0.sp u.sig.depth a := by
    obtain ⟨i, hi, rfl⟩ := hin a ha
    exact inStack hu.world (by omega)
  have hpre : Pre img (callee g) c.sig.depth s1 := by
    refine ⟨hpc, hal, ?_, fun a b ha => ?_, fun a b ha hi => ?_, fun a ha => ?_⟩
    · have h4 := hu.world.spAl
      have h5 := hu.world.depthAl
      rw [hspe]
      unfold bot bottom
      rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · rw [hmem]; exact loaded hu hcore a b ha
    · exact hu.apart a b ha (hsub a hi)
    · rw [hmem]; exact hcore.mapped a (hu.world.stack a (hsub a ha))
  obtain ⟨a1, a2⟩ := callArgs_ok hcore.regs hcore.vec has
  have hlow (r : Nat) : low64 s1 r = low64 s r := by
    unfold low64 vreg
    rw [hvr]
  have hargs : ArgsAt s1 (argVals ρ as) c.sig.locs := by
    intro i v hi
    obtain ⟨h4, h5⟩ := a2 i v hi
    rw [show 0 + i = i by omega] at h4 h5
    generalize c.sig.locs.getD i i = key at h4 h5 ⊢
    have h6 : keyReg s1 key = keyReg s key := by
      rcases h5 with h5 | h5
      · rw [keyReg_lt _ (by omega), keyReg_lt _ (by omega)]
        exact gne key (by omega)
      · rw [keyReg_ge _ h5, keyReg_ge _ h5]
        exact hlow _
    cases v <;> simp only [ArgAt, h6] at h4 ⊢ <;> exact h4
  exact ⟨hin, hu.calls g c hc s1 (argVals ρ as) hpre (by rw [argVals_wd, a1]) hargs⟩

theorem callI_ok (hu : Setup img base callee u C s0) {k : Nat → St → Res} (hk : Cont u base C s0 k)
    {ρ : Env} {st : St} {m : Mem} {s : State} {pc g : Nat} {p : Prog} {data : Nat → BitVec 64}
    (h : callI u pc st g (k (pc + 1)) = .ok p) (hr : Rel u s0 ρ st m s) (hpc : s.pc = pcOf base pc)
    (hslot : SlotAt img callee data (pcOf base pc) (.call g)) : Out u base C s0 1 ρ st.n m p s := by
  have hcore := hr.core ρ (Agree.refl _ _)
  have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
  obtain ⟨w, imm, h1, h2, h3⟩ := hslot
  have hload := word_loaded h1 (loaded hu hcore)
  rw [← hpc] at hload h3
  have hs := next1_word hal hload h2
  unfold callI at h
  split at h
  · cases h
  · rename_i c hc
    split at h
    · rename_i hcond
      obtain ⟨hsp, hdep, hzone, hex⟩ := hcond
      split at h
      · cases h
      · rename_i as has
        obtain ⟨q, hq, rfl⟩ := map_ok h
        have hdl := hu.world.depthLt
        have hle := hcore.spLe
        generalize hs1 : (s.writeGpr Reg.lr .x (s.pc + 4#64)).setPc (callee g) = s1
        have hstep : runN 1 s = some s1 := by
          refine one (hs.trans ?_)
          show StepOut.next ((s.writeGpr Reg.lr .x (s.pc + 4#64)).setPc (s.pc + (imm.signExtend 64 <<< 2))) = _
          rw [h3, hs1]
        have g30 : gpr s1 30 = s.pc + 4#64 := by
          rw [← hs1]
          exact gpr_write_self s 30#5 .x _ (by decide)
        have gne (r : Nat) (hr30 : r ≠ 30) : gpr s1 r = gpr s r := by
          rw [← hs1]
          exact gpr_write_ne s 30#5 .x _ r hr30
        have hmem : s1.mem = s.mem := by rw [← hs1]; exact write_mem _ _ _ _
        have hspe : s1.sp = bot u s0 + BitVec.ofNat 64 st.sp := by
          rw [← hcore.sp, ← hs1]; exact write_sp _ _ _ _
        have hvr : s1.vregs = s.vregs := by rw [← hs1]; exact write_vregs _ _ _ _
        have hlow (r : Nat) : low64 s1 r = low64 s r := by
          unfold low64 vreg
          rw [hvr]
        obtain ⟨hin, m1, m2⟩ := enter_ok hu hcore hc hsp hdep has (by rw [← hs1]; rfl) (by
          rw [← h3, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
          omega) hmem (by rw [← hs1]; exact write_sp _ _ _ _) hvr gne
        have hsub (a : BitVec 64) (ha : InStack s1.sp c.sig.depth a) : InStack s0.sp u.sig.depth a := by
          obtain ⟨i, hi, rfl⟩ := hin a ha
          exact inStack hu.world (by omega)
        have hhigh (i : Nat) (h1 : st.sp ≤ i) (h2 : i < 2 ^ 64) : ¬ InStack s1.sp c.sig.depth (bot u s0 + BitVec.ofNat 64 i) := by
          intro ha
          obtain ⟨j, hj, e⟩ := hin _ ha
          exact at_ne h2 (by omega) (by omega) e
        have fin (r : BitVec c.sig.ret.bits) (hret : Returns c.sig.depth c.sig.keep c.sig.ret s1 r c.sig.fret) (p : Prog)
            (hrun : ∀ F : Blocks u.sig.ret, p.run C F st.n ρ m =
              q.run C F (st.n + 1) (ρ.set st.n (Val.mk c.sig.ret r)) m) : Out u base C s0 1 ρ st.n m p s := by
          obtain ⟨j, t, r1, r2, r3⟩ := hret
          have hrun2 : runN (1 + j) s = some t := by rw [runN_of hstep j]; exact r1
          have hgo := hk (pc + 1) (afterCall st c.sig) q (ρ.set st.n (Val.mk c.sig.ret r)) m t hq ?_ ?_
          · have := Out.after hrun2 hgo hrun
            rcases this with ⟨k', t', b1, b2⟩ | b1
            · exact .inl ⟨k', t', by omega, b2⟩
            · exact .inr b1
          · refine ⟨fun ρ' hρ => ?_, fun o b ho => ?_⟩
            · obtain ⟨hag, hn⟩ := Agree.set hρ
              have hc' := hr.core ρ' hag
              have hheld (k : Nat) (h : getR (afterCall st c.sig).regs (k + 128) = .init k) :
                  getR st.regs (k + 128) = .init k ∧ k ∈ c.sig.keep ∧ k ≠ 30 := by
                unfold afterCall at h
                dsimp only at h
                split at h
                · exact havoc_held (getR_held _ _ _ _ (by omega) h).1
                · exact havoc_held (getR_held _ _ _ _ (by omega) h).1
              have hcap (k b : Nat) : getR (afterCall st c.sig).regs (k + 256) ≠ .low (.lit b) := by
                intro h
                unfold afterCall at h
                dsimp only at h
                split at h
                · exact havoc_cap (getR_cap _ _ _ _ _ (by omega) h).1
                · exact havoc_cap (getR_cap _ _ _ _ _ (by omega) h).1
              refine ⟨fun r' hr' => ⟨?_, fun hh => ?_, fun b hh => absurd hh (hcap r' b)⟩, fun _ _ hx => (by cases hx), fun r' => ⟨?_, fun hh => ?_, fun b hh => absurd hh (hcap (vkey r') b)⟩, ?_, hc'.spLe, fun d hd => ?_, fun a ha => ?_, fun a ha => ?_⟩
              · have hold : RVok ρ' s0 (bot u s0) (getR (havoc c.sig.keep st.regs) r') (gpr t r') := by
                  unfold havoc
                  rw [getR_map _ _ _ _ (List.mem_append_left _ (List.mem_range.2 hr')), ite_eq_left (by omega)]
                  split
                  · rename_i hkeep
                    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at hkeep
                    rw [r3.regs r' hkeep.2, gne r' hkeep.1]
                    exact (hc'.regs r' hr').1
                  · trivial
                show RVok _ _ _ (getR (afterCall st c.sig).regs r') _
                unfold afterCall
                dsimp only
                cases hf : c.sig.fret
                · rw [ite_eq_right Bool.false_ne_true, getR_put _ _ _ _ (by omega)]
                  rw [hf] at r2
                  by_cases h0 : r' = 0
                  · subst h0
                    rw [ite_eq_left ⟨rfl, by decide⟩]
                    exact res_ok r2 hn
                  · rw [ite_eq_right (fun c => h0 c.1)]
                    exact hold
                · rw [ite_eq_left rfl, getR_put _ _ _ _ (by omega), ite_eq_right (by omega)]
                  exact hold
              · obtain ⟨h9, h10, h11⟩ := hheld r' hh
                rw [r3.regs r' h10, gne r' h11]
                exact (hc'.regs r' hr').2.1 h9
              · have hold : VOk ρ' s0 (getR (havoc c.sig.keep st.regs) (vkey r')) (vreg t r') := by
                  unfold havoc
                  have h64 : 64 ≤ vkey r' ∧ vkey r' < 96 := by unfold vkey; omega
                  have hm : vkey r' ∈ List.range 31 ++ (List.range 32).map (64 + ·) :=
                    List.mem_append_right _ (List.mem_map.2 ⟨r'.toNat, List.mem_range.2 (by omega), rfl⟩)
                  rw [getR_map _ _ _ _ hm, ite_eq_right (by omega)]
                  split
                  · rename_i hkeep
                    rw [List.contains_iff_mem] at hkeep
                    have h7 := r3.fregs _ hkeep h64.1 h64.2
                    rw [hlow, low64_key, low64_key] at h7
                    exact lowOf_ok h7 (hc'.vec r').1
                  · trivial
                show VOk _ _ (getR (afterCall st c.sig).regs (vkey r')) _
                unfold afterCall
                dsimp only
                cases hf : c.sig.fret
                · rw [ite_eq_right Bool.false_ne_true, getR_put _ _ _ _ (by unfold vkey; omega), ite_eq_right (by unfold vkey; omega)]
                  exact hold
                · rw [ite_eq_left rfl, getR_put _ _ _ _ (by unfold vkey; omega)]
                  rw [hf] at r2
                  by_cases h0 : vkey r' = 64
                  · rw [ite_eq_left ⟨h0, by omega⟩]
                    have h8 : (vreg t r').setWidth 64 = low64 t 0 := by
                      rw [← low64_key, h0]
                    exact fres_ok h8 r2 hn
                  · rw [ite_eq_right (fun c => h0 c.1)]
                    exact hold
              · obtain ⟨h9, h10, _⟩ := hheld _ hh
                have h7 := r3.fregs _ h10 (by unfold vkey; omega) (by unfold vkey; omega)
                rw [hlow, low64_key, low64_key] at h7
                exact h7.trans ((hc'.vec r').2.1 h9)
              · rw [r3.sp]; exact hspe
              · have hd : d ∈ st.cells.filter fun c => decide (st.sp ≤ c.off) := hd
                rw [List.mem_filter, decide_eq_true_eq] at hd
                obtain ⟨⟨x, h4, h5⟩, h6, h7⟩ := hc'.cells d hd.1
                refine ⟨⟨x, h4, fun i hi => ?_⟩, h6, h7⟩
                rw [r3.mem _ (hhigh _ (by omega) (by omega)), hmem]
                exact h5 i hi
              · rw [r3.mem a (fun hi => ha (hsub a hi)), hmem]
                exact hc'.out a ha
              · exact r3.mapped a (by rw [hmem]; exact hc'.mapped a ha)
            · obtain ⟨h4, h5⟩ := hr.zone o b ho
              refine ⟨h4, ?_⟩
              have h6 : o = BitVec.ofNat 64 o.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
              have h7 : bot u s0 + BitVec.ofNat 64 u.lo + o = bot u s0 + BitVec.ofNat 64 (u.lo + o.toNat) := by
                rw [← add_off, ← h6]
              have h8 := hu.world.zoneLe
              rw [r3.mem _ (by rw [h7]; exact hhigh _ (by omega) (by omega)), hmem]
              exact h5
          · rw [r3.pc, g30, hpc, pc_next]
        cases htot : c.total
        · rw [htot] at m1 m2
          simp only [Bool.false_eq_true, ite_false] at m1 m2 ⊢
          cases hden : C.p c.sig.ret g (argVals ρ as) with
          | none =>
            right
            refine ⟨fun F => ?_, fun hx => forever_of hstep (m2 (hex hx) hden)⟩
            simp only [Prog.run, onTop_eq, hden, Option.bind_none]
          | some r =>
            refine fin r (m1 r hden) _ fun F => ?_
            simp only [Prog.run, onTop_eq, hden, Option.bind_some]
        · rw [htot] at m1
          simp only [ite_true] at m1 ⊢
          refine fin _ (m1 _ rfl) _ fun F => ?_
          simp only [Prog.run, onTop_eq]
    · cases h

theorem page_ok (hu : Setup img base callee u C s0) {k : Nat → St → Res} (hk : Cont u base C s0 k)
    {ρ : Env} {st : St} {m : Mem} {s : State} {pc key : Nat} {rd : Reg} {p : Prog} {data : Nat → BitVec 64}
    (h : k (pc + 1) { st with regs := putR st.regs rd.toNat (.page pc) } = .ok p) (hr : Rel u s0 ρ st m s)
    (hpc : s.pc = pcOf base pc) (hslot : SlotAt img callee data (pcOf base pc) (.page rd key)) : Out u base C s0 1 ρ st.n m p s := by
  have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
  obtain ⟨w, imm, h1, h2, _⟩ := hslot
  have hload := word_loaded h1 (loaded hu (hr.core ρ (Agree.refl _ _)))
  rw [← hpc] at hload
  have hval : pageAt s0 pc = pageOf s.pc + (imm.signExtend 64 <<< 12) := by
    unfold pageAt
    rw [hu.entry, word_loaded h1 hu.code, Option.bind_some, h2, hpc]
  refine goes_ok hk (next1_word hal hload h2) (write_pc _ _ _ _) hpc
    ⟨_, ρ, p, m, h, ⟨fun ρ' hρ => ?_, hr.zone.of_mem (write_mem _ _ _ _)⟩, fun _ _ => rfl⟩
  have hcore := hr.core ρ' hρ
  refine hcore.of_same ?_ ?_ (hcore.vec.put (write_vregs _ _ _ _) _ _) ((write_sp _ _ _ _).trans hcore.sp) hcore.spLe
    (write_mem _ _ _ _) rfl
  · exact regs_put hcore.regs (fun _ => hval.symm) (fun k => gpr_write _ _ _ _ _)
  · show FlagsNz _ _ (s.writeGpr _ _ _).nzcv
    rw [write_nzcv]
    exact hcore.fl

theorem page_low (a : BitVec 64) : pageOf a + (a &&& 0xfff#64) = a := by
  unfold pageOf
  rw [BitVec.add_eq_or_of_and_eq_zero]
  · rw [← BitVec.and_or_distrib_left]
    show a &&& BitVec.allOnes 64 = a
    exact BitVec.and_allOnes
  · rw [BitVec.and_assoc, ← BitVec.and_assoc (~~~0xfff#64), BitVec.and_comm (~~~0xfff#64), BitVec.and_assoc a]
    simp

theorem page_base (hu : Setup img base callee u C s0) {data : Nat → BitVec 64} (hpl : Placed img base u.code callee data)
    {ρ : Env} {st : St} {s : State} (hcore : Core u ρ s0 st s) {rn : Reg} {i key : Nat} (hreg : pgOf (getR st.regs rn.toNat) = some i)
    (hkey : pageKey u i = some key) (hrn : rn ≠ 31#5) : s.readGprSp rn .x = pageOf (data key) := by
  have hrn' : rn.toNat < 31 := by
    have h5 : rn.toNat ≠ 31 := fun c => hrn (BitVec.eq_of_toNat_eq c)
    have := rn.isLt
    omega
  have hpage : pageAt s0 i = pageOf (data key) := by
    unfold pageKey at hkey
    split at hkey
    · rename_i rd k' hs
      cases hkey
      obtain ⟨w', imm', g1, g2, g3⟩ := hpl i _ hs
      unfold pageAt
      rw [hu.entry, word_loaded g1 hu.code, Option.bind_some, g2]
      exact g3
    · cases hkey
  have h5 := (hcore.regs rn.toNat hrn').1
  have h6 : gpr s rn.toNat = pageAt s0 i := by
    unfold pgOf at hreg
    split at hreg <;> rename_i hv <;> first | (cases hreg; rw [hv] at h5; exact h5) | cases hreg
  rw [← hpage, ← h6]
  unfold State.readGprSp gpr
  rw [dite_eq_left hrn', dite_eq_left hrn']
  rfl

theorem dataD_step (hu : Setup img base callee u C s0) {data : Nat → BitVec 64} (hpl : Placed img base u.code callee data)
    (hval : Holds img u.data data) {ρ : Env} {st : St} {m : Mem} {s : State} {pc key i : Nat} {rt rn : Reg} {v : BitVec 64}
    (hreg : pgOf (getR st.regs rn.toNat) = some i) (hv : u.data[key]? = some v) (hkey : pageKey u i = some key) (hrn : rn ≠ 31#5)
    (hr : Rel u s0 ρ st m s) (hpc : s.pc = pcOf base pc) (hslot : SlotAt img callee data (pcOf base pc) (.loadD rt rn key)) :
    ∃ s', runN 1 s = some (advance s') ∧ s'.pc = s.pc ∧ s'.mem = s.mem ∧ Rel u s0 ρ { st with regs := putR st.regs (vkey rt) (.full (.lit v.toNat)) } m s' := by
  have hcore := hr.core ρ (Agree.refl _ _)
  have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
  obtain ⟨w, imm, h1, h2, h3, h4⟩ := hslot
  have hload := word_loaded h1 (loaded hu hcore)
  rw [← hpc] at hload
  have hbase := page_base hu hpl hcore hreg hkey hrn
  have hread : readMem s .x (data key) = some v := by
    have h5 := ld64_shift img s 0#64 (data key) v (hval key v hv)
      (fun x b hx => by rw [BitVec.zero_add]; exact loaded hu hcore x b hx)
    rwa [BitVec.zero_add] at h5
  have hne : (rn == Reg.sp) = false := beq_eq_false_iff_ne.2 hrn
  have haddr : evalAddr s .x (.unsignedOff rn imm) = .ok (data key, none) := by
    simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, hbase]
    rw [show imm.setWidth 64 <<< MemWidth.scale .x = data key &&& 0xfff#64 from h4, page_low]
  have hexec : execDM s (.ldr rt (.unsignedOff rn imm)) = some (advance (putD s rt v)) := by
    simp only [execDM, haddr, hread, Option.map_some]
    rfl
  have hlit (ρ' : Env) : VOk ρ' s0 (.full (.lit v.toNat)) (v.setWidth 128) := by
    show v.setWidth 128 = BitVec.ofNat 128 v.toNat
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hrel : Rel u s0 ρ { st with regs := putR st.regs (vkey rt) (.full (.lit v.toNat)) } m (putD s rt v) :=
    ⟨fun ρ' hρ => dreg_write (hr.core ρ' hρ) rt (hlit ρ') st.n, hr.zone.of_mem rfl⟩
  exact ⟨_, next1_dm hal hload h2 h3 hexec, rfl, rfl, hrel⟩

theorem dataQ_step (hu : Setup img base callee u C s0) {data : Nat → BitVec 64} (hpl : Placed img base u.code callee data)
    (hval : Holds img u.data data) {ρ : Env} {st : St} {m : Mem} {s : State} {pc key i : Nat} {rt rn : Reg} {lo hi : BitVec 64}
    (hreg : pgOf (getR st.regs rn.toNat) = some i) (hlo : u.data[key]? = some lo) (hhi : u.data[key + 1]? = some hi) (hkey : pageKey u i = some key) (hrn : rn ≠ 31#5)
    (hr : Rel u s0 ρ st m s) (hpc : s.pc = pcOf base pc) (hslot : SlotAt img callee data (pcOf base pc) (.loadQ rt rn key)) :
    ∃ s', runN 1 s = some (advance s') ∧ s'.pc = s.pc ∧ s'.mem = s.mem ∧ Rel u s0 ρ { st with regs := putR st.regs (vkey rt) (.full (.lit (hi ++ lo).toNat)) } m s' := by
  have hcore := hr.core ρ (Agree.refl _ _)
  have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
  obtain ⟨w, off, h1, h2, h3, h4, h5, h6⟩ := hslot
  have hload := word_loaded h1 (loaded hu hcore)
  rw [← hpc] at hload
  have hbase := page_base hu hpl hcore hreg hkey hrn
  have hread {a v : BitVec 64} (ha : dwordAt img a = some v) : readMem s .x a = some v := by
    have h5 := ld64_shift img s 0#64 a v ha (fun x b hx => by rw [BitVec.zero_add]; exact loaded hu hcore x b hx)
    rwa [BitVec.zero_add] at h5
  have hne : (rn == Reg.sp) = false := beq_eq_false_iff_ne.2 hrn
  have hadd : s.readGprSp rn .x + off = data key := by rw [hbase, h5, page_low]
  have hexec : execV s (.ldq rt rn off) = some (advance (putQ s rt (hi ++ lo))) := by
    unfold execV
    dsimp only
    rw [hne, Bool.false_and, ite_eq_right Bool.false_ne_true, hadd, hread (hval key lo hlo), ← h6, hread (hval (key + 1) hi hhi)]
    rfl
  have hrel : Rel u s0 ρ { st with regs := putR st.regs (vkey rt) (.full (.lit (hi ++ lo).toNat)) } m (putQ s rt (hi ++ lo)) := by
    refine ⟨fun ρ' hρ => ?_, hr.zone.of_mem rfl⟩
    have hc := hr.core ρ' hρ
    exact hc.of_same (regs_vec hc.regs rt fun _ => rfl) hc.fl (hc.vec.set rt (fun _ => rfl) (lit128 _)) hc.sp hc.spLe rfl rfl
  exact ⟨_, next1_vec hal hload h2 h3 h4 hexec, rfl, rfl, hrel⟩

theorem dataI_ok (hu : Setup img base callee u C s0) {data : Nat → BitVec 64} (hpl : Placed img base u.code callee data)
    (hval : Holds img u.data data) {k : Nat → St → Res} (hk : Cont u base C s0 k)
    {ρ : Env} {st : St} {m : Mem} {s : State} {pc key : Nat} {rt rn : Reg} {p : Prog}
    (h : dataI u pc st rt rn key (k (pc + 1)) = .ok p) (hr : Rel u s0 ρ st m s) (hpc : s.pc = pcOf base pc)
    (hslot : SlotAt img callee data (pcOf base pc) (.loadD rt rn key)) : Out u base C s0 1 ρ st.n m p s := by
  have hcore := hr.core ρ (Agree.refl _ _)
  have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
  obtain ⟨w, imm, h1, h2, h3, h4⟩ := hslot
  have hload := word_loaded h1 (loaded hu hcore)
  rw [← hpc] at hload
  unfold dataI at h
  split at h
  · rename_i i v hreg hv
    split at h
    · rename_i hc
      obtain ⟨hkey, hrn⟩ := hc
      have hbase := page_base hu hpl hcore hreg hkey hrn
      have hread : readMem s .x (data key) = some v := by
        have h5 := ld64_shift img s 0#64 (data key) v (hval key v hv)
          (fun x b hx => by rw [BitVec.zero_add]; exact loaded hu hcore x b hx)
        rwa [BitVec.zero_add] at h5
      have hne : (rn == Reg.sp) = false := beq_eq_false_iff_ne.2 hrn
      have haddr : evalAddr s .x (.unsignedOff rn imm) = .ok (data key, none) := by
        simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, hbase]
        rw [show imm.setWidth 64 <<< MemWidth.scale .x = data key &&& 0xfff#64 from h4, page_low]
      have hexec : execDM s (.ldr rt (.unsignedOff rn imm)) = some (advance (putD s rt v)) := by
        simp only [execDM, haddr, hread, Option.map_some]
        rfl
      have hlit (ρ' : Env) : VOk ρ' s0 (.full (.lit v.toNat)) (v.setWidth 128) := by
        show v.setWidth 128 = BitVec.ofNat 128 v.toNat
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have hrel : Rel u s0 ρ { st with regs := putR st.regs (vkey rt) (.full (.lit v.toNat)) } m (putD s rt v) :=
        ⟨fun ρ' hρ => dreg_write (hr.core ρ' hρ) rt (hlit ρ') st.n, hr.zone.of_mem rfl⟩
      refine Out.after (a := 1) (next1_dm hal hload h2 h3 hexec) (hk (pc + 1) _ p ρ m _ h (hrel.pc _) ?_) fun _ => rfl
      show s.pc + 4#64 = _
      rw [hpc, pc_next]
    · cases h
  · cases h

theorem dataQ_ok (hu : Setup img base callee u C s0) {data : Nat → BitVec 64} (hpl : Placed img base u.code callee data)
    (hval : Holds img u.data data) {k : Nat → St → Res} (hk : Cont u base C s0 k)
    {ρ : Env} {st : St} {m : Mem} {s : State} {pc key : Nat} {rt rn : Reg} {p : Prog}
    (h : dataQ u pc st rt rn key (k (pc + 1)) = .ok p) (hr : Rel u s0 ρ st m s) (hpc : s.pc = pcOf base pc)
    (hslot : SlotAt img callee data (pcOf base pc) (.loadQ rt rn key)) : Out u base C s0 1 ρ st.n m p s := by
  have hcore := hr.core ρ (Agree.refl _ _)
  have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
  obtain ⟨w, off, h1, h2, h3, h4, h5, h6⟩ := hslot
  have hload := word_loaded h1 (loaded hu hcore)
  rw [← hpc] at hload
  unfold dataQ at h
  split at h
  · rename_i i lo hi hreg hlo hhi
    split at h
    · rename_i hc
      obtain ⟨hkey, hrn⟩ := hc
      have hbase := page_base hu hpl hcore hreg hkey hrn
      have hread {a v : BitVec 64} (ha : dwordAt img a = some v) : readMem s .x a = some v := by
        have h5 := ld64_shift img s 0#64 a v ha (fun x b hx => by rw [BitVec.zero_add]; exact loaded hu hcore x b hx)
        rwa [BitVec.zero_add] at h5
      have hne : (rn == Reg.sp) = false := beq_eq_false_iff_ne.2 hrn
      have hadd : s.readGprSp rn .x + off = data key := by rw [hbase, h5, page_low]
      have hexec : execV s (.ldq rt rn off) = some (advance (putQ s rt (hi ++ lo))) := by
        unfold execV
        dsimp only
        rw [hne, Bool.false_and, ite_eq_right Bool.false_ne_true, hadd, hread (hval key lo hlo), ← h6, hread (hval (key + 1) hi hhi)]
        rfl
      have hrel : Rel u s0 ρ { st with regs := putR st.regs (vkey rt) (.full (.lit (hi ++ lo).toNat)) } m (putQ s rt (hi ++ lo)) := by
        refine ⟨fun ρ' hρ => ?_, hr.zone.of_mem rfl⟩
        have hc := hr.core ρ' hρ
        exact hc.of_same (regs_vec hc.regs rt fun _ => rfl) hc.fl (hc.vec.set rt (fun _ => rfl) (lit128 _)) hc.sp hc.spLe rfl rfl
      refine Out.after (a := 1) (next1_vec hal hload h2 h3 h4 hexec) (hk (pc + 1) _ p ρ m _ h (hrel.pc _) ?_) fun _ => rfl
      show s.pc + 4#64 = _
      rw [hpc, pc_next]
    · cases h
  · cases h

theorem var_self (w : Width) (n : Nat) (ρ : Env) (x : BitVec w.bits) : (E.var w n).ev (ρ.set n (Val.mk w x)) w = x := by
  have h : (ρ.set n (Val.mk w x)) n = Val.mk w x := (Agree.set (Agree.refl _ _)).2
  cases w
  · show ((ρ.set n (Val.mk .w x)) n).at32 = x
    rw [h]
    rfl
  · show ((ρ.set n (Val.mk .x x)) n).at64 = x
    rw [h]
    rfl

theorem tail_ok (hu : Setup img base callee u C s0) {ρ : Env} {st : St} {m : Mem} {s : State} {pc g : Nat} {p : Prog} {data : Nat → BitVec 64}
    (h : tailI u pc st g = .ok p) (hr : Rel u s0 ρ st m s) (hpc : s.pc = pcOf base pc)
    (hslot : SlotAt img callee data (pcOf base pc) (.tail g)) : Out u base C s0 1 ρ st.n m p s := by
  have hcore := hr.core ρ (Agree.refl _ _)
  have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
  obtain ⟨w, imm, h1, h2, h3⟩ := hslot
  have hload := word_loaded h1 (loaded hu hcore)
  rw [← hpc] at hload h3
  have hs := next1_word hal hload h2
  unfold tailI at h
  split at h
  · cases h
  · rename_i c hc
    split at h
    · rename_i hcond
      obtain ⟨hsp, hdep, hex, hlr, hret, hfret, hkeep⟩ := hcond
      split at h
      · cases h
      · rename_i as has
        have hstep : runN 1 s = some (s.setPc (callee g)) := by
          refine one (hs.trans ?_)
          rw [← h3]
          rfl
        have hsp16 : st.sp % 16 = 0 := by rw [hsp]; exact hu.world.depthAl
        have ha4 : (callee g).toNat % 4 = 0 := by
          rw [← h3, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
          omega
        obtain ⟨hin, m1, m2⟩ := enter_ok (s1 := s.setPc (callee g)) hu hcore hc hsp16 hdep has rfl ha4 rfl rfl rfl fun _ _ => rfl
        have fin (r : BitVec c.sig.ret.bits) (hret' : Returns c.sig.depth c.sig.keep c.sig.ret (s.setPc (callee g)) r c.sig.fret) (q : Prog)
            (hrun : ∀ F : Blocks u.sig.ret, q.run C F st.n ρ m =
              (Prog.ret (.var c.sig.ret st.n)).run C F (st.n + 1) (ρ.set st.n (Val.mk c.sig.ret r)) m) : Out u base C s0 1 ρ st.n m q s := by
          obtain ⟨j, t, r1, r2, r3⟩ := hret'
          have hpost : Post u.sig.depth u.sig.keep s0 t := by
            have hk (r : Nat) (hr' : r ∈ u.sig.keep) :
                r ∈ c.sig.keep ∧ (getR st.regs r = .init r ∨ getR st.regs (r + 128) = .init r) := by
              have := List.all_eq_true.1 hkeep r hr'
              simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] using this
            refine ⟨?_, ?_, fun r hr' => ?_, fun r hr' h64 h96 => ?_, fun a ha => ?_, fun a ha => ?_⟩
            · exact r3.pc.trans (kept_ok hcore (.inl hlr)).1
            · rw [r3.sp]
              show s.sp = s0.sp
              rw [hcore.sp, hsp]
              unfold bot bottom
              rw [BitVec.sub_add_cancel]
            · exact (r3.regs r (hk r hr').1).trans (kept_ok hcore (hk r hr').2).1
            · exact (r3.fregs r (hk r hr').1 h64 h96).trans ((kept_ok hcore (hk r hr').2).2 h64 h96)
            · refine (r3.mem a fun hi => ha ?_).trans (hcore.out a ha)
              obtain ⟨i, hi, rfl⟩ := hin a hi
              exact inStack hu.world (by omega)
            · exact r3.mapped a (hcore.mapped a ha)
          refine .inl ⟨1 + j, t, by omega, by rw [runN_of hstep j]; exact r1, .inl ?_⟩
          generalize c.sig.ret = w at hret r r2 hrun
          subst hret
          rw [hfret] at r2
          refine ⟨r, ⟨r2, hpost⟩, fun F => (hrun F).trans ?_⟩
          simp only [Prog.run, var_self]
        cases htot : c.total
        · rw [htot] at m1 m2 h
          simp only [Bool.false_eq_true, ite_false] at m1 m2 h
          cases h
          cases hden : C.p c.sig.ret g (argVals ρ as) with
          | none =>
            right
            refine ⟨fun F => ?_, fun hx => forever_of hstep (m2 (hex hx) hden)⟩
            simp only [Prog.run, onTop_eq, hden, Option.bind_none]
          | some r =>
            refine fin r (m1 r hden) _ fun F => ?_
            simp only [Prog.run, onTop_eq, hden, Option.bind_some]
        · rw [htot] at m1 h
          simp only [ite_true] at m1 h
          cases h
          refine fin _ (m1 _ rfl) _ fun F => ?_
          simp only [Prog.run, onTop_eq]
    · cases h

theorem lift_ok (hu : Setup img base callee u C s0) (f : Nat) : ∀ (first : Bool) (pc : Nat) (st : St) (p : Prog) (ρ : Env) (m : Mem)
    (s : State), lift u (jumpTo u.heads) f first pc st = .ok p → Rel u s0 ρ st m s → s.pc = pcOf base pc →
    Out u base C s0 (if first = true then 1 else 0) ρ st.n m p s := by
  induction f with
  | zero => intro first pc st p ρ m s h; cases h
  | succ f ih =>
    intro first pc st p ρ m s h hr hpc
    have weak {p : Prog} (ho : Out u base C s0 1 ρ st.n m p s) : Out u base C s0 (if first = true then 1 else 0) ρ st.n m p s := by
      rcases ho with ⟨k, t, h1, h2⟩ | h1
      · exact .inl ⟨k, t, by split <;> omega, h2⟩
      · exact .inr h1
    have hk : Cont u base C s0 (lift u (jumpTo u.heads) f false) := fun pc st p ρ m s h hr hpc => ih false pc st p ρ m s h hr hpc
    have hcore := hr.core ρ (Agree.refl _ _)
    obtain ⟨data, hpl, hval⟩ := hu.placed
    unfold lift liftCore at h
    have hheads : u.noRo.heads = u.heads := rfl
    have hcode : u.noRo.code = u.code := rfl
    have hzone : u.noRo.zone = u.zone := rfl
    have hrmap : u.noRo.rmap = [] := rfl
    have hblobs : u.noRo.blobs = [] := rfl
    rw [hheads, hcode] at h
    split at h
    · rename_i j hj
      cases first with
      | true => simp at hj
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hj
        obtain ⟨t, h1, h2⟩ := findHead_ok hj
        rw [Nat.sub_zero] at h1
        subst h2
        exact jump_ok hu h1 h hr hpc
    · split at h
      · cases h
      · rename_i g hg
        exact weak (callI_ok hu hk h hr hpc (hpl pc _ hg))
      · rename_i rd k' hg
        have hpg : pageRV u.noRo pc k' = .page pc := by simp [pageRV, hrmap, lookupRMap]
        rw [hpg] at h
        exact weak (page_ok hu hk h hr hpc (hpl pc _ hg))
      · rename_i rt rn k' hg
        exact weak (dataI_ok hu hpl hval hk h hr hpc (hpl pc _ hg))
      · rename_i rt rn k' hg
        exact weak (dataQ_ok hu hpl hval hk h hr hpc (hpl pc _ hg))
      · rename_i g hg
        exact weak (tail_ok hu h hr hpc (hpl pc _ hg))
      · rename_i rd rn k' hg
        simp [addLoI, hrmap, lookupRMap] at h
      · rename_i rd rn k' _ _ _ hg
        have h : tabLo u pc st rd rn k' (liftCore u.noRo (jumpTo u.heads) f false (pc + 1)) = .ok p := h
        obtain ⟨s', st', h1, h2, h3, h4, h5⟩ := tabLo_ok hu.entry hu.code hpl (loaded hu hcore) hu.al hg h hr hpc
        exact weak (Out.after (a := 1) (one h1) (hk (pc + 1) st' p ρ m s' h2 h3 h4) fun F => by rw [h5])
      · rename_i rd k' hg
        simp [adrAtI, hrmap, lookupRMap] at h
      · rename_i op rt rn k' hg
        simp [memLoI, hrmap, lookupRMap] at h
      · rename_i op rt k' hg
        simp [litAtI, hrmap, lookupRMap] at h
      · cases h
      · cases h
      · rename_i w hw
        have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
        have hload := word_loaded (show wordAt img (pcOf base pc) = some w from hpl pc _ hw) (loaded hu hcore)
        rw [← hpc] at hload
        split at h
        · rename_i st' he
          obtain ⟨t, h1, h2, h3, h4⟩ := effAt_ok he hr hal hload
          exact weak (Out.after (a := 1) h1 (hk (pc + 1) st' p ρ m t h h4 (by rw [h2, hpc, pc_next])) fun F => by rw [h3])
        split at h
        · rename_i hd
          split at h
          · rename_i d hdm
            have hnodm : roDM u.noRo pc st d (liftCore u.noRo (jumpTo u.heads) f false (pc + 1)) = none := by simp [roDM, hblobs]
            rw [hnodm, hzone] at h
            rcases dmI_ok hu.world h hr with ⟨s', h1, h2, st', ρ', p', m', h3, h4, h5⟩ | ⟨h1, h2⟩
            · refine weak (Out.after (a := 1) (next1_dm hal hload hd hdm h1) (hk (pc + 1) st' p' ρ' m' _ h3 (h4.pc _) ?_)
                fun F => h5 C F)
              show s'.pc + 4#64 = _
              rw [h2, hpc, pc_next]
            · exact weak (.inr ⟨fun F => h1 C F, fun hx => absurd (hu.world.exact hx) h2⟩)
          · rename_i hdm
            split at h
            · rename_i hv
              obtain ⟨s', h1, h2, st', ρ', p', h3, h4, h5⟩ := floatI_ok hu.flt h hr
              refine weak (Out.after (a := 1) (next1_fp hal hload hd hdm hv h1) (hk (pc + 1) st' p' ρ' m _ h3 (h4.pc _) ?_) h5)
              show s'.pc + 4#64 = _
              rw [h2, hpc, pc_next]
            · rename_i rd rn j hv
              obtain ⟨s', h1, h2, st', ρ', p', h3, h4, h5⟩ := fixI_ok hu.flt h hr
              refine weak (Out.after (a := 1) (next1_vec hal hload hd hdm hv h1) (hk (pc + 1) st' p' ρ' m _ h3 (h4.pc _) ?_) h5)
              show s'.pc + 4#64 = _
              rw [h2, hpc, pc_next]
            · rename_i gt rd rn rm hv
              obtain ⟨s', h1, h2, st', ρ', p', h3, h4, h5⟩ := maskI_ok hu.flt h hr
              refine weak (Out.after (a := 1) (next1_vec hal hload hd hdm hv h1) (hk (pc + 1) st' p' ρ' m _ h3 (h4.pc _) ?_) h5)
              show s'.pc + 4#64 = _
              rw [h2, hpc, pc_next]
            · rename_i v _ _ hv
              rw [hzone] at h
              rcases vecJ_ok hu.world h hr with ⟨s', h1, h2, st', ρ', p', m', h3, h4, h5⟩ | ⟨h1, h2⟩
              · refine weak (Out.after (a := 1) (next1_vec hal hload hd hdm hv h1) (hk (pc + 1) st' p' ρ' m' _ h3 (h4.pc _) ?_)
                  fun F => h5 C F)
                show s'.pc + 4#64 = _
                rw [h2, hpc, pc_next]
              · exact weak (.inr ⟨fun F => h1 C F, fun hx => absurd (hu.world.exact hx) h2⟩)
        · rename_i i hi
          have hno : roRes u.noRo pc st i (liftCore u.noRo (jumpTo u.heads) f false (pc + 1)) = none := by simp [roRes, hblobs, hrmap]
          split at h
          · rename_i r hq
            subst h
            have hq : tabI u lost pc st i (liftCore u.noRo (jumpTo u.heads) f false) = some (.ok p) := hq
            rcases tabI_ok (rw := u.sig.ret) (C := C) hu.entry hu.code hpl (loaded hu hcore) lost_none hq hr hpc with
              ⟨s', pc', st', q, h1, h2, h3, h4, _, h6⟩ | ⟨h1, h2⟩
            · exact weak (Out.after (a := 1) (one ((next1_word hal hload hi).trans h1)) (hk pc' st' q ρ m s' h2 h3 h4) h6)
            · exact weak (.inr ⟨h1, fun hx => by rw [h2] at hx; cases hx⟩)
          · unfold instrIRo at h
            rw [hno] at h
            exact weak (instr_ok hu hk h hr hpc (next1_word hal hload hi))
where
  findHead_ok {hs : List Head} {i pc j : Nat} (h : findHead hs i pc = some j) :
      ∃ t : Head, hs[j - i]? = some t ∧ t.pc = pc := by
    have key : i ≤ j ∧ ∃ t : Head, hs[j - i]? = some t ∧ t.pc = pc := by
      induction hs generalizing i with
      | nil => cases h
      | cons a t ih =>
        unfold findHead at h
        split at h
        · rename_i hc
          cases h
          exact ⟨Nat.le_refl _, a, by simp, hc.1⟩
        · obtain ⟨h1, b, h2, h3⟩ := ih h
          refine ⟨by omega, b, ?_, h3⟩
          rw [show j - i = (j - (i + 1)) + 1 by omega, List.getElem?_cons_succ]
          exact h2
    exact key.2

def roValid (mw : MemWidth) (signed : Bool) (w : Width) : Prop :=
  roDecodeKind (roKind mw signed w) = some (mw, signed, w)

def RoOk (blobs : List (List (BitVec 8))) (C : Calls) : Prop :=
  ∀ b bs mw signed w (off : BitVec 64),
    blobs[b]? = some bs → roValid mw signed w →
    C.p w (roId b mw signed w) [.x off] = readBlob bs mw signed w off.toNat

theorem roOk_roCalls (blobs : List (List (BitVec 8))) (base : Calls)
    (hbound : blobs.length ≤ 2 ^ 35) : RoOk blobs (roCalls blobs base) := by
  intro b bs mw signed w off hb hval
  have hlt : b < blobs.length := by
    rcases Nat.lt_or_ge b blobs.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at hb; cases hb
  have hklt : roKind mw signed w < 16 := by
    cases mw <;> cases signed <;> cases w <;> decide
  have hge : roBase ≤ roId b mw signed w := by unfold roId; omega
  have hhi : roId b mw signed w < 2 ^ 40 := by unfold roId roBase; omega
  have hdiv : (roId b mw signed w - roBase) / 16 = b := by unfold roId; omega
  have hmod : (roId b mw signed w - roBase) % 16 = roKind mw signed w := by unfold roId; omega
  unfold roCalls
  dsimp only
  rw [ite_eq_left ⟨hge, hhi⟩, hdiv, hmod, hb, hval]
  simp only [ite_true]

theorem roValid_u : ∀ mw : MemWidth, roValid mw false mw.toWidth := by
  intro mw; cases mw <;> rfl

theorem roValid_s : ∀ (mw : MemWidth) (w : Width), (mw = .b ∨ mw = .h ∨ (mw = .w ∧ w = .x)) → roValid mw true w
  | .b, .w, _ => rfl
  | .b, .x, _ => rfl
  | .h, .w, _ => rfl
  | .h, .x, _ => rfl
  | .w, .x, _ => rfl
  | .w, .w, h => by simp at h
  | .x, _, h => by simp at h

structure RoSetup (img : Mem) (base : BitVec 64) (callee rbase : Nat → BitVec 64) (u : Fn) (C : Calls) (s0 : State) : Prop where
  placed : ∃ data, Placed img base u.code callee data ∧ Holds img u.data data ∧ RMapOk u.blobs img rbase u.rmap data
  entry : s0.pc = base
  code : ∀ a b, img a = some b → s0.mem a = some b
  apart : ∀ a b, img a = some b → ¬ InStack s0.sp u.sig.depth a
  al : base.toNat % 4 = 0
  codeLt : 4 * u.code.length < 2 ^ 32
  heads : ∀ (h : Nat) (t : Head), u.heads[h]? = some t → t.st.fl = .junk ∧ t.st.n = t.params.length
  calls : ∀ g c, u.callees[g]? = some c →
    Meets img (callee g) c.sig (if c.total then fun as => some (C.t c.sig.ret g as) else C.p c.sig.ret g)
  world : World u s0
  flt : FloatOk C
  ro : RoOk u.blobs C

theorem RoSetup.loaded {rbase : Nat → BitVec 64} (hu : RoSetup img base callee rbase u C s0)
    {ρ : Env} {st : St} {s : State} (h : Core u ρ s0 st s rbase) (a : BitVec 64) (b : BitVec 8)
    (hi : img a = some b) : s.mem a = some b := by
  rw [h.out a (hu.apart a b hi)]
  exact hu.code a b hi

theorem blob_byte {bs : List (BitVec 8)} {rb : BitVec 64} {s : State}
    (hb : BlobAt img bs rb) (hm : ∀ a b, img a = some b → s.mem a = some b)
    {j : Nat} {b : BitVec 8} (hj : bs[j]? = some b) :
    s.mem (rb + BitVec.ofNat 64 j) = some b :=
  hm _ _ (hb.2 j b hj)

theorem blob_byte_off {bs : List (BitVec 8)} {rb : BitVec 64} {s : State}
    (hb : BlobAt img bs rb) (hm : ∀ a b, img a = some b → s.mem a = some b)
    {off k : Nat} {b : BitVec 8} (hj : bs[off + k]? = some b) :
    s.mem (rb + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some b := by
  rw [add_off]
  exact blob_byte hb hm hj

theorem blob_readU16 {bs : List (BitVec 8)} {rb : BitVec 64} {s : State}
    (hb : BlobAt img bs rb) (hm : ∀ a b, img a = some b → s.mem a = some b)
    {off : Nat} {v : BitVec 16} (hr : readBlobU16 bs off = some v) :
    s.readU16 (rb + BitVec.ofNat 64 off) = some v := by
  unfold readBlobU16 at hr
  simp only [Bind.bind, Option.bind, Pure.pure] at hr
  cases h0 : bs[off]? with
  | none => simp [h0] at hr
  | some b0 =>
    rw [h0] at hr
    cases h1 : bs[off + 1]? with
    | none => simp [h1] at hr
    | some b1 =>
      rw [h1] at hr
      cases hr
      have m0 := blob_byte hb hm h0
      have m1 := blob_byte_off hb hm h1
      simp only [State.readU16, Bind.bind, Option.bind, Pure.pure, m0, m1]

theorem blob_readU32 {bs : List (BitVec 8)} {rb : BitVec 64} {s : State}
    (hb : BlobAt img bs rb) (hm : ∀ a b, img a = some b → s.mem a = some b)
    {off : Nat} {v : BitVec 32} (hr : readBlobU32 bs off = some v) :
    s.readU32 (rb + BitVec.ofNat 64 off) = some v := by
  unfold readBlobU32 at hr
  simp only [Bind.bind, Option.bind, Pure.pure] at hr
  cases h0 : bs[off]? with
  | none => simp [h0] at hr
  | some b0 =>
    rw [h0] at hr
    cases h1 : bs[off + 1]? with
    | none => simp [h1] at hr
    | some b1 =>
      rw [h1] at hr
      cases h2 : bs[off + 2]? with
      | none => simp [h2] at hr
      | some b2 =>
        rw [h2] at hr
        cases h3 : bs[off + 3]? with
        | none => simp [h3] at hr
        | some b3 =>
          rw [h3] at hr
          cases hr
          have m0 := blob_byte hb hm h0
          have m1 := blob_byte_off hb hm h1
          have m2 := blob_byte_off hb hm h2
          have m3 := blob_byte_off hb hm h3
          simp only [State.readU32, Bind.bind, Option.bind, Pure.pure, m0, m1, m2, m3]

theorem blob_readU64 {bs : List (BitVec 8)} {rb : BitVec 64} {s : State}
    (hb : BlobAt img bs rb) (hm : ∀ a b, img a = some b → s.mem a = some b)
    {off : Nat} {v : BitVec 64} (hr : readBlobU64 bs off = some v) :
    s.readU64 (rb + BitVec.ofNat 64 off) = some v := by
  unfold readBlobU64 at hr
  simp only [Bind.bind, Option.bind, Pure.pure] at hr
  cases h0 : readBlobU32 bs off with
  | none => simp [h0] at hr
  | some lo =>
    rw [h0] at hr
    cases h1 : readBlobU32 bs (off + 4) with
    | none => simp [h1] at hr
    | some hi =>
      rw [h1] at hr
      cases hr
      have m0 := blob_readU32 hb hm h0
      have m1 : s.readU32 (rb + BitVec.ofNat 64 off + 4#64) = some hi := by
        rw [show (4#64) = BitVec.ofNat 64 4 from rfl, add_off]
        exact blob_readU32 hb hm h1
      simp only [State.readU64, Bind.bind, Option.bind, Pure.pure, m0, m1]

theorem blob_readMem {bs : List (BitVec 8)} {rb off : BitVec 64} {s : State}
    (hb : BlobAt img bs rb) (hm : ∀ a b, img a = some b → s.mem a = some b)
    {mw : MemWidth} {w : Width} {v : BitVec w.bits} (hw : w = mw.toWidth)
    (hr : readBlob bs mw false w off.toNat = some v) :
    readMem s mw (rb + off) = some (zx w v) := by
  have hoff : rb + off = rb + BitVec.ofNat 64 off.toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have id_le {n : Nat} (hn : n ≤ 32) (x : BitVec n) : x.setWidth 64 = ((x.setWidth 64).setWidth 32).setWidth 64 := by
    have h1 : x.toNat < 2 ^ 32 := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) hn)
    have h2 : x.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  rw [hoff]
  subst hw
  cases mw with
  | b =>
    cases h0 : bs[off.toNat]? with
    | none => simp [readBlob, readBlobRaw, h0, MemWidth.toWidth, Option.map] at hr
    | some b0 =>
      simp only [readBlob, readBlobRaw, h0, MemWidth.toWidth, Option.map] at hr
      cases hr
      simp only [readMem, State.readU8, blob_byte hb hm h0, Option.map_some, zx, MemWidth.toWidth]
      congr 1; exact id_le (by decide) b0
  | h =>
    cases h0 : readBlobU16 bs off.toNat with
    | none => simp [readBlob, readBlobRaw, h0, MemWidth.toWidth, Option.map] at hr
    | some b0 =>
      simp only [readBlob, readBlobRaw, h0, MemWidth.toWidth, Option.map] at hr
      cases hr
      simp only [readMem, blob_readU16 hb hm h0, Option.map_some, zx, MemWidth.toWidth]
      congr 1; exact id_le (by decide) b0
  | w =>
    cases h0 : readBlobU32 bs off.toNat with
    | none => simp [readBlob, readBlobRaw, h0, MemWidth.toWidth, Option.map] at hr
    | some b0 =>
      simp only [readBlob, readBlobRaw, h0, MemWidth.toWidth, Option.map] at hr
      cases hr
      simp only [readMem, blob_readU32 hb hm h0, Option.map_some, zx, MemWidth.toWidth]
      congr 1; exact id_le (by decide) b0
  | x =>
    cases h0 : readBlobU64 bs off.toNat with
    | none => simp [readBlob, readBlobRaw, h0, MemWidth.toWidth, Option.map] at hr
    | some b0 =>
      simp only [readBlob, readBlobRaw, h0, MemWidth.toWidth, Option.map] at hr
      cases hr
      exact blob_readU64 hb hm h0

theorem blob_readMemSigned {bs : List (BitVec 8)} {rb off : BitVec 64} {s : State}
    (hb : BlobAt img bs rb) (hm : ∀ a b, img a = some b → s.mem a = some b)
    {mw : MemWidth} {w : Width} {v : BitVec w.bits}
    (hvld : roValid mw true w)
    (hr : readBlob bs mw true w off.toNat = some v) :
    readMemSigned s mw w (rb + off) = some (zx w v) := by
  have hoff : rb + off = rb + BitVec.ofNat 64 off.toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have id32 (x : BitVec 32) : x.setWidth 64 = ((x.setWidth 64).setWidth 32).setWidth 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt x.isLt,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (by decide : 2 ^ 32 ≤ 2 ^ 64))]
  rw [hoff]
  cases mw with
  | b =>
    cases h0 : bs[off.toNat]? with
    | none => simp [readBlob, readBlobRaw, h0, Option.map] at hr
    | some b0 =>
      cases w
      · simp only [readBlob, readBlobRaw, h0, Option.map] at hr; cases hr
        unfold readMemSigned State.readU8
        rw [blob_byte hb hm h0]
        simp only [Option.map_some, maskWidth_eq, zx]
        congr 1; exact id32 _
      · simp only [readBlob, readBlobRaw, h0, Option.map] at hr; cases hr
        unfold readMemSigned State.readU8
        rw [blob_byte hb hm h0]
        rfl
  | h =>
    cases h0 : readBlobU16 bs off.toNat with
    | none => simp [readBlob, readBlobRaw, h0, Option.map] at hr
    | some b0 =>
      cases w
      · simp only [readBlob, readBlobRaw, h0, Option.map] at hr; cases hr
        unfold readMemSigned
        rw [blob_readU16 hb hm h0]
        simp only [Option.map_some, maskWidth_eq, zx]
        congr 1; exact id32 _
      · simp only [readBlob, readBlobRaw, h0, Option.map] at hr; cases hr
        unfold readMemSigned
        rw [blob_readU16 hb hm h0]
        rfl
  | w =>
    cases h0 : readBlobU32 bs off.toNat with
    | none => simp [readBlob, readBlobRaw, h0, Option.map] at hr
    | some b0 =>
      cases w
      · simp only [roValid, roKind, roDecodeKind] at hvld; cases hvld
      · simp only [readBlob, readBlobRaw, h0, Option.map] at hr; cases hr
        unfold readMemSigned
        rw [blob_readU32 hb hm h0]
        rfl
  | x =>
    cases w <;> (simp only [roValid, roKind, roDecodeKind] at hvld; cases hvld)

theorem blob_readSigned_eq {bs : List (BitVec 8)} {rb off : BitVec 64} {s : State}
    (hb : BlobAt img bs rb) (hm : ∀ a b, img a = some b → s.mem a = some b)
    {mw : MemWidth} {signed : Bool} {w : Width} {v : BitVec w.bits}
    (hvld : roValid mw signed w)
    (hw : signed = false → w = mw.toWidth)
    (hr : readBlob bs mw signed w off.toNat = some v) :
    (if signed then readMemSigned s mw w (rb + off) else readMem s mw (rb + off)) = some (zx w v) := by
  cases signed
  · exact blob_readMem hb hm (hw rfl) hr
  · exact blob_readMemSigned hb hm hvld hr

theorem blob_readSigned_zx {w : Width} {v : BitVec w.bits} :
    State.maskWidth w (zx w v) = zx w v := mask_zx w v

def AtRo (u : Fn) (base : BitVec 64) (rbase : Nat → BitVec 64) (s0 : State) (h : Nat) (as : List Val) (m : Mem) (s : State) : Prop :=
  ∃ t, u.heads[h]? = some t ∧ as.map Val.wd = t.params ∧ Rel u s0 (envOf as) t.st m s rbase ∧ s.pc = pcOf base t.pc

def OutRo (u : Fn) (base : BitVec 64) (rbase : Nat → BitVec 64) (C : Calls) (s0 : State) (j : Nat) (ρ : Env) (n : Nat) (m : Mem) (p : Prog) (s : State) : Prop :=
  (∃ k t, j ≤ k ∧ runN k s = some t ∧
    ((∃ r, Done u s0 t r ∧ ∀ F : Blocks u.sig.ret, p.run C F n ρ m = some r) ∨
     (∃ h as m', AtRo u base rbase s0 h as m' t ∧ ∀ F : Blocks u.sig.ret, p.run C F n ρ m = F h as m'))) ∨
  ((∀ F : Blocks u.sig.ret, p.run C F n ρ m = none) ∧ (u.sig.exact = true → Forever s))

def ContRo (u : Fn) (base : BitVec 64) (rbase : Nat → BitVec 64) (C : Calls) (s0 : State) (k : Nat → St → Res) : Prop :=
  ∀ (pc : Nat) (st : St) (p : Prog) (ρ : Env) (m : Mem) (s : State), k pc st = .ok p → Rel u s0 ρ st m s rbase →
    s.pc = pcOf base pc → OutRo u base rbase C s0 0 ρ st.n m p s

theorem OutRo.after {rbase : Nat → BitVec 64} {a j : Nat} {ρ ρ' : Env} {n n' : Nat} {m m' : Mem}
    {p p' : Prog} {s s' : State} (hs : runN a s = some s') (h : OutRo u base rbase C s0 j ρ' n' m' p' s')
    (he : ∀ F : Blocks u.sig.ret, p.run C F n ρ m = p'.run C F n' ρ' m') : OutRo u base rbase C s0 (a + j) ρ n m p s := by
  rcases h with ⟨k, t, h1, h2, h3⟩ | ⟨h1, h2⟩
  · left
    refine ⟨a + k, t, by omega, by rw [runN_of hs k]; exact h2, ?_⟩
    rcases h3 with ⟨r, h4, h5⟩ | ⟨h', as, m'', h4, h5⟩
    · exact .inl ⟨r, h4, fun F => (he F).trans (h5 F)⟩
    · exact .inr ⟨h', as, m'', h4, fun F => (he F).trans (h5 F)⟩
  · exact .inr ⟨fun F => (he F).trans (h1 F), fun hx => forever_of hs (h2 hx)⟩

theorem goes_ok_ro {rbase : Nat → BitVec 64} {k : Nat → St → Res} (hk : ContRo u base rbase C s0 k)
    {ρ : Env} {st st' : St} {ρ' : Env} {m m' : Mem} {s s' : State} {pc : Nat} {p p' : Prog}
    (hs : step s = .next (advance s')) (hp : s'.pc = s.pc) (hpc : s.pc = pcOf base pc)
    (h1 : k (pc + 1) st' = .ok p') (h2 : Rel u s0 ρ' st' m' s' rbase)
    (h3 : ∀ F : Blocks u.sig.ret, p.run C F st.n ρ m = p'.run C F st'.n ρ' m') :
    OutRo u base rbase C s0 1 ρ st.n m p s := by
  refine OutRo.after (a := 1) (one hs) (hk (pc + 1) st' p' ρ' m' (advance s') h1 (h2.pc _) ?_) h3
  show s'.pc + 4#64 = _
  rw [hp, hpc, pc_next]

theorem putReg_ro {rbase : Nat → BitVec 64} {ρ : Env} {st : St} {m : Mem} {s : State}
    (hr : Rel u s0 ρ st m s rbase) (rd : Reg) {rv : RV} {x : BitVec 64}
    (hx : ∀ ρ', Agree st.n ρ' ρ → RVok ρ' s0 (bot u s0) rv x rbase) :
    Rel u s0 ρ { st with regs := putR st.regs rd.toNat rv } m (s.writeGpr rd .x x) rbase := by
  refine ⟨fun ρ' hρ => ?_, hr.zone.of_mem (write_mem _ _ _ _)⟩
  have hc := hr.core ρ' hρ
  exact hc.of_same (regs_put hc.regs (fun _ => hx ρ' hρ) (fun k => gpr_write _ _ _ _ _))
    (by show FlagsNz _ _ (s.writeGpr _ _ _).nzcv; rw [write_nzcv]; exact hc.fl)
    (hc.vec.put (write_vregs _ _ _ _) _ _) ((write_sp _ _ _ _).trans hc.sp) hc.spLe (write_mem _ _ _ _) rfl

theorem putReg_ro_set {rbase : Nat → BitVec 64} {ρ : Env} {st : St} {m : Mem} {s : State}
    (hr : Rel u s0 ρ st m s rbase) (rd : Reg) (w : Width) (v : BitVec w.bits) (rv : RV)
    (hx : ∀ ρ', Agree (st.n + 1) ρ' (ρ.set st.n (Val.mk w v)) → RVok ρ' s0 (bot u s0) rv (zx w v) rbase) :
    Rel u s0 (ρ.set st.n (Val.mk w v)) { st with n := st.n + 1, regs := putR st.regs rd.toNat rv } m (s.writeGpr rd w (zx w v)) rbase := by
  refine ⟨fun ρ' hρ => ?_, hr.zone.of_mem (write_mem _ _ _ _)⟩
  obtain ⟨hag, _⟩ := Agree.set hρ
  have hc := hr.core ρ' hag
  refine hc.of_same (regs_put hc.regs (fun _ => hx ρ' hρ) (fun k => ?_))
    (by show FlagsNz _ _ (s.writeGpr _ _ _).nzcv; rw [write_nzcv]; exact hc.fl)
    (hc.vec.put (write_vregs _ _ _ _) _ _) ((write_sp _ _ _ _).trans hc.sp) hc.spLe (write_mem _ _ _ _) rfl
  rw [gpr_write, mask_zx]

theorem roOf_ok {rbase : Nat → BitVec 64} {ρ : Env} {st : St} {s : State}
    (hcore : Core u ρ s0 st s rbase) {r : Reg} {b : Nat} {e : E}
    (h : roOf st r = some (b, e)) : r ≠ 31#5 ∧ s.readGpr r .x = rbase b + ev64 ρ e := by
  unfold roOf at h
  split at h
  · cases h
  · rename_i hr
    have hlt := toNat_lt hr
    have hv := (hcore.regs r.toNat hlt).1
    cases hg : getR st.regs r.toNat with
    | ro b' e' =>
      rw [hg] at h hv
      cases h
      exact ⟨hr, (readGpr_eq s r .x).trans hv⟩
    | _ => rw [hg] at h; cases h

theorem ev64_simp_add (ρ : Env) (a b : E) : ev64 ρ ((E.bin .add a b).simp .x) = ev64 ρ a + ev64 ρ b := by
  exact simp_ev ρ (.bin .add a b) .x

theorem ev64_simp_sub (ρ : Env) (a b : E) : ev64 ρ ((E.bin .sub a b).simp .x) = ev64 ρ a - ev64 ρ b := by
  exact simp_ev ρ (.bin .sub a b) .x

theorem ev64_lit_toNat (ρ : Env) (x : BitVec 64) : ev64 ρ (.lit x.toNat) = x := by
  show BitVec.ofNat 64 x.toNat = x
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem roAddE_spec {ρ : Env} {e d e' : E} {op : AddSubOp} (rb : BitVec 64)
    (h : roAddE e op d = some e') :
    (evalAddSub op .x (rb + ev64 ρ e) (ev64 ρ d)).1 = rb + ev64 ρ e' ∧
    (evalAddSub op .x (rb + ev64 ρ e) (ev64 ρ d)).2 = none ∧
    op.setsFlags = false := by
  unfold roAddE at h
  cases op <;> simp only [Option.some.injEq, reduceCtorEq] at h
  · subst h
    have ha := congrArg Prod.fst (awc_add .x (rb + ev64 ρ e) (ev64 ρ d))
    dsimp only [zx] at ha
    refine ⟨?_, rfl, rfl⟩
    change (addWithCarry .x (rb + ev64 ρ e) (ev64 ρ d) false).1 = _
    rw [ha]
    change (rb + ev64 ρ e) + ev64 ρ d = rb + ev64 ρ ((E.bin .add e d).simp .x)
    rw [ev64_simp_add, BitVec.add_assoc]
  · subst h
    have hs := congrArg Prod.fst (awc_sub .x (rb + ev64 ρ e) (ev64 ρ d))
    dsimp only [zx] at hs
    refine ⟨?_, rfl, rfl⟩
    change (addWithCarry .x (rb + ev64 ρ e) (~~~(ev64 ρ d)) true).1 = _
    rw [hs]
    change (rb + ev64 ρ e) - ev64 ρ d = rb + ev64 ρ ((E.bin .sub e d).simp .x)
    rw [ev64_simp_sub]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem roAddE_congr {ρ ρ' : Env} {e d e' : E} {op : AddSubOp} (rb : BitVec 64)
    (h : roAddE e op d = some e') (he : rb + ev64 ρ' e = rb + ev64 ρ e) (hd : ev64 ρ' d = ev64 ρ d) :
    rb + ev64 ρ' e' = rb + ev64 ρ e' := by
  have h1 := (roAddE_spec (ρ := ρ) rb h).1
  have h2 := (roAddE_spec (ρ := ρ') rb h).1
  rw [← h2, he, hd, h1]

theorem roArith_ok {rbase : Nat → BitVec 64} {st st' : St} {ρ : Env} {m : Mem} {s : State} {i : Instr}
    (h : roArith st i = some st') (hr : Rel u s0 ρ st m s rbase) (raw : BitVec 32) :
    ∃ s', execInstr s raw i = .next (advance s') ∧ s'.pc = s.pc ∧ Rel u s0 ρ st' m s' rbase ∧ st'.n = st.n := by
  have h0 := hr.core ρ (Agree.refl _ _)
  unfold roArith at h
  split at h
  · rename_i op rd rn imm sh
    split at h
    · cases h
    · rename_i hrd
      cases hro : roOf st rn with
      | none => simp [hro] at h
      | some p =>
        obtain ⟨b, e⟩ := p
        simp only [hro, Option.bind_some, Option.map_eq_some_iff] at h
        obtain ⟨e', he', rfl⟩ := h
        obtain ⟨hrn, hval⟩ := roOf_ok h0 hro
        have hd : (if sh = true then imm.setWidth 64 <<< 12 else imm.setWidth 64) =
            ev64 ρ (E.lit (if sh = true then imm.setWidth 64 <<< 12 else imm.setWidth 64).toNat) :=
          (ev64_lit_toNat ρ _).symm
        obtain ⟨hs1, hs2, hsf⟩ := roAddE_spec (ρ := ρ) (rbase b) he'
        have hset : execInstr s raw (.addSubImm op .x rd rn imm sh) =
            .next (advance (s.writeGpr rd .x (rbase b + ev64 ρ e'))) := by
          unfold execInstr
          dsimp only
          rw [readGprSp_eq _ _ _ hrn, hval, writeGprSp_eq _ _ _ _ hrd, hd, hs1, hs2, hsf]
          simp
        refine ⟨_, hset, write_pc _ _ _ _, putReg_ro hr rd fun ρ' hρ => ?_, rfl⟩
        have hval' := (roOf_ok (hr.core ρ' hρ) hro).2
        exact (roAddE_congr (rbase b) he' (hval'.symm.trans hval) rfl).symm
  · rename_i op rd rn rm sh k
    split at h
    · cases h
    · rename_i hrd
      split at h
      · rename_i b e i' hro hrm
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨e', he', rfl⟩ := h
        obtain ⟨hrn, hval⟩ := roOf_ok h0 hro
        have hrmv : s.readGpr rm .x = ev64 ρ i' := rdE_ok h0.regs hrm
        have hsh : applyShift .x sh (s.readGpr rm .x) k.toNat = ev64 ρ (shE .x sh i' k.toNat) := by
          rw [hrmv]; exact (shift_eq .x sh (ev64 ρ i') k.toNat).trans (shE_ev ρ .x sh i' k.toNat).symm
        obtain ⟨hs1, hs2, hsf⟩ := roAddE_spec (ρ := ρ) (rbase b) he'
        have hset : execInstr s raw (.addSubReg op .x rd rn rm sh k) =
            .next (advance (s.writeGpr rd .x (rbase b + ev64 ρ e'))) := by
          unfold execInstr
          dsimp only
          rw [hval, hsh, hs1, hs2]
        refine ⟨_, hset, write_pc _ _ _ _, putReg_ro hr rd fun ρ' hρ => ?_, rfl⟩
        have hval' := (roOf_ok (hr.core ρ' hρ) hro).2
        have hrmv' : s.readGpr rm .x = ev64 ρ' i' := rdE_ok (hr.core ρ' hρ).regs hrm
        have hsh' : ev64 ρ' (shE .x sh i' k.toNat) = ev64 ρ (shE .x sh i' k.toNat) := by
          change (shE .x sh i' k.toNat).ev ρ' .x = (shE .x sh i' k.toNat).ev ρ .x
          rw [shE_ev ρ' .x sh i' k.toNat, shE_ev ρ .x sh i' k.toNat]
          have heq : i'.ev ρ' .x = i'.ev ρ .x := hrmv'.symm.trans hrmv
          simp only [heq]
        exact (roAddE_congr (rbase b) he' (hval'.symm.trans hval) hsh').symm
      · split at h
        · rename_i b e i' hro hrn
          split at h
          · rename_i hsk
            obtain ⟨hshl, hk0⟩ := hsk
            subst hshl hk0
            cases h
            obtain ⟨_, hval⟩ := roOf_ok h0 hro
            have hrnv : s.readGpr rn .x = ev64 ρ i' := rdE_ok h0.regs hrn
            have hset : execInstr s raw (.addSubReg .add .x rd rn rm .lsl 0#6) =
                .next (advance (s.writeGpr rd .x (rbase b + ev64 ρ ((E.bin .add e i').simp .x)))) := by
              unfold execInstr
              dsimp only
              rw [hrnv, hval]
              have hz : applyShift .x .lsl (rbase b + ev64 ρ e) (0#6).toNat = rbase b + ev64 ρ e := by
                have := shift_eq .x .lsl (rbase b + ev64 ρ e) (0#6).toNat
                simpa [zx] using this
              have ha := congrArg Prod.fst (awc_add .x (ev64 ρ i') (rbase b + ev64 ρ e))
              rw [hz, evalAddSub]
              dsimp only
              rw [show (addWithCarry .x (ev64 ρ i') (rbase b + ev64 ρ e) false).1 = ev64 ρ i' + (rbase b + ev64 ρ e) from ha]
              congr 3
              rw [ev64_simp_add, BitVec.add_comm (ev64 ρ i'), BitVec.add_assoc]
            refine ⟨_, hset, write_pc _ _ _ _, putReg_ro hr rd fun ρ' hρ => ?_, rfl⟩
            have hval' := (roOf_ok (hr.core ρ' hρ) hro).2
            have hrnv' : s.readGpr rn .x = ev64 ρ' i' := rdE_ok (hr.core ρ' hρ).regs hrn
            show rbase b + ev64 ρ ((E.bin .add e i').simp .x) = rbase b + ev64 ρ' ((E.bin .add e i').simp .x)
            rw [show ev64 ρ ((E.bin .add e i').simp .x) = ev64 ρ e + ev64 ρ i' from simp_ev ρ _ .x,
              show ev64 ρ' ((E.bin .add e i').simp .x) = ev64 ρ' e + ev64 ρ' i' from simp_ev ρ' _ .x,
              ← BitVec.add_assoc, ← BitVec.add_assoc, ← hval, ← hval', ← hrnv, ← hrnv']
          · cases h
        · cases h
  · rename_i op rd rn rm ext k
    split at h
    · cases h
    · rename_i hrd
      cases hro : roOf st rn with
      | none => simp [hro] at h
      | some p =>
        obtain ⟨b, e⟩ := p
        cases hex : extE st rm ext k.toNat with
        | none => simp [hro, hex] at h
        | some i' =>
          simp only [hro, hex, Option.bind_some, Option.map_eq_some_iff] at h
          obtain ⟨e', he', rfl⟩ := h
          obtain ⟨hrn, hval⟩ := roOf_ok h0 hro
          have hev : applyExtend (s.readGpr rm .x) ext k.toNat = ev64 ρ i' := ext_ok h0.regs hex
          obtain ⟨hs1, hs2, hsf⟩ := roAddE_spec (ρ := ρ) (rbase b) he'
          have hset : execInstr s raw (.addSubExt op .x rd rn rm ext k) =
              .next (advance (s.writeGpr rd .x (rbase b + ev64 ρ e'))) := by
            unfold execInstr
            dsimp only
            rw [readGprSp_eq _ _ _ hrn, hval, hev, writeGprSp_eq _ _ _ _ hrd, hs1, hs2, hsf]
            simp
          refine ⟨_, hset, write_pc _ _ _ _, putReg_ro hr rd fun ρ' hρ => ?_, rfl⟩
          have hval' := (roOf_ok (hr.core ρ' hρ) hro).2
          have hev' : applyExtend (s.readGpr rm .x) ext k.toNat = ev64 ρ' i' := ext_ok (hr.core ρ' hρ).regs hex
          exact (roAddE_congr (rbase b) he' (hval'.symm.trans hval) (hev'.symm.trans hev)).symm
  · cases h

theorem roWb_ok {rbase : Nat → BitVec 64} {ρ : Env} {st st1 : St} {m : Mem} {s : State}
    {addr : AddrMode} {mw : MemWidth} {rt : Reg} {b : Nat} {e : E}
    (h : roAddr st mw rt addr = some (b, e, st1)) (hr : Rel u s0 ρ st m s rbase) :
    ∃ eff wb, evalAddr s mw addr = .ok (eff, wb) ∧ wbHasAlias rt wb = false ∧
      (∀ ρ', Agree st.n ρ' ρ → eff = rbase b + ev64 ρ' e) ∧
      Rel u s0 ρ st1 m (applyWb s wb) rbase ∧ st1.n = st.n := by
  have h0 := hr.core ρ (Agree.refl _ _)
  unfold roAddr at h
  cases addr with
  | unsignedOff bn imm =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨b', e'⟩, hro, hq⟩ := h
    cases hq
    obtain ⟨hbn, hval⟩ := roOf_ok h0 hro
    have hne : (bn == Reg.sp) = false := beq_eq_false_iff_ne.2 hbn
    refine ⟨rbase b' + ev64 ρ ((E.bin .add e' (.lit (imm.setWidth 64 <<< mw.scale).toNat)).simp .x), none, ?_, rfl, ?_, hr, rfl⟩
    · simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, readGprSp_eq _ _ _ hbn, hval]
      congr 1
      rw [ev64_simp_add, ev64_lit_toNat, BitVec.add_assoc]
    · intro ρ' hρ
      have hval' := (roOf_ok (hr.core ρ' hρ) hro).2
      rw [ev64_simp_add, ev64_simp_add, ← BitVec.add_assoc, ← BitVec.add_assoc, ← hval, ← hval', ev64_lit_toNat, ev64_lit_toNat]
  | unscaledOff bn imm =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨b', e'⟩, hro, hq⟩ := h
    cases hq
    obtain ⟨hbn, hval⟩ := roOf_ok h0 hro
    have hne : (bn == Reg.sp) = false := beq_eq_false_iff_ne.2 hbn
    refine ⟨rbase b' + ev64 ρ ((E.bin .add e' (.lit (imm.signExtend 64).toNat)).simp .x), none, ?_, rfl, ?_, hr, rfl⟩
    · simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, readGprSp_eq _ _ _ hbn, hval]
      congr 1
      rw [ev64_simp_add, ev64_lit_toNat, BitVec.add_assoc]
    · intro ρ' hρ
      have hval' := (roOf_ok (hr.core ρ' hρ) hro).2
      rw [ev64_simp_add, ev64_simp_add, ← BitVec.add_assoc, ← BitVec.add_assoc, ← hval, ← hval', ev64_lit_toNat, ev64_lit_toNat]
  | preIdx bn imm =>
    dsimp only at h
    split at h
    · cases h
    · rename_i hrtb
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨b', e'⟩, hro, hq⟩ := h
      cases hq
      obtain ⟨hbn, hval⟩ := roOf_ok h0 hro
      have hne : (bn == Reg.sp) = false := beq_eq_false_iff_ne.2 hbn
      have heq_eff : rbase b' + ev64 ρ e' + imm.signExtend 64 = rbase b' + ev64 ρ ((E.bin .add e' (.lit (imm.signExtend 64).toNat)).simp .x) := by
        rw [ev64_simp_add, ev64_lit_toNat, BitVec.add_assoc]
      refine ⟨rbase b' + ev64 ρ ((E.bin .add e' (.lit (imm.signExtend 64).toNat)).simp .x),
        some (bn, rbase b' + ev64 ρ ((E.bin .add e' (.lit (imm.signExtend 64).toNat)).simp .x)), ?_, ?_, ?_, ?_, rfl⟩
      · simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, readGprSp_eq _ _ _ hbn, hval, heq_eff]
      · simp [wbHasAlias, hrtb]
      · intro ρ' hρ
        have hval' := (roOf_ok (hr.core ρ' hρ) hro).2
        rw [ev64_simp_add, ev64_simp_add, ← BitVec.add_assoc, ← BitVec.add_assoc, ← hval, ← hval', ev64_lit_toNat, ev64_lit_toNat]
      · show Rel u s0 ρ _ m (s.writeGprSp bn .x _) rbase
        rw [writeGprSp_eq _ _ _ _ hbn]
        refine putReg_ro hr bn fun ρ' hρ => ?_
        have hval' := (roOf_ok (hr.core ρ' hρ) hro).2
        show rbase b' + ev64 ρ ((E.bin .add e' (.lit (imm.signExtend 64).toNat)).simp .x) =
          rbase b' + ev64 ρ' ((E.bin .add e' (.lit (imm.signExtend 64).toNat)).simp .x)
        rw [ev64_simp_add, ev64_simp_add, ← BitVec.add_assoc, ← BitVec.add_assoc, ← hval, ← hval', ev64_lit_toNat, ev64_lit_toNat]
  | postIdx bn imm =>
    dsimp only at h
    split at h
    · cases h
    · rename_i hrtb
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨b', e'⟩, hro, hq⟩ := h
      cases hq
      obtain ⟨hbn, hval⟩ := roOf_ok h0 hro
      have hne : (bn == Reg.sp) = false := beq_eq_false_iff_ne.2 hbn
      have heq_eff : rbase b' + ev64 ρ e' + imm.signExtend 64 = rbase b' + ev64 ρ ((E.bin .add e' (.lit (imm.signExtend 64).toNat)).simp .x) := by
        rw [ev64_simp_add, ev64_lit_toNat, BitVec.add_assoc]
      refine ⟨rbase b' + ev64 ρ e',
        some (bn, rbase b' + ev64 ρ ((E.bin .add e' (.lit (imm.signExtend 64).toNat)).simp .x)), ?_, ?_, ?_, ?_, rfl⟩
      · simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, readGprSp_eq _ _ _ hbn, hval, heq_eff]
      · simp [wbHasAlias, hrtb]
      · intro ρ' hρ
        exact hval.symm.trans (roOf_ok (hr.core ρ' hρ) hro).2
      · show Rel u s0 ρ _ m (s.writeGprSp bn .x _) rbase
        rw [writeGprSp_eq _ _ _ _ hbn]
        refine putReg_ro hr bn fun ρ' hρ => ?_
        have hval' := (roOf_ok (hr.core ρ' hρ) hro).2
        show rbase b' + ev64 ρ ((E.bin .add e' (.lit (imm.signExtend 64).toNat)).simp .x) =
          rbase b' + ev64 ρ' ((E.bin .add e' (.lit (imm.signExtend 64).toNat)).simp .x)
        rw [ev64_simp_add, ev64_simp_add, ← BitVec.add_assoc, ← BitVec.add_assoc, ← hval, ← hval', ev64_lit_toNat, ev64_lit_toNat]
  | regOff bn idx ext sc =>
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨b', e'⟩, hro, idxE, hidx, hq⟩ := h
    cases hq
    obtain ⟨hbn, hval⟩ := roOf_ok h0 hro
    have hev : applyExtend (s.readGpr idx .x) ext (if sc then mw.scale else 0) = ev64 ρ idxE := ext_ok h0.regs hidx
    have hne : (bn == Reg.sp) = false := beq_eq_false_iff_ne.2 hbn
    refine ⟨rbase b' + ev64 ρ ((E.bin .add e' idxE).simp .x), none, ?_, rfl, ?_, hr, rfl⟩
    · simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, readGprSp_eq _ _ _ hbn, hval, hev]
      congr 1
      rw [ev64_simp_add, BitVec.add_assoc]
    · intro ρ' hρ
      have hval' := (roOf_ok (hr.core ρ' hρ) hro).2
      have hev' : applyExtend (s.readGpr idx .x) ext (if sc then mw.scale else 0) = ev64 ρ' idxE := ext_ok (hr.core ρ' hρ).regs hidx
      rw [ev64_simp_add, ev64_simp_add, ← BitVec.add_assoc, ← BitVec.add_assoc, ← hval, ← hval', ← hev, ← hev']

theorem roPairWb_ok {rbase : Nat → BitVec 64} {ρ : Env} {st st1 : St} {m : Mem} {s : State}
    {addr : PairAddrMode} {w : Width} {r1 r2 : Reg} {b : Nat} {e : E}
    (h : roPairAddr st w r1 r2 addr = some (b, e, st1)) (hr : Rel u s0 ρ st m s rbase) :
    ∃ eff wb, evalPairAddr s w addr = .ok (eff, wb) ∧ (wbHasAlias r1 wb || wbHasAlias r2 wb) = false ∧
      (∀ ρ', Agree st.n ρ' ρ → eff = rbase b + ev64 ρ' e) ∧
      Rel u s0 ρ st1 m (applyWb s wb) rbase ∧ st1.n = st.n := by
  have h0 := hr.core ρ (Agree.refl _ _)
  unfold roPairAddr at h
  cases addr with
  | off bn imm =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨⟨b', e'⟩, hro, hq⟩ := h
    cases hq
    obtain ⟨hbn, hval⟩ := roOf_ok h0 hro
    have hne : (bn == Reg.sp) = false := beq_eq_false_iff_ne.2 hbn
    refine ⟨rbase b' + ev64 ρ ((E.bin .add e' (.lit (imm.signExtend 64 <<< (if w == .w then 2 else 3)).toNat)).simp .x), none, ?_, rfl, ?_, hr, rfl⟩
    · simp only [evalPairAddr, hne, Bool.false_and, Bool.false_eq_true, ite_false, readGprSp_eq _ _ _ hbn, hval]
      congr 1
      rw [ev64_simp_add, ev64_lit_toNat, BitVec.add_assoc]
      cases w <;> rfl
    · intro ρ' hρ
      have hval' := (roOf_ok (hr.core ρ' hρ) hro).2
      rw [ev64_simp_add, ev64_simp_add, ← BitVec.add_assoc, ← BitVec.add_assoc, ← hval, ← hval', ev64_lit_toNat, ev64_lit_toNat]
  | preIdx bn imm =>
    dsimp only at h
    split at h
    · cases h
    · rename_i hna
      have hna1 : r1 ≠ bn := fun c => hna (.inl c)
      have hna2 : r2 ≠ bn := fun c => hna (.inr c)
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨b', e'⟩, hro, hq⟩ := h
      cases hq
      obtain ⟨hbn, hval⟩ := roOf_ok h0 hro
      have hne : (bn == Reg.sp) = false := beq_eq_false_iff_ne.2 hbn
      refine ⟨rbase b' + ev64 ρ ((E.bin .add e' (.lit (imm.signExtend 64 <<< (if w == .w then 2 else 3)).toNat)).simp .x),
        some (bn, rbase b' + ev64 ρ ((E.bin .add e' (.lit (imm.signExtend 64 <<< (if w == .w then 2 else 3)).toNat)).simp .x)), ?_, ?_, ?_, ?_, rfl⟩
      · simp only [evalPairAddr, hne, Bool.false_and, Bool.false_eq_true, ite_false, readGprSp_eq _ _ _ hbn, hval]
        rw [ev64_simp_add, ev64_lit_toNat, BitVec.add_assoc]
        cases w <;> rfl
      · simp [wbHasAlias, hna1, hna2]
      · intro ρ' hρ
        have hval' := (roOf_ok (hr.core ρ' hρ) hro).2
        rw [ev64_simp_add, ev64_simp_add, ← BitVec.add_assoc, ← BitVec.add_assoc, ← hval, ← hval', ev64_lit_toNat, ev64_lit_toNat]
      · show Rel u s0 ρ _ m (s.writeGprSp bn .x _) rbase
        rw [writeGprSp_eq _ _ _ _ hbn]
        refine putReg_ro hr bn fun ρ' hρ => ?_
        have hval' := (roOf_ok (hr.core ρ' hρ) hro).2
        show rbase b' + ev64 ρ ((E.bin .add e' (.lit (imm.signExtend 64 <<< (if w == .w then 2 else 3)).toNat)).simp .x) =
          rbase b' + ev64 ρ' ((E.bin .add e' (.lit (imm.signExtend 64 <<< (if w == .w then 2 else 3)).toNat)).simp .x)
        rw [ev64_simp_add, ev64_simp_add, ← BitVec.add_assoc, ← BitVec.add_assoc, ← hval, ← hval', ev64_lit_toNat, ev64_lit_toNat]
  | postIdx bn imm =>
    dsimp only at h
    split at h
    · cases h
    · rename_i hna
      have hna1 : r1 ≠ bn := fun c => hna (.inl c)
      have hna2 : r2 ≠ bn := fun c => hna (.inr c)
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨b', e'⟩, hro, hq⟩ := h
      cases hq
      obtain ⟨hbn, hval⟩ := roOf_ok h0 hro
      have hne : (bn == Reg.sp) = false := beq_eq_false_iff_ne.2 hbn
      refine ⟨rbase b' + ev64 ρ e',
        some (bn, rbase b' + ev64 ρ ((E.bin .add e' (.lit (imm.signExtend 64 <<< (if w == .w then 2 else 3)).toNat)).simp .x)), ?_, ?_, ?_, ?_, rfl⟩
      · simp only [evalPairAddr, hne, Bool.false_and, Bool.false_eq_true, ite_false, readGprSp_eq _ _ _ hbn, hval]
        rw [ev64_simp_add, ev64_lit_toNat, BitVec.add_assoc]
        cases w <;> rfl
      · simp [wbHasAlias, hna1, hna2]
      · intro ρ' hρ
        exact hval.symm.trans (roOf_ok (hr.core ρ' hρ) hro).2
      · show Rel u s0 ρ _ m (s.writeGprSp bn .x _) rbase
        rw [writeGprSp_eq _ _ _ _ hbn]
        refine putReg_ro hr bn fun ρ' hρ => ?_
        have hval' := (roOf_ok (hr.core ρ' hρ) hro).2
        show rbase b' + ev64 ρ ((E.bin .add e' (.lit (imm.signExtend 64 <<< (if w == .w then 2 else 3)).toNat)).simp .x) =
          rbase b' + ev64 ρ' ((E.bin .add e' (.lit (imm.signExtend 64 <<< (if w == .w then 2 else 3)).toNat)).simp .x)
        rw [ev64_simp_add, ev64_simp_add, ← BitVec.add_assoc, ← BitVec.add_assoc, ← hval, ← hval', ev64_lit_toNat, ev64_lit_toNat]

theorem readBlob_lt {bs : List (BitVec 8)} {mw : MemWidth} {signed : Bool} {w : Width} {off : Nat} {v : BitVec w.bits}
    (h : readBlob bs mw signed w off = some v) : off < bs.length := by
  have get_lt {j : Nat} {b : BitVec 8} (hj : bs[j]? = some b) : j < bs.length := by
    rcases Nat.lt_or_ge j bs.length with hlt | hge
    · exact hlt
    · rw [List.getElem?_eq_none hge] at hj; cases hj
  have u16_lt {j : Nat} {x : BitVec 16} (hj : readBlobU16 bs j = some x) : j < bs.length := by
    unfold readBlobU16 at hj
    cases h0 : bs[j]? with
    | none => simp [h0] at hj
    | some b0 => exact get_lt h0
  have u32_lt {j : Nat} {x : BitVec 32} (hj : readBlobU32 bs j = some x) : j < bs.length := by
    unfold readBlobU32 at hj
    cases h0 : bs[j]? with
    | none => simp [h0] at hj
    | some b0 => exact get_lt h0
  have u64_lt {j : Nat} {x : BitVec 64} (hj : readBlobU64 bs j = some x) : j < bs.length := by
    unfold readBlobU64 at hj
    cases h0 : readBlobU32 bs j with
    | none => simp [h0] at hj
    | some lo => exact u32_lt h0
  cases signed <;> cases mw
  · cases h0 : bs[off]? with
    | none => simp [readBlob, readBlobRaw, h0, Option.map] at h
    | some _ => exact get_lt h0
  · cases h0 : readBlobU16 bs off with
    | none => simp [readBlob, readBlobRaw, h0, Option.map] at h
    | some _ => exact u16_lt h0
  · cases h0 : readBlobU32 bs off with
    | none => simp [readBlob, readBlobRaw, h0, Option.map] at h
    | some _ => exact u32_lt h0
  · cases h0 : readBlobU64 bs off with
    | none => simp [readBlob, readBlobRaw, h0, Option.map] at h
    | some _ => exact u64_lt h0
  · cases h0 : bs[off]? with
    | none => simp [readBlob, readBlobRaw, h0, Option.map] at h
    | some _ => exact get_lt h0
  · cases h0 : readBlobU16 bs off with
    | none => simp [readBlob, readBlobRaw, h0, Option.map] at h
    | some _ => exact u16_lt h0
  · cases h0 : readBlobU32 bs off with
    | none => simp [readBlob, readBlobRaw, h0, Option.map] at h
    | some _ => exact u32_lt h0
  · cases h0 : readBlobU64 bs off with
    | none => simp [readBlob, readBlobRaw, h0, Option.map] at h
    | some _ => exact u64_lt h0

theorem dreg_write_ro {rbase : Nat → BitVec 64} {ρ : Env} {st : St} {s : State} (h : Core u ρ s0 st s rbase)
    {rv : RV} {v : BitVec 64} (r : Reg) (hv : VOk ρ s0 rv (v.setWidth 128)) (n : Nat) :
    Core u ρ s0 { st with n := n, regs := putR st.regs (vkey r) rv } (putD s r v) rbase :=
  h.of_same (regs_vec h.regs r fun _ => rfl) h.fl (h.vec.set r (fun _ => rfl) hv) h.sp h.spLe rfl rfl

theorem roEmit_step {rbase : Nat → BitVec 64} (hu : RoSetup img base callee rbase u C s0)
    {ρ : Env} {st : St} {m : Mem} {s : State} {pc b : Nat} {mw : MemWidth} {signed : Bool} {w : Width}
    {offE : E} {putLit : St → Nat → St} {putDyn : St → St} {go : St → Res} {p : Prog}
    (h : roEmit u pc b mw signed w offE st putLit putDyn go = .ok p)
    (hcore : Core u ρ s0 st s rbase) (hw_eq : signed = false → w = mw.toWidth) :
    (∃ bs v, u.blobs[b]? = some bs ∧ readBlob bs mw signed w (ev64 ρ offE).toNat = some v ∧
      (if signed then readMemSigned s mw w (rbase b + ev64 ρ offE) else readMem s mw (rbase b + ev64 ρ offE)) = some (zx w v) ∧
      (go (putLit st v.toNat) = .ok p ∨
       (∃ q, go (putDyn { st with n := st.n + 1 }) = .ok q ∧
         ∀ F : Blocks u.sig.ret, p.run C F st.n ρ m = q.run C F (st.n + 1) (ρ.set st.n (Val.mk w v)) m))) ∨
    ((∀ F : Blocks u.sig.ret, p.run C F st.n ρ m = none) ∧ u.sig.exact = false) := by
  obtain ⟨data, _, _, hrmap⟩ := hu.placed
  unfold roEmit at h
  cases hw : roDecodeKind (roKind mw signed w) != some (mw, signed, w)
  · rw [hw] at h
    have hvld : roValid mw signed w := by
      unfold roValid
      simpa [bne_iff_ne] using hw
    cases hb : u.blobs[b]? with
    | none => rw [hb] at h; cases h
    | some bs =>
      rw [hb] at h
      have hba := hrmap.1 b bs hb
      have hmem := hu.loaded hcore
      have dyn (e : E)
          (h' : (if u.sig.exact = true then Except.error (Stop.badRo pc)
            else Res.map (Prog.callP w (roId b mw signed w) [(.x, e)]) (go (putDyn { st with n := st.n + 1 }))) = .ok p) :
          (∃ bs' v, some bs = some bs' ∧ readBlob bs' mw signed w (ev64 ρ e).toNat = some v ∧
            (if signed then readMemSigned s mw w (rbase b + ev64 ρ e) else readMem s mw (rbase b + ev64 ρ e)) = some (zx w v) ∧
            (go (putLit st v.toNat) = .ok p ∨
             (∃ q, go (putDyn { st with n := st.n + 1 }) = .ok q ∧
               ∀ F : Blocks u.sig.ret, p.run C F st.n ρ m = q.run C F (st.n + 1) (ρ.set st.n (Val.mk w v)) m))) ∨
          ((∀ F : Blocks u.sig.ret, p.run C F st.n ρ m = none) ∧ u.sig.exact = false) := by
        cases hex : u.sig.exact with
        | true => rw [hex] at h'; cases h'
        | false =>
          rw [hex] at h'
          obtain ⟨q, hq, rfl⟩ := map_ok h'
          have hcp : C.p w (roId b mw signed w) (argVals ρ [(.x, e)]) = readBlob bs mw signed w (ev64 ρ e).toNat :=
            hu.ro b bs mw signed w (ev64 ρ e) hb hvld
          cases hrb : readBlob bs mw signed w (ev64 ρ e).toNat with
          | none =>
            right; exact ⟨fun F => by simp only [Prog.run, onTop_eq, hcp, hrb, Option.bind_none], rfl⟩
          | some v =>
            left; exact ⟨bs, v, rfl, hrb, blob_readSigned_eq hba hmem hvld hw_eq hrb,
              .inr ⟨q, hq, fun F => by simp only [Prog.run, onTop_eq, hcp, hrb, Option.bind_some]⟩⟩
      cases offE with
      | lit c =>
        dsimp only at h
        cases hrb : readBlob bs mw signed w (BitVec.ofNat 64 c).toNat with
        | none => rw [hrb] at h; cases h
        | some v =>
          rw [hrb] at h
          left
          exact ⟨bs, v, rfl, hrb, blob_readSigned_eq hba hmem hvld hw_eq hrb, .inl h⟩
      | var k i => exact dyn (.var k i) h
      | bin o a b' => exact dyn (.bin o a b') h
      | shi o a k => exact dyn (.shi o a k) h
      | not a => exact dyn (.not a) h
      | low a => exact dyn (.low a) h
      | sx a => exact dyn (.sx a) h
      | mulh sg a b' => exact dyn (.mulh sg a b') h
      | bit op a => exact dyn (.bit op a) h
  · rw [hw] at h; cases h

theorem readMem_applyWb (s : State) (wb : Option (Reg × BitVec 64)) (mw : MemWidth) (a : BitVec 64) :
    readMem (applyWb s wb) mw a = readMem s mw a := by
  cases mw <;> simp only [readMem, State.readU8, State.readU16, State.readU32, State.readU64, applyWb_mem]

theorem readMemSigned_applyWb (s : State) (wb : Option (Reg × BitVec 64)) (mw : MemWidth) (w : Width) (a : BitVec 64) :
    readMemSigned (applyWb s wb) mw w a = readMemSigned s mw w a := by
  cases mw <;> simp only [readMemSigned, State.readU8, State.readU16, State.readU32, State.readU64, applyWb_mem]

theorem roEmit_lit_ok {rbase : Nat → BitVec 64} {ρ : Env} {st : St} {m : Mem} {s : State}
    {rt : Reg} {w : Width} {v : BitVec w.bits} (hr : Rel u s0 ρ st m s rbase) :
    Rel u s0 ρ { st with regs := putR st.regs rt.toNat (.full (.lit v.toNat)) } m (s.writeGpr rt w (zx w v)) rbase := by
  refine ⟨fun ρ' hρ => ?_, hr.zone.of_mem (write_mem _ _ _ _)⟩
  have hc := hr.core ρ' hρ
  refine hc.of_same (regs_put (x := zx w v) hc.regs (fun _ => ?_) (fun j => ?_))
    (by show FlagsNz _ _ _; rw [write_nzcv]; exact hc.fl)
    (hc.vec.put (write_vregs _ _ _ _) _ _) ((write_sp _ _ _ _).trans hc.sp) hc.spLe (write_mem _ _ _ _) rfl
  · cases w
    · show v.setWidth 64 = BitVec.ofNat 64 v.toNat ∧ (v.setWidth 64).setWidth 32 = BitVec.ofNat 32 v.toNat
      exact ⟨by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth],
        by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]⟩
    · show v = BitVec.ofNat 64 v.toNat ∧ v.setWidth 32 = BitVec.ofNat 32 v.toNat
      exact ⟨(ev64_lit_toNat ρ' v).symm, by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]⟩
  · rw [gpr_write, mask_zx]

theorem roEmit_dyn_ok {rbase : Nat → BitVec 64} {ρ : Env} {st : St} {m : Mem} {s : State}
    {rt : Reg} {w : Width} {v : BitVec w.bits} (hr : Rel u s0 ρ st m s rbase) :
    Rel u s0 (ρ.set st.n (Val.mk w v)) { st with n := st.n + 1, regs := putR st.regs rt.toNat (resRV st.n w) } m (s.writeGpr rt w (zx w v)) rbase := by
  refine putReg_ro_set hr rt w v (resRV st.n w) fun ρ' hρ => ?_
  have hn := (Agree.set hρ).2
  cases w
  · show (zx .w v).setWidth 32 = (ρ' st.n).at32
    rw [hn]; exact of64_zx .w v
  · show v = (ρ' st.n).at64 ∧ v.setWidth 32 = (ρ' st.n).at64.setWidth 32
    rw [hn]; exact ⟨rfl, rfl⟩

theorem roEmit_d_lit_ok {rbase : Nat → BitVec 64} {ρ : Env} {st : St} {m : Mem} {s : State}
    {rt : Reg} {v : BitVec 64} (hr : Rel u s0 ρ st m s rbase) :
    Rel u s0 ρ { st with regs := putR st.regs (vkey rt) (.full (.lit v.toNat)) } m (putD s rt v) rbase := by
  have hlit (ρ' : Env) : VOk ρ' s0 (.full (.lit v.toNat)) (v.setWidth 128) := by
    show v.setWidth 128 = BitVec.ofNat 128 v.toNat
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  exact ⟨fun ρ' hρ => dreg_write_ro (hr.core ρ' hρ) rt (hlit ρ') st.n, hr.zone.of_mem rfl⟩

theorem roEmit_d_dyn_ok {rbase : Nat → BitVec 64} {ρ : Env} {st : St} {m : Mem} {s : State}
    {rt : Reg} {v : BitVec 64} (hr : Rel u s0 ρ st m s rbase) :
    Rel u s0 (ρ.set st.n (Val.mk .x v)) { st with n := st.n + 1, regs := putR st.regs (vkey rt) (.low (.var .x st.n)) } m (putD s rt v) rbase := by
  refine ⟨fun ρ' hρ => ?_, hr.zone.of_mem rfl⟩
  obtain ⟨hag, hn⟩ := Agree.set hρ
  have hv : VOk ρ' s0 (.low (.var .x st.n)) (v.setWidth 128) := by
    show (v.setWidth 128).setWidth 64 = (ρ' st.n).at64
    rw [hn]
    apply BitVec.eq_of_toNat_eq
    simp only [Val.at64, BitVec.toNat_setWidth]
    have := v.isLt
    change v.toNat % 2 ^ 128 % 2 ^ 64 = v.toNat
    omega
  exact dreg_write_ro (hr.core ρ' hag) rt hv (st.n + 1)

theorem roMem_ok {rbase : Nat → BitVec 64} (hu : RoSetup img base callee rbase u C s0)
    {k : Nat → St → Res} (hk : ContRo u base rbase C s0 k)
    {ρ : Env} {st : St} {m : Mem} {s : State} {pc : Nat} {i : Instr} {r : Res} {p : Prog} {raw : BitVec 32}
    (hres : roMem u pc st i (k (pc + 1)) = some r) (hr : r = .ok p)
    (hrel : Rel u s0 ρ st m s rbase) (hpc : s.pc = pcOf base pc) (hs : step s = execInstr s raw i) :
    OutRo u base rbase C s0 1 ρ st.n m p s := by
  subst hr
  have h0 := hrel.core ρ (Agree.refl _ _)
  have hpc_wb (wb : Option (Reg × BitVec 64)) : (applyWb s wb).pc = s.pc := by
    cases wb with
    | none => rfl
    | some q =>
      obtain ⟨rn, rv⟩ := q
      unfold applyWb State.writeGprSp
      dsimp only
      split <;> rfl
  unfold roMem at hres
  split at hres
  · cases hres
  · cases i <;> simp only [reduceCtorEq] at hres
    · rename_i mw rt addr
      split at hres
      · cases hres
      · rename_i hrt
        cases haddr : roAddr st mw rt addr with
        | none => rw [haddr] at hres; cases hres
        | some q =>
          obtain ⟨b, e, st1⟩ := q
          rw [haddr] at hres
          have hok := Option.some.inj hres
          dsimp only at hok
          obtain ⟨eff, wb, heval, hwa, heff, hrel1, hn1⟩ := roWb_ok haddr hrel
          have hstep_base : execInstr s raw (.ldr mw rt addr) =
              match readMem s mw eff with
              | none => .fault (.memUnmapped eff) s
              | some v => .next (advance ((applyWb s wb).writeGpr rt mw.toWidth v)) := by
            unfold execInstr
            rw [heval]
            dsimp only
            rw [hwa, ite_eq_right Bool.false_ne_true]
            cases readMem s mw eff <;> rfl
          have hc1 := hrel1.core ρ (Agree.refl _ _)
          rcases roEmit_step (m := m) hu hok hc1 (fun _ => rfl) with ⟨bs, v, hb, hrb, hrm, hcase⟩ | ⟨hnone, hex⟩
          · simp only [Bool.false_eq_true, ite_false] at hrm
            have hrm' : readMem s mw eff = some (zx mw.toWidth v) := by
              rw [heff ρ (Agree.refl _ _), ← readMem_applyWb s wb]; exact hrm
            rw [hrm'] at hstep_base
            rcases hcase with hgo | ⟨q, hgo, hrun⟩
            · exact goes_ok_ro hk (hs.trans hstep_base) ((write_pc _ _ _ _).trans (hpc_wb wb)) hpc hgo (roEmit_lit_ok hrel1) (by simp [hn1])
            · exact goes_ok_ro hk (hs.trans hstep_base) ((write_pc _ _ _ _).trans (hpc_wb wb)) hpc hgo (roEmit_dyn_ok hrel1) (by simpa [hn1] using hrun)
          · exact .inr ⟨by rw [hn1] at hnone; exact hnone, fun hx => by rw [hx] at hex; cases hex⟩
    · rename_i mw wd rt addr
      split at hres
      · cases hres
      · rename_i hrt
        cases haddr : roAddr st mw rt addr with
        | none => rw [haddr] at hres; cases hres
        | some q =>
          obtain ⟨b, e, st1⟩ := q
          rw [haddr] at hres
          have hok := Option.some.inj hres
          dsimp only at hok
          obtain ⟨eff, wb, heval, hwa, heff, hrel1, hn1⟩ := roWb_ok haddr hrel
          have hstep_base : execInstr s raw (.ldrs mw wd rt addr) =
              match readMemSigned s mw wd eff with
              | none => .fault (.memUnmapped eff) s
              | some v => .next (advance ((applyWb s wb).writeGpr rt wd v)) := by
            unfold execInstr
            rw [heval]
            dsimp only
            rw [hwa, ite_eq_right Bool.false_ne_true]
            cases readMemSigned s mw wd eff <;> rfl
          have hc1 := hrel1.core ρ (Agree.refl _ _)
          rcases roEmit_step (m := m) hu hok hc1 (fun h => by cases h) with ⟨bs, v, hb, hrb, hrm, hcase⟩ | ⟨hnone, hex⟩
          · simp only [ite_true] at hrm
            have hrm' : readMemSigned s mw wd eff = some (zx wd v) := by
              rw [heff ρ (Agree.refl _ _), ← readMemSigned_applyWb s wb]; exact hrm
            rw [hrm'] at hstep_base
            rcases hcase with hgo | ⟨q, hgo, hrun⟩
            · exact goes_ok_ro hk (hs.trans hstep_base) ((write_pc _ _ _ _).trans (hpc_wb wb)) hpc hgo (roEmit_lit_ok hrel1) (by simp [hn1])
            · exact goes_ok_ro hk (hs.trans hstep_base) ((write_pc _ _ _ _).trans (hpc_wb wb)) hpc hgo (roEmit_dyn_ok hrel1) (by simpa [hn1] using hrun)
          · exact .inr ⟨by rw [hn1] at hnone; exact hnone, fun hx => by rw [hx] at hex; cases hex⟩
    · rename_i wd r1 r2 addr
      split at hres
      · cases hres
      · rename_i hna
        simp only [not_or] at hna
        obtain ⟨hr1, hr2, hr12⟩ := hna
        cases haddr : roPairAddr st wd r1 r2 addr with
        | none => rw [haddr] at hres; cases hres
        | some q =>
          obtain ⟨b, e, st1⟩ := q
          rw [haddr] at hres
          have hok := Option.some.inj hres
          dsimp only at hok
          obtain ⟨eff, wb, heval, hwa, heff, hrel1, hn1⟩ := roPairWb_ok haddr hrel
          have hmw_w : (if wd == .w then MemWidth.w else MemWidth.x).toWidth = wd := by cases wd <;> rfl
          have heff1 : eff = rbase b + ev64 ρ e := heff ρ (Agree.refl _ _)
          have hstep_base (v1 v2 : BitVec 64)
              (h1 : readMem s (if wd == .w then .w else .x) eff = some v1)
              (h2 : readMem s (if wd == .w then .w else .x) (eff + BitVec.ofNat 64 (bytesOf wd)) = some v2) :
              execInstr s raw (.ldp wd r1 r2 addr) =
                .next (advance (((applyWb s wb).writeGpr r1 wd v1).writeGpr r2 wd v2)) := by
            unfold execInstr
            dsimp only
            rw [ite_eq_right (by simp [hr12]), heval]
            dsimp only
            rw [ite_eq_right (by simp [hwa])]
            cases wd <;> (simp only [bytesOf, beq_iff_eq, reduceCtorEq, ite_true, ite_false] at h1 h2 ⊢; rw [h1, h2])
          have he2_ok (ρ' : Env) (hρ : Agree st1.n ρ' ρ) :
              rbase b + ev64 ρ' ((E.bin .add e (.lit (bytesOf wd))).simp .x) = eff + BitVec.ofNat 64 (bytesOf wd) := by
            rw [show ev64 ρ' ((E.bin .add e (.lit (bytesOf wd))).simp .x) = ev64 ρ' e + BitVec.ofNat 64 (bytesOf wd) from simp_ev ρ' _ .x,
              ← BitVec.add_assoc, heff ρ' (by rw [← hn1]; exact hρ)]
          have hc1 := hrel1.core ρ (Agree.refl _ _)
          rcases roEmit_step (m := m) hu hok hc1 (fun _ => hmw_w.symm) with ⟨bs1, v1, hb1, hrb1, hrm1, hcase1⟩ | ⟨hnone, hex⟩
          · simp only [Bool.false_eq_true, ite_false] at hrm1
            have hrm1' : readMem s (if wd == .w then .w else .x) eff = some (zx wd v1) := by
              rw [heff1, ← readMem_applyWb s wb]; exact hrm1
            have step2 {st2 : St} {ρ2 : Env} {q2 : Prog}
                (hgo2 : roEmit u pc b (if wd == .w then .w else .x) false wd ((E.bin .add e (.lit (bytesOf wd))).simp .x) st2
                  (fun s n => { s with regs := putR s.regs r2.toNat (.full (.lit n)) })
                  (fun s => { s with regs := putR s.regs r2.toNat (resRV st2.n wd) }) (k (pc + 1)) = .ok q2)
                (hrel2 : Rel u s0 ρ2 st2 m ((applyWb s wb).writeGpr r1 wd (zx wd v1)) rbase)
                (hrun1 : ∀ F : Blocks u.sig.ret, p.run C F st.n ρ m = q2.run C F st2.n ρ2 m)
                (hagg : ∀ ρ', Agree st2.n ρ' ρ2 → rbase b + ev64 ρ' ((E.bin .add e (.lit (bytesOf wd))).simp .x) = eff + BitVec.ofNat 64 (bytesOf wd)) :
                OutRo u base rbase C s0 1 ρ st.n m p s := by
              have hc2 := hrel2.core ρ2 (Agree.refl _ _)
              rcases roEmit_step (m := m) hu hgo2 hc2 (fun _ => hmw_w.symm) with ⟨bs2, v2, hb2, hrb2, hrm2, hcase2⟩ | ⟨hnone2, hex2⟩
              · simp only [Bool.false_eq_true, ite_false] at hrm2
                have hrm2' : readMem s (if wd == .w then .w else .x) (eff + BitVec.ofNat 64 (bytesOf wd)) = some (zx wd v2) := by
                  rw [← hagg ρ2 (Agree.refl _ _)]
                  rw [show readMem s (if wd == .w then .w else .x) (rbase b + ev64 ρ2 ((E.bin .add e (.lit (bytesOf wd))).simp .x)) =
                      readMem ((applyWb s wb).writeGpr r1 wd (zx wd v1)) (if wd == .w then .w else .x) (rbase b + ev64 ρ2 ((E.bin .add e (.lit (bytesOf wd))).simp .x)) by
                    cases wd <;> simp only [readMem, State.readU8, State.readU16, State.readU32, State.readU64, write_mem, applyWb_mem] <;> rfl]
                  exact hrm2
                have hstep := hstep_base (zx wd v1) (zx wd v2) hrm1' hrm2'
                rcases hcase2 with hgo3 | ⟨q3, hgo3, hrun2⟩
                · exact goes_ok_ro hk (hs.trans hstep) ((write_pc _ _ _ _).trans ((write_pc _ _ _ _).trans (hpc_wb wb))) hpc hgo3 (roEmit_lit_ok hrel2) hrun1
                · exact goes_ok_ro hk (hs.trans hstep) ((write_pc _ _ _ _).trans ((write_pc _ _ _ _).trans (hpc_wb wb))) hpc hgo3 (roEmit_dyn_ok hrel2)
                    (fun F => (hrun1 F).trans (hrun2 F))
              · exact .inr ⟨fun F => (hrun1 F).trans (hnone2 F), fun hx => by rw [hx] at hex2; cases hex2⟩
            rcases hcase1 with hgo1 | ⟨q1, hgo1, hrun1⟩
            · exact step2 hgo1 (roEmit_lit_ok hrel1) (by simp [hn1]) (fun ρ' hρ => he2_ok ρ' hρ)
            · exact step2 hgo1 (roEmit_dyn_ok hrel1) (by simpa [hn1] using hrun1) (fun ρ' hρ => by
                obtain ⟨hag, _⟩ := Agree.set hρ
                exact he2_ok ρ' hag)
          · exact .inr ⟨by rw [hn1] at hnone; exact hnone, fun hx => by rw [hx] at hex; cases hex⟩

theorem roDM_ok {rbase : Nat → BitVec 64} (hu : RoSetup img base callee rbase u C s0)
    {k : Nat → St → Res} (hk : ContRo u base rbase C s0 k)
    {ρ : Env} {st : St} {m : Mem} {s : State} {pc : Nat} {d : DM} {r : Res} {p : Prog} {w : BitVec 32}
    (hal : s.pc.toNat % 4 = 0) (hload : s.readU32 s.pc = some w) (hd : decode w = none) (hdm : decodeDM w = some d)
    (hres : roDM u pc st d (k (pc + 1)) = some r) (hr : r = .ok p)
    (hrel : Rel u s0 ρ st m s rbase) (hpc : s.pc = pcOf base pc) :
    OutRo u base rbase C s0 1 ρ st.n m p s := by
  subst hr
  unfold roDM at hres
  split at hres
  · cases hres
  · have hpc_wb (wb : Option (Reg × BitVec 64)) (rt : Reg) (v : BitVec 64) : (putD (applyWb s wb) rt v).pc = s.pc := by
      cases wb with
      | none => rfl
      | some q =>
        obtain ⟨rn, rv⟩ := q
        show (applyWb s (some (rn, rv))).pc = s.pc
        unfold applyWb State.writeGprSp
        dsimp only
        split <;> rfl
    cases d <;> simp only [reduceCtorEq] at hres
    · rename_i rt addr
      cases haddr : roAddr st .x 31#5 addr with
      | none => rw [haddr] at hres; cases hres
      | some q =>
        obtain ⟨b, e, st1⟩ := q
        rw [haddr] at hres
        have hok := Option.some.inj hres
        dsimp only at hok
        obtain ⟨eff, wb, heval, _, heff, hrel1, hn1⟩ := roWb_ok haddr hrel
        rcases roEmit_step (m := m) hu hok (hrel1.core ρ (Agree.refl _ _)) (fun _ => rfl) with ⟨bs, v, hb, hrb, hrm, hcase⟩ | ⟨hnone, hex⟩
        · simp only [Bool.false_eq_true, ite_false] at hrm
          have hrm' : readMem s .x eff = some v := by
            rw [heff ρ (Agree.refl _ _), ← readMem_applyWb s wb]; exact hrm
          have hexec : execDM s (.ldr rt addr) = some (advance (putD (applyWb s wb) rt v)) := by
            simp only [execDM, heval, hrm']
            rfl
          have hstep := next1_dm hal hload hd hdm hexec
          rcases hcase with hgo | ⟨q, hgo, hrun⟩
          · refine OutRo.after (a := 1) hstep (hk (pc + 1) _ p ρ m _ hgo ((roEmit_d_lit_ok hrel1).pc _) ?_) (by simp [hn1])
            show (putD (applyWb s wb) rt v).pc + 4#64 = _
            have hpc' := hpc_wb wb rt v
            rw [hpc', hpc, pc_next]
          · refine OutRo.after (a := 1) hstep (hk (pc + 1) _ q (ρ.set st1.n (Val.mk .x v)) m _ hgo ((roEmit_d_dyn_ok hrel1).pc _) ?_) (by simpa [hn1] using hrun)
            show (putD (applyWb s wb) rt v).pc + 4#64 = _
            have hpc' := hpc_wb wb rt v
            rw [hpc', hpc, pc_next]
        · exact .inr ⟨by rw [hn1] at hnone; exact hnone, fun hx => by rw [hx] at hex; cases hex⟩
    · rename_i r1 r2 addr
      split at hres
      · cases hres
      · rename_i hr12
        cases haddr : roPairAddr st .x 31#5 31#5 addr with
        | none => rw [haddr] at hres; cases hres
        | some q =>
          obtain ⟨b, e, st1⟩ := q
          rw [haddr] at hres
          have hok := Option.some.inj hres
          dsimp only at hok
          obtain ⟨eff, wb, heval, _, heff, hrel1, hn1⟩ := roPairWb_ok haddr hrel
          have heff1 : eff = rbase b + ev64 ρ e := heff ρ (Agree.refl _ _)
          have he2_ok (ρ' : Env) (hρ : Agree st1.n ρ' ρ) :
              rbase b + ev64 ρ' ((E.bin .add e (.lit 8)).simp .x) = eff + 8#64 := by
            rw [show ev64 ρ' ((E.bin .add e (.lit 8)).simp .x) = ev64 ρ' e + 8#64 from simp_ev ρ' _ .x,
              ← BitVec.add_assoc, heff ρ' (by rw [← hn1]; exact hρ)]
          rcases roEmit_step (m := m) hu hok (hrel1.core ρ (Agree.refl _ _)) (fun _ => rfl) with ⟨bs1, v1, hb1, hrb1, hrm1, hcase1⟩ | ⟨hnone, hex⟩
          · simp only [Bool.false_eq_true, ite_false] at hrm1
            have hrm1' : readMem s .x eff = some v1 := by
              rw [heff1, ← readMem_applyWb s wb]; exact hrm1
            have step2 {st2 : St} {ρ2 : Env} {q2 : Prog}
                (hgo2 : roEmit u pc b .x false .x ((E.bin .add e (.lit 8)).simp .x) st2
                  (fun s n => { s with regs := putR s.regs (vkey r2) (.full (.lit n)) })
                  (fun s => { s with regs := putR s.regs (vkey r2) (.low (.var .x st2.n)) }) (k (pc + 1)) = .ok q2)
                (hrel2 : Rel u s0 ρ2 st2 m (putD (applyWb s wb) r1 v1) rbase)
                (hrun1 : ∀ F : Blocks u.sig.ret, p.run C F st.n ρ m = q2.run C F st2.n ρ2 m)
                (hagg : ∀ ρ', Agree st2.n ρ' ρ2 → rbase b + ev64 ρ' ((E.bin .add e (.lit 8)).simp .x) = eff + 8#64) :
                OutRo u base rbase C s0 1 ρ st.n m p s := by
              rcases roEmit_step (m := m) hu hgo2 (hrel2.core ρ2 (Agree.refl _ _)) (fun _ => rfl) with ⟨bs2, v2, hb2, hrb2, hrm2, hcase2⟩ | ⟨hnone2, hex2⟩
              · simp only [Bool.false_eq_true, ite_false] at hrm2
                have hrm2' : readMem s .x (eff + 8#64) = some v2 := by
                  rw [← hagg ρ2 (Agree.refl _ _)]
                  rw [show readMem s .x (rbase b + ev64 ρ2 ((E.bin .add e (.lit 8)).simp .x)) =
                      readMem (putD (applyWb s wb) r1 v1) .x (rbase b + ev64 ρ2 ((E.bin .add e (.lit 8)).simp .x)) by
                    simp only [readMem, State.readU64, State.readU32, putD, applyWb_mem]]
                  exact hrm2
                have hexec : execDM s (.ldp r1 r2 addr) = some (advance (putD (putD (applyWb s wb) r1 v1) r2 v2)) := by
                  simp only [execDM, heval, hrm1', hrm2', ite_eq_right hr12]
                  rfl
                have hstep := next1_dm hal hload hd hdm hexec
                rcases hcase2 with hgo3 | ⟨q3, hgo3, hrun2⟩
                · refine OutRo.after (a := 1) hstep (hk (pc + 1) _ q2 ρ2 m _ hgo3 ((roEmit_d_lit_ok hrel2).pc _) ?_) hrun1
                  show (putD (putD (applyWb s wb) r1 v1) r2 v2).pc + 4#64 = _
                  rw [show (putD (putD (applyWb s wb) r1 v1) r2 v2).pc = s.pc from hpc_wb wb r1 v1, hpc, pc_next]
                · refine OutRo.after (a := 1) hstep (hk (pc + 1) _ q3 (ρ2.set st2.n (Val.mk .x v2)) m _ hgo3 ((roEmit_d_dyn_ok hrel2).pc _) ?_)
                    (fun F => (hrun1 F).trans (hrun2 F))
                  show (putD (putD (applyWb s wb) r1 v1) r2 v2).pc + 4#64 = _
                  rw [show (putD (putD (applyWb s wb) r1 v1) r2 v2).pc = s.pc from hpc_wb wb r1 v1, hpc, pc_next]
              · exact .inr ⟨fun F => (hrun1 F).trans (hnone2 F), fun hx => by rw [hx] at hex2; cases hex2⟩
            rcases hcase1 with hgo1 | ⟨q1, hgo1, hrun1⟩
            · exact step2 hgo1 (roEmit_d_lit_ok hrel1) (by simp [hn1]) (fun ρ' hρ => he2_ok ρ' hρ)
            · exact step2 hgo1 (roEmit_d_dyn_ok hrel1) (by simpa [hn1] using hrun1) (fun ρ' hρ => by
                obtain ⟨hag, _⟩ := Agree.set hρ
                exact he2_ok ρ' hag)
          · exact .inr ⟨by rw [hn1] at hnone; exact hnone, fun hx => by rw [hx] at hex; cases hex⟩

theorem roLoadAt_ok {rbase : Nat → BitVec 64} (hu : RoSetup img base callee rbase u C s0)
    {k : Nat → St → Res} (hk : ContRo u base rbase C s0 k)
    {ρ : Env} {st : St} {m : Mem} {s : State} {pc b off : Nat} {op : LoMem} {rt : Reg} {p : Prog} {data : Nat → BitVec 64}
    (hrmap : RMapOk u.blobs img rbase u.rmap data)
    (h : roLoadAt u pc st op rt b off (k (pc + 1)) = .ok p) (hr : Rel u s0 ρ st m s rbase)
    (hpc : s.pc = pcOf base pc)
    (hstep : ∀ (v : BitVec 64),
      match op with
      | .ldr mw false wd => readMem s mw (rbase b + BitVec.ofNat 64 off) = some v →
        next1 s = some (advance (s.writeGpr rt wd v))
      | .ldr mw true wd => readMemSigned s mw wd (rbase b + BitVec.ofNat 64 off) = some v →
        next1 s = some (advance (s.writeGpr rt wd v))
      | .fldr => readMem s .x (rbase b + BitVec.ofNat 64 off) = some v →
        next1 s = some (advance (putD s rt v))
      | _ => False) :
    OutRo u base rbase C s0 1 ρ st.n m p s := by
  have h0 := hr.core ρ (Agree.refl _ _)
  unfold roLoadAt at h
  cases hb : u.blobs[b]? with
  | none => simp [hb] at h
  | some bs =>
    rw [hb] at h
    have hba := hrmap.1 b bs hb
    have hmem := hu.loaded h0
    cases op with
    | ldr mw signed wd =>
      cases signed
      · dsimp only at h
        split at h
        · rename_i hc
          obtain ⟨rfl, hrt⟩ := hc
          cases hrb : readBlob bs mw false mw.toWidth off with
          | none => simp [hrb] at h
          | some v =>
            rw [hrb] at h
            have hlt : off < 2 ^ 64 := by
              have h1 := readBlob_lt hrb
              have h2 := hba.1
              omega
            have hrb' : readBlob bs mw false mw.toWidth (BitVec.ofNat 64 off).toNat = some v := by
              rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
            have hm := blob_readMem hba hmem rfl hrb'
            refine OutRo.after (a := 1) (by simp only [runN, hstep (zx mw.toWidth v) hm, Option.bind_some]; rfl)
              (hk (pc + 1) _ p ρ m _ h ((roEmit_lit_ok hr).pc _) ?_) (fun _ => rfl)
            show (s.writeGpr rt mw.toWidth (zx mw.toWidth v)).pc + 4#64 = _
            rw [write_pc, hpc, pc_next]
        · cases h
      · dsimp only at h
        split at h
        · rename_i hc
          obtain ⟨hrt, hvld⟩ := hc
          cases hrb : readBlob bs mw true wd off with
          | none => simp [hrb] at h
          | some v =>
            rw [hrb] at h
            have hlt : off < 2 ^ 64 := by
              have h1 := readBlob_lt hrb
              have h2 := hba.1
              omega
            have hrb' : readBlob bs mw true wd (BitVec.ofNat 64 off).toNat = some v := by
              rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
            have hm := blob_readMemSigned hba hmem hvld hrb'
            refine OutRo.after (a := 1) (by simp only [runN, hstep (zx wd v) hm, Option.bind_some]; rfl)
              (hk (pc + 1) _ p ρ m _ h ((roEmit_lit_ok hr).pc _) ?_) (fun _ => rfl)
            show (s.writeGpr rt wd (zx wd v)).pc + 4#64 = _
            rw [write_pc, hpc, pc_next]
        · cases h
    | fldr =>
      dsimp only at h
      cases hrb : readBlobU64 bs off with
      | none => simp [hrb] at h
      | some v =>
        rw [hrb] at h
        have hm : readMem s .x (rbase b + BitVec.ofNat 64 off) = some v := blob_readU64 hba hmem hrb
        refine OutRo.after (a := 1) (by simp only [runN, hstep v hm, Option.bind_some]; rfl)
          (hk (pc + 1) _ p ρ m _ h ((roEmit_d_lit_ok hr).pc _) ?_) (fun _ => rfl)
        show s.pc + 4#64 = _; rw [hpc, pc_next]
    | str _ _ => simp at h
    | fstr => simp at h

theorem roPage_base {rbase : Nat → BitVec 64} {data : Nat → BitVec 64}
    (hrmap : RMapOk u.blobs img rbase u.rmap data)
    {ρ : Env} {st : St} {s : State} (hcore : Core u ρ s0 st s rbase)
    {rn : Reg} {k k' b b' off off' : Nat}
    (hm : lookupRMap u.rmap k = some (b', off'))
    (hreg : getR st.regs rn.toNat = .roPage k' b off)
    (heq : k' = k ∧ b' = b ∧ off' = off) (hrn : rn ≠ 31#5) :
    s.readGprSp rn .x = pageOf (data k) ∧ data k = rbase b + BitVec.ofNat 64 off := by
  obtain ⟨hk, hb, ho⟩ := heq
  subst hk hb ho
  have hdk := hrmap.2 k' b' off' (lookupRMap_mem hm)
  have hlt := toNat_lt hrn
  have hv := (hcore.regs rn.toNat hlt).1
  rw [hreg] at hv
  refine ⟨?_, hdk⟩
  rw [readGprSp_eq _ _ _ hrn, readGpr_eq, hdk]
  exact hv

theorem memLoI_ok {rbase : Nat → BitVec 64} (hu : RoSetup img base callee rbase u C s0)
    {k : Nat → St → Res} (hk : ContRo u base rbase C s0 k)
    {ρ : Env} {st : St} {m : Mem} {s : State} {pc key : Nat} {op : LoMem} {rt rn : Reg} {p : Prog} {data : Nat → BitVec 64}
    (hrmap : RMapOk u.blobs img rbase u.rmap data)
    (h : memLoI u pc st op rt rn key (k (pc + 1)) = .ok p) (hr : Rel u s0 ρ st m s rbase)
    (hpc : s.pc = pcOf base pc) (hslot : SlotAt img callee data (pcOf base pc) (.memLo op rt rn key)) :
    OutRo u base rbase C s0 1 ρ st.n m p s := by
  have h0 := hr.core ρ (Agree.refl _ _)
  have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
  unfold memLoI at h
  split at h
  · rename_i b' off' k' b off hm hreg
    split at h
    · rename_i hcond
      obtain ⟨hk1, hb1, ho1, hrn⟩ := hcond
      subst hk1 hb1 ho1
      obtain ⟨hbase, hdk⟩ := roPage_base hrmap h0 hm hreg ⟨rfl, rfl, rfl⟩ hrn
      have hne : (rn == Reg.sp) = false := beq_eq_false_iff_ne.2 hrn
      cases op with
      | str _ _ =>
        unfold roLoadAt at h; split at h <;> cases h
      | fstr =>
        unfold roLoadAt at h; split at h <;> cases h
      | ldr mw signed wd =>
        refine roLoadAt_ok hu hk hrmap h hr hpc fun v => ?_
        cases signed
        · obtain ⟨rfl, w, imm, h1, h2, h3⟩ := hslot
          have hload := word_loaded h1 (hu.loaded h0)
          rw [← hpc] at hload
          intro hv
          simp only [next1, next1_word hal hload h2, execInstr]
          have haddr : evalAddr s mw (.unsignedOff rn imm) = .ok (rbase b' + BitVec.ofNat 64 off', none) := by
            simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, hbase, h3, page_low, hdk]
          simp only [haddr, wbHasAlias, Bool.false_eq_true, ite_false, hv]
          rfl
        · obtain ⟨w, imm, h1, h2, h3⟩ := hslot
          have hload := word_loaded h1 (hu.loaded h0)
          rw [← hpc] at hload
          intro hv
          simp only [next1, next1_word hal hload h2, execInstr]
          have haddr : evalAddr s mw (.unsignedOff rn imm) = .ok (rbase b' + BitVec.ofNat 64 off', none) := by
            simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, hbase, h3, page_low, hdk]
          simp only [haddr, wbHasAlias, Bool.false_eq_true, ite_false, hv]
          rfl
      | fldr =>
        refine roLoadAt_ok hu hk hrmap h hr hpc fun v => ?_
        obtain ⟨w, imm, h1, h2, h3, h4⟩ := hslot
        have hload := word_loaded h1 (hu.loaded h0)
        rw [← hpc] at hload
        intro hv
        have haddr : evalAddr s .x (.unsignedOff rn imm) = .ok (rbase b' + BitVec.ofNat 64 off', none) := by
          simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, hbase]
          rw [show imm.setWidth 64 <<< MemWidth.scale .x = data k' &&& 0xfff#64 from h4, page_low, hdk]
        have hexec : execDM s (.ldr rt (.unsignedOff rn imm)) = some (advance (putD s rt v)) := by
          simp only [execDM, haddr, hv]
          rfl
        have hrun := next1_dm hal hload h2 h3 hexec
        unfold runN at hrun
        cases hn : next1 s with
        | none => simp [hn] at hrun
        | some t => simp only [hn, Option.bind_some, runN, Option.some.injEq] at hrun; subst hrun; rfl
    · cases h
  · cases h

theorem litAtI_ok {rbase : Nat → BitVec 64} (hu : RoSetup img base callee rbase u C s0)
    {k : Nat → St → Res} (hk : ContRo u base rbase C s0 k)
    {ρ : Env} {st : St} {m : Mem} {s : State} {pc key : Nat} {op : LoMem} {rt : Reg} {p : Prog} {data : Nat → BitVec 64}
    (hrmap : RMapOk u.blobs img rbase u.rmap data)
    (h : litAtI u pc st op rt key (k (pc + 1)) = .ok p) (hr : Rel u s0 ρ st m s rbase)
    (hpc : s.pc = pcOf base pc) (hslot : SlotAt img callee data (pcOf base pc) (.litAt op rt key)) :
    OutRo u base rbase C s0 1 ρ st.n m p s := by
  have h0 := hr.core ρ (Agree.refl _ _)
  have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
  unfold litAtI at h
  split at h
  · rename_i b off hm
    have hdk := hrmap.2 key b off (lookupRMap_mem hm)
    cases op with
    | ldr mw signed wd =>
      cases mw <;> cases signed <;> cases wd <;> simp only [reduceCtorEq] at h
      · obtain ⟨w, imm, h1, h2, h3⟩ := hslot
        have hload := word_loaded h1 (hu.loaded h0)
        rw [← hpc] at hload
        refine roLoadAt_ok hu hk hrmap h hr hpc fun v hv => ?_
        simp only [next1, next1_word hal hload h2, execInstr, hpc, h3, hdk, hv]
      · obtain ⟨w, imm, h1, h2, h3⟩ := hslot
        have hload := word_loaded h1 (hu.loaded h0)
        rw [← hpc] at hload
        refine roLoadAt_ok hu hk hrmap h hr hpc fun v hv => ?_
        simp only [next1, next1_word hal hload h2, execInstr, hpc, h3, hdk, hv]
      · obtain ⟨w, imm, h1, h2, h3⟩ := hslot
        have hload := word_loaded h1 (hu.loaded h0)
        rw [← hpc] at hload
        refine roLoadAt_ok hu hk hrmap h hr hpc fun v hv => ?_
        simp only [next1, next1_word hal hload h2, execInstr, hpc, h3, hdk, hv]
    | _ => simp at h
  · cases h

theorem page_ok_ro {rbase : Nat → BitVec 64} (hu : RoSetup img base callee rbase u C s0)
    {k : Nat → St → Res} (hk : ContRo u base rbase C s0 k)
    {ρ : Env} {st : St} {m : Mem} {s : State} {pc key : Nat} {rd : Reg} {p : Prog} {data : Nat → BitVec 64}
    (hrmap : RMapOk u.blobs img rbase u.rmap data)
    (h : k (pc + 1) { st with regs := putR st.regs rd.toNat (pageRV u pc key) } = .ok p)
    (hr : Rel u s0 ρ st m s rbase) (hpc : s.pc = pcOf base pc)
    (hslot : SlotAt img callee data (pcOf base pc) (.page rd key)) :
    OutRo u base rbase C s0 1 ρ st.n m p s := by
  have h0 := hr.core ρ (Agree.refl _ _)
  have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
  obtain ⟨w, imm, h1, h2, h3⟩ := hslot
  have hload := word_loaded h1 (hu.loaded h0)
  rw [← hpc] at hload
  have hval : pageOf s.pc + (imm.signExtend 64 <<< 12) = pageOf (data key) := by
    rw [hpc]; exact h3
  have hrv : ∀ ρ', Agree st.n ρ' ρ → RVok ρ' s0 (bot u s0) (pageRV u pc key) (pageOf (data key)) rbase := by
    intro _ _
    unfold pageRV
    cases hm : lookupRMap u.rmap key with
    | none =>
      show pageOf (data key) = pageAt s0 pc
      unfold pageAt
      rw [hu.entry, word_loaded h1 hu.code, Option.bind_some, h2]
      exact h3.symm
    | some q =>
      obtain ⟨b, off⟩ := q
      show pageOf (data key) = pageOf (rbase b + BitVec.ofNat 64 off)
      rw [hrmap.2 key b off (lookupRMap_mem hm)]
  have hstep : step s = .next (advance (s.writeGpr rd .x (pageOf (data key)))) := by
    rw [next1_word hal hload h2]
    unfold execInstr
    dsimp only
    rw [show (s.pc &&& ~~~0xfff#64) = pageOf s.pc from rfl, hval]
  exact goes_ok_ro hk hstep (write_pc _ _ _ _) hpc h (putReg_ro hr rd hrv) (fun _ => rfl)

theorem page_base_ro {rbase : Nat → BitVec 64} (hu : RoSetup img base callee rbase u C s0)
    {data : Nat → BitVec 64} (hpl : Placed img base u.code callee data)
    {ρ : Env} {st : St} {s : State} (hcore : Core u ρ s0 st s rbase) {rn : Reg} {i key : Nat}
    (hreg : pgOf (getR st.regs rn.toNat) = some i) (hkey : pageKey u i = some key) (hrn : rn ≠ 31#5) :
    s.readGprSp rn .x = pageOf (data key) := by
  have hrn' := toNat_lt hrn
  have hpage : pageAt s0 i = pageOf (data key) := by
    unfold pageKey at hkey
    split at hkey
    · rename_i rd k' hs
      cases hkey
      obtain ⟨w', imm', g1, g2, g3⟩ := hpl i _ hs
      unfold pageAt
      rw [hu.entry, word_loaded g1 hu.code, Option.bind_some, g2]
      exact g3
    · cases hkey
  have h5 := (hcore.regs rn.toNat hrn').1
  have h6 : gpr s rn.toNat = pageAt s0 i := by
    unfold pgOf at hreg
    split at hreg <;> rename_i hv <;> first | (cases hreg; rw [hv] at h5; exact h5) | cases hreg
  rw [← hpage, ← h6]
  unfold State.readGprSp gpr
  rw [dite_eq_left hrn', dite_eq_left hrn']
  rfl

theorem dataI_ok_ro {rbase : Nat → BitVec 64} (hu : RoSetup img base callee rbase u C s0)
    {data : Nat → BitVec 64} (hpl : Placed img base u.code callee data) (hval : Holds img u.data data)
    {k : Nat → St → Res} (hk : ContRo u base rbase C s0 k)
    {ρ : Env} {st : St} {m : Mem} {s : State} {pc key : Nat} {rt rn : Reg} {p : Prog}
    (h : dataI u pc st rt rn key (k (pc + 1)) = .ok p) (hr : Rel u s0 ρ st m s rbase) (hpc : s.pc = pcOf base pc)
    (hslot : SlotAt img callee data (pcOf base pc) (.loadD rt rn key)) :
    OutRo u base rbase C s0 1 ρ st.n m p s := by
  have hcore := hr.core ρ (Agree.refl _ _)
  have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
  obtain ⟨w, imm, h1, h2, h3, h4⟩ := hslot
  have hload := word_loaded h1 (hu.loaded hcore)
  rw [← hpc] at hload
  unfold dataI at h
  split at h
  · rename_i i v hreg hv
    split at h
    · rename_i hc
      obtain ⟨hkey, hrn⟩ := hc
      have hbase := page_base_ro hu hpl hcore hreg hkey hrn
      have hread : readMem s .x (data key) = some v := by
        have h5 := ld64_shift img s 0#64 (data key) v (hval key v hv)
          (fun x b hx => by rw [BitVec.zero_add]; exact hu.loaded hcore x b hx)
        rwa [BitVec.zero_add] at h5
      have hne : (rn == Reg.sp) = false := beq_eq_false_iff_ne.2 hrn
      have haddr : evalAddr s .x (.unsignedOff rn imm) = .ok (data key, none) := by
        simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, hbase]
        rw [show imm.setWidth 64 <<< MemWidth.scale .x = data key &&& 0xfff#64 from h4, page_low]
      have hexec : execDM s (.ldr rt (.unsignedOff rn imm)) = some (advance (putD s rt v)) := by
        simp only [execDM, haddr, hread, Option.map_some]
        rfl
      refine OutRo.after (a := 1) (next1_dm hal hload h2 h3 hexec) (hk (pc + 1) _ p ρ m _ h ((roEmit_d_lit_ok hr).pc _) ?_) fun _ => rfl
      show s.pc + 4#64 = _
      rw [hpc, pc_next]
    · cases h
  · cases h

theorem dataQ_ok_ro {rbase : Nat → BitVec 64} (hu : RoSetup img base callee rbase u C s0)
    {data : Nat → BitVec 64} (hpl : Placed img base u.code callee data) (hval : Holds img u.data data)
    {k : Nat → St → Res} (hk : ContRo u base rbase C s0 k)
    {ρ : Env} {st : St} {m : Mem} {s : State} {pc key : Nat} {rt rn : Reg} {p : Prog}
    (h : dataQ u pc st rt rn key (k (pc + 1)) = .ok p) (hr : Rel u s0 ρ st m s rbase) (hpc : s.pc = pcOf base pc)
    (hslot : SlotAt img callee data (pcOf base pc) (.loadQ rt rn key)) :
    OutRo u base rbase C s0 1 ρ st.n m p s := by
  have hcore := hr.core ρ (Agree.refl _ _)
  have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
  obtain ⟨w, off, h1, h2, h3, h4, h5, h6⟩ := hslot
  have hload := word_loaded h1 (hu.loaded hcore)
  rw [← hpc] at hload
  unfold dataQ at h
  split at h
  · rename_i i lo hi hreg hlo hhi
    split at h
    · rename_i hc
      obtain ⟨hkey, hrn⟩ := hc
      have hbase := page_base_ro hu hpl hcore hreg hkey hrn
      have hread {a v : BitVec 64} (ha : dwordAt img a = some v) : readMem s .x a = some v := by
        have h5 := ld64_shift img s 0#64 a v ha (fun x b hx => by rw [BitVec.zero_add]; exact hu.loaded hcore x b hx)
        rwa [BitVec.zero_add] at h5
      have hne : (rn == Reg.sp) = false := beq_eq_false_iff_ne.2 hrn
      have hadd : s.readGprSp rn .x + off = data key := by rw [hbase, h5, page_low]
      have hexec : execV s (.ldq rt rn off) = some (advance (putQ s rt (hi ++ lo))) := by
        unfold execV
        dsimp only
        rw [hne, Bool.false_and, ite_eq_right Bool.false_ne_true, hadd, hread (hval key lo hlo), ← h6, hread (hval (key + 1) hi hhi)]
        rfl
      have hrel : Rel u s0 ρ { st with regs := putR st.regs (vkey rt) (.full (.lit (hi ++ lo).toNat)) } m (putQ s rt (hi ++ lo)) rbase := by
        refine ⟨fun ρ' hρ => ?_, hr.zone.of_mem rfl⟩
        have hc := hr.core ρ' hρ
        exact hc.of_same (regs_vec hc.regs rt fun _ => rfl) hc.fl (hc.vec.set rt (fun _ => rfl) (lit128 _)) hc.sp hc.spLe rfl rfl
      refine OutRo.after (a := 1) (next1_vec hal hload h2 h3 h4 hexec) (hk (pc + 1) _ p ρ m _ h (hrel.pc _) ?_) fun _ => rfl
      show s.pc + 4#64 = _
      rw [hpc, pc_next]
    · cases h
  · cases h

theorem okRV_ok_ro {rbase : Nat → BitVec 64} {ρ ρ' : Env} {as : List (Width × E)} {s0 : State} {bt : BitVec 64} {t c : RV} {v : BitVec 64}
    (h : okRVRo as t c = true) (hv : RVok ρ s0 bt c v rbase)
    (ha : ∀ (j : Nat) (w : Width) (e : E), as[j]? = some (w, e) → ρ' j = Val.mk w (e.ev ρ w)) : RVok ρ' s0 bt t v rbase := by
  unfold okRVRo at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    exact hv
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hv
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨rfl, harg⟩ := h
    have h1 : ev64 ρ' (.var .x _) = ev64 ρ _ := (var_ev (ha _ .x _ harg)).1.symm
    show v = rbase _ + ev64 ρ' (.var .x _)
    rw [h1]
    exact hv
  · by_cases htj : t = .junk
    · subst htj; trivial
    · exact okRV_ok h hv ha

theorem jump_ok_ro {rbase : Nat → BitVec 64} (hu : RoSetup img base callee rbase u C s0)
    {h pc : Nat} {t : Head} {st : St} {p : Prog} {ρ : Env} {m : Mem} {s : State}
    (ht : u.heads[h]? = some t) (hj : jumpToRo u.heads h pc st = .ok p) (hr : Rel u s0 ρ st m s rbase)
    (hpc : s.pc = pcOf base t.pc) : OutRo u base rbase C s0 0 ρ st.n m p s := by
  unfold jumpToRo at hj
  rw [ht] at hj
  dsimp only at hj
  cases has : argsFor t.st st t.params 0 with
  | none => simp [has] at hj
  | some as =>
    rw [has] at hj
    dsimp only at hj
    by_cases hok : okHeadRo t.st st as = true
    · rw [ite_eq_left hok] at hj
      cases hj
      unfold okHeadRo at hok
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hok
      obtain ⟨⟨⟨hsp, hvec⟩, hregs⟩, hcells⟩ := hok
      have hlen : as.length = t.params.length := by
        have h1 : ∀ (ws : List Width) (j : Nat) (es : List (Width × E)), argsFor t.st st ws j = some es → es.map Prod.fst = ws := by
          intro ws
          induction ws with
          | nil => intro j es he; cases he; rfl
          | cons w ws ih =>
            intro j es he
            simp only [argsFor, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
            obtain ⟨e, _, es', h1, rfl⟩ := he
            simp only [List.map_cons, ih _ _ h1]
        have := h1 t.params 0 as has
        rw [← this, List.length_map]
      have ha (j : Nat) (w : Width) (e : E) (he : as[j]? = some (w, e)) : envOf (argVals ρ as) j = Val.mk w (e.ev ρ w) := by
        simp only [envOf, List.getD_eq_getElem?_getD, argVals, List.getElem?_map, he, Option.map_some, Option.getD_some]
      left
      refine ⟨0, s, Nat.zero_le _, rfl, .inr ⟨h, argVals ρ as, m, ⟨t, ht, ?_, ⟨fun ρ' hρ => ?_, hr.zone⟩, hpc⟩, fun _ => rfl⟩⟩
      · have h1 : ∀ (ws : List Width) (j : Nat) (es : List (Width × E)), argsFor t.st st ws j = some es → es.map Prod.fst = ws := by
          intro ws
          induction ws with
          | nil => intro j es he; cases he; rfl
          | cons w ws ih =>
            intro j es he
            simp only [argsFor, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
            obtain ⟨e, _, es', h1, rfl⟩ := he
            simp only [List.map_cons, ih _ _ h1]
        rw [argVals_wd, h1 t.params 0 as has]
      · have hcore := hr.core ρ (Agree.refl _ _)
        have hfl := (hu.heads h t ht).1
        have htn := (hu.heads h t ht).2
        have ha' (j : Nat) (w : Width) (e : E) (he : as[j]? = some (w, e)) : ρ' j = Val.mk w (e.ev ρ w) := by
          have hjlt : j < t.params.length := by
            rw [← hlen]
            rcases Nat.lt_or_ge j as.length with h' | h'
            · exact h'
            · rw [List.getElem?_eq_none h'] at he; cases he
          rw [hρ j (by omega)]
          exact ha j w e he
        refine ⟨fun r hr31 => ⟨okRV_ok_ro (hregs r hr31) (hcore.regs r hr31).1 ha', fun c => (hcore.regs r hr31).2.1 (okVec_held hvec (by omega) c), fun b c => absurd c (okVec_cap hvec)⟩,
          fun c g hk => ?_, okVec_ok hvec hcore.vec ha', by rw [hsp]; exact hcore.sp, by rw [hsp]; exact hcore.spLe, fun c hc => ?_, hcore.out, hcore.mapped⟩
        · rw [hfl] at hk; cases hk
        · have h1 := hcells c hc
          cases hf : findCell c.off c.wd st.cells with
          | none => rw [hf] at h1; cases h1
          | some cv =>
            rw [hf] at h1
            have hcell := findCell_mem hf
            have hcw : ∀ {o : Nat} {wd : MemWidth} {cs : List Cell} {v : RV}, findCell o wd cs = some v →
                ∃ d ∈ cs, d.off = o ∧ d.wd = wd ∧ d.rv = v := by
              intro o wd cs v h
              induction cs with
              | nil => cases h
              | cons d t ih =>
                unfold findCell at h
                split at h
                · rename_i hd; cases h; exact ⟨d, List.mem_cons_self, hd.1, hd.2, rfl⟩
                · obtain ⟨d', h1, h2⟩ := ih h; exact ⟨d', List.mem_cons_of_mem _ h1, h2⟩
            obtain ⟨d, hd, hdo, hdw, hdr⟩ := hcw hf
            obtain ⟨⟨x, h5, h6⟩, h7, h8⟩ := hcore.cells d hd
            rw [hdr] at h5
            rw [hdo, hdw] at h6 h7 h8
            exact ⟨⟨x, okRV_ok_ro h1 h5 ha', h6⟩, h7, h8⟩
    · rw [ite_eq_right hok] at hj; cases hj

theorem ro_callArgs_ok {rbase : Nat → BitVec 64} {ρ : Env} {bt : BitVec 64} {st : St} {s : State}
    (hr : RegsOk ρ s0 bt st.regs s rbase) (hv : VecOk ρ s0 st.regs s)
    {locs : List Nat} {ws : List Width} {j : Nat} {as : List (Width × E)}
    (h : callArgs st locs ws j = some as) :
    as.map Prod.fst = ws ∧ ∀ i v, (argVals ρ as)[i]? = some v →
      ArgAt s (locs.getD (j + i) (j + i)) v ∧ (locs.getD (j + i) (j + i) < 30 ∨ 64 ≤ locs.getD (j + i) (j + i)) := by
  have heq : ∀ r w, rdE (eraseRoSt st) r w = rdE st r w := fun r w => by
    unfold rdE
    split
    · rfl
    · simp only [eraseRoSt, getR_eraseRoRegs]
      cases hq : getR st.regs r.toNat <;> cases w <;> rfl
  have hca : callArgs (eraseRoSt st) locs ws j = some as := by
    induction ws generalizing j as with
    | nil => exact h
    | cons w ws ih =>
      simp only [callArgs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
      obtain ⟨e, he, es, h1, rfl⟩ := h
      refine ⟨e, ?_, es, ih h1, rfl⟩
      unfold rdK at he ⊢
      split at he
      · rw [ite_eq_left (by assumption)]; rw [heq]; exact he
      · split at he
        · rw [ite_eq_right (by assumption), ite_eq_left (by assumption)]
          unfold rdD at he ⊢; simp only [eraseRoSt, getR_eraseRoRegs]
          cases hq : getR st.regs (vkey (BitVec.ofNat 5 (locs.getD j j - 64))) <;> rw [hq] at he <;> first | exact he | cases he
        · cases he
  exact callArgs_ok (eraseRo_regsOk hr) (eraseRo_vecOk hv) hca

theorem ro_res_ok {rbase : Nat → BitVec 64} {ρ : Env} {bt : BitVec 64} {n : Nat} {t : State} {w : Width} {r : BitVec w.bits}
    (h : ResAt t w r) (hn : ρ n = Val.mk w r) : RVok ρ s0 bt (resRV n w) (gpr t 0) rbase := by
  have hv := var_ev hn
  cases w
  · show (gpr t 0).setWidth 32 = _
    rw [show (gpr t 0).setWidth 32 = r from h, ← hv.2]; exact (of64_zx .w _).symm
  · show gpr t 0 = _ ∧ _
    rw [show gpr t 0 = r from h]; exact hv

theorem ro_kept_ok {rbase : Nat → BitVec 64} {ρ : Env} {st : St} {s : State}
    (hcore : Core u ρ s0 st s rbase) {r : Nat}
    (h : getR st.regs r = .init r ∨ getR st.regs (r + 128) = .init r) :
    gpr s r = gpr s0 r ∧ (64 ≤ r → r < 96 → low64 s (r - 64) = low64 s0 (r - 64)) := by
  have h1 : getR (eraseRoSt st).regs r = .init r ∨ getR (eraseRoSt st).regs (r + 128) = .init r := by
    simp only [eraseRoSt, getR_eraseRoRegs]
    rcases h with h | h <;> rw [h]
    · exact .inl rfl
    · exact .inr rfl
  exact kept_ok (eraseRo_core hcore) h1

theorem enter_ok_ro {rbase : Nat → BitVec 64} (hu : RoSetup img base callee rbase u C s0)
    {ρ : Env} {st : St} {s s1 : State} {g : Nat} {c : Callee} {as : List (Width × E)}
    (hcore : Core u ρ s0 st s rbase) (hc : u.callees[g]? = some c) (hsp : st.sp % 16 = 0) (hdep : c.sig.depth ≤ st.sp)
    (has : callArgs st c.sig.locs c.sig.args 0 = some as) (hpc : s1.pc = callee g) (hal : (callee g).toNat % 4 = 0)
    (hmem : s1.mem = s.mem) (hse : s1.sp = s.sp) (hvr : s1.vregs = s.vregs) (gne : ∀ r, r ≠ 30 → gpr s1 r = gpr s r) :
    (∀ a, InStack s1.sp c.sig.depth a → ∃ i, i < st.sp ∧ a = bot u s0 + BitVec.ofNat 64 i) ∧
      (∀ r, (if c.total then fun as => some (C.t c.sig.ret g as) else C.p c.sig.ret g) (argVals ρ as) = some r →
        Returns c.sig.depth c.sig.keep c.sig.ret s1 r c.sig.fret) ∧
      (c.sig.exact = true → (if c.total then fun as => some (C.t c.sig.ret g as) else C.p c.sig.ret g) (argVals ρ as) = none → Forever s1) := by
  have hdl := hu.world.depthLt
  have hle := hcore.spLe
  have hspe : s1.sp = bot u s0 + BitVec.ofNat 64 st.sp := hse.trans hcore.sp
  have hbot : bottom s1.sp c.sig.depth = bot u s0 + BitVec.ofNat 64 (st.sp - c.sig.depth) := by
    unfold bottom
    rw [hspe, show st.sp = (st.sp - c.sig.depth) + c.sig.depth by omega, ← ofNat_add64, ← BitVec.add_assoc,
      BitVec.add_sub_cancel, show st.sp - c.sig.depth + c.sig.depth - c.sig.depth = st.sp - c.sig.depth by omega]
  have hin (a : BitVec 64) (ha : InStack s1.sp c.sig.depth a) :
      ∃ i, i < st.sp ∧ a = bot u s0 + BitVec.ofNat 64 i := by
    unfold InStack at ha
    rw [hbot] at ha
    refine ⟨st.sp - c.sig.depth + (a - (bot u s0 + BitVec.ofNat 64 (st.sp - c.sig.depth))).toNat, by omega, ?_⟩
    rw [← add_off]
    exact add_of_sub _ _
  have hsub (a : BitVec 64) (ha : InStack s1.sp c.sig.depth a) : InStack s0.sp u.sig.depth a := by
    obtain ⟨i, hi, rfl⟩ := hin a ha
    exact inStack hu.world (by omega)
  have hpre : Pre img (callee g) c.sig.depth s1 := by
    refine ⟨hpc, hal, ?_, fun a b ha => ?_, fun a b ha hi => ?_, fun a ha => ?_⟩
    · have h4 := hu.world.spAl
      have h5 := hu.world.depthAl
      rw [hspe]
      unfold bot bottom
      rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    · rw [hmem]; exact hu.loaded hcore a b ha
    · exact hu.apart a b ha (hsub a hi)
    · rw [hmem]; exact hcore.mapped a (hu.world.stack a (hsub a ha))
  obtain ⟨a1, a2⟩ := ro_callArgs_ok hcore.regs hcore.vec has
  have hlow (r : Nat) : low64 s1 r = low64 s r := by
    unfold low64 vreg; rw [hvr]
  have hargs : ArgsAt s1 (argVals ρ as) c.sig.locs := by
    intro i v hi
    obtain ⟨h4, h5⟩ := a2 i v hi
    rw [show 0 + i = i by omega] at h4 h5
    generalize c.sig.locs.getD i i = key at h4 h5 ⊢
    have h6 : keyReg s1 key = keyReg s key := by
      rcases h5 with h5 | h5
      · rw [keyReg_lt _ (by omega), keyReg_lt _ (by omega)]; exact gne key (by omega)
      · rw [keyReg_ge _ h5, keyReg_ge _ h5]; exact hlow _
    cases v <;> simp only [ArgAt, h6] at h4 ⊢ <;> exact h4
  exact ⟨hin, hu.calls g c hc s1 (argVals ρ as) hpre (by rw [argVals_wd, a1]) hargs⟩

theorem callI_ok_ro {rbase : Nat → BitVec 64} (hu : RoSetup img base callee rbase u C s0)
    {k : Nat → St → Res} (hk : ContRo u base rbase C s0 k)
    {ρ : Env} {st : St} {m : Mem} {s : State} {pc g : Nat} {p : Prog} {data : Nat → BitVec 64}
    (h : callI u pc st g (k (pc + 1)) = .ok p) (hr : Rel u s0 ρ st m s rbase) (hpc : s.pc = pcOf base pc)
    (hslot : SlotAt img callee data (pcOf base pc) (.call g)) : OutRo u base rbase C s0 1 ρ st.n m p s := by
  have hcore := hr.core ρ (Agree.refl _ _)
  have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
  obtain ⟨w, imm, h1, h2, h3⟩ := hslot
  have hload := word_loaded h1 (hu.loaded hcore)
  rw [← hpc] at hload h3
  have hs := next1_word hal hload h2
  unfold callI at h
  split at h
  · cases h
  · rename_i c hc
    split at h
    · rename_i hcond
      obtain ⟨hsp, hdep, hzone, hex⟩ := hcond
      split at h
      · cases h
      · rename_i as has
        obtain ⟨q, hq, rfl⟩ := map_ok h
        have hdl := hu.world.depthLt
        have hle := hcore.spLe
        generalize hs1 : (s.writeGpr Reg.lr .x (s.pc + 4#64)).setPc (callee g) = s1
        have hstep : runN 1 s = some s1 := by
          refine one (hs.trans ?_)
          show StepOut.next ((s.writeGpr Reg.lr .x (s.pc + 4#64)).setPc (s.pc + (imm.signExtend 64 <<< 2))) = _
          rw [h3, hs1]
        have g30 : gpr s1 30 = s.pc + 4#64 := by
          rw [← hs1]; exact gpr_write_self s 30#5 .x _ (by decide)
        have gne (r : Nat) (hr30 : r ≠ 30) : gpr s1 r = gpr s r := by
          rw [← hs1]; exact gpr_write_ne s 30#5 .x _ r hr30
        have hmem : s1.mem = s.mem := by rw [← hs1]; exact write_mem _ _ _ _
        have hspe : s1.sp = bot u s0 + BitVec.ofNat 64 st.sp := by rw [← hcore.sp, ← hs1]; exact write_sp _ _ _ _
        have hvr : s1.vregs = s.vregs := by rw [← hs1]; exact write_vregs _ _ _ _
        have hlow (r : Nat) : low64 s1 r = low64 s r := by unfold low64 vreg; rw [hvr]
        obtain ⟨hin, m1, m2⟩ := enter_ok_ro hu hcore hc hsp hdep has (by rw [← hs1]; rfl) (by
          rw [← h3, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega) hmem (by rw [← hs1]; exact write_sp _ _ _ _) hvr gne
        have hsub (a : BitVec 64) (ha : InStack s1.sp c.sig.depth a) : InStack s0.sp u.sig.depth a := by
          obtain ⟨i, hi, rfl⟩ := hin a ha; exact inStack hu.world (by omega)
        have hhigh (i : Nat) (h1 : st.sp ≤ i) (h2 : i < 2 ^ 64) : ¬ InStack s1.sp c.sig.depth (bot u s0 + BitVec.ofNat 64 i) := by
          intro ha
          obtain ⟨j, hj, e⟩ := hin _ ha
          exact at_ne h2 (by omega) (by omega) e
        have fin (r : BitVec c.sig.ret.bits) (hret : Returns c.sig.depth c.sig.keep c.sig.ret s1 r c.sig.fret) (p : Prog)
            (hrun : ∀ F : Blocks u.sig.ret, p.run C F st.n ρ m = q.run C F (st.n + 1) (ρ.set st.n (Val.mk c.sig.ret r)) m) :
            OutRo u base rbase C s0 1 ρ st.n m p s := by
          obtain ⟨j, t, r1, r2, r3⟩ := hret
          have hrun2 : runN (1 + j) s = some t := by rw [runN_of hstep j]; exact r1
          have hgo := hk (pc + 1) (afterCall st c.sig) q (ρ.set st.n (Val.mk c.sig.ret r)) m t hq ?_ ?_
          · rcases OutRo.after hrun2 hgo hrun with ⟨k', t', b1, b2⟩ | b1
            · exact .inl ⟨k', t', by omega, b2⟩
            · exact .inr b1
          · refine ⟨fun ρ' hρ => ?_, fun o b ho => ?_⟩
            · obtain ⟨hag, hn⟩ := Agree.set hρ
              have hc' := hr.core ρ' hag
              have hheld (k : Nat) (h : getR (afterCall st c.sig).regs (k + 128) = .init k) :
                  getR st.regs (k + 128) = .init k ∧ k ∈ c.sig.keep ∧ k ≠ 30 := by
                unfold afterCall at h; dsimp only at h; split at h
                · exact havoc_held (getR_held _ _ _ _ (by omega) h).1
                · exact havoc_held (getR_held _ _ _ _ (by omega) h).1
              have hcap (k b : Nat) : getR (afterCall st c.sig).regs (k + 256) ≠ .low (.lit b) := by
                intro h; unfold afterCall at h; dsimp only at h; split at h
                · exact havoc_cap (getR_cap _ _ _ _ _ (by omega) h).1
                · exact havoc_cap (getR_cap _ _ _ _ _ (by omega) h).1
              refine ⟨fun r' hr' => ⟨?_, fun hh => ?_, fun b hh => absurd hh (hcap r' b)⟩, fun _ _ hx => (by cases hx),
                fun r' => ⟨?_, fun hh => ?_, fun b hh => absurd hh (hcap (vkey r') b)⟩, ?_, hc'.spLe, fun d hd => ?_, fun a ha => ?_, fun a ha => ?_⟩
              · have hold : RVok ρ' s0 (bot u s0) (getR (havoc c.sig.keep st.regs) r') (gpr t r') rbase := by
                  unfold havoc
                  rw [getR_map _ _ _ _ (List.mem_append_left _ (List.mem_range.2 hr')), ite_eq_left (by omega)]
                  split
                  · rename_i hkeep
                    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at hkeep
                    rw [r3.regs r' hkeep.2, gne r' hkeep.1]
                    exact (hc'.regs r' hr').1
                  · trivial
                show RVok _ _ _ (getR (afterCall st c.sig).regs r') _ _
                unfold afterCall; dsimp only
                cases hf : c.sig.fret
                · rw [ite_eq_right Bool.false_ne_true, getR_put _ _ _ _ (by omega)]; rw [hf] at r2
                  by_cases h0 : r' = 0
                  · subst h0; rw [ite_eq_left ⟨rfl, by decide⟩]; exact ro_res_ok r2 hn
                  · rw [ite_eq_right (fun c => h0 c.1)]; exact hold
                · rw [ite_eq_left rfl, getR_put _ _ _ _ (by omega), ite_eq_right (by omega)]; exact hold
              · obtain ⟨h9, h10, h11⟩ := hheld r' hh
                rw [r3.regs r' h10, gne r' h11]; exact (hc'.regs r' hr').2.1 h9
              · have hold : VOk ρ' s0 (getR (havoc c.sig.keep st.regs) (vkey r')) (vreg t r') := by
                  unfold havoc
                  have h64 : 64 ≤ vkey r' ∧ vkey r' < 96 := by unfold vkey; omega
                  have hm : vkey r' ∈ List.range 31 ++ (List.range 32).map (64 + ·) :=
                    List.mem_append_right _ (List.mem_map.2 ⟨r'.toNat, List.mem_range.2 (by omega), rfl⟩)
                  rw [getR_map _ _ _ _ hm, ite_eq_right (by omega)]
                  split
                  · rename_i hkeep; rw [List.contains_iff_mem] at hkeep
                    have h7 := r3.fregs _ hkeep h64.1 h64.2
                    rw [hlow, low64_key, low64_key] at h7; exact lowOf_ok h7 (hc'.vec r').1
                  · trivial
                show VOk _ _ (getR (afterCall st c.sig).regs (vkey r')) _
                unfold afterCall; dsimp only
                cases hf : c.sig.fret
                · rw [ite_eq_right Bool.false_ne_true, getR_put _ _ _ _ (by unfold vkey; omega), ite_eq_right (by unfold vkey; omega)]; exact hold
                · rw [ite_eq_left rfl, getR_put _ _ _ _ (by unfold vkey; omega)]; rw [hf] at r2
                  by_cases h0 : vkey r' = 64
                  · rw [ite_eq_left ⟨h0, by omega⟩]
                    exact fres_ok (by rw [← low64_key, h0]) r2 hn
                  · rw [ite_eq_right (fun c => h0 c.1)]; exact hold
              · obtain ⟨h9, h10, _⟩ := hheld _ hh
                have h7 := r3.fregs _ h10 (by unfold vkey; omega) (by unfold vkey; omega)
                rw [hlow, low64_key, low64_key] at h7; exact h7.trans ((hc'.vec r').2.1 h9)
              · rw [r3.sp]; exact hspe
              · have hd : d ∈ st.cells.filter fun c => decide (st.sp ≤ c.off) := hd
                rw [List.mem_filter, decide_eq_true_eq] at hd
                obtain ⟨⟨x, h4, h5⟩, h6, h7⟩ := hc'.cells d hd.1
                exact ⟨⟨x, h4, fun i hi => by rw [r3.mem _ (hhigh _ (by omega) (by omega)), hmem]; exact h5 i hi⟩, h6, h7⟩
              · rw [r3.mem a (fun hi => ha (hsub a hi)), hmem]; exact hc'.out a ha
              · exact r3.mapped a (by rw [hmem]; exact hc'.mapped a ha)
            · obtain ⟨h4, h5⟩ := hr.zone o b ho
              refine ⟨h4, ?_⟩
              have h6 : o = BitVec.ofNat 64 o.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
              have h7 : bot u s0 + BitVec.ofNat 64 u.lo + o = bot u s0 + BitVec.ofNat 64 (u.lo + o.toNat) := by
                rw [← add_off, ← h6]
              have h8 := hu.world.zoneLe
              rw [r3.mem _ (by rw [h7]; exact hhigh _ (by omega) (by omega)), hmem]; exact h5
          · rw [r3.pc, g30, hpc, pc_next]
        cases htot : c.total
        · rw [htot] at m1 m2; simp only [Bool.false_eq_true, ite_false] at m1 m2 ⊢
          cases hden : C.p c.sig.ret g (argVals ρ as) with
          | none =>
            right; refine ⟨fun F => ?_, fun hx => forever_of hstep (m2 (hex hx) hden)⟩
            simp only [Prog.run, onTop_eq, hden, Option.bind_none]
          | some r =>
            exact fin r (m1 r hden) _ fun F => by simp only [Prog.run, onTop_eq, hden, Option.bind_some]
        · rw [htot] at m1; simp only [ite_true] at m1 ⊢
          exact fin _ (m1 _ rfl) _ fun F => by simp only [Prog.run, onTop_eq]
    · cases h

theorem tail_ok_ro {rbase : Nat → BitVec 64} (hu : RoSetup img base callee rbase u C s0)
    {ρ : Env} {st : St} {m : Mem} {s : State} {pc g : Nat} {p : Prog} {data : Nat → BitVec 64}
    (h : tailI u pc st g = .ok p) (hr : Rel u s0 ρ st m s rbase) (hpc : s.pc = pcOf base pc)
    (hslot : SlotAt img callee data (pcOf base pc) (.tail g)) : OutRo u base rbase C s0 1 ρ st.n m p s := by
  have hcore := hr.core ρ (Agree.refl _ _)
  have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
  obtain ⟨w, imm, h1, h2, h3⟩ := hslot
  have hload := word_loaded h1 (hu.loaded hcore)
  rw [← hpc] at hload h3
  have hs := next1_word hal hload h2
  unfold tailI at h
  split at h
  · cases h
  · rename_i c hc
    split at h
    · rename_i hcond
      obtain ⟨hsp, hdep, hex, hlr, hret, hfret, hkeep⟩ := hcond
      split at h
      · cases h
      · rename_i as has
        have hstep : runN 1 s = some (s.setPc (callee g)) := by refine one (hs.trans ?_); rw [← h3]; rfl
        have hsp16 : st.sp % 16 = 0 := by rw [hsp]; exact hu.world.depthAl
        have ha4 : (callee g).toNat % 4 = 0 := by
          rw [← h3, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
        obtain ⟨hin, m1, m2⟩ := enter_ok_ro (s1 := s.setPc (callee g)) hu hcore hc hsp16 hdep has rfl ha4 rfl rfl rfl fun _ _ => rfl
        have fin (r : BitVec c.sig.ret.bits) (hret' : Returns c.sig.depth c.sig.keep c.sig.ret (s.setPc (callee g)) r c.sig.fret) (q : Prog)
            (hrun : ∀ F : Blocks u.sig.ret, q.run C F st.n ρ m =
              (Prog.ret (.var c.sig.ret st.n)).run C F (st.n + 1) (ρ.set st.n (Val.mk c.sig.ret r)) m) :
            OutRo u base rbase C s0 1 ρ st.n m q s := by
          obtain ⟨j, t, r1, r2, r3⟩ := hret'
          have hpost : Post u.sig.depth u.sig.keep s0 t := by
            have hk (r : Nat) (hr' : r ∈ u.sig.keep) :
                r ∈ c.sig.keep ∧ (getR st.regs r = .init r ∨ getR st.regs (r + 128) = .init r) := by
              have := List.all_eq_true.1 hkeep r hr'
              simpa only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] using this
            refine ⟨?_, ?_, fun r hr' => ?_, fun r hr' h64 h96 => ?_, fun a ha => ?_, fun a ha => ?_⟩
            · exact r3.pc.trans (ro_kept_ok hcore (.inl hlr)).1
            · rw [r3.sp]; show s.sp = s0.sp; rw [hcore.sp, hsp]; unfold bot bottom; rw [BitVec.sub_add_cancel]
            · exact (r3.regs r (hk r hr').1).trans (ro_kept_ok hcore (hk r hr').2).1
            · exact (r3.fregs r (hk r hr').1 h64 h96).trans ((ro_kept_ok hcore (hk r hr').2).2 h64 h96)
            · refine (r3.mem a fun hi => ha ?_).trans (hcore.out a ha)
              obtain ⟨i, hi, rfl⟩ := hin a hi; exact inStack hu.world (by omega)
            · exact r3.mapped a (hcore.mapped a ha)
          refine .inl ⟨1 + j, t, by omega, by rw [runN_of hstep j]; exact r1, .inl ?_⟩
          generalize c.sig.ret = w at hret r r2 hrun
          subst hret; rw [hfret] at r2
          refine ⟨r, ⟨r2, hpost⟩, fun F => (hrun F).trans ?_⟩
          simp only [Prog.run, var_self]
        cases htot : c.total
        · rw [htot] at m1 m2 h; simp only [Bool.false_eq_true, ite_false] at m1 m2 h; cases h
          cases hden : C.p c.sig.ret g (argVals ρ as) with
          | none =>
            right; refine ⟨fun F => ?_, fun hx => forever_of hstep (m2 (hex hx) hden)⟩
            simp only [Prog.run, onTop_eq, hden, Option.bind_none]
          | some r =>
            exact fin r (m1 r hden) _ fun F => by simp only [Prog.run, onTop_eq, hden, Option.bind_some]
        · rw [htot] at m1 h; simp only [ite_true] at m1 h; cases h
          exact fin _ (m1 _ rfl) _ fun F => by simp only [Prog.run, onTop_eq]
    · cases h

end

end A64Run

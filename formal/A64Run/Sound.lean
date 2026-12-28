import A64Run.FloatSound
import A64Run.Forms
import A64Run.PtrI
import A64Run.SignSound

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

theorem bit_ok {ρ : Env} {bt : BitVec 64} {st : St} {s : State} (hr : RegsOk ρ s0 bt st.regs s) {rt : Reg} {b : BitVec 6} {a : E}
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
    rw [rdE_ok hcore.regs ha, beq_zx]
    rfl
  case cbnz w' rt imm =>
    refine branch_ok (b := s.readGpr rt w' != 0#64) hk h hr hpc (fun g hg => ?_) hs
    simp only [Option.map_eq_some_iff] at hg
    obtain ⟨a, ha, rfl⟩ := hg
    rw [rdE_ok hcore.regs ha, bne, beq_zx]
    rfl
  case tbz rt b imm =>
    refine branch_ok (b := !(s.readGpr rt .x).getLsbD b.toNat) hk h hr hpc (fun g hg => ?_) hs
    simp only [Option.map_eq_some_iff] at hg
    obtain ⟨a, ha, rfl⟩ := hg
    show (!(a.ev ρ _).getLsbD b.toNat) = _
    rw [bit_ok hcore.regs ha]
  case tbnz rt b imm =>
    refine branch_ok (b := (s.readGpr rt .x).getLsbD b.toNat) hk h hr hpc (fun g hg => ?_) hs
    simp only [Option.map_eq_some_iff] at hg
    obtain ⟨a, ha, rfl⟩ := hg
    exact bit_ok hcore.regs ha
  case pac kd =>
    cases kd
    case bti t =>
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

theorem getR_map (f : Nat → RV) (l : List Nat) (k : Nat) (h : k ∈ l) : getR (l.map fun r => (r, f r)) k = f k := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [List.map_cons, getR]
    split
    · rename_i e; rw [e]
    · rename_i e
      rw [List.mem_cons] at h
      rcases h with rfl | h
      · exact absurd rfl e
      · exact ih h

theorem getR_map_none (f : Nat → RV) (l : List Nat) (k : Nat) (h : k ∉ l) : getR (l.map fun r => (r, f r)) k = .init k := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.mem_cons, not_or] at h
    simp only [List.map_cons, getR]
    rw [ite_eq_right (fun e => h.1 e.symm)]
    exact ih h.2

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
  | junk => trivial

theorem fres_ok {ρ : Env} {n : Nat} {t : State} {w : Width} {r : BitVec w.bits} {v : BitVec 128}
    (hv : v.setWidth 64 = low64 t 0) (h : ResAt t w r true) (hn : ρ n = Val.mk w r) : VOk ρ s0 (fresRV n w) v := by
  cases w
  · trivial
  · show v.setWidth 64 = (ρ n).at64
    rw [hv, hn]
    exact h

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
        have hhigh (i : Nat) (h1 : st.sp ≤ i) (h2 : i < 2 ^ 64) : ¬ InStack s1.sp c.sig.depth (bot u s0 + BitVec.ofNat 64 i) := by
          intro ha
          obtain ⟨j, hj, e⟩ := hin _ ha
          exact at_ne h2 (by omega) (by omega) e
        have hpre : Pre img (callee g) c.sig.depth s1 := by
          refine ⟨by rw [← hs1]; rfl, ?_, ?_, fun a b ha => ?_, fun a b ha hi => ?_, fun a ha => ?_⟩
          · rw [← h3, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
            omega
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
        have hvr : s1.vregs = s.vregs := by rw [← hs1]; exact write_vregs _ _ _ _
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
        obtain ⟨m1, m2⟩ := hu.calls g c hc s1 (argVals ρ as) hpre (by rw [argVals_wd, a1]) hargs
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
              refine ⟨fun r' hr' => ?_, fun _ _ hx => (by cases hx), fun r' => ?_, ?_, hc'.spLe, fun d hd => ?_, fun a ha => ?_, fun a ha => ?_⟩
              · have hold : RVok ρ' s0 (bot u s0) (getR (havoc c.sig.keep st.regs) r') (gpr t r') := by
                  unfold havoc
                  rw [getR_map _ _ _ (List.mem_append_left _ (List.mem_range.2 hr')), ite_eq_left (by omega)]
                  split
                  · rename_i hkeep
                    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at hkeep
                    rw [r3.regs r' hkeep.2, gne r' hkeep.1]
                    exact hc'.regs r' hr'
                  · trivial
                show RVok _ _ _ (getR (afterCall st c.sig).regs r') _
                unfold afterCall
                dsimp only
                cases hf : c.sig.fret
                · rw [ite_eq_right Bool.false_ne_true, getR_put]
                  rw [hf] at r2
                  by_cases h0 : r' = 0
                  · subst h0
                    rw [ite_eq_left ⟨rfl, by decide⟩]
                    exact res_ok r2 hn
                  · rw [ite_eq_right (fun c => h0 c.1)]
                    exact hold
                · rw [ite_eq_left rfl, getR_put, ite_eq_right (by omega)]
                  exact hold
              · have hold : VOk ρ' s0 (getR (havoc c.sig.keep st.regs) (vkey r')) (vreg t r') := by
                  unfold havoc
                  have h64 : 64 ≤ vkey r' ∧ vkey r' < 96 := by unfold vkey; omega
                  have hm : vkey r' ∈ List.range 31 ++ (List.range 32).map (64 + ·) :=
                    List.mem_append_right _ (List.mem_map.2 ⟨r'.toNat, List.mem_range.2 (by omega), rfl⟩)
                  rw [getR_map _ _ _ hm, ite_eq_right (by omega)]
                  split
                  · rename_i hkeep
                    rw [List.contains_iff_mem] at hkeep
                    have h7 := r3.fregs _ hkeep h64.1 h64.2
                    rw [hlow, low64_key, low64_key] at h7
                    exact lowOf_ok h7 (hc'.vec r')
                  · trivial
                show VOk _ _ (getR (afterCall st c.sig).regs (vkey r')) _
                unfold afterCall
                dsimp only
                cases hf : c.sig.fret
                · rw [ite_eq_right Bool.false_ne_true, getR_put, ite_eq_right (by unfold vkey; omega)]
                  exact hold
                · rw [ite_eq_left rfl, getR_put]
                  rw [hf] at r2
                  by_cases h0 : vkey r' = 64
                  · rw [ite_eq_left ⟨h0, by omega⟩]
                    have h8 : (vreg t r').setWidth 64 = low64 t 0 := by
                      rw [← low64_key, h0]
                    exact fres_ok h8 r2 hn
                  · rw [ite_eq_right (fun c => h0 c.1)]
                    exact hold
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
      have hbase : s.readGprSp rn .x = pageOf (data key) := by
        have h5 := hcore.regs rn.toNat hrn'
        rw [hreg] at h5
        rw [← hpage, ← (show gpr s rn.toNat = pageAt s0 i from h5)]
        unfold State.readGprSp gpr
        rw [dite_eq_left hrn', dite_eq_left hrn']
        rfl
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
    unfold lift at h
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
        exact weak (page_ok hu hk h hr hpc (hpl pc _ hg))
      · rename_i rt rn k' hg
        exact weak (dataI_ok hu hpl hval hk h hr hpc (hpl pc _ hg))
      · rename_i w hw
        have hal : s.pc.toNat % 4 = 0 := by rw [hpc]; exact pc_aligned hu.al pc
        have hload := word_loaded (show wordAt img (pcOf base pc) = some w from hpl pc _ hw) (loaded hu hcore)
        rw [← hpc] at hload
        split at h
        · rename_i hd
          split at h
          · rename_i d hdm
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
            · rename_i v hv
              rcases vecI_ok hu.world h hr with ⟨s', h1, h2, st', p', m', h3, h4, h5⟩ | ⟨h1, h2⟩
              · refine weak (Out.after (a := 1) (next1_vec hal hload hd hdm hv h1) (hk (pc + 1) st' p' ρ m' _ h3 (h4.pc _) ?_)
                  fun F => h5 C F)
                show s'.pc + 4#64 = _
                rw [h2, hpc, pc_next]
              · exact weak (.inr ⟨fun F => h1 C F, fun hx => absurd (hu.world.exact hx) h2⟩)
        · rename_i i hi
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

end

end A64Run

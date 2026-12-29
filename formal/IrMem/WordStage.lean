import IrMem.WordTurn
set_option autoImplicit false

namespace Ir.Opt.Word

variable {W : World} {w : Word} {P : Plan} {A B : Module} {hd : Head}

theorem Meets.late {n m : Mem} {x z : State} {o : Out} (h : Core W P A B hd w x z) (l : Late W.toFixed B (.next z) o) : Meets W P A B hd w n m (.next x) o := by
  cases l with
  | refl => exact .next h
  | hop s => exact .hop h s

theorem meets_term (H : P.Ok A B) {f g : Frame} {fs gs : List Frame} {n m : Mem} {φ : Fact} {e : Term} {b : Bool} {a o o' : Out}
    (ho : Holds P A hd w W.toFixed φ f.env n m) (late : Late W.toFixed B o' o) (mate : MateT A B W.toFixed P.sub (After b φ w n m) (EndOff w) e f g fs gs a o')
    (jump : ∀ κ t x y env env', (b = true → Ext (seen w n m) κ) → t ∈ goals e → A.block? f.fn t.blk = some x → B.block? f.fn t.blk = some y → Envs W.toFixed A.tab (P.sub f.fn) env env' →
      Under P A B hd W.toFixed (φ.past b) κ ({ f with blk := t.blk, pos := 0, env := env } :: fs) ({ g with blk := t.blk, pos := 0, env := env' } :: gs))
    (toward : Toward P fs f.dest g.dest)
    (ret : ∀ o, e = .ret o → ∀ n1 m1, After b φ w n m n1 m1 → ∃ ψ, Holds P A hd w W.toFixed ψ ∅ n1 m1 ∧ fixed ψ.v = ψ.v ∧ Under P A B hd W.toFixed ψ (seen w n1 m1) fs gs) :
    Meets W P A B hd w n m a o := by
  cases mate with
  | bad => exact .bad
  | fin h => cases late; exact .fin h
  | jump h1 h2 h3 h5 h4 => exact .late (.mk (h4.holds ho) (jump _ _ _ _ _ _ h4.ext h1 h2 h3 h5)) late
  | ret h1 h2 =>
    obtain ⟨ψ, k1, k2, k3⟩ := ret _ h1 _ _ h2
    exact .late (.mk (k1.env k2) (k3.gave H toward _)) late

theorem flow_site {q : FnId} {N : Nat} {o : Bool} {la lb l : List Inst} {φ ψ : Fact} (h : P.flow A q (N + 1) o la lb φ = some ψ) (hr : P.ready q lb φ = some l) :
    P.flow A q N false la l ⟨true, φ.v, none⟩ = some ψ := by
  simp only [Plan.flow, hr] at h; exact h

theorem flow_both {q : FnId} {N : Nat} {o : Bool} {la lb : List Inst} {j : Inst} {φ ψ : Fact} (h : P.flow A q (N + 1) o la (j :: lb) φ = some ψ)
    (hr : P.ready q (j :: lb) φ = none) (calm : ∀ i l, la = i :: l → P.call? i = none ∧ P.solo A.tab.types q i φ = none) :
    ∃ i l φ', la = i :: l ∧ ReInst (P.sub q) (heard (P.hear q) i) j ∧ (i.op = .slot → o = true) ∧ P.rule A q i φ = some φ' ∧ P.flow A q N o l lb φ' = some ψ := by
  cases la with
  | nil => simp only [Plan.flow, hr] at h; cases h
  | cons i l =>
    obtain ⟨c1, c2⟩ := calm i l rfl
    simp only [Plan.flow, hr, c1, c2] at h
    split at h
    · rename_i e
      obtain ⟨⟨_, re⟩, e⟩ := e
      split at h
      · rename_i φ' hr; exact ⟨i, l, φ', rfl, reInst_spec re, e, hr, h⟩
      · cases h
    · cases h

theorem flow_end {q : FnId} {N : Nat} {o : Bool} {la : List Inst} {φ ψ : Fact} (h : P.flow A q (N + 1) o la [] φ = some ψ)
    (calm : ∀ i l, la = i :: l → P.call? i = none ∧ P.solo A.tab.types q i φ = none) : la = [] ∧ φ = ψ := by
  cases la with
  | nil => simp only [Plan.flow, Plan.ready] at h; exact ⟨rfl, Option.some.inj h⟩
  | cons i l =>
    obtain ⟨c1, c2⟩ := calm i l rfl
    simp only [Plan.flow, Plan.ready, c1, c2] at h; cases h

theorem step_lost {F : Fixed} {M : Module} {c : Choice} {f : Frame} {fs : List Frame} {n : Mem} (h : M.code f = none) :
    step F M c ⟨f :: fs, n⟩ = .fin (.wrong .stuck) := by
  unfold Module.code at h
  rw [Option.map_eq_none_iff] at h
  unfold step
  simp only [h]

theorem turn_loud (H : P.Ok A B) (hh : A.head? P.site = some hd) {f g : Frame} {fs gs : List Frame} {n m : Mem} {φ : Fact} {md : Bool} {N : Nat} {la lb : List Inst}
    (good : Good W A P w ⟨f :: fs, n⟩) (needs : P.needs f.fn = true → md = true) {r : Fact} (gives : r.e = true → P.gives md f.fn = true) (hfix : fixed r.v = r.v)
    (tell : ∀ κ', (P.isStill f.fn = true → Ext (seen w n m) κ') → Tells P A hd r κ') (line : Lined P A B W.toFixed md N f g φ la lb) (toward : Toward P fs f.dest g.dest)
    (und : ∀ κ', (P.isStill f.fn = true → Ext (seen w n m) κ') → Under P A B hd W.toFixed r κ' fs gs)
    (ho : Holds P A hd w W.toFixed φ f.env n m) (calm : (P.ready f.fn lb φ).isSome = true ∨ ∀ i l, la = i :: l → P.call? i = none ∧ P.solo A.tab.types f.fn i φ = none) :
    Halt W P A B hd w ⟨f :: fs, n⟩ ⟨g :: gs, m⟩ ∨ ∀ c o, step W.toFixed B c ⟨g :: gs, m⟩ = o → o ≠ .noChoice →
      ∃ c', Meets W P A B hd w n m (step W.toFixed A c' ⟨f :: fs, n⟩) o := by
  obtain ⟨a, b, o, ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := line.lines
  have same := line.same
  have inj := H.inj line.body
  have h2' : B.block? g.fn g.blk = some b := by rw [← same.fn, ← same.blk]; exact h2
  cases N with
  | zero => cases h7
  | succ N =>
    cases hr : P.ready f.fn lb φ with
    | some lr =>
        obtain ⟨j, k, k0, rfl, hj, hv, hk, hlost⟩ := ready_spec hr
        have h9 := flow_site h7 hr
        refine .inl ?_
        rcases H.cases f.fn with ⟨z, _⟩ | ⟨x, y, z1, z2, ⟨z, _⟩ | ⟨_, p⟩⟩
        · unfold Module.block? at h1; rw [z] at h1; cases h1
        · rw [line.loud] at z; cases z
        · have stands := (good.stands (p.sites (sited_of (P := P) h2 h4 (by rw [hj]; rfl)))).1
          have loose : P.isStill f.fn = true → False := fun hs => by
            obtain ⟨_, y', _, q1, _, _, q2⟩ := H.still hs line.loud
            obtain ⟨y'', q3, q4, q5⟩ := block_inst h2 h4
            have : y'' = y' := Option.some.inj (q3.symm.trans q1)
            subst this
            rw [q2 _ b q4 j q5] at hj; cases hj
          exact halt_site H hh same ho hv hk hlost hj stands h2' h4 (fun κ => .loud (Fact.le_refl _) needs ⟨line.loud, ⟨same.fn, same.blk, same.env, same.slots⟩, a, b, false, ψ, h1, h2, h3, (drop_cons h4).2,
            (fun e => by cases e), h6, h9, h8⟩ toward gives hfix (fun κ' _ => tell κ' fun s => (loose s).elim) fun κ' _ => und κ' fun s => (loose s).elim)
    | none =>
    replace calm := calm.resolve_left (by rw [hr]; simp)
    cases lb with
    | nil =>
      obtain ⟨rfl, rfl⟩ := flow_end h7 calm
      have ca := code_end h1 h3
      have cb := code_end h2' h4
      simp only [Plan.leaves, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at h8
      obtain ⟨⟨k1, k2⟩, k3⟩ := h8
      have free : P.isFree f.fn = true → φ.e = true := fun e => k1.resolve_left (by rw [e]; simp)
      refine .inr fun c o hB _ => ?_
      obtain ⟨c', _, late, mate⟩ := lift_term H good.here ho same (und _ fun _ => Ext.refl _).empty ca cb h6 free hB
      have soft : P.isStill f.fn = true → (!P.isFree f.fn) = true := fun hs => by
        obtain ⟨_, _, _, _, q, _⟩ := H.still hs line.loud
        rw [q]; rfl
      refine ⟨c', meets_term H ho late mate (fun κ t x y env env' ext ht hx hy he => ?_) toward fun o' e n1 m1 aft => ?_⟩
      · obtain ⟨N', line'⟩ := Lined.entry H line.loud needs (f := { f with blk := t.blk, pos := 0, env := env }) (g := { g with blk := t.blk, pos := 0, env := env' }) hx hy
          ⟨same.fn, rfl, he, same.slots⟩ rfl rfl rfl rfl
        refine .loud ?_ needs line' toward gives hfix (fun κ' x => tell κ' fun s => (ext (soft s)).trans (x s)) fun κ' x => und κ' fun s => (ext (soft s)).trans (x s)
        have := k2 t ht
        cases hf : P.isFree f.fn <;> rw [hf] at this <;> exact this
      · refine ⟨r, (tell _ fun s => aft.ext (soft s)).holds aft.off (fun e' => aft.less ?_) hfix, hfix, und _ fun s => aft.ext (soft s)⟩
        rw [e] at k3
        simp only [gives e'] at k3
        simpa using k3
    | cons j lb =>
        obtain ⟨i, l, φ', rfl, re, h9, h10, h11⟩ := flow_both h7 hr calm
        have ca := code_inst h1 h3
        have cb := code_inst h2' h4
        refine .inr fun c o' hB hno => ?_
        obtain ⟨c', mate⟩ := lift_inst H good.here ho same re (fun e => h5 (h9 e)) ca cb (calm i l rfl).1 (strong_rule h10) hB hno
        refine ⟨c', meets_inst H (i := i) ho re.res mate (rule_go h10) (fun q hc hb => ?_) (fun q hc hb => ?_) (fun e => strong_rule h10 (by unfold Plan.keeps at e; simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at e; exact e.1))
          (fun s as k hs hk hb => ?_) (fun ψ' κ d d' v hd hle _ _ ext => ?_) (fun s => ?_) (.inl line.loud)⟩
        · refine rule_extern h10 hc (by simpa using hb) ?_
          rcases H.cases q with ⟨_, _, z, _⟩ | ⟨x, _, z, _⟩
          · exact z
          · rw [z] at hb; cases hb
        · obtain ⟨r1, r2⟩ := rule_call h10 hc hb
          refine ⟨r1, fun hq => ⟨(r2 hq).1, (r2 hq).2.1, fun e => ((r2 hq).2.2 e).elim id fun ⟨he, all, far⟩ => ?_⟩⟩
          rcases H.cases q with ⟨z, _⟩ | ⟨_, _, _, _, ⟨z, _⟩ | ⟨_, p⟩⟩
          · rw [z] at hb; cases hb
          · rw [hq] at z; cases z
          · rw [he]; exact p.all all (far.elim (fun ⟨a, e⟩ => good.here.placed a q e) (H.main q))
        · exact good.here.shy f fs i s c' as k rfl ca (by unfold Plan.keeps at hb; simpa [hs] using hb) hs hk
        · have soft : P.isStill f.fn = true → P.isSoft f.fn = true := fun s => by unfold Plan.isSoft; rw [s, Bool.or_true]
          exact .loud hle needs (Lined.next line.loud same inj h1 h2 (drop_cons h3).2 (drop_cons h4).2 h5 h6 h11 h8 hd v) toward gives hfix
            (fun κ' x => tell κ' fun s => (ext (soft s)).trans (x s)) fun κ' x => und κ' fun s => (ext (soft s)).trans (x s)
        · unfold Plan.isSoft at s
          rw [line.loud, Bool.false_or] at s
          obtain ⟨x, _, q1, _, _, q2, _⟩ := H.still s line.loud
          obtain ⟨y, q3, q4, q5⟩ := block_inst h1 h3
          have : y = x := Option.some.inj (q3.symm.trans q1)
          subst this
          have := q2 _ a q4 i q5
          exact ⟨(mild_keeps this).1, fun q hc => mild_calls this hc⟩

theorem turn_quiet (H : P.Ok A B) {f g : Frame} {fs gs : List Frame} {n m : Mem} {φ : Fact} (good : Good W A P w ⟨f :: fs, n⟩) (hq : P.isQuiet f.fn = true)
    (same : Same W.toFixed A.tab .val f g) (pos : f.pos = g.pos) (hfix : fixed φ.v = φ.v) (toward : Toward P fs f.dest g.dest) (und : Under P A B hd W.toFixed φ (seen w n m) fs gs) (ho : Holds P A hd w W.toFixed φ f.env n m) :
    ∀ c o, step W.toFixed B c ⟨g :: gs, m⟩ = o → o ≠ .noChoice → ∃ c', Meets W P A B hd w n m (step W.toFixed A c' ⟨f :: fs, n⟩) o := by
  intro c o hB hno
  have same' : Same W.toFixed A.tab (P.sub f.fn) f g := by rw [sub_quiet hq]; exact same
  have hpast : φ.past true = φ := by unfold Fact.past; simp [hfix]
  cases ca : A.code f with
  | none => exact ⟨c, by rw [step_lost ca]; exact .bad⟩
  | some x =>
    have hA := ca
    unfold Module.code at hA
    obtain ⟨a, h1, h2⟩ := Option.map_eq_some_iff.mp hA
    rcases H.cases f.fn with ⟨z, _⟩ | ⟨xs, ys, z1, z2, ⟨_, rfl, free, names, calm⟩ | ⟨z, _⟩⟩
    · unfold Module.block? at h1; rw [z] at h1; cases h1
    · have cb : B.code g = some x := by
        unfold Module.code Module.block?
        rw [← same.fn, ← same.blk, ← pos, z2]
        unfold Module.block? at h1
        rw [z1] at h1
        rw [h1]; exact congrArg some h2
      have hx : xs[f.blk]? = some a := by unfold Module.block? at h1; rw [z1] at h1; exact h1
      cases x with
      | inl i =>
        have hi : P.calm i = true := by
          refine calm _ a hx i ?_
          split at h2
          · rename_i e; cases h2; exact Array.mem_of_getElem? e
          · cases h2
        have strong : P.strong f.fn i = false := by
          unfold Plan.strong
          rw [free, names, Bool.false_or, Bool.and_eq_false_iff]
          refine .inr (List.any_eq_false.mpr fun a _ => ?_)
          cases a <;> simp
        have no : P.call? i = none := by
          cases e : P.call? i with
          | none => rfl
          | some k => rw [Plan.calm, (call_spec e).op] at hi; simp at hi
        have calls : ∀ q, Calls W.toFixed A.tab i q → P.isQuiet q = true ∧ (A.body? q).isSome = true := by
          intro q hc
          have : P.isQuiet q = true := by
            unfold Plan.calm at hi
            cases hc with
            | named e => rw [e] at hi; simp only [Bool.and_eq_true] at hi; exact hi.1
            | init e _ => rw [e] at hi; cases hi
            | other e _ => rcases e with e | e <;> rw [e] at hi <;> cases hi
          refine ⟨this, ?_⟩
          rcases H.cases q with ⟨_, _, z, _⟩ | ⟨_, _, z, _⟩
          · rw [this] at z; cases z
          · rw [z]; rfl
        obtain ⟨c', mate⟩ := lift_inst H good.here ho same' (by rw [sub_quiet hq, hear_quiet hq, heard_id]; exact ReInst.id i) (fun _ => pos) ca cb no (fun e => by rw [strong] at e; cases e) hB hno
        rw [keeps_soft strong] at mate
        refine ⟨c', meets_inst H (φ' := φ) ho (by rw [sub_quiet hq]; exact (ReInst.id i).res) mate (fun _ => ?_) (fun q hc hb => ?_) (fun q hc _ => ⟨fun _ => ?_, fun e => ?_⟩) (fun e => by cases e)
          (fun s as k hs hk _ => good.here.shy f fs i s c' as k rfl ca strong hs hk) (fun ψ κ d d' v hd _ _ he ext => ?_) (fun _ => ⟨rfl, fun q hc => by unfold Plan.isSoft; rw [(calls q hc).1]; rfl⟩) (.inr calls)⟩
        · rw [hpast]; exact Fact.le_refl φ
        · rw [(calls q hc).2] at hb; cases hb
        · rw [hpast]; exact Fact.le_refl φ
        · rw [(calls q hc).1] at e; cases e
        · have := he hq
          rw [hpast] at this
          subst this
          rw [sub_quiet hq] at hd
          exact .quiet hq (same.after inj_val hd v) (congrArg (· + 1) pos) hfix toward (und.ext (ext (by unfold Plan.isSoft; rw [hq]; rfl)))
      | inr e =>
        obtain ⟨c', _, late, mate⟩ := lift_term H good.here ho same' und.empty ca cb (by rw [outs_quiet hq]; unfold reaches; simp) (fun e => by rw [free] at e; cases e) hB
        rw [free] at mate
        refine ⟨c', meets_term H ho late mate (fun κ t x y env env' ext ht hx hy he => ?_) toward fun o' e n1 m1 aft => ⟨φ, ?_, hfix, und.ext (aft.ext rfl)⟩⟩
        · rw [sub_quiet hq] at he
          rw [Bool.not_false, hpast]; exact .quiet hq ⟨same.fn, rfl, he, same.slots⟩ rfl hfix toward (und.ext (ext rfl))
        · have := aft.holds (e' := ∅) ho
          rw [Bool.not_false, hpast] at this; exact this
    · rw [hq] at z; cases z

theorem turn (H : P.Ok A B) (hh : A.head? P.site = some hd) {s t : State} (good : Good W A P w s) (co : Core W P A B hd w s t) :
    WrongBy W A s [] ∨ (∃ s1, Runs W A s [] s1 ∧ Halt W P A B hd w s1 t) ∨
      ∀ c o, step W.toFixed B c t = o → o ≠ .noChoice → ∃ s1 c', Runs W A s [] s1 ∧ Meets W P A B hd w s1.mem t.mem (step W.toFixed A c' s1) o := by
  cases co with
  | mk ho und =>
    cases und with
    | quiet h1 h2 h3 h4 h6 h5 =>
      refine .inr (.inr fun c o hB hno => ?_)
      obtain ⟨c', h⟩ := turn_quiet H good h1 h2 h3 h4 h6 h5 ho c o hB hno
      exact ⟨_, c', .here _, h⟩
    | loud h1 h4 h2 h5 g1 g2 g3 h3 =>
      rcases settle H hh _ good h2 (ho.weak h1) with hw | ⟨f', n', φ', N', la', r1, r2, r2', r3, r4, r6, r5⟩
      · exact .inl hw
      · rcases turn_loud H hh (good.runs r1) (r2 ▸ h4) (r2 ▸ g1) g2 (fun κ' x => g3 κ' fun s => r6 s ▸ x (r2 ▸ s)) r3 (r2' ▸ h5) (fun κ' x => h3 κ' fun s => r6 s ▸ x (r2 ▸ s)) r4 r5 with h | h
        · exact .inr (.inl ⟨_, r1, h⟩)
        · refine .inr (.inr fun c o hB hno => ?_)
          obtain ⟨c', k⟩ := h c o hB hno
          exact ⟨_, c', r1, k⟩

def Link (W : World) (P : Plan) (A B : Module) (hd : Head) (w : Word) (n : Nat) (s t : State) : Prop :=
  Good W A P w s ∧ ∃ s' j k, Runs W A s [] s' ∧ Sure W.toFixed B j t (fun t' => Core W P A B hd w s' t' ∧ left B t' = k) ∧ n = k * (P.shape.mids.length + 4) + j

theorem link_of {s t : State} (good : Good W A P w s) (co : Core W P A B hd w s t) : Link W P A B hd w (left B t * (P.shape.mids.length + 4) + 0) s t :=
  ⟨good, s, 0, left B t, .here s, ⟨co, rfl⟩, rfl⟩

theorem link_sim (H : P.Ok A B) (hh : A.head? P.site = some hd) : Sim W w A B (Link W P A B hd w) where
  next {n s t c t'} h e := by
    obtain ⟨good, s', j, k, r, hs, rfl⟩ := h
    cases j with
    | succ j =>
      rcases hs c with h | ⟨t1, h, hs⟩
      · rw [e] at h; cases h
      · rw [e] at h; cases h
        exact .inr (.inl ⟨_, by omega, good, s', j, k, r, hs, rfl⟩)
    | zero =>
      obtain ⟨co, hl⟩ := hs
      rcases turn H hh (good.runs r) co with hw | ⟨s1, r1, h⟩ | h
      · exact .inr (.inr (by simpa using hw.pre r))
      · rcases h c with h | ⟨m, h⟩ | ⟨t1, j, h, hj, hs⟩
        · rw [e] at h; cases h
        · rw [e] at h; cases h
        · rw [e] at h; cases h
          refine .inr (.inl ⟨j * (P.shape.mids.length + 4) + (P.shape.mids.length + 3), ?_, good, s1, _, j, r.silent r1, hs, rfl⟩)
          rw [← hl, hj, Nat.add_mul]; omega
      · obtain ⟨s1, c', r1, h⟩ := h c _ e (by simp)
        generalize ha : step W.toFixed A c' s1 = a at h
        cases h with
        | next co => exact .inl ⟨_, _, (r.silent r1).plus ⟨_, .silent ha, .here _⟩, link_of (good.runs ((r.silent r1).silent (.one (.silent ha)))) co⟩
        | hop co hs => exact .inl ⟨_, left B _ * (P.shape.mids.length + 4) + 1, (r.silent r1).plus ⟨_, .silent ha, .here _⟩, good.runs ((r.silent r1).silent (.one (.silent ha))), _, 1, _, .here _, .one hs ⟨co, rfl⟩, rfl⟩
        | bad => exact .inr (.inr ⟨[], _, List.prefix_rfl, _, _, r.silent r1, ha⟩)
  ask {n s t c o as k'} h e := by
    obtain ⟨good, s', j, k, r, hs, rfl⟩ := h
    cases j with
    | succ j => rcases hs c with h | ⟨t1, h, _⟩ <;> rw [e] at h <;> cases h
    | zero =>
      obtain ⟨co, hl⟩ := hs
      rcases turn H hh (good.runs r) co with hw | ⟨s1, r1, h⟩ | h
      · exact .inr (by simpa using hw.pre r)
      · rcases h c with h | ⟨m, h⟩ | ⟨t1, j, h, _⟩ <;> rw [e] at h <;> cases h
      · obtain ⟨s1, c', r1, h⟩ := h c _ e (by simp)
        generalize ha : step W.toFixed A c' s1 = a at h
        cases h with
        | ask off h =>
          refine .inl ⟨s1, c', _, r.silent r1, ha, off, fun q seen m' hw => ?_⟩
          obtain ⟨n', h1, h2⟩ := h q seen m' hw
          exact ⟨n', _, h1, link_of (good.runs ((r.silent r1).append (.one (.outside ha h1)))) h2⟩
        | bad => exact .inr ⟨[], _, List.prefix_rfl, _, _, r.silent r1, ha⟩
  fin {n s t c x} h e := by
    obtain ⟨good, s', j, k, r, hs, rfl⟩ := h
    cases j with
    | succ j => rcases hs c with h | ⟨t1, h, _⟩ <;> rw [e] at h <;> cases h
    | zero =>
      obtain ⟨co, hl⟩ := hs
      rcases turn H hh (good.runs r) co with hw | ⟨s1, r1, h⟩ | h
      · exact .inr (.inl (by simpa using hw.pre r))
      · rcases h c with h | ⟨m, h⟩ | ⟨t1, j, h, _⟩
        · rw [e] at h; cases h
        · rw [e] at h; cases h; exact .inr (.inr trivial)
        · rw [e] at h; cases h
      · obtain ⟨s1, c', r1, h⟩ := h c _ e (by simp)
        generalize ha : step W.toFixed A c' s1 = a at h
        cases h with
        | fin off => exact .inl ⟨_, ⟨s1, c', r.silent r1, ha⟩, off⟩
        | bad => exact .inr (.inl ⟨[], _, List.prefix_rfl, _, _, r.silent r1, ha⟩)

theorem back (H : P.Ok A B) {q : FnId} {b : Block} (h : B.block? q 0 = some b) : ∃ a, A.block? q 0 = some a := by
  unfold Module.block? at h ⊢
  rcases H.cases q with ⟨_, z, _⟩ | ⟨x, y, z1, z2, ⟨_, rfl, _⟩ | ⟨_, p⟩⟩
  · rw [z] at h; cases h
  · rw [z2] at h; rw [z1]; exact ⟨b, h⟩
  · rw [z2] at h; rw [z1]
    have hk : 0 < x.size := by
      have := (Array.getElem?_eq_some_iff.mp h).1
      have := p.size.2
      omega
    exact ⟨x[0], Array.getElem?_eq_getElem hk⟩

theorem word_sound (H : P.Ok A B) {f : FnId} {as : List Val} {m : Mem} (good : ∀ c s, start A c f as m = some s → Good W A P w s) {c : Choice} {t : State}
    (ht : start B c f as m = some t) : ∃ s, start A c f as m = some s ∧ FollowsOff W w A s B t := by
  obtain ⟨hd, hh⟩ : ∃ hd, A.head? P.site = some hd := by
    have := H.siteA.body
    unfold Module.body? at this
    obtain ⟨x, h1, _⟩ := Option.bind_eq_some_iff.mp this
    exact ⟨x.head, fn_head h1⟩
  unfold start at ht
  split at ht
  · rename_i fr m' he
    cases ht
    obtain ⟨b, h1, h2, h3, h4, rfl⟩ := enter_go he
    obtain ⟨a, ha⟩ := back H h1
    obtain ⟨b', h5, h6, h7⟩ := H.peers.block f 0 a ha
    have : b' = b := Option.some.inj (h5.symm.trans h1)
    subst this
    have hA : enter A c f as .none m = .go ⟨f, 0, 0, bind a.params as ∅, fr.slots, .none⟩ (m.open fr.slots) :=
      enter_of .none ha ((reParams_length h6 (h7 rfl).2).symm ▸ h2) (by rw [(h7 rfl).1, H.tab]; exact h3)
    have hs : start A c f as m = some ⟨[⟨f, 0, 0, bind a.params as ∅, fr.slots, .none⟩], m.open fr.slots⟩ := by unfold start; rw [hA]
    refine ⟨_, hs, (link_sim H hh).follows (link_of (good c _ hs) ?_)⟩
    rw [h4]
    have less := Mem.Less.refl (m.open fr.slots)
    have env : Envs W.toFixed A.tab (P.sub f) (bind a.params as ∅) (bind b'.params as ∅) := by
      have := Envs.bind (F := W.toFixed) (T := A.tab) (vs := as) (H.inj (block_body ha)) h6 (.empty (e' := ∅))
      rwa [drops_all (h7 rfl).2] at this
    cases hq : P.isQuiet f with
    | true => exact .mk (φ := ⟨true, none, none⟩) ⟨.of_less less, fun _ => less, (fun _ e => by cases e), fun _ _ _ e => by cases e⟩ (.quiet hq ⟨rfl, rfl, by rw [sub_quiet hq] at env; exact env, rfl⟩ rfl rfl trivial .nil)
    | false =>
      obtain ⟨N, line⟩ := Lined.entry H (F := W.toFixed) (c := true) (f := ⟨f, 0, 0, bind a.params as ∅, fr.slots, .none⟩) (g := ⟨f, 0, 0, bind b'.params as ∅, fr.slots, .none⟩) hq
        (fun _ => rfl) ha h1 ⟨rfl, rfl, env, rfl⟩ rfl rfl rfl rfl
      exact .mk (φ := ⟨true, none, none⟩) ⟨.of_less less, fun _ => less, (fun _ e => by cases e), fun _ _ _ e => by cases e⟩ (.loud (H.door (block_body ha) hq fun _ => rfl) (fun _ => rfl) line trivial (r := ⟨false, none, none⟩) (fun e => by cases e) rfl (fun _ _ => ⟨fun _ _ e => (by cases e), fun _ _ _ e => by cases e⟩) fun _ _ => .nil)
  · cases ht

def Apart (W : World) (A : Module) (P : Plan) (w : Word) (s : State) : Prop := ∀ tr s', Runs W A s tr s' → Watched W A P w s'

theorem Apart.good (H : P.Ok A B) (fine : Fine W A) {f : FnId} {as : List Val} {m : Mem} {c : Choice} {s : State} (ha : ArgsOk A f as) (hm : m.Ok) (hs : start A c f as m = some s)
    (h : Apart W A P w s) : Good W A P w s := fun tr s' r =>
  have bound : ∀ tr s', Runs W A s tr s' → ∀ f' fs a v, s'.frames = f' :: fs → A.block? f'.fn f'.blk = some a → v ∈ a.usesAt f'.pos → (f'.env[v]?).isSome = true :=
    fun tr s' r f' fs a v e hb hv => ((fine f as m c s tr s' ha hm hs r).2 f' (by rw [e]; rfl)).bound a v hb hv
  ⟨h tr s' r, bound tr s' r, fun f' fs e => (trace_runs H.siteA H.spots r (fun tr t r => ⟨fun f fs e k => ((h tr t r).stands f fs e k).1, bound tr t r⟩) (trace_start H.spots hs)).each f' (by rw [e]; simp),
    fun f' fs e => (echo_runs H.echoes r bound (echo_start H.echoes hs)).each f' (by rw [e]; simp)⟩

theorem word_joined {I O : Module} {Y Z : Starts} (X : RefinesFrom Y W I A) (H : P.Ok A B) (K : RefinesFrom Z W B O) (fine : Fine W A)
    {f : FnId} {as : List Val} {m : Mem} (y : Y f as m) (z : Z f as m) (ha : ArgsOk I f as) (hm : m.Ok) (apart : ∀ c s, start A c f as m = some s → Apart W A P w s)
    {c : Choice} {t : State} (ht : start O c f as m = some t) : ∃ c' s, start I c' f as m = some s ∧ FollowsOff W w I s O t := by
  have hA := X.args y ha
  have hB : ArgsOk B f as := by
    obtain ⟨x, h1, h2, h3⟩ := hA
    exact ⟨x, H.head f ▸ h1, h2, H.tab ▸ h3⟩
  obtain ⟨c1, t1, h1, h2⟩ := K.run f as m c t z hB hm ht
  obtain ⟨s1, h3, h4⟩ := word_sound H (fun c s hs => (apart c s hs).good H fine hA hm hs) h1
  obtain ⟨c0, s0, h5, h6⟩ := X.run f as m c1 s1 y ha hm h3
  exact ⟨c0, s0, h5, (h4.before h6).after h2⟩

end Ir.Opt.Word

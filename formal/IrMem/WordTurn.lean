import IrMem.WordEcho
set_option autoImplicit false

namespace Ir.Opt.Word

variable {W : World} {w : Word} {P : Plan} {A B : Module} {hd : Head}

theorem code_inst {M : Module} {f : Frame} {a : Block} {i : Inst} {l : List Inst} (h : M.block? f.fn f.blk = some a) (k : a.insts.toList.drop f.pos = i :: l) :
    M.code f = some (.inl i) := by rw [code_of h, (drop_cons k).1]

theorem code_end {M : Module} {f : Frame} {a : Block} (h : M.block? f.fn f.blk = some a) (k : a.insts.toList.drop f.pos = []) :
    M.code f = some (.inr a.term) := by rw [code_of h, drop_nil k]

theorem block_inst {q : FnId} {k : Bid} {a : Block} {i : Inst} {p : Nat} {l : List Inst} (h : A.block? q k = some a) (e : a.insts.toList.drop p = i :: l) :
    ∃ x, A.body? q = some x ∧ x[k]? = some a ∧ i ∈ a.insts := by
  unfold Module.block? at h
  obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨x, h1, h2, ?_⟩
  have := (drop_cons e).1
  rw [Array.getElem?_toList] at this
  exact Array.mem_of_getElem? this

theorem sited_of {q : FnId} {k : Bid} {a : Block} {i : Inst} {p : Nat} {l : List Inst} (h : A.block? q k = some a) (e : a.insts.toList.drop p = i :: l)
    (c : ((P.call? i).isSome || P.isGet i) = true) : sited P A q = true := by
  obtain ⟨y, h1, h2, h3⟩ := block_inst h e
  unfold sited
  rw [h1]
  refine List.any_eq_true.mpr ⟨a, Array.mem_toList_iff.mpr (Array.mem_of_getElem? h2), List.any_eq_true.mpr ⟨i, Array.mem_toList_iff.mpr h3, c⟩⟩

theorem Good.stands {f : Frame} {fs : List Frame} {n : Mem} (h : Good W A P w ⟨f :: fs, n⟩) (k : sited P A f.fn = true) :
    Stands W.toFixed A.tab P.shape w n ∧ ∀ g gt, P.get = some (g, gt) → Shows W.toFixed A.tab gt w n := h.here.stands f fs rfl k

theorem gets_spec {T : Types} {q : FnId} {i : Inst} {φ : Fact} (h : P.gets T q i φ = true) : ∃ g gt r z t, P.get = some (g, gt) ∧ i.args = [] ∧ i.res = some r ∧
    φ.v = some (.int z t) ∧ i.op = .call g ∧ P.sub q r = .int z t ∧ keeps T gt.ty (writes P.shape T (litOf T z t)) (litOf T z t) = true := by
  unfold Plan.gets at h
  split at h
  · rename_i g gt r z t h1 h2 h3 h4
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨g, gt, r, z, t, h1, h2, h3, h4, h.1.1, h.1.2, h.2⟩
  · cases h

theorem peeks_spec {T : Types} {q : FnId} {i : Inst} {φ : Fact} (h : P.peeks T q i φ = true) : ∃ a r z t o, i.op = .load ∧ i.args = [.val a] ∧ i.res = some r ∧
    φ.v = some (.int z t) ∧ P.sub q r = .int z t ∧ P.spot q a = some o ∧ P.shape.off T = some o ∧ Narrow T (i.ty.getD 0) ∧ (T.lay (i.ty.getD 0)).size = 4 ∧
    keeps T (i.ty.getD 0) (writes P.shape T (litOf T z t)) (litOf T z t) = true := by
  unfold Plan.peeks at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h⟩ := h
  split at h
  · rename_i a r z t g1 g2 g3
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨g4, g5⟩, g6⟩, g7⟩ := h
    split at g5
    · rename_i o g8
      unfold wordly at g6
      split at g6
      · rename_i s k
        have hs := of_decide_eq_true g6
        exact ⟨a, r, z, t, o, h1, g1, g2, g3, g4, g8, eq_of_beq g5, Narrow.int k hs, hs, g7⟩
      · cases g6
    · cases g5
  · cases h

theorem Envs.put {F : Fixed} {T : Tables} {σ : Sub} {e e' : Env} (h : Envs F T σ e e') {r : Vid} (k : lost (σ r) = true) (x : Val) : Envs F T σ (e.insert r x) e' :=
  h.alone fun e => by rw [k] at e; cases e

theorem Holds.past {F : Fixed} {φ : Fact} {e e' : Env} {n m : Mem} (h : Holds P A hd w F φ e n m) : Holds P A hd w F (φ.past true) e' n m :=
  After.holds (b := true) (φ := φ) ⟨h.off, h.less, fun _ => rfl, fun _ _ _ _ => id⟩ h

theorem solo_run (H : P.Ok A B) {f : Frame} {fs : List Frame} {a : Block} {i : Inst} {la : List Inst} {n m : Mem} {φ ψ : Fact} {e' : Env} (good : Good W A P w ⟨f :: fs, n⟩)
    (h1 : A.block? f.fn f.blk = some a) (h3 : a.insts.toList.drop f.pos = i :: la) (code : A.code f = some (.inl i)) (env : Envs W.toFixed A.tab (P.sub f.fn) f.env e')
    (ho : Holds P A hd w W.toFixed φ f.env n m) (h : P.solo A.tab.types f.fn i φ = some ψ) :
    WrongBy W A ⟨f :: fs, n⟩ [] ∨ ∃ e, Plus W A ⟨f :: fs, n⟩ ⟨⟨f.fn, f.blk, f.pos + 1, e, f.slots, f.dest⟩ :: fs, n⟩ ∧ Envs W.toFixed A.tab (P.sub f.fn) e e' ∧ Holds P A hd w W.toFixed ψ e n m := by
  unfold Plan.solo at h
  split at h
  · rename_i hg
    cases h
    rw [Bool.or_eq_true] at hg
    rcases hg with hg | hg
    · obtain ⟨q, gt, r, z, t, g1, g2, g3, g4, g5, g6, g7⟩ := gets_spec hg
      have sit := sited_of (P := P) h1 h3 (by unfold Plan.isGet; rw [g1]; simp [g5])
      obtain ⟨v, given⟩ := (good.stands sit).2 q gt g1
      have gd := H.get q gt g1
      have hw := (ho.word _ g4).1
      rw [opnd_int] at hw
      rcases get_runs gd g5 g2 code fs given (fun fill => keeps_spec g7 gd.narrow gd.size hw fill) with hw | run
      · exact .inl hw
      · refine .inr ⟨_, run, ?_, ho.env (by rw [g4]; rfl)⟩
        rw [g3]
        exact env.alone fun _ => by rw [g6, opnd_int]; rfl
    · obtain ⟨a', r, z, t, o, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := peeks_spec hg
      have sit := (spotsOk_spec (H.spots f.fn) g6).1
      obtain ⟨v, ready⟩ := (good.stands sit).1.off (Off.of_less (Mem.Less.refl n))
      have hw := (ho.word _ g4).1
      rw [opnd_int] at hw
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (uses_inst good.here code a' (by rw [g2]; simp))
      have at_ : (f.env.val a').word = w := by
        have := good.here.spotted f fs rfl a' o x o g7 g6 hx
        unfold Env.val
        rw [Std.TreeMap.getD_eq_getD_getElem?, hx]
        exact (BitVec.add_left_inj _).mp this
      have st := fun c => load_exact (F := W.toFixed) (c := c) code g1 g2 at_ (m := n) (by rw [g9]; exact reach_read ready.reach) (keeps_spec g10 g8 g9 hw c.fill) fs
      refine .inr ⟨_, ⟨_, .silent (st ⟨false, [], fun _ => 0⟩), .here _⟩, ?_, ho.env (by rw [g4]; rfl)⟩
      rw [g3]
      exact env.alone fun _ => by rw [g5, opnd_int]
  · split at h
    · rename_i hf
      cases h
      unfold Plan.fades at hf
      rw [Bool.and_eq_true] at hf
      obtain ⟨g1, g2⟩ := hf
      split at g2
      · rename_i r hr
        rcases fading_step (F := W.toFixed) code g1 fs n ⟨false, [], fun _ => 0⟩ with ⟨v, e⟩ | ⟨x, e⟩
        · refine .inr ⟨_, ⟨_, .silent e, .here _⟩, ?_, ho.past⟩
          rw [hr]
          exact env.put g2 v
        · exact .inl ⟨[], _, List.prefix_rfl, _, _, .here _, e⟩
      · cases g2
    · cases h

theorem settle (H : P.Ok A B) (hh : A.head? P.site = some hd) {fs : List Frame} {g : Frame} {lb : List Inst} {m : Mem} {c : Bool} : ∀ (N : Nat) {f : Frame} {la : List Inst} {φ : Fact} {n : Mem},
    Good W A P w ⟨f :: fs, n⟩ → Lined P A B W.toFixed c N f g φ la lb → Holds P A hd w W.toFixed φ f.env n m →
    WrongBy W A ⟨f :: fs, n⟩ [] ∨ ∃ f' n' φ' N' la', Runs W A ⟨f :: fs, n⟩ [] ⟨f' :: fs, n'⟩ ∧ f'.fn = f.fn ∧ f'.dest = f.dest ∧ Lined P A B W.toFixed c N' f' g φ' la' lb ∧
      Holds P A hd w W.toFixed φ' f'.env n' m ∧ (P.isStill f.fn = true → n' = n) ∧ ((P.ready f'.fn lb φ').isSome = true ∨ ∀ i l, la' = i :: l → P.call? i = none ∧ P.solo A.tab.types f'.fn i φ' = none)
  | 0, f, la, φ, n, _, hl, _ => by
    obtain ⟨a, b, o, ψ, _, _, _, _, _, _, h, _⟩ := hl.lines
    cases h
  | N + 1, f, [], φ, n, _, hl, ho => .inr ⟨f, n, φ, N + 1, [], .here _, rfl, rfl, hl, ho, fun _ => rfl, .inr fun _ _ e => by cases e⟩
  | N + 1, f, i :: la, φ, n, good, hl, ho => by
    obtain ⟨a, b, o, ψ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hl.lines
    have code := code_inst h1 h3
    cases hr : P.ready f.fn lb φ with
    | some l => exact .inr ⟨f, n, φ, N + 1, i :: la, .here _, rfl, rfl, hl, ho, fun _ => rfl, .inl (by rw [hr]; rfl)⟩
    | none =>
    cases hc : P.call? i with
    | none =>
      cases hg : P.solo A.tab.types f.fn i φ with
      | none => exact .inr ⟨f, n, φ, N + 1, i :: la, .here _, rfl, rfl, hl, ho, fun _ => rfl, .inr fun _ _ e => by cases e; exact ⟨hc, hg⟩⟩
      | some φ1 =>
        rcases solo_run H good h1 h3 code hl.same.env ho hg with hw | ⟨e1, run, env1, ho1⟩
        · exact .inl hw
        · have next := settle H hh (fs := fs) (g := g) (lb := lb) (m := m) (c := c) N (f := ⟨f.fn, f.blk, f.pos + 1, e1, f.slots, f.dest⟩) (la := la) (φ := φ1)
            (n := n) (good.runs run.runs)
            ⟨hl.loud, ⟨hl.same.fn, hl.same.blk, env1, hl.same.slots⟩, a, b, false, ψ, h1, h2, (drop_cons h3).2, h4,
              (fun e => by cases e), h6, (by simp only [Plan.flow, hr, hc, hg] at h7; exact h7), h8⟩ ho1
          rcases next with hw | ⟨f', n', φ', N', la', r1, r2, r2', r3⟩
          · exact .inl (by simpa using hw.pre run.runs)
          · exact .inr ⟨f', n', φ', N', la', run.runs.silent r1, r2, r2', r3⟩
    | some k =>
      have sit := sited_of (P := P) h1 h3 (by rw [hc]; rfl)
      obtain ⟨v, ready⟩ := (good.stands sit).1.off (Off.of_less (Mem.Less.refl n))
      have uses := uses_inst good.here code
      rcases site_runs H.siteA hh (call_spec hc) code fs ready with hw | ⟨run, fits⟩
      · exact .inl hw
      · have len : (writes P.shape A.tab.types (opnd W.toFixed A.tab f.env k)).length = 4 := writes_length H.siteA _
        have next := settle H hh (fs := fs) (g := g) (lb := lb) (m := m) (c := c) N (f := f.after none none) (la := la) (φ := φ.put k) (good.runs run.runs)
          ⟨hl.loud, ⟨hl.same.fn, hl.same.blk, hl.same.env, hl.same.slots⟩, a, b, false, ψ, h1, h2, (drop_cons h3).2, h4, (fun e => by cases e), h6, (by simp only [Plan.flow, hr, hc] at h7; exact h7), h8⟩ (by
            refine ⟨(write_aside n len).off ho.off, fun e => ?_, fun x hx => ?_, fun _ z t hx => ho.outs hx⟩
            · refine less_of_held ((write_aside n len).off ho.off) fun j hj b' hb => ?_
              rw [held_write n len] at hb
              unfold Fact.put at e
              dsimp only at e
              cases he : φ.e with
              | true =>
                rw [he, ite_eq_left rfl, beq_iff_eq] at e
                rw [← (ho.word k e).1] at hb
                exact held_less (ho.less he) j hj b' hb
              | false =>
                rw [he] at e
                simp only [Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at e
                obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp e.1
                obtain ⟨h9, z, t, rfl⟩ := fixed_spec hy
                cases h9
                rw [opnd_int] at hb
                exact ho.out he z t e.2 j hj b' hb
            · cases hx
              exact ⟨held_write n len, fits, fun v e => uses v (by rw [(call_spec hc).args, e]; simp)⟩)
        rcases next with hw | ⟨f', n', φ', N', la', r1, r2, r2', r3, r4, _, r5⟩
        · exact .inl (by simpa using hw.pre run.runs)
        · refine .inr ⟨f', n', φ', N', la', run.runs.silent r1, r2, r2', r3, r4, fun hs => ?_, r5⟩
          obtain ⟨x, _, x1, _, _, x3, _⟩ := H.still hs hl.loud
          obtain ⟨y, y1, y2, y3⟩ := block_inst h1 h3
          have : y = x := Option.some.inj (y1.symm.trans x1)
          subst this
          rw [(mild_keeps (x3 _ a y2 i y3)).2] at hc; cases hc

theorem Sure.mono {F : Fixed} {M : Module} {p q : State → Prop} (h : ∀ t, p t → q t) : ∀ {n : Nat} {t : State}, Sure F M n t p → Sure F M n t q
  | 0, _, k => h _ k
  | _ + 1, _, k => fun c => (k c).imp_right fun ⟨t', a, b⟩ => ⟨t', a, Sure.mono h b⟩

def Halt (W : World) (P : Plan) (A B : Module) (hd : Head) (w : Word) (s t : State) : Prop := ∀ c, step W.toFixed B c t = .noChoice ∨
  (∃ m, step W.toFixed B c t = .fin (.trap .stackOverflow none m)) ∨ ∃ t1 j, step W.toFixed B c t = .next t1 ∧ left B t = j + 1 ∧
    Sure W.toFixed B (P.shape.mids.length + 3) t1 fun t' => Core W P A B hd w s t' ∧ left B t' = j

theorem left_of {g : Frame} {gs : List Frame} {m : Mem} {b : Block} (h : B.block? g.fn g.blk = some b) : left B ⟨g :: gs, m⟩ = b.insts.size - g.pos := by
  unfold left; simp only [h]

theorem halt_site (H : P.Ok A B) (hh : A.head? P.site = some hd) {f g : Frame} {fs gs : List Frame} {n m : Mem} {φ : Fact} {lb : List Inst} {j : Inst} {k k0 : Opnd}
    {b : Block} (same : Same W.toFixed A.tab (P.sub f.fn) f g) (ho : Holds P A hd w W.toFixed φ f.env n m) (hv : φ.v = some k0) (hk : reOp (P.sub f.fn) k0 = k) (hl : lost k = false)
    (hj : P.call? j = some k) (stands : Stands W.toFixed A.tab P.shape w n) (hb : B.block? g.fn g.blk = some b) (hlb : b.insts.toList.drop g.pos = j :: lb)
    (und : ∀ κ, Under P A B hd W.toFixed ⟨true, φ.v, none⟩ κ (f :: fs) (g.after none none :: gs)) :
    Halt W P A B hd w ⟨f :: fs, n⟩ ⟨g :: gs, m⟩ := by
  intro c
  have hhB : B.head? P.site = some hd := H.head P.site ▸ hh
  obtain ⟨hw, fits, bound⟩ := ho.word k0 hv
  have hop : opnd W.toFixed A.tab g.env k = opnd W.toFixed A.tab f.env k0 := by rw [← hk]; exact same.env.opnd fun v e => ⟨bound v e, by rw [e] at hk; exact (congrArg lost hk).trans hl⟩
  obtain ⟨v, ready⟩ := stands.off ho.off
  have hs := site_step (F := W.toFixed) H.siteB hhB (call_spec hj) (code_inst hb hlb) gs m c
  rw [← H.tab, hop, fits] at hs
  rw [hs]
  cases c.overflow with
  | true => exact .inr (.inl ⟨m, rfl⟩)
  | false =>
    simp only [Bool.false_eq_true, ite_false, ite_true]
    cases c.slots with
    | cons a as => exact .inl rfl
    | nil =>
      have hlen : g.pos < b.insts.size := by
        have := (List.getElem?_eq_some_iff.mp (drop_cons hlb).1).1
        simpa using this
      refine .inr (.inr ⟨_, b.insts.size - (g.pos + 1), rfl, by rw [left_of hb]; omega, ?_⟩)
      refine Sure.mono (fun t' => ?_) (site_sure (F := W.toFixed) (g := g.after none none) (gs := gs) (k := opnd W.toFixed A.tab f.env k0) (v := v) H.siteB (H.tab ▸ ready))
      rintro rfl
      refine ⟨.mk (φ := ⟨true, φ.v, none⟩) ?_ (und _), left_of (g := g.after none none) hb⟩
      have hl : n.Less (m.write w (writes P.shape B.tab.types (opnd W.toFixed A.tab f.env k0))) := by
        rw [← H.tab, ← hw]
        have len : (held w n).length = 4 := by simp [held, Mem.cells]
        refine less_of_held (ho.off.aside (write_aside m len).symm) fun i hi x hx => ?_
        rw [held_write m len]; exact hx
      exact ⟨.of_less hl, fun _ => hl, ho.word, fun _ _ _ e => by cases e⟩

theorem Lined.next {F : Fixed} {c : Bool} {N : Nat} {f g : Frame} {φ' ψ : Fact} {la lb : List Inst} {a b : Block} {o : Bool} (loud : P.isQuiet f.fn = false)
    (same : Same F A.tab (P.sub f.fn) f g) (inj : Inj (P.sub f.fn))
    (h1 : A.block? f.fn f.blk = some a) (h2 : B.block? f.fn f.blk = some b) (h3 : a.insts.toList.drop (f.pos + 1) = la) (h4 : b.insts.toList.drop (g.pos + 1) = lb)
    (h5 : o = true → f.pos = g.pos) (h6 : reaches B f.fn (P.outs A f.fn a.term) b.term = true) (h7 : P.flow A f.fn N o la lb φ' = some ψ) (h8 : P.leaves c f.fn (reTerm (P.hear f.fn) a.term) ψ = true)
    {d d' : Option Vid} (k : ResRel (P.sub f.fn) d d') (v : Option Val) : Lined P A B F c N (f.after d v) (g.after d' v) φ' la lb :=
  ⟨loud, same.after inj k v, a, b, o, ψ, h1, h2, h3, h4, fun e => congrArg (· + 1) (h5 e), h6, h7, h8⟩

theorem Lined.entry (H : P.Ok A B) {F : Fixed} {c : Bool} {q : FnId} (loud : P.isQuiet q = false) (hc : P.needs q = true → c = true) {k : Bid} {a b : Block}
    (ha : A.block? q k = some a) (hb : B.block? q k = some b) {f g : Frame} (same : Same F A.tab (P.sub f.fn) f g) (fn : f.fn = q) (blk : f.blk = k) (pf : f.pos = 0) (pg : g.pos = 0) :
    ∃ N, Lined P A B F c N f g (P.fact c q k) a.insts.toList b.insts.toList := by
  subst fn blk
  rcases H.cases f.fn with ⟨h1, _⟩ | ⟨x, y, h1, h2, ⟨h3, _⟩ | ⟨_, p⟩⟩
  · unfold Module.block? at ha; rw [h1] at ha; cases ha
  · rw [loud] at h3; cases h3
  · have ha' := ha
    have hb' := hb
    unfold Module.block? at ha' hb'
    rw [h1] at ha'; rw [h2] at hb'
    obtain ⟨b', h4, h5⟩ := p.block _ _ ha'
    have : b' = b := Option.some.inj (h4.symm.trans hb')
    subst this
    obtain ⟨_, h6, _, _, _, N, ψ, h7, h8⟩ := blockOk_spec (h5 c hc)
    exact ⟨N, loud, same, a, b', true, ψ, ha, hb, by rw [pf]; rfl, by rw [pg]; rfl, fun _ => pf.trans pg.symm, h6, h7, h8⟩

theorem Plan.Ok.door (H : P.Ok A B) {c : Bool} {q : FnId} (hb : (A.body? q).isSome = true) (hq : P.isQuiet q = false) (hc : P.needs q = true → c = true) :
    (P.fact c q 0).le ⟨c, none, none⟩ = true := by
  rcases H.cases q with ⟨z, _⟩ | ⟨_, _, _, _, ⟨z, _⟩ | ⟨_, p⟩⟩
  · rw [z] at hb; cases hb
  · rw [hq] at z; cases z
  · exact p.door c hc

theorem meets_inst (H : P.Ok A B) {f g : Frame} {fs gs : List Frame} {n m : Mem} {φ φ' : Fact} {i j : Inst} {b : Bool} {a o : Out}
    (ho : Holds P A hd w W.toFixed φ f.env n m) (res : ResRel (P.sub f.fn) i.res j.res) (mate : Mate A B W.toFixed P.sub (After b φ w n m) (EndOff w) i j f fs g gs a o)
    (go : (∀ q, i.op ≠ .call q) → φ'.le (φ.past b) = true)
    (extern : ∀ q, Calls W.toFixed A.tab i q → (A.body? q).isSome = false → φ.e = true ∧ φ'.v = none ∧ φ'.o = none)
    (call : ∀ q, Calls W.toFixed A.tab i q → (A.body? q).isSome = true → (P.isQuiet q = true → φ'.le (φ.past b) = true) ∧
      (P.isQuiet q = false → (P.needs q = true → φ.e = true) ∧ Carry P b φ q φ' ∧ (φ'.e = true → P.gives φ.e q = true)))
    (strong : b = false → φ.e = true) (shy : ∀ s as k, i.op = .sys s → a = .ask (.sys s) as k → b = true → Shy W w n (.sys s) as)
    (und : ∀ (ψ : Fact) (κ : Cells × Cells) d d' v, ResRel (P.sub f.fn) d d' → φ'.le ψ = true → (fixed ψ.v = ψ.v) → (P.isQuiet f.fn = true → ψ = φ.past b) →
      (P.isSoft f.fn = true → Ext (seen w n m) κ) → Under P A B hd W.toFixed ψ κ (f.after d v :: fs) (g.after d' v :: gs))
    (soft : P.isSoft f.fn = true → b = true ∧ ∀ q, Calls W.toFixed A.tab i q → P.isSoft q = true) :
    P.isQuiet f.fn = false ∨ (∀ q, Calls W.toFixed A.tab i q → P.isQuiet q = true ∧ (A.body? q).isSome = true) → Meets W P A B hd w n m a o := by
  intro calm
  have less_of : ∀ (r : List UInt8) (s : Ask) (as : List Val) (seen : List UInt8) (m' : Mem), φ.e = true → W.outside s as m r seen m' →
      ∃ n', W.outside s as n r seen n' ∧ n'.Less m' := fun r s as seen m' e h => W.less h (ho.less e)
  cases mate with
  | go h1 h2 => exact .next (.mk (h2.holds ho) (und _ _ _ _ _ res (go h1) (past_fixed φ b) (fun _ => rfl) fun s => h2.ext (soft s).1))
  | bad => exact .bad
  | fin h => exact .fin h
  | sys hs =>
    rename_i s as
    have hle := go fun q e => by rw [hs] at e; cases e
    refine .ask ho.off fun r seen m' h => ?_
    have : ∃ n', W.outside (.sys s) as n r seen n' ∧ After b φ w n m n' m' := by
      cases b with
      | true =>
        obtain ⟨n', h1, h2, h3, h4⟩ := shy s as _ hs rfl rfl m r seen m' ho.off h
        refine ⟨n', h1, h2, fun e => less_of_held h2 fun i hi x hx => ?_, fun _ => h3, fun _ i hi x hx => by rw [h4]; exact hx⟩
        rw [h3] at hx; rw [h4]; exact held_less (ho.less e) i hi x hx
      | false =>
        obtain ⟨n', h1, h2⟩ := less_of _ _ _ _ _ (strong rfl) h
        exact ⟨n', h1, .of_less h2, fun _ => h2, fun e => (by cases e), fun e => by cases e⟩
    obtain ⟨n', h1, h2⟩ := this
    exact ⟨n', h1, .mk (h2.holds ho) (und _ _ _ _ _ res hle (past_fixed φ b) (fun _ => rfl) fun s => h2.ext (soft s).1)⟩
  | extern h1 h2 =>
    rename_i q as
    obtain ⟨he, hn, hx⟩ := extern q h1 h2
    refine .ask ho.off fun r seen m' h => ?_
    obtain ⟨n', h3, h4⟩ := less_of _ _ _ _ _ he h
    refine ⟨n', h3, .mk (φ := ⟨true, none, none⟩) ⟨.of_less h4, fun _ => h4, fun _ e => (by cases e), fun _ _ _ e => by cases e⟩ (und _ _ _ _ _ res ?_ rfl (fun hq => ?_) fun s => ?_)⟩
    · exact Fact.le_iff.mpr ⟨fun _ => rfl, fun k e => (by rw [hn] at e; cases e), fun _ k e => by rw [hx] at e; cases e⟩
    · rcases calm with c | c
      · rw [hq] at c; cases c
      · rw [(c q h1).2] at h2; cases h2
    · rw [H.soft ((soft s).2 q h1)] at h2; cases h2
  | call h1 h2 h3 h4 h6 h5 =>
    rename_i q env env' st rs n1 m1 x y
    obtain ⟨c1, c2⟩ := call q h1 h2
    have toward : Toward P (f.after none none :: fs) (dest i.res st) (dest j.res st) := Dests.of res st
    cases hq : P.isQuiet q with
    | true =>
      refine .next (.mk (h5.holds ho) (.quiet hq ⟨rfl, rfl, by rw [sub_quiet hq] at h6; exact h6, rfl⟩ rfl (past_fixed φ b) toward ?_))
      exact und _ _ _ _ _ .none (c1 hq) (past_fixed φ b) (fun _ => rfl) fun s => h5.ext (soft s).1
    | false =>
      obtain ⟨k1, ⟨k2, k4⟩, k3⟩ := c2 hq
      have loudf : P.isQuiet f.fn = false := calm.resolve_right fun c => by rw [(c q h1).1] at hq; cases hq
      have hfix : fixed φ'.v = φ'.v := by
        cases hv : φ'.v with
        | none => rfl
        | some k => have := (k2 k hv).2.2; rw [← this, fixed_fixed]
      obtain ⟨N, line⟩ := Lined.entry H (F := W.toFixed) (f := ⟨q, 0, 0, env, rs, dest i.res st⟩) (g := ⟨q, 0, 0, env', rs, dest j.res st⟩) hq k1 h3 h4
        ⟨rfl, rfl, h6, rfl⟩ rfl rfl rfl rfl
      refine .next (.mk (φ := ⟨φ.e, none, none⟩) ⟨h5.off, fun e => h5.less e, fun _ e => (by cases e), fun _ _ _ e => by cases e⟩
        (.loud (r := φ') (H.door h2 hq k1) k1 line toward k3 hfix (fun κ' x => ⟨fun z t e => ?_, fun _ z t e => ?_⟩) fun κ' x => ?_))
      · obtain ⟨hb, hs, e⟩ := k2 _ e
        obtain ⟨g1, g2, _⟩ := ho.word _ (fixed_spec e).1
        rw [opnd_int] at g1 g2
        exact ⟨(x hs).1.trans ((h5.held hb).trans g1), g2⟩
      · obtain ⟨hb, hs, e⟩ := k4 _ e
        exact fun i hi y hy => (x hs).2 i hi y (h5.out hb i hi y (ho.outs e i hi y hy))
      · refine und _ _ _ _ _ .none (Fact.le_refl _) hfix (fun z => by rw [loudf] at z; cases z) fun s => ?_
        obtain ⟨hb, hs⟩ := soft s
        have := hs q h1
        unfold Plan.isSoft at this
        rw [hq, Bool.false_or] at this
        exact (h5.ext hb).trans (x this)

end Ir.Opt.Word

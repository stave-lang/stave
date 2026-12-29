import IrMem.WordSound
set_option autoImplicit false

namespace Ir.Opt.Word

variable {W : World} {w : Word} {P : Plan} {A : Module}

theorem bind_or {v : Vid} {x : Val} : ∀ {ps : List (Vid × Ty)} {vs : List Val} {e : Env}, (bind ps vs e)[v]? = some x → v ∈ ps.map (·.1) ∨ e[v]? = some x
  | [], _, _, h => .inr h
  | _ :: _, [], _, h => .inr h
  | p :: ps, y :: vs, e, h => by
    rcases bind_or (ps := ps) (vs := vs) (e := e.insert p.1 y) h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · rw [Std.TreeMap.getElem?_insert] at h
      split at h
      · rename_i c; exact .inl (by rw [← Nat.compare_eq_eq.mp c]; exact List.mem_cons_self ..)
      · exact .inr h

theorem placed_spec {T : Types} {q : FnId} {i : Inst} (h : P.placed T q i = true) {r : Vid} (hr : i.res = some r) {o : Word} (k : P.spot q r = some o) :
    (i.op = .threadBlock ∧ i.args = [] ∧ i.ty = P.shape.first.ty ∧ i.tys = P.shape.first.tys ∧ o = 0) ∨
      ∃ a l b d, i.args = .val a :: l ∧ P.spot q a = some b ∧ hop T i = some d ∧ o = b + d := by
  unfold Plan.placed at h
  rw [hr] at h
  dsimp only at h
  rw [k] at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact .inl ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  · split at h
    · rename_i a l args
      split at h
      · rename_i b d hb hd; exact .inr ⟨a, l, b, d, args, hb, hd, eq_of_beq h⟩
      · cases h
    · cases h

theorem spot_some {q : FnId} {r : Vid} {o : Word} (h : P.spot q r = some o) : ∃ s, P.spots.getD q none = some s := by
  unfold Plan.spot at h
  cases k : P.spots.getD q none with
  | none => rw [k] at h; cases h
  | some s => exact ⟨s, rfl⟩

theorem spotsOk_spec {f : FnId} (h : P.spotsOk A f = true) {r : Vid} {o : Word} (k : P.spot f r = some o) : sited P A f = true ∧
    ∀ (b : Bid) (a : Block), A.block? f b = some a → (∀ p ∈ a.params, P.spot f p.1 = none) ∧ ∀ i ∈ a.insts, P.placed A.tab.types f i = true := by
  obtain ⟨s, hs⟩ := spot_some k
  unfold Plan.spotsOk at h
  rw [hs] at h
  simp only [Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, List.all_eq_true, Option.isNone_iff_eq_none] at h
  refine ⟨h.1, fun b a ha => ?_⟩
  unfold Module.block? at ha
  obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.mp ha
  rw [h1] at h
  exact ⟨(h.2 a (Array.mem_of_getElem? h2)).1, fun i hi => ((h.2 a (Array.mem_of_getElem? h2)).2 i hi).1⟩

theorem silent_op {T : Types} {q : FnId} {i : Inst} (h : P.placed T q i = true) {r : Vid} (hr : i.res = some r)
    (no : i.op ≠ .threadBlock ∧ (∀ c, i.op ≠ .cast c) ∧ (∀ o, i.op ≠ .total o) ∧ ∀ k, i.op ≠ .addrField k) : P.spot q r = none := by
  cases k : P.spot q r with
  | none => rfl
  | some o =>
    rcases placed_spec h hr k with h | ⟨_, _, _, _, _, _, h, _⟩
    · exact absurd h.1 no.1
    · rcases hop_op h with ⟨c, e⟩ | ⟨c, e⟩ | ⟨c, e⟩
      · exact absurd e (no.2.1 c)
      · exact absurd e (no.2.2.1 c)
      · exact absurd e (no.2.2.2 c)

def names : Dest → Option Vid | .none => none | .reg r => some r | .status r => some r

def Linked (P : Plan) : List Frame → Prop
  | f :: g :: tl => (∀ r, names f.dest = some r → P.spot g.fn r = none) ∧ Linked P (g :: tl)
  | _ => True

structure Traced (P : Plan) (A : Module) (w : Word) (fs : List Frame) : Prop where
  each : ∀ f ∈ fs, Spotted P A.tab.types w f
  links : Linked P fs

structure Here (W : World) (P : Plan) (A : Module) (w : Word) (s : State) : Prop where
  stands : ∀ f fs, s.frames = f :: fs → sited P A f.fn = true → Stands W.toFixed A.tab P.shape w s.mem
  bound : ∀ f fs a v, s.frames = f :: fs → A.block? f.fn f.blk = some a → v ∈ a.usesAt f.pos → (f.env[v]?).isSome = true

theorem Linked.head {f f' : Frame} {fs : List Frame} (h : Linked P (f :: fs)) (_ : f'.fn = f.fn) (hd : f'.dest = f.dest) : Linked P (f' :: fs) := by
  cases fs with
  | nil => trivial
  | cons g fs => exact ⟨fun r hr => h.1 r (hd ▸ hr), h.2⟩

theorem Spotted.put {T : Types} {f f' : Frame} (h : Spotted P T w f) (hf : f'.fn = f.fn) {r : Vid} {y : Val} (he : f'.env = f.env.insert r y)
    (k : ∀ a o, P.shape.off T = some o → P.spot f.fn r = some a → y.word + o = w + a) : Spotted P T w f' := by
  intro v a x o ho ha hx
  rw [hf] at ha
  rw [he, Std.TreeMap.getElem?_insert] at hx
  split at hx
  · rename_i c; cases Nat.compare_eq_eq.mp c; cases hx; exact k a o ho ha
  · exact h v a x o ho ha hx

theorem Traced.after {f : Frame} {fs : List Frame} (h : Traced P A w (f :: fs)) {d : Option Vid} {v : Option Val}
    (k : ∀ r y a o, d = some r → v = some y → P.shape.off A.tab.types = some o → P.spot f.fn r = some a → y.word + o = w + a) : Traced P A w (f.after d v :: fs) := by
  refine ⟨fun g hg => ?_, h.links.head rfl rfl⟩
  rcases List.mem_cons.mp hg with rfl | hg
  · have h0 := h.each f (List.mem_cons_self ..)
    cases d with
    | none => exact h0
    | some r => cases v with
      | none => exact h0
      | some y => exact h0.put (f' := f.after (some r) (some y)) rfl (r := r) (y := y) rfl fun a o ho ha => k r y a o rfl rfl ho ha
  · exact h.each g (List.mem_cons_of_mem _ hg)

theorem Traced.enter {q : FnId} (S : P.spotsOk A q = true) {b : Block} (hb : A.block? q 0 = some b) {as : List Val} {rs : List Region} {d : Dest} {fs : List Frame} (h : Traced P A w fs)
    (l : ∀ g tl r, fs = g :: tl → names d = some r → P.spot g.fn r = none) : Traced P A w (⟨q, 0, 0, bind b.params as ∅, rs, d⟩ :: fs) := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rcases List.mem_cons.mp hg with rfl | hg
    · intro v a x o _ ha hx
      rcases bind_or hx with hp | hp
      · obtain ⟨p, hq, rfl⟩ := List.mem_map.mp hp
        rw [((spotsOk_spec S ha).2 0 b hb).1 p hq] at ha; cases ha
      · rw [Std.TreeMap.getElem?_emptyc] at hp; cases hp
    · exact h.each g hg
  · cases fs with
    | nil => trivial
    | cons g tl => exact ⟨fun r hr => l g tl r rfl hr, h.links⟩

theorem trace_jump (S : ∀ q, P.spotsOk A q = true) {f : Frame} {fs : List Frame} {n : Mem} (h : Traced P A w (f :: fs)) {t : Target} {s' : State}
    (e : jump W.toFixed A f fs n t = .next s') : Traced P A w s'.frames := by
  unfold jump at e
  split at e
  · cases e
  · rename_i b hb
    cases e
    refine ⟨fun g hg => ?_, h.links.head rfl rfl⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · intro v a x o ho ha hx
      rcases bind_or hx with hp | hp
      · obtain ⟨p, hq, rfl⟩ := List.mem_map.mp hp
        rw [((spotsOk_spec (S f.fn) ha).2 _ b hb).1 p hq] at ha; cases ha
      · exact h.each f (List.mem_cons_self ..) v a x o ho ha hp
    · exact h.each g (List.mem_cons_of_mem _ hg)

theorem term_no_ask {F : Fixed} {f : Frame} {fs : List Frame} {n : Mem} {x : Term} {o : Ask} {as : List Val} {k : List UInt8 → Mem → State}
    (h : stepTerm F A f fs n x = .ask o as k) : False := by
  have go : ∀ t, jump F A f fs n t = .ask o as k → False := fun t e => by
    unfold jump at e
    split at e <;> cases e
  unfold stepTerm at h
  split at h
  · exact go _ h
  · exact go _ h
  · exact go _ h
  · dsimp only at h
    split at h <;> cases h
  · cases h

theorem dest_names {d : Option Vid} {st : Bool} {r : Vid} (h : names (dest d st) = some r) : d = some r := by
  cases d with
  | none => cases h
  | some x => cases st <;> exact h

theorem trace_step {site : FnId} (G : P.shape.Good A site) (S : ∀ q, P.spotsOk A q = true) {s s' : State} {tr : List Event} (here : Here W P A w s) (h : Traced P A w s.frames)
    (k : Step W A s tr s') : Traced P A w s'.frames := by
  obtain ⟨fs0, n⟩ := s
  cases fs0 with
  | nil => cases k with
    | silent e => cases e
    | outside e => cases e
  | cons f fs =>
  dsimp only at h
  cases ca : A.code f with
  | none =>
    have : ∀ c, step W.toFixed A c ⟨f :: fs, n⟩ = .fin (.wrong .stuck) := fun c => by
      unfold Module.code at ca
      rw [Option.map_eq_none_iff] at ca
      unfold step
      simp only [ca]
    cases k with
    | silent e => rw [this] at e; cases e
    | outside e => rw [this] at e; cases e
  | some z =>
  have hz := ca
  unfold Module.code at hz
  obtain ⟨b, hb, hz⟩ := Option.map_eq_some_iff.mp hz
  cases z with
  | inr e =>
    cases k with
    | outside e' => rw [step_term ca] at e'; exact (term_no_ask e').elim
    | silent e' =>
      rw [step_term ca] at e'
      unfold stepTerm at e'
      split at e'
      · exact trace_jump S h e'
      · exact trace_jump S h e'
      · exact trace_jump S h e'
      · dsimp only at e'
        cases fs with
        | nil => cases e'
        | cons g tl =>
          cases e'
          have hg := h.each g (by simp)
          refine ⟨fun g' hg' => ?_, h.links.2.head rfl rfl⟩
          rcases List.mem_cons.mp hg' with rfl | hg'
          · have hl := h.links.1
            cases hd : f.dest with
            | none => exact hg
            | reg r => exact hg.put rfl (r := r) rfl fun a o _ ha => by rw [hl r (by rw [hd]; rfl)] at ha; cases ha
            | status r => exact hg.put rfl (r := r) rfl fun a o _ ha => by rw [hl r (by rw [hd]; rfl)] at ha; cases ha
          · exact h.each g' (by simp [hg'])
      · cases e'
  | inl i =>
    have hi : i ∈ b.insts := by
      split at hz
      · rename_i e; cases hz; exact Array.mem_of_getElem? e
      · cases hz
    have ok : ∀ {r a}, P.spot f.fn r = some a → P.placed A.tab.types f.fn i = true := fun ha => ((spotsOk_spec (S f.fn) ha).2 _ b hb).2 i hi
    have quiet : (i.op ≠ .threadBlock ∧ (∀ c, i.op ≠ .cast c) ∧ (∀ o, i.op ≠ .total o) ∧ ∀ k, i.op ≠ .addrField k) → ∀ r, i.res = some r → P.spot f.fn r = none := by
      intro no r hr
      cases ha : P.spot f.fn r with
      | none => rfl
      | some a => rw [← ha]; exact silent_op (ok ha) hr no
    by_cases hs : i.op = .slot
    · have hq := quiet (by rw [hs]; simp)
      cases k with
      | outside e =>
        rw [step_inst ca] at e
        unfold stepInst at e
        rw [ite_eq_left hs] at e
        split at e <;> cases e
      | silent e =>
        rw [step_inst ca] at e
        unfold stepInst at e
        rw [ite_eq_left hs] at e
        split at e
        · cases e
          exact h.after fun r y a o hr _ _ ha => by rw [hq r hr] at ha; cases ha
        · cases e
    · have calls : ∀ {c : Choice} {q as st}, act W.toFixed A.tab n c.fill i.op i.ty i.tys (i.args.map (opnd W.toFixed A.tab f.env)) = .call q as st → ∀ r, i.res = some r → P.spot f.fn r = none := by
        intro c q as st e
        refine quiet ?_
        cases act_calls e with
        | named e => rw [e]; simp
        | init e _ => rw [e]; simp
        | other e _ => rcases e with e | e <;> rw [e] <;> simp
      cases k with
      | outside e o =>
        rename_i c o' as k' r seen m'
        rw [step_act ca hs] at e
        generalize ha : act W.toFixed A.tab n c.fill i.op i.ty i.tys (i.args.map (opnd W.toFixed A.tab f.env)) = a at e
        have done : ∀ (_ : ∀ r, i.res = some r → P.spot f.fn r = none) (v : Option Val), Traced P A w (f.after i.res v :: fs) := fun hq v =>
          h.after fun r y a o hr _ _ ha => by rw [hq r hr] at ha; cases ha
        cases a with
        | val => cases e
        | trap => cases e
        | wrong => cases e
        | ask o1 as1 =>
          cases e
          obtain ⟨s1, _, hs1⟩ := act_asks ha
          exact done (quiet (by rw [hs1]; simp)) _
        | call q as1 st =>
          have hq := calls ha
          unfold stepAct at e
          dsimp only at e
          repeat' split at e
          all_goals first | (cases e; done) | skip
          cases e
          exact done hq _
      | silent e =>
        rename_i c
        rw [step_act ca hs] at e
        generalize ha : act W.toFixed A.tab n c.fill i.op i.ty i.tys (i.args.map (opnd W.toFixed A.tab f.env)) = a at e
        cases a with
        | trap => cases e
        | wrong => cases e
        | ask => cases e
        | val v m' =>
          cases e
          refine h.after fun r y a o hr hv ho hp => ?_
          rcases placed_spec (ok hp) hr hp with ⟨h1, h2, h3, h4, rfl⟩ | ⟨u, l, b', d, h1, h2, h3, rfl⟩
          · obtain ⟨v0, ready⟩ := (here.stands f fs rfl (spotsOk_spec (S f.fn) hp).1).off (Off.of_less (Mem.Less.refl n))
            have hb := ready.block c.fill
            rw [h1, h2, h3, h4] at ha
            have : some v0 = v := by
              have := hb.symm.trans ha
              cases this; rfl
            rw [hv] at this
            cases this
            have := ready.addr (.int 0)
            rw [Shape.off_addr G ho] at this
            rw [this]
            exact (BitVec.add_zero _).symm
          · obtain ⟨x, h4, h5⟩ := hop_act (F := W.toFixed) (T := A.tab) h3 h1 n c.fill f.env
            have hx : some x = v := by
              have := h4.symm.trans ha
              cases this; rfl
            rw [hv] at hx
            cases hx
            have hu : (f.env[u]?).isSome = true := by
              refine here.bound f fs b u rfl hb ?_
              unfold Block.usesAt
              split at hz
              · rename_i e; cases hz; rw [e]
                exact List.mem_flatMap.mpr ⟨.val u, by rw [h1]; simp, by simp [Opnd.uses]⟩
              · cases hz
            obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hu
            have := h.each f (List.mem_cons_self ..) u b' z o ho h2 hz
            have hz' : f.env.val u = z := by
              unfold Env.val
              rw [Std.TreeMap.getD_eq_getD_getElem?, hz]; rfl
            rw [h5, hz', BitVec.add_assoc, BitVec.add_comm d o, ← BitVec.add_assoc, this, BitVec.add_assoc]
        | call q as1 st =>
          have hq := calls ha
          unfold stepAct at e
          dsimp only at e
          repeat' split at e
          all_goals first | (cases e; done) | skip
          rename_i he
          cases e
          obtain ⟨b1, k1, _, _, k2, _⟩ := enter_go he
          rw [k2]
          have base : Traced P A w (f.after none none :: fs) := h.after fun _ _ _ _ e => by cases e
          exact base.enter (S q) k1 fun g tl r hg hr => by cases hg; exact hq r (dest_names hr)

theorem trace_runs {site : FnId} (G : P.shape.Good A site) (S : ∀ q, P.spotsOk A q = true) {s s' : State} {tr : List Event} (k : Runs W A s tr s') :
    (∀ tr t, Runs W A s tr t → Here W P A w t) → Traced P A w s.frames → Traced P A w s'.frames := by
  induction k with
  | here => exact fun _ h => h
  | more a _ ih => exact fun here h => ih (fun _ _ r => here _ _ (.more a r)) (trace_step G S (here _ _ (.here _)) h a)

theorem trace_start (S : ∀ q, P.spotsOk A q = true) {c : Choice} {f : FnId} {as : List Val} {m : Mem} {s : State} (h : start A c f as m = some s) : Traced P A w s.frames := by
  unfold start at h
  split at h
  · rename_i he
    cases h
    obtain ⟨b, h1, _, _, h2, _⟩ := enter_go he
    rw [h2]
    exact Traced.enter (S f) h1 ⟨fun _ e => (by cases e), trivial⟩ fun _ _ _ e => by cases e
  · cases h

end Ir.Opt.Word

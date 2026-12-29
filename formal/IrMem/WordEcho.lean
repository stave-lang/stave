import IrMem.WordTrace
set_option autoImplicit false

namespace Ir.Opt.Word

variable {W : World} {w : Word} {P : Plan} {A : Module}

inductive Moves (F : Fixed) (A : Module) (f : Frame) (fs : List Frame) : List Frame → Prop
  | after {b : Block} {i : Inst} {v : Option Val} : A.block? f.fn f.blk = some b → i ∈ b.insts → Moves F A f fs (f.after i.res v :: fs)
  | call {b b1 : Block} {i : Inst} {q : FnId} {as : List Val} {rs : List Region} {st : Bool} : A.block? f.fn f.blk = some b → i ∈ b.insts → A.block? q 0 = some b1 →
      Moves F A f fs (⟨q, 0, 0, bind b1.params as ∅, rs, dest i.res st⟩ :: f.after none none :: fs)
  | jump {b e : Block} {t : Target} : A.block? f.fn f.blk = some b → A.code f = some (.inr b.term) → t ∈ goals b.term → A.block? f.fn t.blk = some e →
      Moves F A f fs ({ f with blk := t.blk, pos := 0, env := bind e.params (t.args.map (opnd F A.tab f.env)) f.env } :: fs)
  | ret {g : Frame} {tl : List Frame} {v : Option Val} : fs = g :: tl → Moves F A f fs ({ g with env := give g.env f.dest v } :: tl)

theorem jump_moves {F : Fixed} {f : Frame} {fs : List Frame} {n : Mem} {b : Block} {t : Target} {s' : State} (hb : A.block? f.fn f.blk = some b)
    (ca : A.code f = some (.inr b.term)) (ht : t ∈ goals b.term) (e : jump F A f fs n t = .next s') : Moves F A f fs s'.frames := by
  unfold jump at e
  split at e
  · cases e
  · rename_i x hx
    cases e
    exact .jump hb ca ht hx

theorem step_moves {f : Frame} {fs : List Frame} {n : Mem} {s' : State} {tr : List Event} (k : Step W A ⟨f :: fs, n⟩ tr s') : Moves W.toFixed A f fs s'.frames := by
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
    have he : e = b.term := by split at hz <;> cases hz; rfl
    subst he
    cases k with
    | outside e' => rw [step_term ca] at e'; exact (term_no_ask e').elim
    | silent e' =>
      rw [step_term ca] at e'
      cases ht : b.term with
      | br t => rw [ht] at e'; exact jump_moves hb ca (by rw [ht]; simp [goals]) e'
      | cbr c t u =>
        rw [ht] at e'
        unfold stepTerm at e'
        dsimp only at e'
        split at e'
        · exact jump_moves hb ca (by rw [ht]; simp [goals]) e'
        · exact jump_moves hb ca (by rw [ht]; simp [goals]) e'
      | switch c cs d =>
        rw [ht] at e'
        unfold stepTerm at e'
        dsimp only at e'
        refine jump_moves hb ca ?_ e'
        rw [ht]
        cases hf : cs.find? fun x => x.1 == (opnd W.toFixed A.tab f.env c).toInt with
        | none => simp [goals]
        | some p => simp only [Option.map_some, Option.getD_some, goals]; exact List.mem_append_left _ (List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hf, rfl⟩)
      | ret o =>
        rw [ht] at e'
        unfold stepTerm at e'
        dsimp only at e'
        cases fs with
        | nil => cases e'
        | cons g tl => cases e'; exact .ret rfl
      | unreachable => rw [ht] at e'; cases e'
  | inl i =>
    have hi : i ∈ b.insts := by
      split at hz
      · rename_i e; cases hz; exact Array.mem_of_getElem? e
      · cases hz
    by_cases hs : i.op = .slot
    · cases k with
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
        · cases e; exact .after hb hi
        · cases e
    · cases k with
      | outside e o =>
        rename_i c o' as k' r seen m'
        rw [step_act ca hs] at e
        generalize act W.toFixed A.tab n c.fill i.op i.ty i.tys (i.args.map (opnd W.toFixed A.tab f.env)) = a at e
        cases a with
        | val => cases e
        | trap => cases e
        | wrong => cases e
        | ask o1 as1 => cases e; exact .after hb hi
        | call q as1 st =>
          unfold stepAct at e
          dsimp only at e
          repeat' split at e
          all_goals first | (cases e; done) | skip
          cases e; exact .after hb hi
      | silent e =>
        rename_i c
        rw [step_act ca hs] at e
        generalize act W.toFixed A.tab n c.fill i.op i.ty i.tys (i.args.map (opnd W.toFixed A.tab f.env)) = a at e
        cases a with
        | trap => cases e
        | wrong => cases e
        | ask => cases e
        | val v m' => cases e; exact .after hb hi
        | call q as1 st =>
          unfold stepAct at e
          dsimp only at e
          repeat' split at e
          all_goals first | (cases e; done) | skip
          rename_i he
          cases e
          obtain ⟨b1, k1, _, _, k2, _⟩ := enter_go he
          rw [k2]
          exact .call hb hi k1

theorem bind_zip {v : Vid} {x : Val} : ∀ {ps : List (Vid × Ty)} {vs : List Val} {e : Env}, (bind ps vs e)[v]? = some x →
    (∃ z ∈ ps.zip vs, z.1.1 = v ∧ z.2 = x) ∨ e[v]? = some x ∧ ∀ z ∈ ps.zip vs, z.1.1 ≠ v
  | [], _, _, h => .inr ⟨h, fun _ hz => by cases hz⟩
  | _ :: _, [], _, h => .inr ⟨h, fun _ hz => by cases hz⟩
  | p :: ps, y :: vs, e, h => by
    rcases bind_zip (ps := ps) (vs := vs) (e := e.insert p.1 y) h with ⟨z, h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨z, List.mem_cons_of_mem _ h1, h2⟩
    · rw [Std.TreeMap.getElem?_insert] at h1
      split at h1
      · rename_i c; cases h1; exact .inl ⟨(p, x), List.mem_cons_self .., Nat.compare_eq_eq.mp c, rfl⟩
      · rename_i c
        refine .inr ⟨h1, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact fun e => c (Nat.compare_eq_eq.mpr e)
        · exact h2 z hz

theorem bind_away {v : Vid} : ∀ {ps : List (Vid × Ty)} {vs : List Val} {e : Env}, (∀ z ∈ ps.zip vs, z.1.1 ≠ v) → (bind ps vs e)[v]? = e[v]?
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | p :: ps, y :: vs, e, h => by
    refine (bind_away (ps := ps) (vs := vs) (e := e.insert p.1 y) fun z hz => h z (List.mem_cons_of_mem _ hz)).trans ?_
    rw [Std.TreeMap.getElem?_insert, ite_eq_right fun c => h (p, y) (List.mem_cons_self ..) (Nat.compare_eq_eq.mp c)]

def Clear (P : Plan) (q : FnId) (k : Bid) (s : Vid) : Prop := ∀ p ∈ P.near q k, ∀ r, P.echo q p = some r → p ≠ s ∧ r ≠ s

def Kin (P : Plan) : List Frame → Prop
  | f :: g :: tl => (∀ s, names f.dest = some s → Clear P g.fn g.blk s) ∧ Kin P (g :: tl)
  | _ => True

structure Echoes (P : Plan) (fs : List Frame) : Prop where
  each : ∀ f ∈ fs, Echoed P f
  links : Kin P fs

theorem Kin.head {f f' : Frame} {fs : List Frame} (h : Kin P (f :: fs)) (hd : f'.dest = f.dest) : Kin P (f' :: fs) := by
  cases fs with
  | nil => trivial
  | cons g fs => exact ⟨fun r hr => h.1 r (hd ▸ hr), h.2⟩

theorem Echoed.put {f : Frame} (h : Echoed P f) {s : Vid} (k : Clear P f.fn f.blk s) {e : Env} {y : Val} (he : e = f.env.insert s y) {f' : Frame} (h1 : f'.fn = f.fn) (h2 : f'.blk = f.blk)
    (h3 : f'.env = e) : Echoed P f' := by
  intro p hp r hr x hx
  rw [h1, h2] at hp
  rw [h1] at hr
  obtain ⟨n1, n2⟩ := k p hp r hr
  rw [h3, he, Std.TreeMap.getElem?_insert, ite_eq_right fun c => n1 (Nat.compare_eq_eq.mp c).symm] at hx
  rw [h3, he, Std.TreeMap.getElem?_insert, ite_eq_right fun c => n2 (Nat.compare_eq_eq.mp c).symm]
  exact h p hp r hr x hx

theorem clear_res (S : ∀ q, P.echoesOk A q = true) {q : FnId} {k : Bid} {b : Block} (hb : A.block? q k = some b) {i : Inst} (hi : i ∈ b.insts) {s : Vid} (hs : i.res = some s) :
    Clear P q k s := by
  intro p hp r hr
  have ok := (echoesOk_spec (S q) hr).2 _ b hb
  simp only [Plan.echoBlock, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, List.all_eq_true] at ok
  have := (ok.1.1 i hi).1
  unfold Plan.apartFrom at this
  rw [hs] at this
  have := List.all_eq_true.mp this p hp
  rw [hr] at this
  simpa using this

theorem echo_step (S : ∀ q, P.echoesOk A q = true) {s s' : State} {tr : List Event}
    (bound : ∀ f fs a v, s.frames = f :: fs → A.block? f.fn f.blk = some a → v ∈ a.usesAt f.pos → (f.env[v]?).isSome = true) (h : Echoes P s.frames)
    (k : Step W A s tr s') : Echoes P s'.frames := by
  obtain ⟨fs0, n⟩ := s
  cases fs0 with
  | nil => cases k with
    | silent e => cases e
    | outside e => cases e
  | cons f fs =>
  dsimp only at h
  have h0 := h.each f (List.mem_cons_self ..)
  have tail : ∀ g ∈ fs, Echoed P g := fun g hg => h.each g (List.mem_cons_of_mem _ hg)
  generalize hs' : s'.frames = X
  have mv := step_moves k
  rw [hs'] at mv
  cases mv with
  | after hb hi =>
    rename_i b i v
    refine ⟨fun g hg => ?_, h.links.head rfl⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · cases hr : i.res with
      | none => exact h0
      | some s => cases v with
        | none => exact h0
        | some y => exact h0.put (clear_res S hb hi hr) (y := y) rfl rfl rfl rfl
    · exact tail g hg
  | call hb hi hq =>
    rename_i b b1 i q as rs st
    refine ⟨fun g hg => ?_, fun s hs => clear_res S hb hi (dest_names hs), h.links.head rfl⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · intro p hp r hr
      have hz : p ∈ P.near q 0 := hp
      rw [(echoesOk_spec (S q) hr).1] at hz; cases hz
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact h0
      · exact tail g hg
  | ret e =>
    rename_i g tl v
    subst e
    have hg := tail g (List.mem_cons_self ..)
    refine ⟨fun g' hg' => ?_, h.links.2.head rfl⟩
    rcases List.mem_cons.mp hg' with rfl | hg'
    · have hl := h.links.1
      cases hd : f.dest with
      | none => exact hg
      | reg r => exact hg.put (hl r (by rw [hd]; rfl)) (y := _) rfl rfl rfl rfl
      | status r => exact hg.put (hl r (by rw [hd]; rfl)) (y := _) rfl rfl rfl rfl
    · exact tail g' (List.mem_cons_of_mem _ hg')
  | jump hb ca ht he =>
    rename_i b e t
    refine ⟨fun g hg => ?_, h.links.head rfl⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · intro p hp r hr x hx
      dsimp only at hp hr hx ⊢
      have ok := (echoesOk_spec (S f.fn) hr).2 _ b hb
      simp only [Plan.echoBlock, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, List.all_eq_true] at ok
      have ok := ok.2 t ht
      unfold Plan.echoGoal at ok
      rw [he] at ok
      have ok := List.all_eq_true.mp ok p hp
      rw [hr] at ok
      simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq, List.any_eq_true] at ok
      obtain ⟨ok1, ok2⟩ := ok
      have zs : ∀ z ∈ e.params.zip (t.args.map (opnd W.toFixed A.tab f.env)), ∃ z0 ∈ e.params.zip t.args, z.1 = z0.1 ∧ z.2 = opnd W.toFixed A.tab f.env z0.2 := by
        intro z hz
        rw [List.zip_map_right] at hz
        obtain ⟨z0, h1, rfl⟩ := List.mem_map.mp hz
        exact ⟨z0, h1, rfl, rfl⟩
      rw [bind_away fun z hz => by obtain ⟨z0, h1, h2, _⟩ := zs z hz; rw [h2]; exact (ok1 z0 h1).1]
      rcases bind_zip hx with ⟨z, hz, h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨z0, h3, h4, h5⟩ := zs z hz
        have e1 : z0.2 = .val r := (ok1 z0 h3).2.resolve_left fun ne => ne (by rw [← h4]; exact h1)
        have hu : (f.env[r]?).isSome = true := by
          refine bound f fs b r rfl hb ?_
          unfold Module.code at ca
          rw [hb] at ca
          unfold Block.usesAt
          have hm : r ∈ b.term.uses := by
            have ha : Opnd.val r ∈ t.args := e1 ▸ (List.of_mem_zip h3).2
            have hr : r ∈ t.uses := List.mem_flatMap.mpr ⟨_, ha, by simp [Opnd.uses]⟩
            cases hx : b.term with
            | br u => rw [hx] at ht; simp only [goals, List.mem_singleton] at ht; subst ht; exact hr
            | cbr c u v => rw [hx] at ht; simp only [goals, List.mem_cons, List.not_mem_nil, or_false] at ht; simp only [Term.uses, List.mem_append]; rcases ht with rfl | rfl <;> simp [hr]
            | switch c cs d =>
              rw [hx] at ht
              simp only [goals, List.mem_append, List.mem_map, List.mem_singleton] at ht
              simp only [Term.uses, List.mem_append, List.mem_flatMap]
              rcases ht with ⟨p0, hp0, rfl⟩ | rfl
              · exact .inl (.inr ⟨p0, hp0, hr⟩)
              · exact .inr hr
            | ret o => rw [hx] at ht; cases ht
            | unreachable => rw [hx] at ht; cases ht
          simp only [Option.map_some, Option.some.injEq] at ca
          split at ca
          · cases ca
          · rename_i e0; rw [e0]; exact hm
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hu
        rw [hy, ← h2, h5, e1, opnd_val, hy]; rfl
      · refine h0 p (ok2.resolve_right ?_) r hr x h1
        rintro ⟨z, hz, e1⟩
        refine h2 (z.1, opnd W.toFixed A.tab f.env z.2) ?_ e1
        rw [List.zip_map_right]
        exact List.mem_map.mpr ⟨z, hz, rfl⟩
    · exact tail g hg

theorem echo_runs (S : ∀ q, P.echoesOk A q = true) {s s' : State} {tr : List Event} (k : Runs W A s tr s') :
    (∀ tr t, Runs W A s tr t → ∀ f fs a v, t.frames = f :: fs → A.block? f.fn f.blk = some a → v ∈ a.usesAt f.pos → (f.env[v]?).isSome = true) → Echoes P s.frames → Echoes P s'.frames := by
  induction k with
  | here => exact fun _ h => h
  | more a _ ih => exact fun bound h => ih (fun _ _ r => bound _ _ (.more a r)) (echo_step S (bound _ _ (.here _)) h a)

theorem echo_start (S : ∀ q, P.echoesOk A q = true) {c : Choice} {f : FnId} {as : List Val} {m : Mem} {s : State} (h : start A c f as m = some s) : Echoes P s.frames := by
  unfold start at h
  split at h
  · rename_i he
    cases h
    obtain ⟨b, h1, _, _, h2, _⟩ := enter_go he
    rw [h2]
    refine ⟨fun g hg => ?_, trivial⟩
    cases List.mem_singleton.mp hg
    intro p hp r hr
    have hz : p ∈ P.near f 0 := hp
    rw [(echoesOk_spec (S f) hr).1] at hz; cases hz
  · cases h

end Ir.Opt.Word

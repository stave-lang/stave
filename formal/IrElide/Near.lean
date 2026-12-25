import IrElide.Reach
set_option autoImplicit false

namespace Ir.Elide

open Checked (instSem evalO evalArgs ValOk BindOk Reach Init Prog NeverFires)

theorem check_act {T : Tab} {F : Fixed} {bs : List Checked.Block} {e : Env} {σ : Checked.Env} {a : Inst} {ys : List Checked.Val}
    (hl : Like e σ) (ht : Checked.Typed (progOf T bs) σ) (ha : a.op = .checkBounds)
    (hb : ∀ o ∈ a.args, ∀ v ∈ o.uses, (e[v]?).isSome) (hy : evalArgs (T.fn bs) σ (T.inst a).args = some ys)
    (hu : instSem (T.mod bs) (T.fn bs) (T.inst a) ys = .unit) (m : Mem) (fill : Raw) :
    act F T.B m fill a.op a.ty a.tys (a.args.map (opnd F T.B e)) = .val none m := by
  cases hm : T.model a with
  | none => simp [Tab.inst, hm, instSem] at hu
  | some p =>
    obtain ⟨op, as⟩ := p
    simp only [Tab.inst, hm] at hu hy
    unfold Tab.model at hm
    dsimp only at hm
    split at hm
    · cases hm
    · split at hm
      · rename_i e1; rw [ha] at e1; cases e1
      · rename_i e1 _; rw [ha] at e1; cases e1
      · rename_i x y _ e2
        split at hm
        · obtain ⟨rfl, i, n, k⟩ := two_ok (F := F) (M := T.mod bs) rfl hl ht hm (hb x (by simp [e2])) (hb y (by simp [e2]))
          rw [k.args] at hy
          cases hy
          rw [Checked.instSem_checkBounds rfl] at hu
          rw [ha, act_check, e2]
          simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ, k.left, k.right, Val.toInt]
          split at hu
          · rename_i h; rw [ite_eq_left h.2]
          · split at hu <;> cases hu
        · cases hm
      all_goals first | (rename_i e1 _; rw [ha] at e1; cases e1; done) | (rename_i e1 _ _; rw [ha] at e1; cases e1; done) | cases hm

theorem flat_at {bs : List Checked.Block} {b j : Nat} {B : Checked.Block} {I : Checked.Inst} (hB : bs[b]? = some B)
    (hI : B.insts[j]? = some I) : (Checked.flat bs)[Checked.ilo bs b + j]? = some (b, j, I) := by
  have key : ∀ (bs : List Checked.Block) (s b : Nat), bs[b]? = some B →
      (Checked.flatFrom s bs)[Checked.ilo bs b + j]? = some (s + b, j, I) := by
    intro bs
    induction bs with
    | nil => intro s b h; simp at h
    | cons C bs ih =>
      intro s b h
      cases b with
      | zero =>
        simp at h; subst h
        have hj : j < C.insts.length := (List.getElem?_eq_some_iff.mp hI).1
        simp only [Checked.flatFrom, Checked.ilo, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, Nat.add_zero]
        rw [List.getElem?_append_left (by simpa using hj), List.getElem?_map, List.getElem?_zipIdx, hI]
        simp
      | succ b =>
        have := ih (s + 1) b (by simpa using h)
        simp only [Checked.flatFrom, Checked.ilo, List.take_succ_cons, List.map_cons, List.sum_cons]
        rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_map, List.length_zipIdx]
        rw [show C.insts.length + ((bs.take b).map (·.insts.length)).sum + j - C.insts.length = Checked.ilo bs b + j by
          unfold Checked.ilo; omega, this]
        simp; omega
  have := key bs 0 b hB
  simpa [Checked.flat] using this

def Given (R : List Checked.SumRow) (args : List Checked.Val) : Prop := ∀ r ∈ R, Calls.RowOn args r

structure Shown (I : FnId → Bool) (Z : Starts) (W : World) (A B : Module) (f u : FnId) (c : Cert) (x y : Array Block) (bs : List Checked.Block) : Prop where
  left : A.body? f = some x
  right : B.body? u = some y
  valid : Valid A c.oaths f c.toSight x bs
  closed : Closed Z W A c.oaths
  clear : Clear Z W A c.toSight
  head : f = u → A.head? f = B.head? f
  sig : A.sig f = B.sig u
  lost : f ≠ u → unknown A u = true
  first : ∃ p q, x[0]? = some p ∧ y[0]? = some q ∧ slotLays A.tab.types p = slotLays A.tab.types q ∧ (needs I A B u).all (within p.params.length) = true
  root : c.at 0 = 0
  block : ∀ (b : Nat) (p q : Block), x[b]? = some p → y[c.at b]? = some q → p.params = q.params ∧ c.ends x.size y.size b p.term q.term = true ∧
    agree A B (c.gone b) (c.to b) 0 0 p.insts.toList q.insts.toList = true
  gap : ∀ b k, c.gone b k = true → ∀ args σ0 g, Init (progOf (tabOf A c.toSight) bs) args σ0 → Given (needs I A B u) args →
    NeverFires (progOf (tabOf A c.toSight) bs) (rel c.vows g) σ0 (Checked.ilo bs b + k)
  test : ∀ b, c.tested b = true → ∀ args σ0 g, Init (progOf (tabOf A c.toSight) bs) args σ0 → Given (needs I A B u) args →
    Always (progOf (tabOf A c.toSight) bs) (rel c.vows g) σ0 b
  swap : ∀ (b k : Nat) (v : FnId) (p : Block) (i : Inst), c.to b k = some v → x[b]? = some p → p.insts[k]? = some i →
    ∀ args σ0 σ g (F : Fixed) (e : Env), Init (progOf (tabOf A c.toSight) bs) args σ0 → Given (needs I A B u) args →
      Reach (progOf (tabOf A c.toSight) bs) (rel c.vows g) σ0 (.run b k σ) → Like e σ → (∀ o ∈ i.args, ∀ w ∈ o.uses, (e[w]?).isSome) →
        Met (needs I A B v) (i.args.map (opnd F A.tab e))

theorem Met.rows {I : FnId → Bool} {A B : Module} {u : FnId} {as : List Val} (h : Met (rowsOf B u) as) : Met (needs I A B u) as := by
  unfold needs
  split
  · intro r hr; cases hr
  · exact h

theorem judged_rows {A : Module} {c : Sight} {x : Array Block} {bs : List Checked.Block} {cy : Checked.Cx} (O : Open (tabOf A c) bs cy)
    (model : Modelled (tabOf A c) x bs) {want R : List Checked.SumRow} {args : List Checked.Val} {σ0 σ : Checked.Env} {g : Nat → Int}
    (h0 : Init (progOf (tabOf A c) bs) args σ0) (hR : Given R args) {s : Swap} {p : Block} {i : Inst} (hp : x[s.blk]? = some p) (hi : p.insts[s.pos]? = some i)
    (h : judgeSwap A.tab.types want R c.vows cy i.args s = true) {F : Fixed} {e : Env} (hr : Reach (progOf (tabOf A c) bs) (rel c.vows g) σ0 (.run s.blk s.pos σ))
    (hl : Like e σ) (hb : ∀ o ∈ i.args, ∀ w ∈ o.uses, (e[w]?).isSome) : Met want (i.args.map (opnd F A.tab e)) := by
  have ybs := O.same
  have yprog := O.prog
  have ywf := O.wf
  have ok := O.ok
  intro r hr'
  simp only [judgeSwap, List.all_eq_true, List.mem_range] at h
  obtain ⟨j, h14, h15⟩ := List.mem_iff_getElem.mp hr'
  have := h j h14
  rw [List.getElem?_eq_getElem h14, h15, Option.bind_some] at this
  split at this
  · rename_i q hg
    obtain ⟨t, _, hB⟩ := model.block hp
    have hI : (p.insts.toList.map (tabOf A c).inst)[s.pos]? = some ((tabOf A c).inst i) := by
      rw [List.getElem?_map, Array.getElem?_toList, hi]; rfl
    have at_ : cy.fl[Checked.ilo cy.bs s.blk + s.pos]? = some (s.blk, s.pos, (tabOf A c).inst i) := by
      rw [(ok [] []).hfl, ybs]; exact flat_at hB hI
    have hr2 : Reach cy.prog (rel c.vows g) σ0 (.run s.blk s.pos σ) := by rw [yprog]; exact hr
    have right := proverOf_right (S := c.vows) (g := g) (args := args) (ok R (s.why.getD j [])) ywf
      (fun _ => Calls.preHolds_of_rows ywf (by rw [yprog]; exact h0) hR) (by rw [yprog]; exact h0)
    have holds := right _ _ _ _ hr2 (Checked.pt_inst (ok [] []) at_) _ _ _ (fine_ok this)
    have typed := (Checked.inv_reach (P := cy.prog) ywf (by rw [yprog]; exact h0) hr2).typed
    exact goalAt_ok (F := F) (T := A.tab) typed hl hb hg holds
  · cases this

theorem verify_shown {I : FnId → Bool} {Z : Starts} {W : World} {A B : Module} {f u : FnId} {c : Cert} {loose : Bool} (hI : (A.fn? u).isSome = true → loose = I u) (h : verify loose A B f u c = true) (hc : c.bare = true ∨ Steady Z W A) :
    ∃ x y bs, Shown I Z W A B f u c x y bs := by
  have hR : (if (A.fn? u).isSome && !loose then [] else rowsOf B u) = needs I A B u := by
    unfold needs
    cases e : (A.fn? u).isSome with
    | false => rfl
    | true => rw [hI e]
  unfold verify at h
  rw [hR] at h
  split at h
  · rename_i x y hx hy
    dsimp only at h
    split at h
    · cases h
    · rename_i cy hcy
      obtain ⟨bs, V, O⟩ := ready_ok hx hcy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h5⟩, h6⟩, h7⟩, h9⟩, h8⟩, h10⟩ := h
      have ybs := O.same
      have yprog := O.prog
      have ywf := O.wf
      have ok := O.ok
      have model := V.model
      have pre : ∀ es args σ0, Init (progOf (tabOf A c.toSight) bs) args σ0 → Given (needs I A B u) args → cy.assume = true →
          Checked.PreHolds cy (witness (needs I A B u) es) σ0 := fun es args σ0 h0 hR _ =>
        Calls.preHolds_of_rows ywf (by rw [yprog]; exact h0) hR
      have right : ∀ es args σ0 g, Init (progOf (tabOf A c.toSight) bs) args σ0 → Given (needs I A B u) args →
          Calls.Right cy (rel c.vows g) σ0 (proverOf c.vows cy (witness (needs I A B u) es)) := fun es args σ0 g h0 hR =>
        proverOf_right (args := args) (ok _ es) ywf (pre es args σ0 h0 hR) (by rw [yprog]; exact h0)
      have who : (f = u → A.head? f = B.head? f) ∧ A.sig f = B.sig u ∧ (f ≠ u → unknown A u = true) := by
        by_cases hu : f = u
        · subst hu
          have h1 : A.head? f = B.head? f := by simpa using h1
          exact ⟨fun _ => h1, by simp only [Module.sig, h1], fun h => absurd rfl h⟩
        · rw [ite_eq_right hu] at h1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          exact ⟨fun h => absurd h hu, h1.2, fun _ => h1.1⟩
      have small : Clear Z W A c.toSight ∧ ∀ o ∈ c.oaths, Clear Z W A o.sight := by
        rcases hc with hc | hc
        · simp only [Cert.bare, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hc
          exact ⟨.inl hc.1, fun o ho => .inl (hc.2 o ho)⟩
        · exact ⟨.inr hc, fun _ _ => .inr hc⟩
      refine ⟨x, y, bs, hx, hy, V, fun o ho => ⟨List.all_eq_true.mp h8 o ho, small.2 o ho⟩, small.1, who.1, who.2.1, who.2.2, ?_, h2, fun b p q hp hq => ?_,
        fun b k hg args σ0 g h0 hR => ?_, fun b hg args σ0 g h0 hR => ?_, fun b k v p i hv hp hi args σ0 σ g F e h0 hR hr hl hb r hr' => ?_⟩
      · split at h5
        · rename_i p q e1 e2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
          exact ⟨p, q, e1, e2, h5.1, h5.2⟩
        · cases h5
      · have hb : b < x.size := (Array.getElem?_eq_some_iff.mp hp).1
        have := List.all_eq_true.mp h6 b (List.mem_range.mpr hb)
        simp only [hp, hq, sameBlock, Bool.and_eq_true, decide_eq_true_eq] at this
        exact ⟨this.1.1, this.1.2, this.2⟩
      · simp only [Cert.gone, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hg
        obtain ⟨p, g1, rfl, rfl⟩ := hg
        have := List.all_eq_true.mp h7 p g1
        unfold judge at this
        split at this
        · rename_i jump e
          have := never_of (S := c.vows) (g := g) (args := args) (σ₀ := σ0) (ok _ p.why) ywf (pre p.why args σ0 h0 hR) (by rw [yprog]; exact h0) e
          rw [yprog, ybs] at this
          exact this
        · cases this
      · simp only [Cert.tested, List.any_eq_true, beq_iff_eq] at hg
        obtain ⟨p, g1, rfl⟩ := hg
        have := List.all_eq_true.mp h9 p g1
        unfold judgeTest at this
        have := always_sound (args := args) (ok _ (p.why ++ p.more)) ywf (pre _ args σ0 h0 hR) (by rw [yprog]; exact h0) (right _ args σ0 g h0 hR) this
        rw [yprog] at this
        exact this
      · obtain ⟨s, h11, h12⟩ := Option.map_eq_some_iff.mp hv
        have h13 := List.find?_some h11
        simp only [Bool.and_eq_true, beq_iff_eq] at h13
        obtain ⟨rfl, rfl⟩ := h13
        subst h12
        have := List.all_eq_true.mp h10 s (List.mem_of_find?_eq_some h11)
        simp only [hp, hi] at this
        exact (judged_rows O model h0 hR hp hi this hr hl hb).rows r hr'
  · cases h

theorem plainly_true {F : Fixed} {T : Tables} {env : Env} {v : Opnd} (h : plainly v = true) : (opnd F T env v).isTrue = true := by
  unfold plainly at h
  split at h
  · rename_i t
    cases t with
    | none => rfl
    | some t =>
      show ((T.types.key t).val 1).isTrue = true
      cases T.types.key t <;> first | rfl | (simp only [Key.val, Val.isTrue, Val.toInt]; decide)
  · cases h

theorem ends_pick {F : Fixed} {T : Tables} {env : Env} {c : Cert} {n m : Nat} {b : Bid} {e e' : Term} (h : c.ends n m b e e' = true)
    (yes : ∀ v t f, c.tested b = true → e = .cbr v t f → (opnd F T env v).isTrue = true) :
    (∃ t u, e.pick F T env = some t ∧ e'.pick F T env = some u ∧ c.goes n m t u = true) ∨ (e.pick F T env = none ∧ e' = e) := by
  cases e with
  | br t => cases e' <;> first | cases h | exact .inl ⟨_, _, rfl, rfl, h⟩
  | cbr v t f =>
    cases e' with
    | br u =>
      simp only [Cert.ends, Bool.and_eq_true, Bool.or_eq_true] at h
      exact .inl ⟨t, u, by simp only [Term.pick, h.1.elim plainly_true fun h => yes v t f h rfl, ite_true], rfl, h.2⟩
    | cbr v' u g =>
      simp only [Cert.ends, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, h1⟩, h2⟩ := h
      by_cases k : (opnd F T env v).isTrue = true
      · exact .inl ⟨t, u, by simp only [Term.pick, k, ite_true], by simp only [Term.pick, k, ite_true], h1⟩
      · exact .inl ⟨f, g, by simp only [Term.pick, k, Bool.false_eq_true, ite_false], by simp only [Term.pick, k, Bool.false_eq_true, ite_false], h2.resolve_left fun h => k (yes v t f h rfl)⟩
    | _ => cases h
  | switch v cs d =>
    cases e' with
    | switch v' ds g =>
      simp only [Cert.ends, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩ := h
      refine .inl ⟨_, _, rfl, rfl, ?_⟩
      generalize (opnd F T env v).toInt = z
      clear yes
      induction cs generalizing ds with
      | nil => cases ds with
        | nil => simpa using h3
        | cons => simp at h1
      | cons p cs ih => cases ds with
        | nil => simp at h1
        | cons q ds =>
          simp only [List.map_cons, List.cons.injEq] at h1
          simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at h2
          by_cases k : (p.1 == z) = true
          · have k' : (q.1 == z) = true := by rw [← h1.1]; exact k
            simp only [List.find?_cons, k, k', Option.map_some, Option.getD_some]; exact h2.1
          · have k : (p.1 == z) = false := by simpa using k
            have k' : (q.1 == z) = false := by rw [← h1.1]; exact k
            simp only [List.find?_cons, k, k']
            exact ih ds h2.2 h1.2
    | _ => cases h
  | ret a => cases e' <;> first | cases h | (simp only [Cert.ends, decide_eq_true_eq] at h; exact .inr ⟨rfl, by rw [h]⟩)
  | unreachable => cases e' <;> first | exact .inr ⟨rfl, rfl⟩ | cases h

def Owed (R : List Checked.SumRow) (p : Block) (e : Env) : Prop := Given R (p.params.map fun q => absV (e.val q.1))

structure Near (I : FnId → Bool) (Z : Starts) (W : World) (A B : Module) (f g : Frame) : Prop where
  env : g.env = f.env
  slots : g.slots = f.slots
  shown : ∃ c x y bs p q p0, Shown I Z W A B f.fn g.fn c x y bs ∧ g.blk = c.at f.blk ∧ x[f.blk]? = some p ∧ y[c.at f.blk]? = some q ∧ f.pos ≤ p.insts.size ∧
    agree A B (c.gone f.blk) (c.to f.blk) f.pos g.pos (p.insts.toList.drop f.pos) (q.insts.toList.drop g.pos) = true ∧
    x[0]? = some p0 ∧ Owed (needs I A B g.fn) p0 f.env

def left (M : Module) (f : Frame) : Nat := ((M.block? f.fn f.blk).map (·.insts.size)).getD 0 - f.pos

inductive View (I : FnId → Bool) (Z : Starts) (W : World) (A B : Module) (f g : Frame) : Prop
  | gap (a : Inst) : A.code f = some (.inl a) → a.op = .checkBounds → a.res = none →
      (∀ m fill, act W.toFixed A.tab m fill a.op a.ty a.tys (a.args.map (opnd W.toFixed A.tab f.env)) = .val none m) →
      Near I Z W A B (f.after none none) g → left A (f.after none none) < left A f → View I Z W A B f g
  | inst (a : Inst) : A.code f = some (.inl a) → B.code g = some (.inl a) → (a.op = .slot → g.pos = f.pos) → Inst.plain a = true →
      (∀ (e : Env), Made W.toFixed A.tab a f.env e →
        Near I Z W A B { f with env := e, pos := f.pos + 1 } { g with env := e, pos := g.pos + 1 }) → View I Z W A B f g
  | swap (a : Inst) (q u : FnId) : A.code f = some (.inl a) → B.code g = some (.inl { a with op := .call u }) → a.op = .call q → origin A B u = some q →
      (A.fn? u).isNone = true → Met (needs I A B u) (a.args.map (opnd W.toFixed A.tab f.env)) → Inst.plain a = true →
      (∀ (e : Env), Made W.toFixed A.tab a f.env e →
        Near I Z W A B { f with env := e, pos := f.pos + 1 } { g with env := e, pos := g.pos + 1 }) → View I Z W A B f g
  | jump (e e' : Term) (t u : Target) (b b' : Block) : A.code f = some (.inr e) → B.code g = some (.inr e') → e.pick W.toFixed A.tab f.env = some t →
      e'.pick W.toFixed A.tab f.env = some u → A.block? f.fn t.blk = some b → B.block? g.fn u.blk = some b' →
      Near I Z W A B (f.goto W.toFixed A.tab t b) (g.goto W.toFixed A.tab u b') → View I Z W A B f g
  | stop (e : Term) : A.code f = some (.inr e) → B.code g = some (.inr e) → e.pick W.toFixed A.tab f.env = none → View I Z W A B f g

theorem code_of {M : Module} {f : Frame} {x : Array Block} {p : Block} (h : M.body? f.fn = some x) (hp : x[f.blk]? = some p) :
    M.code f = some (match p.insts[f.pos]? with | some i => .inl i | none => .inr p.term) := by
  simp only [Module.code, Module.block?, h, Option.bind_some, hp, Option.map_some]
  cases p.insts[f.pos]? <;> rfl

theorem Near.view {I : FnId → Bool} {Z : Starts} {W : World} {A B : Module} {f g : Frame} (h : Near I Z W A B f g) (good : Good Z W A f) : View I Z W A B f g := by
  obtain ⟨h3, h4, c, x, y, bs, p, q, p0, S, h2, hp, hq, hl, ag, hp0, owed⟩ := h
  obtain ⟨fine, tracks⟩ := good
  obtain ⟨val, args, tr⟩ := tracks _ _ _ _ S.closed S.valid S.clear
  have model := S.valid.model
  have tR : Given (needs I A B g.fn) args := by rw [(Tracks.given tr model hp0).1]; exact owed
  obtain ⟨σ0, σ, t1, t2, t3⟩ := tr
  have typed := (Checked.inv_reach model.wf t1 t2).typed
  have keep : ∀ {env' : Env}, (∀ q ∈ c.roots, env'[q]? = f.env[q]?) → Owed (needs I A B g.fn) p0 env' := by
    intro env' h
    obtain ⟨b0, r1, r2⟩ := S.valid.first
    rw [hp0] at r1; cases r1
    unfold Owed at owed ⊢
    have : p0.params.map (fun q => absV (env'.val q.1)) = p0.params.map fun q => absV (f.env.val q.1) := by
      refine List.map_congr_left fun q hq => ?_
      simp only [Env.val, Std.TreeMap.getD_eq_getD_getElem?, h q.1 (by rw [r2]; exact List.mem_map_of_mem hq)]
    rw [this]; exact owed
  have cA := code_of (f := f) S.left hp
  have cB : B.code g = some (match q.insts[g.pos]? with | some i => .inl i | none => .inr q.term) :=
    code_of (f := g) S.right (h2 ▸ hq)
  obtain ⟨_, same, _⟩ := S.block _ _ _ hp hq
  cases ha : p.insts[f.pos]? with
  | none =>
    have hs : f.pos = p.insts.size := Nat.le_antisymm hl (Array.getElem?_eq_none_iff.mp ha)
    rw [List.drop_eq_nil_of_le (by simp [hs])] at ag
    have hb : q.insts[g.pos]? = none := by
      cases hd : q.insts.toList.drop g.pos with
      | nil =>
        have := List.drop_eq_nil_iff.mp hd
        exact Array.getElem?_eq_none_iff.mpr (by simpa using this)
      | cons b l => rw [hd] at ag; simp [agree] at ag
    rw [ha] at cA; rw [hb] at cB
    have yes : ∀ v t d, c.tested f.blk = true → p.term = .cbr v t d → (opnd W.toFixed A.tab f.env v).isTrue = true := by
      intro v t d ht he
      obtain ⟨term, k1, hB⟩ := model.block hp
      obtain ⟨c0, t', ta, f', fa, k2, k3⟩ := S.test _ ht args σ0 val t1 tR
      have eb : Checked.blockAt (progOf (tabOf A c.toSight) bs).bs f.blk = ⟨p.params.map (·.1), p.insts.toList.map (tabOf A c.toSight).inst, term⟩ :=
        Checked.blockAt_of hB
      rw [eb] at k2 k3
      dsimp only at k2 k3
      rw [he] at k1
      simp only [Tab.term] at k1
      split at k1
      · split at k1
        · rename_i w
          split at k1
          · rename_i hw
            have hw := eq_of_beq hw
            cases k1; cases k2
            have bound : (f.env[w]?).isSome := by
              refine fine.bound p w (by simp only [Module.block?, S.left, Option.bind_some]; exact hp) ?_
              simp only [Block.usesAt, ha, he]
              simp [Term.uses, Opnd.uses]
            obtain ⟨z, g1, g2, g3⟩ := name_ok t3 typed bound
            rw [hw] at g3
            obtain ⟨y, g4⟩ := ValOk.bool (M := (tabOf A c.toSight).mod bs) rfl g3
            have := k3 σ (by rw [hs] at t2; simpa using t2)
            simp only [Checked.condVal, g2, g4] at this
            show (f.env.val w).isTrue = true
            rw [g1, absV_bool g4]
            cases y <;> first | rfl | exact absurd rfl this
          · cases k1; cases k2
        · cases k1; cases k2
      · cases k1
    rcases ends_pick (F := W.toFixed) (T := A.tab) (env := f.env) same yes with ⟨t, u, k1, k2, k3⟩ | ⟨k1, k2⟩
    · simp only [Cert.goes, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at k3
      obtain ⟨⟨⟨k3, k4⟩, k5⟩, k6⟩ := k3
      have hb := Array.getElem?_eq_getElem k5
      have hb' := Array.getElem?_eq_getElem k6
      have hc : y[c.at t.blk]? = some y[u.blk] := by rw [← k3]; exact hb'
      obtain ⟨g1, g2, g3⟩ := S.block _ _ _ hb hc
      refine .jump p.term q.term t u _ _ cA cB k1 k2 (by simp only [Module.block?, S.left, Option.bind_some]; exact hb)
        (by simp only [Module.block?, S.right, Option.bind_some]; exact hb')
        ⟨?_, h4, c, x, y, bs, _, _, p0, S, k3, hb, hc, Nat.zero_le _, g3, hp0, keep fun r hr => S.valid.leaves hp k1 hb hr⟩
      show bind _ _ g.env = bind _ _ f.env
      rw [g1, h3, k4]
    · exact .stop p.term cA (k2 ▸ cB) k1
  | some a =>
    have hs : f.pos < p.insts.size := (Array.getElem?_eq_some_iff.mp ha).1
    have hd : p.insts.toList.drop f.pos = a :: p.insts.toList.drop (f.pos + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hs)]
      congr 1
      have := (Array.getElem?_eq_some_iff.mp ha).2
      simpa using this
    rw [hd] at ag
    rw [ha] at cA
    have mem : a ∈ p.insts.toList := by rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? ha
    unfold agree at ag
    split at ag
    · rename_i hg
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at ag
      obtain ⟨⟨a1, a2⟩, a3⟩ := ag
      have safe : ∀ m fill, act W.toFixed A.tab m fill a.op a.ty a.tys (a.args.map (opnd W.toFixed A.tab f.env)) = .val none m := by
        intro m fill
        obtain ⟨t, _, hB⟩ := model.block hp
        have hI : (p.insts.toList.map (tabOf A c.toSight).inst)[f.pos]? = some ((tabOf A c.toSight).inst a) := by
          rw [List.getElem?_map, Array.getElem?_toList, ha]; rfl
        have bound : ∀ o ∈ a.args, ∀ v ∈ o.uses, (f.env[v]?).isSome := by
          intro o ho v hv
          refine fine.bound p v (by simp only [Module.block?, S.left, Option.bind_some]; exact hp) ?_
          simp only [Block.usesAt, ha]
          exact List.mem_flatMap.mpr ⟨o, ho, hv⟩
        have ev : ∃ ys, evalArgs ((tabOf A c.toSight).fn bs) σ ((tabOf A c.toSight).inst a).args = some ys := by
          cases hm : (tabOf A c.toSight).model a with
          | none => exact ⟨[], by simp [Tab.inst, hm, evalArgs]⟩
          | some r =>
            obtain ⟨op, as⟩ := r
            obtain ⟨ys, h5, _⟩ := model_sem (F := W.toFixed) (M := (tabOf A c.toSight).mod bs) rfl t3 typed hm (fun e => by
              subst e
              rcases model_call_op hm with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> rw [a1] at h <;> cases h) bound (fun r h => by rw [a2] at h; cases h)
            exact ⟨ys, by simpa [Tab.inst, hm] using h5⟩
        obtain ⟨ys, hy⟩ := ev
        exact check_act (T := tabOf A c.toSight) t3 typed a1 bound hy (S.gap _ _ hg args σ0 val t1 tR _ _ _ σ ys (flat_at hB hI) t2 hy) m fill
      refine .gap a cA a1 a2 safe ⟨h3, h4, c, x, y, bs, p, q, p0, S, h2, hp, hq, hs, a3, hp0, owed⟩ ?_
      have eA : A.block? f.fn f.blk = some p := by simp only [Module.block?, S.left, Option.bind_some, hp]
      show ((A.block? f.fn f.blk).map _).getD 0 - (f.pos + 1) < ((A.block? f.fn f.blk).map _).getD 0 - f.pos
      rw [eA]
      show p.insts.size - (f.pos + 1) < p.insts.size - f.pos
      omega
    · split at ag
      · rename_i b l hl'
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne] at ag
        obtain ⟨⟨a1, a2⟩, a3⟩ := ag
        have hb : q.insts[g.pos]? = some b := by
          have := congrArg List.head? hl'
          rw [List.head?_drop] at this
          simpa using this
        have hd' : l = q.insts.toList.drop (g.pos + 1) := by
          have := congrArg List.tail hl'
          simpa [List.tail_drop] using this.symm
        rw [hb] at cB
        subst hd'
        have plain := model.plain _ _ hp a mem
        have next : ∀ e, Made W.toFixed A.tab a f.env e → Near I Z W A B { f with env := e, pos := f.pos + 1 } { g with env := e, pos := g.pos + 1 } := by
          intro e made
          exact ⟨rfl, h4, c, x, y, bs, p, q, p0, S, h2, hp, hq, hs, a3, hp0, keep fun r hr => S.valid.keeps hp ha (made.kept plain) hr⟩
        rcases a1 with rfl | a1
        · exact .inst a cA cB (fun e => (a2.resolve_left fun h => h e).symm) plain next
        · unfold swapped at a1
          split at a1
          · rename_i u q' e1 e2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at a1
            obtain ⟨⟨k1, k2⟩, k3⟩ := a1
            subst k3
            refine .swap a q' u cA cB e2 k1 k2 ?_ plain next
            refine S.swap _ _ u p a e1 hp ha args σ0 σ val W.toFixed f.env t1 tR t2 t3 fun o ho v hv => ?_
            refine fine.bound p v (by simp only [Module.block?, S.left, Option.bind_some]; exact hp) ?_
            simp only [Block.usesAt, ha]
            exact List.mem_flatMap.mpr ⟨o, ho, hv⟩
          · cases a1
      · cases ag

end Ir.Elide

import IrMem.SlotStep
set_option autoImplicit false

namespace Ir.Opt.Slot

abbrev Plans := FnId → Plan

def sheds (A : Module) (Pl : Plans) (fs : List Frame) : List Region := fs.flatMap fun f => shed A (Pl f.fn) f.fn f.slots

def Handed (Pl : Plans) : List Frame → Dest → Dest → Prop
  | [], _, _ => True
  | _ :: _, .none, .none => True
  | h :: _, .reg r, .reg s => (Pl h.fn).ok r = true ∧ s = (Pl h.fn).ren r
  | h :: _, .status r, .status s => (Pl h.fn).ok r = true ∧ s = (Pl h.fn).ren r
  | _, _, _ => False

inductive Stk (A B : Module) (Pl : Plans) (a : Region) : List Frame → List Frame → Prop
  | nil : Stk A B Pl a [] []
  | cons {f g fs gs} : Fr A (Pl f.fn) f g → Erased A B (Pl f.fn) f.fn → (∀ r ∈ shed A (Pl f.fn) f.fn f.slots, Band a (most A) fs.length r) →
      Handed Pl fs f.dest g.dest → Stk A B Pl a fs gs → Stk A B Pl a (f :: fs) (g :: gs)

structure Core (A B : Module) (Pl : Plans) (a : Region) (d : Nat) (s t : State) : Prop where
  stk : Stk A B Pl a s.frames t.frames
  shy : Shy (sheds A Pl s.frames) a s.mem t.mem
  ownA : ∃ n0, Owns (slotsOf s.frames) n0 s.mem
  ownB : ∃ m0, Owns (slotsOf t.frames) m0 t.mem
  low : s.frames.length ≤ d

structure Mate (A B : Module) (Pl : Plans) (q : FnId) (x y : Fn) : Prop where
  left : A.fn? q = some x
  right : B.fn? q = some y
  head : x.head = y.head
  body : x.body = none ∧ y.body = none ∨ x.body.isSome = true ∧ y.body.isSome = true ∧ Erased A B (Pl q) q

structure Setup (Z : Starts) (W : World) (A B : Module) (Pl : Plans) (a : Region) (d : Nat) : Prop where
  fineA : Fine W A
  fineB : Fine W B
  tab : A.tab = B.tab
  snug : ∀ t, snugAt A.tab.types t = true
  mate : ∀ q, A.fn? q = none ∨ ∃ x y, Mate A B Pl q x y
  size : (d + 1) * most A ≤ a.size
  unseen : Unseen Z W A
  spared : Spared Z W A

variable {Z : Starts} {W : World} {A B : Module} {Pl : Plans} {a : Region} {d : Nat}

theorem sheds_cons (f : Frame) (fs : List Frame) : sheds A Pl (f :: fs) = shed A (Pl f.fn) f.fn f.slots ++ sheds A Pl fs := rfl

theorem sheds_slots {fs : List Frame} {r : Region} (h : r ∈ sheds A Pl fs) : r ∈ slotsOf fs := by
  obtain ⟨f, h1, h2⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨f, h1, shed_mem h2⟩

theorem Stk.length {fs gs : List Frame} (h : Stk A B Pl a fs gs) : fs.length = gs.length := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ ih => simp [ih]

theorem Stk.bands {fs gs : List Frame} (h : Stk A B Pl a fs gs) : ∀ r ∈ sheds A Pl fs, ∃ k < fs.length, Band a (most A) k r := by
  induction h with
  | nil => intro r hr; cases hr
  | cons h1 h2 h3 h4 h5 ih =>
    rename_i f g fs gs
    intro r hr
    rw [sheds_cons] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨fs.length, by simp, h3 r hr⟩
    · obtain ⟨k, h1, h2⟩ := ih r hr
      exact ⟨k, by simp only [List.length_cons]; omega, h2⟩

theorem Core.within (S : Setup Z W A B Pl a d) {s t : State} (h : Core A B Pl a d s t) : ∀ r ∈ sheds A Pl s.frames, ∃ x ∈ [a], within r x = true := by
  intro r hr
  obtain ⟨k, h1, h2⟩ := h.stk.bands r hr
  exact ⟨a, by simp, (h2.within (Nat.le_of_lt (Nat.lt_of_lt_of_le h1 h.low)) S.size).1⟩

theorem Core.near (S : Setup Z W A B Pl a d) {s t : State} (h : Core A B Pl a d s t) : Near [a] s.mem t.mem :=
  ⟨_, h.within S, h.shy.less⟩

theorem shed_hidden {fs gs : List Frame} (h : Stk A B Pl a fs gs) : ∀ r ∈ sheds A Pl fs, r ∈ fs.flatMap (hidden A) := by
  induction h with
  | nil => intro r hr; cases hr
  | cons h1 h2 h3 h4 h5 ih =>
    rename_i f g fs gs
    intro r hr
    rw [List.flatMap_cons]
    rw [sheds_cons] at hr
    rcases List.mem_append.mp hr with hr | hr
    · refine List.mem_append_left _ ?_
      obtain ⟨b, h3, _⟩ := h1.slots
      rw [shed_of h3] at hr
      obtain ⟨k, h4, h5⟩ := drop_get hr
      exact List.mem_filterMap.mpr ⟨k, ((h2.entry b h3).own k h4).1, h5⟩
    · exact List.mem_append_right _ (ih r hr)

theorem shed_mine {f g : Frame} (r : Fr A (Pl f.fn) f g) (E : Erased A B (Pl f.fn) f.fn) {i : Inst} (good : ∀ o ∈ i.args, (Pl f.fn).good o = true) :
    ∀ r ∈ shed A (Pl f.fn) f.fn f.slots, r ∈ mine A f i := by
  intro q hq
  obtain ⟨b, h3, _⟩ := r.slots
  rw [shed_of h3] at hq
  obtain ⟨k, h4, h5⟩ := drop_get hq
  obtain ⟨h6, h7⟩ := (E.entry b h3).own k h4
  refine List.mem_filterMap.mpr ⟨k, h6, ?_⟩
  rw [ite_eq_left, h5]
  unfold leaves
  unfold Module.block? at h3
  cases hb : A.body? f.fn with
  | none => rfl
  | some bs =>
    rw [hb] at h3
    have h3 : bs[0]? = some b := h3
    dsimp only
    rw [h3]
    dsimp only
    cases hs : b.insts[k]? with
    | none => rfl
    | some s =>
      show s.res.all _ = true
      cases hr : s.res with
      | none => rfl
      | some r =>
        refine List.all_eq_true.mpr fun o ho => ?_
        cases o with
        | val v =>
          show (!((reach bs r).contains v)) = true
          cases hv : (reach bs r).contains v with
          | false => rfl
          | true =>
            have h8 := h7 bs s r hb hs hr v (List.contains_iff_mem.mp hv)
            rw [E.sane.clear v (good _ ho)] at h8
            cases h8
        | _ => rfl

theorem Core.beneath {f g : Frame} {fs gs : List Frame} {n m : Mem} (h : Core A B Pl a d ⟨f :: fs, n⟩ ⟨g :: gs, m⟩) {i : Inst}
    (good : ∀ o ∈ i.args, (Pl f.fn).good o = true) : ∀ r ∈ sheds A Pl (f :: fs), r ∈ beneath A f fs i := by
  intro r hr
  cases h.stk with
  | cons h1 h2 _ _ h5 =>
    rw [sheds_cons] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact List.mem_append_right _ (shed_mine h1 h2 good r hr)
    · exact List.mem_append_left _ (shed_hidden h5 r hr)

theorem close_sub {n : Mem} {ps qs : List Region} (h : ∀ p ∈ ps, p ∈ qs) : (n.close qs).Less (n.close ps) := by
  refine ⟨fun x b e => ?_, fun r hr => ?_, rfl⟩
  · rw [Mem.close_byte] at e ⊢
    split at e
    · cases e
    · rename_i no
      rw [ite_eq_right fun ⟨p, h1, h2⟩ => no ⟨p, h p h1, h2⟩]; exact e
  · obtain ⟨h1, h2⟩ := Mem.close_live.mp hr
    exact Mem.close_live.mpr ⟨h1, fun k => h2 (h r k)⟩

theorem close_two {n : Mem} {ps qs us vs : List Region} (h : ∀ p, p ∈ us ∨ p ∈ vs → p ∈ ps ∨ p ∈ qs) :
    ((n.close ps).close qs).Less ((n.close us).close vs) := by
  refine ⟨fun x b e => ?_, fun r hr => ?_, rfl⟩
  · rw [Mem.close_byte, Mem.close_byte] at e ⊢
    split at e
    · cases e
    · rename_i no
      split at e
      · cases e
      · rename_i no'
        have : ∀ p, p ∈ us ∨ p ∈ vs → p.has x 1 = true → False := fun p k k' => (h p k).elim (fun z => no' ⟨p, z, k'⟩) fun z => no ⟨p, z, k'⟩
        rw [ite_eq_right fun ⟨p, h1, h2⟩ => this p (.inr h1) h2, ite_eq_right fun ⟨p, h1, h2⟩ => this p (.inl h1) h2]
        exact e
  · obtain ⟨h1, h2⟩ := Mem.close_live.mp hr
    obtain ⟨h1, h3⟩ := Mem.close_live.mp h1
    exact Mem.close_live.mpr ⟨Mem.close_live.mpr ⟨h1, fun k => (h r (.inl k)).elim h3 h2⟩, fun k => (h r (.inr k)).elim h3 h2⟩

theorem own_sub {M : Module} {m : Mem} {i : Inst} {as : List Val} {ps qs : List Region} (h : Blind W M m i as qs) (sub : ∀ p ∈ ps, p ∈ qs) :
    ∀ fill w, act W.toFixed M.tab (m.close ps) fill i.op i.ty i.tys as = .wrong w → ∃ fill' v, act W.toFixed M.tab m fill' i.op i.ty i.tys as = .wrong v := by
  intro fill w e
  obtain ⟨fill', l⟩ := act_less W.toFixed M.tab (close_sub (n := m) sub) fill i.op i.ty i.tys as
  rw [e] at l
  generalize e' : act W.toFixed M.tab (m.close qs) fill' i.op i.ty i.tys as = x at l
  cases l with
  | wrong v => obtain ⟨u, hu⟩ := h.own fill' v e'; exact ⟨fill', u, hu⟩
  | same => obtain ⟨u, hu⟩ := h.own fill' w e'; exact ⟨fill', u, hu⟩

structure Rel (Z : Starts) (W : World) (A B : Module) (Pl : Plans) (a : Region) (d : Nat) (s t : State) : Prop where
  core : Core A B Pl a d s t
  from_ : Elide.From (Elide.atDoor Z A) W A s
  back : Reached W B t

def Ready (A : Module) (Pl : Plans) (s : State) : Prop :=
  ∀ f fs i, s.frames = f :: fs → A.code f = some (.inl i) → (Pl f.fn).gone i = false

def quiet0 : Choice := ⟨false, [], fun _ => 0⟩

theorem catch_up (S : Setup Z W A B Pl a d) : ∀ (k : Nat) (s t : State), Rel Z W A B Pl a d s t →
    (∀ f fs b, s.frames = f :: fs → A.block? f.fn f.blk = some b → b.insts.size - f.pos ≤ k) →
    Bad W A d s [] ∨ ∃ s', Runs W A s [] s' ∧ Rel Z W A B Pl a d s' t ∧ Ready A Pl s' := by
  intro k
  induction k with
  | zero =>
    intro s t h room
    refine .inr ⟨s, .here s, h, fun f fs i e c => ?_⟩
    obtain ⟨b, h1, h2⟩ := code_inst c
    have := room f fs b e h1
    have := (Array.getElem?_eq_some_iff.mp h2).1
    omega
  | succ k ih =>
    intro s t h room
    by_cases ready : Ready A Pl s
    · exact .inr ⟨s, .here s, h, ready⟩
    obtain ⟨f, fs, i, e, c, gone⟩ : ∃ f fs i, s.frames = f :: fs ∧ A.code f = some (.inl i) ∧ (Pl f.fn).gone i = true := by
      refine Classical.byContradiction fun no => ready fun f fs i e c => ?_
      cases z : (Pl f.fn).gone i with
      | false => rfl
      | true => exact absurd ⟨f, fs, i, e, c, z⟩ no
    obtain ⟨sf, n⟩ := s
    obtain ⟨tf, m⟩ := t
    cases e
    obtain ⟨⟨stk, shy, ⟨n0, ownA⟩, ownB, low⟩, z, back⟩ := h
    dsimp only at stk shy ownA ownB low
    cases stk with
    | cons h1 h2 h3 h4 h5 =>
      rename_i g gs
      have fine := (S.fineA.at z.reached).2 f rfl
      rcases gone_step h2 fine h1 c gone shy (fun r hr => List.mem_append_left _ hr) quiet0 fs with ⟨w, hw⟩ | ⟨e', n', hs, env, spots, shy', live⟩
      · exact .inl (.wrong hw)
      · have fr := h1.go c env spots (d := f.dest) (d' := g.dest)
        rw [gone, ite_eq_left rfl, Nat.add_zero] at fr
        have rel : Rel Z W A B Pl a d ⟨⟨f.fn, f.blk, f.pos + 1, e', f.slots, f.dest⟩ :: fs, n'⟩ ⟨g :: gs, m⟩ :=
          ⟨⟨.cons fr h2 h3 h4 h5, shy', ⟨n0, ownA.same (.of_live live)⟩, ownB, low⟩, z.step (.silent hs), back⟩
        rcases ih _ _ rel (fun f' fs' b e k1 => by
          cases e
          have := room f fs b rfl k1
          dsimp only
          obtain ⟨b', h6, h7⟩ := code_inst c
          have := (Array.getElem?_eq_some_iff.mp h7).1
          rw [show A.block? f.fn f.blk = some b from k1] at h6; cases h6
          omega) with bad | ⟨s', r1, r2, r3⟩
        · exact .inl (bad.pre_nil (Runs.one (.silent hs)))
        · exact .inr ⟨s', (Runs.one (.silent hs)).silent r1, r2, r3⟩

inductive Ans (W : World) (A B : Module) (Pl : Plans) (a : Region) (d : Nat) (s t : State) : Out → Prop
  | bad {o} : Bad W A d s [] → Ans W A B Pl a d s t o
  | next {c s' t'} : step W.toFixed A c s = .next s' → Core A B Pl a d s' t' → Ans W A B Pl a d s t (.next t')
  | ask {c o as k k'} : step W.toFixed A c s = .ask o as k' →
      (∀ r seen m', W.outside o as t.mem r seen m' → ∃ n', W.outside o as s.mem r seen n' ∧ Core A B Pl a d (k' r n') (k r m')) → Ans W A B Pl a d s t (.ask o as k)
  | fin {c e e'} : step W.toFixed A c s = .fin e' → EndNear [a] e' e → Ans W A B Pl a d s t (.fin e)
  | idle : Ans W A B Pl a d s t .noChoice

theorem plus_of {M : Module} {s s1 s' : State} (r : Runs W M s [] s1) (h : Step W M s1 [] s') : Plus W M s s' := by
  generalize z : ([] : List Event) = tr at r
  cases r with
  | here => exact ⟨_, h, .here _⟩
  | more x y =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp z.symm
    exact ⟨_, x, y.silent (Runs.one h)⟩

theorem sim (S : Setup Z W A B Pl a d) (ans : ∀ s t, Rel Z W A B Pl a d s t → Ready A Pl s → ∀ c, Ans W A B Pl a d s t (step W.toFixed B c t)) :
    SimIn W A B d [a] (Rel Z W A B Pl a d) := by
  have up := fun {s t : State} (h : Rel Z W A B Pl a d s t) => catch_up S
    (match s.frames with | f :: _ => (match A.block? f.fn f.blk with | some b => b.insts.size | none => 0) | [] => 0) s t h (fun f fs b e k => by
      rw [e]; dsimp only; rw [k]; exact Nat.sub_le _ _)
  constructor
  · intro s t c t' h e
    rcases up h with bad | ⟨s1, r1, h1, ready⟩
    · exact .inr bad
    have := ans s1 t h1 ready c
    rw [e] at this
    cases this with
    | bad b => exact .inr (b.pre_nil r1)
    | next hs core =>
      exact .inl ⟨_, plus_of r1 (.silent hs), core, h1.from_.step (.silent hs), h.back.step (.silent e)⟩
  · intro s t c o as k h e
    rcases up h with bad | ⟨s1, r1, h1, ready⟩
    · exact .inr bad
    have := ans s1 t h1 ready c
    rw [e] at this
    cases this with
    | bad b => exact .inr (b.pre_nil r1)
    | ask hs k1 =>
      refine .inl ⟨s1, _, _, r1, hs, h1.core.near S, fun r seen m' w => ?_⟩
      obtain ⟨n', w', core⟩ := k1 r seen m' w
      exact ⟨n', w', core, h1.from_.step (.outside hs w'), h.back.step (.outside e w)⟩
  · intro s t c e h eq
    rcases up h with bad | ⟨s1, r1, h1, ready⟩
    · exact .inr bad
    have := ans s1 t h1 ready c
    rw [eq] at this
    cases this with
    | bad b => exact .inr (b.pre_nil r1)
    | fin hs near => exact .inl ⟨_, ⟨s1, _, r1, hs⟩, near⟩

end Ir.Opt.Slot

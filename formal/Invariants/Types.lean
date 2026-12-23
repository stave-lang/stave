import Model

open Checked (upd)

namespace Invariants

abbrev Obj := List Int

inductive Body where
  | ret (x : Obj)
  | trap (x : Obj)
  | out (x : Obj) (reachable : Bool) (k : Obj → Body)

structure Method where
  run : Obj → List Int → Body
  lends : List Nat := []

structure TypeDecl where
  make : List Int → Option Obj
  methods : List Method
  shown : List Nat := []

abbrev Store := Nat → Option Obj

inductive Ends where
  | go (s : Store)
  | trap (s : Store)

mutual

inductive Client (T : TypeDecl) : (Nat → Prop) → Store → Ends → Prop
  | done {held s} : Client T held s (.go s)
  | make {held s a x o e} : ¬ held o → T.make a = some x → s o = none → Client T held (upd s o (some x)) e → Client T held s e
  | drop {held s o e} : ¬ held o → Client T held (upd s o none) e → Client T held s e
  | swap {held s o₁ o₂ e} : ¬ held o₁ → ¬ held o₂ → Client T held (upd (upd s o₁ (s o₂)) o₂ (s o₁)) e →
      Client T held s e
  | poke {held s o x f v e} : ¬ held o → s o = some x → f ∈ T.shown → Client T held (upd s o (some (x.set f v))) e →
      Client T held s e
  | call {held s o x m a s' e} : ¬ held o → s o = some x → m ∈ T.methods → Runs T held o (m.run x a) s (.go s') →
      Lent T held m o s' e → Client T held s e
  | callTrap {held s o x m a s'} : ¬ held o → s o = some x → m ∈ T.methods →
      Runs T held o (m.run x a) s (.trap s') → Client T held s (.trap s')

inductive Lent (T : TypeDecl) : (Nat → Prop) → Method → Nat → Store → Ends → Prop
  | over {held m o s e} : Client T held s e → Lent T held m o s e
  | write {held m o s x f v e} : s o = some x → f ∈ m.lends → Lent T held m o (upd s o (some (x.set f v))) e →
      Lent T held m o s e

inductive Runs (T : TypeDecl) : (Nat → Prop) → Nat → Body → Store → Ends → Prop
  | ret {held o x s} : Runs T held o (.ret x) s (.go (upd s o (some x)))
  | trap {held o x s} : Runs T held o (.trap x) s (.trap (upd s o (some x)))
  | hidden {held o x k s s' e} : Client T (fun i => held i ∨ i = o) (upd s o (some x)) (.go s') →
      Runs T held o (k x) s' e → Runs T held o (.out x false k) s e
  | hiddenTrap {held o x k s s'} : Client T (fun i => held i ∨ i = o) (upd s o (some x)) (.trap s') →
      Runs T held o (.out x false k) s (.trap s')
  | shared {held o x k s s' y e} : Client T held (upd s o (some x)) (.go s') → s' o = some y →
      Runs T held o (k y) s' e → Runs T held o (.out x true k) s e
  | sharedTrap {held o x k s s'} : Client T held (upd s o (some x)) (.trap s') →
      Runs T held o (.out x true k) s (.trap s')

end

inductive Restores (Inv : Obj → Prop) : Body → Prop
  | ret {x} : Inv x → Restores Inv (.ret x)
  | trap {x} : Restores Inv (.trap x)
  | hidden {x k} : Restores Inv (k x) → Restores Inv (.out x false k)
  | shared {x k} : Inv x → (∀ y, Inv y → Restores Inv (k y)) → Restores Inv (.out x true k)

structure Kept (T : TypeDecl) (Inv : Obj → Prop) : Prop where
  make : ∀ a x, T.make a = some x → Inv x
  methods : ∀ m ∈ T.methods, ∀ x a, Inv x → Restores Inv (m.run x a)
  lends : ∀ m ∈ T.methods, ∀ f ∈ m.lends, ∀ x v, Inv x → Inv (x.set f v)
  shown : ∀ f ∈ T.shown, ∀ x v, Inv x → Inv (x.set f v)

def AllKeep (Inv : Obj → Prop) (held : Nat → Prop) (s : Store) : Prop := ∀ o x, ¬ held o → s o = some x → Inv x

def Fair (Inv : Obj → Prop) (held : Nat → Prop) (s : Store) : Ends → Prop
  | .go s' => AllKeep Inv held s' ∧ ∀ o, held o → s' o = s o
  | .trap _ => True

theorem upd_here {s : Store} {o : Nat} {x : Option Obj} : upd s o x o = x := by simp [upd]

theorem upd_there {s : Store} {o i : Nat} {x : Option Obj} (h : i ≠ o) : upd s o x i = s i := by simp [upd, h]

theorem AllKeep.put {Inv : Obj → Prop} {held : Nat → Prop} {s : Store} {o : Nat} {x : Option Obj}
    (h : AllKeep Inv (fun i => held i ∨ i = o) s) (hx : ∀ y, x = some y → Inv y) :
    AllKeep Inv held (upd s o x) := by
  intro i y hi hy
  rcases Decidable.em (i = o) with rfl | hne
  · rw [upd_here] at hy; exact hx y hy
  · rw [upd_there hne] at hy; exact h i y (fun g => g.elim hi hne) hy

theorem AllKeep.wide {Inv : Obj → Prop} {held held' : Nat → Prop} {s : Store} (h : AllKeep Inv held s)
    (hh : ∀ i, held i → held' i) : AllKeep Inv held' s :=
  fun i y hi hy => h i y (fun g => hi (hh i g)) hy

theorem AllKeep.other {Inv : Obj → Prop} {held : Nat → Prop} {s : Store} {o : Nat} {x : Option Obj}
    (h : AllKeep Inv (fun i => held i ∨ i = o) s) : AllKeep Inv (fun i => held i ∨ i = o) (upd s o x) := by
  intro i y hi hy
  rw [upd_there (fun e => hi (.inr e))] at hy
  exact h i y hi hy

theorem Fair.after {Inv : Obj → Prop} {held : Nat → Prop} {s s₁ : Store} {e : Ends} (h : Fair Inv held s₁ e)
    (hs : ∀ o, held o → s₁ o = s o) : Fair Inv held s e := by
  cases e with
  | go s' => exact ⟨h.1, fun o ho => (h.2 o ho).trans (hs o ho)⟩
  | trap s' => trivial

theorem fair {T : TypeDecl} {Inv : Obj → Prop} (hk : Kept T Inv) {held : Nat → Prop} {s : Store} {e : Ends}
    (h : Client T held s e) : AllKeep Inv held s → Fair Inv held s e := by
  refine Client.rec
    (motive_1 := fun held s e _ => AllKeep Inv held s → Fair Inv held s e)
    (motive_2 := fun held m o s e _ => m ∈ T.methods → ¬ held o → AllKeep Inv held s → Fair Inv held s e)
    (motive_3 := fun held o b s e _ => Restores Inv b → ¬ held o → AllKeep Inv (fun i => held i ∨ i = o) s →
      Fair Inv held s e)
    ?done ?make ?drop ?swap ?poke ?call ?callTrap ?over ?write ?ret ?trap ?hidden ?hiddenTrap ?shared ?sharedTrap h
  case done => exact fun hs => ⟨hs, fun _ _ => rfl⟩
  case make =>
    intro held s a x o e ho hm _ _ ih hs
    exact (ih ((hs.wide (fun _ => .inl)).put (fun y hy => by cases hy; exact hk.make a x hm))).after
      (fun i hi => upd_there (fun g => ho (g ▸ hi)))
  case drop =>
    intro held s o e ho _ ih hs
    exact (ih ((hs.wide (fun _ => .inl)).put (fun y hy => by cases hy))).after
      (fun i hi => upd_there (fun g => ho (g ▸ hi)))
  case swap =>
    intro held s o₁ o₂ e h₁ h₂ _ ih hs
    refine (ih ?_).after (fun i hi => ?_)
    · refine (AllKeep.wide ?_ (fun _ => .inl)).put (fun y hy => hs o₁ y h₁ hy)
      exact (hs.wide (fun _ => .inl)).put (fun y hy => hs o₂ y h₂ hy)
    · rw [upd_there (o := o₂) (fun g => h₂ (g ▸ hi)), upd_there (o := o₁) (fun g => h₁ (g ▸ hi))]
  case poke =>
    intro held s o x f v e ho hx hf _ ih hs
    exact (ih ((hs.wide (fun _ => .inl)).put (fun y hy => by cases hy; exact hk.shown f hf x v (hs o x ho hx)))).after
      (fun i hi => upd_there (fun g => ho (g ▸ hi)))
  case call =>
    intro held s o x m a s' e ho hx hm _ _ ih₁ ih₂ hs
    have h1 := ih₁ (hk.methods m hm x a (hs o x ho hx)) ho (hs.wide (fun _ => .inl))
    exact (ih₂ hm ho h1.1).after h1.2
  case callTrap => intros; trivial
  case over => intro held m o s e _ ih hm ho hs; exact ih hs
  case write =>
    intro held m o s x f v e hx hf _ ih hm ho hs
    exact (ih hm ho ((hs.wide (fun _ => .inl)).put
      (fun y hy => by cases hy; exact hk.lends m hm f hf x v (hs o x ho hx)))).after
      (fun i hi => upd_there (fun g => ho (g ▸ hi)))
  case ret =>
    intro held o x s hr ho hs
    cases hr with
    | ret hx => exact ⟨hs.put (fun y hy => by cases hy; exact hx), fun i hi => upd_there (fun g => ho (g ▸ hi))⟩
  case trap => intros; trivial
  case hidden =>
    intro held o x k s s' e _ _ ih₁ ih₂ hr ho hs
    cases hr with
    | hidden hr =>
      have h1 := ih₁ hs.other
      exact (ih₂ hr ho h1.1).after (fun i hi => (h1.2 i (.inl hi)).trans (upd_there (fun g => ho (g ▸ hi))))
  case hiddenTrap => intros; trivial
  case shared =>
    intro held o x k s s' y e _ hy _ ih₁ ih₂ hr ho hs
    cases hr with
    | shared hx hr =>
      have h1 := ih₁ (hs.put (fun z hz => by cases hz; exact hx))
      exact (ih₂ (hr y (h1.1 o y ho hy)) ho (h1.1.wide (fun _ => .inl))).after
        (fun i hi => (h1.2 i hi).trans (upd_there (fun g => ho (g ▸ hi))))
  case sharedTrap => intros; trivial

theorem client_keeps {T : TypeDecl} {Inv : Obj → Prop} (hk : Kept T Inv) {held : Nat → Prop} {s s' : Store}
    (h : Client T held s (.go s')) (hs : AllKeep Inv held s) :
    AllKeep Inv held s' ∧ ∀ o, held o → s' o = s o := fair hk h hs

theorem method_sees_invariant {T : TypeDecl} {Inv : Obj → Prop} (hk : Kept T Inv) {s : Store} {o : Nat} {x : Obj}
    (h : Client T (fun _ => False) (fun _ => none) (.go s)) (hx : s o = some x) : Inv x :=
  (client_keeps hk h (fun _ _ _ hy => by cases hy)).1 o x (fun g => g) hx

mutual

inductive Sees (T : TypeDecl) : (Nat → Prop) → Store → Obj → Prop
  | here {held s o x} : ¬ held o → s o = some x → Sees T held s x
  | later {held s s' y} : Client T held s (.go s') → Sees T held s' y → Sees T held s y
  | inside {held s o x m a y} : ¬ held o → s o = some x → m ∈ T.methods → SeesIn T held o (m.run x a) s y →
      Sees T held s y

inductive SeesIn (T : TypeDecl) : (Nat → Prop) → Nat → Body → Store → Obj → Prop
  | hidden {held o x k s y} : Sees T (fun i => held i ∨ i = o) (upd s o (some x)) y →
      SeesIn T held o (.out x false k) s y
  | shared {held o x k s y} : Sees T held (upd s o (some x)) y → SeesIn T held o (.out x true k) s y
  | afterHidden {held o x k s s' y} : Client T (fun i => held i ∨ i = o) (upd s o (some x)) (.go s') →
      SeesIn T held o (k x) s' y → SeesIn T held o (.out x false k) s y
  | afterShared {held o x k s s' z y} : Client T held (upd s o (some x)) (.go s') → s' o = some z →
      SeesIn T held o (k z) s' y → SeesIn T held o (.out x true k) s y

end

theorem seen_keeps {T : TypeDecl} {Inv : Obj → Prop} (hk : Kept T Inv) {held : Nat → Prop} {s : Store} {y : Obj}
    (h : Sees T held s y) : AllKeep Inv held s → Inv y := by
  refine Sees.rec
    (motive_1 := fun held s y _ => AllKeep Inv held s → Inv y)
    (motive_2 := fun held o b s y _ => Restores Inv b → ¬ held o → AllKeep Inv (fun i => held i ∨ i = o) s → Inv y)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro held s o x ho hx hs; exact hs o x ho hx
  · intro held s s' y hc _ ih hs; exact ih (client_keeps hk hc hs).1
  · intro held s o x m a y ho hx hm _ ih hs
    exact ih (hk.methods m hm x a (hs o x ho hx)) ho (hs.wide (fun _ => .inl))
  · intro held o x k s y _ ih _ _ hs; exact ih hs.other
  · intro held o x k s y _ ih hr _ hs
    cases hr with | shared hx _ => exact ih (hs.put (fun z hz => by cases hz; exact hx))
  · intro held o x k s s' y hc _ ih hr ho hs
    cases hr with | hidden hr => exact ih hr ho (client_keeps hk hc hs.other).1
  · intro held o x k s s' z y hc hz _ ih hr ho hs
    cases hr with
    | shared hx hr =>
      have h1 := (client_keeps hk hc (hs.put (fun z hz => by cases hz; exact hx))).1
      exact ih (hr z (h1 o z ho hz)) ho (h1.wide (fun _ => .inl))

theorem seen_object_keeps {T : TypeDecl} {Inv : Obj → Prop} (hk : Kept T Inv) {y : Obj}
    (h : Sees T (fun _ => False) (fun _ => none) y) : Inv y := seen_keeps hk h (fun _ _ _ hy => by cases hy)

def LenCap (x : Obj) : Prop := ∃ l c, x = [l, c] ∧ 0 ≤ l ∧ l ≤ c

def unit (_ : List Int) : Option Obj := some [0, 1]

def earlyShare : Method := { run := fun x _ => .out [x.getD 1 0 + 1, x.getD 1 0] true (fun _ => .ret [0, x.getD 1 0]) }

def testLen : Method := { run := fun x _ => if x.getD 0 0 ≤ x.getD 1 0 then .ret x else .trap x }

def lateFix : TypeDecl := { make := unit, methods := [earlyShare, testLen] }

theorem lenCap_unit (a : List Int) (x : Obj) (h : unit a = some x) : LenCap x := by
  cases h; exact ⟨0, 1, rfl, by decide, by decide⟩

theorem not_lenCap {l c : Int} (h : c < l) : ¬ LenCap [l, c] := by
  rintro ⟨l', c', e, _, h'⟩
  cases e; omega

theorem early_share_returns_whole {x : Obj} {a : List Int} {m : Method} (hm : m ∈ lateFix.methods) (hx : LenCap x)
    {y : Obj} (h : m.run x a = .ret y) : LenCap y := by
  simp only [lateFix, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · simp [earlyShare] at h
  · simp only [testLen] at h
    split at h
    · cases h; exact hx
    · cases h

theorem broken_when_shared_early : ∃ (T : TypeDecl) (Inv : Obj → Prop) (s : Store) (o : Nat) (x : Obj),
    (∀ a x, T.make a = some x → Inv x) ∧
    (∀ m ∈ T.methods, ∀ x a, Inv x → ∀ y, m.run x a = .ret y → Inv y) ∧
    Client T (fun _ => False) (fun _ => none) (.trap s) ∧ s o = some x ∧ ¬ Inv x :=
  ⟨lateFix, LenCap, _, 0, [2, 1], lenCap_unit, fun _ hm _ _ hx _ h => early_share_returns_whole hm hx h,
    .make (o := 0) (x := [0, 1]) (a := []) (fun g => g) rfl rfl
      (.callTrap (o := 0) (x := [0, 1]) (m := earlyShare) (a := []) (fun g => g) rfl (by simp [lateFix])
        (.sharedTrap (.callTrap (o := 0) (x := [2, 1]) (m := testLen) (a := []) (fun g => g) rfl (by simp [lateFix])
          .trap))),
    rfl, not_lenCap (by decide)⟩

theorem swapped_out_while_broken : ∃ (T : TypeDecl) (Inv : Obj → Prop) (s : Store) (o : Nat) (x : Obj),
    (∀ a x, T.make a = some x → Inv x) ∧
    (∀ m ∈ T.methods, ∀ x a, Inv x → ∀ y, m.run x a = .ret y → Inv y) ∧
    (∀ m ∈ T.methods, ∀ x a, Inv x → ∀ y r k, m.run x a = .out y r k → ∀ z z', k z = .ret z' → Inv z') ∧
    Client T (fun _ => False) (fun _ => none) (.go s) ∧ s o = some x ∧ ¬ Inv x := by
  refine ⟨lateFix, LenCap, _, 1, [2, 1], lenCap_unit,
    fun _ hm _ _ hx _ h => early_share_returns_whole hm hx h, ?_,
    .make (o := 0) (x := [0, 1]) (a := []) (fun g => g) rfl rfl
      (.make (o := 1) (x := [0, 1]) (a := []) (fun g => g) rfl rfl
        (.call (o := 0) (x := [0, 1]) (m := earlyShare) (a := []) (fun g => g) rfl (by simp [lateFix])
          (.shared (y := [0, 1]) (.swap (o₁ := 0) (o₂ := 1) (fun g => g) (fun g => g) .done) rfl .ret)
          (.over .done))),
    rfl, not_lenCap (by decide)⟩
  intro m hm x a hx y r k h z z' hz
  simp only [lateFix, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · simp only [earlyShare] at h
    cases h; cases hz
    obtain ⟨l, c, rfl, h1, h2⟩ := hx
    exact ⟨0, c, rfl, by decide, by omega⟩
  · simp only [testLen] at h
    split at h <;> cases h

def lenMut : Method := { run := fun x _ => .ret x, lends := [0] }

def openLen : TypeDecl := { make := unit, methods := [lenMut] }

theorem broken_by_lent_field : ∃ (T : TypeDecl) (Inv : Obj → Prop) (s : Store) (o : Nat) (x : Obj),
    (∀ a x, T.make a = some x → Inv x) ∧ (∀ m ∈ T.methods, ∀ x a, Inv x → Restores Inv (m.run x a)) ∧
    T.shown = [] ∧ Client T (fun _ => False) (fun _ => none) (.go s) ∧ s o = some x ∧ ¬ Inv x := by
  refine ⟨openLen, LenCap, _, 0, [2, 1], lenCap_unit, ?_, rfl,
    .make (o := 0) (x := [0, 1]) (a := []) (fun g => g) rfl rfl
      (.call (o := 0) (x := [0, 1]) (m := lenMut) (a := []) (fun g => g) rfl (by simp [openLen]) .ret
        (.write (x := [0, 1]) (f := 0) (v := 2) rfl (by simp [lenMut]) (.over .done))),
    rfl, not_lenCap (by decide)⟩
  intro m hm x a hx
  simp only [openLen, List.mem_singleton] at hm
  subst hm
  exact .ret hx

theorem lateFix_shows_broken : Sees lateFix (fun _ => False) (fun _ => none) [2, 1] :=
  .later (.make (o := 0) (x := [0, 1]) (a := []) (fun g => g) rfl rfl .done)
    (.inside (o := 0) (x := [0, 1]) (m := earlyShare) (a := []) (fun g => g) rfl (by simp [lateFix])
      (.shared (.here (o := 0) (fun g => g) rfl)))

theorem broken_by_shown_field : ∃ (T : TypeDecl) (Inv : Obj → Prop) (s : Store) (o : Nat) (x : Obj),
    (∀ a x, T.make a = some x → Inv x) ∧ T.methods = [] ∧
    Client T (fun _ => False) (fun _ => none) (.go s) ∧ s o = some x ∧ ¬ Inv x :=
  ⟨{ make := unit, methods := [], shown := [0] }, LenCap, _, 0, [2, 1], lenCap_unit, rfl,
    .make (o := 0) (x := [0, 1]) (a := []) (fun g => g) rfl rfl
      (.poke (o := 0) (x := [0, 1]) (f := 0) (v := 2) (fun g => g) rfl (by simp) .done),
    rfl, not_lenCap (by decide)⟩

def halfPush : Method := { run := fun x _ => .trap [x.getD 1 0 + 1, x.getD 1 0] }

def trapping : TypeDecl := { make := unit, methods := [halfPush] }

theorem trapping_kept : Kept trapping LenCap where
  make := lenCap_unit
  methods := by
    intro m hm x a _
    simp only [trapping, List.mem_singleton] at hm
    subst hm
    exact .trap
  lends := by
    intro m hm f hf
    simp only [trapping, List.mem_singleton] at hm
    subst hm
    cases hf
  shown := by intro f hf; cases hf

theorem broken_after_trap : ∃ (T : TypeDecl) (Inv : Obj → Prop) (s : Store) (o : Nat) (x : Obj),
    Kept T Inv ∧ Client T (fun _ => False) (fun _ => none) (.trap s) ∧ s o = some x ∧ ¬ Inv x :=
  ⟨trapping, LenCap, _, 0, [2, 1], trapping_kept,
    .make (o := 0) (x := [0, 1]) (a := []) (fun g => g) rfl rfl
      (.callTrap (o := 0) (x := [0, 1]) (m := halfPush) (a := []) (fun g => g) rfl (by simp [trapping]) .trap),
    rfl, not_lenCap (by decide)⟩

end Invariants

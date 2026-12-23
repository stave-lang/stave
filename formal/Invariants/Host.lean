import Invariants.Rows

open Checked (upd)

namespace Invariants

abbrev Nobody : Nat → Prop := fun _ => False

inductive Host (T : TypeDecl) : Bool → Store → Bool → Store → Prop
  | idle {bad s} : Host T bad s bad s
  | returned {s s' bad s''} : Client T Nobody s (.go s') → Host T false s' bad s'' → Host T false s bad s''
  | trapped {s s' bad s''} : Client T Nobody s (.trap s') → Host T true s' bad s'' → Host T false s bad s''
  | refused {s bad s'} : Host T true s bad s' → Host T true s bad s'

theorem flag_stays {T : TypeDecl} {s s' : Store} {bad bad' : Bool} (h : Host T bad s bad' s') :
    bad = true → bad' = true ∧ s' = s := by
  induction h with
  | idle => exact fun h => ⟨h, rfl⟩
  | returned => intro h; cases h
  | trapped => intro h; cases h
  | refused _ ih => exact fun _ => ih rfl

theorem host_keeps {T : TypeDecl} {Inv : Obj → Prop} (hk : Kept T Inv) {bad bad' : Bool} {s s' : Store}
    (h : Host T bad s bad' s') : bad' = false → AllKeep Inv Nobody s → AllKeep Inv Nobody s' := by
  induction h with
  | idle => exact fun _ hs => hs
  | returned h1 _ ih => exact fun hb hs => ih hb (client_keeps hk h1 hs).1
  | trapped _ h2 _ => intro hb; rw [(flag_stays h2 rfl).1] at hb; cases hb
  | refused _ ih => exact ih

theorem export_sees_invariant {T : TypeDecl} {Inv : Obj → Prop} (hk : Kept T Inv) {s : Store} {o : Nat} {x : Obj}
    (h : Host T false (fun _ => none) false s) (hx : s o = some x) : Inv x :=
  host_keeps hk h rfl (fun _ _ _ hy => by cases hy) o x (fun g => g) hx

inductive Unflagged (T : TypeDecl) : Store → Store → Prop
  | idle {s} : Unflagged T s s
  | returned {s s' s''} : Client T Nobody s (.go s') → Unflagged T s' s'' → Unflagged T s s''
  | trapped {s s' s''} : Client T Nobody s (.trap s') → Unflagged T s' s'' → Unflagged T s s''

theorem export_sees_broken_without_flag : ∃ (T : TypeDecl) (Inv : Obj → Prop) (s : Store) (o : Nat) (x : Obj),
    Kept T Inv ∧ Unflagged T (fun _ => none) s ∧ s o = some x ∧ ¬ Inv x := by
  obtain ⟨T, Inv, s, o, x, hk, h, hx, hn⟩ := broken_after_trap
  exact ⟨T, Inv, s, o, x, hk, .trapped h .idle, hx, hn⟩

def askHost : Method := { run := fun x _ => .out x true (fun y => .ret y) }

def withHost : TypeDecl := { make := unit, methods := [halfPush, askHost] }

theorem withHost_kept : Kept withHost LenCap where
  make := lenCap_unit
  methods := by
    intro m hm x a hx
    simp only [withHost, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact .trap
    · exact .shared hx (fun y hy => .ret hy)
  lends := by
    intro m hm f hf
    simp only [withHost, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> cases hf
  shown := by intro f hf; cases hf

theorem caught_trap_breaks_caller : ∃ (T : TypeDecl) (Inv : Obj → Prop) (m : Method) (s s' : Store) (o : Nat)
    (x y : Obj) (a : List Int) (k : Obj → Body),
    Kept T Inv ∧ m ∈ T.methods ∧ s o = some x ∧ Inv x ∧ m.run x a = .out x true k ∧
    Client T Nobody (upd s o (some x)) (.trap s') ∧ s' o = some y ∧ k y = .ret y ∧ ¬ Inv y :=
  ⟨withHost, LenCap, askHost, fun i => if i = 0 then some [0, 1] else none, _, 0, [0, 1], [2, 1], [],
    fun y => .ret y, withHost_kept, by simp [withHost], rfl, lenCap_unit [] _ rfl, rfl,
    .callTrap (o := 0) (x := [0, 1]) (m := halfPush) (a := []) (fun g => g) rfl (by simp [withHost]) .trap,
    rfl, rfl, not_lenCap (by decide)⟩

mutual

inductive Exports (T : TypeDecl) : (Nat → Prop) → Bool → Store → Bool → Store → Prop
  | done {held bad s} : Exports T held bad s bad s
  | refused {held s bad s'} : Exports T held true s bad s' → Exports T held true s bad s'
  | make {held s o a x bad s'} : ¬ held o → T.make a = some x → s o = none →
      Exports T held false (upd s o (some x)) bad s' → Exports T held false s bad s'
  | drop {held s o bad s'} : ¬ held o → Exports T held false (upd s o none) bad s' → Exports T held false s bad s'
  | call {held s o x m a mid s₁ bad s'} : ¬ held o → s o = some x → m ∈ T.methods →
      Serves T held o (m.run x a) s mid s₁ → Exports T held mid s₁ bad s' → Exports T held false s bad s'

inductive Serves (T : TypeDecl) : (Nat → Prop) → Nat → Body → Store → Bool → Store → Prop
  | ret {held o x s} : Serves T held o (.ret x) s false (upd s o (some x))
  | trap {held o x s} : Serves T held o (.trap x) s true (upd s o (some x))
  | hidden {held o x k s s₁ bad s'} : Exports T (fun i => held i ∨ i = o) false (upd s o (some x)) false s₁ →
      Serves T held o (k x) s₁ bad s' → Serves T held o (.out x false k) s bad s'
  | shared {held o x k s s₁ y bad s'} : Exports T held false (upd s o (some x)) false s₁ → s₁ o = some y →
      Serves T held o (k y) s₁ bad s' → Serves T held o (.out x true k) s bad s'
  | stopped {held held' o x r k s s₁} : Exports T held' false (upd s o (some x)) true s₁ →
      Serves T held o (.out x r k) s true s₁

end

def Whole (Inv : Obj → Prop) (held : Nat → Prop) (s : Store) (bad : Bool) (s' : Store) : Prop :=
  bad = false → AllKeep Inv held s' ∧ ∀ o, held o → s' o = s o

theorem Whole.after {Inv : Obj → Prop} {held : Nat → Prop} {s s₁ s' : Store} {bad : Bool}
    (h : Whole Inv held s₁ bad s') (hs : ∀ o, held o → s₁ o = s o) : Whole Inv held s bad s' :=
  fun hb => ⟨(h hb).1, fun o ho => ((h hb).2 o ho).trans (hs o ho)⟩

theorem exports_whole {T : TypeDecl} {Inv : Obj → Prop} (hk : Kept T Inv) {held : Nat → Prop} {bad bad' : Bool}
    {s s' : Store} (h : Exports T held bad s bad' s') :
    (bad = true → bad' = true) ∧ (bad = false → AllKeep Inv held s → Whole Inv held s bad' s') := by
  refine Exports.rec
    (motive_1 := fun held bad s bad' s' _ =>
      (bad = true → bad' = true) ∧ (bad = false → AllKeep Inv held s → Whole Inv held s bad' s'))
    (motive_2 := fun held o b s bad' s' _ => Restores Inv b → ¬ held o →
      AllKeep Inv (fun i => held i ∨ i = o) s → Whole Inv held s bad' s')
    ?done ?refused ?make ?drop ?call ?ret ?trap ?hidden ?shared ?stopped h
  case done => exact ⟨fun h => h, fun _ hs _ => ⟨hs, fun _ _ => rfl⟩⟩
  case refused => intro held s bad s' _ ih; exact ⟨ih.1, fun h => by cases h⟩
  case make =>
    intro held s o a x bad s' ho hm _ _ ih
    refine ⟨fun h => (by cases h), fun _ hs => ?_⟩
    exact (ih.2 rfl ((hs.wide (fun _ => .inl)).put (fun y hy => by cases hy; exact hk.make a x hm))).after
      (fun i hi => upd_there (fun g => ho (g ▸ hi)))
  case drop =>
    intro held s o bad s' ho _ ih
    refine ⟨fun h => (by cases h), fun _ hs => ?_⟩
    exact (ih.2 rfl ((hs.wide (fun _ => .inl)).put (fun y hy => by cases hy))).after
      (fun i hi => upd_there (fun g => ho (g ▸ hi)))
  case call =>
    intro held s o x m a mid s₁ bad s' ho hx hm _ _ ih₁ ih₂
    refine ⟨fun h => (by cases h), fun _ hs => ?_⟩
    have h1 := ih₁ (hk.methods m hm x a (hs o x ho hx)) ho (hs.wide (fun _ => .inl))
    cases mid with
    | true => intro hb; rw [ih₂.1 rfl] at hb; cases hb
    | false => exact (ih₂.2 rfl (h1 rfl).1).after (h1 rfl).2
  case ret =>
    intro held o x s hr ho hs _
    cases hr with
    | ret hx => exact ⟨hs.put (fun y hy => by cases hy; exact hx), fun i hi => upd_there (fun g => ho (g ▸ hi))⟩
  case trap => intro held o x s _ _ _ hb; cases hb
  case hidden =>
    intro held o x k s s₁ bad s' _ _ ih₁ ih₂ hr ho hs
    cases hr with
    | hidden hr =>
      have h1 := ih₁.2 rfl hs.other rfl
      exact (ih₂ hr ho h1.1).after (fun i hi => (h1.2 i (.inl hi)).trans (upd_there (fun g => ho (g ▸ hi))))
  case shared =>
    intro held o x k s s₁ y bad s' _ hy _ ih₁ ih₂ hr ho hs
    cases hr with
    | shared hx hr =>
      have h1 := ih₁.2 rfl (hs.put (fun z hz => by cases hz; exact hx)) rfl
      exact (ih₂ (hr y (h1.1 o y ho hy)) ho (h1.1.wide (fun _ => .inl))).after
        (fun i hi => (h1.2 i hi).trans (upd_there (fun g => ho (g ▸ hi))))
  case stopped => intro held held' o x r k s s₁ _ _ _ _ _ hb; cases hb

theorem flagged_host_keeps {T : TypeDecl} {Inv : Obj → Prop} (hk : Kept T Inv) {s : Store} {o : Nat} {x : Obj}
    (h : Exports T Nobody false (fun _ => none) false s) (hx : s o = some x) : Inv x :=
  (((exports_whole hk h).2 rfl (fun _ _ _ hy => by cases hy)) rfl).1 o x (fun g => g) hx

theorem flagged_host_runs : ∃ s, Exports withHost Nobody false (fun _ => none) true s ∧ ∃ x, s 0 = some x ∧ ¬ LenCap x :=
  ⟨_, .make (o := 0) (x := [0, 1]) (a := []) (fun g => g) rfl rfl
      (.call (o := 0) (x := [0, 1]) (m := askHost) (a := []) (fun g => g) rfl (by simp [withHost])
        (.stopped (held' := Nobody)
          (.call (o := 0) (x := [0, 1]) (m := halfPush) (a := []) (fun g => g) rfl (by simp [withHost]) .trap .done))
        (.refused .done)),
    [2, 1], rfl, not_lenCap (by decide)⟩

end Invariants

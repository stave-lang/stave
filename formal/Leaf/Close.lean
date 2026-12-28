import Leaf.Call

set_option autoImplicit false

namespace Leaf

open Ir (World Module Frame Dest Mem Val FnId Fixed Choice Event)

structure Contract where
  State : Type
  next : State → State → Prop
  talk : State → Event → State → Prop
  room : State → Nat
  size : FnId → Nat
  own : FnId → Nat
  enter : FnId → List Val → Mem → State → Prop
  leave : FnId → List Val → Mem → State → Option Val → Mem → State → Prop
  trap : Ir.TrapKind → Option Nat → Mem → State → Prop
  fault : State → Prop
  halt : Ir.Ask → List Val → Mem → State → Prop

inductive Goes (C : Contract) : C.State → List Event → C.State → Prop
  | here (a : C.State) : Goes C a [] a
  | more {a b c : C.State} {tr : List Event} : C.next a b → Goes C b tr c → Goes C a tr c
  | talk {a b c : C.State} {e : Event} {tr : List Event} : C.talk a e b → Goes C b tr c → Goes C a (e :: tr) c

abbrev Reach (C : Contract) (a b : C.State) : Prop := Goes C a [] b

def Moves (C : Contract) (a : C.State) (tr : List Event) (c : C.State) : Prop :=
  (∃ b, C.next a b ∧ Goes C b tr c) ∨ ∃ b e t, C.talk a e b ∧ Goes C b t c ∧ tr = e :: t

def Endless (C : Contract) (a : C.State) : Prop := ∃ f : Nat → C.State, f 0 = a ∧ ∀ i, C.next (f i) (f (i + 1))

def Together (C : Contract) (W : World) (M : Module) (s : Ir.State) (a : C.State) : Prop :=
  ∃ (f : Nat → Ir.State) (g : Nat → C.State) (t : Nat → List Event), f 0 = s ∧ g 0 = a ∧
    ∀ i, Passes W M (f i) (t i) (f (i + 1)) ∧ Moves C (g i) (t i) (g (i + 1))

def Contract.load (C : Contract) (fs : List FnId) : Nat := (fs.map C.size).sum

def Deep (C : Contract) (W : World) (M : Module) (s0 : Ir.State) (tr : List Event) (room : Nat) : Prop :=
  ∃ s g as d below, Ir.Runs W M s0 tr s ∧ AtCall W.toFixed M s g as d below ∧
    room < C.load (s.frames.map (·.fn)) + C.own g

def Unanswered (W : World) (M : Module) (s : Ir.State) (tr : List Event) (o : Ir.Ask) (as : List Val) (m : Mem) : Prop :=
  Ir.Asks W M s tr o as m ∧ ∀ r seen m', ¬ W.outside o as m r seen m'

inductive Done (C : Contract) (W : World) (M : Module) (f : FnId) (args : List Val) (m0 : Mem) (a0 : C.State)
    (s : Ir.State) (a : C.State) : Prop
  | wrong {tr : List Event} (w : Ir.Wrong) (b : C.State) : Ir.Ends W M s tr (.wrong w) → Goes C a tr b →
      Done C W M f args m0 a0 s a
  | ret {tr : List Event} (v : Option Val) (m : Mem) (b : C.State) : Ir.Ends W M s tr (.ret v m) → Goes C a tr b →
      C.leave f args m0 a0 v m b → Done C W M f args m0 a0 s a
  | trap {tr : List Event} (k : Ir.TrapKind) (st : Option Nat) (m : Mem) (b : C.State) :
      Ir.Ends W M s tr (.trap k st m) → Goes C a tr b → C.trap k st m b →
      (k = .stackOverflow → st ≠ none) → Done C W M f args m0 a0 s a
  | deep {tr : List Event} (b : C.State) : Deep C W M s tr (C.room a0) → Goes C a tr b → C.fault b →
      Done C W M f args m0 a0 s a
  | tight (b : C.State) : C.room a0 < C.own f → Reach C a0 b → C.fault b → Done C W M f args m0 a0 s a
  | halt {tr : List Event} (o : Ir.Ask) (as : List Val) (m : Mem) (b : C.State) : Unanswered W M s tr o as m → Goes C a tr b →
      C.halt o as m b → Done C W M f args m0 a0 s a
  | forever : Together C W M s a → Done C W M f args m0 a0 s a

def MeetsAt (C : Contract) (W : World) (M : Module) (f : FnId) (n : Nat) : Prop :=
  ∀ (args : List Val) (m0 : Mem) (a0 : C.State), C.enter f args m0 a0 → C.room a0 = n →
    ∃ c s0, Ir.start M c f args m0 = some s0 ∧ Done C W M f args m0 a0 s0 a0

def Meets (C : Contract) (W : World) (M : Module) (f : FnId) : Prop := ∀ n, MeetsAt C W M f n

def FnGoal (C : Contract) (W : World) (M : Module) (calls : FnId → List FnId) (f : FnId) : Prop :=
  ∀ n, (∀ g ∈ calls f, ∀ k < n, MeetsAt C W M g k) → MeetsAt C W M f n

theorem close {C : Contract} {W : World} {M : Module} {calls : FnId → List FnId} {fs : List FnId}
    (each : ∀ f ∈ fs, FnGoal C W M calls f) (closed : ∀ f ∈ fs, ∀ g ∈ calls f, g ∈ fs) :
    ∀ f ∈ fs, Meets C W M f := by
  have h : ∀ n, ∀ f ∈ fs, MeetsAt C W M f n := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih => exact fun f hf => each f hf n fun g hg k hk => ih k hk g (closed f hf g hg)
  exact fun f hf n => h n f hf

theorem FnGoal.of_meets {C : Contract} {W : World} {M : Module} {calls : FnId → List FnId} {f : FnId}
    (h : Meets C W M f) : FnGoal C W M calls f := fun n _ => h n

theorem close_given {C : Contract} {W : World} {M : Module} {calls : FnId → List FnId} {fs given : List FnId}
    (hg : ∀ f ∈ given, Meets C W M f) (each : ∀ f ∈ fs, FnGoal C W M calls f)
    (closed : ∀ f ∈ fs, ∀ g ∈ calls f, g ∈ fs ∨ g ∈ given) : ∀ f ∈ fs, Meets C W M f := by
  have h : ∀ n, ∀ f ∈ fs, MeetsAt C W M f n := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      exact fun f hf => each f hf n fun g hc k hk => (closed f hf g hc).elim (ih k hk g) fun h => hg g h k
  exact fun f hf n => h n f hf

structure Called (C : Contract) (W : World) (M : Module) (f : FnId) (a0 : C.State)
    (R : Ir.State → C.State → Prop) (fr : Frame) (m : Mem) (g : FnId) (as : List Val) (d : Dest) (b : C.State) :
    Prop where
  enter : C.enter g as m b
  less : C.room b < C.room a0
  size : C.room a0 ≤ C.room b + C.size f
  back : ∀ c s0 tr v m' b', Ir.start M c g as m = some s0 → Ir.Ends W M s0 tr (.ret v m') → C.leave g as m b v m' b' →
    R ⟨[{ fr with env := Ir.give fr.env d v }], m'⟩ b'

inductive Turn (C : Contract) (W : World) (M : Module) (calls : FnId → List FnId) (f : FnId) (args : List Val)
    (m0 : Mem) (a0 : C.State) (R : Ir.State → C.State → Prop) (s : Ir.State) (a : C.State) : Prop
  | wrong {tr : List Event} (w : Ir.Wrong) (b : C.State) : Ir.Ends W M s tr (.wrong w) → Goes C a tr b →
      Turn C W M calls f args m0 a0 R s a
  | go {tr : List Event} (s' : Ir.State) (b : C.State) : Passes W M s tr s' → Moves C a tr b → R s' b →
      Turn C W M calls f args m0 a0 R s a
  | ret {tr : List Event} (v : Option Val) (m : Mem) (b : C.State) : Ir.Ends W M s tr (.ret v m) → Goes C a tr b →
      C.leave f args m0 a0 v m b → Turn C W M calls f args m0 a0 R s a
  | trap {tr : List Event} (k : Ir.TrapKind) (st : Option Nat) (m : Mem) (b : C.State) :
      Ir.Ends W M s tr (.trap k st m) → Goes C a tr b → C.trap k st m b →
      (k = .stackOverflow → st ≠ none) → Turn C W M calls f args m0 a0 R s a
  | tight (b : C.State) : C.room a0 < C.own f → Reach C a0 b → C.fault b → Turn C W M calls f args m0 a0 R s a
  | halt {tr : List Event} (o : Ir.Ask) (as : List Val) (m : Mem) (b : C.State) : Unanswered W M s tr o as m → Goes C a tr b →
      C.halt o as m b → Turn C W M calls f args m0 a0 R s a
  | full {tr : List Event} (t : Ir.State) (g : FnId) (as : List Val) (d : Dest) (fr : Frame) (b : C.State) :
      Ir.Runs W M s tr t → AtCall W.toFixed M t g as d [fr] → fr.fn = f → C.room a0 < C.size f + C.own g →
      Goes C a tr b → C.fault b → Turn C W M calls f args m0 a0 R s a
  | call {tr : List Event} (t : Ir.State) (g : FnId) (as : List Val) (d : Dest) (fr : Frame) (b : C.State) :
      Ir.Runs W M s tr t → AtCall W.toFixed M t g as d [fr] → fr.fn = f → g ∈ calls f → Moves C a tr b →
      Called C W M f a0 R fr t.mem g as d b → Turn C W M calls f args m0 a0 R s a

structure FnSim (C : Contract) (W : World) (M : Module) (calls : FnId → List FnId) (f : FnId) (args : List Val)
    (m0 : Mem) (a0 : C.State) (R : Ir.State → C.State → Prop) : Prop where
  start : ∃ c s0, Ir.start M c f args m0 = some s0 ∧ R s0 a0
  turn : ∀ s a, R s a → Turn C W M calls f args m0 a0 R s a

section Run

variable {C : Contract} {W : World} {M : Module}

theorem Goes.trans {a b c : C.State} {x y : List Event} (h : Goes C a x b) (k : Goes C b y c) : Goes C a (x ++ y) c := by
  induction h with
  | here => exact k
  | more h1 _ ih => exact .more h1 (ih k)
  | talk h1 _ ih => exact .talk h1 (ih k)

theorem Goes.quiet (hq : ∀ a e b, ¬ C.talk a e b) {a b : C.State} {tr : List Event} (h : Goes C a tr b) : tr = [] := by
  induction h with
  | here => rfl
  | more _ _ ih => exact ih
  | talk h1 _ _ => exact absurd h1 (hq _ _ _)

structure Contract.Sole (C : Contract) : Prop where
  next : ∀ {a b c}, C.next a b → C.next a c → b = c
  talk : ∀ {a d b e c}, C.talk a d b → C.talk a e c → d = e ∧ b = c
  apart : ∀ {a b e c}, C.next a b → ¬ C.talk a e c

theorem Goes.sole (hs : C.Sole) {a b c : C.State} {x y : List Event} (h : Goes C a x b) (k : Goes C a y c) :
    (∃ z, Goes C b z c ∧ y = x ++ z) ∨ ∃ z, Goes C c z b ∧ x = y ++ z := by
  induction h generalizing y with
  | here => exact .inl ⟨y, k, rfl⟩
  | more h1 h2 ih =>
    cases k with
    | here => exact .inr ⟨_, .more h1 h2, rfl⟩
    | more k1 k2 => cases hs.next h1 k1; exact ih k2
    | talk k1 _ => exact absurd k1 (hs.apart h1)
  | talk h1 h2 ih =>
    cases k with
    | here => exact .inr ⟨_, .talk h1 h2, rfl⟩
    | more k1 _ => exact absurd h1 (hs.apart k1)
    | talk k1 k2 =>
      obtain ⟨rfl, rfl⟩ := hs.talk h1 k1
      rcases ih k2 with ⟨z, h3, rfl⟩ | ⟨z, h3, rfl⟩
      · exact .inl ⟨z, h3, rfl⟩
      · exact .inr ⟨z, h3, rfl⟩

theorem Reach.trans {a b c : C.State} (h : Reach C a b) (k : Reach C b c) : Reach C a c := Goes.trans h k

theorem Moves.goes {a b : C.State} {tr : List Event} (h : Moves C a tr b) : Goes C a tr b := by
  rcases h with ⟨x, h1, h2⟩ | ⟨x, e, t, h1, h2, rfl⟩
  · exact .more h1 h2
  · exact .talk h1 h2

theorem Moves.reach {a b : C.State} (h : Moves C a [] b) : Reach C a b := h.goes

theorem Moves.pre {a b c : C.State} {x y : List Event} (h : Goes C a x b) (k : Moves C b y c) : Moves C a (x ++ y) c := by
  cases h with
  | here => exact k
  | more h1 h2 => exact .inl ⟨_, h1, h2.trans k.goes⟩
  | talk h1 h2 => exact .inr ⟨_, _, _, h1, h2.trans k.goes, rfl⟩

theorem Moves.of_goes {a b c : C.State} {tr : List Event} (h : Goes C a tr b) (k : C.next b c) : Moves C a tr c := by
  have h1 := Moves.pre (y := []) h (.inl ⟨c, k, .here _⟩)
  rwa [List.append_nil] at h1

theorem Moves.trans {a b c : C.State} {x y : List Event} (h : Moves C a x b) (k : Goes C b y c) : Moves C a (x ++ y) c := by
  rcases h with ⟨z, h1, h2⟩ | ⟨z, e, t, h1, h2, rfl⟩
  · exact .inl ⟨z, h1, h2.trans k⟩
  · exact .inr ⟨z, e, _, h1, h2.trans k, rfl⟩

theorem together_of {P : Ir.State → C.State → Prop}
    (h : ∀ s a, P s a → ∃ s' b tr, Passes W M s tr s' ∧ Moves C a tr b ∧ P s' b) {s : Ir.State} {a : C.State} (hp : P s a) :
    Together C W M s a := by
  let g : Nat → { x : Ir.State × C.State // P x.1 x.2 } := fun n => Nat.rec ⟨(s, a), hp⟩
    (fun _ x => ⟨((h x.1.1 x.1.2 x.2).choose, (h x.1.1 x.1.2 x.2).choose_spec.choose),
      (h x.1.1 x.1.2 x.2).choose_spec.choose_spec.choose_spec.2.2⟩) n
  exact ⟨fun n => (g n).1.1, fun n => (g n).1.2, fun n => (h (g n).1.1 (g n).1.2 (g n).2).choose_spec.choose_spec.choose, rfl, rfl,
    fun n => ⟨(h (g n).1.1 (g n).1.2 (g n).2).choose_spec.choose_spec.choose_spec.1,
      (h (g n).1.1 (g n).1.2 (g n).2).choose_spec.choose_spec.choose_spec.2.1⟩⟩

theorem Together.of_silent {s : Ir.State} {a : C.State} (h : Ir.Forever W M s) (k : Endless C a) : Together C W M s a := by
  obtain ⟨f, h0, hf⟩ := h
  obtain ⟨g, k0, hg⟩ := k
  exact ⟨f, g, fun _ => [], h0, k0, fun i => ⟨⟨_, [], [], hf i, .here _, rfl⟩, .inl ⟨_, hg i, .here _⟩⟩⟩

theorem Together.pre {s t : Ir.State} {a b : C.State} {tr : List Event} (h : Ir.Runs W M s tr t) (k : Goes C a tr b)
    (T : Together C W M t b) : Together C W M s a := by
  obtain ⟨f, g, u, rfl, rfl, H⟩ := T
  refine ⟨fun i => match i with | 0 => s | i + 1 => f (i + 1), fun i => match i with | 0 => a | i + 1 => g (i + 1),
    fun i => match i with | 0 => tr ++ u 0 | i + 1 => u (i + 1), rfl, rfl, fun i => ?_⟩
  cases i with
  | zero => exact ⟨.pre h (H 0).1, .pre k (H 0).2⟩
  | succ i => exact H (i + 1)

theorem Together.under {s : Ir.State} {a : C.State} {d : Dest} {rest : List Frame} (h : Together C W M s a) :
    Together C W M (lift d rest s) a := by
  obtain ⟨f, g, u, rfl, rfl, H⟩ := h
  exact ⟨fun i => lift d rest (f i), g, u, rfl, rfl, fun i => ⟨passes_under (H i).1, (H i).2⟩⟩

theorem Deep.pre {s t : Ir.State} {x y : List Event} {n : Nat} (h : Ir.Runs W M s x t) (k : Deep C W M t y n) :
    Deep C W M s (x ++ y) n := by
  obtain ⟨u, g, as, d, below, h1, h2⟩ := k
  exact ⟨u, g, as, d, below, h.append h1, h2⟩

theorem Deep.ends {s : Ir.State} {tr : List Event} {n : Nat} (h : Deep C W M s tr n) :
    ∃ m, Ir.Ends W M s tr (.trap .stackOverflow none m) := by
  obtain ⟨x, g, as, d, below, h1, h2, _⟩ := h
  have h3 := h2.ends.pre h1
  rw [List.append_nil] at h3
  exact ⟨x.mem, h3⟩

theorem load_append (xs ys : List FnId) : C.load (xs ++ ys) = C.load xs + C.load ys := by
  simp [Contract.load]

theorem Deep.under {s : Ir.State} {tr : List Event} {n k : Nat} {d : Dest} {rest : List Frame} (hs : s.frames ≠ [])
    (h : Deep C W M s tr n) (hk : k ≤ n + C.load (rest.map (·.fn))) : Deep C W M (lift d rest s) tr k := by
  obtain ⟨x, g, as, e, below, h1, h2, h3⟩ := h
  refine ⟨_, g, as, e, _, (runs_under h1 hs).1, h2.lift d rest, ?_⟩
  show k < C.load ((Leaf.under d rest x.frames).map (·.fn)) + C.own g
  rw [under_fns, load_append]
  omega

theorem Unanswered.pre {s t : Ir.State} {x y : List Event} {o : Ir.Ask} {as : List Val} {m : Mem} (h : Ir.Runs W M s x t)
    (k : Unanswered W M t y o as m) : Unanswered W M s (x ++ y) o as m := by
  obtain ⟨⟨u, c, q, h1, h2, h3⟩, h4⟩ := k
  exact ⟨⟨u, c, q, h.append h1, h2, h3⟩, h4⟩

theorem Done.pre {f : FnId} {args : List Val} {m0 : Mem} {a0 : C.State} {s t : Ir.State} {a b : C.State} {tr : List Event}
    (h : Ir.Runs W M s tr t) (k : Goes C a tr b) (D : Done C W M f args m0 a0 t b) : Done C W M f args m0 a0 s a := by
  cases D with
  | wrong w x h1 h2 => exact .wrong w x (h1.pre h) (k.trans h2)
  | ret v m x h1 h2 h3 => exact .ret v m x (h1.pre h) (k.trans h2) h3
  | trap q st m x h1 h2 h3 h4 => exact .trap q st m x (h1.pre h) (k.trans h2) h3 h4
  | deep x h1 h2 h3 => exact .deep x (h1.pre h) (k.trans h2) h3
  | tight x h1 h2 h3 => exact .tight x h1 h2 h3
  | halt o as m x h1 h2 h3 => exact .halt o as m x (h1.pre h) (k.trans h2) h3
  | forever h1 => exact .forever (h1.pre h k)

theorem turn_next {calls : FnId → List FnId} {f : FnId} {args : List Val} {m0 : Mem} {a0 : C.State}
    {R : Ir.State → C.State → Prop} (hc : ∀ g ∈ calls f, ∀ k < C.room a0, MeetsAt C W M g k) {s : Ir.State}
    {a : C.State} (T : Turn C W M calls f args m0 a0 R s a) :
    Done C W M f args m0 a0 s a ∨ ∃ s' b tr, Passes W M s tr s' ∧ Moves C a tr b ∧ R s' b := by
  cases T with
  | wrong w b h1 h2 => exact .inl (.wrong w b h1 h2)
  | go s' b h1 h2 h3 => exact .inr ⟨s', b, _, h1, h2, h3⟩
  | ret v m b h1 h2 h3 => exact .inl (.ret v m b h1 h2 h3)
  | trap k st m b h1 h2 h3 h4 => exact .inl (.trap k st m b h1 h2 h3 h4)
  | tight b h1 h2 h3 => exact .inl (.tight b h1 h2 h3)
  | halt o as m b h1 h2 h3 => exact .inl (.halt o as m b h1 h2 h3)
  | full t g as d fr b h1 h2 hf h3 h4 h5 =>
    refine .inl (.deep b ⟨t, g, as, d, [fr], h1, h2, ?_⟩ h4 h5)
    rw [← h2.fns]
    simpa [Contract.load, hf] using h3
  | @call tr t g as d fr b h1 h2 hf hg h3 K =>
    obtain ⟨c, s0, hs, D⟩ := hc g hg _ K.less as t.mem b K.enter rfl
    obtain ⟨fr0, hf0, _⟩ := start_frames hs
    have hne : s0.frames ≠ [] := by rw [hf0]; simp
    have hin : Ir.Runs W M s tr (lift d [fr] s0) := by
      have h4 := h1.append (.one (h2.enter hs))
      rwa [List.append_nil] at h4
    have hroom : C.room a0 ≤ C.room b + C.load ([fr].map (·.fn)) := by
      simpa [Contract.load, hf] using K.size
    cases D with
    | wrong w x e1 e2 => exact .inl (.wrong w x ((wrong_under e1 hne).pre hin) (h3.goes.trans e2))
    | ret v m x e1 e2 e3 =>
      exact .inr ⟨_, x, _, (ret_under e1 hne).pre hin, h3.trans e2, K.back c s0 _ v m x hs e1 e3⟩
    | trap k st m x e1 e2 e3 e4 => exact .inl (.trap k st m x ((trap_under e1 hne).pre hin) (h3.goes.trans e2) e3 e4)
    | deep x e1 e2 e3 => exact .inl (.deep x ((e1.under hne hroom).pre hin) (h3.goes.trans e2) e3)
    | tight x e1 e2 e3 =>
      refine .inl (.deep (tr := tr ++ []) x ⟨t, g, as, d, [fr], by rwa [List.append_nil], h2, ?_⟩ (h3.goes.trans e2) e3)
      rw [← h2.fns]
      have := K.size
      simp only [Contract.load, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hf]
      omega
    | halt o as m x e1 e2 e3 =>
      exact .inl (.halt o as m x (Unanswered.pre hin ⟨asks_under e1.1 hne, e1.2⟩) (h3.goes.trans e2) e3)
    | forever e1 => exact .inl (.forever (e1.under.pre hin h3.goes))

theorem sim_done {calls : FnId → List FnId} {f : FnId} {args : List Val} {m0 : Mem} {a0 : C.State}
    {R : Ir.State → C.State → Prop} (hc : ∀ g ∈ calls f, ∀ k < C.room a0, MeetsAt C W M g k)
    (turn : ∀ s a, R s a → Turn C W M calls f args m0 a0 R s a) {s : Ir.State} {a : C.State} (h : R s a) :
    Done C W M f args m0 a0 s a := by
  by_cases hd : Done C W M f args m0 a0 s a
  · exact hd
  refine .forever (together_of (P := fun s a => R s a ∧ ¬ Done C W M f args m0 a0 s a) ?_ ⟨h, hd⟩)
  rintro s a ⟨h1, h2⟩
  rcases turn_next hc (turn s a h1) with h3 | ⟨s', b, tr, h3, h4, h5⟩
  · exact absurd h3 h2
  · exact ⟨s', b, tr, h3, h4, h5, fun h6 => h2 (h6.pre h3.runs h4.goes)⟩

theorem fn_goal {calls : FnId → List FnId} {f : FnId}
    (h : ∀ args m0 a0, C.enter f args m0 a0 → ∃ R, FnSim C W M calls f args m0 a0 R) : FnGoal C W M calls f := by
  intro n hc args m0 a0 hE hn
  subst hn
  obtain ⟨R, S⟩ := h args m0 a0 hE
  obtain ⟨c, s0, h1, h2⟩ := S.start
  exact ⟨c, s0, h1, sim_done hc S.turn h2⟩

theorem close_sims {calls : FnId → List FnId} {fs : List FnId}
    (each : ∀ f ∈ fs, Meets C W M f ∨ ∀ args m0 a0, C.enter f args m0 a0 → ∃ R, FnSim C W M calls f args m0 a0 R)
    (closed : ∀ f ∈ fs, ∀ g ∈ calls f, g ∈ fs) : ∀ f ∈ fs, Meets C W M f :=
  close (fun f hf => (each f hf).elim .of_meets fn_goal) closed

theorem root {f : FnId} (h : Meets C W M f) {args : List Val} {m0 : Mem} {a0 : C.State} (hE : C.enter f args m0 a0)
    (hr : C.own f ≤ C.room a0) : ∃ c s0, Ir.start M c f args m0 = some s0 ∧
      ((∃ tr w b, Ir.Ends W M s0 tr (.wrong w) ∧ Goes C a0 tr b) ∨
        (∃ tr v m b, Ir.Ends W M s0 tr (.ret v m) ∧ Goes C a0 tr b ∧ C.leave f args m0 a0 v m b) ∨
        (∃ tr k st m b, Ir.Ends W M s0 tr (.trap k st m) ∧ Goes C a0 tr b ∧ C.trap k st m b ∧ (k = .stackOverflow → st ≠ none)) ∨
        (∃ tr m b, Deep C W M s0 tr (C.room a0) ∧ Ir.Ends W M s0 tr (.trap .stackOverflow none m) ∧ Goes C a0 tr b ∧
          C.fault b) ∨
        (∃ tr o as m b, Unanswered W M s0 tr o as m ∧ Goes C a0 tr b ∧ C.halt o as m b) ∨
        Together C W M s0 a0) := by
  obtain ⟨c, s0, h1, D⟩ := h _ args m0 a0 hE rfl
  refine ⟨c, s0, h1, ?_⟩
  cases D with
  | wrong w b e1 e2 => exact .inl ⟨_, w, b, e1, e2⟩
  | ret v m b e1 e2 e3 => exact .inr (.inl ⟨_, v, m, b, e1, e2, e3⟩)
  | trap k st m b e1 e2 e3 e4 => exact .inr (.inr (.inl ⟨_, k, st, m, b, e1, e2, e3, e4⟩))
  | deep b e1 e2 e3 =>
    obtain ⟨m, hm⟩ := e1.ends
    exact .inr (.inr (.inr (.inl ⟨_, m, b, e1, hm, e2, e3⟩)))
  | tight b e1 _ _ => omega
  | halt o as m b e1 e2 e3 => exact .inr (.inr (.inr (.inr (.inl ⟨_, o, as, m, b, e1, e2, e3⟩))))
  | forever e1 => exact .inr (.inr (.inr (.inr (.inr e1))))

end Run

end Leaf

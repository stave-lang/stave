import Ir.Walk
import Ir.Report
import IrKit.Slots
set_option autoImplicit false

namespace Ir

def Module.code (M : Module) (f : Frame) : Option (Inst ⊕ Term) :=
  (M.block? f.fn f.blk).map fun b => match b.insts[f.pos]? with | some i => .inl i | none => .inr b.term

theorem step_inst {F : Fixed} {M : Module} {c : Choice} {f : Frame} {ss : List Frame} {n : Mem} {i : Inst}
    (h : M.code f = some (.inl i)) : step F M c ⟨f :: ss, n⟩ = stepInst F M c f ss n i := by
  unfold Module.code at h
  unfold step
  dsimp only
  cases hb : M.block? f.fn f.blk with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb] at h
    simp only [Option.map_some, Option.some.injEq] at h
    split at h
    · rename_i e; cases h; simp only [e]
    · cases h

theorem step_term {F : Fixed} {M : Module} {c : Choice} {f : Frame} {ss : List Frame} {n : Mem} {e : Term}
    (h : M.code f = some (.inr e)) : step F M c ⟨f :: ss, n⟩ = stepTerm F M f ss n e := by
  unfold Module.code at h
  unfold step
  dsimp only
  cases hb : M.block? f.fn f.blk with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb] at h
    simp only [Option.map_some, Option.some.injEq] at h
    split at h
    · cases h
    · rename_i e; cases h; simp only [e]

theorem step_act {F : Fixed} {M : Module} {c : Choice} {f : Frame} {ss : List Frame} {n : Mem} {i : Inst}
    (h : M.code f = some (.inl i)) (hs : i.op ≠ .slot) : step F M c ⟨f :: ss, n⟩ =
      stepAct M c f ss n i (act F M.tab n c.fill i.op i.ty i.tys (i.args.map (opnd F M.tab f.env))) := by
  rw [step_inst h]; unfold stepInst; rw [ite_eq_right hs]

theorem enter_go {M : Module} {c : Choice} {f : FnId} {as : List Val} {d : Dest} {m m' : Mem} {fr : Frame}
    (h : enter M c f as d m = .go fr m') : ∃ b, M.block? f 0 = some b ∧ b.params.length ≤ as.length ∧
      place (slotLays M.tab.types b) c.slots m.live = some fr.slots ∧
      fr = ⟨f, 0, 0, bind b.params as ∅, fr.slots, d⟩ ∧ m' = m.open fr.slots := by
  unfold enter at h
  split at h
  · cases h
  · rename_i b hb
    split at h
    · cases h
    · rename_i hl
      split at h
      · cases h
      · rename_i rs hp
        cases h
        exact ⟨b, hb, by omega, hp, rfl, rfl⟩

theorem enter_of {M : Module} {c : Choice} {f : FnId} {as : List Val} (d : Dest) {m : Mem} {b : Block} {rs : List Region}
    (hb : M.block? f 0 = some b) (hl : b.params.length ≤ as.length)
    (hp : place (slotLays M.tab.types b) c.slots m.live = some rs) :
    enter M c f as d m = .go ⟨f, 0, 0, bind b.params as ∅, rs, d⟩ (m.open rs) := by
  unfold enter; simp only [hb, hp]; rw [ite_eq_right (by omega)]

def Module.sig (M : Module) (f : FnId) : Option (List Ty × Option Ty) := (M.head? f).map fun h => (h.params, h.ret)

def Module.takes (M : Module) (f : FnId) (n : Nat) : Prop := ∃ b, M.block? f 0 = some b ∧ b.params.length ≤ n

theorem enter_bad {M : Module} {c : Choice} {f : FnId} {as : List Val} {d : Dest} {m : Mem} :
    enter M c f as d m = .bad ↔ ¬ M.takes f as.length := by
  unfold enter Module.takes
  cases M.block? f 0 with
  | none => simp
  | some b =>
    dsimp only
    split
    · simp; omega
    · split <;> simp <;> omega

def Frame.gave (f : Frame) (d : Dest) (v : Option Val) : Frame := { f with env := give f.env d v }

def slotsOf (fs : List Frame) : List Region := fs.flatMap (·.slots)
def bottom (fs : List Frame) : Option Dest := fs.getLast?.map (·.dest)

theorem slotsOf_cons (f : Frame) (fs : List Frame) : slotsOf (f :: fs) = f.slots ++ slotsOf fs := rfl
theorem slotsOf_one (f : Frame) : slotsOf [f] = f.slots := by simp [slotsOf]

theorem bottom_push (f : Frame) {g : Frame} {fs : List Frame} : bottom (f :: g :: fs) = bottom (g :: fs) := by
  simp [bottom, List.getLast?_cons_cons]

theorem bottom_same {f f' : Frame} {fs : List Frame} (h : f'.dest = f.dest) : bottom (f' :: fs) = bottom (f :: fs) := by
  cases fs with
  | nil => simp [bottom, h]
  | cons g fs => rw [bottom_push, bottom_push]

theorem bottom_after (f : Frame) (fs : List Frame) (d : Option Vid) (v : Option Val) :
    bottom (f.after d v :: fs) = bottom (f :: fs) := bottom_same rfl

theorem bottom_gave (f : Frame) (fs : List Frame) (d : Dest) (v : Option Val) :
    bottom (f.gave d v :: fs) = bottom (f :: fs) := bottom_same rfl

structure Owns (rs : List Region) (m0 m : Mem) : Prop where
  split : ∀ x : Region, x.kind = .slot → (x ∈ m.live ↔ x ∈ rs ∨ x ∈ m0.live)
  slot : ∀ x ∈ rs, x.kind = .slot
  new : ∀ x ∈ rs, x ∉ m0.live
  once : rs.Nodup

theorem Owns.live {rs : List Region} {m0 m : Mem} (h : Owns rs m0 m) {x : Region} (hx : x ∈ rs) : x ∈ m.live :=
  (h.split x (h.slot x hx)).mpr (.inl hx)

theorem Owns.same {rs : List Region} {m0 m m' : Mem} (h : Owns rs m0 m) (k : SameSlots m m') : Owns rs m0 m' :=
  ⟨fun x hx => (k x hx).trans (h.split x hx), h.slot, h.new, h.once⟩

theorem Placeds.slot {ls : List Lay} {rs : List Region} (h : Placeds ls rs) : ∀ r ∈ rs, r.kind = .slot := by
  induction h with
  | nil => simp
  | cons hr _ ih => simp [hr.kind]; exact ih

theorem Free.nodup {rs live : List Region} (h : Free rs live) : rs.Nodup := h.own.imp Region.apart_ne

theorem Owns.start {ls : List Lay} {rs : List Region} {m : Mem} (hp : Placeds ls rs) (hf : Free rs m.live) :
    Owns rs m (m.open rs) :=
  ⟨fun x _ => by simp [Mem.open_live], hp.slot, fun _ => hf.not_live, hf.nodup⟩

theorem Owns.push {ls : List Lay} {rs qs : List Region} {m0 m : Mem} (h : Owns qs m0 m) (hp : Placeds ls rs)
    (hf : Free rs m.live) : Owns (rs ++ qs) m0 (m.open rs) where
  split x hx := by rw [Mem.open_live, List.mem_append, h.split x hx, List.mem_append, or_assoc]
  slot x hx := (List.mem_append.mp hx).elim (hp.slot x) (h.slot x)
  new x hx := (List.mem_append.mp hx).elim
    (fun k l => hf.not_live k ((h.split x (hp.slot x k)).mpr (.inr l))) (h.new x)
  once := List.nodup_append.mpr ⟨hf.nodup, h.once, fun a ha b hb e => hf.not_live ha (h.live (e ▸ hb))⟩

theorem Owns.pop {rs qs : List Region} {m0 m : Mem} (h : Owns (rs ++ qs) m0 m) : Owns qs m0 (m.close rs) where
  split x hx := by
    rw [Mem.close_live, h.split x hx, List.mem_append]
    constructor
    · rintro ⟨(a | b) | c, d⟩
      · exact absurd a d
      · exact .inl b
      · exact .inr c
    · rintro (a | a)
      · exact ⟨.inl (.inr a), fun b => (List.nodup_append.mp h.once).2.2 x b x a rfl⟩
      · exact ⟨.inr a, fun b => h.new x (List.mem_append_left qs b) a⟩
  slot x hx := h.slot x (List.mem_append_right rs hx)
  new x hx := h.new x (List.mem_append_right rs hx)
  once := (List.nodup_append.mp h.once).2.1

theorem Owns.done {rs : List Region} {m0 m : Mem} (h : Owns rs m0 m) : SameSlots m0 (m.close rs) := by
  have := Owns.pop (rs := rs) (qs := []) (by simpa using h)
  exact fun x hx => by simpa using this.split x hx

structure Duo where
  W : World
  A : Module
  B : Module
  rel : List Frame → Frame → Mem → Mem → Prop

namespace Duo

variable (K : Duo)

def Waits (d e : Dest) (f : Frame) (fs : List Frame) (g : Frame) (n m : Mem) : Prop :=
  ∀ v n' m', SameSlots n n' → SameSlots m m' → n'.Less m' → n'.Ok → m'.Ok → (f.gave d v).Fine K.A →
    (g.gave e v).Fine K.B → K.rel (f.gave d v :: fs) (g.gave e v) n' m'

inductive Under : Dest → Dest → List Frame → List Frame → Mem → Mem → Prop
  | nil {d e n m} : n.Less m → Under d e [] [] n m
  | cons {d e f fs g ss ts n m n0 m0 d'} : K.Waits d e f fs g n m → n.Less m → Owns (slotsOf (f :: fs)) n0 n →
      Owns g.slots m0 m → bottom (f :: fs) = some d' → Under d' g.dest ss ts n0 m0 →
      Under d e (f :: fs ++ ss) (g :: ts) n m

theorem Under.less {K : Duo} {d e : Dest} {ss ts : List Frame} {n m : Mem} (h : K.Under d e ss ts n m) : n.Less m := by
  cases h <;> assumption

structure Rest (fs : List Frame) (g : Frame) (n m : Mem) (ss ts : List Frame) : Prop where
  less : n.Less m
  under : ∃ n0 m0 d, bottom fs = some d ∧ Owns (slotsOf fs) n0 n ∧ Owns g.slots m0 m ∧ K.Under d g.dest ss ts n0 m0

def Cut (s t : State) : Prop :=
  ∃ fs g ss ts, s.frames = fs ++ ss ∧ t.frames = g :: ts ∧ K.Rest fs g s.mem t.mem ss ts ∧ K.rel fs g s.mem t.mem

inductive On (fs : List Frame) (g : Frame) (n m : Mem) : State → State → Prop
  | mk {ss ts : List Frame} : K.Rest fs g n m ss ts → Reached K.W K.A ⟨fs ++ ss, n⟩ → Reached K.W K.B ⟨g :: ts, m⟩ →
      On fs g n m ⟨fs ++ ss, n⟩ ⟨g :: ts, m⟩

def Goal (k : Nat) (i o : Bool) (fs : List Frame) (g : Frame) (n m : Mem) : Prop :=
  ∀ s t, K.On fs g n m s t → Walk K.W K.A K.B K.Cut k i o s t

structure Sane : Prop where
  fineA : Fine K.W K.A
  fineB : Fine K.W K.B
  tab : K.A.tab = K.B.tab

variable {K} {fs : List Frame} {f g : Frame} {n m : Mem} {s t : State} {k : Nat} {i o : Bool}

theorem On.less (h : K.On fs g n m s t) : n.Less m := by obtain ⟨h, _, _⟩ := h; exact h.less
theorem On.okIn (H : K.Sane) (h : K.On fs g n m s t) : n.Ok := by obtain ⟨_, h, _⟩ := h; exact (H.fineA.at h).1
theorem On.okOut (H : K.Sane) (h : K.On fs g n m s t) : m.Ok := by obtain ⟨_, _, h⟩ := h; exact (H.fineB.at h).1

theorem On.fineIn (H : K.Sane) (h : K.On (f :: fs) g n m s t) : f.Fine K.A := by
  obtain ⟨_, h, _⟩ := h; exact (H.fineA.at h).2 f rfl

theorem On.fineOut (H : K.Sane) (h : K.On fs g n m s t) : g.Fine K.B := by
  obtain ⟨_, _, h⟩ := h; exact (H.fineB.at h).2 g rfl

theorem On.slotsIn (h : K.On fs g n m s t) {r : Region} (hr : r ∈ slotsOf fs) : r ∈ n.live ∧ r.kind = .slot := by
  obtain ⟨⟨_, _, _, _, _, h, _⟩, _, _⟩ := h
  exact ⟨h.live hr, h.slot r hr⟩

theorem On.slotsOut (h : K.On fs g n m s t) {r : Region} (hr : r ∈ g.slots) : r ∈ m.live ∧ r.kind = .slot := by
  obtain ⟨⟨_, _, _, _, _, _, h, _⟩, _, _⟩ := h
  exact ⟨h.live hr, h.slot r hr⟩

theorem Rest.closed {ss ts : List Frame} (h : K.Rest fs g n m ss ts) {r : Region} (hr : r ∈ g.slots)
    (hn : r ∉ slotsOf fs) : r ∉ n.live := by
  obtain ⟨_, _, _, _, _, h1, h2, h3⟩ := h
  intro hl
  rcases (h1.split r (h2.slot r hr)).mp hl with h | h
  · exact hn h
  · exact h2.new r hr (h3.less.2.1 r h)

theorem On.closed (h : K.On fs g n m s t) {r : Region} (hr : r ∈ g.slots) (hn : r ∉ slotsOf fs) : r ∉ n.live := by
  obtain ⟨h, _, _⟩ := h; exact h.closed hr hn

theorem Goal.up (h : K.Goal k i o fs g n m) {k' : Nat} {i' o' : Bool} (hk : k < k') (hi : i = true → i' = true)
    (ho : o = true → o' = true) : K.Goal k' i' o' fs g n m := fun s t hs => (h s t hs).mono hi ho hk

theorem Goal.at_least (h : K.Goal k i o fs g n m) {k' : Nat} (hk : k ≤ k') : K.Goal k' i o fs g n m := by
  rcases Nat.lt_or_eq_of_le hk with hk | rfl
  · exact h.up hk id id
  · exact h

theorem walk_cut {s t : State} (h : K.Cut s t) : ∀ k, Walk K.W K.A K.B K.Cut k true true s t
  | 0 => ⟨rfl, rfl, h⟩
  | _ + 1 => .inl ⟨rfl, rfl, h⟩

theorem Goal.cut (h : K.rel fs g n m) : K.Goal k true true fs g n m := by
  rintro s t ⟨hs, _, _⟩
  exact walk_cut ⟨fs, g, _, _, rfl, rfl, hs, h⟩ k

theorem Goal.wrong {w : Wrong} {c : Choice} (h : ∀ ss, step K.W.toFixed K.A c ⟨fs ++ ss, n⟩ = .fin (.wrong w)) :
    K.Goal (k + 1) i o fs g n m := by
  rintro s t ⟨_, _, _⟩
  exact .inr (.inl ⟨[], w, List.prefix_refl _, _, c, .here _, h _⟩)

theorem Goal.input {fs' : List Frame} {n' : Mem} {c : Choice}
    (hs : ∀ ss, step K.W.toFixed K.A c ⟨fs ++ ss, n⟩ = .next ⟨fs' ++ ss, n'⟩) (hd : bottom fs' = bottom fs)
    (hl : n.Less m → n'.Less m) (ho : ∀ n0, Owns (slotsOf fs) n0 n → Owns (slotsOf fs') n0 n')
    (h : K.Goal k true o fs' g n' m) : K.Goal (k + 1) i o fs g n m := by
  rintro s t @⟨ss, ts, ⟨h1, n0, m0, d, h2, h3, h4, h5⟩, h6, h7⟩
  have st := Step.silent (W := K.W) (hs ss)
  exact .inr (.inr (.inl ⟨_, ⟨_, st, .here _⟩, h _ _ ⟨⟨hl h1, n0, m0, d, hd.trans h2, ho _ h3, h4, h5⟩, h6.step st, h7⟩⟩))

theorem Goal.output {g' : Choice → Frame} {m' : Choice → Mem}
    (hs : ∀ c ts, step K.W.toFixed K.B c ⟨g :: ts, m⟩ = .next ⟨g' c :: ts, m' c⟩) (hd : ∀ c, (g' c).dest = g.dest)
    (hl : ∀ c, n.Less m → n.Less (m' c)) (ho : ∀ c m0, Owns g.slots m0 m → Owns (g' c).slots m0 (m' c))
    (h : ∀ c, K.Goal k i true fs (g' c) n (m' c)) : K.Goal (k + 1) i o fs g n m := by
  rintro s t ⟨⟨h1, n0, m0, d, h2, h3, h4, h5⟩, h6, h7⟩
  refine .inr (.inr (.inr ⟨fun {c t'} e => ?_, fun {c _} e => ?_, fun {c _ _ _} e => ?_⟩))
  · rw [hs c] at e
    cases e
    exact h c _ _ ⟨⟨hl c h1, n0, m0, d, h2, h3, ho c _ h4, hd c ▸ h5⟩, h6, h7.step (.silent (hs c _))⟩
  · rw [hs c] at e; cases e
  · rw [hs c] at e; cases e

inductive Did (W : World) (T : Tables) (i : Inst) (as : List Val) (m : Mem) : Option Val → Mem → Prop
  | val {fill v m'} : act W.toFixed T m fill i.op i.ty i.tys as = .val v m' → Did W T i as m v m'
  | ask {fill o bs r seen m'} : act W.toFixed T m fill i.op i.ty i.tys as = .ask o bs → W.outside o bs m r seen m' →
      Did W T i as m (answer T.types i.ty r) m'

abbrev inputs (F : Fixed) (M : Module) (f : Frame) (i : Inst) : List Val := i.args.map (opnd F M.tab f.env)

theorem Rest.after {ss ts : List Frame} (h : K.Rest (f :: fs) g n m ss ts) {n' m' : Mem} (hl : n'.Less m')
    (hn : SameSlots n n') (hm : SameSlots m m') (d e : Option Vid) (u v : Option Val) :
    K.Rest (f.after d u :: fs) (g.after e v) n' m' ss ts := by
  obtain ⟨_, n0, m0, x, h2, h3, h4, h5⟩ := h
  exact ⟨hl, n0, m0, x, (bottom_after f fs d u).trans h2, h3.same hn, h4.same hm, h5⟩

theorem Goal.both (H : K.Sane) {a b : Inst} (ha : K.A.code f = some (.inl a)) (hb : K.B.code g = some (.inl b))
    (sa : a.op ≠ .slot) (sb : b.op ≠ .slot)
    (same : ∀ m fill, act K.W.toFixed K.A.tab m fill a.op a.ty a.tys (inputs K.W.toFixed K.A f a) =
      act K.W.toFixed K.B.tab m fill b.op b.ty b.tys (inputs K.W.toFixed K.B g b))
    (ty : b.ty = a.ty)
    (site : b.site = a.site ∨ ∀ m fill q, act K.W.toFixed K.A.tab m fill a.op a.ty a.tys (inputs K.W.toFixed K.A f a) ≠ .trap q)
    (calm : ∀ m fill q as st, act K.W.toFixed K.A.tab m fill a.op a.ty a.tys (inputs K.W.toFixed K.A f a) ≠ .call q as st)
    (next : ∀ v n' m', Did K.W K.A.tab a (inputs K.W.toFixed K.A f a) n v n' →
      Did K.W K.A.tab a (inputs K.W.toFixed K.A f a) m v m' → n'.Less m' → SameSlots n n' → SameSlots m m' →
      K.Goal k true true (f.after a.res v :: fs) (g.after b.res v) n' m') :
    K.Goal (k + 1 + 1) i o (f :: fs) g n m := by
  rintro s t @⟨ss, ts, hr, h6, h7⟩
  have less := hr.less
  have hO := fun c => step_act (F := K.W.toFixed) (c := c) (ss := ts) (n := m) hb sb
  have hI := fun c => step_act (F := K.W.toFixed) (c := c) (ss := fs ++ ss) (n := n) ha sa
  have key := fun c : Choice => act_less K.W.toFixed K.A.tab less c.fill a.op a.ty a.tys (inputs K.W.toFixed K.A f a)
  refine .inr (.inr (.inr ⟨fun {c t'} e => ?_, fun {c x} e => ?_, fun {c q as kk} e => ?_⟩))
  all_goals
    obtain ⟨fill, hl⟩ := key c
    rw [hO c, ← same] at e
    have hi := hI ⟨false, [], fill⟩
    dsimp only at hi
    generalize e1 : act K.W.toFixed K.A.tab n fill a.op a.ty a.tys (inputs K.W.toFixed K.A f a) = x1 at hl hi
    generalize e2 : act K.W.toFixed K.A.tab m c.fill a.op a.ty a.tys (inputs K.W.toFixed K.A f a) = x2 at hl e
    have w : ∀ w, x1 = .wrong w → WrongBy K.W K.A ⟨f :: (fs ++ ss), n⟩ [] := fun w h =>
      ⟨[], w, List.prefix_refl _, _, _, .here _, by rw [hi, h]; rfl⟩
    cases hl
  · rename_i v n' m' hl
    cases e
    have l1 := act_live _ _ _ _ _ _ _ _ e1
    have l2 := act_live _ _ _ _ _ _ _ _ e2
    refine .inr (.inr (.inl ⟨_, ⟨_, .silent hi, .here _⟩, ?_⟩))
    refine next v n' m' (.val e1) (.val e2) hl (.of_live l1) (.of_live l2) _ _ ⟨?_, h6.step (.silent hi), h7.step (.silent (c := c) ?_)⟩
    · exact hr.after hl (.of_live l1) (.of_live l2) _ _ _ _
    · rw [hO c, ← same, e2]; rfl
  · exact .inr (.inl (w _ rfl))
  · rename_i hne
    cases x1 with
    | val v m' => exact absurd rfl (hne v m')
    | call q as st => exact absurd e1 (calm _ _ _ _ _)
    | trap => cases e
    | wrong => cases e
    | ask => cases e
  · cases e
  · exact .inr (w _ rfl)
  · rename_i hne
    cases x1 with
    | val v m' => exact absurd rfl (hne v m')
    | call q as st => exact absurd e1 (calm _ _ _ _ _)
    | trap q =>
      cases e
      refine .inl ⟨.trap q a.site n, ⟨_, _, .here _, hi⟩, rfl, ?_, less⟩
      rcases site with h | h
      · exact h.symm
      · exact absurd e1 (h _ _ _)
    | wrong v => exact .inr (w _ rfl)
    | ask => cases e
  · cases e
  · exact .inr (w _ rfl)
  · rename_i hne
    cases x1 with
    | val v m' => exact absurd rfl (hne v m')
    | call q as st => exact absurd e1 (calm _ _ _ _ _)
    | trap => cases e
    | wrong v => exact .inr (w _ rfl)
    | ask q as =>
      cases e
      refine .inl ⟨_, _, _, .here _, hi, less, fun r seen m' ho => ?_⟩
      obtain ⟨n', ho', hl⟩ := K.W.less ho less
      refine ⟨n', ho', ?_⟩
      have l1 : SameSlots n n' := K.W.slots ho'
      have l2 : SameSlots m m' := K.W.slots ho
      have := (next _ n' m' (.ask e1 ho') (.ask e2 ho) hl l1 l2).at_least (Nat.le_succ k)
      rw [ty, ← H.tab]
      refine this _ _ ⟨hr.after hl l1 l2 _ _ _ _, h6.step (.outside hi ho'), ?_⟩
      have hs := hO c
      rw [← same, e2] at hs
      have := h7.step (.outside hs ho)
      rwa [ty, ← H.tab] at this

structure EntersIf (C : List Val → Prop) (a b : FnId) : Prop where
  takes : ∀ x, K.A.takes a x ↔ K.B.takes b x
  go : ∀ {c : Choice} {as : List Val} {d e : Dest} {n m : Mem} {g : Frame} {m' : Mem}, C as → n.Less m → n.Ok → m.Ok →
    enter K.B c b as e m = .go g m' → ∃ ws f, enter K.A ⟨false, ws, c.fill⟩ a as d n = .go f (n.open f.slots) ∧
      (n.open f.slots).Less m' ∧ K.rel [f] g (n.open f.slots) m'

structure Enters (a b : FnId) : Prop where
  takes : ∀ x, K.A.takes a x ↔ K.B.takes b x
  go : ∀ {c : Choice} {as : List Val} {d e : Dest} {n m : Mem} {g : Frame} {m' : Mem}, n.Less m → n.Ok → m.Ok →
    enter K.B c b as e m = .go g m' → ∃ ws f, enter K.A ⟨false, ws, c.fill⟩ a as d n = .go f (n.open f.slots) ∧
      (n.open f.slots).Less m' ∧ K.rel [f] g (n.open f.slots) m'

inductive Link (a b : FnId) : Prop
  | gone : K.A.fn? a = none → Link a b
  | outside {x y : Fn} : a = b → K.A.fn? a = some x → x.body = none → K.B.fn? b = some y → y.body = none → Link a b
  | inside {x y : Fn} : K.A.fn? a = some x → x.body.isSome → K.B.fn? b = some y → y.body.isSome →
      K.A.sig a = K.B.sig b → K.Enters a b → Link a b

theorem enter_owns {M : Module} {c : Choice} {a : FnId} {as : List Val} {d : Dest} {fr : Frame} {m' : Mem}
    (h : enter M c a as d m = .go fr m') : Owns fr.slots m m' ∧ fr.dest = d ∧ m' = m.open fr.slots := by
  obtain ⟨b, _, _, h3, h4, rfl⟩ := enter_go h
  obtain ⟨h5, h6, _⟩ := place_some h3
  exact ⟨.start h5 h6, by rw [h4], rfl⟩

theorem Goal.callIf (H : K.Sane) {C : List Val → Prop} {a b : Inst} {p q : FnId} {as : List Val} {st : Bool}
    (ha : K.A.code f = some (.inl a)) (hb : K.B.code g = some (.inl b)) (sa : a.op ≠ .slot) (sb : b.op ≠ .slot)
    (ca : ∀ fill, act K.W.toFixed K.A.tab n fill a.op a.ty a.tys (inputs K.W.toFixed K.A f a) = .call p as st)
    (cb : ∀ fill, act K.W.toFixed K.B.tab m fill b.op b.ty b.tys (inputs K.W.toFixed K.B g b) = .call q as st)
    (want : wants a st = wants b st) {x y : Fn} (h1 : K.A.fn? p = some x) (h2 : x.body.isSome) (h3 : K.B.fn? q = some y)
    (h4 : y.body.isSome) (sig : K.A.sig p = K.B.sig q) (he : K.EntersIf C p q) (given : C as)
    (wait : K.Waits (dest a.res st) (dest b.res st) (f.after none none) fs (g.after none none) n m) :
    K.Goal (k + 1 + 1) i o (f :: fs) g n m := by
  rintro s t @⟨ss, ts, hr, h6, h7⟩
  have less := hr.less
  have hn : n.Ok := (H.fineA.at h6).1
  have hm : m.Ok := (H.fineB.at h7).1
  have hO := fun c => step_act (F := K.W.toFixed) (c := c) (ss := ts) (n := m) hb sb
  have hI := fun c => step_act (F := K.W.toFixed) (c := c) (ss := fs ++ ss) (n := n) ha sa
  simp only [ca] at hI
  simp only [cb] at hO
  have over : ∃ e', Ends K.W K.A ⟨f :: (fs ++ ss), n⟩ [] e' ∧ e'.Less (.trap .stackOverflow none m) :=
    ⟨.trap .stackOverflow none n, ⟨_, ⟨true, [], fun _ => 0⟩, .here _, by rw [hI]; rfl⟩, rfl, rfl, less⟩
  have bad : (∀ c, x.head.fits K.A.tab.types as (wants a st) = false ∨ enter K.A c p as (dest a.res st) n = .bad) →
      WrongBy K.W K.A ⟨f :: (fs ++ ss), n⟩ [] := by
    intro h
    refine ⟨[], .badFn, List.prefix_refl _, _, ⟨false, [], fun _ => 0⟩, .here _, ?_⟩
    rw [hI]
    simp only [stepAct]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h2
    rcases h ⟨false, [], fun _ => 0⟩ with h2 | h2
    · simp only [h1, hy, h2]; rfl
    · simp only [h1, hy, h2, Bool.false_eq_true, ite_false, ite_self]
  simp only [Module.sig, Module.head?, h1, h3, Option.map_some, Option.some.injEq, Prod.mk.injEq] at sig
  obtain ⟨xb, h2⟩ := Option.isSome_iff_exists.mp h2
  by_cases ok : x.head.fits K.A.tab.types as (wants a st) = true
  case neg => exact .inr (.inl (bad fun _ => .inl (by simpa using ok)))
  have ok' : y.head.fits K.B.tab.types as (wants b st) = true := by
    rw [← ok, Head.fits, Head.fits, sig.1, sig.2, H.tab, want]
  obtain ⟨yb, h4⟩ := Option.isSome_iff_exists.mp h4
  refine .inr (.inr (.inr ⟨fun {c t'} e => ?_, fun {c x} e => ?_, fun {c q as kk} e => ?_⟩))
  all_goals
    have e0 := e
    rw [hO c] at e
    simp only [stepAct, h3, h4, ok', ite_true] at e
    split at e
  · cases e
  · split at e
    · rename_i g' m' hg
      cases e
      obtain ⟨ws, f', hf, hl, hrel⟩ := he.go (d := dest a.res st) given less hn hm hg
      have hi := hI ⟨false, ws, c.fill⟩
      simp only [stepAct, h1, h2, hf, ok, ite_true, Bool.false_eq_true, ite_false] at hi
      obtain ⟨o1, d1, _⟩ := enter_owns hf
      obtain ⟨o2, d2, _⟩ := enter_owns hg
      obtain ⟨_, n0, m0, x, r2, r3, r4, r5⟩ := hr
      refine .inr (.inr (.inl ⟨_, ⟨_, .silent hi, .here _⟩, ?_⟩))
      refine (Goal.cut hrel).at_least (Nat.zero_le k) _ _
        (@On.mk K [f'] g' _ m' (f.after none none :: fs ++ ss) (g.after none none :: ts) ?_ (h6.step (.silent hi)) (h7.step (.silent e0)))
      exact ⟨hl, n, m, dest a.res st, by simp [bottom, d1], by rwa [slotsOf_one], o2,
        d2 ▸ .cons wait less r3 r4 ((bottom_after f fs none none).trans r2) r5⟩
    · cases e
    · cases e
  · cases e; exact .inl over
  · split at e
    · cases e
    · cases e
    · rename_i hg
      refine .inr (bad fun c' => .inr (enter_bad.mpr ?_))
      rw [he.takes]; exact enter_bad.mp hg
  · cases e
  · split at e <;> cases e

theorem Goal.call (H : K.Sane) {a b : Inst} {p q : FnId} {as : List Val} {st : Bool}
    (ha : K.A.code f = some (.inl a)) (hb : K.B.code g = some (.inl b)) (sa : a.op ≠ .slot) (sb : b.op ≠ .slot)
    (ca : ∀ fill, act K.W.toFixed K.A.tab n fill a.op a.ty a.tys (inputs K.W.toFixed K.A f a) = .call p as st)
    (cb : ∀ fill, act K.W.toFixed K.B.tab m fill b.op b.ty b.tys (inputs K.W.toFixed K.B g b) = .call q as st)
    (want : wants a st = wants b st) (link : K.Link p q)
    (ext : ∀ x, K.B.fn? q = some x → x.body = none → ∀ r n' m', n'.Less m' → SameSlots n n' → SameSlots m m' →
      K.Goal k true true (f.after a.res (answer K.A.tab.types a.ty r) :: fs)
        (g.after b.res (answer K.B.tab.types b.ty r)) n' m')
    (wait : ∀ x, K.B.fn? q = some x → x.body.isSome →
      K.Waits (dest a.res st) (dest b.res st) (f.after none none) fs (g.after none none) n m) :
    K.Goal (k + 1 + 1) i o (f :: fs) g n m := by
  rintro s t @⟨ss, ts, hr, h6, h7⟩
  have less := hr.less
  have hn : n.Ok := (H.fineA.at h6).1
  have hm : m.Ok := (H.fineB.at h7).1
  have hO := fun c => step_act (F := K.W.toFixed) (c := c) (ss := ts) (n := m) hb sb
  have hI := fun c => step_act (F := K.W.toFixed) (c := c) (ss := fs ++ ss) (n := n) ha sa
  simp only [ca] at hI
  simp only [cb] at hO
  have over : ∃ e', Ends K.W K.A ⟨f :: (fs ++ ss), n⟩ [] e' ∧ e'.Less (.trap .stackOverflow none m) :=
    ⟨.trap .stackOverflow none n, ⟨_, ⟨true, [], fun _ => 0⟩, .here _, by rw [hI]; rfl⟩, rfl, rfl, less⟩
  have bad : (∀ x c, K.A.fn? p = some x → x.body.isSome ∧
      (x.head.fits K.A.tab.types as (wants a st) = false ∨ enter K.A c p as (dest a.res st) n = .bad)) →
      WrongBy K.W K.A ⟨f :: (fs ++ ss), n⟩ [] := by
    intro h
    refine ⟨[], .badFn, List.prefix_refl _, _, ⟨false, [], fun _ => 0⟩, .here _, ?_⟩
    rw [hI]
    simp only [stepAct]
    cases hx : K.A.fn? p with
    | none => rfl
    | some x =>
      obtain ⟨h1, h2⟩ := h x ⟨false, [], fun _ => 0⟩ hx
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h1
      rcases h2 with h2 | h2
      · simp only [hy, h2]; rfl
      · simp only [hy, h2, Bool.false_eq_true, ite_false, ite_self]
  cases link with
  | gone h => exact .inr (.inl (bad fun x c hx => by rw [h] at hx; cases hx))
  | outside hpq h1 h2 h3 h4 =>
    rename_i x y
    subst hpq
    refine .inr (.inr (.inr ⟨fun {c t'} e => ?_, fun {c x} e => ?_, fun {c q as kk} e => ?_⟩))
    all_goals
      rw [hO c] at e
      simp only [stepAct, h3, h4] at e
      split at e
    · cases e
    · cases e
    · cases e; exact .inl over
    · cases e
    · cases e
    · rename_i hc
      cases e
      have hi := hI ⟨false, [], fun _ => 0⟩
      simp only [stepAct, h1, h2, Bool.false_eq_true, ite_false] at hi
      refine .inl ⟨_, _, _, .here _, hi, less, fun r seen m' ho => ?_⟩
      obtain ⟨n', ho', hl⟩ := K.W.less ho less
      refine ⟨n', ho', ?_⟩
      have l1 : SameSlots n n' := K.W.slots ho'
      have l2 : SameSlots m m' := K.W.slots ho
      refine (ext y h3 h4 r n' m' hl l1 l2).at_least (Nat.le_succ k) _ _
        ⟨hr.after hl l1 l2 _ _ _ _, h6.step (.outside hi ho'), ?_⟩
      have hs := hO c
      simp only [stepAct, h3, h4, hc, Bool.false_eq_true, ite_false] at hs
      exact h7.step (.outside hs ho)
  | inside h1 h2 h3 h4 sig he =>
    exact Goal.callIf H (C := fun _ => True) ha hb sa sb ca cb want h1 h2 h3 h4 sig ⟨he.takes, fun _ => he.go⟩ trivial (wait _ h3 h4) _ _ ⟨hr, h6, h7⟩

theorem Goal.ret (H : K.Sane) {a b : Option Opnd} (ha : K.A.code f = some (.inr (.ret a)))
    (hb : K.B.code g = some (.inr (.ret b)))
    (same : a.map (opnd K.W.toFixed K.A.tab f.env) = b.map (opnd K.W.toFixed K.B.tab g.env)) :
    K.Goal (k + 1 + 1) i o [f] g n m := by
  rintro s t @⟨ss, ts, hr, h6, h7⟩
  have hn : n.Ok := (H.fineA.at h6).1
  have hm : m.Ok := (H.fineB.at h7).1
  have hO := fun c => step_term (F := K.W.toFixed) (c := c) (ss := ts) (n := m) hb
  have hI := fun c => step_term (F := K.W.toFixed) (c := c) (ss := ss) (n := n) ha
  have hcl := fun r => hr.closed (r := r)
  obtain ⟨less, n0, m0, d, r2, r3, r4, r5⟩ := hr
  rw [slotsOf_one] at r3 hcl
  have hd : f.dest = d := by simpa [bottom] using r2
  have hl : (n.close f.slots).Less (m.close g.slots) :=
    Mem.close_both less hn hm (fun r h => r4.live h) fun r h k => Classical.byContradiction fun x => hcl r h x k
  cases r5 with
  | nil =>
    refine .inr (.inr (.inr ⟨fun {c t'} e => ?_, fun {c x} e => ?_, fun {c q as kk} e => ?_⟩))
    all_goals rw [hO c] at e; simp only [stepTerm] at e; cases e
    exact .inl ⟨.ret (a.map (opnd K.W.toFixed K.A.tab f.env)) (n.close f.slots),
      ⟨_, ⟨true, [], fun _ => 0⟩, .here _, by rw [List.singleton_append, hI]; rfl⟩, same, hl⟩
  | cons w1 w2 w3 w4 w5 w6 =>
    rename_i f' fs' g' ss' ts' n1 m1 d'
    have hi := hI ⟨true, [], fun _ => 0⟩
    simp only [stepTerm, List.cons_append] at hi
    refine .inr (.inr (.inl ⟨_, ⟨_, .silent hi, .here _⟩, .inr (.inr (.inr ⟨fun {c t'} e => ?_, fun {c x} e => ?_, fun {c q as kk} e => ?_⟩))⟩))
    all_goals have e0 := e; rw [hO c] at e; simp only [stepTerm] at e; cases e
    have o1 := r3.done
    have o2 := r4.done
    have i1 := h6.step (.silent hi)
    have i2 := h7.step (.silent e0)
    refine walk_cut ⟨f'.gave d (b.map (opnd K.W.toFixed K.B.tab g.env)) :: fs', g'.gave g.dest (b.map (opnd K.W.toFixed K.B.tab g.env)),
      ss', ts', by simp [Frame.gave, same, hd], rfl, ⟨hl, n1, m1, d', (bottom_gave f' fs' _ _).trans w5, w3.same o1, w4.same o2, w6⟩, ?_⟩ k
    refine w1 _ _ _ o1 o2 hl (Mem.close_ok hn _) (Mem.close_ok hm _) ?_ ((H.fineB.at i2).2 _ rfl)
    have := (H.fineA.at i1).2 _ rfl
    rwa [same, hd] at this

end Duo
end Ir

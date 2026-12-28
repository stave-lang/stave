import PtxThreads.Block

namespace PtxThreads

structure Req (n : Nat) (Key W : Type) where
  who : Fin n → Bool
  clear : Bool
  key : Key
  word : W

inductive View (n : Nat) (Key W : Type) where
  | go
  | fin
  | ask (r : Req n Key W)

inductive Exits where
  | hold
  | free
deriving DecidableEq, Repr

structure Core (n : Nat) (Loc Byte Key W A : Type) where
  L : Type
  view : L → View n Key W
  step : L → (Loc → Option Byte) → Option (L × (Loc → Option Byte))
  take : L → A → Option L
  answer : Key → (Fin n → Option W) → Fin n → Option A
  exits : Key → Exits
  reads : L → Loc → Prop
  writes : L → Loc → Prop
  pals : L → L → Prop
  still : ∀ {l l' m m'}, step l m = some (l', m') → ∀ x, ¬ writes l x → m' x = m x
  sees : ∀ {l l' m m' m1}, step l m = some (l', m1) → (∀ x, reads l x ∨ writes l x → m' x = m x) →
    ∃ m1', step l m' = some (l', m1') ∧ ∀ x, writes l x → m1' x = m1 x
  palsSymm : ∀ {a b}, pals a b → pals b a
  palsComm : ∀ {a b a' b' m m1 m2}, pals a b → step a m = some (a', m1) → step b m = some (b', m2) →
    ∃ m3, step b m1 = some (b', m3) ∧ step a m2 = some (a', m3)

variable {n : Nat} {Loc Byte Key W A : Type}

namespace Core

def Apart (C : Core n Loc Byte Key W A) (a b : C.L) : Prop :=
  ∀ x, (C.writes a x → ¬ C.reads b x ∧ ¬ C.writes b x) ∧ (C.writes b x → ¬ C.reads a x ∧ ¬ C.writes a x)

def Clash (C : Core n Loc Byte Key W A) (a b : C.L) : Prop :=
  ∃ x, (C.writes a x ∧ (C.reads b x ∨ C.writes b x)) ∨ (C.writes b x ∧ (C.reads a x ∨ C.writes a x))

theorem apart_iff (C : Core n Loc Byte Key W A) (a b : C.L) : C.Apart a b ↔ ¬ C.Clash a b := by
  constructor
  · rintro h ⟨x, ⟨hw, h1 | h1⟩ | ⟨hw, h1 | h1⟩⟩
    · exact ((h x).1 hw).1 h1
    · exact ((h x).1 hw).2 h1
    · exact ((h x).2 hw).1 h1
    · exact ((h x).2 hw).2 h1
  · intro h x
    exact ⟨fun hw => ⟨fun h1 => h ⟨x, .inl ⟨hw, .inl h1⟩⟩, fun h1 => h ⟨x, .inl ⟨hw, .inr h1⟩⟩⟩,
      fun hw => ⟨fun h1 => h ⟨x, .inr ⟨hw, .inl h1⟩⟩, fun h1 => h ⟨x, .inr ⟨hw, .inr h1⟩⟩⟩⟩

theorem apart_comm (C : Core n Loc Byte Key W A) {a b a' b' : C.L} {m m1 m2 : Loc → Option Byte}
    (h : C.Apart a b) (ha : C.step a m = some (a', m1)) (hb : C.step b m = some (b', m2)) :
    ∃ m3, C.step b m1 = some (b', m3) ∧ C.step a m2 = some (a', m3) := by
  obtain ⟨u, hu, eu⟩ := C.sees hb (m' := m1) (fun x hx => C.still ha x (fun hw => by
    rcases hx with hx | hx
    · exact ((h x).1 hw).1 hx
    · exact ((h x).1 hw).2 hx))
  obtain ⟨v, hv, ev⟩ := C.sees ha (m' := m2) (fun x hx => C.still hb x (fun hw => by
    rcases hx with hx | hx
    · exact ((h x).2 hw).1 hx
    · exact ((h x).2 hw).2 hx))
  have e : u = v := by
    funext x
    rcases Classical.em (C.writes a x) with ha' | ha'
    · rw [ev x ha', C.still hu x ((h x).1 ha').2]
    · rcases Classical.em (C.writes b x) with hb' | hb'
      · rw [eu x hb', C.still hv x ha']
      · rw [C.still hu x hb', C.still hv x ha', C.still ha x ha', C.still hb x hb']
  exact ⟨u, hu, e ▸ hv⟩

def words (C : Core n Loc Byte Key W A) (f : Fin n → Option C.L) : Fin n → Option W := fun j =>
  (f j).bind fun l => match C.view l with
    | .ask r => some r.word
    | _ => none

def gives (C : Core n Loc Byte Key W A) (f : Fin n → Option C.L) : Fin n → Option C.L := fun j =>
  (f j).bind fun l => match C.view l with
    | .ask r => (C.answer r.key (C.words f) j).bind (C.take l)
    | _ => none

theorem gives_ask {C : Core n Loc Byte Key W A} {f : Fin n → Option C.L} {j : Fin n} {l : C.L} {r : Req n Key W}
    (h : f j = some l) (v : C.view l = .ask r) : C.gives f j = (C.answer r.key (C.words f) j).bind (C.take l) := by
  unfold gives
  rw [h, Option.bind_some, v]

def Same (C : Core n Loc Byte Key W A) (f : Fin n → Option C.L) : Prop :=
  ∀ i j a b r s, f i = some a → f j = some b → C.view a = .ask r → C.view b = .ask s → r.key = s.key

def Fits (C : Core n Loc Byte Key W A) (who : Fin n → Bool) (f : Fin n → Option C.L) : Prop :=
  C.Same f ∧ (∀ j l, f j = some l → C.gives f j ≠ none) ∧ 
    (∀ i l r, f i = some l → C.view l = .ask r → C.exits r.key = .hold → ∀ j, who j = true → f j ≠ none)

open Classical in
noncomputable def meet (C : Core n Loc Byte Key W A) (who : Fin n → Bool) (f : Fin n → Option C.L) :
    Option (Fin n → Option C.L) :=
  if C.Fits who f then some (C.gives f) else none

noncomputable def machine (C : Core n Loc Byte Key W A) : Machine n where
  L := C.L
  M := Loc → Option Byte
  stand l := match C.view l with
    | .go => .go
    | .fin => .fin
    | .ask r => .meet r.who r.clear
  own := C.step
  meet := C.meet
  indep a b := C.Apart a b ∨ C.pals a b
  symm h := h.elim (fun h => .inl (fun x => ⟨(h x).2, (h x).1⟩)) (fun h => .inr (C.palsSymm h))
  comm h ha hb := h.elim (fun h => C.apart_comm h ha hb) (fun h => C.palsComm h ha hb)

theorem stand_go {C : Core n Loc Byte Key W A} {l : C.L} : C.machine.stand l = .go ↔ C.view l = .go := by
  simp only [machine]
  cases C.view l <;> simp

theorem stand_fin {C : Core n Loc Byte Key W A} {l : C.L} : C.machine.stand l = .fin ↔ C.view l = .fin := by
  simp only [machine]
  cases C.view l <;> simp

theorem stand_meet {C : Core n Loc Byte Key W A} {l : C.L} {who : Fin n → Bool} {c : Bool} :
    C.machine.stand l = .meet who c ↔ ∃ r, C.view l = .ask r ∧ r.who = who ∧ r.clear = c := by
  simp only [machine]
  cases h : C.view l <;> simp

inductive Touch (C : Core n Loc Byte Key W A) : Block C.machine → List (Lab n) → Prop where
  | here {b b' : Block C.machine} {i j : Fin n} {l l' : C.L} {ls : List (Lab n)} : b.thr i = some l →
      Step C.machine b (.own i) b' → j ≠ i → Later C.machine i j l' b' ls → C.Clash l l' → ¬ C.pals l l' →
      Touch C b (.own i :: ls)
  | there {b b' : Block C.machine} {a : Lab n} {ls : List (Lab n)} : Step C.machine b a b' →
      Touch C b' ls → Touch C b (a :: ls)

theorem touch_iff {C : Core n Loc Byte Key W A} {b : Block C.machine} {ls : List (Lab n)} :
    Touch C b ls ↔ Race C.machine b ls := by
  have key : ∀ l l' : C.L, ¬ C.machine.indep l l' ↔ C.Clash l l' ∧ ¬ C.pals l l' := by
    intro l l'
    show ¬ (C.Apart l l' ∨ C.pals l l') ↔ _
    rw [apart_iff, not_or, Classical.not_not]
  constructor
  · intro h
    induction h with
    | here t s ne la h1 h2 => exact .here t s ne la ((key _ _).2 ⟨h1, h2⟩)
    | there s _ ih => exact .there s ih
  · intro h
    induction h with
    | here t s ne la h1 => exact .here t s ne la ((key _ _).1 h1).1 ((key _ _).1 h1).2
    | there s _ ih => exact .there s ih

theorem same_memory (C : Core n Loc Byte Key W A) {b f c : Block C.machine} {ls ks : List (Lab n)}
    (h : Run C.machine b ls f) (hf : Final f) (hr : ¬ C.Touch b ls)
    (h' : Run C.machine b ks c) (hc : Final c) : c.mem = f.mem := by
  rw [(any_schedule (clean_split.2 ⟨h, fun r => hr (touch_iff.2 r)⟩) hf h' hc).1]

theorem touch_any (C : Core n Loc Byte Key W A) {b f c : Block C.machine} {ls ks : List (Lab n)}
    (h : Run C.machine b ls f) (hr : C.Touch b ls) (hk : Run C.machine b ks c) (hc : Final c) : C.Touch b ks :=
  touch_iff.2 (race_any h (touch_iff.1 hr) hk hc)

theorem always_ends (C : Core n Loc Byte Key W A) {b f c : Block C.machine} {ls ks : List (Lab n)}
    (h : Run C.machine b ls f) (hf : Final f) (hr : ¬ C.Touch b ls) (h' : Run C.machine b ks c) :
    ks.length ≤ ls.length ∧ (Final c ∨ ∃ a c', Step C.machine c a c') :=
  have hcl := clean_split.2 ⟨h, fun r => hr (touch_iff.2 r)⟩
  ⟨no_longer hcl hf h', never_stuck hcl hf h'⟩

end Core

end PtxThreads

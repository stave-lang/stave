import Ir.Run
set_option autoImplicit false

namespace Ir

inductive Why
  | text (line : Nat) (msg : String)
  | unsupported (what : String)
  | search (blk : Bid) (what : String)
  | noReason (blk : Bid) (pos : Nat)
  | differs (blk : Bid) (pos : Nat) (what : String)
  | limit
  | callee (f : FnId)
deriving Repr

structure Refusal where
  fn : FnId
  stage : Nat
  why : Why
deriving Repr

structure Report where
  same : Nat
  checked : Nat
  refused : List Refusal

def Report.keep (r : Report) (k : Nat) : List FnId := (r.refused.filter (·.stage ≤ k)).map (·.fn)

def mix (I O : Module) (keep : List FnId) : Module :=
  { O with fns := (Array.range O.fns.size).map fun f => if f ∈ keep then I.fn? f else O.fn? f }

theorem mix_fn (I O : Module) (keep : List FnId) (f : FnId) :
    (mix I O keep).fn? f = if f < O.fns.size then (if f ∈ keep then I.fn? f else O.fn? f) else none := by
  unfold mix Module.fn?
  by_cases h : f < O.fns.size
  · simp only [h, ite_true]
    split <;> simp_all
  · simp [h]

theorem mix_none (I O : Module) : mix I O [] = O := by
  have h : (Array.range O.fns.size).map (fun f => if f ∈ ([] : List FnId) then I.fn? f else O.fn? f) = O.fns := by
    apply Array.ext
    · simp
    · intro i h1 h2
      simp [Module.fn?, h2]
  show { O with fns := _ } = O
  rw [h]

def Report.texts (r : Report) : Nat → Module → List Module → List Module
  | _, A, [] => [A]
  | k, A, B :: Ms => A :: r.texts (k + 1) (mix A B (r.keep k)) Ms

theorem Report.texts_ne (r : Report) (k : Nat) (A : Module) (Ms : List Module) : r.texts k A Ms ≠ [] := by
  cases Ms <;> simp [Report.texts]

def Report.last (r : Report) (A : Module) (Ms : List Module) : Module := (r.texts 0 A Ms).getLast (r.texts_ne 0 A Ms)

theorem Report.texts_none {r : Report} (h : r.refused = []) : ∀ (k : Nat) (A : Module) (Ms : List Module), r.texts k A Ms = A :: Ms
  | _, _, [] => rfl
  | k, A, B :: Ms => by simp only [Report.texts, Report.keep, h, List.filter_nil, List.map_nil, mix_none, texts_none h]

theorem Report.last_none {r : Report} (h : r.refused = []) (A : Module) (Ms : List Module) :
    r.last A Ms = (A :: Ms).getLast (by simp) := by simp only [Report.last, Report.texts_none h]

def Module.named (M : Module) (path : String) (gargs : List GArg) : Option FnId :=
  match (List.range M.fns.size).filter fun f => match M.fn? f with
      | some g => g.head.path == path && g.head.gargs == gargs && !g.head.name.unchecked
      | none => false with
  | [f] => some f
  | _ => none

structure Gives (W : World) (M : Module) (f : FnId) (as : List Val) (m : Mem) (post : Option Val → Mem → Prop) :
    Prop where
  some_run : ∃ c t v n, start M c f as m = some t ∧ Ends W M t [] (.ret v n) ∧ post v n
  finite : ∀ c t, start M c f as m = some t → ¬ Forever W M t
  silent : ∀ c t tr o bs n, start M c f as m = some t → ¬ Asks W M t tr o bs n
  all_runs : ∀ c t e, start M c f as m = some t → Ends W M t [] e →
    (∃ v n, e = .ret v n ∧ post v n) ∨ ∃ n, e = .trap .stackOverflow none n

def Static.start (F : Fixed) (s : Static) : Raw := fun i =>
  match s.refs.find? fun r => r.off ≤ i && i < r.off + 8 with
  | some r =>
    let base := match r.target with | .inl s => F.strAddr s | .inr s => F.staticAddr s
    (bytes 8 (base.toNat + r.add)).getD (i - r.off) 0
  | none => match s.data.find? fun d => d.1 ≤ i && i < d.1 + d.2.length with
    | some d => d.2.getD (i - d.1) 0
    | none => 0

def Mem.Holds (m : Mem) (a : Word) (bs : List UInt8) : Prop :=
  m.reach a bs.length false = none ∧ ∀ k b, bs[k]? = some b → m.byte (a + BitVec.ofNat 64 k) = some b

def Site.fn (s : Site) : List UInt8 := s.path.toUTF8.toList

def Site.row (s : Site) (file fn : Word) : List UInt8 :=
  bytes 8 file.toNat ++ bytes 4 s.file.length ++ bytes 4 s.line ++ bytes 8 fn.toNat ++ bytes 4 s.fn.length ++ bytes 4 s.col

def siteTable (sites : List Site) (file fn : Nat → Word) : List UInt8 :=
  bytes 8 sites.length ++ sites.zipIdx.flatMap fun s => s.1.row (file s.2) (fn s.2)

structure Tables.Init (F : Fixed) (B : Tables) (m : Mem) : Prop where
  ok : m.Ok
  strs : ∀ i s, B.strs[i]? = some s → s ≠ [] → (⟨F.strAddr i, s.length, .text⟩ : Region) ∈ m.live ∧
    ∀ k b, s[k]? = some b → m.byte (F.strAddr i + BitVec.ofNat 64 k) = some b
  statics : ∀ i s, B.statics[i]? = some s →
    (⟨F.staticAddr i, max 1 (B.types.lay s.ty).size, .static⟩ : Region) ∈ m.live ∧
    ∀ k < (B.types.lay s.ty).size, m.byte (F.staticAddr i + BitVec.ofNat 64 k) = some (s.start F k)
  sites : ∃ file fn : Nat → Word, m.Holds (F.table .site) (siteTable B.sites.toList file fn) ∧
    ∀ i s, B.sites[i]? = some s → m.Holds (file i) s.file ∧ m.Holds (fn i) s.fn
  stack : ∃ default main rows, m.Holds (F.table .stack) (bytes 8 default ++ bytes 8 main ++ bytes 8 (rows.length / 16) ++ rows)

theorem Refines.boot {W : World} {I O : Module} (h : Refines W I O) {f : FnId} {m : Mem} (hm : O.tab.Init W.toFixed m)
    {c : Choice} {as : List Val} (ha : ArgsOk I f as) {t : State} (ht : start O c f as m = some t) :
    I.tab.Init W.toFixed m ∧ ∃ c' s, start I c' f as m = some s ∧ Follows W I s O t :=
  ⟨h.tab ▸ hm, h.run f as m c t trivial ha hm.ok ht⟩

def Had (I : Module) (f : FnId) : Prop := (I.fn? f).isSome

abbrev Check := Module → Module → FnId → Except Why Unit

def Pairwise (chk : Check) (A B : Module) : Prop :=
  A.tab = B.tab ∧ A.fns.size = B.fns.size ∧
  ∀ f, (A.head? f = B.head? f ∧ A.body? f = B.body? f) ∨ ((A.head? f = none ∨ A.head? f = B.head? f) ∧ chk A B f = .ok ())

def unfit (chk : Check) (A B : Module) (f : FnId) : Bool :=
  !decide (A.head? f = B.head? f ∧ A.body? f = B.body? f) && !(chk A B f).toBool

theorem Pairwise.narrow {chk wide : Check} {A B : Module} (h : Pairwise wide A B) (k : ∀ f, unfit chk A B f = false) : Pairwise chk A B := by
  refine ⟨h.1, h.2.1, fun f => ?_⟩
  have := k f
  simp only [unfit, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at this
  refine this.imp id fun e => ⟨(h.2.2 f).elim (fun e => .inr e.1) (·.1), ?_⟩
  cases hc : chk A B f with
  | ok => rfl
  | error => rw [hc] at e; cases e

abbrev Starts := FnId → List Val → Mem → Prop

structure RefinesFrom (Z : Starts) (W : World) (I O : Module) : Prop where
  tab : I.tab = O.tab
  head : ∀ f as m h, Z f as m → I.head? f = some h → O.head? f = some h
  starts : ∀ f as m, Z f as m → ArgsOk I f as → I.Starts f as → O.Starts f as
  run : ∀ f as m c t, Z f as m → ArgsOk I f as → m.Ok → start O c f as m = some t →
    ∃ c' s, start I c' f as m = some s ∧ Follows W I s O t

theorem RefinesFrom.fewer {Y Z : Starts} {W : World} {A B : Module} (h : RefinesFrom Z W A B) (k : ∀ f as m, Y f as m → Z f as m) :
    RefinesFrom Y W A B :=
  ⟨h.tab, fun f as m x y => h.head f as m x (k f as m y), fun f as m y => h.starts f as m (k f as m y),
    fun f as m c t y => h.run f as m c t (k f as m y)⟩

theorem RefinesFrom.refl (Z : Starts) (W : World) (M : Module) : RefinesFrom Z W M M :=
  ⟨rfl, fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ c t _ _ _ ht => ⟨c, t, ht, .refl W M t⟩⟩

theorem RefinesFrom.args {Z : Starts} {W : World} {A B : Module} (h : RefinesFrom Z W A B) {f : FnId} {as : List Val} {m : Mem}
    (z : Z f as m) (k : ArgsOk A f as) : ArgsOk B f as := by
  obtain ⟨x, hx, hl, ht⟩ := k
  exact ⟨x, h.head f as m x z hx, hl, h.tab ▸ ht⟩

theorem RefinesFrom.trans {Z : Starts} {W : World} {A B C : Module} (h : RefinesFrom Z W A B) (k : RefinesFrom Z W B C) :
    RefinesFrom Z W A C where
  tab := h.tab.trans k.tab
  head f as m x z hx := k.head f as m x z (h.head f as m x z hx)
  starts f as m z ha hs := k.starts f as m z (h.args z ha) (h.starts f as m z ha hs)
  run f as m c t z ha hm ht := by
    obtain ⟨c', s, hs, h1⟩ := k.run f as m c t z (h.args z ha) hm ht
    obtain ⟨c'', r, hr, h2⟩ := h.run f as m c' s z ha hm hs
    exact ⟨c'', r, hr, h2.trans h1⟩

theorem RefinesOn.from_ {P : FnId → Prop} {Z : Starts} {W : World} {A B : Module} (h : RefinesOn P W A B) (k : ∀ f as m, Z f as m → P f) :
    RefinesFrom Z W A B :=
  ⟨h.tab, fun f as m x z => h.head f x (k f as m z), fun f as m z => h.starts f as (k f as m z),
    fun f as m c t z => h.run f as m c t (k f as m z)⟩

theorem RefinesFrom.on {P : FnId → Prop} {Z : Starts} {W : World} {A B : Module} (h : RefinesFrom Z W A B) (k : ∀ f as m, P f → Z f as m) :
    RefinesOn P W A B :=
  ⟨h.tab, fun f x p => h.head f [] .empty x (k f _ _ p), fun f as p => h.starts f as .empty (k f _ _ p),
    fun f as m c t p => h.run f as m c t (k f as m p)⟩

def Loaded (W : World) (A : Module) : Starts := fun _ _ m => A.tab.Init W.toFixed m

theorem RefinesFrom.boot {Z : Starts} {W : World} {I O : Module} (h : RefinesFrom Z W I O) {f : FnId} {as : List Val} {m : Mem}
    (z : Z f as m) (hm : O.tab.Init W.toFixed m) {c : Choice} (ha : ArgsOk I f as) {t : State} (ht : start O c f as m = some t) :
    I.tab.Init W.toFixed m ∧ ∃ c' s, start I c' f as m = some s ∧ Follows W I s O t :=
  ⟨h.tab ▸ hm, h.run f as m c t z ha hm.ok ht⟩

structure Assumption where
  name : String
  says : Starts → World → Module → Prop

structure Stage where
  name : String
  check : Check
  given : Module → Module → FnId → List Assumption
  inner : Module → Module → FnId → Bool
  sound : ∀ {Z : Starts} {W : World} {A B : Module}, (∀ f, ∀ a ∈ given A B f, a.says Z W A) → Fine W A → Fine W B → Pairwise check A B →
    RefinesFrom (fun f as m => Z f as m ∧ inner A B f = false) W A B

def Stage.under (s : Stage) (Z : Starts) (W : World) (A B : Module) : Prop := ∀ f, ∀ a ∈ s.given A B f, a.says Z W A

def Stage.of (name : String) (check : Check)
    (sound : ∀ {W : World} {A B : Module}, Fine W A → Fine W B → Pairwise check A B → Refines W A B) : Stage :=
  ⟨name, check, fun _ _ _ => [], fun _ _ _ => false, fun _ hA hB h => (sound hA hB h).from_ fun _ _ _ _ => trivial⟩

structure Stage.Plain (s : Stage) : Prop where
  given : ∀ A B f, s.given A B f = []
  inner : ∀ A B f, s.inner A B f = false

theorem Stage.of_plain {name : String} {check : Check}
    {sound : ∀ {W : World} {A B : Module}, Fine W A → Fine W B → Pairwise check A B → Refines W A B} :
    (Stage.of name check sound).Plain := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem Stage.Plain.under {s : Stage} (p : s.Plain) (Z : Starts) (W : World) (A B : Module) : s.under Z W A B := by
  intro f a h
  rw [p.given] at h
  cases h

theorem Stage.Plain.sound {s : Stage} (p : s.Plain) {W : World} {A B : Module} (hA : Fine W A) (hB : Fine W B)
    (h : Pairwise s.check A B) : Refines W A B :=
  (s.sound (Z := fun _ _ _ => True) (p.under _ W A B) hA hB h).on fun f _ _ _ => ⟨trivial, p.inner A B f⟩

def Chain : List Stage → List Module → Prop
  | [], [_] => True
  | s :: ss, A :: B :: Ms => Pairwise s.check A B ∧ Chain ss (B :: Ms)
  | _, _ => False

def Under (Z : Starts) (W : World) : List Stage → List Module → Prop
  | s :: ss, A :: B :: Ms => s.under Z W A B ∧ Under Z W ss (B :: Ms)
  | _, _ => True

def Inner : List Stage → List Module → FnId → Prop
  | s :: ss, A :: B :: Ms, f => s.inner A B f = true ∨ Inner ss (B :: Ms) f
  | _, _, _ => False

theorem Under.plain {Z : Starts} {W : World} : ∀ {ss : List Stage}, (∀ s ∈ ss, s.Plain) → ∀ Ms, Under Z W ss Ms
  | [], _, _ => trivial
  | _ :: _, _, [] => trivial
  | _ :: _, _, [_] => trivial
  | s :: _, h, A :: B :: Ms => ⟨(h s (by simp)).under Z W A B, Under.plain (fun t ht => h t (by simp [ht])) (B :: Ms)⟩

theorem Inner.plain {f : FnId} : ∀ {ss : List Stage}, (∀ s ∈ ss, s.Plain) → ∀ Ms, ¬ Inner ss Ms f
  | [], _, _ => fun h => h
  | _ :: _, _, [] => fun h => h
  | _ :: _, _, [_] => fun h => h
  | s :: _, h, A :: B :: Ms => fun k => k.elim (fun e => by rw [(h s (by simp)).inner] at e; cases e)
      (Inner.plain (fun t ht => h t (by simp [ht])) (B :: Ms))

theorem Chain.sound {Z : Starts} {W : World} : ∀ {ss : List Stage} {A : Module} {Ms : List Module}, Under Z W ss (A :: Ms) →
    (∀ M ∈ A :: Ms, Fine W M) → Chain ss (A :: Ms) →
    RefinesFrom (fun f as m => Z f as m ∧ ¬ Inner ss (A :: Ms) f) W A ((A :: Ms).getLast (by simp))
  | [], A, [], _, _, _ => .refl _ W A
  | s :: ss, A, B :: Ms, ⟨g, gs⟩, hf, ⟨h, k⟩ => by
    have h1 := s.sound g (hf A (by simp)) (hf B (by simp)) h
    have h2 := Chain.sound gs (fun M hM => hf M (by simp [List.mem_cons.mp hM])) k
    have h3 := (h1.fewer fun f as m (n : Z f as m ∧ ¬ Inner (s :: ss) (A :: B :: Ms) f) =>
      ⟨n.1, Bool.eq_false_iff.mpr fun i => n.2 (.inl i)⟩).trans
      (h2.fewer fun f as m (n : Z f as m ∧ ¬ Inner (s :: ss) (A :: B :: Ms) f) => ⟨n.1, fun i => n.2 (.inr i)⟩)
    simpa using h3

theorem Report.sound {Z : Starts} {W : World} {r : Report} {ss : List Stage} {A : Module} {Ms : List Module}
    (g : Under Z W ss (r.texts 0 A Ms)) (hf : ∀ M ∈ r.texts 0 A Ms, Fine W M) (hc : Chain ss (r.texts 0 A Ms)) :
    RefinesFrom (fun f as m => Z f as m ∧ ¬ Inner ss (r.texts 0 A Ms) f) W A (r.last A Ms) := by
  unfold Report.last
  cases Ms with
  | nil => exact .refl _ W A
  | cons B Ms => exact Chain.sound g hf hc

theorem Report.plain_sound {W : World} {r : Report} {ss : List Stage} (p : ∀ s ∈ ss, s.Plain) {A : Module} {Ms : List Module}
    (hf : ∀ M ∈ r.texts 0 A Ms, Fine W M) (hc : Chain ss (r.texts 0 A Ms)) : Refines W A (r.last A Ms) :=
  (Report.sound (Z := fun _ _ _ => True) (.plain p _) hf hc).on fun _ _ _ _ => ⟨trivial, Inner.plain p _⟩

end Ir

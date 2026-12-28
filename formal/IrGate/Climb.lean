import IrElide.Watch
import IrGate.Rest
set_option autoImplicit false

namespace Ir.Gate

def Near (chk : Check) : Prop := ∀ A B C f, B.tab = C.tab → B.fn? f = C.fn? f → chk A B f = chk A C f

structure Kin (s r : Stage) : Prop where
  near : Near s.check
  far : Near r.check
  over : ∀ A B f, s.check A B f = .ok () → r.check A B f = .ok ()
  bare : ∀ A B f, s.check A B f = .ok () → r.given A B f = []

structure Rung where
  plain : Stage
  wide : Stage
  kin : Option (PLift (Kin plain wide)) := none
  ready : Bool := true
  lean : Option (PLift (∀ A B f, wide.check A B f = .ok () → wide.given A B f = [] → plain.check A B f = .ok ())) := none
  first : Bool := false
  owns : Option (PLift (∀ A B f, wide.inner A B f = true → Elide.begins A f = false ∧ ∃ q, wide.given A B q ≠ [])) := none

def Stage.called (s : Stage) (name : String) : Stage := { s with name }

def Rung.called (r : Rung) (name : String) : Rung :=
  ⟨Stage.called r.plain name, Stage.called r.wide name, r.kin.map fun ⟨k⟩ => ⟨⟨k.near, k.far, k.over, k.bare⟩⟩, r.ready, r.lean.map fun ⟨n⟩ => ⟨n⟩, r.first, r.owns.map fun ⟨n⟩ => ⟨n⟩⟩

def Rung.at_ (r : Rung) : Bool → Stage
  | true => r.wide
  | false => r.plain

theorem mix_body {B C : Module} {f : FnId} (h : B.fn? f = C.fn? f) : B.head? f = C.head? f ∧ B.body? f = C.body? f := by
  simp only [Module.head?, Module.body?, h, and_self]

theorem agree_near {chk : Check} (near : Near chk) {A B C : Module} {f : FnId} (tab : B.tab = C.tab) (h : B.fn? f = C.fn? f)
    (k : Pair.Agree chk A B f) : Pair.Agree chk A C f := by
  obtain ⟨h1, h2⟩ := mix_body h
  unfold Pair.Agree at k ⊢
  rw [← h1, ← h2, ← near A B C f tab h]
  exact k

theorem agree_back {chk : Check} {A B : Module} {K : List FnId} {f : FnId} (hs : A.fns.size = B.fns.size) (h : f ∈ K) :
    Pair.Agree chk A (mix A B K) f := by
  have e : (mix A B K).fn? f = A.fn? f := by
    rw [mix_fn]
    by_cases l : f < B.fns.size
    · rw [if_pos l, if_pos h]
    · rw [if_neg l, Module.fn?, Array.getElem?_eq_none (show A.fns.size ≤ f from hs ▸ Nat.le_of_not_lt l)]
      rfl
  first | exact .inl (mix_body e) | exact .inl (mix_body e.symm)

theorem agree_more {chk : Check} (near : Near chk) {A B : Module} {K L : List FnId} (hs : A.fns.size = B.fns.size) (hK : ∀ f ∈ K, f ∈ L)
    {f : FnId} (h : Pair.Agree chk A (mix A B K) f) : Pair.Agree chk A (mix A B L) f := by
  by_cases l : f ∈ L
  · exact agree_back hs l
  · refine agree_near near ((mix_tab ..).trans (mix_tab ..).symm) ?_ h
    simp only [mix_fn, l, show f ∉ K from fun k => l (hK f k)]

theorem Pair.Agree.over {s r : Stage} (h : ∀ A B f, s.check A B f = .ok () → r.check A B f = .ok ()) {A B : Module} {f : FnId}
    (k : Pair.Agree s.check A B f) : Pair.Agree r.check A B f := k.imp_right fun ⟨a, b⟩ => ⟨a, h A B f b⟩

structure Glance (chk : Check) (A B : Module) where
  fn : FnId
  look : Pair.Look
  ms : Nat
  ok : look = Pair.look chk A B fn

def glance (chk : Check) (A B : Module) (f : FnId) : IO (Glance chk A B) := do
  let t ← IO.monoMsNow
  let ⟨l, h⟩ ← IO.lazyPure fun _ => (⟨Pair.look chk A B f, rfl⟩ : { l : Pair.Look // l = Pair.look chk A B f })
  return ⟨f, l, (← IO.monoMsNow) - t, h⟩

def slices {α : Type} (n : Nat) (l : List α) : List (List α) := go (l.length + 1) l
where
  go : Nat → List α → List (List α)
    | 0, _ => []
    | k + 1, l => if l.isEmpty then [] else l.take (max 1 n) :: go k (l.drop (max 1 n))

theorem mem_slices {α : Type} {n : Nat} {x : α} : ∀ (k : Nat) (l : List α), l.length < k → x ∈ l → ∃ p ∈ slices.go n k l, x ∈ p
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, [], _, hx => by cases hx
  | k + 1, a :: l, h, hx => by
    simp only [slices.go, List.isEmpty_cons, Bool.false_eq_true, ite_false]
    rw [← List.take_append_drop (max 1 n) (a :: l)] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨_, List.mem_cons_self, hx⟩
    · obtain ⟨p, hp, hq⟩ := mem_slices k ((a :: l).drop (max 1 n)) (by
        rw [List.length_drop]
        have : 1 ≤ max 1 n := Nat.le_max_left ..
        simp only [List.length_cons] at h ⊢
        omega) hx
      exact ⟨p, List.mem_cons_of_mem _ hp, hq⟩

def everyIn (p : Nat → Bool) (n : Nat) : Bool :=
  ((slices (min 64 (n / 256)) (List.range n)).map fun l => Task.spawn fun _ => l.all p).all Task.get

theorem everyIn_all {p : Nat → Bool} {n : Nat} (h : everyIn p n = true) : ∀ f < n, p f = true := by
  intro f hf
  obtain ⟨l, hl, hx⟩ := mem_slices (n := min 64 (n / 256)) ((List.range n).length + 1) (List.range n) (Nat.lt_succ_self _) (List.mem_range.mpr hf)
  have := List.all_eq_true.mp h _ (List.mem_map.mpr ⟨l, hl, rfl⟩)
  exact List.all_eq_true.mp this f hx

def glances (chk : Check) (A B : Module) (fs : List FnId) : IO (List (Glance chk A B)) := do
  let ts ← (slices (min 64 (fs.length / 256)) fs).mapM fun part => IO.asTask (part.mapM (glance chk A B))
  let ls ← ts.mapM fun t => IO.ofExcept t.get
  return ls.flatten

abbrev Marks := Array Nat

def Marks.Fit (chk : Check) (A C : Module) (m : Marks) : Prop := ∀ f, m.getD f 0 ≠ 0 → Pair.Agree chk A C f

def markOf (w : Bool) : Pair.Look → Nat
  | .absent => 1
  | .same => 2
  | .fits => if w then 4 else 3
  | .refused _ => 0

def Marks.put (w : Bool) (m : Marks) (f : FnId) (l : Pair.Look) : Marks := m.setIfInBounds f (markOf w l)

theorem markOf_good {w : Bool} {l : Pair.Look} (h : markOf w l ≠ 0) : l.good = true := by
  cases l <;> first | rfl | exact absurd rfl h

theorem Marks.getD_set {m : Marks} {f g x : Nat} (h : (m.setIfInBounds f x).getD g 0 ≠ 0) : (g = f ∧ x ≠ 0) ∨ m.getD g 0 ≠ 0 := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds] at h ⊢
  split at h
  · rename_i e
    split at h
    · exact .inl ⟨e.symm, h⟩
    · exact absurd rfl h
  · exact .inr h

theorem Marks.Fit.put {chk : Check} {A C : Module} {m : Marks} (h : m.Fit chk A C) (w : Bool) (x : Glance chk A C) :
    (m.put w x.fn x.look).Fit chk A C := fun g k => by
  rcases Marks.getD_set k with ⟨e, n⟩ | n
  · exact e ▸ Pair.look_agree (x.ok ▸ markOf_good n)
  · exact h g n

theorem Marks.Fit.puts {chk : Check} {A C : Module} (w : Bool) : ∀ (xs : List (Glance chk A C)) {m : Marks}, m.Fit chk A C →
    (xs.foldl (fun m x => m.put w x.fn x.look) m).Fit chk A C
  | [], _, h => h
  | x :: xs, _, h => Marks.Fit.puts w xs (h.put w x)

theorem Marks.Fit.none (chk : Check) (A C : Module) (n : Nat) : Marks.Fit chk A C (Array.replicate n 0) := fun f k => by
  refine absurd ?_ k
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

theorem Marks.Fit.off {chk : Check} {A C : Module} : ∀ (fs : List FnId) {m : Marks}, m.Fit chk A C →
    Marks.Fit chk A C (fs.foldl (fun m f => m.setIfInBounds f 0) m)
  | [], _, h => h
  | f :: fs, _, h => Marks.Fit.off fs fun g k => by
      rcases Marks.getD_set k with ⟨_, k⟩ | k
      · exact absurd rfl k
      · exact h g k

def Marks.left (m : Marks) : List FnId := (List.range m.size).filter fun f => m.getD f 0 == 0

def Marks.tally (m : Marks) : Tally :=
  m.foldl (fun t x => if x == 2 then { t with same := t.same + 1 } else if x ≥ 3 then { t with fits := t.fits + 1 } else t) {}

def Marks.all (m : Marks) (n : Nat) : Bool := (List.range n).all fun f => m.getD f 0 != 0

structure Settled (r : Rung) (k : Nat) (A B : Module) (rs : List Refusal) where
  wide : Bool
  more : List Refusal
  marks : Marks
  rounds : Nat
  slow : List (Nat × FnId)
  stage : ∀ x ∈ more, x.stage = k
  agree : ∀ f, Pair.Agree (r.at_ wide).check A (mix A B ((bare (rs ++ more)).keep k)) f

def holes (A B C : Module) : Bool :=
  (List.range C.fns.size).any fun g => (C.fn? g).isNone && ((A.fn? g).isSome || (B.fn? g).isSome)

def refusedOf (k : Nat) {chk : Check} {A B : Module} (xs : List (Glance chk A B)) : List Refusal :=
  xs.filterMap fun x => match x.look with | .refused w => some ⟨x.fn, k, w⟩ | _ => none

theorem refusedOf_stage {k : Nat} {chk : Check} {A B : Module} {xs : List (Glance chk A B)} : ∀ r ∈ refusedOf k xs, r.stage = k := by
  intro r h
  obtain ⟨x, _, h⟩ := List.mem_filterMap.mp h
  split at h <;> cases h
  rfl

def slowest {chk : Check} {A B : Module} (l : List (Nat × FnId)) (xs : List (Glance chk A B)) : List (Nat × FnId) :=
  xs.foldl (fun l x => if x.ms ≥ 1000 || l.all (·.1 < x.ms) then (x.ms, x.fn) :: l else l) l

structure Going (r : Rung) (k : Nat) (A B : Module) (rs : List Refusal) where
  wide : Bool := false
  more : List Refusal := []
  marks : Marks
  slow : List (Nat × FnId) := []
  stage : ∀ x ∈ more, x.stage = k
  fit : marks.Fit (r.at_ wide).check A (mix A B ((bare (rs ++ more)).keep k))

theorem keep_mono {rs more new : List Refusal} {k : Nat} : ∀ f ∈ (bare (rs ++ more)).keep k, f ∈ (bare (rs ++ (more ++ new))).keep k := by
  intro f h
  simp only [Report.keep, bare, List.mem_map, List.mem_filter, List.mem_append] at h ⊢
  obtain ⟨a, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨a, ⟨h1.elim .inl fun h => .inr (.inl h), h2⟩, h3⟩

def Going.refuse {r : Rung} {k : Nat} {A B : Module} {rs : List Refusal} (hs : A.fns.size = B.fns.size) (g : Going r k A B rs)
    (new : List Refusal) (hn : ∀ x ∈ new, x.stage = k) : Going r k A B rs :=
  match r.kin with
  | some ⟨kin⟩ =>
    { g with
      more := g.more ++ new
      marks := new.foldl (fun m x => m.setIfInBounds x.fn 0) g.marks
      stage := fun x hx => (List.mem_append.mp hx).elim (g.stage x) (hn x)
      fit := by
        have near : Near (r.at_ g.wide).check := by
          cases g.wide with
          | true => exact kin.far
          | false => exact kin.near
        have := Marks.Fit.off (new.map (·.fn)) fun f h => agree_more near hs (keep_mono (new := new)) (g.fit f h)
        rwa [List.foldl_map] at this }
  | none =>
    { g with
      more := g.more ++ new
      marks := .replicate B.fns.size 0
      stage := fun x hx => (List.mem_append.mp hx).elim (g.stage x) (hn x)
      fit := .none _ _ _ _ }

def Going.widen {r : Rung} {k : Nat} {A B : Module} {rs : List Refusal} (g : Going r k A B rs) (h : g.wide = false)
    (xs : List (Glance r.wide.check A (mix A B ((bare (rs ++ g.more)).keep k)))) : Going r k A B rs :=
  match r.kin with
  | some ⟨kin⟩ =>
    { g with
      wide := true
      marks := xs.foldl (fun m x => m.put true x.fn x.look) g.marks
      fit := by
        have old : Marks.Fit r.wide.check A (mix A B ((bare (rs ++ g.more)).keep k)) g.marks := fun f m =>
          Pair.Agree.over kin.over (by have := g.fit f m; rwa [h] at this)
        exact Marks.Fit.puts true xs old }
  | none =>
    { g with
      wide := true
      marks := xs.foldl (fun m x => m.put true x.fn x.look) (.replicate B.fns.size 0)
      fit := by exact Marks.Fit.puts true xs (Marks.Fit.none r.wide.check A _ B.fns.size) }

def settleRung (r : Rung) (k : Nat) (A B : Module) (rs : List Refusal) (hs : A.fns.size = B.fns.size) :
    Nat → Nat → Going r k A B rs → IO (Except Why (Settled r k A B rs))
  | 0, _, _ => return .error .limit
  | n + 1, done, g => do
    let C := mix A B ((bare (rs ++ g.more)).keep k)
    let xs ← glances (r.at_ g.wide).check A C g.marks.left
    let g' : Going r k A B rs := { g with
      marks := xs.foldl (fun m x => m.put g.wide x.fn x.look) g.marks
      slow := slowest g.slow xs
      fit := Marks.Fit.puts g.wide xs g.fit }
    let new := refusedOf k xs
    if new.isEmpty then
      let far := if holes A B C then loose k C else []
      if hl : far = [] then
        if h : g'.marks.all B.fns.size then
          let done := done + 1
          have agree : ∀ f, Pair.Agree (r.at_ g'.wide).check A (mix A B ((bare (rs ++ g'.more)).keep k)) f := fun f => by
            by_cases hf : f < B.fns.size
            · exact g'.fit f (by simpa using List.all_eq_true.mp h f (List.mem_range.mpr hf))
            · exact Pair.outside (hs.trans (mix_size ..).symm) (by rw [mix_size]; exact hf)
          match r.lean, hw : g'.wide with
          | some ⟨n⟩, true =>
            let D := mix A B ((bare (rs ++ g'.more)).keep k)
            if hb : everyIn (fun f => (r.wide.given A D f).isEmpty) B.fns.size = true then
              return .ok ⟨false, g'.more, g'.marks, done, g'.slow, g'.stage, fun f => by
                by_cases hf : f < B.fns.size
                · have := agree f
                  rw [hw] at this
                  exact this.imp_right fun ⟨a, b⟩ => ⟨a, n A D f b (List.isEmpty_iff.mp (everyIn_all hb f hf))⟩
                · exact Pair.outside (hs.trans (mix_size ..).symm) (by rw [mix_size]; exact hf)⟩
            else return .ok ⟨g'.wide, g'.more, g'.marks, done, g'.slow, g'.stage, agree⟩
          | _, _ => return .ok ⟨g'.wide, g'.more, g'.marks, done, g'.slow, g'.stage, agree⟩
        else return .error (.text 1 "a function of a step has no answer")
      else settleRung r k A B rs hs n (done + 1) (g'.refuse hs far fun x hx => by
        dsimp only [far] at hx
        split at hx
        · exact loose_stage hx
        · cases hx)
    else if hw : g'.wide = false then
      let ys ← glances r.wide.check A C (new.map (·.fn))
      if ys.any (·.look.good) then
        let w := g'.widen hw ys
        let w := { w with slow := slowest w.slow ys }
        if r.kin.isSome then
          settleRung r k A B rs hs n (done + 1) (w.refuse hs (refusedOf k ys) refusedOf_stage)
        else settleRung r k A B rs hs n (done + 1) w
      else settleRung r k A B rs hs n (done + 1) (g'.refuse hs new refusedOf_stage)
    else settleRung r k A B rs hs n (done + 1) (g'.refuse hs new refusedOf_stage)

structure Lap where
  marks : Marks
  rounds : Nat
  ms : Nat
  slow : List (Nat × FnId)

structure Climbed (ss : List Rung) (k : Nat) (rs : List Refusal) (A : Module) (Ms : List Module) where
  on : List Nat
  more : List Refusal
  laps : List Lap
  above : ∀ j ∈ on, k ≤ j
  stage : ∀ x ∈ more, k ≤ x.stage
  chain : Chain (mixed on k (ss.map (·.plain)) (ss.map (·.wide))) ((bare (rs ++ more)).texts k A Ms)

theorem mixed_past {on : List Nat} {j : Nat} : ∀ {k : Nat} (ss rs : List Stage), j < k → mixed (j :: on) k ss rs = mixed on k ss rs
  | _, [], _, _ => by simp only [mixed]
  | _, _ :: _, [], _ => by simp only [mixed]
  | k, s :: ss, r :: rs, h => by
    have : (k ∈ j :: on) = (k ∈ on) := by simp [show k ≠ j by omega]
    have rest := mixed_past (on := on) (j := j) (k := k + 1) ss rs (by omega)
    simp only [mixed, this, rest]

def climb (limit : Nat) {T : Tables} : (ss : List Rung) → (k : Nat) → (rs : List Refusal) → (A : Module) → (Ms : List Module) →
    A.tab = T → (∀ M ∈ Ms, M.tab = T) → IO (Except Why (Climbed ss k rs A Ms))
  | [], _, rs, _, [], _, _ => return .ok ⟨[], [], [], by simp, by simp, trivial⟩
  | r :: ss, k, rs, A, B :: Ms, ha, ht =>
    if hs : A.fns.size = B.fns.size then do
      let t ← IO.monoMsNow
      match ← settleRung r k A B rs hs limit 0 { wide := r.first, marks := .replicate B.fns.size 0, stage := by simp, fit := .none _ _ _ _ } with
      | .error w => return .error w
      | .ok x =>
        let took := (← IO.monoMsNow) - t
        let hb : B.tab = T := ht B (by simp)
        match ← climb limit ss (k + 1) (rs ++ x.more) (mix A B ((bare (rs ++ x.more)).keep k)) Ms ((mix_tab ..).trans hb)
            fun M hM => ht M (by simp [hM]) with
        | .error w => return .error w
        | .ok y => return .ok {
            on := if x.wide then k :: y.on else y.on
            more := x.more ++ y.more
            laps := ⟨x.marks, x.rounds, took, x.slow⟩ :: y.laps
            above := by
              intro j hj
              split at hj
              · exact (List.mem_cons.mp hj).elim (fun e => Nat.le_of_eq e.symm) fun h => Nat.le_of_succ_le (y.above j h)
              · exact Nat.le_of_succ_le (y.above j hj)
            stage := fun z hz => (List.mem_append.mp hz).elim (fun h => Nat.le_of_eq (x.stage z h).symm) fun h => Nat.le_of_succ_le (y.stage z h)
            chain := by
              have kept : (bare (rs ++ (x.more ++ y.more))).keep k = (bare (rs ++ x.more)).keep k := by
                rw [← List.append_assoc]; exact keep_more fun z hz => y.stage z hz
              have no : k ∉ y.on := fun h => absurd (y.above k h) (by omega)
              have rest : mixed (if x.wide then k :: y.on else y.on) (k + 1) (ss.map (·.plain)) (ss.map (·.wide)) =
                  mixed y.on (k + 1) (ss.map (·.plain)) (ss.map (·.wide)) := by
                split
                · exact mixed_past _ _ (Nat.lt_succ_self k)
                · rfl
              have top : (if k ∈ (if x.wide then k :: y.on else y.on) then r.wide else r.plain) = r.at_ x.wide := by
                cases x.wide <;> simp [no, Rung.at_]
              simp only [List.map_cons, mixed, rest, top]
              show Chain (r.at_ x.wide :: _) (A :: (bare (rs ++ (x.more ++ y.more))).texts (k + 1)
                (mix A B ((bare (rs ++ (x.more ++ y.more))).keep k)) Ms)
              rw [kept, ← List.append_assoc]
              exact chain_cons ⟨ha.trans hb.symm, hs.trans (mix_size ..).symm, x.agree⟩ y.chain }
    else return .error (.text 1 "texts of different size")
  | [], _, _, _, _ :: _, _, _ | _ :: _, _, _, _, [], _, _ => return .error (.text 1 "another number of texts than one more than the steps")

structure Summit (wf : Module → Except Why Unit) (ss : List Rung) (I : Module) (Ms : List Module) where
  on : List Nat
  report : Report
  laps : List Lap
  well : Nat
  holds : Holds wf (mixed on 0 (ss.map (·.plain)) (ss.map (·.wide))) report I Ms

def summit (wf : Module → Except Why Unit) (ss : List Rung) (I : Module) (Ms : List Module) (ht : ∀ M ∈ Ms, M.tab = I.tab) :
    IO (Except Why (Summit wf ss I Ms)) := do
  match ← climb limit ss 0 [] I Ms rfl ht with
  | .error w => return .error w
  | .ok x =>
    let t ← IO.monoMsNow
    let r := bare ([] ++ x.more)
    let ⟨bad, hb⟩ ← IO.lazyPure fun _ => (⟨sick wf (r.texts 0 I Ms), rfl⟩ : { b : Option Why // b = sick wf (r.texts 0 I Ms) })
    match bad, hb with
    | some w, _ => return .error w
    | none, hb =>
      let t' ← IO.monoMsNow
      let all := Tally.all (x.laps.map fun l => l.marks.tally)
      return .ok ⟨x.on, ⟨all.same, all.fits, [] ++ x.more⟩, x.laps, t' - t, .of ⟨sick_none hb.symm, x.chain⟩⟩

end Ir.Gate

import IrMem.SlotCheck
set_option autoImplicit false

namespace Ir.Opt.Slot

def bodySize (b : Option (Array Block)) : Nat := match b with | some bs => (match bs[0]? with | some b => b.insts.size | none => 0) | none => 0

def entrySize (M : Module) (q : FnId) : Nat := match M.fns[q]? with | some (some f) => bodySize f.body | _ => 0

theorem entrySize_eq (M : Module) (q : FnId) : entrySize M q = bodySize (M.body? q) := by
  unfold entrySize Module.body? Module.fn?
  cases M.fns[q]? with
  | none => rfl
  | some f => cases f <;> rfl

def shrinks (A B : Module) (q : FnId) : Bool := entrySize A q != entrySize B q

def among (p : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, i => p i || among p n (i + 1)

theorem among_iff {p : Nat → Bool} : ∀ {n i : Nat}, among p n i = true ↔ ∃ k, i ≤ k ∧ k < i + n ∧ p k = true
  | 0, i => ⟨nofun, fun ⟨k, h1, h2, _⟩ => by omega⟩
  | n + 1, i => by
      unfold among
      rw [Bool.or_eq_true, among_iff]
      constructor
      · rintro (h | ⟨k, h1, h2, h3⟩)
        · exact ⟨i, Nat.le_refl _, by omega, h⟩
        · exact ⟨k, by omega, by omega, h3⟩
      · rintro ⟨k, h1, h2, h3⟩
        by_cases e : k = i
        · subst e; exact .inl h3
        · exact .inr ⟨k, by omega, by omega, h3⟩

def early (A B : Module) (q : FnId) : Bool := among (shrinks A B) q 0

def planOf (A B : Module) (q : FnId) : Plan :=
  match A.body? q, B.body? q with
  | some bs, some ys => match bs[0]? with
    | some b => (guess A.tab.types bs ys b (privates A q)).plan
    | none => Plan.idle
  | _, _ => Plan.idle

def lean (P : Plan) (A B : Module) (q : FnId) : Except Why Unit :=
  match A.body? q, B.body? q with
  | some bs, some ys => match bs[0]? with
    | some b =>
      if bodyOk A P A.tab.types bs ys b (privates A q) then
        if shrinks A B q then
          if early A B q || snug A.tab.types then .ok () else .error (.unsupported "a layout with a part outside its size")
        else .error (.unsupported "a change that takes no slot")
      else .error (.unsupported "a change that is more than a private slot and its stores")
    | none => .error (.unsupported "a function without blocks")
  | _, _ => .error (.unsupported "a function without a body")

def heft (M : Module) (q : FnId) : Nat := ((M.body? q).getD #[]).foldl (fun n b => n + b.insts.size + 1) 1

def laid (M : Module) (q : FnId) : Nat := ((M.block? q 0).map fun b => b.insts.foldl (fun n i => if i.op == .slot then n + 1 else n) 0).getD 0

def crowd : Nat := 4000000

def check : Check := fun A B q =>
  if crowd < laid A q * (heft A q + heft B q) then .error (.unsupported "too many slots in a function of this size") else lean (planOf A B q) A B q

theorem check_lean {A B : Module} {q : FnId} (h : check A B q = .ok ()) : lean (planOf A B q) A B q = .ok () := by
  unfold check at h
  split at h
  · cases h
  · exact h

theorem lean_ok {P : Plan} {A B : Module} {q : FnId} (sane : P.Sane) (h : lean P A B q = .ok ()) :
    ∃ bs ys, A.body? q = some bs ∧ B.body? q = some ys ∧ Erased A B P q ∧ shrinks A B q = true ∧ (early A B q = true ∨ snug A.tab.types = true) := by
  unfold lean at h
  split at h
  · rename_i bs ys ha hb
    split at h
    · rename_i b h0
      split at h
      · rename_i ok
        split at h
        · rename_i sh
          split at h
          · rename_i t; exact ⟨bs, ys, ha, hb, body_erased sane ha hb h0 ok, sh, by simpa using t⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem planOf_sane {A B : Module} {q : FnId} : (planOf A B q).Sane := by
  have idle : Plan.idle.Sane := ⟨fun _ _ _ _ e => e, fun _ _ => rfl⟩
  unfold planOf
  split
  · split
    · exact Guess.sane _
    · exact idle
  · exact idle

theorem shrinks_ne {A B : Module} {q : FnId} (h : shrinks A B q = true) : A.body? q ≠ B.body? q := by
  intro e
  have : entrySize A q = entrySize B q := by rw [entrySize_eq, entrySize_eq, e]
  unfold shrinks at h
  rw [this] at h
  simp at h

variable {A B : Module}

theorem all_snug (p : Pairwise check A B) : ∀ q, shrinks A B q = true → snug A.tab.types = true := by
  intro q
  induction q using Nat.strongRecOn with
  | ind q ih =>
    intro h
    rcases p.2.2 q with ⟨_, e⟩ | ⟨_, k⟩
    · exact absurd e (shrinks_ne h)
    · obtain ⟨_, _, _, _, _, _, t | t⟩ := lean_ok planOf_sane (check_lean k)
      · obtain ⟨j, _, h1, h2⟩ := among_iff.mp t
        exact ih j (by omega) h2
      · exact t

def given (A B : Module) (q : FnId) : List Assumption := if A.body? q = B.body? q then [] else [unseen, spared]

def changed (A B : Module) : Bool := among (shrinks A B) (max A.fns.size B.fns.size) 0

def inner (A B : Module) (q : FnId) : Bool := !Elide.begins A q && changed A B

theorem changed_of {q : FnId} (h : shrinks A B q = true) : changed A B = true := by
  refine among_iff.mpr ⟨q, Nat.zero_le _, ?_, h⟩
  rw [Nat.zero_add]
  refine Classical.byContradiction fun no => shrinks_ne h ?_
  rw [(Pair.past (M := A) (f := q) (by omega)).2, (Pair.past (M := B) (f := q) (by omega)).2]

theorem sober : Sober given inner where
  equal A B f _ h := by unfold given; rw [ite_eq_left h]
  only A B f h := by
    simp only [inner, Bool.and_eq_true] at h
    obtain ⟨q, _, _, k⟩ := among_iff.mp h.2
    exact ⟨q, by unfold given; rw [ite_eq_right (shrinks_ne k)]; simp⟩
  door A B f h := by unfold inner; rw [h]; rfl

def plans (A B : Module) : Plans := fun q => if A.body? q = B.body? q then Plan.idle else planOf A B q

theorem mates (p : Pairwise check A B) (q : FnId) : A.fn? q = none ∨ ∃ x y, Mate A B (plans A B) q x y := by
  cases ha : A.fn? q with
  | none => exact .inl rfl
  | some x =>
    refine .inr ⟨x, ?_⟩
    have hh : A.head? q = some x.head := by simp only [Module.head?, ha, Option.map_some]
    have hb : A.body? q = x.body := by simp only [Module.body?, ha, Option.bind_some]
    have heads : A.head? q = B.head? q := by
      rcases p.2.2 q with ⟨h, _⟩ | ⟨h | h, _⟩
      · exact h
      · rw [hh] at h; cases h
      · exact h
    rw [hh] at heads
    cases hy : B.fn? q with
    | none => simp only [Module.head?, hy, Option.map_none] at heads; cases heads
    | some y =>
      have hc : B.body? q = y.body := by simp only [Module.body?, hy, Option.bind_some]
      simp only [Module.head?, hy, Option.map_some, Option.some.injEq] at heads
      refine ⟨y, ha, hy, heads, ?_⟩
      by_cases same : A.body? q = B.body? q
      · have e : x.body = y.body := by rw [← hb, ← hc, same]
        cases hx : x.body with
        | none => exact .inl ⟨rfl, by rw [← e, hx]⟩
        | some bs => exact .inr ⟨rfl, by rw [← e, hx]; rfl, by unfold plans; rw [ite_eq_left same]; exact idle_erased same⟩
      · rcases p.2.2 q with ⟨_, h⟩ | ⟨_, k⟩
        · exact absurd h same
        · obtain ⟨bs, ys, h1, h2, E, _⟩ := lean_ok planOf_sane (check_lean k)
          exact .inr ⟨by rw [← hb, h1]; rfl, by rw [← hc, h2]; rfl, by unfold plans; rw [ite_eq_right same]; exact E⟩

theorem placed_pick : ∀ {ms : List Bool} {ls : List Lay} {rs : List Region}, Placeds ls rs → Placeds (Slot.pick ms ls) (Slot.pick ms rs)
  | [], _, _, _ => .nil
  | true :: _, _, _, .nil => .nil
  | false :: _, _, _, .nil => .nil
  | true :: ms, _, _, .cons h k => .cons h (placed_pick (ms := ms) k)
  | false :: ms, _, _, .cons _ k => placed_pick (ms := ms) k

theorem pick_sub {α : Type} : ∀ (ms : List Bool) (xs : List α), (Slot.pick ms xs).Sublist xs
  | [], _ => List.nil_sublist _
  | true :: _, [] => List.nil_sublist _
  | false :: _, [] => List.nil_sublist _
  | true :: ms, _ :: xs => (pick_sub ms xs).cons₂ _
  | false :: ms, _ :: xs => (pick_sub ms xs).cons _

theorem starts_less {P : Plan} {q : FnId} {as : List Val} (tab : A.tab = B.tab) (E : Erased A B P q) (h : A.Starts q as) : B.Starts q as := by
  obtain ⟨c, t, ht⟩ := h
  obtain ⟨b, h1, h2, h3⟩ := start_iff.mp ⟨t, ht⟩
  obtain ⟨rs, h3⟩ := Option.isSome_iff_exists.mp h3
  obtain ⟨p1, p2, _⟩ := place_some h3
  have q1 : Placeds (slotLays B.tab.types (P.cut b)) (pick (P.mask b) rs) := by
    rw [← tab, (E.entry b h1).lays]; exact placed_pick p1
  have q2 : Free (pick (P.mask b) rs) (Mem.empty).live := ⟨p2.own.sublist (pick_sub _ _), fun r hr => p2.rest r (pick_mem hr)⟩
  refine ⟨⟨false, (pick (P.mask b) rs).map (·.base), fun _ => 0⟩, start_iff.mpr ⟨P.cut b, by rw [E.blocks, h1]; rfl, by simpa [Plan.cut] using h2, ?_⟩⟩
  rw [place_of q1 q2]; rfl

theorem spare {Z : Starts} {W : World} {A B : Module} (h : RefinesFrom Z W A B) (hA : Fine W A) (d : Nat) (Ms : List Module) (ks : List Nat) :
    RefinesIn Z W d Ms ks A B where
  tab := h.tab
  head := h.head
  starts := h.starts
  run f as m c t As z ha hm hr ht := by
    have zm : Z f as m := Mem.without_nil m ▸ z [] (fun _ h => by cases h)
    obtain ⟨c', s, hs, hf⟩ := h.next hA zm ha (Mem.without_less m As) (Mem.without_ok hm hr) hm ht
    exact ⟨c', s, hs, .of_follows hf _ _⟩

theorem slots_refine {Z Y : Starts} {W : World} {Pl : Plans} (hA : Fine W A) (hB : Fine W B) (tab : A.tab = B.tab) (S : ∀ t, snugAt A.tab.types t = true)
    (mate : ∀ q, A.fn? q = none ∨ ∃ x y, Mate A B Pl q x y) (un : Unseen Z W A) (sp : Spared Z W A)
    (door : ∀ f as m, Y f as m → Elide.atDoor Z A f as m) (d : Nat) : RefinesIn Y W d [A] [most A] A B where
  tab := tab
  head f as m h _ hh := by
    rcases mate f with e | ⟨x, y, e⟩
    · simp only [Module.head?, e] at hh; cases hh
    · simp only [Module.head?, e.left, e.right, e.head, Option.map_some] at hh ⊢; exact hh
  starts f as m _ ha hs := by
    obtain ⟨h, hh, _⟩ := ha
    rcases mate f with e | ⟨x, y, e⟩
    · simp only [Module.head?, e] at hh; cases hh
    · rcases e.body with ⟨b1, _⟩ | ⟨_, _, E⟩
      · obtain ⟨c, t, ht⟩ := hs
        obtain ⟨b, h1, _⟩ := start_iff.mp ⟨t, ht⟩
        simp only [Module.block?, Module.body?, e.left, Option.bind_some, b1] at h1
        cases h1
      · exact starts_less tab E hs
  run f as m c t As z ha hm hr ht := by
    cases hr with
    | cons room out rest =>
      cases rest
      rename_i a
      have hn := Mem.without_ok hm (.cons room (by simp) .nil)
      have st : Elide.atDoor Z A f as (Mem.without m [a]) := door _ _ _ (z [a] fun _ h => h)
      have hs := ht
      unfold start at hs
      split at hs
      · rename_i g m' hg
        cases hs
        have head : ∀ h, A.head? f = some h → B.head? f = some h := by
          intro h hh
          rcases mate f with e | ⟨x, y, e⟩
          · simp only [Module.head?, e] at hh; cases hh
          · simp only [Module.head?, e.left, e.right, e.head, Option.map_some] at hh ⊢; exact hh
        have hb : ArgsOk B f as := by
          obtain ⟨x, hx, hl, hv⟩ := ha
          exact ⟨x, head x hx, hl, tab ▸ hv⟩
        have E : Erased A B (Pl f) f := by
          obtain ⟨h, hh, _⟩ := ha
          rcases mate f with e | ⟨x, y, e⟩
          · simp only [Module.head?, e] at hh; cases hh
          · rcases e.body with ⟨_, b2⟩ | ⟨_, _, E⟩
            · obtain ⟨b, h1, _⟩ := enter_go hg
              simp only [Module.block?, Module.body?, e.right, Option.bind_some, b2] at h1
              cases h1
            · exact E
        have S : Setup Z W A B Pl a d := ⟨hA, hB, tab, S, mate, room.size, un, sp⟩
        have shy : Shy (sheds A Pl []) a (Mem.without m [a]) m := by
          refine ⟨?_, fun p hp => by (cases hp), ⟨room.live, room.heap, Nat.zero_le _, room.paged, room.empty⟩, fun h => ?_⟩
          · rw [show sheds A Pl [] = [] from rfl, Mem.close_nil]; exact Mem.without_less m _
          · have := (List.mem_filter.mp h).2
            simp at this
        have none_ : ∀ n : Mem, Owns (slotsOf []) n n := fun n => ⟨fun x _ => by simp [slotsOf], fun x h => (by cases h), fun x h => (by cases h), .nil⟩
        obtain ⟨ws, f', w1, w2, w3, w4, w5⟩ := enter_core S (fs := []) (gs := []) (x := .none) (y := .none) .nil shy (none_ _) (none_ _) hn hm (Nat.zero_le _) E trivial hg
        have hs : start A ⟨false, ws, c.fill⟩ f as (Mem.without m [a]) = some ⟨[f'], (Mem.without m [a]).open f'.slots⟩ := by unfold start; rw [w1]
        refine ⟨_, _, hs, ?_⟩
        have deep : ∀ tr, Way W A ⟨[f'], (Mem.without m [a]).open f'.slots⟩ d tr → Deep W [A] f as m [a] d tr := fun tr ⟨tr', s', h1, h2, h3⟩ =>
          ⟨A, by simp, _, [a], _, s', tr', fun _ h => h, hs, h2, h1, h3⟩
        by_cases one : 1 ≤ d
        · have rel : Rel Z W A B Pl a d ⟨[f'], (Mem.without m [a]).open f'.slots⟩ ⟨[g], m'⟩ :=
            ⟨⟨w2, w3, ⟨_, w4⟩, ⟨_, w5⟩, one⟩, ⟨f, as, _, _, _, [], st, ha, hn, hs, .here _⟩, ⟨f, as, m, c, _, [], hb, hm, ht, .here _⟩⟩
          exact ((sim S (answers S)).follows rel).widen deep
        · have x : ∀ tr, Deep W [A] f as m [a] d tr := fun tr => deep tr ⟨[], _, List.nil_prefix, .here _, by simp only [List.length_singleton]; omega⟩
          exact ⟨fun tr _ _ => .inr (.inr (x tr)), fun tr _ _ => .inr (.inr (x tr)), fun tr _ _ _ _ => .inr (.inr (x tr)),
            fun tr _ _ _ => .inr (.inr (x tr)), fun es _ => .inr ⟨0, .inr (x _)⟩⟩
      · cases hs

theorem stage_sound {Z : Starts} {W : World} {A B : Module} (g : ∀ f, ∀ a ∈ given A B f, a.says Z W A) (hA : Fine W A) (hB : Fine W B)
    (p : Pairwise check A B) (d : Nat) : RefinesIn (fun f as m => Z f as m ∧ inner A B f = false) W d [A] [most A] A B := by
  by_cases any : ∃ q, shrinks A B q = true
  · obtain ⟨q, hq⟩ := any
    have both : given A B q = [unseen, spared] := by unfold given; rw [ite_eq_right (shrinks_ne hq)]
    refine slots_refine hA hB p.1 (snug_all (all_snug p q hq)) (mates p) (g q unseen (by rw [both]; simp)) (g q spared (by rw [both]; simp)) (fun f as m y => ⟨y.1, ?_⟩) d
    have := y.2
    unfold inner at this
    rw [changed_of hq, Bool.and_true] at this
    simpa using this
  · refine spare (RefinesOn.from_ (P := fun _ => True) ?_ fun _ _ _ _ => trivial) hA d _ _
    refine Arms.sound hA hB ⟨p.1, p.2.1, fun f => .inl ((p.2.2 f).resolve_right fun ⟨_, k⟩ => ?_)⟩
    obtain ⟨_, _, _, _, _, sh, _⟩ := lean_ok planOf_sane (check_lean k)
    exact any ⟨f, sh⟩

def stage : RoomStage := ⟨"slot", check, given, inner, stage_sound⟩

def plain : Stage := Arms.stage

theorem slot_goal : SlotGoal check := by
  refine ⟨stage, rfl, sober, fun A B f a h => ?_, fun f => ?_, fun p hp => ?_⟩
  · change a ∈ given A B f at h
    unfold given at h
    split at h
    · cases h
    · simpa using h
  · match f with
    | 0 => decide +kernel
    | f + 1 => rfl
  · cases List.mem_singleton.mp hp
    exact ⟨0, by decide +kernel⟩

end Ir.Opt.Slot

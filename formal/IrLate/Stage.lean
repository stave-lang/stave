import IrLate.Sound
import IrLate.Weave
import IrElide.Wide
import IrMem.Goals
set_option autoImplicit false

namespace Ir.Late

open Elide

def older (x y : Array Block) : Old :=
  let m : Old := x.foldl (fun m b => b.insts.foldl (fun m i => match i.res, i.op with
    | some r, .arith o => if (loosen o).isSome then m.insert r (o, i.site) else m
    | _, _ => m) m) ∅
  if m.isEmpty then ∅ else y.foldl (fun ρ b => b.insts.foldl (fun ρ i => match i.res, i.op with
    | some r, .total t => match m[r]? with
      | some p => if loosen p.1 = some t then ρ.insert r p else ρ
      | none => ρ
    | _, _ => ρ) ρ) ∅

def changes (A B : Module) (f : FnId) : Past :=
  match A.body? f, B.body? f with
  | some x, some y =>
    let old := older x y
    match (one B f ⟨old, []⟩).body? f with
    | some z =>
      let H := Seek.hullsOf (Seek.bareTab A) x
      ⟨old, Seek.backs A (A.alone (one B f ⟨old, []⟩) f) x z H (Seek.flowsOf (Seek.bareTab A) H x)⟩
    | none => ⟨old, []⟩
  | _, _ => {}

def proves (loose : Bool) (A M : Module) (f : FnId) (ρ : Past) (p : Seek.Proof) (wide : Bool) : Bool :=
  p.cert.swaps.isEmpty && Elide.verify loose A M f f p.cert && (wide || p.cert.bare && p.eases.bare) &&
    (ρ.none || easily A (if loose then rowsOf M f else []) f ρ p.eases)

def search (A M : Module) (f : FnId) (ρ : Past) (webs : List Web) (loose wide : Bool) : Except Why Seek.Proof :=
  let N := A.alone M f
  match A.body? f, N.body? f with
  | some x, some y => (Seek.find A N f (if loose then rowsOf M f else []) x y ρ webs wide).map fun p => { p with eases := { p.eases with webs } }
  | _, _ => .error (.unsupported "a function that one of the texts lacks")

def judged (A B : Module) (f : FnId) (wide : Bool) : Except Why Unit :=
  let ρ := changes A B f
  if (A.fn? f).isNone then .error (.unsupported "a function the first text lacks") else
  match search A (one B f ρ) f ρ [] false wide with
  | .ok p => if proves false A (one B f ρ) f ρ p wide then .ok () else .error (.search 0 "the certificate that was found does not pass")
  | .error w => match Weave.retry A (A.alone (one B f ⟨ρ.old, []⟩) f) f ρ with
    | none => .error w
    | some q => match search A (one B f q.1) f q.1 q.2 false wide with
      | .ok p => if proves false A (one B f q.1) f q.1 p wide then .ok () else .error (.search 0 "the certificate that was found does not pass")
      | .error w => .error w

def loosely (A B : Module) (f : FnId) : Bool :=
  let ρ := changes A B f
  (A.fn? f).isSome && ((match search A (one B f ρ) f ρ [] true true with
    | .error _ => false
    | .ok p => proves true A (one B f ρ) f ρ p true && match guardsOf A (A.alone (one B f ρ) f) f with
      | none => false
      | some gs => tight A (one B f ρ) f gs) ||
    match Weave.retry A (A.alone (one B f ⟨ρ.old, []⟩) f) f ρ with
    | none => false
    | some q => match search A (one B f q.1) f q.1 q.2 true true with
      | .error _ => false
      | .ok p => proves true A (one B f q.1) f q.1 p true && match guardsOf A (A.alone (one B f q.1) f) f with
        | none => false
        | some gs => tight A (one B f q.1) f gs)

def okay (A B : Module) (f : FnId) : Bool := (judged A B f false).toBool || (judged A B f true).toBool

def lax (A B : Module) (f : FnId) : Bool := (A.fn? f).isSome && decide (A.body? f ≠ B.body? f) && !okay A B f

def check : Check := fun A B f => match judged A B f false with
  | .ok _ => .ok ()
  | .error w => if (judged A B f true).toBool || loosely A B f then .ok () else .error w

def given (A B : Module) (f : FnId) : List Assumption :=
  if A.head? f = B.head? f ∧ A.body? f = B.body? f then [] else if lax A B f then [held, aimed]
    else if (judged A B f false).toBool then [] else [held]

def judgedBy (A B : Module) (f : FnId) (wide : Bool) (ρ : Past) (r : Thunk (Option (Past × List Web))) : Except Why Unit :=
  if (A.fn? f).isNone then .error (.unsupported "a function the first text lacks") else
  match search A (one B f ρ) f ρ [] false wide with
  | .ok p => if proves false A (one B f ρ) f ρ p wide then .ok () else .error (.search 0 "the certificate that was found does not pass")
  | .error w => match r.get with
    | none => .error w
    | some q => match search A (one B f q.1) f q.1 q.2 false wide with
      | .ok p => if proves false A (one B f q.1) f q.1 p wide then .ok () else .error (.search 0 "the certificate that was found does not pass")
      | .error w => .error w

def looselyBy (A B : Module) (f : FnId) (ρ : Past) (r : Thunk (Option (Past × List Web))) : Bool :=
  (A.fn? f).isSome && ((match search A (one B f ρ) f ρ [] true true with
    | .error _ => false
    | .ok p => proves true A (one B f ρ) f ρ p true && match guardsOf A (A.alone (one B f ρ) f) f with
      | none => false
      | some gs => tight A (one B f ρ) f gs) ||
    match r.get with
    | none => false
    | some q => match search A (one B f q.1) f q.1 q.2 true true with
      | .error _ => false
      | .ok p => proves true A (one B f q.1) f q.1 p true && match guardsOf A (A.alone (one B f q.1) f) f with
        | none => false
        | some gs => tight A (one B f q.1) f gs)

def checkOnce : Check := fun A B f =>
  let ρ := changes A B f
  let r : Thunk (Option (Past × List Web)) := .mk fun _ => Weave.retry A (A.alone (one B f ⟨ρ.old, []⟩) f) f ρ
  match judgedBy A B f false ρ r with
  | .ok _ => .ok ()
  | .error w => if (judgedBy A B f true ρ r).toBool || looselyBy A B f ρ r then .ok () else .error w

@[csimp] theorem check_once : @check = @checkOnce := by
  funext A B f
  unfold check checkOnce judged judgedBy loosely looselyBy
  rfl

def givenOnce (A B : Module) (f : FnId) : List Assumption :=
  if A.head? f = B.head? f ∧ A.body? f = B.body? f then [] else if (judged A B f false).toBool then []
    else if (A.fn? f).isSome && decide (A.body? f ≠ B.body? f) && !(judged A B f true).toBool then [held, aimed] else [held]

@[csimp] theorem given_once : @given = @givenOnce := by
  funext A B f
  unfold given givenOnce lax okay
  cases (judged A B f false).toBool <;> simp

def needy (A B : Module) : Bool := (List.range (max A.fns.size B.fns.size)).any fun f => !(given A B f).isEmpty

def inner (A B : Module) (f : FnId) : Bool := !begins A f && needy A B

section
variable {Z : Starts} {W : World} {A B : Module} {f : FnId}

theorem judged_good {wide : Bool} (h : judged A B f wide = .ok ()) : (A.fn? f).isSome = true ∧ ∃ ρ p, proves false A (one B f ρ) f ρ p wide = true := by
  unfold judged at h
  dsimp only at h
  split at h
  · cases h
  · rename_i has
    refine ⟨Option.isSome_iff_ne_none.mpr fun e => has (by rw [e]; rfl), ?_⟩
    split at h
    · split at h
      · rename_i hv; exact ⟨_, _, hv⟩
      · cases h
    · split at h
      · cases h
      · split at h
        · split at h
          · rename_i hv; exact ⟨_, _, hv⟩
          · cases h
        · cases h

theorem loosely_good (h : loosely A B f = true) : (A.fn? f).isSome = true ∧
    ∃ ρ p gs, proves true A (one B f ρ) f ρ p true = true ∧ tight A (one B f ρ) f gs = true := by
  unfold loosely at h
  dsimp only at h
  rw [Bool.and_eq_true, Bool.or_eq_true] at h
  refine ⟨h.1, ?_⟩
  rcases h.2 with h | h
  · split at h
    · cases h
    · rw [Bool.and_eq_true] at h
      obtain ⟨hv, h⟩ := h
      split at h
      · cases h
      · exact ⟨_, _, _, hv, h⟩
  · split at h
    · cases h
    · split at h
      · cases h
      · rw [Bool.and_eq_true] at h
        obtain ⟨hv, h⟩ := h
        split at h
        · cases h
        · exact ⟨_, _, _, hv, h⟩

open Classical in
noncomputable def moved (A B : Module) (f : FnId) : Past :=
  if A.body? f = B.body? f then {} else
  if h : judged A B f false = .ok () then (judged_good h).2.choose else
  if h : judged A B f true = .ok () then (judged_good h).2.choose else
  if h : loosely A B f = true then (loosely_good h).2.choose else {}

theorem proves_ok (hA : Fine W A) {I : FnId → Bool} {M N : Module} {loose wide : Bool} {ρ : Past} {p : Seek.Proof} (like : Alike M N f) (has : (A.fn? f).isSome = true)
    (hI : I f = loose) (h : proves loose A M f ρ p wide = true) (hw : wide = true → Steady Z W A) :
    (∃ x y bs, Shown I Z W A N f f p.cert x y bs) ∧ Soft I Z W A N ρ f := by
  simp only [proves, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨_, h1⟩, h2⟩, h3⟩ := h
  refine ⟨verify_shown (I := I) (fun _ => hI.symm) (verify_alike like h1) (h2.elim (fun e => .inr (hw e)) fun e => .inl e.1), ?_⟩
  intro s fr a from_ top own owed code
  rcases h3 with h3 | h3
  · simp only [Past.none, Bool.and_eq_true] at h3
    refine ⟨fun r p t _ hs => ?_, fun _ hd => ?_⟩
    · rw [Std.TreeMap.getElem?_of_isEmpty h3.1] at hs; cases hs
    · rw [Past.held, List.isEmpty_iff.mp h3.2] at hd; cases hd
  · refine easily_ok h3 (h2.elim (fun e => .inr (hw e)) fun e => .inl e.2) hA from_ top own ?_ code
    have e : (if loose then rowsOf M f else []) = needs I A N f := by
      unfold needs
      rw [has, hI, like.rows]
      cases loose <;> rfl
    rw [e]; exact owed

theorem moved_plain (ne : A.body? f ≠ B.body? f) (h : judged A B f false = .ok ()) : ∃ p, proves false A (one B f (moved A B f)) f (moved A B f) p false = true := by
  have e : moved A B f = (judged_good h).2.choose := by
    unfold moved
    rw [ite_eq_right ne]
    split
    · rfl
    · rename_i n; exact absurd h n
  rw [e]; exact (judged_good h).2.choose_spec

theorem moved_wide (ne : A.body? f ≠ B.body? f) (h0 : judged A B f false ≠ .ok ()) (h : judged A B f true = .ok ()) :
    ∃ p, proves false A (one B f (moved A B f)) f (moved A B f) p true = true := by
  have e : moved A B f = (judged_good h).2.choose := by
    unfold moved
    rw [ite_eq_right ne]
    split
    · rename_i n; exact absurd n h0
    · rfl
  rw [e]; exact (judged_good h).2.choose_spec

theorem moved_lax (ne : A.body? f ≠ B.body? f) (h0 : judged A B f false ≠ .ok ()) (h1 : judged A B f true ≠ .ok ()) (h : loosely A B f = true) :
    ∃ p gs, proves true A (one B f (moved A B f)) f (moved A B f) p true = true ∧ tight A (one B f (moved A B f)) f gs = true := by
  have e : moved A B f = (loosely_good h).2.choose := by
    unfold moved
    rw [ite_eq_right ne]
    split
    · rename_i n; exact absurd n h0
    · rfl
  rw [e]; exact (loosely_good h).2.choose_spec

theorem soft_same {I : FnId → Bool} {M : Module} (h : A.body? f = B.body? f) : Soft I Z W A M (moved A B f) f := by
  intro s fr a _ _ _ _ _
  rw [moved, ite_eq_left h]
  exact ⟨fun r p t _ hs => by simp at hs, fun _ hd => by cases hd⟩

theorem judged_done (hA : Fine W A) {I : FnId → Bool} {wide : Bool} (ne : A.body? f ≠ B.body? f) (hI : I f = false) (h : judged A B f wide = .ok ())
    (hw : wide = true → Steady Z W A ∧ judged A B f false ≠ .ok ()) : Done I Z W A B (moved A B) f ∧ Soft I Z W A (over B (moved A B)) (moved A B f) f := by
  have has := (judged_good h).1
  have like : Alike (one B f (moved A B f)) (over B (moved A B)) f := one_alike (B := B) (σ := moved A B) f
  obtain ⟨p, hv⟩ : ∃ p, proves false A (one B f (moved A B f)) f (moved A B f) p wide = true := by
    cases wide with
    | false => exact moved_plain ne h
    | true => exact moved_wide ne (hw rfl).2 h
  obtain ⟨⟨x, y, bs, S⟩, soft⟩ := proves_ok (Z := Z) (hA := hA) (W := W) (I := I) like has hI hv fun e => (hw e).1
  exact ⟨.shown hI S, soft⟩

theorem lax_done {I : FnId → Bool} (hA : Fine W A) (ne : A.body? f ≠ B.body? f) (hI : I f = true) (h0 : judged A B f false ≠ .ok ())
    (h1 : judged A B f true ≠ .ok ()) (h : loosely A B f = true) (hw : Steady Z W A) :
    Done I Z W A B (moved A B) f ∧ Soft I Z W A (over B (moved A B)) (moved A B f) f := by
  have like : Alike (one B f (moved A B f)) (over B (moved A B)) f := one_alike (B := B) (σ := moved A B) f
  obtain ⟨p, gs, hv, ht⟩ := moved_lax ne h0 h1 h
  obtain ⟨⟨x, y, bs, S⟩, soft⟩ := proves_ok (Z := Z) (hA := hA) (W := W) (I := I) like (loosely_good h).1 hI hv fun _ => hw
  obtain ⟨h6, h7⟩ := tight_ok hA hw (tight_alike like ht)
  exact ⟨.lax hI S h6 h7, soft⟩

theorem check_has (h : check A B f = .ok ()) : (A.fn? f).isSome = true := by
  refine Classical.byContradiction fun e => ?_
  have e : (A.fn? f).isNone = true := by simpa using e
  have no : ∀ wide, judged A B f wide = .error (.unsupported "a function the first text lacks") := fun wide => by
    unfold judged; dsimp only; rw [ite_eq_left e]
  have no' : loosely A B f = false := by
    unfold loosely; dsimp only; rw [Option.isNone_iff_eq_none.mp e]; rfl
  unfold check at h
  simp only [no, no', Except.toBool, Bool.or_self, Bool.false_eq_true, ite_false, reduceCtorEq] at h

theorem same_or (h : Pairwise check A B) (f : FnId) : (A.head? f = B.head? f ∧ A.body? f = B.body? f) ∨
    (A.head? f = B.head? f ∧ A.body? f ≠ B.body? f ∧ check A B f = .ok ()) := by
  rcases h.2.2 f with e | ⟨e, k⟩
  · exact .inl e
  · have head : A.head? f = B.head? f := e.resolve_left fun n => by
      have := check_has k
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp this
      simp only [Module.head?, hx, Option.map_some] at n
      cases n
    by_cases b : A.body? f = B.body? f
    · exact .inl ⟨head, b⟩
    · exact .inr ⟨head, b, k⟩

theorem keeps (h : Pairwise check A B) (f : FnId) (k : (B.fn? f).isSome = true) : (A.fn? f).isSome = true := by
  rw [head_fn (show A.head? f = B.head? f from (same_or h f).elim (·.1) (·.1))]; exact k

theorem done_wide (hw : Steady Z W A) (hA : Fine W A) (h : Pairwise check A B) (f : FnId) :
    Done (lax A B) Z W A B (moved A B) f ∧ Soft (lax A B) Z W A (over B (moved A B)) (moved A B f) f := by
  rcases same_or h f with ⟨h1, h2⟩ | ⟨_, ne, k⟩
  · exact ⟨.same (by simp [lax, h2]) h1 h2, soft_same h2⟩
  · unfold check at k
    split at k
    · rename_i u h3
      exact judged_done hA (wide := false) ne (by simp [lax, okay, h3, Except.toBool]) h3 fun e => by cases e
    · split at k
      · rename_i w h3 h5
        cases h4 : judged A B f true with
        | ok u => exact judged_done hA (wide := true) ne (by simp [lax, okay, h4, Except.toBool]) h4 fun _ => ⟨hw, by rw [h3]; nofun⟩
        | error w =>
          have hl : loosely A B f = true := by simpa [h4, Except.toBool] using h5
          have has : (A.fn? f).isSome = true := by
            unfold loosely at hl; simp only [Bool.and_eq_true] at hl; exact hl.1
          exact lax_done hA ne (by simp [lax, okay, h4, h3, has, ne, Except.toBool]) (by rw [h3]; nofun) (by rw [h4]; nofun) hl hw
      · cases k

theorem done_plain (hA : Fine W A) (h : Pairwise check A B) (none : ∀ f, given A B f = []) (f : FnId) :
    Done (fun _ => false) Z W A B (moved A B) f ∧ Soft (fun _ => false) Z W A (over B (moved A B)) (moved A B f) f := by
  rcases same_or h f with ⟨h1, h2⟩ | ⟨_, ne, _⟩
  · exact ⟨.same rfl h1 h2, soft_same h2⟩
  · have := none f
    unfold given at this
    rw [ite_eq_right fun e => ne e.2] at this
    split at this
    · cases this
    · split at this
      · rename_i k
        cases h3 : judged A B f false with
        | ok u => exact judged_done hA (wide := false) ne rfl h3 fun e => by cases e
        | error w => rw [h3] at k; cases k
      · cases this

theorem outside {M : Module} (h : ¬ f < M.fns.size) : M.head? f = none ∧ M.body? f = none := by
  have : M.fn? f = none := by
    unfold Module.fn?
    rw [Array.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt h)]; rfl
  exact ⟨by unfold Module.head?; rw [this]; rfl, by unfold Module.body?; rw [this]; rfl⟩

theorem needy_none (h : needy A B = false) (f : FnId) : given A B f = [] := by
  by_cases hf : f < max A.fns.size B.fns.size
  · simp only [needy, List.any_eq_false] at h
    simpa using h f (List.mem_range.mpr hf)
  · obtain ⟨a1, a2⟩ := outside (M := A) (f := f) fun k => hf (Nat.lt_of_lt_of_le k (Nat.le_max_left _ _))
    obtain ⟨b1, b2⟩ := outside (M := B) (f := f) fun k => hf (Nat.lt_of_lt_of_le k (Nat.le_max_right _ _))
    unfold given
    rw [ite_eq_left ⟨a1.trans b1.symm, a2.trans b2.symm⟩]

theorem needy_some (h : needy A B = true) : ∃ f, given A B f ≠ [] := by
  simp only [needy, List.any_eq_true] at h
  obtain ⟨f, _, h⟩ := h
  exact ⟨f, by simpa using h⟩

theorem given_held (h : given A B f ≠ []) : held ∈ given A B f := by
  unfold given at h ⊢
  split
  · rename_i e; rw [ite_eq_left e] at h; exact absurd rfl h
  · rename_i e
    rw [ite_eq_right e] at h
    split
    · simp
    · rename_i e; rw [ite_eq_right e] at h
      split
      · rename_i e; rw [ite_eq_left e] at h; exact absurd rfl h
      · simp

theorem given_lax (h : lax A B f = true) : aimed ∈ given A B f := by
  have ne : A.body? f ≠ B.body? f := by
    simp only [lax, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.2
  unfold given
  rw [ite_eq_right fun e => ne e.2, ite_eq_left h]
  simp

theorem begins_own (h : Done (lax A B) Z W A B (moved A B) f) (hm : begins A f = true) : lax A B f = false := by
  cases h with
  | same h => exact h
  | shown h => exact h
  | lax _ _ closed _ => simp [shut, hm] at closed

theorem sound (g : ∀ f, ∀ a ∈ given A B f, a.says Z W A) (hA : Fine W A) (hB : Fine W B) (h : Pairwise check A B) :
    RefinesFrom (fun f as m => Z f as m ∧ inner A B f = false) W A B := by
  cases hn : needy A B with
  | false =>
    have k := done_plain (Z := fun _ _ _ => True) (W := W) hA h (needy_none hn)
    exact (late_from hA hB h.1 (keeps h) (fun f => (k f).2) (fun f => (k f).1) (fun _ e => by cases e) fun _ _ _ _ => rfl).fewer fun _ _ _ _ => trivial
  | true =>
    obtain ⟨f, hf⟩ := needy_some hn
    have s : Steady (atDoor Z A) W A := g f held (given_held hf)
    have k := done_wide s hA h
    exact (late_from hA hB h.1 (keeps h) (fun f => (k f).2) (fun f => (k f).1) (fun f e => g f aimed (given_lax e))
      fun f _ _ z => begins_own (k f).1 z.2).fewer fun f _ _ z => ⟨z.1, by simpa [inner, hn] using z.2⟩

def stage : Stage := ⟨"late", check, given, inner, sound⟩

theorem sober : Opt.Sober given inner where
  equal A B f h1 h2 := by unfold given; rw [ite_eq_left ⟨h1, h2⟩]
  only A B f h := by
    simp only [inner, Bool.and_eq_true] at h
    exact needy_some h.2
  door A B f h := by simp [inner, h]

end

end Ir.Late

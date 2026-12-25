import IrRun.Examples
set_option autoImplicit false

namespace Ir.Examples

abbrev indirect : Module := calling 2

def f0 (p : Nat) (e : Env) : Frame := ⟨0, 0, p, e, [], .none⟩

def one (x : Val) : Env := bind [(0, 24)] [x] ∅
def two (x y : Val) : Env := bind [(0, 2), (1, 20)] [x, y] ∅

inductive Seen : State → Prop
  | a {x : Val} {m : Mem} : T.ok 24 x → m.Ok → Seen ⟨[f0 0 (one x)], m⟩
  | b {x : Val} {e : Word} {m : Mem} : T.ok 24 x → m.Ok →
      Seen ⟨[⟨2, 0, 0, two (.int 5) (.addr e), [], .reg 1⟩, f0 1 (one x)], m⟩
  | c {x : Val} {m : Mem} : T.ok 24 x → m.Ok → Seen ⟨[f0 1 ((one x).insert 1 (.int 5))], m⟩
  | d {x : Val} {m : Mem} : T.ok 6 x → m.Ok → Seen ⟨[⟨1, 0, 0, bind [(0, 6)] [x] ∅, [], .none⟩], m⟩
  | e {x y : Val} {m : Mem} : T.ok 2 x → T.ok 20 y → m.Ok → Seen ⟨[⟨2, 0, 0, two x y, [], .none⟩], m⟩

theorem open_none (m : Mem) : m.open [] = m := rfl
theorem close_none (m : Mem) : m.close [] = m := by rw [Mem.close_quick]; rfl

theorem fn_val {x : Val} (h : T.ok 24 x) : ∃ w e, x = .code w e := by
  cases x <;> first | exact ⟨_, _, rfl⟩ | (exact absurd h (by decide +kernel)) | skip
  all_goals exact absurd h (by simp [Types.ok, Types.has, Types.depth, T, keys, Types.key])

def ind : Inst := ⟨some 1, .callInd, some 2, [.val 0, .int 5 (some 2)], [some 24, some 2], none⟩

theorem step_call (W : World) (c : Choice) (w e : Word) (m : Mem) :
    step W.toFixed indirect c ⟨[f0 0 (one (.code w e))], m⟩ =
      stepAct indirect c (f0 0 (one (.code w e))) [] m ind (match W.fnAt w with
        | some g => .call g [.int 5, .addr e] false
        | none => .wrong .badFn) := by
  have h : (one (.code w e)).val 0 = .code w e := by simp [one, Ir.bind, Env.val]
  show stepAct indirect c _ [] m ind (act W.toFixed B m c.fill .callInd (some 2) [some 24, some 2] [(one (.code w e)).val 0, .int 5]) = _
  rw [h]
  rfl

theorem fits_two (e : Word) : (head 2 [2, 20] (some 2)).fits T [.int 5, .addr e] (some 2) = true := by
  simp only [Head.fits, takes, head]
  rfl

theorem call_two {W : World} {c : Choice} {w e : Word} {m : Mem} {o : Ir.Out}
    (h : step W.toFixed indirect c ⟨[f0 0 (one (.code w e))], m⟩ = o) :
    o = .next ⟨[⟨2, 0, 0, two (.int 5) (.addr e), [], .reg 1⟩, f0 1 (one (.code w e))], m⟩ ∨
      o = .noChoice ∨ ∃ r, o = .fin r := by
  rw [step_call] at h
  subst h
  cases hg : W.fnAt w with
  | none => exact .inr (.inr ⟨_, rfl⟩)
  | some g =>
    dsimp only [stepAct]
    split
    · exact .inr (.inr ⟨_, rfl⟩)
    · match g with
      | 0 => exact .inr (.inr ⟨_, rfl⟩)
      | 1 => exact .inr (.inr ⟨_, rfl⟩)
      | 2 =>
        show (if (head 2 [2, 20] (some 2)).fits T [.int 5, .addr e] (some 2) = true then _ else _) = _ ∨ _
        rw [ite_eq_left (fits_two e)]
        cases hs : c.slots with
        | nil => left; simp only [enter]; rw [hs]; rfl
        | cons a l => right; left; simp only [enter]; rw [hs]; rfl
      | n + 3 => exact .inr (.inr ⟨_, rfl⟩)

theorem step_b (W : World) (c : Choice) (x : Val) (e : Word) (m : Mem) :
    step W.toFixed indirect c ⟨[⟨2, 0, 0, two (.int 5) (.addr e), [], .reg 1⟩, f0 1 (one x)], m⟩ =
      .next ⟨[f0 1 ((one x).insert 1 (.int 5))], m⟩ := by
  have h : (two (.int 5) (.addr e)).val 0 = .int 5 := by simp [two, Ir.bind, Env.val, Std.TreeMap.getD_insert]
  show Ir.Out.next ⟨[f0 1 (give (one x) (.reg 1) (some ((two (.int 5) (.addr e)).val 0)))], m.close []⟩ = _
  rw [h, close_none]
  rfl

theorem Seen.step {W : World} {s s' : State} {tr : List Event} (h : Seen s) (k : Step W indirect s tr s') : Seen s' := by
  have last : ∀ {s : State} {c : Choice}, (∃ r, Ir.step W.toFixed indirect c s = .fin r) →
      (∀ s', Ir.step W.toFixed indirect c s ≠ .next s') ∧ ∀ o as r, Ir.step W.toFixed indirect c s ≠ .ask o as r := by
    rintro s c ⟨r, h⟩
    exact ⟨fun _ e => (by rw [h] at e; cases e), fun _ _ _ e => (by rw [h] at e; cases e)⟩
  cases h with
  | a hx hm =>
    obtain ⟨w, e, rfl⟩ := fn_val hx
    cases k with
    | silent h =>
      rcases call_two h with h | h | ⟨_, h⟩
      · cases h; exact .b hx hm
      · cases h
      · cases h
    | outside h _ => rcases call_two h with h | h | ⟨_, h⟩ <;> cases h
  | b hx hm =>
    cases k with
    | silent h => rw [step_b] at h; cases h; exact .c hx hm
    | outside h _ => rw [step_b] at h; cases h
  | c hx hm => cases k with
    | silent h => exact absurd h ((last ⟨_, rfl⟩).1 _)
    | outside h _ => exact absurd h ((last ⟨_, rfl⟩).2 _ _ _)
  | d hx hm => cases k with
    | silent h => exact absurd h ((last ⟨_, rfl⟩).1 _)
    | outside h _ => exact absurd h ((last ⟨_, rfl⟩).2 _ _ _)
  | e hx hy hm => cases k with
    | silent h => exact absurd h ((last ⟨_, rfl⟩).1 _)
    | outside h _ => exact absurd h ((last ⟨_, rfl⟩).2 _ _ _)

theorem Seen.runs {W : World} {s s' : State} {tr : List Event} (h : Seen s) (k : Runs W indirect s tr s') : Seen s' := by
  induction k with
  | here => exact h
  | more a _ ih => exact ih (h.step a)

theorem Seen.start {f : FnId} {as : List Val} {m : Mem} {c : Choice} {t : State} (ha : ArgsOk indirect f as) (hm : m.Ok)
    (h : start indirect c f as m = some t) : Seen t := by
  obtain ⟨hd, h1, h2, h3⟩ := ha
  have slots : ∀ {fr : Frame} {m' : Mem} {b : Block} {ps : List (Vid × Ty)}, indirect.block? f 0 = some b → b.params = ps →
      slotLays indirect.tab.types b = [] → enter indirect c f as .none m = .go fr m' →
      ps.length ≤ as.length ∧ fr = ⟨f, 0, 0, bind ps as ∅, [], .none⟩ ∧ m' = m := by
    intro fr m' b ps hb hp hl he
    unfold enter at he
    rw [hb] at he
    simp only [hl, hp] at he
    split at he
    · cases he
    · rename_i hlen
      cases hs : c.slots with
      | nil => rw [hs] at he; cases he; exact ⟨by omega, rfl, rfl⟩
      | cons a l => rw [hs] at he; cases he
  unfold Ir.start at h
  split at h
  · rename_i fr m' he
    cases h
    match f with
    | 0 =>
      cases h1
      obtain ⟨_, rfl, rfl⟩ := slots rfl rfl rfl he
      match as, h2 with
      | [x], _ => exact .a (h3 0 24 x rfl rfl) hm
    | 1 =>
      cases h1
      obtain ⟨_, rfl, rfl⟩ := slots rfl rfl rfl he
      match as, h2 with
      | [x], _ => exact .d (h3 0 6 x rfl rfl) hm
    | 2 =>
      cases h1
      obtain ⟨_, rfl, rfl⟩ := slots rfl rfl rfl he
      match as, h2 with
      | [x, y], _ => exact .e (h3 0 2 x rfl rfl) (h3 1 20 y rfl rfl) hm
    | n + 3 => cases h1
  · cases h

theorem get_put (e : Env) (k : Vid) (x : Val) (v : Vid) : (e.insert k x)[v]? = if v = k then some x else e[v]? := by
  rw [Std.TreeMap.getElem?_insert]
  by_cases h : v = k
  · subst h; simp
  · have : compare k v ≠ .eq := fun e => h (Std.LawfulEqCmp.eq_of_compare e).symm
    simp [h, this]

theorem get_one (x : Val) (v : Vid) : (one x)[v]? = if v = 0 then some x else none := by
  show ((∅ : Env).insert 0 x)[v]? = _
  rw [get_put]
  simp

theorem get_two (x y : Val) (v : Vid) : (two x y)[v]? = if v = 1 then some y else if v = 0 then some x else none := by
  show (((∅ : Env).insert 0 x).insert 1 y)[v]? = _
  rw [get_put, get_put]
  simp

theorem get_after (x y : Val) (v : Vid) : ((one x).insert 1 y)[v]? = if v = 1 then some y else if v = 0 then some x else none := by
  rw [get_put, get_one]

theorem five : T.ok 2 (.int 5) := show T.has T.depth 2 (.int 5) = true by decide +kernel

theorem Seen.fine {s : State} (h : Seen s) : s.mem.Ok ∧ ∀ fr, s.frames.head? = some fr → fr.Fine indirect := by
  cases h with
  | a hx hm =>
    refine ⟨hm, fun fr e => ?_⟩
    cases e
    refine ⟨fun v x t h1 h2 => ?_, fun b v h1 h2 => ?_⟩
    · rw [show (f0 0 (one _)).env = one _ from rfl, get_one] at h1
      split at h1
      · rename_i hv; subst hv; cases h1; cases h2; exact hx
      · cases h1
    · cases h1
      rw [show (f0 0 (one _)).env = one _ from rfl, get_one]
      cases h2 with
      | head => rfl
      | tail _ h => cases h
  | b hx hm =>
    refine ⟨hm, fun fr e => ?_⟩
    cases e
    refine ⟨fun v x t h1 h2 => ?_, fun b v h1 h2 => ?_⟩
    · dsimp only at h1
      rw [get_two] at h1
      split at h1
      · rename_i hv; subst hv; cases h1; cases h2; rfl
      · split at h1
        · rename_i hv; subst hv; cases h1; cases h2; exact five
        · cases h1
    · cases h1
      dsimp only
      rw [get_two]
      cases h2 with
      | head => rfl
      | tail _ h => cases h
  | c hx hm =>
    refine ⟨hm, fun fr e => ?_⟩
    cases e
    refine ⟨fun v x t h1 h2 => ?_, fun b v h1 h2 => ?_⟩
    · rw [show (f0 1 ((one _).insert 1 (.int 5))).env = (one _).insert 1 (.int 5) from rfl, get_after] at h1
      split at h1
      · rename_i hv; subst hv; cases h1; cases h2; exact five
      · split at h1
        · rename_i hv; subst hv; cases h1; cases h2; exact hx
        · cases h1
    · cases h1; cases h2
  | d hx hm =>
    refine ⟨hm, fun fr e => ?_⟩
    cases e
    refine ⟨fun v x t h1 h2 => ?_, fun b v h1 h2 => ?_⟩
    · rw [show (⟨1, 0, 0, bind [(0, 6)] [_] ∅, [], .none⟩ : Frame).env = one _ from rfl, get_one] at h1
      split at h1
      · rename_i hv; subst hv; cases h1; cases h2; exact hx
      · cases h1
    · cases h1; cases h2
  | e hx hy hm =>
    refine ⟨hm, fun fr e => ?_⟩
    cases e
    refine ⟨fun v x t h1 h2 => ?_, fun b v h1 h2 => ?_⟩
    · dsimp only at h1
      rw [get_two] at h1
      split at h1
      · rename_i hv; subst hv; cases h1; cases h2; exact hy
      · split at h1
        · rename_i hv; subst hv; cases h1; cases h2; exact hx
        · cases h1
    · cases h1
      dsimp only
      rw [get_two]
      cases h2 with
      | head => rfl
      | tail _ h => cases h

theorem indirect_fine (W : World) : Fine W indirect :=
  fun _ _ _ _ _ _ _ ha hm hs hr => ((Seen.start ha hm hs).runs hr).fine

end Ir.Examples

import Model

open Model

namespace Boundary

section Imports

open Checked

theorem unconstrained_imports {M : Module} {X : Nat → Pact}
    (h : ∀ g, progAt M g = none → ∀ a v, (X g).post a v) (F : Foreign) : ForeignKeeps M X F :=
  fun g ys v hg _ => h g hg (ys.map seen) (v.map seen)

def u64 : TyRow := ⟨TK_INT, 0, 3⟩
def boolRow : TyRow := ⟨TK_BOOL, 0, 0⟩

def countBody : List Checked.Block := [
  ⟨[0], [⟨.call, [.func 1, .val 0], some 1, none⟩, ⟨.le, [.val 1, .val 0], some 2, none⟩], .cbr (.val 2) 1 [] 2 []⟩,
  ⟨[], [], .ret (some (.val 1))⟩,
  ⟨[], [⟨.call, [.func 2], none, none⟩], .unreachable⟩]

def countModule : Module := {
  fns := [
    { params := [0], ret := some 0, valTy := [0, 0, 1], consts := [], body := some countBody, known := .none },
    { params := [0], ret := some 0, valTy := [], consts := [], body := none, known := .none },
    { params := [], ret := none, valTy := [], consts := [], body := none, known := .ensuresFailed }],
  types := [u64, boolRow],
  cell := none }

def countFn : Checked.Fn :=
  { params := [0], ret := some 0, valTy := [0, 0, 1], consts := [], body := some countBody, known := .none }

def countProg : Prog := ⟨countModule, countFn, countBody⟩

theorem count_prog {g : Nat} {P : Prog} (h : progAt countModule g = some P) : g = 0 ∧ P = countProg := by
  match g, h with
  | 0, h => exact ⟨rfl, (Option.some.inj h).symm⟩
  | 1, h => cases h
  | 2, h => cases h
  | n + 3, h => cases h

inductive CountState (room : Int) : Conf → Prop
  | asking {σ : Env} : σ 0 = some (.int room) → CountState room (.run ⟨0, 0, 0, σ⟩ [])
  | asked {σ : Env} {r : Int} : σ 0 = some (.int room) → σ 1 = some (.int r) → 0 ≤ r →
      CountState room (.run ⟨0, 0, 1, σ⟩ [])
  | compared {σ : Env} {r : Int} : σ 1 = some (.int r) → 0 ≤ r → σ 2 = some (.bool (decide (r ≤ room))) →
      CountState room (.run ⟨0, 0, 2, σ⟩ [])
  | passed {σ : Env} {r : Int} : σ 1 = some (.int r) → 0 ≤ r → r ≤ room → CountState room (.run ⟨0, 1, 0, σ⟩ [])
  | failed {σ : Env} : CountState room (.run ⟨0, 2, 0, σ⟩ [])
  | done {r : Int} : 0 ≤ r → r ≤ room → CountState room (.ret (some (.int r)) [])
  | ended {k : StaveCore.Trap} : CountState room (.trap k)

def Leave (P : Prog) (σ : Env) (B : Checked.Block) (s' : St) : Prop :=
  match B.term with
  | .br t as => Jump P σ t as s'
  | .cbr c t ta f fa => (condVal P.fn σ c = some true ∧ Jump P σ t ta s') ∨ (condVal P.fn σ c = some false ∧ Jump P σ f fa s')
  | .switch _ ts => ∃ t as, (t, as) ∈ ts ∧ Jump P σ t as s'
  | .ret o => ∃ v, evalRet P.fn σ o = some v ∧ s' = .ret v
  | .unreachable => False

theorem step_cases {P : Prog} {C : CallRel} {b i : Nat} {σ : Env} {s' : St} (h : Step P C (.run b i σ) s') :
    ∃ B, P.bs[b]? = some B ∧
      ((∃ I xs, B.insts[i]? = some I ∧ evalArgs P.fn σ I.args = some xs ∧ IStep P C b i σ I xs s') ∨
       (i = B.insts.length ∧ Leave P σ B s')) := by
  generalize hs : St.run b i σ = s at h
  cases h with
  | inst h1 h2 h3 h4 => cases hs; exact ⟨_, h1, .inl ⟨_, _, h2, h3, h4⟩⟩
  | br h1 h2 h3 => cases hs; exact ⟨_, h1, .inr ⟨rfl, by unfold Leave; rw [h2]; exact h3⟩⟩
  | cbrT h1 h2 h3 h4 => cases hs; exact ⟨_, h1, .inr ⟨rfl, by unfold Leave; rw [h2]; exact .inl ⟨h3, h4⟩⟩⟩
  | cbrF h1 h2 h3 h4 => cases hs; exact ⟨_, h1, .inr ⟨rfl, by unfold Leave; rw [h2]; exact .inr ⟨h3, h4⟩⟩⟩
  | sw h1 h2 h3 h4 => cases hs; exact ⟨_, h1, .inr ⟨rfl, by unfold Leave; rw [h2]; exact ⟨_, _, h3, h4⟩⟩⟩
  | ret h1 h2 h3 => cases hs; exact ⟨_, h1, .inr ⟨rfl, by unfold Leave; rw [h2]; exact ⟨_, h3, rfl⟩⟩⟩

theorem inst_step {P : Prog} {C : CallRel} {b i : Nat} {σ : Env} {s' : St} {B : Checked.Block} {I : Inst} {xs : List Val}
    (h : Step P C (.run b i σ) s') (hB : P.bs[b]? = some B) (hI : B.insts[i]? = some I)
    (hx : evalArgs P.fn σ I.args = some xs) : IStep P C b i σ I xs s' := by
  obtain ⟨B', h1, h2⟩ := step_cases h
  rw [hB] at h1; cases h1
  rcases h2 with ⟨I', xs', h3, h4, h5⟩ | ⟨h3, _⟩
  · rw [hI] at h3; cases h3
    rw [hx] at h4; cases h4
    exact h5
  · have := (List.getElem?_eq_some_iff.mp hI).1
    omega

theorem leave_step {P : Prog} {C : CallRel} {b : Nat} {σ : Env} {s' : St} {B : Checked.Block}
    (h : Step P C (.run b B.insts.length σ) s') (hB : P.bs[b]? = some B) : Leave P σ B s' := by
  obtain ⟨B', h1, h2⟩ := step_cases h
  rw [hB] at h1; cases h1
  rcases h2 with ⟨_, _, h3, _⟩ | ⟨_, h4⟩
  · have := (List.getElem?_eq_some_iff.mp h3).1
    omega
  · exact h4

theorem jump_plain {P : Prog} {σ : Env} {t : Nat} {s' : St} {B : Checked.Block} (h : Jump P σ t [] s')
    (hB : P.bs[t]? = some B) (hp : B.params = []) : s' = .run t 0 σ := by
  obtain ⟨B', xs, h1, _, _, h4⟩ := h
  rw [hB] at h1; cases h1
  rw [hp] at h4; exact h4

theorem callAt_args {P : Prog} {f : Frame} {g : Nat} {ys xs : List Val} {B : Checked.Block} {I : Inst} (h : CallAt P f g ys)
    (hB : P.bs[f.blk]? = some B) (hI : B.insts[f.ix]? = some I) (hx : evalArgs P.fn f.env I.args = some xs) :
    instSem P.M P.fn I xs = .call g ys := by
  obtain ⟨B', I', xs', h1, h2, h3, h4⟩ := h
  rw [hB] at h1; cases h1
  rw [hI] at h2; cases h2
  rw [hx] at h3; cases h3
  exact h4

theorem callAt_end {P : Prog} {f : Frame} {g : Nat} {ys : List Val} {B : Checked.Block} (h : CallAt P f g ys)
    (hB : P.bs[f.blk]? = some B) : f.ix < B.insts.length := by
  obtain ⟨B', I', xs', h1, h2, _⟩ := h
  rw [hB] at h1; cases h1
  exact (List.getElem?_eq_some_iff.mp h2).1

theorem int_ok {P : Prog} {v t : Nat} {x : Val} (h : BindOk P v x) (ht : P.fn.valTy[v]? = some t)
    (hr : P.M.types[t]? = some u64) : ∃ z, x = .int z ∧ 0 ≤ z := by
  obtain ⟨t', h1, h2⟩ := h
  rw [ht] at h1; cases h1
  unfold ValOk at h2
  rw [hr] at h2
  obtain ⟨z, hz, hin, _⟩ := h2
  exact ⟨z, hz, hin⟩

theorem count_enter {room : Int} {f₀ : Frame} (h : Enter countModule 0 [.int room] f₀) :
    CountState room (.run f₀ []) := by
  obtain ⟨P, args, hP, ha, hi, h1, h2, h3⟩ := h
  obtain ⟨_, rfl⟩ := count_prog hP
  obtain ⟨B, hB, hlen, _, hσ⟩ := hi
  cases hB
  obtain ⟨fn, blk, ix, σ⟩ := f₀
  cases h1; cases h2; cases h3
  match args, ha with
  | [x], ha =>
    have hx : x = .int room := by
      cases x <;> simp [seen] at ha ⊢
      exact ha
    subst hx
    have : σ 0 = some (.int room) := by
      show σ 0 = _
      rw [show σ = _ from hσ]; rfl
    exact .asking this

theorem count_move {F : Foreign} {room : Int} {c c' : Conf} {e : Option Event} (h : CountState room c)
    (hm : Move countModule F c e c') : CountState room c' := by
  cases h with
  | asking h0 =>
    rename_i σ
    have hx : evalArgs countFn σ [.func 1, .val 0] = some [.fn 1, .int room] := by simp [evalArgs, evalO, h0]
    have hsem : instSem countModule countFn ⟨.call, [.func 1, .val 0], some 1, none⟩ [.fn 1, .int room] = .call 1 [.int room] := rfl
    cases hm with
    | inner hP hn _ =>
      obtain ⟨_, rfl⟩ := count_prog hP
      exact absurd ⟨_, _, _, rfl, rfl, hx, hsem⟩ (hn 1 [.int room])
    | enter hP hc he =>
      obtain ⟨_, rfl⟩ := count_prog hP
      have := callAt_args hc rfl rfl hx
      rw [show instSem countProg.M countProg.fn _ _ = _ from hsem] at this
      cases this
      obtain ⟨P', _, hP', _⟩ := he
      cases hP'
    | foreign hP hc hg hF hr =>
      obtain ⟨_, rfl⟩ := count_prog hP
      obtain ⟨B, I, hB, hI, hr⟩ := hr
      cases hB; cases hI
      obtain ⟨x, _, hb, rfl⟩ := hr
      obtain ⟨z, hz, h0z⟩ := int_ok hb rfl rfl
      exact .asked (r := z) h0 (by rw [← hz]; rfl) h0z
    | foreignTrap => exact .ended
  | asked h0 h1 hr =>
    rename_i σ r
    have hx : evalArgs countFn σ [.val 1, .val 0] = some [.int r, .int room] := by simp [evalArgs, evalO, h0, h1]
    have hsem : instSem countModule countFn ⟨.le, [.val 1, .val 0], some 2, none⟩ [.int r, .int room] =
      .val (.bool (decide (r ≤ room))) := rfl
    cases hm with
    | inner hP _ hs =>
      obtain ⟨_, rfl⟩ := count_prog hP
      have hi := inst_step hs.1 rfl rfl hx
      cases hi with
      | val hv hre _ =>
        rw [show instSem countProg.M countProg.fn _ _ = _ from hsem] at hv
        cases hv; cases hre
        exact .compared (r := r) h1 hr rfl
      | unit _ hre => cases hre
      | trap => exact .ended
      | anyVal hv => cases hv
      | anyUnit hv => cases hv
      | anyTrap => exact .ended
      | callVal hv => cases hv
      | callUnit hv => cases hv
      | callTrap => exact .ended
    | enter hP hc _ =>
      obtain ⟨_, rfl⟩ := count_prog hP
      cases callAt_args hc rfl rfl hx
    | foreign hP hc =>
      obtain ⟨_, rfl⟩ := count_prog hP
      cases callAt_args hc rfl rfl hx
    | foreignTrap => exact .ended
  | compared h1 hr h2 =>
    rename_i σ r
    cases hm with
    | inner hP _ hs =>
      obtain ⟨_, rfl⟩ := count_prog hP
      rcases leave_step (B := countBody[0]) hs.1 rfl with ⟨hc, hj⟩ | ⟨_, hj⟩
      · rw [jump_plain hj rfl rfl]
        have hle : r ≤ room := by simpa [condVal, h2] using hc
        exact .passed h1 hr hle
      · rw [jump_plain hj rfl rfl]
        exact .failed
    | enter hP hc _ =>
      obtain ⟨_, rfl⟩ := count_prog hP
      exact absurd (callAt_end hc rfl) (Nat.lt_irrefl 2)
    | foreign hP hc =>
      obtain ⟨_, rfl⟩ := count_prog hP
      exact absurd (callAt_end hc rfl) (Nat.lt_irrefl 2)
    | foreignTrap => exact .ended
  | passed h1 hr hle =>
    rename_i σ r
    cases hm with
    | inner hP _ hs =>
      obtain ⟨_, rfl⟩ := count_prog hP
      obtain ⟨v, hv, rfl⟩ := leave_step (B := countBody[1]) hs.1 rfl
      have : v = some (.int r) := by simpa [evalRet, evalO, h1] using hv.symm
      subst this
      exact .done hr hle
    | enter hP hc _ =>
      obtain ⟨_, rfl⟩ := count_prog hP
      exact absurd (callAt_end hc rfl) (Nat.lt_irrefl 0)
    | foreign hP hc =>
      obtain ⟨_, rfl⟩ := count_prog hP
      exact absurd (callAt_end hc rfl) (Nat.lt_irrefl 0)
    | foreignTrap => exact .ended
  | failed =>
    rename_i σ
    have hx : evalArgs countFn σ [.func 2] = some [.fn 2] := rfl
    have hsem : instSem countModule countFn ⟨.call, [.func 2], none, none⟩ [.fn 2] = .trap .contract := rfl
    cases hm with
    | inner hP _ hs =>
      obtain ⟨_, rfl⟩ := count_prog hP
      have hi := inst_step hs.1 rfl rfl hx
      cases hi with
      | trap => exact .ended
      | val hv => cases hv
      | unit hv => cases hv
      | anyVal hv => cases hv
      | anyUnit hv => cases hv
      | anyTrap => exact .ended
      | callVal hv => cases hv
      | callUnit hv => cases hv
      | callTrap => exact .ended
    | enter hP hc _ =>
      obtain ⟨_, rfl⟩ := count_prog hP
      cases callAt_args hc rfl rfl hx
    | foreign hP hc =>
      obtain ⟨_, rfl⟩ := count_prog hP
      cases callAt_args hc rfl rfl hx
    | foreignTrap => exact .ended
  | done h0 h1 => cases hm
  | ended => cases hm

theorem count_reach {F : Foreign} {room : Int} {c₀ c : Conf} {tr : List Event} (h₀ : CountState room c₀)
    (h : MReach 3 countModule F c₀ tr c) : CountState room c := by
  induction h with
  | init => exact h₀
  | step _ hm ih => exact count_move ih hm.1

theorem tested_import_bounded (F : Foreign) {room : Int} {f₀ : Frame} (h₀ : Enter countModule 0 [.int room] f₀)
    {tr : List Event} {v : Option Val} (hr : MReach 3 countModule F (.run f₀ []) tr (.ret v [])) :
    ∃ r, v = some (.int r) ∧ 0 ≤ r ∧ r ≤ room := by
  cases count_reach (count_enter h₀) hr with
  | done h1 h2 => exact ⟨_, rfl, h1, h2⟩

theorem int_fits {t : Nat} {z : Int} {M : Module} (hr : M.types[t]? = some u64) (h : 0 ≤ z) (h' : z ≤ 2 ^ 64 - 1) :
    ValOk M t (.int z) := by
  unfold ValOk
  rw [hr]
  exact ⟨z, rfl, h, h'⟩

def seven : Foreign := fun _ _ a => a = .ret (some (.int 7))

def roomEnv : Env := upd (fun _ => none) 0 (some (.int 10))

def answerEnv : Env := upd roomEnv 1 (some (.int 7))

def testEnv : Env := upd answerEnv 2 (some (.bool true))

theorem room_enters : Enter countModule 0 [.int 10] ⟨0, 0, 0, roomEnv⟩ := by
  refine ⟨countProg, [.int 10], rfl, rfl, ⟨countBody[0], rfl, ⟨rfl, ?_⟩, ?_, rfl⟩, rfl, rfl, rfl⟩
  · intro i p x h1 h2
    match i, h1, h2 with
    | 0, h1, h2 =>
      cases h1; cases h2
      exact ⟨0, rfl, int_fits rfl (by decide) (by decide)⟩
    | i + 1, h1, _ => simp [countBody] at h1
  · intro i p x h1 h2 t ht hf
    match i, h1, h2 with
    | 0, h1, h2 =>
      cases h1; cases ht
      exact absurd hf (by decide)
    | i + 1, h1, _ => simp [countBody] at h1

theorem envs_named : (∀ v x, roomEnv v = some x → Named 3 x) ∧ (∀ v x, answerEnv v = some x → Named 3 x) ∧
    (∀ v x, testEnv v = some x → Named 3 x) := by
  have h : ∀ {σ : Env} {k : Nat} {y : Val}, (∀ v x, σ v = some x → Named 3 x) → Named 3 y →
      ∀ v x, upd σ k (some y) v = some x → Named 3 x := by
    intro σ k y h1 h2 v x hx
    unfold upd at hx
    split at hx
    · cases hx; exact h2
    · exact h1 v x hx
  have h0 : ∀ v x, roomEnv v = some x → Named 3 x := h (fun _ _ hx => by cases hx) (fun _ hx => by cases hx)
  have h1 : ∀ v x, answerEnv v = some x → Named 3 x := h h0 (fun _ hx => by cases hx)
  exact ⟨h0, h1, h h1 (fun _ hx => by cases hx)⟩

theorem not_call_at {f : Frame} {g : Nat} {ys xs : List Val} {B : Checked.Block} {I : Inst} {P : Prog}
    (hB : P.bs[f.blk]? = some B) (hI : B.insts[f.ix]? = some I) (hx : evalArgs P.fn f.env I.args = some xs)
    (hn : ∀ g ys, instSem P.M P.fn I xs ≠ .call g ys) : ¬ CallAt P f g ys :=
  fun h => hn _ _ (callAt_args h hB hI hx)

theorem seven_moves : ∃ tr, MReach 3 countModule seven (.run ⟨0, 0, 0, roomEnv⟩ []) tr (.ret (some (.int 7)) []) := by
  have hx : evalArgs countFn roomEnv [.func 1, .val 0] = some [.fn 1, .int 10] := rfl
  have h1 : MStep 3 countModule seven (.run ⟨0, 0, 0, roomEnv⟩ []) (some ⟨1, [.int 10], .ret (some (.int 7))⟩)
      (.run ⟨0, 0, 1, answerEnv⟩ []) :=
    ⟨.foreign (P := countProg) rfl ⟨countBody[0], _, _, rfl, rfl, hx, rfl⟩ rfl rfl
      ⟨countBody[0], _, rfl, rfl, .int 7, rfl, ⟨0, rfl, int_fits rfl (by decide) (by decide)⟩, rfl⟩, envs_named.2.1⟩
  have hx2 : evalArgs countFn answerEnv [.val 1, .val 0] = some [.int 7, .int 10] := rfl
  have h2 : MStep 3 countModule seven (.run ⟨0, 0, 1, answerEnv⟩ []) none (.run ⟨0, 0, 2, testEnv⟩ []) :=
    ⟨.inner (P := countProg) (s := .run 0 2 testEnv) rfl
      (fun _ _ => not_call_at (B := countBody[0]) rfl rfl hx2 (fun _ _ h => by cases h))
      ⟨.inst (B := countBody[0]) rfl rfl hx2 (.val rfl rfl ⟨1, rfl, true, rfl⟩), by
        intro b i σ B I n x y t r d hs hB hI hop
        cases hs; cases hB; cases hI; cases hop⟩, envs_named.2.2⟩
  have h3 : MStep 3 countModule seven (.run ⟨0, 0, 2, testEnv⟩ []) none (.run ⟨0, 1, 0, testEnv⟩ []) :=
    ⟨.inner (P := countProg) (s := .run 1 0 testEnv) rfl
      (fun _ _ h => absurd (callAt_end (B := countBody[0]) h rfl) (Nat.lt_irrefl 2))
      ⟨.cbrT (B := countBody[0]) rfl rfl rfl ⟨countBody[1], [], rfl, rfl, ⟨rfl, fun _ _ _ h => by cases h⟩, rfl⟩, by
        intro b i σ B I n x y t r d hs hB hI
        cases hs; cases hB; cases hI⟩, envs_named.2.2⟩
  have h4 : MStep 3 countModule seven (.run ⟨0, 1, 0, testEnv⟩ []) none (.ret (some (.int 7)) []) :=
    ⟨.inner (P := countProg) (s := .ret (some (.int 7))) rfl
      (fun _ _ h => absurd (callAt_end (B := countBody[1]) h rfl) (Nat.lt_irrefl 0))
      ⟨.ret (B := countBody[1]) rfl rfl rfl, by
        intro b i σ B I n x y t r d hs hB hI
        cases hs; cases hB; cases hI⟩, fun x hx => by cases hx; exact fun _ h => by cases h⟩
  exact ⟨_, (((MReach.init.step h1).step h2).step h3).step h4⟩

theorem tested_import_reaches : ∃ (F : Foreign) (f₀ : Frame) (tr : List Event),
    Enter countModule 0 [.int 10] f₀ ∧ MReach 3 countModule F (.run f₀ []) tr (.ret (some (.int 7)) []) := by
  obtain ⟨tr, h⟩ := seven_moves
  exact ⟨seven, _, tr, room_enters, h⟩

end Imports

end Boundary

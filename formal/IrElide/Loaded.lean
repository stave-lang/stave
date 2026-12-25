import IrElide.Stray
set_option autoImplicit false

namespace Ir.Elide.Trial

def tabStat : Tables := { tabShop (some 0) with statics := #[⟨1, "main.S", [(0, [3, 0, 0, 0, 0, 0, 0, 0])], []⟩] }

def user : Array Block := #[⟨[], #[⟨some 0, .staticAddr 0, some 3, [], [], none⟩, ⟨some 1, .cast .exact, some 2, [.val 0], [some 3], none⟩,
  ⟨some 2, .call 1, some 0, [.val 1, .int 1 (some 0)], [some 2, some 0], some 9⟩], .ret (some (.val 2))⟩]

def stat (l : Level) (second : Bool) : Module := ⟨tabStat, l, #[
  some ⟨headFind 0 "main.main" [] 0, [], some user⟩,
  some ⟨headFind 1 "main.reader" [2, 0] 0, [], some (reader [] second)⟩]⟩

def statIn : Module := stat .lowered true
def statOut : Module := stat .checked false

#guard Planted.said (check statIn statOut 1) == "unsupported: a field behind a shared reference that has to stay the same"
#guard Planted.said (wider statIn statOut 1) == "accepted"

def bare : Mem := ⟨∅, [⟨quiet.staticAddr 0, 8, .static⟩], 0⟩

theorem bare_ok : bare.Ok := ⟨List.pairwise_singleton _ _, fun r h => by cases List.mem_singleton.mp h; decide, fun a b h => by
  rw [show bare.byte a = none from Bytes.getElem?_empty _] at h; cases h⟩

theorem unwritten_breaks : ¬ Held (fun _ _ _ => True) quiet statIn :=
  unsteady (f := 0) (as := []) (m := bare) (c := slack 0) (cs := [slack 1, slack 1, slack 1, slack 1, slack 1, slack 2, slack 2, slack 2]) (g := ⟨0, 0, 0⟩)
    ⟨trivial, rfl⟩ ⟨_, rfl, rfl, fun i t v h _ => by cases h⟩ bare_ok (by decide +kernel)

def bss (k : Nat) (e : Env) : Frame := ⟨0, 0, k, e, [], .none⟩
def u1 (b : Word) : Env := (∅ : Env).insert 0 (.addr b)
def u2 (b : Word) : Env := (u1 b).insert 1 (.addr b)

section
variable {W : World} {c : Choice} {m : Mem} {b : Word}

theorem loaded_three (h : statIn.tab.Init W.toFixed m) : Three m (at0 (W.staticAddr 0)) := by
  intro fill
  have key := (h.statics 0 _ rfl).2
  have ex : (List.range 8).map (fun i => m.raw (at0 (W.staticAddr 0)) fill (0 + i)) = [3, 0, 0, 0, 0, 0, 0, 0] := by
    have : (List.range 8).map (fun i => m.raw (at0 (W.staticAddr 0)) fill (0 + i)) = (List.range 8).map fun i => if i = 0 then (3 : UInt8) else 0 := by
      refine List.map_congr_left fun i hi => ?_
      have hi := List.mem_range.mp hi
      have e := key i hi
      have z : at0 (W.staticAddr 0) = W.staticAddr 0 := by simp [at0]
      rw [Nat.zero_add, z]
      unfold Mem.raw
      rw [e]
      have cases8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases cases8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [this]; rfl
  show Val.int ((IT.mk false 64).wrap (nat ((List.range 8).map fun i => m.raw (at0 (W.staticAddr 0)) fill (0 + i)))) = _
  rw [ex]; rfl

abbrev run (W : World) (c : Choice) (fs : List Frame) (m : Mem) : Out := step W.toFixed statIn c ⟨fs, m⟩

theorem run0 : run W c [bss 0 ∅] m = .next ⟨[bss 1 (u1 (W.staticAddr 0))], m⟩ := rfl
theorem run1 : run W c [bss 1 (u1 b)] m = .next ⟨[bss 2 (u2 b)], m⟩ := rfl

theorem run2 : (∃ x, run W c [bss 2 (u2 b)] m = .fin x) ∨ run W c [bss 2 (u2 b)] m = .noChoice ∨
    run W c [bss 2 (u2 b)] m = .next ⟨[red 0 (r0 b), bss 3 (u2 b)], m⟩ := by
  obtain ⟨o, ws, fill⟩ := c
  cases o with
  | true => exact .inl ⟨_, rfl⟩
  | false => cases ws with
    | nil => exact .inr (.inr rfl)
    | cons => exact .inr (.inl rfl)

theorem get0 {fs : List Frame} : run W c (red 0 (r0 b) :: fs) m = .next ⟨red 1 (r1 b) :: fs, m⟩ := rfl
theorem get2 {fs : List Frame} : run W c (red 2 (r2 b) :: fs) m = .next ⟨red 3 (r2 b) :: fs, m⟩ := rfl
theorem get3 {fs : List Frame} : run W c (red 3 (r2 b) :: fs) m = .next ⟨red 4 (r4 b) :: fs, m⟩ := rfl
theorem get5 {fs : List Frame} : run W c (red 5 (r5 b) :: fs) m = .next ⟨red 6 (r5 b) :: fs, m⟩ := rfl
theorem get6 {env : Env} : run W c [red 6 (r5 b), bss 3 env] m = .next ⟨[bss 3 (env.insert 2 (.int 1))], m.close []⟩ := rfl
theorem get7 {env : Env} : ∃ x, run W c [bss 3 env] m = .fin x := ⟨_, rfl⟩

theorem get1 {fs : List Frame} (h : Three m (at0 b)) : (∃ w, run W c (red 1 (r1 b) :: fs) m = .fin (.wrong w)) ∨
    run W c (red 1 (r1 b) :: fs) m = .next ⟨red 2 (r2 b) :: fs, m⟩ := by
  have e : run W c (red 1 (r1 b) :: fs) m = stepAct statIn c (red 1 (r1 b)) fs m (loads 3 2) (loadAt tyShop m c.fill (at0 b) 0) := rfl
  rw [e]; unfold loadAt
  split
  · exact .inl ⟨_, rfl⟩
  · rw [h c.fill]; exact .inr rfl

theorem get4 {fs : List Frame} (h : Three m (at0 b)) : (∃ w, run W c (red 4 (r4 b) :: fs) m = .fin (.wrong w)) ∨
    run W c (red 4 (r4 b) :: fs) m = .next ⟨red 5 (r5 b) :: fs, m⟩ := by
  have e : run W c (red 4 (r4 b) :: fs) m = stepAct statIn c (red 4 (r4 b)) fs m (loads 5 4) (loadAt tyShop m c.fill (at0 b) 0) := rfl
  rw [e]; unfold loadAt
  split
  · exact .inl ⟨_, rfl⟩
  · rw [h c.fill]; exact .inr rfl

inductive Still (b : Word) : State → List Seen → Prop
  | early {k env m e} : (k, env) ∈ [(0, (∅ : Env)), (1, u1 b), (2, u2 b)] → Three m (at0 b) → Quiet e → Still b ⟨[bss k env], m⟩ [e]
  | reading {k env m e e'} : (k, env) ∈ [(0, r0 b), (1, r1 b), (2, r2 b), (3, r2 b), (4, r4 b), (5, r5 b), (6, r5 b)] →
      Three m (at0 b) → Quiet e → Quiet e' → Still b ⟨[red k env, bss 3 (u2 b)], m⟩ [e, e']
  | done {env m e} : Quiet e → Still b ⟨[bss 3 env], m⟩ [e]

theorem Still.quiet {s : State} {G : List Seen} (h : Still b s G) : ∀ e ∈ G, Quiet e := by
  cases h with
  | early _ _ q => intro e h; cases List.mem_singleton.mp h; exact q
  | reading _ _ q q' =>
    intro e h
    rcases List.mem_cons.mp h with rfl | h
    · exact q
    · cases List.mem_singleton.mp h; exact q'
  | done q => intro e h; cases List.mem_singleton.mp h; exact q

theorem still_step {s t : State} {tr : List Event} {G : List Seen} (h : Still (W.staticAddr 0) s G) (st : Step W statIn s tr t) :
    Still (W.staticAddr 0) t (notes W.toFixed statIn s t G) := by
  have none_ : ∀ {l : List Glance}, l = [] → ∀ x ∈ l, x.got = 3 := fun h x hx => by rw [h] at hx; cases hx
  have done_ : ∀ {o : Out}, (∃ x, o = .fin x) → o = .next t ∨ (∃ q as k, o = .ask q as k) → False := by
    rintro _ ⟨_, rfl⟩ (h | ⟨_, _, _, h⟩) <;> cases h
  have key : ∃ c, step W.toFixed statIn c s = .next t ∨ ∃ q as k, step W.toFixed statIn c s = .ask q as k := by
    cases st with
    | silent h => exact ⟨_, .inl h⟩
    | outside h _ => exact ⟨_, .inr ⟨_, _, _, h⟩⟩
  obtain ⟨c, key⟩ := key
  have next : ∀ {o : State}, step W.toFixed statIn c s = .next o → t = o := by
    intro o e; rw [e] at key; rcases key with h | ⟨_, _, _, h⟩ <;> cases h; rfl
  cases h with
  | early hk h q =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases next run0; exact .early (by simp) h (q.saw (none_ rfl))
    · cases next run1; exact .early (by simp) h (q.saw (none_ rfl))
    · rcases run2 with e | e | e
      · exact (done_ e key).elim
      · rcases key with k | ⟨_, _, _, k⟩ <;> exact absurd (e.symm.trans k) (by simp)
      · cases next e; exact .reading (by simp) h (fun x hx => by cases hx) q
  | reading hk h q q' =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases next get0; exact .reading (by simp) h (q.saw (none_ rfl)) (q'.saw (none_ rfl))
    · rcases get1 h with ⟨w, e⟩ | e
      · exact (done_ ⟨_, e⟩ key).elim
      · cases next e; exact .reading (by simp) h (q.saw (one _)) (q'.saw (one _))
    · cases next get2; exact .reading (by simp) h (q.saw (none_ rfl)) (q'.saw (none_ rfl))
    · cases next get3; exact .reading (by simp) h (q.saw (none_ rfl)) (q'.saw (none_ rfl))
    · rcases get4 h with ⟨w, e⟩ | e
      · exact (done_ ⟨_, e⟩ key).elim
      · cases next e; exact .reading (by simp) h (q.saw (one _)) (q'.saw (one _))
    · cases next get5; exact .reading (by simp) h (q.saw (none_ rfl)) (q'.saw (none_ rfl))
    · cases next get6; exact .done q'
  | done q => exact (done_ get7 key).elim

theorem begins_stat {f : FnId} (h : begins statIn f = true) : f = 0 := by
  match f with
  | 0 => rfl
  | 1 => exact absurd h (by decide +kernel)
  | f + 2 =>
    have e : statIn.head? (f + 2) = none := rfl
    simp only [begins, e, Option.any_none, Bool.or_false] at h
    exact (Option.some.inj (beq_iff_eq.mp h)).symm

theorem none_slots {rs : List Region} (p : Placeds [] rs) : rs = [] := by cases p; rfl

theorem still {s : State} {G : List Seen} (h : Watched (atDoor (Loaded W statIn) statIn) W statIn s G) : Still (W.staticAddr 0) s G := by
  induction h with
  | step _ st ih => exact still_step ih st
  | start z a _ e =>
    cases begins_stat z.2
    obtain ⟨_, h1, h2, _⟩ := a
    cases h1
    cases List.length_eq_zero_iff.mp h2.symm
    unfold start at e
    split at e
    · rename_i hg
      cases e
      obtain ⟨p, b1, _, b2, b3, b4⟩ := enter_go hg
      cases b1
      obtain ⟨q, _, _⟩ := place_some b2
      rw [none_slots q] at b3
      have b3 : _ = bss 0 ∅ := b3
      rw [b3, b4, none_slots q]
      exact .early (k := 0) (by simp) (loaded_three z.1) fun x hx => by cases hx
    · cases e

theorem loaded_holds : Held (Loaded W statIn) W statIn := by
  intro s G w k f e _ he g _ a _ y z hy hz
  have := (still w).quiet e (List.mem_of_getElem? he)
  exact (this _ hy).trans (this _ hz).symm

theorem stat_verified : verify false statIn statOut 1 1 same = true := by decide +kernel

theorem stat_settled (f : FnId) : Settled (fun _ => false) (atDoor (Loaded W statIn) statIn) W statIn statOut f := by
  match f with
  | 1 =>
    obtain ⟨x, y, bs, S⟩ := verify_shown (I := fun _ => false) (fun _ => rfl) stat_verified (.inr loaded_holds)
    exact .shown rfl S
  | 0 => exact .same rfl rfl rfl
  | f + 2 => exact .same rfl rfl rfl

theorem stat_loaded (W : World) : RefinesFrom (atDoor (Loaded W statIn) statIn) W statIn statOut :=
  refines_from (Wf.fine (Wf.good_ok (by decide +kernel)) W) (Wf.fine (Wf.good_ok (by decide +kernel)) W) rfl stat_settled (fun _ h => by cases h)
    fun _ _ _ _ => rfl

end

end Ir.Elide.Trial

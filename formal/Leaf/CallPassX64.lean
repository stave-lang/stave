import Leaf.CallCheckX64
import Leaf.CallKeptX64

set_option autoImplicit false

namespace Leaf.CallX

open Ir (World Module Mem Val FnId Vid Ty Opnd Block)
open A64Leaf (Code CheckConfig FnHint LeafBody LoadsSized)
open X64Leaf (Layout CutSpec CutRelX64 MemRel SavedOk decodeAt)
open X64Leaf.Sim (Ctx quietLayout)
open Leaf.X (sp ownOf Lack fill Enter Seg Foot Part)

def at1 (f : FnId) (b : Nat) (e : Ir.Env) (m : Mem) : Ir.State := ⟨[⟨f, b, 0, e, [], .none⟩], m⟩

theorem bind_back {e : Ir.Env} : ∀ (ps : List (Vid × Ty)) (e' : Ir.Env), (∀ q, Ir.Env.val e' q = Ir.Env.val e q) →
    ∀ q, Ir.Env.val (Ir.bind ps (ps.map fun p => Ir.Env.val e p.1) e') q = Ir.Env.val e q
  | [], _, h => h
  | p :: ps, e', h => by
    unfold Ir.bind
    rw [List.map_cons, List.zip_cons_cons, List.foldl_cons]
    refine bind_back ps _ fun q => ?_
    unfold Ir.Env.val
    rw [Std.TreeMap.getD_insert]
    split
    · rename_i h1
      rw [Std.LawfulEqCmp.eq_of_compare h1]
    · exact h q

section Loop

variable {W : World} {M : Module} {f : FnId} {ps : List (Vid × Ty)} {m : Mem} {e0 : Ir.Env}

structure Loop (M : Module) (f : FnId) (ps : List (Vid × Ty)) : Prop where
  first : M.block? f 1 = some ⟨ps, #[], .br ⟨2, ps.map fun p => .val p.1⟩⟩
  second : M.block? f 2 = some ⟨ps, #[], .br ⟨2, ps.map fun p => .val p.1⟩⟩

theorem Loop.step (H : Loop M f ps) {b : Nat} (hb : b = 1 ∨ b = 2) {e : Ir.Env} (he : ∀ q, Ir.Env.val e q = Ir.Env.val e0 q) :
    ∃ e', (∀ ch, Ir.step W.toFixed M ch (at1 f b e m) = .next (at1 f 2 e' m)) ∧ ∀ q, Ir.Env.val e' q = Ir.Env.val e0 q := by
  have h1 : M.block? f b = some ⟨ps, #[], .br ⟨2, ps.map fun p => .val p.1⟩⟩ := by
    rcases hb with rfl | rfl
    · exact H.first
    · exact H.second
  refine ⟨Ir.bind ps ((ps.map fun p => Opnd.val p.1).map (Ir.opnd W.toFixed M.tab e)) e, fun ch => ?_, fun q => ?_⟩
  · refine (X64Leaf.Sim.Pair.step_empty h1 rfl ch).trans ?_
    unfold Ir.stepTerm Ir.jump
    dsimp only
    rw [H.second]
    rfl
  · rw [List.map_map]
    exact (bind_back ps e (fun _ => rfl) q).trans (he q)

theorem Loop.runs (H : Loop M f ps) {s t : Ir.State} {tr : List Ir.Event} (h : Ir.Runs W M s tr t) :
    ∀ {b : Nat} {e : Ir.Env}, s = at1 f b e m → (b = 1 ∨ b = 2) → (∀ q, Ir.Env.val e q = Ir.Env.val e0 q) →
      ∃ b' e', t = at1 f b' e' m ∧ (b' = 1 ∨ b' = 2) ∧ ∀ q, Ir.Env.val e' q = Ir.Env.val e0 q := by
  induction h with
  | here => exact fun h1 h2 h3 => ⟨_, _, h1, h2, h3⟩
  | more h1 _ ih =>
    intro b e hs hb he
    subst hs
    obtain ⟨e', h4, h5⟩ := H.step (W := W) (m := m) hb he
    cases h1 with
    | silent h1 =>
      rw [h4] at h1
      cases h1
      exact ih rfl (.inr rfl) h5
    | outside h1 _ =>
      rw [h4] at h1
      cases h1

theorem Loop.never (H : Loop M f ps) {b : Nat} (hb : b = 1 ∨ b = 2) {e : Ir.Env} {tr : List Ir.Event} {out : Ir.End} :
    ¬ Ir.Ends W M (at1 f b e m) tr out := by
  rintro ⟨s', c, h1, h2⟩
  obtain ⟨b', e', rfl, h3, h4⟩ := H.runs (e0 := e) h1 rfl hb fun _ => rfl
  obtain ⟨e'', h5, _⟩ := H.step (W := W) (m := m) h3 h4
  rw [h5] at h2
  cases h2

theorem Loop.plus (H : Loop M f ps) {e : Ir.Env} {t : Ir.State} (h : Ir.Plus W M (at1 f 1 e m) t) :
    ∃ e', t = at1 f 2 e' m ∧ ∀ q, Ir.Env.val e' q = Ir.Env.val e q := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨e', h3, h4⟩ := H.step (W := W) (m := m) (e0 := e) (.inl rfl) (e := e) fun _ => rfl
  cases h1 with
  | silent h1 =>
    rw [h3] at h1
    cases h1
    have h5 : ∀ {s t : Ir.State} {tr : List Ir.Event}, Ir.Runs W M s tr t → ∀ {e1 : Ir.Env}, s = at1 f 2 e1 m →
        (∀ q, Ir.Env.val e1 q = Ir.Env.val e q) → ∃ e', t = at1 f 2 e' m ∧ ∀ q, Ir.Env.val e' q = Ir.Env.val e q := by
      intro s t tr h
      induction h with
      | here => exact fun h1 h2 => ⟨_, h1, h2⟩
      | more h1 _ ih =>
        intro e1 hs he
        subst hs
        obtain ⟨e2, h6, h7⟩ := H.step (W := W) (m := m) (.inr rfl) he
        cases h1 with
        | silent h1 => rw [h6] at h1; cases h1; exact ih rfl h7
        | outside h1 _ => rw [h6] at h1; cases h1
    exact h5 h2 rfl h4

theorem pass_run {X : Ctx} (H : Loop X.M X.f ps) {R : CutSpec} {e : Ir.Env} {a : X64.State} (h : Seg X R (at1 X.f 1 e m) a) :
    ∃ A e' b k, A ∈ X.cuts ∧ A.blk = 2 ∧ X64Leaf.StepsUntil X.Stop k a b ∧ CutRelX64 X.T X.L X.c X.f A X.a0 (at1 X.f 2 e' m) b ∧
      (∀ q, Ir.Env.val e' q = Ir.Env.val e q) ∧ Foot X.L m a.mem m b.mem := by
  cases h with
  | wrong h => obtain ⟨w, h⟩ := h; exact absurd h (H.never (.inl rfl))
  | ret v m' b h => exact absurd h (H.never (.inl rfl))
  | trap k st m' b t h => exact absurd h (H.never (.inl rfl))
  | go A t b k hin hplus hj hrun hcr hf =>
    obtain ⟨e', rfl, h1⟩ := H.plus hplus
    refine ⟨A, e', b, k, hin, ?_, hrun, hcr, h1, hf⟩
    obtain ⟨e2, h2, _⟩ := hcr.frame
    exact ((congrArg Ir.Frame.blk (List.cons.inj h2).1).symm)

end Loop

def more (P : Prog X64.Reg) (s own : Nat) (g : X64.MemFn) : X64.MemFn := fun x =>
  if Lack P s own x then some ((g x).getD 0#8) else g x

section More

variable {P : Prog X64.Reg} {s own own1 : Nat} {g g0 : X64.MemFn}

theorem more_in {x : BitVec 64} (h : Lack P s own x) : more P s own g x = some ((g x).getD 0#8) := ite_eq_left h

theorem more_out {x : BitVec 64} (h : ¬ Lack P s own x) : more P s own g x = g x := ite_eq_right h

theorem more_some {x : BitVec 64} {b : BitVec 8} (h : g x = some b) : more P s own g x = some b := by
  by_cases h1 : Lack P s own x
  · rw [more_in h1, h]; rfl
  · rw [more_out h1, h]

theorem lack_mono (hle : own1 ≤ own) {x : BitVec 64} (h : Lack P s own1 x) : Lack P s own x := by
  unfold Lack at h ⊢
  omega

theorem more_part (hP : P.Ok) (ho : P.lo + own + 16 ≤ s + P.guard) (hs : P.lo ≤ s) {t : Nat} {m : Mem} (hm : MemOk P t m g0)
    (h : ∀ x, ¬ Lack P s own1 x → g0 x = g x) (hle : own1 ≤ own) : Part P.InGuard (Lack P s own) g0 (more P s own g) := by
  have F := Leaf.X.fill_at hP ho hs hm
  exact ⟨F.gone, fun x hx => by rw [more_out hx]; exact h x fun k => hx (lack_mono hle k), F.sub, F.gap⟩

theorem more_load {wd : X64.Width} {x v : BitVec 64} (h : X64.load g wd x = some v) : X64.load (more P s own g) wd x = some v := by
  have hm : ∀ (y : BitVec 64) (b : BitVec 8), g y = some b → more P s own g y = some b := fun _ _ h => more_some h
  have h32 : ∀ {y : BitVec 64} {u : BitVec 32}, X64.load32 g y = some u → X64.load32 (more P s own g) y = some u := by
    intro y u h
    obtain ⟨p0, p1, p2, p3⟩ := X64Leaf.Sim.Cut.load32_bytes h
    unfold X64.load32 at h ⊢
    rw [p0, p1, p2, p3] at h
    rw [hm _ _ p0, hm _ _ p1, hm _ _ p2, hm _ _ p3]
    exact h
  cases wd with
  | b =>
    obtain ⟨u, h1, h2⟩ := Option.map_eq_some_iff.mp h
    exact Option.map_eq_some_iff.mpr ⟨u, hm _ _ h1, h2⟩
  | w =>
    obtain ⟨u, h1, h2⟩ := Option.map_eq_some_iff.mp h
    refine Option.map_eq_some_iff.mpr ⟨u, ?_, h2⟩
    unfold X64.load16 at h1 ⊢
    cases p0 : g x with
    | none => rw [p0] at h1; cases h1
    | some b0 =>
      cases p1 : g (x + 1#64) with
      | none => rw [p0, p1] at h1; cases h1
      | some b1 =>
        rw [p0, p1] at h1
        rw [hm _ _ p0, hm _ _ p1]
        exact h1
  | d =>
    obtain ⟨u, h1, h2⟩ := Option.map_eq_some_iff.mp h
    exact Option.map_eq_some_iff.mpr ⟨u, h32 h1, h2⟩
  | q =>
    obtain ⟨h1, h2⟩ := X64Leaf.Sim.Cut.load64_words h
    show X64.load64 _ _ = _
    have h : X64.load64 g x = some v := h
    unfold X64.load64 at h ⊢
    rw [h1, h2] at h
    rw [h32 h1, h32 h2]
    exact h

theorem more_rel {L1 L2 : Layout} {c : Code} {m : Mem} (R1 : MemRel L1 c m g) (R2 : MemRel L2 c m (fill P s own g0))
    (h : ∀ x, ¬ Lack P s own1 x → g0 x = g x) (hle : own1 ≤ own) : MemRel L2 c m (more P s own g) := by
  refine ⟨R1.ok, R2.disjoint, fun i hi => ?_, R1.text, fun i hi => ?_, fun r hr i hi => ?_, R2.thread⟩
  · have h1 := R1.code i hi
    by_cases h2 : Lack P s own (c.base + BitVec.ofNat 64 i)
    · have h3 := R2.code i hi
      unfold fill at h3
      rw [ite_eq_left h2] at h3
      rw [← h3] at h1 ⊢
      exact more_some h1
    · rw [more_out h2, h1]
  · obtain ⟨b, h1⟩ := R2.frame i hi
    by_cases h2 : Lack P s own (L2.frameSpan.base + BitVec.ofNat 64 i)
    · exact ⟨_, more_in h2⟩
    · unfold fill at h1
      rw [ite_eq_right h2] at h1
      exact ⟨b, by rw [more_out h2, ← h _ fun k => h2 (lack_mono hle k), h1]⟩
  · obtain ⟨⟨b, h1⟩, h2⟩ := R1.agree r hr i hi
    exact ⟨⟨b, more_some h1⟩, fun b h3 => more_some (h2 b h3)⟩

end More

theorem do_addi {c : Code} {a : X64.State} {pc : BitVec 64} {n : Nat} {r : X64.Reg} {v : BitVec 64} (hc : X64Leaf.CodeLoaded c a.mem)
    (hpc : a.rip = pc) (hd : decodeAt c pc = some (.alu (.bin .add .q (.reg r) (.imm v)), n)) :
    ∃ b, Leaf.X.Did a b (pc + BitVec.ofNat 64 n) (Leaf.X.upd a.gprs r (a.gprs r + v)) a.mem := by
  refine ⟨_, Leaf.X.Did.of hc hpc hd (b := ⟨_, a.xmm, _, (X64.flagsAdd .q (a.gprs r) v false).2, _, a.junk, a.fs⟩) ?_⟩
  rw [← BitVec.add_zero (a.gprs r + v)]
  rfl

end Leaf.CallX

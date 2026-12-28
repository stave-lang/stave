import PtxLeaf.Sound
import PtxThreads.Walk

namespace PtxThreads.Kernel

open Ptx

def Meets (e : Env) (size : Nat) (s : State) : Prop :=
  ∀ v w id k, PtxLeaf.Solo e.toEnv s v → Ptx.step e.toEnv v = .ask (.barSync id k) w → ∀ x, k = some x → x.toNat = size

theorem act_solo {e : Env} {s s1 s2 : State} {q : Ask} (h : step e s = .ask q s1) (hq : ∀ id k, q ≠ .barSync id k)
    (ha : PtxLeaf.alone q s1 = some s2) : act e s.toThread s.toCommon = some (s2.toThread, s2.toCommon) := by
  unfold act
  rw [show step e (on s.toThread s.toCommon) = _ from h]
  show serve q s1 = _
  cases q with
  | barSync id k => exact absurd rfl (hq id k)
  | atom o sp op t a b x d =>
    cases sp with
    | glob =>
      unfold PtxLeaf.alone at ha
      obtain ⟨old, h1, ha⟩ := Option.bind_eq_some_iff.1 ha
      obtain ⟨new, h2, ha⟩ := Option.bind_eq_some_iff.1 ha
      obtain ⟨m, h3, ha⟩ := Option.bind_eq_some_iff.1 ha
      cases ha
      show (s1.glob.load a t.bytes).bind _ = _
      rw [h1, Option.bind_some, h2, Option.bind_some]
      show (s1.glob.store a t.bytes new).bind _ = _
      rw [h3]
      rfl
    | shared =>
      unfold PtxLeaf.alone at ha
      obtain ⟨old, h1, ha⟩ := Option.bind_eq_some_iff.1 ha
      obtain ⟨new, h2, ha⟩ := Option.bind_eq_some_iff.1 ha
      obtain ⟨m, h3, ha⟩ := Option.bind_eq_some_iff.1 ha
      cases ha
      show (s1.shr.load a t.bytes).bind _ = _
      rw [h1, Option.bind_some, h2, Option.bind_some]
      show (s1.shr.store a t.bytes new).bind _ = _
      rw [h3]
      rfl
    | _ => cases ha
  | _ => cases ha

theorem walk_of_solo {e : Env} {size : Nat} {s u : State} (h : PtxLeaf.Solo e.toEnv s u) : Meets e size s → Walk e size s u := by
  induction h with
  | here => intro _; exact .here
  | @next s s1 u h r ih =>
    intro hb
    refine .own (t := s1.toThread) (c := s1.toCommon) ?_ (ih fun v w id k hv => hb v w id k (.next h hv))
    unfold act
    rw [show step e (on s.toThread s.toCommon) = _ from step_next h]
    rfl
  | @ask s s1 u q h ha r ih =>
    intro hb
    have next := ih fun v w id k hv => hb v w id k (.ask h ha hv)
    by_cases hq : ∃ id k, q = .barSync id k
    · obtain ⟨id, k, rfl⟩ := hq
      exact .bar (step_ask h rfl) (hb s s id k (.here s) h) ha next
    · have hk : calling q = false := by
        cases q <;> first | rfl | cases ha
      exact .own (act_solo (step_ask h hk) (fun id k e => hq ⟨id, k, e⟩) ha) next

namespace Layout

variable {n : Nat} (Y : Layout n)

theorem launch_ir {M : Ir.Module} {f : Nat} {fn : Func} (hc : PtxLeaf.check M f fn = true) (e : Env)
    (O : (Y.core e).Owned) (hf : Core.Fixed O bars) {b c : Block (Y.core e).machine} {ks : List (Lab n)}
    (h : Run (Y.core e).machine b ks c) (fc : Final c) (ho : O.All b) {i : Fin n} {t : Thread}
    (ht : b.thr i = some (i, t)) (hb : Meets e Y.size (on t (sees (Y.block i) b.mem)))
    {F : Ir.Fixed} {ch : Ir.Choice} {as : List Ir.Val} {m m' : Ir.Mem} {st : Ir.State} {v : Option Ir.Val} (hm : m.Ok)
    (hs : Ir.start M ch f as m = some st) (T : ∀ x, PtxLeaf.Reach F M st x → PtxLeaf.Tidy M F x)
    {err seq flag cur g : BitVec 64} {sr : SReg → BitVec 64} (A : PtxLeaf.Axes F sr)
    (N : PtxLeaf.Statics F e.toEnv fn (on t (sees (Y.block i) b.mem)))
    (S : PtxLeaf.Start M m as fn e.toEnv err seq flag cur sr g (on t (sees (Y.block i) b.mem)))
    (he : PtxLeaf.Ends F M st (.ret v m')) :
    v = none ∧ ∀ a, PtxLeaf.Cover m' a → (∀ j, j ≠ i → ¬ O.mine j (.glob a)) →
      ∃ x : UInt8, m'.byte a = some x ∧ c.mem (.glob a) = some (some x.toBitVec) := by
  obtain ⟨hv, u, w, r, mr⟩ := PtxLeaf.check_sound hc hm hs T A N S he
  refine ⟨hv, fun a ha hj => ?_⟩
  obtain ⟨x, x1, x2⟩ := (mr.inside a ha).2
  refine ⟨x, x1, ?_⟩
  rw [(Y.launch_alone e O hf h fc ho ht (walk_of_solo w hb) ⟨u, .inr (step_ret r)⟩).1 a hj]
  unfold cell
  rw [ite_eq_left (mr.inside a ha).1, x2]

end Layout

end PtxThreads.Kernel

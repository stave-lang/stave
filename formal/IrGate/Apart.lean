import IrGate.Stages
import IrElide.Lift
set_option autoImplicit false

namespace Ir.Gate.Apart

def tested (M : Module) (f : FnId) : Bool :=
  match M.block? f 0 with
  | some ⟨_, _, .cbr _ _ g⟩ => (M.block? f g.blk).any (·.term == .unreachable)
  | _ => false

def called (M : Module) (f : FnId) : Bool :=
  M.fns.toList.any fun x => (x.bind (·.body)).any fun bs => bs.toList.any fun b => b.insts.toList.any (·.op == .call f)

theorem called_of {M : Module} {f g : FnId} {bs : Array Block} {b p : Nat} {k : Block} {i : Inst} (h : M.body? f = some bs)
    (hb : bs[b]? = some k) (hi : k.insts[p]? = some i) (ho : i.op = .call g) : called M g = true := by
  obtain ⟨x, hx, hy⟩ := Option.bind_eq_some_iff.mp h
  unfold Module.fn? at hx
  have hy1 := Option.join_eq_some_iff.mp hx
  refine List.any_eq_true.mpr ⟨some x, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hy1), ?_⟩
  simp only [Option.bind_some, hy, Option.any_some]
  refine List.any_eq_true.mpr ⟨k, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb), ?_⟩
  exact List.any_eq_true.mpr ⟨i, Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi), by simp [ho]⟩

def check : Check := fun A B f =>
  if tested A f && !called A f && A.tab.init != some f && A.tab.main != some f && (A.body? f).isSome && (B.body? f).isSome then .ok ()
  else .error (.unsupported "a function that is called, or has no test of its own")

def under (W : World) (A : Module) : Prop := ∀ w f, W.fnAt w = some f → tested A f = false

def inner (A B : Module) (f : FnId) : Bool := !decide (A.head? f = B.head? f ∧ A.body? f = B.body? f)

theorem inner_not {A B : Module} {f : FnId} : inner A B f = false ↔ A.head? f = B.head? f ∧ A.body? f = B.body? f := by
  unfold inner; simp

theorem check_ok {A B : Module} {f : FnId} (h : check A B f = .ok ()) :
    tested A f = true ∧ called A f = false ∧ A.tab.init ≠ some f ∧ A.tab.main ≠ some f := by
  unfold check at h
  split at h
  · rename_i k
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at k
    exact ⟨k.1.1.1.1.1, k.1.1.1.1.2, k.1.1.1.2, k.1.1.2⟩
  · cases h

def pass (W : World) (A B : Module) : Ir.Pass := ⟨W, A, B, fun a b => a = b ∧ inner A B a = false, fun _ _ _ _ => False⟩

theorem sound {W : World} {A B : Module} (g : ∀ f, inner A B f = true → under W A) (hA : Fine W A) (hB : Fine W B) (h : Pairwise check A B) :
    RefinesOn (fun f => inner A B f = false) W A B := by
  have kept : ∀ f, tested A f = false ∨ called A f = true ∨ A.tab.init = some f ∨ A.tab.main = some f → inner A B f = false := by
    intro f hf
    refine inner_not.mpr ?_
    rcases h.2.2 f with e | ⟨_, e⟩
    · exact e
    · obtain ⟨h1, h2, h3, h4⟩ := check_ok e
      rcases hf with k | k | k | k
      · rw [h1] at k; cases k
      · rw [h2] at k; cases k
      · exact (h3 k).elim
      · exact (h4 k).elim
  have ok : (pass W A B).Ok := by
    refine ⟨⟨hA, hB, h.1⟩, fun w f k => ⟨rfl, ?_⟩, fun f k => ⟨rfl, kept f (.inr (.inr k))⟩, ?_, ⟨0, fun _ _ _ _ k => k.elim⟩⟩
    · cases e : inner A B f with
      | false => rfl
      | true => exact e.symm.trans (kept f (.inl (g f e w f k)))
    rintro a b ⟨rfl, k⟩
    obtain ⟨h1, h2⟩ := inner_not.mp k
    refine Elide.same_pair (P := pass W A B) (fun bs hb b k p i q h3 h4 h5 => ⟨rfl, kept q (.inr (.inl (called_of hb h3 h4 h5)))⟩) h1 h2
  refine Ir.Pass.refinesOn ok (fun f k => ⟨rfl, k⟩) (fun f x k e => ?_) fun f as k _ s => ?_
  · obtain ⟨h1, _⟩ := inner_not.mp k
    exact h1 ▸ e
  · obtain ⟨_, h2⟩ := inner_not.mp k
    have e : ∀ b, A.block? f b = B.block? f b := fun b => by simp only [Module.block?, h2]
    obtain ⟨c, hc⟩ := s
    obtain ⟨b, h3, h4, h5⟩ := start_iff.mp hc
    exact ⟨c, start_iff.mpr ⟨b, e 0 ▸ h3, h4, h.1 ▸ h5⟩⟩

def named : Assumption := ⟨"Apart", fun _ => under⟩

def stage : Stage := ⟨"apart", check, fun A B f => if inner A B f then [named] else [], inner, fun g hA hB h =>
  (sound (fun f e => g f named (by simp [e])) hA hB h).from_ fun _ _ _ z => z.2⟩

def never : Stage := Kit.stage "apart" {} fun _ _ _ => .error (.unsupported "never")

theorem never_plain : never.Plain := Kit.stage_plain

end Ir.Gate.Apart

import IrElide.Trial
set_option autoImplicit false

namespace Ir.Elide.Trial

section
variable {F : Fixed} {T : Tables} {m : Mem} {fill : Raw} {ty : Option Ty} {tys : List (Option Ty)} {as : List Val}

def turns : Op → Bool | .callInd | .cpuInit | .callOnStack => true | _ => false

theorem act_straight {op : Op} {q : FnId} {bs : List Val} {st : Bool} (h : act F T m fill op ty tys as = .call q bs st) (no : turns op = false) :
    op = .call q := by
  cases op
  case callInd => cases no
  case cpuInit => cases no
  case callOnStack => cases no
  case call f => cases h; rfl
  all_goals
    exfalso
    unfold act at h
    dsimp only at h
    split at h
    · unfold Fixed.lanes at h
      dsimp only at h
      split at h <;> cases h
  case load => unfold loadAt at h; split at h <;> cases h
  case threadBlock => split at h <;> first | (unfold loadAt at h; split at h <;> cases h; done) | cases h
  case store => unfold storeAt at h; split at h <;> cases h
  case storeStream => unfold storeAt at h; split at h <;> cases h
  case vecMem o =>
    unfold vecMem at h
    split at h
    · cases h
    · split at h
      · unfold runLoad at h; split at h <;> cases h
      · unfold runStore at h; split at h <;> cases h
  all_goals
    try dsimp only at h
    repeat' split at h
    all_goals cases h

end

def straight (A : Module) : Bool := A.fns.all fun g => ((g.bind (·.body)).getD #[]).all fun b => b.insts.all fun i => !turns i.op

theorem aims_straight {Z : Starts} {W : World} {A : Module} (h : straight A = true) : Aims Z W A := by
  intro s _ f _ a code fill q as st call no
  refine absurd (act_straight call ?_) no
  simp only [Module.code, Module.block?, Module.body?, Module.fn?, Option.map_eq_some_iff, Option.bind_eq_some_iff, Option.join_eq_some_iff] at code
  obtain ⟨p, ⟨x, ⟨g, hg, hx⟩, hp⟩, hc⟩ := code
  have hi : p.insts[f.pos]? = some a := by
    split at hc
    · rename_i e; cases hc; exact e
    · cases hc
  have h1 := Array.all_eq_true_iff_forall_mem.mp h _ (Array.mem_of_getElem? hg)
  simp only [Option.bind_some, hx, Option.getD_some] at h1
  have h2 := Array.all_eq_true_iff_forall_mem.mp h1 _ (Array.mem_of_getElem? hp)
  have h3 := Array.all_eq_true_iff_forall_mem.mp h2 _ (Array.mem_of_getElem? hi)
  simpa using h3

theorem clean_rests (Z : Starts) (W : World) : Held Z W clean ∧ Aimed Z W clean := ⟨clean_holds, aims_straight (by decide +kernel)⟩

def strays (F : Fixed) (A : Module) (s : State) : Bool := match s.frames with
  | f :: _ => match A.code f with
    | some (.inl a) => match act F A.tab s.mem (fun _ => 0) a.op a.ty a.tys (a.args.map (opnd F A.tab f.env)) with
      | .call q _ _ => a.op != .call q && shut A q
      | _ => false
    | _ => false
  | [] => false

theorem not_aims {Z : Starts} {W : World} {A : Module} {s : State} (r : From Z W A s) (h : strays W.toFixed A s = true) : ¬ Aims Z W A := by
  intro k
  unfold strays at h
  split at h
  · rename_i f fs hs
    split at h
    · rename_i a code
      split at h
      · rename_i q as st call
        simp only [Bool.and_eq_true, bne_iff_ne] at h
        have := k s r f (by rw [hs]; rfl) a code _ q as st call h.1
        rw [h.2] at this; cases this
      · cases h
    · cases h
  · cases h

def tyForge : Types := ⟨#[.int false .w64, .fn [] 0 [], .ptr true 1, .ptr true 0], #[none, none, none, none],
  #[⟨8, 8, []⟩, ⟨16, 8, []⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩]⟩

def forged : Module := ⟨⟨"x86_64-linux-v2", true, tyForge, [], #[], #[], #[], some 0, none, none⟩, .lowered, #[
  some ⟨{ headFind 0 "main.main" [] 0 with ret := none }, [], some #[⟨[], #[⟨some 0, .slot, some 2, [], [], none⟩,
    ⟨some 1, .cast .exact, some 3, [.val 0], [some 2], none⟩, ⟨none, .store, none, [.val 1, .int 1 (some 0)], [some 3, some 0], none⟩,
    ⟨some 2, .load, some 1, [.val 0], [some 2], none⟩, ⟨none, .callInd, none, [.val 2], [some 1], some 4⟩], .ret none⟩]⟩,
  some ⟨{ headFind 1 "main.hidden" [] 0 with ret := none }, [], some #[⟨[], #[], .ret none⟩]⟩]⟩

def after (F : Fixed) (A : Module) (c : Choice) (cs : List Choice) : Option State :=
  (start A c 0 [] .empty).bind fun s => (trace F A cs s [arrived s]).map (·.1)

theorem forged_strays : ¬ Aimed (fun _ _ _ => True) quiet forged := by
  have h : (after fixU forged choice (List.replicate 4 (slack 0))).any (strays fixU forged) = true := by decide +kernel
  obtain ⟨s, h1, h2⟩ := (Option.any_eq_true _ _).mp h
  obtain ⟨s0, h3, h4⟩ := Option.bind_eq_some_iff.mp h1
  obtain ⟨⟨s1, G⟩, h5, rfl⟩ := Option.map_eq_some_iff.mp h4
  exact not_aims (trace_watched (W := quiet) (.start ⟨trivial, rfl⟩ ⟨_, rfl, rfl, fun i t v h _ => by cases h⟩ empty_ok h3) h5).from_ h2

end Ir.Elide.Trial

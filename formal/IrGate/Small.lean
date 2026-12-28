import IrGate.Apart
import IrGate.Planted
import IrText.Sample
set_option autoImplicit false

namespace Ir.Gate.Small

def stage : Stage := Kit.stage "row" {} fun _ _ _ => .ok rowCert

theorem stage_plain : ∀ s ∈ [stage], s.Plain := fun _ h => List.mem_singleton.mp h ▸ Kit.stage_plain

def clean (r : Except Why Found) : Bool :=
  match r with
  | .ok x => x.report.refused.isEmpty && x.report.checked == 1
  | .error _ => false

theorem row_accepted : clean (settle wellCheck 3 1 [stage] (modRow rowClean) [modRow rowOpt]) = true := by decide +kernel

theorem row_whole (W : World) : Refines W (modRow rowClean) (modRow rowOpt) := by
  have h := row_accepted
  unfold clean at h
  split at h
  · rename_i x hx
    simp only [Bool.and_eq_true, List.isEmpty_iff] at h
    have := (settle_holds (fun M hM => by rcases List.mem_singleton.mp hM with rfl; rfl) hx).plain stage_plain well_sound W
    rwa [Report.last_none h.1] at this
  · cases h

def at_ (l : Level) (b : Array Block) : Module := { modRow b with level := l }

def short : List Stage := [Elide.stage, Calls.stage, Arms.spare, Base.stage]

def through (inline clean opt : Array Block) : List Nat × List Nat :=
  match settle wellCheck 3 2 short (at_ .lowered rowClean) [at_ .checked rowClean, at_ .opt inline, at_ .opt clean, at_ .opt opt] with
  | .ok x => (x.stages.map (·.fits), x.report.refused.map (·.stage))
  | .error _ => ([], [])

def spoilt : Array Block := rowOpt.modify 0 fun b => { b with insts := b.insts.modify 9 fun i => { i with args := [.val 0, .val 2] } }

#guard clean (settle (fun _ => .ok ()) 3 4 [walkStage "row" {} {}] (modRow rowClean) [modRow rowOpt])

def outcome (ss : List Stage) (ts : List (List String)) : String :=
  match full (fun _ => .ok ()) ss (ts.map Read.Sample.text) with
  | .ok x => s!"{x.report.same} {x.report.checked} {x.report.refused.map fun r => (r.fn, r.stage)}"
  | .error (.text _ m) => m
  | .error (.unsupported m) => m
  | .error _ => "other"

open Read.Sample (top f g swapped)

#guard through rowClean rowClean rowOpt == ([0, 0, 0, 1], [])
#guard through rowClean rowClean spoilt == ([0, 0, 0, 0], [3])
#guard through spoilt spoilt spoilt == ([0, 0, 0, 0], [1])

def absent (name : String) : Stage := Kit.stage name {} fun _ _ _ => .error (.unsupported "never")

def three : List Stage := [walkStage "one" {} {}, walkStage "two" {} {}]
def wrong : List String := swapped "  %4 = add t0 %2 %3 !0" "  %4 = add t0 %2 %2 !0" f
def idle : List String := swapped "  %4 = add t0 %2 %3 !0" "  %4 = add t0 %3 %2 !0" f

#guard outcome three [top "checked" ++ f ++ g "@0", top "opt" ++ f ++ g "@0", top "opt" ++ f ++ g "@0"] == "4 0 []"
#guard outcome three [top "checked" ++ f ++ g "@0", top "opt" ++ wrong ++ g "@0", top "opt" ++ f ++ g "@0"] == "4 0 [(0, 0)]"
#guard outcome three [top "checked" ++ f ++ g "@0", top "opt" ++ f ++ g "@0", top "opt" ++ wrong ++ g "@0"] == "4 0 [(0, 1)]"
#guard outcome three [top "checked" ++ f] == "another number of texts than one more than the steps"
#guard outcome [] [top "checked" ++ f] == "0 0 []"
#guard outcome [] [] == "no text"
#guard outcome [absent "step"] [top "checked" ++ f, top "opt" ++ f] == "1 0 []"
#guard outcome [absent "step"] [top "checked" ++ f, top "opt" ++ wrong] == "1 0 [(0, 0)]"

def tyTest : Types := ⟨#[.int false .w32, .bool], #[none, none], #[⟨4, 4, []⟩, ⟨1, 1, []⟩]⟩

def tabTest : Tables := ⟨"x86_64-linux-v2", true, tyTest, [], #[], #[], #[], none, none, none⟩

def headTest (n : Nat) : Head := ⟨⟨[n], false⟩, "app", [], [0], some 0, [], none, none, false, false, false, false, none, true⟩

def plus : Array Block := #[⟨[(0, 0)], #[⟨some 1, .total .addWrap, some 0, [.val 0, .int 1 (some 0)], [some 0, some 0], none⟩], .ret (some (.val 1))⟩]

def bareTest : Array Block := #[⟨[(0, 0)], #[], .ret (some (.val 0))⟩]

def ownTest : Array Block :=
  #[⟨[(0, 0)], #[⟨some 1, .total .lt, some 1, [.val 0, .int 10 (some 0)], [some 0, some 0], none⟩], .cbr (.val 1) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some (.val 0))⟩, ⟨[], #[⟨none, .panic .assert, none, [], [], none⟩], .unreachable⟩]

def modTest (bs : List (Array Block)) : Module :=
  ⟨tabTest, .opt, (bs.zipIdx.map fun x => some ⟨headTest x.2, [], some x.1⟩).toArray⟩

def before : Module := modTest [plus, ownTest]
def after : Module := modTest [plus, bareTest]

theorem never_plain : ∀ s ∈ [Apart.never], s.Plain := fun _ h => List.mem_singleton.mp h ▸ Kit.stage_plain

def under (r : Except Why (List Nat × Found)) : List Nat × List (FnId × Nat) × List (FnId × List String × Bool) :=
  match r with
  | .ok (on, x) => (on, x.report.refused.map (fun r => (r.fn, r.stage)),
      (leansOf [Apart.stage] on x).map fun l => (l.2.fn, l.2.on, l.2.own))
  | .error _ => ([], [], [])

#guard under (widened wellCheck [Apart.never] [Apart.stage] [before, after] 2 []) == ([0], [], [(1, ["Apart"], true)])
#guard under (widened wellCheck [Apart.never] [Apart.stage] [before, modTest [bareTest, bareTest]] 2 []) == ([0], [(0, 0)], [(1, ["Apart"], true)])
#guard under (widened wellCheck [Apart.never] [Apart.stage] [before, modTest [bareTest, ownTest]] 2 []) == ([], [(0, 0)], [])

theorem apart_accepted : clean (settle wellCheck 1 2 (mixed [0] 0 [Apart.never] [Apart.stage]) before [after]) = true := by decide +kernel

theorem apart_sound (W : World) (h : ∀ w, W.fnAt w ≠ some 1) : RefinesOn (fun f => f ≠ 1) W before after := by
  have free : Apart.under W before := fun w f hf => match f with
    | 0 => by decide +kernel
    | 1 => (h w hf).elim
    | _ + 2 => rfl
  have k := apart_accepted
  unfold clean at k
  split at k
  · rename_i x hx
    simp only [Bool.and_eq_true, List.isEmpty_iff] at k
    have := (settle_holds (fun M hM => by rcases List.mem_singleton.mp hM with rfl; rfl) hx).mixed never_plain well_sound
      (Z := fun _ _ _ => True) (W := W) (by
        rw [Report.texts_none k.1]
        intro j hj r A B hr hA hB f a ha
        cases List.mem_singleton.mp hj
        cases hr
        cases hA
        simp only [Apart.stage] at ha
        split at ha
        · cases List.mem_singleton.mp ha; exact free
        · cases ha)
    rw [Report.last_none k.1, Report.texts_none k.1] at this
    refine this.on fun f _ _ hf => ⟨trivial, fun j hj r A B hr hA hB => ?_⟩
    cases List.mem_singleton.mp hj
    cases hr
    cases hA
    cases hB
    match f with
    | 0 => decide +kernel
    | 1 => exact (hf rfl).elim
    | n + 2 => rfl
  · cases k

#guard (tried before after 1 [["11"], ["3"]]).toOption.map (·.map fun | .same => "" | .differs w => w | .unclear w => w) ==
  some ["input traps with assert, output returns 11", ""]

def spoiltFirst : List Module := [modTest [plus, ownTest, bareTest], modTest [plus, ownTest, ownTest], modTest [plus, bareTest, ownTest]]

#guard (match widened wellCheck [Apart.never, Apart.never] [Apart.never, Apart.stage] spoiltFirst 3 [] with
  | .ok (on, x) => (on, x.report.refused.map fun r => (r.fn, r.stage)) == ([1], [(2, 0)]) &&
      (x.report.texts 0 (x.read.headD nothing) x.read.tail)[1]?.any fun M => !Apart.tested M 2
  | .error _ => false)

theorem put_back {W : World} (h : ∀ w, W.fnAt w ≠ some 1) (k : ∃ w, W.fnAt w = some 2) :
    Apart.under W (mix (modTest [plus, ownTest, bareTest]) (modTest [plus, ownTest, ownTest]) [2]) ∧
      ¬ Apart.under W (modTest [plus, ownTest, ownTest]) := by
  refine ⟨fun w f hf => match f with
    | 0 => by decide +kernel
    | 1 => (h w hf).elim
    | 2 => by decide +kernel
    | n + 3 => by
      have : ¬ n + 3 < (modTest [plus, ownTest, ownTest]).fns.size := Nat.not_lt.mpr (Nat.le_add_left 3 n)
      simp only [Apart.tested, Module.block?, Module.body?, mix_fn, this, ite_false, Option.bind_none], fun g => ?_⟩
  obtain ⟨w, hw⟩ := k
  exact absurd (g w 2 hw) (by decide +kernel)

end Ir.Gate.Small

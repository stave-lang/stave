import A64Safe.UbEscape
import A64Safe.UbBail
import A64Safe.UbWitness

set_option autoImplicit false

namespace A64Safe.Ub.Session

open A64 A64Run A64Safe.Ub A64Safe.Ub.Witness

inductive Phase where
  | init
  | req
  | reset
  | shutdown
  deriving DecidableEq, Repr

/-- System state for the multi-request lifecycle automaton; each arena entry is `(base, size, arenaId)`. -/
structure SysState where
  phase : Phase
  mem : Mem
  arenas : List (Nat × Nat × Nat)
  globVals : List (Nat × BitVec 64)
  halfBuilt : Bool

structure HandlerSpec where
  name : String
  arenaFree : Bool
  bailAtomic : Bool
  deriving DecidableEq, Repr

def inArena (arenas : List (Nat × Nat × Nat)) (v : BitVec 64) : Prop :=
  ∃ b ∈ arenas, b.1 ≤ v.toNat ∧ v.toNat < b.1 + b.2.1

/-- Invariant: no global pointer targets any live arena block and no object is half-initialized. -/
def GlobalClean (s : SysState) : Prop :=
  (∀ gv ∈ s.globVals, ¬ inArena s.arenas gv.2) ∧ s.halfBuilt = false

inductive SessionStep (hs : List HandlerSpec) : SysState → SysState → Prop where
  | initOk {s s' : SysState} :
      s.phase = .init →
      s'.phase = .req →
      GlobalClean s' →
      SessionStep hs s s'
  | reqCall {s s' : SysState} (h : HandlerSpec) :
      s.phase = .req →
      h ∈ hs →
      h.arenaFree = true →
      s'.phase = .req →
      (∀ b, b ∈ s.arenas → b ∈ s'.arenas) →
      s'.halfBuilt = false →
      (∀ gv, gv ∈ s'.globVals → ¬ inArena s'.arenas gv.2) →
      SessionStep hs s s'
  | arenaReset {s s' : SysState} (a : Nat) :
      s.phase = .req →
      s'.phase = .req →
      s'.arenas = s.arenas.filter (fun b => b.2.2 != a) →
      s'.globVals = s.globVals →
      s'.halfBuilt = s.halfBuilt →
      s'.mem = ((s.arenas.filter (fun b => b.2.2 == a)).map (fun b => (b.1, b.2.1))).foldl
        (fun m r => unmapRange r.1 r.2 m) s.mem →
      SessionStep hs s s'
  | bailoutToShutdown {s s' : SysState} (h : HandlerSpec) :
      s.phase = .req →
      h ∈ hs →
      h.bailAtomic = true →
      s'.phase = .shutdown →
      s'.arenas = s.arenas →
      s'.globVals = s.globVals →
      s'.halfBuilt = false →
      SessionStep hs s s'
  | normalShutdown {s s' : SysState} :
      s.phase = .req →
      s'.phase = .shutdown →
      s'.arenas = s.arenas →
      s'.globVals = s.globVals →
      s'.halfBuilt = s.halfBuilt →
      SessionStep hs s s'

inductive SessionReach (hs : List HandlerSpec) : SysState → SysState → Prop where
  | refl {s : SysState} : SessionReach hs s s
  | step {s1 s2 s3 : SysState} :
      SessionReach hs s1 s2 → SessionStep hs s2 s3 → SessionReach hs s1 s3

private theorem foldl_unmapRange_other (rs : List (Nat × Nat)) (m : Mem) (p : BitVec 64)
    (hdisj : ∀ r ∈ rs, ¬ (r.1 ≤ p.toNat ∧ p.toNat < r.1 + r.2)) :
    rs.foldl (fun acc r => unmapRange r.1 r.2 acc) m p = m p := by
  induction rs generalizing m with
  | nil => rfl
  | cons r rest ih =>
    rw [List.foldl_cons]
    rw [ih (unmapRange r.1 r.2 m) (fun q hq => hdisj q (List.mem_cons.mpr (Or.inr hq)))]
    unfold unmapRange
    exact if_neg (hdisj r (List.mem_cons.mpr (Or.inl rfl)))

theorem session_reset_preserves_globals {s s' : SysState} {a : Nat}
    (hclean : GlobalClean s)
    (harenas : s'.arenas = s.arenas.filter (fun b => b.2.2 != a))
    (hglobs : s'.globVals = s.globVals)
    (hhalf : s'.halfBuilt = s.halfBuilt)
    (hmem : s'.mem = ((s.arenas.filter (fun b => b.2.2 == a)).map (fun b => (b.1, b.2.1))).foldl
      (fun m r => unmapRange r.1 r.2 m) s.mem) :
    GlobalClean s' ∧
      (∀ gv ∈ s'.globVals, ∀ b ∈ s.arenas.filter (fun b => b.2.2 == a),
        ¬ (b.1 ≤ gv.2.toNat ∧ gv.2.toNat < b.1 + b.2.1)) ∧
      (∀ gv ∈ s'.globVals, s'.mem gv.2 = s.mem gv.2) := by
  have hclean' : GlobalClean s' := by
    refine ⟨?_, ?_⟩
    · intro gv hgv hin
      rw [hglobs] at hgv
      rw [harenas] at hin
      obtain ⟨b, hb, hrange⟩ := hin
      exact hclean.1 gv hgv ⟨b, (List.mem_filter.mp hb).1, hrange⟩
    · rw [hhalf]
      exact hclean.2
  have houtside : ∀ gv ∈ s'.globVals, ∀ b ∈ s.arenas.filter (fun b => b.2.2 == a),
      ¬ (b.1 ≤ gv.2.toNat ∧ gv.2.toNat < b.1 + b.2.1) := by
    intro gv hgv b hb hrange
    rw [hglobs] at hgv
    exact hclean.1 gv hgv ⟨b, (List.mem_filter.mp hb).1, hrange⟩
  refine ⟨hclean', houtside, ?_⟩
  intro gv hgv
  rw [hmem]
  refine foldl_unmapRange_other _ s.mem gv.2 ?_
  intro r hr
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
  exact houtside gv hgv b hb

theorem session_step_preserves {hs : List HandlerSpec} {s s' : SysState}
    (hclean : GlobalClean s) (hstep : SessionStep hs s s') : GlobalClean s' := by
  cases hstep with
  | initOk _ _ hclean' => exact hclean'
  | reqCall _ _ _ _ _ _ hhalf hdisj => exact ⟨hdisj, hhalf⟩
  | arenaReset _ _ _ harenas hglobs hhalf hmem =>
    exact (session_reset_preserves_globals hclean harenas hglobs hhalf hmem).1
  | bailoutToShutdown _ _ _ _ _ harenas hglobs hhalf =>
    exact ⟨by rw [harenas, hglobs]; exact hclean.1, hhalf⟩
  | normalShutdown _ _ harenas hglobs hhalf =>
    exact ⟨by rw [harenas, hglobs]; exact hclean.1, by rw [hhalf]; exact hclean.2⟩

theorem session_safe {hs : List HandlerSpec} {s0 s : SysState}
    (h0 : GlobalClean s0) (hr : SessionReach hs s0 s) : GlobalClean s := by
  induction hr with
  | refl => exact h0
  | step _ hstep ih => exact session_step_preserves ih hstep

inductive PhaseAction where
  | run (pc : BitVec 64) (rs : List (Nat × Nat)) (evs : List CallEv) (tail : Nat) (retPc : BitVec 64)
  | resetArena (arena : Nat)
  | bail (pc : BitVec 64) (rs : List (Nat × Nat)) (evs : List CallEv)

private def runActionsAux :
    List PhaseAction → State → List (Nat × Nat × Nat) → List (Nat × Nat) → Bool →
      Option (State × List (Nat × Nat × Nat) × List (Nat × Nat) × Bool)
  | [], s, blks, unmapped, bailed => some (s, blks, unmapped, bailed)
  | .run pc rs evs tail retPc :: rest, s, blks, unmapped, bailed =>
    let s0 := resetForPhase2 s pc rs []
    match runPhase evs s0 blks with
    | some (s1, blks', false) =>
      match runN tail s1 with
      | some t =>
        if t.pc != retPc then none
        else runActionsAux rest (resetForPhase2 t retPc [] []) blks' unmapped bailed
      | none => none
    | _ => none
  | .resetArena arena :: rest, s, blks, unmapped, bailed =>
    let gone := (blks.filter fun b => b.2.2 == arena).map fun b => (b.1, b.2.1)
    if gone.isEmpty then none
    else
      let kept := blks.filter fun b => b.2.2 != arena
      let mem' := gone.foldl (fun m r => unmapRange r.1 r.2 m) s.mem
      runActionsAux rest { s with mem := mem' } kept (unmapped ++ gone) bailed
  | .bail pc rs evs :: rest, s, blks, unmapped, _ =>
    let s0 := resetForPhase2 s pc rs []
    match runPhase evs s0 blks with
    | some (s1, blks', true) =>
      runActionsAux rest (resetForPhase2 s1 s1.pc [] []) blks' unmapped true
    | _ => none

def runActions (actions : List PhaseAction) (s : State) (blks : List (Nat × Nat × Nat))
    (unmapped : List (Nat × Nat)) :
    Option (State × List (Nat × Nat × Nat) × List (Nat × Nat) × Bool) :=
  runActionsAux actions s blks unmapped false

/-- Executes a sequence of lifecycle phases followed by a faulting final phase inside the kernel. -/
def multiPhaseChk (s0 : State) (actions : List PhaseAction)
    (finalPc : BitVec 64) (finalRs : List (Nat × Nat)) (finalEvs : List CallEv)
    (finalTail : Nat) (faultPc : BitVec 64) : Bool :=
  match runActions actions s0 [] [] with
  | some (s1, blks, unmapped, bailed) =>
    let s2 := resetForPhase2 s1 finalPc finalRs []
    match runPhase finalEvs s2 blks with
    | some (s2', _, false) =>
      match runN finalTail s2' with
      | some t =>
        t.pc == faultPc &&
          (if !unmapped.isEmpty then
            (touches t).any (fun x => unmapped.any fun r =>
              decide (x.a.toNat < r.1 + r.2 ∧ r.1 < x.a.toNat + x.len)) &&
              (next1 t).isNone
          else if bailed then
            (touches t).any (fun x => x.a == 0#64) || (next1 t).isNone
          else
            (next1 t).isNone)
      | none => false
    | _ => false
  | none => false

end A64Safe.Ub.Session

import WasmLeaf.CloseCheck
import WasmLeaf.DataPair
import WasmLeaf.CallSites

set_option autoImplicit false

namespace WasmLeaf.Pair

open Ir (World FnId)
open Wasm (FltTy Value Memory Instr Frame State)

def scalarOnly (N : Wasm.Module) : Bool := N.code.all fun b => b.code.all fun i => match i with | .vec _ => false | _ => true

def nanOf (N : Wasm.Module) (a : State) : Value :=
  match Wasm.step N a with
  | .ask .number k => if (k (FltTy.nan .f32)).isSome then FltTy.nan .f32 else FltTy.nan .f64
  | _ => .i32 0

theorem result_asks {t : FltTy} {keeps loose : Bool} {n : Nat} {st : List Value} {m : Memory} {q : Wasm.Ask}
    {k : Value → Option (List Value × Memory)} (h : t.result keeps loose n st m = .ask q k) : ∃ t, (k (FltTy.nan t)).isSome = true := by
  unfold FltTy.result at h
  split at h
  · cases h
  · split at h
    · cases h; exact ⟨t, by rw [FltTy.reply_nan]; rfl⟩
    · cases h

theorem plain_asks {most : Nat} {i : Instr} {st : List Value} {m : Memory}
    {k : Value → Option (List Value × Memory)} (hv : ∀ v, i ≠ .vec v) (h : Wasm.plain most i st m = .ask .number k) :
    ∃ t, (k (FltTy.nan t)).isSome = true := by
  unfold Wasm.plain at h
  split at h
  all_goals first
    | exact result_asks h
    | cases h
    | exact absurd rfl (hv _)
    | (split at h <;> first | exact result_asks h | cases h | (split at h <;> first | exact result_asks h | cases h))

theorem leave_asks {s : State} {fr : Frame} {rest : List Frame} {q : Wasm.Ask} {k : Value → Option State} : Wasm.leave s fr rest ≠ .ask q k := by
  intro h
  unfold Wasm.leave at h
  split at h
  · cases h
  · split at h <;> cases h

theorem branch_asks {s : State} {fr : Frame} {rest : List Frame} {l : Nat} {q : Wasm.Ask} {k : Value → Option State} :
    Wasm.branch s fr rest l ≠ .ask q k := by
  intro h
  unfold Wasm.branch at h
  split at h
  · exact leave_asks h
  · split at h
    · cases h
    · split at h <;> cases h

theorem invoke_asks {M : Wasm.Module} {s : State} {fr : Frame} {rest : List Frame} {f : Nat} {q : Wasm.Ask} {k : Value → Option State} :
    Wasm.invoke M s fr rest f ≠ .ask q k := by
  intro h
  unfold Wasm.invoke at h
  repeat (first | cases h | split at h)

theorem exec_asks {M : Wasm.Module} {b : Wasm.Body} {s : State} {fr : Frame} {rest : List Frame} {i : Instr} {k : Value → Option State}
    (hv : ∀ v, i ≠ .vec v) (h : Wasm.exec M b s fr rest i = .ask .number k) : ∃ t, (k (FltTy.nan t)).isSome = true := by
  unfold Wasm.exec at h
  split at h
  all_goals repeat first
    | cases h
    | exact absurd h leave_asks
    | exact absurd h branch_asks
    | exact absurd h invoke_asks
    | (rename_i hp; exact have ⟨t, ht⟩ := plain_asks hv hp; ⟨t, by rw [Option.isSome_map]; exact ht⟩)
    | split at h

theorem nanOf_ok {N : Wasm.Module} (hN : scalarOnly N = true) (a : State) (k : Value → Option State)
    (h : Wasm.step N a = .ask .number k) : (k (nanOf N a)).isSome = true := by
  have key : ∃ t, (k (FltTy.nan t)).isSome = true := by
    unfold Wasm.step at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i b hb
        split at h
        · cases h
        · rename_i i hi
          refine exec_asks (fun v e => ?_) h
          subst e
          unfold Wasm.Module.body? at hb
          split at hb
          · cases hb
          · have h1 := Array.all_eq_true_iff_forall_mem.mp hN b (Array.mem_of_getElem? hb)
            have h2 := Array.all_eq_true_iff_forall_mem.mp h1 _ (Array.mem_of_getElem? hi)
            cases h2
  unfold nanOf
  rw [h]
  dsimp only
  by_cases h1 : (k (FltTy.nan .f32)).isSome = true
  · rw [ite_eq_left h1]; exact h1
  · rw [ite_eq_right h1]
    obtain ⟨t, ht⟩ := key
    cases t with
    | f32 => exact absurd ht h1
    | f64 => exact ht

def Prog.marked (P : Prog) (w : Nat) (l : List (Nat × Ir.TrapKind × Option Nat)) : Prog :=
  { P with siteAt := fun v pc => if v = w then l.lookup pc else none }

structure Guess where
  way : Way := .none
  sites : List (Nat × Ir.TrapKind × Option Nat) := []

def guess (P : Prog) (M : Ir.Module) (fuel : Nat) (f : FnId) : Guess :=
  match P.fn f with
  | none => {}
  | some w =>
    let other : Unit → Guess := fun _ => match leafSites P M f P.lo false with
      | .ok l => ⟨.leaf, l⟩
      | .error _ => {}
    match Path.sitesIn P M fuel f with
    | .ok l => if Path.accept (Prog.marked P w l) M fuel f then ⟨.path, l⟩ else other ()
    | .error _ => other ()

def Sites.of (P : Prog) (gs : Array Guess) (fns : Array FnId) : Sites := fun w pc =>
  match fns[w]? with
  | some f => if P.fn f = some w then (gs.getD f {}).sites.lookup pc else none
  | none => none

theorem found_placed {M : Ir.Module} {N : Wasm.Module} {sites : Sites} {pick : State → Value} {limit : Nat}
    (h : slotsOk (find M N sites pick limit).prog M.fns.size (reachesFn N (find M N sites pick limit).pairs.fn) = true)
    (hs : N.tableSize ≤ 2 ^ 32) : ∃ W : World, Placed (find M N sites pick limit).prog W := by
  obtain ⟨W, h1, _⟩ := placed_world _ _ _ h hs
  exact ⟨W, h1⟩

theorem found_entry {M : Ir.Module} {N : Wasm.Module} {sites : Sites} {way : FnId → Way} {limit fuel size u left : Nat} {H : Type} {host : Host H}
    {W : World} {g : FnId} {e : Tail} (hN : scalarOnly N = true)
    (h : programOk (find M N sites (nanOf N) limit).prog M
      ((joined way (find M N sites (nanOf N) limit).prog M fuel).table size).closed g u e = true)
    (hW : Placed (find M N sites (nanOf N) limit).prog W) (hl : left ≤ limit + 1) (h0 : H) :
    ∃ s a, N.instance left = some s ∧ s.enter N u [] = some a ∧
      Loaded (find M N sites (nanOf N) limit).prog W M.tab (Ir.image (pieces (find M N sites (nanOf N) limit).prog M.tab)) ∧
      (Fault (find M N sites (nanOf N) limit).prog a ∨
        ∃ ch s0, Ir.start M ch g [] (Ir.image (pieces (find M N sites (nanOf N) limit).prog M.tab)) = some s0 ∧
          Finish (find M N sites (nanOf N) limit).prog M W host g e s0 (a, h0)) := by
  have hs : stackOk (find M N sites (nanOf N) limit).prog = true := by
    simp only [programOk, Bool.and_eq_true] at h
    exact h.1.1.1.1
  exact whole_program (find_ok hs (nanOf_ok hN)) hW h hl h0

theorem found_function {M : Ir.Module} {N : Wasm.Module} {sites : Sites} {way : FnId → Way} {limit fuel size : Nat} {H : Type} {host : Host H}
    {W : World} {f : FnId} (hN : scalarOnly N = true) (hs : stackOk (find M N sites (nanOf N) limit).prog = true)
    (h : ((joined way (find M N sites (nanOf N) limit).prog M fuel).table size).closed.shut.getD f false = true)
    (hW : Placed (find M N sites (nanOf N) limit).prog W) : Meets (find M N sites (nanOf N) limit).prog host W M f :=
  closed_all (fun _ _ k => joined_goal (find_ok hs (nanOf_ok hN)) hW k) h

theorem found_full {M : Ir.Module} {N : Wasm.Module} {sites : Sites} {pick : State → Value} {limit : Nat} {a : State}
    (h : Fault (find M N sites pick limit).prog a) : Wasm.step N a = .full ∨ ∃ w, a.at? = some (w, 0) ∧
      (sp a < highFloor ∨ ∃ f, (find M N sites pick limit).prog.fn f = some w ∧ sp a < highFloor + frameMost M f) := by
  cases h with
  | engine h => exact .inl h
  | @frame b w h1 h2 _ _ =>
    refine .inr ⟨w, h1, ?_⟩
    obtain ⟨h3, h4⟩ := find_room M N sites pick limit w
    rcases h4 with h4 | ⟨f, h4, h5⟩
    · exact .inl (by omega)
    · exact .inr ⟨f, h4, by omega⟩

def tails : List Tail := [.keep, .drop, .wrap]

def startName : List UInt8 := "_start".toUTF8.toList

def memoryName : List UInt8 := "memory".toUTF8.toList

def symbols (M : Ir.Module) : List (List UInt8 × FnId) :=
  (List.range M.fns.size).filterMap fun f => (M.head? f).bind fun h => if h.hasBody then h.symbol.map fun s => (s.toUTF8.toList, f) else none

def entries (M : Ir.Module) : List (List UInt8 × FnId) := (M.tab.main.toList.map fun g => (startName, g)) ++ symbols M

def wired (P : Prog) (M : Ir.Module) (x : List UInt8 × FnId) : Bool :=
  (P.mod.exported x.1).any fun u => tails.any fun e => outer P M x.2 u e

def exportFits (M : Ir.Module) (x : Wasm.Export) : Bool :=
  match x.kind with
  | .func => (entries M).any fun y => decide (y.1 = x.name)
  | .memory => decide (x.name = memoryName) && decide (x.index = 0)
  | _ => false

def exportsOk (P : Prog) (M : Ir.Module) : Bool :=
  P.mod.exports.all (exportFits M) && P.mod.exports.any (fun x => decide (x.kind = .memory)) && (entries M).all (wired P M)

def handlerOk (P : Prog) (M : Ir.Module) (c : Closed) : Bool :=
  match named M handlerPath with
  | some f => (P.fn f).isSome && decide (P.handler = P.fn f) && c.shut.getD f false
  | none => false

def groundOk (P : Prog) (M : Ir.Module) (fn : Array (Option Nat)) : Bool :=
  scalarOnly P.mod && stackOk P && slotsOk P M.fns.size (reachesFn P.mod fn) && decide (P.mod.tableSize ≤ 2 ^ 32)

def wholeOk (P : Prog) (M : Ir.Module) (fn : Array (Option Nat)) (c : Closed) : Bool :=
  groundOk P M fn && dataOk P M.tab && elemsInside P.mod && handlerOk P M c && M.tab.main.isSome && exportsOk P M &&
    (entries M).all fun x => c.shut.getD x.2 false

theorem found_program {M : Ir.Module} {N : Wasm.Module} {sites : Sites} {way : FnId → Way} {limit fuel size : Nat}
    (h : wholeOk (find M N sites (nanOf N) limit).prog M (find M N sites (nanOf N) limit).pairs.fn
      ((joined way (find M N sites (nanOf N) limit).prog M fuel).table size).closed = true) :
    (∃ W : World, Placed (find M N sites (nanOf N) limit).prog W) ∧ (∃ g, M.tab.main = some g ∧ (startName, g) ∈ entries M) ∧
    (∀ x ∈ N.exports, x.kind = .func → ∃ g, (x.name, g) ∈ entries M) ∧
    ∀ (W : World), Placed (find M N sites (nanOf N) limit).prog W → ∀ {H : Type} (host : Host H),
      (∃ f, named M handlerPath = some f ∧ (find M N sites (nanOf N) limit).prog.handler = (find M N sites (nanOf N) limit).prog.fn f ∧
        Meets (find M N sites (nanOf N) limit).prog host W M f) ∧
      ∀ (left : Nat), left ≤ limit + 1 → ∀ (h0 : H), ∀ n g, (n, g) ∈ entries M →
        ∃ u e s a, N.exported n = some u ∧ N.instance left = some s ∧ s.enter N u [] = some a ∧
          Loaded (find M N sites (nanOf N) limit).prog W M.tab (Ir.image (pieces (find M N sites (nanOf N) limit).prog M.tab)) ∧
          (Fault (find M N sites (nanOf N) limit).prog a ∨
            ∃ ch s0, Ir.start M ch g [] (Ir.image (pieces (find M N sites (nanOf N) limit).prog M.tab)) = some s0 ∧
              Finish (find M N sites (nanOf N) limit).prog M W host g e s0 (a, h0)) := by
  have hmod : (find M N sites (nanOf N) limit).prog.mod = N := rfl
  simp only [wholeOk, groundOk, exportsOk, Bool.and_eq_true, decide_eq_true_eq, hmod] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, ⟨⟨h9, _⟩, h10⟩⟩, h11⟩ := h
  refine ⟨found_placed h3 h4, ?_, fun x hx hk => ?_, fun W hW H host => ⟨?_, fun left hl h0 n g hg => ?_⟩⟩
  · obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp h8
    refine ⟨g, hg, ?_⟩
    unfold entries
    rw [hg]
    exact List.mem_append_left _ (List.mem_cons_self ..)
  · have := List.all_eq_true.mp h9 x hx
    unfold exportFits at this
    rw [hk] at this
    obtain ⟨y, hy, e⟩ := List.any_eq_true.mp this
    have e : y.1 = x.name := of_decide_eq_true e
    exact ⟨y.2, e ▸ hy⟩
  · unfold handlerOk at h7
    split at h7
    · rename_i f hf
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h7
      exact ⟨f, hf, h7.1.2, found_function h1 h2 h7.2 hW⟩
    · cases h7
  · have hw := List.all_eq_true.mp h10 _ hg
    have hs := List.all_eq_true.mp h11 _ hg
    unfold wired at hw
    cases hu : (find M N sites (nanOf N) limit).prog.mod.exported n with
    | none => rw [hu] at hw; cases hw
    | some u =>
    rw [hu] at hw
    obtain ⟨e, _, he⟩ := List.any_eq_true.mp hw
    have hp : programOk (find M N sites (nanOf N) limit).prog M
        ((joined way (find M N sites (nanOf N) limit).prog M fuel).table size).closed g u e = true := by
      simp only [programOk, Bool.and_eq_true]
      exact ⟨⟨⟨⟨h2, h5⟩, h6⟩, hs⟩, he⟩
    obtain ⟨s, a, r1, r2, r3, r4⟩ := found_entry h1 hp hW hl h0
    exact ⟨u, e, s, a, hu, r1, r2, r3, r4⟩

end WasmLeaf.Pair

import Boundary.Callback
import Boundary.Zeroed
import Boundary.Launch
import Boundary.Shared
import Boundary.WideRecords
import Boundary.Poison
import Boundary.Accepts
import Boundary.Looks
import Boundary.Stored
import Boundary.Casts

open Model

namespace Boundary

section Runs

inductive Ending (α : Type) where
  | value (a : α)
  | trap
  | undefined
deriving DecidableEq, Repr

def ending {α : Type} : Res α → Ending α
  | .ok a _ => .value a
  | .stop _ => .trap
  | .ub => .undefined

example : (packedBuf [7] 3).Holds (filling [7] 3).mem [7] ∧ Honest (filling [7] 3) :=
  ⟨packed_holds _ _, filling_honest _ _⟩

example : ending (script true (packedBuf [7] 3) [.read, .get 3, .set 0 9, .clear, .read, .get 3] (filling [7] 3)) =
    .value ⟨⟨0, 0, [0]⟩, 4, 4⟩ := by decide

example : ending (script true (packedBuf [] 1) [.read, .get 3] boasting) = .trap := by decide

example : ending (script false (packedBuf [] 1) [.read, .get 3] boasting) = .undefined := by decide

example : ending (script true (packedBuf [7] 1) [.get 1] (filling [7] 1)) = .trap := by decide

example : (ending (zeroedScript (packedBuf [] 1) [.read, .get 0] silent)) = .value ⟨⟨0, 0, [0]⟩, 1, 1⟩ := by decide

example : Tidy silent := ⟨fun _ _ _ _ he => by cases he⟩

example : ending (lendAcross (packedBuf [7] 3) 0 (filling [7] 3)) = .value 7 := by decide

example : ending (fetchOnce (packedBuf [7] 0) fickle) = .value 7 := by decide

example : ending (copyThen true (packedBuf [7] 0) (packedBuf [] 0) 2 0 9 (lasting 0)) = .value 9 := by decide

example : ending (copyThen true (packedBuf [7] 0) (packedBuf [] 0) 2 0 9 (lasting 1)) = .trap := by decide

example : ending (lendAcrossCalls (packedBuf [7] 0) risingWord [.item 0, .call, .item 0, .callOnLocal 4, .item 0] rising) =
    .value [(0, 7), (0, 7), (0, 7)] := by decide +kernel

example : (packedBuf [7] 0).Holds rising.mem [7] ∧ risingWord.Holds rising.mem [0] ∧ rising.mem.Fresh ∧ Tidy rising := by
  exact ⟨withWord_holds (packed_holds [7] 0) Nat.zero_lt_one, word_holds, withWord_fresh (packed_fresh [7] 0), rising_honest.tidy⟩

example : ending (loadOnce risingWord (packedBuf [7] 0) rising) = .value 7 := by decide

example : ending (sendThen (packedBuf [7] 0) [0, 0] 0 9 { mem := packed [7] 0 }) = .value 9 := by decide

example : ending ((do scriptStored risingWord.ptr (packedBuf [] 1) [.read, .set 0 5, .get 0]; Act.read risingWord.ptr)
    { filling [] 1 with mem := withWord (packed [] 1) 0 }) = .value 1 := by decide

example : ending (readWrapped false (packedBuf [] 1) refusing) = .trap := by decide

example : ending (readSome true (packedBuf [] 1) refusing) = .value (packedBuf [] 1) := by decide

def twoRecords : List Nat := List.replicate 16 0 ++ [20, 0, 4, 97] ++ List.replicate 16 0 ++ [24, 0, 8, 98, 99, 0, 0, 0]

example : ending (walk (packedBuf twoRecords 0) 44 44 0 { mem := packed twoRecords 0 }) = .value [(0, 20), (20, 24)] := by
  decide +kernel

example : ending (walkWide (packedBuf twoRecords 0) 44 44 0 { mem := packed twoRecords 0 }) = .value [(0, 20), (20, 24)] := by
  decide +kernel

def longRecord : List Nat := List.replicate 16 0 ++ [20, 1, 8] ++ List.replicate 257 97

example : spans (wideLen longRecord) 276 276 0 = [(0, 276)] := by decide +kernel

example : spans (byteLen longRecord) 276 276 0 = [(0, 20), (20, 97), (117, 97)] := by decide +kernel

end Runs

section Imported

open Checked

def readFn : Checked.Fn := { params := [0], ret := some 0, valTy := [], consts := [], body := none, known := .none }

def failFn : Checked.Fn := { params := [], ret := none, valTy := [], consts := [], body := none, known := .ensuresFailed }

def readModule : Module := { fns := [readFn, failFn], types := [u64, boolRow], cell := none }

def atMostRoom : Test := ⟨.le, .result, .arg 0⟩

def atLeastRoom : Test := ⟨.ge, .result, .arg 0⟩

def readTested (ts : List Test) : Module :=
  guardImport readModule 0 1 readFn (testClauses 1 ts) (List.replicate ts.length 1) []

theorem read_init (ts : List Test) :
    Init (guardProg readModule 0 1 readFn (testClauses 1 ts) (List.replicate ts.length 1) []) [.int 10] roomEnv := by
  refine ⟨_, rfl, ⟨rfl, ?_⟩, ?_, rfl⟩
  · intro i p x h1 h2
    match i, h2 with
    | 0, h2 =>
      cases h1; cases h2
      exact ⟨0, rfl, int_fits rfl (by decide) (by decide)⟩
    | i + 1, h2 => cases h2
  · intro i p x h1 h2 t ht hf
    match i, h2 with
    | 0, _ =>
      cases h1; cases ht
      have : FrozenRef readModule 0 := hf
      exact absurd this (by decide)
    | i + 1, h2 => cases h2

theorem read_enters (ts : List Test) : Enter (readTested ts) 0 [.int 10] ⟨0, 0, 0, roomEnv⟩ :=
  ⟨_, _, guard_prog (by decide), rfl, read_init ts, rfl, rfl, rfl⟩

def answers (z : Int) : Foreign := fun _ _ a => a = .ret (some (.int z))

theorem read_returns (ts : List Test) (z : Int) (h0 : 0 ≤ z) (h1 : z ≤ 2 ^ 64 - 1)
    (hw : ∀ t ∈ ts, t.left.Within 1 ∧ t.right.Within 1)
    (hd : ∀ t ∈ ts, t.Decided (guardFn readModule 1 readFn (testClauses 1 ts) (List.replicate ts.length 1) []) [.int 10] (some (.int z))) :
    ∃ tr, MReach 2 (readTested ts) (answers z) (.run ⟨0, 0, 0, roomEnv⟩ []) tr (.ret (some (.int z)) []) :=
  ⟨_, guarded_accepts (w := 0) (boolTy := 1) (retTy := 0) (r := .int z) (by decide) rfl rfl rfl rfl hw (read_init ts)
    (fun y hy => by cases List.mem_singleton.mp hy; exact fun _ h => by cases h) (fun _ h => by cases h)
    (int_fits rfl h0 h1) rfl hd⟩

theorem read_bounded (F : Foreign) {f₀ : Frame} {room : Int} (h₀ : Enter (readTested [atMostRoom]) 0 [.int room] f₀)
    {tr : List Event} {z : Int} (hr : MReach 2 (readTested [atMostRoom]) F (.run f₀ []) tr (.ret (some (.int z)) [])) :
    z ≤ room := by
  obtain ⟨r, he, h⟩ := guarded_result (M := readModule) (w := 0) (fail := 1) (fn := readFn) (ts := [atMostRoom])
    (by decide) rfl rfl (by intro t ht; cases List.mem_singleton.mp ht; decide) F h₀ hr
  cases he
  exact h atMostRoom List.mem_cons_self z room rfl rfl

theorem read_reaches : ∃ F tr, Enter (readTested [atMostRoom]) 0 [.int 10] ⟨0, 0, 0, roomEnv⟩ ∧
    MReach 2 (readTested [atMostRoom]) F (.run ⟨0, 0, 0, roomEnv⟩ []) tr (.ret (some (.int 7)) []) := by
  obtain ⟨tr, h⟩ := read_returns [atMostRoom] 7 (by decide) (by decide)
    (by intro t ht; cases List.mem_singleton.mp ht; decide)
    (by intro t ht; cases List.mem_singleton.mp ht; exact ⟨7, 10, rfl, rfl, by decide⟩)
  exact ⟨_, tr, read_enters _, h⟩

theorem untested_import_exceeds : ∃ F tr, Enter (readTested []) 0 [.int 10] ⟨0, 0, 0, roomEnv⟩ ∧
    MReach 2 (readTested []) F (.run ⟨0, 0, 0, roomEnv⟩ []) tr (.ret (some (.int 11)) []) := by
  obtain ⟨tr, h⟩ := read_returns [] 11 (by decide) (by decide) (fun _ h => by cases h) (fun _ h => by cases h)
  exact ⟨_, tr, read_enters _, h⟩

theorem wrong_test_exceeds : ∃ F tr, Enter (readTested [atLeastRoom]) 0 [.int 10] ⟨0, 0, 0, roomEnv⟩ ∧
    MReach 2 (readTested [atLeastRoom]) F (.run ⟨0, 0, 0, roomEnv⟩ []) tr (.ret (some (.int 11)) []) := by
  obtain ⟨tr, h⟩ := read_returns [atLeastRoom] 11 (by decide) (by decide)
    (by intro t ht; cases List.mem_singleton.mp ht; decide)
    (by intro t ht; cases List.mem_singleton.mp ht; exact ⟨11, 10, rfl, rfl, by decide⟩)
  exact ⟨_, tr, read_enters _, h⟩

def roomPact : Nat → Pact
  | 0 => { post := fun ys v => atMostRoom.Holds (guardFn readModule 1 readFn (testClauses 1 [atMostRoom]) [1] []) ys v }
  | _ => {}

theorem read_plan_ok : PlanOk (readTested [atMostRoom]) roomPact (fun _ => {}) := by
  intro g P hP
  match g with
  | 0 =>
    have := (guard_prog (M := readModule) (w := 0) (fail := 1) (fn := readFn) (cs := testClauses 1 [atMostRoom])
      (locals := [1]) (consts := []) (by decide)).symm.trans hP
    cases this
    refine wrapper_fn_ok (g := 2) (fail := 1) (k := 1) (cs := [atMostRoom.clause 1 2])
      (E := fun _ => atMostRoom.Holds (guardFn readModule 1 readFn (testClauses 1 [atMostRoom]) [1] [])) rfl ?_ ?_ ?_
    · intro c hc I hI r hr
      cases List.mem_singleton.mp hc; cases List.mem_singleton.mp hI; cases hr
      decide
    · intro c hc
      cases List.mem_singleton.mp hc
      exact test_proves atMostRoom trivial (by decide)
    · intro ys r h
      exact h _ List.mem_cons_self
  | 1 => cases hP
  | 2 => cases hP
  | n + 3 => cases hP

theorem read_foreign_keeps (F : Foreign) : ForeignKeeps (readTested [atMostRoom]) roomPact F :=
  guarded_import_keeps (M := readModule) (by decide) (fun _ _ => trivial) (fun h ys v h1 _ _ _ => by
    match h with
    | 0 => exact absurd rfl h1
    | n + 1 => exact trivial)

end Imported

end Boundary

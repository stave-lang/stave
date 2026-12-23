import Buffers.Script
import Buffers.ArenaMem
import Buffers.Fill
import Buffers.Cells
import Buffers.Jobs
import Buffers.Copy
import Buffers.Permute
import Buffers.Columns

open Model

namespace Buffers.Examples

inductive End where
  | done
  | trapped
  | undefined
deriving DecidableEq, Repr

def run {α : Type} (x : Act α) (w : World) : End × List Nat :=
  match x w with
  | .ok _ w' => (.done, w'.gone)
  | .stop w' => (.trapped, w'.gone)
  | .ub => (.undefined, [])

def resume {α β : Type} (x : Act α) (y : Act β) : Act β := fun w =>
  match x w with
  | .ok _ w' => y w'
  | .stop w' => y { w' with ask := fun _ _ _ => {} }
  | .ub => .ub

def calm : World := {}

def stopsAt (t : Nat) : World := { ask := fun t' _ _ => { stops := t' = t } }

def ops : List Op :=
  [.push 1, .push 2, .push 3, .push 4, .push 5, .swap 0 2, .set 1 9, .get 4, .reserve 20, .truncate 3, .swapRemove 0, .pop]

example : run (life ops) calm = (.done, [2, 5, 4, 1]) := by decide +kernel
example : run (life ops) (stopsAt 1) = (.trapped, []) := by decide +kernel
example : run (life ops) (stopsAt 2) = (.trapped, [2]) := by decide +kernel
example : run (life ops) (stopsAt 5) = (.trapped, [2, 5, 4]) := by decide +kernel
example : run (life [.pop, .truncate 3, .reserve 0]) calm = (.done, []) := by decide +kernel
example : run (life [.push 1, .get 1]) calm = (.trapped, []) := by decide +kernel

def four : Act Buf := do
  let (_, b) ← script Buf.fresh [.push 1, .push 2, .push 3, .push 4]
  return b

def swapUntested (b : Buf) (i j : Nat) : Act Unit := do
  Act.guard (i < b.len ∧ j < b.len)
  let x ← Act.take (b.ptr.add i)
  let y ← Act.take (b.ptr.add j)
  Act.write (b.ptr.add i) y
  Act.write (b.ptr.add j) x

example : run (do let b ← four; swapUntested b 0 1; dropBuf b) calm = (.done, [4, 3, 1, 2]) := by decide +kernel
example : run (do let b ← four; swapUntested b 1 1; dropBuf b) calm = (.undefined, []) := by decide +kernel
example : run (do let b ← four; swap b 1 1; dropBuf b) calm = (.done, [4, 3, 2, 1]) := by decide +kernel

def truncateKeepingLen (b : Buf) (n : Nat) : Act Buf := do
  let _ ← truncate b n
  return b

example : run (do let b ← four; let b ← truncateKeepingLen b 2; dropBuf b) calm = (.undefined, []) := by decide +kernel
example : run (do let b ← four; let b ← truncate b 2; dropBuf b) calm = (.done, [4, 3, 2, 1]) := by decide +kernel

def growFreeingFirst (b : Buf) (cap : Nat) : Act Buf := do
  match ← Act.alloc cap with
  | none => Act.trap
  | some p =>
    freeSized b.ptr b.cap
    moveSlots b.ptr p b.len
    return ⟨p, b.len, cap⟩

example : run (do let b ← four; growFreeingFirst b 8) calm = (.undefined, []) := by decide +kernel
example : run (do let b ← four; growTo b 2) calm = (.undefined, []) := by decide +kernel
example : run (do let b ← four; growTo b 8) calm = (.done, []) := by decide +kernel

def forgetful : Act Unit := do
  let b ← four
  dropBuf { b with cap := 1, len := 1 }

example : run forgetful calm = (.undefined, []) := by decide +kernel
example : run (do let b ← four; growTo { b with cap := 5 } 8) calm = (.undefined, []) := by decide +kernel

def dropAt (b : Buf) (i x : Nat) : Act Unit := resume (set b i x) (dropBuf b)
def dropAtLate (b : Buf) (i x : Nat) : Act Unit := resume (setLate b i x) (dropBuf b)

example : run (do let b ← four; dropAt b 1 9) (stopsAt 1) = (.undefined, []) := by decide +kernel
example : run (do let b ← four; dropAtLate b 1 9) (stopsAt 1) = (.done, [2, 4, 3, 9, 1]) := by decide +kernel
example : run (do let b ← four; resume (truncate b 1) (dropBuf { b with len := 2 })) (stopsAt 2) = (.done, [4, 3, 2, 1]) := by decide +kernel

def double (i : Nat) : Act Nat := do
  Act.outside
  return 2 * i

theorem double_polite (L : Nat) (gone : List Nat) :
    Polite double (fun i x => x = 2 * i) L (fun v => v.gone = gone) (fun v => v.gone = gone) := by
  refine ⟨fun v v' he h => he.gone.trans h, fun _ h => h, fun i v _ h => ?_⟩
  unfold double Act.outside
  refine Act.ensures_bind (R := fun _ v' => v'.gone = gone ∧ v'.mem = v.mem) ?_ ?_
  · refine ensures_step (reply_ok _ _ _) ?_
    split
    · exact h
    · exact ⟨h, rfl⟩
  · rintro _ v' ⟨h1, h2⟩
    exact ⟨rfl, h1, by rw [h2]; exact Nat.le_refl _, fun j => by rw [h2]⟩

def block4 : Mem := ⟨[⟨true, List.replicate 4 ⟨some 5, [([0], .active)]⟩⟩], 1⟩
def whole : Part := ⟨⟨0, 0, [0]⟩, 4⟩

theorem block4_slot {b o : Nat} {s : Slot} (h : block4.slotAt b o = some s) : s = ⟨some 5, [([0], .active)]⟩ := by
  obtain ⟨B, hB, hl, _⟩ := block_of_slot h
  rw [slot_of_block hB hl] at h
  have hb : b = 0 := by
    have := (List.getElem?_eq_some_iff.mp hB).1
    simp [block4] at this; exact this
  subst hb
  have : B = ⟨true, List.replicate 4 ⟨some 5, [([0], .active)]⟩⟩ := by simpa [block4] using hB.symm
  subst this
  exact List.eq_of_mem_replicate (List.mem_of_getElem? h)

theorem block4_fresh : block4.Fresh := by
  intro b o s h e he n hn
  rw [block4_slot h] at he
  rw [List.mem_singleton.mp he] at hn
  rw [List.mem_singleton.mp hn]
  exact Nat.zero_lt_one

theorem block4_full : Full block4 whole := by
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp only [whole] at hi; omega
  rcases this with rfl | rfl | rfl | rfl <;>
    exact ⟨⟨⟨some 5, [([0], .active)]⟩, rfl, by decide, by decide⟩, by decide⟩

example : ∃ (w : World) (q : Part), w.mem.Fresh ∧ Full w.mem q ∧ q.len = 4 :=
  ⟨{ mem := block4 }, whole, block4_fresh, block4_full, rfl⟩

theorem block4_holds : Buf.Holds block4 ⟨⟨0, 0, [0]⟩, 2, 4⟩ [5, 5] := by
  refine ⟨⟨by decide, rfl, rfl, fun i hi => ?_, fun _ => ⟨_, rfl, rfl, rfl⟩⟩, rfl, fun i hi => ?_⟩
  · have := (block4_full i hi).1
    simpa [whole] using this
  · have : i = 0 ∨ i = 1 := by simp only at hi; omega
    rcases this with rfl | rfl <;> decide

theorem block4_source : Source block4 whole [5, 5, 5, 5] := by
  refine ⟨rfl, fun i hi => ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by simp only [List.length_cons, List.length_nil] at hi; omega
  rcases this with rfl | rfl | rfl | rfl <;> exact ⟨⟨some 5, [([0], .active)]⟩, rfl, rfl, by decide, by decide⟩

example (o : Op) : ∃ (w : World) (b : Buf) (xs : List Nat), b.Holds w.mem xs ∧ xs = [5, 5] ∧
    Act.Ensures (step b o) w (fun _ _ => True) :=
  ⟨{ mem := block4 }, _, _, block4_holds, rfl,
    Act.ensures_mono (step_ok block4_holds o) (fun _ _ _ => trivial) (fun _ _ => trivial)⟩

example : ∃ (w : World) (b : Buf) (src : Part) (xs ys : List Nat), b.Holds w.mem xs ∧ Source w.mem src ys ∧
    ys.length = 4 ∧ (0 < src.len → 0 < b.cap → src.ptr.block ≠ b.ptr.block) :=
  ⟨{ mem := block4 }, Buf.fresh, whole, [], _, fresh_holds _, block4_source, rfl, fun _ h => absurd h (Nat.lt_irrefl _)⟩

example : ∃ (w : World) (p : Ptr), ∀ r ∈ columns 2 1 0 [1, 1], Full w.mem ⟨p.add r.1, r.2⟩ :=
  ⟨{ mem := block4 }, whole.ptr, fun r hr => full_sub block4_full (Nat.le_trans
    (columns_inside (by decide) [1, 1] 0 r hr).2 (by decide))⟩

example (us : List Use) : Act.Ensures (slabLife 1001 16 us) calm (fun _ w' => ∀ B i, w'.mem.slotAt B i = none) :=
  Act.ensures_mono (slabLife_ok Mem.fresh_empty 1001 16 (by decide) us)
    (fun _ _ h B i => h.2 B i (Nat.zero_le _)) (fun _ _ => trivial)

example : Act.Ensures (fromFn 3 double) calm (fun b w' => ∃ ys, b.Holds w'.mem ys ∧ ys.length = 3) :=
  Act.ensures_mono (fromFn_ok (double_polite _ []) rfl) (fun _ _ ⟨ys, h1, h2, _⟩ => ⟨ys, h1, h2⟩) (fun _ _ => trivial)

def usedApart (offs : List Nat) (as : List Access) : Act Bool := do
  let _ ← lendAll whole (spans offs)
  fun w => .ok (w.mem.accesses as).isSome w

def answer {α : Type} [DecidableEq α] (x : Act α) (w : World) (a : α) : Bool :=
  match x w with
  | .ok a' _ => a' = a
  | _ => false

example : ascend 4 [0, 1, 3, 4] = true := by decide +kernel
example : ascend 4 [0, 2, 1, 3] = false := by decide +kernel
example : ascend 4 [0, 5] = false := by decide +kernel
example : answer (usedApart [0, 1, 3, 4] [.write ⟨0, 0, [1, 0]⟩ 7, .write ⟨0, 2, [2, 0]⟩ 8, .read ⟨0, 0, [1, 0]⟩,
    .write ⟨0, 3, [3, 0]⟩ 9, .read ⟨0, 2, [2, 0]⟩, .read ⟨0, 2, [0]⟩]) { mem := block4 } true = true := by decide +kernel
example : answer (usedApart [0, 2, 1, 3] [.write ⟨0, 1, [3, 0]⟩ 7, .read ⟨0, 1, [1, 0]⟩]) { mem := block4 } false = true := by decide +kernel
example : run (splitMany whole [0, 2, 1, 3]) { mem := block4 } = (.trapped, []) := by decide +kernel

def bothHalves : Part → Act Unit :=
  splitTo 2 [(0, replaceAt 0 7), (1, lendTo 1 1 (writeAt 0 8)), (0, lendTo 0 2 (splitTo 1 [(1, replaceAt 0 6), (0, readAt 0)])),
    (0, replaceAt 0 9)]

example : run (do let b ← four; bothHalves ⟨b.ptr, b.len⟩; dropBuf b) calm = (.done, [8, 3, 6, 9]) := by decide +kernel
example : run (do let b ← four; bothHalves ⟨b.ptr, 1⟩) calm = (.trapped, []) := by decide +kernel

theorem bothHalves_tidy : Tidy bothHalves := by
  refine tidy_split ?_ 2
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨tidy_replace 0 7, tidy_lend (tidy_write 0 8) 1 1, tidy_lend (tidy_split ?_ 1) 0 2, tidy_replace 0 9⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨tidy_replace 0 6, tidy_read 0⟩

example (ops : List Op) (w : World) (hf : w.mem.Fresh) : Act.Ensures (do
    let r ← script Buf.fresh ops
    bothHalves ⟨r.2.ptr, r.2.len⟩
    return r.2) w (fun b w' => ∃ ys, b.Holds w'.mem ys) :=
  Act.ensures_mono (script_then_slice hf (fresh_holds _) ops bothHalves_tidy) (fun _ _ h => h.2) (fun _ h => h)

def staleChild : Act Unit := do
  let b ← four
  let r ← splitAt ⟨b.ptr, b.len⟩ 2
  let p ← Act.borrow r.1.ptr 1 .reserved
  Act.write r.1.ptr 5
  Act.write p 6

example : run staleChild calm = (.undefined, []) := by decide +kernel

def uses : List Use := [.give 1 2 7, .give 4 2 8, .poke 1 1 5, .peek 0 0, .give 1 9 0, .poke 0 1 6, .reset, .give 2 3 1, .peek 0 2]

example : (takes ⟨1001, 16, 0⟩ [(1, 2), (4, 2), (1, 99), (8, 4)]).1 = [(0, 2), (3, 2), (7, 4)] := by decide +kernel
example : run (slabLife 1001 16 uses) calm = (.done, []) := by decide +kernel
example : run (slabLife 1001 16 uses) (stopsAt 0) = (.trapped, []) := by decide +kernel

def handOutUntested (s : Slab) (total v : Nat) : Act Slab := do
  fillFrom (s.ptr.add s.arena.used) v total
  let _ ← Act.borrow (s.ptr.add s.arena.used) total .reserved
  return { s with arena := { s.arena with used := s.arena.used + total } }

example : run (do
    match ← Act.alloc 4 with
    | none => Act.trap
    | some p => let s ← handOutUntested ⟨p, ⟨0, 4, 0⟩⟩ 3 7; handOutUntested s 3 7) calm = (.undefined, []) := by decide +kernel

def staleAfterReset : Act Nat := do
  match ← Act.alloc 4 with
  | none => Act.trap
  | some p =>
    let (_, ps) ← useSlab ⟨p, ⟨0, 4, 0⟩⟩ [] (.give 1 2 7)
    let _ ← useSlab ⟨p, ⟨0, 4, 0⟩⟩ [] (.give 1 2 8)
    match ps with
    | [] => Act.trap
    | q :: _ => Act.read q.ptr

example : run staleAfterReset calm = (.undefined, []) := by decide +kernel

example : run (do let b ← fromFn 3 double; dropBuf b) calm = (.done, [4, 2, 0]) := by decide +kernel
example : run (do let b ← fromFnAny 3 [2, 0, 1] double; dropBuf b) calm = (.done, [4, 2, 0]) := by decide +kernel
example : run (do let b ← fromFnAny 3 [2, 0, 2] double; dropBuf b) calm = (.undefined, []) := by decide +kernel
example : run (fromFn 3 double) (stopsAt 2) = (.trapped, []) := by decide +kernel

def copied (order : List Nat) : Act Unit := do
  let a ← four
  let b ← fromFnAny 4 order (fun i => do let v ← get a i; release a.ptr.block (100 + i); return 10 * v)
  dropBuf b
  dropBuf a

example : run (copied [0, 1, 2, 3]) calm = (.done, [100, 101, 102, 103, 40, 30, 20, 10, 4, 3, 2, 1]) := by decide +kernel
example : run (copied [3, 1, 0, 2]) calm = (.done, [103, 101, 100, 102, 40, 30, 20, 10, 4, 3, 2, 1]) := by decide +kernel
example : run (do let a ← four; fromFn 5 (fun i => get a i)) calm = (.trapped, []) := by decide +kernel

example : isPerm 4 [2, 0, 1, 3] = true := by decide +kernel
example : isPerm 4 [2, 0, 0, 3] = false := by decide +kernel
example : isPerm 4 [2, 0, 1] = false := by decide +kernel
example : isPerm 3 [1, 2, 3] = false := by decide +kernel
example : run (do let b ← four; permute b [2, 0, 1, 3]; dropBuf b) calm = (.done, [4, 2, 1, 3]) := by decide +kernel
example : run (do let b ← four; permute b [2, 0, 0, 3]; dropBuf b) calm = (.trapped, []) := by decide +kernel
example : run (do let b ← four; cycles b [0, 0, 2, 3] (List.range 4) (List.range 4); dropBuf b) calm = (.undefined, []) := by decide +kernel

example : run (do let a ← four; let b ← four; let b ← extend b ⟨a.ptr, a.len⟩; dropBuf b; dropBuf a) calm =
    (.done, [4, 3, 2, 1, 4, 3, 2, 1, 4, 3, 2, 1]) := by decide +kernel
example : run (do let b ← four; let b ← extend b ⟨b.ptr, b.len⟩; dropBuf b) calm = (.undefined, []) := by decide +kernel

example : run (do let b ← four; let _ ← replace (b.ptr.add 1) 9; dropBuf b) calm = (.done, [4, 3, 9, 1]) := by decide +kernel
example : run (do let b ← four; exchange (b.ptr.add 1) (b.ptr.add 1)) calm = (.undefined, []) := by decide +kernel
example : run (do let b ← four; resume (updateWith (b.ptr.add 1) (fun x => do release b.ptr.block x; return 9)) (dropBuf b)) (stopsAt 1) =
    (.undefined, []) := by decide +kernel

example : columns 8 5 0 [4, 1, 2] = [(0, 20), (32, 5), (40, 10)] := by decide +kernel

end Buffers.Examples

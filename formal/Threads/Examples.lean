import Threads.Tables
import Threads.Futex
import Threads.LockedLoop

open Model

namespace Threads

section Examples

def goOne (m : Mem) (ts : Pool) (i : Nat) : Option (Mem × Pool) :=
  match ts[i]? with
  | some (.read p k) => (m.read p).map (fun r => (r.2, ts.set i (k r.1)))
  | some (.write p v k) => (m.write p v).map (fun m' => (m', ts.set i k))
  | _ => none

def go : List Nat → Mem × Pool → Option (Mem × Pool)
  | [], s => some s
  | i :: is, s => (goOne s.1 s.2 i).bind (go is)

theorem goOne_turn {m : Mem} {ts : Pool} {i : Nat} {s : Mem × Pool} (h : goOne m ts i = some s) : Turn m ts s.1 s.2 := by
  unfold goOne at h
  split at h
  · rename_i p k ht
    cases hm : m.read p with
    | none => rw [hm] at h; cases h
    | some r => rw [hm] at h; cases h; exact .go ht (.read hm)
  · rename_i p v k ht
    cases hm : m.write p v with
    | none => rw [hm] at h; cases h
    | some r => rw [hm] at h; cases h; exact .go ht (.write hm)
  · cases h

theorem turns_cons {m₁ m₂ m₃ : Mem} {t₁ t₂ t₃ : Pool} (h : Turn m₁ t₁ m₂ t₂) (h' : Turns m₂ t₂ m₃ t₃) : Turns m₁ t₁ m₃ t₃ :=
  Turns.trans (.step .refl h) h'

theorem go_turns : ∀ {is : List Nat} {s s' : Mem × Pool}, go is s = some s' → Turns s.1 s.2 s'.1 s'.2
  | [], _, _, h => by cases h; exact .refl
  | i :: is, s, s', h => by
    simp only [go] at h
    cases h1 : goOne s.1 s.2 i with
    | none => rw [h1] at h; cases h
    | some s₁ => rw [h1] at h; exact turns_cons (goOne_turn h1) (go_turns h)

def Thread.idle : Thread → Bool
  | .done => true
  | _ => false

def outcome (cells : List (Nat × Nat)) (r : Option (Mem × Pool)) : Option (Bool × List (Option Nat)) :=
  r.map (fun s => (s.2.all Thread.idle, cells.map (fun c => s.1.valAt c.1 c.2)))

def boardRoot : Ptr := ⟨0, 0, [0]⟩

def boardMade : Option Mem :=
  ((Mem.empty.alloc 5).2.accesses [.write boardRoot 1, .write (boardRoot.add 1) 2, .write (boardRoot.add 2) 3,
    .write (boardRoot.add 3) 4, .write (boardRoot.add 4) 10]).bind fun m =>
      (m.borrow boardRoot 2 .reserved).bind fun a => (a.2.borrow (boardRoot.add 2) 2 .reserved).bind fun b =>
        (b.2.borrow (boardRoot.add 4) 1 .frozen).map (·.2)

def board : Mem := boardMade.getD Mem.empty

def adder (off : Nat) (tag : Tag) : Thread :=
  .read ⟨0, 4, [3, 0]⟩ fun c => .read ⟨0, off, tag⟩ fun a => .write ⟨0, off, tag⟩ (a + c) (.write ⟨0, off + 1, tag⟩ a .done)

def adders : Pool := [adder 0 [1, 0], adder 2 [2, 0]]

def adderLeases : List Lease := [⟨[⟨0, 0, 2, [1, 0]⟩], [⟨0, 4, 1, [3, 0]⟩]⟩, ⟨[⟨0, 2, 2, [2, 0]⟩], [⟨0, 4, 1, [3, 0]⟩]⟩]

theorem board_split : Split board adders adderLeases := by
  refine ⟨rfl, ?_, stock_of_check (by decide)⟩
  intro i t l ht hl
  match i with
  | 0 => cases ht; cases hl; exact ⟨by decide, 10, rfl, by decide, 1, rfl, by decide, by decide, trivial⟩
  | 1 => cases ht; cases hl; exact ⟨by decide, 10, rfl, by decide, 3, rfl, by decide, by decide, trivial⟩
  | i + 2 => cases ht

theorem board_one_after_other :
    outcome [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)] (go [0, 0, 0, 0, 1, 1, 1, 1] (board, adders)) =
      some (true, [some 11, some 1, some 13, some 3, some 10]) := by decide

theorem board_mixed_up :
    outcome [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4)] (go [1, 0, 0, 1, 1, 0, 0, 1] (board, adders)) =
      some (true, [some 11, some 1, some 13, some 3, some 10]) := by decide

theorem board_parent_again {m' : Mem} {ts' : Pool} (hr : Turns board adders m' ts') {o : Nat} (ho : o < 5) : m'.Owns 0 o [0] := by
  refine split_returns_parts board_split hr
    (ready_of_check (m := board) (r := ⟨0, 0, 5, [0]⟩) (by decide) 0 o ⟨rfl, Nat.zero_le _, by show o < 0 + 5; omega⟩) ?_
  intro l hl r hr _
  simp only [adderLeases, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl <;> simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr <;>
    rcases hr with rfl | rfl <;> decide

theorem overlap_changes_the_result :
    outcome [(0, 0)] (go [0, 1] (oneCell, [put1, put2])) = some (true, [some 2]) ∧
      outcome [(0, 0)] (go [1, 0] (oneCell, [put1, put2])) = some (true, [some 1]) := by decide

def mapBody (f : Nat → Nat) (a : Region) (t : Nat → Tag) (k : Nat) : Thread :=
  .read ⟨a.block, a.off + k, t k⟩ fun v => .write ⟨a.block, a.off + k, t k⟩ (f v) .done

theorem map_bodies {f : Nat → Nat} {a : Region} {t : Nat → Tag} {m : Mem}
    (h : ∀ k, k < a.len → (Region.mk a.block (a.off + k) 1 (t k)).Ready m) (hf : a.Filled m) :
    Bodies m 0 a.len (mapBody f a t) (fun k => ⟨[⟨a.block, a.off + k, 1, t k⟩], []⟩) := by
  refine ⟨fun k _ hk => ?_, fun k _ hk r hr => ?_, fun _ _ _ _ hr => (by cases hr), fun _ _ _ => List.pairwise_singleton _ _,
    fun j k _ hjk _ r hr s hs => ?_, fun _ _ _ _ _ _ _ _ _ hs => (by cases hs)⟩
  · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hf a.block (a.off + k) ⟨rfl, Nat.le_add_right _ _, by omega⟩)
    exact ⟨.inl ⟨_, List.mem_cons_self, rfl, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩, v, hv,
      ⟨_, List.mem_cons_self, rfl, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩, trivial⟩
  · rw [List.mem_singleton.mp hr]; exact h k hk
  · rw [List.mem_singleton.mp hr, List.mem_singleton.mp hs]
    exact apart_of (.inr (.inl (by show a.off + j + 1 ≤ a.off + k; omega)))

theorem par_for_mut_maps {f : Nat → Nat} {a : Region} {t : Nat → Tag} {m : Mem} {ch workers : Nat} {s : PState Thread Mem}
    (h : ∀ k, k < a.len → (Region.mk a.block (a.off + k) 1 (t k)).Ready m) (hf : a.Filled m) (hn : 0 < a.len) (hc : 0 < ch) (hw : 0 < workers)
    (hr : PSteps 0 a.len ch (mapBody f a t) (.start m workers) s) :
    ¬ PRacy s.workers ∧ (s.over → ∀ k, k < a.len → s.state.valAt a.block (a.off + k) = (m.valAt a.block (a.off + k)).map f) := by
  refine ⟨par_for_never_races (map_bodies h hf) hn hc hr, fun ho k hk => ?_⟩
  rw [(par_for_result (map_bodies h hf) hn hc hw hr ho).1 k (Nat.zero_le _) hk a.block (a.off + k)
    ⟨_, List.mem_cons_self, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩]
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hf a.block (a.off + k) ⟨rfl, Nat.le_add_right _ _, by omega⟩)
  simp [mapBody, solo, hv, put]

theorem every_index_once {a : Region} {t : Nat → Tag} {m : Mem} {ch workers : Nat} {s : PState Thread Mem}
    (h : ∀ k, k < a.len → (Region.mk a.block (a.off + k) 1 (t k)).Ready m) (h₀ : ∀ k, k < a.len → m.valAt a.block (a.off + k) = some 0)
    (hn : 0 < a.len) (hc : 0 < ch) (hw : 0 < workers) (hr : PSteps 0 a.len ch (mapBody (· + 1) a t) (.start m workers) s)
    (ho : s.over) : ∀ k, k < a.len → s.state.valAt a.block (a.off + k) = some 1 := by
  have hf : a.Filled m := by
    rintro b o ⟨rfl, h1, h2⟩
    have := h₀ (o - a.off) (by omega)
    rw [show a.off + (o - a.off) = o by omega] at this
    rw [this]; rfl
  intro k hk
  rw [(par_for_mut_maps h hf hn hc hw hr).2 ho k hk, h₀ k hk]
  rfl

def tableMem (i₀ i₁ : Nat) : Mem :=
  ⟨[⟨true, [⟨some i₀, [([3, 0], .frozen), ([0], .active)]⟩, ⟨some i₁, [([3, 0], .frozen), ([0], .active)]⟩]⟩,
    ⟨true, [⟨some 7, [([4, 1], .frozen), ([1], .active)]⟩, ⟨some 8, [([4, 1], .frozen), ([1], .active)]⟩]⟩,
    ⟨true, [⟨none, [([2], .active)]⟩, ⟨none, [([2], .active)]⟩]⟩], 5⟩

def tableAt : Region := ⟨0, 0, 2, [3, 0]⟩

def tableVals : Region := ⟨1, 0, 2, [4, 1]⟩

def tableOut : Region := ⟨2, 0, 2, [2]⟩

theorem table_scatter : Scatter (tableMem 1 0) 2 tableOut tableAt tableVals (fun k => 1 - k) (fun k => 7 + k) := by
  refine ⟨ready_of_check (by decide), shown_of_check (by decide), shown_of_check (by decide), separate_apart (by decide),
    separate_apart (by decide), ?_, ?_, ?_, ?_⟩
  · intro k hk
    match k with
    | 0 => exact ⟨by decide, rfl⟩
    | 1 => exact ⟨by decide, rfl⟩
  · intro k hk
    match k with
    | 0 => exact ⟨by decide, rfl⟩
    | 1 => exact ⟨by decide, rfl⟩
  · intro k _; show 1 - k < 2; omega
  · intro j k h1 h2; show 1 - j ≠ 1 - k; omega

theorem same_place_twice_races : ∃ s, PSteps 0 2 1 (scatterBody tableOut tableAt tableVals) (.start (tableMem 0 0) 2) s ∧ PRacy s.workers :=
  ⟨_, .step (.step (.step (.step (.step (.step (.step (.step .refl
      (.claim (i := 0) rfl (by decide))) (.enter (i := 0) rfl (by decide))) (.move (i := 0) rfl (.read rfl))) (.move (i := 0) rfl (.read rfl)))
      (.claim (i := 1) rfl (by decide))) (.enter (i := 1) rfl (by decide))) (.move (i := 1) rfl (.read rfl))) (.move (i := 1) rfl (.read rfl)),
    0, 1, _, _, _, _, _, _, by decide, rfl, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩

def cutMem : Mem :=
  ⟨[⟨true, [⟨some 0, [([4, 0], .frozen), ([0], .active)]⟩, ⟨some 1, [([4, 0], .frozen), ([0], .active)]⟩,
      ⟨some 3, [([4, 0], .frozen), ([0], .active)]⟩]⟩,
    ⟨true, List.replicate 3 ⟨some 0, [([1], .active)]⟩⟩,
    ⟨true, List.replicate 3 ⟨none, [([2], .active)]⟩⟩,
    ⟨true, List.replicate 2 ⟨some 9, [([3], .active)]⟩⟩], 5⟩

def cutAt : Nat → Nat
  | 0 => 0
  | 1 => 1
  | _ => 3

def cutTable : Region := ⟨0, 0, 3, [4, 0]⟩

def threeArrays : List Cut := [⟨⟨1, 0, 3, [1]⟩, cutAt⟩, ⟨⟨2, 0, 3, [2]⟩, cutAt⟩, ⟨⟨3, 0, 2, [3]⟩, id⟩]

def fileBody (k : Nat) : Thread :=
  .read ⟨0, k, [4, 0]⟩ fun o => .write ⟨1, o, [1]⟩ (k + 1) (.write ⟨2, o, [2]⟩ (k + 5)
    (.read ⟨2, o, [2]⟩ fun d => .write ⟨3, k, [3]⟩ d .done))

theorem cut_parts : Parts cutMem 2 threeArrays [cutTable] fileBody := by
  refine ⟨?_, all_shown (by decide), ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc
    simp only [threeArrays, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact ready_of_check (by decide)
  · refine List.pairwise_cons.mpr ⟨fun d hd => ?_, List.pairwise_cons.mpr ⟨fun d hd => ?_, List.pairwise_singleton _ _⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> exact separate_apart (by decide)
    · rw [List.mem_singleton.mp hd]; exact separate_apart (by decide)
  · intro c hc r hr
    rw [List.mem_singleton.mp hr]
    simp only [threeArrays, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> exact separate_apart (by decide)
  · intro c hc i hi
    simp only [threeArrays, List.mem_cons, List.not_mem_nil, or_false] at hc
    match i with
    | 0 => rcases hc with rfl | rfl | rfl <;> decide
    | 1 => rcases hc with rfl | rfl | rfl <;> decide
  · intro c hc
    simp only [threeArrays, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  · intro k hk
    match k with
    | 0 => exact ⟨by decide, 0, rfl, by decide, by decide, by decide, 5, rfl, by decide, trivial⟩
    | 1 => exact ⟨by decide, 1, rfl, by decide, by decide, by decide, 6, rfl, by decide, trivial⟩

theorem cut_parts_result {ch workers : Nat} {s : PState Thread Mem} (hc : 0 < ch) (hw : 0 < workers)
    (hr : PSteps 0 2 ch fileBody (.start cutMem workers) s) (ho : s.over) :
    s.state.valAt 1 0 = some 1 ∧ s.state.valAt 1 1 = some 2 ∧ s.state.valAt 2 1 = some 6 ∧ s.state.valAt 3 0 = some 5 ∧ s.state.valAt 3 1 = some 6 := by
  rw [parts_are_the_loop cut_parts (by decide) hc hw hr ho]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem pair_never_races {n : Nat} {s : LState} (hr : LTurns ⟨mutexMem, none, List.replicate n bothPlusOne⟩ s) : ¬ LRacy s.threads := by
  refine locked_never_races (data := mutexData) (fun t ht => ?_) rfl hr
  rw [List.eq_of_mem_replicate ht]
  exact bothPlusOne_guarded

theorem mutex_filled : mutexData.Filled mutexMem := by
  rintro b o ⟨rfl, _, h⟩
  match o with
  | 0 => rfl
  | 1 => rfl
  | o + 2 => exact absurd h (by show ¬ o + 2 < 2; omega)

theorem pair_never_stuck {n : Nat} {s : LState} (hr : LTurns ⟨mutexMem, none, List.replicate n bothPlusOne⟩ s)
    (hn : ∃ t ∈ s.threads, t ≠ .done) : ∃ s', LTurn s s' := by
  refine lock_free_or_moving (data := mutexData) (fun t ht => ?_) rfl (show mutexData.Ready mutexMem from ready_of_check (by decide)) mutex_filled hr hn
  rw [List.eq_of_mem_replicate ht]
  exact bothPlusOne_guarded

def lockUnlock : LThread := .lock (.unlock .done)

theorem sleeper_reached : ∃ s, FTurns ⟨mutexMem, 0, [lockUnlock, lockUnlock].map .run⟩ s ∧ ∃ k, .asleep k ∈ s.threads :=
  ⟨_, .step (.step (.step (.step .refl (.cas_free (i := 0) rfl rfl)) (.cas_held (i := 1) rfl (by decide) (by decide)))
    (.swap_held (i := 1) rfl (by decide))) (.sleep (i := 1) rfl rfl), _, List.mem_cons_of_mem _ List.mem_cons_self⟩

def deskMem : Mem :=
  ⟨[⟨true, [⟨some 1, [([1, 0], .reserved), ([0], .active)]⟩, ⟨some 2, [([2, 0], .reserved), ([0], .active)]⟩,
    ⟨some 3, [([3, 0], .frozen), ([0], .active)]⟩, ⟨some 0, [([4, 0], .cell), ([0], .active)]⟩]⟩], 5⟩

def tally (o : Nat) (t : Tag) : LThread :=
  .read ⟨0, 2, [3, 0]⟩ fun c => .write ⟨0, o, t⟩ c (.lock (.read ⟨0, 3, [4, 0]⟩ fun v => .write ⟨0, 3, [4, 0]⟩ (v + c) (.unlock .done)))

def deskData : Part := [⟨0, 3, 1, [4, 0]⟩]

def threes (f : Vals) : Prop := ∃ n, f 0 3 = some (3 * n)

theorem threes_about : About deskData threes := by
  rintro f g h ⟨n, hn⟩
  exact ⟨n, (h 0 3 (by decide)).symm.trans hn⟩

def deskLease (o : Nat) (t : Tag) : Lease := ⟨[⟨0, o, 1, t⟩], [⟨0, 2, 1, [3, 0]⟩]⟩

theorem tally_shares {o : Nat} {t : Tag} : Shares (deskLease o t) deskData threes (tally o t) false deskMem.valAt := by
  refine ⟨.inr (.inl ⟨_, List.mem_cons_self, by decide⟩), 3, rfl, .inl ⟨_, List.mem_cons_self, rfl, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩,
    rfl, fun g _ ⟨n, hn⟩ => ⟨.inr (.inr ⟨rfl, by decide⟩), 3 * n, hn, .inr ⟨rfl, by decide⟩, rfl, ⟨n + 1, ?_⟩, rfl⟩⟩
  simp [put, Nat.mul_succ]

theorem desk_mixed : Mixed ⟨deskMem, none, [tally 0 [1, 0], tally 1 [2, 0]]⟩ [deskLease 0 [1, 0], deskLease 1 [2, 0]] deskData threes := by
  refine ⟨rfl, ?_, fun i h => (by cases h), fun _ => ⟨0, rfl⟩, threes_about, stock_of_check (by decide)⟩
  intro i t l ht hl
  match i with
  | 0 => cases ht; cases hl; exact tally_shares
  | 1 => cases ht; cases hl; exact tally_shares
  | i + 2 => cases ht

def deskBody (k : Nat) : LThread := tally k [k + 1, 0]

theorem desk_loop : LockedBodies deskMem 0 2 deskBody (fun k => deskLease k [k + 1, 0]) deskData threes :=
  ⟨fun _ _ _ => tally_shares, ⟨0, rfl⟩, threes_about, stock_of_check (by decide)⟩

theorem desk_loop_ends {ch workers : Nat} {s : PState LThread Desk} (hc : 0 < ch) (hr : PSteps 0 2 ch deskBody (.start ⟨deskMem, none⟩ workers) s) :
    ¬ PRacy s.workers ∧ (s.over → ∃ n, s.state.mem.valAt 0 3 = some (3 * n)) :=
  ⟨locked_loop_never_races desk_loop (by decide) hc hr, fun ho => (locked_loop_invariant desk_loop (by decide) hc hr ho).2⟩

theorem chunks_of_ten : (List.range (chunks 10 4)).map (fun c => (chunkLo 5 4 c, chunkHi 5 15 4 c)) = [(5, 9), (9, 13), (13, 15)] := by
  decide

end Examples

end Threads

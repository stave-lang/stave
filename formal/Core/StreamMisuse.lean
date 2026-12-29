import Core.Stream

namespace Core.Stream

def go (steps : List (World → Except Fault World)) : Except Fault World := steps.foldlM (fun w f => f w) begun

def clone (w : World) : Except Fault World := Op.act w .clone
def drop (w : World) : Except Fault World := Op.act w .drop
def look (w : World) : Except Fault World := Op.act w .read
def lock (w : World) : Except Fault World := if w.record.locked then .ok w else Op.act w .lock
def leave (w : World) : Except Fault World := Op.act w .unlock

def HeldAndFreed (w : World) : Prop := 0 < w.handles ∧ w.record.freed = true ∧ look w = .error .usedFreed

theorem two_handles_free_the_record_once :
    go [clone, look, drop, look, drop] = .ok ⟨{ fresh with refs := 0, freed := true, frees := 1 }, 0, 0⟩ := rfl

def cloneWithoutCount (w : World) : Except Fault World := (use w.record w.record).map (⟨·, w.handles + 1, w.guards⟩)

theorem a_clone_without_the_count_leaves_a_handle_to_a_freed_record : ∃ w, go [cloneWithoutCount, drop] = .ok w ∧ HeldAndFreed w :=
  ⟨_, rfl, by decide, rfl, rfl⟩

def dropWithoutCount (w : World) : Except Fault World := (free w.record).map (⟨·, w.handles - 1, w.guards⟩)

theorem a_drop_without_the_count_leaves_a_handle_to_a_freed_record : ∃ w, go [clone, dropWithoutCount] = .ok w ∧ HeldAndFreed w :=
  ⟨_, rfl, by decide, rfl, rfl⟩

theorem two_drops_without_the_count_free_twice : go [clone, dropWithoutCount, dropWithoutCount] = .error .freedTwice := rfl

def dropAgain (w : World) : Except Fault World := (release w.record).map (⟨·, w.handles, w.guards⟩)

theorem a_handle_dropped_twice_takes_the_record_from_the_other : ∃ w, go [clone, drop, dropAgain] = .ok w ∧ HeldAndFreed w :=
  ⟨_, rfl, by decide, rfl, rfl⟩

theorem a_read_after_the_last_drop_reads_a_freed_record : go [drop, look] = .error .usedFreed := rfl

theorem a_launch_retired_after_the_last_drop_locks_a_freed_record : go [drop, lock] = .error .usedFreed := rfl

def leaveAgain (w : World) : Except Fault World := (unlock w.record).map (⟨·, w.handles, w.guards⟩)

theorem a_taken_lock_lets_no_second_guard_in : ∃ w, go [lock, lock] = .ok w ∧ w.guards = 1 := ⟨_, rfl, rfl⟩

theorem a_guard_dropped_twice_lets_two_guards_live : ∃ w, go [lock, leave, lock, leaveAgain, lock] = .ok w ∧ w.guards = 2 := ⟨_, rfl, rfl⟩

def launch (seq : Nat) (s : State) : State := { s with nextSeq := seq + 1, hist := s.hist ++ [⟨seq, true⟩] }

theorem two_launches_that_read_first_take_one_number :
    let s := fresh.state
    let first := s.nextSeq
    let second := s.nextSeq
    launch second (launch first s) = ⟨2, [⟨1, true⟩, ⟨1, true⟩], []⟩ := rfl

theorem two_launches_in_turn_take_two_numbers :
    let s := fresh.state
    let t := launch s.nextSeq s
    launch t.nextSeq t = ⟨3, [⟨1, true⟩, ⟨2, true⟩], []⟩ := rfl

def overlapping : State := ⟨3, [⟨1, true⟩, ⟨2, true⟩], [⟨1, 2, 2⟩, ⟨2, 2, 1⟩]⟩

theorem two_ranges_that_overlap_leave_an_entry_behind :
    (consume overlapping.poison 2).2 = some ⟨1, 2, 2⟩ ∧
    retire 2 (retire 1 overlapping) = ⟨3, [⟨1, false⟩, ⟨2, false⟩], [⟨2, 2, 1⟩]⟩ := ⟨rfl, rfl⟩

end Core.Stream

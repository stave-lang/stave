import A64Stave.Test.DataCode

set_option autoImplicit false

namespace A64Run.TestData

open A64 A64Run

def image (parts : List (Nat × Nat × Nat)) : Mem := fun a =>
  parts.findSome? fun (start, bytes, n) =>
    if start ≤ a.toNat ∧ a.toNat < start + bytes then some (BitVec.ofNat 8 (n >>> (8 * (a.toNat - start)))) else none

def img : Mem := image [
  (0x10000, 16, 0xd65f03c0_1e610800_fd400401_d0000000),
  (0x12008, 8, 0x3fe0000000000000)]

theorem loaded : c_half.Loaded img 0x10000#64 := by
  refine ⟨0x12008#64, fun i sl h => ?_, fun k v h => ?_⟩
  · match i with
    | 0 => cases h; exact ⟨0xd0000000#32, 2#21, by decide +kernel, by decide +kernel, by decide +kernel⟩
    | 1 => cases h; exact ⟨0xfd400401#32, 1#12, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    | 2 => cases h; exact (by decide +kernel : wordAt img (pcOf 0x10000#64 2) = some 0x1e610800#32)
    | 3 => cases h; exact (by decide +kernel : wordAt img (pcOf 0x10000#64 3) = some 0xd65f03c0#32)
    | n + 4 => cases h
  · match k with
    | 0 => cases h; exact (by decide +kernel : dwordAt img 0x12008#64 = some 0x3fe0000000000000#64)
    | n + 1 => cases h

def start (x : BitVec 64) : State :=
  putD { State.empty with mem := img, pc := 0x10000#64, sp := 0x8000#64 } 0#5 x

theorem ready (x : BitVec 64) : Pre img 0x10000#64 0 (start x) :=
  ⟨rfl, rfl, by show (0x8000#64).toNat % 16 = 0; decide, fun _ _ h => h, fun _ _ _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem runs (x : BitVec 64) : ∃ k t, runN k (start x) = some t ∧ low64 t 0 = fmul64 x 0x3fe0000000000000#64 := by
  obtain ⟨k, t, h1, h2, _⟩ := c_half.correct img _ loaded (start x) (ready x) x (low_up x)
  exact ⟨k, t, h1, h2⟩

def refused (u : Fn) (ps : List Prog) : Bool := !u.check ps

def stop (u : Fn) (h : Nat) : Option Stop :=
  match u.block h with
  | .error e => some e
  | .ok _ => none

def slot (u : Fn) (i : Nat) (s : Slot) : Fn := { u with code := u.code.set i s }

theorem right : refused c_pick.unit c_pick.progs = false := by
  decide +kernel

theorem other_value : refused { c_pick.unit with data := [0x3ff8000000000001#64, 0xc000000000000000#64] } c_pick.progs = true := by
  decide +kernel

theorem swapped_values : refused { c_pick.unit with data := [0xc000000000000000#64, 0x3ff8000000000000#64] } c_pick.progs = true := by
  decide +kernel

theorem missing_value : stop { c_pick.unit with data := [0x3ff8000000000000#64] } 1 = some (.badData 7) := by
  decide +kernel

theorem no_values : stop { c_pick.unit with data := [] } 1 = some (.badData 7) := by
  decide +kernel

theorem other_key : stop (slot c_pick.unit 3 (.loadD 1 1 1)) 1 = some (.badData 3) := by
  decide +kernel

theorem other_page : stop (slot c_pick.unit 0 (.page 1 1)) 1 = some (.badData 3) := by
  decide +kernel

theorem other_base : stop (slot c_pick.unit 3 (.loadD 1 2 0)) 1 = some (.badData 3) := by
  decide +kernel

theorem other_target : refused (slot c_pick.unit 3 (.loadD 3 1 0)) c_pick.progs = true := by
  decide +kernel

theorem stack_base : stop (slot c_pick.unit 7 (.loadD 2 31 1)) 1 = some (.badData 7) := by
  decide +kernel

theorem page_lost : stop (slot c_pick.unit 5 (.word 0xd2800001#32)) 1 = some (.badHead 2 1) := by
  decide +kernel

theorem page_moved : (stop (slot c_pick.unit 5 (.word 0x91000421#32)) 1).map Stop.pc = some 5 := by
  decide +kernel

theorem page_never_set : stop (slot c_pick.unit 1 (.word 0xd503201f#32)) 0 = some (.badHead 2 1) := by
  decide +kernel

def over (r : Reg) : Fn :=
  { c_twice.unit with
    code := ((c_twice.unit.code.set 1 (.page r 0)).set 3 (.word 0xd503201f#32)).set 4 (.loadD 1 r 0)
    sig := { c_twice.unit.sig with keep := c_twice.unit.sig.keep.erase r.toNat } }

theorem page_kept_by_callee : refused (over 1) c_twice.progs = false := by
  decide +kernel

theorem page_changed_by_callee : stop (over 0) 0 = some (.badData 4) := by
  decide +kernel

#print axioms loaded
#print axioms runs
#print axioms c_pick.correct
#print axioms c_twice.correct
#print axioms page_ok
#print axioms dataI_ok

end A64Run.TestData

import A64Safe.RegionRow
import A64Safe.Unset
import A64Run.KnowTable
import A64Safe.LiveVc
import A64Safe.OutHit

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace A64Safe.RegionTest

open A64 A64Run

def kinds (t : List String × String) : List (String × String) :=
  t.1.map fun r => let c := r.splitOn "\t"; (c.getD 2 "", c.getD 3 "")

def shut (t : List String × String) : Bool := t.2 == "" && (kinds t).all fun p => p.2 == "unknown"

def caught (t : List String × String) : Bool :=
  t.2 != "" && (kinds t).any (·.2 == "input") && (kinds t).all fun p => p.2 != "open"

#guard kinds (RegionRow.regions "fn back x 2 e1@1 x 0 eb00003f 54000089 385ff022 7100805f 54000060 cb000020 d65f03c0 d1000421 17fffff8") == [("outside", "open"), ("whole", "open")]
#guard caught (RegionRow.regions "fn back_first x 2 e1@1 x 0 385ff022 7100805f 54000060 cb000020 d65f03c0 d1000421 17fffffa")
#guard kinds (RegionRow.regions "fn sum w 2 e2@1 x 0 aa0003e2 52800020 eb01005f 540000c2 78402443 b001400 b000060 eb02003f 54ffff88 d65f03c0") == [("outside", "open"), ("whole", "open")]
#guard caught (RegionRow.regions "fn sum_far w 2 e2@1 x 0 aa0003e2 52800020 eb01005f 540000e8 d503201f 78402443 b001400 b000060 eb02003f 54ffff82 d65f03c0")
#guard caught (RegionRow.regions "fn sum_odd w 2 e1@1 x 0 aa0003e2 52800020 eb01005f 540000c2 78402443 b001400 b000060 eb02003f 54ffff88 d65f03c0")
#guard kinds (RegionRow.regions "fn pick w 2 c4@1:0-0*0,1-4294967295*1 w 0 34000061 b9400000 d65f03c0 52800000 d65f03c0") == [("outside", "open"), ("whole", "open")]
#guard caught (RegionRow.regions "fn pick_always w 2 c4@1:0-0*0,1-4294967295*1 w 0 b9400000 d65f03c0")
#guard caught (RegionRow.regions "fn pick_short w 2 c2@1:0-0*0,1-4294967295*1 w 0 34000061 b9400000 d65f03c0 52800000 d65f03c0")
#guard caught (RegionRow.regions "fn pick_wrong w 2 c4@1:0-0*1,1-4294967295*0 w 0 34000061 b9400000 d65f03c0 52800000 d65f03c0")
#guard (RegionRow.wishOf "fn pick_hole w 2 c4@1:0-0*0,2-4294967295*1 w 0 34000061 b9400000 d65f03c0 52800000 d65f03c0").isNone
#guard (RegionRow.wishOf "fn end_word w 2 e4@1 w 0 b9400000 d65f03c0").isNone
#guard kinds (RegionRow.veil "fn put w 2 o w 0 b9000001 52800000 d65f03c0") == [("unread", "open")]
#guard shut (RegionRow.veil "fn bump w 2 o w 0 b9400002 b010042 b9000002 52800000 d65f03c0")
#guard kinds (RegionRow.veil "fn copy w 2 o p4*1 0 b9400022 b9000002 52800000 d65f03c0") == [("unread", "open")]
#guard shut (RegionRow.veil "fn copy_two w 2 o p4*1 0 b9400422 b9000002 52800000 d65f03c0")

#guard kinds (RegionRow.regions "fn back_two x 2 e1@1 x 0 cb000029 eb00003f aa0903e8 540000a9 385ffc29 7100813f d1000509 54ffff40 aa0803e0 d65f03c0") == [("outside", "open"), ("whole", "open")]
#guard caught (RegionRow.regions "fn some_wrap w 3 e1@1 x x 0 8b020003 eb01007f 540001a8 b4000182 aa0003e1 52800000 8b020022 d503201f 38401423 531b6804 4b000080 b000060 eb02003f 54ffff61 d65f03c0 52800000 d65f03c0")
#guard kinds (RegionRow.regions "fn flag w 2 c2@1:0-0*1,1-4294967295*6 w 0 aa0003e8 79400000 340000e1 52800049 7869690a 91000929 f100313f 4a000140 54ffff81 d65f03c0") == [("outside", "open"), ("whole", "open")]
#guard caught (RegionRow.regions "fn flag_far w 2 c2@1:0-0*1,1-4294967295*5 w 0 aa0003e8 79400000 340000e1 52800049 7869690a 91000929 f100313f 4a000140 54ffff81 d65f03c0")

#guard kinds (RegionRow.regions "fn some x 3 e1@1 x x 0 cb000028 d1000449 eb08013f 54000122 2a1f03e8 38401409 f1000442 4b080129 b081528 54ffff81 2a0803e0 d65f03c0 2a1f03e8 2a0803e0 d65f03c0") == [("outside", "open"), ("whole", "open")]
#guard caught (RegionRow.regions "fn some_more x 3 e1@1 x x 0 cb000028 d1000449 eb08013f 54000128 2a1f03e8 38401409 f1000442 4b080129 b081528 54ffff81 2a0803e0 d65f03c0 2a1f03e8 2a0803e0 d65f03c0")
#guard kinds (RegionRow.regions "fn some_to w 3 e1@1 x x 0 cb000021 eb02003f 540001a3 b4000182 aa0003e1 52800000 8b020022 d503201f 38401423 531b6804 4b000080 b000060 eb02003f 54ffff61 d65f03c0 52800000 d65f03c0") == [("outside", "open"), ("whole", "open")]
#guard caught (RegionRow.regions "fn some_past w 3 e1@1 x x 0 cb000021 eb02003f 540001a3 b4000182 aa0003e1 52800000 8b020022 91000442 38401423 531b6804 4b000080 b000060 eb02003f 54ffff61 d65f03c0 52800000 d65f03c0")

def garbage (l : String) : Option Bool := (OutRow.asked l).map fun r => (OutRow.unsetRow r).contains "reads x5 "

#guard garbage "region fn pick w 2 c4@1:0-0*0,1-4294967295*1 w 0 34000061 b9400000 d65f03c0 52800000 d65f03c0" == some false
#guard garbage "region fn pick_raw w 2 c4@1:0-0*0,1-4294967295*1 w 0 34000061 b9400000 d65f03c0 2a0503e0 d65f03c0" == some true
#guard garbage "fn first w 2 B:4:0:1:0 w 0 34000061 b9400000 d65f03c0 52800000 d65f03c0" == some false
#guard garbage "fn first_raw w 2 B:4:0:1:0 w 0 34000061 b9400000 d65f03c0 2a0503e0 d65f03c0" == some true

def bump : List Blk := [⟨[.load 0 ⟨.w, false, .w⟩ (.var .x 0), .store 4 .w (.var .x 0) .w (.var .w 1)], .ret (.lit 0)⟩]

example : Veil.stillB (bump.headD ⟨[], .ret (.lit 0)⟩) = ⟨[.load 0 ⟨.w, false, .w⟩ (.var .x 0)], .ret (.lit 0)⟩ := rfl

theorem bump_reads (a : BitVec 64) (M : Mem) (hM : Covers [(a, 4)] M) (x : BitVec 32 × Mem) :
    Veil.outerV .w noCalls [] bump 1 0 [.x a] noMem M [] ≠ .ok x := by
  intro h
  exact nomatch h

example : Veil.calm [⟨[.deal 0 0 {} 0 []], .ret (.lit 0)⟩] = false := by kernel_rfl
example : ¬ (Region.stepF 0 1 1).on fun i => if i = 0 then 4#64 else 5#64 := fun h => absurd h.2 (by decide)
example : (Region.stepF 0 1 1).on fun i => if i = 0 then 4#64 else 6#64 := ⟨by decide, by decide⟩
example : ¬ (Region.gapF 0 1).on fun i => if i = 0 then 6#64 else 4#64 := fun h => absurd h.2 (by decide)

end A64Safe.RegionTest

import A64Safe
import A64Safe.Main
import A64Safe.OutTest
import A64Safe.AnyTest
import A64Safe.KnowTest
import A64Safe.KnowAimTest
import A64Safe.OutSlip
import A64Safe.OutRow
import A64Safe.MemTest
import A64Safe.HeapTest
import A64Safe.HeapRelTest
import A64Safe.RowTest
import A64Safe.TableTest
import A64Run.Rec
import A64Safe.NeedTest
import A64Safe.UbTest
import A64Safe.MachTest
import A64Safe.PassTest
import A64Safe.GiveTest
import A64Safe.RangeTest
import A64Safe.RegionTest
import A64Safe.SumTest
import A64Safe.ChkTest
import A64Safe.ChkCalmTest
import A64Safe.WholeTest
import A64Safe.AddrTest
import A64Safe.EndTest
import A64Safe.ExclTest
import A64Safe.OneTest
import A64Safe.EdgeTest
import A64Safe.FixedTest
import A64Safe.LendTest
import A64Safe.PlaceTest
import A64Safe.VarTest
import A64Safe.OutArithTest
import A64Safe.LinkSearchTest
import A64Safe.PassCleanTest
import A64Safe.CleanInvTest
import A64Safe.UbWitnessTest
import A64Safe.UbLifecycleTest
import A64Safe.UbLifecycleGuardTest
import A64Safe.SessionTest

set_option autoImplicit false
set_option maxRecDepth 100000

open A64 A64Run A64Safe

namespace A64Safe.Test

def write_last.code : List Slot :=
  [.word 0xd10083ff#32, .word 0xd37e0c00#32, .word 0xd37e0823#32, .word 0xa9007fff#32, .word 0xa9017fff#32,
    .word 0xb8206be1#32, .word 0xb8636be0#32, .word 0x910083ff#32, .word 0xd65f03c0#32]

def write_last.unit : Fn where
  code := write_last.code
  sig := ⟨[.w, .w], .w, 32, [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
  lo := 0
  size := 32
  heads := [
    ⟨0, [.w, .w], ⟨2, [(0, .low (.var .w 0)), (1, .low (.var .w 1))], .junk, 32, []⟩⟩]
  callees := []

def mod.code : List Slot :=
  [.word 0x529999a2#32, .word 0xd10083ff#32, .word 0x72b99982#32, .word 0xd37e0800#32, .word 0x9ba27c22#32,
    .word 0xa9007fff#32, .word 0xa9017fff#32, .word 0xb8206be1#32, .word 0xd362fc40#32, .word 0xb000800#32,
    .word 0x4b000021#32, .word 0xb8617be0#32, .word 0x910083ff#32, .word 0xd65f03c0#32]

def mod.unit : Fn where
  code := mod.code
  sig := ⟨[.w, .w], .w, 32, [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
  lo := 0
  size := 32
  heads := [
    ⟨0, [.w, .w], ⟨2, [(0, .low (.var .w 0)), (1, .low (.var .w 1))], .junk, 32, []⟩⟩]
  callees := []

def sdiv.code : List Slot :=
  [.word 0x34000061#32, .word 0x1ac10c00#32, .word 0xd65f03c0#32, .word 0x52800000#32, .word 0xd65f03c0#32]

def sdiv.unit : Fn where
  code := sdiv.code
  sig := ⟨[.w, .w], .w, 0, [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .w], ⟨2, [(0, .low (.var .w 0)), (1, .low (.var .w 1))], .junk, 0, []⟩⟩]
  callees := []

def unwritten.code : List Slot :=
  [.word 0xd10083ff#32, .word 0xd37e0800#32, .word 0xd37e0823#32, .word 0xb8206be1#32, .word 0xb8636be0#32,
    .word 0x910083ff#32, .word 0xd65f03c0#32]

def unwritten.unit : Fn where
  code := unwritten.code
  sig := ⟨[.w, .w], .w, 32, [2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
  lo := 0
  size := 32
  heads := [
    ⟨0, [.w, .w], ⟨2, [(0, .low (.var .w 0)), (1, .low (.var .w 1))], .junk, 32, []⟩⟩]
  callees := []

def gcd.code : List Slot :=
  [.word 0x2a0003e2#32, .word 0x340000c1#32, .word 0x1ac10843#32, .word 0x2a0103e0#32, .word 0x1b018861#32,
    .word 0x2a0003e2#32, .word 0x35ffff81#32, .word 0xd65f03c0#32]

def gcd.unit : Fn where
  code := gcd.code
  sig := ⟨[.w, .w], .w, 0, [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], true, [], false⟩
  lo := 0
  size := 0
  heads := [
    ⟨0, [.w, .w], ⟨2, [(0, .low (.var .w 0)), (1, .low (.var .w 1))], .junk, 0, []⟩⟩,
    ⟨2, [.w, .w], ⟨2, [(0, .junk), (1, .low (.var .w 0)), (2, .full (.var .w 1)), (3, .junk)], .junk, 0, []⟩⟩]
  callees := []

def cross.code : List Slot :=
  [.word 0xd10083ff#32, .word 0xd37e0805#32, .word 0x910043e2#32, .word 0xd37e0824#32, .word 0x52800026#32,
    .word 0xb90003e0#32, .word 0xb90013e1#32, .word 0xb90007e0#32, .word 0xb90017e1#32, .word 0xb9000be0#32,
    .word 0xb9001be1#32, .word 0xb9000fe0#32, .word 0xd37e0400#32, .word 0xb9001fe1#32, .word 0xd37e0421#32,
    .word 0xb8256be6#32, .word 0x52800045#32, .word 0xb8246845#32, .word 0xb8616be1#32, .word 0xb8606840#32,
    .word 0x910083ff#32, .word 0xb000020#32, .word 0xd65f03c0#32]

def cross.unit : Fn where
  code := cross.code
  sig := ⟨[.w, .w], .w, 32, [3, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
  lo := 0
  size := 32
  heads := [
    ⟨0, [.w, .w], ⟨2, [(0, .low (.var .w 0)), (1, .low (.var .w 1))], .junk, 32, []⟩⟩]
  callees := []

def guard2.code : List Slot :=
  [.word 0xd100c3ff#32, .word 0x2a0003e6#32, .word 0x910023e5#32, .word 0x52800002#32, .word 0xd503201f#32,
    .word 0xd503201f#32, .word 0xd37e7c43#32, .word 0xb020024#32, .word 0x11000442#32, .word 0xb82368a4#32,
    .word 0x7100285f#32, .word 0x54ffff61#32, .word 0x52800000#32, .word 0x710024df#32, .word 0x54000068#32,
    .word 0xd37e7cc6#32, .word 0xb86668a0#32, .word 0x9100c3ff#32, .word 0xd65f03c0#32]

def guard2.unit : Fn where
  code := guard2.code
  sig := ⟨[.w, .w], .w, 48, [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
  lo := 0
  size := 48
  heads := [
    ⟨0, [.w, .w], ⟨2, [(0, .low (.var .w 0)), (1, .low (.var .w 1))], .junk, 48, []⟩⟩,
    ⟨6, [.w, .w, .w], ⟨3, [(0, .junk), (1, .low (.var .w 0)), (2, .full (.var .w 1)), (3, .junk), (4, .junk), (5, .frame 8), (6, .full (.var .w 2))], .junk, 0, []⟩⟩]
  callees := []

def planned (ws : List (BitVec 32)) (args : List Width) (ret : Width) : Fn :=
  ((A64Run.Plan.plan (ws.map .word) args ret []).toOption.map (·.u)).getD gcd.unit

def field := planned [0xd10083ff#32, 0x52800082#32, 0xb90013e2#32, 0xb9001fff#32, 0xb9001bff#32, 0xb90017ff#32, 0xb9000fe0#32, 0xb9000be0#32,
  0xb90007e0#32, 0xb90003e0#32, 0xd37e0821#32, 0xb8216be0#32, 0xb94013e0#32, 0x910083ff#32, 0xd65f03c0#32] [.w, .w] .w

def filled (n : BitVec 32) := planned [0xd100c3ff#32, 0xb90023e1#32, 0x52800002#32, 0x910003e5#32, 0x0b020004#32, 0xd37e7c43#32, 0xb82368a4#32, 0x11000442#32,
  0x7100005f#32 ||| n <<< 10, 0x54ffff61#32, 0xd37e0821#32, 0xb8616be1#32, 0xb94023e0#32, 0x0b000020#32, 0x9100c3ff#32, 0xd65f03c0#32] [.w, .w] .w

def rem := planned [0x1ac10802#32, 0x1b018040#32, 0xd65f03c0#32] [.w, .w] .w

def late := planned [0xd10083ff#32, 0xd37e0c02#32, 0x2a2003e4#32, 0x12000c80#32, 0xa9007fff#32, 0x1ac00820#32, 0xa9017fff#32, 0xb8226be1#32, 0x910083ff#32,
  0xd65f03c0#32] [.w, .w] .w

def early := planned [0x7100803f#32, 0x1ac12000#32, 0x1a9f3000#32, 0xd65f03c0#32] [.w, .w] .w

def scaled (data : List (BitVec 64)) : Option Fn :=
  (A64Run.Plan.plan [.page 1 0, .page 2 1, .word 0x340000a0#32, .loadD 1 1 0, .word 0x1e610800#32, .word 0x51000400#32, .word 0x17fffffc#32,
    .loadD 2 2 1, .word 0x1e622800#32, .word 0xd65f03c0#32] [.w, .x] .x [] (locs := [0, 64]) (fret := true) (data := data)).toOption.map (·.u)

def hits (u : Fn) : List (Nat × Nat × Bool) :=
  (Hunt.hunt (.of noCalls) u (progsOf u) [] [] 0 300).hits.map fun h => (numOf h.code, 4 * pcOf h.code, h.used)

def settled (u : Fn) : Find.Found × Border.Lines := Border.found u (progsOf u) (Find.find u (progsOf u) [])

def cfg (u : Fn) : Cfg := (settled u).1.cfg

def asm (u : Fn) : Asm := (settled u).1.asm

def lines (u : Fn) : Border.Lines := (settled u).2

def take (u : Fn) (c : Cfg) : Bool := certified u (progsOf u) c (asm u)

def safe (u : Fn) : Bool := take u (cfg u) && (cfg u).term && noted (cfg u).sk

def left (u : Fn) : List (Nat × Nat) := (cfg u).sk.map fun c => (numOf c, 4 * pcOf c)

def bend (f : Inv → Inv) (c : Cfg) : Cfg := { c with invs := c.invs.map f }

#guard [mod.unit, gcd.unit, guard2.unit].all safe
#guard [write_last.unit, sdiv.unit, unwritten.unit, cross.unit].all fun u => take u (cfg u)
#guard [write_last.unit, unwritten.unit].all fun u => !safe u

#guard (scaled [0x3ff8000000000000#64, 0xc000000000000000#64]).any fun u => safe u && hits u == []
#guard (scaled [0x3ff8000000000000#64]).isNone


def with_ (u : Fn) (cross near : List (Nat × Rng)) : Bool := certified u (progsOf u) (cfg u) ⟨cross, near, []⟩


#guard left write_last.unit == [(Why.wild.num, 0x14)]
#guard left sdiv.unit == [(Why.minus.num, 0x4)]
#guard left unwritten.unit == [(Why.raw.num, 0x10)]
#guard left cross.unit == [(Why.cross.num, 0x3c), (Why.wild.num, 0x44)]

#guard asm mod.unit == ⟨[], [(7, 0, 32), (11, 0, 32)], []⟩ && asm write_last.unit == ⟨[], [(6, 0, 32)], []⟩
#guard asm cross.unit == ⟨[(15, 0, 16)], [(18, 0, 16), (19, 16, 32)], []⟩ && ((lines cross.unit).cuts.map fun c => (c.pc, c.at_, c.below, c.from_)) == [(15, 16, [18], [19])]
#guard [gcd.unit, guard2.unit, sdiv.unit, unwritten.unit].all fun u => asm u == {}
#guard with_ mod.unit [] [(7, 0, 32), (11, 0, 32)] && [(0, 31), (4, 32), (1, 32), (32, 32), (32, 0)].all fun r => !with_ mod.unit [] [(7, r)] && !with_ mod.unit [(7, r)] []
#guard with_ cross.unit [(15, 0, 16)] [(18, 0, 16), (19, 16, 32)] && with_ cross.unit [(18, 0, 16)] [] && [(18, 0, 12), (18, 4, 16), (18, 16, 32), (19, 0, 16), (19, 16, 28)].all fun r => !with_ cross.unit [r] []
#guard !certified cross.unit (progsOf cross.unit) { cfg cross.unit with sk := [code .wild 17] } (asm cross.unit)

#guard [write_last.unit, sdiv.unit, unwritten.unit, cross.unit].all fun u =>
  (cfg u).sk.all fun x => !take u { cfg u with sk := (cfg u).sk.erase x }

#guard !take guard2.unit (bend (fun I => { I with up := I.up.map fun p => (p.1, p.2.add (.num 4)) }) (cfg guard2.unit))
#guard !take guard2.unit (bend (fun I => { I with up := I.up.map fun p => (p.1 - 4, p.2) }) (cfg guard2.unit))
#guard !take guard2.unit (bend (fun I => { I with z := 2 ^ 48 - 1 }) (cfg guard2.unit))
#guard !take guard2.unit (bend (fun I => { I with bs := I.bs.map fun r => (r.1, min r.2 8) }) (cfg guard2.unit))
#guard !take guard2.unit (bend (fun I => { I with bs := I.bs.map fun r => (r.1 + 1, r.2) }) (cfg guard2.unit))
#guard !take guard2.unit (bend (fun I => { I with rank := I.rank.map fun p => (p.1, .num 0) }) (cfg guard2.unit))
#guard !take guard2.unit (bend (fun I => { I with rank := [] }) (cfg guard2.unit))
#guard !take gcd.unit (bend (fun I => { I with rank := I.rank.map fun p => (p.1, .num 0) }) (cfg gcd.unit))
#guard !take gcd.unit (bend (fun I => { I with bs := I.bs.map fun r => (r.1, r.2 - 1) }) (cfg gcd.unit))
#guard !take gcd.unit (bend (fun I => { I with fs := absurd_ :: I.fs }) (cfg gcd.unit))
#guard !take gcd.unit { cfg gcd.unit with ps := [[.w, .w]] }
#guard !take gcd.unit { cfg gcd.unit with invs := (cfg gcd.unit).invs.take 1 }
#guard !take mod.unit (cfg gcd.unit)

def paired.code : List Slot :=
  [.word 0xd10083ff#32, .word 0x52800008#32, .word 0x52800069#32, .word 0xb8285be0#32, .word 0x11000508#32,
    .word 0x11000529#32, .word 0x71002d3f#32, .word 0x54ffff81#32, .word 0xb9401fe0#32, .word 0x910083ff#32,
    .word 0xd65f03c0#32]

def paired.unit : Fn where
  code := paired.code
  sig := ⟨[.w], .w, 32, [1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 72, 73, 74, 75, 76, 77, 78, 79], false, [], false⟩
  lo := 0
  size := 32
  heads := [
    ⟨0, [.w], ⟨1, [(0, .low (.var .w 0))], .junk, 32, []⟩⟩,
    ⟨3, [.w, .w, .w], ⟨3, [(0, .low (.var .w 0)), (8, .full (.var .w 1)), (9, .full (.var .w 2))], .junk, 0, []⟩⟩]
  callees := []

def slim (u : Fn) : Cfg := (Trim.found u (progsOf u) (settled u).1).cfg
def held (c : Cfg) : Nat := (c.invs.map (·.fs.length)).foldl (· + ·) 0
def trimmed : List Fn := [mod.unit, gcd.unit, guard2.unit, write_last.unit, sdiv.unit, unwritten.unit, cross.unit, field, filled 8, filled 9, paired.unit]

#guard trimmed.all fun u => take u (slim u) && (slim u).sk == (cfg u).sk && (slim u).term == (cfg u).term && held (slim u) ≤ held (cfg u)
#guard trimmed.all fun u => (List.range (held (slim u))).all fun k => !take u (bend (fun I => { I with fs := I.fs.eraseIdx k }) (slim u))
#guard held (slim paired.unit) == 1 && 1 < held (cfg paired.unit) && (slim gcd.unit).M.length < (cfg gcd.unit).M.length
#guard left paired.unit == [(Why.raw.num, 0x20)] && (cfg paired.unit).term

#guard isStop .wild 5 (iterQ (rw := .w) (fun c => hidden c) (quests write_last.unit (progsOf write_last.unit)) noCalls 1 0 [.w 8#32, .w 0#32] noMem)
#guard !isStop .wild 5 (iterQ (rw := .w) (fun c => hidden c) (quests write_last.unit (progsOf write_last.unit)) noCalls 1 0 [.w 7#32, .w 0#32] noMem)
#guard isStop .minus 1 (iterQ (rw := .w) (fun _ => false) (quests sdiv.unit (progsOf sdiv.unit)) noCalls 1 0 [.w 0x80000000#32, .w 0xffffffff#32] noMem)
#guard !isStop .minus 1 (iterQ (rw := .w) (fun _ => false) (quests sdiv.unit (progsOf sdiv.unit)) noCalls 1 0 [.w 0x80000001#32, .w 0xffffffff#32] noMem)

#guard left field == [] && asm field == ⟨[], [(11, 0, 32)], []⟩ && (lines field).reach == [(11, 0, 4)]
#guard with_ field [] [(11, 0, 32)] && [(0, 28), (4, 32), (0, 31)].all fun r => !with_ field [] [(11, r)]
#guard left (filled 8) == [] && safe (filled 8) && asm (filled 8) == {}
#guard left (filled 9) == [] && asm (filled 9) == ⟨[], [(6, 0, 36)], []⟩
#guard with_ (filled 9) [] [(6, 0, 36)] && !with_ (filled 9) [] [(6, 0, 32)]
#guard isStop .near 11 (iterQ (rw := .w) (fun _ => false) (quests field (progsOf field) ⟨[], (lines field).reach, []⟩) noCalls 1 0 [.w 9#32, .w 4#32] noMem)
#guard !isStop .near 11 (iterQ (rw := .w) (fun _ => false) (quests field (progsOf field) ⟨[], (lines field).reach, []⟩) noCalls 1 0 [.w 9#32, .w 0#32] noMem)

#guard hits rem == [(Why.div0.num, 0x0, true)]
#guard (hits late).contains (Why.div0.num, 0x14, true)
#guard hits early == [(Why.shift.num, 0x4, false)]
#guard hits (planned [0x4b0003e0#32, 0xd65f03c0#32] [.w] .w) == [(Why.wrap.num, 0x0, true)]
#guard hits (planned [0x531d7000#32, 0xd65f03c0#32] [.w] .w) == [(Why.wrap.num, 0x0, true)]
#guard hits (planned [0x9ba00820#32, 0xd65f03c0#32] [.w, .w, .x] .x) == [(Why.wrap.num, 0x0, true)]
#guard hits (planned [0x1b010800#32, 0xd65f03c0#32] [.w, .w, .w] .w) == [(Why.wrap.num, 0x0, true)]

def tableOf (request : String) : Option (List (String × String)) :=
  (Main.read [] (request.splitOn " ")).toOption.map fun i => (Main.study [] i 100).rows.map fun r => (r.kind, r.verdict)

#guard tableOf "div d 2 d d 0 1e611800 d65f03c0" == some [("fdiv", "hint")]
#guard tableOf "mul d 2 d d 0 1e610800 d65f03c0" == some []
#guard ["w 1 d 0 1e780000", "w 1 d 0 1e790000", "x 1 d 0 9e780000", "x 1 d 0 9e790000"].all fun s => tableOf s!"to {s} d65f03c0" == some [("to_int", "hint")]
#guard ["d 1 w 0 1e620000", "d 1 w 0 1e630000", "d 1 x 0 9e620000", "d 1 x 0 9e630000"].all fun s => tableOf s!"from {s} d65f03c0" == some []
#guard tableOf "less w 2 d d 0 1e612000 1a9f57e0 d65f03c0" == some []
#guard tableOf "both w 2 d d 0 1e611800 1e780000 d65f03c0" == some [("fdiv", "hint"), ("to_int", "hint")]
#guard tableOf "branch d 3 w d d 0 34000060 1e611800 d65f03c0 1e602820 d65f03c0" == some [("fdiv", "hint")]
#guard tableOf "single s 2 s s 0 1e211800 d65f03c0" == none

def chainOf (tries : Nat) (lines : List String) : List (String × Main.Result) :=
  (lines.foldlM (fun done l => let ds := done.map fun (n, r) => (n, r.item)
    (Main.read ds (l.splitOn " ")).toOption.map fun i => (i.d.name, Main.study ds i tries) :: done) []).getD []

def chain : List String → List (String × Main.Result) := chainOf 300

def last (lines : List String) : List (String × String) :=
  ((chain lines).head?.map fun p => (p.2.rows.filter fun r => r.verdict != "hint").map fun r => (r.kind, r.verdict)).getD []

def sh := "sh w 2 w w 0 1ac12000 d65f03c0"

def pass (mov : String) := [sh, s!"up w 2 w w 1 sh a9bf7bfd {mov} 910003fd @0 11000400 a8c17bfd d65f03c0"]

def deep (mask : String) := [sh, "mid w 2 w w 1 sh a9bf7bfd 11000c21 910003fd @0 528000a8 4a080000 a8c17bfd d65f03c0",
  s!"up w 2 w w 1 mid a9bf7bfd {mask} 910003fd @0 11000400 a8c17bfd d65f03c0"]

#guard last [sh] == [("shift", "input")]
#guard last (pass "12001021") == [("callee", "proved")] && last (pass "12001421") == [("callee", "input")]
#guard last (pass "528000e1") == [("callee", "proved")] && last (pass "52800501") == [("callee", "input")]
#guard last (deep "12000c21") == [("callee", "proved")] && last (deep "12001021") == [("callee", "input")]
#guard last ((deep "12001021").take 2) == [("callee", "input")]

def takes (r : Main.Result) (rs : List Rng) : Bool :=
  certified r.item.d.lifted.u r.item.d.lifted.bodies r.cfg ⟨[], [], [(0, ⟨rs, []⟩)]⟩

def within (r : Main.Result) (s : Reach.Step) (pre : List Rng) (sk : List Nat) : Bool :=
  certified r.item.d.lifted.u r.item.d.lifted.bodies { s.cfg with sk := sk } s.asm ⟨pre, []⟩

#guard (match chain (pass "12001021") with
  | [(_, up), (_, f)] => match up.steps with
    | [s] => s.fn == "sh" && s.pre == ⟨[(0, 2 ^ 32 - 1), (0, 31)], []⟩ && s.cfg.sk == [] && up.asm.needs == [(0, s.pre)] &&
        takes up s.pre.rs && !takes up [(0, 2 ^ 32 - 1), (0, 30)] && !takes up [(0, 2 ^ 32 - 1), (1, 31)] && !takes up [(0, 5), (0, 31)] &&
        within f s s.pre.rs [] && !within f s [(0, 2 ^ 32 - 1), (0, 32)] [] && !within f s [] []
    | _ => false
  | _ => false)

#guard (match chain (pass "12001421") with
  | (_, up) :: _ => up.steps.isEmpty && up.item.far.listed == [("sh", code .shift 0)]
  | _ => false)

#guard last ["halve w 1 w 0 2a0003e1 52800000 34000081 11000400 53017c21 35ffffc1 d65f03c0"] == [("end", "proved")]
#guard last ["same w 1 w 0 2a0003e1 52800000 34000081 11000400 2a0103e1 35ffffc1 d65f03c0"] == [("end", "input")]

def bits (cmp : String) := s!"bits w 1 w 0 2a0003e1 52800020 7100bc3f 540000e9 {cmp} 540000c8 5100c021 52824680 72ab4b40 1ac12400 d65f03c0 52800040 d65f03c0"

#guard last [bits "71013c3f"] == [("shift", "proved")] && last [bits "7101403f"] == [("shift", "input")]

def steps8 (add : String) := s!"steps w 1 w 0 531d1008 34000168 2a1f03e9 2a1f03ea b0a054b b0b012a {add} 6b09011f 54ffff81 b090168 51002100 d65f03c0 2a1f03e0 d65f03c0"

def steps3 (add : String) := s!"steps w 1 w 0 72001009 54000180 b090529 2a1f03e8 2a1f03ea b0a054b b0b010a {add} 6b08013f 54ffff81 b080168 51000d00 d65f03c0 2a1f03e0 d65f03c0"

#guard last [steps8 "11002129"] == [("end", "proved")] && last [steps8 "11004129"] == [("end", "unknown")]
#guard last [steps3 "11000d08"] == [("end", "proved")] && last [steps3 "11001908"] == [("end", "unknown")]
#guard last ["digits w 1 x 0 f100281f 54000163 b202e7e9 aa0003e8 52800020 f29999a9 9bc97d0a f1018d1f 11000400 d343fd48 54ffff88 d65f03c0 52800020 d65f03c0"] == [("end", "proved")]
#guard last ["mixed w 1 w 0 d34b3400 340000a0 52800001 11000421 6b01001f 54ffffc1 52800000 d65f03c0"] == [("end", "proved")]
#guard last ["div w 1 w 0 52841108 5280eb69 a080008 4a090108 1ac80800 d65f03c0"] == [("div0", "proved")]
#guard last ["div w 1 w 0 5280eb68 a200108 1ac80800 d65f03c0"] == [("div0", "input")]

def small (or_ : String) := s!"small w 1 w 0 {or_} 1ac30803 5283aa21 1ac32420 d65f03c0"

#guard last [small "32000003"] == [("div0", "proved"), ("shift", "proved")] && last [small "52800023"] == [("div0", "proved"), ("shift", "input")]

def rowsOf (c : List (String × Main.Result)) (f : Main.Result → Bool) : Bool := match c with
  | (_, r) :: _ => f r
  | _ => false

def refuses (line : String) (f : Inv → Inv) : Bool :=
  rowsOf (chain [line]) fun r => certified r.item.d.lifted.u r.item.d.lifted.bodies r.cfg r.asm && !certified r.item.d.lifted.u r.item.d.lifted.bodies (bend f r.cfg) r.asm

def scale (f : Nat → Nat) (I : Inv) : Inv := { I with fs := I.fs.map fun x => if x.hi = 0 then { x with l := { x.l with l := x.l.l.map fun p => (p.1, f p.2) } } else x }

#guard refuses (steps8 "11002129") (scale (· / 2)) && refuses (steps8 "11002129") (scale (· * 2 % 2 ^ 32)) && refuses (steps8 "11002129") (scale (· + 1))
#guard refuses (steps8 "11002129") fun I => { I with fs := I.fs.filter (·.hi != 0) }
#guard refuses (steps3 "11000d08") fun I => { I with rank := I.rank.map fun p => (p.1, p.2.scale 2) }

def two8 (last : String) := s!"two w 2 w w 0 d10103ff 528cc1a6 529e6be5 910003e4 d2800022 72a00326 72a78dc5 d503201f 8b020883 1b061400 91000442 b81fc060 {last} 54ffff61 5289c6a7 910083e6 d2800022 72a02b47 8b020883 8b0208c5 1b077c00 91000442 b85fc063 11000400 4a000063 b81fc0a3 f100245f 54fffee1 d3431420 d37e0821 b86078c2 b8616880 910103ff b000040 d65f03c0"

def up2 := "up w 2 w w 1 two a9bf7bfd 910003fd @0 11000400 a8c17bfd d65f03c0"

def of (kind : String) (l : List (String × String)) : List String := (l.filter (·.1 == kind)).map (·.2)

#guard (last [two8 "f100245f"]).all (·.2 == "proved") && of "crosses" (last [two8 "f100245f"]) == List.replicate 5 "proved"
#guard of "crosses" (last [two8 "f100285f"]) == "unknown" :: List.replicate 4 "proved" && !(last [two8 "f100285f"]).any (·.2 == "input")
#guard rowsOf (chain [two8 "f100285f"]) fun r => (r.lines.cuts.map fun c => (c.pc, c.at_, c.low, c.high)) == [(11, 32, 0, 32)] && r.rows.any fun x => x.kind == "crosses" && x.thm == "crosses_2c"
#guard rowsOf (chain [two8 "f100285f"]) fun r =>
  let shows (a : Asm) := isStop .cross 11 (iterQ (rw := r.item.d.lifted.u.sig.ret) (fun c => hidden c && c != code .cross 11) (quests r.item.d.lifted.u r.item.d.lifted.bodies a) noCalls 40 0 [.w 0, .w 0] noMem)
  shows r.ask && !shows {} && !shows ⟨[(11, 0, 36)], [], []⟩
#guard last [two8 "f100285f", up2] == [("callee", "proved"), ("callee", "unknown"), ("end", "proved")] && last [two8 "f100245f", up2] == [("callee", "proved"), ("end", "proved")]
#guard rowsOf (chain [two8 "f100285f"]) fun r => (Main.farRead (Main.codeAt [] r.item) (Main.farWords r.item.far)).cross == [(11, 0, 32)]

def site (pc lo hi at_ base : Nat) : Border.Site := ⟨pc, lo, hi, at_, base, false, 0⟩

def cutsOf (l : List Border.Site) : List (Nat × Nat × Nat × Nat) := (Border.lines 64 l).cuts.map fun c => (c.pc, c.at_, c.low, c.high)

#guard cutsOf [site 1 0 32 0 0, site 2 32 64 32 32, site 3 0 32 0 0] == []
#guard cutsOf [site 1 0 36 0 0, site 2 32 64 32 32, site 3 0 32 0 0] == [(1, 32, 0, 32)] && cutsOf [site 1 0 36 0 0, site 2 32 64 32 32] == [(1, 32, 0, 32)]
#guard cutsOf [site 1 28 60 28 32, site 2 32 64 32 32, site 3 0 32 0 0] == [(1, 32, 32, 60)]
#guard cutsOf [site 1 0 28 0 0, site 2 4 32 4 4, site 3 0 32 0 0] == [] && (Border.lines 64 [site 1 0 28 0 0, site 2 4 32 4 4]).near == [(1, 0, 32)]
#guard cutsOf [site 1 0 32 0 0, site 2 16 32 0 0] == [] && (Border.lines 64 [site 1 0 32 0 0, site 2 16 32 0 0]).near == []

#guard (Border.lines 64 [{ site 1 0 36 0 0 with tail := 4 }, site 2 0 32 0 0]).marks == [(1, [32])] && (Border.lines 64 [{ site 1 0 40 0 0 with tail := 4 }, site 2 0 32 0 0]).marks == []

def tail6 (mov : String) := ["am w 2 w w 0 12001421 1ac12000 d65f03c0", s!"up w 2 w w 1 am a9bf7bfd {mov} 910003fd @0 11000400 a8c17bfd d65f03c0"]

def low0 (i k : Nat) : Fact := ⟨.w, ⟨0, [(i, 2 ^ (32 - k))]⟩, 0, 0⟩

#guard last (tail6 "531a6421") == [("callee", "proved")] && last (tail6 "531b6821") == [("callee", "input")]
#guard last (tail6 "121a6421") == [("callee", "proved")] && last (tail6 "121b6821") == [("callee", "input")]
#guard (match chain (tail6 "531a6421") with
  | [(_, up), (_, f)] => match up.steps with
    | [s] =>
      let sends (p : Ask) := certified up.item.d.lifted.u up.item.d.lifted.bodies up.cfg ⟨[], [], [(0, p)]⟩
      let holds (p : Ask) := certified f.item.d.lifted.u f.item.d.lifted.bodies s.cfg s.asm p
      s.pre.fs == [low0 1 6] && sends s.pre && holds s.pre && sends { s.pre with fs := [low0 1 5] } && !holds { s.pre with fs := [low0 1 5] } &&
        !sends { s.pre with fs := [low0 1 7] } && !sends { s.pre with fs := [low0 0 6] } && !holds { s.pre with fs := [low0 0 6] } && !holds { s.pre with fs := [] }
    | _ => false
  | _ => false)

def two (half next : String) := s!"two w 1 w 0 72002409 540001c0 2a1f03ea 2a1f03e8 4b0a012b 11000508 {half} 1b0b7d6c 6b00019f 1a8b3129 {next} 6b09015f 54ffff03 2a0803e0 d65f03c0 2a1f03e0 d65f03c0"

#guard last [two "b4b054b" "1a8b254a"] == [("end", "proved")]
#guard last [two "b4b054b" "1a8b214a"] == [("end", "input")] && last [two "b0b014b" "1a8b254a"] == [("end", "input")]
#guard rowsOf (chain [two "b4b054b" "1a8b254a"]) fun r =>
  let ok (c : Cfg) := certified r.item.d.lifted.u r.item.d.lifted.bodies c r.asm
  ok r.cfg && 1 ≤ r.cfg.cut && !ok { r.cfg with cut := 0 }
#guard refuses (two "b4b054b" "1a8b254a") fun I => { I with rank := I.rank.map fun p => (p.1, p.2.scale 2) }

def agrees (lines : List String) : Bool := rowsOf (chain lines) fun r =>
  let qs := ((raised r.cfg (quests r.item.d.lifted.u r.item.d.lifted.bodies r.asm)).getD []).map (split r.cfg)
  (List.range r.cfg.ps.length).all (Trim.headQ r.cfg qs)

def whole := "whole w 1 w 0 1e6e1000 1e780008 1ac80800 d65f03c0"

#guard last [whole] == [("div0", "proved")]
#guard agrees [whole] && agrees [two "b4b054b" "1a8b254a"] && agrees [steps8 "11002129"]

def free (ws : List Width) : Abs := ⟨seat ws (ws.map full) 0, [], 0, [], [], [], [], []⟩

def linOf (r : Rng) (e : E) : Option Lin := (ae [] ⟨seat [.x] [r] 0, [], 0, [], [], [], [], []⟩ e .x).l

def twice (o : Bin) (k : Nat) : E := .bin o (.var .x 0) (.shi .lsl (.var .x 0) k)

#guard linOf (0, 31) (twice .or 5) == some ⟨0, [(0, 33)]⟩ && linOf (0, 31) (twice .xor 5) == some ⟨0, [(0, 33)]⟩
#guard linOf (0, 32) (twice .or 5) == none && linOf (0, 31) (twice .xor 4) == none && linOf (0, 31) (twice .and 5) == none
#guard linOf (0, 31) (.bin .xor (.lit 12) (.lit 10)) == some (.num 6)
#guard kb (free [.x]) 5 (.bin .xor (.bin .and (.var .x 0) (.lit 0x2088)) (.lit 0x75b)) .x == (0x753, 0x27db)
#guard kb (free [.x]) 5 (.shi .lsl (.bin .and (.var .x 0) (.lit 15)) 3) .x == (0, 120)
#guard grid .w (2 ^ 29) 0 (1, 30) == (8, 24) && grid .w 3 0 (1, 30) == (1, 30) && grid .w (2 ^ 29) 1 (1, 30) == (1, 30)
#guard edge .w 1 0 (0, 30) == (1, 30) && edge .w 1 (2 ^ 32 - 30) (0, 30) == (0, 29) && edge .w 1 5 (0, 30) == (0, 30)

def ordered (l : List (Width × Lin × Lin)) (e : List (Width × Lin × Lin)) (fs : List Fact) : Abs := { free [.w, .w] with lt := l, le := e, fs := fs }

def sided (A : Abs) (o : Cmp) (t : Bool) : Bool := (assume [] A (.cmp o .w (.var .w 0) (.var .w 1)) t).isSome

#guard
  let a : Lin := .atom 0
  let b : Lin := .atom 1
  let one : Fact := ⟨.w, b, 1, 2 ^ 32 - 1⟩
  sided (ordered [] [] []) .ult true && sided (ordered [] [] []) .ult false &&
    !sided (ordered [] [(.w, b, a)] []) .ult true && sided (ordered [] [(.w, b, a)] []) .ult false && sided (ordered [] [(.x, b, a)] []) .ult true &&
    !sided (ordered [(.w, a, b)] [] [one]) .ult false && sided (ordered [(.w, a, b)] [] []) .ult false && sided (ordered [(.w, a, b)] [] [one]) .ult true

#guard callE [] (free [.w]) .x (fbase + 6) [(.w, .lit 3)] == ⟨some (.num 0x4008000000000000), (0x4008000000000000, 0x4008000000000000)⟩
#guard callE [] (free [.w]) .x (fbase + 6) [(.w, .var .w 0)] == ⟨none, full .x⟩ && callE [] (free [.w]) .x 6 [(.w, .lit 3)] == ⟨none, full .x⟩
#guard callE [] (free [.x]) .w (fbase + 2) [(.x, .var .x 0), (.x, .lit 0)] == ⟨none, (0, 3)⟩ && callE [] (free [.x]) .w (fbase + 1) [(.x, .var .x 0)] == ⟨none, full .w⟩

example (h : FloatsOk ⟨fun _ _ _ => 0, fun _ _ _ => none⟩) : False := absurd (h .x 6 [.w 3]) (by decide +kernel)

def zeros (l : List (Nat × Nat × Nat)) : Abs := { free [.w, .w] with bit := l }

#guard kb (zeros [(0, 0, 0xfffffff0)]) 5 (.bin .add (.var .w 0) (.lit 3)) .w == (3, 0xfffffff3)
#guard kb (zeros [(0, 0, 0xfffffff0), (1, 5, 0xfffffff5)]) 5 (.bin .mul (.var .w 0) (.var .w 1)) .w == (0, 0xfffffff0)
#guard kb (zeros [(1, 5, 0xfffffff5)]) 5 (.bin .mul (.var .w 1) (.lit 3)) .w == (15, 0xffffffff) && kb (zeros []) 5 (.bin .add (.var .w 0) (.lit 3)) .w == (0, 0xffffffff)
#guard kb (zeros [(1, 5, 0xfffffff5)]) 5 (.bin .xor (.var .w 1) (.lit 4)) .w == (1, 0xfffffff1)
#guard
  let A := zeros [(0, 0, 0xffffffc0), (1, 4, 0xffffffc4)]
  let as : List (Width × E) := [(.w, .var .w 0), (.w, .var .w 1)]
  lowOk A as (low0 0 6) && lowOk A as (low0 0 5) && !lowOk A as (low0 0 7) && !lowOk A as (low0 1 6) && lowOk A as (low0 1 2) && !lowOk A as (low0 2 1) &&
    !lowOk A as { low0 0 6 with lo := 1 } && !lowOk A as { low0 0 6 with l := ⟨1, (low0 0 6).l.l⟩ } && !lowOk A as { low0 0 6 with l := ⟨0, [(0, 3 * 2 ^ 26)]⟩ }
#guard
  let c (l : List Nat) : Cfg := { M := [], sk := l, term := true, ps := [], invs := [], cs := [] }
  Reach.passed (c [code .shift 4]) && !Reach.passed (c [code .shift 4, code .args 4])
#guard grains [low0 1 6, low0 0 0, ⟨.w, ⟨1, [(0, 2 ^ 26)]⟩, 0, 0⟩, ⟨.w, ⟨0, [(0, 3 * 2 ^ 26)]⟩, 0, 0⟩, ⟨.w, ⟨0, [(0, 2 ^ 26)]⟩, 0, 1⟩] == [(1, 0, 2 ^ 64 - 64), (0, 0, 2 ^ 64 - 1)]

def counted (top : String) := s!"counted w 2 w w 0 d10183ff b9000fe0 b9000be1 b9005fff 14000011 b9400fe1 528cc1a0 72a00320 1b007c21 529e6be0 72a78dc0 b000020 b9000fe0 b9405fe0 d37ef400 9100e3e1 b9400fe2 b8206822 b9405fe0 11000400 b9005fe0 b9405fe0 {top} 54fffdc9 b9400be0 12000800 2a0003e0 d37ef400 9100e3e1 b8606821 b9400be0 53037c00 12000800 2a0003e0 d37ef400 9100e3e2 b8606840 b000020 910183ff d65f03c0"

def clamped (cmp eight : String) := s!"clamped w 2 w w 0 d10103ff {cmp} {eight} 1a859025 d2800022 528cc1a9 72a00329 529e6be8 72a78dc8 910083e7 910003e6 1b092000 8b0208e3 b81fc060 8b0208c3 53077c04 b81fc064 91000442 f100245f 54ffff01 34000241 d2800021 910083e7 5289c6a6 72a02b46 910003e4 8b0108e2 b85fc042 4a020000 1b067c00 8b010883 b85fc062 b000042 b81fc062 91000421 51000422 6b0200bf 54fffea8 d2800021 910003e3 531b6802 4b000040 8b010862 b85fc042 b020000 91000421 f100243f 54ffff21 910103ff d65f03c0"

def firm (l : String) : Bool := (last [l]).all fun p => p.1 == "crosses" || p.1 == "beside" || p.2 == "proved"

#guard firm (counted "71001c1f") && (last [counted "71001c1f"]).contains ("end", "proved") && !firm (counted "7100241f")
#guard firm (clamped "7100203f" "52800105") && !firm (clamped "7100243f" "52800125")

def admits (line : String) (f : Cfg → Cfg) : Bool :=
  rowsOf (chain [line]) fun r => certified r.item.d.lifted.u r.item.d.lifted.bodies (f r.cfg) r.asm

#guard agrees [counted "71001c1f"] && admits (counted "71001c1f") id && rowsOf (chain [counted "71001c1f"]) fun r => r.cfg.cells == [[], [(92, .w), (8, .w)]] && r.cfg.room == [(17, 12, 88)]
#guard admits (counted "71001c1f") fun c => { c with room := [(17, 12, 84)] }
#guard [[(17, 12, 83)], [(17, 60, 88)], [(17, 12, 92)], [(17, 8, 88)], []].all fun l => !admits (counted "71001c1f") fun c => { c with room := l }
#guard [[(17, 12, 60)], [(17, 12, 88)]].all fun l => !admits (counted "71001c1f") fun c => { c with room := l, sk := code .args 17 :: c.sk }
#guard [[], [[], [(92, .w)]], [[], [(8, .w), (92, .w)]], [[], [(88, .w), (8, .w)]], [[], [(92, .x), (8, .w)]], [[(8, .w)], [(92, .w), (8, .w)]]].all fun l =>
  !admits (counted "71001c1f") fun c => { c with cells := l }
#guard refuses (counted "71001c1f") fun I => { I with bs := I.bs.map fun r => (r.1, min r.2 7) }
#guard !admits (counted "71001c1f") fun c => { c with ps := [[.w, .w], []] }

def one (w : Width) (r : Rng) : Abs := { free [w, .w] with vs := (2, ⟨.w, .atom 0, (0, 9)⟩) :: seat [w, .w] [r] 0, fs := [⟨.w, .atom 0, 1, 7⟩] }

#guard spanV [] (one .x (0, 40)) 0 == (1, 7) && spanV [] (one .x (0, 2 ^ 32)) 0 == (0, 2 ^ 32)
#guard (ae [] (one .w (0, 40)) (.var .w 2) .x).l == some (.atom 0) && (ae [] (one .x (0, 2 ^ 32)) (.var .w 2) .x).l == some (.atom 2)

def shifted (r : Rng) (c : Nat) : Option Lin :=
  (ae [] { free [Width.w, .w] with vs := (2, ⟨.w, ⟨c, [(0, 1)]⟩, full .w⟩) :: seat [.w, .w] [r] 0 } (.var .w 2) .x).l

#guard shifted (1, 8) (2 ^ 32 - 1) == some ⟨2 ^ 64 - 1, [(0, 1)]⟩ && shifted (0, 8) (2 ^ 32 - 1) == some (.atom 2)
#guard shifted (0, 8) 1 == some ⟨1, [(0, 1)]⟩ && shifted (0, 2 ^ 32 - 1) 1 == some (.atom 2)

def seeded (first : String) := s!"from1_ok w 2 w w 0 d10183ff b9000fe0 b9000be1 {first} b9005fe0 14000013 b9400fe1 528cc1a0 72a00320 1b007c21 529e6be0 72a78dc0 b000020 b9000fe0 b9405fe0 51000400 2a0003e0 d37ef400 9100e3e1 b9400fe2 b8206822 b9405fe0 11000400 b9005fe0 b9405fe0 7100201f 54fffd89 52800020 b9005fe0 1400001a b9400fe1 528cc1a0 72a00320 1b007c21 529e6be0 72a78dc0 b000020 b9000fe0 b9405fe0 51000400 2a0003e0 d37ef400 9100e3e1 b8606821 b9405fe0 51000403 b9400fe0 4a000022 2a0303e0 d37ef400 910063e1 b8206822 b9405fe0 11000400 b9005fe0 b9405fe0 7100201f 54fffca9 b9400be0 12000800 2a0003e0 d37ef400 9100e3e1 b8606821 b9400fe0 b000021 b9400be0 53037c00 12000800 2a0003e0 d37ef400 910063e2 b8606840 b000020 910183ff d65f03c0"

def rawRows (l : String) : List String := ((last [l]).filter (·.1 == "unwritten")).map (·.2)

#guard firm (seeded "52800020") && !(rawRows (seeded "52800040")).all (· == "proved")

#guard tableOf "ro_ok w 1 w 0 %page:1:0 %memlo:w:1:1:0 1ac10800 d65f03c0 *2a000000 @0:0:0" == some [("div0", "proved")]
#guard tableOf "ro_zero w 1 w 0 %page:1:0 %memlo:w:1:1:0 1ac10800 d65f03c0 *00000000 @0:0:0" == some [("div0", "input")]
#guard tableOf "ro_oob w 1 w 0 %page:1:0 %memlo:w:1:1:0 1ac10800 d65f03c0 *2a000000 @0:0:4" == none

#guard tableOf "pac_ok w 1 w 0 d503233f 11000400 d50323bf d65f03c0" == some [("wrap", "hint")]
#guard tableOf "pacib_ok w 1 w 0 d503237f 11000400 d50323ff d65f03c0" == some [("wrap", "hint")]
#guard tableOf "pacib_no w 1 w 0 dac10420 d65f03c0" == none

def noted (done : List (String × Main.Item)) (request : String) : Option (Main.Item × Bool) :=
  (Main.read done (request.splitOn " ")).toOption.map fun i =>
    (i, ((Main.rowsOf "f" (Main.study done i 50) false).splitOn "without pointer authentication").length > 1)

#guard (noted [] "pac_note w 1 w 0 d503233f d50323bf d65f03c0").any (·.2)
#guard !(noted [] "no_note w 1 w 0 d65f03c0").any (·.2)
#guard (noted [] "pac_note w 1 w 0 d503233f d50323bf d65f03c0").any fun i => (noted [("pac_note", i.1)] "calls w 1 w 1 pac_note %tail:0").any (·.2)

#guard tableOf "clz_ok w 1 w 0 34000080 5ac01001 1ac12020 d65f03c0 52800000 d65f03c0" == some [("shift", "proved")]
#guard tableOf "clz_bad w 1 w 0 5ac01001 1ac12020 d65f03c0" == some [("shift", "input")]
#guard tableOf "bits_ok w 1 w 0 5ac00000 5ac00400 5ac00800 d65f03c0" == some []
#guard tableOf "rev64x_ok x 1 x 0 dac00c00 d65f03c0" == some []
#guard tableOf "rorv_ok w 2 w w 0 1ac12c00 d65f03c0" == some []
#guard tableOf "lsrv_no w 2 w w 0 1ac12400 d65f03c0" == some [("shift", "input")]
#guard tableOf "rev64w_no w 1 w 0 5ac00c00 d65f03c0" == none

def four.unit : Fn := { gcd.unit with heads := gcd.unit.heads ++ gcd.unit.heads }

def four.progs : List Prog := progsOf four.unit

def four.start : Inv := ⟨[(0, 4294967295), (0, 4294967295)], [], 0, [(.x, ⟨1, []⟩), (.x, ⟨0, []⟩), (.x, ⟨0, []⟩)], []⟩

def four.loop : Inv := ⟨[(1, 4294967295), (0, 4294967295)], [], 0, [(.x, ⟨0, []⟩), (.w, ⟨0, [(0, 1)]⟩), (.x, ⟨0, []⟩)], []⟩

def four.care (last : Inv) : Cfg :=
  ⟨[18446744073709551615, 4294967295], [], true, [[.w, .w], [.w, .w], [.w, .w], [.w, .w]], [four.start, four.loop, four.start, last], [], 0, [], []⟩

def four.zero : Inv := { four.loop with bs := [(0, 4294967295), (0, 4294967295)] }

def four.stuck : Inv := { four.loop with rank := [(.x, ⟨0, []⟩), (.x, ⟨0, []⟩), (.x, ⟨0, []⟩)] }

theorem four.certified : certified four.unit four.progs (four.care four.loop) = true := by kernel_rfl

theorem four.zero_no : A64Safe.certified four.unit four.progs (four.care four.zero) = false := by kernel_rfl

theorem four.stuck_no : A64Safe.certified four.unit four.progs (four.care four.stuck) = false := by kernel_rfl

open Lean in
run_meta do
  let some c := (← getEnv).find? ``four.certified | throwError "no theorem"
  let some v := c.value? (allowOpaque := true) | throwError "no proof"
  unless v.getUsedConstants.contains ``A64Safe.certified_of do throwError "one theorem for all blocks"

def told (r : Main.Result) (kind verdict text : String) : Bool :=
  r.rows.any fun x => x.kind == kind && x.verdict == verdict && (x.detail.splitOn text).length == 2

def root := "root w 1 x 0 aa0003e8 aa1f03e9 12800000 2a0803e8 9b097d2a 91000529 11000400 eb08015f 54ffff83 d65f03c0"

def one_call (name of_ : String) := s!"{name} w 1 x 1 {of_} a9bf7bfd 910003fd @0 11000400 a8c17bfd d65f03c0"

#guard match chainOf 0 [root, one_call "useroot" "root", one_call "usetwo" "useroot"] with
  | [(_, two), (_, one), (_, me)] =>
    told me "end" "unknown" "no end found and no proof of one: with the arguments 9223372036854775807 the loop still runs after 20000 rounds, and no state was seen twice; it may be endless or only long" &&
      [one, two].all fun r => r.rows.all (·.verdict != "input") && told r "callee" "unknown" "with the arguments 9223372036854775807 the callee still runs after 4000 rounds, it may be endless or only long"
  | _ => false

#guard match chainOf 0 ["spin w 1 x 0 f1001c1f 54000041 14000000 d65f03c0", one_call "usespin" "spin"] with
  | [(_, up), _] => told up "callee" "input" "callee gives no result; arguments 7" && told up "callee" "input" "reaches loop without end in spin; arguments 7"
  | _ => false

#guard match chainOf 0 ["trap w 1 x 0 f1001c1f 54000041 d4200020 d65f03c0", one_call "usetrap" "trap"] with
  | [(_, up), _] => told up "callee" "input" "reaches a brk or a loop without end in trap; arguments 7"
  | _ => false

def printed : List Cfg := [counted "71001c1f", steps8 "11002129"].filterMap fun l => (chain [l]).head?.map (·.2.cfg)

open Lean Elab Term in
def reads (text : String) : TermElabM Expr := do
  let .ok s := Parser.runParserCategory (← getEnv) `term text | throwError "no term"
  let e ← withoutErrToSorry <| elabTermEnsuringType s (some (mkConst ``Cfg))
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

open Lean Elab Term in
elab "read_back% " k:num : term => do
  let some c := printed[k.getNat]? | throwError "no certificate"
  reads (Main.cfgSrc c)

#guard printed.map (fun c => (c.cells.isEmpty, c.room.isEmpty)) == [(false, false), (true, true)]
#guard [read_back% 0, read_back% 1] == printed

open Lean Elab Term in
run_elab do
  let some c := printed[1]? | throwError "no certificate"
  let text := (Main.cfgSrc c).replace s!", {c.cut}, [], []⟩" s!", {c.cut}⟩"
  if text == Main.cfgSrc c then throwError "the last two fields are not at the end"
  if ← (do discard (reads text); return true) <|> pure false then throwError "a certificate without its last two fields is read"

section rows

open A64Safe.OutRow

def says (line text : String) : Bool := ((rowText line).splitOn text).length == 2

def under : String := "fn under w 2 p4@1 w 0 51000421 b8615800 d65f03c0"

def pair (rest : String) : String := s!"fn pair w 0 0 %page:0:0 %addlo:0:0:0 b9400001 b9400400 d65f03c0 $4 #0:0:0{rest}"

def walk (rest : String) : String :=
  s!"fn walk w 0 0 %page:0:0 %addlo:0:0:0 %page:1:1 %addlo:1:1:1 52800002 b8404403 0b030042 eb01001f 54ffffa1 2a0203e0 d65f03c0 $8 $4 #0:0:0 #1:1:0{rest}"

#guard says "fn uaf w 2 p4@1 w 1 !free a9be7bfd a9014ff4 910003fd 2a0103f4 aa0003f3 @0 34000074 b9400260 14000002 2a1f03e0 a9414ff4 a8c27bfd d65f03c0"
  "contract\tunknown\t\tfree is given a pointer that is not known to come from malloc"

#guard says under "+0x4\toutside\tinput" && says under "at a0 + 17179869180 with a0 -> 0 bytes, a1 = 0"
#guard says (pair "") "outside\tinput" && says (pair "") "at g0 + 4 with g0 -> 4 bytes"
#guard says (pair " ^0:3:0:4:0") "at g0 + 4 with g0 -> 4 bytes"
#guard says (pair " ^0:3:0:8:0") "outside\topen" && says (pair " ^0:3:0:8:0") "g0 is a whole section of 8 bytes"
#guard says (pair " ^0:3:4:8:1") "at g0 + 4 with g0 -> 4 bytes" && says (pair " ^0:3:4:8:1") "no symbol gives the size of g0, 4 bytes are taken"
#guard says (walk "") "outside\tinput" && !says (walk " ^0:3:0:12:0 ^1:3:8:12:0") "outside\tinput"

end rows

end A64Safe.Test

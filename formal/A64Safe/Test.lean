import A64Safe
import A64Safe.Main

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
  (Hunt.hunt noCalls u (progsOf u) [] [] 0 300).hits.map fun h => (numOf h.code, 4 * pcOf h.code, h.used)

def cfg (u : Fn) : Cfg := (Find.find u (progsOf u) []).cfg

def take (u : Fn) (c : Cfg) : Bool := certified u (progsOf u) c

def safe (u : Fn) : Bool := take u (cfg u) && (cfg u).term && noted (cfg u).sk

def left (u : Fn) : List (Nat × Nat) := (cfg u).sk.map fun c => (numOf c, 4 * pcOf c)

def bend (f : Inv → Inv) (c : Cfg) : Cfg := { c with invs := c.invs.map f }

#guard [mod.unit, gcd.unit, guard2.unit].all safe
#guard [write_last.unit, sdiv.unit, unwritten.unit, cross.unit].all fun u => take u (cfg u)
#guard [write_last.unit, unwritten.unit].all fun u => !safe u

#guard (scaled [0x3ff8000000000000#64, 0xc000000000000000#64]).any fun u => safe u && hits u == []
#guard (scaled [0x3ff8000000000000#64]).isNone

#guard left write_last.unit == [(Why.near.num, 0x14), (Why.wild.num, 0x14), (Why.near.num, 0x18)]
#guard left sdiv.unit == [(Why.minus.num, 0x4)]
#guard left unwritten.unit == [(Why.raw.num, 0x10)]
#guard left cross.unit == [(Why.near.num, 0x3c), (Why.cross.num, 0x3c), (Why.near.num, 0x44), (Why.cross.num, 0x44), (Why.wild.num, 0x44), (Why.near.num, 0x48), (Why.near.num, 0x4c)]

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

#guard isStop .wild 5 (iterQ (rw := .w) (fun c => hidden c) (quests write_last.unit (progsOf write_last.unit)) noCalls 1 0 [.w 8#32, .w 0#32] noMem)
#guard !isStop .wild 5 (iterQ (rw := .w) (fun c => hidden c) (quests write_last.unit (progsOf write_last.unit)) noCalls 1 0 [.w 7#32, .w 0#32] noMem)
#guard isStop .minus 1 (iterQ (rw := .w) (fun _ => false) (quests sdiv.unit (progsOf sdiv.unit)) noCalls 1 0 [.w 0x80000000#32, .w 0xffffffff#32] noMem)
#guard !isStop .minus 1 (iterQ (rw := .w) (fun _ => false) (quests sdiv.unit (progsOf sdiv.unit)) noCalls 1 0 [.w 0x80000001#32, .w 0xffffffff#32] noMem)

#guard left field == [(Why.near.num, 0x2c)]
#guard left (filled 8) == [] && safe (filled 8)
#guard left (filled 9) == [(Why.near.num, 0x18)]
#guard [field, filled 9].all fun u => take u (cfg u) && !take u { cfg u with sk := [] }
#guard isStop .near 11 (iterQ (rw := .w) (fun _ => false) (quests field (progsOf field)) noCalls 1 0 [.w 9#32, .w 4#32] noMem)
#guard !isStop .near 11 (iterQ (rw := .w) (fun _ => false) (quests field (progsOf field)) noCalls 1 0 [.w 9#32, .w 0#32] noMem)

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

end A64Safe.Test

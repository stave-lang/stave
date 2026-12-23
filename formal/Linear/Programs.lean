import Checked.Examples
import Linear.Body

open Checked Model

namespace Linear

open Checked.Examples (tys)

def progOf (params valTy : List Nat) (consts : List Const) (bs : List Block) : Prog :=
  let fn : Fn := { params, ret := none, valTy, consts, body := some bs, known := .none }
  ⟨{ fns := [fn], types := tys, cell := some 9 }, fn, bs⟩

def val (v : Nat) : Node := ⟨ND_VAL, v, 0⟩
def len (v : Nat) : Node := ⟨ND_LEN, v, 0⟩

def sumBody : List Block := [
  ⟨[0, 1, 2, 3, 4], [⟨.sliceLen, [.val 0], some 5, none⟩, ⟨.lt, [.val 3, .val 1], some 6, none⟩], .cbr (.val 6) 1 [] 3 []⟩,
  ⟨[], [⟨.lt, [.val 4, .val 2], some 7, none⟩], .cbr (.val 7) 2 [] 3 []⟩,
  ⟨[], [⟨.add, [.val 3, .val 4], some 8, none⟩, ⟨.checkBounds, [.val 8, .val 5], none, none⟩], .ret none⟩,
  ⟨[], [], .ret none⟩]

def sumProg : Prog := progOf [3, 0, 0, 0, 0] [3, 0, 0, 0, 0, 0, 1, 1, 0] [] sumBody

def sumPre (slack : Int) : List Row := [⟨[(1, val 1), (1, val 2), (-1, len 0)], slack⟩]

def pointBody : List Block := [
  ⟨[0, 1, 2, 3], [⟨.sliceLen, [.val 0], some 4, none⟩, ⟨.lt, [.val 2, .val 1], some 5, none⟩], .cbr (.val 5) 1 [] 3 []⟩,
  ⟨[], [⟨.lt, [.val 3, .const 0], some 6, none⟩], .cbr (.val 6) 2 [] 3 []⟩,
  ⟨[], [⟨.other MUL, [.val 2, .const 0], some 7, none⟩, ⟨.add, [.val 7, .val 3], some 8, none⟩,
    ⟨.checkBounds, [.val 8, .val 4], none, none⟩], .ret none⟩,
  ⟨[], [], .ret none⟩]

def pointProg : Prog := progOf [3, 0, 0, 0] [3, 0, 0, 0, 0, 1, 1, 0, 0] [.int ⟨0, 3⟩] pointBody

def compactBody : List Block := [
  ⟨[0, 1], [⟨.sliceLen, [.val 0], some 2, none⟩], .br 1 [.const 0, .const 0]⟩,
  ⟨[3, 4], [⟨.lt, [.val 3, .val 2], some 5, none⟩], .cbr (.val 5) 2 [] 5 []⟩,
  ⟨[], [⟨.checkBounds, [.val 3, .val 2], none, none⟩, ⟨.lt, [.val 4, .val 1], some 6, none⟩],
    .cbr (.val 6) 3 [] 4 [.val 4]⟩,
  ⟨[], [⟨.checkBounds, [.val 4, .val 2], none, none⟩, ⟨.add, [.val 4, .const 1], some 7, none⟩], .br 4 [.val 7]⟩,
  ⟨[8], [⟨.add, [.val 3, .const 1], some 9, none⟩], .br 1 [.val 9, .val 8]⟩,
  ⟨[], [], .ret none⟩]

def compactProg : Prog := progOf [3, 0] [3, 0, 0, 0, 0, 1, 1, 0, 0, 0] [.int ⟨0, 0⟩, .int ⟨0, 1⟩] compactBody

def edge (src target : Nat) (proofs : List (List Use)) (products : List Nat := []) : EdgeCert :=
  { src, target, proofs, products }

def sumCarried : Row := ⟨[(1, val 1), (1, val 2), (-1, val 5)], 0⟩

def sumCert : Cert where
  blocks := [
    { inv := sumPre 0 },
    { inv := [sumCarried, ⟨[(1, val 3), (-1, val 1)], -1⟩] },
    { inv := [sumCarried, ⟨[(1, val 3), (-1, val 1)], -1⟩, ⟨[(1, val 4), (-1, val 2)], -1⟩] },
    {}]
  edges := [
    edge 0 1 [[⟨1, 0⟩, ⟨1, 2⟩], [⟨1, 5⟩]],
    edge 0 3 [],
    edge 1 2 [[⟨1, 0⟩], [⟨1, 1⟩], [⟨1, 4⟩]],
    edge 1 3 []]
  checks := [{ inst := 4, below := [⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨1, 3⟩] }]

theorem sum_accepted : ∃ c, (accept sumProg c).val = true ∧ c.pre = sumPre 0 ∧ c.checks.map (·.inst) = [4] :=
  ⟨sumCert, by decide, rfl, rfl⟩

def pointCarried : Row := ⟨[(3, val 1), (-1, val 4)], 0⟩

def pointCert : Cert where
  blocks := [
    { inv := [⟨[(3, val 1), (-1, len 0)], 0⟩] },
    { inv := [pointCarried, ⟨[(1, val 2), (-1, val 1)], -1⟩] },
    { inv := [pointCarried, ⟨[(1, val 2), (-1, val 1)], -1⟩, ⟨[(1, val 3)], 2⟩] },
    {}]
  edges := [
    edge 0 1 [[⟨1, 0⟩, ⟨1, 2⟩], [⟨1, 5⟩]],
    edge 0 3 [],
    edge 1 2 [[⟨1, 0⟩], [⟨1, 1⟩], [⟨1, 4⟩]],
    edge 1 3 []]
  checks := [{ inst := 5, below := [⟨1, 0⟩, ⟨3, 1⟩, ⟨1, 2⟩, ⟨1, 3⟩, ⟨1, 5⟩] }]

theorem point_accepted : ∃ c, (accept pointProg c).val = true ∧ c.pre = [⟨[(3, val 1), (-1, len 0)], 0⟩] ∧
    c.checks.map (·.inst) = [5] :=
  ⟨pointCert, by decide, rfl, rfl⟩

def kept : Row := ⟨[(1, val 4), (-1, val 3)], 0⟩
def inside : Row := ⟨[(1, val 3), (-1, val 2)], -1⟩

def compactCert : Cert where
  blocks := [
    {},
    { inv := [kept] },
    { inv := [kept, inside] },
    { inv := [kept, inside] },
    { inv := [⟨[(1, val 8), (-1, val 3)], 1⟩] },
    {}]
  edges := [
    edge 0 1 [[]],
    edge 1 2 [[⟨1, 0⟩], [⟨1, 3⟩]],
    edge 1 5 [],
    edge 2 3 [[⟨1, 0⟩], [⟨1, 1⟩]],
    edge 2 4 [[⟨1, 0⟩]],
    edge 3 4 [[⟨1, 0⟩, ⟨1, 4⟩]],
    edge 4 1 [[⟨1, 0⟩, ⟨1, 2⟩]]]
  checks := [{ inst := 2, below := [⟨1, 1⟩] }, { inst := 4, below := [⟨1, 0⟩, ⟨1, 1⟩] }]

theorem compact_accepted : ∃ c, (accept compactProg c).val = true ∧ c.pre = [] ∧
    c.checks.map (·.inst) = [2, 4] :=
  ⟨compactCert, by decide, rfl, rfl⟩

def compactFitCert : Cert := { compactCert with
  blocks := [
    {},
    { inv := [kept] },
    { inv := [kept, inside] },
    { inv := [kept, inside], typed := [val 2, val 4] },
    { inv := [⟨[(1, val 8), (-1, val 3)], 1⟩, inside], typed := [val 2, val 3] },
    {}]
  edges := [
    edge 0 1 [[]],
    edge 1 2 [[⟨1, 0⟩], [⟨1, 3⟩]],
    edge 1 5 [],
    edge 2 3 [[⟨1, 0⟩], [⟨1, 1⟩]],
    edge 2 4 [[⟨1, 0⟩], [⟨1, 1⟩]],
    edge 3 4 [[⟨1, 0⟩, ⟨1, 8⟩], [⟨1, 1⟩]],
    edge 4 1 [[⟨1, 0⟩, ⟨1, 7⟩]]]
  fits := [
    { inst := 5, below := [⟨1, 4⟩], above := [⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 3⟩] },
    { inst := 6, below := [⟨1, 4⟩], above := [⟨1, 1⟩, ⟨1, 3⟩] }] }

theorem compact_never_traps : (accept compactProg compactFitCert).val = true ∧ compactFitCert.pre = [] ∧
    compactFitCert.checks.map (·.inst) = [2, 4] ∧ compactFitCert.fits.map (·.inst) = [5, 6] := by decide

def searchBody : List Block := [
  ⟨[0, 1], [⟨.sliceLen, [.val 0], some 2, none⟩], .br 1 [.const 0, .val 2]⟩,
  ⟨[3, 4], [⟨.lt, [.val 3, .val 4], some 5, none⟩], .cbr (.val 5) 2 [] 3 [.val 3]⟩,
  ⟨[], [⟨.sub, [.val 4, .val 3], some 6, none⟩, ⟨.shr, [.val 6, .const 1], some 7, none⟩,
    ⟨.add, [.val 3, .val 7], some 8, none⟩, ⟨.sliceLen, [.val 0], some 9, none⟩,
    ⟨.checkBounds, [.val 8, .val 9], none, none⟩, ⟨.other 0, [.val 0, .val 8], some 10, none⟩,
    ⟨.load, [.val 10], some 11, none⟩, ⟨.lt, [.val 11, .val 1], some 12, none⟩], .cbr (.val 12) 4 [] 5 []⟩,
  ⟨[13], [], .ret (some (.val 13))⟩,
  ⟨[], [⟨.add, [.val 8, .const 1], some 14, none⟩], .br 6 [.val 14, .val 4]⟩,
  ⟨[], [], .br 6 [.val 3, .val 8]⟩,
  ⟨[15, 16], [], .br 1 [.val 15, .val 16]⟩]

def searchProg : Prog :=
  progOf [3, 0] [3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 7, 0, 1, 0, 0, 0, 0] [.int ⟨0, 0⟩, .int ⟨0, 1⟩] searchBody

def within (v : Nat) : Row := ⟨[(1, val v), (-1, len 0)], 0⟩

def searchCert : Cert where
  blocks := [
    {},
    { inv := [within 4] },
    { inv := [within 4, ⟨[(1, val 3), (-1, val 4)], -1⟩], typed := [val 3, val 4] },
    {},
    { inv := [within 4, ⟨[(1, val 8), (-1, val 9)], -1⟩], typed := [val 9, val 8] },
    { inv := [within 8] },
    { inv := [within 16] }]
  edges := [
    edge 0 1 [[⟨1, 0⟩]],
    edge 1 2 [[⟨1, 0⟩], [⟨1, 3⟩]],
    edge 1 3 [],
    edge 2 4 [[⟨1, 0⟩], [⟨1, 14⟩]],
    edge 2 5 [[⟨1, 14⟩, ⟨1, 12⟩]],
    edge 4 6 [[⟨1, 0⟩]],
    edge 5 6 [[⟨1, 0⟩]],
    edge 6 1 [[⟨1, 0⟩]]]
  checks := [{ inst := 6, below := [⟨2, 10⟩, ⟨1, 8⟩, ⟨1, 6⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨2, 13⟩] }]
  fits := [
    { inst := 2, below := [⟨1, 1⟩], above := [⟨1, 5⟩, ⟨1, 2⟩] },
    { inst := 4, below := [⟨1, 9⟩, ⟨1, 7⟩, ⟨1, 1⟩, ⟨2, 2⟩], above := [⟨1, 8⟩, ⟨1, 6⟩, ⟨1, 1⟩, ⟨2, 5⟩] },
    { inst := 10, below := [⟨1, 4⟩], above := [⟨1, 1⟩, ⟨1, 3⟩] }]

theorem search_accepted : (accept searchProg searchCert).val = true ∧ searchCert.pre = [] ∧
    searchCert.checks.map (·.inst) = [6] ∧ searchCert.fits.map (·.inst) = [2, 4, 10] := by decide

def filterBody : List Block := [
  ⟨[0, 1], [], .br 1 [.const 0, .const 0]⟩,
  ⟨[2, 3], [⟨.sliceLen, [.val 0], some 4, none⟩, ⟨.lt, [.val 2, .val 4], some 5, none⟩], .cbr (.val 5) 2 [] 3 [.val 3]⟩,
  ⟨[], [⟨.sliceLen, [.val 0], some 6, none⟩, ⟨.other 0, [.val 0, .val 2], some 7, none⟩, ⟨.load, [.val 7], some 8, none⟩,
    ⟨.lt, [.val 3, .val 1], some 9, none⟩], .cbr (.val 9) 4 [] 5 [.val 3]⟩,
  ⟨[10], [], .ret (some (.val 10))⟩,
  ⟨[], [⟨.sliceLen, [.val 0], some 11, none⟩, ⟨.checkBounds, [.val 3, .val 11], none, none⟩,
    ⟨.other 0, [.val 0, .val 3], some 12, none⟩, ⟨.other 1, [.val 12, .val 8], none, none⟩,
    ⟨.add, [.val 3, .const 1], some 13, none⟩], .br 5 [.val 13]⟩,
  ⟨[14], [⟨.add, [.val 2, .const 1], some 15, none⟩], .br 1 [.val 15, .val 14]⟩]

def filterProg : Prog :=
  progOf [3, 0] [3, 0, 0, 0, 0, 1, 0, 7, 0, 1, 0, 0, 7, 0, 0, 0] [.int ⟨0, 0⟩, .int ⟨0, 1⟩] filterBody

def behind : Row := ⟨[(1, val 3), (-1, val 2)], 0⟩
def reading : Row := ⟨[(1, val 2), (-1, len 0)], -1⟩
def counting : Row := ⟨[(1, val 2), (-1, val 4)], -1⟩

def filterCert : Cert where
  blocks := [
    {},
    { inv := [behind] },
    { inv := [behind, reading, counting] },
    {},
    { inv := [behind, reading, counting], typed := [val 4, val 3] },
    { inv := [⟨[(1, val 14), (-1, val 2)], 1⟩, counting], typed := [val 4, val 2] }]
  edges := [
    edge 0 1 [[]],
    edge 1 2 [[⟨1, 0⟩], [⟨1, 5⟩, ⟨1, 1⟩], [⟨1, 5⟩]],
    edge 1 3 [],
    edge 2 4 [[⟨1, 0⟩], [⟨1, 1⟩], [⟨1, 2⟩]],
    edge 2 5 [[⟨1, 0⟩], [⟨1, 2⟩]],
    edge 4 5 [[⟨1, 15⟩, ⟨1, 0⟩], [⟨1, 2⟩]],
    edge 5 1 [[⟨1, 0⟩, ⟨1, 7⟩]]]
  checks := [{ inst := 7, below := [⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 8⟩] }]
  fits := [
    { inst := 10, below := [⟨1, 5⟩], above := [⟨1, 0⟩, ⟨1, 2⟩, ⟨1, 4⟩] },
    { inst := 11, below := [⟨1, 4⟩], above := [⟨1, 1⟩, ⟨1, 3⟩] }]

theorem filter_accepted : (accept filterProg filterCert).val = true ∧ filterCert.pre = [] ∧
    filterCert.checks.map (·.inst) = [7] ∧ filterCert.fits.map (·.inst) = [10, 11] := by decide

def windowBody : List Block := [
  ⟨[0, 1, 2], [⟨.sliceLen, [.val 0], some 3, none⟩, ⟨.gt, [.val 2, .val 3], some 4, none⟩], .cbr (.val 4) 3 [] 1 []⟩,
  ⟨[], [⟨.gt, [.val 1, .val 2], some 5, none⟩], .cbr (.val 5) 3 [] 2 []⟩,
  ⟨[], [], .ret none⟩,
  ⟨[], [], .unreachable⟩]

def windowProg : Prog := progOf [3, 0, 0] [3, 0, 0, 0, 1, 1] [] windowBody

def ordered : Row := ⟨[(1, val 1), (-1, val 2)], 0⟩

def windowCert : Cert where
  blocks := [{ inv := [ordered, ⟨[(1, val 2), (-1, len 0)], 0⟩] }, { inv := [ordered] }, {}, {}]
  edges := [edge 0 3 [], edge 0 1 [[⟨1, 0⟩]], edge 1 3 [], edge 1 2 []]
  never := [(0, [[⟨1, 1⟩, ⟨1, 3⟩]]), (1, [[⟨1, 0⟩]])]

theorem window_accepted : (accept windowProg windowCert).val = true ∧ windowCert.never.map (·.1) = [0, 1] := by decide

def gridBody : List Block := [
  ⟨[0, 1, 2, 3, 4], [⟨.sliceLen, [.val 0], some 5, none⟩, ⟨.other MUL, [.val 1, .val 2], some 6, none⟩,
    ⟨.eq, [.val 5, .val 6], some 7, none⟩], .cbr (.val 7) 1 [] 4 []⟩,
  ⟨[], [⟨.lt, [.val 3, .val 2], some 8, none⟩], .cbr (.val 8) 2 [] 4 []⟩,
  ⟨[], [⟨.lt, [.val 4, .val 1], some 9, none⟩], .cbr (.val 9) 3 [] 4 []⟩,
  ⟨[], [⟨.other MUL, [.val 3, .val 1], some 10, none⟩, ⟨.add, [.val 10, .val 4], some 11, none⟩,
    ⟨.checkBounds, [.val 11, .val 5], none, none⟩], .ret none⟩,
  ⟨[], [], .ret none⟩]

def gridProg : Prog := progOf [3, 0, 0, 0, 0] [3, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0] [] gridBody

def areaInside : Row := ⟨[(1, val 6), (-1, val 5)], 0⟩
def area : Product := ⟨6, 1, 2⟩

def gridCert : Cert where
  blocks := [
    {},
    { inv := [areaInside], products := [area] },
    { inv := [areaInside, ⟨[(1, val 3), (-1, val 2)], -1⟩], products := [area] },
    { inv := [areaInside, ⟨[(1, val 3), (-1, val 2)], -1⟩, ⟨[(1, val 4), (-1, val 1)], -1⟩], products := [area] },
    {}]
  edges := [
    edge 0 1 [[⟨1, 7⟩]] [1],
    edge 0 4 [],
    edge 1 2 [[⟨1, 0⟩], [⟨1, 3⟩]] [0],
    edge 1 4 [],
    edge 2 3 [[⟨1, 0⟩], [⟨1, 1⟩], [⟨1, 4⟩]] [0],
    edge 2 4 []]
  checks := [{
    inst := 7
    steps := [{ small := 1, large := 0, gap := 1, uses := [⟨1, 1⟩] }]
    below := [⟨1, 5⟩, ⟨1, 2⟩, ⟨1, 7⟩, ⟨1, 0⟩] }]

theorem grid_accepted : (accept gridProg gridCert).val = true ∧ gridCert.checks.map (·.inst) = [7] := by decide

def clampBody : List Block := [
  ⟨[0, 1], [⟨.sliceLen, [.val 0], some 2, none⟩, ⟨.lt, [.val 1, .val 2], some 3, none⟩], .cbr (.val 3) 1 [] 2 []⟩,
  ⟨[], [], .ret (some (.val 1))⟩,
  ⟨[], [], .ret (some (.val 2))⟩]

def clampProg : Prog := progOf [3, 0] [3, 0, 0, 1] [] clampBody

def clampCert : Cert where
  blocks := [{}, { inv := [⟨[(1, val 1), (-1, len 0)], 0⟩] }, { inv := [⟨[(1, val 2), (-1, len 0)], 0⟩, ⟨[(1, val 2), (-1, val 1)], 0⟩] }]
  edges := [edge 0 1 [[⟨1, 4⟩, ⟨1, 0⟩]], edge 0 2 [[⟨1, 0⟩], [⟨1, 4⟩]]]
  post := [⟨[(1, val RESULT), (-1, len 0)], 0⟩, ⟨[(1, val RESULT), (-1, val 1)], 0⟩]
  rets := [edge 1 0 [[⟨1, 0⟩], []], edge 2 0 [[⟨1, 0⟩], [⟨1, 1⟩]]]

theorem clamp_accepted : (accept clampProg clampCert).val = true ∧ clampCert.pre = [] ∧ clampCert.post.length = 2 := by decide

end Linear

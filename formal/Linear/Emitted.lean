import Linear.Programs
import Linear.Post
import Linear.Strip

open Checked Model

namespace Linear

def PANIC_BOUNDS : Nat := 153
def STORE : Nat := 198

def packBody : List Block := [
  ⟨[0, 1], [⟨.sliceLen, [.val 0], some 2, none⟩], .br 1 [.const 0, .const 0]⟩,
  ⟨[3, 4], [⟨.lt, [.val 3, .val 2], some 5, none⟩], .cbr (.val 5) 2 [] 3 [.val 4]⟩,
  ⟨[], [⟨.sliceLen, [.val 0], some 6, none⟩, ⟨.checkBounds, [.val 3, .val 6], none, none⟩,
    ⟨.other ADDR_ELEM, [.val 0, .val 3], some 7, none⟩, ⟨.load, [.val 7], some 8, none⟩,
    ⟨.lt, [.val 8, .val 1], some 9, none⟩], .cbr (.val 9) 4 [] 5 [.val 4]⟩,
  ⟨[10], [], .ret (some (.val 10))⟩,
  ⟨[], [⟨.sliceLen, [.val 0], some 11, none⟩, ⟨.checkBounds, [.val 4, .val 11], none, none⟩,
    ⟨.other ADDR_ELEM, [.val 0, .val 4], some 12, none⟩, ⟨.other STORE, [.val 12, .val 8], none, none⟩,
    ⟨.add, [.val 4, .const 1], some 13, none⟩], .br 5 [.val 13]⟩,
  ⟨[14], [⟨.other ADD_WRAP, [.val 3, .const 1], some 15, none⟩], .br 1 [.val 15, .val 14]⟩]

def packProg : Prog :=
  progOf [3, 0] [3, 0, 0, 0, 0, 1, 0, 7, 0, 1, 0, 0, 7, 0, 0, 0] [.int ⟨0, 0⟩, .int ⟨0, 1⟩] packBody

def packCert : Cert where
  blocks := [
    { typed := [val 2] },
    { up := some 0, inv := [kept], typed := [val 3, val 4] },
    { up := some 1, inv := [inside] },
    { up := some 1 },
    { up := some 2 },
    { up := some 2, inv := [⟨[(1, val 14), (-1, val 3)], 1⟩], proved := [{ place := 0, proofs := [[⟨1, 5⟩], [⟨1, 11⟩, ⟨1, 1⟩]] }] }]
  edges := [
    edge 0 1 [[]],
    edge 1 2 [[⟨1, 11⟩]],
    edge 1 3 [],
    edge 2 4 [],
    edge 2 5 [[⟨1, 4⟩]],
    edge 4 5 [[⟨1, 30⟩, ⟨1, 4⟩]],
    edge 5 1 [[⟨1, 22⟩, ⟨1, 24⟩]]]
  checks := [{ inst := 3, below := [⟨1, 11⟩, ⟨1, 2⟩, ⟨1, 13⟩] }, { inst := 8, below := [⟨1, 4⟩, ⟨1, 11⟩, ⟨1, 2⟩, ⟨1, 23⟩] }]
  fits := [{ inst := 11, below := [⟨1, 7⟩], above := [⟨1, 4⟩, ⟨1, 11⟩, ⟨1, 1⟩] }]

theorem pack_accepted : (acceptFull packProg packCert).val = true ∧ packCert.pre = [] ∧
    packCert.checks.map (·.inst) = [3, 8] ∧ packCert.fits.map (·.inst) = [11] := by decide

theorem pack_refused_without_words : (accept packProg packCert).val = false := by decide

def tested (bs : List Block) : List (Nat × Nat) :=
  (flat bs).filterMap (fun s =>
    if s.2.2.op = .checkBounds ∨ s.2.2.op = .add ∨ s.2.2.op = .sub ∨ s.2.2.op = .other MUL ∨ s.2.2.op = .rem ∨ s.2.2.op = .shr
      ∨ s.2.2.op = .other DIV
    then some (s.1, s.2.1) else none)

theorem pack_stripped : tested packProg.bs = [(2, 1), (4, 1), (4, 4)] ∧ tested (packCert.strip packProg).bs = [] := by decide

def findBody : List Block := [
  ⟨[0, 1], [⟨.sliceLen, [.val 0], some 2, none⟩], .br 1 [.const 0, .val 2]⟩,
  ⟨[3, 4], [⟨.lt, [.val 3, .val 4], some 5, none⟩], .cbr (.val 5) 2 [] 3 [.val 3]⟩,
  ⟨[], [⟨.sub, [.val 4, .val 3], some 6, none⟩, ⟨.other DIV, [.val 6, .const 2], some 7, none⟩,
    ⟨.add, [.val 3, .val 7], some 8, none⟩, ⟨.sliceLen, [.val 0], some 9, none⟩,
    ⟨.checkBounds, [.val 8, .val 9], none, none⟩, ⟨.other ADDR_ELEM, [.val 0, .val 8], some 10, none⟩,
    ⟨.load, [.val 10], some 11, none⟩, ⟨.lt, [.val 11, .val 1], some 12, none⟩], .cbr (.val 12) 4 [] 5 []⟩,
  ⟨[13], [], .ret (some (.val 13))⟩,
  ⟨[], [⟨.add, [.val 8, .const 1], some 14, none⟩], .br 6 [.val 14, .val 4]⟩,
  ⟨[], [], .br 6 [.val 3, .val 8]⟩,
  ⟨[15, 16], [], .br 1 [.val 15, .val 16]⟩]

def findProg : Prog :=
  progOf [3, 0] [3, 0, 0, 0, 0, 1, 0, 0, 0, 0, 7, 0, 1, 0, 0, 0, 0] [.int ⟨0, 0⟩, .int ⟨0, 1⟩, .int ⟨0, 2⟩] findBody

def findCert : Cert where
  blocks := [
    {},
    { up := some 0, inv := [within 4], typed := [val 3, val 4] },
    { up := some 1, inv := [⟨[(1, val 3), (-1, val 4)], -1⟩] },
    { up := some 1 },
    { up := some 2, typed := [val 8, val 9] },
    { up := some 2 },
    { up := some 2, inv := [within 16] }]
  edges := [
    edge 0 1 [[⟨1, 0⟩]],
    edge 1 2 [[⟨1, 9⟩]],
    edge 1 3 [],
    edge 2 4 [],
    edge 2 5 [],
    edge 4 6 [[⟨1, 2⟩]],
    edge 5 6 [[⟨1, 18⟩, ⟨1, 16⟩]],
    edge 6 1 [[⟨1, 26⟩]]]
  checks := [{ inst := 6, below := [⟨2, 14⟩, ⟨1, 12⟩, ⟨1, 10⟩, ⟨1, 9⟩, ⟨2, 2⟩, ⟨2, 17⟩] }]
  fits := [
    { inst := 2, below := [⟨1, 9⟩], above := [⟨1, 6⟩, ⟨1, 3⟩] },
    { inst := 4, below := [⟨2, 3⟩, ⟨1, 13⟩, ⟨1, 11⟩, ⟨1, 9⟩], above := [⟨1, 12⟩, ⟨1, 10⟩, ⟨1, 9⟩, ⟨2, 6⟩] },
    { inst := 10, below := [⟨1, 26⟩], above := [⟨1, 18⟩, ⟨1, 29⟩] }]

theorem find_accepted : (acceptFull findProg findCert).val = true ∧ findCert.pre = [] ∧
    findCert.checks.map (·.inst) = [6] ∧ findCert.fits.map (·.inst) = [2, 4, 10] := by decide

theorem find_stripped : tested findProg.bs = [(2, 0), (2, 1), (2, 2), (2, 4), (4, 0)] ∧
    tested (findCert.strip findProg).bs = [(2, 1)] := by decide

def partBody : List Block := [
  ⟨[0, 1, 2, 3], [⟨.le, [.val 1, .val 2], some 4, none⟩], .cbr (.val 4) 2 [] 1 []⟩,
  ⟨[], [⟨.call, [.func 26, .str 5], none, none⟩], .unreachable⟩,
  ⟨[], [⟨.sliceLen, [.val 0], some 5, none⟩, ⟨.le, [.val 2, .val 5], some 6, none⟩], .cbr (.val 6) 4 [] 3 []⟩,
  ⟨[], [⟨.call, [.func 26, .str 5], none, none⟩], .unreachable⟩,
  ⟨[], [⟨.sub, [.val 2, .val 1], some 7, none⟩, ⟨.lt, [.val 3, .val 7], some 8, none⟩], .cbr (.val 8) 6 [] 5 []⟩,
  ⟨[], [⟨.call, [.func 26, .str 5], none, none⟩], .unreachable⟩,
  ⟨[], [⟨.sliceLen, [.val 0], some 9, none⟩, ⟨.gt, [.val 2, .val 9], some 10, none⟩], .cbr (.val 10) 7 [] 8 []⟩,
  ⟨[], [⟨.other PANIC_BOUNDS, [], none, none⟩], .unreachable⟩,
  ⟨[], [⟨.gt, [.val 1, .val 2], some 11, none⟩], .cbr (.val 11) 9 [] 10 []⟩,
  ⟨[], [⟨.other PANIC_BOUNDS, [], none, none⟩], .unreachable⟩,
  ⟨[], [⟨.other SUB_WRAP, [.val 2, .val 1], some 12, none⟩, ⟨.other ADDR_ELEM, [.val 0, .val 1], some 13, none⟩,
    ⟨.sliceMake, [.val 13, .val 12], some 14, none⟩, ⟨.sliceLen, [.val 14], some 15, none⟩,
    ⟨.checkBounds, [.val 3, .val 15], none, none⟩, ⟨.other ADDR_ELEM, [.val 14, .val 3], some 16, none⟩,
    ⟨.load, [.val 16], some 17, none⟩], .ret (some (.val 17))⟩]

def partProg : Prog :=
  progOf [3, 0, 0, 0] [3, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 7, 3, 0, 7, 0] [] partBody

def partCert : Cert where
  blocks := [
    { typed := [val 1, val 2] },
    {},
    { up := some 0, inv := [ordered] },
    {},
    { up := some 2, inv := [⟨[(1, val 2), (-1, val 5)], 0⟩] },
    {},
    { up := some 4, inv := [⟨[(1, val 3), (-1, val 7)], -1⟩] },
    {},
    { up := some 6 },
    {},
    { up := some 8, proved := [{ place := 0, proofs := [[⟨1, 6⟩], [⟨1, 3⟩, ⟨1, 0⟩]] }] }]
  edges := [
    edge 0 2 [[⟨1, 6⟩]],
    edge 0 1 [],
    edge 2 4 [[⟨1, 11⟩]],
    edge 2 3 [],
    edge 4 6 [[⟨1, 16⟩]],
    edge 4 5 [],
    edge 6 7 [],
    edge 6 8 [],
    edge 8 9 [],
    edge 8 10 []]
  checks := [{ inst := 17, below := [⟨1, 16⟩, ⟨1, 12⟩, ⟨1, 24⟩, ⟨1, 28⟩, ⟨1, 30⟩] }]
  never := [(6, [[⟨1, 11⟩, ⟨1, 7⟩, ⟨1, 18⟩]]), (8, [[⟨1, 6⟩]])]
  fits := [{ inst := 5, below := [⟨1, 6⟩], above := [⟨1, 3⟩, ⟨1, 0⟩] }]

theorem part_accepted : (acceptFull partProg partCert).val = true ∧ partCert.pre = [] ∧
    partCert.checks.map (·.inst) = [17] ∧ partCert.never.map (·.1) = [6, 8] := by decide

theorem part_stripped : tested (partCert.strip partProg).bs = [] ∧
    ((partCert.strip partProg).bs.map (·.term))[6]? = some (.br 8 []) ∧
    ((partCert.strip partProg).bs.map (·.term))[8]? = some (.br 10 []) := by decide

def evensBody : List Block := [
  ⟨[0, 1], [⟨.sliceLen, [.val 0], some 2, none⟩, ⟨.le, [.val 1, .val 2], some 3, none⟩], .cbr (.val 3) 2 [] 1 []⟩,
  ⟨[], [⟨.call, [.func 26, .str 5], none, none⟩], .unreachable⟩,
  ⟨[], [⟨.other DIV, [.val 1, .const 2], some 4, none⟩], .br 3 [.const 0, .const 0]⟩,
  ⟨[5, 6], [⟨.lt, [.val 5, .val 4], some 7, none⟩], .cbr (.val 7) 4 [] 5 [.val 6]⟩,
  ⟨[], [⟨.other MUL, [.const 2, .val 5], some 8, none⟩, ⟨.add, [.val 8, .const 1], some 9, none⟩,
    ⟨.sliceLen, [.val 0], some 10, none⟩, ⟨.checkBounds, [.val 9, .val 10], none, none⟩,
    ⟨.other ADDR_ELEM, [.val 0, .val 9], some 11, none⟩, ⟨.load, [.val 11], some 12, none⟩,
    ⟨.add, [.val 6, .val 12], some 13, none⟩, ⟨.other ADD_WRAP, [.val 5, .const 1], some 14, none⟩], .br 3 [.val 14, .val 13]⟩,
  ⟨[15], [], .ret (some (.val 15))⟩]

def evensProg : Prog :=
  progOf [3, 0] [3, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 7, 0, 0, 0, 0] [.int ⟨0, 0⟩, .int ⟨0, 1⟩, .int ⟨0, 2⟩] evensBody

def evensCert : Cert where
  blocks := [
    { typed := [val 1] },
    {},
    { up := some 0, inv := [⟨[(1, val 1), (-1, val 2)], 0⟩] },
    { up := some 2, typed := [val 5] },
    { up := some 3, inv := [⟨[(1, val 5), (-1, val 4)], -1⟩] },
    { up := some 3 }]
  edges := [
    edge 0 2 [[⟨1, 6⟩]],
    edge 0 1 [],
    edge 2 3 [],
    edge 3 4 [[⟨1, 13⟩]],
    edge 3 5 [],
    edge 4 3 []]
  checks := [{ inst := 8, below := [⟨1, 16⟩, ⟨1, 14⟩, ⟨2, 13⟩, ⟨1, 7⟩, ⟨1, 6⟩, ⟨1, 2⟩, ⟨1, 19⟩] }]
  fits := [
    { inst := 5, below := [⟨2, 9⟩], above := [⟨2, 13⟩, ⟨1, 7⟩, ⟨1, 1⟩] },
    { inst := 6, below := [⟨1, 15⟩, ⟨2, 9⟩], above := [⟨1, 14⟩, ⟨2, 13⟩, ⟨1, 7⟩, ⟨1, 1⟩] }]

theorem evens_accepted : (acceptFull evensProg evensCert).val = true ∧ evensCert.pre = [] ∧
    evensCert.checks.map (·.inst) = [8] ∧ evensCert.fits.map (·.inst) = [5, 6] := by decide

theorem evens_stripped : tested evensProg.bs = [(2, 0), (4, 0), (4, 1), (4, 3), (4, 6)] ∧
    tested (evensCert.strip evensProg).bs = [(2, 0), (4, 6)] := by decide

def clauseBody : List Block := [
  ⟨[0, 1], [⟨.lt, [.val 1, .const 0], some 2, none⟩], .cbr (.val 2) 1 [] 3 []⟩,
  ⟨[], [⟨.add, [.val 1, .const 1], some 3, none⟩, ⟨.sliceLen, [.val 0], some 4, none⟩,
    ⟨.le, [.val 3, .val 4], some 5, none⟩], .cbr (.val 5) 2 [] 3 []⟩,
  ⟨[], [⟨.sliceLen, [.val 0], some 6, none⟩, ⟨.checkBounds, [.val 1, .val 6], none, none⟩,
    ⟨.other ADDR_ELEM, [.val 0, .val 1], some 7, none⟩, ⟨.load, [.val 7], some 8, none⟩], .ret (some (.val 8))⟩,
  ⟨[], [⟨.call, [.func 26, .str 5], none, none⟩], .unreachable⟩]

def clauseProg : Prog := progOf [3, 0] [3, 0, 1, 0, 0, 1, 0, 7, 0] [.int ⟨0, 100⟩, .int ⟨0, 1⟩] clauseBody

def clauseCert : Cert where
  blocks := [
    { inv := [⟨[(1, val 1)], 99⟩, ⟨[(1, val 1), (-1, len 0)], -1⟩], typed := [val 1] },
    { up := some 0 }, { up := some 1 }, {}]
  edges := [edge 0 1 [], edge 0 3 [], edge 1 2 [], edge 1 3 []]
  checks := [{ inst := 5, below := [⟨1, 1⟩, ⟨1, 13⟩] }]
  jumps := [(0, [[⟨1, 0⟩]]), (1, [[⟨1, 6⟩, ⟨1, 1⟩, ⟨1, 9⟩]])]
  fits := [{ inst := 1, below := [⟨1, 2⟩], above := [⟨1, 0⟩] }]

theorem clause_accepted : (accept clauseProg clauseCert).val = true := by decide

theorem clause_stripped : tested clauseProg.bs = [(1, 0), (2, 1)] ∧ tested (clauseCert.strip clauseProg).bs = [] ∧
    (clauseCert.strip clauseProg).bs.map (·.term) =
      [.br 1 [], .br 2 [], .ret (some (.val 8)), .unreachable] := by decide

theorem pack_keeps_runs (C : CallRel) {args : List Val} {σ₀ : Env} (h₀ : Init packProg args σ₀) (s : St) :
    LReach .full packProg C σ₀ s ↔ LReach .full (packCert.strip packProg) C σ₀ s :=
  strip_keeps_runs pack_accepted.1 (nothing_promised C) h₀ (by intro r hr; cases hr) s

def packBook : Nat → Option (Prog × Cert) := fun g => if g = 0 then some (packProg, packCert) else none

theorem pack_fnOk : FnOkAt .full packProg.M (pactsOf packBook) packCert.alwaysAll 0 packProg :=
  own_fnOk (S := promisesOf packBook) (by decide) rfl rfl (book_agreed _) rfl

end Linear

import A64Safe.NeedEnd
import A64Safe.OutPick

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace A64Safe.Need

open A64 A64Run A64Run.Plan A64Run.OutPlan A64Safe.OutRow

inductive Pv where
  | plain
  | buf (k : Nat)
  | cell (p off : Nat)
  | deep
  deriving DecidableEq, Repr, Inhabited

def Pv.isPtr : Pv → Bool
  | .plain => false
  | _ => true

def pvAdd (a b : Pv) : Pv :=
  match a, b with
  | .plain, p => p
  | p, .plain => p
  | .buf i, .buf _ => .deep
  | .buf i, _ => .buf i
  | _, .buf i => .buf i
  | _, _ => .deep

def pvE (p : Nat → Pv) : E → Pv
  | .lit _ => .plain
  | .var _ i => p i
  | .bin .add a b => pvAdd (pvE p a) (pvE p b)
  | .bin .sub a b =>
    match pvE p a, pvE p b with
    | .buf i, .buf _ => .plain
    | q, .plain => q
    | .buf i, _ => .buf i
    | _, _ => .plain
  | .bin .and a b =>
    match pvE p a, b, pvE p b, a with
    | .plain, _, .plain, _ => .plain
    | q, .lit m, _, _ => if m ≥ 2 ^ 63 then q else .plain
    | _, _, q, .lit m => if m ≥ 2 ^ 63 then q else .plain
    | _, _, _, _ => .plain
  | _ => .plain

def pvRhs (ρ : Env) (p : Nat → Pv) : Rhs → Pv
  | .val e => pvE p e
  | .sel c a b => if c.ev ρ then pvE p a else pvE p b

inductive PK where
  | arg (i : Nat)
  | glob (m : Nat)
  | kid (k : Nat)
  | num (p off : Nat) (mw : MemWidth)
  | zero (p : Nat) (mw : MemWidth)
  | ghost (j : Nat)
  deriving DecidableEq, Repr, Inhabited

structure Shape where
  args : List Arg
  globs : List Nat
  parts : Array Base
  nums : Array (Nat × Nat × MemWidth) := #[]
  zeros : Array (Nat × MemWidth) := #[]
  pairs : List (Nat × Nat) := []
  shifts : List Nat := []
  masks : List Nat := []
  marks : List Nat := []
  alpha : List Nat := []
  bytes : List (Nat × Nat) := []
  deriving Inhabited

def Shape.kids (s : Shape) : List (Nat × Nat × Nat) :=
  s.parts.toList.zipIdx.filterMap fun (b, k) => match b with | .at p off => some (k, p, off) | _ => none

def Shape.keys (s : Shape) : List PK :=
  (List.range s.args.length).map PK.arg ++ (List.range s.globs.length).map PK.glob ++ s.kids.map (fun (k, _, _) => .kid k) ++
    s.nums.toList.map (fun (p, o, w) => .num p o w) ++ s.zeros.toList.map fun (p, w) => .zero p w

def Shape.pid (s : Shape) (k : Nat) : Nat :=
  match s.parts[k]? with
  | some (.arg i) => i
  | some (.glob m) => s.args.length + m
  | _ => s.args.length + s.globs.length + (s.kids.findIdx? fun t => t.1 == k).getD 0

structure Smp where
  vals : Array Nat
  seed : UInt64
  deriving Inhabited

def Shape.valAt (s : Shape) (m : Smp) (k : PK) : Nat := m.vals[(s.keys.idxOf k)]?.getD 0

def Shape.baseOf (s : Shape) (m : Smp) (k : Nat) : BitVec 64 := BitVec.ofNat 64 (m.vals[s.pid k]?.getD 0)

structure Run1 where
  w : Std.HashMap UInt64 UInt8 := {}
  z : Mem
  seed : UInt64
  free : Bool := false
  known : Array (BitVec 64 × Nat × Nat × Nat) := #[]
  bases : Array (BitVec 64) := #[]
  slots : Array (BitVec 64 × Nat × Nat × Nat) := #[]
  tr : Array (Nat × Nat × Int × Nat × Bool) := #[]
  acc : Array (Nat × BitVec 64 × Nat × Bool) := #[]
  wild : Array (Nat × Pv) := #[]
  new : Array (Nat × Nat) := #[]
  gone : Array Nat := #[]
  put8 : Array (BitVec 64 × Pv) := #[]
  hits : Array (Nat × Nat) := #[]
  kills : Array (Nat × Nat) := #[]
  alpha : Array Nat := #[]

def Run1.byte (q : Run1) (a : UInt64) : UInt8 :=
  if q.alpha.isEmpty || q.seed % 5 == 0 || q.w.contains a then byteAt { z := q.z, seed := q.seed, w := q.w } a
  else
    let h := (mixH a (q.seed + 91)) >>> 11
    if h % 3 == 0 then byteAt { z := q.z, seed := q.seed, w := q.w } a else (q.alpha[((h >>> 3).toNat) % q.alpha.size]!).toUInt8

def Run1.read (q : Run1) (l : Pull) (a : BitVec 64) : BitVec 64 :=
  let n := l.mw.bytes
  let v := (List.range n).foldl (fun acc i => acc + (q.byte (UInt64.ofNat (a + BitVec.ofNat 64 i).toNat)).toNat * 2 ^ (8 * i)) 0
  if l.sg && v ≥ 2 ^ (8 * n - 1) then BitVec.ofNat 64 (2 ^ 64 + v - 2 ^ (8 * n)) else BitVec.ofNat 64 v

def Run1.put (q : Run1) (n : Nat) (a v : BitVec 64) : Run1 :=
  { q with w := (List.range n).foldl (fun w i => w.insert (UInt64.ofNat (a + BitVec.ofNat 64 i).toNat) (UInt64.ofNat ((v >>> (8 * i)).toNat % 256)).toUInt8) q.w }

def nearPart (q : Run1) (a : BitVec 64) : Option (Nat × Int) := Id.run do
  let mut best : Option (Nat × Int) := none
  for h : k in [0:q.bases.size] do
    let d := (a - q.bases[k]).toInt
    if q.bases[k].toNat != 0 && d.natAbs < 2 ^ 20 && (match best with | some (_, e) => d.natAbs < e.natAbs | none => true) then best := some (k, d)
  return best

def Run1.touch (q : Run1) (pc : Nat) (p : Pv) (a : BitVec 64) (n : Nat) (st : Bool) : Run1 :=
  let ord := min (q.acc.foldl (fun k e => if e.1 == pc then k + 1 else k) 0) 3
  let q := { q with acc := q.acc.push (pc, a, n, st) }
  let q := if st then
      { q with kills := q.kills ++ q.known.filterMap fun (s, k, _, id) =>
          if (List.range n).any fun i => (a + BitVec.ofNat 64 i - s).toNat < k then some (pc, id) else none }
    else { q with hits := q.hits ++ q.known.filterMap fun (s, k, _, id) => if s == a && k == n then some (4 * pc + ord, id) else none }
  match p with
  | .buf k => { q with tr := q.tr.push (pc, k, (a - q.bases[k]!).toInt, n, st) }
  | .cell p off => { q with new := if q.new.contains (p, off) then q.new else q.new.push (p, off), wild := q.wild.push (pc, .cell p off) }
  | _ => match nearPart q a with
    | some (k, d) => { q with tr := q.tr.push (pc, k, d, n, st) }
    | none => { q with wild := q.wild.push (pc, p) }

def Run1.srcOf (q : Run1) (p : Pv) (l : Pull) (a : BitVec 64) : Pv :=
  if l.mw != .x then .plain
  else match q.slots.find? fun (s, _, _, _) => s == a with
    | some (_, k, _, _) => .buf k
    | none => match q.put8.find? fun (s, _) => s == a with
    | some (_, v) => v
    | none =>
      let at_ (k : Nat) (d : Int) : Pv := if d ≥ 0 && d < 4096 then .cell k d.toNat else .deep
      match p with
      | .buf k => at_ k (a - q.bases[k]!).toInt
      | _ => match nearPart q a with
        | some (k, d) => at_ k d
        | none => .deep

def Run1.get (q : Run1) (l : Pull) (a : BitVec 64) : R (BitVec 64) := do
  if !q.free then return q.read l a
  match q.known.find? fun (s, n, _, _) => s == a && n == l.mw.bytes with
  | some (_, n, v, _) => return if l.sg && v ≥ 2 ^ (8 * n - 1) then BitVec.ofNat 64 (2 ^ 64 + v - 2 ^ (8 * n)) else BitVec.ofNat 64 v
  | none =>
    if !q.alpha.isEmpty && (← below 2) == 0 then
      let v ← pick q.alpha
      let d ← below 6
      return BitVec.ofNat 64 ((if d == 0 then v + 1 else if d == 1 then v - 1 else v) % 2 ^ (8 * l.mw.bytes))
    pulled true { z := q.z, seed := 0 } l a

def Run1.set (q : Run1) (n : Nat) (a v : BitVec 64) (pv : Pv) : Run1 :=
  let q := q.put n a v
  let hit (s : BitVec 64) (k : Nat) : Bool := (List.range n).any fun i => (a + BitVec.ofNat 64 i - s).toNat < k
  { q with
    gone := q.gone ++ (q.known.filterMap fun (s, k, _, id) => if hit s k then some id else none)
    known := q.known.filter fun (s, k, _, _) => !hit s k
    slots := q.slots.filter fun (s, _, _, _) => !hit s 8
    put8 := (if n == 8 && pv != .plain then #[(a, pv)] else #[]) ++ q.put8.filter fun (s, _) => !hit s 8 }

def stepMoves : List Move → Nat → Env → (Nat → Pv) → Run1 → R (Option (Nat × Env × (Nat → Pv) × Run1))
  | [], n, ρ, pe, q => return some (n, ρ, pe, q)
  | .bind w r :: t, n, ρ, pe, q =>
    let v := pvRhs ρ pe r
    stepMoves t (n + 1) (ρ.set n (Val.mk w (r.ev ρ w))) (fun i => if i == n then v else pe i) q
  | .load pc l a :: t, n, ρ, pe, q => do
    let ap := pvE pe a
    let a := a.ev ρ .x
    let v ← q.get l a
    let vp := q.srcOf ap l a
    stepMoves t (n + 1) (ρ.set n (Val.mk l.wd (of64 l.wd v))) (fun i => if i == n then vp else pe i) (q.touch pc ap a l.mw.bytes false)
  | .store pc mw a w v :: t, n, ρ, pe, q =>
    let ap := pvE pe a
    let a := a.ev ρ .x
    stepMoves t n ρ pe ((q.touch pc ap a mw.bytes true).set mw.bytes a (zx w (v.ev ρ w)) (pvE pe v))
  | .fop w g as :: t, n, ρ, pe, q =>
    stepMoves t (n + 1) (ρ.set n (Val.mk w (fopT w g (argVals ρ as)))) (fun i => if i == n then .plain else pe i) q
  | _ :: _, _, _, _, _ => return none

inductive Leave where
  | ret (r : BitVec 64) (p : Pv)
  | jump (h : Nat) (as : List Val) (ps : List Pv)
  | stuck
  deriving Inhabited

def stepBody (rw : Width) : Prog → Nat → Env → (Nat → Pv) → Run1 → R (Leave × Run1)
  | .ret e, _, ρ, pe, q => return (.ret (zx rw (e.ev ρ rw)) (pvE pe e), q)
  | .bind w r k, n, ρ, pe, q =>
    let v := pvRhs ρ pe r
    stepBody rw k (n + 1) (ρ.set n (Val.mk w (r.ev ρ w))) (fun i => if i == n then v else pe i) q
  | .ite c t f, n, ρ, pe, q => if c.ev ρ then stepBody rw t n ρ pe q else stepBody rw f n ρ pe q
  | .jump h as, _, ρ, pe, q => return (.jump h (argVals ρ as) (as.map fun (_, e) => pvE pe e), q)
  | .callT w g as k, n, ρ, pe, q => do
    let v ← if q.free then (do return BitVec.ofNat w.bits (← anyVal w.bits)) else pure (noCalls.t w g (argVals ρ as))
    stepBody rw k (n + 1) (ρ.set n (Val.mk w v)) (fun i => if i == n then .plain else pe i) q
  | .callP w g as k, n, ρ, pe, q => do
    if g < outBase then
      if q.free then stepBody rw k (n + 1) (ρ.set n (Val.mk w (BitVec.ofNat w.bits (← anyVal w.bits)))) (fun i => if i == n then .plain else pe i) q
      else return (.stuck, q)
    else
      match as with
      | [(_, a), (_, .lit pc)] =>
        let l := pullOf w (g - outBase)
        let ap := pvE pe a
        let a := a.ev ρ .x
        let v ← q.get l a
        let vp := q.srcOf ap l a
        stepBody rw k (n + 1) (ρ.set n (Val.mk w (of64 w v))) (fun i => if i == n then vp else pe i) (q.touch pc ap a l.mw.bytes false)
      | _ => return (.stuck, q)
  | .load w off k, n, ρ, pe, q => do
    let v ← match q.free, ldW q.z (off.ev ρ .x) w with
      | false, some v => pure (some v)
      | false, none => pure none
      | true, _ => pure (some (BitVec.ofNat w.bits (← anyVal w.bits)))
    match v with
    | some v => stepBody rw k (n + 1) (ρ.set n (Val.mk w v)) (fun i => if i == n then .deep else pe i) q
    | none => return (.stuck, q)
  | .store w size off v k, n, ρ, pe, q =>
    match q.free, stW size q.z (off.ev ρ .x) w (v.ev ρ w) with
    | false, some z => stepBody rw k n ρ pe { q with z := z }
    | false, none => return (.stuck, q)
    | true, _ => stepBody rw k n ρ pe q
  | .loadN h off k, n, ρ, pe, q => do
    let v ← match q.free, ldN q.z (off.ev ρ .x) h with
      | false, some v => pure (some v)
      | false, none => pure none
      | true, _ => pure (some (BitVec.ofNat 32 ((← anyVal 32) % 2 ^ (8 * nBytes h))))
    match v with
    | some v => stepBody rw k (n + 1) (ρ.set n (Val.mk .w v)) (fun i => if i == n then .plain else pe i) q
    | none => return (.stuck, q)
  | .storeN h size off v k, n, ρ, pe, q =>
    match q.free, stN size q.z (off.ev ρ .x) h (v.ev ρ .w) with
    | false, some z => stepBody rw k n ρ pe { q with z := z }
    | false, none => return (.stuck, q)
    | true, _ => stepBody rw k n ρ pe q

def stepBlk (rw : Width) (b : Blk) (as : List Val) (ps : List Pv) (q : Run1) : R (Leave × Run1) := do
  match ← stepMoves b.moves as.length (envOf as) (fun i => ps.getD i .plain) q with
  | none => return (.stuck, q)
  | some (n, ρ, pe, q) => stepBody rw b.body n ρ pe q

def littles : Array Nat := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 17, 20]

def draw (s : Shape) (tame : Bool) : R Smp := do
  let near := (s.shifts.map (2 ^ ·) ++ s.masks ++ s.marks).toArray
  let seed ← rnd
  let odd ← below 24
  let lvl ← pick littles
  let scalar (bits : Nat) : R Nat := do
    if !near.isEmpty && (← below 4) == 0 then
      let k ← pick near
      let j ← below 5
      let turn ← below 4
      return (if turn == 0 then k * j else k + j) - 1
    match ← below (if tame then 10 else 14) with
    | 0 => return lvl
    | 1 => return lvl + 1
    | 2 => return 0
    | 10 => return (← rnd).toNat % 2 ^ bits
    | 11 => return 2 ^ (bits - 1) - 1 + (← below 3)
    | 12 => return 2 ^ bits - 1 - (← below 3)
    | 13 => return 2 ^ 32 - 1 + (← below 3)
    | _ => pick littles
  let mut vals : Array Nat := #[]
  for (k, idx) in s.keys.zipIdx do
    let v ← match k with
      | .arg i =>
        let a := s.args.toArray[i]!
        if a.size > 0 then
          if odd == i then pure 0 else pure (0x7000000000 + i * 0x10000000 + 16 * (← below 4096))
        else pure ((← scalar a.wd.bits) % 2 ^ a.wd.bits)
      | .glob m => pure (0x5000000000 + m * 0x10000000)
      | .kid k => if odd == 12 + k then pure 0 else pure (0x200000000000 + k * 0x10000000 + 16 * (← below 4096))
      | .num _ _ mw => pure ((← scalar (8 * mw.bytes)) % 2 ^ (8 * mw.bytes))
      | _ => pure 0
    vals := vals.push v
  for (k, idx) in s.keys.zipIdx do
    if let .num p off .x := k then
      if let some (kk, _, _) := s.kids.find? fun (_, p', o) => p' == p && o == off then
        vals := vals.set! idx (vals[s.pid kk]!)
  for (i, j) in s.pairs do
    let sz := (s.args.toArray[j]?.map (·.size)).getD 1
    if vals[j]! != 0 then vals := vals.set! i (vals[j]! + sz * (← pick littles))
  return ⟨vals, seed⟩

def Shape.mem (s : Shape) (m : Smp) : Run1 := Id.run do
  let bases := (Array.range s.parts.size).map (s.baseOf m)
  let mut q : Run1 := { z := noMem, seed := m.seed, bases := bases, alpha := s.alpha.toArray }
  for (k, p, off) in s.kids do
    let a := bases[p]! + BitVec.ofNat 64 off
    if bases[p]!.toNat != 0 then
      q := q.put 8 a bases[k]!
      q := { q with slots := q.slots.push (a, k, 8, 0) }
  for (p, off, mw) in s.nums do
    if bases[p]!.toNat != 0 then
      q := q.put mw.bytes (bases[p]! + BitVec.ofNat 64 off) (BitVec.ofNat 64 (s.valAt m (.num p off mw)))
  return q

def firstZero (q : Run1) (b : BitVec 64) (mw : MemWidth) : Nat := Id.run do
  for i in [0:3000] do
    if (q.read ⟨mw, false, .x⟩ (b + BitVec.ofNat 64 (mw.bytes * i))).toNat == 0 then return i
  return 3000

def Shape.fill (s : Shape) (m : Smp) : Smp × Run1 :=
  let q := s.mem m
  (s.zeros.toList.foldl (fun (m : Smp) (p, mw) => { m with vals := m.vals.set! (s.keys.idxOf (.zero p mw)) (firstZero q (s.baseOf m p) mw) }) m, q)

structure Reach where
  lo : Int := 0
  hiR : Int := 0
  hiW : Int := 0
  any : Bool := false
  deriving Inhabited

structure Row where
  m : Smp
  reach : Array Reach
  done : Bool
  ret : BitVec 64 := 0#64
  retP : Pv := .plain
  off : Bool := false
  deriving Inhabited

structure Look where
  rows : Array Row := #[]
  heads : Array (Array (Nat × Smp × Array Val × Array Pv × Array Nat)) := #[]
  met : Array Nat := #[]
  loads : Array (Nat × Nat × Int × Nat × Bool) := #[]
  spots : Array (Nat × Nat) := #[]
  hits : Array (Nat × Nat × Nat) := #[]
  kills : Array (Nat × Nat) := #[]
  new : Array (Nat × Nat) := #[]
  wild : Array (Nat × Pv) := #[]
  stuck : Nat := 0
  deriving Inhabited

structure CellK where
  p : Nat
  n : Nat
  addr : Nat
  val : PK
  deriving Inhabited

def Shape.cellsOf (s : Shape) (m : Smp) : Array (BitVec 64 × Nat × Nat × Nat) :=
  let k1 := s.kids.map fun (k, p, off) => (p, off, 8, (s.baseOf m k).toNat)
  let k2 := s.nums.toList.map fun (p, off, mw) => (p, off, mw.bytes, s.valAt m (.num p off mw))
  let k3 := s.zeros.toList.map fun (p, mw) => (p, mw.bytes * s.valAt m (.zero p mw), mw.bytes, 0)
  ((k1 ++ k2 ++ k3).zipIdx.filterMap fun ((p, off, n, v), id) =>
    if (s.baseOf m p).toNat == 0 then none else some (s.baseOf m p + BitVec.ofNat 64 off, n, v, id)).toArray

def look (s : Shape) (l : OLifted) (tries steps : Nat) (tame : Bool) : R Look := do
  let bs := l.blocks.toArray
  let rw := l.o.u.sig.ret
  let mut out : Look := { heads := (l.blocks.map fun _ => #[]).toArray, met := (l.blocks.map fun _ => 0).toArray }
  for t in [0:tries] do
    let (m, q0) := s.fill (← draw s (tame || t % 3 != 0))
    let all := s.cellsOf m
    let mut q : Run1 := { q0 with known := all }
    let mut h := 0
    let mut as : List Val := (s.args.zipIdx.map fun (a, i) => valOf a.wd (m.vals[i]!)) ++ ((List.range s.globs.length).map fun k => .x (BitVec.ofNat 64 (s.valAt m (.glob k))))
    let mut ps : List Pv := (s.args.zipIdx.map fun (a, i) => match s.parts.findIdx? (· == .arg i) with | some k => .buf k | none => .plain) ++
      ((List.range s.globs.length).map fun k => match s.parts.findIdx? (· == .glob k) with | some k => .buf k | none => .plain)
    let mut fuel := steps
    let mut reach : Array Reach := s.parts.map fun _ => {}
    let mut fin : Option Row := none
    let mut off := false
    while fuel > 0 do
      fuel := fuel - 1
      let item := (t, m, as.toArray, ps.toArray, q.gone)
      if (out.heads[h]!).size < 900 then out := { out with heads := out.heads.modify h (·.push item) }
      else
        let k ← below (out.met[h]! + 1)
        if k < 900 then out := { out with heads := out.heads.modify h (·.set! k item) }
      out := { out with met := out.met.modify h (· + 1) }
      let (x, q') ← stepBlk rw bs[h]! as ps { q with tr := #[], acc := #[], wild := #[], new := #[], hits := #[], kills := #[] }
      if !q'.wild.isEmpty then off := true
      let mut last := (2 ^ 40, 0)
      for (pc0, k, d, n, st) in q'.tr do
        last := (pc0, if last.1 == pc0 then last.2 + 1 else 0)
        let pc := 4 * pc0 + min last.2 3
        if !out.spots.contains (pc0, k) then out := { out with spots := out.spots.push (pc0, k) }
        if q.bases[k]!.toNat == 0 then off := true
        reach := reach.modify k fun r =>
          { lo := if r.any then min r.lo d else d, any := true
            hiR := if st then r.hiR else max r.hiR (d + n), hiW := if st then max r.hiW (d + n) else r.hiW }
        match out.loads.findIdx? fun (pc', k', _, n', _) => pc' == pc && k' == k && n' == n with
        | some i => out := { out with loads := out.loads.modify i fun (a, b, d', c, same) => (a, b, d', c, same && d == d') }
        | none => if !st then out := { out with loads := out.loads.push (pc, k, d, n, true) }
      for (key, id) in q'.hits do if !out.hits.contains (h, key, id) then out := { out with hits := out.hits.push (h, key, id) }
      for e in q'.kills do if !out.kills.contains e then out := { out with kills := out.kills.push e }
      for c in q'.new do if !out.new.contains c then out := { out with new := out.new.push c }
      for w in q'.wild do if !out.wild.contains w then out := { out with wild := out.wild.push w }
      q := q'
      match x with
      | .ret r p =>
        fin := some { m := m, reach := reach, done := true, ret := r, retP := p }
        break
      | .stuck =>
        out := { out with stuck := out.stuck + 1 }
        break
      | .jump h' as' ps' =>
        h := h'
        as := as'
        ps := ps'
      if off then break
    out := { out with rows := out.rows.push { fin.getD { m := m, reach := reach, done := false } with off := off } }
  return out

end A64Safe.Need

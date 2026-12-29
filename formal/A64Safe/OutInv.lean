import A64Run.OutPlan
import A64Safe.OutVcOk
import Std.Data.HashMap

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace A64Safe.OutRow

open A64 A64Run A64Run.Plan A64Run.OutPlan A64Run.Emit

inductive Count where
  | none
  | lit (n : Nat)
  | arg (i : Nat)
  deriving DecidableEq, Repr, Inhabited

structure FieldSpec where
  off : Nat
  size : Nat
  cnt : Count
  deriving DecidableEq, Repr, Inhabited

structure Arg where
  wd : Width
  fl : Bool := false
  size : Nat := 0
  cnt : Count := .none
  fields : List FieldSpec := []
  deriving DecidableEq, Repr, Inhabited

inductive Prov where
  | plain
  | buf (id : Nat)
  | blur (id : Nat)
  | deep
  deriving DecidableEq, Repr, Inhabited

abbrev ProvEnv := Nat → Prov

def provOf (l : List Prov) : ProvEnv := fun i => l.getD i .plain

def ProvEnv.set (p : ProvEnv) (n : Nat) (v : Prov) : ProvEnv := fun i => if i == n then v else p i

def provJoin : Prov → Prov → Prov
  | .deep, _ => .deep
  | _, .deep => .deep
  | _, _ => .plain

def provE (p : ProvEnv) : E → Prov
  | .lit _ => .plain
  | .var _ i => p i
  | .bin .add a b =>
    match provE p a, provE p b with
    | .buf i, .plain => .buf i
    | .plain, .buf i => .buf i
    | .buf i, .deep => .blur i
    | .deep, .buf i => .blur i
    | .blur i, .plain => .blur i
    | .plain, .blur i => .blur i
    | .blur i, .deep => .blur i
    | .deep, .blur i => .blur i
    | .deep, _ => .deep
    | _, .deep => .deep
    | _, _ => .plain
  | .bin .sub a b =>
    match provE p a, provE p b with
    | .buf i, .plain => .buf i
    | .buf i, .deep => .blur i
    | .blur i, .plain => .blur i
    | .blur i, .deep => .blur i
    | .deep, _ => .deep
    | _, _ => .plain
  | .bin .and a b =>
    match provE p a, b, provE p b, a with
    | .buf i, .lit m, _, _ => if m ≥ 2 ^ 63 then .buf i else .plain
    | _, _, .buf i, .lit m => if m ≥ 2 ^ 63 then .buf i else .plain
    | .blur i, .lit m, _, _ => if m ≥ 2 ^ 63 then .blur i else .plain
    | _, _, .blur i, .lit m => if m ≥ 2 ^ 63 then .blur i else .plain
    | pa, _, pb, _ => provJoin pa pb
  | .bin _ a b => provJoin (provE p a) (provE p b)
  | .shi _ a _ => match provE p a with | .deep => .deep | _ => .plain
  | .not a => match provE p a with | .deep => .deep | _ => .plain
  | .low a => match provE p a with | .deep => .deep | _ => .plain
  | .sx a => match provE p a with | .deep => .deep | _ => .plain
  | .mulh _ a b => provJoin (provE p a) (provE p b)
  | .bit _ a => match provE p a with | .deep => .deep | _ => .plain

def provRhs (ρ : Env) (p : ProvEnv) : Rhs → Prov
  | .val e => provE p e
  | .sel c a b => if c.ev ρ then provE p a else provE p b

instance : Inhabited Val := ⟨.x 0#64⟩

abbrev R := StateM UInt64

def rnd : R UInt64 := do
  let s ← get
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  let s := s ^^^ (s <<< 17)
  set s
  return s * 0x2545F4914F6CDD1D

def below (n : Nat) : R Nat := do
  let r ← rnd
  return if n == 0 then 0 else (r >>> 11).toNat % n

def pick {α : Type} [Inhabited α] (l : Array α) : R α := return l[← below l.size]!

structure Ev where
  pc : Nat
  a : BitVec 64
  n : Nat
  st : Bool
  prov : Prov := .plain
  deriving Inhabited

structure Mach where
  z : Mem
  seed : UInt64
  w : Std.HashMap UInt64 UInt8 := {}
  tr : Array Ev := #[]
  fields : Array (BitVec 64 × BitVec 64 × Nat) := #[]

def mixH (a b : UInt64) : UInt64 :=
  let x := (a ^^^ (b * 0x9E3779B97F4A7C15)) * 0xBF58476D1CE4E5B9
  let x := (x ^^^ (x >>> 27)) * 0x94D049BB133111EB
  x ^^^ (x >>> 31)

def byteAt (q : Mach) (a : UInt64) : UInt8 :=
  match q.w[a]? with
  | some b => b
  | none =>
    let h := mixH a q.seed >>> 9
    match q.seed.toNat % 4 with
    | 0 => h.toUInt8
    | 1 => (h % 2).toUInt8
    | 2 => if a % 4 == 0 then (h % 5).toUInt8 else 0
    | _ => if a % 8 == 0 then (h % 6).toUInt8 else 0

def readAt (q : Mach) (l : Pull) (a : BitVec 64) : BitVec 64 :=
  let n := l.mw.bytes
  let v := (List.range n).foldl (fun acc i => acc + (byteAt q (UInt64.ofNat (a + BitVec.ofNat 64 i).toNat)).toNat * 2 ^ (8 * i)) 0
  if l.sg && v ≥ 2 ^ (8 * n - 1) then BitVec.ofNat 64 (2 ^ 64 + v - 2 ^ (8 * n)) else BitVec.ofNat 64 v

def writeAt (q : Mach) (mw : MemWidth) (a v : BitVec 64) : Mach :=
  { q with w := (List.range mw.bytes).foldl (fun w i => w.insert (UInt64.ofNat (a + BitVec.ofNat 64 i).toNat) (UInt64.ofNat ((v >>> (8 * i)).toNat % 256)).toUInt8) q.w }

def anyVal (bits : Nat) : R Nat := do
  match ← below 6 with
  | 0 => return (← rnd).toNat % 2 ^ bits
  | 1 => return 2 ^ bits - 1 - (← below 3)
  | 2 => return 2 ^ (bits - 1) + (← below 3) - 1
  | _ => return (← below 12) % 2 ^ bits

def pulled (hv : Bool) (q : Mach) (l : Pull) (a : BitVec 64) : R (BitVec 64) := do
  if !hv then return readAt q l a
  let n := 8 * l.mw.bytes
  let v ← anyVal n
  if l.sg && v ≥ 2 ^ (n - 1) then return BitVec.ofNat 64 (2 ^ 64 + v - 2 ^ n)
  return BitVec.ofNat 64 v

def writeFields (q : Mach) (fs : Array (BitVec 64 × BitVec 64 × Nat)) : Mach :=
  fs.foldl (fun q (slot, ptr, _) => writeAt q .x slot ptr) q

def overlapBytes (a : BitVec 64) (n : Nat) (p : BitVec 64) : Bool :=
  (List.range n).any fun i => (List.range 8).any fun j => a + BitVec.ofNat 64 i == p + BitVec.ofNat 64 j

def provLoad (q : Mach) (l : Pull) (a : BitVec 64) : Prov :=
  if l.mw == .x then
    match q.fields.find? (fun f => f.1 == a) with
    | some (_, _, fid) => .buf fid
    | none => .deep
  else .plain

def goMoves (hv : Bool) : List Move → Nat → Env → ProvEnv → Mach → R (Nat × Env × ProvEnv × Mach)
  | [], n, ρ, pe, q => return (n, ρ, pe, q)
  | .bind w r :: t, n, ρ, pe, q =>
    goMoves hv t (n + 1) (ρ.set n (Val.mk w (r.ev ρ w))) (pe.set n (provRhs ρ pe r)) q
  | .load pc l a :: t, n, ρ, pe, q => do
    let ap := provE pe a
    let a := a.ev ρ .x
    let v ← pulled hv q l a
    let vp := provLoad q l a
    goMoves hv t (n + 1) (ρ.set n (Val.mk l.wd (of64 l.wd v))) (pe.set n vp)
      { q with tr := q.tr.push ⟨pc, a, l.mw.bytes, false, ap⟩ }
  | .store pc mw a w v :: t, n, ρ, pe, q =>
    let ap := provE pe a
    let a := a.ev ρ .x
    let q := writeAt q mw a (zx w (v.ev ρ w))
    let q := { q with fields := q.fields.filter fun (p, _, _) => !overlapBytes a mw.bytes p }
    goMoves hv t n ρ pe { q with tr := q.tr.push ⟨pc, a, mw.bytes, true, ap⟩ }
  | .ask _ _ :: t, n, ρ, pe, q => do
    let r ← anyVal 64
    let d ← anyVal 64
    let s ← rnd
    goMoves hv t (n + 2) ((ρ.set n (.x (BitVec.ofNat 64 r))).set (n + 1) (.x (BitVec.ofNat 64 d)))
      ((pe.set n .deep).set (n + 1) .plain) { q with seed := s, w := {}, fields := #[] }
  | .fop w g as :: t, n, ρ, pe, q =>
    goMoves hv t (n + 1) (ρ.set n (Val.mk w (fopT w g (argVals ρ as)))) (pe.set n .plain) q

structure Slip where
  st : Bool
  off : BitVec 64
  n : Nat
  deriving Inhabited

def Slip.away (p : Slip) (size : Nat) : Bool := p.off.toNat + p.n > size

inductive Exit1 where
  | ret (r : Nat)
  | jump (h : Nat) (as : List Val) (ps : List Prov := [])
  | stuck (at_ : Option Slip)
  deriving Inhabited

def goBody (hv : Bool) (rw : Width) : Prog → Nat → Env → ProvEnv → Mach → R (Exit1 × Mach)
  | .ret e, _, ρ, _, q => return (.ret (e.ev ρ rw).toNat, q)
  | .bind w r k, n, ρ, pe, q =>
    goBody hv rw k (n + 1) (ρ.set n (Val.mk w (r.ev ρ w))) (pe.set n (provRhs ρ pe r)) q
  | .ite c t f, n, ρ, pe, q => if c.ev ρ then goBody hv rw t n ρ pe q else goBody hv rw f n ρ pe q
  | .jump h as, _, ρ, pe, q => return (.jump h (argVals ρ as) (as.map fun (_, e) => provE pe e), q)
  | .callT w g as k, n, ρ, pe, q => do
    let v ← if hv then (do return BitVec.ofNat w.bits (← anyVal w.bits)) else pure (noCalls.t w g (argVals ρ as))
    goBody hv rw k (n + 1) (ρ.set n (Val.mk w v)) (pe.set n .plain) q
  | .callP w g as k, n, ρ, pe, q => do
    if g < outBase then
      if hv then goBody hv rw k (n + 1) (ρ.set n (Val.mk w (BitVec.ofNat w.bits (← anyVal w.bits)))) (pe.set n .plain) q else return (.stuck none, q)
    else
      match as with
      | [(_, a), (_, .lit pc)] =>
        let l := pullOf w (g - outBase)
        let ap := provE pe a
        let a := a.ev ρ .x
        let v ← pulled hv q l a
        let vp := provLoad q l a
        goBody hv rw k (n + 1) (ρ.set n (Val.mk w (of64 w v))) (pe.set n vp)
          { q with tr := q.tr.push ⟨pc, a, l.mw.bytes, false, ap⟩ }
      | _ => return (.stuck none, q)
  | .load w off k, n, ρ, pe, q => do
    let v ← match hv, ldW q.z (off.ev ρ .x) w with
      | false, some v => pure (some v)
      | false, none => pure none
      | true, _ => pure (some (BitVec.ofNat w.bits (← anyVal w.bits)))
    match v with
    | some v => goBody hv rw k (n + 1) (ρ.set n (Val.mk w v)) (pe.set n .deep) q
    | none => return (.stuck (some ⟨false, off.ev ρ .x, bytesOf w⟩), q)
  | .store w size off v k, n, ρ, pe, q =>
    match hv, stW size q.z (off.ev ρ .x) w (v.ev ρ w) with
    | false, some z => goBody hv rw k n ρ pe { q with z := z }
    | false, none => return (.stuck (some ⟨true, off.ev ρ .x, bytesOf w⟩), q)
    | true, _ => goBody hv rw k n ρ pe q

def goBlk (hv : Bool) (rw : Width) (b : Blk) (as : List Val) (q : Mach) (ps : List Prov := []) : R (Exit1 × Mach) := do
  let (n, ρ, pe, q) ← goMoves hv b.moves as.length (envOf as) (provOf ps) q
  goBody hv rw b.body n ρ pe q

def natOf : Val → Nat
  | .w v => v.toNat
  | .x v => v.toNat

structure Cx where
  as : List Val
  bufs : Array (Nat × BitVec 64 × Nat)
  free : List Nat := []
  provs : List Prov := []
  fields : Array (BitVec 64 × BitVec 64 × Nat) := #[]
  fieldMeta : Array (Nat × Nat × FieldSpec) := #[]
  deriving Inhabited

def ends (args : List Arg) : List Nat :=
  args.filterMap (fun a => match a.cnt with | .arg j => some j | _ => none) ++
  args.flatMap fun a => a.fields.filterMap fun fs => match fs.cnt with | .arg j => some j | _ => none

def entry (args : List Arg) (lvl : Nat) : R Cx := do
  let cs := ends args
  let mut vals : Array Val := #[]
  let odd ← below 16
  for (a, i) in args.zipIdx do
    let len := match a.cnt with | .none => 1024 | .lit n => a.size * n | .arg _ => a.size * lvl
    let v ← if a.size > 0 && odd == i then pure 0
      else if a.size > 0 && odd == 8 + i && len < 2 ^ 62 then pure (2 ^ 64 - (len / 16 + 1) * 16)
      else if cs.contains i then pure lvl
      else if a.size > 0 then (do return 0x7000000000 + i * 0x10000000 + 16 * (← below 4096))
      else (do
        match ← below 8 with
        | 0 => return lvl
        | 1 => return lvl + 1
        | 2 => return (← rnd).toNat
        | 3 => return 2 ^ 31 - 1 + (← below 3)
        | 4 => return 2 ^ 32 - 1
        | _ => below 7)
    vals := vals.push (match a.wd with | .w => .w (BitVec.ofNat 32 v) | .x => .x (BitVec.ofNat 64 v))
  let mut bufs := #[]
  let mut free := (args.zipIdx.filter fun (a, _) => a.size > 0 && a.cnt == .none).map (·.2)
  let mut provs := []
  let mut fields := #[]
  let mut fieldMeta := #[]
  let mut nextId := args.length
  for (a, i) in args.zipIdx do
    if a.size > 0 then
      let len := match a.cnt with
        | .none => a.size * 64
        | .lit n => a.size * n
        | .arg j => a.size * natOf (vals[j]?.getD default)
      bufs := bufs.push (i, BitVec.ofNat 64 (natOf vals[i]!), len)
      provs := provs ++ [.buf i]
    else
      provs := provs ++ [.plain]
  for (a, i) in args.zipIdx do
    if a.size > 0 then
      for fs in a.fields do
        let fid := nextId
        nextId := nextId + 1
        let fbase := BitVec.ofNat 64 (0x200000000000 + fid * 0x10000000 + 16 * (← below 4096))
        let flen := match fs.cnt with
          | .none => fs.size * 64
          | .lit n => fs.size * n
          | .arg j => fs.size * natOf (vals[j]?.getD default)
        let slotAddr := BitVec.ofNat 64 (natOf vals[i]!) + BitVec.ofNat 64 fs.off
        bufs := bufs.push (fid, fbase, flen)
        if fs.cnt == .none then free := free ++ [fid]
        fields := fields.push (slotAddr, fbase, fid)
        fieldMeta := fieldMeta.push (fid, i, fs)
  return ⟨vals.toList, bufs, free, provs, fields, fieldMeta⟩


structure Seen where
  heads : Array (Array (Cx × Array Val))
  met : Array Nat := #[]
  bad : Option (Nat × Cx × Ev × UInt64) := none
  deep : Option (Nat × Bool × Nat) := none
  deepPcs : Array Nat := #[]
  far : Array (Nat × Nat × Int × Int) := #[]
  over : Array (Nat × Int) := #[]
  stuck : Nat := 0
  slip : Option (Cx × Slip × UInt64) := none
  loops : Nat := 0
  runs : Nat := 0

def isDeep (c : Cx) (e : Ev) : Bool :=
  match e.prov with
  | .buf _ => false
  | .blur _ => c.bufs.all fun (_, p, _) => (e.a - p).toInt.natAbs ≥ 2 ^ 32
  | .plain | .deep => true

def nearest (c : Cx) (a : BitVec 64) : Nat × Int := Id.run do
  let mut best : Nat × Int := (0, 2 ^ 70)
  for (i, p, _) in c.bufs do
    let d := (a - p).toInt
    if d.natAbs < best.2.natAbs then best := (i, d)
  return best

def sized (args : List Arg) (c : Cx) (n : Nat) : Cx :=
  let cs := ends args
  let as := c.as.zipIdx.map fun (v, i) => if cs.contains i then (match v with | .w _ => .w (BitVec.ofNat 32 n) | .x _ => .x (BitVec.ofNat 64 n)) else v
  let len (i : Nat) (old : Nat) : Nat := match args.toArray[i]? with
    | some a => match a.cnt with | .arg j => a.size * natOf (as.toArray[j]?.getD default) | _ => old
    | none => match c.fieldMeta.find? (·.1 == i) with
      | some (_, _, fs) => match fs.cnt with | .arg j => fs.size * natOf (as.toArray[j]?.getD default) | _ => old
      | none => old
  { c with as := as, bufs := c.bufs.map fun (i, p, old) => (i, p, len i old) }

def inside1 (c : Cx) (e : Ev) : Bool :=
  (c.bufs.any fun (_, p, len) => (e.a - p).toNat + e.n ≤ len) || c.free.contains (nearest c e.a).1

def note (s : Seen) (c : Cx) (e : Ev) : Seen :=
  let (i, d) := nearest c e.a
  let hi := d + e.n
  let len : Int := match c.bufs.find? (·.1 == i) with | some (_, _, n) => n | none => 0
  let ov := max (hi - len) (-d)
  let at_ : Option Nat := s.over.findIdx? fun (r : Nat × Int) => r.1 == e.pc
  let s : Seen := match at_ with
    | some k => { s with over := s.over.modify k fun (p, o) => (p, max o ov) }
    | none => { s with over := s.over.push (e.pc, ov) }
  match s.far.findIdx? (fun r => r.1 == e.pc && r.2.1 == i) with
  | some k => { s with far := s.far.modify k fun (pc, i, lo, h) => (pc, i, min lo d, max h hi) }
  | none => { s with far := s.far.push (e.pc, i, d, hi) }

def worse (size : Nat) (a b : Option (Cx × Slip × UInt64)) : Option (Cx × Slip × UInt64) :=
  match a, b with
  | some x, some y => if !x.2.1.away size && y.2.1.away size then b else a
  | some _, none => a
  | none, _ => b

def drive (l : OLifted) (args : List Arg) (lvls : List Nat) (tries steps : Nat) : R Seen := do
  let mut s : Seen := { heads := (l.blocks.map fun _ => #[]).toArray, met := (l.blocks.map fun _ => 0).toArray }
  let bs := l.blocks.toArray
  let rw := l.o.u.sig.ret
  for lvl in lvls do
    for _ in [0:tries] do
      let c ← entry args lvl
      let seed ← rnd
      let mut q : Mach := writeFields { z := noMem, seed := seed, fields := c.fields } c.fields
      let mut h := 0
      let mut as := c.as
      let mut ps := c.provs
      let mut fuel := steps
      s := { s with runs := s.runs + 1 }
      while fuel > 0 do
        fuel := fuel - 1
        if (s.heads[h]!).size < 1500 then s := { s with heads := s.heads.modify h (·.push (c, as.toArray)) }
        else
          let k ← below (s.met[h]! + 1)
          if k < 1500 then s := { s with heads := s.heads.modify h (·.set! k (c, as.toArray)) }
        s := { s with met := s.met.modify h (· + 1) }
        let (x, q') ← goBlk false rw bs[h]! as { q with tr := #[] } ps
        for e in q'.tr do
          if isDeep c e then
            if s.deep.isNone then s := { s with deep := some (e.pc, e.st, e.n) }
            if !s.deepPcs.contains e.pc then s := { s with deepPcs := s.deepPcs.push e.pc }
          else
            s := note s c e
            if s.bad.isNone && !inside1 c e then s := { s with bad := some (lvl, c, e, seed) }
        q := q'
        match x with
        | .ret _ => break
        | .stuck p =>
          s := { s with stuck := s.stuck + 1, slip := worse l.o.u.size s.slip (p.map fun p => (c, p, seed)) }
          break
        | .jump h' as' ps' =>
          h := h'
          as := as'
          ps := ps'
        if fuel == 0 then s := { s with loops := s.loops + 1 }
  return s

inductive Atom where
  | par (i : Nat)
  | off (i b k : Nat)
  | neg (i : Nat)
  | arg (j : Nat)
  deriving DecidableEq, Repr, Inhabited

structure Lin where
  ts : List (Nat × Atom)
  c : Nat := 0
  deriving DecidableEq, Repr, Inhabited

inductive Fact where
  | eq (l r : Lin)
  | le (l r : Lin)
  | mod (l : Lin) (k c : Nat)
  deriving DecidableEq, Repr, Inhabited

def Atom.val (c : Cx) (as : Array Val) : Atom → Nat
  | .par i => natOf (as[i]!)
  | .off i b k => match c.bufs.find? (·.1 == b) with
    | some (_, p, _) => (BitVec.ofNat 64 (natOf as[i]! + k) - p).toNat
    | none => 0
  | .neg i => (0#64 - BitVec.ofNat 64 (natOf as[i]!)).toNat
  | .arg j => natOf (c.as[j]?.getD default)

def Lin.val (c : Cx) (as : Array Val) (l : Lin) : Nat := l.ts.foldl (fun s (k, a) => s + k * a.val c as) l.c

def Fact.holds (c : Cx) (as : Array Val) : Fact → Bool
  | .eq l r => l.val c as == r.val c as
  | .le l r => l.val c as ≤ r.val c as
  | .mod l k m => l.val c as % k == m

def atomOf (args : List Arg) (ss : Array (Cx × Array Val)) (i : Nat) : Atom := Id.run do
  for (a, b) in args.zipIdx do
    if a.size > 0 then
      let ds : Array Int := ss.map fun ((c, as) : Cx × Array Val) => match c.bufs.find? (·.1 == b) with
          | some (_, p, _) => (BitVec.ofNat 64 (natOf as[i]!) - p).toInt
          | none => 2 ^ 40
      if ds.all fun d => d.natAbs < 2 ^ 27 then
        return .off i b (ds.foldl min 0).natAbs
  let fids : List Nat := match ss[0]? with | some (c, _) => c.fieldMeta.toList.map (·.1) | none => []
  for b in fids do
    let ds : Array Int := ss.map fun ((c, as) : Cx × Array Val) => match c.bufs.find? (·.1 == b) with
        | some (_, p, _) => (BitVec.ofNat 64 (natOf as[i]!) - p).toInt
        | none => 2 ^ 40
    if ds.all fun d => d.natAbs < 2 ^ 27 then
      return .off i b (ds.foldl min 0).natAbs
  if ss.all (fun (_, as) => natOf as[i]! == 0 || natOf as[i]! ≥ 2 ^ 63) && ss.any (fun (_, as) => natOf as[i]! != 0) then return .neg i
  return .par i

def one' (a : Atom) (k : Nat := 1) : List (Nat × Atom) := if k == 0 then [] else [(k, a)]

def allEq (l : Array Int) : Option Int :=
  match l[0]? with
  | none => none
  | some x => if l.all (· == x) then some x else none

def mkEq (l r : List (Nat × Atom)) (c : Int) : Fact :=
  if c ≥ 0 then .eq ⟨l, 0⟩ ⟨r, c.toNat⟩ else .eq ⟨l, (-c).toNat⟩ ⟨r, 0⟩

def prime : Nat := 2 ^ 61 - 1

def modP (a : Int) : Nat := (a % prime).toNat

def powP (a e : Nat) : Nat := Id.run do
  let mut r := 1
  let mut b := a
  let mut e := e
  for _ in [0:64] do
    if e % 2 == 1 then r := r * b % prime
    b := b * b % prime
    e := e / 2
  return r

def small (x : Nat) : Option (Int × Nat) := Id.run do
  for d in [1, 2, 4, 8, 3, 6, 12, 5, 7, 9, 16, 24, 32] do
    let v := x * d % prime
    if v ≤ 8192 then return some ((v : Int), d)
    if prime - v ≤ 8192 then return some (-((prime - v : Nat) : Int), d)
  return none

def relations (names : Array (Option Atom)) (rows : Array (Array Int)) : List Fact := Id.run do
  let n := names.size
  let mut m : Array (Array Nat × Nat) := #[]
  for r in rows do
    let mut v := r.map modP
    for (b, p) in m do
      let k := v[p]!
      if k != 0 then v := (v.zip b).map fun (x, y) => (x + (prime - k) * y) % prime
    match v.findIdx? (· != 0) with
    | none => pure ()
    | some p =>
      let inv := powP v[p]! (prime - 2)
      let u := v.map fun x => x * inv % prime
      m := (m.map fun (b, q) =>
        let k := b[p]!
        (if k == 0 then b else (b.zip u).map fun (x, y) => (x + (prime - k) * y) % prime, q)).push (u, p)
  let pivots := m.toList.map (·.2)
  let mut out : List Fact := []
  for f in List.range n do
    if !pivots.contains f then
      let cs := (List.range n).map fun i =>
        if i == f then some ((1 : Int), 1) else match m.find? (·.2 == i) with
          | some (b, _) => small ((prime - b[f]!) % prime)
          | none => some (0, 1)
      if cs.all Option.isSome then
        let cs := cs.filterMap id
        let d := cs.foldl (fun l c => Nat.lcm l c.2) 1
        let zs := cs.map fun (a, k) => a * ((d / k : Nat) : Int)
        let g := zs.foldl (fun g z => Nat.gcd g z.natAbs) 0
        let zs := zs.map fun z => z / ((max g 1 : Nat) : Int)
        let terms (pos : Bool) : Lin := (zs.zip names.toList).foldl (fun (l : Lin) (z, a) =>
          if z == 0 || (z > 0) != pos then l else match a with
            | some a => { l with ts := l.ts ++ [(z.natAbs, a)] }
            | none => { l with c := z.natAbs }) ⟨[], 0⟩
        if (zs.filter (· != 0)).length ≤ 6 then out := out ++ [.eq (terms true) (terms false)]
  return out

def guess (args : List Arg) (k : Nat) (ss : Array (Cx × Array Val)) : List Fact := Id.run do
  if ss.isEmpty then return []
  let atoms := (List.range k).map (atomOf args ss)
  let ns := (args.zipIdx.filter fun (a, _) => a.size == 0 && !a.fl).map (·.2)
  let cnts := (ends args).eraseDups
  let sizes := (1 :: args.map (·.size)).filter (· > 0) |>.eraseDups
  let mults : List Nat := (sizes ++ [2, 4, 8]).eraseDups
  let col (a : Atom) : Array Int := ss.map fun (c, as) => (a.val c as : Int)
  let cols := atoms.map fun a => (a, col a)
  let args' := ns.map fun j => (Atom.arg j, col (.arg j))
  let ccols := cnts.map fun j => (Atom.arg j, col (.arg j))
  let zip (x y : Array Int) (f : Int → Int → Int) : Array Int := (x.zip y).map fun (a, b) => f a b
  let mut out : List Fact := []
  let mut fixed : List Atom := []
  for (a, x) in cols do
    if let some c := allEq x then
      out := out ++ [.eq ⟨one' a, 0⟩ ⟨[], c.toNat⟩]
      fixed := a :: fixed
    else
      let mut hit := false
      for (n, y) in args' do
        for g in mults do
          if !hit then
            if let some c := allEq (zip x y fun a b => a - (g : Int) * b) then
              if c.natAbs ≤ 4096 && (g == 1 || cnts.contains (match n with | .arg j => j | _ => 1000)) then
                out := out ++ [mkEq (one' a) (one' n g) c]
                hit := true
      if hit then fixed := a :: fixed
  let free := cols.filter fun (a, _) => !fixed.contains a
  let mut rest := free
  let coefs : List (Nat × Nat) := [(1, 1), (1, 2), (2, 1), (1, 4), (4, 1), (1, 8), (8, 1), (1, 16), (16, 1), (2, 4), (4, 2), (4, 8), (8, 4)]
  while true do
    match rest with
    | [] => break
    | (a, x) :: t =>
      rest := t
      for (b, y) in t do
        let mut hit := false
        for (ka, kb) in coefs do
          if !hit then
            if let some c := allEq (zip x y fun a b => (ka : Int) * a - (kb : Int) * b) then
              if c.natAbs ≤ 4096 then
                out := out ++ [mkEq (one' a ka) (one' b kb) c]
                hit := true
          if !hit then
            for (n, z) in ccols do
              for g in mults do
                if !hit then
                  if let some c := allEq (zip (zip x y fun a b => (ka : Int) * a + (kb : Int) * b) z fun s n => s - (g : Int) * n) then
                    if c.natAbs ≤ 4096 then
                      out := out ++ [mkEq (one' a ka ++ one' b kb) (one' n g) c]
                      hit := true
                  if !hit then
                    if let some c := allEq (zip (zip x y fun a b => (ka : Int) * a - (kb : Int) * b) z fun s n => s - (g : Int) * n) then
                      if c.natAbs ≤ 4096 then
                        out := out ++ [mkEq (one' a ka) (one' b kb ++ one' n g) c]
                        hit := true
          if !hit then
            if let some c := allEq (zip x y fun a b => (ka : Int) * a + (kb : Int) * b) then
              if c.natAbs ≤ 4096 then
                out := out ++ [mkEq (one' a ka ++ one' b kb) [] c]
                hit := true
  let vars := free ++ ccols
  if free.length ≥ 2 then
    let rows := (Array.range ss.size).map fun i => (vars.map fun (_, x) => x[i]!).toArray.push 1
    let rel := relations ((vars.map fun (a, _) => some a).toArray.push none) rows
    out := out ++ rel.filter fun f => match f with
      | .eq l r => (l.ts ++ r.ts).any (fun (_, a) => match a with | .arg _ => false | _ => true) && (l.ts ++ r.ts).length ≥ 2
      | _ => false
  let low (x : Array Int) : Int := x.foldl min (x[0]!)
  let high (x : Array Int) : Int := x.foldl max (x[0]!)
  for (n, z) in ccols do
    let lo := low z
    if lo ≥ 1 && lo ≤ 64 then out := out ++ [.le ⟨[], lo.toNat⟩ ⟨one' n, 0⟩]
    let gs := z.foldl (fun g v => Nat.gcd g (v - z[0]!).natAbs) 0
    for m in [16, 8, 4, 2] do
      if gs % m == 0 && gs != 0 then
        out := out ++ [.mod ⟨one' n, 0⟩ m ((z[0]!).toNat % m)]
        break
  for (a, x) in free do
    for (n, z) in ccols do
      for g in sizes do
        let d := low (zip x z fun a n => (g : Int) * n - a)
        if d ≥ 0 && d ≤ 64 then out := out ++ [.le ⟨one' a, d.toNat⟩ ⟨one' n g, 0⟩]
        let d := low (zip x z fun a n => a - (g : Int) * n)
        if d ≥ 0 && d ≤ 64 then out := out ++ [.le ⟨one' n g, d.toNat⟩ ⟨one' a, 0⟩]
    let lo := low x
    if lo ≥ 1 && lo ≤ 64 then out := out ++ [.le ⟨[], lo.toNat⟩ ⟨one' a, 0⟩]
    let hi := high x
    let few := (ss.zip x).filterMap fun ((c, _), v) => if (cnts.all fun j => natOf (c.as[j]?.getD default) ≤ 10) then some v else none
    if hi ≤ 1024 && (cnts.isEmpty || few.any (· == hi)) then out := out ++ [.le ⟨one' a, 0⟩ ⟨[], hi.toNat⟩]
    let gs := x.foldl (fun g v => Nat.gcd g (v - x[0]!).natAbs) 0
    for m in [16, 8, 4, 2] do
      if gs % m == 0 && gs != 0 then
        out := out ++ [.mod ⟨one' a, 0⟩ m ((x[0]!).toNat % m)]
        break
  for (a, x) in free do
    for (b, y) in free do
      if a != b then
        let d := low (zip x y fun a b => b - a)
        if d ≥ 0 && d ≤ 64 then out := out ++ [.le ⟨one' a, d.toNat⟩ ⟨one' b, 0⟩]
  return out.eraseDups

end A64Safe.OutRow

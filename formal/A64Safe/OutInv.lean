import A64Run.OutPlan
import A64Safe.OutVcOk
import A64Run.KnowTable
import A64Run.KnowPrint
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
  text : Bool := false
  ghost : Bool := false
  live : Bool := false
  fix : Bool := false
  data : List (BitVec 8) := []
  block : Bool := false
  tab : Bool := false
  aim : Option Nat := none
  held : Bool := false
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
  why : String := ""
  sure : Bool := true
  deriving Inhabited

structure Slip where
  st : Bool
  off : BitVec 64
  n : Nat
  deriving Inhabited

def Slip.away (p : Slip) (size : Nat) : Bool := p.off.toNat + p.n > size

structure Mach where
  z : Mem
  seed : UInt64
  w : Std.HashMap UInt64 UInt8 := {}
  tr : Array Ev := #[]
  fields : Array (BitVec 64 × BitVec 64 × Nat) := #[]
  near : Array Nat := #[]
  zeros : Array (BitVec 64 × Nat) := #[]
  halt : Option (Option Slip) := none
  blocks : Array (BitVec 64 × Nat) := #[]
  sites : List Nat := []
  bArg : Nat := 0
  tabs : Array (BitVec 64 × Nat) := #[]
  words : Array (BitVec 64 × BitVec 64 × Nat) := #[]
  stray : Bool := false
  lits : Array Nat := #[]
  made : Bool := false
  vague : Option Nat := none
  hard : Array (BitVec 64 × Nat) := #[]
  written : Std.HashMap UInt64 Prov := {}
  stackWritten : Std.HashMap Nat Prov := {}

def Mach.say (q : Mach) (e : Ev) : Mach :=
  if q.blocks.any fun (p, s) => s > 0 && (e.a - p).toNat + e.n ≤ s then q else { q with tr := q.tr.push e }

def tabHit (q : Mach) (a : BitVec 64) (n : Nat) : Bool := (q.tabs ++ q.hard).any fun (p, s) => n > 0 && !clear a n p s

def mixH (a b : UInt64) : UInt64 :=
  let x := (a ^^^ (b * 0x9E3779B97F4A7C15)) * 0xBF58476D1CE4E5B9
  let x := (x ^^^ (x >>> 27)) * 0x94D049BB133111EB
  x ^^^ (x >>> 31)

def byteAt (q : Mach) (a : UInt64) : UInt8 :=
  match q.w[a]? with
  | some b => b
  | none =>
    let h := mixH a q.seed >>> 9
    match q.seed.toNat % 5 with
    | 0 => h.toUInt8
    | 1 => (h % 2).toUInt8
    | 2 => if a % 4 == 0 then (h % 5).toUInt8 else 0
    | 3 => if q.lits.isEmpty || h % 3 == 0 then h.toUInt8 else (q.lits[(h >>> 8).toNat % q.lits.size]!).toUInt8
    | _ => if a % 8 == 0 then (h % 6).toUInt8 else 0

def readAt (q : Mach) (l : Pull) (a : BitVec 64) : BitVec 64 :=
  let n := l.mw.bytes
  let v := (List.range n).foldl (fun acc i => acc + (byteAt q (UInt64.ofNat (a + BitVec.ofNat 64 i).toNat)).toNat * 2 ^ (8 * i)) 0
  if l.sg && v ≥ 2 ^ (8 * n - 1) then BitVec.ofNat 64 (2 ^ 64 + v - 2 ^ (8 * n)) else BitVec.ofNat 64 v

def writeAt (q : Mach) (mw : MemWidth) (a v : BitVec 64) : Mach :=
  { q with w := (List.range mw.bytes).foldl (fun w i => w.insert (UInt64.ofNat (a + BitVec.ofNat 64 i).toNat) (UInt64.ofNat ((v >>> (8 * i)).toNat % 256)).toUInt8) q.w }

def nearVal (near : Array Nat) : R Nat := do
  let a := near[← below near.size]!
  let b := near[← below near.size]! * (← below 2)
  return a + b + (← below 3) - 1

def anyVal (bits : Nat) (near : Array Nat := #[]) : R Nat := do
  if near.size > 0 && (← below 3) == 0 then return (← nearVal near) % 2 ^ bits
  match ← below 6 with
  | 0 => return (← rnd).toNat % 2 ^ bits
  | 1 => return 2 ^ bits - 1 - (← below 3)
  | 2 => return 2 ^ (bits - 1) + (← below 3) - 1
  | _ => return (← below 12) % 2 ^ bits

def pulled (hv : Bool) (q : Mach) (l : Pull) (a : BitVec 64) : R (BitVec 64) := do
  if l.mw == .x then
    if let some (_, v, _) := q.words.find? fun (p, _, _) => a == p then return v
    if let some (_, v, _) := q.fields.find? fun (p, _, _) => a == p then return v
    if let some (p, _) := q.tabs.find? fun (p, s) => (a - p).toNat + 8 ≤ s && (a - p).toNat % 8 == 0 then
      let any ← anyVal 63
      return if hv then BitVec.ofNat 64 (1 + any) else BitVec.ofNat 64 (0x400000 + 2 * (a - p).toNat)
  if !hv then return readAt q l a
  let n := l.mw.bytes
  if let some (p, s) := q.hard.find? fun (p, s) => (a - p).toNat + n ≤ s && (a - p).toNat % n == 0 then
    let x := (readAt q l (p + BitVec.ofNat 64 (n * (← below (s / n))))).toNat
    let y := (readAt q l (p + BitVec.ofNat 64 (n * (← below (s / n))))).toNat
    return BitVec.ofNat 64 (min x y + (← below (max x y - min x y + 1)))
  if l.mw == .b && q.zeros.any (fun (p, k) => (a - p).toNat + 1 == k) then return 0#64
  let n := 8 * l.mw.bytes
  let v ← match ← below 3 with
    | 0 => if q.lits.isEmpty then anyVal n q.near else (do return (← pick q.lits) % 2 ^ n)
    | _ => anyVal n q.near
  if l.sg && v ≥ 2 ^ (n - 1) then return BitVec.ofNat 64 (2 ^ 64 + v - 2 ^ n)
  return BitVec.ofNat 64 v

def writeFields (q : Mach) (fs : Array (BitVec 64 × BitVec 64 × Nat)) : Mach :=
  fs.foldl (fun q (slot, ptr, _) => writeAt q .x slot ptr) q

def overlapBytes (a : BitVec 64) (n : Nat) (p : BitVec 64) : Bool :=
  (List.range n).any fun i => (List.range 8).any fun j => a + BitVec.ofNat 64 i == p + BitVec.ofNat 64 j

def provStore (pe : ProvEnv) (v : E) : Prov :=
  match provE pe v with
  | .buf i => .buf i
  | .blur i => .blur i
  | .deep => .deep
  | .plain => match v with | .lit 0 => .buf 0 | _ => .deep

def provLoad (q : Mach) (l : Pull) (a : BitVec 64) : Prov :=
  if l.mw == .x then
    match q.fields.find? (fun f => f.1 == a) with
    | some (_, _, fid) => .buf fid
    | none => match q.words.find? (fun f => f.1 == a) with
      | some (_, _, fid) => .buf fid
      | none => (q.written.get? (UInt64.ofNat a.toNat)).getD .deep
  else .plain

def memOf (q : Mach) : Mem := fun x => some (BitVec.ofNat 8 (byteAt q (UInt64.ofNat x.toNat)).toNat)

def textEnd (hv : Bool) (q : Mach) (vs : List Got) (i : Nat) : R (Nat × Nat × Bool) := do
  if i ≥ soft then
    let (_, n, ok) ← known (i - soft)
    return (i, if ok then n else 2 ^ 64, true)
  known i
where known (i : Nat) : R (Nat × Nat × Bool) := do
  match argAt vs i with
  | .val (.x a) =>
    match q.zeros.find? fun (p, n) => (a - p).toNat < n with
    | some (p, n) =>
      let left := n - (a - p).toNat
      if hv then
        let k ← below left
        return (i, if (← below 3) == 0 then left else 1 + k, true)
      return (i, (strIn (memOf q) 100000 a).getD left, true)
    | none => if hv then return (i, 2 ^ 40, false) else return (i, (strIn (memOf q) 100000 a).getD 100000, true)
  | .own _ o => if hv then return (i, 1 + (← below 40), true) else return (i, (strIn q.z 100000 o).getD 100000, true)
  | _ => return (i, 1, false)

def overlaps (a : BitVec 64) (k : Nat) (b : BitVec 64) (n : Nat) : Bool := !clear a k b n

def dropStack (m : Std.HashMap Nat Prov) (off n : Nat) : Std.HashMap Nat Prov :=
  m.fold (fun acc k pv => if overlaps (BitVec.ofNat 64 off) n (BitVec.ofNat 64 k) 8 then acc else acc.insert k pv) {}

def junk (w : Width) : R Nat := do
  if w == .w && (← below 2) == 0 then return (← below (2 ^ 32)) * 2 ^ 32
  return 0

def noneLeft (vs : List Got) (js : List (Nat × Nat)) : Back → Bool
  | .into _ s => sizeN vs js s == 0
  | _ => false

def dealValue (vs : List Got) (js : List (Nat × Nat)) (pe : List Prov) : Back → R (BitVec 64 × Prov)
  | .any => return (BitVec.ofNat 64 (← anyVal 64), .plain)
  | .same i => return (match argAt vs i with | .val (.x v) => v | .val (.w v) => v.setWidth 64 | .own _ o => o, pe.getD i .plain)
  | .is _ s => return (BitVec.ofNat 64 (sizeN vs js s), .plain)
  | .upTo w s => do
    let n := sizeN vs js s
    return (BitVec.ofNat 64 ((← match ← below 4 with | 0 => pure n | 1 => pure 0 | _ => below (n + 1)) + (← junk w)), .plain)
  | .between w a b => do
    let (lo, hi) := (sizeN vs js a, sizeN vs js b)
    return (BitVec.ofNat 64 ((← match ← below 4 with | 0 => pure hi | 1 => pure lo | _ => (do return lo + (← below (hi - lo + 1)))) + (← junk w)), .plain)
  | .signed w s => do
    let n := min (sizeN vs js s) (2 ^ (w.bits - 1) - 1)
    return (BitVec.ofNat 64 (← match ← below 4 with | 0 => pure (2 ^ w.bits - 1) | 1 => pure n | _ => below (n + 1)), .plain)
  | .inside i s => do
    if (← below 3) == 0 || sizeN vs js s == 0 then return (0#64, pe.getD i .plain)
    let a := match argAt vs i with | .val (.x v) => v | _ => 0#64
    return (a + BitVec.ofNat 64 (← match ← below 4 with | 0 => pure (sizeN vs js s - 1) | _ => below (sizeN vs js s)), pe.getD i .plain)
  | .into i s => do
    let a := match argAt vs i with | .val (.x v) => v | _ => 0#64
    return (a + BitVec.ofNat 64 (← match ← below 4 with | 0 => pure (sizeN vs js s - 1) | _ => below (sizeN vs js s)), pe.getD i .plain)
  | .fresh _ => do
    if (← below 4) == 0 then return (0#64, .deep)
    return (BitVec.ofNat 64 (0x300000000000 + (← below 4096) * 0x1000000), .deep)

def dealStep (hv : Bool) (pc up : Nat) (D : Deal) (vs : List Got) (pe : List Prov) (q : Mach) : R (BitVec 64 × Prov × Mach) := do
  let mut q := q
  let mut vs := vs
  let mut pe := pe
  let given := vs
  for (j, o, w) in D.cells do
    match argAt given j with
    | .val (.x a) =>
      let l : Pull := match w with | .w => ⟨.w, false, .w⟩ | .x => ⟨.x, false, .x⟩
      let a := a + BitVec.ofNat 64 o
      let v ← pulled hv q l a
      let vp := provLoad q l a
      q := q.say ⟨pc, a, l.mw.bytes, false, pe.getD j .plain, D.name, true⟩
      vs := vs ++ [.val (Val.mk w (of64 w v))]
      pe := pe ++ [vp]
    | _ => q := { q with tr := q.tr.push ⟨pc, 0#64, 2 ^ 63, false, .buf 0, s!"{D.name} reads values behind an address of the own frame", false⟩ }
  let ends_ ← D.strs.mapM (textEnd hv q vs)
  let js := ends_.map fun (i, j, _) => (i, j)
  let M := memOf q
  for (i, _, ok) in ends_ do
    if !ok then q := { q with tr := q.tr.push ⟨pc, 0#64, 2 ^ 63, false, .buf 0, s!"the text that argument {i} of {D.name} points to has no known end", false⟩ }
  let off (p : Span) : BitVec 64 := BitVec.ofNat 64 (sizeN vs js p.off)
  let on (p : Span) : Bool := p.when_.ev M q.z vs && !(p.null && (argAt vs p.at_).isNull)
  let mut slip : Option Slip := none
  for p in D.spans do
    let n := lenN vs js p
    if on p && n > 0 then
      match argAt vs p.at_ with
      | .val (.x a) => do
        q := q.say ⟨pc, a + off p, n, p.wr, pe.getD p.at_ .plain, D.name, true⟩
        if p.wr && tabHit q (a + off p) n then q := { q with tr := q.tr.push ⟨pc, 0#64, 2 ^ 63, true, .buf 0, s!"{D.name} is asked to write into a place that has to keep its value", true⟩ }
      | .own size o =>
        let o := o + off p
        if !hv && slip.isNone then
          if o.toNat + n > size || !(p.wr || allIn q.z (min n 100000) o) then slip := some ⟨p.wr, o, n⟩
      | _ => q := { q with tr := q.tr.push ⟨pc, 0#64, 2 ^ 63, p.wr, .buf 0, if D.gone then s!"{D.name} is reached" else s!"{D.name} is given a number as a pointer", false⟩ }
  for (i, j) in D.apart do
    match D.spans[i]?, D.spans[j]? with
    | some a, some b =>
      let (n, m) := (lenN vs js a, lenN vs js b)
      if on a && on b then
        match argAt vs a.at_, argAt vs b.at_ with
        | .val (.x x), .val (.x y) =>
          if overlaps (x + off a) n (y + off b) m then
            q := { q with tr := q.tr.push ⟨pc, 0#64, 2 ^ 63, true, .buf 0, s!"{D.name} is given two buffers that overlap", true⟩ }
        | .own _ x, .own _ y => if overlaps (x + off a) n (y + off b) m then slip := some ⟨true, x + off a, 2 ^ 63⟩
        | _, _ => pure ()
    | _, _ => pure ()
  if let some i := D.frees then
    match argAt vs i with
    | .val (.x a) => if a != 0#64 then
        if q.blocks.any (·.1 == a) then q := { q with blocks := q.blocks.map fun b => if b.1 == a then (0#64, 0) else b }
        else
          let own := match pe.getD i .plain with | .buf b => q.sites.length > 0 && b ≥ q.bArg | _ => false
          q := { q with tr := q.tr.push ⟨pc, 0#64, 2 ^ 63, true, .buf 0, if own then s!"{D.name} is given a pointer that is no living block" else s!"{D.name} is given a pointer that is not known to come from malloc", own⟩ }
    | _ => slip := some ⟨true, 0#64, 2 ^ 63⟩
  if slip.isSome then return (0#64, .plain, { q with halt := some slip })
  if D.gone || noneLeft vs js D.back then return (0#64, .plain, { q with halt := some none })
  let text := if hv then none else D.printed M q.z vs
  let (r0, rp0) ← match text with
    | some l => (do return (BitVec.ofNat 64 (l.length + (← junk .w)), .plain))
    | none => dealValue vs js pe D.back
  let mut r := r0
  let mut rp := rp0
  if let .fresh sz := D.back then
    let n := sizeN vs js sz
    if r.toNat + n ≥ 2 ^ 64 then r := 0#64
    if let some k := q.sites.idxOf? pc then
      q := { q with blocks := q.blocks.set! k (if r == 0#64 then (0#64, 0) else (r, n)) }
      rp := .buf (q.bArg + 2 * k)
  let s ← rnd
  if hv then return (r, rp, q)
  if let some l := text then
    if let some w := (D.writes M q.z vs r)[0]? then
      let l := (if w.2.1 == 0 then [] else l.take (w.2.1 - 1) ++ [0#8]).toArray
      match w.1 with
      | .own _ o =>
        let z := q.z
        q := { q with
          z := fun x => match l[(x - o).toNat]? with | some b => some b | none => z x
          stackWritten := dropStack q.stackWritten o.toNat l.size }
      | .val (.x a) =>
        q := { q with
          w := (List.range l.size).foldl (fun w i => w.insert (UInt64.ofNat (a + BitVec.ofNat 64 i).toNat) (UInt8.ofNat (l[i]!).toNat)) q.w
          fields := q.fields.filter fun (p, _, _) => !overlaps a l.size p 8
          written := q.written.fold (fun m k pv => if overlaps a l.size (BitVec.ofNat 64 k.toNat) 8 then m else m.insert k pv) {} }
      | _ => pure ()
    return (r, rp, q)
  if D.prints then q := { q with vague := q.vague <|> some q.tr.size }
  let ws := D.writes M q.z vs r
  let az (x : BitVec 64) : BitVec 8 := BitVec.ofNat 8 (mixH (UInt64.ofNat x.toNat) s >>> 9).toNat
  if ws.any fun w => match w with | (.own _ _, _, _) => true | _ => false then
    let z := q.z
    let sw := ws.foldl (fun sw w => match w with | (.own _ o, k, _) => dropStack sw o.toNat k | _ => sw) q.stackWritten
    q := { q with
      z := fun x => match ws.find? (ownHit x) with
        | some (.own _ o, _, f) => if Nat.blt (x - o).toNat f then some (az (x + BitVec.ofNat 64 up)) else (z x).map fun _ => az (x + BitVec.ofNat 64 up)
        | _ => z x
      stackWritten := sw }
  if !D.tidy then return (r, rp, { q with seed := s, w := {}, fields := #[], written := {} })
  for w in ws do
    if let (.val (.x a), k, _) := w then
      q := { q with
        w := (List.range (min k 2048)).foldl (fun w i => let x := UInt64.ofNat (a + BitVec.ofNat 64 i).toNat; w.insert x (mixH x s >>> 9).toUInt8) q.w
        fields := q.fields.filter fun (p, _, _) => !overlaps a k p 8
        written := q.written.fold (fun m key pv => if overlaps a k (BitVec.ofNat 64 key.toNat) 8 then m else m.insert key pv) {} }
  return (r, rp, q)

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
      (q.say ⟨pc, a, l.mw.bytes, false, ap, "", true⟩)
  | .store pc mw a w v :: t, n, ρ, pe, q =>
    let ap := provE pe a
    let a := a.ev ρ .x
    let q := writeAt q mw a (zx w (v.ev ρ w))
    let written := if mw == .x then q.written.insert (UInt64.ofNat a.toNat) (provStore pe v)
      else q.written.erase (UInt64.ofNat (a.toNat - a.toNat % 8))
    let q := { q with fields := q.fields.filter fun (p, _, _) => !overlapBytes a mw.bytes p, written := written }
    let q := if tabHit q a mw.bytes then { q with tr := q.tr.push ⟨pc, 0#64, 2 ^ 63, true, .buf 0, "a store into a place that has to keep its value", true⟩ } else q
    goMoves hv t n ρ pe (q.say ⟨pc, a, mw.bytes, true, ap, "", true⟩)
  | .ask _ _ :: t, n, ρ, pe, q => do
    let r ← anyVal 64 q.near
    let d ← anyVal 64 q.near
    let s ← rnd
    goMoves hv t (n + 2) ((ρ.set n (.x (BitVec.ofNat 64 r))).set (n + 1) (.x (BitVec.ofNat 64 d)))
      ((pe.set n .deep).set (n + 1) .plain) { q with seed := s, w := {}, fields := #[], made := true, written := {} }
  | .live pc a :: t, n, ρ, pe, q =>
    let v := (a.ev ρ .x).toNat
    let q := if v < 0x400000 || v ≥ 0x420000 then { q with stray := true } else q
    let q := if a.ev ρ .x == 0#64 then { q with tr := q.tr.push ⟨pc, 0#64, 2 ^ 63, false, .buf 0, "a call through a null pointer", true⟩ } else q
    goMoves hv t n ρ pe q
  | .deal pc g D up as :: t, n, ρ, pe, q => do
    let (r, rp, q) ← dealStep hv pc up D (as.map (Given.ev ρ)) (as.map fun a => match a with | .val _ e => provE pe e | .own _ _ => .plain) q
    let d ← anyVal 64 q.near
    if q.halt.isSome then return (n + 2, ρ, pe, q)
    goMoves hv t (n + 2) ((ρ.set n (.x r)).set (n + 1) (.x (BitVec.ofNat 64 d))) ((pe.set n rp).set (n + 1) .plain) q
  | .fop w g as :: t, n, ρ, pe, q =>
    goMoves hv t (n + 1) (ρ.set n (Val.mk w (fopT w g (argVals ρ as)))) (pe.set n .plain) q
  | .free :: t, n, ρ, pe, q => do
    goMoves hv t (n + 1) (ρ.set n (.x (BitVec.ofNat 64 (← anyVal 64 q.near)))) (pe.set n .deep) { q with made := true }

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
    let v ← if hv then (do return BitVec.ofNat w.bits (← anyVal w.bits q.near)) else pure (noCalls.t w g (argVals ρ as))
    goBody hv rw k (n + 1) (ρ.set n (Val.mk w v)) (pe.set n .plain) q
  | .callP w g as k, n, ρ, pe, q => do
    if g < outBase then
      if hv then goBody hv rw k (n + 1) (ρ.set n (Val.mk w (BitVec.ofNat w.bits (← anyVal w.bits q.near)))) (pe.set n .plain) q else return (.stuck none, q)
    else
      match as with
      | [(_, a), (_, .lit pc)] =>
        let l := pullOf w (g - outBase)
        let ap := provE pe a
        let a := a.ev ρ .x
        let v ← pulled hv q l a
        let vp := provLoad q l a
        goBody hv rw k (n + 1) (ρ.set n (Val.mk w (of64 w v))) (pe.set n vp)
          (q.say ⟨pc, a, l.mw.bytes, false, ap, "", true⟩)
      | _ => return (.stuck none, q)
  | .load w off k, n, ρ, pe, q => do
    let v ← match hv, ldW q.z (off.ev ρ .x) w with
      | false, some v => pure (some v)
      | false, none => pure none
      | true, _ => pure (some (BitVec.ofNat w.bits (← anyVal w.bits q.near)))
    match v with
    | some v =>
      let vp := if w == .x then (q.stackWritten.get? (off.ev ρ .x).toNat).getD .deep else .deep
      goBody hv rw k (n + 1) (ρ.set n (Val.mk w v)) (pe.set n vp) q
    | none => return (.stuck (some ⟨false, off.ev ρ .x, bytesOf w⟩), q)
  | .store w size off v k, n, ρ, pe, q =>
    let a := (off.ev ρ .x).toNat
    let sw := dropStack q.stackWritten a (bytesOf w)
    let sw := if w == .x then sw.insert a (provE pe v) else sw
    match hv, stW size q.z (off.ev ρ .x) w (v.ev ρ w) with
    | false, some z => goBody hv rw k n ρ pe { q with z := z, stackWritten := sw }
    | false, none => return (.stuck (if size = 0 then none else some ⟨true, off.ev ρ .x, bytesOf w⟩), q)
    | true, _ => goBody hv rw k n ρ pe { q with stackWritten := sw }
  | .loadN h off k, n, ρ, pe, q => do
    let v ← match hv, ldN q.z (off.ev ρ .x) h with
      | false, some v => pure (some v)
      | false, none => pure none
      | true, _ => pure (some (BitVec.ofNat 32 ((← anyVal 32 q.near) % 2 ^ (8 * nBytes h))))
    match v with
    | some v => goBody hv rw k (n + 1) (ρ.set n (Val.mk .w v)) (pe.set n .deep) q
    | none => return (.stuck (some ⟨false, off.ev ρ .x, nBytes h⟩), q)
  | .storeN h size off v k, n, ρ, pe, q =>
    let sw := dropStack q.stackWritten (off.ev ρ .x).toNat (nBytes h)
    match hv, stN size q.z (off.ev ρ .x) h (v.ev ρ .w) with
    | false, some z => goBody hv rw k n ρ pe { q with z := z, stackWritten := sw }
    | false, none => return (.stuck (some ⟨true, off.ev ρ .x, nBytes h⟩), q)
    | true, _ => goBody hv rw k n ρ pe { q with stackWritten := sw }

def goBlk (hv : Bool) (rw : Width) (b : Blk) (as : List Val) (q : Mach) (ps : List Prov := []) : R (Exit1 × Mach) := do
  let (n, ρ, pe, q) ← goMoves hv b.moves as.length (envOf as) (provOf ps) q
  match q.halt with
  | some (some p) => return (.stuck (some p), q)
  | some none => return (.ret 0, q)
  | none => goBody hv rw b.body n ρ pe q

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
  zeros : Array (BitVec 64 × Nat) := #[]
  data : Array (BitVec 64 × List (BitVec 8)) := #[]
  ghosts : List Nat := []
  sites : List Nat := []
  bArg : Nat := 0
  tabs : Array (BitVec 64 × Nat) := #[]
  words : Array (BitVec 64 × BitVec 64 × Nat) := #[]
  lits : Array Nat := #[]
  fixed : List (Nat × List (BitVec 8)) := []
  deriving Inhabited

def Cx.blocks (c : Cx) : Array (BitVec 64 × Nat) :=
  ((List.range c.sites.length).map fun k => (BitVec.ofNat 64 (natOf (c.as.getD (c.bArg + 2 * k) default)), natOf (c.as.getD (c.bArg + 2 * k + 1) default))).toArray

def Cx.relive (c : Cx) (b : Array (BitVec 64 × Nat)) : Cx :=
  if c.sites.isEmpty then c else
  { c with
    as := c.as.zipIdx.map fun (v, i) => if i < c.bArg then v else
      let (p, n) := b.getD ((i - c.bArg) / 2) (0#64, 0)
      if (i - c.bArg) % 2 == 0 then .x p else .x (BitVec.ofNat 64 n)
    bufs := c.bufs.map fun (i, p, n) => if i < c.bArg || i ≥ c.bArg + 2 * c.sites.length then (i, p, n) else
      let (p, n) := b.getD ((i - c.bArg) / 2) (0#64, 0)
      (i, p, n) }

def poured (q : Mach) (p : BitVec 64) (l : List (BitVec 8)) : Mach :=
  { q with w := (l.zipIdx).foldl (fun w (b, i) => w.insert (UInt64.ofNat (p + BitVec.ofNat 64 i).toNat) b.toNat.toUInt8) q.w }

def startMach (c : Cx) (seed : UInt64) (full : Bool := true) : Mach := Id.run do
  let mut q : Mach := { z := noMem, seed := seed, fields := c.fields, zeros := c.zeros, blocks := c.blocks, sites := c.sites, bArg := c.bArg, tabs := c.tabs, words := c.words, lits := c.lits }
  if full then
    for (p, l) in c.data do q := poured q p l
    for (p, n) in c.zeros do
      if !c.data.any (·.1 == p) then
        let q0 := q
        q := { q with w := (List.range n).foldl (fun w i =>
          let x := UInt64.ofNat (p + BitVec.ofNat 64 i).toNat
          w.insert x (if i + 1 == n then 0 else match byteAt q0 x with | 0 => 65 | b => b)) q.w }
  for (i, l) in c.fixed do
    if let some (_, p, _) := c.bufs.find? (·.1 == i) then q := { poured q p l with hard := q.hard.push (p, l.length) }
  return writeFields (writeFields q c.words) c.fields

def ends (args : List Arg) : List Nat :=
  args.filterMap (fun a => match a.cnt with | .arg j => some j | _ => none) ++
  args.flatMap fun a => a.fields.filterMap fun fs => match fs.cnt with | .arg j => some j | _ => none

def wise (lits : Array Nat) : R Nat := do
  if lits.isEmpty then below 7 else
  let n ← pick lits
  match ← below 4 with
  | 0 => return n
  | 1 => return n + (← pick lits)
  | 2 => return n - 1
  | _ => below (n + 1)

def entry (args : List Arg) (lvl : Nat) (lits : Array Nat := #[]) : R Cx := do
  let cs := ends args
  let mut vals : Array Val := #[]
  let odd ← below 16
  for (a, i) in args.zipIdx do
    let len := match a.cnt with | .none => 1024 | .lit n => a.size * n | .arg _ => a.size * lvl
    let v ← if a.block then pure 0
      else if a.held then (do return 2 ^ 62 + (← rnd).toNat % 2 ^ 62)
      else if a.ghost then pure (lvl + 1)
      else if a.live then (do return 0x40000000 + 64 * (← below 4096))
      else if a.size > 0 && odd == i then pure 0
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
        | 5 | 6 => wise lits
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
  let mut zeros := #[]
  let mut data := #[]
  for (a, i) in args.zipIdx do
    let p := BitVec.ofNat 64 (natOf vals[i]!)
    if a.text then
      if let .arg j := a.cnt then zeros := zeros.push (p, a.size * natOf (vals[j]?.getD default))
    if a.data.length > 0 then
      data := data.push (p, a.data)
      if a.data.getLast? == some 0#8 then zeros := zeros.push (p, a.data.length)
  let mut tabs := #[]
  for (i, p, n) in bufs do
    if (args.toArray[i]?.map (·.tab)).getD false then tabs := tabs.push (p, n)
  let mut words := #[]
  for (a, i) in args.zipIdx do
    if let some j := a.aim then
      let p := BitVec.ofNat 64 (natOf vals[i]!)
      words := words.push (p, BitVec.ofNat 64 (natOf (vals[j]?.getD default)), j)
      tabs := tabs.push (p, 8)
  let ghosts := (args.zipIdx.filter fun (a, _) => a.ghost).map (·.2)
  return { as := vals.toList, bufs := bufs, free := free, provs := provs, fields := fields, fieldMeta := fieldMeta, zeros := zeros, data := data, ghosts := ghosts, tabs := tabs, words := words }


structure Seen where
  stray : Bool := false
  heads : Array (Array (Cx × Array Val))
  met : Array Nat := #[]
  bad : Option (Nat × Cx × Ev × UInt64) := none
  deep : Option (Nat × Bool × Nat) := none
  deepPcs : Array Nat := #[]
  far : Array (Nat × Nat × Int × Int) := #[]
  over : Array (Nat × Int) := #[]
  stuck : Nat := 0
  slip : Option (Cx × Slip × UInt64) := none
  slipMade : Bool := false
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
  let as := c.as.zipIdx.map fun (v, i) =>
    let n := if c.ghosts.contains i then max n 1 else n
    if cs.contains i && !((args.toArray[i]?.map (·.block)).getD false) then (match v with | .w _ => .w (BitVec.ofNat 32 n) | .x _ => .x (BitVec.ofNat 64 n)) else v
  let len (i : Nat) (old : Nat) : Nat := match args.toArray[i]? with
    | some a => match a.cnt with | .arg j => a.size * natOf (as.toArray[j]?.getD default) | _ => old
    | none => match c.fieldMeta.find? (·.1 == i) with
      | some (_, _, fs) => match fs.cnt with | .arg j => fs.size * natOf (as.toArray[j]?.getD default) | _ => old
      | none => old
  let bufs := c.bufs.map fun (i, p, old) => (i, p, len i old)
  { c with as := as, bufs := bufs, zeros := c.zeros.map fun (p, n) => if c.data.any (·.1 == p) then (p, n) else (p, ((bufs.find? fun b => b.2.1 == p).map (·.2.2)).getD n) }

def inside1 (c : Cx) (e : Ev) : Bool :=
  (c.bufs.any fun (i, p, len) => (c.sites.isEmpty || i < c.bArg) && (e.a - p).toNat + e.n ≤ len) || c.free.contains (nearest c e.a).1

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

def litsE : E → List Nat
  | .lit n => [n]
  | .bin _ _ (.lit n) => [n]
  | _ => []

def litsC : Cnd → List Nat
  | .cmp _ _ a b => litsE a ++ litsE b
  | .carry _ a b | .addOv _ a b | .subOv _ a b => litsE a ++ litsE b
  | .not c => litsC c
  | .and a b | .or a b => litsC a ++ litsC b
  | _ => []

def litsP : Prog → List Nat
  | .bind _ r k => (match r with | .sel c _ _ => litsC c | .val (.bin .sub _ (.lit n)) => [n] | .val (.bin .add _ (.lit n)) => [n, 2 ^ 32 - n % 2 ^ 32] | _ => []) ++ litsP k
  | .ite c t f => litsC c ++ litsP t ++ litsP f
  | .callT _ _ _ k | .callP _ _ _ k | .load _ _ k | .store _ _ _ _ k | .loadN _ _ k | .storeN _ _ _ _ k => litsP k
  | _ => []

def litsOf (l : OLifted) : Array Nat :=
  let ns := l.blocks.flatMap fun b => litsP b.body ++ b.moves.flatMap fun m => match m with
    | .bind _ (.sel c _ _) => litsC c
    | .bind _ (.val (.bin .sub _ (.lit n))) => [n]
    | .bind _ (.val (.bin .add _ (.lit n))) => [n, 2 ^ 32 - n % 2 ^ 32]
    | _ => []
  ((ns.flatMap fun n => [n, n + 1]).eraseDups.take 48).toArray

def isSite (D : Deal) : Bool := D.frees.isNone && match D.back with | .fresh _ => true | _ => false

def sitesOf (l : OLifted) : List Nat :=
  l.blocks.flatMap fun b => b.moves.filterMap fun m => match m with | .deal pc _ D _ _ => if isSite D then some pc else none | _ => none

def blockArgs (l : OLifted) (n : Nat) : List Arg :=
  (List.range (sitesOf l).length).flatMap fun k => [{ wd := .x, size := 1, cnt := .arg (n + 2 * k + 1), block := true }, { wd := .x, block := true }]

def drive (l : OLifted) (args : List Arg) (lvls : List Nat) (tries steps : Nat) : R Seen := do
  let mut s : Seen := { heads := (l.blocks.map fun _ => #[]).toArray, met := (l.blocks.map fun _ => 0).toArray }
  let bs := l.blocks.toArray
  let rw := l.o.u.sig.ret
  let sites := sitesOf l
  let lits := litsOf l
  for lvl in lvls do
    for _ in [0:tries] do
      let c0 ← entry args lvl lits
      let mut c := { c0 with sites := sites, bArg := args.length - 2 * sites.length, lits := lits,
                                fixed := (args.zipIdx.filter fun (a, _) => a.fix).map fun (a, i) => (i, a.data) }
      let seed ← rnd
      let mut q : Mach := startMach c seed
      let mut h := 0
      let mut as := c.as.take c.bArg
      let mut ps := c.provs.take c.bArg
      let mut fuel := steps
      s := { s with runs := s.runs + 1 }
      while fuel > 0 do
        fuel := fuel - 1
        if (s.heads[h]!).size < 1500 then s := { s with heads := s.heads.modify h (·.push (c, as.toArray)) }
        else
          let k ← below (s.met[h]! + 1)
          if k < 1500 then s := { s with heads := s.heads.modify h (·.set! k (c, as.toArray)) }
        s := { s with met := s.met.modify h (· + 1) }
        let (x, q') ← goBlk false rw bs[h]! as { q with tr := #[], vague := q.vague.map fun _ => 0 } ps
        for (e, i) in q'.tr.zipIdx do
          if isDeep c e then
            if s.deep.isNone then s := { s with deep := some (e.pc, e.st, e.n) }
            if !s.deepPcs.contains e.pc then s := { s with deepPcs := s.deepPcs.push e.pc }
          else
            s := note s c e
            let sure := e.sure && !q'.made && !q'.vague.any (· ≤ i)
            if (s.bad.elim true fun b => sure && !b.2.2.1.sure) && !inside1 c e then s := { s with bad := some (lvl, c, { e with sure := sure }, seed) }
        if q'.stray then s := { s with stray := true }
        q := q'
        c := c.relive q'.blocks
        match x with
        | .ret _ => break
        | .stuck p =>
          s := { s with stuck := s.stuck + 1 }
          let made := q'.made || q'.vague.isSome
          if let some p := p then
            if s.slip.isNone || s.slipMade && !made then s := { s with slip := some (c, p, seed), slipMade := made }
            else if s.slipMade == made then s := { s with slip := worse l.o.u.size s.slip (some (c, p, seed)) }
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
  | low (i : Nat)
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
  | null (l r : Lin) (k : Nat)
  deriving DecidableEq, Repr, Inhabited

def Atom.val (c : Cx) (as : Array Val) : Atom → Nat
  | .par i => natOf (as[i]!)
  | .off i b k => match c.bufs.find? (·.1 == b) with
    | some (_, p, _) => (BitVec.ofNat 64 (natOf as[i]! + k) - p).toNat
    | none => 0
  | .neg i => (0#64 - BitVec.ofNat 64 (natOf as[i]!)).toNat
  | .low i => natOf as[i]! % 2 ^ 32
  | .arg j => natOf (c.as[j]?.getD default)

def Lin.val (c : Cx) (as : Array Val) (l : Lin) : Nat := l.ts.foldl (fun s (k, a) => s + k * a.val c as) l.c

def Fact.holds (c : Cx) (as : Array Val) : Fact → Bool
  | .eq l r => l.val c as == r.val c as
  | .le l r => l.val c as ≤ r.val c as
  | .mod l k m => l.val c as % k == m
  | .null l r k => l.val c as == 0 || r.val c as == k

def atomOf (args : List Arg) (ss : Array (Cx × Array Val)) (i : Nat) : Atom := Id.run do
  for (a, b) in args.zipIdx do
    if a.size > 0 then
      let ds : Array Int := ss.map fun ((c, as) : Cx × Array Val) => match c.bufs.find? (·.1 == b) with
          | some (_, p, _) => (BitVec.ofNat 64 (natOf as[i]!) - p).toInt
          | none => 2 ^ 40
      let far : Array Int := if !a.block then ds else ss.map fun ((c, as) : Cx × Array Val) => match c.bufs.find? (·.1 == b) with
          | some (_, p, n) => let d := (BitVec.ofNat 64 (natOf as[i]!) - p).toInt; if d ≥ 0 && d ≤ (n : Int) + 64 then 0 else d
          | none => 2 ^ 40
      let sound := !a.block || (ss.any fun (c, _) => match c.bufs.find? (·.1 == b) with | some (_, p, _) => p != 0#64 | none => false) &&
        ss.all fun ((c, as) : Cx × Array Val) => match c.bufs.find? (·.1 == b) with | some (_, p, _) => p != 0#64 || natOf as[i]! == 0 | none => false
      if sound && far.all fun d => d.natAbs < 2 ^ 27 then
        return .off i b (ds.foldl min 0).natAbs
  let fids : List Nat := match ss[0]? with | some (c, _) => c.fieldMeta.toList.map (·.1) | none => []
  for b in fids do
    let ds : Array Int := ss.map fun ((c, as) : Cx × Array Val) => match c.bufs.find? (·.1 == b) with
        | some (_, p, _) => (BitVec.ofNat 64 (natOf as[i]!) - p).toInt
        | none => 2 ^ 40
    if ds.all fun d => d.natAbs < 2 ^ 27 then
      return .off i b (ds.foldl min 0).natAbs
  for (a, b) in args.zipIdx do
    if a.size > 0 then
      let ds : Array Int := ss.map fun ((c, as) : Cx × Array Val) => match c.bufs.find? (·.1 == b) with
          | some (_, p, _) => (BitVec.ofNat 64 (natOf as[i]!) - p).toInt
          | none => 2 ^ 40
      if (ds.all fun d => 0 ≤ d && d < 2 ^ 38) && 2 * (ds.filter fun d => d < 2 ^ 27).size > ds.size then
        return .off i b 0
  if ss.all (fun (_, as) => natOf as[i]! == 0 || natOf as[i]! ≥ 2 ^ 63) && ss.any (fun (_, as) => natOf as[i]! != 0) then return .neg i
  if ss.any (fun (_, as) => natOf as[i]! ≥ 2 ^ 32) && ss.all fun (_, as) => natOf as[i]! % 2 ^ 32 < 2 ^ 24 then return .low i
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

def strides (ds : Array Int) (d : Int) : Bool := d ≤ 65536 && ds.any (· != d) && ds.all fun v => v % d == 0

def guess (args : List Arg) (k : Nat) (ss : Array (Cx × Array Val)) : List Fact := Id.run do
  if ss.isEmpty then return [.le ⟨[], 1⟩ ⟨[], 0⟩]
  let atoms := (List.range k).map (atomOf args ss)
  let ns := (args.zipIdx.filter fun (a, _) => a.size == 0 && !a.fl).map (·.2)
  let cnts := (ends args).eraseDups
  let sizes := (1 :: args.map (·.size)).filter (· > 0) |>.eraseDups
  let mults : List Nat := (sizes ++ [2, 4, 8, 16, 32, 64]).eraseDups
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
      for (n, y) in args' do
        if allEq y == some c then out := out ++ [mkEq (one' a) (one' n) 0]
    else
      let mut hit := false
      for (n, y) in args' do
        for g in mults do
          if !hit then
            if let some c := allEq (zip x y fun a b => a - (g : Int) * b) then
              if c.natAbs ≤ 4096 && (g == 1 || (match a with | .off _ _ _ => true | _ => false) || cnts.contains (match n with | .arg j => j | _ => 1000)) then
                out := out ++ [mkEq (one' a) (one' n g) c]
                hit := true
                if cnts.contains (match n with | .arg j => j | _ => 1000) then fixed := a :: fixed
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
            for (n, z) in ccols ++ (if args'.length ≤ 5 then args'.filter fun (n, z) => !cnts.contains (match n with | .arg j => j | _ => 1000) && (allEq z).isNone else []) do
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
  if args.any fun a => a.ghost || a.block then
    let mut left := cols.filter fun (a, x) => fixed.contains a && (match a with | .par _ => true | _ => false) && (allEq x).isNone
    while true do
      match left with
      | [] => break
      | (a, x) :: t =>
        left := t
        for (b, y) in t do
          if let some c := allEq (zip x y fun a b => a - b) then
            if c.natAbs ≤ 4096 then out := out ++ [mkEq (one' a) (one' b) c]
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
    for m in [64, 32, 16, 8, 4, 2] do
      if gs % m == 0 && gs != 0 then
        out := out ++ [.mod ⟨one' n, 0⟩ m ((z[0]!).toNat % m)]
        break
  for (b, i) in args.zipIdx do
    if b.block && b.size > 0 && allEq (col (.arg i)) == some 0 then out := out ++ [.eq ⟨one' (.arg i), 0⟩ ⟨[], 0⟩]
    if b.block && b.size > 0 then
      let x := col (.arg i)
      let y := col (.arg (i + 1))
      let some_ := ((x.zip y).filter fun (a, _) => a != 0).map (·.2)
      if some_.size > 0 && some_.size < x.size then
        if let some k := allEq some_ then out := out ++ [.null ⟨one' (.arg i), 0⟩ ⟨one' (.arg (i + 1)), 0⟩ k.toNat]
    if b.block && b.size == 0 then
      let x := col (.arg i)
      if let some c := allEq x then out := out ++ [.eq ⟨one' (.arg i), 0⟩ ⟨[], c.toNat⟩]
      else
        for (n, y) in cols ++ args' do
          let mut hit := false
          for g in (mults ++ [3, 6, 12, 24, 40] : List Nat) do
            if !hit && n != .arg i then
              if let some c := allEq (zip x y fun a b => a - (g : Int) * b) then
                if c.natAbs ≤ 4096 then
                  out := out ++ [mkEq (one' (.arg i)) (one' n g) c]
                  hit := true
  for (n, z) in args' do
    let hi := high z
    if hi ≤ 1024 then out := out ++ [.le ⟨one' n, 0⟩ ⟨[], hi.toNat⟩]
    let lo := low z
    if lo ≥ 1 && lo ≤ 64 && !cnts.contains (match n with | .arg j => j | _ => 1000) then out := out ++ [.le ⟨[], lo.toNat⟩ ⟨one' n, 0⟩]
  let grown := (args.zipIdx.filter fun (b, _) => b.block && b.size == 0).map fun (_, i) => (Atom.arg i, col (.arg i))
  for (a, x) in grown do
    for (n, z) in ccols do
      if a != n then
        for g in sizes do
          let d := low (zip x z fun a n => (g : Int) * n - a)
          if d ≥ 0 && d ≤ 64 then out := out ++ [.le ⟨one' a, d.toNat⟩ ⟨one' n g, 0⟩]
          let d := low (zip x z fun a n => a - (g : Int) * n)
          if d ≥ 0 && d ≤ 64 then out := out ++ [.le ⟨one' n g, d.toNat⟩ ⟨one' a, 0⟩]
  for (a, x) in free do
    for (n, z) in ccols do
      for g in sizes do
        let d := low (zip x z fun a n => (g : Int) * n - a)
        if d ≥ 0 && d ≤ 256 then out := out ++ [.le ⟨one' a, d.toNat⟩ ⟨one' n g, 0⟩]
        let d := low (zip x z fun a n => a - (g : Int) * n)
        if d ≥ 0 && d ≤ 256 then out := out ++ [.le ⟨one' n g, d.toNat⟩ ⟨one' a, 0⟩]
        for ka in [2, 4, 8] do
          if g % ka != 0 then
            let d := low (zip x z fun a n => (g : Int) * n - (ka : Int) * a)
            if d ≥ 0 && d ≤ 8 then out := out ++ [.le ⟨one' a ka, d.toNat⟩ ⟨one' n g, 0⟩]
      for g in mults do
        if !sizes.contains g then
          let d := low (zip x z fun a n => (g : Int) * n - a)
          if d ≥ 0 && d ≤ 256 then out := out ++ [.le ⟨one' a, d.toNat⟩ ⟨one' n g, 0⟩]
    let lo := low x
    if lo ≥ 1 && lo ≤ 64 then out := out ++ [.le ⟨[], lo.toNat⟩ ⟨one' a, 0⟩]
    let hi := high x
    let few := (ss.zip x).filterMap fun ((c, _), v) => if (cnts.all fun j => natOf (c.as[j]?.getD default) ≤ 10) then some v else none
    if hi ≤ 1024 && (cnts.isEmpty || few.any (· == hi)) then out := out ++ [.le ⟨one' a, 0⟩ ⟨[], hi.toNat⟩]
    let gs := x.foldl (fun g v => Nat.gcd g (v - x[0]!).natAbs) 0
    for m in [64, 32, 16, 8, 4, 2] do
      if gs % m == 0 && gs != 0 then
        out := out ++ [.mod ⟨one' a, 0⟩ m ((x[0]!).toNat % m)]
        break
  if free.length ≤ 8 then
    for (a, x) in free do
      for (b, y) in free do
        if a != b then
          for (n, z) in ccols do
            for g in sizes do
              let d := low (zip (zip x y fun a b => a + (g : Int) * b) z fun s n => (g : Int) * n - s)
              if d ≥ 0 && d ≤ 16 then out := out ++ [.le ⟨one' a ++ one' b g, d.toNat⟩ ⟨one' n g, 0⟩]
  if args'.length ≤ 5 then
    for (a, x) in args' do
      for (n, z) in ccols do
        if a != n && (allEq x).isNone then
          let d := low (zip x z fun a n => n - a)
          if d ≥ 0 && d ≤ 64 then out := out ++ [.le ⟨one' a, (min d 1).toNat⟩ ⟨one' n, 0⟩]
  for (a, x) in free do
    for (b, y) in cols do
      if fixed.contains b && (match b with | .par _ => true | _ => false) && (allEq y).isNone then
        let d := low (zip x y fun a b => b - a)
        if d ≥ 0 && d ≤ 256 then out := out ++ [.le ⟨one' a, d.toNat⟩ ⟨one' b, 0⟩]
  for (a, x) in free do
    for (b, y) in free do
      if a != b then
        let ds := zip x y fun a b => b - a
        let d := low ds
        if d ≥ 0 && (d ≤ 256 || strides ds d) then out := out ++ [.le ⟨one' a, d.toNat⟩ ⟨one' b, 0⟩]
  for (a, x) in free do
    for (n, z) in args' do
      if !cnts.contains (match n with | .arg j => j | _ => 1000) then
        let d := low (zip x z fun a n => n - a)
        if d ≥ 0 && d ≤ 2 then out := out ++ [.le ⟨one' a, d.toNat⟩ ⟨one' n, 0⟩]
        let d := low (zip x z fun a n => a - n)
        if d ≥ 0 && d ≤ 2 then out := out ++ [.le ⟨one' n, d.toNat⟩ ⟨one' a, 0⟩]
  let mut left := free
  while true do
    match left with
    | [] => break
    | (a, x) :: t =>
      left := t
      for (b, y) in t do
        for (n, z) in ccols do
          for g in sizes do
            let d := low (zip (zip x y (· + ·)) z fun s n => (g : Int) * n - s)
            if d ≥ 0 && d ≤ 2 then out := out ++ [.le ⟨one' a ++ one' b, d.toNat⟩ ⟨one' n g, 0⟩]
  return out.eraseDups

end A64Safe.OutRow

import A64Safe.OutGuard
import A64Safe.SumMark

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

namespace A64Safe.OutRow

open A64 A64Run A64Run.Plan A64Run.OutPlan A64Run.Emit

instance : Inhabited SBlk := ⟨⟨[], .ret (.lit 0)⟩⟩

structure Bank where
  size : Nat
  on : Array Bool

def Bank.has (b : Bank) (o : BitVec 64) (n : Nat) : Bool := o.toNat + n ≤ b.size && (List.range n).all fun i => b.on[o.toNat + i]?.getD false

def Bank.put (b : Bank) (o : BitVec 64) (n : Nat) : Bank :=
  if o.toNat + n ≤ b.size then { b with on := (List.range n).foldl (fun a i => a.setIfInBounds (o.toNat + i) true) b.on } else b

structure SExit where
  x : Exit1
  q : Mach
  bank : Bank
  broke : List (Why × Nat) := []

def likely (pool : Array Nat) (v : BitVec 64) : R (BitVec 64) := do
  if pool.isEmpty || (← below 3) != 0 then return v
  return BitVec.ofNat 64 (← pick pool)

def reload (pool : Array Nat) (q : Mach) (l : Pull) (a : BitVec 64) : R (BitVec 64 × Mach) := do
  let have_ := (List.range l.mw.bytes).all fun i => q.w.contains (UInt64.ofNat (a + BitVec.ofNat 64 i).toNat)
  if have_ then return (readAt q l a, q)
  let v ← likely pool (← pulled true q l a)
  let q := writeAt q l.mw a v
  return (readAt q l a, q)

def goBeats (pool : Array Nat) (hv : Bool) : List Beat → Nat → Env → ProvEnv → Mach → List (Why × Nat) → R (Nat × Env × ProvEnv × Mach × List (Why × Nat))
  | [], n, ρ, pe, q, bad => return (n, ρ, pe, q, bad)
  | .note pc c :: t, n, ρ, pe, q, bad => goBeats pool hv t n ρ pe q (if c.ok ρ then bad else bad ++ [(c.why, pc)])
  | .move m :: t, n, ρ, pe, q, bad => do
    let (n, ρ, pe, q) ← match hv, m with
      | true, .load pc l a => do
        let at_ := a.ev ρ .x
        let ap := provE pe a
        let (v, q) ← reload pool q l at_
        pure (n + 1, ρ.set n (Val.mk l.wd (of64 l.wd v)), pe.set n (provLoad q l at_), { q with tr := q.tr.push ⟨pc, at_, l.mw.bytes, false, ap, "", true⟩ })
      | true, m => do
        let n0 := n
        let (n, ρ, pe, q) ← goMoves hv [m] n ρ pe q
        let ρ ← match m with
          | .ask _ _ => (do return ρ.set n0 (.x (← likely pool (BitVec.ofNat 64 (natOf (ρ n0))))))
          | _ => pure ρ
        pure (n, ρ, pe, match m with | .bind _ _ | .live _ _ => q | _ => { q with w := {} })
      | false, m => goMoves hv [m] n ρ pe q
    if q.halt.isSome then return (n, ρ, pe, q, bad)
    goBeats pool hv t n ρ pe q bad

def goQ (pool : Array Nat) (hv : Bool) (rw : Width) : Q → Nat → Env → ProvEnv → Mach → Bank → List (Why × Nat) → R SExit
  | .ret e, _, ρ, _, q, b, bad => return ⟨.ret (e.ev ρ rw).toNat, q, b, bad⟩
  | .bind w r k, n, ρ, pe, q, b, bad => goQ pool hv rw k (n + 1) (ρ.set n (Val.mk w (r.ev ρ w))) (pe.set n (provRhs ρ pe r)) q b bad
  | .ite c t f, n, ρ, pe, q, b, bad => if c.ev ρ then goQ pool hv rw t n ρ pe q b bad else goQ pool hv rw f n ρ pe q b bad
  | .jump h as, _, ρ, pe, q, b, bad => return ⟨.jump h (argVals ρ as) (as.map fun (_, e) => provE pe e), q, b, bad⟩
  | .callT w g as k, n, ρ, pe, q, b, bad => do
    let v ← if hv then (do return BitVec.ofNat w.bits (← anyVal w.bits)) else pure (noCalls.t w g (argVals ρ as))
    goQ pool hv rw k (n + 1) (ρ.set n (Val.mk w v)) (pe.set n .plain) q b bad
  | .callP pc w g as k, n, ρ, pe, q, b, bad => do
    if g < outBase then return ⟨.stuck none, q, b, bad ++ [(.callee, pc)]⟩
    match as with
    | [(.w, _), _] => return ⟨.stuck none, q, b, bad ++ [(.callee, pc)]⟩
    | [(_, a), (_, .lit at_)] =>
      let l := pullOf w (g - outBase)
      let ap := provE pe a
      let a := a.ev ρ .x
      let (v, q) ← if hv then reload pool q l a else pure (readAt q l a, q)
      goQ pool hv rw k (n + 1) (ρ.set n (Val.mk w (of64 w v))) (pe.set n (provLoad q l a)) { q with tr := q.tr.push ⟨at_, a, l.mw.bytes, false, ap, "", true⟩ } b bad
    | _ => return ⟨.stuck none, q, b, bad⟩
  | .load pc w size off k, n, ρ, pe, q, b, bad => do
    let o := off.ev ρ .x
    let good := b.has o (widthBytes w)
    let v ← match hv, ldW q.z o w with
      | false, some v => pure v
      | _, _ => (do return BitVec.ofNat w.bits (← anyVal w.bits))
    let bad := if good then bad else bad ++ [(if o.toNat + widthBytes w ≤ size then .raw else .wild, pc)]
    if !good && !hv then return ⟨.stuck (some ⟨false, o, widthBytes w⟩), q, b, bad⟩
    goQ pool hv rw k (n + 1) (ρ.set n (Val.mk w v)) (pe.set n .deep) q b bad
  | .store pc w size off v k, n, ρ, pe, q, b, bad => do
    let o := off.ev ρ .x
    let good := decide (o.toNat + widthBytes w ≤ size)
    let bad := if good then bad else bad ++ [(.wild, pc)]
    if !good && !hv then return ⟨.stuck (some ⟨true, o, widthBytes w⟩), q, b, bad⟩
    let z := if hv then q.z else (stW size q.z o w (v.ev ρ w)).getD q.z
    goQ pool hv rw k n ρ pe { q with z := z } (b.put o (widthBytes w)) bad
  | .loadN pc h size off k, n, ρ, pe, q, b, bad => do
    let o := off.ev ρ .x
    let good := b.has o (nBytes h)
    let v ← match hv, ldN q.z o h with
      | false, some v => pure v
      | _, _ => (do return BitVec.ofNat 32 ((← anyVal 32) % 2 ^ (8 * nBytes h)))
    let bad := if good then bad else bad ++ [(if o.toNat + nBytes h ≤ size then .raw else .wild, pc)]
    if !good && !hv then return ⟨.stuck (some ⟨false, o, nBytes h⟩), q, b, bad⟩
    goQ pool hv rw k (n + 1) (ρ.set n (Val.mk .w v)) (pe.set n .deep) q b bad
  | .storeN pc h size off v k, n, ρ, pe, q, b, bad => do
    let o := off.ev ρ .x
    let good := decide (o.toNat + nBytes h ≤ size)
    let bad := if good then bad else bad ++ [(.wild, pc)]
    if !good && !hv then return ⟨.stuck (some ⟨true, o, nBytes h⟩), q, b, bad⟩
    let z := if hv then q.z else (stN size q.z o h (v.ev ρ .w)).getD q.z
    goQ pool hv rw k n ρ pe { q with z := z } (b.put o (nBytes h)) bad
  | .note pc c k, n, ρ, pe, q, b, bad => goQ pool hv rw k n ρ pe q b (if c.ok ρ then bad else bad ++ [(c.why, pc)])

def goSum (pool : Array Nat) (hv : Bool) (rw : Width) (b : SBlk) (as : List Val) (q : Mach) (ps : List Prov) (bank : Bank) : R SExit := do
  let (n, ρ, pe, q, bad) ← goBeats pool hv b.moves as.length (envOf as) (provOf ps) q []
  if q.halt.isSome then return ⟨.stuck (q.halt.getD none), q, bank, bad⟩
  goQ pool hv rw b.body n ρ pe q bank bad

structure Hop where
  c : Cx
  h : Nat
  as : Array Val
  h' : Nat
  as' : Array Val
  deriving Inhabited

structure Tour where
  seen : Seen
  banks : Array (Array (Cx × Array Val × Array Bool))
  hops : Array (Array Hop)
  broke : List ((Why × Nat) × Cx × UInt64 × List (Nat × BitVec 64 × List (BitVec 8))) := []

def roomFor {α : Type} (l : Array α) (x : α) (most : Nat) (met : Nat) : R (Array α) := do
  if l.size < most then return l.push x
  let k ← below (met + 1)
  return if h : k < l.size then l.set k x else l

def constsOf (s : String) : List Nat :=
  ((s.splitOn ".lit ").tail.filterMap fun t => (t.takeWhile Char.isDigit).toString.toNat?).map fun n =>
    if n ≥ 2 ^ 63 then 2 ^ 64 - n else if n ≥ 2 ^ 31 && n < 2 ^ 32 then 2 ^ 32 - n else n

def litsR (r : Rhs) : List Nat := constsOf (repr r).pretty

def constsC (c : Cnd) : List Nat := constsOf (repr c).pretty

def litsQ : Q → List Nat
  | .ret _ | .jump _ _ => []
  | .bind _ r k => litsR r ++ litsQ k
  | .callT _ _ _ k | .callP _ _ _ _ k | .load _ _ _ _ k | .store _ _ _ _ _ k | .loadN _ _ _ _ k | .storeN _ _ _ _ _ k | .note _ _ k => litsQ k
  | .ite c t f => constsC c ++ litsQ t ++ litsQ f

def litsB (b : SBlk) : List Nat := (b.moves.flatMap fun m => match m with | .move (.bind _ r) => litsR r | _ => []) ++ litsQ b.body

def resize (args : List Arg) (c : Cx) (as : List Val) : Cx :=
  let vals := as.toArray
  let n (j : Nat) : Nat := natOf (vals[j]?.getD default)
  let len (i old : Nat) : Nat := match args.toArray[i]? with
    | some a => match a.cnt with | .arg j => a.size * n j | _ => old
    | none => match c.fieldMeta.find? (·.1 == i) with
      | some (_, _, fs) => match fs.cnt with | .arg j => fs.size * n j | _ => old
      | none => old
  let c' := { c with as := as, bufs := c.bufs.map fun (i, p, old) => (i, p, len i old) }
  if c'.bufs.all fun (_, p, k) => p.toNat + k < 2 ^ 64 then c' else c

def shuffled (args : List Arg) (lits : List Nat) (lvl : Nat) (c : Cx) : R Cx := do
  let cs := (ends args).eraseDups
  let apart := cs.length ≥ 2 && (← below 4) != 0
  let mut as := c.as
  for (a, i) in args.zipIdx do
    if a.size == 0 && !a.fl then
      if cs.contains i then
        if apart then as := as.set i (valOf a.wd (← below (lvl + 3)))
      else if (← below 3) == 0 then
        let v ← pick (0 :: lits).toArray
        as := as.set i (valOf a.wd (v + (← below 3) - 1))
  return resize args c as

def fillText (args : List Arg) (lits : List Nat) (c : Cx) (q : Mach) : R Mach := do
  let mode ← below 5
  if mode < 2 || lits.isEmpty then return q
  let pool := lits.toArray
  let one ← pick pool
  let mut q := q
  for (a, i) in args.zipIdx do
    if a.size > 0 && a.data.isEmpty then
      if let some (_, p, n) := c.bufs.find? (·.1 == i) then
        let mw : Option MemWidth := match a.size with | 1 => some .b | 2 => some .h | 4 => some .w | 8 => some .x | _ => none
        if let some mw := mw then
          for k in [0:min (n / a.size) 48] do
            let v ← match ← below 8 with
              | 0 => rnd
              | 1 => (do return UInt64.ofNat (← below 4))
              | 2 => (do return UInt64.ofNat ((← pick pool) + (← below 10)))
              | _ => if mode == 2 then pure (UInt64.ofNat one) else (do return UInt64.ofNat (← pick pool))
            q := writeAt q mw (p + BitVec.ofNat 64 (k * a.size)) (BitVec.ofNat 64 v.toNat)
  return q

def deepest : Nat := 1048576

def samples (size : Nat) : Nat := max 8 (min 300 (8388608 / (size + 1)))

def tour (l : OLifted) (bs : Array SBlk) (args : List Arg) (lvls : List Nat) (tries steps : Nat) : R Tour := do
  let nb := bs.size
  let mut s : Seen := { heads := Array.replicate nb #[], met := Array.replicate nb 0 }
  let mut banks : Array (Array (Cx × Array Val × Array Bool)) := Array.replicate nb #[]
  let mut hops : Array (Array Hop) := Array.replicate (nb * nb) #[]
  let mut broke : List ((Why × Nat) × Cx × UInt64 × List (Nat × BitVec 64 × List (BitVec 8))) := []
  let size := l.o.u.size
  let lits := (bs.toList.flatMap litsB).eraseDups.take 40
  for lvl in lvls do
    for _ in [0:tries] do
      let c ← shuffled args lits lvl (← entry args lvl)
      let seed ← rnd
      let q0 : Mach := writeFields (← fillText args lits c (startMach c seed)) c.fields
      let mut q : Mach := q0
      let mut h := 0
      let mut as := c.as
      let mut ps := c.provs
      let mut bank : Bank := ⟨size, Array.replicate size false⟩
      let mut fuel := steps
      s := { s with runs := s.runs + 1 }
      while fuel > 0 do
        fuel := fuel - 1
        let arr := as.toArray
        let met := s.met[h]!
        let l1 ← roomFor s.heads[h]! (c, arr) 1200 met
        let l2 ← roomFor banks[h]! (c, arr, bank.on) (samples size) met
        s := { s with heads := s.heads.set! h l1, met := s.met.set! h (met + 1) }
        banks := banks.set! h l2
        let r ← goSum #[] false l.o.u.sig.ret bs[h]! as { q with tr := #[] } ps bank
        for e in r.q.tr do
          if isDeep c e then
            if s.deep.isNone then s := { s with deep := some (e.pc, e.st, e.n) }
          else if s.bad.isNone && !inside1 c e then s := { s with bad := some (lvl, c, e, seed) }
        for b in r.broke do
          if !broke.any (·.1 == b) then
            let initBufs := c.bufs.toList.filterMap fun (i, p, n) =>
              if n == 0 then none else
              some (i, p, (List.range n).map fun k => BitVec.ofNat 8 (byteAt q0 (UInt64.ofNat (p + BitVec.ofNat 64 k).toNat)).toNat)
            broke := broke ++ [(b, c, seed, initBufs)]
        q := r.q
        bank := r.bank
        match r.x with
        | .ret _ | .stuck _ => break
        | .jump h' as' ps' =>
          let k := h * nb + h'
          let l3 ← roomFor hops[k]! ⟨c, h, arr, h', as'.toArray⟩ 300 met
          hops := hops.set! k l3
          h := h'
          as := as'
          ps := ps'
        if fuel == 0 then s := { s with loops := s.loops + 1 }
  return ⟨s, banks, hops, broke⟩

abbrev Reach2 := Lin × Lin

structure Term where
  pos : Lin
  neg : Lin := ⟨[], 0⟩
  ring : Nat := 0
  deriving DecidableEq, Repr, Inhabited

def Term.val (c : Cx) (as : Array Val) (t : Term) : Nat :=
  let v := t.pos.val c as - t.neg.val c as
  if t.ring == 0 then v else min v (t.ring - v)

def fixedT (n : Nat) : Term := { pos := ⟨[], n⟩ }

structure Sketch where
  l : OLifted
  bs : Array SBlk
  s : Study
  spans : Array (List Reach2)
  rank : Array (List Term)
  lits : List Nat := []
  firm : Bool := false

def spanOn (size : Nat) (c : Cx) (as : Array Val) (l : List Reach2) : Bank :=
  l.foldl (fun b (lo, hi) =>
    let a := lo.val c as
    let e := min (hi.val c as) size
    if a < e then { b with on := (List.range (e - a)).foldl (fun x i => x.setIfInBounds (a + i) true) b.on } else b) ⟨size, Array.replicate size false⟩

def runsOf (on : Array Bool) : List (Nat × Nat) := Id.run do
  let mut out := []
  let mut at_ : Option Nat := none
  for i in [0:on.size + 1] do
    let b := on[i]?.getD false
    match at_, b with
    | none, true => at_ := some i
    | some a, false =>
      out := out ++ [(a, i)]
      at_ := none
    | _, _ => pure ()
  return out

def upFrom (on : Array Bool) (s : Nat) : Nat := Id.run do
  for i in [s:on.size] do
    if !(on[i]?.getD false) then return i
  return on.size

def downFrom (on : Array Bool) (e : Nat) : Nat := Id.run do
  let mut i := e
  while i > 0 && (on[i - 1]?.getD false) do i := i - 1
  return i

def spansOf (args : List Arg) (atoms : Array Atom) (ss : Array (Cx × Array Val × Array Bool)) : List Reach2 := Id.run do
  let some (_, _, on0) := ss[0]? | return []
  let size := on0.size
  if size == 0 then return []
  let base := ss.foldl (fun (b : Array Bool) (_, _, on) => (b.zip on).map fun (x, y) => x && y) (Array.replicate size true)
  let fixed := runsOf base
  let k0 (n : Nat) : Lin := ⟨[], n⟩
  let mut out : List Reach2 := fixed.map fun (a, b) => (k0 a, k0 b)
  let starts := ((fixed.map (·.2)) ++ ss.toList.flatMap fun (_, _, on) => (runsOf on).map (·.1)).eraseDups.take 6
  let stops := ((fixed.map (·.1)) ++ ss.toList.flatMap fun (_, _, on) => (runsOf on).map (·.2)).eraseDups.take 6
  let cols : List Atom := atoms.toList ++ (args.zipIdx.filter fun (a, _) => a.size == 0 && !a.fl).map fun (_, j) => .arg j
  for a in cols do
    let xs : Array Int := ss.map fun (c, as, _) => (a.val c as : Int)
    if (allEq xs).isNone then
      for (g : Nat) in [1, 2, 4, 8, 12, 16] do
        for s in starts do
          let ys : Array Int := ss.map fun (_, _, on) => (upFrom on s : Int)
          if (allEq ys).isNone then
            if let some d := allEq ((ys.zip xs).map fun (y, x) => y - (g : Int) * x) then
              if d.natAbs ≤ 4096 && d ≥ 0 then out := out ++ [(k0 s, ⟨[(g, a)], d.toNat⟩)]
            if let some d := allEq ((ys.zip xs).map fun (y, x) => y + (g : Int) * x) then
              if d ≥ 0 && d.natAbs ≤ 2 ^ 20 then out := out ++ [(k0 s, k0 0)]
        for e in stops do
          let ys : Array Int := ss.map fun (_, _, on) => (downFrom on e : Int)
          if (allEq ys).isNone then
            if let some d := allEq ((ys.zip xs).map fun (y, x) => y - (g : Int) * x) then
              if d.natAbs ≤ 4096 && d ≥ 0 then out := out ++ [(⟨[(g, a)], d.toNat⟩, k0 e)]
  return (out.filter fun p => p.2 != k0 0).eraseDups.take 12

def ringOf (ss : Array (Cx × Array Val)) : Atom → Nat
  | .par i => match ss[0]? with
    | some (_, as) => match widOf as[i]! with | .w => 2 ^ 32 | .x => 2 ^ 64
    | none => 2 ^ 64
  | _ => 2 ^ 64

def wraps (args : List Arg) (atoms : Array Atom) (ss : Array (Cx × Array Val)) : List Fact := Id.run do
  if ss.size < 6 then return []
  let nums := (args.zipIdx.filter fun (a, _) => a.size == 0 && !a.fl).map fun (_, j) => Atom.arg j
  let col (a : Atom) : Array Int := ss.map fun (c, as) => (a.val c as : Int)
  let pars := (atoms.toList.map fun a => (a, col a)).filter fun (a, x) => (allEq x).isNone && (match a with | .par _ => true | _ => false)
  let mut out : List Fact := []
  for (a, x) in pars do
    let m := ringOf ss a
    for (b, y) in pars ++ nums.map fun n => (n, col n) do
      if a != b then
        let ds := (y.zip x).map fun (y, x) => y - x
        if (allEq ds).isNone then
          if let some d := allEq (ds.map fun d => d % (m : Int)) then
            if d ≤ 4096 || (m : Int) - d ≤ 4096 then out := out ++ [.mod ⟨[(1, a), (m - 1, b)], d.toNat⟩ m 0]
  return out.take 12

def mend (c : Cx) (as : Array Val) (f : Fact) (not_ : List Nat) : R (Array Val) := do
  match f with
  | .mod l m r =>
    if l.val c as % m == r then return as
    let opts := (l.ts.filter fun (k, a) => k == 1 && (match a.idx with | some i => !not_.contains i | none => false)).toArray
    if opts.isEmpty then return as
    let (_, a) := opts[← below opts.size]!
    let cur := a.val c as
    return setAtom c as a ((cur + r + m - l.val c as % m) % m)
  | _ => solve c as f not_

def moreFacts (lits : List Nat) (args : List Arg) (atoms : Array Atom) (ss : Array (Cx × Array Val)) : List Fact := Id.run do
  if ss.isEmpty then return []
  let nums := (args.zipIdx.filter fun (a, _) => a.size == 0 && !a.fl).map fun (_, j) => Atom.arg j
  let col (a : Atom) : Array Int := ss.map fun (c, as) => (a.val c as : Int)
  let free := (atoms.toList.map fun a => (a, col a)).filter fun (_, x) => (allEq x).isNone
  let ncols := nums.map fun a => (a, col a)
  let low (x : Array Int) : Int := x.foldl min (x[0]!)
  let high (x : Array Int) : Int := x.foldl max (x[0]!)
  let zip (x y : Array Int) (f : Int → Int → Int) : Array Int := (x.zip y).map fun (a, b) => f a b
  let mut out : List Fact := []
  for (a, x) in free ++ ncols do
    if low x == 1 then out := out ++ [.le ⟨[], 1⟩ ⟨one' a, 0⟩]
    for (m : Nat) in [2 ^ 31 - 1, 2 ^ 32 - 1, 2 ^ 63 - 1] do
      if high x ≤ (m : Int) && ss.size > 20 then
        out := out ++ [.le ⟨one' a, 0⟩ ⟨[], m⟩]
        break
    for m in lits do
      if high x ≤ (m : Int) then out := out ++ [.le ⟨one' a, 0⟩ ⟨[], m⟩]
      if m > 0 && m ≤ 2 ^ 20 && low x ≥ (m : Int) then out := out ++ [.le ⟨[], m⟩ ⟨one' a, 0⟩]
    for (m : Nat) in [1, 7, 15, 31, 63, 127, 255, 1023, 65535] do
      if high x ≤ (m : Int) && high x > (m : Int) / 2 && ss.size > 20 then
        out := out ++ [.le ⟨one' a, 0⟩ ⟨[], (high x).toNat⟩, .le ⟨one' a, 0⟩ ⟨[], m⟩]
        break
  for (a, x) in free do
    for (n, z) in ncols do
      let d := low (zip x z fun a n => n - a)
      if d ≥ 0 && d ≤ 64 then out := out ++ [.le ⟨one' a, d.toNat⟩ ⟨one' n, 0⟩]
      if d < 0 && d ≥ -2 then out := out ++ [.le ⟨one' a, 0⟩ ⟨one' n, d.natAbs⟩]
      let d := low (zip x z fun a n => a - n)
      if d ≥ 0 && d ≤ 64 then out := out ++ [.le ⟨one' n, d.toNat⟩ ⟨one' a, 0⟩]
  for (a, x) in free do
    for (b, y) in free do
      if a != b then
        let d := low (zip x y fun a b => b - a)
        if d ≥ 0 && d ≤ 4 then out := out ++ [.le ⟨one' a, d.toNat⟩ ⟨one' b, 0⟩]
  for (a, x) in ncols do
    for (b, y) in ncols do
      if a != b then
        let d := low (zip x y fun a b => b - a)
        if d ≥ 0 && d ≤ 8 then out := out ++ [.le ⟨one' a, d.toNat⟩ ⟨one' b, 0⟩]
  return out.eraseDups

def argued (lits : List Nat) (m : Nat) : Bool := m ≤ 1 || lits.contains m || [8, 16, 31, 32, 63, 64].any fun k => m + 1 == 2 ^ k || m + 2 == 2 ^ k

def twos (m : Nat) : Bool := m != 0 && m &&& (m - 1) == 0

def lessened (d : Nat) : Nat := (List.range 7).foldl (fun a k => if 2 ^ k ≤ d then 2 ^ k else a) 0

def firmly (lits : List Nat) (ss : Array (Cx × Array Val)) (f : Fact) : List Fact := match f with
  | .le ⟨t :: ts, c⟩ ⟨[], m⟩ =>
    if argued lits m || (c ≤ m && argued lits (m - c)) || (twos (m + 1) && ss.any fun (e, as) => (Lin.mk (t :: ts) c).val e as == m) then [f] else []
  | .le ⟨[], m⟩ ⟨t :: ts, c⟩ => if m ≤ 2 || lits.contains m || twos m then [f] else [.le ⟨[], 1⟩ ⟨t :: ts, c⟩]
  | .le ⟨t :: ts, d⟩ r =>
    let vs := ss.map fun (e, as) => ((Lin.mk (t :: ts) d).val e as, r.val e as)
    let top := vs.foldl (fun m p => max m p.2) 0
    let tight := ((vs.filter fun p => p.1 == p.2).map (·.2)).toList.eraseDups
    if 1 < tight.length || vs.isEmpty || vs.all (·.2 == top) then [.le ⟨t :: ts, d⟩ r, .le ⟨t :: ts, lessened d⟩ r].eraseDups
    else if tight == [top] then [] else if d == 1 then [f, .le ⟨t :: ts, 0⟩ r] else [.le ⟨t :: ts, 0⟩ r]
  | f => [f]

def flagged (lits : List Nat) (atoms : Array Atom) (ss : Array (Cx × Array Val)) : List Fact := Id.run do
  if ss.size < 6 then return []
  let pars := (atoms.toList.filter fun a => match a with | .par _ => true | _ => false).map fun a => (a, ss.map fun (c, as) => a.val c as)
  let most (l : Array Nat) : Nat := l.foldl max 0
  let mut out : List Fact := []
  for (a, x) in pars do
    let m := ringOf ss a
    if most x ≤ m - 2 then out := out ++ [.le ⟨one' a, 0⟩ ⟨[], m - 2⟩]
    if most x == 1 && x.contains 0 then
      for (b, y) in pars do
        if a != b then
          let on (v : Nat) : Nat := most (((x.zip y).filter fun p => p.1 == v).map (·.2))
          let (m0, m1) := (on 0, on 1)
          if max m0 m1 ≤ 2 ^ 20 && (lits.contains m0 || lits.contains m1) then
            if m1 < m0 then out := out ++ [.le ⟨[(1, b), (m0 - m1, a)], 0⟩ ⟨[], m0⟩]
            else if m0 < m1 then out := out ++ [.le ⟨one' b, 0⟩ ⟨[(m1 - m0, a)], m0⟩]
  return out

structure Verd where
  broke : List (Why × Nat) := []
  bad : Option Ev := none
  lost : List (Nat × Fact × Option Fact) := []
  dry : List (Nat × Reach2) := []
  stay : Option (Nat × Nat) := none

def lexBelow : List Nat → List Nat → Bool
  | a :: s, b :: t => a < b || (a == b && lexBelow s t)
  | _, _ => false

def shaken (k : Sketch) (c : Cx) : R Cx := do
  let c ← match ← below 6 with
    | 0 => do shuffled k.s.args k.lits (← pick #[60, 300, 3000]) (sized k.s.args c (← below 3000))
    | 1 | 2 => do shuffled k.s.args k.lits (← below 12) c
    | 3 => do
      let n ← if (← below 2) == 0 then anyVal 32 else (do return 2 ^ 32 - 1 - (← below 4))
      let c' := sized k.s.args c n
      pure (if c'.bufs.all (fun (_, p, n) => p.toNat + n < 2 ^ 64) then c' else c)
    | _ => pure c
  let cs := ends k.s.args
  let mut as := c.as
  if (← below 3) == 0 then
    for (a, i) in k.s.args.zipIdx do
      if a.size == 0 && !a.fl && !cs.contains i then
        if (← below 2) == 0 then
          let v ← match ← below 4 with
            | 0 => pure ((← pick (0 :: k.lits).toArray) + (← below 3))
            | 1 => pure ((← pick (0 :: k.lits).toArray) - 1)
            | _ => anyVal (match a.wd with | .w => 32 | .x => 64)
          as := as.set i (valOf a.wd v)
  return { c with as := as }

def follow (args : List Arg) (atoms : Array Atom) (c c' : Cx) (as : Array Val) : Array Val :=
  (atoms.toList.zipIdx.filter fun (a, _) => match a with | .par _ => true | _ => false).foldl (fun as (_, i) =>
    match (args.zipIdx.filter fun (a, _) => a.size == 0 && !a.fl).find? fun (_, j) =>
      natOf as[i]! == natOf (c.as[j]?.getD default) && natOf as[i]! > 12 with
    | some (_, j) => as.set! i (valOf (widOf as[i]!) (natOf (c'.as[j]?.getD default)))
    | none => as) as

def tiny (k : Sketch) (h : Nat) (fs : List Fact) : R (Option (Cx × Array Val)) := do
  let (c, as0) ← pick k.s.seen[h]!
  let most ← pick #[2, 3, 4, 6]
  let top := (← below 3) == 0
  let mut vals := c.as
  for (a, i) in k.s.args.zipIdx do
    if a.size == 0 && !a.fl then
      let v ← if (← below 8) == 0 then pick (0 :: k.lits).toArray else if top && (← below 2) == 0 then (do return 2 ^ 32 - 1 - (← below most)) else below most
      vals := vals.set i (valOf a.wd v)
  let c := resize k.s.args c vals
  if h == 0 then return some (c, c.as.toArray)
  let mut as := as0
  for a in k.s.atoms[h]! do
    let g ← match a with
      | .off _ _ _ => pick #[1, 2, 4, 8]
      | _ => pick #[1, 1, 1, 1, 2, 4]
    let near := (k.s.args.zipIdx.filterMap fun (a, i) => if a.size == 0 && !a.fl then some (natOf (vals[i]?.getD default)) else none).toArray
    let v ← if near.isEmpty || (← below 3) != 0 then (do return g * (← below most)) else (do return (← pick near) - (← below most))
    as := setAtom c as a v
  let mut hit : List Nat := []
  for _ in [0:4] do
    for f in fs do
      if !f.holds c as then
        let old := as
        as ← mend c as f hit
        for i in [0:as.size] do if natOf as[i]! != natOf old[i]! then hit := i :: hit
    if fs.all (·.holds c as) then return some (c, as)
    if (← below 2) == 0 then hit := []
  return none

def gen2 (k : Sketch) (h : Nat) (fs : List Fact) : R (Option (Cx × Array Val)) := do
  let pool := k.s.seen[h]!
  if pool.isEmpty then return none
  if (← below 2) == 0 then
    for _ in [0:6] do
      if let some r ← tiny k h fs then return some r
  for _ in [0:6] do
    let (c, as0) ← pick pool
    let c' ← shaken k c
    if h == 0 then return some (c', c'.as.toArray)
    let as := follow k.s.args k.s.atoms[h]! c c' as0
    let s := { k.s with seen := #[#[(c', as)]], atoms := #[k.s.atoms[h]!] }
    let mut as := as
    let ats := k.s.atoms[h]!
    if !ats.isEmpty then
      let mut hit : List Nat := []
      for _ in [0:← below 4] do
        let a ← pick ats
        as := setAtom c' as a (← newVal s c' as a)
        hit := (a.idx.getD 0) :: hit
      if (← below 6) == 0 then
        let a ← pick ats
        if let .par i := a then
          as := as.set! i (valOf (widOf as[i]!) ((match widOf as[i]! with | .w => 2 ^ 32 | .x => 2 ^ 64) - 1 - (← pick #[0, 0, 1, 2, 3, 7])))
          hit := i :: hit
      let les := (fs.filterMap fun f => match f with | .le l r => some (Fact.eq l r) | _ => none).toArray
      if !les.isEmpty then
        for _ in [0:← below 3] do
          let old := as
          let near := match ← pick les with
            | .eq ⟨ts, c⟩ r => fun d => Fact.eq ⟨ts, c + d⟩ r
            | f => fun _ => f
          as ← solve c' as (near (← pick #[0, 0, 0, 1, 2, 3])) []
          for i in [0:as.size] do if natOf as[i]! != natOf old[i]! then hit := i :: hit
      for _ in [0:3] do
        for f in fs do
          if !f.holds c' as then as ← mend c' as f hit
    if fs.all (·.holds c' as) then return some (c', as)
  gen k.s h fs

def spoil (c : Cx) (as : Array Val) (atoms : Array Atom) (s : Study) (f : Fact) : R (Array Val) := do
  let d ← pick #[1, 1, 1, 2, 3, 7, 40, 5000]
  match f with
  | .le l r => solve c as (.eq l ⟨r.ts, r.c + d⟩) []
  | .null _ r k => solve c as (.eq r ⟨[], k + d⟩) []
  | .eq l r => if (← below 2) == 0 then solve c as (.eq l ⟨r.ts, r.c + d⟩) [] else solve c as (.eq ⟨l.ts, l.c + d⟩ r) []
  | .mod l _ _ =>
    let own := (l.ts.filterMap fun (_, a) => if a.idx.isSome then some a else none).toArray
    if own.isEmpty then return as
    let a ← pick own
    return setAtom c as a (← newVal s c as a)

def genOut (k : Sketch) (h : Nat) (fs outs : List Fact) : R (Option (Cx × Array Val)) := do
  if outs.isEmpty then return none
  for _ in [0:3] do
    let some (c, as0) ← gen2 k h fs | return none
    if outs.any fun f => !f.holds c as0 then return some (c, as0)
    let f ← pick outs.toArray
    let mut as ← spoil c as0 k.s.atoms[h]! k.s f
    let mut hit := (List.range as.size).filter fun i => natOf as[i]! != natOf as0[i]!
    for _ in [0:3] do
      for g in fs do
        if !g.holds c as then
          let old := as
          as ← mend c as g hit
          for i in [0:as.size] do if natOf as[i]! != natOf old[i]! then hit := i :: hit
    if !f.holds c as && fs.all (·.holds c as) then return some (c, as)
  return none

def trialS (k : Sketch) (h : Nat) (fs : List Fact) (outs : List Fact := []) : R (Option (Verd × Cx × Array Val)) := do
  let some (c, as) ← (if outs.isEmpty then gen2 k h fs else genOut k h fs outs) | return none
  let ps := if h == 0 then c.provs else provsOfAtoms k.s.atoms[h]!
  let q0 : Mach := startMach c (← rnd)
  let size := k.l.o.u.size
  let r ← goSum k.lits.toArray true k.l.o.u.sig.ret k.bs[h]! as.toList q0 ps (spanOn size c as k.spans[h]!)
  let bad := r.q.tr.find? fun e => !isDeep c e && !inside1 c e
  match r.x with
  | .jump h' as' _ =>
    let as' := as'.toArray
    let soft (f : Fact) : Option Fact := (weaker c as' f).bind fun g => if k.firm then (firmly k.lits #[] g).head? else some g
    let lost := (k.s.facts[h']!.filter fun f => !f.holds c as').map fun f => (h', f, soft f)
    let dry := (k.spans[h']!.filter fun (lo, hi) =>
      let a := lo.val c as'
      let e := hi.val c as'
      a < e && (e > size || (List.range (e - a)).any fun i => !(r.bank.on[a + i]?.getD false))).map fun p => (h', p)
    let down := lexBelow (k.rank[h']!.map (·.val c as')) (k.rank[h]!.map (·.val c as))
    return some (⟨r.broke, bad, lost, dry, if down then none else some (h, h')⟩, c, as)
  | _ => return some (⟨r.broke, bad, [], [], none⟩, c, as)

def settleFacts (k : Sketch) (rounds tries : Nat) : R Sketch := do
  let mut k := k
  for _ in [0:rounds] do
    let mut any := false
    for h in List.range k.bs.size do
      for _ in [0:tries] do
        if let some (t, _) ← trialS k h k.s.facts[h]! then
          if !t.lost.isEmpty || !t.dry.isEmpty then
            any := true
            k := { k with
              s := { k.s with facts := t.lost.foldl (fun fs (h, f, g) => fs.modify h fun l => ((l.filter (· != f)) ++ g.toList).eraseDups) k.s.facts }
              spans := t.dry.foldl (fun sp (h, p) => sp.modify h fun l => l.filter (· != p)) k.spans }
    if !any then break
  return k

def heirs (b : SBlk) : List Nat := ((jumpEs b.strip.body).map (·.1)).eraseDups

def reach1 (next : Nat → List Nat) (n : Nat) (from_ : List Nat) : List Nat := Id.run do
  let mut seen : List Nat := []
  let mut work := from_
  for _ in [0:n * n + n] do
    match work with
    | [] => break
    | x :: t =>
      work := t
      if !seen.contains x then
        seen := x :: seen
        work := work ++ next x
  return seen

def termsFor (args : List Arg) (atoms : Array Atom) (pool : Array (Cx × Array Val)) (facts : List Fact) (tops : List Nat) : List Term := Id.run do
  let nums := (args.zipIdx.filter fun (a, _) => a.size == 0 && !a.fl).map fun (_, j) => Atom.arg j
  let pars := atoms.toList
  let raw := (List.range atoms.size).map Atom.par
  let sizes := (1 :: args.map (·.size)).filter (· > 0) |>.eraseDups
  let moves (l : Lin) : Bool := l.ts.any fun (_, a) => pars.contains a
  let mut out : List (Lin × Lin) := []
  for a in pars do out := out ++ [⟨⟨one' a, 0⟩, ⟨[], 0⟩⟩]
  for f in facts do
    if let .le l r := f then
      if moves l && !r.ts.isEmpty then out := out ++ [⟨r, l⟩]
  for a in pars do
    if let .off _ b _ := a then
      if let some x := args[b]? then
        match x.cnt with
        | .arg j => out := out ++ [⟨⟨one' (.arg j) x.size, 0⟩, ⟨one' a, 0⟩⟩]
        | .lit n => out := out ++ [⟨⟨[], x.size * n⟩, ⟨one' a, 0⟩⟩]
        | .none => pure ()
  for n in nums do
    for a in pars do
      for g in sizes do out := out ++ [⟨⟨one' n g, 0⟩, ⟨one' a, 0⟩⟩]
  for a in pars do
    for b in pars do
      if a != b then out := out ++ [⟨⟨one' a, 0⟩, ⟨one' b, 0⟩⟩]
  for a in pars do
    let hi : Nat := pool.foldl (fun (m : Nat) (c, as) => max m (a.val c as)) 0
    if hi ≤ 2 ^ 20 then
      for t in (tops.filter (hi ≤ ·)).take 5 do out := out ++ [⟨⟨[], t⟩, ⟨one' a, 0⟩⟩]
  for i in raw do
    if !pars.contains i then
      if let .par i := i then out := out ++ [⟨⟨[(1, .neg i)], 0⟩, ⟨[], 0⟩⟩, ⟨⟨[(1, .par i)], 0⟩, ⟨[], 0⟩⟩]
    else if let .par i := i then out := out ++ [⟨⟨[(1, .neg i)], 0⟩, ⟨[], 0⟩⟩]
  let turned := raw.filterMap fun i =>
    let m := ringOf pool i
    if pool.any (fun (c, as) => m ≤ 2 * i.val c as) then some { pos := ⟨one' i, 0⟩, ring := m } else none
  return (out.map fun (p, n) => { pos := p, neg := n }).eraseDups ++ turned

structure Climb where
  hops : Array (Array Hop)
  nb : Nat
  terms : Array (Array Term)
  skip : List (Nat × Term)
  src : Array (Array (Array Nat)) := #[]
  dst : Array (Array (Array Nat)) := #[]

def Climb.ready (k : Climb) : Climb :=
  let on (k' : Nat) (h : Nat) (f : Hop → Cx × Array Val) : Array (Array Nat) :=
    let l := (k.hops[k']!).take 90
    if l.isEmpty then #[] else (k.terms[h]!).map fun t => l.map fun p => let (c, as) := f p; t.val c as
  { k with
    src := (Array.range (k.nb * k.nb)).map fun e => on e (e / k.nb) fun p => (p.c, p.as)
    dst := (Array.range (k.nb * k.nb)).map fun e => on e (e % k.nb) fun p => (p.c, p.as') }

def Climb.le (k : Climb) (h h' i j : Nat) : Bool :=
  let e := h * k.nb + h'
  if (k.hops[e]!).isEmpty then true else ((k.src[e]!)[i]!.zip (k.dst[e]!)[j]!).all fun (a, b) => b ≤ a

def Climb.lt (k : Climb) (h h' i j : Nat) : Bool :=
  let e := h * k.nb + h'
  if (k.hops[e]!).isEmpty then false else ((k.src[e]!)[i]!.zip (k.dst[e]!)[j]!).all fun (a, b) => b < a

def assign (k : Climb) (next : Nat → List Nat) : Nat → List Nat → List (Nat × Nat) → Option (List (Nat × Nat))
  | 0, _, _ => none
  | _ + 1, [], got => some got
  | f + 1, h :: rest, got =>
    let fits (i : Nat) : Bool := got.all fun (g, u) => (!(next h).contains g || k.le h g i u) && (!(next g).contains h || k.le g h u i)
    let self (i : Nat) : Bool := !(next h).contains h || k.le h h i i
    let l := (List.range (k.terms[h]!).size).filter fun i => self i && fits i && !k.skip.contains (h, (k.terms[h]!)[i]!)
    (l.take (if rest.length + got.length < 5 then 10 else 5)).foldl (fun (r : Option (List (Nat × Nat))) i => match r with
      | some r => some r
      | none => assign k next f rest ((h, i) :: got)) none

def rankFrom (k : Climb) : Nat → List Nat → (Nat → List Nat) → Option (List (Nat × List Term))
  | 0, _, _ => none
  | f + 1, hs, next => Id.run do
    let within (h : Nat) : List Nat := (next h).filter hs.contains
    let group (h : Nat) : List Nat := let r := reach1 within hs.length (within h); if r.contains h then hs.filter fun g => r.contains g && (reach1 within hs.length (within g)).contains h else [h]
    let mut order : List (List Nat) := []
    let mut left := hs
    for _ in [0:hs.length] do
      match left.find? fun h => let c := group h; c.all fun x => (within x).all fun g => c.contains g || !left.contains g with
      | none => break
      | some h =>
        let c := group h
        order := order ++ [c]
        left := left.filter fun x => !c.contains x
    if !left.isEmpty then return none
    let mut out : List (Nat × List Term) := []
    for (c, i) in order.zipIdx do
      let loop := c.any fun h => (within h).any c.contains
      if !loop then out := out ++ c.map fun h => (h, [fixedT i])
      else
        let inC (h : Nat) : List Nat := (within h).filter c.contains
        let mut found : Option (List (Nat × List Term)) := none
        for r in c do
          if found.isNone then
            for t in [0:(k.terms[r]!).size] do
              if found.isNone && !k.skip.contains (r, (k.terms[r]!)[t]!) && (inC r).all (fun g => g != r || k.le r r t t) then
                let ord := (reach1 inC c.length [r]).reverse.filter (· != r)
                if let some got := assign k inC (c.length + 1) ord [(r, t)] then
                  let strict (h g : Nat) : Bool := match got.lookup h, got.lookup g with
                    | some a, some b => k.lt h g a b
                    | _, _ => false
                  if c.any fun h => (inC h).any fun g => strict h g then
                    if let some deep := rankFrom k f c fun h => (inC h).filter fun g => !strict h g then
                      found := some (c.map fun h => (h, fixedT i :: (k.terms[h]!)[(got.lookup h).getD 0]! :: (deep.lookup h).getD []))
        match found with
        | none => return none
        | some l => out := out ++ l
    return some out

def padded (l : List (Nat × List Term)) (n : Nat) : Array (List Term) :=
  let d := l.foldl (fun m p => max m p.2.length) 0
  let full := (Array.range n).map fun h => let t := (l.lookup h).getD []; t ++ List.replicate (d - t.length) (fixedT 0)
  let keep := (List.range d).filter fun i => full.any fun t => t[i]? != some (fixedT 0)
  full.map fun t => keep.filterMap fun i => t[i]?

def usedAtoms (f : Fact) : List Atom := match f with
  | .eq l r | .le l r => (l.ts ++ r.ts).map (·.2)
  | .mod l _ _ => l.ts.map (·.2)
  | .null l r _ => (l.ts ++ r.ts).map (·.2)

def Verd.fine (t : Verd) : Bool := t.broke.isEmpty && t.bad.isNone && t.lost.isEmpty && t.dry.isEmpty && t.stay.isNone

def probe (k : Sketch) (h : Nat) (fs outs : List Fact) (n : Nat) : R (Option (Verd × Cx × Array Val)) := do
  let mut met := 0
  for i in [0:n] do
    if i > 40 && met == 0 then return none
    if let some r ← trialS k h fs outs then
      met := met + 1
      if !r.1.fine then return some r
  return none

def cut (k : Sketch) (t : Verd) : Sketch :=
  { k with
    s := { k.s with facts := t.lost.foldl (fun fs (h, f, g) => fs.modify h fun l => ((l.filter (· != f)) ++ g.toList).eraseDups) k.s.facts }
    spans := t.dry.foldl (fun sp (h, p) => sp.modify h fun l => l.filter (· != p)) k.spans }

def Verd.loose (t : Verd) : Bool := t.broke.isEmpty && t.bad.isNone && t.stay.isNone

def without (k : Sketch) (outs : List (Nat × Fact)) : Sketch :=
  { k with s := { k.s with facts := outs.foldl (fun fs (h, f) => fs.modify h fun l => l.filter (· != f)) k.s.facts } }

def attempt : Nat → Sketch → List (Nat × Fact) → Nat → R Sketch
  | 0, k, _, _ => return k
  | n + 1, k, outs, tries => do
    let k' := without k outs
    for h in (outs.map (·.1)).eraseDups do
      let mine := outs.filterMap fun (g, f) => if g == h then some f else none
      if let some (t, _, _) ← probe k' h k'.s.facts[h]! mine tries then
        if t.loose && t.dry.isEmpty then return ← attempt n k (outs ++ t.lost.map fun x => (x.1, x.2.1)).eraseDups tries
        return k
    return k'

def capOf : Fact → Option (Bool × Nat)
  | .le ⟨_ :: _, _⟩ ⟨[], m⟩ => some (true, m)
  | .le ⟨[], m⟩ ⟨_ :: _, _⟩ => some (false, m)
  | _ => none

def thin (k : Sketch) (tries : Nat) (held : List (Nat × Fact) := []) : R Sketch := do
  let mut k := k
  let hs := List.range k.bs.size
  let count := (k.s.facts.toList.map List.length).foldl (· + ·) 1
  let tries := max 90 (min tries (tries * 50 / count))
  for m in (k.s.facts.toList.flatten.filterMap capOf).eraseDups do
    k := ← attempt 9 k (hs.flatMap fun h => (k.s.facts[h]!.filter fun f => capOf f == some m && !held.contains (h, f)).map fun f => (h, f)) tries
  for _ in [0:2] do
    for h in hs do
      for r in [1:8] do
        for f in k.s.facts[h]! do
          if rank f == r && k.s.facts[h]!.contains f && !held.contains (h, f) then
            k := ← attempt 9 k [(h, f)] tries
  return k

inductive Sum1 where
  | ok (l : List Sketch)
  | no (what : List (String × Nat × String))

def reasonOf (y : Why) : String × String := match y with
  | .div0 => ("div0", "a relation that keeps the divisor away from 0")
  | .minus => ("min_div", "a relation that excludes the smallest number divided by -1")
  | .shift => ("shift", "a relation that keeps the shift amount below the width")
  | .raw => ("unwritten", "a proof that these bytes of the own frame were written")
  | .wild => ("frame", "a relation that keeps the index inside the own frame area")
  | .cross => ("crosses", "a relation that keeps the index inside the place of its variable")
  | _ => ("callee", "a proof that no trap and no unknown callee is reached")

def beaten (fs : List Fact) (f : Fact) : Bool := match f with
  | .le l r => fs.any fun g => g != f && (match g with
    | .le l' r' => l'.ts == l.ts && (
        (r'.ts == r.ts && (l'.c : Int) - r'.c > (l.c : Int) - r.c) ||
        (match r.ts, r'.ts with
          | [(m, a)], [(m', a')] => a == a' && m' < m && l.c ≤ l'.c && r'.c ≤ r.c
          | _, _ => false))
    | .eq l' r' => l.ts.length == 1 && r.ts.length == 1 && ((l'.ts == l.ts && r'.ts == r.ts && l'.c + r.c ≥ l.c + r'.c) || (l'.ts == r.ts && r'.ts == l.ts && r'.c + r.c ≥ l.c + l'.c))
    | _ => false)
  | _ => false

def grown (k : Sketch) (ss : Array (Array (Cx × Array Val))) : List (Nat × Fact) := (List.range k.bs.size).flatMap fun h =>
  (((k.rank[h]!.flatMap fun t => t.neg.ts).filterMap fun (_, a) => match a with
    | .par _ =>
      let m := ringOf ss[h]! a
      if ss[h]!.all fun (c, as) => a.val c as ≤ m - 2 then some (h, Fact.le ⟨one' a, 0⟩ ⟨[], m - 2⟩) else none
    | _ => none).eraseDups)

def raisedS (k : Sketch) (held : List (Nat × Fact)) : Sketch :=
  { k with s := { k.s with facts := held.foldl (fun fs (h, f) => fs.modify h fun l =>
      (l.filter fun g => match f, g with
        | .le a ⟨[], m⟩, .le b ⟨[], n⟩ => !(a == b && 2 * n == m)
        | _, _ => true) ++ (if l.contains f then [] else [f])) k.s.facts } }

def halt (k : Sketch) (tries : Nat) : R (Option Nat) := do
  for h in List.range k.bs.size do
    for _ in [0:tries] do
      if let some (t, _) ← trialS k h k.s.facts[h]! then
        if let some (g, _) := t.stay then return some g
  return none

def study2 (l : OLifted) (bs : Array SBlk) (args : List Arg) (t : Tour) (firm : Bool := false) : R Sum1 := do
  let nb := bs.size
  let np (h : Nat) := (l.o.u.heads[h]?.map (·.params.length)).getD 0
  let hs := (List.range nb).toArray
  let lits := ((bs.toList.flatMap litsB).flatMap fun m => [m - 1, m, m + 1]).eraseDups.take (if firm then 60 else 24)
  let atoms := hs.map fun h => ((List.range (np h)).map (atomOf args t.seen.heads[h]!)).toArray
  let facts := hs.map fun h => if h == 0 then [] else
    let ss := t.seen.heads[h]!
    let all := (guess args (np h) ss ++ moreFacts lits args atoms[h]! ss ++ wraps args atoms[h]! ss).eraseDups
    if firm then (all.flatMap (firmly lits ss) ++ flagged lits atoms[h]! ss).eraseDups else all
  let s : Study := ⟨l, args, t.seen.heads, atoms, facts, [], marksOf l.o.u.code⟩
  let spans := hs.map fun h => if h == 0 then [] else spansOf args atoms[h]! t.banks[h]!
  let k0 ← settleFacts ⟨l, bs, s, spans, hs.map fun _ => [], lits, firm⟩ 20 600
  let k0 := { k0 with s := { k0.s with facts := k0.s.facts.map fun fs => fs.filter fun f => !beaten fs f } }
  let mut broke : List (Why × Nat) := []
  let mut out : List Nat := []
  for h in hs do
    for _ in [0:500] do
      if let some (t, _) ← trialS k0 h k0.s.facts[h]! then
        broke := (broke ++ t.broke).eraseDups
        if let some e := t.bad then if !out.contains e.pc then out := out ++ [e.pc]
  let next (h : Nat) : List Nat := heirs bs[h]!
  let tops := ((hs.toList.flatMap fun h => atoms[h]!.toList.filterMap fun a =>
    let hi : Nat := t.seen.heads[h]!.foldl (fun (m : Nat) (c, as) => max m (a.val c as)) 0
    if hi ≤ 2 ^ 20 && (!firm || argued lits hi) then some hi else none).eraseDups.toArray.qsort (· < ·)).toList
  let mut climb : Climb := Climb.ready { hops := t.hops, nb := nb, terms := hs.map fun h => (termsFor args atoms[h]! t.seen.heads[h]! k0.s.facts[h]! tops).toArray, skip := [] }
  let mut got : List Sketch := []
  let mut wide : Option Sketch := none
  let mut why := "no measure found that goes down in each round"
  for _ in [0:24] do
    if got.isEmpty && broke.isEmpty && out.isEmpty then
      match rankFrom climb (nb + 1) hs.toList next with
      | none => break
      | some r =>
        let steps (h : Nat) := ((r.lookup h).getD []).filter fun t => !(t.pos.ts.isEmpty && t.neg.ts.isEmpty)
        let k := { k0 with rank := padded r nb }
        let mut stay ← halt k 900
        if firm && stay.isNone then
          let held := grown k t.seen.heads
          let k2 := raisedS k held
          stay ← halt k2 1500
          if stay.isNone then
            let k3 ← thin k2 700 held
            got := (if (← halt k3 2500).isNone then [k3] else []) ++ [k2]
        else if stay.isNone then
          let k' ← thin k 700
          stay ← halt k' 2500
          if stay.isNone then
            if wide.isNone then wide := some k
            got := got ++ [k']
            match hs.toList.find? fun h => !(steps h).isEmpty with
            | some h => climb := { climb with skip := (h, (steps h).headD default) :: climb.skip }
            | none => break
        if let some h := stay then
          why := "the measure that fits all runs has no proof from the relations found"
          match (steps h).reverse.head? with
          | some t => climb := { climb with skip := (h, t) :: climb.skip }
          | none => break
  let bad := broke.map (fun (y, pc) => let (kind, text) := reasonOf y; (kind, pc, "not found: " ++ text)) ++
    out.map (fun pc => ("outside", pc, "no relation found that keeps the access inside")) ++
    (if got.isEmpty then [("end", 1000000, if broke.isEmpty && out.isEmpty then why else "not searched, because an access or a step before it is open")] else [])
  if bad.isEmpty then return .ok (got ++ wide.toList)
  return .no bad

end A64Safe.OutRow

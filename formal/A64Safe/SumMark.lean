import A64Safe.OutVcOk
import A64Safe.DealRun
import A64Safe.Quest

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

inductive Beat where
  | move (m : Move)
  | note (pc : Nat) (c : Note)
  deriving DecidableEq, Repr

structure SBlk where
  moves : List Beat
  body : Q
  deriving DecidableEq, Repr

def bare : List Beat → List Move
  | [] => []
  | .move m :: t => m :: bare t
  | .note _ _ :: t => bare t

def SBlk.strip (b : SBlk) : Blk := ⟨bare b.moves, b.body.strip⟩

def sblkAt (bs : List SBlk) (h : Nat) : SBlk := bs.getD h ⟨[], .ret (.lit 0)⟩

def isSite : Instr → Bool
  | .udiv .. | .sdiv .. => true
  | .shiftReg .ror .. => false
  | .shiftReg .. => true
  | _ => false

def noteOf : Nat × List (Width × E) → Option Note
  | (1, [(w, b)]) => some (.div w b)
  | (2, [(w, a), (_, b)]) => some (.sdiv w a b)
  | (3, [(w, b)]) => some (.shift w b)
  | _ => none

def marksAt (u : Fn) (st : St) (pc : Nat) : Option (List (Nat × List (Width × E))) :=
  match u.code[pc]? with
  | some (.word w) => match decode w with
    | some i =>
      let l := (sites st i).filter fun s => (noteOf s).isSome
      if isSite i && l.isEmpty then none else some l
    | none => some []
  | _ => some []

def notesAt (u : Fn) (st : St) (pc : Nat) : Option (List Beat) :=
  (marksAt u st pc).map fun ns => ns.filterMap fun s => (noteOf s).map (.note pc)

def stepS (u : Fn) (room g0 : Nat) (gmap : List (Nat × Nat × Nat)) (pc : Nat) (st : St) : Option (St × List Beat) :=
  match stepOutG u room g0 gmap pc st with
  | some (st', l) => (notesAt u st pc).map fun ns => (st', ns ++ l.map .move)
  | none =>
    let a := looks st (readsAt u pc)
    match stepOutG u room g0 gmap pc a.1 with
    | some (st', l) => (notesAt u a.1 pc).map fun ns => (st', a.2.map .move ++ ns ++ l.map .move)
    | none =>
      match u.code[pc]? with
      | some (.word w) => (effAny st w).bind fun st' => (notesAt u st pc).map fun ns => (st', ns)
      | _ => none

def walkS (u : Fn) (room g0 : Nat) (gmap : List (Nat × Nat × Nat)) : Nat → Nat → St → Option (St × List Beat)
  | 0, _, st => some (st, [])
  | j + 1, pc, st => (stepS u room g0 gmap pc st).bind fun (st', l) => (walkS u room g0 gmap j (pc + 1) st').map fun r => (r.1, l ++ r.2)

def isTick (s : Slot) : Bool :=
  match s with
  | .word w => match decode w with
    | some i => isSite i || (match i with
      | .ldr .. | .ldrs .. | .ldp .. | .str .. | .stp .. => true
      | _ => false)
    | none => (decodeDM w).isSome || (decodeV w).isSome
  | _ => false

def ticksOf (code : List Slot) : List Nat := (code.zipIdx.filter fun p => isTick p.1).map (·.2)

def withTicks (u : Fn) : Fn :=
  { u with heads := u.heads ++ (ticksOf u.code).map fun pc => ⟨pc, [], entrySt u.sig⟩ }

def liftS (u u' : Fn) (arrive : Nat → Nat → St → Res) : Nat → Nat → List (Nat × Nat × Nat) → Bool → Nat → St → Res
  | 0, _, _, _, _, _ => .error .fuel
  | f + 1, g0, gmap, first, pc, st =>
    let r := liftOG u' g0 gmap (fun h pc st => if h < u.heads.length then arrive h pc st else liftS u u' arrive f 0 [] true pc st)
      (u.code.length + 1) first pc st
    if first && ((u.code[pc]?.map isTick).getD false) then
      match marksAt u st pc with
      | some l => r.map (told pc l)
      | none => .error (.badData pc)
    else r

def sblock (o : OFn) (h : Nat) (b : Blk) : Option SBlk :=
  match o.u.heads[h]? with
  | none => none
  | some t =>
    let g0 := if h = 0 then o.u.sig.args.length else 0
    let st := if h = 0 then { t.st with n := t.st.n + o.globs.length } else t.st
    let j := o.js.getD h 0
    match (walkS o.u o.room g0 o.gmap j t.pc st).map fun (st, l) => let a := looks st (readsAt o.u (t.pc + j)); (a.1, l ++ a.2.map .move) with
    | none => none
    | some (st, l) =>
      if endsGone (bare l) then some ⟨l, .ret (.lit 0)⟩ else
      let deep : Option SBlk :=
        match liftS o.u (withTicks o.u) (jumpToG g0 o.globs.length o.u.heads) (o.u.code.length + 1) g0 o.gmap (decide (j = 0)) (t.pc + j) st with
        | .ok p => some ⟨l, read {} o.u.size 0 p⟩
        | .error _ => none
      match o.u.code[t.pc + j]? with
      | some (.tail g) =>
        if o.u.callees[g]? = none then some ⟨l ++ (b.moves.drop (bare l).length).map .move, read {} o.u.size 0 b.body⟩ else deep
      | _ => deep

def marksOk (o : OFn) (bs : List SBlk) : Bool :=
  (List.range o.u.heads.length).all fun h => decide (sblock o h (sblkAt bs h).strip = some (sblkAt bs h))

inductive Break where
  | fuel
  | asked
  | outside (pc : Nat)
  | at (y : Why) (pc : Nat)
  | gone (pc : Nat)
  deriving DecidableEq, Repr

def haltOf : Halt → Break
  | .fuel => .fuel
  | .asked => .asked
  | .outside pc => .outside pc
  | .inner => .at .raw 0
  | .gone pc => .gone pc

def Beat.run (q : Now) : Beat → Except Break Now
  | .move m => match m.run q with
    | .ok q => .ok q
    | .error e => .error (haltOf e)
  | .note pc c => if c.ok q.ρ then .ok q else .error (.at c.why pc)

def beats : List Beat → Now → Except Break Now
  | [], q => .ok q
  | s :: t, q => match s.run q with
    | .ok q' => beats t q'
    | .error e => .error e

def Q.go {rw : Width} (C : Calls) : Q → Nat → Env → Mem → Except Break (Exit rw)
  | .ret e, _, ρ, _ => .ok (.ret (e.ev ρ rw))
  | .bind w r k, n, ρ, m => k.go C (n + 1) (ρ.set n (Val.mk w (r.ev ρ w))) m
  | .ite c t f, n, ρ, m => if c.ev ρ then t.go C n ρ m else f.go C n ρ m
  | .jump h as, _, ρ, m => .ok (.jump h (argVals ρ as) m)
  | .callT w g as k, n, ρ, m => k.go C (n + 1) (ρ.set n (Val.mk w (C.t w g (argVals ρ as)))) m
  | .callP pc w g as k, n, ρ, m => match C.p w g (argVals ρ as) with
    | some v => k.go C (n + 1) (ρ.set n (Val.mk w v)) m
    | none => .error (if g < outBase then .at .callee pc else .outside (askedPc as))
  | .load pc w size off k, n, ρ, m => match ldW m (off.ev ρ .x) w with
    | some v => k.go C (n + 1) (ρ.set n (Val.mk w v)) m
    | none => .error (.at (missed size w (off.ev ρ .x)) pc)
  | .store pc w size off v k, n, ρ, m => match stW size m (off.ev ρ .x) w (v.ev ρ w) with
    | some m' => k.go C n ρ m'
    | none => .error (.at .wild pc)
  | .loadN pc h size off k, n, ρ, m => match ldN m (off.ev ρ .x) h with
    | some v => k.go C (n + 1) (ρ.set n (Val.mk .w v)) m
    | none => .error (.at (missedN size h (off.ev ρ .x)) pc)
  | .storeN pc h size off v k, n, ρ, m => match stN size m (off.ev ρ .x) h (v.ev ρ .w) with
    | some m' => k.go C n ρ m'
    | none => .error (.at .wild pc)
  | .note pc c k, n, ρ, m => if c.ok ρ then k.go C n ρ m else .error (.at c.why pc)

def outerS (rw : Width) (C : Calls) (bs : List SBlk) :
    Nat → Nat → List Val → Mem → Mem → List Answer → (hp : HeapB := []) → Except Break (BitVec rw.bits × Mem)
  | 0, _, _, _, _, _, _ => .error .fuel
  | k + 1, h, as, m, M, ans, hp =>
    match beats (sblkAt bs h).moves ⟨as.length, envOf as, M, ans, m, hp⟩ with
    | .error e => .error e
    | .ok q =>
      match (sblkAt bs h).body.go (rw := rw) (C.on q.M) q.n q.ρ q.z with
      | .error e => .error e
      | .ok (.ret r) => .ok (r, q.M)
      | .ok (.jump h' as' m') => outerS rw C bs k h' as' m' q.M q.ans q.hp

end A64Safe

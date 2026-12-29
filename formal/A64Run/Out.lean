import A64Run.Loop

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

structure Pull where
  mw : MemWidth
  sg : Bool
  wd : Width
  deriving DecidableEq, Repr

def mwNo : MemWidth → Nat
  | .b => 0
  | .h => 1
  | .w => 2
  | .x => 3

def outBase : Nat := 2 ^ 40

def Pull.no (l : Pull) : Nat := outBase + (2 * mwNo l.mw + if l.sg then 1 else 0)

def pullOf (w : Width) : Nat → Pull
  | 0 => ⟨.b, false, w⟩
  | 1 => ⟨.b, true, w⟩
  | 2 => ⟨.h, false, w⟩
  | 3 => ⟨.h, true, w⟩
  | 4 => ⟨.w, false, w⟩
  | 5 => ⟨.w, true, w⟩
  | 6 => ⟨.x, false, w⟩
  | _ => ⟨.x, true, w⟩

def Pull.raw (l : Pull) (s : State) (a : BitVec 64) : Option (BitVec 64) :=
  if l.sg then readMemSigned s l.mw l.wd a else readMem s l.mw a

def Pull.get (l : Pull) (M : Mem) (a : BitVec 64) : Option (BitVec l.wd.bits) :=
  (l.raw { State.empty with mem := M } a).map (of64 l.wd)

def Calls.on (C : Calls) (M : Mem) : Calls where
  t := C.t
  p := fun w g as =>
    if g < outBase then C.p w g as
    else match pullOf w (g - outBase), as with
      | l, .x a :: _ => (l.raw { State.empty with mem := M } a).map (of64 w)
      | _, _ => none

def push (M : Mem) (mw : MemWidth) (a v : BitVec 64) : Option Mem :=
  if (List.range mw.bytes).all (fun i => (M (a + BitVec.ofNat 64 i)).isSome) then some (wr M a mw.bytes v) else none

inductive Move where
  | bind (w : Width) (r : Rhs)
  | load (pc : Nat) (l : Pull) (a : E)
  | store (pc : Nat) (mw : MemWidth) (a : E) (w : Width) (v : E)
  | ask (pc : Nat) (g : Nat)
  | deal (pc g : Nat) (D : Deal) (up : Nat) (as : List Given)
  | live (pc : Nat) (a : E)
  | fop (w : Width) (g : Nat) (as : List (Width × E))
  | free {k : Bool}
  deriving DecidableEq, Repr

structure Blk where
  moves : List Move
  body : Prog
  deriving DecidableEq, Repr

inductive Halt where
  | fuel
  | asked
  | outside (pc : Nat)
  | inner
  | gone (pc : Nat)
  deriving DecidableEq, Repr

def Halt.stops : Halt → Bool
  | .fuel | .asked => false
  | _ => true

structure Now where
  n : Nat
  ρ : Env
  M : Mem
  ans : List Answer
  z : Mem
  hp : HeapB

def Move.run (q : Now) : Move → Except Halt Now
  | .bind w r => .ok { q with n := q.n + 1, ρ := q.ρ.set q.n (Val.mk w (r.ev q.ρ w)) }
  | .load pc l a => match l.get q.M (a.ev q.ρ .x) with
    | some v => .ok { q with n := q.n + 1, ρ := q.ρ.set q.n (Val.mk l.wd v) }
    | none => .error (.outside pc)
  | .store pc mw a w v => match push q.M mw (a.ev q.ρ .x) (zx w (v.ev q.ρ w)) with
    | some M => .ok { q with M := M }
    | none => .error (.outside pc)
  | .ask _ _ => match q.ans with
    | [] => .error .asked
    | a :: t => .ok ⟨q.n + 2, (q.ρ.set q.n (.x a.r)).set (q.n + 1) (.x a.d), a.on q.M, t, q.z, q.hp⟩
  | .deal pc _ D up as =>
    match D.all q.M q.z (as.map (Given.ev q.ρ)) with
    | none => .error (.outside pc)
    | some vs =>
      if D.ownOk q.M q.z vs then
        if D.lentOk q.M q.z q.hp vs then
          if D.gone then .error (.gone pc)
          else match q.ans with
            | [] => .error .asked
            | a :: t =>
              if D.back.said q.M q.z vs a.r then
                .ok ⟨q.n + 2, (q.ρ.set q.n (.x a.r)).set (q.n + 1) (.x a.d), D.lend q.M q.z q.hp vs a, t, D.own q.M q.z vs up a,
                  D.heap q.M q.z q.hp vs a⟩
              else .error .asked
        else .error (.outside pc)
      else .error .inner
  | .live pc a => if a.ev q.ρ .x == 0#64 then .error (.outside pc) else .ok q
  | .fop w g as => .ok { q with n := q.n + 1, ρ := q.ρ.set q.n (Val.mk w (fopT w g (argVals q.ρ as))) }
  | .free => match q.ans with
    | [] => .error .asked
    | a :: t => .ok { q with n := q.n + 1, ρ := q.ρ.set q.n (.x a.r), ans := t }

def Move.takes : Move → Bool
  | .ask _ _ | .free | .deal .. => true
  | _ => false

def quiet (l : List Move) : Bool := l.all fun s => !s.takes

def runs : List Move → Now → Except Halt Now
  | [], q => .ok q
  | s :: t, q => match s.run q with
    | .ok q' => runs t q'
    | .error e => .error e

inductive Exit (rw : Width) where
  | ret (r : BitVec rw.bits)
  | jump (h : Nat) (as : List Val) (m : Mem)

def askedPc (as : List (Width × E)) : Nat :=
  match as with
  | [_, (_, .lit pc)] => pc
  | _ => 0

def Prog.go {rw : Width} (C : Calls) : Prog → Nat → Env → Mem → Except Halt (Exit rw)
  | .ret e, _, ρ, _ => .ok (.ret (e.ev ρ rw))
  | .bind w r k, n, ρ, m => k.go C (n + 1) (ρ.set n (Val.mk w (r.ev ρ w))) m
  | .ite c t f, n, ρ, m => if c.ev ρ then t.go C n ρ m else f.go C n ρ m
  | .jump h as, _, ρ, m => .ok (.jump h (argVals ρ as) m)
  | .callT w g as k, n, ρ, m => k.go C (n + 1) (ρ.set n (Val.mk w (C.t w g (argVals ρ as)))) m
  | .callP w g as k, n, ρ, m => match C.p w g (argVals ρ as) with
    | some v => k.go C (n + 1) (ρ.set n (Val.mk w v)) m
    | none => .error (if g < outBase then .inner else .outside (askedPc as))
  | .load w off k, n, ρ, m => match ldW m (off.ev ρ .x) w with
    | some v => k.go C (n + 1) (ρ.set n (Val.mk w v)) m
    | none => .error .inner
  | .store w size off v k, n, ρ, m => match stW size m (off.ev ρ .x) w (v.ev ρ w) with
    | some m' => k.go C n ρ m'
    | none => .error .inner
  | .loadN h off k, n, ρ, m => match ldN m (off.ev ρ .x) h with
    | some v => k.go C (n + 1) (ρ.set n (Val.mk .w v)) m
    | none => .error .inner
  | .storeN h size off v k, n, ρ, m => match stN size m (off.ev ρ .x) h (v.ev ρ .w) with
    | some m' => k.go C n ρ m'
    | none => .error .inner

def blockAt (bs : List Blk) (h : Nat) : Blk := bs.getD h ⟨[], .ret (.lit 0)⟩

def outer (rw : Width) (C : Calls) (bs : List Blk) :
    Nat → Nat → List Val → Mem → Mem → List Answer → (hp : HeapB := []) → Except Halt (BitVec rw.bits × Mem)
  | 0, _, _, _, _, _, _ => .error .fuel
  | k + 1, h, as, m, M, ans, hp =>
    match runs (blockAt bs h).moves ⟨as.length, envOf as, M, ans, m, hp⟩ with
    | .error e => .error e
    | .ok q =>
      match (blockAt bs h).body.go (rw := rw) (C.on q.M) q.n q.ρ q.z with
      | .error e => .error e
      | .ok (.ret r) => .ok (r, q.M)
      | .ok (.jump h' as' m') => outer rw C bs k h' as' m' q.M q.ans q.hp

def plus (a : E) (d : BitVec 64) : E := E.trim (.bin .add a (.lit d.toNat))

def outAddr (st : St) (scale : Nat) : AddrMode → Option (E × Option (Reg × E))
  | .unsignedOff b imm => if b = 31#5 then none else (rdE st b .x).map fun a => (plus a (imm.setWidth 64 <<< scale), none)
  | .unscaledOff b imm => if b = 31#5 then none else (rdE st b .x).map fun a => (plus a (imm.signExtend 64), none)
  | .preIdx b imm => if b = 31#5 then none else (rdE st b .x).map fun a => (plus a (imm.signExtend 64), some (b, plus a (imm.signExtend 64)))
  | .postIdx b imm => if b = 31#5 then none else (rdE st b .x).map fun a => (a, some (b, plus a (imm.signExtend 64)))
  | .regOff b i ext sc =>
    if b = 31#5 then none
    else (rdE st b .x).bind fun a => (extE st i ext (if sc then scale else 0)).map fun e => (.bin .add a e, none)

def outPair (st : St) (w : Width) : PairAddrMode → Option (E × Option (Reg × E))
  | .off b imm => if b = 31#5 then none else (rdE st b .x).map fun a => (plus a (imm.signExtend 64 <<< (if w == .w then 2 else 3)), none)
  | .preIdx b imm =>
    if b = 31#5 then none
    else (rdE st b .x).map fun a => let e := plus a (imm.signExtend 64 <<< (if w == .w then 2 else 3)); (e, some (b, e))
  | .postIdx b imm =>
    if b = 31#5 then none
    else (rdE st b .x).map fun a => (a, some (b, plus a (imm.signExtend 64 <<< (if w == .w then 2 else 3))))

def clash (rt : Reg) : Option (Reg × E) → Bool
  | some (b, _) => rt == b
  | none => false

def wbVI : Option (Reg × E) → List VI
  | some (b, e) => [⟨b, .x, .val e, .keep⟩]
  | none => []

def commitSt (st : St) (v : VI) : St × List Move :=
  if v.rd = 31#5 ∧ v.fl.isLog = false then
    ({ st with fl := flOf st v.w (.lit 0) v.fl }, [])
  else
    let r := v.r.simp v.w
    match r.atom? v.w with
    | some e => ({ st with regs := putR st.regs v.rd.toNat (.full e), fl := flOf st v.w e v.fl }, [])
    | none =>
      ({ st with
        n := st.n + 1
        regs := capR (putR st.regs v.rd.toNat (.full (.var v.w st.n))) v.rd.toNat (capOf v.w r)
        fl := flOf st v.w (.var v.w st.n) v.fl }, [.bind v.w r])

def commits (st : St) : List VI → St × List Move
  | [] => (st, [])
  | v :: t => let a := commitSt st v; let b := commits a.1 t; (b.1, a.2 ++ b.2)

def got (st : St) (rt : Reg) (w : Width) : St :=
  { st with n := st.n + 1, regs := putR st.regs rt.toNat (.full (.var w st.n)) }

def pairW : Width → MemWidth
  | .w => .w
  | .x => .x

def noPage (st : St) : Bool :=
  (st.regs.all fun p => match p.2 with | .page _ => false | _ => true) && st.cells.all fun c => match c.rv with | .page _ => false | _ => true

def stays (u : Fn) : RV → Bool
  | .spot (.tab i j) | .spot (.rel i j _) => (pageKey u i).isSome && match u.code[j]? with | some (.tabLo ..) => true | _ => false
  | .spot (.tpHi i) => match u.code[i]? with | some (.tls true ..) => true | _ => false
  | .spot (.pg i) => (pageKey u i).isSome
  | _ => true

def steady (u : Fn) (st : St) : Bool :=
  st.regs.all (fun p => stays u p.2) && st.cells.all fun c => stays u c.rv

def movesOf (z : Zone) (pc : Nat) (st : St) (i : Instr) : Option (St × List Move) :=
  match i with
  | .ldr mw rt addr =>
    (outAddr st mw.scale addr).bind fun (a, wb) =>
      if clash rt wb then none
      else
        let c := commits st (wbVI wb)
        some (got c.1 rt mw.toWidth, c.2 ++ [.load pc ⟨mw, false, mw.toWidth⟩ a])
  | .ldrs mw wd rt addr =>
    (outAddr st mw.scale addr).bind fun (a, wb) =>
      if clash rt wb then none
      else
        let c := commits st (wbVI wb)
        some (got c.1 rt wd, c.2 ++ [.load pc ⟨mw, true, wd⟩ a])
  | .ldp w r1 r2 addr =>
    (outPair st w addr).bind fun (a, wb) =>
      if clash r1 wb || clash r2 wb || r1 == r2 then none
      else
        let c := commits st (wbVI wb)
        some (got (got c.1 r1 w) r2 w,
          c.2 ++ [.load pc ⟨pairW w, false, w⟩ a, .load pc ⟨pairW w, false, w⟩ (plus a (BitVec.ofNat 64 (bytesOf w)))])
  | .str mw rt addr =>
    (outAddr st mw.scale addr).bind fun (a, wb) =>
      (rvE mw.toWidth (rvOf st rt mw.toWidth)).bind fun v =>
        if clash rt wb then none
        else
          let c := commits st (wbVI wb)
          if noPage c.1 then some (c.1, .store pc mw a mw.toWidth v :: c.2) else none
  | .stp w r1 r2 addr =>
    (outPair st w addr).bind fun (a, wb) =>
      (rvE w (rvOf st r1 w)).bind fun v1 => (rvE w (rvOf st r2 w)).bind fun v2 =>
        if clash r1 wb || clash r2 wb then none
        else
          let c := commits st (wbVI wb)
          if noPage c.1 then some (c.1, .store pc (pairW w) a w v1 :: .store pc (pairW w) (plus a (BitVec.ofNat 64 (bytesOf w))) w v2 :: c.2)
          else none
  | i =>
    match valX st i with
    | some v => some (commitSt st v)
    | none => (frameI z.depth st i).map fun st' => (st', [])

def bits8 : Pull := ⟨.x, false, .x⟩

def gotD (st : St) (r : Reg) : St :=
  { st with n := st.n + 1, regs := putR st.regs (vkey r) (.low (.var .x st.n)) }

def movesD (pc : Nat) (st : St) : DM → Option (St × List Move)
  | .ldr r addr =>
    (outAddr st 3 addr).bind fun (a, wb) =>
      let c := commits st (wbVI wb)
      some (gotD c.1 r, c.2 ++ [.load pc bits8 a])
  | .ldp r1 r2 addr =>
    (outPair st .x addr).bind fun (a, wb) =>
      if r1 = r2 then none
      else
        let c := commits st (wbVI wb)
        some (gotD (gotD c.1 r1) r2, c.2 ++ [.load pc bits8 a, .load pc bits8 (plus a 8#64)])
  | .str r addr =>
    (outAddr st 3 addr).bind fun (a, wb) =>
      (rvE .x (dRead st r)).bind fun v =>
        let c := commits st (wbVI wb)
        if noPage c.1 then some (c.1, .store pc .x a .x v :: c.2) else none
  | .stp r1 r2 addr =>
    (outPair st .x addr).bind fun (a, wb) =>
      (rvE .x (dRead st r1)).bind fun v1 => (rvE .x (dRead st r2)).bind fun v2 =>
        let c := commits st (wbVI wb)
        if noPage c.1 then some (c.1, .store pc .x a .x v1 :: .store pc .x (plus a 8#64) .x v2 :: c.2) else none

def outV (st : St) : VAddr → Option (E × Option (Reg × E))
  | .imm b off => if b = 31#5 then none else (rdE st b .x).map fun a => (plus a off, none)
  | .pre b off => if b = 31#5 then none else (rdE st b .x).map fun a => (plus a off, some (b, plus a off))
  | .post b off => if b = 31#5 then none else (rdE st b .x).map fun a => (a, some (b, plus a off))
  | .reg b i ext k => if b = 31#5 then none else (rdE st b .x).bind fun a => (extE st i ext k).map fun e => (.bin .add a e, none)

def loadMv (pc : Nat) (st : St) (a : E) : List Chunk → St × List Move
  | [] => (st, [])
  | c :: cs =>
    let r := loadMv pc (setChunk st (st.n + 1) c (some (.var c.mw.toWidth st.n))) (plus a (BitVec.ofNat 64 c.mw.bytes)) cs
    (r.1, .load pc ⟨c.mw, false, c.mw.toWidth⟩ a :: r.2)

def storeMv (pc : Nat) (st : St) (a : E) : List Chunk → Option (List Move)
  | [] => some []
  | c :: cs =>
    (rvE c.mw.toWidth (chunkRV st c)).bind fun v =>
      (storeMv pc st (plus a (BitVec.ofNat 64 c.mw.bytes)) cs).map fun l => .store pc c.mw a c.mw.toWidth v :: l

def movesM (pc : Nat) (st : St) (m : VM) : Option (St × List Move) :=
  (outV st m.addr).bind fun (a, wb) =>
    let c := commits st (wbVI wb)
    if m.st then (if noPage c.1 then (storeMv pc st a m.cs).map fun l => (c.1, l ++ c.2) else none)
    else let r := loadMv pc c.1 a m.cs; some (r.1, c.2 ++ r.2)

def movesV (pc : Nat) (st : St) (v : V) : Option (St × List Move) :=
  match v with
  | .imm rd x => some ({ st with regs := putR st.regs (vkey rd) (.full (.lit x.toNat)) }, [])
  | .dup4 rd _ => some (marked st rd 0, [])
  | v => (vmAll v).bind (movesM pc st)

def rmwE (op : Rmw) (old v : E) : E :=
  match op with
  | .add => .bin .add old v
  | .clr => .bin .and old (.not v)
  | .eor => .bin .xor old v
  | .set => .bin .or old v
  | .swp => v

def partE (mw : MemWidth) (v : E) : E :=
  match mw with
  | .b => .bin .and v (.lit 0xff)
  | .h => .bin .and v (.lit 0xffff)
  | _ => v

def pickE (w : Width) (d a b : E) : E :=
  let m := .shi .asr (.bin .or d (.bin .sub (.lit 0) d)) (w.bits - 1)
  .bin .or (.bin .and a m) (.bin .and b (.not m))

def movesA (z : Zone) (pc : Nat) (st : St) (a : Atom) : Option (St × List Move) :=
  match a with
  | .ld mw rt rn => movesOf z pc st (.ldr mw rt (.unsignedOff rn 0))
  | .st mw rt rn => movesOf z pc st (.str mw rt (.unsignedOff rn 0))
  | .stx mw rs rt rn =>
    if rn = 31#5 ∨ rs = 31#5 then none else
      (rdE st rn .x).bind fun a => (rvE mw.toWidth (rvOf st rt mw.toWidth)).bind fun v =>
        let st' := got { st with n := st.n + 1 } rs .x
        if noPage st' then
          some (st', [.load pc ⟨mw, false, mw.toWidth⟩ a, .free (k := true),
            .store pc mw a mw.toWidth (pickE mw.toWidth (.var .x (st.n + 1)) (.var mw.toWidth st.n) v)])
        else none
  | .rmw op mw rs rt rn =>
    if rn = 31#5 then none else
      (rdE st rn .x).bind fun a => (rvE mw.toWidth (rvOf st rs mw.toWidth)).bind fun v =>
        let st' := got st rt mw.toWidth
        if noPage st' then
          some (st', [.load pc ⟨mw, false, mw.toWidth⟩ a, .store pc mw a mw.toWidth (rmwE op (.var mw.toWidth st.n) v)])
        else none
  | .cas mw rs rt rn =>
    if rn = 31#5 then none else
      (rdE st rn .x).bind fun a => (rvE mw.toWidth (rvOf st rs mw.toWidth)).bind fun c =>
        (rvE mw.toWidth (rvOf st rt mw.toWidth)).bind fun v =>
          let st' := got st rs mw.toWidth
          let old := E.var mw.toWidth st.n
          if noPage st' then
            some (st', [.load pc ⟨mw, false, mw.toWidth⟩ a,
              .store pc mw a mw.toWidth (pickE mw.toWidth (.bin .xor old (partE mw c)) old v)])
          else none

def lax (w : BitVec 32) : Option Atom :=
  if (decodeFp w).isNone && (decodeAny w).isNone then relaxed w else none

def fans (w : BitVec 32) : Option Fan :=
  if (decodeFp w).isNone && (decodeAny w).isNone && (relaxed w).isNone then fanOf w else none

def junkQ (st : St) (rs : List Reg) : St :=
  rs.foldl (fun st r => { st with regs := putR st.regs (vkey r) .junk }) st

def movesS (pc : Nat) (st : St) (d : Fan) : Option (St × List Move) :=
  if d.vm.st && !d.regs.isEmpty then none else (movesM pc st d.vm).map fun (st', l) => (junkQ st' d.regs, l)

def movesF (st : St) (w : BitVec 32) : Option (St × List Move) :=
  match decodeFp w with
  | none => none
  | some i =>
    match floatV (rdE st) (rdD st) (known st.fl) i with
    | none => none
    | some (.atom e, t) => if e.atom .x then some (putF st e t, []) else none
    | some (.rhs r, t) => some (putF { st with n := st.n + 1 } (.var .x st.n) t, [.bind .x r])
    | some (.call v g as, t) => some (putF { st with n := st.n + 1 } (.var v st.n) t, [.fop v g as])

def strangers : List Nat := [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 72, 73, 74, 75, 76, 77, 78, 79]

def Deal.held (D : Deal) : List Nat := strangers ++ D.keeps

theorem Deal.held_of {D : Deal} {r : Nat} (h : r ∈ strangers) : r ∈ D.held := List.mem_append_left _ h

def askSig : Sig := { args := [], ret := .x, depth := 0, keep := strangers, exact := false }

def askSt (z : Zone) (room : Nat) (st : St) : Option St :=
  if st.sp % 16 = 0 ∧ z.depth ≤ st.sp + room ∧ (z.size = 0 ∨ st.sp ≤ z.lo) ∧ ((List.range 8).all fun r => !hides (getR st.regs r)) = true then
    some (afterCall st askSig)
  else none

def Fn.deal (u : Fn) (g : Nat) : Option Deal := (u.deals.find? fun p => p.1 == g).map (·.2)

def regBase : Nat := 2 ^ 32

def giveE (z : Zone) (st : St) (i : Nat) : Width → Option Given
  | .w => (rdE st (BitVec.ofNat 5 i) .w).map (.val .w)
  | .x => match getR st.regs i with
    | .frame k => if k < 2 ^ 64 ∧ z.size ≠ 0 then some (.own z.size (.lit ((2 ^ 64 + k - z.lo) % 2 ^ 64))) else none
    | .ptr k s e => if k < 2 ^ 64 ∧ z.size ≠ 0 then some (.own z.size (.bin .add (.lit ((2 ^ 64 + k - z.lo) % 2 ^ 64)) (.shi .lsl e s))) else none
    | _ => (rdE st (BitVec.ofNat 5 i) .x).map (.val .x)

def giveAll (z : Zone) (st : St) : Nat → List Width → Option (List Given)
  | _, [] => some []
  | i, w :: ws => (giveE z st i w).bind fun a => (giveAll z st (i + 1) ws).map fun as => a :: as

def isOwn : Option Given → Bool
  | some (.own _ _) => true
  | _ => false

def dealRV (st : St) (D : Deal) (as : List Given) : RV :=
  match D.back with
  | .same i => if isOwn as[i]? then getR st.regs i else .full (.var .x st.n)
  | _ => .full (.var .x st.n)

def dealSt (z : Zone) (room : Nat) (st : St) (D : Deal) : Option (St × List Given) :=
  if st.sp % 16 = 0 ∧ z.depth ≤ st.sp + room ∧ (z.size = 0 ∨ st.sp ≤ z.lo) ∧ D.args.length ≤ 8 then
    (giveAll z st 0 D.args).map fun as =>
      ({ n := st.n + 1
         regs := putR (havoc D.held st.regs) 0 (dealRV st D as)
         fl := .junk
         sp := st.sp
         cells := st.cells.filter fun c => decide (st.sp ≤ c.off) }, as)
  else none

def viaReg : Instr → Option Reg
  | .blr rn => some rn
  | _ => none

def outReg (u : Fn) (pc : Nat) : Instr → Option Reg
  | .blr rn => some rn
  | .br rn => if u.outs.contains pc then some rn else none
  | _ => none

def regCall (u : Fn) (room pc : Nat) (st : St) (rn : Reg) : Option (St × List Move) :=
  (rdE st rn .x).bind fun e => match u.deal (regBase + pc) with
    | none => (askSt u.zone room st).map fun st' => (gotD st' 0#5, [.live pc e, .ask pc (regBase + pc)])
    | some D => (dealSt u.zone room st D).map fun p => (gotD p.1 0#5, [.live pc e, .deal pc (regBase + pc) D (u.lo - st.sp) p.2])

def isPac : Instr → Bool
  | .pac (.bti _) | .pac .paciasp | .pac .autiasp => true
  | _ => false

def gmapFind (gmap : List (Nat × Nat × Nat)) (k : Nat) : Option (Nat × Nat) :=
  match gmap.find? fun t => t.1 == k with
  | some (_, m, off) => some (m, off)
  | none => none

def gmapExpr (g0 : Nat) (gmap : List (Nat × Nat × Nat)) (k : Nat) : Option E :=
  (gmapFind gmap k).map fun (m, off) => plus (.var .x (g0 + m)) (BitVec.ofNat 64 off)

def entryStG (g : Sig) (ng : Nat) : St :=
  { entrySt g with n := g.args.length + ng }

def tailAskOk (u : Fn) (st : St) : Bool :=
  noPage st && steady u st && st.sp == u.sig.depth && st.sp % 16 == 0 &&
  getR st.regs 30 == .init 30 &&
  u.sig.keep.all (fun r => strangers.contains r && (getR st.regs r == .init r || getR st.regs (r + 128) == .init r)) &&
  (List.range 8).all fun r => !hides (getR st.regs r)

def tailDealOk (u : Fn) (D : Deal) (st : St) : Bool :=
  noPage st && steady u st && st.sp == u.sig.depth && st.sp % 16 == 0 &&
  getR st.regs 30 == .init 30 &&
  u.sig.keep.all (fun r => D.held.contains r && (getR st.regs r == .init r || getR st.regs (r + 128) == .init r))

def tailBlk (u : Fn) (pc : Nat) (st : St) (g : Nat) (l : List Move) : Except Stop Blk :=
  match u.deal g with
  | none =>
    if tailAskOk u st then
      .ok ⟨l ++ [.ask pc g], .ret (.var u.sig.ret (if u.sig.fret then st.n + 1 else st.n))⟩
    else .error (.badCall pc)
  | some D =>
    if tailDealOk u D st && decide (D.args.length ≤ 8) then
      match giveAll u.zone st 0 D.args with
      | some as =>
        if as.any fun a => isOwn (some a) then .error (.badCall pc)
        else .ok ⟨l ++ [.deal pc g D 0 as], .ret (.var u.sig.ret (if u.sig.fret then st.n + 1 else st.n))⟩
      | none => .error (.badCall pc)
    else .error (.badCall pc)

def tpReg : Instr → Option Reg
  | .mrs rt .tpidr_el0 => if rt = 31#5 then none else some rt
  | _ => none

def hiSlot (u : Fn) (i k : Nat) : Bool :=
  match u.code[i]? with
  | some (.tls true _ _ k') => k == k'
  | _ => false

def isGot : Slot → Bool
  | .gotLo .. => true
  | _ => false

def isGotAt (g : Nat) : Slot → Bool
  | .gotLo _ _ g' _ => g' == g
  | _ => false

def gotKey (code : List Slot) (g : Nat) : Bool := code.any (isGotAt g)

def outBlk (u : Fn) (pc : Nat) (st : St) (l : List Move) : Except Stop Blk :=
  match u.code[pc]? with
  | some (.word w) =>
    match decode w with
    | some (.br rn) =>
      match rdE st rn .x with
      | some e => tailBlk u pc st (regBase + pc) (l ++ [.live pc e])
      | none => .error (.badCall pc)
    | _ => .error (.badCall pc)
  | _ => .error (.badCall pc)

def tame (u : Fn) (pc : Nat) : Bool :=
  match u.code[pc]? with
  | some (.word _) => true
  | _ => false

def stepOutG (u : Fn) (room : Nat) (g0 : Nat) (gmap : List (Nat × Nat × Nat)) (pc : Nat) (st : St) : Option (St × List Move) :=
  if (noPage st || tame u pc) && steady u st then
    match u.code[pc]? with
    | some (.word w) =>
      match decode w with
      | some i => match atomOf i with
        | some a => (movesA u.zone pc st a).filter (steady u ·.1)
        | none =>
          if isPac i then some (st, [])
          else if let some rt := tpReg i then some ({ st with regs := putR st.regs rt.toNat (.spot .tp) }, [])
          else match viaReg i with
            | some rn => if noPage st then regCall u room pc st rn else none
            | none => (movesOf u.zone pc st i).filter (steady u ·.1)
      | none => match decodeDM w with
        | some d => (movesD pc st d).filter (steady u ·.1)
        | none => match decodeV w with
          | some v => (movesV pc st v).filter (steady u ·.1)
          | none => match lax w with
            | some a => (movesA u.zone pc st a).filter (steady u ·.1)
            | none => match fans w with
              | some d => (movesS pc st d).filter (steady u ·.1)
              | none => movesF st w
    | some (.call g) =>
      if u.callees[g]? = none then
        match u.deal g with
        | none => (askSt u.zone room st).map fun st' => (gotD st' 0#5, [.ask pc g])
        | some D => (dealSt u.zone room st D).map fun p => (gotD p.1 0#5, [.deal pc g D (u.lo - st.sp) p.2])
      else none
    | some (.page rd k) =>
      match gmapExpr g0 gmap k with
      | some e => if rd = 31#5 then none else some ({ st with regs := putR st.regs rd.toNat (.gpage k e) }, [])
      | none => if rd = 31#5 then none else some ({ st with regs := putR st.regs rd.toNat (.spot (.pg pc)) }, [])
    | some (.gotLo rt rn g k) =>
      match getR st.regs rn.toNat with
      | .spot (.pg i) =>
        (gmapExpr g0 gmap k).bind fun e =>
          if pageKey u i = some g ∧ rt ≠ 31#5 ∧ rn ≠ 31#5 then some ({ st with regs := putR st.regs rt.toNat (.full e) }, []) else none
      | _ => none
    | some (.addLo rd rn k) =>
      match getR st.regs rn.toNat with
      | .gpage k' e =>
        if k' = k ∧ gmapExpr g0 gmap k = some e ∧ rd ≠ 31#5 ∧ rn ≠ 31#5 then some ({ st with regs := putR st.regs rd.toNat (.full e) }, [])
        else none
      | _ => none
    | some (.adrAt rd k) =>
      (gmapExpr g0 gmap k).bind fun e =>
        if rd = 31#5 then none else some ({ st with regs := putR st.regs rd.toNat (.full e) }, [])
    | some (.memLo op rt rn k) =>
      match getR st.regs rn.toNat with
      | .gpage k' e =>
        if k' = k ∧ gmapExpr g0 gmap k = some e ∧ rn ≠ 31#5 then
          match op with
          | .ldr mw false wd => if wd == mw.toWidth then some (got st rt wd, [.load pc ⟨mw, false, wd⟩ e]) else none
          | .ldr mw true wd => some (got st rt wd, [.load pc ⟨mw, true, wd⟩ e])
          | .str mw wd =>
            if wd == mw.toWidth then
              (rvE wd (rvOf st rt wd)).map fun v => (st, [.store pc mw e wd v])
            else none
          | .fldr => some (gotD st rt, [.load pc bits8 e])
          | .fstr => (rvE .x (dRead st rt)).map fun v => (st, [.store pc .x e .x v])
        else none
      | _ => none
    | some (.litAt op rt k) =>
      (gmapExpr g0 gmap k).bind fun e =>
        match op with
        | .ldr .w false .w => some (got st rt .w, [.load pc ⟨.w, false, .w⟩ e])
        | .ldr .x false .x => some (got st rt .x, [.load pc ⟨.x, false, .x⟩ e])
        | .ldr .w true .x => some (got st rt .x, [.load pc ⟨.w, true, .x⟩ e])
        | _ => none
    | some (.loadD rt rn k) =>
      match pgOf (getR st.regs rn.toNat), u.data[k]? with
      | some i, some v => if pageKey u i = some k ∧ rn ≠ 31#5 then some ({ st with regs := putR st.regs (vkey rt) (.full (.lit v.toNat)) }, []) else none
      | _, _ => none
    | some (.loadQ rt rn k) =>
      match pgOf (getR st.regs rn.toNat), u.data[k]?, u.data[k + 1]? with
      | some i, some lo, some hi => if pageKey u i = some k ∧ rn ≠ 31#5 then some ({ st with regs := putR st.regs (vkey rt) (.full (.lit (hi ++ lo).toNat)) }, []) else none
      | _, _, _ => none
    | some (.tls true rd rn k) =>
      if getR st.regs rn.toNat = .spot .tp ∧ rd ≠ 31#5 ∧ rn ≠ 31#5 then some ({ st with regs := putR st.regs rd.toNat (.spot (.tpHi pc)) }, []) else none
    | some (.tls false rd rn k) =>
      match getR st.regs rn.toNat with
      | .spot (.tpHi i) =>
        (gmapExpr g0 gmap k).bind fun e =>
          if hiSlot u i k = true ∧ rd ≠ 31#5 ∧ rn ≠ 31#5 then some ({ st with regs := putR st.regs rd.toNat (.full e) }, []) else none
      | _ => none
    | _ => none
  else none

def stepOut (u : Fn) (room : Nat) (pc : Nat) (st : St) : Option (St × List Move) :=
  stepOutG u room 0 [] pc st

inductive Look where
  | g (r : Reg)
  | d (r : Reg)
  | q (r : Reg)
  | fl
  deriving DecidableEq, Repr

def gotQ (st : St) (r : Reg) : St :=
  { st with n := st.n + 2, regs := putR st.regs (vkey r) (.quad (.var .x st.n) (.var .x (st.n + 1))) }

def blank (st : St) (c : Chunk) : Bool := (rvE c.mw.toWidth (chunkRV st c)).isNone

def look1 (st : St) : Look → St × List Move
  | .g r => if getR st.regs r.toNat = .junk then (got st r .x, [.free (k := false)]) else (st, [])
  | .d r => if getR st.regs (vkey r) = .junk then (gotD st r, [.free (k := false)]) else (st, [])
  | .q r => if blank st ⟨r, false, .x⟩ || blank st ⟨r, true, .x⟩ then (gotQ st r, [.free (k := false), .free (k := false)]) else (st, [])
  | .fl => if st.fl = .junk then ({ st with n := st.n + 1, fl := .raw (.var .x st.n) }, [.free (k := false)]) else (st, [])

def looks : St → List Look → St × List Move
  | st, [] => (st, [])
  | st, k :: t => let a := look1 st k; let b := looks a.1 t; (b.1, a.2 ++ b.2)

def addrReads : AddrMode → List Look
  | .unsignedOff b _ | .unscaledOff b _ | .preIdx b _ | .postIdx b _ => [.g b]
  | .regOff b i _ _ => [.g b, .g i]

def pairReads : PairAddrMode → List Look
  | .off b _ | .preIdx b _ | .postIdx b _ => [.g b]

def readsOf : Instr → List Look
  | .movWide .movk _ rd _ _ => [.g rd]
  | .addSubImm _ _ _ rn _ _ | .logicImm _ _ _ rn _ _ _ | .bitOp _ _ _ rn => [.g rn]
  | .addSubReg _ _ _ rn rm _ _ | .addSubExt _ _ _ rn rm _ _ | .logicReg _ _ _ rn rm _ _ | .extr _ _ rn rm _ _ | .shiftReg _ _ _ rn rm
  | .smulh _ rn rm | .umulh _ rn rm | .udiv _ _ rn rm | .sdiv _ _ rn rm => [.g rn, .g rm]
  | .bitfield op _ rd rn _ _ _ => if op = .bfm then [.g rd, .g rn] else [.g rn]
  | .madd _ _ rn rm ra | .msub _ _ rn rm ra | .smaddl _ rn rm ra | .smsubl _ rn rm ra | .umaddl _ rn rm ra | .umsubl _ rn rm ra => [.g rn, .g rm, .g ra]
  | .condSel _ _ _ rn rm _ | .condCmpReg _ _ rn rm _ _ => [.g rn, .g rm, .fl]
  | .condCmpImm _ _ rn _ _ _ => [.g rn, .fl]
  | .bCond _ _ => [.fl]
  | .cbz _ rt _ | .cbnz _ rt _ | .tbz rt _ _ | .tbnz rt _ _ => [.g rt]
  | .ldr _ _ a | .ldrs _ _ _ a => addrReads a
  | .str _ rt a => .g rt :: addrReads a
  | .ldp _ _ _ a => pairReads a
  | .stp _ r1 r2 a => .g r1 :: .g r2 :: pairReads a
  | _ => []

def readsA : Atom → List Look
  | .ld _ _ rn => [.g rn]
  | .st _ rt rn => [.g rt, .g rn]
  | .stx _ _ rt rn => [.g rt, .g rn]
  | .rmw _ _ rs _ rn => [.g rs, .g rn]
  | .cas _ rs rt rn => [.g rs, .g rt, .g rn]

def readsD : DM → List Look
  | .str r a => .d r :: addrReads a
  | .ldr _ a => addrReads a
  | .stp r1 r2 a => .d r1 :: .d r2 :: pairReads a
  | .ldp _ _ a => pairReads a

def readsV (m : VM) : List Look :=
  (if m.st then ((m.cs.filter (·.hi)).map fun c => .q c.r) ++ ((m.cs.filter fun c => !m.cs.any fun d => d.hi && d.r == c.r).map fun c => .d c.r) else []) ++
    (match m.addr with
      | .imm b _ | .pre b _ | .post b _ => [.g b]
      | .reg b i _ _ => [.g b, .g i])

def readsAt (u : Fn) (pc : Nat) : List Look :=
  match u.code[pc]? with
  | some (.word w) =>
    match decode w with
    | some (.ret _) => [if u.sig.fret then .d 0#5 else .g 0#5]
    | some i => match atomOf i with
      | some a => readsA a
      | none => readsOf i
    | none =>
      match decodeDM w with
      | some d => readsD d
      | none =>
        match decodeV w with
        | some (.fix _ rn _) => [.g rn]
        | some v => ((vmAll v).map readsV).getD []
        | none => match decodeFp w with
          | some i => (simdGpr i).map .g ++ (match i with | .fcsel .f64 _ n m _ => [.d n, .d m, .fl] | .fccmp .f64 .. => [.fl] | _ => [])
          | none => (((lax w).map readsA).orElse fun _ => (fans w).map fun d => readsV d.vm).getD []
  | some (.memLo (.str _ _) rt _ _) => [.g rt]
  | some (.memLo .fstr rt _ _) => [.d rt]
  | _ => []

def stepAny (u : Fn) (room : Nat) (g0 : Nat) (gmap : List (Nat × Nat × Nat)) (pc : Nat) (st : St) : Option (St × List Move) :=
  match stepOutG u room g0 gmap pc st with
  | some r => some r
  | none =>
    let a := looks st (readsAt u pc)
    match stepOutG u room g0 gmap pc a.1 with
    | some (st', l) => some (st', a.2 ++ l)
    | none =>
      match u.code[pc]? with
      | some (.word w) => (effAny st w).map fun st' => (st', [])
      | _ => none

def walkG (u : Fn) (room : Nat) (g0 : Nat) (gmap : List (Nat × Nat × Nat)) : Nat → Nat → St → Option (St × List Move)
  | 0, _, st => some (st, [])
  | j + 1, pc, st => (stepAny u room g0 gmap pc st).bind fun (st', l) => (walkG u room g0 gmap j (pc + 1) st').map fun (st'', l') => (st'', l ++ l')

def walk (u : Fn) (room : Nat) : Nat → Nat → St → Option (St × List Move) :=
  walkG u room 0 []

def walkL (u : Fn) (room : Nat) (g0 : Nat) (gmap : List (Nat × Nat × Nat)) (j pc : Nat) (st : St) : Option (St × List Move) :=
  (walkG u room g0 gmap j pc st).map fun (st', l) => let a := looks st' (readsAt u (pc + j)); (a.1, l ++ a.2)

def based (st : St) (wb : Option (Reg × E)) (g : St → Res) : Res :=
  match wb with
  | some (b, e) => commit st ⟨b, .x, .val e, .keep⟩ g
  | none => g st

def pull (pc : Nat) (l : Pull) (a : E) (rt : Reg) (g : St → Res) (st : St) : Res :=
  (g (got st rt l.wd)).map (.callP l.wd l.no [(.x, a), (.x, .lit pc)])

def pullAt (st : St) (pc : Nat) (i : Instr) (k : St → Res) : Option Res :=
  match i with
  | .ldr mw rt addr =>
    (outAddr st mw.scale addr).bind fun (a, wb) =>
      if clash rt wb then none else some (based st wb (pull pc ⟨mw, false, mw.toWidth⟩ a rt k))
  | .ldrs mw wd rt addr =>
    (outAddr st mw.scale addr).bind fun (a, wb) =>
      if clash rt wb then none else some (based st wb (pull pc ⟨mw, true, wd⟩ a rt k))
  | .ldp w r1 r2 addr =>
    (outPair st w addr).bind fun (a, wb) =>
      if clash r1 wb || clash r2 wb || r1 == r2 then none
      else some (based st wb (pull pc ⟨pairW w, false, w⟩ a r1 (pull pc ⟨pairW w, false, w⟩ (plus a (BitVec.ofNat 64 (bytesOf w))) r2 k)))
  | _ => none

def pullF (pc : Nat) (a : E) (r : Reg) (g : St → Res) (st : St) : Res :=
  (g (gotD st r)).map (.callP .x bits8.no [(.x, a), (.x, .lit pc)])

def pullD (st : St) (pc : Nat) (d : DM) (k : St → Res) : Option Res :=
  match d with
  | .ldr r addr => (outAddr st 3 addr).bind fun (a, wb) => some (based st wb (pullF pc a r k))
  | .ldp r1 r2 addr =>
    (outPair st .x addr).bind fun (a, wb) =>
      if r1 = r2 then none else some (based st wb (pullF pc a r1 (pullF pc (plus a 8#64) r2 k)))
  | _ => none

def astray (pc : Nat) : Prog := .callP .x outBase [(.w, .lit 0), (.x, .lit pc)] (.ret (.lit 0))

def isTrap : Instr → Bool
  | .brk _ => true
  | _ => false

def trapWord (w : BitVec 32) : Bool := match decode w with
  | some i => isTrap i
  | none => false

def liftOG (u : Fn) (g0 : Nat) (gmap : List (Nat × Nat × Nat)) (arrive : Nat → Nat → St → Res) : Nat → Bool → Nat → St → Res
  | 0, _, _, _ => .error .fuel
  | f + 1, first, pc, st =>
    match (if first then none else findHead u.heads 0 pc) with
    | some h => arrive h pc st
    | none =>
      match u.code[pc]? with
      | none => .error (.outside pc)
      | some (.call g) => callI u pc st g (liftOG u 0 [] arrive f false (pc + 1))
      | some (.page rd k) =>
        match gmapExpr g0 gmap k with
        | some e => if rd = 31#5 then .error (.badData pc) else liftOG u g0 gmap arrive f false (pc + 1) { st with regs := putR st.regs rd.toNat (.gpage k e) }
        | none => liftOG u 0 [] arrive f false (pc + 1) { st with regs := putR st.regs rd.toNat (.page pc) }
      | some (.addLo rd rn k) =>
        match getR st.regs rn.toNat with
        | .gpage k' e =>
          if k' = k ∧ gmapExpr g0 gmap k = some e ∧ rd ≠ 31#5 ∧ rn ≠ 31#5 then liftOG u g0 gmap arrive f false (pc + 1) { st with regs := putR st.regs rd.toNat (.full e) }
          else .error (.badData pc)
        | _ => .error (.badData pc)
      | some (.tabLo rd rn k _ _ _) => tabLo u pc st rd rn k (liftOG u 0 [] arrive f false (pc + 1))
      | some (.adrAt rd k) =>
        match gmapExpr g0 gmap k with
        | some e => if rd = 31#5 then .error (.badData pc) else liftOG u g0 gmap arrive f false (pc + 1) { st with regs := putR st.regs rd.toNat (.full e) }
        | none => .error (.badData pc)
      | some (.memLo op rt rn k) =>
        match getR st.regs rn.toNat with
        | .gpage k' e =>
          if k' = k ∧ gmapExpr g0 gmap k = some e ∧ rn ≠ 31#5 then
            match op with
            | .ldr mw false wd => if wd == mw.toWidth then pull pc ⟨mw, false, wd⟩ e rt (liftOG u g0 gmap arrive f false (pc + 1)) st else .error (.badData pc)
            | .ldr mw true wd => pull pc ⟨mw, true, wd⟩ e rt (liftOG u g0 gmap arrive f false (pc + 1)) st
            | .fldr => pullF pc e rt (liftOG u g0 gmap arrive f false (pc + 1)) st
            | _ => .error (.badData pc)
          else .error (.badData pc)
        | _ => .error (.badData pc)
      | some (.litAt op rt k) =>
        match gmapExpr g0 gmap k with
        | some e =>
          match op with
          | .ldr .w false .w => pull pc ⟨.w, false, .w⟩ e rt (liftOG u g0 gmap arrive f false (pc + 1)) st
          | .ldr .x false .x => pull pc ⟨.x, false, .x⟩ e rt (liftOG u g0 gmap arrive f false (pc + 1)) st
          | .ldr .w true .x => pull pc ⟨.w, true, .x⟩ e rt (liftOG u g0 gmap arrive f false (pc + 1)) st
          | _ => .error (.badData pc)
        | none => .error (.badData pc)
      | some (.loadD rt rn k) => dataI u pc st rt rn k (liftOG u 0 [] arrive f false (pc + 1))
      | some (.loadQ rt rn k) => dataQ u pc st rt rn k (liftOG u 0 [] arrive f false (pc + 1))
      | some (.tail _) => .error (.badCall pc)
      | some (.tls ..) => .error (.badData pc)
      | some (.gotLo ..) => .error (.badData pc)
      | some (.word w) =>
        match effAt u.sig.depth st w with
        | some st' => liftOG u g0 gmap arrive f false (pc + 1) st'
        | none =>
        match decode w with
        | none =>
          match decodeDM w with
          | some d =>
            match pullD st pc d (liftOG u 0 [] arrive f false (pc + 1)) with
            | some r => r
            | none => dmI u.zone pc w st (liftOG u 0 [] arrive f false (pc + 1)) d
          | none =>
            match decodeV w with
            | none => floatI pc w st (liftOG u 0 [] arrive f false (pc + 1))
            | some (.fix rd rn k) => fixI pc w st (liftOG u 0 [] arrive f false (pc + 1)) rd rn k
            | some (.mask gt rd rn rm) => maskI pc w st (liftOG u 0 [] arrive f false (pc + 1)) gt rd rn rm
            | some v => vecJ u.zone pc w st (liftOG u 0 [] arrive f false (pc + 1)) v
        | some i =>
          if isPac i then liftOG u g0 gmap arrive f false (pc + 1) st
          else if isTrap i then .ok (astray pc)
          else match tabI u (astray pc) pc st i (liftOG u 0 [] arrive f false) with
            | some r => r
            | none => match pullAt st pc i (liftOG u 0 [] arrive f false (pc + 1)) with
              | some r => r
              | none => instrI u pc st i (liftOG u 0 [] arrive f false)

def liftO (u : Fn) (arrive : Nat → Nat → St → Res) : Nat → Bool → Nat → St → Res :=
  liftOG u 0 [] arrive

def endsGone (l : List Move) : Bool :=
  l.any fun s => match s with
    | .deal _ _ D _ _ => D.gone
    | _ => false

def blockO (u : Fn) (room : Nat) (arrive : Nat → Nat → St → Res) (j : Nat) (t : Head)
    (g0 : Nat := 0) (gmap : List (Nat × Nat × Nat) := []) : Except Stop Blk :=
  match walkL u room g0 gmap j t.pc t.st with
  | none => .error (.badHead t.pc j)
  | some (st, l) =>
    if endsGone l then .ok ⟨l, .ret (.lit 0)⟩
    else if u.outs.contains (t.pc + j) then outBlk u (t.pc + j) st l
    else match u.code[t.pc + j]? with
    | some (.tail g) =>
      if u.callees[g]? = none then tailBlk u (t.pc + j) st g l
      else match liftOG u g0 gmap arrive (u.code.length + 1) (Nat.beq j 0) (t.pc + j) st with
        | .ok p => .ok ⟨l, p⟩
        | .error e => .error e
    | _ =>
      match liftOG u g0 gmap arrive (u.code.length + 1) (Nat.beq j 0) (t.pc + j) st with
      | .ok p => .ok ⟨l, p⟩
      | .error e => .error e

structure OFn where
  u : Fn
  js : List Nat
  room : Nat := 0
  globs : List Nat := []
  gmap : List (Nat × Nat × Nat) := []
  deriving DecidableEq, Repr

def OFn.gmapOk (o : OFn) : Bool :=
  o.gmap.all fun t => decide (t.2.1 < o.globs.length)

def gArgs (g0 ng : Nat) : List (Width × E) :=
  (List.range ng).map fun m => (.x, .var .x (g0 + m))

def gArgsOk (g0 ng : Nat) (es : List (Width × E)) : Bool :=
  (List.range ng).all fun m => es[m]? == some (.x, .var .x (g0 + m))

def jumpToG (g0 ng : Nat) (heads : List Head) (h pc : Nat) (st : St) : Res :=
  if ng = 0 then jumpTo heads h pc st
  else match heads[h]? with
  | none => .error (.badHead pc h)
  | some t =>
    match argsFor t.st st (t.params.drop ng) ng with
    | none => .error (.badHead pc h)
    | some rest =>
      let as := gArgs g0 ng ++ rest
      if t.params.take ng == List.replicate ng .x && okHead t.st st as then .ok (.jump h as) else .error (.badHead pc h)

def OFn.block (o : OFn) (h : Nat) : Except Stop Blk :=
  match o.u.heads[h]? with
  | some t =>
    let g0 := if h = 0 then o.u.sig.args.length else 0
    let st' := if h = 0 then { t.st with n := t.st.n + o.globs.length } else t.st
    blockO o.u o.room (jumpToG g0 o.globs.length o.u.heads) (o.js.getD h 0) { t with st := st' } g0 o.gmap
  | none => .error .fuel

def isBlk (r : Except Stop Blk) (b : Blk) : Bool :=
  match r with
  | .ok q => decide (q = b)
  | .error _ => false

def jumpEs : Prog → List (Nat × List (Width × E))
  | .ret _ => []
  | .bind _ _ k | .callT _ _ _ k | .callP _ _ _ k | .load _ _ k | .store _ _ _ _ k | .loadN _ _ k | .storeN _ _ _ _ k => jumpEs k
  | .ite _ t f => jumpEs t ++ jumpEs f
  | .jump h as => [(h, as)]

def OFn.checkT (o : OFn) (bs : List Blk) : Bool :=
  o.u.shapeOk && !o.u.sig.exact && decide (o.u.callees.length ≤ outBase) && o.gmapOk &&
    (List.range o.u.heads.length).all fun h =>
      let g0 := if h = 0 then o.u.sig.args.length else 0
      isBlk (o.block h) (blockAt bs h) &&
        (jumpEs (blockAt bs h).body).all fun j => j.1 != 0 && gArgsOk g0 o.globs.length j.2

def noTls (code : List Slot) : Bool := code.all fun c => match c with
  | .tls .. => false
  | _ => true

def OFn.checkG (o : OFn) (bs : List Blk) : Bool := o.checkT bs && noTls o.u.code

def OFn.check (o : OFn) (bs : List Blk) : Bool :=
  o.globs.isEmpty && o.gmap.isEmpty && o.checkG bs

end A64Run

import A64Stave.Term

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64 (Width)
open A64Run (E Cnd Rhs Prog)
open Ir (Inst Term Opnd Tables Module Block Vid Bid FnId)

inductive Why where
  | fuel
  | model (n : Nat)
  | value (r : Option Vid)
  | trap (r : Option Vid)
  | inst (r : Option Vid)
  | result
  | cond (v : Opnd)
  | jump (h : Nat)
  | block (b : Bid)
  | call (g : Nat)
  | shape
  | sig
  | types
  | absent
  | size (n : Nat)
  | load (n : Nat)
  | store (n : Nat)
  | silent
  | nan (s : String)
  | near (n : Nat) (miss : List Nat) (e : Why)
  | head (h : Nat) (e : Why)
  deriving Repr

def Why.root : Why → Why
  | .near _ _ e => e.root
  | .head _ e => e.root
  | e => e

def instText (r : Option Vid) : String := match r with
  | some v => s!"%{v}"
  | none => "without a result"

def Why.plain : Why → String
  | .fuel => "the comparison takes too many steps"
  | .model _ => "a value of the model that the checker does not take"
  | .value r => s!"IR instruction {instText r} has operands or a type that the checker does not take"
  | .trap r => s!"the division {instText r} of the IR is not shown to be free of a trap"
  | .inst r => s!"IR instruction {instText r} is not one that the checker takes there"
  | .result => "the IR returns another value, or returns where the old code goes on"
  | .cond _ => "the IR branches on another condition"
  | .jump h => s!"the IR does not bring the values that block {h} of the old code needs"
  | .block b => s!"block b{b} of the IR does not take the values that the blocks of the old code need there"
  | .call g => s!"call of callee {g}: another function, other arguments or another type in the IR"
  | .shape => "the IR has no single block in which the blocks of the old code meet"
  | .sig => "the parameters or the first stack cells do not fit"
  | .types => "other argument or result types in the IR"
  | .absent => "the function is not in the IR"
  | .size n => s!"a stack area of {n} bytes, the checker takes a multiple of 4 up to 256"
  | .load _ => "a load from the stack area at a place the checker does not know"
  | .store _ => "a store to the stack area at a place the checker does not know"
  | .silent => "a callee or a stack access can leave this function without a result, and its statement has no room for that"
  | .nan s => s
  | .near _ _ e => e.plain
  | .head _ e => e.plain

def nameAt (h n : Nat) : String := if h == 0 then s!"v{n}" else s!"h{h}v{n}"

def Why.say (pcs : List Nat) (h : Nat) : Why → String
  | .head k e => (match pcs[k]? with
      | some pc => s!"block at +{4 * pc}"
      | none => s!"block {k}") ++ s!", {e.say pcs k}"
  | .near n [] e => s!"near {nameAt h n} of the Stave text: {e.say pcs h}"
  | .near n l e => s!"near {nameAt h n} of the Stave text, no instruction found for {", ".intercalate (l.map (nameAt h))}: {e.say pcs h}"
  | e => e.plain

def Why.text (e : Why) (pcs : List Nat := []) : String :=
  let at_ := if pcs.length ≤ 1 then "" else s!"; they begin at {", ".intercalate ((pcs.drop 1).map fun pc => s!"+{4 * pc}")}"
  match e with
  | .shape | .block _ => e.plain ++ at_
  | _ => e.say pcs 0

def kOf (B : Tables) (t : Option Ir.Ty) : Option K := t.bind fun t => K.of (B.types.key t)

def opndT (B : Tables) (D : Defs) (I : IEnv) : Opnd → Option T
  | .val v => (IEnv.get I v).map (foldC D)
  | .int z (some t) => (K.of (B.types.key t)).map fun k => lit k z
  | .float .f64 n => some (.flit n)
  | _ => none

def opndsT (B : Tables) (D : Defs) (I : IEnv) : List Opnd → Option (List T)
  | [] => some []
  | o :: os => (opndT B D I o).bind fun t => (opndsT B D I os).map fun ts => t :: ts

def ranged (k : K) : T → Bool
  | .lit k' z => Nat.beq k'.id K.u64.id && k.key.it.fits z
  | .var w _ => Nat.beq (un w).id k.id
  | .cast k' _ => Nat.beq k'.id k.id
  | _ => false

def isEq0 (b : T) : T → Bool
  | .tot .eq .bool x (.lit _ (.ofNat 0)) => T.beq x b
  | _ => false

def safeU (w : Width) (b : T) : Bool :=
  match b with
  | .lit _ (.ofNat (_ + 1)) => ranged (un w) b
  | .sel z (.lit _ (.ofNat 1)) x => ranged (un w) x && isEq0 x z
  | _ => false

def safeS (w : Width) (b : T) : Bool :=
  match b with
  | .sel (.tot .or .bool z n) (.lit _ (.ofNat 1)) (.cast k x) =>
    Nat.beq k.id (sg w).id && (ranged (un w) x && (isEq0 x z && T.beq n (.tot .eq .bool x (lit (un w) (Int.ofNat (2 ^ w.bits - 1))))))
  | .lit _ (.ofNat (_ + 1)) => ranged (sg w) b
  | .lit _ (.negSucc (_ + 1)) => ranged (sg w) b
  | _ => false

def safe (k : K) (a b : T) : Bool :=
  match k with
  | .u32 => ranged .u32 a && safeU .w b
  | .u64 => ranged .u64 a && safeU .x b
  | .i32 => ranged .i32 a && safeS .w b
  | .i64 => ranged .i64 a && safeS .x b
  | .bool => false

def litB : T → Option Bool
  | .lit .bool (.ofNat 0) => some false
  | .lit .bool (.ofNat (_ + 1)) => some true
  | _ => none

def wideK (B : Tables) (k : K) (t : Option Ir.Ty) : Option K :=
  match B.types.key (t.getD 0) with
  | .tuple [h, l] =>
    match K.of (B.types.key h), K.of (B.types.key l) with
    | some a, some l => bif Nat.beq a.id k.id then some l else none
    | _, _ => none
  | _ => none

def isI64 : Ir.Key → Bool
  | .int true .w64 => true
  | _ => false

def isU64 : Ir.Key → Bool
  | .int false .w64 => true
  | _ => false

def FI.of (op : Ir.Op) (k : Ir.Key) (ks : List Ir.Key) : Option FI :=
  match op, ks with
  | .arith .neg, [a] => bif isF64 k && isF64 a then some .neg else none
  | .arith .add, [a, b] => bif isF64 k && (isF64 a && isF64 b) then some .add else none
  | .arith .sub, [a, b] => bif isF64 k && (isF64 a && isF64 b) then some .sub else none
  | .arith .mul, [a, b] => bif isF64 k && (isF64 a && isF64 b) then some .mul else none
  | .arith .div, [a, b] => bif isF64 k && (isF64 a && isF64 b) then some .div else none
  | .flt .abs, [a] => bif isF64 k && isF64 a then some .abs else none
  | .flt .fma, [a, b, c] => bif isF64 k && (isF64 a && (isF64 b && isF64 c)) then some .fma else none
  | .total o, [a, b] =>
    bif isF64 a && isF64 b then
      match k, o with
      | .bool, .lt => some .lt
      | .bool, .le => some .le
      | .bool, .eq => some .eq
      | .bool, .ne => some .ne
      | .bool, .gt => some .gt
      | .bool, .ge => some .ge
      | _, _ => none
    else none
  | .cast .exact, [a] => bif isF64 k && isI64 a then some .exact else none
  | .cast .round, [a] => bif isF64 k && isI64 a then some .round else none
  | .cast .sat, [a] =>
    bif isF64 a then
      match k with
      | .int false .w32 => some (.sat false .w)
      | .int false .w64 => some (.sat false .x)
      | .int true .w32 => some (.sat true .w)
      | .int true .w64 => some (.sat true .x)
      | _ => none
    else none
  | _, _ => none

def vec2 (B : Tables) (t : Nat) : Option Nat :=
  match B.types.key t with
  | .vec u n => bif Nat.beq n 2 && Nat.beq (B.types.lay t).size 16 then some u else none
  | _ => none

def valV (B : Tables) (D : Defs) (I : IEnv) (i : Inst) : Option T :=
  match i.op, i.tys, i.args with
  | .lane .vecSplat, [some s], [a] =>
    (opndT B D I a).bind fun a => (vec2 B (i.ty.getD 0)).bind fun u =>
      bif isF64 (B.types.key s) then some (.vs u true a) else bif isU64 (B.types.key s) then some (.vs u false a) else none
  | .lane .vecBitcast, [some s], [a] =>
    match opndT B D I a, vec2 B (i.ty.getD 0), vec2 B s with
    | some (.vs t k a), some u, some t' => bif Nat.beq t t' then some (.vb t u k a) else none
    | _, _, _ => none
  | .lane .vecExtract, [some s, some j], [a, .int (.ofNat 0) (some j')] =>
    match opndT B D I a, vec2 B s with
    | some (.vb t u true a), some u' =>
      bif Nat.beq u u' && (isF a && (isU64 (B.types.key (i.ty.getD 0)) && (isU64 (B.types.key u) && (isF64 (B.types.key t) &&
        (isI64 (B.types.key j).plain && isI64 (B.types.key j').plain))))) then some (rawT a) else none
    | some (.vb t u false a), some u' =>
      bif Nat.beq u u' && (ranged .u64 a && (isF64 (B.types.key (i.ty.getD 0)) && (isF64 (B.types.key u) && (isU64 (B.types.key t) &&
        (isI64 (B.types.key j).plain && isI64 (B.types.key j').plain))))) then some (argF D a) else none
    | _, _ => none
  | _, _, _ => none

def inf (fl : Bool) (t : T) : T := bif fl then infT t else t

def valF (fl : Bool) (B : Tables) (D : Defs) (I : IEnv) (i : Inst) : Except Why T :=
  match FI.of i.op (B.types.key (i.ty.getD 0)) ((Ir.Code.keys B i.tys).map Ir.Key.plain) with
  | some f =>
    match opndsT B D I i.args with
    | some ts => bif Nat.beq ts.length f.arity then .ok (inf fl (fold D (.fop f (ts.getD 0 nilT) (ts.getD 1 nilT) (ts.getD 2 nilT)))) else .error (.value i.res)
    | none => .error (.value i.res)
  | none =>
    match (bif fl then valV B D I i else none) with
    | some t => .ok (fold D t)
    | none => .error (.inst i.res)

def valT (fl : Bool) (B : Tables) (D : Defs) (I : IEnv) (i : Inst) : Except Why T :=
  bif Ir.Code.exactOp B i.op i.ty i.tys then
    match i.op, i.args with
    | .total .mulWide, [a, b] =>
      match kOf B (i.tys.getD 0 none), opndT B D I a, opndT B D I b with
      | some k, some a, some b =>
        match wideK B k i.ty with
        | some l => .ok (.wide k l a b)
        | none => .error (.value i.res)
      | _, _, _ => .error (.value i.res)
    | .total o, [a] =>
      match o, kOf B i.ty, opndT B D I a with
      | .not, some k, some a => .ok (bin D .not k a (zero .u64))
      | _, _, _ => .error (.value i.res)
    | .total o, [a, b] =>
      match O.of o, kOf B i.ty, opndT B D I a, opndT B D I b with
      | some o, some k, some a, some b => .ok (bin D o k a b)
      | _, _, _, _ => .error (.value i.res)
    | .cast .exact, [a] =>
      match kOf B i.ty, opndT B D I a with
      | some k, some a => .ok (fold D (.cast k a))
      | _, _ => .error (.value i.res)
    | .cast .wrap, [a] =>
      match kOf B i.ty, opndT B D I a with
      | some k, some a => .ok (fold D (.cast k a))
      | _, _ => .error (.value i.res)
    | .arith .div, [a, b] =>
      match kOf B i.ty, opndT B D I a, opndT B D I b with
      | some k, some a, some b => bif safe k a b then .ok (fold D (.div k a b)) else .error (.trap i.res)
      | _, _, _ => .error (.value i.res)
    | .select, [c, a, b] =>
      match opndT B D I c, opndT B D I a, opndT B D I b with
      | some c, some a, some b => .ok (fold D (.sel c a b))
      | _, _, _ => .error (.value i.res)
    | .get, [a, .int (.ofNat 0) _] =>
      match opndT B D I a with
      | some (.wide k _ a b) => .ok (fold D (.hi k a b))
      | _ => .error (.value i.res)
    | _, _ => .error (.inst i.res)
  else valF fl B D I i

inductive Loc where
  | par (j : Nat)
  | dbl (j : Nat)
  | lit (k : K) (z : Int)
  | same (v : Vid)
  deriving Repr

inductive Cl where
  | at (v : Vid)
  | lit (z : Nat)
  | off
  | lo (v : Vid)
  | hi (v : Vid)
  deriving Repr

structure Site where
  blk : Bid
  locs : List (Vid × Loc)
  cells : List Cl
  zs : List Nat := []
  deriving Repr

structure Ctx where
  fl : Bool
  M : Module
  f : FnId
  cs : List (A64Run.Callee × FnId)
  rw : Width
  rc : Cls
  size : Nat
  params : List (List Width)
  sites : List Site
  wide : Bool

structure St where
  n : Nat
  S : MEnv
  D : Defs
  I : IEnv
  Z : Cells
  is : List Inst
  t : Term
  miss : List Nat

def St.err (st : St) (e : Why) : Why := .near st.n st.miss.reverse e

def bindT : List (Vid × Ir.Ty) → List T → IEnv → IEnv
  | p :: ps, t :: ts, I => bindT ps ts (I.put p.1 (some t))
  | _, _, I => I

def bindO (B : Tables) (J : IEnv) : List (Vid × Ir.Ty) → List Opnd → IEnv → IEnv
  | p :: ps, o :: os, I => bindO B J ps os (I.put p.1 (opndT B .nil J o))
  | _, _, I => I

def St.enter (c : Ctx) (st : St) (t : Ir.Target) : Except Why St :=
  match c.M.block? c.f t.blk with
  | some x => .ok { st with I := bindO c.M.tab st.I x.params t.args st.I, is := x.insts.toList, t := x.term }
  | none => .error (.block t.blk)

def xArgs (S : MEnv) (D : Defs) : List (Width × E) → Option (List (Width × T))
  | [] => some []
  | (w, e) :: as => (xE S D e w).bind fun t => (xArgs S D as).map fun ts => (w, t) :: ts

def sameArgs : List (Width × T) → List T → Bool
  | [], [] => true
  | a :: as, t :: ts => T.beq a.2 t && sameArgs as ts
  | _, _ => false

def widthsAre : List (Width × T) → List Width → Bool
  | [], [] => true
  | a :: as, w :: ws => Nat.beq (wid a.1) (wid w) && widthsAre as ws
  | _, _ => false

def arrive (fl : Bool) (D : Defs) (as : List (Width × T)) (I : IEnv) : List (Vid × Loc) → Bool
  | [] => true
  | (v, .par j) :: l =>
    (match IEnv.get I v, as[j]? with
      | some t, some a => eqF D t a.2
      | _, _ => false) && arrive fl D as I l
  | (v, .dbl j) :: l =>
    (match fl, IEnv.get I v, as[j]? with
      | true, some t, some a => eqF D t (argF D a.2)
      | _, _, _ => false) && arrive fl D as I l
  | (v, .lit k z) :: l =>
    (match IEnv.get I v with
      | some t => eqF D t (A64Stave.lit k z)
      | _ => false) && arrive fl D as I l
  | (v, .same u) :: l =>
    (match IEnv.get I v, IEnv.get I u with
      | some t, some s => eqF D t s
      | _, _ => false) && arrive fl D as I l

def isHalf (D : Defs) (I : IEnv) (v : Vid) (a b : Option T) : Bool :=
  match halfO a b, IEnv.get I v with
  | some f, some u => eqF D f u
  | _, _ => false

def arriveC (D : Defs) (I : IEnv) (p : Option T) : Cells → List Cl → Bool
  | [], [] => true
  | z :: Z, c :: cs =>
    (match c with
      | .off => true
      | .lit n => match z with
        | some t => eqF D t (A64Stave.lit .u32 (Int.ofNat n))
        | none => false
      | .at v => match z, IEnv.get I v with
        | some t, some u => eqF D t u
        | _, _ => false
      | .lo v => isHalf D I v z (Z.headD none)
      | .hi v => isHalf D I v p z) && arriveC D I z Z cs
  | _, _ => false

def zsOk (f : Nat → Nat) : List (Width × E) → List Nat → Bool
  | _, [] => true
  | a :: as, z :: zs => Nat.ble z (zG f a.2) && zsOk f as zs
  | [], _ :: _ => false

def St.lands (c : Ctx) (st : St) (h : Nat) (as : List (Width × E)) : Bool :=
  match c.sites[h]?, c.params[h]?, xArgs st.S st.D as with
  | some s, some ws, some ts => widthsAre ts ws && (arrive c.fl st.D ts st.I s.locs && (arriveC st.D st.I none st.Z s.cells && zsOk (zS st.S) as s.zs))
  | _, _, _ => false

def isBlk (c : Ctx) (h : Nat) (b : Bid) : Bool :=
  match c.sites[h]? with
  | some s => Nat.beq s.blk b
  | none => false

def clsKey : Cls → Width → Ir.Key
  | .dbl, _ => kF
  | .bits, w => (un w).key

def keyIs (c : Cls) (w : Width) (k : Ir.Key) : Bool :=
  match c, w with
  | .dbl, .x => isF64 k
  | .dbl, .w => false
  | .bits, w => match K.of k with
    | some k => Nat.beq k.id (un w).id
    | none => false

def paramsC (B : Tables) : List Ir.Ty → List Cls → List Width → Bool
  | [], [], [] => true
  | t :: ts, c :: cs, w :: ws => keyIs c w (B.types.key t) && paramsC B ts cs ws
  | _, _, _ => false

def paramsAre (B : Tables) (ts : List Ir.Ty) (as : List (Width × T)) : Bool :=
  paramsC B ts (as.map fun _ => .bits) (as.map (·.1))

def tyIs (B : Tables) (c : Cls) (w : Width) : Option Ir.Ty → Bool
  | some t => keyIs c w (B.types.key t)
  | none => false

def argK (fl : Bool) (g : A64Run.Sig) : List Cls := bif fl then sigCls g else g.args.map fun _ => .bits
def resK (fl : Bool) (g : A64Run.Sig) : Cls := bif fl then resCls g else .bits

def toCs (fl : Bool) (D : Defs) : List Cls → List (Width × T) → List (Width × T)
  | c :: cs, a :: as => (a.1, toC fl D c a.2) :: toCs fl D cs as
  | _, as => as

def callOk (c : Ctx) (st : St) (tot : Bool) (w : Width) (g : Nat) (as : List (Width × E)) (i : Inst) (f : FnId) : Bool :=
  match c.cs[g]?, xArgs st.S st.D as, opndsT c.M.tab st.D st.I i.args, c.M.fn? f with
  | some q, some as, some ts, some x =>
    Nat.beq q.2 f && ((q.1.total == tot) && (Nat.beq (wid q.1.sig.ret) (wid w) && (widthsAre as q.1.sig.args &&
      (sameArgs (toCs c.fl st.D (argK c.fl q.1.sig) as) ts && (tyIs c.M.tab (resK c.fl q.1.sig) w i.ty && (x.body.isSome && (x.head.ret == i.ty &&
        paramsC c.M.tab x.head.params (argK c.fl q.1.sig) q.1.sig.args)))))))
  | _, _, _, _ => false

def St.next (st : St) (is : List Inst) (r : Option Vid) (t : T) : St :=
  match r with
  | some r => { st with I := st.I.put r (some t), is := is }
  | none => { st with is := is }

def St.raw (st : St) (w : Width) (t : T) (z : Nat) : St := { st with n := st.n + 1, S := st.S.put ⟨st.n, w, t, z⟩ }

def St.def (st : St) (q : Cls) (w : Width) (t : T) (z : Nat) : St :=
  { st with n := st.n + 1, S := st.S.put ⟨st.n, w, slC q w st.n, z⟩, D := st.D.put t (mvC q w st.n) }

def St.hit (st : St) (q : Cls) (w : Width) (t : T) (z : Nat) (is : List Inst) (r : Option Vid) : St :=
  (st.def q w t z).next is r (mvC q w st.n)

def St.skip (st : St) (q : Cls) (w : Width) (t : T) (z : Nat) : St := { st.def q w t z with miss := st.n :: st.miss }

def St.ans (st : St) (q : Cls) (w : Width) (is : List Inst) (r : Option Vid) : St := (st.raw w (slC q w st.n) 0).next is r (mvC q w st.n)

inductive Need where
  | step (p : Prog) (st : St)
  | want (q : Cls) (w : Width) (t : T) (z : Nat) (k : Prog)
  | rest
  | bad (e : Why)

def isCell : Width → E → Bool
  | .w, .lit _ => true
  | _, _ => false

def isDbl (fl : Bool) (D : Defs) (w : Width) (t : T) : Option T :=
  match fl, w with
  | true, .x => asF D t
  | _, _ => none

def Need.pose (st : St) (w : Width) (z : Nat) (k : Prog) : Cls × T → Need
  | (.dbl, t) => bif T.atom t then .step k (st.raw w (.raw t) 0) else .want .dbl w t 0 k
  | (.bits, t) => bif T.atom t then .step k (st.raw w t z) else .want .bits w t z k

def isLitE : E → Bool
  | .lit _ => true
  | _ => false

def ldC (c : Ctx) (st : St) (w : Width) (off : E) : Option T :=
  bif c.fl && c.wide then ldD st.S st.D st.Z c.size w off else ldT st.S st.D st.Z c.size w off

def stC (c : Ctx) (st : St) (w : Width) (off v : E) : Option Cells :=
  bif c.fl && c.wide then stD st.S st.D st.Z c.size w off v else stT st.S st.D st.Z c.size w off v

def need (c : Ctx) (p : Prog) (st : St) : Need :=
  match p with
  | .bind w r k =>
    match xR st.S st.D r w with
    | some t => match isDbl c.fl st.D w t with
      | some f => Need.pose st w 0 k (.dbl, f)
      | none => Need.pose st w (zR st.S r) k (.bits, t)
    | none => .bad (.model st.n)
  | .callT w g as k =>
    bif c.fl && Nat.ble A64Run.fbase g then
      match (xArgs st.S st.D as).bind (fopE st.D w (g - A64Run.fbase)) with
      | some r => Need.pose st w 0 k r
      | none => .bad (.model st.n)
    else .rest
  | .load w off k =>
    match ldC c st w off with
    | some t => bif (isCell w off || (c.wide && isLitE off)) || T.atom t then .step k (st.raw w t 0)
      else match isDbl (c.fl && c.wide) st.D w t with
        | some f => Need.pose st w 0 k (.dbl, f)
        | none => .want .bits w t 0 k
    | none => .bad (.load st.n)
  | .store w size off v k =>
    match stC c st w off v with
    | some Z => bif Nat.beq size c.size then .step k { st with Z := Z } else .bad (.store st.n)
    | none => .bad (.store st.n)
  | .loadN _ _ _ => .bad (.load st.n)
  | .storeN _ _ _ _ _ => .bad (.store st.n)
  | .ite q x y =>
    match (xC st.S st.D q).bind litB with
    | some z => .step (bif z then x else y) st
    | none => .rest
  | _ => .rest

def ansC (c : Ctx) (g : Nat) : Cls :=
  match c.cs[g]? with
  | some q => resK c.fl q.1.sig
  | none => .bits

def go (c : Ctx) : Nat → Prog → St → Need → Except Why Unit
  | 0, _, _, _ => .error .fuel
  | fuel + 1, p, st, nd =>
    match nd with
    | .bad e => .error (st.err e)
    | .step k st' => go c fuel k st' (need c k st')
    | .want q w t z k =>
      match st.is with
      | i :: is =>
        match i.op with
        | .call _ => go c fuel k (st.skip q w t z) (need c k (st.skip q w t z))
        | _ =>
          match valT c.fl c.M.tab st.D st.I i with
          | .ok v => bif T.beq t v then go c fuel k (st.hit q w t z is i.res) (need c k (st.hit q w t z is i.res)) else go c fuel p (st.next is i.res v) (.want q w t z k)
          | .error e => .error (st.err e)
      | [] =>
        match st.t with
        | .br d =>
          match st.enter c d with
          | .ok st' => go c fuel p st' (.want q w t z k)
          | .error e => .error (st.err e)
        | .cbr v a b =>
          match (opndT c.M.tab st.D st.I v).bind litB with
          | some x =>
            match st.enter c (bif x then a else b) with
            | .ok st' => go c fuel p st' (.want q w t z k)
            | .error e => .error (st.err e)
          | none => go c fuel k (st.skip q w t z) (need c k (st.skip q w t z))
        | .ret _ => go c fuel k (st.skip q w t z) (need c k (st.skip q w t z))
        | _ => .error (st.err .shape)
    | .rest =>
      match st.is with
      | i :: is =>
        match i.op with
        | .call f =>
          match p with
          | .callT w g as k => bif callOk c st true w g as i f then go c fuel k (st.ans (ansC c g) w is i.res) (need c k (st.ans (ansC c g) w is i.res)) else .error (st.err (.call g))
          | .callP w g as k => bif callOk c st false w g as i f then go c fuel k (st.ans (ansC c g) w is i.res) (need c k (st.ans (ansC c g) w is i.res)) else .error (st.err (.call g))
          | _ => .error (st.err (.inst i.res))
        | _ =>
          match valT c.fl c.M.tab st.D st.I i with
          | .ok v => go c fuel p (st.next is i.res v) .rest
          | .error e => .error (st.err e)
      | [] =>
        match st.t with
        | .br t =>
          match st.enter c t with
          | .ok st' =>
            match p with
            | .jump h as =>
              bif isBlk c h t.blk then (bif st'.lands c h as then .ok () else .error (st.err (.jump h))) else go c fuel p st' .rest
            | p => go c fuel p st' .rest
          | .error e => .error (st.err e)
        | .cbr v a b =>
          match opndT c.M.tab st.D st.I v with
          | some q =>
            match litB q with
            | some z =>
              match st.enter c (bif z then a else b) with
              | .ok st' => go c fuel p st' .rest
              | .error e => .error (st.err e)
            | none =>
              match p with
              | .ite q' x y =>
                match xC st.S st.D q', st.enter c a, st.enter c b with
                | some t, .ok sa, .ok sb =>
                  bif T.beq t q then
                    match go c fuel x sa (need c x sa) with
                    | .ok _ => go c fuel y sb (need c y sb)
                    | .error e => .error e
                  else .error (st.err (.cond v))
                | _, _, _ => .error (st.err (.cond v))
              | _ => .error (st.err (.cond v))
          | none => .error (st.err (.cond v))
        | .ret (some o) =>
          match p with
          | .ret e =>
            match xE st.S st.D e c.rw, opndT c.M.tab st.D st.I o with
            | some a, some b => bif eqF st.D (toC c.fl st.D c.rc a) b then .ok () else .error (st.err .result)
            | _, _ => .error (st.err .result)
          | _ => .error (st.err .result)
        | _ => .error (st.err .shape)

def start (c : Ctx) (fuel : Nat) (p : Prog) (st : St) : Except Why Unit := go c fuel p st (need c p st)

def anyDbl (j : Nat) : List (Vid × Loc) → Bool
  | [] => false
  | (_, .dbl i) :: l => Nat.beq i j || anyDbl j l
  | _ :: l => anyDbl j l

def kindAt (fl : Bool) (l : List (Vid × Loc)) (j : Nat) : Cls := bif fl && anyDbl j l then .dbl else .bits

def parsAt (q : Nat → Cls) (z : Nat → Nat) : Nat → List Width → MEnv
  | _, [] => .nil
  | j, w :: ws => (parsAt q z (j + 1) ws).put ⟨j, w, slC (q j) w j, z j⟩

def locT (ws : List Width) (I₀ : IEnv) : Loc → Option T
  | .par j => ws[j]?.map fun w => mv w j
  | .dbl j => ws[j]?.map fun _ => .dbl (Nat.add j 64)
  | .lit k z => some (A64Stave.lit k z)
  | .same u => IEnv.get I₀ u

def locsT (ws : List Width) (I₀ : IEnv) : List (Vid × Loc) → Option IEnv
  | [] => some I₀
  | (v, l) :: ls => (locT ws I₀ l).bind fun t => (locsT ws I₀ ls).map fun I => I.put v (some t)

def cellsI : Nat → List Cl → IEnv
  | _, [] => .nil
  | k, .at v :: cs => (cellsI (k + 1) cs).put v (some (.var .w k))
  | k, .lo v :: cs => (cellsI (k + 1) cs).put v (some (.dbl k))
  | k, _ :: cs => cellsI (k + 1) cs

def cellsZ (I : IEnv) : List Cl → Cells
  | [] => []
  | .at v :: cs => IEnv.get I v :: cellsZ I cs
  | .lit n :: cs => some (A64Stave.lit .u32 (Int.ofNat n)) :: cellsZ I cs
  | .off :: cs => none :: cellsZ I cs
  | .lo v :: cs => (IEnv.get I v).map loR :: cellsZ I cs
  | .hi v :: cs => (IEnv.get I v).map hiR :: cellsZ I cs

def headOk (c : Ctx) (fuel : Nat) (p : Prog) (h : Nat) : Except Why Unit :=
  match c.sites[h]?, c.params[h]? with
  | some s, some ws =>
    match c.M.block? c.f s.blk, locsT ws (cellsI 0 s.cells) s.locs with
    | some x, some I =>
      bif Nat.beq c.size (4 * s.cells.length) then start c fuel p ⟨ws.length, parsAt (kindAt c.fl s.locs) (fun j => s.zs.getD j 0) 0 ws, .nil, I, cellsZ I s.cells, x.insts.toList, x.term, []⟩
      else .error (.size s.cells.length)
    | _, _ => .error (.block s.blk)
  | _, _ => .error (.jump h)

def locOf (q : Cls) (j : Nat) : Loc :=
  match q with
  | .dbl => .dbl j
  | .bits => .par j

def firstSite (c : Ctx) (qs : List Cls) : Option Site :=
  (c.M.block? c.f 0).map fun b => ⟨0, b.params.zipIdx.map fun p => (p.1.1, locOf (qs.getD p.2 .bits) p.2), List.replicate (c.size / 4) (.lit 0), []⟩

def varsAt : Nat → List Width → List (Width × T)
  | _, [] => []
  | j, w :: ws => (w, .var w j) :: varsAt (j + 1) ws

def inT : Cls → Width → Nat → T
  | .dbl, .x, j => .raw (.dbl j)
  | _, w, j => .var w j

def outT : Cls → Width → Nat → T
  | .dbl, .x, j => .dbl j
  | _, w, j => .var w j

def varsIn : Nat → List Cls → List Width → List (Width × T)
  | j, q :: qs, w :: ws => (w, inT q w j) :: varsIn (j + 1) qs ws
  | _, _, _ => []

def varsOut : Nat → List Cls → List Width → List T
  | j, q :: qs, w :: ws => outT q w j :: varsOut (j + 1) qs ws
  | _, _, _ => []

def sigOk (c : Ctx) (qs : List Cls) (args : List Width) : Bool :=
  match c.M.block? c.f 0, c.params[0]?, c.sites[0]? with
  | some b, some ws, some s =>
    Nat.beq b.params.length args.length && (widthsAre (varsAt 0 ws) args && ((Ir.slotLays c.M.tab.types b).isEmpty &&
      (Nat.beq s.blk 0 && (arrive c.fl .nil (varsIn 0 qs ws) (bindT b.params (varsOut 0 qs ws) .nil) s.locs &&
        (arriveC .nil .nil none (List.replicate (c.size / 4) (some (zero .u32))) s.cells && s.zs.isEmpty)))))
  | _, _, _ => false

def headsOk (c : Ctx) (fuel : Nat) : List Prog → Nat → Except Why Unit
  | [], _ => .ok ()
  | p :: ps, h =>
    match headOk c fuel p h with
    | .ok _ => headsOk c fuel ps (h + 1)
    | .error e => .error (.head h e)

structure Cert where
  gs : List FnId
  sites : List Site
  fuel : Nat
  wide : Bool := false
  deriving Repr

def ctxOf (fl : Bool) (M : Module) (f : FnId) (u : A64Run.Fn) (cert : Cert) : Ctx :=
  let c : Ctx := ⟨fl, M, f, u.callees.zip cert.gs, u.sig.ret, resK fl u.sig, u.size, u.heads.map (·.params), [], cert.wide⟩
  { c with sites := match firstSite c (argK fl u.sig) with
      | some s => s :: cert.sites
      | none => [] }

def sigTyped (fl : Bool) (M : Module) (f : FnId) (g : A64Run.Sig) : Bool :=
  match M.fn? f, M.block? f 0 with
  | some x, some b => paramsC M.tab x.head.params (argK fl g) g.args && (tyIs M.tab (resK fl g) g.ret x.head.ret && (b.params.map (·.2) == x.head.params))
  | _, _ => false

def outOfRange (n : Nat) : List Prog → Option Nat
  | [] => none
  | p :: ps => match (A64Run.jumps p).find? fun j => !Nat.blt j.1 n with
    | some j => some j.1
    | none => outOfRange n ps

def _root_.A64Run.Prog.cellFree : Prog → Bool
  | .bind _ _ k => k.cellFree
  | .ite _ t f => t.cellFree && f.cellFree
  | .callT _ _ _ k => k.cellFree
  | .callP _ _ _ k => k.cellFree
  | .load _ _ _ => false
  | .store _ _ _ _ _ => false
  | .loadN _ _ _ => false
  | .storeN _ _ _ _ _ => false
  | _ => true

def exactOk (u : A64Run.Fn) (ps : List Prog) : Bool :=
  !u.sig.exact || (u.callees.all (·.sig.exact) && ps.all Prog.cellFree)

def runK (fl : Bool) (M : Module) (f : FnId) (u : A64Run.Fn) (ps : List Prog) (cert : Cert) : Except Why Unit :=
  let c := ctxOf fl M f u cert
  bif Nat.beq (u.size % 4) 0 && Nat.ble u.size 256 then
    bif sigTyped fl M f u.sig then
      bif Nat.beq ps.length u.heads.length && sigOk c (argK fl u.sig) u.sig.args then
        match outOfRange u.heads.length ps with
        | none => bif exactOk u ps then headsOk c cert.fuel ps 0 else .error .silent
        | some h => .error (.jump h)
      else .error .sig
    else .error .types
  else .error (.size u.size)

def checkK (fl : Bool) (M : Module) (f : FnId) (u : A64Run.Fn) (ps : List Prog) (cert : Cert) : Bool :=
  match runK fl M f u ps cert with
  | .ok _ => true
  | .error _ => false

abbrev run := runK false
abbrev check := checkK false

end A64Stave

import Leaf.Agg
import IrWf.Rule

set_option autoImplicit false

namespace Leaf.Lower

open A64Leaf (isScalarTy scalarByteWidth)
open Leaf.Agg (allOf Kit kitOf inst castTo written gives quiet ptrTo splitInst idxOf maxVid)

structure Tools where
  kit : Kit
  flag : Ir.Ty
  nums : List (Nat × Ir.Ty × Option Ir.Ty)
  deriving DecidableEq, Repr

def widthOf : Nat → Option Ir.IntW
  | 1 => some .w8
  | 2 => some .w16
  | 4 => some .w32
  | 8 => some .size
  | _ => none

def isNum (T : Ir.Types) (s : Nat) (t : Ir.Ty) : Bool :=
  match widthOf s with
  | some w => T.key t == .int false w && (T.lay t).size == s
  | none => false

def Tools.num (K : Tools) (s : Nat) : Option Ir.Ty := (K.nums.find? fun p => p.1 == s).map fun p => p.2.1

def Tools.place (K : Tools) (s : Nat) : Option Ir.Ty := (K.nums.find? fun p => p.1 == s).bind fun p => p.2.2

def numOk (T : Ir.Types) (p : Nat × Ir.Ty × Option Ir.Ty) : Bool :=
  isNum T p.1 p.2.1 && p.2.2.toList.all fun q => splitInst.keyThin T q && T.pointee q == p.2.1

def Tools.ok (T : Ir.Types) (K : Tools) : Bool :=
  K.kit.ok T && T.key K.flag == .bool && K.nums.all (numOk T)

def toolsOf (T : Ir.Types) : Option Tools :=
  let r := List.range T.keys.size
  match kitOf T, r.find? fun t => T.key t == .bool with
  | some k, some b =>
    some ⟨k, b, [1, 2, 4, 8].filterMap fun s => (r.find? (isNum T s)).map fun t => (s, t, ptrTo T t)⟩
  | _, _ => none

inductive Calc where
  | num (z : Nat)
  | word (o : Ir.Opnd)
  | low (o : Ir.Opnd) (s : Nat)
  | cut (a : Calc) (s : Nat)
  | shr (a : Calc) (k : Nat)
  | cat (a b : Calc) (k : Nat)
  deriving DecidableEq, Repr

def two (K : Tools) (r : Ir.Vid) (o : Ir.Total) (a b : Ir.Opnd) : Ir.Inst :=
  inst (some r) (.total o) (some K.kit.len) [a, b] [some K.kit.len, some K.kit.len]

def wrapTo (r : Ir.Vid) (t : Ir.Ty) (a : Ir.Opnd) : Ir.Inst := inst (some r) (.cast .wrap) (some t) [a] []

abbrev Made := List Ir.Inst × Ir.Opnd × Nat
abbrev Mades := List Ir.Inst × List Ir.Opnd × Nat

def emit (K : Tools) (nm : Nat → Ir.Vid) : Calc → Nat → Option Made
  | .num z, n => if z < 2 ^ 64 then some ([], .int z none, n) else none
  | .word o, n => some ([castTo (nm n) K.kit.len o], .val (nm n), n + 1)
  | .low o s, n =>
    match K.num s with
    | none => none
    | some u => some ([wrapTo (nm n) u o, castTo (nm (n + 1)) K.kit.len (.val (nm n))], .val (nm (n + 1)), n + 2)
  | .cut a s, n =>
    match emit K nm a n, K.num s with
    | some (is, x, n1), some u => some (is ++ [wrapTo (nm n1) u x, castTo (nm (n1 + 1)) K.kit.len (.val (nm n1))], .val (nm (n1 + 1)), n1 + 2)
    | _, _ => none
  | .shr a k, n =>
    match emit K nm a n with
    | none => none
    | some (is, x, n1) => if k < 8 then some (is ++ [two K (nm n1) .shrWrap x (.int (8 * k : Nat) none)], .val (nm n1), n1 + 1) else none
  | .cat a b k, n =>
    match emit K nm a n with
    | none => none
    | some (is, x, n1) =>
      match emit K nm b n1 with
      | none => none
      | some (js, y, n2) =>
        if k < 8 then
          some (is ++ (js ++ [two K (nm n2) .shlWrap y (.int (8 * k : Nat) none), two K (nm (n2 + 1)) .or x (.val (nm n2))]),
            .val (nm (n2 + 1)), n2 + 2)
        else none

def emitAll (K : Tools) (nm : Nat → Ir.Vid) : List Calc → Nat → Option Mades
  | [], n => some ([], [], n)
  | c :: cs, n =>
    match emit K nm c n with
    | none => none
    | some (is, x, n1) =>
      match emitAll K nm cs n1 with
      | none => none
      | some (js, xs, n2) => some (is ++ js, x :: xs, n2)

abbrev Piece := Nat × Nat × Ir.Opnd

def part (ps : List Piece) : Nat → Nat → Option Calc
  | h, o =>
    match ps.find? fun p => p.1 == o && p.2.1 == 2 ^ h with
    | some p => some (if h = 3 then .word p.2.2 else .low p.2.2 (2 ^ h))
    | none =>
      if ps.all fun p => decide (p.1 + p.2.1 ≤ o) || decide (o + 2 ^ h ≤ p.1) then some (.num 0)
      else match ps.find? fun p => decide (p.1 < o) && decide (o + 2 ^ h ≤ p.1 + p.2.1) with
      | some p => some (.cut (.shr (.word p.2.2) (o - p.1)) (2 ^ h))
      | none => match ps.find? fun p => p.1 == o && decide (2 ^ h < p.2.1) with
      | some p => some (.low p.2.2 (2 ^ h))
      | none => match h with
        | 0 => none
        | h + 1 =>
          match part ps h o, part ps h (o + 2 ^ h) with
          | some a, some (.num 0) => some a
          | some a, some b => some (.cat a b (2 ^ h))
          | _, _ => none

def apart (ps : List Piece) : Bool :=
  decide (ps.Pairwise fun a b => a.1 + a.2.1 ≤ b.1 ∨ b.1 + b.2.1 ≤ a.1)

def wordsOf (T : Ir.Types) (t : Ir.Ty) : Nat := ((T.lay t).size + 7) / 8

def piecesOf (T : Ir.Types) (t : Ir.Ty) (q : Nat) (os : List Ir.Opnd) : List Piece :=
  if isScalarTy T t then os.map fun x => (q, (T.lay t).size, x)
  else os.zipIdx.map fun x => (q + 8 * x.2, min 8 ((T.lay t).size - 8 * x.2), x.1)

abbrev Arg := Ir.Ty × List Ir.Opnd

def fieldPieces (T : Ir.Types) : List Arg → List Nat → List Piece
  | (t, os) :: as, q :: qs => piecesOf T t q os ++ fieldPieces T as qs
  | _, _ => []

def widthOk (T : Ir.Types) (t : Ir.Ty) : Bool := !isScalarTy T t || scalarByteWidth T t == some (T.lay t).size

def laidOk (T : Ir.Types) (n : Nat) : Nat → List Ir.Ty → List Nat → Bool
  | _, [], [] => true
  | cur, u :: us, q :: qs => decide (cur ≤ q) && decide (q + (T.lay u).size ≤ n) && widthOk T u && laidOk T n (q + (T.lay u).size) us qs
  | _, _, _ => false

def build (K : Tools) (nm : Nat → Ir.Vid) (n : Nat) (ps : List Piece) : Option Mades :=
  if apart ps then
    match allOf (fun k => part ps 3 (8 * k)) (List.range n) with
    | none => none
    | some cs => emitAll K nm cs 0
  else none

def fieldTys (T : Ir.Types) (t : Ir.Ty) : Option (List Ir.Ty) :=
  match T.key t with
  | .tuple us => some us
  | .adt _ _ => match T.shape t with
    | .struct us => some us
    | .enum _ => none
  | _ => none

def arrayTys (T : Ir.Types) (t : Ir.Ty) : Option (List Ir.Ty × List Nat) :=
  match T.key t with
  | .array u k => if k ≤ 64 then some (List.replicate k u, (List.range' 0 k).map (· * (T.lay u).size)) else none
  | _ => none

def variantTys (T : Ir.Types) (t : Ir.Ty) (v : Nat) : Option (List Ir.Ty) :=
  match T.key t with
  | .adt _ _ => match T.shape t with
    | .struct _ => none
    | .enum vs => vs[v]?
  | _ => none

def across (os : List Ir.Opnd) (k a : Nat) : Option Calc :=
  match os[a]? with
  | none => none
  | some w =>
    match os[a + 1]? with
    | none => some (.shr (.word w) k)
    | some w' => some (.cat (.shr (.word w) k) (.word w') (8 - k))

def field (T : Ir.Types) (K : Tools) (nm : Nat → Ir.Vid) (r : Ir.Vid) (u : Ir.Ty) (q : Nat) (os : List Ir.Opnd) : Option Mades :=
  let s := (T.lay u).size
  if isScalarTy T u then
    if q % 8 + s ≤ 8 ∧ scalarByteWidth T u = some s then
      match os[q / 8]? with
      | none => none
      | some w =>
        match (if q % 8 = 0 then some ([], w, 0) else emit K nm (.shr (.word w) (q % 8)) 0 : Option Made) with
        | none => none
        | some (is, x, n) =>
          match T.key u with
          | .bool => some (is ++ [wrapTo (nm n) K.kit.byte x,
              inst (some r) (.total .ne) (some u) [.val (nm n), .int 0 none] [some K.kit.byte, some K.kit.byte]], [.val r], n + 1)
          | .ref _ _ | .ptr _ _ => some (is ++ [castTo r u x], [.val r], n)
          | _ => some (is ++ [wrapTo r u x], [.val r], n)
    else none
  else if s = 0 then none
  else if q % 8 = 0 then
    if q + s ≤ 8 * os.length then some ([], (os.drop (q / 8)).take ((s + 7) / 8), 0) else none
  else if q % 8 + s ≤ 8 then
    match os[q / 8]? with
    | none => none
    | some w => (emit K nm (.shr (.word w) (q % 8)) 0).map fun x => (x.1, [x.2.1], x.2.2)
  else if q + s ≤ 8 * os.length then
    match allOf (fun i => across os (q % 8) (q / 8 + i)) (List.range ((s + 7) / 8)) with
    | none => none
    | some cs => emitAll K nm cs 0
  else none

def nextBy (r : Ir.Vid) (t : Ir.Ty) (a : Ir.Opnd) (o : Nat) : Ir.Inst :=
  inst (some r) .addrElem (some t) [a, .int o none] [some t]

def loadAll (K : Tools) (nm : Nat → Ir.Vid) (a : Ir.Opnd) (size : Nat) : Nat → Nat → Nat → Option Mades
  | _, 0, n => some ([], [], n)
  | o, c + 1, n =>
    match K.num (min 8 (size - o)), loadAll K nm a size (o + 8) c (n + 4) with
    | some u, some (js, xs, n2) =>
      some ([castTo (nm n) K.kit.ptr a, nextBy (nm (n + 1)) K.kit.ptr (.val (nm n)) o,
        inst (some (nm (n + 2))) .load (some u) [.val (nm (n + 1))] [some K.kit.ptr],
        castTo (nm (n + 3)) K.kit.len (.val (nm (n + 2)))] ++ js, .val (nm (n + 3)) :: xs, n2)
    | _, _ => none

def storeAll (K : Tools) (nm : Nat → Ir.Vid) (a : Ir.Opnd) (size : Nat) : Nat → List Ir.Opnd → Nat → Option (List Ir.Inst × Nat)
  | _, [], n => some ([], n)
  | o, x :: xs, n =>
    match K.num (min 8 (size - o)), K.place (min 8 (size - o)), storeAll K nm a size (o + 8) xs (n + 4) with
    | some u, some p, some (js, n2) =>
      some ([castTo (nm n) K.kit.ptr a, nextBy (nm (n + 1)) K.kit.ptr (.val (nm n)) o,
        castTo (nm (n + 2)) p (.val (nm (n + 1))), wrapTo (nm (n + 3)) u x,
        inst none .store none [.val (nm (n + 2)), .val (nm (n + 3))] [some p, some u]] ++ js, n2)
    | _, _, _ => none

def exactTy (T : Ir.Types) : Nat → Ir.Ty → Bool
  | 0, _ => false
  | n + 1, t =>
    let z := (T.lay t).size
    match T.key t with
    | .int _ w => z == w.bits / 8
    | .char => z == 4
    | .ref _ u | .ptr _ u => z == if T.wide u then 16 else 8
    | .tuple us => laidOk T z 0 us ((T.lay t).offs.headD []) && us.all (exactTy T n)
    | .adt _ _ => match T.shape t with
      | .struct us => laidOk T z 0 us ((T.lay t).offs.headD []) && us.all (exactTy T n)
      | .enum vs => decide (4 ≤ z) && (List.range vs.length).all fun k =>
          laidOk T z 4 (vs.getD k []) ((T.lay t).offs.getD k []) && (vs.getD k []).all (exactTy T n)
    | _ => false

def guard (K : Tools) (nm : Nat → Ir.Vid) (w : Ir.Opnd) (v : Nat) : Option (List Ir.Inst) :=
  match K.num 4 with
  | none => none
  | some u =>
    if v < 2 ^ 32 then
      some [wrapTo (nm 0) u w, inst (some (nm 1)) (.total .eq) (some K.flag) [.val (nm 0), .int v none] [some u, some u],
        castTo (nm 2) K.kit.len (.val (nm 1)),
        inst (some (nm 3)) (.arith .div) (some K.kit.len) [.int 1 none, .val (nm 2)] [some K.kit.len, some K.kit.len]]
    else none

def selects (K : Tools) (nm : Nat → Ir.Vid) (c : Ir.Opnd) : List Ir.Opnd → List Ir.Opnd → Nat → Option Mades
  | [], [], n => some ([], [], n)
  | a :: as, b :: bs, n =>
    match selects K nm c as bs (n + 1) with
    | some (js, xs, n2) => some (inst (some (nm n)) .select (some K.kit.len) [c, a, b] [] :: js, .val (nm n) :: xs, n2)
    | none => none
  | _, _, _ => none

abbrev Dict := List (Ir.Vid × Arg)

def look (D : Dict) (v : Ir.Vid) : Option Arg := (D.find? fun p => p.1 == v).map (·.2)

def opOf (T : Ir.Types) (D : Dict) (t : Ir.Ty) : Ir.Opnd → Option (List Ir.Opnd)
  | .val v =>
    match look D v with
    | some (u, os) => if u = t then some os else none
    | none => none
  | .int z u => if u = some t ∧ T.holds t z = true ∧ isScalarTy T t = true then some [.int z u] else none
  | _ => none

def argsOf (T : Ir.Types) (D : Dict) : List Ir.Opnd → List (Option Ir.Ty) → Option (List Arg)
  | [], [] => some []
  | o :: os, some t :: ts =>
    match opOf T D t o, argsOf T D os ts with
    | some x, some xs => some ((t, x) :: xs)
    | _, _ => none
  | _, _ => none

def fine (T : Ir.Types) (r : Array Nat) (i : Ir.Inst) (t : Ir.Ty) : Bool :=
  Ir.Wf.solid r t && !T.param i.op t (T.keysOf i.tys) && (Ir.Wf.arity i.op).all (· == i.args.length) &&
    i.tys.all (fun u => u.all (Ir.Wf.solid r)) && match Ir.Wf.value T i.op t i.tys i.args with | .ok _ => true | .error _ => false

def plain (T : Ir.Types) (i : Ir.Inst) (as : List Arg) : Option (List Ir.Inst × List Ir.Opnd × Nat) :=
  if as.all fun a => isScalarTy T a.1 && a.2.length == 1 then
    some ([{ i with args := as.flatMap (·.2) }], i.res.toList.map .val, 0)
  else none

def lowerRes (T : Ir.Types) (K : Tools) (nm : Nat → Ir.Vid) (i : Ir.Inst) (r : Ir.Vid) (t : Ir.Ty) (as : List Arg) : Option Mades :=
  match i.op, as with
  | .load, [(p, [a])] =>
    if isScalarTy T t then
      if T.key t = .bool then
        if (T.lay t).size = 1 ∧ isScalarTy T p = true then
          some ([inst (some (nm 0)) .load (some K.kit.byte) [a] i.tys,
            inst (some r) (.total .ne) (some t) [.val (nm 0), .int 0 none] [some K.kit.byte, some K.kit.byte]], [.val r], 1)
        else none
      else if widthOk T t then plain T i as else none
    else if exactTy T T.depth t = true ∧ isScalarTy T p = true then loadAll K nm a (T.lay t).size 0 (wordsOf T t) 0
    else none
  | .make, as =>
    match fieldTys T t with
    | none =>
      match arrayTys T t with
      | none => none
      | some p => if laidOk T (T.lay t).size 0 p.1 p.2 then build K nm (wordsOf T t) (fieldPieces T as p.2) else none
    | some us =>
      let qs := (T.lay t).offs.headD []
      if laidOk T (T.lay t).size 0 us qs then build K nm (wordsOf T t) (fieldPieces T as qs) else none
  | .enumMake v, as =>
    match variantTys T t v with
    | none => none
    | some us =>
      let qs := (T.lay t).offs.getD v []
      if laidOk T (T.lay t).size 4 us qs = true ∧ 4 ≤ (T.lay t).size then
        build K nm (wordsOf T t) ((0, 4, .int v none) :: fieldPieces T as qs)
      else none
  | .get, (ta, os) :: _ =>
    match fieldTys T ta, i.args[1]?.bind (idxOf T) with
    | some us, some k =>
      let qs := (T.lay ta).offs.headD []
      match us[k]?, qs[k]? with
      | some u, some q => if u = t ∧ laidOk T (T.lay ta).size 0 us qs = true then field T K nm r t q os else none
      | _, _ => none
    | _, _ => none
  | .enumTag, [(ta, w :: _)] => if 4 ≤ (T.lay ta).size then some ([wrapTo r t w], [.val r], 0) else none
  | .enumGet v f, [(ta, w :: ws)] =>
    match variantTys T ta v with
    | none => none
    | some us =>
      let qs := (T.lay ta).offs.getD v []
      match us[f]?, qs[f]?, guard K nm w v with
      | some u, some q, some g =>
        if u = t ∧ laidOk T (T.lay ta).size 4 us qs = true ∧ 4 ≤ (T.lay ta).size then
          (field T K (fun n => nm (n + 4)) r t q (w :: ws)).map fun x => (g ++ x.1, x.2.1, x.2.2 + 4)
        else none
      | _, _, _ => none
  | .sliceMake, [(p, [a]), (n, [b])] =>
    if isScalarTy T p = true ∧ isScalarTy T n = true ∧ (T.lay t).size = 16 then emitAll K nm [.word a, .word b] 0 else none
  | .slicePtr, [(ta, [p, _])] =>
    if splitInst.keyThin T t = true ∧ (T.lay ta).size = 16 ∧ Ir.Wf.fat T ta = true then some ([castTo r t p], [.val r], 0) else none
  | .sliceLen, [(ta, [_, n])] =>
    if Leaf.Agg.isLen T t = true ∧ (T.lay ta).size = 16 then some ([castTo r t n], [.val r], 0) else none
  | .cast .exact, [(ta, os)] =>
    if isScalarTy T ta then if isScalarTy T t && widthOk T t then plain T i as else none
    else match os with
      | [p, n] =>
        if (T.lay ta).size = 16 ∧ Ir.Wf.fat T ta = true then
          if splitInst.keyThin T t then some ([castTo r t p], [.val r], 0)
          else if splitInst.keyWide T t = true ∧ (T.lay t).size = 16 then some ([], [p, n], 0)
          else none
        else none
      | _ => none
  | .select, [(tc, [c]), (ta, as'), (tb, bs)] =>
    if isScalarTy T t then if widthOk T t then plain T i as else none
    else if isScalarTy T tc = true ∧ ta = t ∧ tb = t then selects K nm c as' bs 0
    else none
  | op, as => if gives op && isScalarTy T t && widthOk T t then plain T i as else none

def lowerEffect (T : Ir.Types) (K : Tools) (nm : Nat → Ir.Vid) (i : Ir.Inst) (as : List Arg) : Option (List Ir.Inst × Nat) :=
  match i.op, as with
  | .store, [(p, [a]), (t, os)] =>
    if isScalarTy T t then (plain T i as).map fun x => (x.1, 0)
    else if T.pointee p = t ∧ isScalarTy T p = true ∧ T.param .store 0 (T.keysOf i.tys) = false ∧ (T.lay t).size < 2 ^ 64 then storeAll K nm a (T.lay t).size 0 os 0
    else none
  | op, as => if quiet op then (plain T i as).map fun x => (x.1, 0) else none

structure Out where
  ptr : Ir.Vid
  back : Bool
  deriving DecidableEq, Repr

structure Cfg where
  tools : Tools
  base : Nat
  rank : Array Nat
  word : Nat
  params : List (List Ir.Ty)
  ret : Option Ir.Ty
  out : Option Out
  refs : Bool
  deriving DecidableEq, Repr

def Cfg.fixed (C : Cfg) : Bool := C.out.isSome || C.refs

def Cfg.name (C : Cfg) (v : Ir.Vid) (i : Nat) : Ir.Vid := C.base * (i + 1) + v

def Cfg.free (C : Cfg) (ws : List Ir.Vid) : Bool :=
  match C.out with
  | none => true
  | some O => !ws.contains O.ptr

def Cfg.names (C : Cfg) (v : Ir.Vid) (n : Nat) : List Ir.Vid := (List.range n).map (C.name v)

def avoids (ws : List Ir.Vid) (os : List Ir.Opnd) : Bool := os.all fun o => match o with | .val v => !ws.contains v | _ => true

def Dict.avoid (D : Dict) (ws : List Ir.Vid) : Bool := D.all fun p => avoids ws p.2.2

def lowerInst (T : Ir.Types) (C : Cfg) (D : Dict) (i : Ir.Inst) : Option (List Ir.Inst × Dict) :=
  match argsOf T D i.args i.tys with
  | none => none
  | some as =>
    match i.res, i.ty with
    | some r, some t =>
      if fine T C.rank i t then
        match lowerRes T C.tools (C.name r) i r t as with
        | none => none
        | some (js, os, n) =>
          if D.avoid (r :: C.names r n) = true ∧ C.free (r :: C.names r n) = true ∧ r < C.base ∧ C.free (written js) = true ∧ D.avoid (written js) = true then
            some (js, (r, t, os) :: D)
          else none
      else none
    | none, none =>
      match lowerEffect T C.tools (C.name (C.base - 1)) i as with
      | none => none
      | some (js, n) =>
        if D.avoid (C.names (C.base - 1) n) = true ∧ C.free (written js) = true ∧ D.avoid (written js) = true then some (js, D) else none
    | _, _ => none

def lowerInsts (T : Ir.Types) (C : Cfg) : Dict → List Ir.Inst → Option (List Ir.Inst × Dict)
  | D, [] => some ([], D)
  | D, i :: is =>
    match lowerInst T C D i with
    | none => none
    | some (js, D') =>
      match lowerInsts T C D' is with
      | none => none
      | some (ks, E) => some (js ++ ks, E)

def vidsOf (T : Ir.Types) (C : Cfg) (p : Ir.Vid × Ir.Ty) : List Ir.Vid :=
  if isScalarTy T p.2 then [p.1] else C.names p.1 (wordsOf T p.2)

def tyOne (T : Ir.Types) (K : Tools) (t : Ir.Ty) : List Ir.Ty :=
  if isScalarTy T t then [t] else List.replicate (wordsOf T t) K.kit.len

def paramOf (T : Ir.Types) (C : Cfg) (p : Ir.Vid × Ir.Ty) : List (Ir.Vid × Ir.Ty) := (vidsOf T C p).zip (tyOne T C.tools p.2)

def dictOf (T : Ir.Types) (C : Cfg) (ps : List (Ir.Vid × Ir.Ty)) : Dict := ps.map fun p => (p.1, p.2, (vidsOf T C p).map .val)

def flatArgs (T : Ir.Types) (D : Dict) : List Ir.Opnd → List Ir.Ty → Option (List Ir.Opnd)
  | [], [] => some []
  | o :: os, t :: ts =>
    match opOf T D t o, flatArgs T D os ts with
    | some x, some xs => some (x ++ xs)
    | _, _ => none
  | _, _ => none

def lowerTarget (T : Ir.Types) (C : Cfg) (D : Dict) (t : Ir.Target) : Option Ir.Target :=
  match C.params[t.blk]? with
  | none => none
  | some ts => if C.fixed = true ∧ t.blk = 0 then none else (flatArgs T D t.args ts).map fun as => { blk := t.blk, args := as }

def lowerCases (T : Ir.Types) (C : Cfg) (D : Dict) : List (Int × Ir.Target) → Option (List (Int × Ir.Target))
  | [] => some []
  | (z, t) :: cs =>
    match lowerTarget T C D t, lowerCases T C D cs with
    | some t', some cs' => some ((z, t') :: cs')
    | _, _ => none

def oneOf (T : Ir.Types) (D : Dict) : Ir.Opnd → Option Ir.Opnd
  | .val v =>
    match look D v with
    | some (t, [o]) => if isScalarTy T t then some o else none
    | _ => none
  | .int z t => some (.int z t)
  | _ => none

def lowerTerm (T : Ir.Types) (C : Cfg) (D : Dict) : Ir.Term → Option Ir.Term
  | .br t => (lowerTarget T C D t).map .br
  | .cbr c t f =>
    match oneOf T D c, lowerTarget T C D t, lowerTarget T C D f with
    | some c', some t', some f' => some (.cbr c' t' f')
    | _, _, _ => none
  | .switch c cs d =>
    match oneOf T D c, lowerCases T C D cs, lowerTarget T C D d with
    | some c', some cs', some d' => some (.switch c' cs' d')
    | _, _, _ => none
  | .ret none => if C.ret.isNone then some (.ret none) else none
  | .ret (some o) =>
    match C.ret with
    | none => none
    | some t =>
      match opOf T D t o with
      | none => none
      | some os => (os[C.word]?).map fun x => .ret (some x)
  | .unreachable => some .unreachable

def lowerEnd (T : Ir.Types) (C : Cfg) (D : Dict) (t : Ir.Term) : Option (List Ir.Inst × Ir.Term) :=
  match C.out, t with
  | some O, .ret (some o) =>
    match C.ret with
    | none => none
    | some t =>
      match opOf T D t o with
      | none => none
      | some os =>
        match storeAll C.tools (C.name (C.base - 1)) (.val O.ptr) (T.lay t).size 0 os 0 with
        | none => none
        | some (js, n) =>
          if avoids (C.names (C.base - 1) n) (.val O.ptr :: os) = true ∧ isScalarTy T t = false ∧ C.free (written js) = true then
            some (js, .ret (if O.back then some (.val O.ptr) else none))
          else none
  | some _, .ret none => none
  | _, t => (lowerTerm T C D t).map fun t' => ([], t')

def lowerBlock (T : Ir.Types) (C : Cfg) (b : Ir.Block) : Option Ir.Block :=
  let ps := b.params.flatMap (paramOf T C)
  if (ps.map Prod.fst).Nodup ∧ (b.params.map Prod.fst).Nodup ∧ C.free (ps.map Prod.fst) = true then
    match lowerInsts T C (dictOf T C b.params) b.insts.toList with
    | none => none
    | some (is, D) => (lowerEnd T C D b.term).map fun t => { params := ps, insts := (is ++ t.1).toArray, term := t.2 }
  else none

def fits (T : Ir.Types) (r : Array Nat) (t : Ir.Ty) : Bool :=
  isScalarTy T t && scalarByteWidth T t == some (T.lay t).size ||
    !isScalarTy T t && Ir.Wf.solid r t && decide (0 < (T.lay t).size) && decide ((T.lay t).size ≤ 512)

def cfgOf (T : Ir.Types) (r : Array Nat) (h : Ir.Head) (w : Nat) (bs : List Ir.Block) (o : Bool × Bool) : Option Cfg :=
  match toolsOf T with
  | none => none
  | some K =>
    let base := maxVid bs + 2
    if bs.all (fun b => b.params.all fun p => fits T r p.2) && h.ret.toList.all (fits T r) then
      some ⟨K, base, r, w, bs.map fun b => b.params.map Prod.snd, h.ret, if o.1 then some ⟨base * 4096, o.2⟩ else none, false⟩
    else none

def headOf (T : Ir.Types) (C : Cfg) (h : Ir.Head) (bs : List Ir.Block) : Ir.Head :=
  { h with
    params := (bs.head?.map (·.params.map Prod.snd)).getD []
    ret := match C.out with
      | none => C.ret.bind fun t => (tyOne T C.tools t)[C.word]?
      | some O => if O.back then some C.tools.kit.ptr else none }

def addFirst (lead trail : List (Ir.Vid × Ir.Ty)) : List Ir.Block → List Ir.Block
  | [] => []
  | b :: bs => { b with params := lead ++ b.params ++ trail } :: bs

def distinct : List Ir.Block → Bool
  | [] => true
  | b :: _ => decide ((b.params.map Prod.fst).Nodup)

def lowerFn (M : Ir.Module) (r : Array Nat) (f : Ir.FnId) (w : Nat) (o : Bool × Bool)
    (ends : Cfg → List (Ir.Vid × Ir.Ty) × List (Ir.Vid × Ir.Ty)) : Option (Cfg × Ir.Module) :=
  match M.fn? f with
  | none => none
  | some g =>
    match g.body with
    | none => none
    | some bs =>
      match cfgOf M.tab.types r g.head w bs.toList o with
      | none => none
      | some C =>
        if C.tools.ok M.tab.types then
          match allOf (lowerBlock M.tab.types C) bs.toList with
          | none => none
          | some bs' =>
            let bs2 := addFirst (ends C).1 (ends C).2 bs'
            if distinct bs2 then some (C, Leaf.Live.withBody M f { g with head := headOf M.tab.types C g.head bs2 } bs2.toArray)
            else none
        else none

def byRef (T : Ir.Types) (t : Ir.Ty) : Bool := (Leaf.Agg.flatOf T t).isNone

def refParam (T : Ir.Types) (C : Cfg) (p : Ir.Vid × Ir.Ty) : List (Ir.Vid × Ir.Ty) :=
  if byRef T p.2 then [(p.1, C.tools.kit.ptr)] else paramOf T C p

def fetch (T : Ir.Types) (C : Cfg) : List (Ir.Vid × Ir.Ty) → Dict → Option (List Ir.Inst × Dict)
  | [], D => some ([], D)
  | p :: ps, D =>
    match loadAll C.tools (C.name p.1) (.val p.1) (T.lay p.2).size 0 (wordsOf T p.2) 0 with
    | none => none
    | some (js, os, n) =>
      if D.avoid (written js) = true ∧ (ps.all fun q => !(written js).contains q.1) = true ∧ avoids (C.names p.1 n) [.val p.1] = true ∧
          C.free (written js) = true then
        (fetch T C ps ((p.1, (p.2, os)) :: D)).map fun x => (js ++ x.1, x.2)
      else none

def enterRef (T : Ir.Types) (C : Cfg) (b : Ir.Block) : Option Ir.Block :=
  let ps := b.params.flatMap (refParam T C)
  if (ps.map Prod.fst).Nodup ∧ (b.params.map Prod.fst).Nodup ∧ C.free (ps.map Prod.fst) = true then
    match fetch T C (b.params.filter fun p => byRef T p.2) (dictOf T C (b.params.filter fun p => !byRef T p.2)) with
    | none => none
    | some (pre, D) =>
      match lowerInsts T C D b.insts.toList with
      | none => none
      | some (is, E) => (lowerEnd T C E b.term).map fun t => { b with params := ps, insts := (pre ++ is ++ t.1).toArray, term := t.2 }
  else none

def lowerRef (M : Ir.Module) (r : Array Nat) (f : Ir.FnId) (w : Nat) (o : Bool × Bool)
    (ends : Cfg → List (Ir.Vid × Ir.Ty) × List (Ir.Vid × Ir.Ty)) : Option (Cfg × Ir.Module) :=
  match M.fn? f with
  | none => none
  | some g =>
    match g.body with
    | none => none
    | some bs =>
      match cfgOf M.tab.types r g.head w bs.toList o, bs.toList with
      | some C0, b0 :: rest =>
        let C := { C0 with refs := true }
        if C.tools.ok M.tab.types then
          match enterRef M.tab.types C b0, allOf (lowerBlock M.tab.types C) rest with
          | some b0', some rest' =>
            let bs2 := addFirst (ends C).1 (ends C).2 (b0' :: rest')
            if distinct bs2 then some (C, Leaf.Live.withBody M f { g with head := headOf M.tab.types C g.head bs2 } bs2.toArray)
            else none
          | _, _ => none
        else none
      | _, _ => none

end Leaf.Lower

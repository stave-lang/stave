import Leaf.Live
import Leaf.Value

set_option autoImplicit false

namespace Leaf.Agg

open A64Leaf (isScalarTy)
open Leaf (Loc Abi)

inductive Shape where
  | one (t : Ir.Ty)
  | fat
  | nil
  | cons (h t : Shape)
  deriving DecidableEq, Repr

inductive Tree where
  | one (o : Ir.Opnd)
  | fat (p n : Ir.Opnd)
  | nil
  | cons (h t : Tree)
  deriving DecidableEq, Repr

def Shape.ofList : List Shape → Shape
  | [] => .nil
  | s :: ss => .cons s (Shape.ofList ss)

def Tree.ofList : List Tree → Tree
  | [] => .nil
  | s :: ss => .cons s (Tree.ofList ss)

def Tree.flat : Tree → List Ir.Opnd
  | .one o => [o]
  | .fat p n => [p, n]
  | .nil => []
  | .cons h t => h.flat ++ t.flat

def Tree.nth : Tree → Nat → Option Tree
  | .cons h _, 0 => some h
  | .cons _ t, n + 1 => t.nth n
  | _, _ => none

def Tree.put : Tree → Nat → Tree → Option Tree
  | .cons _ t, 0, x => some (.cons x t)
  | .cons h t, n + 1, x => (t.put n x).map (.cons h)
  | _, _, _ => none

def Tree.fits : Tree → Shape → Bool
  | .one _, .one _ => true
  | .fat _ _, .fat => true
  | .nil, .nil => true
  | .cons h t, .cons a b => h.fits a && t.fits b
  | _, _ => false

def allOf {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs =>
    match f x, allOf f xs with
    | some y, some ys => some (y :: ys)
    | _, _ => none

def shapeOf (T : Ir.Types) : Nat → Ir.Ty → Option Shape
  | 0, _ => none
  | n + 1, t =>
    if isScalarTy T t then some (.one t)
    else match T.key t with
    | .ref _ u | .ptr _ u => if T.wide u && (T.lay t).size == 16 then some .fat else none
    | .tuple us => (allOf (shapeOf T n) us).map Shape.ofList
    | .adt _ _ =>
      match T.shape t with
      | .struct us => (allOf (shapeOf T n) us).map Shape.ofList
      | .enum _ => none
    | .array u k => if k ≤ 8 then (shapeOf T n u).map (fun s => Shape.ofList (List.replicate k s)) else none
    | _ => none

structure Kit where
  byte : Ir.Ty
  len : Ir.Ty
  ptr : Ir.Ty
  place : Option Ir.Ty
  deriving DecidableEq, Repr

def leafAll (T : Ir.Types) (g : Ir.Ty → Nat → Option (List (Ir.Ty × Nat))) (n o : Nat) :
    List Ir.Ty → List Nat → Nat → Option (List (Ir.Ty × Nat))
  | [], [], _ => some []
  | u :: us, q :: qs, cur =>
    if cur ≤ q ∧ q + (T.lay u).size ≤ n then
      match g u (o + q), leafAll T g n o us qs (q + (T.lay u).size) with
      | some a, some b => some (a ++ b)
      | _, _ => none
    else none
  | _, _, _ => none

def leavesOf (T : Ir.Types) (K : Kit) : Nat → Ir.Ty → Nat → Option (List (Ir.Ty × Nat))
  | 0, _, _ => none
  | n + 1, t, o =>
    if isScalarTy T t then some [(t, o)]
    else match T.key t with
    | .ref _ u | .ptr _ u => if T.wide u && (T.lay t).size == 16 then some [(K.ptr, o), (K.len, o + 8)] else none
    | .tuple us => leafAll T (leavesOf T K n) (T.lay t).size o us ((T.lay t).offs.headD []) 0
    | .adt _ _ =>
      match T.shape t with
      | .struct us => leafAll T (leavesOf T K n) (T.lay t).size o us ((T.lay t).offs.headD []) 0
      | .enum _ => none
    | _ => none

def isByte (T : Ir.Types) (t : Ir.Ty) : Bool := T.key t == .int false .w8 && (T.lay t).size == 1

def isLen (T : Ir.Types) (t : Ir.Ty) : Bool := T.key t == .int false .size && (T.lay t).size == 8

def isPtr (T : Ir.Types) (t : Ir.Ty) : Bool :=
  match T.key t with
  | .ptr _ u => !T.wide u && T.elem t == 1 && (T.lay t).size == 8
  | _ => false

def isPlace (T : Ir.Types) (t : Ir.Ty) : Bool :=
  match T.key t with
  | .ref _ u | .ptr _ u => !T.wide u && isLen T u
  | _ => false

def kitOf (T : Ir.Types) : Option Kit :=
  let r := List.range T.keys.size
  match r.find? (isByte T), r.find? (isLen T), r.find? (isPtr T) with
  | some b, some l, some p => some ⟨b, l, p, r.find? (isPlace T)⟩
  | _, _, _ => none

def Kit.ok (T : Ir.Types) (K : Kit) : Bool :=
  isByte T K.byte && isLen T K.len && isPtr T K.ptr && (K.place.toList.all (isPlace T))

structure Out where
  ptr : Ir.Vid
  ty : Ir.Ty
  leaves : List (Ir.Ty × Nat × Ir.Ty)
  order : List Nat
  back : Bool
  deriving DecidableEq, Repr

structure Cfg where
  kit : Kit
  base : Nat
  word : Nat
  shapes : List (List Shape)
  ret : Option Shape
  out : Option Out
  deriving DecidableEq, Repr

def Cfg.top (C : Cfg) : Nat := C.base * 64

def Cfg.free (C : Cfg) (ws : List Ir.Vid) : Bool :=
  match C.out with
  | none => true
  | some O => !ws.contains O.ptr

def Cfg.name (C : Cfg) (i : Nat) (v : Ir.Vid) : Ir.Vid := C.base * (i + 1) + v

abbrev Dict := List (Ir.Vid × Tree)

def look (D : Dict) (v : Ir.Vid) : Option Tree := (D.find? (fun p => p.1 == v)).map (·.2)

def treeOf (D : Dict) : Ir.Opnd → Option Tree
  | .val v => look D v
  | .int z t => some (.one (.int z t))
  | _ => none

def oneOf (D : Dict) (o : Ir.Opnd) : Option Ir.Opnd :=
  match treeOf D o with
  | some (.one o') => some o'
  | _ => none

def idxOf (T : Ir.Types) : Ir.Opnd → Option Nat
  | .int z none => some z.toNat
  | .int z (some t) => match T.key t with | .int _ _ => some z.toNat | _ => none
  | _ => none

def inst (r : Option Ir.Vid) (op : Ir.Op) (t : Option Ir.Ty) (args : List Ir.Opnd) (tys : List (Option Ir.Ty)) :
    Ir.Inst := ⟨r, op, t, args, tys, none⟩

def castTo (r : Ir.Vid) (t : Ir.Ty) (a : Ir.Opnd) : Ir.Inst := inst (some r) (.cast .exact) (some t) [a] []

def nextTo (r : Ir.Vid) (t : Ir.Ty) (a : Ir.Opnd) : Ir.Inst :=
  inst (some r) .addrElem (some t) [a, .int 8 none] [some t]

def gives : Ir.Op → Bool
  | .arith _ | .total _ | .select | .addrField _ | .addrEnumField _ _ | .addrElem | .load | .threadBlock => true
  | .cast .exact | .cast .wrap | .cast .sat => true
  | _ => false

def quiet : Ir.Op → Bool
  | .store | .checkBounds | .panic _ => true
  | _ => false

def scalarRes (T : Ir.Types) (i : Ir.Inst) : Bool :=
  match i.res, i.ty with
  | some _, some t => isScalarTy T t
  | some _, none => false
  | none, _ => true

def splitPlain (T : Ir.Types) (D : Dict) (i : Ir.Inst) : Option (List Ir.Inst × Option Tree) :=
  match allOf (oneOf D) i.args with
  | none => none
  | some as =>
    let i' := { i with args := as }
    if gives i.op && scalarRes T i then some ([i'], i.res.map (fun r => .one (.val r)))
    else if quiet i.op && i.res.isNone then some ([i'], none)
    else none

def splitLoad (T : Ir.Types) (C : Cfg) (D : Dict) (i : Ir.Inst) : Option (List Ir.Inst × Option Tree) :=
  match i.res, i.ty, i.args with
  | some r, some t, [a] =>
    match oneOf D a with
    | none => none
    | some a' =>
      let n0 := C.name 0 r
      match T.key t with
      | .bool =>
        if (T.lay t).size = 1 then
          some ([inst (some n0) .load (some C.kit.byte) [a'] i.tys,
            inst (some r) (.total .ne) (some t) [.val n0, .int 0 none] [some C.kit.byte, some C.kit.byte]],
            some (.one (.val r)))
        else none
      | .ref _ u | .ptr _ u =>
        if T.wide u then
          if (T.lay t).size = 16 then
            let n1 := C.name 1 r
            let n2 := C.name 2 r
            let n3 := C.name 3 r
            some ([castTo n2 C.kit.ptr a', inst (some n0) .load (some C.kit.ptr) [a'] i.tys,
              nextTo n3 C.kit.ptr (.val n2), inst (some n1) .load (some C.kit.len) [.val n3] [some C.kit.ptr]],
              some (.fat (.val n0) (.val n1)))
          else none
        else splitPlain T D i
      | _ => splitPlain T D i
  | _, _, _ => none

def known (T : Ir.Types) (i : Ir.Inst) (t : Ir.Ty) : Bool :=
  !T.param i.op t (i.tys.map fun u => match u with | some u => T.key u | none => .int true .w64)

def splitInst (T : Ir.Types) (C : Cfg) (D : Dict) (i : Ir.Inst) : Option (List Ir.Inst × Option Tree) :=
  match i.op with
  | .load => splitLoad T C D i
  | .make => if i.res.isSome then (allOf (treeOf D) i.args).map (fun ts => ([], some (Tree.ofList ts))) else none
  | .get =>
    match i.res, i.args with
    | some _, [a, k] =>
      match treeOf D a, idxOf T k with
      | some t, some n => (t.nth n).map (fun x => ([], some x))
      | _, _ => none
    | _, _ => none
  | .set =>
    match i.res, i.args with
    | some _, [a, k, b] =>
      match treeOf D a, idxOf T k, treeOf D b with
      | some t, some n, some x => (t.put n x).map (fun y => ([], some y))
      | _, _, _ => none
    | _, _ => none
  | .sliceMake =>
    match i.res, i.args with
    | some r, [a, b] =>
      match oneOf D a, oneOf D b with
      | some p, some n =>
        some ([castTo (C.name 0 r) C.kit.ptr p, castTo (C.name 1 r) C.kit.len n],
          some (.fat (.val (C.name 0 r)) (.val (C.name 1 r))))
      | _, _ => none
    | _, _ => none
  | .slicePtr =>
    match i.res, i.ty, i.args with
    | some r, some t, [a] =>
      match treeOf D a with
      | some (.fat p _) => if keyThin T t then some ([castTo r t p], some (.one (.val r))) else none
      | _ => none
    | _, _, _ => none
  | .sliceLen =>
    match i.res, i.ty, i.args with
    | some r, some t, [a] =>
      match treeOf D a with
      | some (.fat _ n) => if isLen T t then some ([castTo r t n], some (.one (.val r))) else none
      | _ => none
    | _, _, _ => none
  | .cast .exact =>
    match i.res, i.ty, i.args with
    | some r, some t, [a] =>
      match treeOf D a with
      | some (.fat p n) =>
        if !known T i t then none
        else if keyThin T t then some ([castTo r t p], some (.one (.val r)))
        else if keyWide T t then some ([], some (.fat p n))
        else none
      | _ => splitPlain T D i
    | _, _, _ => splitPlain T D i
  | .select =>
    match i.res, i.args with
    | some r, [c, a, b] =>
      match oneOf D c, treeOf D a, treeOf D b with
      | some c', some (.fat p n), some (.fat q m) =>
        if known T i (i.ty.getD 0) then
          some ([inst (some (C.name 0 r)) .select (some C.kit.ptr) [c', p, q] [],
            inst (some (C.name 1 r)) .select (some C.kit.len) [c', n, m] []],
            some (.fat (.val (C.name 0 r)) (.val (C.name 1 r))))
        else none
      | _, _, _ => splitPlain T D i
    | _, _ => splitPlain T D i
  | _ => splitPlain T D i
where
  keyThin (T : Ir.Types) (t : Ir.Ty) : Bool := match T.key t with | .ref _ u | .ptr _ u => !T.wide u | _ => false
  keyWide (T : Ir.Types) (t : Ir.Ty) : Bool := match T.key t with | .ref _ u | .ptr _ u => T.wide u | _ => false

def Tree.avoids (ws : List Ir.Vid) (t : Tree) : Bool :=
  t.flat.all fun o => match o with | .val v => !ws.contains v | _ => true

def written (is : List Ir.Inst) : List Ir.Vid := is.filterMap (·.res)

def splitInsts (T : Ir.Types) (C : Cfg) (D : Dict) : List Ir.Inst → Option (List Ir.Inst × Dict)
  | [] => some ([], D)
  | i :: is =>
    match splitInst T C D i with
    | none => none
    | some (js, ot) =>
      if D.all (fun p => p.2.avoids (written js)) ∧ C.free (written js) = true then
        let D' := match i.res, ot with
          | some r, some t => (r, t) :: D
          | _, _ => D
        match splitInsts T C D' is with
        | none => none
        | some (ks, E) => some (js ++ ks, E)
      else none

def Shape.tree (C : Cfg) (v : Ir.Vid) : Nat → Shape → Tree × Nat
  | k, .one _ => (.one (.val (C.name k v)), k + 1)
  | k, .fat => (.fat (.val (C.name k v)) (.val (C.name (k + 1) v)), k + 2)
  | k, .nil => (.nil, k)
  | k, .cons h t =>
    let a := h.tree C v k
    let b := t.tree C v a.2
    (.cons a.1 b.1, b.2)

def Shape.types (C : Cfg) : Shape → List Ir.Ty
  | .one t => [t]
  | .fat => [C.kit.ptr, C.kit.len]
  | .nil => []
  | .cons h t => h.types C ++ t.types C

def paramTree (C : Cfg) (v : Ir.Vid) : Shape → Tree
  | .one _ => .one (.val v)
  | s => (s.tree C v 0).1

def vidOf : Ir.Opnd → Ir.Vid
  | .val v => v
  | _ => 0

def paramList (C : Cfg) (v : Ir.Vid) (s : Shape) : List (Ir.Vid × Ir.Ty) :=
  ((paramTree C v s).flat.map vidOf).zip (s.types C)

def splitParams (C : Cfg) : List (Ir.Vid × Ir.Ty) → List Shape → Dict × List (Ir.Vid × Ir.Ty)
  | (v, _) :: ps, s :: ss =>
    let r := splitParams C ps ss
    ((v, paramTree C v s) :: r.1, paramList C v s ++ r.2)
  | _, _ => ([], [])

def splitArgs (D : Dict) : List Ir.Opnd → List Shape → Option (List Ir.Opnd)
  | [], [] => some []
  | o :: os, s :: ss =>
    match treeOf D o, splitArgs D os ss with
    | some t, some as => if t.fits s then some (t.flat ++ as) else none
    | _, _ => none
  | _, _ => none

def splitTarget (C : Cfg) (D : Dict) (t : Ir.Target) : Option Ir.Target :=
  match C.shapes[t.blk]? with
  | none => none
  | some ss =>
    if C.out.isSome ∧ t.blk = 0 then none
    else (splitArgs D t.args ss).map (fun as => { blk := t.blk, args := as })

def splitCases (C : Cfg) (D : Dict) : List (Int × Ir.Target) → Option (List (Int × Ir.Target))
  | [] => some []
  | (z, t) :: cs =>
    match splitTarget C D t, splitCases C D cs with
    | some t', some cs' => some ((z, t') :: cs')
    | _, _ => none

def splitTerm (C : Cfg) (D : Dict) : Ir.Term → Option Ir.Term
  | .br t => (splitTarget C D t).map .br
  | .cbr c t f =>
    match oneOf D c, splitTarget C D t, splitTarget C D f with
    | some c', some t', some f' => some (.cbr c' t' f')
    | _, _, _ => none
  | .switch c cs d =>
    match oneOf D c, splitCases C D cs, splitTarget C D d with
    | some c', some cs', some d' => some (.switch c' cs' d')
    | _, _, _ => none
  | .ret none => if C.ret.isNone then some (.ret none) else none
  | .ret (some o) =>
    match treeOf D o, C.ret with
    | some t, some s => if t.fits s then (t.flat[C.word]?).map (fun x => .ret (some x)) else none
    | _, _ => none
  | .unreachable => some .unreachable

def storeAll (r : Ir.Vid) (K : Kit) (o : Ir.Vid) (x : Ir.Opnd) (l : Ir.Ty × Nat × Ir.Ty) : List Ir.Inst :=
  [inst (some r) .addrElem (some K.ptr) [.val o, .int l.2.1 none] [some K.ptr],
    castTo (r + 1) l.2.2 (.val r),
    inst none .store none [.val (r + 1), x] [some l.2.2, some l.1]]

def storesOf (K : Kit) (O : Out) (xs : List Ir.Opnd) : Ir.Vid → List Nat → Option (List Ir.Inst)
  | _, [] => some []
  | r, i :: is =>
    match xs[i]?, O.leaves[i]?, storesOf K O xs (r + 2) is with
    | some x, some l, some js => some (storeAll r K O.ptr x l ++ js)
    | _, _, _ => none

def splitEnd (C : Cfg) (D : Dict) (t : Ir.Term) : Option (List Ir.Inst × Ir.Term) :=
  match C.out, t with
  | some O, .ret (some o) =>
    match treeOf D o, C.ret with
    | some t, some s =>
      if t.fits s then
        match storesOf C.kit O t.flat C.top O.order with
        | some js =>
          if t.avoids (written js) ∧ C.free (written js) = true then
            some (js, .ret (if O.back then some (.val O.ptr) else none))
          else none
        | none => none
      else none
    | _, _ => none
  | some _, .ret none => none
  | _, t => (splitTerm C D t).map (fun t' => ([], t'))

def splitBlock (T : Ir.Types) (C : Cfg) (b : Ir.Block) (ss : List Shape) : Option Ir.Block :=
  if b.params.length = ss.length then
    let p := splitParams C b.params ss
    if (p.2.map Prod.fst).Nodup ∧ (b.params.map Prod.fst).Nodup ∧ C.free (p.2.map Prod.fst) = true then
      match splitInsts T C p.1 b.insts.toList with
      | none => none
      | some (is, D) =>
        (splitEnd C D b.term).map (fun t => { params := p.2, insts := (is ++ t.1).toArray, term := t.2 })
    else none
  else none

def splitBlocks (T : Ir.Types) (C : Cfg) : List Ir.Block → List (List Shape) → Option (List Ir.Block)
  | [], [] => some []
  | b :: bs, s :: ss =>
    match splitBlock T C b s, splitBlocks T C bs ss with
    | some b', some bs' => some (b' :: bs')
    | _, _ => none
  | _, _ => none

def maxVid (bs : List Ir.Block) : Nat :=
  bs.foldl (fun n b =>
    b.insts.toList.foldl (fun n i => max n (i.res.getD 0)) (b.params.foldl (fun n p => max n p.1) n)) 0

def shapesOf (T : Ir.Types) (bs : List Ir.Block) : Option (List (List Shape)) :=
  allOf (fun b => allOf (fun p => shapeOf T 6 p.2) b.params) bs

def retShape (T : Ir.Types) (h : Ir.Head) : Option (Option Shape) :=
  match h.ret with
  | none => some none
  | some t => (shapeOf T 6 t).map some

def cfgOf (T : Ir.Types) (h : Ir.Head) (w : Nat) (bs : List Ir.Block) : Option Cfg :=
  match kitOf T, shapesOf T bs, retShape T h with
  | some k, some ss, some r => some ⟨k, maxVid bs + 1, w, ss, r, none⟩
  | _, _, _ => none

def headOf (C : Cfg) (h : Ir.Head) (bs : List Ir.Block) : Ir.Head :=
  { h with
    params := (bs.head?.map (·.params.map Prod.snd)).getD []
    ret := C.ret.bind (fun s => (s.types C)[C.word]?) }

def splitFn (M : Ir.Module) (f : Ir.FnId) (w : Nat) : Option (Cfg × Ir.Module) :=
  match M.fn? f with
  | none => none
  | some g =>
    match g.body with
    | none => none
    | some bs =>
      match cfgOf M.tab.types g.head w bs.toList with
      | none => none
      | some C =>
        if C.kit.ok M.tab.types then
          match splitBlocks M.tab.types C bs.toList C.shapes with
          | none => none
          | some bs' =>
            some (C, Leaf.Live.withBody M f { g with head := headOf C g.head bs' } bs'.toArray)
        else none

def leafOk (T : Ir.Types) (n : Nat) (l : Ir.Ty × Nat × Ir.Ty) : Bool :=
  isScalarTy T l.1 && l.2.1 + (T.lay l.1).size ≤ n && T.pointee l.2.2 == l.1 && splitInst.keyThin T l.2.2 &&
    !T.param .store 0 [T.key l.2.2, T.key l.1]

def Out.ok (T : Ir.Types) (K : Kit) (O : Out) : Bool :=
  leavesOf T K 6 O.ty 0 == some (O.leaves.map fun l => (l.1, l.2.1)) && O.leaves.all (leafOk T (T.lay O.ty).size) &&
    decide (O.leaves.Pairwise fun a b => a.2.1 + (T.lay a.1).size ≤ b.2.1) &&
    (List.range O.leaves.length).all O.order.contains && decide (6 ≤ T.keys.size) && decide ((T.lay O.ty).size < 2 ^ 64)

def outHead (K : Kit) (O : Out) (h : Ir.Head) (b : Ir.Block) : Ir.Head :=
  { h with params := b.params.map Prod.snd, ret := if O.back then some K.ptr else none }

abbrev Params := List (Ir.Vid × Ir.Ty)

def splitOut (M : Ir.Module) (f : Ir.FnId) (mk : Cfg → Ir.Ty → Option (Out × Params × Params)) :
    Option (Cfg × Ir.Module) :=
  match M.fn? f with
  | none => none
  | some g =>
    match g.body, g.head.ret with
    | some bs, some t =>
      match cfgOf M.tab.types g.head 0 bs.toList with
      | none => none
      | some C0 =>
        match mk C0 t with
        | none => none
        | some (O, lead, trail) =>
          let C := { C0 with out := some O }
          if C.kit.ok M.tab.types = true ∧ O.ok M.tab.types C.kit = true ∧ O.ty = t then
            match splitBlocks M.tab.types C bs.toList C.shapes with
            | some (b :: rest) =>
              let b0 : Ir.Block := { b with params := lead ++ b.params ++ trail }
              if (b0.params.map Prod.fst).Nodup then
                some (C, Leaf.Live.withBody M f { g with head := outHead C.kit O g.head b0 } (b0 :: rest).toArray)
              else none
            | _ => none
          else none
    | _, _ => none

def ptrTo (T : Ir.Types) (t : Ir.Ty) : Option Ir.Ty :=
  (List.range T.keys.size).find? fun q => splitInst.keyThin T q && T.pointee q == t

def outOf (T : Ir.Types) (C : Cfg) (t : Ir.Ty) (back overlap : Bool) : Option Out :=
  match leavesOf T C.kit 6 t 0 with
  | none => none
  | some ls =>
    let n := ls.length
    let order := if overlap then List.range (n - 1) ++ [n - 2, n - 1] else List.range n
    (allOf (fun l => (ptrTo T l.1).map fun q => (l.1, l.2, q)) ls).map fun ls => ⟨C.base * 63, t, ls, order, back⟩

def flatOf (T : Ir.Types) (t : Ir.Ty) : Option Nat :=
  match shapeOf T 6 t with
  | some (.one _) => some 1
  | some .fat => some 2
  | _ => none

def lenOf (T : Ir.Types) (t : Ir.Ty) : Nat := (flatOf T t).getD (((T.lay t).size + 7) / 8)

def plain (T : Ir.Types) (h : Ir.Head) : Bool :=
  h.params.all (fun t => (flatOf T t).isSome) && h.ret.toList.all (fun t => (flatOf T t).isSome)

def argLocs {Reg : Type} (T : Ir.Types) : List Reg → List Ir.Ty → List (List (Loc Reg))
  | _, [] => []
  | rs, t :: ts => (rs.take (lenOf T t)).map .reg :: argLocs T (rs.drop (lenOf T t)) ts

def retLen (T : Ir.Types) (h : Ir.Head) : Nat := (h.ret.map (lenOf T)).getD 0

def abiFrom {Reg : Type} (args rets : List Reg) (M : Ir.Module) (f : Ir.FnId) : Abi Reg :=
  match M.head? f with
  | none => ⟨[], [], 0, none⟩
  | some h => ⟨argLocs M.tab.types args h.params, rets.take (retLen M.tab.types h), 0, none⟩

def hidden (T : Ir.Types) (least : Nat) (h : Ir.Head) : Bool :=
  match h.ret with
  | some t => (flatOf T t).isNone && decide (least ≤ (T.lay t).size)
  | none => false

def flatArgs (T : Ir.Types) (h : Ir.Head) : Bool := h.params.all fun t => (flatOf T t).isSome

def loadsWell (T : Ir.Types) (t : Ir.Ty) : Bool :=
  if isScalarTy T t then A64Leaf.scalarByteWidth T t == some (T.lay t).size
  else match T.key t with
    | .ref _ u | .ptr _ u => T.wide u && (T.lay t).size == 16
    | _ => false

def calm : Ir.Op → Bool
  | .make | .get | .set | .sliceMake | .sliceLen | .slicePtr | .enumMake _ | .enumTag | .enumGet _ _ => true
  | op => gives op || quiet op

def tame (T : Ir.Types) (i : Ir.Inst) : Bool :=
  match i.op with
  | .load | .threadBlock => loadsWell T (i.ty.getD 0)
  | op => calm op

def tameFn (M : Ir.Module) (f : Ir.FnId) : Bool :=
  ((M.body? f).getD #[]).toList.all fun b => b.insts.toList.all (tame M.tab.types)

def partLocs (C : Cfg) (lh : A64Leaf.LocHint) : List A64Leaf.LocHint :=
  match lh.place with
  | .slotSp off 16 =>
    [{ lh with val := C.name 0 lh.val, place := .slotSp off 8 }, { lh with val := C.name 1 lh.val, place := .slotSp (off + 8) 8 }]
  | .slotFp off 16 =>
    [{ lh with val := C.name 0 lh.val, place := .slotFp off 8 }, { lh with val := C.name 1 lh.val, place := .slotFp (off + 8) 8 }]
  | _ => []

def splitHint (C : Cfg) (hint : A64Leaf.FnHint) : A64Leaf.FnHint := { hint with locs := hint.locs ++ hint.locs.flatMap (partLocs C) }

def targetsOf : Ir.Term → List Ir.Bid
  | .br t => [t.blk]
  | .cbr _ t f => [t.blk, f.blk]
  | .switch _ cs d => d.blk :: cs.map (·.2.blk)
  | _ => []

def pcOf (hs : List A64Leaf.BlockHint) (b : Ir.Bid) : Option Nat :=
  hs.findSome? fun h => match h with
    | .atPc b' off => if b' == b then some off else none
    | .bypassed _ => none

def heads (blocks : Array Ir.Block) (hs : List A64Leaf.BlockHint) : List Ir.Bid :=
  (List.range blocks.size).flatMap fun i =>
    ((blocks[i]?.map fun b => targetsOf b.term).getD []).filter fun t =>
      match pcOf hs i, pcOf hs t with
      | some a, some b => b ≤ a
      | _, _ => true

def paths (blocks : Array Ir.Block) (hs : List A64Leaf.BlockHint) (cuts : List Ir.Bid) : Array Nat :=
  let placed := hs.filterMap fun h => match h with
    | .atPc b off => some (off, b)
    | .bypassed _ => none
  (placed.mergeSort fun p q => q.1 ≤ p.1).foldl (init := Array.replicate blocks.size 1) fun ways (_, b) =>
    match ((blocks[b]?.map fun b => targetsOf b.term).getD []) with
    | [] => ways
    | ts => ways.setIfInBounds b (min 1000000 ((ts.map fun t => if cuts.contains t then 1 else ways[t]?.getD 1).sum))

def pathLimit : Nat := 256

def loopHint (blocks : Array Ir.Block) (hint : A64Leaf.FnHint) : A64Leaf.FnHint :=
  let hd := 0 :: heads blocks hint.blocks
  let ways := paths blocks hint.blocks hd
  { hint with
    facts := true
    blocks := if hd.any (fun b => pathLimit < ways[b]?.getD 1) then hint.blocks
      else hint.blocks.filter fun h => match h with
        | .atPc b _ => hd.contains b
        | .bypassed _ => false }

def splits (M : Ir.Module) (f : Ir.FnId) : Bool :=
  let T := M.tab.types
  let part (t : Ir.Ty) : Bool := !isScalarTy T t
  match M.head? f with
  | none => false
  | some h =>
    h.params.any part || h.ret.toList.any part ||
      ((M.body? f).getD #[]).any fun b => b.insts.any fun i => i.ty.toList.any fun t => part t || i.op == .load && T.key t == .bool

end Leaf.Agg

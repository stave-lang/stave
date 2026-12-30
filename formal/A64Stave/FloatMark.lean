import A64Stave.Check

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64 (Width)
open A64Run (E Cnd Rhs Prog Callee Sig fbase)

def openAt (m i : Nat) : Bool := Nat.testBit m i
def openSet (m n : Nat) (b : Bool) : Nat := bif b then Nat.lor m (Nat.shiftLeft 1 n) else m

def closed (m : Nat) : E → Bool
  | .lit _ => true
  | .var _ i => !openAt m i
  | .bin _ a b => closed m a && closed m b
  | .shi _ a _ => closed m a
  | .not a => closed m a
  | .low a => closed m a
  | .sx a => closed m a
  | .mulh _ a b => closed m a && closed m b
  | .bit _ a => closed m a

def closedC (m : Nat) : Cnd → Bool
  | .tt => true
  | .ff => true
  | .cmp _ _ a b => closed m a && closed m b
  | .bit _ a _ => closed m a
  | .carry _ a b => closed m a && closed m b
  | .addOv _ a b => closed m a && closed m b
  | .subOv _ a b => closed m a && closed m b
  | .not c => closedC m c
  | .and a b => closedC m a && closedC m b
  | .or a b => closedC m a && closedC m b

def signE (o : A64Run.Bin) : E → Bool
  | .lit n => match o with
    | .xor => Nat.beq n 0x8000000000000000
    | .and => Nat.beq n 0x7fffffffffffffff
    | _ => false
  | _ => false

def markX (m : Nat) : E → Option Bool
  | .var .x i => some (openAt m i)
  | .bin o a b => bif signE o b then markX m a else bif closed m a && closed m b then some false else none
  | e => bif closed m e then some false else none

def markE (m : Nat) (w : Width) (e : E) : Option Bool :=
  match w with
  | .x => markX m e
  | .w => bif closed m e then some false else none

def markR (m : Nat) (w : Width) : Rhs → Option Bool
  | .val e => markE m w e
  | .sel c a b => bif closedC m c then
      match markE m w a, markE m w b with
      | some x, some y => some (x || y)
      | _, _ => none
    else none

def argsMark (m : Nat) (may : Nat → Bool) : Nat → List (Width × E) → Bool
  | _, [] => true
  | j, (w, e) :: as =>
    (match markE m w e with
      | some b => !b || may j
      | none => false) && argsMark m may (j + 1) as

def widthsE : List (Width × E) → List Width → Bool
  | [], [] => true
  | a :: as, w :: ws => Nat.beq (wid a.1) (wid w) && widthsE as ws
  | _, _ => false

def looseOf (g : Sig) : List Bool := (sigCls g).map fun q => match q with
  | .dbl => true
  | .bits => false

def isOpen : Cls → Bool
  | .dbl => true
  | .bits => false

def mayF : Width → Nat → Bool
  | .w, _ => true
  | .x, g => Nat.blt g 6 || Nat.ble 10 g

def markCall (cs : List Callee) (ls : List (List Bool)) (m : Nat) (tot : Bool) (w : Width) (g : Nat) (as : List (Width × E)) : Option Bool :=
  match cs[g]? with
  | some c =>
    bif (c.total == tot) && (Nat.beq (wid c.sig.ret) (wid w) && (widthsE as c.sig.args && argsMark m (fun i => (ls.getD g []).getD i false) 0 as)) then
      some (isOpen (resCls c.sig))
    else none
  | none => none

def zSet (f : Nat → Nat) (n k : Nat) : Nat → Nat := fun i => bif Nat.beq i n then k else f i
def zPut (wd : Bool) (f : Nat → Nat) (n k : Nat) : Nat → Nat := bif wd then zSet f n k else f
def zAt (l : List Nat) (i : Nat) : Nat := least (l.getD i 0) 3

def farE (f : Nat → Nat) : Width → E → Bool
  | .x, o => Nat.ble 3 (zG f o)
  | .w, _ => false

structure Area8 where
  on : Bool
  zs : List (List Nat)
  deriving Repr

def mark (cs : List Callee) (ls : List (List Bool)) (hs : List Nat) (wss : List (List Width)) (rw : Width) (rc : Cls) (wd : Area8) :
    Prog → Nat → (Nat → Nat) → Nat → Bool
  | .ret e, m, _, _ => match markE m rw e with
    | some b => !b || isOpen rc
    | none => false
  | .bind w r k, m, f, n => match markR m w r with
    | some b => mark cs ls hs wss rw rc wd k (openSet m n b) (zPut wd.on f n (zGR f r)) (n + 1)
    | none => false
  | .ite c a b, m, f, n => closedC m c && (mark cs ls hs wss rw rc wd a m f n && mark cs ls hs wss rw rc wd b m f n)
  | .jump h as, m, f, _ => match hs[h]?, wss[h]? with
    | some q, some ws => widthsE as ws && (argsMark m (openAt q) 0 as && (!wd.on || zsOk f as (wd.zs.getD h [])))
    | _, _ => false
  | .callT w g as k, m, f, n =>
    bif Nat.ble fbase g then
      argsMark m (fun _ => mayF w (g - fbase)) 0 as && mark cs ls hs wss rw rc wd k (openSet m n (opens w (g - fbase))) (zPut wd.on f n 0) (n + 1)
    else match markCall cs ls m true w g as with
      | some b => mark cs ls hs wss rw rc wd k (openSet m n b) (zPut wd.on f n 0) (n + 1)
      | none => false
  | .callP w g as k, m, f, n => match markCall cs ls m false w g as with
    | some b => mark cs ls hs wss rw rc wd k (openSet m n b) (zPut wd.on f n 0) (n + 1)
    | none => false
  | .load w o k, m, f, n => closed m o && (bif wd.on then farE f w o && mark cs ls hs wss rw rc wd k (openSet m n true) (zSet f n 0) (n + 1)
      else mark cs ls hs wss rw rc wd k m f (n + 1))
  | .store w _ o v k, m, f, n => closed m o && ((bif wd.on then farE f w o && (markE m w v).isSome else closed m v) && mark cs ls hs wss rw rc wd k m f n)
  | .loadN _ _ _, _, _, _ => false
  | .storeN _ _ _ _ _, _, _, _ => false

def bitsAt : Nat → List Bool → Nat
  | _, [] => 0
  | j, b :: bs => openSet (bitsAt (j + 1) bs) j b

def marksOk (cs : List Callee) (ls : List (List Bool)) (hs : List Nat) (all : List (List Width)) (rw : Width) (rc : Cls) (wd : Area8) :
    Nat → List Nat → List (List Width) → List Prog → Bool
  | _, [], [], [] => true
  | h, m :: ms, ws :: wss, p :: ps =>
    mark cs ls hs all rw rc wd p m (zAt (wd.zs.getD h [])) ws.length && marksOk cs ls hs all rw rc wd (h + 1) ms wss ps
  | _, _, _, _ => false

def markOk (u : A64Run.Fn) (ps : List Prog) (gs : Nat) (ls : List (List Bool)) (loose : List Bool) (hs : List Nat) (wd : Area8 := ⟨false, []⟩) : Bool :=
  Nat.beq gs u.callees.length && (Nat.ble u.callees.length fbase &&
    (Nat.beq (hs.headD 0) (bitsAt 0 loose) && ((wd.zs.headD []).isEmpty &&
      marksOk u.callees ls hs (u.heads.map (·.params)) u.sig.ret (resCls u.sig) wd 0 hs (u.heads.map (·.params)) ps)))

structure Marks where
  callees : List (List Bool)
  loose : List Bool
  heads : List Nat
  wide : Area8 := ⟨false, []⟩

def checkF (M : Ir.Module) (f : Ir.FnId) (u : A64Run.Fn) (ps : List Prog) (cert : Cert) (k : Marks) : Bool :=
  checkK true M f u ps cert && markOk u ps cert.gs.length k.callees k.loose k.heads k.wide

def goesOpen (m : Nat) (w : Width) (e : E) : Bool := (markE m w e).getD false

def flow (cs : List Callee) (wd : Bool) : Prog → Nat → Nat → List (Nat × Nat)
  | .ret _, _, _ => []
  | .bind w r k, m, n => flow cs wd k (openSet m n ((markR m w r).getD false)) (n + 1)
  | .ite _ a b, m, n => flow cs wd a m n ++ flow cs wd b m n
  | .jump h as, m, _ => [(h, bitsAt 0 (as.map fun a => goesOpen m a.1 a.2))]
  | .callT w g _ k, m, n =>
    let b := if fbase ≤ g then opens w (g - fbase) else ((cs[g]?).map fun c => isOpen (resCls c.sig)).getD false
    flow cs wd k (openSet m n b) (n + 1)
  | .callP _ g _ k, m, n => flow cs wd k (openSet m n (((cs[g]?).map fun c => isOpen (resCls c.sig)).getD false)) (n + 1)
  | .load _ _ k, m, n => flow cs wd k (openSet m n wd) (n + 1)
  | .store _ _ _ _ k, m, n => flow cs wd k m n
  | .loadN _ _ k, m, n => flow cs wd k m (n + 1)
  | .storeN _ _ _ _ k, m, n => flow cs wd k m n

def flowStep (u : A64Run.Fn) (ps : List Prog) (wd : Bool) (hs : List Nat) : List Nat :=
  let js := ((ps.zip hs).zip (u.heads.map (·.params.length))).flatMap fun ((p, m), n) => flow u.callees wd p m n
  hs.zipIdx.map fun (m, h) => if h = 0 then m else js.foldl (fun m j => if j.1 = h then Nat.lor m j.2 else m) m

def flowLoop (u : A64Run.Fn) (ps : List Prog) (wd : Bool) : Nat → List Nat → List Nat
  | 0, hs => hs
  | k + 1, hs => let q := flowStep u ps wd hs; if q = hs then hs else flowLoop u ps wd k q

def headsMark (u : A64Run.Fn) (ps : List Prog) (wd : Bool) (loose : List Bool) : List Nat :=
  flowLoop u ps wd ((u.heads.map (·.params.length)).sum + 1) (u.heads.zipIdx.map fun (_, h) => if h = 0 then bitsAt 0 loose else 0)

def zFlow : Prog → (Nat → Nat) → Nat → List (Nat × List Nat)
  | .ret _, _, _ => []
  | .bind _ r k, f, n => let z := zGR f r; zFlow k (zSet f n z) (n + 1)
  | .ite _ a b, f, n => zFlow a f n ++ zFlow b f n
  | .jump h as, f, _ => [(h, as.map fun a => zG f a.2)]
  | .callT _ _ _ k, f, n => zFlow k (zSet f n 0) (n + 1)
  | .callP _ _ _ k, f, n => zFlow k (zSet f n 0) (n + 1)
  | .load _ _ k, f, n => zFlow k (zSet f n 0) (n + 1)
  | .store _ _ _ _ k, f, n => zFlow k f n
  | .loadN _ _ k, f, n => zFlow k (zSet f n 0) (n + 1)
  | .storeN _ _ _ _ k, f, n => zFlow k f n

def zStep (ps : List Prog) (zs : List (List Nat)) (ns : List Nat) : List (List Nat) :=
  let js := ((ps.zip zs).zip ns).flatMap fun ((p, l), n) => zFlow p (zAt l) n
  zs.zipIdx.map fun (l, h) => if h = 0 then l else (js.filter (·.1 == h)).foldl (fun l j => (l.zip j.2).map fun p => min p.1 p.2) l

def zLoop (ps : List Prog) (ns : List Nat) : Nat → List (List Nat) → List (List Nat)
  | 0, zs => zs.map (·.map fun _ => 0)
  | k + 1, zs => let q := zStep ps zs ns; if q = zs then zs else zLoop ps ns k q

def zeroBits (u : A64Run.Fn) (ps : List Prog) : List (List Nat) :=
  let ns := u.heads.map (·.params.length)
  let zs := zLoop ps ns (3 * ns.sum + 2) (ns.zipIdx.map fun (n, h) => if h = 0 then [] else List.replicate n 3)
  zs.map fun l => if l.all (· == 0) then [] else l

def allFar (ps : List Prog) (zs : List (List Nat)) (ns : List Nat) : Bool :=
  ((ps.zip zs).zip ns).all fun ((p, l), n) => go p (zAt l) n
where
  go : Prog → (Nat → Nat) → Nat → Bool
    | .bind _ r k, f, n => let z := zGR f r; go k (zSet f n z) (n + 1)
    | .ite _ a b, f, n => go a f n && go b f n
    | .callT _ _ _ k, f, n => go k (zSet f n 0) (n + 1)
    | .callP _ _ _ k, f, n => go k (zSet f n 0) (n + 1)
    | .load w o k, f, n => farE f w o && go k (zSet f n 0) (n + 1)
    | .store w _ o _ k, f, n => farE f w o && go k f n
    | _, _, _ => true

def markWhy (cs : List Callee) (ls : List (List Bool)) (rw : Width) (rc : Cls) : Prog → Nat → Nat → Option String
  | .ret e, m, _ => if (markE m rw e).any fun b => !b || isOpen rc then none else some "the result"
  | .bind w r k, m, n => match markR m w r with
    | some b => markWhy cs ls rw rc k (openSet m n b) (n + 1)
    | none => some s!"v{n}"
  | .ite c a b, m, n => if closedC m c then (markWhy cs ls rw rc a m n) <|> (markWhy cs ls rw rc b m n) else some "a branch"
  | .callT w g as k, m, n =>
    let b := if fbase ≤ g then (if argsMark m (fun _ => mayF w (g - fbase)) 0 as then some (opens w (g - fbase)) else none) else markCall cs ls m true w g as
    match b with
    | some b => markWhy cs ls rw rc k (openSet m n b) (n + 1)
    | none => some s!"v{n}"
  | .callP w g as k, m, n => match markCall cs ls m false w g as with
    | some b => markWhy cs ls rw rc k (openSet m n b) (n + 1)
    | none => some s!"v{n}"
  | .load _ o k, m, n => if closed m o then markWhy cs ls rw rc k m (n + 1) else some s!"v{n}"
  | .store _ _ o v k, m, n => if closed m o && closed m v then markWhy cs ls rw rc k m n else some "a value written to the stack area"
  | .loadN _ _ _, _, _ => some "a byte or halfword of the stack area"
  | .storeN _ _ _ _ _, _, _ => some "a byte or halfword of the stack area"
  | .jump _ _, _, _ => none

def markText (u : A64Run.Fn) (ps : List Prog) (k : Marks) : String :=
  let w := ((ps.zip k.heads).zip (u.heads.map (·.params.length))).findSome? fun ((p, m), n) => markWhy u.callees k.callees u.sig.ret (resCls u.sig) p m n
  s!"the result depends on the bits of a NaN, which Stave leaves open{(w.map fun s => s!" ({s})").getD ""}"

def marksWith (u : A64Run.Fn) (ps : List Prog) (ls : List (List Bool)) (wd : Area8) : Option Marks :=
  let try_ (l : List Bool) : Option Marks :=
    let k := ⟨ls, l, headsMark u ps wd.on l, wd⟩
    if markOk u ps u.callees.length ls l k.heads wd then some k else none
  let all := looseOf u.sig
  match try_ all with
  | some k => some k
  | none => (try_ (all.map fun _ => false)).map fun k =>
    (List.range all.length).foldl (fun k i => if all.getD i false then (try_ (k.loose.set i true)).getD k else k) k

def marksOf (u : A64Run.Fn) (ps : List Prog) (ls : List (List Bool)) : Except String Marks :=
  let zs := zeroBits u ps
  let wide := u.size % 8 == 0 && u.size != 0 && allFar ps zs (u.heads.map (·.params.length))
  match marksWith u ps ls ⟨false, []⟩ with
  | some k => .ok k
  | none => match (if wide then marksWith u ps ls ⟨true, zs⟩ else none) with
    | some k => .ok k
    | none =>
      let none_ := (looseOf u.sig).map fun _ => false
      .error (markText u ps ⟨ls, none_, headsMark u ps false none_, ⟨false, []⟩⟩)

def usesF : Prog → Bool
  | .bind _ _ k => usesF k
  | .ite _ a b => usesF a || usesF b
  | .callT _ g _ k => Nat.ble fbase g || usesF k
  | .callP _ _ _ k => usesF k
  | .load _ _ k => usesF k
  | .store _ _ _ _ k => usesF k
  | _ => false

def hasDbl (g : Sig) : Bool := g.fret || (sigCls g).any isOpen

def needsF (u : A64Run.Fn) (ps : List Prog) : Bool := hasDbl u.sig || ps.any usesF || u.callees.any fun c => hasDbl c.sig

end A64Stave

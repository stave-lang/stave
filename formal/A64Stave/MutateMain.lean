import A64Stave.Corpus

set_option autoImplicit false

namespace A64Stave.Mutate

open Ir
open A64Run (Prog E Cnd Rhs Bin Cmp)

def mOp : Op → Option Op
  | .total .addWrap => some (.total .subWrap)
  | .total .subWrap => some (.total .addWrap)
  | .total .mulWrap => some (.total .addWrap)
  | .total .and => some (.total .or)
  | .total .or => some (.total .xor)
  | .total .xor => some (.total .or)
  | .total .shlWrap => some (.total .shrWrap)
  | .total .shrWrap => some (.total .shlWrap)
  | .total .eq => some (.total .ne)
  | .total .ne => some (.total .eq)
  | .total .lt => some (.total .le)
  | .total .le => some (.total .lt)
  | .total .gt => some (.total .ge)
  | .total .ge => some (.total .gt)
  | .arith .add => some (.arith .sub)
  | .arith .sub => some (.arith .add)
  | .arith .mul => some (.arith .div)
  | .arith .div => some (.arith .mul)
  | .arith .neg => some (.flt .abs)
  | .flt .abs => some (.arith .neg)
  | .cast .exact => some (.cast .round)
  | .cast .round => some (.cast .exact)
  | .cast .sat => some (.cast .wrap)
  | _ => none

def mOpnd : Opnd → List Opnd
  | .int z t => [.int (z + 1) t]
  | .float w n => [.float w (n + 1), .float w (n ^^^ 0x8000000000000000)]
  | .val (v + 1) => [.val v]
  | _ => []

def mArgs (as : List Opnd) : List (List Opnd) :=
  (List.range as.length).flatMap fun k => match as[k]? with
    | some a => (mOpnd a).map fun b => as.set k b
    | none => []

def mInst (i : Inst) : List (String × Inst) :=
  ((mOp i.op).toList.map fun o => ("op", { i with op := o })) ++
  ((mArgs i.args).map fun a => ("operand", { i with args := a })) ++
  (match i.args with
    | [a, b] => if a == b then [] else [("swap", { i with args := [b, a] })]
    | [c, a, b] => if a == b then [] else [("swap", { i with args := [c, b, a] })]
    | _ => [])

def mTarget (t : Target) : List Target := (mArgs t.args).map fun a => { t with args := a }

def mTerm : Term → List (String × Term)
  | .br t => (mTarget t).map fun t => ("edge", .br t)
  | .cbr c t u => ("branch", .cbr c u t) :: ((mTarget t).map fun t => ("edge", .cbr c t u)) ++ ((mTarget u).map fun u => ("edge", .cbr c t u))
  | .ret (some o) => (mOpnd o).map fun o => ("ret", .ret (some o))
  | _ => []

def mBlock (b : Block) : List (String × Block) :=
  ((List.range b.insts.size).flatMap fun k => match b.insts[k]? with
    | some i => ((mInst i).map fun (n, j) => (n, { b with insts := b.insts.set! k j })) ++
      [("drop", { b with insts := (b.insts.toList.eraseIdx k).toArray })]
    | none => []) ++
  (mTerm b.term).map fun (n, t) => (n, { b with term := t })

def mModule (M : Module) (f : FnId) : List (String × Nat × Block × Module) :=
  match M.fn? f with
  | some x => match x.body with
    | some bs => (List.range bs.size).flatMap fun k => match bs[k]? with
      | some b => (mBlock b).map fun (n, b) => (n, k, b, { M with fns := M.fns.set! f (some { x with body := some (bs.set! k b) }) })
      | none => []
    | none => []
  | none => []

def eBin : Bin → Bin
  | .add => .sub | .sub => .add | .mul => .add | .and => .or | .or => .xor | .xor => .or
  | .udiv => .sdiv | .sdiv => .udiv | .shl => .shr | .shr => .sar | .sar => .shr | .ror => .shr

def eCmp : Cmp → Cmp
  | .eq => .ne | .ne => .eq | .ult => .ule | .ule => .ult | .slt => .ult | .sle => .slt

def eShi : A64.ShiftKind → A64.ShiftKind
  | .lsl => .lsr | .lsr => .asr | .asr => .lsr | .ror => .lsr

def flip : A64.Width → A64.Width
  | .w => .x | .x => .w

def mE : E → List (String × E)
  | .lit n => [("literal", .lit (n + 1)), ("literal", .lit (n ^^^ 0x80000000))]
  | .var k i => ("width", .var (flip k) i) :: (if i == 0 then [] else [("variable", .var k (i - 1))])
  | .bin o a b => ("operator", .bin (eBin o) a b) :: ("swap", .bin o b a) :: ((mE a).map fun (n, a) => (n, .bin o a b)) ++ (mE b).map fun (n, b) => (n, .bin o a b)
  | .shi o a k => ("operator", .shi (eShi o) a k) :: ("amount", .shi o a (k + 1)) :: (mE a).map fun (n, a) => (n, .shi o a k)
  | .not a => ("operator", a) :: (mE a).map fun (n, a) => (n, .not a)
  | .low a => ("operator", a) :: (mE a).map fun (n, a) => (n, .low a)
  | .sx a => ("operator", .low a) :: (mE a).map fun (n, a) => (n, .sx a)
  | .mulh s a b => ("sign", .mulh (!s) a b) :: ((mE a).map fun (n, a) => (n, .mulh s a b)) ++ (mE b).map fun (n, b) => (n, .mulh s a b)
  | .bit op a => (mE a).map fun (n, a) => (n, .bit op a)

def mC : Cnd → List (String × Cnd)
  | .tt => [("condition", .ff)]
  | .ff => [("condition", .tt)]
  | .cmp o w a b => ("condition", .cmp (eCmp o) w a b) :: ("swap", .cmp o w b a) :: ("width", .cmp o (flip w) a b) ::
      ((mE a).map fun (n, a) => (n, .cmp o w a b)) ++ (mE b).map fun (n, b) => (n, .cmp o w a b)
  | .bit w a k => ("amount", .bit w a (k + 1)) :: (mE a).map fun (n, a) => (n, .bit w a k)
  | .carry w a b => ("condition", .addOv w a b) :: ((mE a).map fun (n, a) => (n, .carry w a b)) ++ (mE b).map fun (n, b) => (n, .carry w a b)
  | .addOv w a b => ("condition", .carry w a b) :: ((mE a).map fun (n, a) => (n, .addOv w a b)) ++ (mE b).map fun (n, b) => (n, .addOv w a b)
  | .subOv w a b => ("condition", .addOv w a b) :: ("swap", .subOv w b a) :: ((mE a).map fun (n, a) => (n, .subOv w a b)) ++ (mE b).map fun (n, b) => (n, .subOv w a b)
  | .not c => ("condition", c) :: (mC c).map fun (n, c) => (n, .not c)
  | .and a b => ("condition", .or a b) :: ((mC a).map fun (n, a) => (n, .and a b)) ++ (mC b).map fun (n, b) => (n, .and a b)
  | .or a b => ("condition", .and a b) :: ((mC a).map fun (n, a) => (n, .or a b)) ++ (mC b).map fun (n, b) => (n, .or a b)

def mR : Rhs → List (String × Rhs)
  | .val e => (mE e).map fun (n, e) => (n, .val e)
  | .sel c a b => ("swap", .sel c b a) :: ((mC c).map fun (n, c) => (n, .sel c a b)) ++ ((mE a).map fun (n, a) => (n, .sel c a b)) ++
      (mE b).map fun (n, b) => (n, .sel c a b)

def mAs (as : List (A64.Width × E)) : List (String × List (A64.Width × E)) :=
  (List.range as.length).flatMap fun k => match as[k]? with
    | some (w, a) => ("width", as.set k (flip w, a)) :: (mE a).map fun (n, a) => (n, as.set k (w, a))
    | none => []

def off4 : E → E
  | .lit n => .lit (n + 4)
  | e => .bin .add e (.lit 4)

def hop (w : A64.Width) (s : Nat) (o v : E) : Prog → List (String × Prog)
  | .store w' s' o' v' k => [("order", .store w' s' o' v' (.store w s o v k))]
  | .load w' o' k => [("order", .load w' o' (.store w s o v k))]
  | _ => []

def mP : Prog → List (String × Prog)
  | .ret e => (mE e).map fun (n, e) => (n, .ret e)
  | .bind w r k => ("drop", k) :: ("width", .bind (flip w) r k) :: ((mR r).map fun (n, r) => (n, .bind w r k)) ++ (mP k).map fun (n, k) => (n, .bind w r k)
  | .ite c a b => ("branches", .ite c b a) :: ((mC c).map fun (n, c) => (n, .ite c a b)) ++ ((mP a).map fun (n, a) => (n, .ite c a b)) ++
      (mP b).map fun (n, b) => (n, .ite c a b)
  | .jump h as => ("target", .jump (h + 1) as) :: ("target", .jump (h - 1) as) :: (mAs as).map fun (n, as) => (n, .jump h as)
  | .callT w g as k => ("target", .callT w (g + 1) as k) :: ("operator", .callP w g as k) :: ((mAs as).map fun (n, as) => (n, .callT w g as k)) ++ (mP k).map fun (n, k) => (n, .callT w g as k)
  | .callP w g as k => ("target", .callP w (g + 1) as k) :: ("operator", .callT w g as k) :: ((mAs as).map fun (n, as) => (n, .callP w g as k)) ++ (mP k).map fun (n, k) => (n, .callP w g as k)
  | .load w o k => ("width", .load (flip w) o k) :: ("offset", .load w (.bin .add o (.lit 4)) k) :: ("offset", .load w (off4 o) k) ::
      ((mE o).map fun (n, o) => (n, .load w o k)) ++ (mP k).map fun (n, k) => (n, .load w o k)
  | .store w s o v k => ("drop", k) :: ("width", .store (flip w) s o v k) :: ("size", .store w (s + 16) o v k) :: ("offset", .store w s (off4 o) v k) ::
      (hop w s o v k) ++ ((mE o).map fun (n, o) => (n, .store w s o v k)) ++ ((mE v).map fun (n, v) => (n, .store w s o v k)) ++
      (mP k).map fun (n, k) => (n, .store w s o v k)
  | .loadN h o k => ("width", .loadN (!h) o k) :: ("offset", .loadN h (off4 o) k) ::
      ((mE o).map fun (n, o) => (n, .loadN h o k)) ++ (mP k).map fun (n, k) => (n, .loadN h o k)
  | .storeN h s o v k => ("drop", k) :: ("width", .storeN (!h) s o v k) :: ("size", .storeN h (s + 16) o v k) :: ("offset", .storeN h s (off4 o) v k) ::
      ((mE o).map fun (n, o) => (n, .storeN h s o v k)) ++ ((mE v).map fun (n, v) => (n, .storeN h s o v k)) ++
      (mP k).map fun (n, k) => (n, .storeN h s o v k)

def mProgs (ps : List Prog) : List (String × Nat × Prog × List Prog) :=
  (List.range ps.length).flatMap fun h => match ps[h]? with
    | some p => (mP p).filterMap fun (n, q) => if q == p then none else some (n, h, q, ps.set h q)
    | none => []

end A64Stave.Mutate

open Ir (Block)
open A64Stave A64Stave.Corpus A64Stave.Mutate

def whyKind (w : Why) : String := (((repr w.root).pretty.splitOn " ").headD "").replace "A64Stave.Why." ""

def bump (l : List (String × Nat)) (k : String) : List (String × Nat) :=
  if l.any (·.1 == k) then l.map fun p => if p.1 == k then (p.1, p.2 + 1) else p else l ++ [(k, 1)]

def diffOf (a b : Block) : String :=
  match (a.insts.toList.zip b.insts.toList).find? (fun p => p.1 != p.2) with
  | some (x, y) => s!"{(repr x.res).pretty} {(repr x.op).pretty} {(repr x.args).pretty 1000} -> {(repr y.op).pretty} {(repr y.args).pretty 1000}"
  | none => "term"

structure Tally where
  all : Nat := 0
  ok : Nat := 0
  kinds : List (String × Nat) := []
  whys : List (String × Nat) := []

def Tally.add (t : Tally) (k : String) : Except Why Unit → Tally
  | .ok _ => { t with all := t.all + 1, ok := t.ok + 1, kinds := bump t.kinds k }
  | .error w => { t with all := t.all + 1, whys := bump t.whys (whyKind w) }

def Tally.show (t : Tally) (n : String) : String :=
  s!"{n}: {t.all} changed, {t.ok} accepted {t.kinds}, refused {t.whys}"

def main (a : List String) : IO UInt32 := do
  match a with
  | step :: pre :: irFile :: reqs =>
    let ls ← reqs.mapM fun (r : String) => return (← IO.FS.lines (System.FilePath.mk r)).toList
    let .ok [(_, M)] := Ir.Read.numbered [← IO.FS.readBinFile irFile] | IO.eprintln "the IR text was not read"; return 2
    let mut ir : Tally := {}
    let mut model : Tally := {}
    let mut fns := 0
    let mut skipped := 0
    for (n, r) in liftAll ls.flatten do
      let .ok i := r | continue
      let u := i.d.lifted.u
      let here := match step with
        | "frame" => u.size != 0
        | "call" => !i.callees.isEmpty
        | _ => kind i.d.lifted.bodies == step
      if !here then continue
      let ps := i.d.lifted.bodies
      let some f := idOf M (pre ++ irName n) | continue
      let gs := i.callees.filterMap fun c => idOf M (pre ++ irName c)
      if isF [] i then
        if !i.callees.isEmpty then
          skipped := skipped + 1
          continue
        let .ok (c, k) := findF M f u ps gs [] | continue
        fns := fns + 1
        let test (M : Ir.Module) (ps : List A64Run.Prog) : Except Why Unit := do
          let _ ← runK true M f u ps c
          if markOk u ps gs.length k.callees k.loose k.heads k.wide then .ok () else .error (.nan "")
        for (t, bi, b, M') in mModule M f do
          let r := test M' ps
          ir := ir.add t r
          if let .ok _ := r then
            if let some a := M.block? f bi then IO.println s!"  ir {n} b{bi} {t}: {diffOf a b}"
        for (t, h, q, ps') in mProgs ps do
          let r := test M ps'
          model := model.add t r
          if let .ok _ := r then IO.println s!"  model {n} head {h} {t}: {(repr (ps[h]?)).pretty 100000} -> {(repr q).pretty 100000}"
        continue
      let .ok c := Cert.find false M f u ps gs | continue
      let .ok _ := run M f u ps c | continue
      fns := fns + 1
      for (k, bi, b, M') in mModule M f do
        let r := run M' f u ps c
        ir := ir.add k r
        if let .ok _ := r then
          if let some a := M.block? f bi then IO.println s!"  ir {n} b{bi} {k}: {diffOf a b}"
      for (k, h, q, ps') in mProgs ps do
        let r := run M f u ps' c
        model := model.add k r
        if let .ok _ := r then IO.println s!"  model {n} head {h} {k}: {(repr (ps[h]?)).pretty 100000} -> {(repr q).pretty 100000}"
    IO.println s!"{step}: {fns} functions, {skipped} with floats and a callee not tried"
    IO.println (ir.show "ir")
    IO.println (model.show "model")
    return 0
  | _ => IO.eprintln "usage: a64mutate straight|branch|loop|call|frame PREFIX IRTEXT REQUEST.."; return 2

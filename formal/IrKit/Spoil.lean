import IrKit.Search
set_option autoImplicit false

namespace Ir.Spoil

structure Mut where
  kind : String
  place : String
  bs : Array Block

def setI (bs : Array Block) (k p : Nat) (g : Inst → Inst) : Array Block := bs.modify k fun b => { b with insts := b.insts.modify p g }

def altOp : Op → List Op
  | .arith .add => [.arith .sub, .total .addWrap] | .arith .sub => [.arith .add, .total .subWrap, .total .subSat]
  | .arith .mul => [.arith .add, .total .mulWrap] | .arith .div => [.arith .rem] | .arith .rem => [.arith .div]
  | .arith .shl => [.arith .shr, .total .shlWrap] | .arith .shr => [.arith .shl, .total .shrWrap] | .arith .neg => []
  | .total .addWrap => [.total .subWrap, .arith .add] | .total .subWrap => [.total .addWrap, .arith .sub]
  | .total .mulWrap => [.arith .mul, .total .addWrap]
  | .total .subSat => [.total .subWrap, .arith .sub] | .total .addSat => [.total .addWrap]
  | .total .lt => [.total .le, .total .gt] | .total .le => [.total .lt, .total .ge] | .total .gt => [.total .ge] | .total .ge => [.total .gt]
  | .total .eq => [.total .ne] | .total .ne => [.total .eq]
  | .total .and => [.total .or, .total .xor] | .total .or => [.total .xor, .total .and] | .total .xor => [.total .or]
  | .total .shlWrap => [.total .shrWrap, .arith .shl] | .total .shrWrap => [.total .shlWrap, .arith .shr]
  | .cast .wrap => [.cast .sat, .cast .exact] | .cast .sat => [.cast .wrap] | .cast .exact => [.cast .sat]
  | .sliceLen => [.slicePtr] | .slicePtr => [.sliceLen]
  | .addrField i => [.addrField (i + 1)] | .enumGet v f => [.enumGet (v + 1) f] | .enumMake v => [.enumMake (v + 1)]
  | .addrEnumField v f => [.addrEnumField (v + 1) f]
  | .copyBytes => [.fillBytes] | .call f => [.call (f + 1), .call (f - 1)]
  | .panic .bounds => [.panic .overflow] | .panic _ => [.panic .bounds]
  | .sys .atomicAddU32 => [.sys .atomicXchgU32] | .sys .syscall3 => [.sys .syscall2]
  | .staticAddr i => [.staticAddr (i + 1)] | .fnMake f => [.fnMake (f + 1)]
  | .load => [.threadBlock] | .select => []
  | _ => []

def bump : Opnd → Opnd
  | .int z t => .int (z + 1) t | .str s => .str (s + 1) | .fn f => .fn (f + 1) | .float w b => .float w (b + 1) | o => o

def altTy (T : Types) (t : Ty) : List Ty :=
  (List.range T.keys.size).filter (fun u => u != t && match T.key t, T.key u with
    | .int s w, .int s' w' => (s != s' && w == w') || (s == s' && w != w' && w != .size && w' != .size)
    | .ptr _ a, .ptr _ b => (match T.key a, T.key b with | .int s w, .int s' w' => s == s' && w != w' | _, _ => false)
    | _, _ => false) |>.take 3

def defsOf (bs : Array Block) : List (Vid × Ty) := bs.toList.flatMap Block.defs

def muts (T : Types) (bs : Array Block) : List Mut := Id.run do
  let mut out : List Mut := []
  let ds := defsOf bs
  for (b, k) in bs.toList.zipIdx do
    let mut before : List (Vid × Ty) := (if k = 0 then [] else ((bs[0]?).map Block.defs).getD []) ++ b.params
    for (i, p) in b.insts.toList.zipIdx do
      let at_ := s!"{k}.{p}"
      let add := fun (o : List Mut) kind g => ⟨kind, at_, setI bs k p g⟩ :: o
      if i.op != .slot then
        out := ⟨"drop inst " ++ (if i.res.isNone then "noresult" else "result"), at_, bs.modify k fun b => { b with insts := b.insts.eraseIdx! p }⟩ :: out
      if i.res.isNone then
        out := ⟨"double", at_, bs.modify k fun b => { b with insts := b.insts.insertIdx! p i }⟩ :: out
      if p + 1 < b.insts.size && i.op != .slot then
        let j := (b.insts[p+1]?).getD i
        let dep := match i.res with | some r => (j.args.flatMap Opnd.uses).contains r | none => false
        if !dep then out := ⟨"swap next", at_, bs.modify k fun b => { b with insts := (b.insts.set! p j).set! (p+1) i }⟩ :: out
      for o in altOp i.op do out := add out "op" fun i => { i with op := o }
      if i.args.length ≥ 2 then out := add out "swap args" fun i => { i with args := i.args.reverse }
      if i.site.isSome then
        out := add out "site" fun i => { i with site := i.site.map (· + 1) }
      match i.ty with
      | some t => for u in altTy T t do out := add out "type" fun i => { i with ty := some u }
      | none => pure ()
      for (a, n) in i.args.zipIdx do
        let ta := (i.tys.getD n none)
        match a with
        | .val v =>
          let c := (before.filter fun d => d.1 != v && some d.2 == ta).take 3
          for d in c do out := add out "operand" fun i => { i with args := i.args.set n (.val d.1) }
          match ta with
          | some t => for u in altTy T t do out := add out "operand type" fun i => { i with tys := i.tys.set n (some u) }
          | none => pure ()
        | o => if bump o != o then out := add out "constant" fun i => { i with args := i.args.set n (bump o) }
      match i.res, i.ty with | some r, some t => before := before ++ [(r, t)] | _, _ => pure ()
    let at_ := s!"{k}.end"
    let addT := fun (o : List Mut) kind (t : Term) => ⟨kind, at_, bs.modify k fun b => { b with term := t }⟩ :: o
    let bumpT := fun (t : Target) (n : Nat) => { t with args := t.args.modify n fun a => match a with
        | .val v => match (before ++ ds.filter (fun d => d.1 = v)).find? (fun d => d.1 != v && (ds.lookup v) == some d.2) with | some d => .val d.1 | none => .val v
        | a => bump a }
    match b.term with
    | .cbr c t f =>
      out := addT out "arms" (.cbr c f t); out := addT out "one arm" (.br t); out := addT out "other arm" (.br f)
      match c with
      | .val v => for d in (before.filter fun d => d.1 != v && some d.2 == ds.lookup v).take 2 do out := addT out "condition" (.cbr (.val d.1) t f)
      | _ => pure ()
      for n in [0:t.args.length] do out := addT out "block arg" (.cbr c (bumpT t n) f)
      for n in [0:f.args.length] do out := addT out "block arg" (.cbr c t (bumpT f n))
    | .br t =>
      out := addT out "target" (.br { t with blk := t.blk - 1 })
      out := addT out "target" (.br { t with blk := t.blk + 1 })
      for n in [0:t.args.length] do out := addT out "block arg" (.br (bumpT t n))
    | .switch c cs d =>
      for n in [0:cs.length] do
        out := addT out "case value" (.switch c (cs.modify n fun x => (x.1 + 1, x.2)) d)
        out := addT out "case gone" (.switch c (cs.eraseIdx n) d)
    | .ret (some a) =>
      out := addT out "dead" .unreachable
      match a with
      | .val v => for d in (before.filter fun d => d.1 != v && some d.2 == ds.lookup v).take 3 do out := addT out "result" (.ret (some (.val d.1)))
      | o => if bump o != o then out := addT out "result" (.ret (some (bump o)))
    | .ret none => out := addT out "dead" .unreachable
    | .unreachable => out := addT out "alive" (.ret none)
  return out.filter fun m => m.bs != bs

def withBody (M : Module) (f : FnId) (b : Array Block) : Module :=
  { M with fns := M.fns.modify f fun x => x.map fun x => { x with body := some b } }

end Ir.Spoil

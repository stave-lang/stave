import WasmLeaf.CallLoops

set_option autoImplicit false

namespace WasmLeaf.Path

open Wasm (ValTy Instr)
open Ir (FnId)

abbrev Spots := List (Nat × Ir.TrapKind × Option Nat)

inductive Why
  | fuel | loop | match_ (blk pos pc : Nat) (args : List SV) (stack : List SV) | code (blk pos : Nat)
deriving Repr

def Why.say (M : Ir.Module) (f : FnId) (body : Wasm.Body) : Why → String
  | .fuel => "too long"
  | .loop => "a loop"
  | .match_ b p pc as st => s!"no match of {op b p} with {repr (body.code.getD pc .nop)} | {b} {p} {pc} {repr as} | {repr st}"
  | .code b p => s!"not modeled: {op b p} | {b} {p}"
where
  op (b p : Nat) : String := match M.block? f b with
    | some k => match k.insts[p]? with
      | some i => toString (repr i.op)
      | none => match k.term with | .ret _ => "ret" | .br _ => "br" | .cbr .. => "cbr" | .switch .. => "switch" | .unreachable => "unreachable"
    | none => "no block"

def wanted : Eff → List SV
  | .call _ _ as => flat as
  | .store _ _ v => v.2
  | _ => []

def gather (C : Ctx) : Nat → List Nat → Know → Pt → Spot → Spots × Nat → Except Why (Spots × Nat)
  | 0, _, _, _, _, _ => .error .fuel
  | n + 1, seen, k, p, w, out =>
    if out.2 = 0 || !slender (w.locals ++ w.stack) (p.env.map (·.2.2)) then .error .fuel else
    let out := (out.1, out.2 - 1)
    match bulk C k w with
    | some y => gather C n seen y.1 p y.2 out
    | none => match inext C.P C.M C.f C.cuts k p with
    | .wrong => .ok out
    | .stop => match build C p with
      | none => match held C p with
        | none => match bigStep C p with
          | some p' => gather C n seen k p' w out
          | none => match bigLoad C k p with
          | some y => gather C n seen y.1 y.2 w out
          | none => if pending C p then match overV C k p w with
            | some y => gather C n seen y.1 y.2.1 y.2.2 out
            | none => match wnext C.body k w with
              | .to w' => gather C n seen k p w' out
              | .put w' i op v => gather C n seen (k.put i op v) p w' out
              | .ask t => (gather C n seen (k.learn t true) p w out).bind fun out => gather C n seen (k.learn t false) p w out
              | .stop => .error (.match_ p.blk p.pos w.pc [] w.stack)
          else .error (.code p.blk p.pos)
        | some x => match overM C k w x with
          | some y => gather C n seen y.1 y.2.1 y.2.2 out
          | none => match wnext C.body k w with
            | .to w' => gather C n seen k p w' out
            | .put w' i op v => gather C n seen (k.put i op v) p w' out
            | .ask t => (gather C n seen (k.learn t true) p w out).bind fun out => gather C n seen (k.learn t false) p w out
            | .stop => .error (.match_ p.blk p.pos w.pc (flat x.parts) w.stack)
      | some x => match overC C k w x with
        | some y => gather C n seen y.1 x.2.2.2 y.2 out
        | none => match wnext C.body k w with
          | .to w' => gather C n seen k p w' out
          | .put w' i op v => gather C n seen (k.put i op v) p w' out
          | .ask t => (gather C n seen (k.learn t true) p w out).bind fun out => gather C n seen (k.learn t false) p w out
          | .stop => .error (.match_ p.blk p.pos w.pc (flat x.2.2.1) w.stack)
    | .to k' p' =>
      if p'.pos ≠ 0 then gather C n seen k' p' w out
      else if 6 ≤ seen.count p'.blk then .error .loop
      else gather C n (p'.blk :: seen) k' p' w out
    | .ask t => (gather C n seen (k.learn t true) p w out).bind fun out => gather C n seen (k.learn t false) p w out
    | .eff e =>
      let known := match e, C.body.code[w.pc]? with
        | .trap q st, some (.call h) => if C.P.handler = some h then some (w.pc, q, st) else none
        | _, _ => none
      match known with
      | some x => .ok (if x ∈ out.1 then out else (x :: out.1, out.2))
      | none => if fin C k w e || meet C k w e || finA C k w e then .ok out else match (over C k p w e).or (overB C k p w e) with
        | some x => gather C n seen x.1 x.2.1 x.2.2 out
        | none => match wnext C.body k w with
          | .to w' => gather C n seen k p w' out
          | .put w' i op v => gather C n seen (k.put i op v) p w' out
          | .ask t => (gather C n seen (k.learn t true) p w out).bind fun out => gather C n seen (k.learn t false) p w out
          | .stop => .error (.match_ p.blk p.pos w.pc (wanted e) w.stack)

def sitesIn (P : Prog) (M : Ir.Module) (fuel : Nat) (f : FnId) : Except String Spots :=
  match M.head? f, M.block? f 0, P.fn f with
  | some h, some b, some wf => match P.mod.body? wf, P.mod.sig? wf, paramsS M.tab.types (1 + (preOf M.tab.types h.ret).length) h.params with
    | some body, some t, some as =>
        let r := headsOf P M fuel f
        let C : Ctx := ⟨P, M, f, wf, t.results.length, body, r.1, r.2⟩
        match begin' C b (preOf M.tab.types h.ret) as with
        | none => .error "frame"
        | some s =>
          let all := s :: r.2.map fun h => (h.know, h.pt, h.spot)
          let o : Except Why (Spots × Nat) := all.foldl (fun (o : Except Why (Spots × Nat)) x => o.bind (gather C fuel [] x.1 x.2.1 x.2.2)) (.ok ([], budget))
          match o with
          | .ok l => .ok l.1
          | .error e => .error (e.say M f body)
    | _, _, none => .error "a parameter by memory"
    | _, _, _ => .error "no body"
  | _, _, _ => .error "no function"

end WasmLeaf.Path

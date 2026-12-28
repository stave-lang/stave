import IrCalls.Plan
import IrCalls.Rules
set_option autoImplicit false

namespace Ir.Calls

open Seek (Memo)

def opts : Seek.Options := { expand := true, steps := 2000000, rounds := 200000 }

def kit : Kit := { rules := [addrRule, foldRule, castRule] }

structure Setup where
  seek : Seek.Setup
  plan : Plan

inductive Next
  | one (wrap : Script → Script) (x : Cfg) (i o : Bool)
  | both (wrap : Script → Script → Script) (x y : Cfg)
  | case (wrap : Script → Script → Script) (x y : Cfg)
  | done (s : Script)
  | land (wrap : Nat → Script) (x : Cfg)
  | stuck

def slotAt (h : Half) : Bool := match h.code with | some (.inl a) => a.op == .slot | _ => false

def pairOf (J : Judge) (x : Cfg) : Option Cfg := (oneTop J x).bind (oneOut J)

def picksOf (T : Types) (c : Copy) (b : Block) : List Nat := (List.range (slotLays T b).length).map (c.base + ·)

def enters (s : Setup) (x : Cfg) (a : Inst) (o : Bool) (c : Copy) : Next :=
  match (a.op.callee.bind (s.seek.J.home[·]?)).bind (·.body[0]?) with
  | some b =>
    let ps := picksOf s.seek.J.A.tab.types c b
    match oneEnter s.seek.J x ps with
    | some y => .one (.enter ps) y true o
    | none => .stuck
  | none => .stuck

def straight (J : Judge) (x : Cfg) : Next :=
  match pairOf J x with
  | some y => .one (fun s => .top (.out s)) y true true
  | none => .stuck

def level (s : Setup) (x : Cfg) (a : Inst) : Next :=
  let J := s.seek.J
  if a.op.calls then match twoCall J x with
    | some y => .land .call y
    | none => .stuck
  else match twoBoth J x with
    | some y => .one .both y true true
    | none => straight J x

def back (J : Judge) (x : Cfg) (o : Bool) : Next :=
  match oneLeave J x with
  | some y => .one .leave y true o
  | none => .stuck

def ending (s : Setup) (x : Cfg) (e : Term) (o : Bool) : Next :=
  let J := s.seek.J
  match e with
  | .ret _ => match x.out.code with
    | some (.inr (.br _)) => match (oneLeave J x).bind (oneOut J) with
      | some y => .one (fun s => .leave (.out s)) y true true
      | none => .stuck
    | _ => back J x o
  | .br _ => straight J x
  | .cbr _ _ _ => match splitTop J x with
    | some [y, z] => match pairOf J y, pairOf J z with
      | some y, some z => .both (fun s t => .forkTop (.top (.out s)) (.top (.out t))) y z
      | _, _ => .stuck
    | _ => straight J x
  | .switch _ _ _ => match pairOf J x with
    | some y => .one (fun s => .top (.out s)) y true true
    | none => match Seek.caseIn x.top J.A.tab x.tab with
      | some (j, z) => .case (.case j z) { x with tab := x.tab.test j z true } { x with tab := x.tab.test j z false }
      | none => .stuck
  | .unreachable => .done .dead

def next (s : Setup) (x : Cfg) (i o : Bool) : Next :=
  let J := s.seek.J
  if i && o && Seek.stops s.seek.shB x.out then .land .cut x else
  if slotAt x.out then match oneOut J x with | some y => .one .out y i true | none => .stuck else
  match x.top.code, x.out.code with
  | some (.inl a), c =>
    if a.op = .slot then match oneTop J x with | some y => .one .top y true o | none => .stuck else
    match s.plan.opened x.top x.low, c with
    | some c, _ => enters s x a o c
    | none, some (.inl _) => level s x a
    | none, _ => .stuck
  | some (.inr .unreachable), _ => .done .dead
  | some (.inr e), some (.inr _) => if ends J x then .done .ret else ending s x e o
  | some (.inr (.ret _)), some (.inl _) => back J x o
  | _, _ => .stuck

def trail (s : Setup) : Nat → Memo → Cfg → Bool → Bool → Except Why (Memo × Script)
  | 0, _, _, _, _ => .error .limit
  | n + 1, m, x, i, o =>
    if m.used ≥ s.seek.opts.steps then .error .limit else
    let m := { m with used := m.used + 1 }
    match next s x i o with
    | .one wrap y i o => (trail s n m y i o).map fun r => (r.1, wrap r.2)
    | .both wrap y z => do
      let r ← trail s n m y true true
      let q ← trail s n r.1 z true true
      return (q.1, wrap r.2 q.2)
    | .case wrap y z => do
      let r ← trail s n m y i o
      let q ← trail s n r.1 z i o
      return (q.1, wrap r.2 q.2)
    | .done t => .ok (m, t)
    | .land wrap y => let r := Seek.land s.seek m y; .ok (r.1, wrap r.2)
    | .stuck => .error (Seek.apart x "no step fits")

def settleAll (s : Setup) : Nat → Memo → Except Why Memo
  | 0, _ => .error .limit
  | n + 1, m => match m.todo with
    | [] => .ok m
    | k :: rest => match m.places[k]? with
      | some (d, none) => match d.open_ s.seek.J.home s.seek.homeB with
        | some x => do
          let r ← trail s s.seek.opts.steps { m with todo := rest } x false false
          let places := match r.1.places[k]? with
            | some (d', _) => if r.1.todo.contains k then r.1.places else r.1.places.set! k (d', some r.2)
            | none => r.1.places
          settleAll s n { r.1 with places := places }
        | none => .error (.search 0 "a place has no body")
      | _ => settleAll s n { m with todo := rest }

def follow : Search := fun A B f =>
  match A.body? f, B.body? f with
  | some x, some y => match x[0]?, y[0]? with
    | some x0, some y0 =>
      let slots := (slotLays B.tab.types y0).length
      let p := plan A f y slots
      let hs := p.1.homes
      let sooner (w : Why) : Why := p.1.lost.elim w fun (b, m) => .search b s!"no step fits: {m}"
      if !hs.all (A.opens f) then .error (sooner (.search 0 "an expanded function needs CPU features that the caller does not have")) else
      if p.2 != slots then .error (sooner (.search 0 s!"{slots} slots in the output, {p.2} in the calls that were found expanded")) else
      let homeA := bodiesOf A (f :: hs)
      let homeB := bodiesOf B [f]
      let J : Judge := ⟨A, B, kit.rules, kit.forms, kit.sures, kit.depth, homeA, kit.pairs⟩
      let s : Setup := ⟨⟨J, homeB, Seek.shapes homeA, Seek.shapes homeB, opts⟩, p.1⟩
      let pick := List.range (slotLays A.tab.types x0).length
      match homeA[f]?, homeB[f]? with
      | some hx, some hy =>
        let r := Seek.land s.seek {} (entryCfg A.tab f f hx hy x0 y0 pick)
        (settleAll s opts.rounds r.1).bind fun m =>
          match m.places.toList.mapM fun p => p.2.map (p.1, ·) with
          | some l => .ok ⟨hs, pick, l.toArray⟩
          | none => .error (.search 0 "a place has no script")
      | _, _ => .error (.search 0 "no body")
    | _, _ => .error (.search 0 "no entry block")
  | _, _ => .error (.search 0 "no body")

def freely : Seek.Options := { expand := true, homes := fun A _ f => A.below f }

def search : Search := fun A B f =>
  match follow A B f with
  | .ok c => .ok c
  | .error w => match Ir.seek kit freely A B f f with
    | .ok c => .ok c
    | .error _ => .error w

end Ir.Calls

import IrWf.Tool
import IrScalar.Kit
open Ir Ir.Face Ir.Tool

namespace Ir.Scalar.Program

def tool : Tool where
  name := "irscalar"
  stage := stage
  before := [.opt]
  after := [.opt]
  files := ("inline", "clean")
  check := fun a => match a.num "--style" with
    | some k => checkWith kit fun A B f => (seekIn kit Arms.opts (styles.getD k {}) false A B f 1000000).1
    | none => if a.has "--exact" then check else plain
  rests := fun a => if a.has "--exact" then some stage else none
  idle := true
  switches := ["--loud", "--exact"]
  numbers := ["--style", "--pass"]
  more := ["irscalar why [--loud] [--style N] --only FN inline clean"]

def empty : Module := ⟨⟨"", false, ⟨#[], #[], #[]⟩, [], #[], #[], #[], none, none, none⟩, .opt, #[]⟩

def stepName : Deed → String
  | .top _ => "top" | .out _ => "out" | .both _ => "both" | .drop _ => "drop" | .enter _ _ => "enter" | .leave _ => "leave"
  | .infer k _ => s!"infer {k}" | .bring _ _ _ => "bring" | .forkTop _ _ => "fork input" | .forkOut _ _ => "fork output" | .split k _ _ => s!"split {k}"
  | .case k z _ _ => s!"case {k} {z}" | .call k => s!"call {k}" | .cut k => s!"cut {k}" | .ret => "return" | .dead => "dead"

def trace (s : Arms.Plan) : Nat → String → Cfg → Nat → Bool → Bool → Bool → IO Unit
  | 0, _, _, _, _, _, _ => pure ()
  | fuel + 1, tab, x, seen, mid, i, o => do
    match learnt s.court x seen (seen == 0) with
    | some (k, y) =>
      IO.println s!"{tab}infer {k}"
      trace s fuel tab y 0 mid i o
    | none =>
      let at_ := s!"input {Seek.spot x.top}, output {Seek.spot x.out}"
      let n := x.tab.size
      match Arms.next s x mid i o with
      | .one w y i o => IO.println s!"{tab}{stepName (one w .ret)}: {at_}"; trace s fuel tab y n mid i o
      | .past top _ y => IO.println s!"{tab}past {if top then "input" else "output"}: {at_}"; trace s fuel tab y n false (i || top) (o || !top)
      | .two w y z =>
        let mid := Arms.turns s x mid o
        IO.println s!"{tab}{stepName (two w .ret .ret)}: {at_}"
        trace s fuel (tab ++ "  ") y 0 mid i o
        trace s fuel (tab ++ "  ") z 0 mid i o
      | .done _ => IO.println s!"{tab}end: {at_}"
      | .land w y => IO.println s!"{tab}{stepName (stop w 0)}: {at_} {signature s true y}"
      | .stuck => IO.println s!"{tab}stuck: {at_}"

def follow (loud : Bool) (s : Arms.Plan) (style : Style) (order : Order) : Nat → Memo → IO (Option Memo)
  | 0, _ => pure none
  | fuel + 1, m => do
    match m.todo with
    | [] => IO.println s!"accepted by the search, {m.places.size} places, {m.used} steps"; return none
    | k0 :: rest =>
      let k := (rest.foldl (fun b k => let v := order.of m k; if v < b.2 then (k, v) else b) (k0, order.of m k0)).1
      let rest := m.todo.filter (· != k)
      match m.places[k]? with
      | some (d, none) =>
        let some x := d.open_ s.J.home s.homeB | return none
        if loud then
          IO.println s!"place {k}"
          let y := (standingFacts s.J.A.tab.types x).foldl (fun y k => (infer s.court y k).getD y) x
          trace s 300 "  " y 0 false false false
        match trail s style s.opts.steps { m with todo := rest, now := order.at d } {} {} x (standingFacts s.J.A.tab.types x) 0 false false false with
        | .ok r =>
          let places := match r.1.places[k]? with
            | some (d', _) => if r.1.todo.contains k then r.1.places else r.1.places.set! k (d', some r.2)
            | none => r.1.places
          follow loud s style order fuel { r.1 with places := places }
        | .error (w, n) =>
          IO.println s!"{oneLine (saying empty w)}, {n.places.size} places, {n.used} steps"
          IO.println s!"from input {Seek.spot x.top}, output {Seek.spot x.out}"
          if loud then IO.println s!"{repr d}"
          return some n
      | _ => follow loud s style order fuel { m with todo := rest }

def why (a : Asked) (A B : Module) : IO UInt32 := do
  let fs := (List.range B.fns.size).filter fun f => a.wants B f && (A.fn? f).isSome
  if a.whole || fs.isEmpty then
    IO.eprintln "irscalar: why wants --only with a function of both texts"
    return 2
  let ks := match a.num "--style" with | some k => [k] | none => List.range styles.length
  for f in fs do
    for k in ks do
      let y := styles.getD k {}
      let t0 ← IO.monoMsNow
      match Arms.ready kit { Arms.opts with steps := 2000 + y.steps * (weight A f + weight B f) } y.toManner (a.has "--exact") A B f with
      | .ok (s, x) =>
        let mut m : Memo := {}
        let order : Order := ⟨ranks x.top.body, ranks x.out.body⟩
        for i in List.range y.passes do
          let last := i + 1 == (a.num "--pass").getD y.passes
          match ← follow (a.has "--loud" && last) s y order s.opts.rounds (arrive s y { seeds := m.seeds, used := m.used, order := order } x).1 with
          | some n =>
            if n.grown.isEmpty || last then break
            m := { n with seeds := n.grown ++ m.seeds.filter fun p => !n.grown.any (·.1 == p.1) }
          | none => break
      | .error w => IO.println (oneLine (saying empty w))
      IO.println s!"style {k}, {(← IO.monoMsNow) - t0} ms"
  return 0

def stats (a : Asked) (A B : Module) : IO UInt32 := do
  for f in List.range B.fns.size do
    if !a.wants B f || (A.fn? f).isNone || A.body? f == B.body? f then continue
    let mut hit := false
    let t0 ← IO.monoMsNow
    let mut last := t0
    for k in List.range styles.length do
      let r := (seekIn kit Arms.opts (styles.getD k {}) false A B f 1000000).1.toOption.isSome
      let v ← if r then IO.monoMsNow else IO.monoMsNow
      if r then
        IO.println s!"style {k} {v - last} ms, before {last - t0} ms, {weight B f} {fnFace B f}"
        hit := true
        break
      last := v
    if !hit then IO.println s!"style none {(← IO.monoMsNow) - t0} ms, before 0 ms, {weight B f} {fnFace B f}"
    (← IO.getStdout).flush
  return 0

end Ir.Scalar.Program

def main (args : List String) : IO UInt32 := Ir.Scalar.Program.tool.run args fun a => match a.args with
  | ["why", x, y] => some (withPair Ir.Scalar.Program.tool x y (Ir.Scalar.Program.why a))
  | ["stats", x, y] => some (withPair Ir.Scalar.Program.tool x y (Ir.Scalar.Program.stats a))
  | _ => none

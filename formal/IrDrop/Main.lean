import IrDrop.Hint
set_option autoImplicit false

namespace Ir.Drop

open Face

def walk (H : Hooks) (I : Module) (start : Array Bool) (roots : List FnId) : Array Bool := Id.run do
  let mut seen := start
  let mut work := roots.toArray
  for _ in [0:I.fns.size + 1] do
    let mut next : Array FnId := #[]
    for f in work do
      unless seen.getD f true do
        seen := seen.setIfInBounds f true
        next := next ++ (refs H I f).toArray
    if next.isEmpty then break
    work := next
  return seen

def reached (H : Hooks) (I : Module) : Array Bool :=
  let seen := walk H I (.replicate I.fns.size false) ((rootList H I).map (·.1))
  let own := exportNames I
  let far := if systemOf I.tab.target == .linux then (List.range I.fns.size).filter (callsC I own) else []
  let lib := if systemOf I.tab.target == .linux && far.isEmpty then (List.range I.fns.size).filter (opens I) else []
  let one := far ++ lib
  if one.any (seen.getD · false) then seen else walk H I seen (one.take 1)

structure Tally where
  before : Nat := 0
  kept : Nat := 0
  idle : List FnId := []
  insts : Nat := 0
  lost : Nat := 0

def sizeOf (I : Module) (f : FnId) : Nat := ((I.body? f).getD #[]).foldl (fun n b => n + b.insts.size + 1) 0

def tally (I O : Module) : Tally := Id.run do
  let H := Hooks.of I
  let seen := reached H I
  let mut t : Tally := {}
  for f in [0:I.fns.size] do
    if (I.body? f).isSome then
      t := { t with before := t.before + 1, insts := t.insts + sizeOf I f }
      if gone I O f then t := { t with lost := t.lost + sizeOf I f }
      else
        t := { t with kept := t.kept + 1 }
        unless seen.getD f false do t := { t with idle := f :: t.idle }
  return t

def report (I O : Module) (quiet : Bool) : IO Unit := do
  let t := tally I O
  IO.println s!"functions {t.before} kept {t.kept} removed {t.before - t.kept} kept-but-not-reachable {t.idle.length} instructions {t.insts} removed-instructions {t.lost}"
  unless quiet do
    for f in t.idle.reverse do IO.println s!"not reachable {fnFace I f}"

def said (w : Why) : String := match w with
  | .text l m => s!"line {l}: {m}"
  | .unsupported m => m
  | _ => toString (repr w)

structure Args where
  table : Option String := none
  stack : Option String := none
  quiet : Bool := false
  step : Nat := 1
  rest : List String := []

def ask : List String → Except String Args
  | "--table" :: f :: l => (ask l).map fun a => { a with table := some f }
  | "--stack" :: f :: l => (ask l).map fun a => { a with stack := some f }
  | "--step" :: n :: l => match n.toNat? with
    | some n => if n = 0 then .error "--step wants a number above 0" else (ask l).map fun a => { a with step := n }
    | none => .error "--step wants a number"
  | "--quiet" :: l => (ask l).map fun a => { a with quiet := true }
  | w :: l => if w.startsWith "--" then .error s!"unknown flag {w}, or its value is missing" else (ask l).map fun a => { a with rest := w :: a.rest }
  | [] => .ok {}

def withMap (x y : String) (go : Module → A64Leaf.MapFile → List Row → IO UInt32) : IO UInt32 := do
  match Read.texts [← IO.FS.readBinFile x] with
  | .error w => IO.println s!"stopped {x}: {said w}"; return 2
  | .ok [I] => match A64Leaf.parseMap (← IO.FS.readBinFile y) with
    | .error e => IO.println s!"stopped {y}: {e}"; return 2
    | .ok mf =>
      if !mapFits mf I.tab then
        IO.println s!"stopped {y}: a map of another target or mode, or without a function"
        return 2
      go I mf (rowsIn mf)
  | .ok _ => IO.println s!"stopped {x}: not one text"; return 2

def pairMap (a : Args) (x y : String) : IO UInt32 := withMap x y fun I mf rows => do
  let O := left I rows
  let mut code : UInt32 := 0
  if let some w := rowFlaw I rows then
    IO.println s!"refused {w.kind}: {w.text I O}"
    code := 1
  else if let some w := callsFlaw I mf then
    IO.println s!"refused code: {w.text I}"
    code := 1
  if let some f := a.table then
    if let some w := traceFlaw I mf.textVaddr.toNat rows (← IO.FS.readBinFile f) then
      IO.println s!"refused trace: {w}"
      code := 1
    else IO.println s!"stack trace table right for {rows.length} functions"
  if let some f := a.stack then
    let b ← IO.FS.readBinFile f
    if let some w := stackFlaw mf.textVaddr.toNat rows b then
      IO.println s!"refused stack: {w}"
      code := 1
    else IO.println s!"stack table right for {((readStacks b).getD []).length} functions"
  if code == 0 then report I O a.quiet
  return code

def pairTexts (a : Args) (x y : String) : IO UInt32 := do
  match Read.texts [← IO.FS.readBinFile x, ← IO.FS.readBinFile y] with
  | .error w => IO.println s!"stopped {y}: {said w}"; return 2
  | .ok [I, O] => match flaw I O with
    | some w => IO.println s!"refused {w.kind}: {w.text I O}"; return 1
    | none => report I O a.quiet; return 0
  | .ok _ => IO.println s!"stopped {y}: not two texts"; return 2

inductive Way | called | taken | hidden

def waysOf (H : Hooks) (I : Module) (f : FnId) : List (Way × FnId) :=
  ((I.body? f).getD #[]).toList.flatMap fun b =>
    (b.insts.toList.flatMap fun i =>
      (match i.op with | .call g => [(Way.called, g)] | .fnMake g => [(.taken, g)] | _ => []) ++
        (i.args.filterMap fun | .fn g => some (Way.taken, g) | _ => none) ++ (hidden H I.tab i.op).toList.map (Way.hidden, ·)) ++
      (termGoals b.term).map (Way.taken, ·)

def spoil (f : FnId) (M : Module) : Module :=
  { M with fns := M.fns.modify f fun x => x.map fun x => { x with body := x.body.map fun bs => bs.push ⟨[], #[], .unreachable⟩ } }

structure Score where
  tried : Nat := 0
  through : Nat := 0

def Score.show (name : String) (s : Score) : String := s!"{name} {s.tried} planted {s.tried - s.through} refused {s.through} accepted"

def plant (a : Args) (x y : String) : IO UInt32 := withMap x y fun I mf rows => do
  if let some w := rowFlaw I rows then
    IO.println s!"refused {w.kind}: {w.text I (left I rows)}"
    return 1
  let H := Hooks.of I
  let P := pathsOf I rows
  let kept := rowSet I.fns.size rows
  let O := left I rows
  let cutBy := fun (g : FnId) => trim I fun f => f != g && kept.getD f false
  let mut firstBy : Array (Option (FnId × Nat)) := .replicate I.fns.size none
  for f in [0:I.fns.size] do
    if kept.getD f false then
      for (w, g) in waysOf H I f do
        let bit := match w with | .called => 1 | .taken => 2 | .hidden => 4
        firstBy := firstBy.modify g fun e => some ((e.map (·.1)).getD f, (e.map (·.2)).getD 0 ||| bit)
  let mut changed : Score := {}
  let mut called : Score := {}
  let mut taken : Score := {}
  let mut hid : Score := {}
  let mut root : Score := {}
  let mut shifted : Score := {}
  let mut trace : Score := {}
  for (r, k) in rows.zipIdx do
    if k % a.step != 0 then continue
    changed := { tried := changed.tried + 1, through := changed.through + if (fnFlaw H I (spoil r.fn O) r.fn).isNone then 1 else 0 }
    if let some (some (f, bits)) := firstBy[r.fn]? then
      if f != r.fn then
        let bad := if (fnFlaw H I (cutBy r.fn) f).isNone then 1 else 0
        if bits &&& 1 != 0 then called := ⟨called.tried + 1, called.through + bad⟩
        if bits &&& 2 != 0 then taken := ⟨taken.tried + 1, taken.through + bad⟩
        if bits &&& 4 != 0 then hid := ⟨hid.tried + 1, hid.through + bad⟩
  for (f, what) in rootList H I do
    if (I.body? f).isSome then
      let bad := if (rowFlaw I (rows.filter (·.fn != f))).isNone then 1 else 0
      root := ⟨root.tried + 1, root.through + bad⟩
      if bad != 0 then IO.println s!"accepted without {what} {fnFace I f}"
  let mut far : Score := {}
  if systemOf I.tab.target == .linux && usesC I I then
    let own := exportNames I
    far := ⟨1, if (rowFlaw I (rows.filter fun r => !callsC I own r.fn)).isNone then 1 else 0⟩
  let mut lib : Score := {}
  if systemOf I.tab.target == .linux && !usesC I I && opensLeft I I then
    lib := ⟨1, if (rowFlaw I (rows.filter fun r => !opens I r.fn)).isNone then 1 else 0⟩
  let mut code : Score := {}
  let used : Std.HashSet String := mf.fns.foldl (fun s h => h.relocs.foldl (fun s r => s.insert r.sym) s) ∅
  let roots := (rootList H I).map (·.1)
  for (r, k) in rows.zipIdx do
    if k % a.step != 0 || !used.contains r.sym || roots.contains r.fn then continue
    let without := { mf with fns := mf.fns.filter (·.fnId != r.fn) }
    code := ⟨code.tried + 1, code.through + if (callsFlaw I without).isNone then 1 else 0⟩
  let mut extra : Score := {}
  let names := named rows
  let lost := lostNames I O
  for (h, k) in mf.fns.zipIdx do
    if k % a.step != 0 then continue
    let some r := rows[(k * 7 + 3) % rows.length]? | continue
    if r.fn == h.fnId || roots.contains r.fn || (refs H I h.fnId).contains r.fn || h.relocs.any (·.sym == r.sym) then continue
    let more := { h with relocs := ⟨0, "abs64", r.sym, 0⟩ :: h.relocs }
    extra := ⟨extra.tried + 1, extra.through + if (callFlaw I names lost H roots more).isNone then 1 else 0⟩
  let holes := (List.range I.fns.size).filter fun f => (I.body? f).isSome && !kept.getD f false
  for h in holes.take 64 do
    let moved := rows.map fun r => if r.fn > h then { r with fn := r.fn - 1 } else r
    if moved != rows then
      let bad := if (moved.find? fun r => !rowFits P I r).isNone && (rowFlaw I moved).isNone then 1 else 0
      shifted := ⟨shifted.tried + 1, shifted.through + bad⟩
      if bad != 0 then IO.println s!"accepted shifted from @{h}"
  if let some f := a.table then
    let b ← IO.FS.readBinFile f
    let base := mf.textVaddr.toNat
    if let some w := traceFlaw I base rows b then
      IO.println s!"refused trace: {w}"
      return 1
    for k in [0, rows.length / 2, rows.length - 2] do
      let at_ := 8 + 16 * k + 8
      let c := (b.extract 0 at_) ++ (b.extract (at_ + 16) (at_ + 20)) ++ (b.extract (at_ + 4) b.size)
      if c.toList != b.toList then
        trace := ⟨trace.tried + 1, trace.through + if (traceFlaw I base rows c).isNone then 1 else 0⟩
  let mut stack : Score := {}
  if let some f := a.stack then
    let b ← IO.FS.readBinFile f
    let base := mf.textVaddr.toNat
    if let some w := stackFlaw base rows b then
      IO.println s!"refused stack: {w}"
      return 1
    for k in [0:((readStacks b).getD []).length] do
      let at_ := 24 + 16 * k
      let c := (b.extract 0 at_) ++ ⟨#[(b.get! at_) ^^^ 1]⟩ ++ (b.extract (at_ + 1) b.size)
      stack := ⟨stack.tried + 1, stack.through + if (stackFlaw base rows c).isNone then 1 else 0⟩
  let all := [("changed", changed), ("called-removed", called), ("address-taken-removed", taken), ("used-by-machine-code-removed", hid),
    ("root-removed", root), ("c-callers-removed", far), ("library-openers-removed", lib), ("rows-shifted", shifted), ("trace-entry-shifted", trace),
    ("stack-entry-wrong", stack),
    ("code-uses-removed", code), ("code-uses-unnamed", extra)]
  for (n, s) in all do IO.println (s.show n)
  let bad := all.foldl (fun n s => n + s.2.through) 0
  if [changed, called, root].any (·.tried == 0) then
    IO.println "stopped: a kind of fault was never planted"
    return 2
  return if bad == 0 then 0 else 1

def usage : String := "irdrop map [--table BYTES] [--stack BYTES] [--quiet] OPT_TXT MAP_TXT\nirdrop texts [--quiet] BEFORE AFTER\nirdrop plant [--step N] [--table BYTES] [--stack BYTES] OPT_TXT MAP_TXT"

def run (l : List String) : IO UInt32 := do
  match ask l with
  | .error m => IO.eprintln s!"irdrop: {m}"; return 2
  | .ok a => match a.rest with
    | ["map", x, y] => pairMap a x y
    | ["texts", x, y] => pairTexts a x y
    | ["plant", x, y] => plant a x y
    | _ => IO.eprintln usage; return 2

end Ir.Drop

def main (args : List String) : IO UInt32 := Ir.Drop.run args

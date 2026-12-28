import Wasm

open Wasm

def readFile (f : String) : IO Bool := do
  let t0 ← IO.monoMsNow
  let b ← IO.FS.readBinFile f
  match Module.read b with
  | .error e =>
    IO.println s!"{f}: at byte {e.place}: {e.why}"
    return false
  | .ok m =>
    let n := m.code.foldl (fun n c => n + c.code.size) 0
    let t1 ← IO.monoMsNow
    let same := (⟨m.write.toArray⟩ : ByteArray) == b
    let fits := m.fits
    let t2 ← IO.monoMsNow
    let bad := m.invalid?
    let t3 ← IO.monoMsNow
    let loads := match Module.load b with | .ok _ => true | .error _ => false
    IO.println s!"{f}: {b.size} bytes, {m.code.size} functions, {n} instructions, {if fits then "fits" else "does not fit"}, {if same then "written back the same" else "written back with other bytes"}, {bad.getD "valid"} (read {t1 - t0} ms, written {t2 - t1} ms, types {t3 - t2} ms)"
    return same && fits && bad.isNone && loads

def number (n : Nat) : String := toString (10000 + n) |>.drop 1 |>.toString

structure Test where
  form : Form
  locals : Bool

def generate (dir : String) (fs : List Test) : IO Bool := do
  IO.FS.createDirAll dir
  let mut ok := true
  let mut k := 0
  let mut list := ""
  for t in fs do
    let f := t.form
    let m := f.module t.locals
    if let some w := m.invalid? then
      IO.println s!"{f.name}: {w}"
      ok := false
    unless m.fits do
      IO.println s!"{f.name}: does not fit"
      ok := false
    IO.FS.writeBinFile s!"{dir}/{number k}.wasm" ⟨m.write.toArray⟩
    list := list ++ s!"{number k} {f.inputs.length}\n"
    k := k + 1
  IO.FS.writeFile s!"{dir}/list" list
  IO.println s!"{k} modules, {(fs.map (·.form.inputs.length)).sum} cases"
  return ok

structure Seen where
  last : String
  pages : Nat
  bytes : List (Nat × Nat)

def seenOf (ws : List String) : Option Seen := do
  match ws with
  | last :: pages :: rest =>
    let bytes ← (rest.filter (· ≠ "")).mapM fun w => match w.splitOn ":" with
      | [a, b] => do pure (← a.toNat?, ← b.toNat?)
      | _ => none
    pure ⟨last, ← pages.toNat?, bytes⟩
  | _ => none

def trapName : Trap → String
  | .unreachable => "unreachable" | .memory => "memory" | .divZero => "zero" | .divOverflow => "overflow" | .table => "table"
  | .null | .signature => "signature"

def lastName : Last → String
  | .done _ => "done" | .trap k => trapName k | .full => "full" | .refused _ => "refused" | .stuck _ => "stuck" | .more => "more"

def changed (a b : Memory) : List (Nat × Nat) :=
  b.bytes.map.foldl (fun l k _ => if a.get k = b.get k then l else (k, (b.get k).toNat) :: l) [] |>.reverse

def answered (F : Form) (locals : Bool) (seen : Seen) (first : Memory) : Value :=
  let at_ (a : Nat) : Nat := ((seen.bytes.find? (·.1 = a)).map (·.2)).getD (first.get a).toNat
  let nat (n : Nat) : Nat := (List.range n).foldr (fun i r => at_ (Form.slot + i) + 256 * r) 0
  if locals then .v128 (BitVec.ofNat 128 (nat 16)) else
  match F.result with
  | some .i64 => .i64 (BitVec.ofNat 64 (nat 8))
  | some .f32 => .f32 (BitVec.ofNat 32 (nat 4))
  | some .f64 => .f64 (BitVec.ofNat 64 (nat 8))
  | _ => .i32 (BitVec.ofNat 32 (nat 4))

def compareForm (T : Test) (k : Nat) (lines : List String) : IO (Nat × Nat × Nat) := do
  let F := T.form
  let M := F.module T.locals
  let some s0 := M.instance 10000 | do IO.println s!"{F.name}: no instance"; return (0, 1, 0)
  let mut same := 0
  let mut other := 0
  let mut open_ := 0
  let mut i := 0
  for line in lines do
    match seenOf (line.splitOn " " |>.drop 2) with
    | none => IO.println s!"{F.name}: {line}"; other := other + 1
    | some seen =>
      let some s := s0.enter M (Form.helpers.length + i) [] | do IO.println s!"{F.name}: no function"; return (0, 1, 0)
      let h := runs M (fun _ q => match q with
        | .grow n => if F.code.length = 1 then answered F T.locals seen s0.mem else if seen.pages = 1 then .i32 (if n = 0 then 1 else -1) else .i32 1
        | .number => answered F T.locals seen s0.mem) 1000000 0 s
      match h.last with
      | .stuck (.unmodeled _) => open_ := open_ + 1
      | last =>
        let bytes := changed s0.mem h.state.mem
        if lastName last = seen.last ∧ h.state.mem.pages = seen.pages ∧ bytes = seen.bytes then same := same + 1
        else
          other := other + 1
          if other ≤ 3 then
            IO.println s!"{number k} {F.name}, case {i} {reprStr (F.inputs[i]?.getD [])}: model {lastName last} {h.state.mem.pages} {bytes}, node {seen.last} {seen.pages} {seen.bytes}"
    i := i + 1
  if i ≠ F.inputs.length then
    IO.println s!"{F.name}: {i} results for {F.inputs.length} cases"
    other := other + 1
  return (same, other, open_)

def compare (dir : String) (fs : List Test) : IO Bool := do
  let mut table : Std.HashMap String (Array String) := {}
  for line in (← IO.FS.lines s!"{dir}/results") do
    table := table.alter ((line.splitOn " ").headD "") fun l => some ((l.getD #[]).push line)
  let mut k := 0
  let mut same := 0
  let mut other := 0
  let mut open_ := 0
  for f in fs do
    let r ← compareForm f k (table.getD (number k) #[]).toList
    same := same + r.1
    other := other + r.2.1
    open_ := open_ + r.2.2
    if r.2.2 ≠ 0 then IO.println s!"{number k} {f.form.name}: not in the model"
    k := k + 1
  IO.println s!"{k} forms, {same} cases the same, {other} different, {open_} not in the model"
  return other = 0 && open_ = 0 && same ≠ 0

def forms : List Test := (Forms.all.map (⟨·, false⟩)) ++ Vec.forms.map (⟨·, true⟩)

def digest (m : Memory) : UInt32 :=
  m.bytes.map.foldl (fun h k _ =>
    let b := m.get k
    if b = 0 then h else ((((h ^^^ UInt32.ofNat k) * 16777619) ^^^ b.toUInt32) * 16777619)) 2166136261

def current (M : Module) (s : State) : Option Instr := do
  let fr ← s.frames.head?
  (← M.body? fr.fn).code[fr.pc]?

def granted (M : Module) (s : State) : Ask → Value
  | .grow n => .i32 (if s.mem.pages + n ≤ M.mostPages then BitVec.ofNat 32 s.mem.pages else BitVec.allOnes 32)
  | .number => match current M s with
    | some (.fltUn t _) | some (.fltBin t _) => t.nan
    | some (.cvt .promote) => FltTy.f64.nan
    | _ => FltTy.f32.nan

def startFile (most : Nat) (f : String) : IO Bool := do
  match Module.read (← IO.FS.readBinFile f) with
  | .error e =>
    IO.println s!"{f}: at byte {e.place}: {e.why}"
    return false
  | .ok M =>
    let some i := M.exported "_start".toUTF8.data.toList | do IO.println s!"{f}: no _start"; return false
    let some s := (M.instance 5000).bind fun s => s.enter M i [] | do IO.println s!"{f}: no instance"; return false
    let h := runs M (granted M) most 0 s
    IO.println s!"{f} {lastName h.last} {h.state.mem.pages} {digest h.state.mem} {h.steps}"
    if let .stuck w := h.last then IO.println s!"{f}: {reprStr w} at {h.state.at?}"
    return true

def twists : List Instr :=
  [.drop, .select, .i32Const 0, .i64Const 0, .f64Const 0, .end_, .else_, .return_, .unreachable, .nop, .localGet 0, .localGet 2, .localSet 1, .localTee 3,
   .globalGet 2, .globalSet 0, .globalSet 2, .br 0, .br 1, .br 9, .brIf 0, .brTable [0] 1, .block .empty, .block (.val .i32), .loop (.val .i64), .if_ .empty,
   .if_ (.val .i32), .call 0, .call 99, .callIndirect 1, .callIndirect 9, .intBin .i32 .add, .intRel .i64 .ltU, .load .i64 ⟨3, 0⟩, .load .i32 ⟨3, 0⟩,
   .memoryFill, .vec (.lane 27 3), .vec (.lane 27 4)]

def twisted (c : Array Instr) : List (Array Instr) :=
  (List.range c.size).flatMap fun k =>
    let front := c.extract 0 k
    let back := c.extract (k + 1) c.size
    (front ++ back) :: twists.flatMap fun i => [front.push i ++ back, front.push i ++ c.extract k c.size]

def twist (file : String) : IO Bool := do
  let mut out : ByteArray := .empty
  let mut good := 0
  let mut n := 0
  for f in Forms.control do
    let m := { f with inputs := f.inputs.take 1 }.module false
    let at_ := m.code.size - 1
    let some b := m.code[at_]? | continue
    for c in twisted b.code do
      let m := { m with code := m.code.set! at_ { b with code := c } }
      let w := m.write
      let ok := m.valid
      n := n + 1
      if ok then good := good + 1
      out := out ++ (⟨(Writer.little 4 w.length ++ [if ok then 1 else 0] ++ w).toArray⟩ : ByteArray)
  IO.FS.writeBinFile file out
  IO.println s!"{n} modules, {good} valid"
  return good ≠ 0 && good ≠ n

def pick (names : List String) : Option (List Test) :=
  if names.isEmpty then some forms
  else if names.all fun n => forms.any (·.form.name = n) then some (forms.filter fun f => names.contains f.form.name)
  else none

def main (args : List String) : IO UInt32 := do
  let ok ← match args with
    | "read" :: f :: fs => do
      let mut ok := true
      for f in f :: fs do
        unless ← readFile f do ok := false
      pure ok
    | "make" :: dir :: names => do
      match pick names with
      | some fs => generate dir fs
      | none => return 2
    | "compare" :: dir :: names => do
      match pick names with
      | some fs => compare dir fs
      | none => return 2
    | "start" :: most :: f :: fs => do
      let some most := most.toNat? | return 2
      let mut ok := true
      for f in f :: fs do
        unless ← startFile most f do ok := false
      pure ok
    | ["twist", file] => twist file
    | ["forms"] => do
      for f in forms do IO.println f.form.name
      pure true
    | _ => do
      IO.eprintln "usage: wasmtest read FILE... | forms | make DIR [FORM...] | compare DIR [FORM...] | start STEPS FILE... | twist FILE"
      return 2
  return if ok then 0 else 1

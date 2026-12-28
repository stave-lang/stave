import A64Run.Lift

set_option autoImplicit false

open A64 A64Run

def hex (s : String) : Nat :=
  s.foldl (fun n c => 16 * n + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

def stOf (rv : Nat → RV) : St := ⟨0, (List.range 31).map fun r => (r, rv r), .junk, 0, []⟩

def lowAt (mix r : Nat) : Bool := mix.testBit r

def mixSt (mix : Nat) : St := stOf fun r => if lowAt mix r then .low (.var .w r) else .full (.var .x r)

def stateOf (row : Array (BitVec 64)) : State :=
  { gprs := fun i => row.getD i.val 0#64
    sp := 0#64
    pc := 0x1000#64
    nzcv := Nzcv.ofBitVec 0#4
    mem := fun _ => none
    sysregs := fun _ => 0#64 }

def mixEnv (mix : Nat) (row : Array (BitVec 64)) : Env := fun i =>
  if lowAt mix i then .w ((row.getD i 0#64).setWidth 32) else .x (row.getD i 0#64)

def valueOf (ρ : Env) (v : VI) : Option (BitVec 64) :=
  match v.rd, v.r with
  | 0#5, .val e => some ((e.ev ρ v.w).setWidth 64)
  | _, _ => none

structure Tally where
  words : Nat := 0
  fresh : Nat := 0
  rules : Nat := 0
  runs : Nat := 0
  threads : Nat := 0
  bad : Nat := 0

def one (rows : Array (Array (BitVec 64))) (t : Tally) (word : BitVec 32) (outs : Array (BitVec 64)) : IO Tally := do
  let mut t := { t with words := t.words + 1 }
  let some i := decode word | IO.println s!"{word} not decoded"; return { t with bad := t.bad + 1 }
  let sts := (List.range 16).map fun mix => (mix, mixSt mix)
  let rules := sts.filterMap fun (mix, st) => (valX st i).map fun v => (mix, v)
  let fresh := sts.any fun (_, st) => (valX st i).isSome && (valI st i).isNone
  t := { t with rules := t.rules + rules.length }
  if fresh then t := { t with fresh := t.fresh + 1 }
  if (valX (mixSt 0) i).isNone || !fresh then
    IO.println s!"{word} no new rule"
    t := { t with bad := t.bad + 1 }
  if outs.size != rows.size then
    IO.println s!"{word} wrong number of results"
    t := { t with bad := t.bad + 1 }
  for (row, out) in rows.zip outs do
    let model := match execInstr (stateOf row) word i with
      | .next s => some (s.gprs 0)
      | _ => none
    let wrong := rules.filter fun (mix, v) => valueOf (mixEnv mix row) v != some out
    t := { t with runs := t.runs + 1 }
    if model != some out || !wrong.isEmpty then
      if t.bad < 20 then IO.println s!"{word} {row} cpu {out} model {model} wrong rules {wrong.map (·.1)}"
      t := { t with bad := t.bad + 1 }
  return t

def thread (t : Tally) (word : BitVec 32) (own out : BitVec 64) : IO Tally := do
  let t := { t with threads := t.threads + 1 }
  let s := { stateOf #[] with sysregs := fun | .tpidr_el0 => own | _ => 0#64 }
  let model := match (decode word).map (execInstr s word) with
    | some (.next s) => some (s.gprs 0)
    | _ => none
  if model == some out then return t
  IO.println s!"{word} thread register {own} cpu {out} model {model}"
  return { t with bad := t.bad + 1 }

def main (argv : List String) : IO UInt32 := do
  let lines := (← IO.FS.lines (argv.headD "")).toList.map fun l => l.splitOn " "
  let rows := (lines.filterMap fun
    | "in" :: r => some (r.map fun s => BitVec.ofNat 64 (hex s)).toArray
    | _ => none).toArray
  let mut t : Tally := {}
  for l in lines do
    if let "op" :: w :: r := l then
      t ← one rows t (BitVec.ofNat 32 (hex w)) (r.map fun s => BitVec.ofNat 64 (hex s)).toArray
    if let ["tls", w, own, out] := l then
      t ← thread t (BitVec.ofNat 32 (hex w)) (BitVec.ofNat 64 (hex own)) (BitVec.ofNat 64 (hex out))
  IO.println s!"words {t.words} with a new rule {t.fresh} rules {t.rules} runs {t.runs} threads {t.threads} bad {t.bad}"
  return if t.bad == 0 && t.words != 0 && t.threads != 0 then 0 else 1

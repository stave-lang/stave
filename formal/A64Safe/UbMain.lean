import A64Safe.UbRow
import A64Run.Slots

set_option autoImplicit false

open A64 A64Run A64Safe A64Safe.Ub A64Safe.Ub.Task A64Safe.Ub.Row A64Safe.Ub.Text

def argU (s : String) : Option ArgT :=
  match s.splitOn ":" with
  | ["w"] => some .w
  | ["x"] => some .x
  | ["d"] => some .d
  | ["s"] => some .s
  | ["p", sz, al, kind, v, nl] => do
    let sz ← sz.toNat?
    let al ← al.toNat?
    let v ← v.toNat?
    let len ← match kind with | "lit" => some (Len.lit v) | "arg" => some (.arg v) | "zero" => some .zero | _ => none
    return .p sz al len (nl == "1")
  | _ => none

def calleeU (s : String) : Task.Callee :=
  match s.splitOn ":" with
  | [n, f] => { name := n, gone := f.contains 'g', back := f.contains 'b', calm := f.contains 'c', ptr := f.contains 'p' }
  | _ => { name := s }

def symU (s : String) : Option Sym :=
  match ((s.drop 1).toString).splitOn ":" with
  | [k, w, sz, al, off, b] => do
    let k ← k.toNat?
    let sz ← sz.toNat?
    let al ← al.toNat?
    let off ← off.toNat?
    return { k := k, wr := w == "w", size := sz, al := al, off := off, bytes := if b == "-" then none else hexBytes? b }
  | _ => none

def reqU (l : String) : Option Req :=
  match (l.splitOn " ").filter (· ≠ "") with
  | "ub" :: name :: ret :: argc :: rest => do
    let n ← argc.toNat?
    let args ← (rest.take n).mapM argU
    let rest := rest.drop n
    let cc ← (rest.headD "0").toNat?
    let cs := ((rest.drop 1).take cc).map calleeU
    let raw := rest.drop (1 + cc)
    let syms ← (raw.filter (·.startsWith "&")).mapM symU
    let words := raw.filter fun s => !s.startsWith "&"
    let slot (s : String) : Option Slot :=
      if let some d := dataSlot? s then some d
      else if s.startsWith "@" then ((s.drop 1).toString.toNat?).map .call
      else (hexDigits? s).map fun v => .word (BitVec.ofNat 32 v)
    let odd := words.filter (·.startsWith "!")
    let code ← (words.map fun s => if s.startsWith "!" then "d503201f" else s).mapM slot
    return { name := name, ret := ret, args := args, callees := cs, code := code, odd := odd, syms := syms }
  | _ => none

partial def reachC (rs : List Req) (work : List String) (seen : List String) : List String :=
  match work with
  | [] => seen
  | n :: t =>
    if seen.contains n then reachC rs t seen
    else match rs.find? (·.name == n) with
      | some r => reachC rs (r.callees.map (·.name) ++ t) (n :: seen)
      | none => reachC rs t (n :: seen)

def main (argv : List String) : IO UInt32 := do
  let out := argv.headD "."
  let text ← (← IO.getStdin).readToEnd
  let lines := ((text.splitOn "\n").map fun l => l.trimAscii.toString).filter (· ≠ "")
  let mut rs : List Req := []
  for l in lines do
    match reqU l with
    | some r => rs := rs ++ [r]
    | none => IO.eprintln s!"bad request: {l.take 200}"
  for _ in [0, 1] do
    let gone := rs.filterMap fun r => if !r.odd.isEmpty || leavesOf r then none else some r.name
    rs := rs.map fun r => { r with callees := r.callees.map fun c => if gone.contains c.name then { c with gone := true } else c }
  for r in rs do
    let down := reachC rs (r.callees.map (·.name)) []
    let group := if down.contains r.name then r :: rs.filter fun q => q.name != r.name && down.contains q.name && (reachC rs (q.callees.map (·.name)) []).contains r.name else []
    let p := proofFor r group
    if p.lean != "" then IO.FS.writeFile s!"{out}/{clean r.name}.ub.lean" p.lean
    if p.heap != "" then IO.FS.writeFile s!"{out}/{clean r.name}.heap.ub.lean" p.heap
    IO.print (String.join p.rows)
  return 0

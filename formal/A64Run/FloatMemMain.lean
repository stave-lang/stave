import A64Run.Spec

open A64

namespace A64Run.FloatMemTest

def size : Nat := 1352
def window : Nat := 2048
def codeAt : BitVec 64 := 0x10000#64

def leAt (b : ByteArray) (o n : Nat) : Nat :=
  (List.range n).foldr (fun i a => a * 256 + (b.get! (o + i)).toNat) 0

def clean (i : Nat) : BitVec 8 := BitVec.ofNat 8 (i * 167 + (i / 256) * 59 + 13)

def start (b : ByteArray) (o : Nat) (word : Nat) : State :=
  let win := leAt b (o + 8) 8
  let xs := (Array.range 16).map fun i => BitVec.ofNat 64 (leAt b (o + 16 + 8 * i) 8)
  let qs := (Array.range 32).map fun i => BitVec.ofNat 128 (leAt b (o + 144 + 16 * i) 16)
  let onSp := word / 32 % 32 == 31
  { State.empty with
    gprs := fun i => xs.getD i.val 0#64
    sp := if onSp then xs.getD 13 0#64 else 0#64
    pc := codeAt
    vregs := fun i => qs.getD i.val 0#128
    mem := fun a =>
      let n := a.toNat
      if win ≤ n ∧ n < win + window then some (clean (n - win))
      else if codeAt.toNat ≤ n ∧ n < codeAt.toNat + 4 then some (BitVec.ofNat 8 (word / 256 ^ (n - codeAt.toNat)))
      else none }

def swapped (w : Nat) : Nat :=
  if w / 2 ^ 26 = 27 then w - w % 32 - (w / 1024 % 32) * 1024 + (w % 32) * 1024 + w / 1024 % 32 else w

def judge (plant : String) (b : ByteArray) (o : Nat) : String × String :=
  let word := leAt b o 4
  let status := leAt b (o + 4) 4
  let s := start b o (if plant == "swap" then swapped word else word)
  let hex := String.ofList (Nat.toDigits 16 word)
  match runN 1 s with
  | none => if status == 1 then ("undefined on both sides", hex) else ("model refuses", hex)
  | some t =>
    if status != 0 then ("DIFFERENT model defined", hex)
    else Id.run do
      let onSp := word / 32 % 32 == 31
      let xAfter (i : Nat) := BitVec.ofNat 64 (leAt b (o + 656 + 8 * i) 8)
      for i in List.range 16 do
        if !(onSp && (i == 12 || i == 13)) && t.gprs (Fin.ofNat 31 i) != xAfter i then return ("DIFFERENT x register", hex)
      if onSp && t.sp != xAfter 13 then return ("DIFFERENT sp", hex)
      if t.pc != codeAt + 4#64 then return ("DIFFERENT pc", hex)
      for i in List.range 32 do
        let q := t.vregs (Fin.ofNat 32 i)
        let q := if plant == "upper" && q != s.vregs (Fin.ofNat 32 i) then q ||| ((s.vregs (Fin.ofNat 32 i) >>> 64) <<< 64) else q
        if q != BitVec.ofNat 128 (leAt b (o + 784 + 16 * i) 16) then return ("DIFFERENT v register", hex)
      let mut want := (Array.range window).map clean
      for j in List.range (leAt b (o + 1296) 4) do
        want := want.set! (leAt b (o + 1304 + 2 * j) 2) (BitVec.ofNat 8 (leAt b (o + 1336 + j) 1))
      let win := BitVec.ofNat 64 (leAt b (o + 8) 8)
      for i in List.range window do
        if t.mem (win + BitVec.ofNat 64 i) != some want[i]! then return ("DIFFERENT memory", hex)
      let kind := if word / 2 ^ 26 = 27 then (if word / 2 ^ 22 % 2 = 1 then "ldp" else "stp") else if word / 2 ^ 22 % 2 = 1 then "ldr" else "str"
      let mode := if word / 2 ^ 26 = 27 then s!"pair mode {word / 2 ^ 23 % 4}"
        else if word / 2 ^ 24 % 2 = 1 then "scaled" else if word / 2 ^ 21 % 2 = 1 then "register" else s!"imm9 mode {word / 1024 % 4}"
      return (s!"same {kind} {mode}", hex)

end A64Run.FloatMemTest

open A64Run.FloatMemTest in
def main (argv : List String) : IO UInt32 := do
  let plant := argv.headD ""
  let input ← IO.getStdin
  let mut data := ByteArray.empty
  let mut counts : List (String × Nat × String) := []
  let mut total := 0
  let mut different := 0
  let mut going := true
  while going do
    let more ← input.read (USize.ofNat (size * 512))
    if more.isEmpty then going := false
    data := data ++ more
    let n := data.size / size
    for i in List.range n do
      let (k, w) := judge plant data (i * size)
      total := total + 1
      if k.startsWith "DIFFERENT" then different := different + 1
      counts := match counts.find? (·.1 == k) with
        | some (_, c, x) => (k, c + 1, x) :: counts.filter (·.1 != k)
        | none => (k, 1, w) :: counts
    data := data.extract (n * size) data.size
  for (k, c, w) in counts.mergeSort (fun a b => a.1 ≤ b.1) do IO.println s!"{k}: {c} (first {w})"
  IO.println s!"left over bytes {data.size}"
  IO.println s!"total {total} different {different}"
  return if different == 0 && total != 0 && data.size == 0 then 0 else 1

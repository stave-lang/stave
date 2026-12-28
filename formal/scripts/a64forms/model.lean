import A64Run.Spec

open A64 A64Run

def hex (s : String) : Nat :=
  s.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

def pattern (a : BitVec 64) : BitVec 8 := (a * 37#64 + (a >>> 8) * 11#64 + 5#64).setWidth 8

def code (w : BitVec 32) (rest : BitVec 64 → Option (BitVec 8)) : BitVec 64 → Option (BitVec 8) := fun a =>
  if a.toNat < 4 then some ((w >>> (8 * a.toNat)).setWidth 8) else rest a

def same (what : String) (ok : Bool) (l : String) : Except String Unit :=
  if ok then .ok () else .error s!"{what}: {l}"

def bytesFrom (s : List Char) : List (BitVec 8) :=
  match s with
  | a :: b :: t => BitVec.ofNat 8 (hex (String.ofList [a, b])) :: bytesFrom t
  | _ => []

def one (l : String) : Except String Unit := do
  let f := l.splitOn " "
  let w := BitVec.ofNat 32 (hex (f.getD 1 ""))
  let rd := w.extractLsb' 0 5
  let rn := w.extractLsb' 5 5
  match f with
  | ["i", _, a, b, k, r, k'] =>
    let rm := w.extractLsb' 16 5
    let s : State := { State.empty with
      gprs := fun i => if i.val = rn.toNat then BitVec.ofNat 64 (hex a) else if i.val = rm.toNat then BitVec.ofNat 64 (hex b) else 0#64
      nzcv := Nzcv.ofBitVec (BitVec.ofNat 4 (hex k)), mem := code w fun _ => none }
    let some t := next1 s | throw s!"no step: {l}"
    same "result" (rd = 31#5 || t.readGpr rd .x = BitVec.ofNat 64 (hex r)) l
    same "flags" (t.nzcv.toBitVec = BitVec.ofNat 4 (hex k')) l
  | ["m", _, v] =>
    let s : State := { State.empty with mem := code w fun _ => none, vregs := fun _ => 1#128 }
    let some t := next1 s | throw s!"no step: {l}"
    same "constant" (vreg t rd = BitVec.ofNat 128 (hex v)) l
    same "other vector register" (vreg t (rd + 1#5) = 1#128) l
  | ["v", _, v, v'] =>
    let s : State := { State.empty with mem := code w fun _ => none, vregs := fun i => if i.val = rn.toNat then BitVec.ofNat 128 (hex v) else 1#128 }
    let some t := next1 s | throw s!"no step: {l}"
    same "result" (vreg t rd = BitVec.ofNat 128 (hex v')) l
    same "other vector register" (rd + 1#5 = rn || vreg t (rd + 1#5) = 1#128) l
  | ["l", _, v, v2, v'] =>
    let rm := w.extractLsb' 16 5
    let s : State := { State.empty with
      mem := code w fun _ => none
      vregs := fun i => if i.val = rn.toNat then BitVec.ofNat 128 (hex v) else if i.val = rm.toNat then BitVec.ofNat 128 (hex v2) else 1#128 }
    let some t := next1 s | throw s!"no step: {l}"
    same "result" (vreg t rd = BitVec.ofNat 128 (hex v')) l
  | ["d", _, a, v'] =>
    let s : State := { State.empty with
      gprs := fun i => if i.val = rn.toNat then BitVec.ofNat 64 (hex a) else 0#64
      mem := code w fun _ => none
      vregs := fun _ => 1#128 }
    let some t := next1 s | throw s!"no step: {l}"
    same "result" (vreg t rd = BitVec.ofNat 128 (hex v')) l
    same "other vector register" (vreg t (rd + 1#5) = 1#128) l
  | ["q", _, a, v'] =>
    let base := BitVec.ofNat 64 (hex a)
    let s : State := { State.empty with
      gprs := fun i => if i.val = rn.toNat then base else 0#64
      mem := code w fun a => some (pattern a)
      vregs := fun _ => 1#128 }
    let some t := next1 s | throw s!"no step: {l}"
    same "result" (vreg t rd = BitVec.ofNat 128 (hex v')) l
    same "other vector register" (vreg t (rd + 1#5) = 1#128) l
  | ["s", _, a, v, v2, lo, bs] =>
    let rt2 := w.extractLsb' 10 5
    let base := BitVec.ofNat 64 (hex a)
    let s : State := { State.empty with
      gprs := fun i => if i.val = rn.toNat then base else 0#64
      mem := code w fun a => some (pattern a)
      vregs := fun i => if i.val = rd.toNat then BitVec.ofNat 128 (hex v) else if i.val = rt2.toNat then BitVec.ofNat 128 (hex v2) else 0#128 }
    let some t := next1 s | throw s!"no step: {l}"
    let lo := BitVec.ofNat 64 (hex lo)
    let bytes := bytesFrom bs.toList
    let shown := bytes.zipIdx.all fun (b, i) => t.mem (lo + BitVec.ofNat 64 i) = some b
    same "bytes written" shown l
    let some (.st rs q _ off) := decodeV w | throw s!"no store: {l}"
    let n := rs.length * (if q then 16 else 8)
    let at_ := (base + off - lo).toNat
    same "place" (at_ + n ≤ bytes.length) l
    let edge := (List.range 64).all fun i =>
      let x := base + off + BitVec.ofNat 64 i - 16#64
      (16 ≤ i && i < 16 + n) || t.mem x = some (pattern x)
    same "bytes beside" edge l
  | ["r", _, a, x, v, v', lo, bs] =>
    let base := BitVec.ofNat 64 (hex a)
    let rm := w.extractLsb' 16 5
    let s : State := { State.empty with
      gprs := fun i => if i.val = rn.toNat then base else if i.val = rm.toNat then BitVec.ofNat 64 (hex x) else if i.val = rd.toNat then BitVec.ofNat 64 (hex v) else 0#64
      mem := code w fun a => some (pattern a) }
    let some t := next1 s | throw s!"no step: {l}"
    same "base" (gpr t rn.toNat = base) l
    same "register" (gpr t rd.toNat = BitVec.ofNat 64 (hex v')) l
    if lo != "-" then
      let lo := BitVec.ofNat 64 (hex lo)
      same "bytes written" ((bytesFrom bs.toList).zipIdx.all fun (b, i) => t.mem (lo + BitVec.ofNat 64 i) = some b) l
  | ["p", _, a, v, a', v', lo, bs] =>
    let base := BitVec.ofNat 64 (hex a)
    let rt := rd
    let s : State := { State.empty with
      gprs := fun i => if i.val = rn.toNat then base else if i.val = rt.toNat then BitVec.ofNat 64 (hex v) else 0#64
      mem := code w fun a => some (pattern a) }
    let some t := next1 s | throw s!"no step: {l}"
    same "base" (gpr t rn.toNat = BitVec.ofNat 64 (hex a')) l
    same "register" (gpr t rt.toNat = BitVec.ofNat 64 (hex v')) l
    if lo == "-" then
      same "memory" ((List.range 64).all fun i =>
        let x := base + BitVec.ofNat 64 i - 32#64
        t.mem x = some (pattern x)) l
    else
      let lo := BitVec.ofNat 64 (hex lo)
      same "bytes written" ((bytesFrom bs.toList).zipIdx.all fun (b, i) => t.mem (lo + BitVec.ofNat 64 i) = some b) l
  | _ => throw s!"not read: {l}"

def main (argv : List String) : IO UInt32 := do
  let mut bad := 0
  let mut count : List (String × Nat) := []
  for l in (← IO.FS.lines (argv.headD "")) do
    let k := (l.take 1).toString
    count := match count.find? (·.1 == k) with
      | some (_, n) => (k, n + 1) :: count.filter (·.1 != k)
      | none => (k, 1) :: count
    if let .error e := one l then
      bad := bad + 1
      if bad ≤ 10 then IO.println s!"different, {e}"
  IO.println s!"cases {count}, different {bad}"
  return if bad == 0 && !count.isEmpty then 0 else 1

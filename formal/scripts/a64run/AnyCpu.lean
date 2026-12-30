import A64Run.Any
import Std.Data.HashSet

set_option autoImplicit false

open A64Run

def hex (s : String) : Nat :=
  s.foldl (fun n c => 16 * n + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

def next (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

def spaces : List (Nat × Nat) :=
  [(0x0e000000, 0x0e000000), (0x1e000000, 0x1e000000), (0x5e000000, 0x5e000000), (0x4e000000, 0x4e000000), (0x5ac00000, 0x7fe00000), (0x1ac00000, 0x7fe00000),
   (0x1a000000, 0x1fe00000), (0x3a000000, 0x3fe00000), (0xd503201f, 0xfffff01f), (0x1e200000, 0x7f200000), (0x0e200800, 0x9f3e0c00), (0x0e300800, 0x9f3e0c00),
   (0x5e200800, 0xdf3e0c00), (0x0f000400, 0x9f800400), (0x0f000000, 0x9f000400), (0x4e280800, 0xff3e0c00), (0x5e280800, 0xff3e0c00), (0xba000400, 0xffe07c10), (0x3a00080d, 0xffffbc1f)]

def waits (w : BitVec 32) : Bool := w == 0xd503205f#32 || w == 0xd503207f#32 || w &&& 0xffffffe0#32 == 0xd5031000#32 || w &&& 0xffffffe0#32 == 0xd5031020#32

def group (w : BitVec 32) : String :=
  match A64.decode w, A64Run.decodeDM w, A64Run.decodeV w, A64Run.decodeFp w with
  | some _, _, _, _ => "a64"
  | _, some _, _, _ => "mem"
  | _, _, some _, _ => "vec"
  | _, _, _, some _ => "fp"
  | _, _, _, _ => match decodeAny w with
    | some .hint => "hint"
    | some (.simd _) => "simd"
    | some (.reg _ _) => "reg"
    | some (.tab _) => "tab"
    | none => "-"

def newer (w : BitVec 32) : Bool :=
  w &&& 0x7ffff000#32 == 0x5ac01000#32 && w &&& 0xc00#32 != 0#32 || w &&& 0x7ffffc00#32 == 0x5ac02000#32 || w &&& 0x7fe0f000#32 == 0x1ac06000#32

def inside (d : Arm64.Dst) (gprs high vecs flags : Nat) : Bool :=
  match d with
  | .none => gprs == 0 && vecs == 0 && flags == 0
  | .vec r => gprs == 0 && flags == 0 && vecs &&& (1 <<< r.toNat) == vecs
  | .gpr r x => vecs == 0 && flags == 0 && gprs &&& (1 <<< r.toNat) == gprs && (x || r.toNat == 31 || high &&& (1 <<< r.toNat) == 0)
  | .flags => gprs == 0 && vecs == 0
  | .both r x => vecs == 0 && gprs &&& (1 <<< r.toNat) == gprs && (x || r.toNat == 31 || high &&& (1 <<< r.toNat) == 0)

def lanes : List (Nat × Nat) :=
  [(0x0f000400, 0x9ff80c00), (0x0f000400, 0x9f800400), (0x0e200400, 0x9f200400), (0x0e200000, 0x9f200c00), (0x0e200800, 0x9f3e0c00), (0x0e300800, 0x9f3e0c00), (0x0f000000, 0x9f000400),
   (0x0e000000, 0xbfe08c00), (0x5e200400, 0xdf200400), (0x5e200800, 0xdf3e0c00), (0x5e000400, 0xffe0fc00), (0x1e204000, 0xffa07c00), (0x1e200800, 0xffa00c00), (0x1f000000, 0xff800000)]

def isWide (w : BitVec 32) : Bool :=
  (A64.decode w).isNone && (A64Run.decodeDM w).isNone && (A64Run.decodeV w).isNone && (A64Run.decodeFp w).isNone && (Wide.wide w).isSome &&
    match decodeAny w with
    | some (.tab _) => true
    | _ => false

def main (argv : List String) : IO UInt32 := do
  match argv with
  | ["words", n] =>
    let mut s : UInt64 := 0x2545f4914f6cdd1d
    let mut left := n.toNat!
    let mut k := 0
    while left > 0 do
      s := next s
      let (base, mask) := spaces[k % spaces.length]!
      k := k + 1
      let w := BitVec.ofNat 32 (((s >>> 16).toNat % 2 ^ 32 &&& (mask ^^^ 0xffffffff)) ||| base)
      if !waits w && (effOf w).isSome then
        IO.println (String.ofList (Nat.toDigits 16 w.toNat))
        left := left - 1
    return 0
  | ["check", file] =>
    let mut all := 0
    let mut bad := 0
    let mut ill := 0
    let mut signs := 0
    let mut by_ : List (String × Nat × Nat) := []
    for l in ← IO.FS.lines file do
      match (l.splitOn " ").map hex with
      | [w, stop, gprs, high, vecs, flags] =>
        let w := BitVec.ofNat 32 w
        all := all + 1
        let g := group w
        let (n, m) := (by_.lookup g).getD (0, 0)
        by_ := (g, n + 1, m + if stop != 0 then 1 else 0) :: by_.filter (·.1 != g)
        if pacHint w then signs := signs + 1
        else if stop != 0 then
          ill := ill + 1
          if !newer w then
            bad := bad + 1
            IO.println s!"stops {l}"
        else match effOf w with
          | some d => if !inside d gprs high vecs flags then
              bad := bad + 1
              IO.println s!"differs {l} {repr d}"
          | none =>
            bad := bad + 1
            IO.println s!"no effect {l}"
      | _ => bad := bad + 1
    IO.println s!"words {all}, signing hints {signs}, newer than this processor {ill}, bad {bad}"
    for (g, n, m) in by_ do IO.println s!"{g}: {n}, stopped {m}"
    return if bad == 0 && all != 0 && by_.all (fun (_, n, m) => 2 * m < n) then 0 else 1
  | ["plant", file] =>
    let mut k := 0
    for l in ← IO.FS.lines file do
      k := k + 1
      match (l.splitOn " ").map hex with
      | [w, stop, gprs, high, vecs, flags] =>
        let to := (List.range 31).find? fun r => (effOf (BitVec.ofNat 32 w)).any fun d => !inside d (gprs ||| 1 <<< r) high vecs flags
        match k % 100 == 1 && stop == 0 && !pacHint (BitVec.ofNat 32 w), to with
        | true, some r =>
          let h (n : Nat) := String.ofList (Nat.toDigits 16 n)
          IO.println s!"{h w} {h stop} {h (gprs ||| 1 <<< r)} {h high} {h vecs} {flags}"
        | _, _ => IO.println l
      | _ => IO.println l
    return 0
  | ["exact", n] =>
    let mut s : UInt64 := 0x9e3779b97f4a7c15
    let mut left := n.toNat!
    let mut k := 0
    while left > 0 do
      s := next s
      let (base, mask) := lanes[k % lanes.length]!
      k := k + 1
      let w := BitVec.ofNat 32 (((s >>> 16).toNat % 2 ^ 32 &&& (mask ^^^ 0xffffffff)) ||| base)
      if isWide w then
        IO.println (String.ofList (Nat.toDigits 16 w.toNat))
        left := left - 1
    return 0
  | ["compare", file] =>
    let mut all := 0
    let mut bad := 0
    let mut stops := 0
    let mut forms : Std.HashSet UInt32 := {}
    for l in ← IO.FS.lines file do
      match l.splitOn " " with
      | [_, "stop"] => stops := stops + 1
      | w :: rest => match rest.map hex with
        | [d1, d0, n1, n0, m1, m0, a1, a0, o1, o0, p1, p0, q1, q0, r1, r0] =>
          let w := BitVec.ofNat 32 (hex w)
          all := all + 1
          forms := forms.insert (w &&& 0xff20fc00#32).toNat.toUInt32
          let file (r : Nat) : BitVec 128 :=
            let p (h l : Nat) : BitVec 128 := BitVec.ofNat 128 (h * 2 ^ 64 + l)
            if r == (w.extractLsb' 0 5).toNat then p d1 d0 else if r == (w.extractLsb' 5 5).toNat then p n1 n0
            else if r == (if w &&& 0x9fc00400#32 == 0x0f400000#32 then (w.extractLsb' 16 4).toNat else (w.extractLsb' 16 5).toNat) then p m1 m0
            else if r == (w.extractLsb' 10 5).toNat then p a1 a0
            else if r == ((w.extractLsb' 5 5).toNat + 1) % 32 then p o1 o0 else if r == ((w.extractLsb' 5 5).toNat + 2) % 32 then p p1 p0
            else if r == ((w.extractLsb' 5 5).toNat + 3) % 32 then p q1 q0 else 0
          if ((Wide.wide w).map fun f => (f file).toNat) != some (r1 * 2 ^ 64 + r0) then
            bad := bad + 1
            if bad ≤ 40 then IO.println s!"differs {l} model {((Wide.wide w).map fun f => f file).getD 0}"
        | _ => bad := bad + 1
      | [] => bad := bad + 1
    IO.println s!"results {all}, forms {forms.size}, stopped {stops}, bad {bad}"
    return if bad == 0 && all != 0 && stops == 0 then 0 else 1
  | ["bend", file] =>
    let mut k := 0
    for l in ← IO.FS.lines file do
      k := k + 1
      match l.splitOn " " with
      | [w, d1, d0, n1, n0, m1, m0, a1, a0, o1, o0, p1, p0, q1, q0, r1, r0] =>
        if k % 100 == 1 then IO.println (" ".intercalate [w, d1, d0, n1, n0, m1, m0, a1, a0, o1, o0, p1, p0, q1, q0, r1, String.ofList (Nat.toDigits 16 (hex r0 ^^^ 1 <<< (k / 100 % 32)))])
        else IO.println l
      | _ => IO.println l
    return 0
  | _ =>
    IO.eprintln "usage: AnyCpu.lean words N | check FILE | plant FILE | exact N | compare FILE | bend FILE"
    return 2

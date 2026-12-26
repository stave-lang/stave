import IrRun.Exec
set_option autoImplicit false

namespace Ir

structure Opened where
  data : ByteArray
  pos : Nat
  dir : Bool

structure Host where
  out : IO.Ref ByteArray
  err : IO.Ref ByteArray
  note : IO.Ref String
  heap : IO.Ref Nat
  clock : IO.Ref Nat
  calls : IO.Ref (List Nat)
  fds : IO.Ref (Array (Option Opened))
  fill : UInt8
  avx : Bool
  files : Bool

def Host.new (heap : Nat) (fill : UInt8) (avx files : Bool) : IO Host := do
  return ⟨← IO.mkRef .empty, ← IO.mkRef .empty, ← IO.mkRef "", ← IO.mkRef heap, ← IO.mkRef 0, ← IO.mkRef [], ← IO.mkRef #[], fill, avx, files⟩

def Host.read (h : Host) (m : Mem) (a : Word) (n : Nat) : IO (Option (List UInt8)) := do
  match m.reach a n false with
  | none => return some ((m.raw a fun _ => h.fill).at 0 n)
  | some _ => h.note.set s!"the outside reads {n} bytes at {a.toNat} that are not live"; return none

def Host.fresh (h : Host) (n : Nat) : IO Nat := do
  let a ← h.heap.get
  h.heap.set (a + (n + 4095) / 4096 * 4096 + 4096)
  return a

def answered (z : Int) (seen : List UInt8 := []) (does : List Do := []) : Option Reply :=
  some ⟨bytes 8 (z % 2 ^ 64).toNat, seen, does⟩

def cpuLeaf (avx : Bool) (leaf sub : Nat) : List Nat :=
  if leaf == 0 then [7, 0x756e6547, 0x6c65746e, 0x49656e69]
  else if leaf == 1 then
    [0xa0655, 0, 2 ^ 0 + 2 ^ 1 + 2 ^ 9 + 2 ^ 19 + 2 ^ 20 + 2 ^ 23 + (if avx then 2 ^ 12 + 2 ^ 26 + 2 ^ 27 + 2 ^ 28 + 2 ^ 29 else 0), 0]
  else if leaf == 7 && sub == 0 then [0, if avx then 2 ^ 3 + 2 ^ 5 + 2 ^ 8 else 0, 0, 0]
  else if leaf == 0x80000000 then [0x80000008, 0, 0, 0]
  else if leaf == 0x80000001 then [0, 0, if avx then 2 ^ 5 else 0, 0]
  else [0, 0, 0, 0]

def Mem.text (m : Mem) (a : Word) : Nat → Option (List UInt8)
  | 0 => none
  | n + 1 => match m.byte a with
    | none => none
    | some 0 => some [0]
    | some b => (m.text (a + 1) n).map (b :: ·)

def dirEntry (name : String) (dir : Bool) : ByteArray :=
  let bs := name.toUTF8.toList
  let n := (19 + bs.length + 1 + 7) / 8 * 8
  ⟨(bytes 8 1 ++ bytes 8 0 ++ bytes 2 n ++ [if dir then 4 else 8] ++ bs ++ List.replicate (n - 19 - bs.length) 0).toArray⟩

def entriesFit (d : ByteArray) (room : Nat) : Nat → Nat → Nat
  | 0, at_ => at_
  | k + 1, at_ =>
    let n := (d.get! (at_ + 16)).toNat + 256 * (d.get! (at_ + 17)).toNat
    if at_ + 18 ≤ d.size && at_ + n ≤ room then entriesFit d room k (at_ + n) else at_

def Host.open (h : Host) (p : List UInt8) : IO Int := do
  let some s := String.fromUTF8? ⟨p.dropLast.toArray⟩ | return -2
  if !(← System.FilePath.pathExists s) then return -2
  let dir ← System.FilePath.isDir s
  let data ← if dir then (← System.FilePath.readDir s).foldlM (fun b e => do
      return b ++ dirEntry e.fileName (← e.path.isDir)) .empty else IO.FS.readBinFile s
  h.fds.modifyGet fun a => (a.size + 3, a.push (some ⟨data, 0, dir⟩))

def Host.fd (h : Host) (n : Nat) : IO (Option Opened) := do
  let a ← h.fds.get
  return if n < 3 then none else (a[n - 3]?).join

def Host.setFd (h : Host) (n : Nat) (f : Option Opened) : IO Unit := h.fds.modify fun a => a.setIfInBounds (n - 3) f

def statOf (f : Opened) : List UInt8 :=
  List.replicate 24 0 ++ bytes 4 (if f.dir then 0o40755 else 0o100644) ++ List.replicate 20 0 ++ bytes 8 f.data.size ++
    bytes 8 4096 ++ bytes 8 0 ++ List.replicate 72 0

def Host.syscall (h : Host) (m : Mem) (nr : Nat) (a : Nat → Word) : IO (Option Reply) := do
  let n := fun k => (a k).toNat
  let record := fun k (bs : List UInt8) => if a k = 0 then answered 0 else answered 0 [] [.put (a k) bs]
  match nr with
  | 1 => do
    match ← h.read m (a 2) (n 3) with
    | none => return none
    | some bs =>
      let to := if n 1 == 1 then some h.out else if n 1 == 2 then some h.err else none
      match to with
      | some r => r.modify fun b => bs.foldl ByteArray.push b; return answered bs.length bs
      | none => return if (← h.fd (n 1)).isSome then none else answered (-9) bs
  | 0 => do
    if n 1 == 0 then return answered 0
    let some f ← h.fd (n 1) | return none
    let bs := f.data.extract f.pos (f.pos + n 3)
    h.setFd (n 1) (some { f with pos := f.pos + bs.size })
    return answered bs.size [] (if bs.size = 0 then [] else [.put (a 2) bs.toList])
  | 17 => do
    let some f ← h.fd (n 1) | return none
    let bs := f.data.extract (n 4) (n 4 + n 3)
    return answered bs.size [] (if bs.size = 0 then [] else [.put (a 2) bs.toList])
  | 217 => do
    let some f ← h.fd (n 1) | return none
    let to := entriesFit f.data (min f.data.size (f.pos + n 3)) f.data.size f.pos
    let bs := f.data.extract f.pos to
    h.setFd (n 1) (some { f with pos := to })
    return answered bs.size [] (if bs.size = 0 then [] else [.put (a 2) bs.toList])
  | 3 => do
    let some _ ← h.fd (n 1) | return none
    h.setFd (n 1) none
    return answered 0
  | 5 => do
    let some f ← h.fd (n 1) | return none
    return record 2 (statOf f)
  | 8 => do
    let some f ← h.fd (n 1) | return none
    let to := if n 3 == 0 then n 2 else if n 3 == 1 then f.pos + n 2 else f.data.size + n 2
    h.setFd (n 1) (some { f with pos := to % 2 ^ 64 })
    return answered (to % 2 ^ 64 : Nat)
  | 9 => do
    if 2 ^ 46 ≤ n 2 then return answered (-12)
    let b ← h.fresh (n 2)
    return answered b [] [.map (BitVec.ofNat 64 b) (n 2)]
  | 11 => return answered 0 [] [.unmap (a 1) (Linux.pages (n 2))]
  | 25 => do
    if 0 < n 3 && n 3 ≤ n 2 then return answered (a 1).toInt [] (Linux.tail (a 1) (n 2) (n 3))
    if 2 ^ 46 ≤ n 3 then return answered (-12)
    let b ← h.fresh (n 3)
    let w := BitVec.ofNat 64 b
    return answered b [] [.map w (n 3), .copy w (a 1) (min (n 2) (n 3)), .unmap (a 1) (Linux.pages (n 2))]
  | 10 | 28 | 24 => return answered 0
  | 267 => return (m.text (a 2) 4097).bind fun p => answered (-2) p
  | 257 => do
    if n 3 % 4 != 0 || n 3 / 64 % 2 == 1 then return none
    let some p := m.text (a 2) 4097 | return none
    if h.files && (p.head? == some 47 || (a 1).toInt == -100 || n 1 % 2 ^ 32 == 2 ^ 32 - 100) then
      return answered (← h.open p) p
    return answered (-2) p
  | 228 => do
    let t ← h.clock.modifyGet fun t => (t, t + 1000)
    return record 2 (bytes 8 (1700000000 + t / 1000000000) ++ bytes 8 (t % 1000000000))
  | 13 => return record 3 (List.replicate 32 0)
  | 14 => return record 3 (List.replicate 8 0)
  | 131 => return record 2 (List.replicate 24 0)
  | 204 => return answered 8 [] [.put (a 3) [1, 0, 0, 0, 0, 0, 0, 0]]
  | 158 => return answered 0 [] [.thread (a 2)]
  | 318 => return answered (n 2) [] [.put (a 1) ((List.range (n 2)).map fun i => UInt8.ofNat (i * 37 + 11))]
  | 39 | 186 => return answered 4242
  | 202 => return if n 2 % 128 == 1 then answered 0 else none
  | _ => return none

def Host.answer (h : Host) (o : Ask) (as : List Val) (m : Mem) : IO (Option Reply) := do
  let a := fun k => (as.getD k (.int 0)).word
  let old := fun w (f : List UInt8 → List Do) => do
    match ← h.read m (a 0) w with
    | none => return none
    | some r => match m.reach (a 0) w true with
      | none => return some ⟨r, [], f r⟩
      | some _ => h.note.set "an atomic on bytes that are not writable"; return none
  match o with
  | .extern _ => return none
  | .sys o => match o with
    | .syscall0 | .syscall1 | .syscall2 | .syscall3 | .syscall4 | .syscall5 | .syscall6 => do
      let nr := (a 0).toNat
      let r ← h.syscall m nr a
      if r.isNone then
        if (← h.note.get) == "" && nr != 231 && nr != 60 then h.note.set s!"no answer for system call {nr}"
      return r
    | .atomicLoadU32 => old 4 fun _ => []
    | .atomicLoadU64 => old 8 fun _ => []
    | .atomicXchgU32 => old 4 fun _ => [.put (a 0) (bytes 4 (a 1).toNat)]
    | .atomicXchgU64 => old 8 fun _ => [.put (a 0) (bytes 8 (a 1).toNat)]
    | .atomicAddU32 => old 4 fun r => [.put (a 0) (bytes 4 (nat r + (a 1).toNat))]
    | .atomicAddU64 => old 8 fun r => [.put (a 0) (bytes 8 (nat r + (a 1).toNat))]
    | .atomicCasU32 => old 4 fun r => if nat r = (a 1).toNat then [.put (a 0) (bytes 4 (a 2).toNat)] else []
    | .atomicCasU64 => old 8 fun r => if nat r = (a 1).toNat then [.put (a 0) (bytes 8 (a 2).toNat)] else []
    | .cpuid => return some ⟨(cpuLeaf h.avx (a 0).toNat (a 1).toNat).flatMap (bytes 4), [], []⟩
    | .xgetbv => return some ⟨bytes 8 7, [], []⟩
    | .linkDynamic | .dlError | .dlOpen | .dlSym => return some ⟨bytes 8 0, [], []⟩
    | .eretTrap | .brkImm => h.note.set s!"non-returning bare-metal HAL operation {repr o}"; return none
    | o =>
      if o.isHal then h.note.set s!"unsupported bare-metal HAL operation {repr o}"; return none
      else h.note.set s!"no answer for {repr o}"; return none

end Ir

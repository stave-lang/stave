import IrRun.Effect
set_option autoImplicit false

namespace Ir.Linux

def signed (r : List UInt8) : Int := (IT.mk true 64).wrap (nat r)

def fails (ret : Int) (ds : List Do) : Bool := decide (-4095 ≤ ret) && decide (ret < 0) && ds == []

def quiet (ret : Int) (ds : List Do) : Bool := decide (-4095 ≤ ret) && ds == []

def put (a : Word) (n : Nat) : List Do → Bool
  | [.put b bs] => a == b && bs.length == n
  | _ => false

def fills (a len : Word) (ret : Int) (ds : List Do) : Bool :=
  fails ret ds || (decide (0 ≤ ret) && decide (ret ≤ len.toNat) && (put a ret.toNat ds || ret == 0 && ds == []))

def record (a : Word) (n : Nat) (ret : Int) (ds : List Do) : Bool :=
  if a = 0 then quiet ret ds else fails ret ds || (decide (0 ≤ ret) && put a n ds)

def isPath (p : List UInt8) : Bool := p.getLast? == some 0 && !p.dropLast.contains 0

def firstPath (p : List UInt8) : List UInt8 := p.take ((p.takeWhile (· != 0)).length + 1)

def pages (n : Nat) : Nat := (n + 4095) / 4096 * 4096

def tail (a : Word) (old new : Nat) : List Do :=
  if pages new < pages old then [.unmap (a + BitVec.ofNat 64 (pages new)) (pages old - pages new)] else []

def calls (nr : Nat) (a : Nat → Word) (ret : Int) (seen : List UInt8) (ds : List Do) : Bool :=
  match nr with
  | 0 | 17 | 217 => seen == [] && fills (a 2) (a 3) ret ds
  | 318 => seen == [] && fills (a 1) (a 2) ret ds
  | 267 => isPath seen && fills (a 3) (a 4) ret ds
  | 1 | 18 => seen.length == (a 3).toNat && decide (ret ≤ seen.length) && quiet ret ds
  | 257 | 263 | 258 | 80 | 319 | 280 => isPath seen && quiet ret ds
  | 59 => isPath seen && fails ret ds
  | 316 => isPath (firstPath seen) && isPath (seen.drop (firstPath seen).length) && quiet ret ds
  | 3 | 8 | 74 | 75 | 77 | 72 | 73 | 91 | 62 | 39 | 186 | 234 | 24 | 292 | 10 | 202 => seen == [] && quiet ret ds
  | 28 => seen == [] && a 3 != 4 && a 3 != 8 && quiet ret ds
  | 5 => seen == [] && record (a 2) 144 ret ds
  | 9 => seen == [] && (fails ret ds || a 1 == 0 && (a 4).toNat / 32 % 2 == 1 &&
      ds == [.map (BitVec.ofInt 64 ret) (a 2).toNat] && ret % 4096 == 0)
  | 11 => seen == [] && (fails ret ds || ret == 0 && ds == [.unmap (a 1) (pages (a 2).toNat)])
  | 25 => seen == [] && (fails ret ds ||
      ret == (a 1).toInt && decide ((a 3).toNat ≤ (a 2).toNat) && ds == tail (a 1) (a 2).toNat (a 3).toNat ||
      ret % 4096 == 0 &&
      ds == [.map (BitVec.ofInt 64 ret) (a 3).toNat, .copy (BitVec.ofInt 64 ret) (a 1) (min (a 2).toNat (a 3).toNat),
        .unmap (a 1) (pages (a 2).toNat)])
  | 228 => seen == [] && record (a 2) 16 ret ds
  | 13 => seen == [] && record (a 3) 32 ret ds
  | 14 => seen == [] && record (a 3) 8 ret ds
  | 131 => seen == [] && record (a 2) 24 ret ds
  | 204 => seen == [] && fills (a 3) (a 2) ret ds
  | 158 => seen == [] && (a 1 == 0x1002 || a 1 == 0x1001) && (fails ret ds || ret == 0 && ds == [.thread (a 2)])
  | 293 => seen == [] && record (a 1) 8 ret ds
  | 61 => seen == [] && record (a 2) 4 ret ds
  | 271 => seen == [] && record (a 1) (8 * (a 2).toNat) ret ds
  | 128 => seen == [] && quiet ret ds
  | _ => false

def reads (nr : Nat) (a : Nat → Word) (seen : List UInt8) : List (Word × List UInt8) :=
  match nr with
  | 1 | 18 | 257 | 263 | 258 | 280 | 267 => [(a 2, seen)]
  | 80 | 319 | 59 => [(a 1, seen)]
  | 316 => [(a 2, firstPath seen), (a 4, seen.drop (firstPath seen).length)]
  | _ => []

def swap (p : Word) (w : Nat) (r : List UInt8) (new : List UInt8) (seen : List UInt8) (ds : List Do) : Bool :=
  seen == [] && r.length == w && ds == [.put p new]

def isCall : Sys → Bool
  | .syscall0 | .syscall1 | .syscall2 | .syscall3 | .syscall4 | .syscall5 | .syscall6 => true
  | _ => false

def allowed (o : Ask) (as : List Val) (r seen : List UInt8) (ds : List Do) : Bool :=
  let a := fun k => (as.getD k (.int 0)).word
  match o with
  | .extern _ => false
  | .sys o => if isCall o then r.length == 8 && calls (a 0).toNat a (signed r) seen ds else match o with
    | .atomicLoadU32 => seen == [] && r.length == 4 && ds == []
    | .atomicLoadU64 => seen == [] && r.length == 8 && ds == []
    | .atomicXchgU32 => swap (a 0) 4 r (bytes 4 (a 1).toNat) seen ds
    | .atomicXchgU64 => swap (a 0) 8 r (bytes 8 (a 1).toNat) seen ds
    | .atomicAddU32 => swap (a 0) 4 r (bytes 4 (nat r + (a 1).toNat)) seen ds
    | .atomicAddU64 => swap (a 0) 8 r (bytes 8 (nat r + (a 1).toNat)) seen ds
    | .atomicCasU32 => if nat r = (a 1).toNat then swap (a 0) 4 r (bytes 4 (a 2).toNat) seen ds
        else seen == [] && r.length == 4 && ds == []
    | .atomicCasU64 => if nat r = (a 1).toNat then swap (a 0) 8 r (bytes 8 (a 2).toNat) seen ds
        else seen == [] && r.length == 8 && ds == []
    | .cpuid => seen == [] && r.length == 16 && ds == []
    | .xgetbv | .cpuBaseline => seen == [] && r.length == 8 && ds == []
    | .linkDynamic | .dlError | .dlOpen | .dlSym => seen == [] && r == bytes 8 0 && ds == []
    | _ => false

def claims (o : Ask) (as : List Val) (r seen : List UInt8) : List (Word × List UInt8) :=
  let a := fun k => (as.getD k (.int 0)).word
  match o with
  | .extern _ => []
  | .sys o => if isCall o then reads (a 0).toNat a seen else match o with
    | .atomicLoadU32 | .atomicLoadU64 | .atomicXchgU32 | .atomicXchgU64 | .atomicAddU32 | .atomicAddU64
    | .atomicCasU32 | .atomicCasU64 => [(a 0, r)]
    | _ => []

def answer (o : Ask) (as : List Val) (m : Mem) (r seen : List UInt8) (ds : List Do) : Option Mem :=
  if allowed o as r seen ds && (claims o as r seen).all (holds m) then Do.all m ds else none

def outside (o : Ask) (as : List Val) (m : Mem) (r seen : List UInt8) (m' : Mem) : Prop :=
  ∃ ds, answer o as m r seen ds = some m'

theorem outside_less {o : Ask} {as : List Val} {m : Mem} {r seen : List UInt8} {m' n : Mem}
    (h : outside o as m r seen m') (hl : n.Less m) : ∃ n', outside o as n r seen n' ∧ n'.Less m' := by
  obtain ⟨ds, h⟩ := h
  unfold answer at h
  split at h
  · rename_i hc
    obtain ⟨n', hn, hl'⟩ := Do.all_less hl h
    refine ⟨n', ⟨ds, ?_⟩, hl'⟩
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    unfold answer
    rw [ite_eq_left, hn]
    simp only [Bool.and_eq_true, List.all_eq_true]
    exact ⟨hc.1, fun c hm => holds_less hl (hc.2 c hm)⟩
  · cases h

theorem outside_slots {o : Ask} {as : List Val} {m : Mem} {r seen : List UInt8} {m' : Mem}
    (h : outside o as m r seen m') (x : Region) (hx : x.kind = .slot) : x ∈ m'.live ↔ x ∈ m.live := by
  obtain ⟨ds, h⟩ := h
  unfold answer at h
  split at h
  · exact Do.all_slots h x hx
  · cases h

theorem outside_ok {o : Ask} {as : List Val} {m : Mem} {r seen : List UInt8} {m' : Mem}
    (h : outside o as m r seen m') (hm : m.Ok) : m'.Ok := by
  obtain ⟨ds, h⟩ := h
  unfold answer at h
  split at h
  · exact Do.all_ok hm h
  · cases h

def world (F : Fixed) : World where
  toFixed := F
  outside := outside
  less := outside_less
  slots := outside_slots
  ok := outside_ok

def numbered (num : Nat → Nat) : Ask → List Val → List Val
  | .sys o, v :: vs => if isCall o then .int (num v.word.toNat) :: vs else v :: vs
  | _, as => as

def worldBy (num : Nat → Nat) (F : Fixed) : World where
  toFixed := F
  outside := fun o as => outside o (numbered num o as)
  less := outside_less
  slots := outside_slots
  ok := outside_ok

theorem exit_silent {as : List Val} {m : Mem} {r seen : List UInt8} {m' : Mem} {o : Sys} (ho : isCall o = true)
    (hn : (as.getD 0 (.int 0)).word = 231 ∨ (as.getD 0 (.int 0)).word = 60) : ¬ outside (.sys o) as m r seen m' := by
  rintro ⟨ds, h⟩
  unfold answer at h
  split at h
  · rename_i hc
    have ha := (Bool.and_eq_true _ _ ▸ hc).1
    simp only [allowed, ho, ite_true] at ha
    rcases hn with hn | hn <;> rw [hn] at ha <;> simp [calls] at ha
  · cases h

end Ir.Linux

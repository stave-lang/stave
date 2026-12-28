import Wasm.VecReach

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes

section

variable {most : Nat} {ls ls' st : List Value} {m : Memory}

def freeLoad (pre addr : List Instr) (src fp off d len : Nat) : List Part :=
  [.do_ (pre ++ (addr ++ ([.localSet src] ++ (frameCode fp off d ++ copyCode d src len))))]

def freeStore (pre addr : List Instr) (dst fp off a len : Nat) : List Part :=
  [.do_ (pre ++ (addr ++ ([.localSet dst] ++ (frameCode fp off a ++ copyCode dst a len))))]

theorem free_load {pre addr : List Instr} {src fp off d len p : Nat} {F pd : BitVec 32} (hp : line most pre ⟨ls, st, m⟩ = some ⟨ls', st, m⟩)
    (haddr : line most addr ⟨ls', st, m⟩ = some ⟨ls', .i32 (BitVec.ofNat 32 p) :: st, m⟩) (hin : p + len ≤ m.size) (hf : ls'[fp]? = some (.i32 F)) (hpd : pd = F + BitVec.ofNat 32 off)
    (hd : d < ls'.length) (hs : src < ls'.length) (hsd : src ≠ d) (hsf : src ≠ fp) (hms : m.size < 2 ^ 32) (hdm : pd.toNat + len ≤ m.size) :
    ∃ m', run most (freeLoad pre addr src fp off d len) ⟨ls, st, m⟩ = some ⟨(ls'.set src (.i32 (BitVec.ofNat 32 p))).set d (.i32 pd), st, m'⟩ ∧ m.Wrote m' pd.toNat (m.slice p len) := by
  obtain ⟨m', h1, h2⟩ := reach_load (most := most) (st := st) (m := m) (ts := []) (bs := []) (trap := []) (ls := ls') (ls' := ls') rfl (show Judged most st m ls' [] [] ls' from rfl)
    (fun _ => ⟨haddr, hin⟩) hf hpd hd hs hsd hsf hms hdm
  refine ⟨m', ?_, h2⟩
  rw [← h1]
  unfold freeLoad reachLoad
  rw [run_one, line_append, hp, Option.bind_some]
  exact (run_one ..).symm

theorem free_store {pre addr : List Instr} {dst fp off a len p : Nat} {F pa : BitVec 32} (hp : line most pre ⟨ls, st, m⟩ = some ⟨ls', st, m⟩)
    (haddr : line most addr ⟨ls', st, m⟩ = some ⟨ls', .i32 (BitVec.ofNat 32 p) :: st, m⟩) (hin : p + len ≤ m.size) (hf : ls'[fp]? = some (.i32 F)) (hpa : pa = F + BitVec.ofNat 32 off)
    (ha : a < ls'.length) (hs : dst < ls'.length) (hsa : dst ≠ a) (hsf : dst ≠ fp) (hms : m.size < 2 ^ 32) (ham : pa.toNat + len ≤ m.size) :
    ∃ m', run most (freeStore pre addr dst fp off a len) ⟨ls, st, m⟩ = some ⟨(ls'.set dst (.i32 (BitVec.ofNat 32 p))).set a (.i32 pa), st, m'⟩ ∧ m.Wrote m' p (m.slice pa.toNat len) := by
  obtain ⟨m', h1, h2⟩ := reach_store (most := most) (st := st) (m := m) (ts := []) (bs := []) (trap := []) (ls := ls') (ls' := ls') rfl (show Judged most st m ls' [] [] ls' from rfl)
    (fun _ => ⟨haddr, hin⟩) hf hpa ha hs hsa hsf hms ham
  refine ⟨m', ?_, h2⟩
  rw [← h1]
  unfold freeStore reachStore
  rw [run_one, line_append, hp, Option.bind_some]
  exact (run_one ..).symm

def baseLine (b q : Nat) : List Instr := [.localGet b, .cvt .wrap, .localSet q]
def baseIdx (b q i j : Nat) : List Instr := baseLine b q ++ [.localGet i, .localSet j]
def stillCode (q off : Nat) : List Instr := .localGet q :: if off = 0 then [] else [.i32Const (BitVec.ofNat 32 off), .intBin .i32 .add]

theorem base_put {b q : Nat} {ptr : BitVec 64} (hb : ls[b]? = some (.i64 ptr)) (hq : q < ls.length) :
    line most (baseLine b q) ⟨ls, st, m⟩ = some ⟨ls.set q (.i32 (BitVec.ofNat 32 ptr.toNat)), st, m⟩ := by
  show line most ([.localGet b, .cvt .wrap] ++ [.localSet q]) _ = _
  rw [line_append, wrapped hb, Option.bind_some, line_set hq]

theorem base_idx {b q i j : Nat} {ptr v : BitVec 64} (hb : ls[b]? = some (.i64 ptr)) (hi : ls[i]? = some (.i64 v)) (hq : q < ls.length) (hj : j < ls.length) (hqi : q ≠ i) :
    line most (baseIdx b q i j) ⟨ls, st, m⟩ = some ⟨(ls.set q (.i32 (BitVec.ofNat 32 ptr.toNat))).set j (.i64 v), st, m⟩ := by
  unfold baseIdx
  rw [line_append, base_put hb hq, Option.bind_some,
    line_cons (line_get (c := ⟨ls.set q (.i32 (BitVec.ofNat 32 ptr.toNat)), st, m⟩) (by rw [List.getElem?_set_ne hqi]; exact hi)), line_set (by rw [List.length_set]; exact hj)]

theorem still_line {q p off : Nat} (hq : ls[q]? = some (.i32 (BitVec.ofNat 32 p))) :
    line most (stillCode q off) ⟨ls, st, m⟩ = some ⟨ls, .i32 (BitVec.ofNat 32 (p + off)) :: st, m⟩ := by
  unfold stillCode
  rw [line_cons (line_get (c := ⟨ls, st, m⟩) hq)]
  by_cases h : off = 0
  · rw [ite_eq_left h, h, Nat.add_zero]; rfl
  · rw [ite_eq_right h, BitVec.ofNat_add]; rfl

theorem freeLoad_plain {b q i j src fp off d k w : Nat} {ptr v len : BitVec 64} {F pd : BitVec 32} (hb : ls[b]? = some (.i64 ptr)) (hi : ls[i]? = some (.i64 v)) (hf : ls[fp]? = some (.i32 F))
    (hpd : pd = F + BitVec.ofNat 32 off) (hq : q < ls.length) (hj : j < ls.length) (hd : d < ls.length) (hs : src < ls.length) (hqi : q ≠ i) (hqj : q ≠ j) (hqf : q ≠ fp) (hjf : j ≠ fp) (hsd : src ≠ d) (hsf : src ≠ fp)
    (hv : v.toNat + k ≤ len.toNat) (hr : ptr.toNat + len.toNat * w ≤ m.size) (hms : m.size < 2 ^ 32) (hdm : pd.toNat + k * w ≤ m.size) :
    ∃ m' ls2, run most (freeLoad (baseIdx b q i j) (spotCode [.localGet q] [.localGet j, .cvt .wrap] w 0) src fp off d (k * w)) ⟨ls, st, m⟩ = some ⟨ls2, st, m'⟩ ∧
      ls2 = (((ls.set q (.i32 (BitVec.ofNat 32 ptr.toNat))).set j (.i64 v)).set src (.i32 (BitVec.ofNat 32 (ptr.toNat + v.toNat * w)))).set d (.i32 pd) ∧ m.Wrote m' pd.toNat (m.slice (ptr.toNat + v.toNat * w) (k * w)) := by
  have h3 : (v.toNat + k) * w ≤ len.toNat * w := Nat.mul_le_mul_right _ hv
  rw [Nat.add_mul] at h3
  have hl : ((ls.set q (.i32 (BitVec.ofNat 32 ptr.toNat))).set j (.i64 v)).length = ls.length := by simp only [List.length_set]
  obtain ⟨m', h1, h2⟩ := free_load (most := most) (st := st) (m := m) (len := k * w) (p := ptr.toNat + v.toNat * w + 0) (base_idx (most := most) (st := st) (m := m) hb hi hq hj hqi)
    (spot_line (off := 0) (line_get (c := ⟨_, st, m⟩) (by rw [List.getElem?_set_ne hqj.symm]; exact List.getElem?_set_self hq))
      fun st => wrapped (List.getElem?_set_self (by rw [List.length_set]; exact hj))) (by omega)
    (by rw [List.getElem?_set_ne hjf, List.getElem?_set_ne hqf]; exact hf) hpd (by rw [hl]; exact hd) (by rw [hl]; exact hs) hsd hsf hms hdm
  exact ⟨m', _, h1, rfl, h2⟩

theorem freeStore_plain {b q i j dst fp off a k w : Nat} {ptr v len : BitVec 64} {F pa : BitVec 32} (hb : ls[b]? = some (.i64 ptr)) (hi : ls[i]? = some (.i64 v)) (hf : ls[fp]? = some (.i32 F))
    (hpa : pa = F + BitVec.ofNat 32 off) (hq : q < ls.length) (hj : j < ls.length) (ha : a < ls.length) (hs : dst < ls.length) (hqi : q ≠ i) (hqj : q ≠ j) (hqf : q ≠ fp) (hjf : j ≠ fp) (hsa : dst ≠ a) (hsf : dst ≠ fp)
    (hv : v.toNat + k ≤ len.toNat) (hr : ptr.toNat + len.toNat * w ≤ m.size) (hms : m.size < 2 ^ 32) (ham : pa.toNat + k * w ≤ m.size) :
    ∃ m' ls2, run most (freeStore (baseIdx b q i j) (spotCode [.localGet q] [.localGet j, .cvt .wrap] w 0) dst fp off a (k * w)) ⟨ls, st, m⟩ = some ⟨ls2, st, m'⟩ ∧
      ls2 = (((ls.set q (.i32 (BitVec.ofNat 32 ptr.toNat))).set j (.i64 v)).set dst (.i32 (BitVec.ofNat 32 (ptr.toNat + v.toNat * w)))).set a (.i32 pa) ∧ m.Wrote m' (ptr.toNat + v.toNat * w) (m.slice pa.toNat (k * w)) := by
  have h3 : (v.toNat + k) * w ≤ len.toNat * w := Nat.mul_le_mul_right _ hv
  rw [Nat.add_mul] at h3
  have hl : ((ls.set q (.i32 (BitVec.ofNat 32 ptr.toNat))).set j (.i64 v)).length = ls.length := by simp only [List.length_set]
  obtain ⟨m', h1, h2⟩ := free_store (most := most) (st := st) (m := m) (len := k * w) (p := ptr.toNat + v.toNat * w + 0) (base_idx (most := most) (st := st) (m := m) hb hi hq hj hqi)
    (spot_line (off := 0) (line_get (c := ⟨_, st, m⟩) (by rw [List.getElem?_set_ne hqj.symm]; exact List.getElem?_set_self hq))
      fun st => wrapped (List.getElem?_set_self (by rw [List.length_set]; exact hj))) (by omega)
    (by rw [List.getElem?_set_ne hjf, List.getElem?_set_ne hqf]; exact hf) hpa (by rw [hl]; exact ha) (by rw [hl]; exact hs) hsa hsf hms ham
  exact ⟨m', _, h1, rfl, h2⟩

end

end Wasm.VecIr

import Wasm.VecPack

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes

section

variable {T : Ir.Types} {k kr km : Ir.Key} {g h : Bool} {sm : Shape} {most n : Nat} {ls st : List Value} {m : Memory}

def baseCode (b off src : Nat) : List Instr := [.localGet b, .cvt .wrap] ++ (if off = 0 then [] else [.i32Const (BitVec.ofNat 32 off), .intBin .i32 .add]) ++ [.localSet src]

theorem base_line {b off src : Nat} {p : BitVec 64} (hb : ls[b]? = some (.i64 p)) (hs : src < ls.length) :
    line most (baseCode b off src) ⟨ls, st, m⟩ = some ⟨ls.set src (.i32 (BitVec.ofNat 32 (p.toNat + off))), st, m⟩ := by
  unfold baseCode
  rw [line_append, line_append, wrapped hb, Option.bind_some]
  by_cases h : off = 0
  · subst h
    rw [ite_eq_left rfl, Nat.add_zero]
    exact line_set hs
  · rw [ite_eq_right h, line_cons (c' := ⟨ls, .i32 (BitVec.ofNat 32 off) :: .i32 (BitVec.ofNat 32 p.toNat) :: st, m⟩) rfl, BitVec.ofNat_add]
    exact line_set hs

def loadAt (i : BitVec 64) (b l src fp off d n w : Nat) (trap : List Instr) : List Part :=
  boundsCode (.i64Const i) l n trap ++ [.do_ (baseCode b (i.toNat * w) src ++ frameCode fp off d ++ copyCode d src (n * w))]

theorem loadAt_plain {i len ptr : BitVec 64} {F pd : BitVec 32} {b l src fp off d n w : Nat} {trap : List Instr} (ht : trap.all Instr.open_ = true)
    (hb : ls[b]? = some (.i64 ptr)) (hl : ls[l]? = some (.i64 len)) (hf : ls[fp]? = some (.i32 F)) (hpd : pd = F + BitVec.ofNat 32 off) (hd : d < ls.length) (hs : src < ls.length) (hsd : src ≠ d) (hsf : src ≠ fp) (hms : m.size < 2 ^ 32)
    (hr : ptr.toNat + len.toNat * w ≤ m.size) (hdm : pd.toNat + n * w ≤ m.size) (hn : n < 2 ^ 64) :
    if i.toNat + n ≤ len.toNat then ∃ ls' m', run most (loadAt i b l src fp off d n w trap) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧ ls' = (ls.set src (.i32 (BitVec.ofNat 32 (ptr.toNat + i.toNat * w)))).set d (.i32 pd) ∧
      m.Wrote m' pd.toNat (m.slice (ptr.toNat + i.toNat * w) (n * w))
    else Stops most (loadAt i b l src fp off d n w trap) ⟨ls, st, m⟩ trap := by
  have q := bounds_run (most := most) (st := st) (m := m) ht hn (word_const i) hl [.do_ (baseCode b (i.toNat * w) src ++ frameCode fp off d ++ copyCode d src (n * w))]
  by_cases h : i.toNat + n ≤ len.toNat
  · rw [ite_eq_left h] at q ⊢
    have hle : (i.toNat + n) * w ≤ len.toNat * w := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul] at hle
    have hp : (BitVec.ofNat 32 (ptr.toNat + i.toNat * w)).toNat = ptr.toNat + i.toNat * w := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨_, m.put pd.toNat (m.slice (ptr.toNat + i.toNat * w) (n * w)), ?_, rfl, m.put_wrote _ _⟩
    unfold loadAt
    rw [q, run_one, line_append, line_append, base_line hb hs, Option.bind_some,
      frame_line (by rw [List.getElem?_set_ne hsf]; exact hf) (by rw [List.length_set]; exact hd), Option.bind_some, ← hpd]
    have c := copy_line (most := most) (st := st) (m := m) (ls := (ls.set src (.i32 (BitVec.ofNat 32 (ptr.toNat + i.toNat * w)))).set d (.i32 pd)) (d := d) (a := src) (len := n * w) (pd := pd)
      (List.getElem?_set_self (by rw [List.length_set]; exact hd)) (by rw [List.getElem?_set_ne hsd.symm]; exact List.getElem?_set_self hs) (by omega) (by rw [hp]; omega) hdm
    rw [hp] at c; exact c
  · rw [ite_eq_right h] at q ⊢; exact q

def storeAt (i : BitVec 64) (b l dst fp off a n w : Nat) (trap : List Instr) : List Part :=
  boundsCode (.i64Const i) l n trap ++ [.do_ (baseCode b (i.toNat * w) dst ++ frameCode fp off a ++ copyCode dst a (n * w))]

theorem storeAt_plain {i len ptr : BitVec 64} {F pa : BitVec 32} {b l dst fp off a n w : Nat} {trap : List Instr} (ht : trap.all Instr.open_ = true)
    (hb : ls[b]? = some (.i64 ptr)) (hl : ls[l]? = some (.i64 len)) (hf : ls[fp]? = some (.i32 F)) (hpa : pa = F + BitVec.ofNat 32 off) (ha : a < ls.length) (hs : dst < ls.length) (hsa : dst ≠ a) (hsf : dst ≠ fp) (hms : m.size < 2 ^ 32)
    (hr : ptr.toNat + len.toNat * w ≤ m.size) (ham : pa.toNat + n * w ≤ m.size) (hn : n < 2 ^ 64) :
    if i.toNat + n ≤ len.toNat then ∃ ls' m', run most (storeAt i b l dst fp off a n w trap) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧ ls' = (ls.set dst (.i32 (BitVec.ofNat 32 (ptr.toNat + i.toNat * w)))).set a (.i32 pa) ∧
      m.Wrote m' (ptr.toNat + i.toNat * w) (m.slice pa.toNat (n * w))
    else Stops most (storeAt i b l dst fp off a n w trap) ⟨ls, st, m⟩ trap := by
  have q := bounds_run (most := most) (st := st) (m := m) ht hn (word_const i) hl [.do_ (baseCode b (i.toNat * w) dst ++ frameCode fp off a ++ copyCode dst a (n * w))]
  by_cases h : i.toNat + n ≤ len.toNat
  · rw [ite_eq_left h] at q ⊢
    have hle : (i.toNat + n) * w ≤ len.toNat * w := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul] at hle
    have hp : (BitVec.ofNat 32 (ptr.toNat + i.toNat * w)).toNat = ptr.toNat + i.toNat * w := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨_, m.put (ptr.toNat + i.toNat * w) (m.slice pa.toNat (n * w)), ?_, rfl, m.put_wrote _ _⟩
    unfold storeAt
    rw [q, run_one, line_append, line_append, base_line hb hs, Option.bind_some,
      frame_line (by rw [List.getElem?_set_ne hsf]; exact hf) (by rw [List.length_set]; exact ha), Option.bind_some, ← hpa]
    have c := copy_line (most := most) (st := st) (m := m) (ls := (ls.set dst (.i32 (BitVec.ofNat 32 (ptr.toNat + i.toNat * w)))).set a (.i32 pa)) (d := dst) (a := a) (len := n * w) (pa := pa)
      (by rw [List.getElem?_set_ne hsa.symm]; exact List.getElem?_set_self hs) (List.getElem?_set_self (by rw [List.length_set]; exact ha)) (by omega) ham (by rw [hp]; omega)
    rw [hp] at c; exact c
  · rw [ite_eq_right h] at q ⊢; exact q

theorem lane_toVec (hr : Ir.Soft.shape T kr = ⟨laneTy h sm, n⟩) (hm : Ir.Soft.shape T km = ⟨laneTy g sm, n⟩) {l : List UInt8} (hlen : l.length = n * sm.bytes) {p : Nat → Bool}
    (hfl : Flags sm.bytes n l p) : Ir.Soft.lane T .maskToVec [kr, km] [.bits l] = .ok l := by
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hr, hm, lanes_cell, laneTy_bytes]
  have e1 : ((List.range n).map (cell sm.bytes l)).map (fun x => x != 0) = (List.range n).map p := flags_on hfl
  rw [e1]
  refine congrArg Except.ok ?_
  rw [flags_row, laneTy_bytes, ← row_cells (bytes_pos sm) hlen]
  refine row_congr fun i hi => ?_
  rw [hfl i hi, flag, laneTy_bytes]

theorem toVec_plain {pa pd : BitVec 32} (hr : Ir.Soft.shape T kr = ⟨laneTy h sm, n⟩) (hm : Ir.Soft.shape T km = ⟨laneTy g sm, n⟩) {d a : Nat} (hd : ls[d]? = some (.i32 pd)) (ha : ls[a]? = some (.i32 pa))
    (hn : n * sm.bytes < 2 ^ 32) (h1 : pa.toNat + n * sm.bytes ≤ m.size) (h2 : pd.toNat + n * sm.bytes ≤ m.size) {p : Nat → Bool} (hfl : Flags sm.bytes n (m.slice pa.toNat (n * sm.bytes)) p) :
    ∃ m' bs, line most (copyCode d a (n * sm.bytes)) ⟨ls, st, m⟩ = some ⟨ls, st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T .maskToVec [kr, km] [.bits (m.slice pa.toNat (n * sm.bytes))] = .ok bs :=
  ⟨_, _, copy_line hd ha hn h1 h2, m.put_wrote _ _, lane_toVec hr hm (Memory.slice_len _ _ _) hfl⟩

end

end Wasm.VecIr

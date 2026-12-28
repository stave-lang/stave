import Wasm.VecShiftCheck

set_option autoImplicit false

namespace Wasm.VecIr

open Ir (TrapKind)

section

variable {most : Nat} {ls st : List Value} {m : Memory}

theorem orBools (p q : Bool) : line most [.intBin .i32 .or] ⟨ls, bool q :: bool p :: st, m⟩ = some ⟨ls, bool (p || q) :: st, m⟩ := by
  cases p <;> cases q <;> rfl

theorem past_test (len idx : BitVec 64) {k : Nat} (hk : k < 2 ^ 64) :
    (IntRel.ltU.eval len (BitVec.ofNat 64 k) || IntRel.gtU.eval idx (len - BitVec.ofNat 64 k)) = decide (¬ idx.toNat + k ≤ len.toNat) := by
  have hl := len.isLt
  have hi := idx.isLt
  have e1 : IntRel.ltU.eval len (BitVec.ofNat 64 k) = decide (len.toNat < k) := by
    rw [rel_num false (o := .lt) (r := .ltU) rfl]
    show decide ((len.toNat : Int) < ((BitVec.ofNat 64 k).toNat : Int)) = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
    exact decide_eq_decide.mpr Int.ofNat_lt
  have e2 : IntRel.gtU.eval idx (len - BitVec.ofNat 64 k) = decide ((len - BitVec.ofNat 64 k).toNat < idx.toNat) := by
    rw [rel_num false (o := .gt) (r := .gtU) rfl]
    exact decide_eq_decide.mpr Int.ofNat_lt
  rw [e1, e2, ← Bool.decide_or]
  refine decide_eq_decide.mpr ?_
  by_cases h : len.toNat < k
  · exact ⟨fun _ => by omega, fun _ => .inl h⟩
  · have e3 : (len - BitVec.ofNat 64 k).toNat = len.toNat - k := by
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
      rw [show 2 ^ 64 - k + len.toNat = 2 ^ 64 + (len.toNat - k) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [e3]
    constructor
    · rintro (h' | h') <;> omega
    · intro h'; right; omega

def boundsCode (idx : Instr) (l k : Nat) (trap : List Instr) : List Part :=
  [.do_ [.localGet l, .i64Const (BitVec.ofNat 64 k), .intRel .i64 .ltU, idx, .localGet l, .i64Const (BitVec.ofNat 64 k), .intBin .i64 .sub, .intRel .i64 .gtU, .intBin .i32 .or],
    .when_ trap]

theorem bounds_run {idx : Instr} {i len : BitVec 64} {l k : Nat} {trap : List Instr} (ht : trap.all Instr.open_ = true) (hk : k < 2 ^ 64)
    (hi : ∀ st m, line most [idx] ⟨ls, st, m⟩ = some ⟨ls, .i64 i :: st, m⟩) (hl : ls[l]? = some (.i64 len)) (ps : List Part) :
    if i.toNat + k ≤ len.toNat then run most (boundsCode idx l k trap ++ ps) ⟨ls, st, m⟩ = run most ps ⟨ls, st, m⟩ else Stops most (boundsCode idx l k trap ++ ps) ⟨ls, st, m⟩ trap := by
  have first : line most [.localGet l, .i64Const (BitVec.ofNat 64 k), .intRel .i64 .ltU, idx, .localGet l, .i64Const (BitVec.ofNat 64 k), .intBin .i64 .sub, .intRel .i64 .gtU, .intBin .i32 .or]
      ⟨ls, st, m⟩ = some ⟨ls, bool (decide (¬ i.toNat + k ≤ len.toNat)) :: st, m⟩ := by
    rw [← past_test len i hk, line_cons (line_get (c := ⟨ls, st, m⟩) hl), line_cons (c' := ⟨ls, .i64 (BitVec.ofNat 64 k) :: .i64 len :: st, m⟩) rfl,
      line_cons (c' := ⟨ls, bool (IntRel.ltU.eval len (BitVec.ofNat 64 k)) :: st, m⟩) rfl, line_cons (hi _ _), line_cons (line_get (c := ⟨ls, _, m⟩) hl),
      line_cons (c' := ⟨ls, .i64 (BitVec.ofNat 64 k) :: .i64 len :: .i64 i :: bool (IntRel.ltU.eval len (BitVec.ofNat 64 k)) :: st, m⟩) rfl,
      line_cons (c' := ⟨ls, .i64 (len - BitVec.ofNat 64 k) :: .i64 i :: bool (IntRel.ltU.eval len (BitVec.ofNat 64 k)) :: st, m⟩) rfl,
      line_cons (c' := ⟨ls, bool (IntRel.gtU.eval i (len - BitVec.ofNat 64 k)) :: bool (IntRel.ltU.eval len (BitVec.ofNat 64 k)) :: st, m⟩) rfl]
    exact orBools _ _
  by_cases h : i.toNat + k ≤ len.toNat
  · rw [ite_eq_left h]
    rw [decide_eq_false (fun q => q h)] at first
    exact run_pass first ht
  · rw [ite_eq_right h]
    obtain ⟨v, e, hv⟩ := bool_true (p := decide (¬ i.toNat + k ≤ len.toNat)) (decide_eq_true h)
    rw [e] at first
    exact Stops.at_ _ first rfl hv

def addrCode (base idx : List Instr) (b src : Nat) : List Instr := base ++ idx ++ scaleCode b ++ [.intBin .i32 .add, .localSet src]

theorem addr_line {base idx : List Instr} {p i b src : Nat} (hs : src < ls.length)
    (hb : ∀ st m, line most base ⟨ls, st, m⟩ = some ⟨ls, .i32 (BitVec.ofNat 32 p) :: st, m⟩) (hi : ∀ st m, line most idx ⟨ls, st, m⟩ = some ⟨ls, .i32 (BitVec.ofNat 32 i) :: st, m⟩) :
    line most (addrCode base idx b src) ⟨ls, st, m⟩ = some ⟨ls.set src (.i32 (BitVec.ofNat 32 (p + i * b))), st, m⟩ := by
  unfold addrCode
  rw [line_append, line_append, line_append, hb, Option.bind_some, hi, Option.bind_some, scale_line, Option.bind_some,
    line_cons (c' := ⟨ls, .i32 (BitVec.ofNat 32 p + BitVec.ofNat 32 (i * b)) :: st, m⟩) rfl, line_set hs, ← BitVec.ofNat_add]

theorem wrapped {x : Nat} {v : BitVec 64} (h : ls[x]? = some (.i64 v)) : line most [.localGet x, .cvt .wrap] ⟨ls, st, m⟩ = some ⟨ls, .i32 (BitVec.ofNat 32 v.toNat) :: st, m⟩ := by
  rw [line_cons (line_get (c := ⟨ls, st, m⟩) h)]
  have e : v.setWidth 32 = BitVec.ofNat 32 v.toNat := BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat])
  rw [← e]; rfl

theorem word_const (i : BitVec 64) : ∀ st m, line most [.i64Const i] ⟨ls, st, m⟩ = some ⟨ls, .i64 i :: st, m⟩ := fun _ _ => rfl

def frameCode (fp off d : Nat) : List Instr := [.localGet fp] ++ (if off = 0 then [] else [.i32Const (BitVec.ofNat 32 off), .intBin .i32 .add]) ++ [.localSet d]

theorem frame_line {fp off d : Nat} {F : BitVec 32} (hf : ls[fp]? = some (.i32 F)) (hd : d < ls.length) :
    line most (frameCode fp off d) ⟨ls, st, m⟩ = some ⟨ls.set d (.i32 (F + BitVec.ofNat 32 off)), st, m⟩ := by
  unfold frameCode
  rw [line_append, line_append, line_get (c := ⟨ls, st, m⟩) hf, Option.bind_some]
  by_cases h : off = 0
  · subst h
    rw [ite_eq_left rfl, show F + BitVec.ofNat 32 0 = F from BitVec.add_zero F]
    exact line_set hd
  · rw [ite_eq_right h, line_cons (c' := ⟨ls, .i32 (BitVec.ofNat 32 off) :: .i32 F :: st, m⟩) rfl]
    exact line_set hd

def loadCode (idx : Instr) (small : List Instr) (b l src fp off d n w : Nat) (trap : List Instr) : List Part :=
  boundsCode idx l n trap ++ [.do_ (addrCode [.localGet b, .cvt .wrap] small w src ++ frameCode fp off d ++ copyCode d src (n * w))]

theorem load_plain {idx : Instr} {small : List Instr} {i len ptr : BitVec 64} {F pd : BitVec 32} {b l src fp off d n w : Nat} {trap : List Instr} (ht : trap.all Instr.open_ = true)
    (hi : ∀ st m, line most [idx] ⟨ls, st, m⟩ = some ⟨ls, .i64 i :: st, m⟩) (hsm : ∀ st m, line most small ⟨ls, st, m⟩ = some ⟨ls, .i32 (BitVec.ofNat 32 i.toNat) :: st, m⟩)
    (hb : ls[b]? = some (.i64 ptr)) (hl : ls[l]? = some (.i64 len)) (hf : ls[fp]? = some (.i32 F)) (hpd : pd = F + BitVec.ofNat 32 off) (hd : d < ls.length) (hs : src < ls.length) (hsd : src ≠ d) (hsf : src ≠ fp) (hms : m.size < 2 ^ 32)
    (hr : ptr.toNat + len.toNat * w ≤ m.size) (hdm : pd.toNat + n * w ≤ m.size) (hn : n < 2 ^ 64) :
    if i.toNat + n ≤ len.toNat then ∃ ls' m', run most (loadCode idx small b l src fp off d n w trap) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧ ls' = (ls.set src (.i32 (BitVec.ofNat 32 (ptr.toNat + i.toNat * w)))).set d (.i32 pd) ∧
      m.Wrote m' pd.toNat (m.slice (ptr.toNat + i.toNat * w) (n * w))
    else Stops most (loadCode idx small b l src fp off d n w trap) ⟨ls, st, m⟩ trap := by
  have q := bounds_run (most := most) (st := st) (m := m) ht hn hi hl [.do_ (addrCode [.localGet b, .cvt .wrap] small w src ++ frameCode fp off d ++ copyCode d src (n * w))]
  by_cases h : i.toNat + n ≤ len.toNat
  · rw [ite_eq_left h] at q ⊢
    have hle : (i.toNat + n) * w ≤ len.toNat * w := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul] at hle
    have hp : (BitVec.ofNat 32 (ptr.toNat + i.toNat * w)).toNat = ptr.toNat + i.toNat * w := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨_, m.put pd.toNat (m.slice (ptr.toNat + i.toNat * w) (n * w)), ?_, rfl, ?_⟩
    · unfold loadCode
      rw [q, run_one, line_append, line_append, addr_line hs (fun st m => wrapped hb) hsm, Option.bind_some,
        frame_line (by rw [List.getElem?_set_ne hsf]; exact hf) (by rw [List.length_set]; exact hd), Option.bind_some, ← hpd]
      have c := copy_line (most := most) (st := st) (m := m) (ls := (ls.set src (.i32 (BitVec.ofNat 32 (ptr.toNat + i.toNat * w)))).set d (.i32 pd)) (d := d) (a := src) (len := n * w) (pd := pd)
        (List.getElem?_set_self (by rw [List.length_set]; exact hd)) (by rw [List.getElem?_set_ne hsd.symm]; exact List.getElem?_set_self hs) (by omega) (by rw [hp]; omega) hdm
      rw [hp] at c; exact c
    · have e := m.put_wrote pd.toNat (m.slice (ptr.toNat + i.toNat * w) (n * w))
      exact e
  · rw [ite_eq_right h] at q ⊢; exact q

def storeCode (idx : Instr) (small : List Instr) (b l dst fp off a n w : Nat) (trap : List Instr) : List Part :=
  boundsCode idx l n trap ++ [.do_ (addrCode [.localGet b, .cvt .wrap] small w dst ++ frameCode fp off a ++ copyCode dst a (n * w))]

theorem store_plain {idx : Instr} {small : List Instr} {i len ptr : BitVec 64} {F pa : BitVec 32} {b l dst fp off a n w : Nat} {trap : List Instr} (ht : trap.all Instr.open_ = true)
    (hi : ∀ st m, line most [idx] ⟨ls, st, m⟩ = some ⟨ls, .i64 i :: st, m⟩) (hsm : ∀ st m, line most small ⟨ls, st, m⟩ = some ⟨ls, .i32 (BitVec.ofNat 32 i.toNat) :: st, m⟩)
    (hb : ls[b]? = some (.i64 ptr)) (hl : ls[l]? = some (.i64 len)) (hf : ls[fp]? = some (.i32 F)) (hpa : pa = F + BitVec.ofNat 32 off) (ha : a < ls.length) (hs : dst < ls.length) (hsa : dst ≠ a) (hsf : dst ≠ fp) (hms : m.size < 2 ^ 32)
    (hr : ptr.toNat + len.toNat * w ≤ m.size) (ham : pa.toNat + n * w ≤ m.size) (hn : n < 2 ^ 64) :
    if i.toNat + n ≤ len.toNat then ∃ ls' m', run most (storeCode idx small b l dst fp off a n w trap) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧ ls' = (ls.set dst (.i32 (BitVec.ofNat 32 (ptr.toNat + i.toNat * w)))).set a (.i32 pa) ∧
      m.Wrote m' (ptr.toNat + i.toNat * w) (m.slice pa.toNat (n * w))
    else Stops most (storeCode idx small b l dst fp off a n w trap) ⟨ls, st, m⟩ trap := by
  have q := bounds_run (most := most) (st := st) (m := m) ht hn hi hl [.do_ (addrCode [.localGet b, .cvt .wrap] small w dst ++ frameCode fp off a ++ copyCode dst a (n * w))]
  by_cases h : i.toNat + n ≤ len.toNat
  · rw [ite_eq_left h] at q ⊢
    have hle : (i.toNat + n) * w ≤ len.toNat * w := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul] at hle
    have hp : (BitVec.ofNat 32 (ptr.toNat + i.toNat * w)).toNat = ptr.toNat + i.toNat * w := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨_, m.put (ptr.toNat + i.toNat * w) (m.slice pa.toNat (n * w)), ?_, rfl, m.put_wrote _ _⟩
    unfold storeCode
    rw [q, run_one, line_append, line_append, addr_line hs (fun st m => wrapped hb) hsm, Option.bind_some,
      frame_line (by rw [List.getElem?_set_ne hsf]; exact hf) (by rw [List.length_set]; exact ha), Option.bind_some, ← hpa]
    have c := copy_line (most := most) (st := st) (m := m) (ls := (ls.set dst (.i32 (BitVec.ofNat 32 (ptr.toNat + i.toNat * w)))).set a (.i32 pa)) (d := dst) (a := a) (len := n * w) (pa := pa)
      (by rw [List.getElem?_set_ne hsa.symm]; exact List.getElem?_set_self hs) (List.getElem?_set_self (by rw [List.length_set]; exact ha)) (by omega) ham (by rw [hp]; omega)
    rw [hp] at c; exact c
  · rw [ite_eq_right h] at q ⊢; exact q

end

end Wasm.VecIr

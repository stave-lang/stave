import Wasm.VecPick

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir (LaneOp TrapKind)
open Ir.Soft (El)

section

variable {R : Regs} {most N n : Nat} {pa pb pc pd : BitVec 32} {w : Value} {T : Ir.Types} {k kr ka kb : Ir.Key} {g : Bool} {s : Shape}
  {ls st : List Value} {m : Memory}

def scaleCode (b : Nat) : List Instr := if b = 1 then [] else [.i32Const (BitVec.ofNat 32 b), .intBin .i32 .mul]

theorem scale_line (b i : Nat) : line most (scaleCode b) ⟨ls, .i32 (BitVec.ofNat 32 i) :: st, m⟩ = some ⟨ls, .i32 (BitVec.ofNat 32 (i * b)) :: st, m⟩ := by
  unfold scaleCode
  by_cases hb : b = 1
  · subst hb; rw [ite_eq_left rfl, Nat.mul_one]; rfl
  · rw [ite_eq_right hb, line_cons (c' := ⟨ls, .i32 (BitVec.ofNat 32 b) :: .i32 (BitVec.ofNat 32 i) :: st, m⟩) rfl]
    exact line_do rfl (by simp only [plain, IntBin.eval, BitVec.ofNat_mul])

def reachCode (R : Regs) (q p b : Nat) : List Instr := [.localGet R.a, .localGet q, .cvt .wrap] ++ scaleCode b ++ [.intBin .i32 .add, .localSet p]

def clearCode (R : Regs) (zero : Instr) (so : StoreOp) (b ar j : Nat) : List Instr := [.localGet R.d, zero, .store so ⟨ar, j * b⟩]

def lookupLane (R : Regs) (q p : Nat) (gi : Bool) (si : Shape) (lo : LoadOp) (so : StoreOp) (zero : Instr) (b n ai al ar j : Nat) : List Part :=
  [.do_ ((laneIn R.b (laneLoad gi si) ai si.bytes j ++ extCode gi si) ++ [.localTee q, .i64Const (BitVec.ofNat 64 n), .intRel .i64 .ltU]),
    .either (reachCode R q p b ++ (laneIn p lo al b 0 ++ laneOut R so ar b j)) (clearCode R zero so b ar j)]

def Zero (zero : Instr) (so : StoreOp) : Prop :=
  zero.open_ = true ∧ ∃ v, (∀ (most : Nat) (ls st : List Value) (m : Memory), line most [zero] ⟨ls, st, m⟩ = some ⟨ls, v :: st, m⟩) ∧ so.number v = some 0

theorem zero_int (s : Shape) : Zero (constOf s 0) (laneStore s) := by
  cases s <;> exact ⟨rfl, _, fun _ _ _ _ => rfl, rfl⟩

theorem zero_f32 : Zero (.f32Const 0) .f32 := ⟨rfl, _, fun _ _ _ _ => rfl, rfl⟩
theorem zero_f64 : Zero (.f64Const 0) .f64 := ⟨rfl, _, fun _ _ _ _ => rfl, rfl⟩

theorem index_num (gi : Bool) (x : BitVec s.bits) (hn : n ≤ 128) :
    ((BitVec.ofInt 64 (num gi x)).toNat < n ↔ x.toNat < n) ∧ (x.toNat < n → (BitVec.ofInt 64 (num gi x)).toNat = x.toNat) := by
  have hx := x.isLt
  have hb : (128 : Nat) ≤ 2 ^ (s.bits - 1) := by cases s <;> decide
  have h2 : 2 * 2 ^ (s.bits - 1) = 2 ^ s.bits := by cases s <;> decide
  have h64 : 2 ^ s.bits ≤ 2 ^ 64 := by cases s <;> decide
  have pos : ∀ c : Nat, c < 2 ^ 64 → (BitVec.ofInt 64 (c : Int)).toNat = c := fun c hc => by
    rw [ofInt_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  cases gi
  · have e : num false x = (x.toNat : Int) := rfl
    rw [e, pos _ (by omega)]
    exact ⟨Iff.rfl, fun _ => rfl⟩
  · have e : num true x = x.toInt := rfl
    rw [e, BitVec.toInt_eq_toNat_cond]
    by_cases h : 2 * x.toNat < 2 ^ s.bits
    · rw [ite_eq_left h, pos _ (by omega)]
      exact ⟨Iff.rfl, fun _ => rfl⟩
    · rw [ite_eq_right h, BitVec.toNat_ofInt]
      have k : ((x.toNat : Int) - ((2 ^ s.bits : Nat) : Int)) % ((2 ^ 64 : Nat) : Int) = (x.toNat : Int) - ((2 ^ s.bits : Nat) : Int) + ((2 ^ 64 : Nat) : Int) := by
        rw [← Int.add_emod_right]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [k]
      constructor
      · constructor <;> intro h' <;> omega
      · intro h'; omega

theorem scale_open (b : Nat) : (scaleCode b).all Instr.open_ = true := by unfold scaleCode; split <;> rfl

theorem lookup_plain {e : El} {gi : Bool} {si : Shape} {lo : LoadOp} {so : StoreOp} {zero : Instr} (hc : Copies lo so e.bytes) (hz : Zero zero so) (hb0 : 0 < e.bytes)
    (hr : Ir.Soft.shape T kr = ⟨e, n⟩) (hk : Ir.Soft.shape T ka = ⟨e, n⟩) (hi : Ir.Soft.shape T kb = ⟨laneTy gi si, n⟩) (hf : Fits R N n) {q p : Nat → Nat} {ai al ar : Nat}
    (hq : ∀ j, j < n → Free R N (q j)) (hp : ∀ j, j < n → Free R N (p j)) (hn : n ≤ 128) (hms : m.size ≤ 2 ^ 32) (ha : Room m pa pd (n * e.bytes) (n * e.bytes)) (hb : Room m pb pd (n * si.bytes) (n * e.bytes))
    (hl : Held R N pa (.i32 pb) pd ls) :
    ∃ ls' m' bs, Held R N pa (.i32 pb) pd ls' ∧
      run most ((List.range n).flatMap fun j => lookupLane R (q j) (p j) gi si lo so zero e.bytes n ai al ar j) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T .vecLookup [kr, ka, kb] [.bits (m.slice pa.toNat (n * e.bytes)), .bits (m.slice pb.toNat (n * si.bytes))] = .ok bs := by
  let A := cell e.bytes (m.slice pa.toNat (n * e.bytes))
  let B := cell si.bytes (m.slice pb.toNat (n * si.bytes))
  let D := cell e.bytes (m.slice pd.toNat (n * e.bytes))
  let F := fun i => if B i < n then A (B i) else 0
  let I := fun (j : Nat) (ls : List Value) (m' : Memory) => Held R N pa (.i32 pb) pd ls ∧ m.Wrote m' pd.toNat (row n e.bytes fun i => if i < j then F i else D i)
  have step : ∀ j, (fun i => if i < j + 1 then F i else D i) = fun i => if i = j then F j else if i < j then F i else D i := by
    intro j; funext i
    by_cases h : i = j
    · subst h; simp
    · rw [ite_eq_right h]
      by_cases h1 : i < j
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
  obtain ⟨ls', m', ⟨h1, h2⟩, h3⟩ := loop_run (most := most) (st := st) (n := n) (I := I) (code := fun j => lookupLane R (q j) (p j) gi si lo so zero e.bytes n ai al ar j) (fun j hj ls m1 hi => by
      have hq := hq j hj
      have hp := hp j hj
      revert hq hp
      generalize q j = q
      generalize p j = p
      intro hq hp
      obtain ⟨hl, hw⟩ := hi
      have hj1 : j * si.bytes + si.bytes ≤ n * si.bytes := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
      have hj2 : j * e.bytes + e.bytes ≤ n * e.bytes := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
      have hs := hw.2.1
      have hbm := hb.a
      have ham := ha.a
      have hdm := ha.d
      have hload : m1.load (pb.toNat + j * si.bytes) si.bytes = some (B j) := by
        unfold Memory.load
        rw [ite_eq_left (by omega), hw.apart, ← Memory.slice_part m pb.toNat (n := n * si.bytes) hj1]; rfl
        rw [row_len]
        rcases hb.apart with x | x
        · left; omega
        · right; omega
      have hsq : q < ls.length := by rw [hl.size]; exact hq.size
      let v := BitVec.ofInt 64 (num gi (BitVec.ofNat si.bits (B j)))
      have hv := index_num (n := n) gi (BitVec.ofNat si.bits (B j)) hn
      rw [cell_word] at hv
      have k1 := hl.set hq (.i64 v)
      have hpre : line most ((laneIn R.b (laneLoad gi si) ai si.bytes j ++ extCode gi si) ++ [.localTee q, .i64Const (BitVec.ofNat 64 n), .intRel .i64 .ltU]) ⟨ls, st, m1⟩ =
          some ⟨ls.set q (.i64 v), bool (decide (B j < n)) :: st, m1⟩ := by
        have hlt : IntRel.ltU.eval v (BitVec.ofNat 64 n) = decide (B j < n) := by
          rw [rel_num false (o := .lt) (r := .ltU) rfl]
          show decide ((v.toNat : Int) < ((BitVec.ofNat 64 n).toNat : Int)) = _
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          exact decide_eq_decide.mpr (Int.ofNat_lt.trans hv.1)
        rw [line_append, line_append]
        unfold laneIn
        rw [line_cons (line_get (c := ⟨ls, st, m1⟩) hl.b), line_load (by rw [laneLoad_bytes]; exact hload), Option.bind_some, extCode, word_line, Option.bind_some,
          line_cons (line_tee hsq), line_cons (c' := ⟨_, .i64 (BitVec.ofNat 64 n) :: .i64 v :: st, m1⟩) rfl, ← hlt]
        rfl
      unfold lookupLane
      rw [run_do hpre]
      have hopen : ((reachCode R q p e.bytes ++ (laneIn p lo al e.bytes 0 ++ laneOut R so ar e.bytes j)).all Instr.open_ &&
          (clearCode R zero so e.bytes ar j).all Instr.open_) = true := by
        rw [List.all_append, move_open]
        unfold reachCode clearCode
        rw [List.all_append, List.all_append, scale_open]
        simp only [List.all_cons, List.all_nil, hz.1]; rfl
      have pick : ∀ (c : Bool) (ls : List Value), run most [.either (reachCode R q p e.bytes ++
            (laneIn p lo al e.bytes 0 ++ laneOut R so ar e.bytes j)) (clearCode R zero so e.bytes ar j)] ⟨ls, bool c :: st, m1⟩ =
          line most (if c then reachCode R q p e.bytes ++ (laneIn p lo al e.bytes 0 ++ laneOut R so ar e.bytes j)
            else (clearCode R zero so e.bytes ar j)) ⟨ls, st, m1⟩ := by
        intro c ls
        rw [run]
        show (if _ then line most _ _ else none).bind _ = _
        rw [ite_eq_left hopen]
        have hs : (if (if c then (1 : BitVec 32) else 0) ≠ 0 then (reachCode R q p e.bytes ++
              (laneIn p lo al e.bytes 0 ++ laneOut R so ar e.bytes j)) else (clearCode R zero so e.bytes ar j)) =
            if c then reachCode R q p e.bytes ++ (laneIn p lo al e.bytes 0 ++ laneOut R so ar e.bytes j)
            else (clearCode R zero so e.bytes ar j) := by cases c <;> rfl
        rw [hs]
        generalize line most _ (Cfg.mk ls st m1) = o
        cases o <;> rfl
      rw [pick]
      by_cases h : B j < n
      · have hBj : B j * e.bytes + e.bytes ≤ n * e.bytes := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ h
        let u := pa + BitVec.ofNat 32 (B j * e.bytes)
        have hu : u.toNat = pa.toNat + B j * e.bytes := by
          show (pa + BitVec.ofNat 32 (B j * e.bytes)).toNat = _
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := B j * e.bytes) (by omega), Nat.mod_eq_of_lt (by omega)]
        have k2 := k1.set hp (.i32 u)
        have hsp : p < (ls.set q (.i64 v)).length := by rw [k1.size]; exact hp.size
        obtain ⟨l2, m2, k3, e2, w2⟩ := move_line (most := most) (st := st) (al := al) (ar := ar) (r := p) (p := u) (o := 0) hc hb0 k2 (hf.t j hj) ham hdm ha.apart hw h hj
          (List.getElem?_set_self hsp) (by rw [hu]; omega)
        refine ⟨l2, m2, ⟨k3, ?_⟩, ?_⟩
        · rw [step j]
          have hF : F j = A (B j) := ite_eq_left h
          rw [hF]; exact w2
        · rw [decide_eq_true h, ite_eq_left rfl, line_append]
          have hv32 : v.setWidth 32 = BitVec.ofNat 32 (B j) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, hv.2 h, BitVec.toNat_ofNat]
          have e1 : line most (reachCode R q p e.bytes) ⟨ls.set q (.i64 v), st, m1⟩ =
              some ⟨(ls.set q (.i64 v)).set p (.i32 u), st, m1⟩ := by
            unfold reachCode
            rw [line_append, line_append, line_cons (line_get (c := ⟨_, st, m1⟩) k1.a), line_cons (line_get (c := ⟨_, .i32 pa :: st, m1⟩) (List.getElem?_set_self hsq))]
            have e3 : line most [.cvt .wrap] ⟨ls.set q (.i64 v), .i64 v :: .i32 pa :: st, m1⟩ = some ⟨ls.set q (.i64 v), .i32 (BitVec.ofNat 32 (B j)) :: .i32 pa :: st, m1⟩ := by
              rw [← hv32]; rfl
            rw [e3, Option.bind_some, scale_line, Option.bind_some,
              line_cons (c' := ⟨_, .i32 u :: st, m1⟩) rfl, line_set hsp]
          rw [e1, Option.bind_some, e2]
      · obtain ⟨_, y, hy1, hy2⟩ := hz
        refine ⟨ls.set q (.i64 v), m1.put (pd.toNat + j * e.bytes) (Ir.bytes e.bytes 0), ⟨k1, ?_⟩, ?_⟩
        rotate_left
        · rw [decide_eq_false h, ite_eq_right (by decide)]
          unfold clearCode
          rw [line_cons (line_get (c := ⟨_, st, m1⟩) k1.d), line_cons (hy1 _ _ _ _)]
          refine line_store hy2 ?_
          rw [hc.store]
          show m1.store (pd.toNat + j * e.bytes) e.bytes 0 = _
          unfold Memory.store
          rw [ite_eq_left (by omega)]
        · rw [step j]
          have hF : F j = 0 := ite_eq_right h
          rw [hF]; exact hw.set hb0 hj 0)
    n (Nat.le_refl n) ls m ⟨hl, by
      have e : (row n e.bytes fun i => if i < 0 then F i else D i) = m.slice pd.toNat (n * e.bytes) := by
        have : (fun i => if i < 0 then F i else D i) = D := by funext i; rw [ite_eq_right (Nat.not_lt_zero i)]
        rw [this]; exact row_cells hb0 (Memory.slice_len _ _ _)
      rw [e]
      exact ⟨by rw [Memory.slice_len], rfl, fun _ _ => rfl⟩⟩
  refine ⟨ls', m', _, h1, h3, h2, ?_⟩
  rw [lane_lookup hr hk hi, laneTy_bytes]
  exact congrArg _ (row_congr fun i hi => by rw [ite_eq_left hi])

end

end Wasm.VecIr

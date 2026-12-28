import Wasm.VecSatWide

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir.Soft (El)

theorem index_bits : ∀ b, b < 256 → ((BitVec.ofNat 32 b &&& 0x80) == 0) = !b.testBit 7 ∧ (BitVec.ofNat 32 b &&& 15).toNat = b % 16 := by decide +kernel

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {w : Value} {T : Ir.Types} {k kr : Ir.Key} {ls st : List Value} {m : Memory}

theorem either_run (c : Bool) {is js : List Instr} (ho : (is.all Instr.open_ && js.all Instr.open_) = true) :
    run most [.either is js] ⟨ls, bool c :: st, m⟩ = line most (if c then is else js) ⟨ls, st, m⟩ := by
  have back : ∀ o : Option Cfg, o.bind (run most []) = o := fun o => by cases o <;> rfl
  cases c
  · show (if _ then line most js _ else none).bind (run most []) = line most js _
    rw [ite_eq_left ho, back]
  · show (if _ then line most is _ else none).bind (run most []) = line most is _
    rw [ite_eq_left ho, back]

theorem copies_u8 : Copies .u8 .b8 1 := by
  first
    | exact copies_b8
    | exact copies_int .b8
    | exact ⟨rfl, rfl, fun x => rfl⟩

def smallReach (R : Regs) (q p : Nat) : List Instr := [.localGet R.a, .localGet q, .i32Const 15, .intBin .i32 .and, .intBin .i32 .add, .localSet p]

def smallLane (R : Regs) (q p j : Nat) : List Part :=
  [.do_ (laneIn R.b .u8 0 1 j ++ [.localTee q, .i32Const 0x80, .intBin .i32 .and, .eqz .i32]),
    .either (smallReach R q p ++ (laneIn p .u8 0 1 (j - j % 16) ++ laneOut R .b8 0 1 j))
      (clearCode R (.i32Const 0) .b8 1 0 j)]

theorem lookupSmall_plain {e : El} (he : e.bytes = 1) (hr : Ir.Soft.shape T kr = ⟨e, n⟩) (hk : Ir.Soft.shape T k = ⟨e, n⟩) (hn : n % 16 = 0) (hf : Fits R N n) {q p : Nat}
    (hq : Free R N q) (hp : Free R N p) (hms : m.size ≤ 2 ^ 32) (ha : Room m pa pd (n * 1) (n * 1)) (hb : Room m pb pd (n * 1) (n * 1)) (hl : Held R N pa (.i32 pb) pd ls) :
    ∃ ls' m' bs, Held R N pa (.i32 pb) pd ls' ∧ run most ((List.range n).flatMap (smallLane R q p)) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧ m.Wrote m' pd.toNat bs ∧
      Ir.Soft.lane T .vecLookup16 [kr, k, k] [.bits (m.slice pa.toNat (n * 1)), .bits (m.slice pb.toNat (n * 1))] = .ok bs := by
  let A := cell 1 (m.slice pa.toNat (n * 1))
  let B := cell 1 (m.slice pb.toNat (n * 1))
  let D := cell 1 (m.slice pd.toNat (n * 1))
  let F := fun i => if (B i).testBit 7 then 0 else A (i / 16 * 16 + B i % 16)
  let I := fun (j : Nat) (ls : List Value) (m' : Memory) => Held R N pa (.i32 pb) pd ls ∧ m.Wrote m' pd.toNat (row n 1 fun i => if i < j then F i else D i)
  have step : ∀ j, (fun i => if i < j + 1 then F i else D i) = fun i => if i = j then F j else if i < j then F i else D i := by
    intro j; funext i
    by_cases h : i = j
    · subst h; simp
    · rw [ite_eq_right h]
      by_cases h1 : i < j
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
  obtain ⟨ls', m', ⟨h1, h2⟩, h3⟩ := loop_run (most := most) (st := st) (n := n) (I := I) (code := smallLane R q p) (fun j hj ls m1 hi => by
      obtain ⟨hl, hw⟩ := hi
      have hs := hw.2.1
      have hbm := hb.a
      have ham := ha.a
      have hdm := ha.d
      have hB : B j < 256 := cell_lt (b := 1)
      obtain ⟨b1, b2⟩ := index_bits (B j) hB
      have hload : m1.load (pb.toNat + j * 1) 1 = some (B j) := by
        unfold Memory.load
        rw [ite_eq_left (by omega), hw.apart, ← Memory.slice_part m pb.toNat (n := n * 1) (by omega)]; rfl
        rw [row_len]
        rcases hb.apart with x | x
        · left; omega
        · right; omega
      have hsq : q < ls.length := by rw [hl.size]; exact hq.size
      let v := BitVec.ofNat 32 (B j)
      have k1 := hl.set hq (.i32 v)
      have hpre : line most (laneIn R.b .u8 0 1 j ++ [.localTee q, .i32Const 0x80, .intBin .i32 .and, .eqz .i32]) ⟨ls, st, m1⟩ =
          some ⟨ls.set q (.i32 v), bool (!(B j).testBit 7) :: st, m1⟩ := by
        have hv : LoadOp.u8.value (B j) = .i32 v := by
          refine congrArg Value.i32 (BitVec.eq_of_toNat_eq ?_)
          show ((BitVec.ofNat 8 (B j)).setWidth 32).toNat = (BitVec.ofNat 32 (B j)).toNat
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := B j) (b := 2 ^ 8) hB]
        rw [line_append]
        unfold laneIn
        rw [line_cons (line_get (c := ⟨ls, st, m1⟩) hl.b), line_load (z := B j) (by exact hload), Option.bind_some, hv, line_cons (line_tee hsq), ← b1]
        rfl
      unfold smallLane
      rw [run_do hpre]
      have hopen : ((smallReach R q p ++ (laneIn p .u8 0 1 (j - j % 16) ++ laneOut R .b8 0 1 j)).all Instr.open_ &&
          (clearCode R (.i32Const 0) .b8 1 0 j).all Instr.open_) = true := rfl
      rw [either_run _ hopen]
      by_cases h : (B j).testBit 7 = true
      · refine ⟨ls.set q (.i32 v), m1.put (pd.toNat + j * 1) (Ir.bytes 1 0), ⟨k1, ?_⟩, ?_⟩
        rotate_left
        · rw [h]
          show line most (clearCode R (.i32Const 0) .b8 1 0 j) _ = _
          unfold clearCode
          rw [line_cons (line_get (c := ⟨_, st, m1⟩) k1.d), line_cons (c' := ⟨_, .i32 0 :: .i32 pd :: st, m1⟩) rfl]
          refine line_store (z := 0) rfl ?_
          show m1.store (pd.toNat + j * 1) 1 0 = _
          unfold Memory.store
          rw [ite_eq_left (by omega)]
        · rw [step j]
          have hF : F j = 0 := ite_eq_left h
          rw [hF]; exact hw.set (by decide) hj 0
      · have h' : (B j).testBit 7 = false := by simpa using h
        have hin : j / 16 * 16 + B j % 16 < n := by omega
        let u := pa + (v &&& 15)
        have hu : u.toNat = pa.toNat + B j % 16 := by
          show (pa + (v &&& 15)).toNat = _
          rw [BitVec.toNat_add, b2, Nat.mod_eq_of_lt (by omega)]
        have k2 := k1.set hp (.i32 u)
        have hsp : p < (ls.set q (.i32 v)).length := by rw [k1.size]; exact hp.size
        obtain ⟨l2, m2, k3, e2, w2⟩ := move_line (most := most) (st := st) (al := 0) (ar := 0) (r := p) (p := u) (o := j - j % 16) copies_u8 (by decide) k2 (hf.t j hj) ham hdm ha.apart hw hin hj
          (List.getElem?_set_self hsp) (by rw [hu]; omega)
        refine ⟨l2, m2, ⟨k3, ?_⟩, ?_⟩
        · rw [step j]
          have hF : F j = A (j / 16 * 16 + B j % 16) := ite_eq_right h
          rw [hF]; exact w2
        · rw [h', Bool.not_false, ite_eq_left rfl, line_append]
          have e1 : line most (smallReach R q p) ⟨ls.set q (.i32 v), st, m1⟩ =
              some ⟨(ls.set q (.i32 v)).set p (.i32 u), st, m1⟩ := by
            unfold smallReach
            rw [line_cons (line_get (c := ⟨_, st, m1⟩) k1.a), line_cons (line_get (c := ⟨_, .i32 pa :: st, m1⟩) (List.getElem?_set_self hsq)),
              line_cons (c' := ⟨_, .i32 15 :: .i32 v :: .i32 pa :: st, m1⟩) rfl, line_cons (c' := ⟨_, .i32 (v &&& 15) :: .i32 pa :: st, m1⟩) rfl,
              line_cons (c' := ⟨_, .i32 u :: st, m1⟩) rfl, line_set hsp]
          rw [e1, Option.bind_some, e2])
    n (Nat.le_refl n) ls m ⟨hl, by
      have e : (row n 1 fun i => if i < 0 then F i else D i) = m.slice pd.toNat (n * 1) := by
        have : (fun i => if i < 0 then F i else D i) = D := by funext i; rw [ite_eq_right (Nat.not_lt_zero i)]
        rw [this]; exact row_cells (by decide) (Memory.slice_len _ _ _)
      rw [e]
      exact ⟨by rw [Memory.slice_len], rfl, fun _ _ => rfl⟩⟩
  refine ⟨ls', m', _, h1, h3, h2, ?_⟩
  rw [lane_lookup16 hr hk hn, he]
  refine congrArg _ (row_congr fun i hi => ?_)
  show _ = if i < n then F i else D i
  rw [ite_eq_left hi]

end

end Wasm.VecIr

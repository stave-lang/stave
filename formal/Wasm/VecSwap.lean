import Wasm.VecTurn

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes

def hop (k i : Nat) : Nat := if i / k % 2 = 0 then i + k else i - k

def swapBits {u : Nat} (k mask : Nat) (x : BitVec u) : BitVec u := (x >>> k &&& BitVec.ofNat u mask) ||| (x &&& BitVec.ofNat u mask) <<< k

def Good (u k mask : Nat) : Prop := 0 < k ∧ k < u ∧ ∀ i, i < u → (BitVec.ofNat u mask).getLsbD i = decide (i / k % 2 = 0) ∧ hop k i < u

theorem swapBits_get {u k mask : Nat} (h : Good u k mask) (x : BitVec u) {i : Nat} (hi : i < u) : (swapBits k mask x).getLsbD i = x.getLsbD (hop k i) := by
  obtain ⟨hk, _, hm⟩ := h
  unfold swapBits hop
  rw [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, (hm i hi).1, decide_eq_true hi, Bool.true_and,
    (hm (i - k) (by omega)).1]
  by_cases hik : i < k
  · have h0 : i / k = 0 := Nat.div_eq_of_lt hik
    simp [hik, h0, Nat.add_comm]
  · have h1 : i / k = (i - k) / k + 1 := Nat.div_eq_sub_div hk (by omega)
    by_cases h2 : i / k % 2 = 0
    · have h3 : (i - k) / k % 2 = 1 := by omega
      simp [hik, h2, h3, Nat.add_comm]
    · have h3 : (i - k) / k % 2 = 0 := by omega
      simp [hik, h2, h3]

def swapAll {u : Nat} : List (Nat × Nat) → BitVec u → BitVec u
  | [], x => x
  | p :: ps, x => swapAll ps (swapBits p.1 p.2 x)

def hopAll (ps : List (Nat × Nat)) (i : Nat) : Nat := ps.foldr (fun p j => hop p.1 j) i

theorem swapAll_get {u : Nat} : ∀ (ps : List (Nat × Nat)) (x : BitVec u) {i : Nat}, (∀ p ∈ ps, Good u p.1 p.2) → i < u →
    (swapAll ps x).getLsbD i = x.getLsbD (hopAll ps i) ∧ hopAll ps i < u
  | [], x, i, _, hi => ⟨rfl, hi⟩
  | p :: ps, x, i, h, hi => by
    obtain ⟨h1, h2⟩ := swapAll_get ps (swapBits p.1 p.2 x) (fun q hq => h q (by simp [hq])) hi
    have hp := h p (by simp)
    exact ⟨by rw [swapAll, h1, swapBits_get hp x h2]; rfl, (hp.2.2 _ h2).2⟩

section

variable {R : Regs} {most N n : Nat} {pa pd : BitVec 32} {w : Value} {T : Ir.Types} {k : Ir.Key} {g : Bool} {s c : Shape} {ls st : List Value} {m : Memory}

def swapStep (c : Shape) (l : Nat) (p : Nat × Nat) : List Instr :=
  [.localGet l, constOf c p.1, .intBin (wordTy c) .shrU, constOf c p.2, .intBin (wordTy c) .and, .localGet l, constOf c p.2, .intBin (wordTy c) .and,
    constOf c p.1, .intBin (wordTy c) .shl, .intBin (wordTy c) .or, .localSet l]

theorem small_const {u k : Nat} (h : k < u) : (BitVec.ofNat u k).toNat % u = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h Nat.lt_two_pow_self), Nat.mod_eq_of_lt h]

theorem swapStep_line {u : Nat} {mk : BitVec u → Value} (W : Wide c u mk)
    (hc : ∀ (n : Nat) (ls st : List Value) (m : Memory), line most [constOf c n] ⟨ls, st, m⟩ = some ⟨ls, mk (BitVec.ofNat u n) :: st, m⟩)
    {l : Nat} {p : Nat × Nat} (hp : p.1 < u) (x : BitVec u) (hl : ls[l]? = some (mk x)) (hs : l < ls.length) :
    line most (swapStep c l p) ⟨ls, st, m⟩ = some ⟨ls.set l (mk (swapBits p.1 p.2 x)), st, m⟩ := by
  have e1 : IntBin.shrU.eval x (BitVec.ofNat u p.1) = .ok (x >>> p.1) := by show Except.ok (x >>> ((BitVec.ofNat u p.1).toNat % u)) = _; rw [small_const hp]
  have e2 : ∀ y : BitVec u, IntBin.shl.eval y (BitVec.ofNat u p.1) = .ok (y <<< p.1) := fun y => by
    show Except.ok (y <<< ((BitVec.ofNat u p.1).toNat % u)) = _; rw [small_const hp]
  unfold swapStep
  rw [line_cons (line_get (c := ⟨ls, st, m⟩) hl), line_cons (hc _ _ _ _), line_cons (line_do rfl (W.bin most .shrU _ _ _ _ m e1)), line_cons (hc _ _ _ _),
    line_cons (line_do rfl (W.bin most .and _ _ _ _ m rfl)), line_cons (line_get (c := ⟨ls, _, m⟩) hl), line_cons (hc _ _ _ _),
    line_cons (line_do rfl (W.bin most .and _ _ _ _ m rfl)), line_cons (hc _ _ _ _), line_cons (line_do rfl (W.bin most .shl _ _ _ _ m (e2 _))),
    line_cons (line_do rfl (W.bin most .or _ _ _ _ m rfl))]
  exact line_set hs

theorem swapAll_line {u : Nat} {mk : BitVec u → Value} (W : Wide c u mk)
    (hc : ∀ (n : Nat) (ls st : List Value) (m : Memory), line most [constOf c n] ⟨ls, st, m⟩ = some ⟨ls, mk (BitVec.ofNat u n) :: st, m⟩) {l : Nat} (hs : l < ls.length) :
    ∀ (ps : List (Nat × Nat)) (x : BitVec u), (∀ p ∈ ps, p.1 < u) →
      line most (ps.flatMap (swapStep c l)) ⟨ls.set l (mk x), st, m⟩ = some ⟨ls.set l (mk (swapAll ps x)), st, m⟩
  | [], x, _ => rfl
  | p :: ps, x, h => by
    rw [List.flatMap_cons, line_append, swapStep_line W hc (h p (by simp)) x (List.getElem?_set_self hs) (by rw [List.length_set]; exact hs), Option.bind_some,
      List.set_set]
    exact swapAll_line W hc hs ps _ fun q hq => h q (by simp [hq])

def swapPlan (rev : Bool) (c : Shape) : List (Nat × Nat) :=
  if c = .b64 then (if rev then [(1, 0x5555555555555555), (2, 0x3333333333333333), (4, 0x0f0f0f0f0f0f0f0f)] else []) ++ [(8, 0x00ff00ff00ff00ff), (16, 0x0000ffff0000ffff)]
  else (if rev then [(1, 0x55555555), (2, 0x33333333), (4, 0x0f0f0f0f)] else []) ++ [(8, 0x00ff00ff)]

def swapWord (rev : Bool) (c : Shape) (l : Nat) : List Instr :=
  [.localSet l] ++ (swapPlan rev c).flatMap (swapStep c l) ++ [.localGet l, constOf c (c.bits / 2), .intBin (wordTy c) .rotl]

def swapOf (rev : Bool) (c : Shape) {u : Nat} (x : BitVec u) : BitVec u := (swapAll (swapPlan rev c) x).rotateLeft (c.bits / 2)

theorem swapWord_line (rev : Bool) (hcs : c.bits = 32 ∨ c.bits = 64) {mk : BitVec c.bits → Value} (W : Wide c c.bits mk)
    (hc : ∀ (n : Nat) (ls st : List Value) (m : Memory), line most [constOf c n] ⟨ls, st, m⟩ = some ⟨ls, mk (BitVec.ofNat c.bits n) :: st, m⟩)
    {l : Nat} (hs : l < ls.length) (x : BitVec c.bits) :
    line most (swapWord rev c l) ⟨ls, mk x :: st, m⟩ = some ⟨ls.set l (mk (swapAll (swapPlan rev c) x)), mk (swapOf rev c x) :: st, m⟩ := by
  have hp : ∀ p ∈ swapPlan rev c, p.1 < c.bits := by
    cases c <;> simp only [Shape.bits] at hcs <;> first | omega | (cases rev <;> decide)
  have e : IntBin.rotl.eval (swapAll (swapPlan rev c) x) (BitVec.ofNat c.bits (c.bits / 2)) = .ok (swapOf rev c x) := by
    show Except.ok ((swapAll (swapPlan rev c) x).rotateLeft ((BitVec.ofNat c.bits (c.bits / 2)).toNat % c.bits)) = _
    rw [small_const (by omega)]; rfl
  unfold swapWord
  rw [line_append, line_append, line_set hs, Option.bind_some, swapAll_line W hc hs _ _ hp, Option.bind_some,
    line_cons (line_get (c := ⟨_, st, m⟩) (List.getElem?_set_self hs)), line_cons (hc _ _ _ _)]
  exact line_do rfl (W.bin most .rotl _ _ _ st m e)

def target (rev : Bool) (s : Shape) (j : Nat) : Nat := if rev then s.bits - 1 - j else (s.bytes - 1 - j / 8) * 8 + j % 8

theorem plan_good (rev : Bool) (hcs : c = .b32 ∨ c = .b64) : ∀ p ∈ swapPlan rev c, Good c.bits p.1 p.2 := by
  unfold Good
  rcases hcs with rfl | rfl <;> cases rev <;> decide +kernel

theorem plan_target (rev : Bool) (hcs : c = .b32 ∨ c = .b64) : ∀ i, i < c.bits →
    hopAll (swapPlan rev c) (if i < c.bits / 2 then c.bits - c.bits / 2 + i else i - c.bits / 2) = target rev c i ∧
      (if i < c.bits / 2 then c.bits - c.bits / 2 + i else i - c.bits / 2) < c.bits := by
  rcases hcs with rfl | rfl <;> cases rev <;> decide +kernel

theorem swapOf_get (rev : Bool) (hcs : c = .b32 ∨ c = .b64) (x : BitVec c.bits) {i : Nat} (hi : i < c.bits) : (swapOf rev c x).getLsbD i = x.getLsbD (target rev c i) := by
  have hh : c.bits / 2 < c.bits := by rcases hcs with rfl | rfl <;> decide
  obtain ⟨h1, h2⟩ := plan_target rev hcs i hi
  have e := whole_turn true (swapAll (swapPlan rev c) x) (c.bits / 2) hh
  simp only [ite_true] at e
  unfold swapOf
  rw [e, turned_bit true _ hh hi]
  simp only [ite_true]
  rw [(swapAll_get _ x (plan_good rev hcs) h2).1, h1]

theorem total_reverse (hw : 0 < s.bits) (g : Bool) (x b y : BitVec s.bits) (h : ∀ j, j < s.bits → y.getLsbD j = x.getLsbD (s.bits - 1 - j)) :
    Ir.Soft.total (.int (tyOf g s.bits)) .reverseBits x.toNat b.toNat = y.toNat := by
  rw [total_of hw g _ (by decide) (by decide)]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  simp only [Ir.Total.int]
  rw [map_bits g List.reverse x j hj, h j hj, List.getD_eq_getElem?_getD, List.getElem?_reverse (by rw [bits_len]; exact hj), bits_len, ← List.getD_eq_getElem?_getD,
    bits_get, decide_eq_true (by omega), Bool.true_and]
  rfl

def swapCode (rev : Bool) (s : Shape) (l : Nat) : List Instr :=
  match s, rev with
  | .b64, rev => swapWord rev .b64 l
  | .b32, rev => swapWord rev .b32 l
  | .b16, false => [.i32Const 0xffff, .intBin .i32 .and, .i32Const 0x10001, .intBin .i32 .mul, .i32Const 8, .intBin .i32 .shrU] ++ normCode false .b16
  | .b8, false => []
  | s, true => swapWord true .b32 l ++ [.i32Const (BitVec.ofNat 32 (32 - s.bits)), .intBin .i32 .shrU] ++ normCode false s

theorem down_line (hs : s = .b8 ∨ s = .b16) (z : BitVec 32) (k : Nat) (hk : k < 32) :
    line most ([.i32Const (BitVec.ofNat 32 k), .intBin .i32 .shrU] ++ normCode false s) ⟨ls, .i32 z :: st, m⟩ =
      some ⟨ls, .i32 (((z >>> k).setWidth s.bits).setWidth 32) :: st, m⟩ := by
  have hb : s ≠ .b64 := by rcases hs with rfl | rfl <;> decide
  have e : line most [.intBin .i32 .shrU] ⟨ls, .i32 (BitVec.ofNat 32 k) :: .i32 z :: st, m⟩ = some ⟨ls, .i32 (z >>> ((BitVec.ofNat 32 k).toNat % 32)) :: st, m⟩ := rfl
  rw [line_append, line_cons (c' := ⟨ls, .i32 (BitVec.ofNat 32 k) :: .i32 z :: st, m⟩) rfl, e, small_const hk, Option.bind_some, norm_line (.inr ⟨rfl, hb, HEq.rfl⟩)]
  rfl

theorem swap_run (rev : Bool) {l : Nat} (hf : Free R N l) (hh : Held R N pa w pd ls) (x : Nat) :
    ∃ ls' v z, ∃ y : BitVec s.bits, Held R N pa w pd ls' ∧ line most (swapCode rev s l) ⟨ls, (laneLoad false s).value x :: st, m⟩ = some ⟨ls', v :: st, m⟩ ∧
      (laneStore s).number v = some z ∧ z % 2 ^ s.bits = y.toNat ∧ ∀ j, j < s.bits → y.getLsbD j = (BitVec.ofNat s.bits x).getLsbD (target rev s j) := by
  have sl : l < ls.length := by rw [hh.size]; exact hf.size
  have whole : ∀ (c : Shape), c = .b32 ∨ c = .b64 → ∀ (mk : BitVec c.bits → Value), Wide c c.bits mk →
      (∀ (n : Nat) (ls st : List Value) (m : Memory), line most [constOf c n] ⟨ls, st, m⟩ = some ⟨ls, mk (BitVec.ofNat c.bits n) :: st, m⟩) → ∀ x : BitVec c.bits,
      ∃ ls' v z, ∃ y : BitVec c.bits, Held R N pa w pd ls' ∧ line most (swapWord rev c l) ⟨ls, mk x :: st, m⟩ = some ⟨ls', v :: st, m⟩ ∧
      (laneStore c).number v = some z ∧ z % 2 ^ c.bits = y.toNat ∧ ∀ j, j < c.bits → y.getLsbD j = x.getLsbD (target rev c j) := by
    intro c hcs mk W hc x
    exact ⟨ls.set l (mk (swapAll (swapPlan rev c) x)), mk (swapOf rev c x), (swapOf rev c x).toNat, swapOf rev c x, hh.set hf _, swapWord_line rev (by rcases hcs with rfl | rfl <;> decide) W hc sl x, W.store _, Nat.mod_eq_of_lt (BitVec.isLt _),
      fun j hj => swapOf_get rev hcs x hj⟩
  have small : ∀ s : Shape, s = .b8 ∨ s = .b16 → ∀ x : BitVec s.bits, ∃ ls' v z, ∃ y : BitVec s.bits, Held R N pa w pd ls' ∧
      line most (swapWord true .b32 l ++ [.i32Const (BitVec.ofNat 32 (32 - s.bits)), .intBin .i32 .shrU] ++ normCode false s) ⟨ls, .i32 (x.setWidth 32) :: st, m⟩ = some ⟨ls', v :: st, m⟩ ∧
      (laneStore s).number v = some z ∧ z % 2 ^ s.bits = y.toNat ∧ ∀ j, j < s.bits → y.getLsbD j = x.getLsbD (target true s j) := by
    intro s hs x
    have hb : s ≠ .b64 := by rcases hs with rfl | rfl <;> decide
    have hu : s.bits ≤ 32 ∧ 0 < s.bits := by rcases hs with rfl | rfl <;> decide
    let y := ((swapOf true .b32 (x.setWidth 32)) >>> (32 - s.bits)).setWidth s.bits
    refine ⟨ls.set l (.i32 (swapAll (swapPlan true .b32) (x.setWidth 32))), .i32 (y.setWidth 32), (y.setWidth 32).toNat, y, hh.set hf _, ?_, (wide32 hb).store _,
      low_same _ _ (ext_low false hu.1 _), ?_⟩
    · rw [List.append_assoc, line_append, swapWord_line (c := .b32) true (.inl rfl) (wide32 (by decide)) (fun _ _ _ _ => rfl) sl (x.setWidth 32), Option.bind_some]
      exact down_line hs (swapOf true .b32 (x.setWidth 32)) (32 - s.bits) (by omega)
    · intro j hj
      show (((swapOf true .b32 (x.setWidth 32)) >>> (32 - s.bits)).setWidth s.bits).getLsbD j = _
      rw [BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and, BitVec.getLsbD_ushiftRight]
      refine (swapOf_get (c := .b32) true (.inl rfl) (x.setWidth 32) (show 32 - s.bits + j < 32 by omega)).trans ?_
      show (x.setWidth 32).getLsbD (32 - 1 - (32 - s.bits + j)) = x.getLsbD (s.bits - 1 - j)
      rw [BitVec.getLsbD_setWidth, decide_eq_true (by omega), Bool.true_and]
      congr 1; omega
  cases s
  · cases rev
    · refine ⟨ls, _, _, BitVec.ofNat 8 x, hh, rfl, (wide32 (s := .b8) (by decide)).store ((BitVec.ofNat 8 x).setWidth 32), low_same _ _ (ext_low false (show 8 ≤ 32 by decide) (BitVec.ofNat 8 x)), ?_⟩
      intro j hj
      have hj : j < 8 := hj
      congr 1
      show j = (1 - 1 - j / 8) * 8 + j % 8
      omega
    · exact small .b8 (.inl rfl) _
  · cases rev
    · let r := ((BitVec.ofNat 16 x).setWidth 32 &&& ones .b16) * copies .b16
      refine ⟨ls, _, _, (r >>> 8).setWidth 16, hh, ?_, (wide32 (s := .b16) (by decide)).store (((r >>> 8).setWidth 16).setWidth 32),
        low_same _ _ (ext_low false (show 16 ≤ 32 by decide) ((r >>> 8).setWidth 16)), ?_⟩
      · show line most ([.i32Const 0xffff, .intBin .i32 .and, .i32Const 0x10001, .intBin .i32 .mul] ++ ([.i32Const (BitVec.ofNat 32 8), .intBin .i32 .shrU] ++ normCode false .b16)) ⟨ls, .i32 ((BitVec.ofNat 16 x).setWidth 32) :: st, m⟩ = _
        rw [line_append, show line most [.i32Const 0xffff, .intBin .i32 .and, .i32Const 0x10001, .intBin .i32 .mul]
          ⟨ls, .i32 ((BitVec.ofNat 16 x).setWidth 32) :: st, m⟩ = some ⟨ls, .i32 r :: st, m⟩ from rfl]
        exact down_line (most := most) (s := .b16) (.inr rfl) r 8 (by decide)
      · intro j hj
        have hj : j < 16 := hj
        have e : ((r >>> 8).setWidth 16).getLsbD j = r.getLsbD (8 + j) := by rw [BitVec.getLsbD_setWidth, decide_eq_true hj, Bool.true_and, BitVec.getLsbD_ushiftRight]
        refine e.trans ((copies_bit (s := .b16) (.inr rfl) (BitVec.ofNat 16 x) (show 8 + j < 32 by omega)).trans (congrArg (BitVec.ofNat 16 x).getLsbD ?_))
        show (8 + j) % 16 = (2 - 1 - j / 8) * 8 + j % 8
        omega
    · exact small .b16 (.inr rfl) _
  · exact whole .b32 (.inl rfl) _ (wide32 (by decide)) (fun _ _ _ _ => rfl) _
  · exact whole .b64 (.inr rfl) _ wide64 (fun _ _ _ _ => rfl) _

theorem swap_plain (rev : Bool) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (hf : Fits R N n) {l : Nat} (hfl : Free R N l)
    (ha : Room m pa pd (n * s.bytes) (n * s.bytes)) {al ar : Nat} (hl : Held R N pa w pd ls) :
    ∃ ls' m' bs, Held R N pa w pd ls' ∧
      line most ((List.range n).flatMap (unLane R (laneLoad false s) (laneStore s) al s.bytes ar s.bytes id fun _ => swapCode rev s l)) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧
      m.Wrote m' pd.toNat bs ∧ Ir.Soft.lane T (if rev then .vecReverseBits else .vecBswap) [k, k] [.bits (m.slice pa.toNat (n * s.bytes))] = .ok bs := by
  let A := cell s.bytes (m.slice pa.toNat (n * s.bytes))
  let f := fun i => Ir.Soft.total (laneTy g s) (if rev then .reverseBits else .bswap) (A i) 0
  obtain ⟨ls', h1, h2⟩ := un_line (R := R) (N := N) (pa := pa) (w := w) (pd := pd) (most := most) (st := st) (m := m) (al := al) (ar := ar) (n := n) (n' := n) (at_ := id) (f := f)
    (mid := fun _ => swapCode rev s l) (laneLoad_bytes false s) (laneStore_bytes s) hf.t (fun j hj => hj) ha.a ha.d ha.apart
    (fun j hj ls m' hh => by
      obtain ⟨ls', v, z, y, r1, r2, r3, r4, r5⟩ := swap_run (most := most) (st := st) (s := s) (m := m') rev hfl hh (A j)
      refine ⟨ls', v, z, r1, r2, r3, ?_⟩
      have e : f j = y.toNat := by
        show Ir.Soft.total (laneTy g s) _ (A j) 0 = _
        have ea : A j = (BitVec.ofNat s.bits (A j)).toNat := (cell_word s (m.slice pa.toNat (n * s.bytes)) j).symm
        rw [ea, show (0 : Nat) = (0 : BitVec s.bits).toNat by simp]
        cases rev
        · exact total_swap s g _ _ _ r5
        · exact total_reverse s.pos g _ _ _ r5
      rw [octet_pow, r4, e, Nat.mod_eq_of_lt (BitVec.isLt _)]) hl
  refine ⟨ls', _, _, h1, h2, m.puts_wrote _ n (bytes_pos s) _, ?_⟩
  rw [lane_cell1 (f := fun a => Ir.Soft.total (laneTy g s) (if rev then .reverseBits else .bswap) a 0) (by cases rev <;> rfl) hk hk, laneTy_bytes]

end

end Wasm.VecIr

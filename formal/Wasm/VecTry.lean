import Wasm.VecOrder

set_option autoImplicit false

namespace Wasm.VecIr

open Lanes
open Ir.Soft (El)

theorem getD_payload {α : Type} (n : Nat) (f : Nat → α) (g : α → Option Nat) : (((List.range n).map f).map g) = (List.range n).map fun i => g (f i) := List.map_map ..

section

variable {R : Regs} {most N n : Nat} {pa pb pd : BitVec 32} {w : Value} {T : Ir.Types} {k kr : Ir.Key} {g h : Bool} {s d : Shape}
  {ls st : List Value} {m : Memory}

theorem convert_try (x : BitVec s.bits) : Ir.Soft.convert .try (laneTy g s) (laneTy h d) x.toNat =
    if (tyOf h d.bits).fits (num g x) then some (BitVec.ofInt d.bits (num g x)).toNat else none := by
  show (if (tyOf h d.bits).fits ((tyOf g s.bits).wrap x.toNat) then some ((tyOf h d.bits).rep ((tyOf g s.bits).wrap x.toNat)) else none) = _
  rw [wrap_num s.pos, rep_eq]

theorem lane_try (hp : Ir.Soft.shape T (Ir.Soft.payload T kr) = ⟨laneTy h d, n⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (a : List UInt8) :
    Ir.Soft.lane T .vecCastTry [kr, k] [.bits a] = .ok (Ir.Soft.option T kr
      (if (List.range n).all (fun i => (tyOf h d.bits).fits (num g (BitVec.ofNat s.bits (cell s.bytes a i)))) then
        some (row n d.bytes fun i => (BitVec.ofInt d.bits (num g (BitVec.ofNat s.bits (cell s.bytes a i)))).toNat) else none)) := by
  simp only [Ir.Soft.lane, List.headD_cons, List.getD_cons_zero, List.getD_cons_succ, hk, hp, lanes_cell, laneTy_bytes]
  rw [getD_payload]
  have e : ((List.range n).map fun i => Ir.Soft.convert .try (laneTy g s) (laneTy h d) (cell s.bytes a i)) =
      (List.range n).map fun i => if (tyOf h d.bits).fits (num g (BitVec.ofNat s.bits (cell s.bytes a i))) then some (BitVec.ofInt d.bits (num g (BitVec.ofNat s.bits (cell s.bytes a i)))).toNat else none := by
    apply List.map_congr_left
    intro i _
    rw [← convert_try, cell_word]
  rw [e, all_some]
  cases (List.range n).all _
  · rfl
  · refine congrArg (fun v => Except.ok (Ir.Soft.option T kr (some v))) ?_
    rw [pack_row, laneTy_bytes]

def tryGuard (r : IntRel) (c : Option Int) (q o : Nat) (t : Nest) : Nest :=
  c.elim t fun z => .do_ [.localGet q, .i64Const (BitVec.ofInt 64 z), .intRel .i64 r] (.when_ (.do_ [.i32Const 0, .localSet o] .done) t)

theorem tryGuard_meets {r : IntRel} {c : Option Int} {q o : Nat} {t : Nest} {v : BitVec 64} {b : Bool} {P : Cfg → Prop} (hq : ls[q]? = some (.i64 v)) (ho : ls[o]? = some (bool b))
    (k : t.Meets most ⟨ls.set o (bool (b && c.elim true fun z => !r.eval v (BitVec.ofInt 64 z))), st, m⟩ P) : (tryGuard r c q o t).Meets most ⟨ls, st, m⟩ P := by
  have hs : o < ls.length := (List.getElem?_eq_some_iff.mp ho).1
  cases c with
  | none =>
    simp only [Option.elim_none, Bool.and_true] at k
    rw [set_same ho] at k; exact k
  | some z =>
    simp only [Option.elim_some] at k
    refine Meets.line (d := ⟨ls, bool (r.eval v (BitVec.ofInt 64 z)) :: st, m⟩) (by rw [line_cons (line_get (c := ⟨ls, st, m⟩) hq)]; rfl) ⟨rfl, _, st, rfl, fun h1 => ?_, fun h1 => ?_⟩
    · have h2 : r.eval v (BitVec.ofInt 64 z) = true := by
        cases h : r.eval v (BitVec.ofInt 64 z)
        · rw [h] at h1; exact absurd rfl h1
        · rfl
      rw [h2, Bool.not_true, Bool.and_false] at k
      exact Meets.line (d := ⟨ls.set o (bool false), st, m⟩) (by rw [line_cons (c' := ⟨ls, .i32 0 :: st, m⟩) rfl]; exact line_set hs) k
    · have h2 : r.eval v (BitVec.ofInt 64 z) = false := by
        cases h : r.eval v (BitVec.ofInt 64 z)
        · rfl
        · rw [h] at h1; exact absurd h1 (by decide)
      rw [h2, Bool.not_false, Bool.and_true, set_same ho] at k
      exact k

def tryHi (g h : Bool) (s d : Shape) : Option Int := if (tyOf h d.bits).hi < (tyOf g s.bits).hi then some (tyOf h d.bits).hi else none
def tryLo (g h : Bool) (s d : Shape) : Option Int := if g = true ∧ (tyOf g s.bits).lo < (tyOf h d.bits).lo then some (tyOf h d.bits).lo else none

theorem try_fits (x : BitVec s.bits) :
    ((true && (tryHi g h s d).elim true fun z => !(gtOf g).eval (BitVec.ofInt 64 (num g x)) (BitVec.ofInt 64 z)) &&
      (tryLo g h s d).elim true fun z => !IntRel.ltS.eval (BitVec.ofInt 64 (num g x)) (BitVec.ofInt 64 z)) = (tyOf h d.bits).fits (num g x) := by
  have hr := num_range s.pos g x
  have view : InView g (num g x) := by
    cases g <;> cases s <;> exact ⟨Int.le_trans (by decide) hr.1, Int.le_trans hr.2 (by decide)⟩
  have e1 : ((tryHi g h s d).elim true fun z => !(gtOf g).eval (BitVec.ofInt 64 (num g x)) (BitVec.ofInt 64 z)) = decide (num g x ≤ (tyOf h d.bits).hi) := by
    unfold tryHi
    by_cases c : (tyOf h d.bits).hi < (tyOf g s.bits).hi
    · have v2 : InView g (tyOf h d.bits).hi := by
        unfold InView; revert c; cases g <;> cases h <;> cases s <;> cases d <;> decide
      rw [ite_eq_left c, Option.elim_some, rel_num g (o := .gt) (by cases g <;> rfl), num_view view, num_view v2, ← decide_not]
      exact decide_eq_decide.mpr Int.not_lt
    · rw [ite_eq_right c, Option.elim_none, decide_eq_true (by omega)]
  have e2 : ((tryLo g h s d).elim true fun z => !IntRel.ltS.eval (BitVec.ofInt 64 (num g x)) (BitVec.ofInt 64 z)) = decide ((tyOf h d.bits).lo ≤ num g x) := by
    unfold tryLo
    by_cases c : g = true ∧ (tyOf g s.bits).lo < (tyOf h d.bits).lo
    · obtain ⟨rfl, c⟩ := c
      have v2 : InView true (tyOf h d.bits).lo := by
        unfold InView; revert c; cases h <;> cases s <;> cases d <;> decide
      rw [ite_eq_left ⟨rfl, c⟩, Option.elim_some, rel_num true (o := .lt) (r := .ltS) rfl, num_view view, num_view v2, ← decide_not]
      exact decide_eq_decide.mpr Int.not_lt
    · rw [ite_eq_right c, Option.elim_none]
      refine (decide_eq_true ?_).symm
      cases g with
      | true => have : ¬ (tyOf true s.bits).lo < (tyOf h d.bits).lo := fun q => c ⟨rfl, q⟩; omega
      | false =>
        have h1 : (tyOf h d.bits).lo ≤ (tyOf false s.bits).lo := by cases h <;> cases s <;> cases d <;> decide
        omega
  rw [e1, e2, Bool.true_and, Bool.and_comm]; rfl

def fitCode (R : Regs) (d : Shape) (ar q j : Nat) : List Instr :=
  if d = .b64 then [.localGet R.d, .localGet q, .store (laneStore d) ⟨ar, j * d.bytes⟩] else [.localGet q, .cvt .wrap] ++ laneOut R (laneStore d) ar d.bytes j

def tryLane (R : Regs) (ok : Nat) (q o : Nat → Nat) (g h : Bool) (s d : Shape) (al ar j : Nat) : Nest :=
  .do_ [.localGet ok] (.when_ (.do_ (laneIn R.a (laneLoad g s) al s.bytes j ++ (extCode g s ++ [.localSet (q j), .i32Const 1, .localSet (o j)]))
    (tryGuard (gtOf g) (tryHi g h s d) (q j) (o j) (tryGuard .ltS (tryLo g h s d) (q j) (o j)
      (.do_ [.localGet (o j)] (.fork (.do_ (fitCode R d ar (q j) j) .done) (.do_ [.i32Const 0, .localSet ok] .done) .done))))) .done)

theorem castTry_plain (hp : Ir.Soft.shape T (Ir.Soft.payload T kr) = ⟨laneTy h d, n⟩) (hk : Ir.Soft.shape T k = ⟨laneTy g s, n⟩) (ht : ∀ j, j < n → Free R N (R.t j)) {ok : Nat} {q o : Nat → Nat} (hok : Free R N ok)
    (hq : ∀ j, j < n → Free R N (q j) ∧ Free R N (o j) ∧ q j ≠ o j ∧ q j ≠ ok ∧ o j ≠ ok ∧ R.t j ≠ ok)
    (ha : Room m pa pd (n * s.bytes) (n * d.bytes)) {al ar : Nat} (hl : Held R N pa w pd ls) :
    (Nest.do_ [.i32Const 1, .localSet ok] (Nest.all ((List.range n).map (tryLane R ok q o g h s d al ar)))).Meets most ⟨ls, st, m⟩ fun c =>
      c.stack = st ∧ ∃ (good : Bool) (bs : List UInt8), Held R N pa w pd c.locals ∧ c.locals[ok]? = some (bool good) ∧
        (∃ part : List UInt8, part.length ≤ n * d.bytes ∧ m.Wrote c.mem pd.toNat part) ∧ (good = true → m.Wrote c.mem pd.toNat bs) ∧
        Ir.Soft.lane T .vecCastTry [kr, k] [.bits (m.slice pa.toNat (n * s.bytes))] = .ok (Ir.Soft.option T kr (if good then some bs else none)) := by
  let z := fun i => num g (BitVec.ofNat s.bits (cell s.bytes (m.slice pa.toNat (n * s.bytes)) i))
  let p := fun i => (tyOf h d.bits).fits (z i)
  let f := fun i => (BitVec.ofInt d.bits (z i)).toNat
  let I := fun (j : Nat) (ls : List Value) (m' : Memory) => Held R N pa w pd ls ∧ ∃ e, e ≤ j ∧ m' = m.puts pd.toNat d.bytes f e ∧ ls[ok]? = some (bool (e == j)) ∧
    (∀ i, i < e → p i = true) ∧ (e < j → p e = false)
  have so_ : ok < ls.length := by rw [hl.size]; exact hok.size
  refine Meets.line (d := ⟨ls.set ok (bool true), st, m⟩) (by rw [line_cons (c' := ⟨ls, .i32 1 :: st, m⟩) rfl]; exact line_set so_) ?_
  have main := Nest.lanes_meet (most := most) (st := st) (n := n) (I := I) (code := tryLane R ok q o g h s d al ar) (fun j hj ls m1 hi => ?_) n 0 (Nat.zero_add n) (ls.set ok (bool true)) m
    ⟨hl.set hok _, 0, Nat.le_refl 0, rfl, List.getElem?_set_self so_, fun i hi => absurd hi (Nat.not_lt_zero i), fun h => absurd h (Nat.lt_irrefl 0)⟩
  · rw [List.range_eq_range']
    refine Nest.Meets.imp _ ?_ _ main
    rintro ⟨l, s', m'⟩ ⟨h0, h1, e, he, hm, hk1, hp1, hn⟩
    dsimp only at h0 h1 hm hk1 ⊢
    have hall : (List.range n).all p = (e == n) := by
      by_cases h : e = n
      · subst h
        rw [beq_self_eq_true, List.all_eq_true]
        exact fun i hi => hp1 i (List.mem_range.mp hi)
      · rw [show (e == n) = false by simpa using h, List.all_eq_false]
        exact ⟨e, List.mem_range.mpr (by omega), by rw [hn (by omega)]; decide⟩
    refine ⟨h0, e == n, row n d.bytes f, h1, hk1, ⟨row e d.bytes f, ?_, ?_⟩, ?_, ?_⟩
    · rw [row_len]; exact Nat.mul_le_mul_right _ he
    · rw [hm]; exact m.puts_wrote _ e (bytes_pos d) _
    · intro h
      have h' : e = n := by simpa using h
      rw [hm, h']; exact m.puts_wrote _ n (bytes_pos d) _
    · rw [lane_try hp hk, show (List.range n).all (fun i => (tyOf h d.bits).fits (num g (BitVec.ofNat s.bits (cell s.bytes (m.slice pa.toNat (n * s.bytes)) i)))) = (e == n) from hall]
  · obtain ⟨hl, e, he, rfl, hk1, hp1, hn⟩ := hi
    have hcl : ∀ (c1 c2 : Option Int), (tryGuard (gtOf g) c1 (q j) (o j) (tryGuard .ltS c2 (q j) (o j) (.do_ [.localGet (o j)] (.fork (.do_ (fitCode R d ar (q j) j) .done) (.do_ [.i32Const 0, .localSet ok] .done) .done)))).closed = true := by
      intro c1 c2; cases c1 <;> cases c2 <;> cases d <;> rfl
    refine Meets.line (line_get (c := ⟨ls, st, _⟩) hk1) ⟨?_, _, st, rfl, ?_, ?_⟩
    · rw [Nest.closed, hcl]; cases g <;> cases s <;> rfl
    · intro hy
      have hej : e = j := by
        by_cases h : e = j
        · exact h
        · rw [show (e == j) = false by simpa using h] at hy; exact absurd rfl hy
      subst hej
      obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hq e hj
      let Z := BitVec.ofInt 64 (z e)
      have sq : q e < ls.length := by rw [hl.size]; exact q1.size
      have k1 := hl.set q1 (.i64 Z)
      have sv : o e < (ls.set (q e) (.i64 Z)).length := by rw [k1.size]; exact q2.size
      have k2 := k1.set q2 (bool true)
      have gq : ∀ b : Bool, ((ls.set (q e) (.i64 Z)).set (o e) (bool b))[q e]? = some (.i64 Z) := fun b => by rw [List.getElem?_set_ne q3.symm]; exact List.getElem?_set_self sq
      have go : ∀ b : Bool, ((ls.set (q e) (.i64 Z)).set (o e) (bool b))[o e]? = some (bool b) := fun b => List.getElem?_set_self sv
      refine Meets.line (d := ⟨(ls.set (q e) (.i64 Z)).set (o e) (bool true), st, m.puts pd.toNat d.bytes f e⟩) ?_ ?_
      · rw [line_append, laneIn_line hl.a (laneLoad_bytes g s) hj ha.a (ha.apart.part (Nat.le_of_lt hj)), Option.bind_some, line_append, extCode, word_line, Option.bind_some,
          line_cons (line_set sq), line_cons (c' := ⟨_, .i32 1 :: st, _⟩) rfl]
        exact line_set sv
      · refine tryGuard_meets (gq _) (go _) ?_
        rw [List.set_set]
        refine tryGuard_meets (gq _) (go _) ?_
        rw [List.set_set, show ((true && _) && _) = p e from try_fits (g := g) (h := h) (d := d) (BitVec.ofNat s.bits (cell s.bytes (m.slice pa.toNat (n * s.bytes)) e))]
        have k3 := k1.set q2 (bool (p e))
        refine Meets.line (line_get (c := ⟨_, st, _⟩) (go (p e))) ⟨by cases d <;> rfl, rfl, _, st, rfl, ?_, ?_⟩
        · intro h1
          have hpe : p e = true := by
            cases h : p e
            · rw [h] at h1; exact absurd rfl h1
            · rfl
          have ok4 : ((ls.set (q e) (.i64 Z)).set (o e) (bool (p e)))[ok]? = some (bool (e + 1 == e + 1)) := by
            rw [List.getElem?_set_ne q5, List.getElem?_set_ne q4, hk1, beq_self_eq_true, beq_self_eq_true]
          have fine : ∀ i, i < e + 1 → p i = true := by
            intro i hi
            by_cases h : i = e
            · rw [h]; exact hpe
            · exact hp1 i (by omega)
          by_cases hd : d = .b64
          · subst hd
            have e7 : line most (fitCode R .b64 ar (q e) e) ⟨(ls.set (q e) (.i64 Z)).set (o e) (bool (p e)), st, m.puts pd.toNat Shape.b64.bytes f e⟩ =
                some ⟨(ls.set (q e) (.i64 Z)).set (o e) (bool (p e)), st, m.puts pd.toNat Shape.b64.bytes f (e + 1)⟩ := by
              unfold fitCode
              rw [ite_eq_left rfl, line_cons (line_get (c := ⟨_, st, _⟩) k3.d), line_cons (line_get (c := ⟨_, _, _⟩) (gq _))]
              exact line_store (z := Z.toNat) rfl (Memory.store_puts ha.d hj rfl)
            exact Meets.line e7 ⟨rfl, k3, e + 1, Nat.le_refl _, rfl, ok4, fine, fun h => absurd h (Nat.lt_irrefl _)⟩
          · have h32 : d.bits ≤ 32 := by cases d <;> first | exact absurd rfl hd | decide
            have sT : R.t e < ((ls.set (q e) (.i64 Z)).set (o e) (bool (p e))).length := by rw [k3.size]; exact (ht e hj).size
            have k5 := k3.set (ht e hj) (.i32 (Z.setWidth 32))
            have e7 : line most (fitCode R d ar (q e) e) ⟨(ls.set (q e) (.i64 Z)).set (o e) (bool (p e)), st, m.puts pd.toNat d.bytes f e⟩ =
                some ⟨((ls.set (q e) (.i64 Z)).set (o e) (bool (p e))).set (R.t e) (.i32 (Z.setWidth 32)), st, m.puts pd.toNat d.bytes f (e + 1)⟩ := by
              unfold fitCode
              rw [ite_eq_right hd, line_append, line_cons (line_get (c := ⟨_, st, _⟩) (gq _)), show line most [.cvt .wrap] ⟨_, .i64 Z :: st, m.puts pd.toNat d.bytes f e⟩ = some ⟨_, .i32 (Z.setWidth 32) :: st, _⟩ from rfl,
                Option.bind_some]
              unfold laneOut
              rw [line_cons (line_set sT), line_cons (line_get (c := ⟨_, st, _⟩) k5.d), line_cons (line_get (c := ⟨_, _, _⟩) (List.getElem?_set_self sT))]
              refine line_store (laneStore_number d hd _) (by
                rw [laneStore_bytes]
                refine Memory.store_puts ha.d hj ?_
                show _ = (BitVec.ofInt d.bits (z e)).toNat % 256 ^ d.bytes
                rw [octet_pow, Nat.mod_eq_of_lt (BitVec.isLt _)]
                exact low_same _ _ (by rw [low_ofInt (by decide), low_ofInt h32]))
            exact Meets.line e7 ⟨rfl, k5, e + 1, Nat.le_refl _, rfl, by rw [List.getElem?_set_ne q6]; exact ok4, fine, fun h => absurd h (Nat.lt_irrefl _)⟩
        · intro h1
          have hpe : p e = false := by
            cases h : p e
            · rfl
            · rw [h] at h1; exact absurd h1 (by decide)
          have so4 : ok < ((ls.set (q e) (.i64 Z)).set (o e) (bool (p e))).length := by rw [k3.size]; exact hok.size
          refine Meets.line (d := ⟨((ls.set (q e) (.i64 Z)).set (o e) (bool (p e))).set ok (bool false), st, m.puts pd.toNat d.bytes f e⟩) (by rw [line_cons (c' := ⟨_, .i32 0 :: st, _⟩) rfl]; exact line_set so4)
            ⟨rfl, k3.set hok (bool false), e, Nat.le_succ e, rfl, ?_, hp1, fun _ => hpe⟩
          rw [show (e == e + 1) = false by simp]; exact List.getElem?_set_self so4
    · intro hy
      have hej : e ≠ j := by
        intro h; subst h
        rw [beq_self_eq_true] at hy; exact absurd hy (by decide)
      have hlt : e < j := by omega
      exact ⟨rfl, hl, e, by omega, rfl, by rw [hk1, show (e == j) = false by simpa using hej, show (e == j + 1) = false by simp; omega], hp1, fun _ => hn hlt⟩

end

end Wasm.VecIr

import IrCode.Trace
set_option autoImplicit false

namespace Ir.Code

open Checked (W128 Node ValOff)

def Spells (m : Mem) (p : Word) (k : Nat) (bs : List UInt8) : Prop :=
  ∀ i b, bs[i]? = some b → m.byte (p + BitVec.ofNat 64 (k + i)) = some b

structure NodeAt (m : Mem) (p : Word) (k : Nat) (x : Node) : Prop where
  tag : Spells m p k (bytes 1 x.k)
  a : Spells m p (k + 4) (bytes 4 x.a)
  b : Spells m p (k + 8) (bytes 4 x.b)

structure WordsAt (m : Mem) (p : Word) (k : Nat) (x : W128) : Prop where
  hi : Spells m p k (bytes 8 x.hi.toNat)
  lo : Spells m p (k + 8) (bytes 8 x.lo.toNat)

def Stated.size : Nat := 168

structure StatedAt (m : Mem) (p : Word) (st : List Checked.Triple) : Prop where
  room : Room m p Stated.size
  few : st.length ≤ 4
  count : Spells m p 0 (bytes 8 st.length)
  src : ∀ i x, st[i]? = some x → NodeAt m p (8 + 12 * i) x.1
  dst : ∀ i x, st[i]? = some x → NodeAt m p (56 + 12 * i) x.2.1
  weight : ∀ i x, st[i]? = some x → WordsAt m p (104 + 16 * i) x.2.2

structure Only (p : Word) (s : Nat) (m n : Mem) : Prop where
  live : n.live = m.live
  thread : n.thread = m.thread
  rest : ∀ x, ¬ (x - p).toNat < s → n.byte x = m.byte x

theorem Only.refl (p : Word) (s : Nat) (m : Mem) : Only p s m m := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem Only.trans {p : Word} {s : Nat} {a b c : Mem} (h : Only p s a b) (k : Only p s b c) : Only p s a c where
  live := k.live.trans h.live
  thread := k.thread.trans h.thread
  rest x hx := (k.rest x hx).trans (h.rest x hx)

theorem Only.write {p : Word} {s k : Nat} {m : Mem} {cs : Cells} (h : k + cs.length ≤ s) (hs : s ≤ 2 ^ 64) :
    Only p s m (m.write (p + BitVec.ofNat 64 k) cs) where
  live := Mem.write_live _ _ _
  thread := write_thread _ _ _
  rest x hx := write_away (fun ⟨a, b⟩ => hx (by omega)) (by omega)

theorem write_off {m : Mem} {p : Word} {k j : Nat} {cs : Cells} (hk : k + cs.length ≤ 2 ^ 64) (hj : j < 2 ^ 64) :
    (m.write (p + BitVec.ofNat 64 k) cs).byte (p + BitVec.ofNat 64 j) =
      if k ≤ j ∧ j < k + cs.length then cs.getD (j - k) none else m.byte (p + BitVec.ofNat 64 j) := by
  rw [write_byte _ _ _ _ (by omega)]
  have h1 := p.isLt
  have e : k < 2 ^ 64 → ((p + BitVec.ofNat 64 j) - (p + BitVec.ofNat 64 k)).toNat = if k ≤ j then j - k else 2 ^ 64 + j - k := by
    intro hk
    rw [dist, past, past]
    split <;> omega
  by_cases c : k ≤ j ∧ j < k + cs.length
  · rw [ite_eq_left c, e (by omega), ite_eq_left c.1, ite_eq_left (by omega)]
  · rw [ite_eq_right c, ite_eq_right]
    by_cases hk : k < 2 ^ 64
    · rw [e hk]
      split <;> omega
    · omega

theorem Spells.keep {m : Mem} {p : Word} {k j : Nat} {bs : List UInt8} {cs : Cells} (h : Spells m p j bs)
    (hk : k + cs.length ≤ 2 ^ 64) (hj : j + bs.length ≤ 2 ^ 64) (hd : j + bs.length ≤ k ∨ k + cs.length ≤ j) :
    Spells (m.write (p + BitVec.ofNat 64 k) cs) p j bs := by
  intro i b hb
  have := (List.getElem?_eq_some_iff.mp hb).1
  rw [write_off hk (by omega), ite_eq_right (by omega)]
  exact h i b hb

theorem Spells.wrote {m : Mem} {p : Word} {k d : Nat} {bs : List UInt8} {cs : Cells} (hk : k + cs.length ≤ 2 ^ 64)
    (h : ∀ i b, bs[i]? = some b → cs[d + i]? = some (some b)) : Spells (m.write (p + BitVec.ofNat 64 k) cs) p (k + d) bs := by
  intro i b hb
  have g := h i b hb
  have := (List.getElem?_eq_some_iff.mp g).1
  rw [write_off hk (by omega), ite_eq_left (by omega), show k + d + i - k = d + i by omega, List.getD_eq_getElem?_getD, g]
  rfl

theorem bytes_length : ∀ n z, (bytes n z).length = n
  | 0, _ => rfl
  | n + 1, z => by simp [bytes, bytes_length n]

theorem bytes_mod : ∀ n z, bytes n (z % 256 ^ n) = bytes n z
  | 0, _ => rfl
  | n + 1, z => by
    have e : z % 256 ^ (n + 1) = z % 256 + 256 * (z / 256 % 256 ^ n) := by rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul]
    have d : z % 256 ^ (n + 1) / 256 = z / 256 % 256 ^ n := by rw [e]; omega
    have c : UInt8.ofNat (z % 256 ^ (n + 1)) = UInt8.ofNat z := by
      apply UInt8.toNat_inj.mp
      rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat', e]
      omega
    unfold bytes
    rw [d, c, bytes_mod n]

theorem node_cells (x : Node) : wcheck.tab.types.store 10 (node x) =
    cells (bytes 1 x.k) ++ List.replicate 3 none ++ cells (bytes 4 x.a) ++ cells (bytes 4 x.b) := by
  rw [← bytes_mod 1 x.k, ← bytes_mod 4 x.a, ← bytes_mod 4 x.b]
  rfl

theorem words_cells (x : W128) : wcheck.tab.types.store 1 (w128 x) = cells (bytes 8 x.hi.toNat) ++ cells (bytes 8 x.lo.toNat) := by
  rw [← bytes_mod 8 x.hi.toNat, ← bytes_mod 8 x.lo.toNat]
  rfl

theorem count_cells (n : Nat) : wcheck.tab.types.store 2 (num n) = cells (bytes 8 n) := by
  rw [← bytes_mod 8 n]
  rfl

theorem act_addrElem {F : Fixed} {B : Tables} {m : Mem} {fill : Raw} {ty : Option Ty} {tys : List (Option Ty)} {a : Word} {i : Int}
    (h : 0 ≤ i) : act F B m fill .addrElem ty tys [.addr a, .int i] =
      .val (some (.addr (a + BitVec.ofNat 64 (i.toNat * B.types.elem ((tys.getD 0 none).getD 0))))) m := by
  show Act.val (some (Val.addr (a + BitVec.ofInt 64 (i * (B.types.elem ((tys.getD 0 none).getD 0) : Nat))))) m = _
  conv => lhs; rw [← Int.toNat_of_nonneg h]
  rfl

theorem act_checkBounds {F : Fixed} {B : Tables} {m : Mem} {fill : Raw} {ty : Option Ty} {tys : List (Option Ty)} {a : Int} {b : UInt64}
    (h : 0 ≤ a) : act F B m fill .checkBounds ty tys [.int a, word b] = if a.toNat < b.toNat then .val none m else .trap .bounds := by
  show (if a < (b.toNat : Int) then Act.val none m else _) = _
  by_cases c : a < (b.toNat : Int)
  · rw [ite_eq_left c, ite_eq_left (by omega)]
  · rw [ite_eq_right c, ite_eq_right (by omega)]

theorem add_two (p : Word) (a b : Nat) : p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem do_add_size {m : Mem} {a b : Int} (h : 0 ≤ a + b ∧ a + b < 2 ^ 64) :
    Res.act (.int false .size) m (Arith.run (Key.int false .size).it .add (Val.int a).toInt (Val.int b).toInt) =
      .val (some (.int (a + b))) m := by
  show Res.act _ m ((IT.mk false 64).keep (a + b)) = _
  unfold IT.keep IT.fits
  rw [ite_eq_left (by simp [IT.lo, IT.hi]; omega)]
  rfl

theorem load_size {T : Types} {t : Ty} {r : Raw} (h : T.key t = .int false .size) : T.load t r = .int (r.nat 0 8 : Nat) := by
  unfold Types.load Types.depth Types.decode
  rw [h]
  have : r.nat 0 8 < 256 ^ 8 := by simpa [Raw.nat, Raw.at] using nat_lt (r.at 0 8)
  show Val.int ((IT.mk false 64).wrap (r.nat 0 8 : Nat)) = _
  rw [wrap_size, Nat.mod_eq_of_lt this]

theorem Spells.start {m : Mem} {p : Word} {k n z : Nat} (h : Spells m p k (bytes n z)) (fill : Raw) :
    (m.raw (p + BitVec.ofNat 64 k) fill).nat 0 n = z % 256 ^ n :=
  read_bytes fun i b hb => by rw [add_two]; exact h i b hb

theorem at_part (A C : Cells) {bs : List UInt8} {i d : Nat} {b : UInt8} (h : bs[i]? = some b) (hd : A.length = d) :
    (A ++ (cells bs ++ C))[d + i]? = some (some b) := by
  have := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_right (by omega), show d + i - A.length = i by omega,
    List.getElem?_append_left (by unfold cells; simpa using this)]
  unfold cells
  rw [List.getElem?_map, h]
  rfl

theorem Spells.part {m : Mem} {p : Word} {k d : Nat} {bs : List UInt8} {cs : Cells} (A C : Cells) (hc : cs = A ++ (cells bs ++ C))
    (hd : A.length = d) (hk : k + cs.length ≤ 2 ^ 64) : Spells (m.write (p + BitVec.ofNat 64 k) cs) p (k + d) bs :=
  Spells.wrote hk fun i b hb => by rw [hc]; exact at_part A C hb hd

theorem node_length (x : Node) : (wcheck.tab.types.store 10 (node x)).length = 12 := store_length _ _ _
theorem words_length (x : W128) : (wcheck.tab.types.store 1 (w128 x)).length = 16 := store_length _ _ _
theorem count_length (n : Nat) : (wcheck.tab.types.store 2 (num n)).length = 8 := store_length _ _ _

section
variable {m : Mem} {p : Word} {k j : Nat} {cs : Cells}

theorem NodeAt.wrote (x : Node) (hk : k + 12 ≤ 2 ^ 64) :
    NodeAt (m.write (p + BitVec.ofNat 64 k) (wcheck.tab.types.store 10 (node x))) p k x where
  tag := Spells.part (d := 0) [] _ (by rw [node_cells]; simp only [List.append_assoc, List.nil_append]; rfl) rfl (by rw [node_length]; exact hk)
  a := Spells.part (d := 4) (cells (bytes 1 x.k) ++ List.replicate 3 none) _
    (by rw [node_cells]; simp only [List.append_assoc]; rfl) rfl (by rw [node_length]; exact hk)
  b := Spells.part (d := 8) (cells (bytes 1 x.k) ++ List.replicate 3 none ++ cells (bytes 4 x.a)) []
    (by rw [node_cells]; simp only [List.append_assoc, List.append_nil]) rfl (by rw [node_length]; exact hk)

theorem WordsAt.wrote (x : W128) (hk : k + 16 ≤ 2 ^ 64) :
    WordsAt (m.write (p + BitVec.ofNat 64 k) (wcheck.tab.types.store 1 (w128 x))) p k x where
  hi := Spells.part (d := 0) [] _ (by rw [words_cells]; rfl) rfl (by rw [words_length]; exact hk)
  lo := Spells.part (d := 8) (cells (bytes 8 x.hi.toNat)) []
    (by rw [words_cells]; simp only [List.append_nil]) rfl (by rw [words_length]; exact hk)

theorem NodeAt.keep {x : Node} (h : NodeAt m p j x) (hk : k + cs.length ≤ 2 ^ 64) (hj : j + 12 ≤ 2 ^ 64)
    (hd : j + 12 ≤ k ∨ k + cs.length ≤ j) : NodeAt (m.write (p + BitVec.ofNat 64 k) cs) p j x where
  tag := h.tag.keep hk (by rw [bytes_length]; omega) (by rw [bytes_length]; omega)
  a := h.a.keep hk (by rw [bytes_length]; omega) (by rw [bytes_length]; omega)
  b := h.b.keep hk (by rw [bytes_length]; omega) (by rw [bytes_length]; omega)

theorem WordsAt.keep {x : W128} (h : WordsAt m p j x) (hk : k + cs.length ≤ 2 ^ 64) (hj : j + 16 ≤ 2 ^ 64)
    (hd : j + 16 ≤ k ∨ k + cs.length ≤ j) : WordsAt (m.write (p + BitVec.ofNat 64 k) cs) p j x where
  hi := h.hi.keep hk (by rw [bytes_length]; omega) (by rw [bytes_length]; omega)
  lo := h.lo.keep hk (by rw [bytes_length]; omega) (by rw [bytes_length]; omega)

end

def pushed (m : Mem) (p : Word) (i : Nat) (f t : Node) (w : W128) : Mem :=
  (((m.write (p + BitVec.ofNat 64 (8 + 12 * i)) (wcheck.tab.types.store 10 (node f))).write
    (p + BitVec.ofNat 64 (56 + 12 * i)) (wcheck.tab.types.store 10 (node t))).write
    (p + BitVec.ofNat 64 (104 + 16 * i)) (wcheck.tab.types.store 1 (w128 w))).write
    (p + BitVec.ofNat 64 0) (wcheck.tab.types.store 2 (num (i + 1)))

theorem pushed_at {m : Mem} {p : Word} {st : List Checked.Triple} {f t : Node} {w : W128} (h : StatedAt m p st) (hi : st.length < 4) :
    StatedAt (pushed m p st.length f t w) p (Checked.push st f t w) ∧ Only p Stated.size m (pushed m p st.length f t w) := by
  have n1 := node_length f
  have n2 := node_length t
  have n3 := words_length w
  have n4 := count_length (st.length + 1)
  have only : Only p Stated.size m (pushed m p st.length f t w) := by
    unfold pushed Stated.size
    exact (((Only.write (by omega) (by omega)).trans (Only.write (by omega) (by omega))).trans (Only.write (by omega) (by omega))).trans
      (Only.write (by omega) (by omega))
  refine ⟨?_, only⟩
  unfold Checked.push
  rw [ite_eq_right (by omega)]
  have split : ∀ {i x}, (st ++ [(f, t, w)])[i]? = some x → (i < st.length ∧ st[i]? = some x) ∨ (i = st.length ∧ x = (f, t, w)) := by
    intro i x hx
    by_cases c : i < st.length
    · exact .inl ⟨c, by rwa [List.getElem?_append_left c] at hx⟩
    · have := (List.getElem?_eq_some_iff.mp hx).1
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      have e : i = st.length := by omega
      subst e
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hx
      exact .inr ⟨rfl, (Option.some.inj hx).symm⟩
  constructor
  · exact h.room.same only.live
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · rw [List.length_append]
    exact Spells.part (k := 0) (d := 0) [] [] (by rw [count_cells]; simp) rfl (by omega)
  · intro i x hx
    unfold pushed
    rcases split hx with ⟨c, hx⟩ | ⟨rfl, rfl⟩
    · exact ((((h.src i x hx).keep (by omega) (by omega) (by omega)).keep (by omega) (by omega) (by omega)).keep
        (by omega) (by omega) (by omega)).keep (by omega) (by omega) (by omega)
    · exact (((NodeAt.wrote f (by omega)).keep (by omega) (by omega) (by omega)).keep
        (by omega) (by omega) (by omega)).keep (by omega) (by omega) (by omega)
  · intro i x hx
    unfold pushed
    rcases split hx with ⟨c, hx⟩ | ⟨rfl, rfl⟩
    · exact ((((h.dst i x hx).keep (by omega) (by omega) (by omega)).keep (by omega) (by omega) (by omega)).keep
        (by omega) (by omega) (by omega)).keep (by omega) (by omega) (by omega)
    · exact ((NodeAt.wrote t (by omega)).keep (by omega) (by omega) (by omega)).keep (by omega) (by omega) (by omega)
  · intro i x hx
    unfold pushed
    rcases split hx with ⟨c, hx⟩ | ⟨rfl, rfl⟩
    · exact ((((h.weight i x hx).keep (by omega) (by omega) (by omega)).keep (by omega) (by omega) (by omega)).keep
        (by omega) (by omega) (by omega)).keep (by omega) (by omega) (by omega)
    · exact (WordsAt.wrote w (by omega)).keep (by omega) (by omega) (by omega)

section
variable {W : World} {m : Mem} {p : Word}

theorem at_most {i : Nat} (h : i < 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

theorem Stated.push.spec (st : List Checked.Triple) (f t : Node) (w : W128) (h : StatedAt m p st) :
    Spec W wcheck wcheck.at.Stated.push [.addr p, node f, node t, w128 w] m
    fun v n => v = none ∧ StatedAt n p (Checked.push st f t w) ∧ Only p Stated.size m n := by
  have count : ∀ fill, wcheck.tab.types.load 2 (m.raw (p + 0#64) fill) = .int ((st.length : Nat) : Int) := fun fill => by
    rw [load_size rfl, h.count.start fill, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h.few (by decide))]
  ir_open wcheck.Stated.push 10
  have few := h.few
  by_cases full : st.length = 4
  · have c : ∀ fill, wcheck.tab.types.load 2 (m.raw (p + 0#64) fill) = .int 4 := fun fill => by rw [count, full]; rfl
    ir_mem [↓load_in h.room, c, decide_true]
    unfold Checked.push
    rw [ite_eq_left (by omega)]
    exact ⟨h, Only.refl _ _ _⟩
  · have done := pushed_at (f := f) (t := t) (w := w) h (by omega)
    rcases at_most (i := st.length) (by omega) with e | e | e | e <;> rw [e] at done count
    · have c : ∀ fill, wcheck.tab.types.load 2 (m.raw (p + 0#64) fill) = .int 0 := count
      ir_mem [↓load_in h.room, c, act_addrElem, act_checkBounds, ↓elemOf, add_two, do_add_size, store_in h.room, decide_false, Nat.reduceMul, Int.reduceAdd]
      exact done
    · have c : ∀ fill, wcheck.tab.types.load 2 (m.raw (p + 0#64) fill) = .int 1 := count
      ir_mem [↓load_in h.room, c, act_addrElem, act_checkBounds, ↓elemOf, add_two, do_add_size, store_in h.room, decide_false, Nat.reduceMul, Int.reduceAdd]
      exact done
    · have c : ∀ fill, wcheck.tab.types.load 2 (m.raw (p + 0#64) fill) = .int 2 := count
      ir_mem [↓load_in h.room, c, act_addrElem, act_checkBounds, ↓elemOf, add_two, do_add_size, store_in h.room, decide_false, Nat.reduceMul, Int.reduceAdd]
      exact done
    · have c : ∀ fill, wcheck.tab.types.load 2 (m.raw (p + 0#64) fill) = .int 3 := count
      ir_mem [↓load_in h.room, c, act_addrElem, act_checkBounds, ↓elemOf, add_two, do_add_size, store_in h.room, decide_false, Nat.reduceMul, Int.reduceAdd]
      exact done

structure Small (x : Node) : Prop where
  k : x.k < 2 ^ 8
  a : x.a < 2 ^ 32
  b : x.b < 2 ^ 32

theorem Stated.push.call {st : List Checked.Triple} {f t : Node} {w : W128} {K : Post} {ty : Option Ty} (h : StatedAt m p st)
    (hf : Small f) (ht : Small t) (hr : Fn.gives wcheck.Stated.push ty = true)
    (hk : ∀ n, StatedAt n p (Checked.push st f t w) → Only p Stated.size m n → K none n) :
    Callee W wcheck ty wcheck.at.Stated.push [.addr p, .agg [.int f.k, .int f.a, .int f.b], .agg [.int t.k, .int t.a, .int t.b],
      .agg [word w.hi, word w.lo]] m K :=
  Callee.of (push.spec st f t w h) rfl rfl
    (by ir_fits [wcheck.Stated.push, fn, hf.k, hf.a, hf.b, ht.k, ht.a, ht.b, show wcheck.tab.types.wide 14 = false from rfl, Bool.not_false]) hr
    fun _ _ ⟨a, b, c⟩ => a ▸ hk _ b c

theorem Cx.push_eq_k.spec (cx : Word) (st : List Checked.Triple) (a : Node) (o : ValOff) (c : W128) (sub : Bool)
    (h : StatedAt m p st) (ha : Small a) (ho : Small o.n) :
    Spec W wcheck wcheck.at.Cx.push_eq_k [.addr cx, node a, valOff o, w128 c, .bool sub, .addr p] m
    fun v n => v = none ∧ StatedAt n p (Checked.pushEqK st a o c sub) ∧ Only p Stated.size m n := by
  ir_open wcheck.Cx.push_eq_k 10
  cases sub <;> ir_mem [node, valOff, num, ↓w_add_raw.call, ↓w_sub_raw.call, ↓w_neg_raw.call] <;>
    exact Stated.push.call h ha ho rfl fun _ h1 o1 => Stated.push.call h1 ho ha rfl fun _ h2 o2 => ⟨h2, o1.trans o2⟩

theorem Cx.push_eq_k.call {cx : Word} {st : List Checked.Triple} {a : Node} {o : ValOff} {c : W128} {sub : Bool} {K : Post}
    {ty : Option Ty} (h : StatedAt m p st) (ha : Small a) (ho : Small o.n) (hr : Fn.gives wcheck.Cx.push_eq_k ty = true)
    (hk : ∀ n, StatedAt n p (Checked.pushEqK st a o c sub) → Only p Stated.size m n → K none n) :
    Callee W wcheck ty wcheck.at.Cx.push_eq_k [.addr cx, node a, valOff o, w128 c, .bool sub, .addr p] m K :=
  Callee.of (push_eq_k.spec cx st a o c sub h ha ho) rfl rfl
    (by ir_fits [wcheck.Cx.push_eq_k, fn, node, valOff, num, ha.k, ha.a, ha.b, ho.k, ho.a, ho.b, show wcheck.tab.types.wide 14 = false from rfl,
      show wcheck.tab.types.wide 23 = false from rfl, Bool.not_false]) hr
    fun _ _ ⟨a, b, c⟩ => a ▸ hk _ b c

theorem Cx.push_pair_eq.spec (cx : Word) (st : List Checked.Triple) (a b : Node) (h : StatedAt m p st) (ha : Small a) (hb : Small b) :
    Spec W wcheck wcheck.at.Cx.push_pair_eq [.addr cx, node a, node b, .addr p] m
    fun v n => v = none ∧ StatedAt n p (Checked.pushPairEq st a b) ∧ Only p Stated.size m n := by
  ir_open wcheck.Cx.push_pair_eq 10
  ir_mem []
  exact Cx.push_eq_k.call (o := ⟨b, W128.zero⟩) (c := W128.zero) (sub := false) h ha hb rfl fun _ h1 o1 => ⟨h1, o1⟩

end

end Ir.Code

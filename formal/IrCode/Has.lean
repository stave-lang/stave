import IrCode.Stated
set_option autoImplicit false

namespace Ir.Code

open Checked (W128 Node Triple)

theorem raw_skip {m : Mem} {a : Word} {fill : Raw} {o n : Nat} :
    (m.raw a fill).nat o n = (m.raw (a + BitVec.ofNat 64 o) fun i => fill (o + i)).nat 0 n := by
  unfold Raw.nat Raw.at Mem.raw
  congr 1
  apply List.map_congr_left
  intro i _
  rw [add_two, Nat.zero_add]

theorem Spells.inner {m : Mem} {p : Word} {k o n z : Nat} (h : Spells m p (k + o) (bytes n z)) (fill : Raw) :
    (m.raw (p + BitVec.ofNat 64 k) fill).nat o n = z % 256 ^ n := by
  rw [raw_skip, add_two]
  exact h.start _

theorem wrap_small {b n : Nat} (h : n < 2 ^ b) : (IT.mk false b).wrap (n : Int) = n := by
  unfold IT.wrap IT.rep
  simp only [Bool.false_eq_true, false_and, ite_false]
  rw [show ((n : Int) % ((2 ^ b : Nat) : Int)).toNat = n % 2 ^ b by omega, Nat.mod_eq_of_lt h]

theorem NodeAt.load {m : Mem} {p : Word} {k : Nat} {x : Node} (h : NodeAt m p k x) (s : Small x) (fill : Raw) :
    wcheck.tab.types.load 10 (m.raw (p + BitVec.ofNat 64 k) fill) = .agg [.int x.k, .int x.a, .int x.b] := by
  show Val.agg [.int ((IT.mk false 8).wrap (((m.raw (p + BitVec.ofNat 64 k) fill).nat 0 1 : Nat))),
    .int ((IT.mk false 32).wrap (((m.raw (p + BitVec.ofNat 64 k) fill).nat 4 4 : Nat))),
    .int ((IT.mk false 32).wrap (((m.raw (p + BitVec.ofNat 64 k) fill).nat 8 4 : Nat)))] = _
  rw [h.tag.start, h.a.inner, h.b.inner, Nat.mod_eq_of_lt (show x.k < 256 ^ 1 from s.k), Nat.mod_eq_of_lt (show x.a < 256 ^ 4 from s.a),
    Nat.mod_eq_of_lt (show x.b < 256 ^ 4 from s.b), wrap_small s.k, wrap_small s.a, wrap_small s.b]

theorem Spells.word {m : Mem} {p : Word} {k : Nat} {x : UInt64} {T : Types} {t : Ty} (h : Spells m p k (bytes 8 x.toNat))
    (ht : T.key t = .int false .w64) (fill : Raw) : T.load t (m.raw (p + BitVec.ofNat 64 k) fill) = word x := by
  unfold Types.load Types.depth Types.decode
  rw [ht]
  show Val.int ((IT.mk false 64).wrap (((m.raw (p + BitVec.ofNat 64 k) fill).nat 0 8 : Nat))) = _
  rw [h.start, Nat.mod_eq_of_lt (show x.toNat < 256 ^ 8 from x.toNat_lt), wrap_small x.toNat_lt]
  rfl

theorem size_add_lit {T : Types} {t u : Ty} {a : Nat} (h : T.key t = .int false .size) {z : Int} (hz : 0 ≤ z) :
    Total.run T t u .addWrap (.int a) (.int z) = .int (((a + z.toNat) % 2 ^ 64 : Nat) : Int) := by
  rw [← size_add (u := u) h, Int.toNat_of_nonneg hz]

theorem block_but {F : Fixed} {B : Tables} {call : Calls} {Q : Post} {e : Names} {m : Mem} {bs : List Block} {n : Nat} {b : Bid} {as : List Val}
    (_ : b ≠ 1) : wpBlock F B call Q bs (n + 1) b as e m = wpOpen F B call (wpBlock F B call Q bs n) Q e m as (blockAt bs b) := rfl

theorem within_of {T : Types} {t : Ty} {k s : Nat} (h : k + (T.lay t).size ≤ s) : within T t k s = true := decide_eq_true h

macro "ir_loop" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| ir_eval [-block_succ, block_but, act_addrField, act_store, act_load, ↓offsetOf, ↓pointeeOf, ↓layOf, ↓withinOf, ↓selfOf, ↓ptrOf, ↓elemOf,
    act_addrElem, act_checkBounds, add_two, size_add_lit, Mem.write_live, write_thread, Nat.reduceLeDiff, $hs,*])

section
variable {W : World} {m : Mem} {K : Post} {ty : Option Ty}

theorem node_eq.call {x y : Node} (hx : Small x) (hy : Small y) (h : Fn.gives wcheck.node_eq ty = true) :
    Callee W wcheck ty wcheck.at.node_eq [.agg [.int x.k, .int x.a, .int x.b], .agg [.int y.k, .int y.a, .int y.b]] m K ↔
      K (some (.bool (x == y))) m :=
  Callee.iff (node_eq.spec x y) rfl rfl (by ir_fits [wcheck.node_eq, fn, hx.k, hx.a, hx.b, hy.k, hy.a, hy.b]) h

structure Holds (e : Names) (p : Word) (n : Nat) (f t : Node) (w : W128) : Prop where
  self : e.val 0 = .addr p
  f : e.val 1 = .agg [.int f.k, .int f.a, .int f.b]
  t : e.val 2 = .agg [.int t.k, .int t.a, .int t.b]
  w : e.val 3 = .agg [word w.hi, word w.lo]
  count : e.val 5 = .int n

theorem words_same (x w : W128) : (x == w) = (x.hi == w.hi && x.lo == w.lo) := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := w
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, W128.mk.injEq, Bool.and_eq_true]

def Smalls (st : List Triple) : Prop := ∀ x ∈ st, Small x.1 ∧ Small x.2.1

theorem has.loop {p : Word} {st : List Triple} {f t : Node} {w : W128} (h : StatedAt m p st) (hs : Smalls st) (hf : Small f) (ht : Small t) :
    ∀ (j i fuel : Nat) (e : Names), i + j = st.length → 9 * j + 3 ≤ fuel → Holds e p st.length f t w →
      Checked.has st f t w = Checked.has (st.drop i) f t w →
      wpBlock W.toFixed wcheck.tab (Callee W wcheck) (fun v n => v = some (.bool (Checked.has st f t w)) ∧ n = m)
        ((Fn.body wcheck.Stated.has).getD #[]).toList fuel 1 [.int (i : Nat)] e m := by
  intro j
  induction j with
  | zero =>
    intro i fuel e hi hk he inv
    obtain ⟨y, rfl⟩ : ∃ y, fuel = y + 2 := ⟨fuel - 2, by omega⟩
    have lt : ¬ (i : Int) < st.length := by omega
    ir_mem [he.count, lt, decide_false]
    rw [inv, List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ j ih =>
    intro i fuel e hi hk he inv
    obtain ⟨y, rfl⟩ : ∃ y, fuel = y + 9 := ⟨fuel - 9, by omega⟩
    have few := h.few
    have il : i < st.length := by omega
    have lt : (i : Int) < st.length := by omega
    have i4 : i < 4 := by omega
    have pos : (0 : Int) ≤ i := by omega
    have wrap : (i + 1) % 2 ^ 64 = i + 1 := by omega
    have hx : st[i]? = some st[i] := List.getElem?_eq_getElem il
    have cut : st.drop i = st[i] :: st.drop (i + 1) := List.drop_eq_getElem_cons il
    generalize st[i] = x at hx cut
    have sx := hs x (List.mem_of_getElem? hx)
    have again : (x.1 == f && x.2.1 == t && x.2.2 == w) = false → Checked.has st f t w = Checked.has (st.drop (i + 1)) f t w := fun e => by
      rw [inv, cut]
      show ((x.1 == f && x.2.1 == t && x.2.2 == w) || Checked.has (st.drop (i + 1)) f t w) = _
      rw [e]; rfl
    have l1 := (Nat.mul_comm 12 i ▸ h.src i x hx).load sx.1
    have l2 := (Nat.mul_comm 12 i ▸ h.dst i x hx).load sx.2
    have l3 : ∀ fill, wcheck.tab.types.load 0 (m.raw (p + BitVec.ofNat 64 (104 + i * 16 + 0)) fill) = _ :=
      (Nat.mul_comm 16 i ▸ h.weight i x hx).hi.word rfl
    have l4 := (Nat.mul_comm 16 i ▸ h.weight i x hx).lo.word (T := wcheck.tab.types) (t := 0) rfl
    rw [block_succ]
    have w1 : within wcheck.tab.types 10 (8 + i * 12) Stated.size = true := within_of (show 8 + i * 12 + 12 ≤ 168 by omega)
    have w2 : within wcheck.tab.types 10 (56 + i * 12) Stated.size = true := within_of (show 56 + i * 12 + 12 ≤ 168 by omega)
    have w3 : within wcheck.tab.types 0 (104 + i * 16 + 0) Stated.size = true := within_of (show 104 + i * 16 + 0 + 8 ≤ 168 by omega)
    have w4 : within wcheck.tab.types 0 (104 + i * 16 + 8) Stated.size = true := within_of (show 104 + i * 16 + 8 + 8 ≤ 168 by omega)
    ir_loop [he.self, he.f, he.t, he.w, he.count, lt, pos, decide_true, i4, ↓load_in h.room, l1, l2, l3, l4, w1, w2, w3, w4, Int.toNat_natCast,
      ↓node_eq.call sx.1 hf, ↓node_eq.call sx.2 ht, wrap]
    have next : ∀ (k : Nat) {e' : Names}, 9 * j + 3 ≤ k → Holds e' p st.length f t w →
        (x.1 == f && x.2.1 == t && x.2.2 == w) = false →
        wpBlock W.toFixed wcheck.tab (Callee W wcheck) (fun v n => v = some (.bool (Checked.has st f t w)) ∧ n = m)
          ((Fn.body wcheck.Stated.has).getD #[]).toList k 1 [.int ((i + 1 : Nat) : Int)] e' m :=
      fun k e' hk he' no => ih (i + 1) k e' (by omega) hk he' (again no)
    refine ⟨fun a => ⟨fun b => ⟨fun c => ⟨fun d => ?_, fun d => ?_⟩, fun c => ?_⟩, fun b => ?_⟩, fun a => ?_⟩
    · have : Checked.has st f t w = true := by
        rw [inv, cut]
        show ((x.1 == f && x.2.1 == t && x.2.2 == w) || _) = _
        rw [words_same, a, b, c, d]; rfl
      rw [this]
    all_goals
      refine next _ (by omega) ⟨he.self, he.f, he.t, he.w, he.count⟩ ?_
      simp [words_same, *]

theorem Stated.has.spec {p : Word} (st : List Triple) (f t : Node) (w : W128) (h : StatedAt m p st) (hs : Smalls st) (hf : Small f)
    (ht : Small t) : Spec W wcheck wcheck.at.Stated.has [.addr p, node f, node t, w128 w] m
    fun v n => v = some (.bool (Checked.has st f t w)) ∧ n = m := by
  have count : ∀ fill, wcheck.tab.types.load 2 (m.raw (p + 0#64) fill) = .int ((st.length : Nat) : Int) := fun fill => by
    rw [load_size rfl, h.count.start fill, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h.few (by decide))]
  ir_open wcheck.Stated.has 40
  rw [block_succ]
  ir_loop [node, num, ↓load_in h.room, count]
  exact has.loop h hs hf ht st.length 0 39 _ (by omega) (by have := h.few; omega) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl

theorem Stated.has.call {p : Word} {st : List Triple} {f t : Node} {w : W128} (h : StatedAt m p st) (hs : Smalls st) (hf : Small f)
    (ht : Small t) (hr : Fn.gives wcheck.Stated.has ty = true) :
    Callee W wcheck ty wcheck.at.Stated.has [.addr p, node f, node t, w128 w] m K ↔ K (some (.bool (Checked.has st f t w))) m :=
  Callee.iff (has.spec st f t w h hs hf ht) rfl rfl
    (by ir_fits [wcheck.Stated.has, fn, node, num, hf.k, hf.a, hf.b, ht.k, ht.a, ht.b, show wcheck.tab.types.wide 14 = false from rfl, Bool.not_false]) hr

theorem Smalls.push {st : List Triple} {f t : Node} {w : W128} (h : Smalls st) (hf : Small f) (ht : Small t) : Smalls (Checked.push st f t w) := by
  unfold Checked.push
  split
  · exact h
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h x hx
    · cases List.mem_singleton.mp hx; exact ⟨hf, ht⟩

end
end Ir.Code

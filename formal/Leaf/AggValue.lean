import Leaf.Agg
import Leaf.Value

set_option autoImplicit false

namespace Leaf.Agg

open A64Leaf (isScalarTy)

theorem word_int (v : Ir.Val) : v.word = BitVec.ofInt 64 v.toInt := by
  have h : ∀ a : Ir.Word, a = BitVec.ofInt 64 (a.toNat : Int) := by
    intro a
    rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  cases v <;> first | rfl | exact h _

theorem wrap_word (v : Ir.Val) : (Ir.IT.mk false 64).wrap v.toInt = v.word.toNat := by
  rw [word_int]
  simp only [Ir.IT.wrap, Ir.IT.rep, Bool.false_eq_true, false_and, ite_false, BitVec.toNat_ofInt]

theorem len_key {T : Ir.Types} {t : Ir.Ty} (h : isLen T t = true) : T.key t = .int false .size ∧ (T.lay t).size = 8 := by
  simpa [isLen] using h

theorem byte_key {T : Ir.Types} {t : Ir.Ty} (h : isByte T t = true) : T.key t = .int false .w8 ∧ (T.lay t).size = 1 := by
  simpa [isByte] using h

theorem ptr_key {T : Ir.Types} {t : Ir.Ty} (h : isPtr T t = true) :
    ∃ s u, T.key t = .ptr s u ∧ T.wide u = false ∧ T.elem t = 1 ∧ (T.lay t).size = 8 := by
  unfold isPtr at h
  split at h
  · rename_i s u hk
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    exact ⟨s, u, hk, h.1.1, h.1.2, h.2⟩
  · cases h

theorem cast_len {T : Ir.Types} {t : Ir.Ty} (h : isLen T t = true) (v : Ir.Val) :
    Ir.Cast.run T t .exact v = .int v.word.toNat := by
  have hk := (len_key h).1
  unfold Ir.Cast.run
  simp only [hk, Ir.Key.isInt, ite_true, Ir.Key.val, Ir.Key.it, Ir.IntW.bits, wrap_word]

theorem cast_thin {T : Ir.Types} {t u : Ir.Ty} {s : Bool} (hk : T.key t = .ref s u ∨ T.key t = .ptr s u)
    (hw : T.wide u = false) (v : Ir.Val) : Ir.Cast.run T t .exact v = .addr v.word := by
  unfold Ir.Cast.run
  rcases hk with hk | hk <;> simp only [hk] <;> cases v <;> simp [hw, Ir.Val.word]

theorem load_bool {T : Ir.Types} {t : Ir.Ty} (hk : T.key t = .bool) (r : Ir.Raw) : T.load t r = .bool (r 0 != 0) := by
  unfold Ir.Types.load Ir.Types.depth Ir.Types.decode
  simp only [hk]

theorem raw_one (r : Ir.Raw) : r.nat 0 1 = (r 0).toNat := by
  unfold Ir.Raw.nat Ir.Raw.at Ir.nat
  simp

theorem load_byte {T : Ir.Types} {t : Ir.Ty} (h : isByte T t = true) (r : Ir.Raw) : T.load t r = .int (r 0).toNat := by
  have hk := (byte_key h).1
  unfold Ir.Types.load Ir.Types.depth Ir.Types.decode
  simp only [hk, Ir.IntW.bits, Nat.reduceDiv, raw_one]
  have := (r 0).toNat_lt
  simp only [Ir.IT.wrap, Ir.IT.rep, Bool.false_eq_true, false_and, ite_false]
  congr 1
  omega

theorem same_zero (b : UInt8) : (Ir.Val.int (b.toNat : Int)).same (.int 0) = (b == 0) := by
  unfold Ir.Val.same Ir.Val.toInt
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  constructor
  · intro h
    apply UInt8.toNat_inj.mp
    simpa using h
  · rintro rfl; rfl

theorem load_fat {T : Ir.Types} {t u : Ir.Ty} {s : Bool} (hk : T.key t = .ref s u ∨ T.key t = .ptr s u)
    (hw : T.wide u = true) (r : Ir.Raw) : T.load t r = .fat (r.word 0) (r.word 8) := by
  unfold Ir.Types.load Ir.Types.depth Ir.Types.decode
  rcases hk with hk | hk <;> simp [hk, hw]

theorem load_ptr {T : Ir.Types} {t : Ir.Ty} (h : isPtr T t = true) (r : Ir.Raw) : T.load t r = .addr (r.word 0) := by
  obtain ⟨s, u, hk, hw, _, _⟩ := ptr_key h
  unfold Ir.Types.load Ir.Types.depth Ir.Types.decode
  simp [hk, hw]

theorem load_len {T : Ir.Types} {t : Ir.Ty} (h : isLen T t = true) (r : Ir.Raw) : T.load t r = .int (r.word 0).toNat := by
  have hk := (len_key h).1
  unfold Ir.Types.load Ir.Types.depth Ir.Types.decode
  simp only [hk, Ir.IntW.bits, Nat.reduceDiv, Ir.Raw.word]
  simp only [Ir.IT.wrap, Ir.IT.rep, Bool.false_eq_true, false_and, ite_false, BitVec.toNat_ofNat]
  congr 1

theorem raw_next (m : Ir.Mem) (a : Ir.Word) (fill : Ir.Raw) :
    (m.raw (a + 8#64) (fun i => fill (8 + i))).word 0 = (m.raw a fill).word 8 := by
  unfold Ir.Raw.word Ir.Raw.nat Ir.Raw.at
  congr 3
  funext i
  unfold Ir.Mem.raw
  rw [Nat.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem reach_two {m : Ir.Mem} (hf : ∀ r ∈ m.live, r.base.toNat + r.size ≤ 2 ^ 64) {a : Ir.Word}
    (h : m.reach a 16 false = none) : m.reach a 8 false = none ∧ m.reach (a + 8#64) 8 false = none := by
  unfold Ir.Mem.reach at h ⊢
  have h8 : ¬ (8 : Nat) = 0 := by decide
  have h16 : ¬ (16 : Nat) = 0 := by decide
  simp only [h8, h16, ite_false, Bool.not_false, Bool.true_or, Bool.and_true] at h ⊢
  have hany : m.live.any (fun r => r.has a 16) = true := by
    cases hx : m.live.any (fun r => r.has a 16) with
    | true => rfl
    | false => rw [hx] at h; simp at h
  obtain ⟨r, hr, hb⟩ := List.any_eq_true.mp hany
  have hz := hf r hr
  unfold Ir.Region.has at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  have h1 : m.live.any (fun r => r.has a 8) = true := by
    refine List.any_eq_true.mpr ⟨r, hr, ?_⟩
    unfold Ir.Region.has
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  have h2 : m.live.any (fun r => r.has (a + 8#64) 8) = true := by
    refine List.any_eq_true.mpr ⟨r, hr, ?_⟩
    unfold Ir.Region.has
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  simp [h1, h2]

def ev (T : Ir.Types) (e : Ir.Env) : Ir.Opnd → Option Ir.Val
  | .val v => some (e.val v)
  | .int z t => some (match t with | some t => (T.key t).val z | none => .int z)
  | _ => none

theorem ev_opnd {B : Ir.Tables} {e : Ir.Env} {o : Ir.Opnd} {v : Ir.Val} (h : ev B.types e o = some v) (F : Ir.Fixed) :
    Ir.opnd F B e o = v := by
  cases o <;> first | (simp only [ev, Option.some.injEq] at h; exact h) | cases h

inductive Holds (T : Ir.Types) (e : Ir.Env) : Tree → Ir.Val → Prop where
  | one {o : Ir.Opnd} {v : Ir.Val} : ev T e o = some v → Holds T e (.one o) v
  | fat {p n : Ir.Opnd} {a k : Ir.Word} : ev T e p = some (.addr a) → ev T e n = some (.int k.toNat) →
      Holds T e (.fat p n) (.fat a k)
  | nil : Holds T e .nil (.agg [])
  | cons {h t : Tree} {v : Ir.Val} {vs : List Ir.Val} : Holds T e h v → Holds T e t (.agg vs) →
      Holds T e (.cons h t) (.agg (v :: vs))

def pieces : Shape → Ir.Val → Option (List Ir.Val)
  | .one _, v => some [v]
  | .fat, .fat a k => some [.addr a, .int k.toNat]
  | .nil, .agg [] => some []
  | .cons h t, .agg (v :: vs) =>
    match pieces h v, pieces t (.agg vs) with
    | some a, some b => some (a ++ b)
    | _, _ => none
  | _, _ => none

theorem pieces_of {T : Ir.Types} {e : Ir.Env} {t : Tree} {v : Ir.Val} (h : Holds T e t v) :
    ∀ {s : Shape}, t.fits s = true → ∃ vs, pieces s v = some vs ∧ t.flat.map (ev T e) = vs.map some := by
  induction h with
  | one h =>
    intro s hs
    cases s <;> simp only [Tree.fits, Bool.false_eq_true] at hs
    exact ⟨[_], by simp only [pieces]; rfl, by simp [Tree.flat, h]⟩
  | fat h1 h2 =>
    intro s hs
    cases s <;> simp only [Tree.fits, Bool.false_eq_true] at hs
    exact ⟨_, rfl, by simp [Tree.flat, h1, h2]⟩
  | nil =>
    intro s hs
    cases s <;> simp only [Tree.fits, Bool.false_eq_true] at hs
    exact ⟨[], rfl, rfl⟩
  | cons _ _ ih1 ih2 =>
    intro s hs
    cases s <;> simp only [Tree.fits, Bool.false_eq_true, Bool.and_eq_true] at hs
    obtain ⟨a, h1, h2⟩ := ih1 hs.1
    obtain ⟨b, h3, h4⟩ := ih2 hs.2
    exact ⟨a ++ b, by simp only [pieces, h1, h3], by simp [Tree.flat, h2, h4]⟩

theorem flat_len {t : Tree} : ∀ {s : Shape} {v : Ir.Val} {vs : List Ir.Val}, t.fits s = true → pieces s v = some vs →
    t.flat.length = vs.length := by
  induction t with
  | one o =>
    intro s v vs hs hp
    cases s <;> simp only [Tree.fits, Bool.false_eq_true] at hs
    simp only [pieces, Option.some.injEq] at hp
    subst hp; rfl
  | fat p n =>
    intro s v vs hs hp
    cases s <;> simp only [Tree.fits, Bool.false_eq_true] at hs
    cases v <;> simp only [pieces, Option.some.injEq, reduceCtorEq] at hp
    subst hp; rfl
  | nil =>
    intro s v vs hs hp
    cases s <;> simp only [Tree.fits, Bool.false_eq_true] at hs
    cases v with
    | agg xs => cases xs <;> simp only [pieces, Option.some.injEq, reduceCtorEq] at hp; subst hp; rfl
    | _ => simp only [pieces, reduceCtorEq] at hp
  | cons a b ih1 ih2 =>
    intro s v vs hs hp
    cases s <;> simp only [Tree.fits, Bool.false_eq_true, Bool.and_eq_true] at hs
    cases v with
    | agg xs =>
      cases xs with
      | nil => simp only [pieces, reduceCtorEq] at hp
      | cons x xs =>
        simp only [pieces] at hp
        split at hp
        · rename_i y z h1 h2
          cases hp
          simp only [Tree.flat, List.length_append, ih1 hs.1 h1, ih2 hs.2 h2]
        · cases hp
    | _ => simp only [pieces, reduceCtorEq] at hp

theorem holds_of {T : Ir.Types} {e : Ir.Env} {t : Tree} : ∀ {s : Shape} {v : Ir.Val} {vs : List Ir.Val},
    t.fits s = true → pieces s v = some vs → t.flat.map (ev T e) = vs.map some → Holds T e t v := by
  induction t with
  | one o =>
    intro s v vs hs hp he
    cases s <;> simp only [Tree.fits, Bool.false_eq_true] at hs
    simp only [pieces, Option.some.injEq] at hp
    subst hp
    simp only [Tree.flat, List.map_cons, List.map_nil, List.cons.injEq, and_true] at he
    exact .one he
  | fat p n =>
    intro s v vs hs hp he
    cases s <;> simp only [Tree.fits, Bool.false_eq_true] at hs
    cases v <;> simp only [pieces, Option.some.injEq, reduceCtorEq] at hp
    subst hp
    simp only [Tree.flat, List.map_cons, List.map_nil, List.cons.injEq, and_true] at he
    exact .fat he.1 he.2
  | nil =>
    intro s v vs hs hp he
    cases s <;> simp only [Tree.fits, Bool.false_eq_true] at hs
    cases v with
    | agg xs => cases xs <;> simp only [pieces, reduceCtorEq] at hp; exact .nil
    | _ => simp only [pieces, reduceCtorEq] at hp
  | cons a b ih1 ih2 =>
    intro s v vs hs hp he
    cases s <;> simp only [Tree.fits, Bool.false_eq_true, Bool.and_eq_true] at hs
    cases v with
    | agg xs =>
      cases xs with
      | nil => simp only [pieces, reduceCtorEq] at hp
      | cons x xs =>
        simp only [pieces] at hp
        split at hp
        · rename_i y z h1 h2
          cases hp
          simp only [Tree.flat, List.map_append] at he
          obtain ⟨h3, h4⟩ := List.append_inj he (by simp only [List.length_map]; exact flat_len hs.1 h1)
          exact .cons (ih1 hs.1 h1 h3) (ih2 hs.2 h2 h4)
        · cases hp
    | _ => simp only [pieces, reduceCtorEq] at hp

theorem ev_other {T : Ir.Types} {e e1 : Ir.Env} {o : Ir.Opnd} (h : ∀ v, o = .val v → e1.val v = e.val v) :
    ev T e1 o = ev T e o := by
  cases o <;> first | (simp only [ev]; rw [h _ rfl]) | rfl

theorem Holds.keep {T : Ir.Types} {e e1 : Ir.Env} {t : Tree} {v : Ir.Val} {ws : List Ir.Vid}
    (h : Holds T e t v) (ha : t.avoids ws = true) (he : ∀ x, x ∉ ws → e1.val x = e.val x) : Holds T e1 t v := by
  have key : ∀ o ∈ t.flat, ev T e1 o = ev T e o := by
    intro o ho
    refine ev_other fun x hx => he x ?_
    have := List.all_eq_true.mp ha o ho
    subst hx
    simpa using this
  clear ha he
  induction h with
  | one h => exact .one ((key _ (by simp [Tree.flat])).trans h)
  | fat h1 h2 => exact .fat ((key _ (by simp [Tree.flat])).trans h1) ((key _ (by simp [Tree.flat])).trans h2)
  | nil => exact .nil
  | cons _ _ ih1 ih2 =>
    exact .cons (ih1 fun o ho => key o (List.mem_append_left _ ho)) (ih2 fun o ho => key o (List.mem_append_right _ ho))

theorem holds_list {T : Ir.Types} {e : Ir.Env} : ∀ {ts : List Tree} {vs : List Ir.Val}, ts.length = vs.length →
    (∀ (k : Nat) (t : Tree) (v : Ir.Val), ts[k]? = some t → vs[k]? = some v → Holds T e t v) →
    Holds T e (Tree.ofList ts) (.agg vs)
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | t :: ts, v :: vs, h, H =>
    .cons (H 0 t v rfl rfl) (holds_list (Nat.succ.inj h) fun k t v h1 h2 => H (k + 1) t v h1 h2)

theorem holds_nth {T : Ir.Types} {e : Ir.Env} {t : Tree} {v : Ir.Val} (h : Holds T e t v) :
    ∀ {n : Nat} {x : Tree}, t.nth n = some x → ∃ vs y, v = .agg vs ∧ vs[n]? = some y ∧ Holds T e x y := by
  induction h with
  | one _ => intro n x hx; cases n <;> cases hx
  | fat _ _ => intro n x hx; cases n <;> cases hx
  | nil => intro n x hx; cases n <;> cases hx
  | @cons h t v vs h1 _ _ ih2 =>
    intro n x hx
    cases n with
    | zero => cases hx; exact ⟨_, v, rfl, rfl, h1⟩
    | succ n =>
      obtain ⟨ws, y, hw, hy, hh⟩ := ih2 (n := n) (x := x) hx
      cases hw
      exact ⟨_, y, rfl, hy, hh⟩

theorem holds_put {T : Ir.Types} {e : Ir.Env} {t : Tree} {v : Ir.Val} (h : Holds T e t v) :
    ∀ {n : Nat} {x y : Tree} {w : Ir.Val}, t.put n x = some y → Holds T e x w →
      ∃ vs, v = .agg vs ∧ n < vs.length ∧ Holds T e y (.agg (vs.set n w)) := by
  induction h with
  | one _ => intro n x y w hx _; cases n <;> cases hx
  | fat _ _ => intro n x y w hx _; cases n <;> cases hx
  | nil => intro n x y w hx _; cases n <;> cases hx
  | @cons h t v vs h1 h2 _ ih2 =>
    intro n x y w hx hw
    cases n with
    | zero => cases hx; exact ⟨_, rfl, Nat.succ_pos _, .cons hw h2⟩
    | succ n =>
      simp only [Tree.put, Option.map_eq_some_iff] at hx
      obtain ⟨z, hz, rfl⟩ := hx
      obtain ⟨ws, hw', hl, hh⟩ := ih2 hz hw
      cases hw'
      exact ⟨_, rfl, Nat.succ_lt_succ hl, .cons h1 hh⟩

end Leaf.Agg

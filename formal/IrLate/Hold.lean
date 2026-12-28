import IrLate.Hull
import IrElide.Reach
import IrWf.Place
set_option autoImplicit false

namespace Ir.Late

open Elide

def join (a b : Box) : Box := (min a.1 b.1, max a.2 b.2)

def Hulls.inst (T : Elide.Tab) (H : Hulls) (K : Kinds) (i : Inst) : Option Box :=
  if !T.calm i.tys then none else
  match T.B.types.key (i.ty.getD 0) with
  | .int g w => match i.op, i.args with
    | .arith o, [a, b] => (side T.B.types H K a).bind fun x => (side T.B.types H K b).bind fun y => spread ⟨g, w.bits⟩ (.arith o) x y
    | .total o, [a, b] => (side T.B.types H K a).bind fun x => (side T.B.types H K b).bind fun y => spread ⟨g, w.bits⟩ (.total o) x y
    | .total o, [a] => if o = .popcount ∨ o = .clz ∨ o = .ctz then (side T.B.types H K a).bind fun x => spread ⟨g, w.bits⟩ (.total o) x (0, 0) else none
    | .select, [_, a, b] => (side T.B.types H K a).bind fun x => (side T.B.types H K b).bind fun y => some (join x y)
    | .cast .exact, [a] | .cast .wrap, [a] => (side T.B.types H K a).bind (inside ⟨g, w.bits⟩)
    | _, _ => none
  | _ => none

def Hulls.pass (T : Types) (H : Hulls) (K : Kinds) (bs : Array Block) (t : Target) : Bool :=
  match bs[t.blk]? with
  | some b => (b.params.zip t.args).all fun p => match H[p.1.1]? with
    | none => true
    | some r => (side T H K p.2).any (·.within r)
  | none => true

def exits : Term → List Target
  | .br t => [t]
  | .cbr _ t f => [t, f]
  | .switch _ cs d => cs.map (·.2) ++ [d]
  | _ => []

def kindsOf (l : List (Vid × Ty)) : Kinds := l.foldr (fun p m => m.insert p.1 p.2) ∅
def kinds (bs : Array Block) : Kinds := kindsOf (bs.toList.flatMap Block.defs)

def Hulls.stand (T : Elide.Tab) (H : Hulls) (bs : Array Block) : Bool :=
  let K := kinds bs
  (bs[0]?).all (fun b => b.params.all fun p => (H[p.1]?).isNone) && bs.toList.all fun b =>
    b.insts.toList.all (fun i => match i.res with
      | none => true
      | some r => match H[r]? with
        | none => true
        | some k => (H.inst T K i).any (·.within k)) &&
    (exits b.term).all (H.pass T.B.types K bs)

theorem kindsOf_get (v : Vid) : ∀ l : List (Vid × Ty), (kindsOf l)[v]? = l.lookup v
  | [] => by simp [kindsOf]
  | p :: l => by
    have ih := kindsOf_get v l
    show ((kindsOf l).insert p.1 p.2)[v]? = _
    rw [Std.TreeMap.getElem?_insert, List.lookup_cons]
    by_cases h : v = p.1
    · subst h; simp
    · rw [ite_eq_right (fun e => h (Nat.compare_eq_eq.mp e).symm), ih, show (v == p.1) = false from by simpa using h]

theorem within_ok {a b : Box} {z : Int} (h : a.within b = true) (k : a.Holds z) : b.Holds z := by
  simp only [Box.within, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨Int.le_trans h.1 k.1, Int.le_trans k.2 h.2⟩

def Boxed (H : Hulls) (e : Env) : Prop := ∀ (v : Vid) (b : Box) (x : Val), H[v]? = some b → e[v]? = some x → b.Holds x.toInt

section
variable {Z : Starts} {W : World} {A : Module} {H : Hulls} {bs : Array Block}

theorem side_ok {F : Fixed} {f : Frame} (fine : f.Fine A) (hx : A.body? f.fn = some bs) (h : Boxed H f.env) {o : Opnd}
    (hb : ∀ v ∈ o.uses, (f.env[v]?).isSome) {b : Box} (hs : side A.tab.types H (kinds bs) o = some b) : b.Holds (opnd F A.tab f.env o).toInt := by
  cases o with
  | val v =>
    obtain ⟨x, hx'⟩ := Option.isSome_iff_exists.mp (hb v (by simp [Opnd.uses]))
    show b.Holds (f.env.val v).toInt
    rw [val_get hx']
    simp only [side] at hs
    split at hs
    · rename_i b' hb'
      cases hs; exact h v _ x hb' hx'
    · split at hs
      · rename_i t ht
        split at hs
        · rename_i g w hk
          cases hs
          have : A.tyOf f.fn v = some t := by
            simp only [Module.tyOf, hx, Option.bind_some]
            rw [← kindsOf_get]; exact ht
          obtain ⟨z, rfl, hz⟩ := ok_int (fine.typed v x t hx' this) hk
          exact fits_iff.mp hz
        · rename_i hk
          cases hs
          have : A.tyOf f.fn v = some t := by
            simp only [Module.tyOf, hx, Option.bind_some]
            rw [← kindsOf_get]; exact ht
          obtain ⟨z, rfl⟩ := ok_bool (fine.typed v x t hx' this) hk
          cases z <;> exact ⟨by decide, by decide⟩
        · cases hs
      · cases hs
  | int z t =>
    cases t with
    | none => cases hs
    | some t =>
      simp only [side] at hs
      split at hs
      · rename_i g w hk
        cases hs
        simp only [opnd, hk, Key.val, Val.toInt]
        exact ⟨Int.le_refl _, Int.le_refl _⟩
      · cases hs
  | float => cases hs
  | str => cases hs
  | fn => cases hs
  | ty => cases hs

theorem total_run {T : Types} {g : Bool} {w : IntW} {o : Total} {t u : Ty} {x y : Val} {a b r : Box} (k : T.key t = .int g w)
    (h : spread ⟨g, w.bits⟩ (.total o) a b = some r) : (o.run T t u x y).toInt = o.int ⟨g, w.bits⟩ x.toInt y.toInt := by
  cases o <;> simp only [spread, reduceCtorEq] at h <;> simp only [Total.run, k, Key.val, Key.it, Val.toInt]

theorem inst_ok {F : Fixed} {c : Sight} {f : Frame} (fine : f.Fine A) (hx : A.body? f.fn = some bs) (h : Boxed H f.env) {i : Inst}
    (hb : ∀ o ∈ i.args, ∀ v ∈ o.uses, (f.env[v]?).isSome) {r : Box} (hs : H.inst (tabOf A c) (kinds bs) i = some r) (m : Mem) (fill : Raw) :
    (∃ k, act F A.tab m fill i.op i.ty i.tys (i.args.map (opnd F A.tab f.env)) = .trap k) ∨
      ∃ v, act F A.tab m fill i.op i.ty i.tys (i.args.map (opnd F A.tab f.env)) = .val (some v) m ∧ r.Holds v.toInt := by
  unfold Hulls.inst at hs
  split at hs
  · cases hs
  rename_i calm
  have calm := calm_keys (B := tabOf A c) (by simpa using calm)
  split at hs
  · rename_i g w hk
    have hk : A.tab.types.key (i.ty.getD 0) = .int g w := hk
    have sides : ∀ o ∈ i.args, ∀ b, side A.tab.types H (kinds bs) o = some b → b.Holds (opnd F A.tab f.env o).toInt :=
      fun o ho b h' => side_ok fine hx h (hb o ho) h'
    split at hs
    · rename_i o a b ho ha
      obtain ⟨x, h1, hs⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨y, h2, hs⟩ := Option.bind_eq_some_iff.mp hs
      have e := act_arith (B := tabOf A c) (F := F) (m := m) (fill := fill) (o := o) (as := i.args.map (opnd F A.tab f.env)) (param_calm (B := tabOf A c) (op := .arith o) (t := i.ty.getD 0) rfl (by simp) (by simp)
        (by show (A.tab.types.key _).opaque = false; rw [hk]; rfl) calm)
      rw [← ho] at e
      have e : act F A.tab m fill i.op i.ty i.tys (i.args.map (opnd F A.tab f.env)) = _ := e
      rw [e, ha]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
      rw [show (tabOf A c).B = A.tab from rfl, hk]
      cases hz : o.run (Key.int g w).it (opnd F A.tab f.env a).toInt (opnd F A.tab f.env b).toInt with
      | trap k => exact .inl ⟨k, rfl⟩
      | ok z => exact .inr ⟨_, rfl, spread_arith hs (sides a (by simp [ha]) x h1) (sides b (by simp [ha]) y h2) hz⟩
    · rename_i o a b ho ha
      obtain ⟨x, h1, hs⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨y, h2, hs⟩ := Option.bind_eq_some_iff.mp hs
      have e := act_total (B := tabOf A c) (F := F) (m := m) (fill := fill) (o := o) (as := i.args.map (opnd F A.tab f.env)) (param_calm (B := tabOf A c) (op := .total o) (t := i.ty.getD 0) rfl (by simp) (by simp)
        (by show (A.tab.types.key _).opaque = false; rw [hk]; rfl) calm)
      rw [← ho] at e
      have e : act F A.tab m fill i.op i.ty i.tys (i.args.map (opnd F A.tab f.env)) = _ := e
      refine .inr ⟨_, e, ?_⟩
      rw [total_run (by exact hk) hs, ha]
      exact spread_total hs (sides a (by simp [ha]) x h1) (sides b (by simp [ha]) y h2)
    · rename_i o a ho ha
      split at hs
      · obtain ⟨x, h1, hs⟩ := Option.bind_eq_some_iff.mp hs
        have e := act_total (B := tabOf A c) (F := F) (m := m) (fill := fill) (o := o) (as := i.args.map (opnd F A.tab f.env)) (param_calm (B := tabOf A c) (op := .total o) (t := i.ty.getD 0) rfl (by simp) (by simp)
          (by show (A.tab.types.key _).opaque = false; rw [hk]; rfl) calm)
        rw [← ho] at e
        have e : act F A.tab m fill i.op i.ty i.tys (i.args.map (opnd F A.tab f.env)) = _ := e
        refine .inr ⟨_, e, ?_⟩
        rw [total_run (by exact hk) hs, ha]
        exact spread_total hs (sides a (by simp [ha]) x h1) (by exact ⟨Int.le_refl _, Int.le_refl _⟩)
      · cases hs
    · rename_i a b ho ha
      obtain ⟨x, h1, hs⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨y, h2, hs⟩ := Option.bind_eq_some_iff.mp hs
      cases hs
      have open_ : A.tab.types.param .select (i.ty.getD 0) (keysOf A.tab.types i.tys) = false := by
        unfold Types.param
        have : ((keysOf A.tab.types i.tys).getD 0 .bool).opaque = false := by
          cases hl : keysOf A.tab.types i.tys with
          | nil => rfl
          | cons q l =>
            have calm : (keysOf A.tab.types i.tys).any Key.opaque = false := calm
            rw [hl, List.any_cons, Bool.or_eq_false_iff] at calm
            exact calm.1
        rw [ite_eq_left rfl, this]; rfl
      have e : act F A.tab m fill i.op i.ty i.tys (i.args.map (opnd F A.tab f.env)) = .val (some (if ((i.args.map (opnd F A.tab f.env)).getD 0 (.int 0)).isTrue
          then (i.args.map (opnd F A.tab f.env)).getD 1 (.int 0) else (i.args.map (opnd F A.tab f.env)).getD 2 (.int 0))) m := by
        rw [ho]; unfold act; dsimp only
        split
        · rename_i hp; exact absurd (open_.symm.trans hp) (by decide)
        · rfl
      refine .inr ⟨_, e, ?_⟩
      have s1 := sides a (by simp [ha]) x h1
      have s2 := sides b (by simp [ha]) y h2
      rw [ha]
      simp only [List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
      split
      · exact ⟨Int.le_trans (Int.min_le_left _ _) s1.1, Int.le_trans s1.2 (Int.le_max_left _ _)⟩
      · exact ⟨Int.le_trans (Int.min_le_right _ _) s2.1, Int.le_trans s2.2 (Int.le_max_right _ _)⟩
    · rename_i a ho ha
      obtain ⟨x, h1, hs⟩ := Option.bind_eq_some_iff.mp hs
      have e := act_cast (B := tabOf A c) (F := F) (m := m) (fill := fill) (c := .exact) (as := i.args.map (opnd F A.tab f.env)) (param_calm (B := tabOf A c) (op := .cast .exact) (t := i.ty.getD 0) rfl (by simp) (by simp)
        (by show (A.tab.types.key _).opaque = false; rw [hk]; rfl) calm)
      rw [← ho] at e
      have e : act F A.tab m fill i.op i.ty i.tys (i.args.map (opnd F A.tab f.env)) = _ := e
      obtain ⟨k1, k2⟩ := inside_ok hs (sides a (by simp [ha]) x h1)
      refine .inr ⟨_, e, ?_⟩
      rw [ha]
      simp only [List.map_cons, List.getD_cons_zero, Cast.run, show (tabOf A c).B = A.tab from rfl, hk, Key.isInt, Key.it, ite_true, wrap_fit k2, Key.val]
      exact k1
    · rename_i a ho ha
      obtain ⟨x, h1, hs⟩ := Option.bind_eq_some_iff.mp hs
      have e := act_cast (B := tabOf A c) (F := F) (m := m) (fill := fill) (c := .wrap) (as := i.args.map (opnd F A.tab f.env)) (param_calm (B := tabOf A c) (op := .cast .wrap) (t := i.ty.getD 0) rfl (by simp) (by simp)
        (by show (A.tab.types.key _).opaque = false; rw [hk]; rfl) calm)
      rw [← ho] at e
      have e : act F A.tab m fill i.op i.ty i.tys (i.args.map (opnd F A.tab f.env)) = _ := e
      obtain ⟨k1, k2⟩ := inside_ok hs (sides a (by simp [ha]) x h1)
      refine .inr ⟨_, e, ?_⟩
      rw [ha]
      simp only [List.map_cons, List.getD_cons_zero, Cast.run, show (tabOf A c).B = A.tab from rfl, hk, Key.it, wrap_fit k2, Key.val]
      exact k1
    · cases hs
  · cases hs

theorem Boxed.insert {e : Env} (h : Boxed H e) {r : Vid} {x : Val} (k : ∀ b, H[r]? = some b → b.Holds x.toInt) : Boxed H (e.insert r x) := by
  intro v b y hb hy
  rw [Env.get_insert] at hy
  split at hy
  · rename_i e; subst e; cases hy; exact k b hb
  · exact h v b y hb hy

theorem Boxed.set {e : Env} (h : Boxed H e) {d : Option Vid} {x : Option Val} (k : ∀ r b y, d = some r → x = some y → H[r]? = some b → b.Holds y.toInt) :
    Boxed H (e.set d x) := by
  cases d with
  | none => exact h
  | some r => cases x with
    | none => exact h
    | some y => exact h.insert fun b hb => k r b y rfl rfl hb

theorem pick_exits {F : Fixed} {T : Tables} {e : Env} {t : Term} {u : Target} (h : t.pick F T e = some u) : u ∈ exits t := by
  cases t with
  | br t => cases h; simp [exits]
  | cbr c t f => cases h; simp only [exits]; split <;> simp
  | switch c cs d =>
    cases h
    simp only [exits]
    cases hf : cs.find? (·.1 == (opnd F T e c).toInt) with
    | none => simp
    | some p => simp only [Option.map_some, Option.getD_some, List.mem_append, List.mem_map]; exact .inl ⟨p, List.mem_of_find?_eq_some hf, rfl⟩
  | ret => cases h
  | unreachable => cases h

theorem exits_uses {t : Term} {u : Target} (h : u ∈ exits t) {o : Opnd} (ho : o ∈ u.args) {v : Vid} (hv : v ∈ o.uses) : v ∈ t.uses := by
  have k : v ∈ u.uses := List.mem_flatMap.mpr ⟨o, ho, hv⟩
  cases t with
  | br t => simp only [exits, List.mem_singleton] at h; subst h; exact k
  | cbr c t f =>
    simp only [exits, List.mem_cons, List.not_mem_nil, or_false] at h
    simp only [Term.uses, List.mem_append]
    rcases h with rfl | rfl
    · exact .inl (.inr k)
    · exact .inr k
  | switch c cs d =>
    simp only [exits, List.mem_append, List.mem_map, List.mem_singleton] at h
    simp only [Term.uses, List.mem_append, List.mem_flatMap]
    rcases h with ⟨p, hp, rfl⟩ | rfl
    · exact .inl (.inr ⟨p, hp, k⟩)
    · exact .inr k
  | ret => cases h
  | unreachable => cases h

theorem Boxed.jump {F : Fixed} {f : Frame} (fine : f.Fine A) (hx : A.body? f.fn = some bs) (h : Boxed H f.env) {t : Target} {b : Block}
    (hb : ∀ o ∈ t.args, ∀ v ∈ o.uses, (f.env[v]?).isSome) (hd : bs[t.blk]? = some b) (hp : H.pass A.tab.types (kinds bs) bs t = true) :
    Boxed H (bind b.params (t.args.map (opnd F A.tab f.env)) f.env) := by
  intro v r x hr hx'
  rcases Wf.bind_get hx' with ⟨i, u, h1, h2⟩ | h1
  · obtain ⟨o, ho, rfl⟩ := by rw [List.getElem?_map] at h2; exact Option.map_eq_some_iff.mp h2
    simp only [Hulls.pass, hd, List.all_eq_true] at hp
    have := hp ((v, u), o) (List.mem_of_getElem? (i := i) (by rw [List.getElem?_zip_eq_some]; exact ⟨h1, ho⟩))
    simp only [hr, Option.any_eq_true] at this
    obtain ⟨q, q1, q2⟩ := this
    exact within_ok q2 (side_ok fine hx h (hb o (List.mem_of_getElem? ho)) q1)
  · exact h v r x hr h1

theorem Boxed.first {b : Block} (hp : ∀ p ∈ b.params, H[p.1]? = none) (as : List Val) : Boxed H (bind b.params as ∅) := by
  intro v r x hr hx
  rcases Wf.bind_get hx with ⟨i, u, h1, _⟩ | h1
  · have := hp _ (List.mem_of_getElem? h1)
    rw [hr] at this; cases this
  · simp at h1

end

end Ir.Late

import Leaf.LowerWords

set_option autoImplicit false

namespace Leaf.Lower

open A64Leaf (isScalarTy scalarByteWidth ValRep)
open Leaf (Image)
open Leaf.Agg (Kit ev ev_opnd Does LoadOk castTo inst gives quiet zeroF)
open Ir.Wf (Sane solid rankAt inner Given Fair)

inductive Vals (T : Ir.Types) (e : Ir.Env) : List Arg → List Ir.Val → Prop where
  | nil : Vals T e [] []
  | cons {a : Arg} {as : List Arg} {x : Ir.Val} {xs : List Ir.Val} : Has T e a x → Vals T e as xs → Vals T e (a :: as) (x :: xs)

theorem Vals.at {T : Ir.Types} {e : Ir.Env} {as : List Arg} {xs : List Ir.Val} (h : Vals T e as xs) : ∀ {k : Nat} {a : Arg} {x : Ir.Val},
    as[k]? = some a → xs[k]? = some x → Has T e a x := by
  induction h with
  | nil => intro k a x h; cases h
  | cons h1 _ ih =>
    intro k a x h2 h3
    cases k with
    | zero => cases h2; cases h3; exact h1
    | succ k => exact ih h2 h3

theorem Vals.length {T : Ir.Types} {e : Ir.Env} {as : List Arg} {xs : List Ir.Val} (h : Vals T e as xs) : as.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.length_cons, List.length_cons, ih]

def Rel (T : Ir.Types) (D : Dict) (e e' : Ir.Env) : Prop := ∀ v a, look D v = some a → Has T e' a (e.val v)

section Args

variable {F : Ir.Fixed} {B : Ir.Tables} {D : Dict} {e e' : Ir.Env} {r : Array Nat}

theorem op_has (R : Rel B.types D e e') {t : Ir.Ty} {o : Ir.Opnd} {os : List Ir.Opnd} (h : opOf B.types D t o = some os) :
    Has B.types e' (t, os) (Ir.opnd F B e o) ∧ (∀ z u, o = .int z u → (Ir.opnd F B e o).toInt = z) ∧ ∀ f, o ≠ .fn f := by
  unfold opOf at h
  split at h
  · rename_i v
    split at h
    · rename_i u xs hv
      split at h
      · rename_i hu
        cases h
        subst hu
        exact ⟨R v _ hv, nofun, nofun⟩
      · cases h
    · cases h
  · rename_i z u
    split at h
    · rename_i hc
      cases h
      obtain ⟨rfl, h1, h2⟩ := hc
      obtain ⟨h3, h4⟩ := Ir.Wf.holds_ok h1
      refine ⟨⟨Ir.Wf.val_ok h3 h4, fun _ => ⟨_, rfl, rfl⟩, fun hn => ?_⟩, fun z' u' he => ?_, nofun⟩
      · rw [show isScalarTy B.types (t, [Ir.Opnd.int z (some t)]).1 = isScalarTy B.types t from rfl, h2] at hn; cases hn
      · cases he; exact Ir.Wf.holds_int h1
    · cases h
  · cases h

theorem args_vals (R : Rel B.types D e e') : ∀ {os : List Ir.Opnd} {ts : List (Option Ir.Ty)} {as : List Arg},
    argsOf B.types D os ts = some as → Vals B.types e' as (os.map (Ir.opnd F B e)) ∧ as.map (fun a => some a.1) = ts
  | [], [], _, h => by cases h; exact ⟨.nil, rfl⟩
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | _ :: _, none :: _, _, h => by cases h
  | o :: os, some t :: ts, as, h => by
    simp only [argsOf] at h
    split at h
    · rename_i x xs h1 h2
      cases h
      obtain ⟨a, b⟩ := args_vals R h2
      exact ⟨.cons (op_has R h1).1 a, by rw [List.map_cons, b]⟩
    · cases h

theorem args_given (R : Rel B.types D e e') : ∀ {os : List Ir.Opnd} {ts : List (Option Ir.Ty)} {as : List Arg},
    argsOf B.types D os ts = some as → os.length = ts.length ∧
      (∀ k t, ts.getD k none = some t → B.types.ok t ((os.map (Ir.opnd F B e)).getD k (.int 0))) ∧
      (∀ k z u, os[k]? = some (.int z u) → ((os.map (Ir.opnd F B e)).getD k (.int 0)).toInt = z) ∧ ∀ f l, os ≠ .fn f :: l
  | [], [], _, h => ⟨rfl, fun k t h => by simp at h, nofun, nofun⟩
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | _ :: _, none :: _, _, h => by cases h
  | o :: os, some t :: ts, as, h => by
    simp only [argsOf] at h
    split at h
    · rename_i x xs h1 h2
      cases h
      obtain ⟨a1, a2, a3, a4⟩ := args_given R h2
      obtain ⟨b1, b2, b3⟩ := op_has (F := F) R h1
      refine ⟨by rw [List.length_cons, List.length_cons, a1], fun k u hk => ?_, fun k z u hk => ?_, fun f l he => ?_⟩
      · cases k with
        | zero => simp only [List.getD_cons_zero, Option.some.injEq] at hk; subst hk; exact b1.ok
        | succ k => exact a2 k u hk
      · cases k with
        | zero => exact b2 z u (Option.some.inj hk)
        | succ k => exact a3 k z u hk
      · cases he; exact b3 f rfl
    · cases h

theorem given_of (R : Rel B.types D e e') {i : Ir.Inst} {as : List Arg} (h : argsOf B.types D i.args i.tys = some as)
    (hs : ∀ u ∈ i.tys, u.all (solid r) = true) : Given B.types r i.args i.tys (i.args.map (Ir.opnd F B e)) := by
  obtain ⟨a1, a2, a3, a4⟩ := args_given (F := F) R h
  refine ⟨by rw [List.length_map, a1], by rw [List.length_map], a2, fun k t hk => ?_, a3, fun f l he => absurd he (a4 f l)⟩
  rw [List.getD_eq_getElem?_getD] at hk
  cases hg : i.tys[k]? with
  | none => rw [hg] at hk; cases hk
  | some u =>
    rw [hg] at hk
    have := hs u (List.mem_of_getElem? hg)
    rw [show u = some t from hk] at this
    exact this

theorem flat_eval : ∀ {as : List Arg} {xs : List Ir.Val}, Vals B.types e' as xs →
    as.all (fun a => isScalarTy B.types a.1 && a.2.length == 1) = true → (as.flatMap (·.2)).map (Ir.opnd F B e') = xs
  | _, _, .nil, _ => rfl
  | _, _, .cons (a := a) (x := x) h hs, hc => by
    simp only [List.all_cons, Bool.and_eq_true] at hc
    obtain ⟨o, h1, h2⟩ := h.one hc.1.1
    rw [List.flatMap_cons, h1, List.singleton_append, List.map_cons, ev_opnd h2 F,
      flat_eval hs (by simpa only [Bool.and_eq_true] using hc.2)]

theorem fine_parts {i : Ir.Inst} {t : Ir.Ty} (h : fine B.types r i t = true) : solid r t = true ∧
    B.types.param i.op t (B.types.keysOf i.tys) = false ∧ (Ir.Wf.arity i.op).all (· == i.args.length) = true ∧
      (∀ u ∈ i.tys, u.all (solid r) = true) ∧ Ir.Wf.value B.types i.op t i.tys i.args = .ok () := by
  unfold fine at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  refine ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, ?_⟩
  have := h.2
  split at this
  · rename_i x hx; cases x; exact hx
  · cases this

theorem fine_ok (S : Sane B.types r) (R : Rel B.types D e e') {i : Ir.Inst} {t : Ir.Ty} {as : List Arg} (hf : fine B.types r i t = true)
    (h : argsOf B.types D i.args i.tys = some as) (hs : i.op ≠ .slot) {m m1 : Ir.Mem} {fill : Ir.Raw} {v : Option Ir.Val}
    (ha : Ir.act F B m fill i.op (some t) i.tys (i.args.map (Ir.opnd F B e)) = .val v m1) : ∃ x, v = some x ∧ B.types.ok t x := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := fine_parts hf
  have := Ir.Wf.act_value (F := F) (m := m) (fill := fill) S (given_of (F := F) R h a4) a1 a2 a3 a5 hs
  rw [ha] at this
  exact this t rfl

end Args

theorem at_congr {f g : Ir.Raw} {n o k : Nat} (h : ∀ j, j < n → f j = g j) (hk : o + k ≤ n) : f.at o k = g.at o k := by
  unfold Ir.Raw.at
  refine List.map_congr_left fun i hi => h _ ?_
  have := List.mem_range.mp hi
  omega

theorem load_congr {T : Ir.Types} {t : Ir.Ty} (hs : isScalarTy T t = true) (hw : widthOk T t = true) {f g : Ir.Raw}
    (h : ∀ j, j < (T.lay t).size → f j = g j) : T.load t f = T.load t g := by
  unfold widthOk at hw
  rw [hs] at hw
  have hw : scalarByteWidth T t = some (T.lay t).size := by simpa using hw
  unfold scalarByteWidth at hw
  unfold isScalarTy at hs
  unfold Ir.Types.load Ir.Types.depth Ir.Types.decode
  cases hk : T.key t <;> simp only [hk] at hs hw ⊢ <;> try cases hs
  · unfold Ir.Raw.nat
    rw [at_congr h (by have := Option.some.inj hw; omega)]
  · rw [h 0 (by have := Option.some.inj hw; omega)]
  · unfold Ir.Raw.nat
    rw [at_congr h (by have := Option.some.inj hw; omega)]
  · rename_i b u
    rw [hs] at hw
    have hz := Option.some.inj ((ite_eq_left (by rfl)).symm.trans hw)
    have hu : T.wide u = false := by simpa using hs
    rw [hu]
    unfold Ir.Raw.word Ir.Raw.nat
    simp only [Bool.false_eq_true, ite_false]
    rw [at_congr h (by omega)]
  · rename_i b u
    rw [hs] at hw
    have hz := Option.some.inj ((ite_eq_left (by rfl)).symm.trans hw)
    have hu : T.wide u = false := by simpa using hs
    rw [hu]
    unfold Ir.Raw.word Ir.Raw.nat
    simp only [Bool.false_eq_true, ite_false]
    rw [at_congr h (by omega)]

theorem loadAt_fill {T : Ir.Types} {t : Ir.Ty} (hs : isScalarTy T t = true) (hw : widthOk T t = true) {m : Ir.Mem} {a : Ir.Word}
    (hl : ∀ j, j < (T.lay t).size → (m.byte (a + BitVec.ofNat 64 j)).isSome = true) (f g : Ir.Raw) :
    Ir.loadAt T m f a t = Ir.loadAt T m g a t := by
  unfold Ir.loadAt
  split
  · rfl
  · rw [load_congr hs hw fun j hj => ?_]
    unfold Ir.Mem.raw
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hl j hj)
    rw [hb]; rfl

theorem act_fill {F : Ir.Fixed} {B : Ir.Tables} {m : Ir.Mem} {op : Ir.Op} {ty : Option Ir.Ty} {tys : List (Option Ir.Ty)}
    {xs : List Ir.Val} (hg : gives op = true ∨ quiet op = true)
    (hw : op = .load ∨ op = .threadBlock → isScalarTy B.types (ty.getD 0) = true ∧ widthOk B.types (ty.getD 0) = true)
    (hl : op = .load → ∀ j, j < (B.types.lay (ty.getD 0)).size → (m.byte ((xs.getD 0 (.int 0)).word + BitVec.ofNat 64 j)).isSome = true)
    (ht : op = .threadBlock → B.selfThread = true → ∀ j, j < (B.types.lay (ty.getD 0)).size →
      (m.byte (m.thread + BitVec.ofNat 64 j)).isSome = true) (f g : Ir.Raw) :
    Ir.act F B m f op ty tys xs = Ir.act F B m g op ty tys xs := by
  by_cases h1 : op = .load
  · subst h1
    obtain ⟨a, b⟩ := hw (.inl rfl)
    change Ir.loadAt _ _ _ _ _ = Ir.loadAt _ _ _ _ _
    exact loadAt_fill a b (hl rfl) f g
  · by_cases h2 : op = .threadBlock
    · subst h2
      obtain ⟨a, b⟩ := hw (.inr rfl)
      change (if B.selfThread = true then Ir.loadAt _ _ _ _ _ else _) = (if B.selfThread = true then Ir.loadAt _ _ _ _ _ else _)
      by_cases hb : B.selfThread = true
      · rw [ite_eq_left hb, ite_eq_left hb]
        exact loadAt_fill a b (ht rfl hb) f g
      · rw [ite_eq_right hb, ite_eq_right hb]
    · cases op <;> simp only [gives, quiet, Bool.false_eq_true, or_self] at hg <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2

section Plain

variable {F : Ir.Fixed} {B : Ir.Tables} {D : Dict} {e e' : Ir.Env} {m m' : Ir.Mem} {i : Ir.Inst} {as : List Arg}

theorem plain_parts {js : List Ir.Inst} {os : List Ir.Opnd} {n : Nat} (h : plain B.types i as = some (js, os, n)) :
    as.all (fun a => isScalarTy B.types a.1 && a.2.length == 1) = true ∧ js = [{ i with args := as.flatMap (·.2) }] ∧
      os = i.res.toList.map .val ∧ n = 0 := by
  unfold plain at h
  split at h
  · rename_i ha; cases h; exact ⟨ha, rfl, rfl, rfl⟩
  · cases h

theorem getD_first {f g : Ir.Opnd → Ir.Val} (h : f (.int 0 none) = g (.int 0 none)) {as bs : List Ir.Opnd} (hm : as.map f = bs.map g) :
    f (as.getD 0 (.int 0 none)) = g (bs.getD 0 (.int 0 none)) := Leaf.Agg.first_opnd h hm

theorem map_first {f : Ir.Opnd → Ir.Val} (h : f (.int 0 none) = .int 0) (as : List Ir.Opnd) :
    (as.map f).getD 0 (.int 0) = f (as.getD 0 (.int 0 none)) := by
  cases as with
  | nil => exact h.symm
  | cons a as => rfl

theorem zero_opnd (R : Rel B.types D e e') (h : argsOf B.types D i.args i.tys = some as) :
    Ir.opnd zeroF B e (i.args.getD 0 (.int 0 none)) = Ir.opnd F B e (i.args.getD 0 (.int 0 none)) := by
  cases hi : i.args with
  | nil => rfl
  | cons o os =>
    rw [hi] at h
    cases ht : i.tys with
    | nil => rw [ht] at h; cases h
    | cons t ts =>
      rw [ht] at h
      cases t with
      | none => cases h
      | some t =>
        simp only [argsOf] at h
        split at h
        · rename_i x xs h1 h2
          unfold opOf at h1
          split at h1
          · rfl
          · rfl
          · cases h1
        · cases h

theorem plain_ok (R : Rel B.types D e e') (h : argsOf B.types D i.args i.tys = some as)
    (hp : as.all (fun a => isScalarTy B.types a.1 && a.2.length == 1) = true) (hg : gives i.op = true ∨ quiet i.op = true)
    (hw : i.op = .load ∨ i.op = .threadBlock → isScalarTy B.types (i.ty.getD 0) = true ∧ widthOk B.types (i.ty.getD 0) = true)
    (hm : m.Less m') (hl : LoadOk B i e m) (fill : Ir.Raw) : LoadOk B { i with args := as.flatMap (·.2) } e' m' ∧
      (Ir.act F B m fill i.op i.ty i.tys (i.args.map (Ir.opnd F B e))).Less
        (Ir.act F B m' fill i.op i.ty i.tys ((as.flatMap (·.2)).map (Ir.opnd F B e'))) := by
  have ev1 := fun G => flat_eval (F := G) (args_vals (F := G) R h).1 hp
  constructor
  · refine ⟨fun h1 j hj => ?_, fun h1 h2 j hj => ?_⟩
    · have := hl.1 h1 j hj
      obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp this
      rw [show (Ir.opnd zeroF B e' ((as.flatMap (·.2)).getD 0 (.int 0 none))) = Ir.opnd zeroF B e (i.args.getD 0 (.int 0 none)) from
        getD_first (f := Ir.opnd zeroF B e') (g := Ir.opnd zeroF B e) rfl (ev1 zeroF)]
      rw [hm.1 _ _ hb]; rfl
    · obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hl.2 h1 h2 j hj)
      rw [← hm.2.2, hm.1 _ _ hb]; rfl
  · rw [ev1 F]
    obtain ⟨f', hf⟩ := Ir.act_less F B hm fill i.op i.ty i.tys (i.args.map (Ir.opnd F B e))
    rwa [act_fill hg hw (fun h1 j hj => by
      rw [map_first rfl, ← zero_opnd R h]; exact hl.1 h1 j hj) (fun h1 h2 => hl.2 h1 h2) f' fill] at hf

end Plain

end Leaf.Lower

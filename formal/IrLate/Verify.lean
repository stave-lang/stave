import IrLate.Firm
import IrLate.Bind
import IrLate.Caught
set_option autoImplicit false

namespace Ir.Late

open Elide Checked

structure Ease where
  blk : Bid
  pos : Nat
  span : Span
  why : List (List WEdge)
deriving Repr

structure Eases extends Sight where
  oaths : List Oath := []
  list : List Ease := []
  hulls : Hulls := ∅
  flows : Flows := ∅
  binds : Binds := ∅
  mind : Mind := {}
  webs : List Web := []

def Eases.bare (c : Eases) : Bool := c.places.isEmpty && c.oaths.all fun o => o.sight.places.isEmpty

def ofKind (T : Elide.Tab) (t : Ty) (o : Arith) (n : Nat) : Bool := o == .shl || n == cls T.B.types t

def eased (T : Elide.Tab) (S : Ir.Opnd → Option Box) (R : List SumRow) (cx : Cx) (i : Ir.Inst) (e : Ease) : Bool :=
  match i.op, T.B.types.key (i.ty.getD 0), i.args with
  | .arith o, .int g w, [a, b] => T.calm i.tys && (T.intOpnd (ofKind T (i.ty.getD 0) o) a).isSome && (T.intOpnd (ofKind T (i.ty.getD 0) o) b).isSome &&
      (e.span.fill (S a) (S b)).enough ⟨g, w.bits⟩ o && judgeSwap T.B.types e.span.rows R T.vows cx i.args ⟨e.blk, e.pos, 0, e.why⟩
  | _, _, _ => false

def safe (S : Ir.Opnd → Option Box) (i : Ir.Inst) : Bool :=
  match i.args with
  | [a, n] => match S a, S n with
    | some s, some t => decide (s.2 < t.1)
    | _, _ => false
  | _ => false

def parted (S : Ir.Opnd → Option Box) (ts : List Tie) (i : Ir.Inst) : Bool :=
  match i.args with
  | [a, n] => apart S ts false a false n 1
  | _ => false

def trial (T : Elide.Tab) (R : List SumRow) (cx : Cx) (K : Kinds) (ρ : Past) (es : List Ease) (serve : Nat → Ir.Inst → Bool) (b k : Nat) (c : View) (i : Ir.Inst) : Bool :=
  (match i.res with
    | some r => (ρ.old[r]?).isNone || (es.any fun e => e.blk == b && e.pos == k && eased T (side T.B.types c.1.now K) R cx i e) || serve k i
    | none => true) && (!ρ.held i || safe (side T.B.types c.1.now K) i || parted (side T.B.types c.1.now K) c.2.ties i || serve k i)

def walk {α : Type} (next : α → Ir.Inst → α) (test : Nat → α → Ir.Inst → Bool) : Nat → α → List Ir.Inst → Bool
  | _, _, [] => true
  | k, c, i :: l => test k c i && walk next test (k + 1) (next c i) l

def easily (A : Ir.Module) (R : List SumRow) (f : FnId) (ρ : Past) (c : Eases) : Bool :=
  match A.body? f with
  | some x => match ready A c.oaths f c.toSight x with
    | some cx =>
      let K := kinds x
      let T := tabOf A c.toSight
      c.hulls.stand T x && flowing T c.hulls K c.flows x && binding T c.hulls K c.mind c.flows c.binds x && c.webs.all (Web.holds T c.hulls K c.flows x) && c.oaths.all (sworn A c.oaths) && (List.range x.size).all fun b => match x[b]? with
        | some p => walk (both T c.hulls K c.mind) (trial T R cx K ρ c.list (fun k i => c.webs.any fun w => w.serves T c.hulls K c.flows x b k i) b) 0 (opening c.hulls (c.flows.getD b []), { ties := c.binds.getD b [] }) p.insts.toList
        | none => true
    | none => false
  | none => false

theorem walk_ok {α : Type} {next : α → Ir.Inst → α} {test : Nat → α → Ir.Inst → Bool} : ∀ {l : List Ir.Inst} {j : Nat} {c : α}, walk next test j c l = true →
    ∀ {k : Nat} {i : Ir.Inst}, l[k]? = some i → test (j + k) ((l.take k).foldl next c) i = true
  | [], _, _, _, _, _, h => by simp at h
  | a :: l, j, c, h, 0, i, hi => by
    simp only [walk, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi; exact h.1
  | a :: l, j, c, h, k + 1, i, hi => by
    simp only [walk, Bool.and_eq_true] at h
    have := walk_ok h.2 (k := k) (i := i) (by simpa using hi)
    rw [show j + (k + 1) = j + 1 + k by omega]
    exact this

section
variable {Z : Starts} {W : World} {A : Ir.Module}

def Given (A : Ir.Module) (R : List SumRow) (fr : Frame) : Prop :=
  ∀ p0, A.block? fr.fn 0 = some p0 → Elide.Given R (p0.params.map fun q => absV (fr.env.val q.1))

theorem eased_ok {F : Fixed} {T : Elide.Tab} {S : Ir.Opnd → Option Box} {R : List SumRow} {cx : Cx} {i : Ir.Inst} {e : Ease} {en : Ir.Env} {σ : Checked.Env} {bs : List Checked.Block}
    (h : eased T S R cx i e = true) (hl : Like en σ) (ht : Checked.Typed (progOf T bs) σ) (hb : ∀ o ∈ i.args, ∀ v ∈ o.uses, (en[v]?).isSome)
    (sides : ∀ o ∈ i.args, ∀ b, S o = some b → b.Holds (opnd F T.B en o).toInt)
    (met : judgeSwap T.B.types e.span.rows R T.vows cx i.args ⟨e.blk, e.pos, 0, e.why⟩ = true → Met e.span.rows (i.args.map (opnd F T.B en)))
    {o : Arith} {t : Total} (ho : i.op = .arith o) (lo : loosen o = some t) (m : Mem) (fill : Raw) :
    act F T.B m fill i.op i.ty i.tys (i.args.map (opnd F T.B en)) = act F T.B m fill (.total t) i.ty i.tys (i.args.map (opnd F T.B en)) ∧
      ∃ v, act F T.B m fill i.op i.ty i.tys (i.args.map (opnd F T.B en)) = .val v m := by
  unfold eased at h
  split at h
  · rename_i o' g w a b h1 h2 h3
    rw [ho] at h1; cases h1
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨⟨k1, a', k2⟩, b', k3⟩, k4⟩, k5⟩ := h
    have met := met k5
    rw [h3] at met hb sides ⊢
    have sa := sides a (by simp)
    have sb := sides b (by simp)
    obtain ⟨x, kx, sx, x1, _, _, x2, x3, x4⟩ := intOpnd_ok (F := F) (M := T.mod bs) rfl hl ht k2 (hb a (by simp))
    obtain ⟨y, ky, sy, y1, _, _, y2, y3, y4⟩ := intOpnd_ok (F := F) (M := T.mod bs) rfl hl ht k3 (hb b (by simp))
    rw [x1] at sa
    rw [y1] at sb
    simp only [List.map_cons, List.map_nil, x1, y1] at met ⊢
    have fit : ∀ {z k sb}, ofKind T (i.ty.getD 0) o k = true → Checked.tyInt (T.mod bs) k = some sb → Checked.inR sb z → o ≠ .shl →
        (IT.mk g w.bits).fits z = true := by
      intro z k sb q1 q2 q3 q4
      simp only [ofKind, Bool.or_eq_true, beq_iff_eq] at q1
      rw [q1.resolve_left q4, cls_int (M := T.mod bs) rfl h2] at q2
      cases q2; exact fits_inR.mpr q3
    rw [ho]
    exact act_loose lo k1 h2 (enough_ok lo (fit x2 x3 x4) (fit y2 y3 y4) ((within_of met).fill sa sb) k4)
  · cases h

theorem safe_ok {F : Fixed} {T : Tables} {S : Ir.Opnd → Option Box} {i : Ir.Inst} {e : Ir.Env} (h : safe S i = true)
    (sides : ∀ o ∈ i.args, ∀ b, S o = some b → b.Holds (opnd F T e o).toInt) (ho : i.op = .checkBounds) (m : Mem) (fill : Raw) :
    act F T m fill i.op i.ty i.tys (i.args.map (opnd F T e)) = .val none m := by
  unfold safe at h
  split at h
  · rename_i a n ha
    split at h
    · rename_i s t hs ht
      have h := of_decide_eq_true h
      have h1 := (sides a (by simp [ha]) s hs).2
      have h2 := (sides n (by simp [ha]) t ht).1
      rw [ho, ha]
      show (if (opnd F T e a).toInt < (opnd F T e n).toInt then Act.val none m else Act.trap .bounds) = _
      rw [ite_eq_left (by omega)]
    · cases h
  · cases h

theorem parted_ok {F : Fixed} {T : Tables} {S : Ir.Opnd → Option Box} {ts : List Tie} {i : Ir.Inst} {e : Ir.Env} (h : parted S ts i = true)
    (says : ∀ t ∈ ts, t.Says e) (sides : ∀ o ∈ i.args, ∀ b, S o = some b → (soft o b).Holds (opnd F T e o).toInt) (ho : i.op = .checkBounds) (m : Mem) (fill : Raw) :
    act F T m fill i.op i.ty i.tys (i.args.map (opnd F T e)) = .val none m := by
  unfold parted at h
  split at h
  · rename_i a n ha
    have h : (opnd F T e a).toInt + 1 ≤ (opnd F T e n).toInt := apart_ok (F := F) (T := T) says (sides a (by simp [ha])) (sides n (by simp [ha])) h
    rw [ho, ha]
    show (if (opnd F T e a).toInt < (opnd F T e n).toInt then Act.val none m else Act.trap .bounds) = _
    rw [ite_eq_left (by omega)]
  · cases h

theorem easily_ok {R : List SumRow} {f : FnId} {ρ : Past} {c : Eases} (h : easily A R f ρ c = true) (hc : c.bare = true ∨ Steady Z W A)
    (hA : Fine W A) {s : State} (from_ : From Z W A s) {fr : Frame} (top : s.frames.head? = some fr) (hf : fr.fn = f) (owed : Given A R fr) {a : Ir.Inst}
    (code : A.code fr = some (.inl a)) :
    (∀ (r : Vid) (p : Arith × Option Nat) (t : Total), a.res = some r → ρ.old[r]? = some p → a.op = .arith p.1 → loosen p.1 = some t → ∀ (m : Mem) (fill : Raw),
      act W.toFixed A.tab m fill a.op a.ty a.tys (a.args.map (opnd W.toFixed A.tab fr.env)) =
          act W.toFixed A.tab m fill (.total t) a.ty a.tys (a.args.map (opnd W.toFixed A.tab fr.env)) ∧
        ∃ v, act W.toFixed A.tab m fill a.op a.ty a.tys (a.args.map (opnd W.toFixed A.tab fr.env)) = .val v m) ∧
    (a.op = .checkBounds → ρ.held a = true → ∀ (m : Mem) (fill : Raw),
      act W.toFixed A.tab m fill a.op a.ty a.tys (a.args.map (opnd W.toFixed A.tab fr.env)) = .val none m) := by
  obtain ⟨fine, tracks⟩ := good_from hA from_ fr top
  subst hf
  unfold easily at h
  split at h
  · rename_i x hx
    split at h
    · rename_i cy hcy
      obtain ⟨bs, V, O⟩ := ready_ok hx hcy
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, hG⟩, hw⟩, h3⟩, h4⟩ := h
      have small : Clear Z W A c.toSight ∧ ∀ o ∈ c.oaths, Clear Z W A o.sight := by
        rcases hc with hc | hc
        · simp only [Eases.bare, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at hc
          exact ⟨.inl hc.1, fun o ho => .inl (hc.2 o ho)⟩
        · exact ⟨.inr hc, fun _ _ => .inr hc⟩
      obtain ⟨val, args, tr⟩ := tracks _ _ _ _ (fun o ho => ⟨List.all_eq_true.mp h3 o ho, small.2 o ho⟩) V small.1
      obtain ⟨p0, r1, _⟩ := V.first
      have tR : Elide.Given R args := by
        rw [(Tracks.given tr V.model r1).1]
        exact owed p0 (by simp only [Module.block?, hx, Option.bind_some]; exact r1)
      obtain ⟨σ0, σ, t1, t2, t3⟩ := tr
      simp only [Module.code, Module.block?, hx, Option.bind_some, Option.map_eq_some_iff] at code
      obtain ⟨k, hk, hi⟩ := code
      have hi : k.insts[fr.pos]? = some a := by
        split at hi
        · rename_i e; cases hi; exact e
        · cases hi
      have k2 := List.all_eq_true.mp h4 fr.blk (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hk).1)
      rw [hk] at k2
      have k3 := walk_ok k2 (k := fr.pos) (i := a) (by simpa using hi)
      have bound : ∀ o ∈ a.args, ∀ v ∈ o.uses, (fr.env[v]?).isSome := by
        intro o ho v hv
        refine fine.bound k v (by simp only [Module.block?, hx, Option.bind_some]; exact hk) ?_
        simp only [Block.usesAt, hi]
        exact List.mem_flatMap.mpr ⟨o, ho, hv⟩
      have seen := seen_from hx h1 h2 hG hA from_ top rfl
      have at_ : viewAt (tabOf A c.toSight) c.hulls (kinds x) c.mind c.flows c.binds x fr.blk fr.pos =
          (k.insts.toList.take fr.pos).foldl (both (tabOf A c.toSight) c.hulls (kinds x) c.mind) (opening c.hulls (c.flows.getD fr.blk []), { ties := c.binds.getD fr.blk [] }) := by
        unfold viewAt; rw [hk]; rfl
      rw [← at_] at k3
      simp only [trial, view_scene, Bool.and_eq_true] at k3
      have sides := fun (o : Ir.Opnd) (ho : o ∈ a.args) (b : Box) hb => side_ok (F := W.toFixed) (o := o) (b := b) fine hx seen.1.2.now (bound o ho) hb
      have loose_ := fun (o : Ir.Opnd) (ho : o ∈ a.args) (b : Box) hb => soft_ok (F := W.toFixed) (o := o) (b := b) fine hx seen.1.2.now (.inl (bound o ho)) hb
      have served : (c.webs.any fun w => w.serves (tabOf A c.toSight) c.hulls (kinds x) c.flows x fr.blk (0 + fr.pos) a) = true →
          (a.op = .checkBounds → ∀ (m : Mem) (fill : Raw), act W.toFixed A.tab m fill a.op a.ty a.tys (a.args.map (opnd W.toFixed A.tab fr.env)) = .val none m) ∧
          (∀ (o : Arith) (t : Total), a.op = .arith o → loosen o = some t → ∀ (m : Mem) (fill : Raw),
            act W.toFixed A.tab m fill a.op a.ty a.tys (a.args.map (opnd W.toFixed A.tab fr.env)) =
                act W.toFixed A.tab m fill (.total t) a.ty a.tys (a.args.map (opnd W.toFixed A.tab fr.env)) ∧
              ∃ v, act W.toFixed A.tab m fill a.op a.ty a.tys (a.args.map (opnd W.toFixed A.tab fr.env)) = .val v m) := fun k => by
        obtain ⟨w, m, k⟩ := List.any_eq_true.mp k
        rw [Nat.zero_add] at k
        exact serves_ok hx h1 h2 (List.all_eq_true.mp hw w m) hA from_ top rfl fine bound k
      refine ⟨fun r p t hr hs ho lo m fill => ?_, fun ho hd m fill => ?_⟩
      · have k3 := k3.1
        simp only [hr, hs, Option.isNone_some, Bool.false_or] at k3
        rcases Bool.or_eq_true _ _ ▸ k3 with k3 | k3
        case inr => exact (served k3).2 p.1 t ho lo m fill
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at k3
        obtain ⟨e, _, ⟨e1, e2⟩, k4⟩ := k3
        have e2 : e.pos = fr.pos := e2.trans (Nat.zero_add _)
        refine eased_ok (F := W.toFixed) (T := tabOf A c.toSight) (bs := bs) k4 t3 (Checked.inv_reach V.model.wf t1 t2).typed bound sides (fun j => ?_) ho lo m fill
        exact judged_rows (g := val) (F := W.toFixed) (s := ⟨e.blk, e.pos, 0, e.why⟩) O V.model t1 tR (by rw [e1]; exact hk) (by rw [e2]; exact hi) j
          (by rw [e1, e2]; exact t2) t3 bound
      · have k3 := k3.2
        rw [hd, Bool.not_true, Bool.false_or, Bool.or_eq_true] at k3
        rcases k3 with k3 | k3
        · rcases Bool.or_eq_true _ _ ▸ k3 with k3 | k3
          · exact safe_ok k3 sides ho m fill
          · exact parted_ok k3 seen.2.ties loose_ ho m fill
        · exact (served k3).1 ho m fill
    · cases h
  · cases h

end

end Ir.Late

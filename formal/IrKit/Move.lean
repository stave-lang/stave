import IrKit.Local
set_option autoImplicit false

namespace Ir

inductive Got
  | val (v : Option Val) | trap (k : TrapKind) | wrong (w : Wrong)

def Got.on (m : Mem) : Got → Act
  | .val v => .val v m
  | .trap k => .trap k
  | .wrong w => .wrong w

def Op.pure : Op → Bool
  | .arith _ | .total _ | .cast _ | .flt _ | .lane _ | .select | .make | .get | .set | .enumMake _ | .enumTag
  | .enumGet _ _ | .addrField _ | .addrEnumField _ _ | .addrElem | .sliceMake | .sliceLen | .slicePtr
  | .checkBounds | .panic _ | .fnMake _ | .staticAddr _ | .table _ | .axis _ | .fenceStream | .prefetch _ => true
  | _ => false

def Op.calm : Op → Bool
  | .arith _ | .get | .set | .checkBounds | .panic _ => false
  | .lane .vecDivLanes | .lane .vecDivConst | .lane .vecShl | .lane .vecShr => false
  | o => o.pure

def got (F : Fixed) (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Val) : Got :=
  match act F T ⟨∅, [], 0⟩ (fun _ => 0) op ty tys as with
  | .val v _ => .val v
  | .trap k => .trap k
  | .wrong w => .wrong w
  | _ => .wrong .stuck

theorem act_pure {op : Op} (h : op.pure = true) (F : Fixed) (T : Tables) (m : Mem) (fill : Raw) (ty : Option Ty)
    (tys : List (Option Ty)) (as : List Val) : act F T m fill op ty tys as = (got F T op ty tys as).on m := by
  unfold got act
  dsimp only
  split
  · unfold Fixed.lanes
    dsimp only
    generalize (if op.mayTrap = true then F.trap op _ as else none) = x
    cases x <;> rfl
  · cases op
    all_goals first
      | (cases h; done)
      | rfl
      | (dsimp only
         repeat' split
         all_goals first | rfl | simp_all [Got.on])

theorem Op.pure_of_calm {op : Op} (h : op.calm = true) : op.pure = true := by
  cases op <;> first | rfl | (cases h; done) | skip

theorem Op.pure_slot {op : Op} (h : op.pure = true) : op ≠ .slot := by rintro rfl; cases h

def pickSlots (ps : List Nat) (rs : List Region) : List Region := ps.map fun i => rs[i]?.getD ⟨0, 0, .slot⟩

def sameLays (ps : List Nat) (ls qs : List Lay) : Bool :=
  ps.length == ls.length && ps.all (· < qs.length) && decide ps.Nodup &&
    (ls.zip ps).all fun p => match qs[p.2]? with | some q => p.1.size == q.size && p.1.align == q.align | none => false

theorem pick_mem {ps : List Nat} {rs : List Region} (h : ∀ i ∈ ps, i < rs.length) {r : Region} (hr : r ∈ pickSlots ps rs) :
    ∃ i ∈ ps, rs[i]? = some r := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
  exact ⟨i, hi, by rw [List.getElem?_eq_getElem (h i hi)]; rfl⟩

theorem pick_nodup {ps : List Nat} {rs : List Region} (h : ∀ i ∈ ps, i < rs.length) (hp : ps.Nodup) (hr : rs.Nodup) :
    (pickSlots ps rs).Nodup := by
  induction ps with
  | nil => exact .nil
  | cons i ps ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hp
    refine List.nodup_cons.mpr ⟨fun hc => ?_, ih (fun j hj => h j (by simp [hj])) h2⟩
    obtain ⟨j, hj, e⟩ := pick_mem (fun j hj => h j (by simp [hj])) hc
    have hi := h i (by simp)
    have hj' := h j (by simp [hj])
    dsimp only at e
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj'] at e
    simp only [Option.getD_some, Option.some.injEq] at e
    exact h1 ((List.Nodup.getElem_inj hr).mp e ▸ hj)

theorem pick_placed {ps : List Nat} {ls qs : List Lay} {rs : List Region} (h : sameLays ps ls qs = true)
    (k : Placeds qs rs) : Placeds ls (pickSlots ps rs) ∧ (∀ i ∈ ps, i < rs.length) ∧ ps.Nodup := by
  simp only [sameLays, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hb : ∀ i ∈ ps, i < rs.length := fun i hi => k.get.1 ▸ h2 i hi
  refine ⟨Placeds.of_get (by simp [pickSlots, h1]) fun i l r hl hr => ?_, hb, h3⟩
  simp only [pickSlots, List.getElem?_map, Option.map_eq_some_iff] at hr
  obtain ⟨j, hj, e⟩ := hr
  have hm := List.mem_of_getElem? hj
  have := h4 (l, j) (List.mem_of_getElem? (i := i) (by simp [List.getElem?_zip_eq_some, hl, hj]))
  dsimp only at this
  rw [List.getElem?_eq_getElem (h2 j hm)] at this
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  have hp := k.get.2 j _ _ (List.getElem?_eq_getElem (h2 j hm)) (List.getElem?_eq_getElem (hb j hm))
  rw [List.getElem?_eq_getElem (hb j hm)] at e
  exact e ▸ hp.lay this.1 this.2

namespace Duo

variable {K : Duo} {fs : List Frame} {f g h : Frame} {n m : Mem} {k : Nat} {i o : Bool}

theorem Goal.wrongIn {a : Inst} {w : Wrong} {fill : Raw} (ha : K.A.code f = some (.inl a)) (sa : a.op ≠ .slot)
    (hw : act K.W.toFixed K.A.tab n fill a.op a.ty a.tys (inputs K.W.toFixed K.A f a) = .wrong w) :
    K.Goal (k + 1) i o (f :: fs) g n m :=
  Goal.wrong (w := w) (c := ⟨false, [], fill⟩) fun ss => by rw [List.cons_append, step_act ha sa]; dsimp only; rw [hw]; rfl

theorem Goal.skipIn {a : Inst} {v : Option Val} {fill : Raw} (ha : K.A.code f = some (.inl a)) (sa : a.op ≠ .slot)
    (hv : act K.W.toFixed K.A.tab n fill a.op a.ty a.tys (inputs K.W.toFixed K.A f a) = .val v n)
    (next : K.Goal k true o (f.after a.res v :: fs) g n m) : K.Goal (k + 1) i o (f :: fs) g n m := by
  refine Goal.input (c := ⟨false, [], fill⟩) (fun ss => ?_) (bottom_after f fs _ _) id (fun _ h => h) next
  rw [List.cons_append, step_act ha sa]; dsimp only; rw [hv]; rfl

theorem Goal.skipOut {b : Inst} {v : Option Val} (hb : K.B.code g = some (.inl b)) (sb : b.op ≠ .slot)
    (hv : ∀ fill, act K.W.toFixed K.B.tab m fill b.op b.ty b.tys (inputs K.W.toFixed K.B g b) = .val v m)
    (next : K.Goal k i true fs (g.after b.res v) n m) : K.Goal (k + 1) i o fs g n m := by
  refine Goal.output (g' := fun _ => g.after b.res v) (m' := fun _ => m) (fun c ts => ?_) (fun _ => rfl) (fun _ => id)
    (fun _ _ h => h) fun _ => next
  rw [step_act hb sb, hv]; rfl

theorem Goal.pureIn {a : Inst} (ha : K.A.code f = some (.inl a)) (hp : a.op.pure = true)
    (safe : ∀ q, got K.W.toFixed K.A.tab a.op a.ty a.tys (inputs K.W.toFixed K.A f a) ≠ .trap q)
    (next : ∀ v, got K.W.toFixed K.A.tab a.op a.ty a.tys (inputs K.W.toFixed K.A f a) = .val v →
      K.Goal k true o (f.after a.res v :: fs) g n m) : K.Goal (k + 1) i o (f :: fs) g n m := by
  have e := act_pure hp K.W.toFixed K.A.tab n (fun _ => 0) a.ty a.tys (inputs K.W.toFixed K.A f a)
  cases hg : got K.W.toFixed K.A.tab a.op a.ty a.tys (inputs K.W.toFixed K.A f a) with
  | val v => rw [hg] at e; exact Goal.skipIn ha (Op.pure_slot hp) e (next v hg)
  | trap q => exact absurd hg (safe q)
  | wrong w => rw [hg] at e; exact Goal.wrongIn ha (Op.pure_slot hp) e

theorem Goal.pureOut {b : Inst} {v : Option Val} (hb : K.B.code g = some (.inl b)) (hp : b.op.pure = true)
    (hv : got K.W.toFixed K.B.tab b.op b.ty b.tys (inputs K.W.toFixed K.B g b) = .val v)
    (next : K.Goal k i true fs (g.after b.res v) n m) : K.Goal (k + 1) i o fs g n m :=
  Goal.skipOut hb (Op.pure_slot hp) (fun fill => by rw [act_pure hp, hv]; rfl) next

theorem Goal.fork (c : Val) (yes : c.isTrue = true → K.Goal k i o fs g n m) (no : c.isTrue = false → K.Goal k i o fs g n m) :
    K.Goal k i o fs g n m := by
  cases hc : c.isTrue with
  | true => exact yes hc
  | false => exact no hc

theorem Goal.on (h : ∀ s t, K.On fs g n m s t → K.Goal k i o fs g n m) : K.Goal k i o fs g n m :=
  fun s t hs => h s t hs s t hs

theorem Goal.enter (H : K.Sane) {a : Inst} {q : FnId} {as : List Val} {st : Bool} {x : Fn} {b : Block} {rs : List Region}
    {fill : Raw} (ha : K.A.code f = some (.inl a)) (sa : a.op ≠ .slot)
    (ca : act K.W.toFixed K.A.tab n fill a.op a.ty a.tys (inputs K.W.toFixed K.A f a) = .call q as st)
    (hx : K.A.fn? q = some x) (hs : x.body.isSome) (hb : K.A.block? q 0 = some b) (hl : b.params.length ≤ as.length)
    (hp : Placeds (slotLays K.A.tab.types b) rs) (hn : rs.Nodup) (hr : ∀ r ∈ rs, r ∈ g.slots)
    (hc : ∀ r ∈ rs, r ∉ slotsOf (f :: fs))
    (next : K.Goal k true o (⟨q, 0, 0, bind b.params as ∅, rs, dest a.res st⟩ :: f.after none none :: fs) g (n.open rs) m) :
    K.Goal (k + 1) i o (f :: fs) g n m := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
  by_cases fit : x.head.fits K.A.tab.types as (wants a st) = true
  case neg =>
    refine Goal.wrong (w := .badFn) (c := ⟨false, [], fill⟩) fun ss => ?_
    rw [List.cons_append, step_act ha sa]
    dsimp only
    rw [ca]
    simp only [stepAct, hx, hy, fit, Bool.false_eq_true, ite_false]
  intro s t hon
  have free : Free rs n.live := Free.of_ok (hon.okOut H) hn (fun r h => (hon.slotsOut (hr r h)).1) hon.less.2.1
    fun r h => hon.closed (hr r h) (hc r h)
  have go := enter_of (M := K.A) (c := ⟨false, rs.map (·.base), fill⟩) (dest a.res st) hb hl (place_of hp free)
  refine Goal.input (c := ⟨false, rs.map (·.base), fill⟩) (fun ss => ?_)
    ((bottom_push _).trans (bottom_after f fs none none)) (fun h => Mem.open_less h fun r h => (hon.slotsOut (hr r h)).1)
    (fun n0 h => ?_) next s t hon
  · rw [List.cons_append, step_act ha sa]
    dsimp only
    rw [ca]
    simp only [stepAct, hx, hy, go, fit, ite_true, Bool.false_eq_true, ite_false]
    rfl
  · exact Owns.push h hp free

theorem Goal.leave {a : Option Opnd} (ha : K.A.code f = some (.inr (.ret a)))
    (next : K.Goal k true o (h.gave f.dest (a.map (opnd K.W.toFixed K.A.tab f.env)) :: fs) g (n.close f.slots) m) :
    K.Goal (k + 1) i o (f :: h :: fs) g n m := by
  refine Goal.input (c := quietly) (fun ss => ?_) ((bottom_gave h fs _ _).trans (bottom_push f).symm)
    (fun hl => Mem.close_less hl _) (fun n0 hs => ?_) next
  · rw [List.cons_append, step_term ha]; rfl
  · rw [slotsOf_cons] at hs; exact hs.pop

theorem Enters.of_pick {a b : FnId} {x y : Block} (hx : K.A.block? a 0 = some x) (hy : K.B.block? b 0 = some y)
    (hp : x.params.length = y.params.length) {ps : List Nat}
    (hs : sameLays ps (slotLays K.A.tab.types x) (slotLays K.B.tab.types y) = true)
    (hr : ∀ (as : List Val) (d e : Dest) (rs : List Region) (n m : Mem), Placeds (slotLays K.B.tab.types y) rs → x.params.length ≤ as.length → n.Less m →
      K.rel [⟨a, 0, 0, bind x.params as ∅, pickSlots ps rs, d⟩] ⟨b, 0, 0, bind y.params as ∅, rs, e⟩ n m) : K.Enters a b where
  takes k := by simp only [Module.takes, hx, hy, Option.some.injEq, exists_eq_left', hp]
  go {c as d e n m g m'} hl hn hm he := by
    obtain ⟨z, e1, e2, e3, e4, rfl⟩ := enter_go he
    rw [hy] at e1; cases e1
    obtain ⟨p1, p2, _⟩ := place_some e3
    obtain ⟨q1, q2, q3⟩ := pick_placed hs p1
    have own : Owns g.slots m (m.open g.slots) := .start p1 p2
    have okm : (m.open g.slots).Ok := Mem.open_ok hm p1 p2
    have sub : ∀ r ∈ pickSlots ps g.slots, r ∈ g.slots := fun r h => by
      obtain ⟨j, _, h⟩ := pick_mem q2 h; exact List.mem_of_getElem? h
    have less : n.Less (m.open g.slots) := ⟨hl.1, fun r h => List.mem_append_right _ (hl.2.1 r h), hl.2.2⟩
    have free : Free (pickSlots ps g.slots) n.live := Free.of_ok okm (pick_nodup q2 q3 own.once)
      (fun r h => own.live (sub r h)) less.2.1 fun r h k => own.new r (sub r h) (hl.2.1 r k)
    have go := enter_of (M := K.A) (c := ⟨false, (pickSlots ps g.slots).map (·.base), c.fill⟩) (m := n) (as := as) d hx (hp ▸ e2) (place_of q1 free)
    have l2 : (n.open (pickSlots ps g.slots)).Less (m.open g.slots) := Mem.open_less less fun r h => own.live (sub r h)
    refine ⟨_, _, go, l2, ?_⟩
    rw [e4]
    exact hr as d e g.slots _ _ p1 (hp ▸ e2) l2

end Duo
end Ir

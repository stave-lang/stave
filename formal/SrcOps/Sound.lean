import Ir.Run
import SrcOps.Same
import SrcOps.Table
set_option autoImplicit false

namespace Ir.Src
open StaveCore (toZ bits)

variable {M : Module} {f : FnId} {rs : List Row}

structure Stands (M : Module) (s : State) (fr : Frame) (rest : List Frame) (i : Inst) : Prop where
  frames : s.frames = fr :: rest
  inst : ∃ b, M.block? fr.fn fr.blk = some b ∧ b.insts[fr.pos]? = some i

def arg (F : Fixed) (M : Module) (fr : Frame) (i : Inst) (k : Nat) : Int :=
  ((i.args.map (opnd F M.tab fr.env)).getD k (.int 0)).toInt

theorem faults_nil (h : accepts M f rs = true) : ∃ bs, M.body? f = some bs ∧
    (∀ r ∈ rs, lacks M.tab (insts bs) rs r = false) ∧ ∀ i ∈ insts bs, faultAt M.tab rs i = none := by
  unfold accepts at h
  split at h
  · rename_i bs hb
    refine ⟨bs, hb, ?_⟩
    have h := List.isEmpty_iff.mp h
    unfold faults at h
    simp only [List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.filterMap_eq_nil_iff,
      Bool.not_eq_true] at h
    exact h
  · cases h

theorem mem_insts {bs : Array Block} {i : Inst} : i ∈ insts bs ↔ ∃ (b k : Nat) (x : Block), bs[b]? = some x ∧ x.insts[k]? = some i := by
  unfold insts
  simp only [List.mem_flatMap, Array.mem_toList_iff]
  constructor
  · rintro ⟨x, hx, hi⟩
    obtain ⟨b, hb⟩ := Array.mem_iff_getElem?.mp hx
    obtain ⟨k, hk⟩ := Array.mem_iff_getElem?.mp hi
    exact ⟨b, k, x, hb, hk⟩
  · rintro ⟨b, k, x, hb, hk⟩
    exact ⟨x, Array.mem_iff_getElem?.mpr ⟨b, hb⟩, Array.mem_iff_getElem?.mpr ⟨k, hk⟩⟩

theorem Stands.mem {s : State} {fr : Frame} {rest : List Frame} {i : Inst} (h : Stands M s fr rest i) {bs : Array Block}
    (hb : M.body? fr.fn = some bs) : i ∈ insts bs := by
  obtain ⟨b, h1, h2⟩ := h.inst
  unfold Module.block? at h1
  rw [hb] at h1
  exact mem_insts.mpr ⟨_, _, b, h1, h2⟩

theorem step_at {s : State} {fr : Frame} {rest : List Frame} {i : Inst} (h : Stands M s fr rest i) (F : Fixed) (c : Choice)
    (hs : i.op ≠ .slot) : step F M c s =
      stepAct M c fr rest s.mem i (act F M.tab s.mem c.fill i.op i.ty i.tys (i.args.map (opnd F M.tab fr.env))) := by
  obtain ⟨b, h1, h2⟩ := h.inst
  unfold step
  rw [h.frames]
  simp only [h1, h2, stepInst, ite_eq_right hs]

theorem enough (h : accepts M f rs = true) (r : Row) :
    ∃ bs, M.body? f = some bs ∧ rs.count r ≤ ((insts bs).filter (answers M.tab r)).length := by
  obtain ⟨bs, hb, h2, _⟩ := faults_nil h
  refine ⟨bs, hb, ?_⟩
  by_cases hr : r ∈ rs
  · have := h2 r hr
    unfold lacks at this
    exact Nat.le_of_not_lt (of_decide_eq_false this)
  · rw [List.count_eq_zero.mpr hr]; exact Nat.zero_le _

theorem none_missing (h : accepts M f rs = true) {r : Row} (hr : r ∈ rs) :
    ∃ (b : Bid) (x : Block) (k : Nat) (i : Inst), M.block? f b = some x ∧ x.insts[k]? = some i ∧
      place? M.tab i = some r.place ∧ meets M.tab.types i r.want = true := by
  obtain ⟨bs, hb, hn⟩ := enough h r
  obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hr) hn)
  obtain ⟨hi, ha⟩ := List.mem_filter.mp hi
  unfold answers at ha
  simp only [Bool.and_eq_true, beq_iff_eq] at ha
  obtain ⟨b, k, x, h3, h4⟩ := mem_insts.mp hi
  exact ⟨b, x, k, i, by unfold Module.block?; rw [hb]; exact h3, h4, ha.1, ha.2⟩

theorem told_row (h : accepts M f rs = true) {bs : Array Block} (hb : M.body? f = some bs) {i : Inst} (hi : i ∈ insts bs)
    {w : Want} (hw : told M.tab.types i = some w) :
    plain M.tab.types i = true ∧ ∃ p, place? M.tab i = some p ∧ ⟨w, p⟩ ∈ rs := by
  obtain ⟨bs', hb', _, h3⟩ := faults_nil h
  rw [hb] at hb'; cases hb'
  have := h3 i hi
  unfold faultAt at this
  simp only [hw] at this
  split at this
  · cases this
  · rename_i hp
    refine ⟨by simpa using hp, ?_⟩
    split at this
    · cases this
    · rename_i q hq
      split at this
      · rename_i hc; exact ⟨q, hq, by simpa using hc⟩
      · cases this

def Alone (rs : List Row) (r : Row) : Prop := r ∈ rs ∧ ∀ q ∈ rs, q.place = r.place → q.want = r.want

theorem told_want (h : accepts M f rs = true) {bs : Array Block} (hb : M.body? f = some bs) {i : Inst} (hi : i ∈ insts bs)
    {w : Want} (hw : told M.tab.types i = some w) {r : Row} (hr : Alone rs r) (hp : place? M.tab i = some r.place) : w = r.want := by
  obtain ⟨_, p, h1, h2⟩ := told_row h hb hi hw
  rw [hp] at h1; cases h1
  exact hr.2 _ h2 rfl

def carried (F : Fixed) (M : Module) (fr : Frame) (rest : List Frame) (i : Inst) (m : Mem) (w : Want) : Out :=
  match w with
  | .arith o s w => match o.run ⟨s, w.bits⟩ (arg F M fr i 0) (arg F M fr i 1) with
    | .ok z => .next ⟨fr.after i.res (some (.int z)) :: rest, m⟩
    | .trap k => .fin (.trap k i.site m)
  | .index => if arg F M fr i 0 < arg F M fr i 1 then .next ⟨fr.after i.res none :: rest, m⟩ else .fin (.trap .bounds i.site m)
  | .range => .fin (.trap .bounds i.site m)

theorem told_step {s : State} {fr : Frame} {rest : List Frame} {i : Inst} (h : Stands M s fr rest i) (F : Fixed) (c : Choice)
    {w : Want} (hw : told M.tab.types i = some w) (hp : plain M.tab.types i = true) :
    step F M c s = carried F M fr rest i s.mem w := by
  unfold told at hw
  split at hw
  · rename_i o ho
    split at hw
    · rename_i sg wd hk
      cases hw
      obtain ⟨t, ht, hk⟩ := Option.map_eq_some_iff.mp hk
      rw [step_at h F c (by rw [ho]; simp)]
      unfold plain at hp
      rw [Bool.not_eq_true', ho, ht] at hp
      simp only [Option.getD_some] at hp
      unfold act carried arg
      rw [ho, ht]
      simp only [Option.getD_some]
      split
      · rename_i e; exact Bool.noConfusion (hp.symm.trans e)
      · simp only [hk, Key.it]
        split <;> rename_i e <;> simp only [e, stepAct, Key.val]
    · cases hw
  · rename_i ho
    cases hw
    rw [step_at h F c (by rw [ho]; simp)]
    unfold act carried arg
    rw [ho]
    simp only [Types.param, Op.lanewise, Op.scalar, Bool.false_or, Bool.false_and, Bool.false_eq_true, ite_false]
    split <;> simp only [stepAct]
  · rename_i ho
    cases hw
    rw [step_at h F c (by rw [ho]; simp)]
    unfold act carried
    rw [ho]
    simp only [Types.param, Op.lanewise, Op.scalar, Bool.false_or, Bool.false_and, Bool.false_eq_true, ite_false, stepAct]
  · cases hw

theorem row_step (h : accepts M f rs = true) {s : State} {fr : Frame} {rest : List Frame} {i : Inst} (k : Stands M s fr rest i)
    (hf : fr.fn = f) {r : Row} (hr : Alone rs r) (hp : place? M.tab i = some r.place) (ht : (told M.tab.types i).isSome = true)
    (F : Fixed) (c : Choice) : step F M c s = carried F M fr rest i s.mem r.want := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ht
  obtain ⟨bs, hb, _⟩ := faults_nil h
  have hi := k.mem (bs := bs) (by rw [hf]; exact hb)
  have := told_want h hb hi hw hr hp
  subst this
  exact told_step k F c hw (told_row h hb hi hw).1

theorem arith_step (h : accepts M f rs = true) {s : State} {fr : Frame} {rest : List Frame} {i : Inst} (k : Stands M s fr rest i)
    (hf : fr.fn = f) {o : Arith} {sg : Bool} {w : IntW} {p : Place} (hr : Alone rs ⟨.arith o sg w, p⟩)
    (hp : place? M.tab i = some p) (ht : (told M.tab.types i).isSome = true) (F : Fixed) (c : Choice)
    (a b : BitVec (bits (core sg w))) (ha : arg F M fr i 0 = toZ _ a) (hb : arg F M fr i 1 = toZ _ b) :
    step F M c s = match meant o _ a b with
      | .ok z => .next ⟨fr.after i.res (some (.int (toZ _ z))) :: rest, s.mem⟩
      | .error e => .fin (.trap (kindOf e) i.site s.mem) := by
  rw [row_step h k hf hr hp ht F c]
  unfold carried
  simp only [ha, hb, run_meant]
  cases meant o (core sg w) a b <;> rfl

theorem trap_kept (h : accepts M f rs = true) {W : World} {s t : State} {tr : List Event} (hs : Runs W M s tr t)
    {fr : Frame} {rest : List Frame} {i : Inst} (k : Stands M t fr rest i) (hf : fr.fn = f) {o : Arith} {sg : Bool} {w : IntW}
    {p : Place} (hr : Alone rs ⟨.arith o sg w, p⟩) (hp : place? M.tab i = some p) (ht : (told M.tab.types i).isSome = true)
    (a b : BitVec (bits (core sg w))) (ha : arg W.toFixed M fr i 0 = toZ _ a) (hb : arg W.toFixed M fr i 1 = toZ _ b)
    {e : StaveCore.Trap} (he : meant o _ a b = .error e) :
    Ends W M s tr (.trap (kindOf e) i.site t.mem) ∧ ∀ tr' t', ¬ Step W M t tr' t' := by
  have hst := fun c => arith_step h k hf hr hp ht W.toFixed c a b ha hb
  simp only [he] at hst
  refine ⟨⟨t, ⟨false, [], fun _ => 0⟩, hs, hst _⟩, fun tr' t' hn => ?_⟩
  cases hn with
  | silent e => rw [hst] at e; cases e
  | outside e _ => rw [hst] at e; cases e

theorem index_kept (h : accepts M f rs = true) {W : World} {s t : State} {tr : List Event} (hs : Runs W M s tr t)
    {fr : Frame} {rest : List Frame} {i : Inst} (k : Stands M t fr rest i) (hf : fr.fn = f) {p : Place}
    (hr : Alone rs ⟨.index, p⟩) (hp : place? M.tab i = some p) (ht : (told M.tab.types i).isSome = true)
    (hn : arg W.toFixed M fr i 1 ≤ arg W.toFixed M fr i 0) :
    Ends W M s tr (.trap .bounds i.site t.mem) ∧ ∀ tr' t', ¬ Step W M t tr' t' := by
  have hst := fun c => row_step h k hf hr hp ht W.toFixed c
  simp only [carried, ite_eq_right (Int.not_lt.mpr hn)] at hst
  refine ⟨⟨t, ⟨false, [], fun _ => 0⟩, hs, hst _⟩, fun tr' t' hn => ?_⟩
  cases hn with
  | silent e => rw [hst] at e; cases e
  | outside e _ => rw [hst] at e; cases e

end Ir.Src

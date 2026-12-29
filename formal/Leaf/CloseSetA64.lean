import Leaf.CloseSet
import Leaf.CloseSteady
import Leaf.CallCloseA64
import Leaf.DoorsA64

set_option autoImplicit false

namespace Leaf.CloseA

open Ir (World Module FnId Val Mem Event Ask)
open A64Leaf (CheckConfig FnHint)
open A64Leaf.Agg (abiOf argRegs checkAgg checkOut)
open A64Leaf.Descend (follow)
open Leaf.A
open Leaf.CallA (Callee Info Pushes callAbi callAbi_leaf checkCallsA64 calls_way)
open Leaf.Whole (wholeFn)
open Leaf.CloseSet

def tableAbi (M : Module) (f : FnId) : Abi A64.Reg :=
  match M.head? f with
  | some h => if scalarHead M f then callAbi h else abiOf M f
  | none => abiOf M f

theorem table_call {M : Module} {f : FnId} (hs : scalarHead M f = true) {h : Ir.Head} (hh : M.head? f = some h) : tableAbi M f = callAbi h := by
  unfold tableAbi
  rw [hh]
  exact ite_eq_left hs

def fewOk (M : Module) (f : FnId) : Bool :=
  !scalarHead M f || (M.head? f).all fun h => decide (h.params.length ≤ 8)

theorem table_leaf {M : Module} {f : FnId} (h : fewOk M f = true) : tableAbi M f = abiOf M f := by
  cases hh : M.head? f with
  | none => unfold tableAbi; rw [hh]
  | some hd =>
    cases hs : scalarHead M f with
    | false =>
      unfold tableAbi
      rw [hh]
      dsimp only
      rw [hs]
      rfl
    | true =>
      unfold fewOk at h
      rw [hs, hh] at h
      obtain ⟨h1, h2⟩ := scalar_head hh hs
      have h3 : hd.params.length ≤ 8 := of_decide_eq_true h
      rw [table_call hs hh, A64Leaf.Agg.abiOf_leaf hh h1 h2 h3]
      exact callAbi_leaf h3

def pushes (I : Linked) (g : FnId) : Bool := (follow I.code (I.body g).base [A64Leaf.Descend.Asm.push]).isSome

def who (I : Linked) (g : FnId) : Option Callee :=
  (I.hints g).bind fun h => if sliceOk I.code h then some ⟨(I.body g).base, (I.body g).size, pushes I g⟩ else none

theorem who_ok {I : Linked} {g : FnId} {d : Callee} (h : who I g = some d) :
    (I.body g).base = d.base ∧ (I.body g).size = d.size ∧ (d.push = true → pushes I g = true) := by
  unfold who at h
  obtain ⟨x, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h; exact ⟨rfl, rfl, fun h => h⟩
  · cases h

def based (I : Linked) (f : FnId) : Bool := decide ((I.body f).base.toNat % 4 = 0)

def leafOk (I : Linked) (f : FnId) (hint : FnHint) : Bool :=
  based I f && (((M8 I.M f) && passes (A64Leaf.checkBoth I.cfg I.M (I.body f) hint I.traps.env f)) ||
    (I.whole && wholeFn I.M f && (passes (checkAgg I.cfg I.M (I.body f) hint I.traps.env f) ||
      passes (checkOut I.cfg I.M (I.body f) hint I.traps.env f))))
where
  M8 (M : Module) (f : FnId) : Bool := (M.head? f).all fun h => decide (h.params.length ≤ 8)

def viaCalls (I : Linked) (f : FnId) (hint : FnHint) : Except A64Leaf.Refusal Item :=
  match checkCallsA64 I.cfg I.M (I.body f) hint I.traps.env (who I) f with
  | .error e => .error e
  | .ok i =>
    if !based I f then .error (.unalignedPc (I.body f).base)
    else if !scalarHead I.M f then .error (.unsupportedAbi "a function with a parameter or a result that is not scalar")
    else if !i.calls.all (scalarHead I.M) then .error (.unsupportedAbi "a callee with a parameter or a result that is not scalar")
    else .ok ⟨.calls, i.calls, i.size, i.own, 0⟩

def hasCall (M : Module) (f : FnId) : Bool :=
  match M.body? f with
  | some bs => bs.any fun b => b.insts.any fun i => (Leaf.Split.calls i).isSome
  | none => false

def accept (I : Linked) (f : FnId) : Except A64Leaf.Refusal Item :=
  match I.hints f with
  | none => .error (.missingBody f)
  | some hint => A64Leaf.Mac.guarded I.M (I.body f) fun _ =>
    if !hasCall I.M f && fewOk I.M f then
      if leafOk I f hint then .ok ⟨.leaf, [], 0, hint.frameMode.totalSize, 0⟩
      else .error (.unsupportedAbi "not accepted with a contract")
    else viaCalls I f hint

theorem accept_fits {I : Linked} {f : FnId} {i : Item} (h : accept I f = .ok i) :
    based I f = true ∧ A64Leaf.Mac.fits I.M.tab.target (I.body f) = true := by
  unfold accept at h
  split at h
  · cases h
  obtain ⟨h1, h⟩ := A64Leaf.Mac.guarded_ok h
  refine ⟨?_, h1⟩
  split at h
  · split at h
    · rename_i h2
      exact (Bool.and_eq_true_iff.mp h2).1
    · cases h
  · unfold viaCalls at h
    split at h
    · cases h
    · exact (Leaf.CloseSet.unless_ok h).1

theorem accept_tame {I : Linked} {f : FnId} {i : Item} (h : accept I f = .ok i) (hx : A64Leaf.inX28 I.M.tab.target = true)
    {pc : BitVec 64} {w : BitVec 32} (hw : (I.body f).readU32 pc = some w) : A64Leaf.Mac.Tame w :=
  A64Leaf.Mac.fits_tame (of_decide_eq_true (accept_fits h).1) (accept_fits h).2 hx hw

def mapItem (I : Linked) (f : FnId) : Item :=
  match I.hints f with
  | some h => if h.frameless then ⟨.leaf, [], 0, 0, 0⟩ else ⟨.leaf, [], h.frame.total, h.frame.total, 0⟩
  | none => ⟨.leaf, [], 0, 0, 0⟩

def itemOf (I : Linked) (f : FnId) : Item :=
  match accept I f with
  | .ok i => i
  | .error _ => mapItem I f

theorem item_of {I : Linked} {f : FnId} {i : Item} (h : accept I f = .ok i) : itemOf I f = i := by
  unfold itemOf
  rw [h]

def prog (I : Linked) (lo hi guard : Nat) : Prog A64.Reg where
  code := I.code
  body := I.body
  tenv := I.traps.env
  lo := lo
  hi := hi
  guard := guard
  size f := (itemOf I f).size
  own f := (itemOf I f).own
  abi := tableAbi I.M
  loops f := (itemOf I f).calls.contains f

section Push

variable {P : Prog A64.Reg} {M : Module} {W : World} {g : FnId}

theorem push_stops (hP : P.Ok) (hp : Pushes P g) {args : List Val} {m0 : Mem} {a : A64.State} (E : Enter P M g args m0 a)
    (h : ¬ 0 < a.sp.toNat - P.lo) : (∃ x, A64.step a = .fault (.memUnmapped x) a) ∧ P.code.inBounds a.pc 1 = true := by
  have hgg := hP.guard
  have hgl := hP.low
  have h1 := E.low
  have h2 := E.align
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hp
  obtain ⟨h5, _⟩ := A64Leaf.Descend.follow_cons he
  obtain ⟨w, h6⟩ := h5.step E.mem.code E.pc
  have h16 : (a.sp - 16#64).toNat = a.sp.toNat - 16 := Leaf.X.sub_toNat (k := 16) (by omega)
  have h7 : P.InGuard (a.sp - 16#64) := ⟨by omega, by omega⟩
  rw [A64Leaf.Descend.push_eq w h2, A64Leaf.Descend.checkMapped_none (E.mem.guard _ h7)] at h6
  refine ⟨⟨_, h6⟩, ?_⟩
  rw [E.pc]
  have h8 := h5.inside
  unfold A64Leaf.Code.inBounds at h8 ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h8 ⊢
  exact ⟨⟨h8.1.1, by omega⟩, by omega⟩

theorem pushed_loud {H : Type} {Q : Ask → List Val → A64.State → Prop} {K : H → A64.State → Option (Event × A64.State × H)}
    {D : Doors} (hk : HeedsAt D Q K) (hP : P.Ok) (hp : Pushes P g) {Z : A64.State × H → Prop} (h : Meets (((contract P M).heard H Q K).steady Z) W M g) :
    Meets (((contract P M).loud H Q K).steady Z) W M g := by
  refine h.steady_strict fun args m0 a0 tr b E G => ?_
  by_cases hr : 0 < (contract P M).room a0.1
  · exact .inr hr
  have E : Enter P M g args m0 a0.1 := E
  obtain ⟨⟨x, hx⟩, hin⟩ := push_stops hP hp E hr
  cases G with
  | here => exact .inl (.here _)
  | more h1 _ => exact absurd (hx.symm.trans h1.1) (fun h => nomatch h)
  | talk h1 _ =>
    exfalso
    cases hk.asks h1 with
    | kernel h2 =>
      cases h2 with
      | sys _ h2 => exact absurd (hx.symm.trans h2) (fun h => nomatch h)
      | atomic _ _ _ _ _ _ _ _ _ h2 => exact absurd (hx.symm.trans h2) (fun h => nomatch h)
    | door _ _ h2 => exact absurd (hin.symm.trans (h2.outside E.mem.code)) (by decide)

end Push

section Sound

variable {I : Linked} {lo hi guard : Nat} {W : World}

theorem prog_ok (S : Stack I lo hi guard) : (prog I lo hi guard).Ok where
  fits := I.fits
  hi := S.high
  guard := Nat.le_trans (by decide) S.room
  low := S.low
  apart := S.apart
  named := Traps.named_ok I.named

theorem leaf_ok (S : Stack I lo hi guard) {f : FnId} {hint : FnHint} (h : leafOk I f hint = true) (hf : fewOk I.M f = true)
    (hit : itemOf I f = ⟨.leaf, [], 0, hint.frameMode.totalSize, 0⟩) : Meets (contract (prog I lo hi guard) I.M) W I.M f := by
  have hP := prog_ok S
  have hin : Leaf.X.Inside ((prog I lo hi guard).body f) (prog I lo hi guard).code := I.inside f
  have habi : (prog I lo hi guard).abi f = abiOf I.M f := table_leaf hf
  have hloop : (prog I lo hi guard).loops f = false := by
    show (itemOf I f).calls.contains f = false
    rw [hit]
    rfl
  have hown : (prog I lo hi guard).own f = hint.frameMode.totalSize := by
    show (itemOf I f).own = _
    rw [hit]
  have hg : 8256 ≤ (prog I lo hi guard).guard := S.room
  unfold leafOk at h
  obtain ⟨hb, h⟩ := Bool.and_eq_true_iff.mp h
  have hbase : ((prog I lo hi guard).body f).base.toNat % 4 = 0 := of_decide_eq_true hb
  rcases Bool.or_eq_true_iff.mp h with h1 | h1
  · obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp h1
    have h1 := passes_ok h1
    refine all_meets (cfg := I.cfg) (hint := hint) hP hin ?_ (.inl h1) (fun hd hh => ?_) habi hloop hbase hown hg
    · unfold A64Leaf.Agg.checkAll
      rw [show A64Leaf.checkBoth I.cfg I.M ((prog I lo hi guard).body f) hint (prog I lo hi guard).tenv f = .ok () from h1]
    · unfold leafOk.M8 at h0
      rw [hh] at h0
      exact of_decide_eq_true h0
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h1
    obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h1
    rcases Bool.or_eq_true_iff.mp h2 with h4 | h4
    · exact agg_meets (cfg := I.cfg) hP hin (I.wholeOk h1) h3 (passes_ok h4) habi hloop hbase hown hg
    · exact out_meets (cfg := I.cfg) hP hin (I.wholeOk h1) h3 (passes_ok h4) habi hloop hbase hown hg

theorem calls_ok (S : Stack I lo hi guard) {calls : FnId → List FnId} {f : FnId} {hint : FnHint} {i : Item} (h : viaCalls I f hint = .ok i)
    (hit : itemOf I f = i) (hc : calls f = i.calls) :
    ∀ args m0 a0, (contract (prog I lo hi guard) I.M).enter f args m0 a0 →
      ∃ R, FnWay (contract (prog I lo hi guard) I.M) W I.M calls f args m0 a0 R := by
  unfold viaCalls at h
  split at h
  · cases h
  rename_i j hj
  obtain ⟨h1, h⟩ := Leaf.CloseSet.unless_ok h
  obtain ⟨h2, h⟩ := Leaf.CloseSet.unless_ok h
  obtain ⟨h3, h⟩ := Leaf.CloseSet.unless_ok h
  cases h
  intro args m0 a0 E
  refine calls_way W (prog_ok S) hj (I.inside f) (of_decide_eq_true h1) S.room (fun hd hh => table_call h2 hh)
    (fun g hg => ⟨fun hd hh => table_call (List.all_eq_true.mp h3 g hg) hh, fun d hd => who_ok hd⟩) (fun hl => ?_) ?_ ?_
    (fun g hg => by rw [hc]; exact hg) E
  · show (itemOf I f).calls.contains f = true
    rw [hit]
    exact List.contains_iff_mem.mpr hl
  · show (itemOf I f).size = _
    rw [hit]
  · show (itemOf I f).own = _
    rw [hit]

def itemCalls (I : Linked) (f : FnId) : List FnId := (itemOf I f).calls

theorem accept_each (S : Stack I lo hi guard) {f : FnId} {i : Item} (h : accept I f = .ok i) :
    Meets (contract (prog I lo hi guard) I.M) W I.M f ∨
      ∀ args m0 a0, (contract (prog I lo hi guard) I.M).enter f args m0 a0 →
        ∃ R, FnWay (contract (prog I lo hi guard) I.M) W I.M (itemCalls I) f args m0 a0 R := by
  have hit := item_of h
  unfold accept at h
  split at h
  · cases h
  rename_i hint _
  obtain ⟨_, h⟩ := A64Leaf.Mac.guarded_ok h
  split at h
  · rename_i hc
    obtain ⟨_, hf⟩ := Bool.and_eq_true_iff.mp hc
    split at h
    · rename_i hl
      cases h
      exact .inl (leaf_ok S hl hf hit)
    · cases h
  · exact .inr (calls_ok S h hit (congrArg Item.calls hit))

def usable (I : Linked) (g : FnId) : Bool := pushes I g || mute I.M g

theorem usable_loud {H : Type} {Q : Ask → List Val → A64.State → Prop} {K : H → A64.State → Option (Event × A64.State × H)}
    {D : Doors} (hk : HeedsAt D Q K) (S : Stack I lo hi guard) {g : FnId} (hg : usable I g = true)
    {Z : A64.State × H → Prop} (h : Meets (((contract (prog I lo hi guard) I.M).heard H Q K).steady Z) W I.M g) :
    Meets (((contract (prog I lo hi guard) I.M).loud H Q K).steady Z) W I.M g :=
  (Bool.or_eq_true_iff.mp hg).elim (fun hp => pushed_loud hk (prog_ok S) hp h) h.steady_mute

def closed (I : Linked) (gs names : List FnId) : Closed := closeOf (gs.filter (usable I)) (rowsOf (acceptAll (accept I) names))

theorem closed_row {gs names : List FnId} {r : Row} (h : r ∈ (closed I gs names).rows) : accept I r.1 = .ok r.2 := rows_ok (close_rows h)

theorem closed_tame {gs names : List FnId} {r : Row} (h : r ∈ (closed I gs names).rows) (hx : A64Leaf.inX28 I.M.tab.target = true)
    {pc : BitVec 64} {w : BitVec 32} (hw : (I.body r.1).readU32 pc = some w) : A64Leaf.Mac.Tame w := accept_tame (closed_row h) hx hw

theorem closed_calls {gs names : List FnId} {f : FnId} (hf : f ∈ (closed I gs names).rows.map Prod.fst) {g : FnId} (hg : g ∈ itemCalls I f) :
    g ∈ (closed I gs names).rows.map Prod.fst ∨ g ∈ (closed I gs names).asked := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hf
  have h1 : itemCalls I r.1 = r.2.calls := congrArg Item.calls (item_of (closed_row hr))
  rw [h1] at hg
  exact (close_closed hr hg).imp_left fun ⟨q, h2, h3⟩ => List.mem_map.mpr ⟨q, h2, h3⟩

theorem set_sound_at {H : Type} {Q : Ask → List Val → A64.State → Prop} {K : H → A64.State → Option (Event × A64.State × H)}
    {D : Doors} (hk : HeedsAt D Q K) (S : Stack I lo hi guard) {gs names : List FnId} {Z : A64.State × H → Prop}
    (runtime : ∀ g ∈ (closed I gs names).asked, Meets (((contract (prog I lo hi guard) I.M).heard H Q K).steady Z) W I.M g) :
    (∀ r ∈ (closed I gs names).rows, Meets (((contract (prog I lo hi guard) I.M).heard H Q K).steady Z) W I.M r.1) ∧
      ((contract (prog I lo hi guard) I.M).heard H Q K).Sole := by
  have hq : ∀ a e b, ¬ (contract (prog I lo hi guard) I.M).talk a e b := fun _ _ _ h => h
  have h := close_steady (C := (contract (prog I lo hi guard) I.M).loud H Q K) (Z := Z) (W := W) (M := I.M) (calls := itemCalls I)
    (fs := (closed I gs names).rows.map Prod.fst) (given := (closed I gs names).asked) (fun g hg => ?_) (fun f hf => ?_)
    fun f hf g hg => closed_calls hf hg
  · exact ⟨fun r hr => (h r.1 (List.mem_map_of_mem hr)).steady_relax, hk.sole _ _⟩
  · exact usable_loud hk S (List.mem_filter.mp (asked_given hg)).2 (runtime g hg)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hf
    refine (accept_each S (closed_row hr)).imp (loud_meets hq) fun h args m0 a0 hE => ?_
    obtain ⟨R, h1⟩ := h args m0 a0.1 hE
    exact loud_sim hq h1

theorem set_sound {H : Type} {Q : Ask → List Val → A64.State → Prop} {K : H → A64.State → Option (Event × A64.State × H)}
    (hk : Heeds Q K) (S : Stack I lo hi guard) {gs names : List FnId} {Z : A64.State × H → Prop}
    (runtime : ∀ g ∈ (closed I gs names).asked, Meets (((contract (prog I lo hi guard) I.M).heard H Q K).steady Z) W I.M g) :
    (∀ r ∈ (closed I gs names).rows, Meets (((contract (prog I lo hi guard) I.M).heard H Q K).steady Z) W I.M r.1) ∧
      ((contract (prog I lo hi guard) I.M).heard H Q K).Sole :=
  set_sound_at (hk.anywhere ⟨I.M.tab.types, fun _ => none⟩) S runtime

theorem set_alone (S : Stack I lo hi guard) {gs names : List FnId} (ha : (closed I gs names).asked = []) :
    ∀ r ∈ (closed I gs names).rows, Meets (contract (prog I lo hi guard) I.M) W I.M r.1 := by
  intro r hr
  refine close (fs := (closed I gs names).rows.map Prod.fst) (calls := itemCalls I) (fun f hf => ?_) (fun f hf g hg => ?_) r.1
    (List.mem_map_of_mem hr)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
    exact (accept_each S (closed_row hq)).elim .of_meets (fn_goal_way fun _ _ _ h => h)
  · refine (closed_calls hf hg).resolve_right fun h => ?_
    rw [ha] at h
    cases h

theorem row_size {gs names : List FnId} {r : Row} (h : r ∈ (closed I gs names).rows) :
    (prog I lo hi guard).size r.1 = r.2.size ∧ (prog I lo hi guard).own r.1 = r.2.own :=
  ⟨congrArg Item.size (item_of (closed_row h)), congrArg Item.own (item_of (closed_row h))⟩

end Sound

end Leaf.CloseA

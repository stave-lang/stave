import Leaf.CloseSet
import Leaf.CloseSteady
import Leaf.CallAbiX64
import Leaf.Heeds
import X64Leaf.Prologue

set_option autoImplicit false

namespace Leaf.CloseX

open Ir (World Module FnId Val Mem Event Ask)
open A64Leaf (CheckConfig FnHint)
open X64Leaf (argRegs frameOfHint)
open X64Leaf.Agg (abiOf checkAgg checkOut)
open Leaf.X
open Leaf.CallX (Callee Info callAbi callAbi_leaf checkCallsBoth calls_both calls_sim abi_same)
open Leaf.Whole (wholeFn)
open Leaf.CloseSet

def tableAbi (M : Module) (f : FnId) : Abi X64.Reg :=
  match M.head? f with
  | some h => if scalarHead M f then callAbi h else abiOf M f
  | none => abiOf M f

theorem table_call {M : Module} {f : FnId} (hs : scalarHead M f = true) {h : Ir.Head} (hh : M.head? f = some h) : tableAbi M f = callAbi h := by
  unfold tableAbi
  rw [hh]
  exact ite_eq_left hs

def fewOk (M : Module) (f : FnId) : Bool :=
  !scalarHead M f || (M.head? f).all fun h => decide (h.params.length ≤ argRegs.length)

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
      rw [table_call hs hh]
      exact (abi_same hh h1 h2 (of_decide_eq_true h)).symm

def who (I : Linked) (g : FnId) : Option Callee :=
  (I.hints g).bind fun h => if sliceOk I.code h then some ⟨(I.body g).base, (I.body g).size⟩ else none

theorem who_ok {I : Linked} {g : FnId} {d : Callee} (h : who I g = some d) : (I.body g).base = d.base ∧ (I.body g).size = d.size := by
  unfold who at h
  obtain ⟨x, _, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

def leafOk (I : Linked) (f : FnId) (hint : FnHint) : Bool :=
  passes (X64Leaf.checkBoth I.cfg I.M (I.body f) hint I.traps.env f) ||
    (I.whole && wholeFn I.M f && (passes (checkAgg I.cfg I.M (I.body f) hint I.traps.env f) ||
      passes (checkOut I.cfg I.M (I.body f) hint I.traps.env f)))

def viaCalls (I : Linked) (f : FnId) (hint : FnHint) : Except X64Leaf.Refusal Item :=
  match checkCallsBoth I.cfg I.M (I.body f) hint I.traps.env (who I) f with
  | .error e => .error e
  | .ok i =>
    if !decide (i.out ≤ 4096) then .error (.fn "calls" "more than a page of stack arguments")
    else if !scalarHead I.M f then .error (.fn "calls" "a function with a parameter or a result that is not scalar")
    else if !i.calls.all (scalarHead I.M) then .error (.fn "calls" "a callee with a parameter or a result that is not scalar")
    else .ok ⟨.calls, i.calls, i.size, i.own, i.out⟩

def hasCall (M : Module) (f : FnId) : Bool :=
  match M.body? f with
  | some bs => bs.any fun b => b.insts.any fun i => (Leaf.Split.calls i).isSome
  | none => false

def accept (I : Linked) (f : FnId) : Except X64Leaf.Refusal Item :=
  match I.hints f with
  | none => .error (.fn "calls" "no code")
  | some hint =>
    if !(frameOfHint hint).entered (I.body f) then .error (.fn "frame" "the prologue does not take the locals of the map")
    else if !hasCall I.M f && fewOk I.M f then
      if leafOk I f hint then .ok ⟨.leaf, [], 0, ownOf (frameOfHint hint), 0⟩
      else .error (.fn "leaf" "not accepted with a contract")
    else viaCalls I f hint

def mapItem (I : Linked) (f : FnId) : Item :=
  match I.hints f with
  | some h => ⟨.leaf, [], h.frame.total, ownOf (frameOfHint h), 0⟩
  | none => ⟨.leaf, [], 0, 0, 0⟩

def itemOf (I : Linked) (f : FnId) : Item :=
  match accept I f with
  | .ok i => i
  | .error _ => mapItem I f

theorem item_of {I : Linked} {f : FnId} {i : Item} (h : accept I f = .ok i) : itemOf I f = i := by
  unfold itemOf
  rw [h]

def prog (I : Linked) (lo hi guard : Nat) : Prog X64.Reg where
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
    (hit : itemOf I f = ⟨.leaf, [], 0, ownOf (frameOfHint hint), 0⟩) : Meets (contract (prog I lo hi guard) I.M) W I.M f := by
  have hP := prog_ok S
  have hin : Inside ((prog I lo hi guard).body f) (prog I lo hi guard).code := I.inside f
  have habi : (prog I lo hi guard).abi f = abiOf I.M f := table_leaf hf
  have hloop : (prog I lo hi guard).loops f = false := by
    show (itemOf I f).calls.contains f = false
    rw [hit]
    rfl
  have hown : (prog I lo hi guard).own f = ownOf (frameOfHint hint) := by
    show (itemOf I f).own = _
    rw [hit]
  have hg : 4120 ≤ (prog I lo hi guard).guard := Nat.le_trans (by decide) S.room
  unfold leafOk at h
  rcases Bool.or_eq_true_iff.mp h with h1 | h1
  · have h1 := passes_ok h1
    refine all_meets (cfg := I.cfg) (hint := hint) hP hin ?_ (.inl h1) habi hloop hown hg
    unfold X64Leaf.Agg.checkAll
    rw [show X64Leaf.checkBoth I.cfg I.M ((prog I lo hi guard).body f) hint (prog I lo hi guard).tenv f = .ok () from h1]
  · obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h1
    obtain ⟨h1, h3⟩ := Bool.and_eq_true_iff.mp h1
    rcases Bool.or_eq_true_iff.mp h2 with h4 | h4
    · exact agg_meets (cfg := I.cfg) hP hin (I.wholeOk h1) h3 (passes_ok h4) habi hloop hown hg
    · exact out_meets (cfg := I.cfg) hP hin (I.wholeOk h1) h3 (passes_ok h4) habi hloop hown hg

theorem calls_ok (S : Stack I lo hi guard) {calls : FnId → List FnId} {f : FnId} {hint : FnHint} {i : Item} (h : viaCalls I f hint = .ok i)
    (hit : itemOf I f = i) (hc : calls f = i.calls) :
    ∀ args m0 a0, (contract (prog I lo hi guard) I.M).enter f args m0 a0 →
      ∃ R, FnSim (contract (prog I lo hi guard) I.M) W I.M calls f args m0 a0 R := by
  unfold viaCalls at h
  split at h
  · cases h
  rename_i j hj
  obtain ⟨h1, h⟩ := Leaf.CloseSet.unless_ok h
  obtain ⟨h2, h⟩ := Leaf.CloseSet.unless_ok h
  obtain ⟨h3, h⟩ := Leaf.CloseSet.unless_ok h
  cases h
  obtain ⟨hint', hck⟩ := calls_both hj
  intro args m0 a0 E
  refine calls_sim W (prog_ok S) hck (I.inside f) S.align ?_ (fun hd hh => table_call h2 hh)
    (fun g hg => ⟨fun hd hh => table_call (List.all_eq_true.mp h3 g hg) hh, fun d hd => who_ok hd⟩) (fun hl => ?_) ?_ ?_
    (fun g hg => by rw [hc]; exact hg) E
  · have := of_decide_eq_true h1
    have := S.room
    show 4120 + j.out ≤ guard
    omega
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
        ∃ R, FnSim (contract (prog I lo hi guard) I.M) W I.M (itemCalls I) f args m0 a0 R := by
  have hit := item_of h
  unfold accept at h
  split at h
  · cases h
  rename_i hint _
  split at h
  · cases h
  split at h
  · rename_i hc
    obtain ⟨_, hf⟩ := Bool.and_eq_true_iff.mp hc
    split at h
    · rename_i hl
      cases h
      exact .inl (leaf_ok S hl hf hit)
    · cases h
  · exact .inr (calls_ok S h hit (congrArg Item.calls hit))

def closed (I : Linked) (gs names : List FnId) : Closed := closeOf gs (rowsOf (acceptAll (accept I) names))

theorem closed_row {gs names : List FnId} {r : Row} (h : r ∈ (closed I gs names).rows) : accept I r.1 = .ok r.2 := rows_ok (close_rows h)

theorem set_sound {H : Type} {Q : Ask → List Val → X64.State → Prop} {K : H → X64.State → Option (Event × X64.State × H)}
    (hk : Heeds Q K) (S : Stack I lo hi guard) {gs names : List FnId} {Z : X64.State × H → Prop}
    (runtime : ∀ g ∈ (closed I gs names).asked, Meets (((contract (prog I lo hi guard) I.M).heard H Q K).steady Z) W I.M g) :
    (∀ r ∈ (closed I gs names).rows, Meets (((contract (prog I lo hi guard) I.M).heard H Q K).steady Z) W I.M r.1) ∧
      ((contract (prog I lo hi guard) I.M).heard H Q K).Sole := by
  have hq : ∀ a e b, ¬ (contract (prog I lo hi guard) I.M).talk a e b := fun _ _ _ h => h
  have h := close_steady (fs := (closed I gs names).rows.map Prod.fst) (calls := itemCalls I) runtime (fun f hf => ?_) fun f hf g hg => ?_
  · exact ⟨fun r hr => h r.1 (List.mem_map_of_mem hr), hk.sole _ _⟩
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hf
    refine (accept_each S (closed_row hr)).imp (heard_meets hq) fun h args m0 a0 hE => ?_
    obtain ⟨R, h1⟩ := h args m0 a0.1 hE
    exact heard_sim hq h1
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hf
    have h1 : itemCalls I r.1 = r.2.calls := congrArg Item.calls (item_of (closed_row hr))
    rw [h1] at hg
    exact (close_closed hr hg).imp_left fun ⟨q, h2, h3⟩ => List.mem_map.mpr ⟨q, h2, h3⟩

theorem set_alone (S : Stack I lo hi guard) {gs names : List FnId} (ha : (closed I gs names).asked = []) :
    ∀ r ∈ (closed I gs names).rows, Meets (contract (prog I lo hi guard) I.M) W I.M r.1 := by
  intro r hr
  refine close_sims (fs := (closed I gs names).rows.map Prod.fst) (calls := itemCalls I) (fun f hf => ?_) (fun f hf g hg => ?_) r.1
    (List.mem_map_of_mem hr)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
    exact accept_each S (closed_row hq)
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hf
    have h1 : itemCalls I q.1 = q.2.calls := congrArg Item.calls (item_of (closed_row hq))
    rw [h1] at hg
    rcases close_closed hq hg with ⟨p, h2, h3⟩ | h2
    · exact List.mem_map.mpr ⟨p, h2, h3⟩
    · rw [show (closeOf gs (rowsOf (acceptAll (accept I) names))).asked = [] from ha] at h2
      cases h2

theorem row_size {gs names : List FnId} {r : Row} (h : r ∈ (closed I gs names).rows) :
    (prog I lo hi guard).size r.1 = r.2.size ∧ (prog I lo hi guard).own r.1 = r.2.own :=
  ⟨congrArg Item.size (item_of (closed_row h)), congrArg Item.own (item_of (closed_row h))⟩

end Sound

end Leaf.CloseX

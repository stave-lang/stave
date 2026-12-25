import IrElide.Always
import IrElide.Sem
import IrKit.Local
set_option autoImplicit false

namespace Ir.Elide

open Checked Calls

def tkOf : CTerm → Nat × Nat
  | .zero => (TM_ZERO, 0)
  | .par i => (TM_PARAM, i)
  | .lenPar i => (TM_LENPARAM, i)
  | .result => (TM_RESULT, 0)
  | .lenResult => (TM_LENRESULT, 0)

def rowOf (c : Claim) : SumRow := ⟨(tkOf c.a).1, (tkOf c.a).2, (tkOf c.b).1, (tkOf c.b).2, words c.w, NONE, 0⟩

def rowsOf (B : Ir.Module) (u : FnId) : List SumRow := ((((B.fn? u).map (·.claims)).getD []).filter fun c => !c.post).map rowOf

def needs (I : FnId → Bool) (A B : Ir.Module) (u : FnId) : List SumRow := if (A.fn? u).isSome && !I u then [] else rowsOf B u

def Met (R : List SumRow) (as : List Ir.Val) : Prop := ∀ r ∈ R, RowOn (as.map absV) r

def within (n : Nat) (r : SumRow) : Bool := (r.ak == TM_ZERO || decide (r.ai < n)) && (r.bk == TM_ZERO || decide (r.bi < n))

theorem termOn_take {xs : List Checked.Val} {k i n : Nat} (h : k = TM_ZERO ∨ i < n) : termOn (xs.take n) k i = termOn xs k i := by
  rcases h with rfl | h
  · rw [termOn_zero, termOn_zero]
  · unfold termOn; rw [List.getElem?_take_of_lt h]

theorem Met.take {R : List SumRow} {as : List Ir.Val} {n : Nat} (h : Met R as) (hn : R.all (within n) = true) :
    ∀ r ∈ R, RowOn ((as.take n).map absV) r := by
  intro r hr
  have := List.all_eq_true.mp hn r hr
  simp only [within, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  unfold RowOn
  rw [List.map_take, termOn_take this.1, termOn_take this.2]
  exact h r hr

def sideOf (T : Types) (cx : Cx) (os : List Ir.Opnd) (k i : Nat) : Option ValOff :=
  if k = TM_ZERO then some ⟨NZERO, W128.zero⟩
  else if k = TM_PARAM then match os[i]? with
    | some (.val v) => if (cx.intTyOf v).1 then some ⟨nodeVal v, W128.zero⟩ else none
    | some (.int z (some t)) => match T.key t with
      | .int _ _ => if (words z).toInt = z then some ⟨NZERO, words z⟩ else none
      | _ => none
    | _ => none
  else if k = TM_LENPARAM then match os[i]? with
    | some (.val v) => some ⟨nodeLen v, W128.zero⟩
    | _ => none
  else none

def goalAt (T : Types) (cx : Cx) (os : List Ir.Opnd) (r : SumRow) : Option Goal :=
  joined (sideOf T cx os r.ak r.ai) (sideOf T cx os r.bk r.bi) r.w

section
variable {cx : Cx} {F : Fixed} {T : Tables} {e : Ir.Env} {σ : Checked.Env}

theorem sideOf_ok (hT : Checked.Typed cx.prog σ) (hl : Like e σ) {os : List Ir.Opnd} (hb : ∀ o ∈ os, ∀ v ∈ o.uses, (e[v]?).isSome) {k i : Nat} {v : ValOff}
    (h : sideOf T.types cx os k i = some v) : nodeInt σ v.n + v.k.toInt = termOn ((os.map (opnd F T e)).map absV) k i := by
  unfold sideOf at h
  split at h
  · rename_i hk; cases h; subst hk
    rw [termOn_zero, nodeInt_NZERO, W128.zero_toInt]; rfl
  split at h
  · rename_i hk; subst hk
    split at h
    · rename_i u hu
      split at h
      · rename_i ht
        cases h
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hb _ (List.mem_of_getElem? hu) u (by simp [Opnd.uses]))
        have hσ : σ u = some (absV x) := by rw [hl u, hx]; rfl
        obtain ⟨z, hz, _⟩ := intTyOf_val hT ht hσ
        have : ((os.map (opnd F T e)).map absV)[i]? = some (.int z) := by
          rw [List.getElem?_map, List.getElem?_map, hu]
          show some (absV (e.val u)) = _
          rw [val_get hx, hz]
        rw [termOn_param this, nodeInt_val _ (hz ▸ hσ), W128.zero_toInt]; exact Int.add_zero z
      · cases h
    · rename_i z t hu
      split at h
      · rename_i s w hk
        split at h
        · rename_i hz
          cases h
          have : ((os.map (opnd F T e)).map absV)[i]? = some (.int z) := by
            rw [List.getElem?_map, List.getElem?_map, hu]
            show some (absV ((T.types.key t).val z)) = _
            rw [hk]; rfl
          rw [termOn_param this, nodeInt_NZERO, hz]; exact Int.zero_add z
        · cases h
      · cases h
    · cases h
  split at h
  · rename_i hk; subst hk
    split at h
    · rename_i u hu
      cases h
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hb _ (List.mem_of_getElem? hu) u (by simp [Opnd.uses]))
      have hσ : σ u = some (absV x) := by rw [hl u, hx]; rfl
      have : ((os.map (opnd F T e)).map absV)[i]? = some (absV x) := by
        rw [List.getElem?_map, List.getElem?_map, hu]
        show some (absV (e.val u)) = _
        rw [val_get hx]
      rw [termOn_len this, nodeInt_len _ hσ, W128.zero_toInt]; exact Int.add_zero _
    · cases h
  · cases h

theorem goalAt_ok (hT : Checked.Typed cx.prog σ) (hl : Like e σ) {os : List Ir.Opnd} (hb : ∀ o ∈ os, ∀ v ∈ o.uses, (e[v]?).isSome) {r : SumRow} {g : Goal}
    (h : goalAt T.types cx os r = some g) (hg : GoalHolds σ g) : RowOn ((os.map (opnd F T e)).map absV) r := by
  obtain ⟨a, b, ha, hb', key⟩ := joined_iff h
  have := (key σ).mp hg
  rw [sideOf_ok (F := F) hT hl hb ha, sideOf_ok (F := F) hT hl hb hb'] at this
  exact this

end

def origin (A B : Ir.Module) (u : FnId) : Option FnId :=
  (B.fn? u).bind fun y => (List.range A.fns.size).find? fun f => (A.fn? f).any fun x => x.head.name == { y.head.name with unchecked := false }

def partner (A B : Ir.Module) (u : FnId) : Option FnId := if (A.fn? u).isSome then some u else origin A B u

def names (u : FnId) (bs : Array Ir.Block) : Bool := bs.any fun b => b.insts.any fun i => i.op == .call u

def unknown (A : Ir.Module) (u : FnId) : Bool :=
  (A.fn? u).isNone && decide (A.tab.init ≠ some u) && decide (A.tab.main ≠ some u) && A.fns.all fun f => match f.bind (·.body) with
    | some bs => !names u bs
    | none => true

theorem unknown_call {A : Ir.Module} {u f : FnId} {bs : Array Ir.Block} {b p : Nat} {k : Ir.Block} {i : Ir.Inst} (h : unknown A u = true)
    (hf : A.body? f = some bs) (hb : bs[b]? = some k) (hi : k.insts[p]? = some i) : i.op ≠ .call u := by
  intro e
  simp only [unknown, Bool.and_eq_true] at h
  obtain ⟨g, h1, h2⟩ := Option.bind_eq_some_iff.mp hf
  have := (Array.all_eq_true_iff_forall_mem.mp h.2) (some g) (Array.mem_of_getElem? (by
    have : A.fns[f]? = some (some g) := Option.join_eq_some_iff.mp h1
    exact this))
  simp only [Option.bind_some, h2, names, Bool.not_eq_true', ← Bool.not_eq_true, Array.any_eq_true'] at this
  exact this ⟨k, Array.mem_of_getElem? hb, i, Array.mem_of_getElem? hi, by simp [e]⟩

end Ir.Elide

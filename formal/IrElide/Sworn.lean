import IrElide.Track
set_option autoImplicit false

namespace Ir.Elide

open Checked (Init Reach Cx CxOk)
open Calls (RowOut termWith)

structure Valid (A : Module) (L : List Oath) (f : FnId) (c : Sight) (x : Array Block) (bs : List Checked.Block) : Prop where
  body : A.body? f = some x
  model : Modelled (tabOf A c) x bs
  first : ∃ p, x[0]? = some p ∧ c.roots = p.params.map (·.1)
  shares : ∀ g ∈ c.places, shares A f g = true
  fields : ∀ a j, (a, j) ∈ c.fields → a ∉ c.roots ∧ ∃ g, c.places[j]? = some g ∧ ∀ (b : Nat) (k : Block), x[b]? = some k →
    (∀ p ∈ k.params, p.1 ≠ a) ∧ ∀ i ∈ k.insts.toList, i.res = some a → fieldAt A.tab.types c.roots g i = true
  vows : ∀ s ∈ c.vows, backed A L s = true

structure Open (T : Tab) (bs : List Checked.Block) (cx : Cx) : Prop where
  same : cx.bs = bs
  prog : cx.prog = progOf T bs
  wf : Checked.WF cx.bs
  ok : ∀ R es, CxOk (progOf T bs).M (witness R es) cx

theorem ready_ok {A : Module} {L : List Oath} {f : FnId} {c : Sight} {x : Array Block} {cx : Cx} (hx : A.body? f = some x)
    (h : ready A L f c x = some cx) : ∃ bs, Valid A L f c x bs ∧ Open (tabOf A c) bs cx := by
  unfold ready at h
  split at h
  · cases h
  rename_i bs hbs
  split at h
  · cases h
  rename_i cy hcy
  split at h
  case isFalse => cases h
  rename_i hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := hc
  have wf := (Checked.Fast.context_ok hcy (w := witness [] []) rfl).2.1
  have prog := Checked.Fast.context_prog hcy (fn := (tabOf A c).fn bs) (bs := bs) rfl rfl
  have ebs : cy.bs = bs := congrArg Checked.Prog.bs prog
  cases h
  simp only [rooted, Bool.and_eq_true, decide_eq_true_eq] at h5
  obtain ⟨⟨r1, r2⟩, r3⟩ := h5
  refine ⟨bs, ⟨hx, ⟨hbs, h3, fun b k hk i hi => ?_, ebs ▸ wf⟩, ?_, List.all_eq_true.mp r2, fun a j ha => ?_, List.all_eq_true.mp h6⟩, ⟨ebs, prog, wf, fun R es => ?_⟩⟩
  · have := (Array.all_eq_true_iff_forall_mem.mp h4) k (Array.mem_of_getElem? hk)
    exact (Array.all_eq_true_iff_forall_mem.mp this) i (Array.mem_toList_iff.mp hi)
  · obtain ⟨p, h7, h8⟩ := Option.map_eq_some_iff.mp r1.symm
    exact ⟨p, h7, h8.symm⟩
  · have := List.all_eq_true.mp r3 _ ha
    simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at this
    refine ⟨this.1, ?_⟩
    have := this.2
    split at this
    · rename_i g hg
      refine ⟨g, hg, fun b k hk => ?_⟩
      have := (Array.all_eq_true_iff_forall_mem.mp this) k (Array.mem_of_getElem? hk)
      simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at this
      refine ⟨this.1, fun i hi hr => ?_⟩
      have := (Array.all_eq_true_iff_forall_mem.mp this.2) i (Array.mem_toList_iff.mp hi)
      simpa [hr] using this
    · cases this
  · have := (Checked.Fast.context_ok hcy (w := witness R es) rfl).1
    exact ⟨this.hM, this.hf, this.hfn, this.hbody, this.hnb, this.hpos, this.hnv, this.hfl, this.hdefInst, this.hdefBlk,
      this.hinCount, this.hinFrom, this.hinThen, this.hret, this.reachS, this.enc⟩

section
variable {A : Module} {c : Sight} {x : Array Block} {bs : List Checked.Block} {S : List Vow} {g : Nat → Int} {args : List Checked.Val} {e : Env} {b p : Nat}

theorem Tracks.given {T : Tab} (tr : Tracks S g (progOf T bs) args e b p) (H : Modelled T x bs) {k : Block} (hk : x[0]? = some k) :
    args = k.params.map (fun q => absV (e.val q.1)) ∧ ∀ q ∈ k.params, (e[q.1]?).isSome := by
  obtain ⟨σ0, σ, h1, h2, h3⟩ := tr
  have inv := Checked.inv_reach H.wf h1 h2
  obtain ⟨t, _, hB⟩ := H.block hk
  obtain ⟨B0, k1, k2, _, k4⟩ := h1
  rw [show (progOf T bs).bs[0]? = some _ from hB] at k1
  cases k1
  have key : ∀ (i : Nat) (q : Vid × Ty), k.params[i]? = some q → ∃ w, e[q.1]? = some w ∧ args[i]? = some (absV w) := by
    intro i q hq
    have mem : q.1 ∈ k.params.map (·.1) := List.mem_map_of_mem (List.mem_of_getElem? hq)
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (Checked.bindAll_mem (σ := fun _ => none) k2.1 mem)
    rw [← k4] at hy
    have hs := inv.entry q.1 (by show _ ∈ (Checked.blockAt bs 0).params; rw [Checked.blockAt_of hB]; exact mem)
    rw [hy, h3 q.1] at hs
    obtain ⟨w, w1, rfl⟩ := Option.map_eq_some_iff.mp hs
    refine ⟨w, w1, ?_⟩
    rw [k4] at hy
    rcases Checked.bindAll_some hy with h | ⟨j, j1, j2⟩
    · cases h
    · have hi : (k.params.map (·.1))[i]? = some q.1 := by rw [List.getElem?_map, hq]; rfl
      have li := (List.getElem?_eq_some_iff.mp hi).1
      have : i = j := ((H.nodup hk).getElem?_inj li).mp (hi.trans j1.symm)
      rw [this]; exact j2
  refine ⟨List.ext_getElem? fun i => ?_, fun q hq => ?_⟩
  · cases hq : k.params[i]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp hq
      rw [List.getElem?_map, hq, List.getElem?_eq_none_iff.mpr (by rw [← k2.1, List.length_map]; exact this)]; rfl
    | some q =>
      obtain ⟨w, w1, w2⟩ := key i q hq
      rw [List.getElem?_map, hq, w2, Option.map_some, val_get w1]
  · obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
    obtain ⟨w, w1, _⟩ := key i q hi
    rw [w1]; rfl

theorem outOf_ok {cx : Cx} {F : Fixed} {σ : Checked.Env} (hT : Checked.Typed cx.prog σ) (hl : Like e σ) {os : List Opnd} {v : Option Opnd}
    (hb : ∀ o ∈ os, ∀ w ∈ o.uses, (e[w]?).isSome) (hv : ∀ o, v = some o → ∀ w ∈ o.uses, (e[w]?).isSome) {k i : Nat} {q : Checked.ValOff}
    (h : outOf A.tab.types cx os v k i = some q) :
    Checked.nodeInt σ q.n + q.k.toInt = termWith ((os.map (opnd F A.tab e)).map absV) (v.map fun v => absV (opnd F A.tab e v)) k i := by
  have hv' : ∀ o ∈ v.toList, ∀ w ∈ o.uses, (e[w]?).isSome := fun o ho => hv o (by simpa using ho)
  unfold outOf at h
  split at h
  · rename_i hk; subst hk
    rw [sideOf_ok (F := F) (T := A.tab) hT hl hv' h]
    cases v with
    | none => simp [termWith, Calls.termOn, Checked.TM_PARAM]
    | some o => simp only [termWith, Calls.termOn, ite_true, Option.toList_some, List.map_cons, List.map_nil, List.getElem?_cons_zero, Option.map_some]; rfl
  split at h
  · rename_i hk; subst hk
    rw [sideOf_ok (F := F) (T := A.tab) hT hl hv' h]
    cases v with
    | none => simp [termWith, Calls.termOn, Checked.TM_PARAM, Checked.TM_LENPARAM, Checked.TM_RESULT, Checked.TM_LENRESULT]
    | some o => simp [termWith, Calls.termOn, Checked.TM_PARAM, Checked.TM_LENPARAM, Checked.TM_RESULT, Checked.TM_LENRESULT]
  · rename_i h1 h2
    rw [Calls.termWith_term h1 h2]
    exact sideOf_ok (F := F) (T := A.tab) hT hl hb h

structure Gave (o : Oath) (args : List Checked.Val) (g : Nat → Int) (v : Option Checked.Val) : Prop where
  rows : ∀ r ∈ o.rows, RowOut args v r
  read : o.gets.isSome = true → v = some (.int (g 0))

def Swears (A : Module) (o : Oath) (x : Array Block) (bs : List Checked.Block) : Prop :=
  ∀ (F : Fixed) (b : Nat) (p : Block) (v : Option Opnd) (g : Nat → Int) (args : List Checked.Val) (e : Env), x[b]? = some p →
    p.term = .ret v → Tracks o.sight.vows g (progOf (tabOf A o.sight) bs) args e b p.insts.size → (∀ o, v = some o → ∀ w ∈ o.uses, (e[w]?).isSome) →
      Gave o args g (v.map fun v => absV (opnd F A.tab e v))

theorem sworn_ok {L : List Oath} {o : Oath} (h : sworn A L o = true) : ∃ x bs, Valid A L o.fn o.sight x bs ∧ Swears A o x bs ∧
    (∀ r ∈ o.rows, inside o.sight.roots.length r = true) ∧ ∀ g, o.gets = some g → o.sight.places = [g] := by
  unfold sworn at h
  split at h
  · cases h
  rename_i x hx
  split at h
  · cases h
  rename_i cx hcx
  obtain ⟨bs, V, O⟩ := ready_ok hx hcx
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h0⟩, h2⟩ := h
  refine ⟨x, bs, V, fun F b p v g args e hp hv tr hb => ?_, List.all_eq_true.mp h1, fun g hg => by rw [hg] at h0; simpa using h0⟩
  have := List.all_eq_true.mp h2 b (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp hp).1)
  simp only [hp, hv, Bool.and_eq_true] at this
  obtain ⟨h3, h4⟩ := this
  obtain ⟨p0, r1, r2⟩ := V.first
  obtain ⟨a1, a2⟩ := Tracks.given tr V.model r1
  obtain ⟨σ0, σ, t1, t2, t3⟩ := tr
  obtain ⟨t, _, hB⟩ := V.model.block hp
  have len : (Checked.blockAt cx.bs b).insts.length = p.insts.size := by rw [O.same, Checked.blockAt_of hB]; simp
  have t1' : Init cx.prog args σ0 := by rw [O.prog]; exact t1
  have t2' : Reach cx.prog (rel o.sight.vows g) σ0 (.run b (Checked.blockAt cx.bs b).insts.length σ) := by rw [O.prog, len]; exact t2
  have typed := (Checked.inv_reach O.wf t1' t2').typed
  refine ⟨fun r hr => ?_, fun q => ?_⟩
  · obtain ⟨k, hk, e'⟩ := List.mem_iff_getElem.mp hr
    have := List.all_eq_true.mp h3 k (List.mem_range.mpr hk)
    rw [List.getElem?_eq_getElem hk, e'] at this
    simp only [givesRow] at this
    split at this
    case h_2 => cases this
    rename_i q hq
    have holds := proverOf_right (args := args) (O.ok [] _) O.wf (fun _ => Calls.preHolds_of_rows O.wf t1' (by simp [witness])) t1' b Checked.END _ σ t2'
      (Checked.pt_end (O.ok [] [])) _ _ _ (fine_ok this)
    obtain ⟨u, w, u1, w1, key⟩ := joined_iff hq
    have holds := (key σ).mp holds
    have bound : ∀ y ∈ o.sight.roots.map Opnd.val, ∀ w ∈ y.uses, (e[w]?).isSome := by
      intro y hy w hw
      rw [r2, List.map_map] at hy
      obtain ⟨z, z1, rfl⟩ := List.mem_map.mp hy
      simp only [Function.comp, Opnd.uses, List.mem_singleton] at hw
      subst hw; exact a2 z z1
    rw [outOf_ok (F := F) typed t3 bound hb u1, outOf_ok (F := F) typed t3 bound hb w1] at holds
    have same : ((o.sight.roots.map Opnd.val).map (opnd F A.tab e)).map absV = args := by
      rw [a1, r2]; simp only [List.map_map]; rfl
    rw [same] at holds
    exact holds
  · have h4 := (Bool.or_eq_true _ _ ▸ h4).resolve_left fun k => by cases ho : o.gets <;> simp [ho] at q k
    simp only [givesRead, Bool.and_eq_true] at h4
    obtain ⟨g2, g3⟩ := h4
    split at g3
    case h_2 => cases g3
    rename_i n os r w hd
    simp only [Bool.and_eq_true, beq_iff_eq] at g3
    obtain ⟨⟨rfl, g4⟩, g5⟩ := g3
    have H := Checked.here_of (O.ok [] []) O.wf (fun _ => Calls.preHolds_of_rows O.wf t1' (by simp [witness])) t1' t2' (Checked.pt_end (O.ok [] []))
    obtain ⟨_, ys, y, _, _, y1, y2, _⟩ := vow_call H (Calls.call_facts (P := cx.prog) O.wf t1' t2') hd g2 g5
    have := y1.2 0 (by rw [g4])
    obtain ⟨z, z1, z2⟩ := y2 _ rfl
    rw [this] at z1; cases z1
    rw [t3] at z2
    obtain ⟨w', w1, w2⟩ := Option.map_eq_some_iff.mp z2
    show some (absV (e.val _)) = _
    rw [val_get w1, w2]

end

end Ir.Elide

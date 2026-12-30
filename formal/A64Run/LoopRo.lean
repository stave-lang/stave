import A64Run.SoundRo
import A64Run.Loop

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Run

open A64

theorem checkRo_ok {u : Fn} {ps : List Prog} (h : u.checkRo ps = true) :
    u.shapeOk = true ∧ ∀ (h : Nat) (t : Head), u.heads[h]? = some t →
      liftCore u (jumpToRo u.heads) (u.code.length + 1) true t.pc t.st = .ok (body ps h) := by
  simp only [Fn.checkRo, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨h1, _⟩, h3⟩ := h
  refine ⟨h1, fun h t ht => ?_⟩
  have hlt : h < u.heads.length := by
    rcases Nat.lt_or_ge h u.heads.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at ht; cases ht
  have h4 := (h3 h hlt).1
  unfold Fn.blockRo at h4
  rw [ht] at h4
  unfold Res.is at h4
  split at h4
  · rename_i q hq
    rw [decide_eq_true_eq] at h4
    rw [← h4]
    exact hq
  · cases h4

theorem entRV_plain (i k : Nat) (w : Width) : isRo (entRV i k w) = false := by
  cases w <;> simp only [entRV] <;> split <;> rfl

theorem entry_plain (g : Sig) (r : Nat) (hr : r < 31) : isRo (getR (entrySt g).regs r) = false := by
  show isRo (getR (entryRegs g.locs g.args 0 ++ heldArgs g) r) = false
  rw [getR_heldArgs _ _ _ (by omega)]
  rcases getR_entry g.locs g.args 0 r with h | ⟨i, w, _, _, h⟩
  · rw [h]; rfl
  · rw [h]; exact entRV_plain _ _ _

theorem entry_ro {img : Mem} {base : BitVec 64} {u : Fn} {s0 : State} {as : List Val} (rbase : Nat → BitVec 64)
    (hc : u.shapeOk = true) (hp : Pre img base u.sig.depth s0) (hw : as.map Val.wd = u.sig.args) (ha : ArgsAt s0 as u.sig.locs) :
    AtRo u base rbase s0 0 as noMem s0 := by
  obtain ⟨t, h1, h2, h3, h4⟩ := entry_on hc hp hw ha
  refine ⟨t, h1, h2, ⟨fun ρ' hρ => ?_, h3.zone⟩, h4⟩
  have ht := (shape_ok hc).1
  rw [h1] at ht
  cases ht
  have h5 := h3.core ρ' hρ
  exact ⟨fun r hr => ⟨rvok_rbase_irrel (entry_plain u.sig r hr) (h5.regs r hr).1, (h5.regs r hr).2.1, (h5.regs r hr).2.2⟩,
    h5.fl, h5.vec, h5.sp, h5.spLe, fun c hc => (by cases hc), h5.out, h5.mapped⟩

theorem mk_setup_ro {img : Mem} {base : BitVec 64} {callee rbase : Nat → BitVec 64} {u : Fn} {ps : List Prog} {C : Calls} {s0 : State}
    (hc : u.checkRo ps = true) (hpl : ∃ data, Placed img base u.code callee data ∧ Holds img u.data data ∧ RMapOk u.blobs img rbase u.rmap data)
    (hcal : CalleesOk img callee u C) (hf : FloatOk C) (hb : RoOk u.blobs C) (hp : Pre img base u.sig.depth s0) :
    RoSetup img base callee rbase u C s0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := shape_ok (checkRo_ok hc).1
  exact ⟨hpl, hp.pc, hp.code, hp.apart, hp.pcAligned, h6, h8, hcal, ⟨hp.spAligned, hp.stack, h4, h3, h5, h7⟩, hf, hb⟩

theorem head_out_ro {img : Mem} {base : BitVec 64} {callee rbase : Nat → BitVec 64} {u : Fn} {ps : List Prog} {C : Calls} {s0 : State}
    (hu : RoSetup img base callee rbase u C s0) (hc : u.checkRo ps = true) {h : Nat} {as : List Val} {m : Mem} {s : State}
    (ha : AtRo u base rbase s0 h as m s) : OutRo u base rbase C s0 1 (envOf as) as.length m (body ps h) s := by
  obtain ⟨t, h1, h2, h3, h4⟩ := ha
  have h5 := lift_ok_ro hu _ _ _ _ _ _ _ _ ((checkRo_ok hc).2 h t h1) h3 h4
  rw [(hu.heads h t h1).2, ← h2, List.length_map] at h5
  exact h5

theorem atRo_params {u : Fn} {base : BitVec 64} {rbase : Nat → BitVec 64} {s0 : State} {h : Nat} {as : List Val} {m : Mem} {s : State}
    (ha : AtRo u base rbase s0 h as m s) : h < u.heads.length ∧ as.map Val.wd = paramsAt u h := by
  obtain ⟨t, h1, h2, _⟩ := ha
  refine ⟨?_, ?_⟩
  · rcases Nat.lt_or_ge h u.heads.length with h | h
    · exact h
    · rw [List.getElem?_eq_none h] at h1; cases h1
  · unfold paramsAt
    rw [h1]
    exact h2

theorem iter_returns_ro {img : Mem} {base : BitVec 64} {callee rbase : Nat → BitVec 64} {u : Fn} {ps : List Prog} {C : Calls} {s0 : State}
    (hu : RoSetup img base callee rbase u C s0) (hc : u.checkRo ps = true) (k : Nat) :
    ∀ (h : Nat) (as : List Val) (m : Mem) (s : State) (r : BitVec u.sig.ret.bits), AtRo u base rbase s0 h as m s →
      iter u ps C k h as m = some r → ∃ j t, runN j s = some t ∧ Done u s0 t r := by
  induction k with
  | zero => intro h as m s r _ hi; cases hi
  | succ k ih =>
    intro h as m s r ha hi
    rcases head_out_ro hu hc ha with ⟨j, t, _, h2, h3⟩ | ⟨h1, _⟩
    · rcases h3 with ⟨r', h4, h5⟩ | ⟨h', as', m', h4, h5⟩
      · have h6 := (h5 (iter u ps C k)).symm.trans hi
        cases h6
        exact ⟨j, t, h2, h4⟩
      · obtain ⟨j', t', h7, h8⟩ := ih h' as' m' t r h4 ((h5 (iter u ps C k)).symm.trans hi)
        exact ⟨j + j', t', by rw [runN_of h2]; exact h7, h8⟩
    · have h6 := (h1 (iter u ps C k)).symm.trans hi
      cases h6

theorem none_forever_ro {img : Mem} {base : BitVec 64} {callee rbase : Nat → BitVec 64} {u : Fn} {ps : List Prog} {C : Calls} {s0 : State}
    {F : Blocks u.sig.ret} (hu : RoSetup img base callee rbase u C s0) (hc : u.checkRo ps = true) (he : Eqs u ps C F)
    (hx : u.sig.exact = true) (n : Nat) : ∀ (h : Nat) (as : List Val) (m : Mem) (s : State), AtRo u base rbase s0 h as m s →
      F h as m = none → (runN n s).isSome = true := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro h as m s ha hf
    obtain ⟨p1, p2⟩ := atRo_params ha
    rw [he h as m p1 p2] at hf
    rcases head_out_ro hu hc ha with ⟨j, t, h1, h2, h3⟩ | ⟨_, h2⟩
    · rcases h3 with ⟨r', h4, h5⟩ | ⟨h', as', m', h4, h5⟩
      · rw [h5 F] at hf; cases hf
      · rw [h5 F] at hf
        by_cases hn : n ≤ j
        · have h6 : (runN (n + (j - n)) s).isSome = true := by
            rw [show n + (j - n) = j by omega, h2]; rfl
          exact runN_prefix h6
        · have h6 := ih (n - j) (by omega) h' as' m' t h4 hf
          rw [← runN_of h2, show j + (n - j) = n by omega] at h6
          exact h6
    · exact h2 hx n

theorem run_ok_ro {img : Mem} {base : BitVec 64} {callee rbase : Nat → BitVec 64} {u : Fn} {ps : List Prog} {C : Calls} {s : State} {as : List Val}
    (hc : u.checkRo ps = true) (hpl : ∃ data, Placed img base u.code callee data ∧ Holds img u.data data ∧ RMapOk u.blobs img rbase u.rmap data)
    (hcal : CalleesOk img callee u C) (hf : FloatOk C) (hb : RoOk u.blobs C) (hp : Pre img base u.sig.depth s)
    (hw : as.map Val.wd = u.sig.args) (ha : ArgsAt s as u.sig.locs) {k : Nat} {r : BitVec u.sig.ret.bits}
    (hr : iter u ps C k 0 as noMem = some r) : Returns u.sig.depth u.sig.keep u.sig.ret s r u.sig.fret := by
  obtain ⟨j, t, h1, h2⟩ := iter_returns_ro (mk_setup_ro hc hpl hcal hf hb hp) hc k 0 as noMem s r (entry_ro rbase (checkRo_ok hc).1 hp hw ha) hr
  exact ⟨j, t, h1, h2.1, h2.2⟩

theorem meets_ok_ro {img : Mem} {base : BitVec 64} {callee rbase : Nat → BitVec 64} {u : Fn} {ps : List Prog} {C : Calls}
    {F : Blocks u.sig.ret} (hc : u.checkRo ps = true) (he : Eqs u ps C F) (hl : Least u ps C F)
    (hpl : ∃ data, Placed img base u.code callee data ∧ Holds img u.data data ∧ RMapOk u.blobs img rbase u.rmap data)
    (hcal : CalleesOk img callee u C) (hf : FloatOk C) (hb : RoOk u.blobs C) :
    Meets img base u.sig fun as => F 0 as noMem := by
  intro s as hp hw ha
  have hu := mk_setup_ro hc hpl hcal hf hb hp
  have hat := entry_ro rbase (checkRo_ok hc).1 hp hw ha
  obtain ⟨p1, p2⟩ := atRo_params hat
  refine ⟨fun r hr => ?_, fun hx hn n => none_forever_ro hu hc he hx n 0 as noMem s hat hn⟩
  obtain ⟨k, hk⟩ := hl 0 as noMem r p1 p2 hr
  exact run_ok_ro hc hpl hcal hf hb hp hw ha hk

end A64Run

#print axioms A64Run.run_ok_ro
#print axioms A64Run.meets_ok_ro

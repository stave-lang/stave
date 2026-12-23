import Boundary.Whole

open Model

namespace Boundary

section Accepts

open Checked

def Test.Decided (fn : Checked.Fn) (t : Test) (ys : List Val) (v : Option Val) : Prop :=
  ∃ a b, t.left.value fn ys v = some (.int a) ∧ t.right.value fn ys v = some (.int b) ∧ t.cmp.holds a b

theorem side_eval {fn : Checked.Fn} {σ : Env} {k : Nat} {ys : List Val} {r : Val} {s : Side} {z : Int}
    (hh : Holding σ k ys r) (hs : s.Within k) (hv : s.value fn (ys.map seen) (some (seen r)) = some (.int z)) :
    evalO fn σ (s.opnd k) = some (.int z) := by
  cases s with
  | arg i =>
    have h1 := hh.args i hs
    show σ i = _
    rw [h1]
    cases h2 : ys[i]? with
    | none => simp [Side.value, h2] at hv
    | some y =>
      simp only [Side.value, List.getElem?_map, h2, Option.map_some, Option.some.injEq] at hv
      rw [seen_int hv]
  | result =>
    show σ k = _
    rw [hh.answer]
    simp only [Side.value, Option.some.injEq] at hv
    rw [seen_int hv]
  | const c => exact hv

def NamedEnv (n : Nat) (σ : Env) : Prop := ∀ v x, σ v = some x → Named n x

theorem NamedEnv.upd {n : Nat} {σ : Env} (h : NamedEnv n σ) {k : Nat} {y : Val} (hy : Named n y) :
    NamedEnv n (upd σ k (some y)) := by
  intro v x hx
  unfold Checked.upd at hx
  split at hx
  · cases hx; exact hy
  · exact h v x hx

theorem leave_move {n : Nat} {M : Module} {F : Foreign} {P : Prog} {g b : Nat} {σ : Env} {B : Checked.Block} {s : St}
    (hp : progAt M g = some P) (hB : P.bs[b]? = some B) (hs : Step P noCall (.run b B.insts.length σ) s)
    (hn : NamedConf n (put g [] s)) : MStep n M F (.run ⟨g, b, B.insts.length, σ⟩ []) none (put g [] s) := by
  refine ⟨.inner hp (fun _ _ h => absurd (callAt_end h hB) (Nat.lt_irrefl _)) ⟨hs, ?_⟩, hn⟩
  intro b' i σ' B' I n x y t r d he hB' hI
  cases he
  rw [hB] at hB'; cases hB'
  have := (List.getElem?_eq_some_iff.mp hI).1
  exact absurd this (Nat.lt_irrefl _)

theorem jump_to {P : Prog} {σ : Env} {t : Nat} {B : Checked.Block} (hB : P.bs[t]? = some B) (hp : B.params = []) :
    Jump P σ t [] (.run t 0 σ) := by
  refine ⟨B, [], hB, by rw [hp]; rfl, ⟨by rw [hp]; rfl, fun i p x h => by rw [hp] at h; cases h⟩, by rw [hp]; rfl⟩

theorem test_run {n : Nat} {M : Module} {F : Foreign} {P : Prog} {w k boolTy : Nat} {g fail : Nat} {ts : List Test}
    (hp : progAt M w = some P) (hb : P.bs = wrapBlocks g fail k (testClauses k ts))
    (hty : ∀ j, j < ts.length → P.fn.valTy[k + 1 + j]? = some boolTy) (hbt : ∀ b, ValOk P.M boolTy (.bool b))
    (ht : ∀ t ∈ ts, t.left.Within k ∧ t.right.Within k) {ys : List Val} {r : Val} (hr : Named n r)
    (hd : ∀ t ∈ ts, t.Decided P.fn (ys.map seen) (some (seen r))) {c₀ : Conf} : ∀ (m j : Nat) {tr : List Event} {σ : Env},
    j + m = ts.length → Holding σ k ys r → NamedEnv n σ → MReach n M F c₀ tr (.run ⟨w, j + 1, 0, σ⟩ []) →
    MReach n M F c₀ tr (.ret (some r) [])
  | 0, j, tr, σ, hj, hh, hne, hm => by
    have hlen : (testClauses k ts).length = ts.length := by simp [testClauses]
    have hB : P.bs[j + 1]? = some ⟨[], [], .ret (some (.val k))⟩ := by
      rw [hb, show j = (testClauses k ts).length by omega]; exact wrap_done
    have h := hm.step (leave_move (F := F) (s := .ret (some r)) hp hB
      (.ret hB rfl (by simp [evalRet, evalO, hh.answer])) (fun x hx => by cases hx; exact hr))
    simp only [Option.toList_none, List.append_nil] at h
    exact h
  | m + 1, j, tr, σ, hj, hh, hne, hm => by
    have hlen : (testClauses k ts).length = ts.length := by simp [testClauses]
    have hjt : j < ts.length := by omega
    have hjc : j < (testClauses k ts).length := by omega
    have hmem : ts[j] ∈ ts := List.getElem_mem hjt
    obtain ⟨a, b, ha, hb', hab⟩ := hd _ hmem
    obtain ⟨hwl, hwr⟩ := ht _ hmem
    have hc : (testClauses k ts)[j] = ts[j].clause k (k + 1 + j) := by simp [testClauses]
    have hB : P.bs[j + 1]? = some (clauseBlock (testClauses k ts).length j (ts[j].clause k (k + 1 + j))) := by
      rw [hb, ← hc]; exact wrap_clause hjc
    have hx : evalArgs P.fn σ [ts[j].left.opnd k, ts[j].right.opnd k] = some [.int a, .int b] := by
      unfold evalArgs
      simp only [List.mapM_cons, List.mapM_nil, side_eval hh hwl ha, side_eval hh hwr hb']
      rfl
    have hsem := cmp_sem (M := P.M) (fn := P.fn)
      (I := ⟨ts[j].cmp.op, [ts[j].left.opnd k, ts[j].right.opnd k], some (k + 1 + j), none⟩) (c := ts[j].cmp) (a := a) (b := b) rfl
    rw [show decide (ts[j].cmp.holds a b) = true from decide_eq_true hab] at hsem
    have hne' : NamedEnv n (upd σ (k + 1 + j) (some (.bool true))) := hne.upd (fun _ h => by cases h)
    have h1 : MStep n M F (.run ⟨w, j + 1, 0, σ⟩ []) none (.run ⟨w, j + 1, 1, upd σ (k + 1 + j) (some (.bool true))⟩ []) := by
      refine ⟨.inner (s := .run (j + 1) 1 (upd σ (k + 1 + j) (some (.bool true)))) hp
        (fun _ _ => not_call_at hB rfl hx (fun _ _ h => by rw [hsem] at h; cases h))
        ⟨.inst hB rfl hx (.val hsem rfl ⟨boolTy, hty j hjt, hbt true⟩), ?_⟩, hne'⟩
      intro b₂ i₂ σ₂ B₂ I₂ n x y t₂ r₂ d he hB₂ hI₂ hop
      cases he
      rw [hB] at hB₂; cases hB₂; cases hI₂
      cases hcmp : ts[j].cmp <;> simp [hcmp, Cmp.op] at hop
    have hnext : ∃ B', P.bs[j + 2]? = some B' ∧ B'.params = [] := by
      by_cases h : j + 1 < (testClauses k ts).length
      · exact ⟨_, by rw [hb]; exact wrap_clause h, rfl⟩
      · exact ⟨_, by rw [hb, show j + 2 = (testClauses k ts).length + 1 by omega]; exact wrap_done, rfl⟩
    obtain ⟨B', hB', hpar⟩ := hnext
    have h2 := leave_move (n := n) (F := F) (σ := upd σ (k + 1 + j) (some (.bool true)))
      (s := .run (j + 2) 0 (upd σ (k + 1 + j) (some (.bool true)))) hp hB
      (.cbrT hB rfl (by simp [condVal, Test.clause]) (jump_to hB' hpar)) hne'
    have hh' : Holding (upd σ (k + 1 + j) (some (.bool true))) k ys r :=
      ⟨hh.count, fun i hi => by rw [upd_other _ _ (by omega)]; exact hh.args i hi,
        by rw [upd_other _ _ (by omega)]; exact hh.answer⟩
    have h3 := (hm.step h1).step h2
    simp only [Option.toList_none, List.append_nil] at h3
    exact test_run hp hb hty hbt ht hr hd m (j + 1) (by omega) hh' hne' h3

theorem guarded_accepts {n : Nat} {M : Module} {w fail boolTy retTy : Nat} {fn : Checked.Fn} {ts : List Test}
    {consts : List Checked.Const} (hw : w < M.fns.length) (hn : fn.body = none) (hk : fn.known.contractFailed = false)
    (hret : fn.ret = some retTy) (hbt : M.types[boolTy]? = some boolRow)
    (ht : ∀ t ∈ ts, t.left.Within fn.params.length ∧ t.right.Within fn.params.length) {F : Foreign}
    {ys : List Val} {r : Val} {σ₀ : Env}
    (hi : Init (guardProg M w fail fn (testClauses fn.params.length ts) (List.replicate ts.length boolTy) consts) ys σ₀)
    (hy : ∀ y ∈ ys, Named n y) (hr : Named n (seen r)) (hrt : ValOk M retTy (seen r))
    (hF : F M.fns.length ys (.ret (some r)))
    (hd : ∀ t ∈ ts, t.Decided (guardFn M fail fn (testClauses fn.params.length ts) (List.replicate ts.length boolTy) consts)
      (ys.map seen) (some (seen r))) :
    MReach n (guardImport M w fail fn (testClauses fn.params.length ts) (List.replicate ts.length boolTy) consts) F
      (.run ⟨w, 0, 0, σ₀⟩ []) [⟨M.fns.length, ys, .ret (some r)⟩] (.ret (some (seen r)) []) := by
  have hp := guard_prog (M := M) (w := w) (fail := fail) (fn := fn) (cs := testClauses fn.params.length ts)
    (locals := List.replicate ts.length boolTy) (consts := consts) hw
  obtain ⟨B₀, hB₀, ⟨hlen, _⟩, _, hσ⟩ := hi
  have hB₀' : B₀ = ⟨List.range fn.params.length, [callImport M.fns.length fn.params.length], .br 1 []⟩ := by
    have : some _ = some B₀ := hB₀
    exact (Option.some.inj this).symm
  subst hB₀'
  have hcount : ys.length = fn.params.length := by simpa using hlen.symm
  have hargs : ∀ i, i < fn.params.length → σ₀ i = ys[i]? := by
    intro i hik
    rw [hσ]
    show bindAll (List.range fn.params.length) ys _ i = _
    rw [List.range_eq_range', ← hcount, bindAll_range, ite_eq_left (by omega), Nat.sub_zero]
  have hne₀ : NamedEnv n σ₀ := by
    intro v x hx
    rw [hσ] at hx
    have hx' : bindAll (List.range fn.params.length) ys (fun _ => none) v = some x := hx
    rw [List.range_eq_range', ← hcount, bindAll_range] at hx'
    split at hx'
    · exact hy x (List.mem_of_getElem? hx')
    · cases hx'
  have hg : (guardImport M w fail fn (testClauses fn.params.length ts) (List.replicate ts.length boolTy) consts).fns[M.fns.length]? =
      some fn := by
    simp [guardImport]
  have hxa : ∀ fn' : Checked.Fn, evalArgs fn' σ₀ (.func M.fns.length :: (List.range fn.params.length).map .val) = some (.fn M.fns.length :: ys) := by
    intro fn'
    have := range_eval (fn := fn') (σ := σ₀) (zs := ys) (fun i hi => hargs i (by omega))
    rw [hcount] at this
    unfold evalArgs at this ⊢
    simp only [List.mapM_cons, evalO, this]
    rfl
  have hret' : (guardFn M fail fn (testClauses fn.params.length ts) (List.replicate ts.length boolTy) consts).valTy[fn.params.length]? =
      some retTy := by
    simp [guardFn, hret]
  have hne₁ : NamedEnv n (upd σ₀ fn.params.length (some (seen r))) := hne₀.upd hr
  have h1 : MStep n (guardImport M w fail fn (testClauses fn.params.length ts) (List.replicate ts.length boolTy) consts) F
      (.run ⟨w, 0, 0, σ₀⟩ []) (some ⟨M.fns.length, ys, .ret (some r)⟩)
      (.run ⟨w, 0, 1, upd σ₀ fn.params.length (some (seen r))⟩ []) := by
    refine ⟨.foreign hp ⟨_, _, _, rfl, rfl, hxa _, ?_⟩ ?_ hF ⟨_, _, rfl, rfl, r, rfl, ⟨retTy, hret', hrt⟩, rfl⟩, hne₁⟩
    · show instSem (guardImport M w fail fn (testClauses fn.params.length ts) (List.replicate ts.length boolTy) consts) _ _ _ = _
      simp [instSem, hg, hk, callImport]
    · rw [progAt_none, hg]; exact hn
  have hnext : ∃ B', (wrapBlocks M.fns.length fail fn.params.length (testClauses fn.params.length ts))[0 + 1]? = some B' ∧
      B'.params = [] := by
    by_cases h : 0 < (testClauses fn.params.length ts).length
    · exact ⟨_, wrap_clause h, rfl⟩
    · exact ⟨_, by rw [show 0 = (testClauses fn.params.length ts).length by omega]; exact wrap_done, rfl⟩
  obtain ⟨B', hB', hpar⟩ := hnext
  have h2 := leave_move (n := n) (F := F) (σ := upd σ₀ fn.params.length (some (seen r)))
    (s := .run (0 + 1) 0 (upd σ₀ fn.params.length (some (seen r)))) hp hB₀
    (.br hB₀ rfl (jump_to hB' hpar)) hne₁
  have h3 := (MReach.init.step h1).step h2
  simp only [Option.toList_none, Option.toList_some, List.append_nil, List.nil_append] at h3
  refine test_run (boolTy := boolTy) (r := seen r) (ys := ys) hp rfl ?_ ?_ ht hr ?_ ts.length 0 (by omega) ?_ hne₁ h3
  · intro j hj
    show (guardFn M fail fn (testClauses fn.params.length ts) (List.replicate ts.length boolTy) consts).valTy[_]? = _
    simp only [guardFn, hret, Option.toList_some]
    rw [List.getElem?_append_right (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
    simp only [List.length_append, List.length_cons, List.length_nil, List.getElem?_replicate]
    rw [ite_eq_left (by omega)]
  · intro b
    show ValOk (guardImport M w fail fn (testClauses fn.params.length ts) (List.replicate ts.length boolTy) consts) boolTy _
    unfold ValOk
    have : (guardImport M w fail fn (testClauses fn.params.length ts) (List.replicate ts.length boolTy) consts).types[boolTy]? =
        some boolRow := hbt
    rw [this]
    exact ⟨b, rfl⟩
  · intro t ht'
    rw [seen_seen]; exact hd t ht'
  · exact ⟨hcount, fun i hi => by rw [upd_other _ _ (by omega)]; exact hargs i hi, upd_same _ _ _⟩

end Accepts

end Boundary

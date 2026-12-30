import A64Safe.OutAll

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Ends

open A64 A64Run A64Safe.All

def certPart (bs : List SBlk) (c : Cfg) (pre : Ask := {}) : Bool :=
  c.sk.isEmpty && c.cs.isEmpty && match raised c (All.quests bs c) with
    | some qs => passes c qs pre
    | none => false

def Spot (c : Cfg) (h : Nat) (as : List Val) (m : Mem) : Prop :=
  ∃ vs ws I, Stowed m (c.cellsAt h) vs ∧ c.ps[h]? = some ws ∧ c.invs[h]? = some I ∧ InvOk ws I (as ++ vs) m

theorem Spot.some {c : Cfg} {h : Nat} {as : List Val} {m : Mem} (hs : Spot c h as m) : ∃ k, All.Spot c (k + 1) h as m := by
  obtain ⟨vs, ws, I, h1, h2, h3, h4⟩ := hs
  exact ⟨enc (rk (envOf (as ++ vs)) I.rank), vs, ws, I, h1, h2, h3, h4, Nat.lt_succ_self _⟩

open Classical in
theorem spot_next {rw : Width} {bs : List SBlk} {c : Cfg} {qs' : List Q} (h1 : c.sk = []) (h3 : c.cs.isEmpty = true)
    (h4 : raised c (All.quests bs c) = some qs') {pre : Ask} (h5 : passes c qs' pre = true) {h : Nat} {as : List Val} {m : Mem} (hs : Spot c h as m)
    {σ : Nat → BitVec 64} {X : Except Break (Exit rw)} {A : Prop}
    (sim : ∀ F, (A ∧ Meant F X ((qBlk (sblkAt bs h) as.length).run (rw := rw) c.sk.contains (src σ) F as.length (envOf as) m)) ∨
      Trap ((qBlk (sblkAt bs h) as.length).run (rw := rw) c.sk.contains (src σ) F as.length (envOf as) m)) :
    A ∧ ((∃ r, X = .ok (.ret r)) ∨ ∃ h' as' m', X = .ok (.jump h' as' m') ∧ Spot c h' as' m') := by
  obtain ⟨vs, ws, I, hv, hp, hI, hin⟩ := hs
  have hh : h < c.ps.length := by
    rcases Nat.lt_or_ge h c.ps.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hp; cases hp
  have hbase : as.length = c.base h := by
    have e1 : (as ++ vs).length = ws.length := by rw [← hin.1, List.length_map]
    have e2 := hv.length
    unfold Cfg.base
    rw [List.length_append] at e1
    rw [List.getD_eq_getElem?_getD, hp, Option.getD_some]
    omega
  have hq := body_at (bs := bs) hh
  rw [← hbase] at hq
  rw [← hq] at sim
  rcases head_ok (rw := rw) (src_ok h3 σ) h5 hp hI hin with ⟨x, hx, hr⟩ | ⟨h', a, m', ⟨ws', I', h6, h7, h8, _⟩, hr⟩
  · rcases hx with ⟨r, rfl⟩ | ⟨y, pc, _, hy, hn⟩
    · have run1 := raised_blk (rw := rw) h4 (F := fun _ _ _ => .error .fuel) (F' := fun _ _ _ => .error .fuel) (fun _ _ _ _ _ => rfl) hbase hv (hr _) (.inr (.inl ⟨r, rfl⟩))
      rcases sim fun _ _ _ => .error .fuel with ⟨ha, hm⟩ | ⟨y, pc, ht⟩
      · refine ⟨ha, ?_⟩
        rw [run1] at hm
        cases X with
        | error e => exact hm.elim
        | ok e => cases e with
          | ret r' => exact .inl ⟨r', rfl⟩
          | jump h' as' m' => exact absurd hm (fun h => by cases h)
      · rw [run1] at ht; cases ht
    · rw [h1] at hy; cases hy
  · have eqF (u : BitVec rw.bits) : ∀ h as vs m, Stowed m (c.cellsAt h) vs →
        (if ∃ vs, Stowed m (c.cellsAt h) vs ∧ h = h' ∧ as ++ vs = a ∧ m = m' then .ok u else .error .fuel : Out rw) =
          if h = h' ∧ as ++ vs = a ∧ m = m' then .ok u else .error .fuel := by
      intro h as vs m hs
      by_cases hc : h = h' ∧ as ++ vs = a ∧ m = m'
      · rw [ite_eq_left hc, ite_eq_left ⟨vs, hs, hc⟩]
      · rw [ite_eq_right hc, ite_eq_right]
        rintro ⟨vs2, hs2, hc2⟩
        rw [← Stowed.same hs hs2] at hc2
        exact hc hc2
    have run1 (u : BitVec rw.bits) := raised_blk (rw := rw) h4 (F := fun h as m => if ∃ vs, Stowed m (c.cellsAt h) vs ∧ h = h' ∧ as ++ vs = a ∧ m = m' then .ok u else .error .fuel)
      (F' := fun h as m => if h = h' ∧ as = a ∧ m = m' then .ok u else .error .fuel) (eqF u) hbase hv (x := .ok u) ((hr _).trans (ite_eq_left ⟨rfl, rfl, rfl⟩)) (.inr (.inl ⟨u, rfl⟩))
    have meant (u : BitVec rw.bits) : A ∧ Meant (fun h as m => if ∃ vs, Stowed m (c.cellsAt h) vs ∧ h = h' ∧ as ++ vs = a ∧ m = m' then .ok u else .error .fuel) X (.ok u) := by
      rcases sim fun h as m => if ∃ vs, Stowed m (c.cellsAt h) vs ∧ h = h' ∧ as ++ vs = a ∧ m = m' then .ok u else .error .fuel with ⟨ha, hm⟩ | ⟨y, pc, ht⟩
      · rw [run1 u] at hm; exact ⟨ha, hm⟩
      · rw [run1 u] at ht; cases ht
    refine ⟨(meant 0#rw.bits).1, ?_⟩
    cases X with
    | error e => exact (meant 0#rw.bits).2.elim
    | ok e => cases e with
      | ret r' =>
        have e1 : (0#rw.bits) = r' := ok_inj (meant 0#rw.bits).2
        have e2 : (1#rw.bits) = r' := ok_inj (meant 1#rw.bits).2
        exact (ones_apart rw (e1.trans e2.symm)).elim
      | jump h2 as2 m2 =>
        refine .inr ⟨h2, as2, m2, rfl, ?_⟩
        have e1 : (Except.ok 0#rw.bits : Out rw) = if ∃ vs, Stowed m2 (c.cellsAt h2) vs ∧ h2 = h' ∧ as2 ++ vs = a ∧ m2 = m' then .ok 0#rw.bits else .error .fuel := (meant 0#rw.bits).2
        split at e1
        · rename_i hc
          obtain ⟨vs2, hs2, rfl, rfl, rfl⟩ := hc
          exact ⟨vs2, ws', I', hs2, h6, h7, h8⟩
        · cases e1

theorem runs_on {rw : Width} {bs : List SBlk} {c : Cfg} {pre : Ask} (hc : certPart bs c pre = true) (k : Nat) :
    ∀ (h : Nat) (as : List Val) (m M : Mem) (ans : List Answer) (hp : HeapB), Spot c h as m →
      (∀ pc, outer rw noCalls (bs.map SBlk.strip) k h as m M ans hp ≠ .error (.outside pc)) → outer rw noCalls (bs.map SBlk.strip) k h as m M ans hp ≠ .error .asked →
      outer rw noCalls (bs.map SBlk.strip) k h as m M ans hp ≠ .error .fuel →
      (∃ y, outerS rw noCalls bs k h as m M ans hp = .ok y) ∨ ∃ pc, outerS rw noCalls bs k h as m M ans hp = .error (.gone pc) := by
  simp only [certPart, Bool.and_eq_true] at hc
  obtain ⟨⟨h1, h3⟩, h4⟩ := hc
  have h1 : c.sk = [] := List.isEmpty_iff.1 h1
  split at h4
  · rename_i qs' hq
    induction k with
    | zero => exact fun h as m M ans hp _ _ _ hn => absurd rfl hn
    | succ k ih =>
      intro h as m M ans hp hs ho ha hn
      unfold outer at ho ha hn
      unfold outerS
      rw [strip_at] at ho ha hn
      cases hr : runs (sblkAt bs h).strip.moves ⟨as.length, envOf as, M, ans, m, hp⟩ with
      | error e =>
        rw [hr] at ho ha
        obtain ⟨σ, h5⟩ := moves_stop (rw := rw) h1 (qFree (sblkAt bs h).body) e _ _ (blank_env as) hr
        obtain ⟨_, hs⟩ := hs.some
        obtain ⟨F, h6⟩ := spot_calm (rw := rw) h1 h3 hq h4 hs σ
        rcases h5 σ (fun _ _ => rfl) F with ⟨hi, h7⟩ | h7
        · cases e with
          | fuel => exact absurd rfl (runs_err _ hr)
          | asked => exact absurd rfl ha
          | outside pc => exact absurd rfl (ho pc)
          | inner => exact absurd rfl hi
          | gone pc =>
            rw [h7]
            exact .inr ⟨pc, rfl⟩
        · exact absurd h7 h6
      | ok q =>
        rw [hr] at ho ha hn
        dsimp only at ho ha hn
        obtain ⟨σ, sim⟩ := blk_sim (rw := rw) h1 (m := m) hr fun pc he => by
          rw [he] at ho
          exact ho pc rfl
        obtain ⟨h5, h7⟩ := spot_next h1 h3 hq h4 hs sim
        rw [h5]
        dsimp only
        rcases h7 with ⟨r, h8⟩ | ⟨h', as', m', h8, h9⟩
        · rw [h8]
          exact .inl ⟨_, rfl⟩
        · have h10 : (sblkAt bs h).strip.body.go (rw := rw) (noCalls.on q.M) q.n q.ρ q.z = .ok (.jump h' as' m') := go_strip _ h8
          rw [h10] at ho ha hn
          rw [h8]
          exact ih h' as' m' q.M q.ans q.hp h9 ho ha hn
  · cases h4

def certOf (o : OFn) (bs : List SBlk) (a : Asm) (c : Cfg) (pre : Ask) : Bool :=
  marksOk o bs && (certPart (bs.map (fenced a)) c pre && decide (c.cellsAt 0 = []))

def Ended (o : OFn) (bs : List Blk) (as : List Val) (M : Mem) : Prop :=
  ∃ k, ∀ ans, outer o.u.sig.ret noCalls bs k 0 as noMem M ans ≠ .error .fuel

section

variable {o : OFn} {bs : List SBlk} {bs' : List Blk} {a : Asm} {c : Cfg} {pre : Ask} {s : State} {as : List Val} {gs : List (BitVec 64)} {M : Mem} {P : List Answer → Prop}

theorem settles_or (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some (as.map Val.wd)) (hi : meets as pre = true)
    (hf : ∀ k, ∃ ans, P ans ∧ Fines o bs' s as M k ans) (he : Ended o bs' as M) : ∃ ans, P ans ∧ SafeOr o bs s as M ans ∧ KeptOr o bs a as M ans := by
  subst hb
  rw [certOf, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hm, hc, h0⟩ := hc
  have hp := hc
  simp only [certPart, Bool.and_eq_true] at hp
  obtain ⟨_, hp⟩ := hp
  split at hp
  · obtain ⟨ws, I, h1, h2, h3⟩ := first_ok hp (as := as) hw.symm hi
    obtain ⟨k, he⟩ := he
    obtain ⟨ans, ha, h4, h5, _, h7, hl⟩ := hf k
    have h6 := he ans
    have hs : Spot c 0 as noMem := ⟨[], ws, I, by rw [h0]; trivial, h1, h2, by rw [List.append_nil]; exact h3⟩
    rw [← fenced_strip a] at h4 h5 h6
    rcases runs_on hc _ _ _ _ _ _ _ hs h4 h5 h6 with ⟨⟨r, M'⟩, h8⟩ | ⟨pc, h8⟩
    · have h9 := fenced_run a _ h8
      obtain ⟨j, t, h10, h11, h12⟩ := h7 r M' (outerS_strip _ h9)
      exact ⟨ans, ha, ⟨hm, _, .inl ⟨r, M', h9, j, t, h10, h11, h12⟩⟩, _, .inl ⟨_, h8⟩⟩
    · exact ⟨ans, ha, ⟨hm, _, .inr ⟨pc, fenced_gone a _ h8, hl pc (outerS_strip_gone _ (fenced_gone a _ h8))⟩⟩, _, .inr ⟨pc, h8⟩⟩
  · cases hp

theorem settles (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some (as.map Val.wd)) (hi : meets as pre = true)
    (hg : backs bs = true) (hf : ∀ k, ∃ ans, P ans ∧ Fines o bs' s as M k ans) (he : Ended o bs' as M) : ∃ ans, P ans ∧ Safe o bs s as M ans ∧ Kept o bs a as M ans := by
  obtain ⟨ans, h1, h2, k, ⟨x, h3⟩ | ⟨pc, h3⟩⟩ := settles_or hc hb hw hi hf he
  · exact ⟨ans, h1, h2.back hg, k, x, h3⟩
  · exact absurd h3 (outerS_back (fenced_backs a hg) k)

theorem whole_ask_or (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some (as.map Val.wd)) (hi : meets as pre = true)
    (hf : ∀ k, ∃ ans, P ans ∧ Fine o bs' s as M k ans) (he : Ended o bs' as M) : ∃ ans, P ans ∧ SafeOr o bs s as M ans ∧ KeptOr o bs a as M ans :=
  settles_or hc hb hw hi hf he

theorem whole_plain_or (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some (as.map Val.wd)) (hi : meets as pre = true)
    (hf : ∀ k, Fine o bs' s as M k []) (he : Ended o bs' as M) : SafeOr o bs s as M [] ∧ KeptOr o bs a as M [] := by
  obtain ⟨_, rfl, h⟩ := settles_or (P := fun ans => ans = []) hc hb hw hi (fun k => ⟨[], rfl, hf k⟩) he
  exact h

theorem whole_ask_or_g (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some ((as ++ gs.map Val.x).map Val.wd))
    (hi : meets (as ++ gs.map Val.x) pre = true) (hf : ∀ k, ∃ ans, P ans ∧ FineG o bs' s as gs M k ans) (he : Ended o bs' (as ++ gs.map Val.x) M) :
    ∃ ans, P ans ∧ SafeOr o bs s (as ++ gs.map Val.x) M ans ∧ KeptOr o bs a (as ++ gs.map Val.x) M ans :=
  settles_or hc hb hw hi hf he

theorem whole_plain_or_g (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some ((as ++ gs.map Val.x).map Val.wd))
    (hi : meets (as ++ gs.map Val.x) pre = true) (hf : ∀ k, FineG o bs' s as gs M k []) (he : Ended o bs' (as ++ gs.map Val.x) M) :
    SafeOr o bs s (as ++ gs.map Val.x) M [] ∧ KeptOr o bs a (as ++ gs.map Val.x) M [] := by
  obtain ⟨_, rfl, h⟩ := settles_or (P := fun ans => ans = []) hc hb hw hi (fun k => ⟨[], rfl, hf k⟩) he
  exact h

theorem whole_ask (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some (as.map Val.wd)) (hi : meets as pre = true)
    (hf : ∀ k, ∃ ans, P ans ∧ Fine o bs' s as M k ans) (he : Ended o bs' as M) (hg : backs bs = true := by kernel_rfl) : ∃ ans, P ans ∧ Safe o bs s as M ans ∧ Kept o bs a as M ans :=
  settles hc hb hw hi hg hf he

theorem whole_plain (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some (as.map Val.wd)) (hi : meets as pre = true)
    (hf : ∀ k, Fine o bs' s as M k []) (he : Ended o bs' as M) (hg : backs bs = true := by kernel_rfl) : Safe o bs s as M [] ∧ Kept o bs a as M [] := by
  obtain ⟨_, rfl, h⟩ := settles (P := fun ans => ans = []) hc hb hw hi hg (fun k => ⟨[], rfl, hf k⟩) he
  exact h

theorem whole_ask_g (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some ((as ++ gs.map Val.x).map Val.wd))
    (hi : meets (as ++ gs.map Val.x) pre = true) (hf : ∀ k, ∃ ans, P ans ∧ FineG o bs' s as gs M k ans) (he : Ended o bs' (as ++ gs.map Val.x) M) (hg : backs bs = true := by kernel_rfl) :
    ∃ ans, P ans ∧ Safe o bs s (as ++ gs.map Val.x) M ans ∧ Kept o bs a (as ++ gs.map Val.x) M ans :=
  settles hc hb hw hi hg hf he

theorem whole_plain_g (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some ((as ++ gs.map Val.x).map Val.wd))
    (hi : meets (as ++ gs.map Val.x) pre = true) (hf : ∀ k, FineG o bs' s as gs M k []) (he : Ended o bs' (as ++ gs.map Val.x) M) (hg : backs bs = true := by kernel_rfl) :
    Safe o bs s (as ++ gs.map Val.x) M [] ∧ Kept o bs a (as ++ gs.map Val.x) M [] := by
  obtain ⟨_, rfl, h⟩ := settles (P := fun ans => ans = []) hc hb hw hi hg (fun k => ⟨[], rfl, hf k⟩) he
  exact h

end

end A64Safe.Ends

#print axioms A64Safe.Ends.settles_or
#print axioms A64Safe.Ends.whole_plain_g
#print axioms A64Safe.Ends.whole_ask_g

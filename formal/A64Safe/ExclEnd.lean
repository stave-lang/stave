import A64Safe.OutAll
import A64Safe.KnowEnd
import A64Safe.LiveVc

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Excl

open A64 A64Run A64Safe.All

def cuts : List Nat → Q → Q
  | [], q => q
  | i :: t, q => .ite (.cmp .ne .w (.var .x i) (.lit 0)) (.ret (.lit 0)) (cuts t q)

def cutS (n : Nat) (b : SBlk) : SBlk := ⟨b.moves, cuts (triedM (bare b.moves) n) b.body⟩

def cutAll (c : Cfg) (bs : List SBlk) : List SBlk := bs.zipIdx.map fun p => cutS (c.base p.2) p.1

theorem cut_at (c : Cfg) (bs : List SBlk) (h : Nat) : sblkAt (cutAll c bs) h = cutS (c.base h) (sblkAt bs h) := by
  unfold cutAll sblkAt
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx, Nat.zero_add]
  cases bs[h]? <;> rfl

theorem cond_no {ρ : Env} {i : Nat} (h : ρ i = .x 0#64) : (Cnd.cmp .ne .w (.var .x i) (.lit 0)).ev ρ = false := by
  show (of64 .w (ρ i).at64 != BitVec.ofNat 32 0) = false
  rw [h]
  rfl

theorem cuts_go {rw : Width} {C : Calls} {ρ : Env} {n : Nat} {m : Mem} {q : Q} : ∀ {is : List Nat}, (∀ i, i ∈ is → ρ i = .x 0#64) →
    (cuts is q).go (rw := rw) C n ρ m = q.go C n ρ m
  | [], _ => rfl
  | i :: t, h => by
    show (if (Cnd.cmp .ne .w (.var .x i) (.lit 0)).ev ρ then _ else (cuts t q).go (rw := rw) C n ρ m) = _
    rw [cond_no (h i List.mem_cons_self), ite_eq_right Bool.false_ne_true]
    exact cuts_go fun j hj => h j (List.mem_cons_of_mem _ hj)

theorem cuts_strip {rw : Width} {C : Calls} {ρ : Env} {n : Nat} {m : Mem} {q : Q} : ∀ {is : List Nat}, (∀ i, i ∈ is → ρ i = .x 0#64) →
    (cuts is q).strip.go (rw := rw) C n ρ m = q.strip.go C n ρ m
  | [], _ => rfl
  | i :: t, h => by
    show (if (Cnd.cmp .ne .w (.var .x i) (.lit 0)).ev ρ then _ else (cuts t q).strip.go (rw := rw) C n ρ m) = _
    rw [cond_no (h i List.mem_cons_self), ite_eq_right Bool.false_ne_true]
    exact cuts_strip fun j hj => h j (List.mem_cons_of_mem _ hj)

def top (c : Cfg) : Nat := (c.invs.map fun I => (2 ^ 64) ^ I.rank.length).foldr max 0

theorem le_top : ∀ {l : List Nat} {a : Nat}, a ∈ l → a ≤ l.foldr max 0
  | b :: t, a, h => by
    show a ≤ max b (t.foldr max 0)
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_top h) (Nat.le_max_right _ _)

theorem spot_top {c : Cfg} {h : Nat} {as : List Val} {m : Mem} {vs : List Val} {ws : List Width} {I : Inv} (h1 : Stowed m (c.cellsAt h) vs) (h2 : c.ps[h]? = some ws)
    (h3 : c.invs[h]? = some I) (h4 : InvOk ws I (as ++ vs) m) : Spot c (top c) h as m := by
  refine ⟨vs, ws, I, h1, h2, h3, h4, Nat.lt_of_lt_of_le (enc_lt (rk_lt _ _)) ?_⟩
  rw [show (rk (envOf (as ++ vs)) I.rank).length = I.rank.length from List.length_map _]
  exact le_top (List.mem_map.2 ⟨I, List.mem_of_getElem? h3, rfl⟩)

theorem spot_base {c : Cfg} {k h : Nat} {as : List Val} {m : Mem} (hs : Spot c k h as m) : as.length = c.base h := by
  obtain ⟨vs, ws, I, hv, hp, hI, hin, hk⟩ := hs
  have e1 : (as ++ vs).length = ws.length := by rw [← hin.1, List.length_map]
  have e2 := hv.length
  unfold Cfg.base
  rw [List.length_append] at e1
  rw [List.getD_eq_getElem?_getD, hp, Option.getD_some]
  omega

open Classical in
theorem spot_any {rw : Width} {bs : List SBlk} {c : Cfg} {qs' : List Q} (h1 : c.sk = []) (h3 : c.cs.isEmpty = true)
    (h4 : raised c (All.quests bs c) = some qs') {pre : Ask} (h5 : passes c qs' pre = true) {k h : Nat} {as : List Val} {m : Mem} (hs : Spot c k h as m)
    {σ : Nat → BitVec 64} {X : Except Break (Exit rw)} {A : Prop}
    (sim : ∀ F, (A ∧ Meant F X ((qBlk (sblkAt bs h) as.length).run (rw := rw) c.sk.contains (src σ) F as.length (envOf as) m)) ∨
      Trap ((qBlk (sblkAt bs h) as.length).run (rw := rw) c.sk.contains (src σ) F as.length (envOf as) m)) :
    A ∧ ((∃ r, X = .ok (.ret r)) ∨ ∃ h' as' m', X = .ok (.jump h' as' m') ∧ Spot c (top c) h' as' m') := by
  have hbase := spot_base hs
  obtain ⟨vs, ws, I, hv, hp, hI, hin, hk⟩ := hs
  have hh : h < c.ps.length := by
    rcases Nat.lt_or_ge h c.ps.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at hp; cases hp
  have hq := body_at (bs := bs) hh
  rw [← hbase] at hq
  rw [← hq] at sim
  rcases head_ok (rw := rw) (src_ok h3 σ) h5 hp hI hin with ⟨x, hx, hr⟩ | ⟨h', a, m', ⟨ws', I', h6, h7, h8, h9⟩, hr⟩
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
          exact spot_top hs2 h6 h7 h8
        · cases e1

def lax (c : Cfg) : Cfg := { c with term := false }

def certLuck (bs : List SBlk) (c : Cfg) (pre : Ask := {}) : Bool :=
  certAll (cutAll c bs) c pre && match raised (lax c) (All.quests bs (lax c)) with
    | some qs => passes (lax c) qs pre
    | none => false

theorem luck_on {rw : Width} {bs : List SBlk} {c : Cfg} {pre : Ask} (hc : certLuck bs c pre = true) (k : Nat) :
    ∀ (n j h : Nat) (as : List Val) (m M : Mem) (ans : List Answer) (hp : HeapB), Spot c j h as m → n * (top c + 1) + j ≤ k →
      Late rw noCalls (bs.map SBlk.strip) k n h as m M hp ans →
      (∀ pc, outer rw noCalls (bs.map SBlk.strip) k h as m M ans hp ≠ .error (.outside pc)) → outer rw noCalls (bs.map SBlk.strip) k h as m M ans hp ≠ .error .asked →
      (∃ y, outerS rw noCalls bs k h as m M ans hp = .ok y) ∨ ∃ pc, outerS rw noCalls bs k h as m M ans hp = .error (.gone pc) := by
  simp only [certLuck, certAll, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, hcut⟩, hany⟩ := hc
  have h1 : c.sk = [] := List.isEmpty_iff.1 h1
  split at hcut
  · rename_i qs2 hq2
    split at hany
    · rename_i qs' hq
      induction k with
      | zero =>
        rintro n j h as m M ans hp ⟨_, _, _, _, _, _, _, hk⟩ hle
        omega
      | succ k ih =>
        intro n j h as m M ans hp hs hle hl ho ha
        have hbase := spot_base hs
        obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := by
          obtain ⟨_, _, _, _, _, _, _, hk⟩ := hs
          exact ⟨j - 1, by omega⟩
        unfold outer at ho ha
        unfold outerS
        unfold Late at hl
        rw [strip_at] at ho ha hl
        cases hr : runs (sblkAt bs h).strip.moves ⟨as.length, envOf as, M, ans, m, hp⟩ with
        | error e =>
          rw [hr] at ho ha
          obtain ⟨σ, h5⟩ := moves_stop (rw := rw) h1 (qFree (sblkAt bs h).body) e _ _ (blank_env as) hr
          obtain ⟨F, h6⟩ := spot_calm (rw := rw) (c := lax c) h1 h3 hq hany hs σ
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
          rw [hr] at ho ha
          dsimp only at ho ha
          obtain ⟨hz, hl⟩ := hl q hr
          cases n with
          | zero =>
            have hz : ∀ i, i ∈ triedM (bare (sblkAt bs h).moves) (c.base h) → q.ρ i = .x 0#64 := by
              rw [← hbase]
              exact hz rfl
            obtain ⟨σ, sim⟩ := blk_sim (rw := rw) h1 (m := m) (b := cutS (c.base h) (sblkAt bs h)) hr fun pc he => by
              have he : (cuts _ (sblkAt bs h).body).strip.go (rw := rw) (noCalls.on q.M) q.n q.ρ q.z = .error (.outside pc) := he
              rw [cuts_strip hz] at he
              have he : (sblkAt bs h).strip.body.go (rw := rw) (noCalls.on q.M) q.n q.ρ q.z = .error (.outside pc) := he
              rw [he] at ho
              exact ho pc rfl
            rw [← cut_at] at sim
            obtain ⟨h5, h7⟩ := spot_next h1 h2 h3 hq2 hcut hs sim
            rw [cut_at] at h5 h7
            have h5 : beats (sblkAt bs h).moves ⟨as.length, envOf as, M, ans, m, hp⟩ = .ok q := h5
            have hgo : (cutS (c.base h) (sblkAt bs h)).body.go (rw := rw) (noCalls.on q.M) q.n q.ρ q.z = (sblkAt bs h).body.go (noCalls.on q.M) q.n q.ρ q.z := cuts_go hz
            rw [hgo] at h7
            rw [h5]
            dsimp only
            rcases h7 with ⟨r, h8⟩ | ⟨h', as', m', h8, h9⟩
            · rw [h8]
              exact .inl ⟨_, rfl⟩
            · have h10 : (sblkAt bs h).strip.body.go (rw := rw) (noCalls.on q.M) q.n q.ρ q.z = .ok (.jump h' as' m') := go_strip _ h8
              rw [h10] at ho ha
              rw [h8]
              exact ih 0 j h' as' m' q.M q.ans q.hp h9 (by omega) (hl h' as' m' h10) ho ha
          | succ n =>
            obtain ⟨σ, sim⟩ := blk_sim (rw := rw) h1 (m := m) hr fun pc he => by
              rw [he] at ho
              exact ho pc rfl
            obtain ⟨h5, h7⟩ := spot_any (c := lax c) h1 h3 hq hany hs sim
            rw [h5]
            dsimp only
            rcases h7 with ⟨r, h8⟩ | ⟨h', as', m', h8, h9⟩
            · rw [h8]
              exact .inl ⟨_, rfl⟩
            · have h10 : (sblkAt bs h).strip.body.go (rw := rw) (noCalls.on q.M) q.n q.ρ q.z = .ok (.jump h' as' m') := go_strip _ h8
              rw [h10] at ho ha
              rw [h8]
              have h11 := hl h' as' m' h10
              rw [Nat.add_sub_cancel] at h11
              have h12 : n * (top c + 1) + top c ≤ k := by
                rw [Nat.succ_mul] at hle
                omega
              exact ih n (top c) h' as' m' q.M q.ans q.hp h9 h12 h11 ho ha
    · cases hany
  · cases hcut

def certOf (o : OFn) (bs : List SBlk) (a : Asm) (c : Cfg) (pre : Ask) : Bool :=
  marksOk o bs && (certLuck (bs.map (fenced a)) c pre && decide (c.cellsAt 0 = []))

theorem settles_or {o : OFn} {bs : List SBlk} {bs' : List Blk} {a : Asm} {c : Cfg} {pre : Ask} {s : State} {as : List Val} {M : Mem} {P : List Answer → Prop}
    (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some (as.map Val.wd)) (hi : meets as pre = true) (hx : ExclEnds s)
    (hf : ∀ n, LastBy n s → ∀ k, ∃ ans, (P ans ∧ Late o.u.sig.ret noCalls bs' k n 0 as noMem M [] ans) ∧ Fines o bs' s as M k ans) :
    ∃ ans, P ans ∧ SafeOr o bs s as M ans ∧ KeptOr o bs a as M ans := by
  subst hb
  obtain ⟨n, hn⟩ := hx
  rw [certOf, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hm, hc, h0⟩ := hc
  have hp := hc
  simp only [certLuck, certAll, Bool.and_eq_true] at hp
  obtain ⟨⟨_, hp⟩, _⟩ := hp
  split at hp
  · obtain ⟨ws, I, h1, h2, h3⟩ := first_ok hp (as := as) hw.symm hi
    obtain ⟨ans, ⟨ha, hl⟩, h4, h5, _, h7, h6⟩ := hf n hn (n * (top c + 1) + (enc (rk (envOf as) I.rank) + 1))
    have hs : Spot c (enc (rk (envOf as) I.rank) + 1) 0 as noMem :=
      ⟨[], ws, I, by rw [h0]; trivial, h1, h2, by rw [List.append_nil]; exact h3, by rw [List.append_nil]; exact Nat.lt_succ_self _⟩
    rw [← fenced_strip a] at h4 h5 hl
    rcases luck_on hc _ n _ _ _ _ _ _ _ hs (Nat.le_refl _) hl h4 h5 with ⟨⟨r, M'⟩, h8⟩ | ⟨pc, h8⟩
    · have h9 := fenced_run a _ h8
      obtain ⟨j, t, h10, h11, h12⟩ := h7 r M' (outerS_strip _ h9)
      exact ⟨ans, ha, ⟨hm, _, .inl ⟨r, M', h9, j, t, h10, h11, h12⟩⟩, _, .inl ⟨_, h8⟩⟩
    · exact ⟨ans, ha, ⟨hm, _, .inr ⟨pc, fenced_gone a _ h8, h6 pc (outerS_strip_gone _ (fenced_gone a _ h8))⟩⟩, _, .inr ⟨pc, h8⟩⟩
  · cases hp

theorem settles {o : OFn} {bs : List SBlk} {bs' : List Blk} {a : Asm} {c : Cfg} {pre : Ask} {s : State} {as : List Val} {M : Mem} {P : List Answer → Prop}
    (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some (as.map Val.wd)) (hi : meets as pre = true) (hx : ExclEnds s)
    (hf : ∀ n, LastBy n s → ∀ k, ∃ ans, (P ans ∧ Late o.u.sig.ret noCalls bs' k n 0 as noMem M [] ans) ∧ Fines o bs' s as M k ans)
    (hg : backs bs = true := by kernel_rfl) : ∃ ans, P ans ∧ Safe o bs s as M ans ∧ All.Kept o bs a as M ans := by
  obtain ⟨ans, h1, h2, k, ⟨x, h3⟩ | ⟨pc, h3⟩⟩ := settles_or hc hb hw hi hx hf
  · exact ⟨ans, h1, h2.back hg, k, x, h3⟩
  · exact absurd h3 (outerS_back (fenced_backs a hg) k)

section

variable {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {C : Calls} {s : State} {as : List Val} {M : Mem} {n : Nat}

theorem calls_late_g {gs : List (BitVec 64)}
    (hc : o.checkG bs = true) (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data ∧ GMapOk o gs data)
    (hcal : CalleesOk img callee o.u C) (hf : FloatOk C) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hl : Lends img o.u.sig.depth s M)
    (hs : Strange img base callee o M s) (hn : LastBy n s) (k : Nat) :
    ∃ ans : List Answer, (Heard o.u base s ans ∧ Late o.u.sig.ret C bs k n 0 (as ++ gs.map Val.x) noMem M [] ans) ∧
      outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans ≠ .error .asked ∧
      (outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans = .error .fuel → (runN k s).isSome = true) ∧
      (∀ r M', outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans = .ok (r, M') →
        ∃ j t, runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost (Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep o.loose M M' s t) ∧
      ∀ pc, outer o.u.sig.ret C bs k 0 (as ++ gs.map Val.x) noMem M ans = .error (.gone pc) → Leaves o.u s.pc s pc := by
  obtain ⟨ans, _, h2, hl, h3, h4, h5, h9⟩ := calls_late_t (checkG_split hc).1 hpl hcal hf hp hw ha hl hs (.none_ (checkG_split hc).2 _ _ _) k
  refine ⟨ans, ⟨h2, hl n hn⟩, h3, h4, fun r M' hr => ?_, h9⟩
  obtain ⟨j, t, h6, h7, h8, _⟩ := h5 r M' hr
  exact ⟨j, t, h6, h7, h8⟩

theorem calls_late
    (hc : o.check bs = true) (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data)
    (hcal : CalleesOk img callee o.u C) (hf : FloatOk C) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hl : Lends img o.u.sig.depth s M)
    (hs : Strange img base callee o M s) (hn : LastBy n s) (k : Nat) :
    ∃ ans : List Answer, (Heard o.u base s ans ∧ Late o.u.sig.ret C bs k n 0 as noMem M [] ans) ∧
      outer o.u.sig.ret C bs k 0 as noMem M ans ≠ .error .asked ∧
      (outer o.u.sig.ret C bs k 0 as noMem M ans = .error .fuel → (runN k s).isSome = true) ∧
      (∀ r M', outer o.u.sig.ret C bs k 0 as noMem M ans = .ok (r, M') →
        ∃ j t, runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost (Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep o.loose M M' s t) ∧
      ∀ pc, outer o.u.sig.ret C bs k 0 as noMem M ans = .error (.gone pc) → Leaves o.u s.pc s pc := by
  obtain ⟨hgl, hgm, hcG⟩ := ocheck_ok hc
  obtain ⟨data, hpld, hvald⟩ := hpl
  have hgs : GMapOk o [] data := ⟨by simp [hgl], fun _ _ _ hm => by rw [hgm] at hm; cases hm⟩
  have h := calls_late_g (gs := []) hcG ⟨data, hpld, hvald, hgs⟩ hcal hf hp hw ha hl hs hn k
  rw [List.map_nil, List.append_nil] at h
  exact h

variable {B : Bufs} {F : Fields} {Z : Zeros}

theorem fine_ask {I : Nat → List Val → Prop} (hc : o.check bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as) (h0 : I 0 as) (hB : Covers B M) (hs : Strange img base callee o M s) (hl : LastBy n s) (k : Nat) :
    ∃ ans, (Heard o.u base s ans ∧ Late o.u.sig.ret noCalls bs k n 0 as noMem M [] ans) ∧ Fine o bs s as M k ans := by
  obtain ⟨ans, ha, h⟩ := calls_late hc hpl (none_ok hn) noCalls_float hp hw ha hM hs hl k
  exact ⟨ans, ha, stays_in hb k h0 hB, h⟩

theorem fine_deal {I : Nat → List Val → Prop} (hc : o.check bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as F Z) (h0 : I 0 as) (hB : Covers B M) (hF : FieldsHold F M) (hZ : ZerosHold Z M) (hs : Strange img base callee o M s) (hl : LastBy n s) (k : Nat) :
    ∃ ans, (Heard o.u base s ans ∧ Late o.u.sig.ret noCalls bs k n 0 as noMem M [] ans) ∧ Fine o bs s as M k ans := by
  obtain ⟨ans, ha, h⟩ := calls_late hc hpl (none_ok hn) noCalls_float hp hw ha hM hs hl k
  exact ⟨ans, ha, stays_in_all hb k h0 hB hF hZ, h⟩

theorem fine_live {T : Fix} {S : List (Nat × Nat)} {I : Live → Nat → List Val → Prop} (z : Nat) (hc : o.check bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ γ h as, LiveOk B γ → I γ h as → BlkL B Z T S I (blockAt bs h) γ as) (h0 : I (List.replicate z (0#64, 0#64)) 0 as) (hB : Covers B M) (hZ : ZerosHold Z M)
    (hT : Tables T M) (hR : A64Safe.Kept T s) (hs : Strange img base callee o M s) (hl : LastBy n s) (k : Nat) :
    ∃ ans, (Heard o.u base s ans ∧ Late o.u.sig.ret noCalls bs k n 0 as noMem M [] ans) ∧ Fine o bs s as M k ans := by
  obtain ⟨ans, ha, h⟩ := calls_late hc hpl (none_ok hn) noCalls_float hp hw ha hM hs hl k
  exact ⟨ans, ha, stays_in_live hT hb k h0 hB hZ (fun _ _ _ _ => rfl) (still_of hT hM.mapped hR ha.1) heap_nil live_nil good_nil, h⟩

theorem fine_ask_g {I : Nat → List Val → Prop} {gs : List (BitVec 64)} (hc : o.checkG bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as) (h0 : I 0 (as ++ gs.map Val.x)) (hB : Covers B M) (hs : Strange img base callee o M s) (hl : LastBy n s) (k : Nat) :
    ∃ ans, (Heard o.u base s ans ∧ Late o.u.sig.ret noCalls bs k n 0 (as ++ gs.map Val.x) noMem M [] ans) ∧ FineG o bs s as gs M k ans := by
  obtain ⟨ans, ha, h⟩ := calls_late_g hc hpl (none_ok hn) noCalls_float hp hw ha hM hs hl k
  exact ⟨ans, ha, stays_in hb k h0 hB, h⟩

theorem fine_deal_g {I : Nat → List Val → Prop} {gs : List (BitVec 64)} (hc : o.checkG bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt bs h) as F Z) (h0 : I 0 (as ++ gs.map Val.x)) (hB : Covers B M) (hF : FieldsHold F M) (hZ : ZerosHold Z M) (hs : Strange img base callee o M s) (hl : LastBy n s) (k : Nat) :
    ∃ ans, (Heard o.u base s ans ∧ Late o.u.sig.ret noCalls bs k n 0 (as ++ gs.map Val.x) noMem M [] ans) ∧ FineG o bs s as gs M k ans := by
  obtain ⟨ans, ha, h⟩ := calls_late_g hc hpl (none_ok hn) noCalls_float hp hw ha hM hs hl k
  exact ⟨ans, ha, stays_in_all hb k h0 hB hF hZ, h⟩

theorem fine_live_g {T : Fix} {S : List (Nat × Nat)} {I : Live → Nat → List Val → Prop} (z : Nat) {gs : List (BitVec 64)} (hc : o.checkG bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ γ h as, LiveOk B γ → I γ h as → BlkL B Z T S I (blockAt bs h) γ as) (h0 : I (List.replicate z (0#64, 0#64)) 0 (as ++ gs.map Val.x)) (hB : Covers B M) (hZ : ZerosHold Z M)
    (hT : Tables T M) (hR : A64Safe.Kept T s) (hs : Strange img base callee o M s) (hl : LastBy n s) (k : Nat) :
    ∃ ans, (Heard o.u base s ans ∧ Late o.u.sig.ret noCalls bs k n 0 (as ++ gs.map Val.x) noMem M [] ans) ∧ FineG o bs s as gs M k ans := by
  obtain ⟨ans, ha, h⟩ := calls_late_g hc hpl (none_ok hn) noCalls_float hp hw ha hM hs hl k
  exact ⟨ans, ha, stays_in_live hT hb k h0 hB hZ (fun _ _ _ _ => rfl) (still_of hT hM.mapped hR ha.1) heap_nil live_nil good_nil, h⟩

end

section

variable {o : OFn} {bs : List SBlk} {bs' : List Blk} {a : Asm} {c : Cfg} {pre : Ask} {s : State} {as : List Val} {gs : List (BitVec 64)} {M : Mem} {P : List Answer → Prop}

theorem whole_ask_or (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some (as.map Val.wd)) (hi : meets as pre = true)
    (hx : ExclEnds s) (hf : ∀ n, LastBy n s → ∀ k, ∃ ans, (P ans ∧ Late o.u.sig.ret noCalls bs' k n 0 as noMem M [] ans) ∧ Fine o bs' s as M k ans) :
    ∃ ans, P ans ∧ SafeOr o bs s as M ans ∧ KeptOr o bs a as M ans :=
  settles_or hc hb hw hi hx hf

theorem whole_ask (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some (as.map Val.wd)) (hi : meets as pre = true)
    (hx : ExclEnds s) (hf : ∀ n, LastBy n s → ∀ k, ∃ ans, (P ans ∧ Late o.u.sig.ret noCalls bs' k n 0 as noMem M [] ans) ∧ Fine o bs' s as M k ans) (hg : backs bs = true := by kernel_rfl) :
    ∃ ans, P ans ∧ Safe o bs s as M ans ∧ All.Kept o bs a as M ans :=
  settles hc hb hw hi hx hf hg

theorem whole_ask_or_g (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some ((as ++ gs.map Val.x).map Val.wd)) (hi : meets (as ++ gs.map Val.x) pre = true)
    (hx : ExclEnds s) (hf : ∀ n, LastBy n s → ∀ k, ∃ ans, (P ans ∧ Late o.u.sig.ret noCalls bs' k n 0 (as ++ gs.map Val.x) noMem M [] ans) ∧ FineG o bs' s as gs M k ans) :
    ∃ ans, P ans ∧ SafeOr o bs s (as ++ gs.map Val.x) M ans ∧ KeptOr o bs a (as ++ gs.map Val.x) M ans :=
  settles_or hc hb hw hi hx hf

theorem whole_ask_g (hc : certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some ((as ++ gs.map Val.x).map Val.wd)) (hi : meets (as ++ gs.map Val.x) pre = true)
    (hx : ExclEnds s) (hf : ∀ n, LastBy n s → ∀ k, ∃ ans, (P ans ∧ Late o.u.sig.ret noCalls bs' k n 0 (as ++ gs.map Val.x) noMem M [] ans) ∧ FineG o bs' s as gs M k ans) (hg : backs bs = true := by kernel_rfl) :
    ∃ ans, P ans ∧ Safe o bs s (as ++ gs.map Val.x) M ans ∧ All.Kept o bs a (as ++ gs.map Val.x) M ans :=
  settles hc hb hw hi hx hf hg

end

end A64Safe.Excl

#print axioms A64Safe.Excl.settles_or
#print axioms A64Safe.Excl.settles
#print axioms A64Safe.Excl.fine_live_g
#print axioms A64Safe.Excl.whole_ask_g

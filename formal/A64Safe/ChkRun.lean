import A64Safe.ChkSure
import A64Safe.OutEnd

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Chk

open A64 A64Run

def qsFrom (L : List Want) (P : List Nat) (z : Nat) (ns : Nat → Nat) : Nat → List Blk → Option (List Q)
  | _, [] => some []
  | h, b :: bs => match blkQ L P z (4096 * h) (ns h) b, qsFrom L P z ns (h + 1) bs with
    | some q, some qs => some (q :: qs)
    | _, _ => none

def opened (ps : List (List Width)) : Nat → List Q → List Q
  | _, [] => []
  | h, q :: qs => expand [] (ps.getD h []).length q :: opened ps (h + 1) qs

theorem opened_at {ps : List (List Width)} : ∀ {qs : List Q} {b : Nat} (h : Nat),
    (body qs h = .ret (.lit 0) ∧ body (opened ps b qs) h = .ret (.lit 0)) ∨ body (opened ps b qs) h = expand [] (ps.getD (b + h) []).length (body qs h)
  | [], _, _ => .inl ⟨rfl, rfl⟩
  | q :: qs, b, 0 => .inr rfl
  | q :: qs, b, h + 1 => by
    have := opened_at (ps := ps) (qs := qs) (b := b + 1) h
    rw [show b + 1 + h = b + (h + 1) by omega] at this
    exact this

def clean (c : Cfg) (P : List Nat) (z : Nat) (bs : List Blk) (pre : Ask := {}) (L : List Want := []) : Bool :=
  match qsFrom L P z c.base 0 bs with
  | none => false
  | some qs => match raiseFrom c 0 qs with
    | none => false
    | some qs => passes c (opened c.ps 0 qs) pre && c.cs.isEmpty && (c.cellsAt 0).isEmpty && c.sk.all fun x => decide (numOf x < 3)

theorem qsFrom_at {L : List Want} {P : List Nat} {z : Nat} {ns : Nat → Nat} : ∀ {bs : List Blk} {qs : List Q} {b : Nat}, qsFrom L P z ns b bs = some qs → ∀ h,
    blockAt bs h = ⟨[], .ret (.lit 0)⟩ ∨ ∃ p q, blkQ L P z p (ns (b + h)) (blockAt bs h) = some q ∧ body qs h = q
  | [], _, _, _, h => .inl rfl
  | a :: bs, qs, b, e, h => by
    unfold qsFrom at e
    split at e
    · rename_i q qs1 h1 h2
      cases e
      cases h with
      | zero => exact .inr ⟨_, q, h1, rfl⟩
      | succ h =>
        have := qsFrom_at h2 h
        rw [show b + 1 + h = b + (h + 1) by omega] at this
        exact this
    · cases e

variable {rw : Width} {P : List Nat} {z : Nat} {c : Cfg} {bs : List Blk} {pre : Ask} {L : List Want}

theorem tr_settled {α : Type} {sk : Nat → Bool} (r : Except Halt α) (h : Settled (rw := rw) sk (tr P r)) : tr (rw := rw) P r = .error .fuel := by
  match r with
  | .ok _ => rfl
  | .error .fuel => rfl
  | .error .asked => rfl
  | .error (.gone _) => rfl
  | .error .inner => rfl
  | .error (.outside pc) =>
    cases hp : P.contains pc
    · exact tr_other hp
    · have e : tr (rw := rw) (α := α) P (.error (.outside pc)) = .error (.at .div0 pc) := by simp only [tr, hp, ite_true]
      rw [e] at h
      rcases h with h | ⟨r, h⟩ | ⟨y, q, h, _, h1⟩
      · cases h
      · cases h
      · cases h
        exact absurd h1 (by decide)

theorem tr_same {α β : Type} (e : Halt) : tr (rw := rw) (α := α) P (.error e) = tr (rw := rw) (α := β) P (.error e) := by
  cases e <;> rfl

theorem split_at {α : Type} (n : Nat) (l : List α) (h : n ≤ l.length) : (l.take n).length = n ∧ l.take n ++ l.drop n = l :=
  ⟨by rw [List.length_take]; omega, List.take_append_drop n l⟩

open Classical in
theorem block_ok {qs qs' : List Q} (h1 : raiseFrom c 0 qs = some qs') (h2 : passes c (opened c.ps 0 qs') pre = true) (h3 : c.cs = [])
    (F : Nat → List Val → Mem → Out rw)
    (ih : ∀ (h : Nat) (ws : List Width) (I : Inv) (as vs : List Val) (m : Mem), c.ps[h]? = some ws → c.invs[h]? = some I → as.length = c.base h →
      Stowed m (c.cellsAt h) vs → InvOk ws I (as ++ vs) m → Settled c.sk.contains (F h as m))
    (σ : Sigma) {h : Nat} {ws : List Width} {I : Inv} {as vs : List Val} {m : Mem} (e1 : c.ps[h]? = some ws) (e2 : c.invs[h]? = some I)
    (e3 : as.length = c.base h) (e4 : Stowed m (c.cellsAt h) vs) (e5 : InvOk ws I (as ++ vs) m) :
    Settled c.sk.contains ((body qs h).run (rw := rw) c.sk.contains (src σ) F as.length (envOf as) m) := by
  let F' : Nat → List Val → Mem → Out rw := fun h a m =>
    if c.base h ≤ a.length ∧ Stowed m (c.cellsAt h) (a.drop (c.base h)) then F h (a.take (c.base h)) m else .error .fuel
  have hC : CallsOk c (src σ) := ⟨src_floats σ, fun g ws w hg => by rw [h3] at hg; cases hg⟩
  have hx : Settled c.sk.contains ((body qs' h).run (rw := rw) c.sk.contains (src σ) F' (as ++ vs).length (envOf (as ++ vs)) m) := by
    have hlen : (as ++ vs).length = (c.ps.getD h []).length := by
      rw [List.getD_eq_getElem?_getD, e1, ← e5.1]
      exact (List.length_map _).symm
    have hop : ∀ F, (body (opened c.ps 0 qs') h).run (rw := rw) c.sk.contains (src σ) F (as ++ vs).length (envOf (as ++ vs)) m =
        (body qs' h).run (rw := rw) c.sk.contains (src σ) F (as ++ vs).length (envOf (as ++ vs)) m := by
      intro F
      rcases opened_at (ps := c.ps) (qs := qs') (b := 0) h with ⟨g1, g2⟩ | g
      · rw [g1, g2]
      · rw [Nat.zero_add] at g
        rw [g, hlen]
        exact expand_run _ _ _ _ _ fun p hp => by cases hp
    rw [← hop]
    rcases head_ok (rw := rw) hC h2 e1 e2 e5 with ⟨x, h4, h5⟩ | ⟨h', as', m', ⟨ws', I', h4, h5, h6, _⟩, h7⟩
    · rw [h5]; exact .inr h4
    · rw [h7]
      by_cases hd : c.base h' ≤ as'.length ∧ Stowed m' (c.cellsAt h') (as'.drop (c.base h'))
      · obtain ⟨g1, g2⟩ := split_at _ _ hd.1
        have h8 := ih h' ws' I' _ _ m' h4 h5 g1 hd.2 (by rw [g2]; exact h6)
        show Settled _ (ite _ _ _)
        rw [ite_eq_left hd]
        exact h8
      · show Settled _ (ite _ _ _)
        rw [ite_eq_right hd]
        exact .inl rfl
  rcases raiseFrom_at h1 h with ⟨g1, _⟩ | ⟨g1, g2⟩
  · rw [g1]; exact .inr (.inl ⟨_, rfl⟩)
  · rw [Nat.zero_add] at g1 g2
    have g3 := e4.length
    rw [← e3, ← g3] at g2
    rw [List.length_append] at hx
    have key := raise_run (F := F) (F' := F') (L := c) (C := src σ) (fun h as vs m x k1 k2 k3 _ => by
      have k4 : (as ++ vs).drop (c.base h) = vs := by rw [← k1]; exact List.drop_left
      have k5 : (as ++ vs).take (c.base h) = as := by rw [← k1]; exact List.take_left
      have k6 : c.base h ≤ (as ++ vs).length := by rw [List.length_append]; omega
      rw [← k3]
      show _ = ite _ _ _
      rw [ite_eq_left ⟨k6, by rw [k4]; exact k2⟩, k5]) _ _ _ _ _ (envOf (as ++ vs)) m _ g2 (Nat.le_refl _) (envOf_moved as vs) (by
        refine seats_on g1 e4 (Nat.le_refl _) fun j v hj => ?_
        unfold envOf
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hj]
        rfl) rfl hx
    rw [key]
    exact hx

open Classical in
theorem never_at {qs qs' : List Q} (h0 : qsFrom L P z c.base 0 bs = some qs) (h1 : raiseFrom c 0 qs = some qs') (h2 : passes c (opened c.ps 0 qs') pre = true) (h3 : c.cs = [])
    (h4 : ∀ pc, P.contains pc = true → c.sk.contains (code .div0 pc) = false) (k : Nat) :
    ∀ (h : Nat) (ws : List Width) (I : Inv) (as vs : List Val) (m M : Mem) (ans : List Answer) (hp : HeapB), c.ps[h]? = some ws → c.invs[h]? = some I → as.length = c.base h →
      Stowed m (c.cellsAt h) vs → InvOk ws I (as ++ vs) m → Heeds rw L bs k h as m M ans hp → tr (rw := rw) P (outer rw noCalls bs k h as m M ans hp) = .error .fuel := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  | succ k ih =>
    intro h ws I as vs m M ans hp e1 e2 e3 e4 e5 hd
    unfold Heeds at hd
    unfold outer
    rcases qsFrom_at h0 h with g | ⟨p, q, g1, g2⟩
    · rw [g]; rfl
    · rw [Nat.zero_add] at g1
      cases hr : runs (blockAt bs h).moves ⟨as.length, envOf as, M, ans, m, hp⟩ with
      | error e => exact moves_err _ _ _ _ _ g1 hr
      | ok s =>
        rw [hr] at hd
        obtain ⟨d1, d2, d3⟩ := hd
        let F : Nat → List Val → Mem → Out rw := fun h as m => tr P (outer rw noCalls bs k h as m s.M s.ans s.hp)
        let F2 : Nat → List Val → Mem → Out rw := fun h as m => if Heeds rw L bs k h as m s.M s.ans s.hp then F h as m else .error .fuel
        rw [← e3] at g1
        unfold blkQ at g1
        obtain ⟨σ, hσ⟩ := moves_ok (rw := rw) (sk := c.sk.contains) h4 F2 _ _ _ ⟨as.length, envOf as, M, ans, m, hp⟩ s rfl g1 hr d1 d2
        have g3 := block_ok (rw := rw) h1 h2 h3 F2 (fun h ws I as vs m a b d e f => .inl (by
          show ite _ _ _ = _
          split
          · rename_i hh; exact ih h ws I as vs m s.M s.ans s.hp a b d e f hh
          · rfl)) σ e1 e2 e3 e4 e5
        rw [g2] at g3
        have g4 := hσ σ fun _ _ => rfl
        dsimp only at g4 ⊢
        generalize (blockAt bs h).body.go (rw := rw) (noCalls.on s.M) s.n s.ρ s.z = r at g4 d3 ⊢
        match r with
        | .error e =>
          refine (tr_same (β := Unit) e).trans ?_
          rcases g4 with g4 | g4
          · exact g4
          · refine tr_settled (sk := c.sk.contains) _ ?_
            have g5 := g4.symm
            show Settled _ (outB P F2 (.error e))
            rw [g5]
            exact g3
        | .ok (.ret r) => rfl
        | .ok (.jump h' as' m') =>
          have g6 : outB P F2 (.ok (.jump h' as' m')) = F h' as' m' := by
            show ite _ _ _ = _
            exact ite_eq_left d3
          rw [g6] at g4
          rcases g4 with g4 | g4
          · exact g4
          · refine tr_settled (sk := c.sk.contains) _ ?_
            show Settled _ (F h' as' m')
            rw [← g4]
            exact g3

theorem never_trap (hc : clean c P z bs pre L = true) {as : List Val} (hi : meets as pre = true) (hw : c.ps[0]? = some (as.map Val.wd)) (k : Nat) (M : Mem) (ans : List Answer)
    (hd : Heeds rw L bs k 0 as noMem M ans) {pc : Nat} (hp : pc ∈ P) : outer rw noCalls bs k 0 as noMem M ans ≠ .error (.outside pc) := by
  intro he
  unfold clean at hc
  split at hc
  · cases hc
  · rename_i qs h0
    split at hc
    · cases hc
    · rename_i qs' h1
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
      obtain ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩ := hc
      obtain ⟨ws, I, e1, e2, e3⟩ := first_ok h2 hw.symm hi
      have hb : as.length = c.base 0 := by
        unfold Cfg.base
        rw [h4, List.getD_eq_getElem?_getD, hw]
        show as.length = (as.map Val.wd).length - 0
        rw [List.length_map, Nat.sub_zero]
      have h6 := never_at (rw := rw) (z := z) h0 h1 h2 h3 (fun pc hpc => by
        cases h7 : c.sk.contains (code .div0 pc)
        · rfl
        · have h8 : (16 * pc + 3) % 16 < 3 := of_decide_eq_true (List.all_eq_true.1 h5 _ (List.contains_iff_mem.1 h7))
          omega) k 0 ws I as [] noMem M ans [] e1 e2 hb (by rw [h4]; trivial) (by rw [List.append_nil]; exact e3) hd
      rw [he] at h6
      simp only [tr, List.contains_iff_mem.2 hp, ite_true] at h6
      cases h6

def Checked (o : OFn) (bs : List Blk) (P : List Nat) (L : List Want) (s : State) (as : List Val) (M : Mem) (k : Nat) (ans : List Answer) : Prop :=
  (Heeds o.u.sig.ret L bs k 0 as noMem M ans → ∀ pc ∈ P, outer o.u.sig.ret noCalls bs k 0 as noMem M ans ≠ .error (.outside pc)) ∧
  outer o.u.sig.ret noCalls bs k 0 as noMem M ans ≠ .error .asked ∧
  (outer o.u.sig.ret noCalls bs k 0 as noMem M ans = .error .fuel → (runN k s).isSome = true) ∧
  (∀ r M', outer o.u.sig.ret noCalls bs k 0 as noMem M ans = .ok (r, M') →
    ∃ j t, runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost (Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep o.loose M M' s t) ∧
  ∀ pc, outer o.u.sig.ret noCalls bs k 0 as noMem M ans = .error (.gone pc) → Leaves o.u s.pc s pc

theorem checked_on {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {gs : List (BitVec 64)} {s : State} {as : List Val} {M : Mem}
    (hk : clean c P z bs pre L = true) (hi : meets (as ++ gs.map Val.x) pre = true) (hps : c.ps[0]? = some (o.u.sig.args ++ List.replicate o.globs.length .x))
    (hc : o.checkG bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hs : Strange img base callee o M s) (k : Nat) : ∃ ans, Heard o.u base s ans ∧ Checked o bs P L s (as ++ gs.map Val.x) M k ans := by
  obtain ⟨ans, _, ha, h⟩ := calls_out_g hc hpl (none_ok hn) noCalls_float hp hw ha hM hs k
  refine ⟨ans, ha, fun hd pc hpc => never_trap hk hi ?_ k M ans hd hpc, h⟩
  obtain ⟨data, _, _, hg, _⟩ := hpl
  rw [hps, List.map_append, hw, ← hg, all_x]
where
  all_x (gs : List (BitVec 64)) : (gs.map Val.x).map Val.wd = List.replicate gs.length .x := by
    induction gs with
    | nil => rfl
    | cons g t ih => exact congrArg (Width.x :: ·) ih

def Proved (o : OFn) (bs : List Blk) (P : List Nat) (pre : Ask) (L : List Want) : Prop :=
  ∀ (img : Mem) (base : BitVec 64) (callee : Nat → BitVec 64) (gs : List (BitVec 64)) (s : State) (as : List Val) (M : Mem),
    (∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data ∧ GMapOk o gs data) → Pre img base o.u.sig.depth s →
    as.map Val.wd = o.u.sig.args → ArgsAt s as o.u.sig.locs → Lends img o.u.sig.depth s M → Strange img base callee o M s →
    meets (as ++ gs.map Val.x) pre = true → ∀ k, ∃ ans, Heard o.u base s ans ∧ Checked o bs P L s (as ++ gs.map Val.x) M k ans

theorem proved_of {o : OFn} (hk : clean c P z bs pre L = true) (hps : c.ps[0]? = some (o.u.sig.args ++ List.replicate o.globs.length .x))
    (hc : o.checkG bs = true) (hn : o.u.callees = []) : Proved o bs P pre L :=
  fun _ _ _ _ _ _ _ hpl hp hw ha hM hs hi k => checked_on hk hi hps hc hn hpl hp hw ha hM hs k

end A64Safe.Chk

#print axioms A64Safe.Chk.never_trap
#print axioms A64Safe.Chk.checked_on

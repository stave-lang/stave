import A64Run.KnowCall
import A64Safe.PassDeal

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Pass

open A64 A64Run A64Safe A64Safe.Need

def valsAt (s : State) : Nat → List Width → List Val
  | _, [] => []
  | i, w :: ws => Val.mk w (of64 w (gpr s i)) :: valsAt s (i + 1) ws

theorem seen_vals (s : State) : ∀ (ws : List Width) (i : Nat), argsSeen s i ws = gots (valsAt s i ws) := by
  intro ws
  induction ws with
  | nil => exact fun _ => rfl
  | cons w ws ih => exact fun i => congrArg (_ :: ·) (ih (i + 1))

theorem vals_len (s : State) : ∀ (ws : List Width) (i : Nat), (valsAt s i ws).length = ws.length := by
  intro ws
  induction ws with
  | nil => exact fun _ => rfl
  | cons w ws ih => exact fun i => congrArg (· + 1) (ih (i + 1))

theorem vals_wd (s : State) : ∀ (ws : List Width) (i : Nat), (valsAt s i ws).map Val.wd = ws := by
  intro ws
  induction ws with
  | nil => exact fun _ => rfl
  | cons w ws ih =>
    intro i
    show Val.wd (Val.mk w _) :: _ = _
    rw [ih (i + 1)]
    cases w <;> rfl

theorem vals_at (s : State) : ∀ (ws : List Width) (i j : Nat) (v : Val), (valsAt s i ws)[j]? = some v → i + ws.length ≤ 8 → ArgAt s (i + j) v := by
  intro ws
  induction ws with
  | nil => intro i j v h; cases h
  | cons w ws ih =>
    intro i j v h hi
    have hi : i + (ws.length + 1) ≤ 8 := hi
    cases j with
    | zero =>
      have h : Val.mk w (of64 w (gpr s i)) = v := Option.some.inj h
      have hk : keyReg s i = gpr s i := ite_eq_left (by omega)
      subst h
      cases w with
      | w => show (keyReg s i).setWidth 32 = _; rw [hk]; rfl
      | x => exact hk
    | succ j =>
      have := ih (i + 1) j v h (by omega)
      rwa [show i + 1 + j = i + (j + 1) by omega] at this

theorem cells_vals {m : Mem} {as : List Val} : ∀ (l : List (Nat × Nat × Width)) (g : List Got), cellsAt m noMem (gots as) l = some g →
    ∃ cv, g = gots cv ∧ ∀ (j : Nat) (e : Nat × Nat × Width), l[j]? = some e → cellAt m noMem (gots as) e = some (.val (nthV cv j)) := by
  intro l
  induction l with
  | nil => intro g h; cases h; exact ⟨[], rfl, fun j e h => by cases h⟩
  | cons c t ih =>
    intro g h
    obtain ⟨v, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g', h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨cv, rfl, h4⟩ := ih g' h3
    have h5 : ∃ u, v = .val u := by
      unfold cellAt at h1
      split at h1
      · obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.1 h1
        exact ⟨u, rfl⟩
      · obtain ⟨u, _, rfl⟩ := Option.map_eq_some_iff.1 h1
        exact ⟨u, rfl⟩
      · cases h1
    obtain ⟨u, rfl⟩ := h5
    refine ⟨u :: cv, rfl, fun j e he => ?_⟩
    cases j with
    | zero => cases he; exact h1
    | succ j => exact h4 j e he

theorem nthV_right (as cv : List Val) : ∀ j, nthV (as ++ cv) (as.length + j) = nthV cv j := by
  induction as with
  | nil => intro j; show nthV cv (0 + j) = _; rw [Nat.zero_add]
  | cons a t ih =>
    intro j
    show nthV (a :: (t ++ cv)) (t.length + 1 + j) = _
    rw [show t.length + 1 + j = (t.length + j) + 1 by omega]
    exact ih j

def Bare (s : State) : Prop := ∀ i t, runN i s = some t → t.mem topB = none

theorem Bare.on {s t : State} {i : Nat} (h : Bare s) (hi : runN i s = some t) : Bare t := fun j u hj => h (i + j) u (by rw [runN_of hi]; exact hj)

def Tries (b : Bool) (s : State) : Prop := b = true → ExclEnds s

theorem Tries.on {b : Bool} {s t : State} {i : Nat} (h : Tries b s) (hi : runN i s = some t) : Tries b t := fun hb => by
  obtain ⟨n, hn⟩ := h hb
  exact ⟨n, fun j u h1 h2 => by have := hn (i + j) u (by rw [runN_of hi]; exact h1) h2; omega⟩

theorem Tries.less {a b : Bool} {s : State} (h : Tries b s) (hab : (!a || b) = true) : Tries a s := fun ha => h (by rw [ha] at hab; exact hab)

theorem no_tries {s : State} : Tries false s := fun h => nomatch h

def Gets (img : Mem) (entry : BitVec 64) (d : Nat) (c : Contract) (rw : Width) (keep : List Nat) (gs : List (BitVec 64)) (tries : Bool := false) : Prop :=
  ∀ (t : State) (as : List Val) (ps : List (BitVec 64)) (zs : List Nat) (M : Mem), Bare t → Tries tries t → Pre img entry d t → as.map Val.wd = c.args → ArgsAt t as → Lends img d t M →
    c.GivenAt ⟨as, ps, zs, gs, M⟩ → ∃ j u r M', runN j t = some u ∧ ResAt u rw r ∧ Came img keep M M' t u ∧ c.Gives ⟨as, ps, zs, gs, M⟩ (zx rw r) M'

theorem back_old (K : Keys) (rw : Width) (r : Ret) (s : Size) : K.back rw r ≠ .fresh s := by
  unfold Keys.back
  intro h
  repeat' split at h
  all_goals cases h

theorem fits_of {M z : Mem} {vs : List Got} {r : BitVec 64} {b : Back} (h : b.said M z vs r = true) : b.fits M z vs r = true := by
  cases b with
  | fresh s =>
    simp only [Back.said, Back.fits, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    exact h.imp_right And.left
  | _ => exact h

theorem res_of {u : State} {rw : Width} {r : BitVec rw.bits} (h : ResAt u rw r) : of64 rw (gpr u 0) = r := by
  cases rw <;> exact h

section

variable {img : Mem} {base entry : BitVec 64} {room below d : Nat} {c : Contract} {rw : Width} {keep : List Nat} {gs : List (BitVec 64)} {D : Deal} {s0 : State} {M0 : Mem}

structure Quiet (K : Shelf) (M : Mem) : Prop where
  own : ∀ m hp, K.own m hp → hp = []
  keep : ∀ m, K.own m []
  stays : ∀ a, K.stays a
  has : ∀ a, K.lasting a → (M a).isSome = true

theorem own_obeys {b : Bool} (hG : Gets img entry d c rw keep gs b) (hD : Made c rw D) (hp : Pre img base (room + below) s0) (hM : Lends img (room + below) s0 M0)
    (hd : d ≤ below) (hl : room + below < 2 ^ 64) (he : entry.toNat % 4 = 0) (hk : ∀ r, r ∈ D.held → r ∈ keep) (hT : Bare s0) (hx : Tries b s0)
    (hg : ∀ b, b ∈ globs gs c.parts → ∀ y : BitVec 64, (y - b.1).toNat < b.2 → (M0 y).isSome = true)
    {K : Shelf} (hK : Quiet K M0) : Obeys img entry room s0 K D := by
  intro _ i t hp0 hrun hpc hown hr hn
  obtain rfl := hK.own _ _ hown
  have hWt : ∀ a, K.has [] a → (M0 a).isSome = true := fun a ha => ha.elim (hK.has a) fun h => by cases h
  have hbare := hT.on hrun
  have htop := hbare 0 t rfl
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := hr.sp
  have hk5 : (s0.sp - t.sp).toNat = k := by
    rw [hk3]
    have e1 : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    generalize BitVec.ofNat 64 k = kk at *
    bv_omega
  let V : BitVec 64 → Prop := fun a => (M0 a).isSome = true
  have hV : ∀ a, V a → ¬ InStack s0.sp (room + below) a ∧ img a = none := fun a ha => ⟨hM.frame a ha, hM.code a ha⟩
  let as := valsAt t 0 D.args
  have hlen : as.length = c.args.length := by rw [← hD.args]; exact vals_len t D.args 0
  unfold Meant at hn
  have hn : (D.all t.mem noMem (argsSeen t 0 D.args)).isSome = true ∧ D.needOk t.mem noMem (D.seen t) = true := by
    simp only [Bool.and_eq_true] at hn
    exact hn.1.1
  obtain ⟨hn1, hn2⟩ := hn
  obtain ⟨a0, hall⟩ := Option.isSome_iff_exists.1 hn1
  have hseen : D.seen t = a0 := by unfold Deal.seen; rw [hall]; rfl
  unfold Deal.all at hall
  rw [seen_vals] at hall
  obtain ⟨g, hc1, hc2⟩ := Option.map_eq_some_iff.1 hall
  obtain ⟨cv, rfl, hcv⟩ := cells_vals _ _ hc1
  have hvs : D.seen t = gots (as ++ cv) := by rw [hseen, ← hc2]; exact (List.map_append ..).symm
  rw [hvs] at hn2
  unfold Deal.needOk at hn2
  rw [Bool.and_eq_true, List.all_eq_true] at hn2
  obtain ⟨hn3, hn4⟩ := hn2
  let G : BitVec 64 → Prop := fun y => (V y ∨ ((y - t.sp).toNat < k ∧ img y = none)) ∧ y ≠ topB
  have H : Handed (keysOf c) as (as ++ cv) gs t.mem D G := by
    refine ⟨hlen, ⟨cv, rfl⟩, fun q hq => ?_, fun j e hj => ?_, hD.held, fun b hb y hy => ?_, ?_⟩
    · have := hn4 q hq
      rwa [Bool.and_eq_true] at this
    · rw [hcv j e (by rw [hD.cells]; exact hj)]
      show _ = some (Got.val (nthV _ (c.args.length + j)))
      rw [← hlen, nthV_right]
    · have h1 := hg b hb y hy
      have h2 := hr.mapped y (hK.stays y) (by
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h1
        rw [hM.mapped y v hv]
        rfl)
      exact ⟨⟨.inl h1, fun h3 => by rw [h3, htop] at h2; cases h2⟩, h2⟩
    · rintro (⟨q, hq, hs⟩ | h1)
      · have := span_mapped (by have := hn4 q hq; rw [Bool.and_eq_true] at this; exact this.2) hs
        rw [htop] at this
        cases this
      · exact h1.2 rfl
  have hst : Stand img room V s0 t (dealP t.mem (as ++ cv) D G) := by
    refine ⟨⟨k, hk1, hk2, hk3, fun a ha => ?_⟩, hr.code, fun a => hr.mapped a (hK.stays a)⟩
    rcases ha with ⟨q, hq, hs1, b, hs2, hs3⟩ | ha
    · refine (hk4 a (List.any_eq_true.2 ⟨q, hq, ?_⟩)).imp_left (hWt a)
      unfold Span.reach
      rw [hvs, hs1, hs2]
      exact Nat.ble_eq_true_of_le hs3
    · rcases ha.1 with h1 | h1
      · exact .inl h1
      · exact .inr h1.1
  have hpre := hst.pre hp hd hl he hpc
  have hlend := hst.lends hp hV hd hl
  obtain ⟨j, u, r, M', h1, h2, h3, h4⟩ := hG t as _ _ _ hbare (hx.on hrun) hpre (by rw [← hD.args]; exact vals_wd t D.args 0)
    (fun j v hj => by
      have := vals_at t D.args 0 j v hj (by rw [hD.args, Nat.zero_add]; exact hD.few)
      rw [Nat.zero_add] at this
      exact this) hlend (hD.holds H)
  have hhit (a : BitVec 64) (h : D.hits t a = false) : (D.writes t.mem noMem (gots (as ++ cv)) 0#64).any (lentHit a) = false := by
    unfold Deal.hits at h
    rwa [hvs] at h
  have hgiven (u : State) : D.given t.mem noMem (D.seen t) (gpr u 0) = none := by
    unfold Deal.given
    rw [hD.back]
    unfold Keys.back
    split
    · rename_i s h6
      exact absurd h6 (back_old _ _ _ s)
    · rfl
  refine ⟨j, u, h1, fun hf => ?_, h3.pc, h3.sp, fun r hr => h3.regs r (hk r hr), fun r hr => h3.fregs r (hk r hr), fun a ha hm hh => ?_, h3.code, fun a _ => h3.mapped a, fun ht a ha hm hh => ?_, ?_, fun a ha => ?_, ?_⟩
  · rw [hD.back] at hf
    unfold Back.hands at hf
    split at hf
    · rename_i s h6
      exact absurd h6 (back_old _ _ _ s)
    all_goals cases hf
  · rw [hk5] at ha
    cases hi : img a with
    | some b => rw [h3.code a b hi (hr.code a b hi), hr.code a b hi]
    | none =>
      have hP : dealP t.mem (as ++ cv) D G a := .inr ⟨.inr ⟨ha, hi⟩, fun h => by rw [h, htop] at hm; cases hm⟩
      refine h3.same hP hm (hD.kept H h4 (hhit a hh) (.inr fun b hb => ?_))
      rcases Nat.lt_or_ge (a - b.1).toNat b.2 with h5 | h5
      · have h6 := hM.frame a (hg b hb a h5)
        rw [hk3] at ha
        exact absurd (above_in hk1 hl ha) h6
      · exact h5
  · have hP : dealP t.mem (as ++ cv) D G a := .inr ⟨.inl (hWt a ha), fun h => by rw [h, htop] at hm; cases hm⟩
    exact h3.same hP hm (hD.kept H h4 (hhit a hh) (.inl ht))
  · rw [hvs]
    exact fits_of (hD.said H h4 (res_of h2) hn3)
  · rw [hgiven u] at ha
    cases ha
  · unfold Deal.next
    rw [hgiven u]
    dsimp only
    split
    · exact hK.keep _
    · exact hK.keep _

end

end A64Safe.Pass

import IrArms.Path
set_option autoImplicit false

namespace Ir.Scalar

open Tab Duo Arms

variable {F : Fixed} {T : Tables} {tab : Tab} {φ : Nat → Val}

def ord (a b : Int) : Ordering := if a < b then .lt else if a = b then .eq else .gt

def turned : Ordering → Ordering | .lt => .gt | .eq => .eq | .gt => .lt

theorem ord_turned (a b : Int) : ord b a = turned (ord a b) := by
  unfold ord turned
  rcases Int.lt_trichotomy a b with h | h | h
  · simp [h, Int.lt_asymm h, Int.ne_of_gt h]
  · simp [h]
  · simp [h, Int.lt_asymm h, Int.ne_of_gt h]

theorem ord_self (a : Int) : ord a a = .eq := by simp [ord]

def says (o : Total) (s : Ordering) (w : Bool) : Option Bool :=
  match o with
  | .lt => some (s == .lt)
  | .ge => some (s != .lt)
  | .gt => some (s == .gt)
  | .le => some (s != .gt)
  | .eq => if s == .eq then if w then some true else none else some false
  | .ne => if s == .eq then if w then some false else none else some true
  | _ => none

theorem same_toInt {a b : Val} (h : a.same b = true) : a.toInt = b.toInt := by
  cases a <;> cases b <;> simp_all [Val.same, Val.toInt]

theorem same_apart {a b : Val} (h : ord a.toInt b.toInt ≠ .eq) : a.same b = false := by
  cases e : a.same b with
  | false => rfl
  | true => rw [same_toInt e, ord_self] at h; exact absurd rfl h

theorem says_run {T : Types} {o : Total} {w c : Bool} {a b : Val} {ty arg : Ty} (h : says o (ord a.toInt b.toInt) w = some c)
    (hw : w = true → a.same b = (a.toInt == b.toInt)) (hk : T.key ty = .bool) : o.run T ty arg a b = .bool c := by
  unfold says at h
  split at h
  case h_5 | h_6 =>
    split at h
    · rename_i e
      split at h
      · rename_i hw'
        cases h
        have : a.toInt = b.toInt := by
          have e := eq_of_beq e
          unfold ord at e; split at e
          · cases e
          · split at e
            · assumption
            · cases e
        simp only [Total.run, hw hw', this, beq_self_eq_true, Bool.not_true]
      · cases h
    · rename_i e
      cases h
      simp only [Total.run, same_apart (fun k => e (by rw [k]; rfl)), Bool.not_false]
  case h_7 => cases h
  all_goals
    cases h
    simp only [Total.run, hk, Key.val, Total.int, Val.bool.injEq, ord]
    rcases Int.lt_trichotomy a.toInt b.toInt with h | h | h
    · simp [h, Int.lt_asymm h, Int.le_of_lt h, Int.not_le.mpr h]
    · simp [h]
    · simp [h, Int.lt_asymm h, Int.le_of_lt h, Int.not_le.mpr h, Int.ne_of_gt h]

def compared (T : Types) (tab : Tab) (k : Nat) : Option (Total × Tm × Tm) :=
  match tab.nodes[k]? with
  | some (.app (.total o) ty tys [a, b]) => if T.plain (.total o) ty tys && isBool T ty then some (o, a, b) else none
  | _ => none

theorem compared_spec (h : Fit F T tab φ) {k : Nat} {o : Total} {a b : Tm} (hs : compared T.types tab k = some (o, a, b)) :
    ∃ ty arg, T.types.key ty = .bool ∧ φ k = o.run T.types ty arg (a.eval F T φ) (b.eval F T φ) := by
  unfold compared at hs
  split at hs
  · rename_i o ty tys a b hn
    split at hs
    · rename_i hc
      cases hs
      simp only [Bool.and_eq_true, isBool, beq_iff_eq] at hc
      refine ⟨ty.getD 0, (tys.getD 0 none).getD 0, hc.2, ?_⟩
      rw [← h.node k _ hn]
      simp only [Tm.eval, got_plain hc.1 rfl, runScalar, Got.out, Tm.evals, List.getD_cons_zero, List.getD_cons_succ]
    · cases hs
  · cases hs

def counted (tab : Tab) (a b : Tm) (s : Ordering) : Bool :=
  match a, b with
  | .name j, .int z => (tab.ints.getD j []).all fun q => if q.2 then ord q.1 z == s else q.1 != z || s != .eq
  | _, _ => true

theorem counted_spec (h : Fit F T tab φ) (a b : Tm) : counted tab a b (ord (a.eval F T φ).toInt (b.eval F T φ).toInt) = true := by
  unfold counted
  split
  · rename_i j z
    rw [List.all_eq_true]
    intro q hq
    rw [Std.TreeMap.getD_eq_getD_getElem?] at hq
    cases e : tab.ints[j]? with
    | none => rw [e] at hq; cases hq
    | some l =>
      rw [e] at hq
      have := (h.ints j l e).2 q hq
      simp only [Tm.eval, Val.toInt]
      change (if q.2 = true then ord q.1 z == ord (φ j).toInt z else q.1 != z || ord (φ j).toInt z != .eq) = true
      split
      · rename_i t
        rw [t, decide_eq_true_eq] at this
        rw [this]; exact beq_self_eq_true _
      · rename_i t
        rw [Bool.not_eq_true] at t
        rw [t, decide_eq_false_iff_not] at this
        by_cases c : q.1 = z
        · subst c
          rw [Bool.or_eq_true]; right
          unfold ord
          simp only [ite_eq_right this]
          split <;> rfl
        · rw [Bool.or_eq_true]; left; simpa using c
  · rfl

def allows (T : Types) (tab : Tab) (w : Bool) (a b : Tm) (s : Ordering) : Bool :=
  (!a.same b || s == .eq) && counted tab a b s && counted tab b a (turned s) && tab.truth.toList.all fun p => match compared T tab p.1 with
    | some (o, x, y) =>
      if x.same a && y.same b then says o s w != some (!p.2)
      else if x.same b && y.same a then says o (turned s) w != some (!p.2) else true
    | none => true

def Level (a b : Val) : Prop := a.same b = (a.toInt == b.toInt) ∧ b.same a = (b.toInt == a.toInt)

theorem says_true {o : Total} {w c : Bool} {a b : Val} {ty arg : Ty} (hk : T.types.key ty = .bool) (hw : w = true → a.same b = (a.toInt == b.toInt))
    (hc : (o.run T.types ty arg a b).isTrue = c) : (says o (ord a.toInt b.toInt) w != some (!c)) = true := by
  cases e : says o (ord a.toInt b.toInt) w with
  | none => rfl
  | some d =>
    rw [says_run e hw hk] at hc
    have : d = c := by rw [← hc]; cases d <;> rfl
    subst this
    cases d <;> rfl

theorem allows_spec (h : Fit F T tab φ) {w : Bool} {a b : Tm} (hw : w = true → Level (a.eval F T φ) (b.eval F T φ)) :
    allows T.types tab w a b (ord (a.eval F T φ).toInt (b.eval F T φ).toInt) = true := by
  unfold allows
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨⟨?_, counted_spec h a b⟩, by rw [← ord_turned]; exact counted_spec h b a⟩, ?_⟩
  · cases e : a.same b with
    | false => rfl
    | true => rw [Tm.same_eq e, ord_self]; rfl
  · rw [List.all_eq_true]
    rintro ⟨i, c⟩ hp
    have hp := (h.truth i c (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hp)).2
    dsimp only
    split
    · rename_i o x y hc
      obtain ⟨ty, arg, hk, e⟩ := compared_spec h hc
      rw [e] at hp
      split
      · rename_i k
        rw [Bool.and_eq_true] at k
        rw [Tm.same_eq k.1, Tm.same_eq k.2] at hp
        exact says_true hk (fun q => (hw q).1) hp
      · split
        · rename_i k
          rw [Bool.and_eq_true] at k
          rw [Tm.same_eq k.1, Tm.same_eq k.2] at hp
          rw [← ord_turned]
          exact says_true hk (fun q => (hw q).2) hp
        · rfl
    · rfl

def weigh (T : Types) (tab : Tab) (w : Tm → Tm → Bool) (k : Nat) : Option Bool :=
  match compared T tab k with
  | some (o, a, b) =>
    let u := w a b
    [true, false].find? fun c => [Ordering.lt, .eq, .gt].all fun s => !allows T tab u a b s || says o s u == some c
  | none => none

theorem weigh_spec (h : Fit F T tab φ) {w : Tm → Tm → Bool} (hw : ∀ a b, w a b = true → Level (a.eval F T φ) (b.eval F T φ)) {k : Nat} {c : Bool}
    (hs : weigh T.types tab w k = some c) : φ k = .bool c := by
  unfold weigh at hs
  split at hs
  · rename_i o a b hc
    obtain ⟨ty, arg, hk, e⟩ := compared_spec h hc
    have all := List.find?_some hs
    have one := List.all_eq_true.mp all (ord (a.eval F T φ).toInt (b.eval F T φ).toInt) (by cases ord (a.eval F T φ).toInt (b.eval F T φ).toInt <;> simp)
    rw [allows_spec h (hw a b), Bool.not_true, Bool.false_or] at one
    rw [e]
    exact says_run (eq_of_beq one) (fun q => (hw a b q).1) hk
  · cases hs

def halved (T : Types) (tab : Tab) (k : Nat) : Option Bool :=
  tab.truth.toList.findSome? fun p => match tab.nodes[p.1]? with
    | some (Tm.app (.total .and) ty tys [a, b]) =>
      if p.2 && T.plain (.total .and) ty tys && isBool T ty && (a.same (.name k) || b.same (.name k)) then some true else none
    | some (Tm.app (.total .or) ty tys [a, b]) =>
      if !p.2 && T.plain (.total .or) ty tys && isBool T ty && firm T tab k && (a.same (.name k) || b.same (.name k)) then some false else none
    | _ => none

theorem falsy {v : Val} (h : v.isTrue = false) : v.toInt = 0 := by
  cases v <;> simp_all [Val.isTrue, Val.toInt]

theorem and_true {T : Types} {ty arg : Ty} (hk : T.key ty = .bool) {a b : Val} (h : (Total.run T ty arg .and a b).isTrue = true) :
    a.isTrue = true ∧ b.isTrue = true := by
  simp only [Total.run, hk, Key.val, Total.int] at h
  have zero : (Key.bool.it).rep 0 = 0 := rfl
  constructor
  · cases e : a.isTrue with
    | true => rfl
    | false =>
      rw [falsy e, zero, show Nat.land 0 _ = 0 from Nat.zero_and _] at h
      cases h
  · cases e : b.isTrue with
    | true => rfl
    | false =>
      rw [falsy e, zero, show Nat.land _ 0 = 0 from Nat.and_zero _] at h
      cases h

theorem or_false {T : Types} {ty arg : Ty} (hk : T.key ty = .bool) {a b : Val} (h : (Total.run T ty arg .or a b).isTrue = false) :
    (∀ c, a = .bool c → c = false) ∧ ∀ c, b = .bool c → c = false := by
  simp only [Total.run, hk, Key.val, Total.int] at h
  constructor
  · rintro c rfl
    cases c with
    | false => rfl
    | true =>
      generalize hr : (Key.bool.it).rep b.toInt = r at h
      have hr : r < 2 := by rw [← hr]; unfold IT.rep; simp only [Key.it]; omega
      have : r = 0 ∨ r = 1 := by omega
      rcases this with rfl | rfl <;> cases h
  · rintro c rfl
    cases c with
    | false => rfl
    | true =>
      generalize hr : (Key.bool.it).rep a.toInt = r at h
      have hr : r < 2 := by rw [← hr]; unfold IT.rep; simp only [Key.it]; omega
      have : r = 0 ∨ r = 1 := by omega
      rcases this with rfl | rfl <;> cases h

theorem halved_spec (h : Fit F T tab φ) {k : Nat} {c : Bool} (hs : halved T.types tab k = some c) : (φ k).isTrue = c := by
  unfold halved at hs
  obtain ⟨⟨i, d⟩, hp, hs⟩ := List.exists_of_findSome?_eq_some hs
  have ht := (h.truth i d (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hp)).2
  dsimp only at hs
  split at hs
  · rename_i ty tys a b hn
    split at hs
    · rename_i hc
      cases hs
      simp only [Bool.and_eq_true, Bool.or_eq_true, isBool, beq_iff_eq] at hc
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
      rw [h1, ← h.node i _ hn] at ht
      simp only [Tm.eval, got_plain h2 rfl, runScalar, Got.out, Tm.evals, List.getD_cons_zero, List.getD_cons_succ] at ht
      have := and_true h3 ht
      rcases h4 with e | e
      · rw [Tm.same_eq e] at this; exact this.1
      · rw [Tm.same_eq e] at this; exact this.2
    · cases hs
  · rename_i ty tys a b hn
    split at hs
    · rename_i hc
      cases hs
      simp only [Bool.and_eq_true, Bool.or_eq_true, isBool, beq_iff_eq, Bool.not_eq_true'] at hc
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h5⟩, h4⟩ := hc
      rw [h1, ← h.node i _ hn] at ht
      simp only [Tm.eval, got_plain h2 rfl, runScalar, Got.out, Tm.evals, List.getD_cons_zero, List.getD_cons_succ] at ht
      obtain ⟨c, hc⟩ := firm_spec h h5
      have := or_false h3 ht
      rcases h4 with e | e
      · rw [Tm.same_eq e] at this; have := this.1 c hc; subst this; rw [hc]; rfl
      · rw [Tm.same_eq e] at this; have := this.2 c hc; subst this; rw [hc]; rfl
    · cases hs
  · cases hs

def solid (T : Types) (h : Half) (t : Tm) : Bool :=
  match t with
  | .int _ | .bool _ => true
  | .name j => h.env.toList.any fun p => p.2.same (.name j) && match h.tys[p.1]? with
    | some u => match T.key u with | .int _ _ | .bool => true | _ => false
    | none => false
  | _ => false

theorem level_left {a : Val} (h : (∃ z, a = .int z) ∨ ∃ c, a = .bool c) (b : Val) : Level a b ∧ Level b a := by
  rcases h with ⟨z, rfl⟩ | ⟨c, rfl⟩ <;> cases b <;> exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

theorem solid_spec {M : Module} {n : Nat} {h : Half} {f : Frame} (o : HalfOk F T M n φ h f) (hf : f.Fine M) (hT : M.tab = T) {t : Tm}
    (hs : solid T.types h t = true) : (∃ z, t.eval F T φ = .int z) ∨ ∃ c, t.eval F T φ = .bool c := by
  unfold solid at hs
  split at hs
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩
  · rename_i j
    obtain ⟨⟨v, t⟩, hp, h1⟩ := List.any_eq_true.mp hs
    rw [Bool.and_eq_true] at h1
    obtain ⟨h1, h2⟩ := h1
    have hi := o.env v t (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hp)
    dsimp only at h1 h2
    rw [Tm.same_eq h1] at hi
    rw [← hi.2]
    cases hy : f.env[v]? with
    | none => exact .inl ⟨0, by simp only [Env.val, Std.TreeMap.getD_eq_getD_getElem?, hy, Option.getD_none]⟩
    | some y =>
      have e : f.env.val v = y := by simp only [Env.val, Std.TreeMap.getD_eq_getD_getElem?, hy, Option.getD_some]
      rw [e]
      split at h2
      · rename_i u hu
        have ok := hf.typed v y u hy (by
          rw [o.tys, typeMap_get] at hu
          simp only [Module.tyOf, o.fn, o.body, Option.bind_some, hu])
        rw [hT] at ok
        split at h2
        · rename_i s w hk; obtain ⟨z, e, _⟩ := ok_int ok hk; exact .inl ⟨z, e⟩
        · rename_i hk; exact .inr (ok_bool ok hk)
        · cases h2
      · cases h2
  · cases hs

def even (T : Types) (x : Cfg) (a b : Tm) : Bool :=
  a.same b || solid T x.out a || solid T x.out b || solid T x.top a || solid T x.top b

theorem level_self (a : Val) : Level a a := by
  cases a <;> simp [Level, Val.same]

def answer (T : Types) (x : Cfg) (k : Nat) : Option Bool :=
  match x.tab.truth[k]? with
  | some b => some b
  | none => match weigh T x.tab (fun _ _ => false) k with
  | some b => some b
  | none => match halved T x.tab k with
    | some b => some b
    | none => weigh T x.tab (even T x) k

def told (J : Court) (x : Cfg) (k : Nat) (b : Bool) : Cfg :=
  if firm J.A.tab.types x.tab k then taught J x k b else { x with tab := x.tab.know k b }

def infer (J : Court) (x : Cfg) (k : Nat) : Option Cfg :=
  if k < x.tab.size then (answer J.A.tab.types x k).map (told J x k) else none

variable {J : Court} {K : Duo} {x y : Cfg} {f : Frame} {fs : List Frame} {g : Frame}

theorem answer_spec (sh : Shows K x φ f fs g) (ff : f.Fine K.A) (fg : g.Fine K.B) (tabs : K.B.tab = K.A.tab) {k : Nat} {c : Bool}
    (hs : answer K.A.tab.types x k = some c) : (φ k).isTrue = c := by
  have even_spec : ∀ a b, even K.A.tab.types x a b = true → Level (a.eval K.W.toFixed K.A.tab φ) (b.eval K.W.toFixed K.A.tab φ) := by
    intro a b e
    simp only [even, Bool.or_eq_true] at e
    rcases e with (((e | e) | e) | e) | e
    · rw [Tm.same_eq e]; exact level_self _
    · exact (level_left (solid_spec sh.out fg tabs e) _).1
    · exact (level_left (solid_spec sh.out fg tabs e) _).2
    · exact (level_left (solid_spec sh.top ff rfl e) _).1
    · exact (level_left (solid_spec sh.top ff rfl e) _).2
  unfold answer at hs
  split at hs
  · rename_i b hb; cases hs; exact (sh.fit.truth _ _ hb).2
  · split at hs
    · rename_i b hb; cases hs; rw [weigh_spec sh.fit (fun _ _ e => by cases e) hb]; cases c <;> rfl
    · split at hs
      · rename_i b hb; cases hs; exact halved_spec sh.fit hb
      · rw [weigh_spec sh.fit even_spec hs]; cases c <;> rfl

theorem infer_good (H : Fair J K) {k c : Nat} {i o : Bool} (hs : infer J x k = some y) (h : Good K y c i o) : Good K x c i o := by
  unfold infer at hs
  split at hs
  · rename_i hk
    rw [Option.map_eq_some_iff] at hs
    obtain ⟨b, hb, rfl⟩ := hs
    intro φ f fs g n m sh
    refine Goal.on fun s t on => ?_
    rw [← H.a] at hb
    have ht := answer_spec sh (on.fineIn H.sane) (on.fineOut H.sane) H.sane.tab.symm hb
    refine h φ f fs g n m ?_
    unfold told
    split
    · rename_i hf
      rw [← H.a] at hf
      obtain ⟨c, hc⟩ := firm_spec sh.fit hf
      exact taught_shows H sh hk (by rw [hc] at ht ⊢; rw [← ht]; rfl)
    · exact sh.moveTab (sh.fit.know hk ht) (fun _ _ => rfl) (Nat.le_refl _)
  · cases hs

def brought (T : Types) (tab : Tab) (h : Half) : List (Vid × Nat) → Half
  | [] => h
  | p :: l => match h.env[p.1]?, sharp T tab p.2 with
    | some (.bool b), some c => if b = c then brought T tab { h with env := h.env.insert p.1 (.name p.2) } l else brought T tab h l
    | _, _ => brought T tab h l

theorem brought_ok {M : Module} {f : Frame} (ht : Fit F T tab φ) : ∀ (l : List (Vid × Nat)) {h : Half}, HalfOk F T M tab.size φ h f →
    HalfOk F T M tab.size φ (brought T.types tab h l) f ∧ (brought T.types tab h l).pick = h.pick ∧ (brought T.types tab h l).dest = h.dest
  | [], _, o => ⟨o, rfl, rfl⟩
  | p :: l, h, o => by
    unfold brought
    split
    · rename_i b c hb hc
      split
      · rename_i e
        subst e
        have hj := sharp_spec ht hc
        have hs : p.2 < tab.size := by
          unfold sharp at hc
          split at hc
          · exact (ht.truth _ _ hc).1
          · cases hc
        exact brought_ok ht l (o.bindTo (v := p.1) (t := .name p.2) (by simpa [Tm.upto] using hs) (((o.env _ _ hb).2).trans hj.symm))
      · exact brought_ok ht l o
    · exact brought_ok ht l o

def bring (J : Court) (x : Cfg) (l r : List (Vid × Nat)) : Cfg :=
  { x with top := brought J.A.tab.types x.tab x.top l, out := brought J.A.tab.types x.tab x.out r }

theorem bring_good (H : Fair J K) {l r : List (Vid × Nat)} {c : Nat} {i o : Bool} (h : Good K (bring J x l r) c i o) : Good K x c i o := by
  intro φ f fs g n m sh
  refine h φ f fs g n m ?_
  unfold bring
  rw [← H.a]
  obtain ⟨t1, t2, t3⟩ := brought_ok sh.fit l sh.top
  have s2 := sh.moveTop (h' := brought K.A.tab.types x.tab x.top l) (f' := f) ⟨sh.fit, fun _ _ => rfl, Nat.le_refl _, t1, t2, t3⟩ rfl rfl
  obtain ⟨o1, o2, o3⟩ := brought_ok sh.fit r sh.out
  exact s2.moveOut (h' := brought K.A.tab.types x.tab x.out r) (g' := g) ⟨sh.fit, fun _ _ => rfl, Nat.le_refl _, o1, o2, o3⟩ rfl

def selfRun (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option Tm :=
  match op, as with
  | .total o, [a, b] => if a.same b && T.types.plain (.total o) ty tys && isBool T.types ty then (says o .eq true).map .bool else none
  | _, _ => none

def selfRule : Rule where
  run := selfRun
  sound _ h := by
    unfold selfRun at h
    split at h
    · rename_i o a b
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, isBool, beq_iff_eq] at hc
        rw [Option.map_eq_some_iff] at h
        obtain ⟨c, hc', rfl⟩ := h
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        rw [Tm.same_eq h1, got_plain h2 rfl]
        simp only [runScalar, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, Tm.eval]
        rw [says_run (w := true) (c := c) (by rw [ord_self]; exact hc') (fun _ => (level_self _).1) h3]
      · cases h
    · cases h

end Ir.Scalar

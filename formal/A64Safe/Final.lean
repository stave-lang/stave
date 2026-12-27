import A64Safe.Run

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

def noted (sk : List Nat) : Bool := sk.all fun c => decide (3 ≤ numOf c)

def inRange (n : Nat) (ps : List Prog) : Bool := ps.all fun p => (jumps p).all fun j => decide (j.1 < n)

def certified (u : Fn) (ps : List Prog) (c : Cfg) : Bool :=
  decide ((quests u ps).map Q.strip = ps) && passes c (quests u ps) && decide (c.ps = u.heads.map Head.params)

variable {u : Fn} {ps : List Prog} {C : Calls} {c : Cfg}

theorem noted_no {sk : List Nat} (h : noted sk = true) {y : Why} {pc : Nat} (h1 : sk.contains (code y pc) = true) (h2 : y.num < 3) : False := by
  unfold noted at h
  rw [List.all_eq_true] at h
  have h3 := h _ (List.contains_iff_mem.1 h1)
  rw [decide_eq_true_eq] at h3
  unfold numOf code at h3
  omega

theorem params_at (h : c.ps = u.heads.map Head.params) (h0 : 0 < c.ps.length) : c.ps[0]? = some (paramsAt u 0) := by
  rw [h] at h0 ⊢
  rw [List.length_map] at h0
  unfold paramsAt
  rw [List.getElem?_map]
  cases hh : u.heads[0]? with
  | none => rw [List.getElem?_eq_none_iff] at hh; omega
  | some t => rfl

theorem quiet (hc : certified u ps c = true) (hC : CallsOk c C) (k : Nat) (as : List Val) (hw : as.map Val.wd = paramsAt u 0) :
    iterQ (rw := u.sig.ret) c.sk.contains (quests u ps) C k 0 as noMem = .error .fuel ∨
      Fin c.sk.contains (iterQ (rw := u.sig.ret) c.sk.contains (quests u ps) C k 0 as noMem) := by
  simp only [certified, Bool.and_eq_true, decide_eq_true_eq] at hc
  have h0 := hc.1.2
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq] at h0
  obtain ⟨ws, I, h1, h2, h3⟩ := first_ok hc.1.2 (as := as) (by rw [hw, params_at hc.2 h0.1.1])
  exact never hC hc.1.2 k h1 h2 h3

theorem finishes (hc : certified u ps c = true) (hC : CallsOk c C) (ht : c.term = true) (as : List Val) (hw : as.map Val.wd = paramsAt u 0) :
    ∃ k, Fin c.sk.contains (iterQ (rw := u.sig.ret) c.sk.contains (quests u ps) C k 0 as noMem) := by
  simp only [certified, Bool.and_eq_true, decide_eq_true_eq] at hc
  have h0 := hc.1.2
  simp only [passes, Bool.and_eq_true, decide_eq_true_eq] at h0
  obtain ⟨ws, I, h1, h2, h3⟩ := first_ok hc.1.2 (as := as) (by rw [hw, params_at hc.2 h0.1.1])
  exact ends hC hc.1.2 ht _ rfl h1 h2 h3

theorem strict_ok (hc : certified u ps c = true) (hC : CallsOk c C) (ht : c.term = true) (hn : noted c.sk = true) (as : List Val)
    (hw : as.map Val.wd = paramsAt u 0) :
    ∃ k r, iterQ (rw := u.sig.ret) c.sk.contains (quests u ps) C k 0 as noMem = .ok r := by
  obtain ⟨k, ⟨r, h⟩ | ⟨y, pc, _, h1, h2⟩⟩ := finishes hc hC ht as hw
  · exact ⟨k, r, h⟩
  · exact (noted_no hn h1 h2).elim

theorem iter_eqs {F : Blocks u.sig.ret} (hu : u.check ps = true) (hi : inRange u.heads.length ps = true) (he : Eqs u ps C F) (k : Nat) :
    ∀ (h : Nat) (as : List Val) (m : Mem) (r : BitVec u.sig.ret.bits), h < u.heads.length → as.map Val.wd = paramsAt u h →
      iter u ps C k h as m = some r → F h as m = some r := by
  induction k with
  | zero => intro h as m r _ _ e; cases e
  | succ k ih =>
    intro h as m r hh hw e
    rw [he h as m hh hw]
    rcases run_shape (rw := u.sig.ret) C (A64Run.body ps h) as.length (envOf as) m with ⟨x, h1⟩ | ⟨h', as', m', h1, h2⟩
    · exact (h1 _).trans ((h1 _).symm.trans e)
    · have h3 := jumps_ok hu hh h1
      have h4 : h' < u.heads.length := by
        unfold inRange at hi
        rw [List.all_eq_true] at hi
        by_cases hp : h < ps.length
        · have hm : A64Run.body ps h ∈ ps := by
            unfold A64Run.body
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
            exact List.getElem_mem hp
          have := hi _ hm
          rw [List.all_eq_true] at this
          exact of_decide_eq_true (this _ h1)
        · have hb : A64Run.body ps h = .ret (.lit 0) := by
            unfold A64Run.body
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
          rw [hb] at h1
          cases h1
      exact (h2 _).trans (ih h' as' m' r h4 h3 ((h2 _).symm.trans e))

theorem total_of {F : Blocks u.sig.ret} (hu : u.check ps = true) (hi : inRange u.heads.length ps = true) (he : Eqs u ps C F)
    (hc : certified u ps c = true) (hC : CallsOk c C) (ht : c.term = true) (hn : noted c.sk = true) (as : List Val)
    (hw : as.map Val.wd = paramsAt u 0) : ∃ r, F 0 as noMem = some r := by
  obtain ⟨k, r, h⟩ := strict_ok hc hC ht hn as hw
  have hq : (quests u ps).map Q.strip = ps := by
    simp only [certified, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1
  have h0 : 0 < u.heads.length := by
    obtain ⟨h1, _⟩ := shape_ok (check_ok hu).1
    rcases Nat.eq_zero_or_pos u.heads.length with h | h
    · rw [List.length_eq_zero_iff] at h; rw [h] at h1; cases h1
    · exact h
  exact ⟨r, iter_eqs hu hi he k 0 as noMem r h0 hw (iter_ok hq k 0 as noMem r h)⟩

theorem calls_none {l : List (Option (List Width × Width))} (h : c.cs = l) (hl : l.all Option.isNone = true) : CallsOk c C := by
  intro g ws w hg
  rw [h] at hg
  rw [List.all_eq_true] at hl
  have := hl _ (List.mem_of_getElem? hg)
  cases this

def CallOk (C : Calls) (g : Nat) : Option (List Width × Width) → Prop
  | none => True
  | some (ws, w) => AllArgs ws fun as => ∃ v, C.p w g as = some v

def CallList (C : Calls) : List (Option (List Width × Width)) → Nat → Prop
  | [], _ => True
  | o :: l, g => CallOk C g o ∧ CallList C l (g + 1)

theorem calls_of (h : CallList C c.cs 0) : CallsOk c C := by
  have key : ∀ (l : List (Option (List Width × Width))) (j : Nat), CallList C l j → ∀ g o, l[g]? = some o → CallOk C (j + g) o := by
    intro l
    induction l with
    | nil => intro j _ g o hg; cases hg
    | cons a t ih =>
      intro j h g o hg
      cases g with
      | zero => cases hg; exact h.1
      | succ g =>
        have := ih (j + 1) h.2 g o hg
        rwa [show j + 1 + g = j + (g + 1) by omega] at this
  intro g ws w hg as hw
  have := key _ 0 h g _ hg
  rw [Nat.zero_add] at this
  exact AllArgs.use (P := fun as => ∃ v, C.p w g as = some v) this hw

end A64Safe

#print axioms A64Safe.quiet
#print axioms A64Safe.strict_ok
#print axioms A64Safe.total_of

namespace A64Safe

open A64 A64Run

def progsOf (u : Fn) : List Prog :=
  (List.range u.heads.length).map fun h => match u.block h with
    | .ok p => p
    | .error _ => .ret (.lit 0)

def Strict (u : Fn) (ps : List Prog) (C : Calls) (sk : List Nat) (as : List Val) : Prop :=
  ∃ k r, iterQ (rw := u.sig.ret) sk.contains (quests u ps) C k 0 as noMem = .ok r

def Guarded (u : Fn) (ps : List Prog) (C : Calls) (sk : List Nat) (as : List Val) : Prop :=
  ∀ k, iterQ (rw := u.sig.ret) sk.contains (quests u ps) C k 0 as noMem = .error .fuel ∨
    Fin sk.contains (iterQ (rw := u.sig.ret) sk.contains (quests u ps) C k 0 as noMem)

def Ends (u : Fn) (ps : List Prog) (C : Calls) (sk : List Nat) (as : List Val) : Prop :=
  ∃ k, Fin sk.contains (iterQ (rw := u.sig.ret) sk.contains (quests u ps) C k 0 as noMem)

def Shows (u : Fn) (ps : List Prog) (C : Calls) (y : Why) (pc : Nat) (as : List Val) : Prop :=
  ∃ k, iterQ (rw := u.sig.ret) (fun c => hidden c && c != code y pc) (quests u ps) C k 0 as noMem = .error (.at y pc)

def isStop {rw : Width} (y : Why) (pc : Nat) : Out rw → Bool
  | .error (.at z q) => decide (z = y ∧ q = pc)
  | _ => false

theorem shows_of {u : Fn} {ps : List Prog} {C : Calls} {y : Why} {pc : Nat} {as : List Val} (k : Nat)
    (h : isStop y pc (iterQ (rw := u.sig.ret) (fun c => hidden c && c != code y pc) (quests u ps) C k 0 as noMem) = true) :
    Shows u ps C y pc as := by
  refine ⟨k, ?_⟩
  generalize iterQ (rw := u.sig.ret) (fun c => hidden c && c != code y pc) (quests u ps) C k 0 as noMem = x at h
  unfold isStop at h
  split at h
  · rw [decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · cases h

theorem strict_all {u : Fn} {ps : List Prog} {C : Calls} {c : Cfg} (hc : certified u ps c = true) (hC : CallsOk c C)
    (ht : (c.term && noted c.sk) = true) : AllArgs (paramsAt u 0) (Strict u ps C c.sk) := by
  rw [Bool.and_eq_true] at ht
  have key : ∀ (ws : List Width) (P : List Val → Prop), (∀ as, as.map Val.wd = ws → P as) → AllArgs ws P := by
    intro ws
    induction ws with
    | nil => exact fun P h => h [] rfl
    | cons w ws ih =>
      intro P h
      cases w
      · exact fun v => ih _ fun as ha => h _ (by rw [List.map_cons, ha]; rfl)
      · exact fun v => ih _ fun as ha => h _ (by rw [List.map_cons, ha]; rfl)
  exact key _ _ fun as hw => strict_ok hc hC ht.1 ht.2 as hw

theorem ends_all {u : Fn} {ps : List Prog} {C : Calls} {c : Cfg} (hc : certified u ps c = true) (hC : CallsOk c C) (ht : c.term = true) :
    ∀ as, as.map Val.wd = paramsAt u 0 → Ends u ps C c.sk as :=
  fun as hw => finishes hc hC ht as hw

theorem guarded_all {u : Fn} {ps : List Prog} {C : Calls} {c : Cfg} (hc : certified u ps c = true) (hC : CallsOk c C) :
    ∀ as, as.map Val.wd = paramsAt u 0 → Guarded u ps C c.sk as :=
  fun as hw k => quiet hc hC k as hw

end A64Safe

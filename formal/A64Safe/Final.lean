import A64Safe.Raise

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

def noted (sk : List Nat) : Bool := sk.all fun c => decide (3 ≤ numOf c)

def inRange (n : Nat) (ps : List Prog) : Bool := ps.all fun p => (jumps p).all fun j => decide (j.1 < n)

def widths (u : Fn) (c : Cfg) : List (List Width) :=
  if c.cells = [] then u.heads.map Head.params else u.heads.zipIdx.map fun (t, h) => t.params ++ (c.cellsAt h).map Prod.snd

def certified (u : Fn) (ps : List Prog) (c : Cfg) (a : Asm := {}) (pre : Ask := {}) : Bool :=
  let qs := quests u ps a
  decide (qs.map Q.strip = ps) && (match raised c qs with | some qs => passes c qs pre | none => false) && decide (c.ps = widths u c)

variable {a : Asm} {pre : Ask} {u : Fn} {ps : List Prog} {C : Calls} {c : Cfg}

theorem inside_nil (as : List Val) : meets as {} = true := by cases as <;> rfl

theorem noted_no {sk : List Nat} (h : noted sk = true) {y : Why} {pc : Nat} (h1 : sk.contains (code y pc) = true) (h2 : y.num < 3) : False := by
  unfold noted at h
  rw [List.all_eq_true] at h
  have h3 := h _ (List.contains_iff_mem.1 h1)
  rw [decide_eq_true_eq] at h3
  unfold numOf code at h3
  omega

theorem params_at (h : c.ps = widths u c) (h1 : c.cells = [] ∨ c.cellsAt 0 = []) (h0 : 0 < c.ps.length) : c.ps[0]? = some (paramsAt u 0) := by
  have h2 : 0 < u.heads.length := by
    rw [h] at h0
    unfold widths at h0
    split at h0
    · rwa [List.length_map] at h0
    · rwa [List.length_map, List.length_zipIdx] at h0
  obtain ⟨t, ht⟩ : ∃ t, u.heads[0]? = some t := ⟨_, List.getElem?_eq_getElem h2⟩
  have h3 : paramsAt u 0 = t.params := by unfold paramsAt; rw [ht]
  rw [h, h3]
  unfold widths
  split
  · rw [List.getElem?_map, ht]; rfl
  · rename_i hc
    rw [List.getElem?_map, List.getElem?_zipIdx, ht]
    show some (t.params ++ (c.cellsAt 0).map Prod.snd) = _
    rw [h1.resolve_left hc, List.map_nil, List.append_nil]

theorem opened (hc : certified u ps c a pre = true) : ∃ qs, raised c (quests u ps a) = some qs ∧ passes c qs pre = true ∧ c.ps[0]? = some (paramsAt u 0) := by
  simp only [certified, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨_, h1⟩, h2⟩ := hc
  split at h1
  · rename_i qs hq
    have h0 := h1
    simp only [passes, Bool.and_eq_true, decide_eq_true_eq] at h0
    refine ⟨qs, hq, h1, params_at h2 ?_ h0.1.1⟩
    unfold raised at hq
    split at hq
    · rename_i h; exact .inl h
    · split at hq
      · rename_i h; exact .inr h
      · cases hq
  · cases h1

theorem quiet_in (hc : certified u ps c a pre = true) (hC : CallsOk c C) (k : Nat) (as : List Val) (hw : as.map Val.wd = paramsAt u 0) (hi : meets as pre = true) :
    iterQ (rw := u.sig.ret) c.sk.contains (quests u ps a) C k 0 as noMem = .error .fuel ∨
      Fin c.sk.contains (iterQ (rw := u.sig.ret) c.sk.contains (quests u ps a) C k 0 as noMem) := by
  obtain ⟨qs, hq, hp, h0⟩ := opened hc
  obtain ⟨ws, I, h1, h2, h3⟩ := first_ok hp (as := as) (by rw [hw, h0]) hi
  have h4 := never (rw := u.sig.ret) hC hp k h1 h2 h3
  rw [raised_iter hq k (by rw [hw, h0]) h4]
  exact h4

theorem finishes_in (hc : certified u ps c a pre = true) (hC : CallsOk c C) (ht : c.term = true) (as : List Val) (hw : as.map Val.wd = paramsAt u 0) (hi : meets as pre = true) :
    ∃ k, Fin c.sk.contains (iterQ (rw := u.sig.ret) c.sk.contains (quests u ps a) C k 0 as noMem) := by
  obtain ⟨qs, hq, hp, h0⟩ := opened hc
  obtain ⟨ws, I, h1, h2, h3⟩ := first_ok hp (as := as) (by rw [hw, h0]) hi
  obtain ⟨k, h4⟩ := ends (rw := u.sig.ret) hC hp ht _ rfl h1 h2 h3
  refine ⟨k, ?_⟩
  rw [raised_iter hq k (by rw [hw, h0]) (.inr h4)]
  exact h4

theorem strict_in (hc : certified u ps c a pre = true) (hC : CallsOk c C) (ht : c.term = true) (hn : noted c.sk = true) (as : List Val)
    (hw : as.map Val.wd = paramsAt u 0) (hi : meets as pre = true) :
    ∃ k r, iterQ (rw := u.sig.ret) c.sk.contains (quests u ps a) C k 0 as noMem = .ok r := by
  obtain ⟨k, ⟨r, h⟩ | ⟨y, pc, _, h1, h2⟩⟩ := finishes_in hc hC ht as hw hi
  · exact ⟨k, r, h⟩
  · exact (noted_no hn h1 h2).elim

theorem quiet (hc : certified u ps c a = true) (hC : CallsOk c C) (k : Nat) (as : List Val) (hw : as.map Val.wd = paramsAt u 0) :
    iterQ (rw := u.sig.ret) c.sk.contains (quests u ps a) C k 0 as noMem = .error .fuel ∨
      Fin c.sk.contains (iterQ (rw := u.sig.ret) c.sk.contains (quests u ps a) C k 0 as noMem) :=
  quiet_in hc hC k as hw (inside_nil as)

theorem finishes (hc : certified u ps c a = true) (hC : CallsOk c C) (ht : c.term = true) (as : List Val) (hw : as.map Val.wd = paramsAt u 0) :
    ∃ k, Fin c.sk.contains (iterQ (rw := u.sig.ret) c.sk.contains (quests u ps a) C k 0 as noMem) :=
  finishes_in hc hC ht as hw (inside_nil as)

theorem strict_ok (hc : certified u ps c a = true) (hC : CallsOk c C) (ht : c.term = true) (hn : noted c.sk = true) (as : List Val)
    (hw : as.map Val.wd = paramsAt u 0) :
    ∃ k r, iterQ (rw := u.sig.ret) c.sk.contains (quests u ps a) C k 0 as noMem = .ok r :=
  strict_in hc hC ht hn as hw (inside_nil as)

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
    (hc : certified u ps c a = true) (hC : CallsOk c C) (ht : c.term = true) (hn : noted c.sk = true) (as : List Val)
    (hw : as.map Val.wd = paramsAt u 0) : ∃ r, F 0 as noMem = some r := by
  obtain ⟨k, r, h⟩ := strict_ok hc hC ht hn as hw
  have hq : (quests u ps a).map Q.strip = ps := by
    simp only [certified, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.1
  have h0 : 0 < u.heads.length := by
    obtain ⟨h1, _⟩ := shape_ok (check_ok hu).1
    rcases Nat.eq_zero_or_pos u.heads.length with h | h
    · rw [List.length_eq_zero_iff] at h; rw [h] at h1; cases h1
    · exact h
  exact ⟨r, iter_eqs hu hi he k 0 as noMem r h0 hw (iter_ok hq k 0 as noMem r h)⟩

theorem floats_none : FloatsOk noCalls := fun _ _ _ => rfl

theorem calls_none {l : List (Option (List Width × Width))} (hf : FloatsOk C) (h : c.cs = l) (hl : l.all Option.isNone = true) : CallsOk c C := by
  refine ⟨hf, ?_⟩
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

theorem calls_of (hf : FloatsOk C) (h : CallList C c.cs 0) : CallsOk c C := by
  refine ⟨hf, ?_⟩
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
  (List.range u.heads.length).map fun h => match (if u.blobs.isEmpty then u.block h else u.blockRo h) with
    | .ok p => p
    | .error _ => .ret (.lit 0)

def Strict (u : Fn) (ps : List Prog) (C : Calls) (sk : List Nat) (as : List Val) (a : Asm := {}) : Prop :=
  ∃ k r, iterQ (rw := u.sig.ret) sk.contains (quests u ps a) C k 0 as noMem = .ok r

def Guarded (u : Fn) (ps : List Prog) (C : Calls) (sk : List Nat) (as : List Val) (a : Asm := {}) : Prop :=
  ∀ k, iterQ (rw := u.sig.ret) sk.contains (quests u ps a) C k 0 as noMem = .error .fuel ∨
    Fin sk.contains (iterQ (rw := u.sig.ret) sk.contains (quests u ps a) C k 0 as noMem)

def Ends (u : Fn) (ps : List Prog) (C : Calls) (sk : List Nat) (as : List Val) (a : Asm := {}) : Prop :=
  ∃ k, Fin sk.contains (iterQ (rw := u.sig.ret) sk.contains (quests u ps a) C k 0 as noMem)

def Shows (u : Fn) (ps : List Prog) (C : Calls) (y : Why) (pc : Nat) (as : List Val) (a : Asm := {}) : Prop :=
  ∃ k, iterQ (rw := u.sig.ret) (fun c => hidden c && c != code y pc) (quests u ps a) C k 0 as noMem = .error (.at y pc)

def isStop {rw : Width} (y : Why) (pc : Nat) : Out rw → Bool
  | .error (.at z q) => decide (z = y ∧ q = pc)
  | _ => false

theorem shows_of {a : Asm} {u : Fn} {ps : List Prog} {C : Calls} {y : Why} {pc : Nat} {as : List Val} (k : Nat)
    (h : isStop y pc (iterQ (rw := u.sig.ret) (fun c => hidden c && c != code y pc) (quests u ps a) C k 0 as noMem) = true) :
    Shows u ps C y pc as a := by
  refine ⟨k, ?_⟩
  generalize iterQ (rw := u.sig.ret) (fun c => hidden c && c != code y pc) (quests u ps a) C k 0 as noMem = x at h
  unfold isStop at h
  split at h
  · rw [decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  · cases h

theorem strict_all {a : Asm} {u : Fn} {ps : List Prog} {C : Calls} {c : Cfg} (hc : certified u ps c a = true) (hC : CallsOk c C)
    (ht : (c.term && noted c.sk) = true) : AllArgs (paramsAt u 0) (fun as => Strict u ps C c.sk as a) := by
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

theorem ends_all {a : Asm} {u : Fn} {ps : List Prog} {C : Calls} {c : Cfg} (hc : certified u ps c a = true) (hC : CallsOk c C) (ht : c.term = true) :
    ∀ as, as.map Val.wd = paramsAt u 0 → Ends u ps C c.sk as a :=
  fun as hw => finishes hc hC ht as hw

theorem guarded_all {a : Asm} {u : Fn} {ps : List Prog} {C : Calls} {c : Cfg} (hc : certified u ps c a = true) (hC : CallsOk c C) :
    ∀ as, as.map Val.wd = paramsAt u 0 → Guarded u ps C c.sk as a :=
  fun as hw k => quiet hc hC k as hw

def Within (u : Fn) (ps : List Prog) (C : Calls) (sk : List Nat) (pre : Ask) (a : Asm := {}) : Prop :=
  ∀ as, as.map Val.wd = paramsAt u 0 → meets as pre = true → Guarded u ps C sk as a

def EndsWithin (u : Fn) (ps : List Prog) (C : Calls) (sk : List Nat) (pre : Ask) (a : Asm := {}) : Prop :=
  ∀ as, as.map Val.wd = paramsAt u 0 → meets as pre = true → Ends u ps C sk as a

theorem within_of {u : Fn} {ps : List Prog} {C : Calls} {c : Cfg} {a : Asm} {pre : Ask} (hc : certified u ps c a pre = true) (hC : CallsOk c C) :
    Within u ps C c.sk pre a :=
  fun as hw hi k => quiet_in hc hC k as hw hi

theorem ends_within_of {u : Fn} {ps : List Prog} {C : Calls} {c : Cfg} {a : Asm} {pre : Ask} (hc : certified u ps c a pre = true) (hC : CallsOk c C)
    (ht : c.term = true) : EndsWithin u ps C c.sk pre a :=
  fun as hw hi => finishes_in hc hC ht as hw hi

theorem calls_same {C : Calls} {c d : Cfg} (hC : CallsOk c C) (h : d.cs = c.cs) : CallsOk d C := by
  unfold CallsOk at hC ⊢
  rw [h]
  exact hC

end A64Safe

#print axioms A64Safe.within_of
#print axioms A64Safe.ends_within_of

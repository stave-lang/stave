import A64Safe.ChkOnce
import A64Safe.KnowEnd

set_option autoImplicit false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false

namespace A64Safe.Chk

open A64 A64Run

def trapIn (g : Nat) (as : List (Width × E)) : Option Nat := if g < outBase then none else trapOf as

def hushP : Prog → Prog
  | .ret e => .ret e
  | .bind w r k => .bind w r (hushP k)
  | .ite c t e => .ite c (hushP t) (hushP e)
  | .jump h as => .jump h as
  | .callT w g as k => .callT w g as (hushP k)
  | .callP w g as k => match trapIn g as with
    | some _ => .ret (.lit 0)
    | none => .callP w g as (hushP k)
  | .load w o k => .load w o (hushP k)
  | .store w z o v k => .store w z o v (hushP k)
  | .loadN h o k => .loadN h o (hushP k)
  | .storeN h z o v k => .storeN h z o v (hushP k)

def trapsP : Prog → List Nat
  | .ret _ | .jump _ _ => []
  | .ite _ t e => trapsP t ++ trapsP e
  | .callP _ g as k => match trapIn g as with
    | some pc => [pc]
    | none => trapsP k
  | .bind _ _ k | .callT _ _ _ k | .load _ _ k | .store _ _ _ _ k | .loadN _ _ k | .storeN _ _ _ _ k => trapsP k

def hush (bs : List Blk) : List Blk := bs.map fun b => ⟨b.moves, hushP b.body⟩

def trapsOf (bs : List Blk) : List Nat := bs.flatMap fun b => trapsP b.body

theorem hush_at (bs : List Blk) (h : Nat) : blockAt (hush bs) h = ⟨(blockAt bs h).moves, hushP (blockAt bs h).body⟩ := by
  unfold blockAt hush
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bs[h]? <;> rfl

theorem trap_at {bs : List Blk} {h pc : Nat} (hp : pc ∈ trapsP (blockAt bs h).body) : pc ∈ trapsOf bs := by
  unfold blockAt at hp
  rw [List.getD_eq_getElem?_getD] at hp
  cases e : bs[h]? with
  | none => rw [e] at hp; cases hp
  | some b =>
    rw [e] at hp
    exact List.mem_flatMap.2 ⟨b, List.mem_of_getElem? e, hp⟩

theorem trapIn_some {g pc : Nat} {as : List (Width × E)} (h : trapIn g as = some pc) : ¬ g < outBase ∧ as = [(.w, .lit 0), (.x, .lit pc)] := by
  unfold trapIn at h
  split at h
  · cases h
  · rename_i hg
    refine ⟨hg, ?_⟩
    unfold trapOf at h
    split at h
    · cases h; rfl
    · cases h

theorem trap_none {C : Calls} {M : Mem} {ρ : Env} {w : Width} {g pc : Nat} {as : List (Width × E)} (h : trapIn g as = some pc) :
    (C.on M).p w g (argVals ρ as) = none ∧ ¬ g < outBase ∧ askedPc as = pc := by
  obtain ⟨h1, rfl⟩ := trapIn_some h
  refine ⟨?_, h1, rfl⟩
  show (if g < outBase then _ else _) = _
  rw [ite_eq_right h1]
  rfl

theorem hush_go {rw : Width} {C : Calls} {M : Mem} (b : Prog) : ∀ (n : Nat) (ρ : Env) (m : Mem),
    (hushP b).go (rw := rw) (C.on M) n ρ m = b.go (C.on M) n ρ m ∨ ∃ pc ∈ trapsP b, b.go (rw := rw) (C.on M) n ρ m = .error (.outside pc) := by
  induction b with
  | ret e => exact fun _ _ _ => .inl rfl
  | bind w r k ih => exact fun n ρ m => ih _ _ _
  | ite c t e iht ihe =>
    intro n ρ m
    simp only [hushP, trapsP, Prog.go]
    split
    · exact (iht n ρ m).imp id fun ⟨pc, h, h'⟩ => ⟨pc, List.mem_append_left _ h, h'⟩
    · exact (ihe n ρ m).imp id fun ⟨pc, h, h'⟩ => ⟨pc, List.mem_append_right _ h, h'⟩
  | jump h as => exact fun _ _ _ => .inl rfl
  | callT w g as k ih => exact fun n ρ m => ih _ _ _
  | callP w g as k ih =>
    intro n ρ m
    unfold hushP trapsP
    split
    · rename_i pc h
      obtain ⟨h1, h2, h3⟩ := trap_none (C := C) (M := M) (ρ := ρ) (w := w) h
      refine .inr ⟨pc, List.mem_singleton.2 rfl, ?_⟩
      simp only [Prog.go, h1, h3]
      rw [ite_eq_right h2]
    · simp only [Prog.go]
      split
      · exact ih _ _ _
      · exact .inl rfl
  | load w o k ih =>
    intro n ρ m
    simp only [hushP, trapsP, Prog.go]
    split
    · exact ih _ _ _
    · exact .inl rfl
  | store w z o v k ih =>
    intro n ρ m
    simp only [hushP, trapsP, Prog.go]
    split
    · exact ih _ _ _
    · exact .inl rfl
  | loadN hf o k ih =>
    intro n ρ m
    simp only [hushP, trapsP, Prog.go]
    split
    · exact ih _ _ _
    · exact .inl rfl
  | storeN hf z o v k ih =>
    intro n ρ m
    simp only [hushP, trapsP, Prog.go]
    split
    · exact ih _ _ _
    · exact .inl rfl

theorem hush_outer {rw : Width} {C : Calls} {bs : List Blk} (k : Nat) : ∀ (h : Nat) (as : List Val) (m M : Mem) (ans : List Answer) (hp : HeapB),
    outer rw C (hush bs) k h as m M ans hp = outer rw C bs k h as m M ans hp ∨ ∃ pc ∈ trapsOf bs, outer rw C bs k h as m M ans hp = .error (.outside pc) := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ => .inl rfl
  | succ k ih =>
    intro h as m M ans hp
    unfold outer
    rw [hush_at]
    dsimp only
    split
    · exact .inl rfl
    · rename_i q _
      rcases hush_go (rw := rw) (C := C) (M := q.M) (blockAt bs h).body q.n q.ρ q.z with e | ⟨pc, h1, h2⟩
      · rw [e]
        split
        · exact .inl rfl
        · exact .inl rfl
        · exact ih _ _ _ _ _ _
      · refine .inr ⟨pc, trap_at h1, ?_⟩
        rw [h2]

theorem calm_in {rw : Width} {bs : List Blk} {k h : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {hp : HeapB}
    (h1 : ∀ pc ∈ trapsOf bs, outer rw noCalls bs k h as m M ans hp ≠ .error (.outside pc))
    (h2 : ∀ pc, outer rw noCalls (hush bs) k h as m M ans hp ≠ .error (.outside pc)) : ∀ pc, outer rw noCalls bs k h as m M ans hp ≠ .error (.outside pc) := by
  intro pc he
  rcases hush_outer (rw := rw) (C := noCalls) (bs := bs) k h as m M ans hp with e | ⟨pc', h3, h4⟩
  · exact h2 pc (e.trans he)
  · exact h1 pc' h3 h4

def Low (lo hi : Nat) (B : Bufs) : Prop := ∀ b ∈ B, 0 < b.2 → lo ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ hi

theorem low_nil (lo hi : Nat) : Low lo hi [] := fun _ h => nomatch h

theorem low_cons {lo hi : Nat} {b : BitVec 64 × Nat} {B : Bufs} (h : 0 < b.2 → lo ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ hi) (h' : Low lo hi B) : Low lo hi (b :: B) := by
  intro x hx
  cases hx with
  | head => exact h
  | tail _ hx => exact h' x hx

def nearAll (lo hi : Nat) (L : List Want) : Bool := decide (hi < 2 ^ 64) && L.all fun x => x.a && decide (x.lo ≤ lo ∧ hi ≤ x.hi ∧ x.hi < 2 ^ 64)

theorem in_low {lo hi n : Nat} {a : BitVec 64} {B : Bufs} (hl : Low lo hi B) (hh : hi < 2 ^ 64) (hn : 0 < n) (h : InBufs n a B) : lo ≤ a.toNat ∧ a.toNat ≤ hi := by
  induction B with
  | nil => cases h
  | cons b t ih =>
    rcases h with h | h
    · obtain ⟨h1, h2⟩ := hl b List.mem_cons_self (by omega)
      have h3 : a.toNat = b.1.toNat + (a - b.1).toNat := unwrap (by omega)
      omega
    · exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) h

theorem bytes_pos (mw : MemWidth) : 0 < mw.bytes := by cases mw <;> decide

theorem reach_ok {lo hi : Nat} {L : List Want} (hL : nearAll lo hi L = true) {pc : Nat} {e : E} {ρ : Env} (h : lo ≤ (e.ev ρ .x).toNat ∧ (e.ev ρ .x).toNat ≤ hi) :
    (reachC L pc e).ev ρ = true := by
  unfold reachC
  split
  · rename_i x hx
    have h1 := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 hL).2 x (List.mem_of_find?_eq_some hx))).2
    obtain ⟨h1, h2, h3⟩ := of_decide_eq_true h1
    have h4 : ((E.lit x.lo).ev ρ .x).toNat = x.lo := Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans h1 (Nat.le_trans h.1 h.2)) (of_decide_eq_true (Bool.and_eq_true_iff.1 hL).1))
    have h5 : ((E.lit x.hi).ev ρ .x).toNat = x.hi := Nat.mod_eq_of_lt h3
    refine (cnd_iff ρ _).1 ⟨?_, ?_⟩
    · show ((E.lit x.lo).ev ρ .x).toNat ≤ _
      rw [h4]; exact Nat.le_trans h1 h.1
    · show _ ≤ ((E.lit x.hi).ev ρ .x).toNat
      rw [h5]; exact Nat.le_trans h.2 h2
  · rfl

theorem want_ok {lo hi : Nat} {L : List Want} (hL : nearAll lo hi L = true) (w : Width) (pc n : Nat) (ρ : Env) : (wantC L w pc n).ev ρ = true := by
  unfold wantC
  split
  · rename_i x hx
    have h1 := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 hL).2 x (List.mem_of_find?_eq_some hx))).1
    have h2 := List.find?_some hx
    simp only [h1] at h2
    cases h2
  · rfl

section

variable {rw : Width} {B : Bufs} {F : Fields} {Z : Zeros} {I : Nat → List Val → Prop} {L : List Want} {lo hi : Nat}

theorem moves_step {K : Nat → Env → Prop} (a : Move) (t : List Move) {q q' : Now} (hc : Covers B q.M) (hF : FieldsHold F q.M) (hZ : ZerosHold Z q.M)
    (h : MovesP B K (a :: t) q.n q.ρ F Z) (hr : a.run q = .ok q') : MovesP B K t q'.n q'.ρ F Z ∧ Covers B q'.M ∧ FieldsHold F q'.M ∧ ZerosHold Z q'.M := by
  have h' : MovesP B (fun n ρ => MovesP B K t n ρ F Z) [a] q.n q.ρ F Z := by
    cases a with
    | ask pc g =>
      unfold MovesP at h ⊢
      split at h
      · exact h
      · exact h.elim
    | _ => exact h
  rcases moves_ok_all (ans := q.ans) (z := q.z) (hp := q.hp) [a] hc hF hZ h' with ⟨q1, h1, h2⟩ | ⟨e, h1, _⟩
  · have h3 : runs [a] q = .ok q1 := h1
    unfold runs at h3
    rw [hr] at h3
    cases h3
    exact h2
  · have h3 : runs [a] q = .error e := h1
    unfold runs at h3
    rw [hr] at h3
    cases h3

theorem moves_heed (hL : nearAll lo hi L = true) (hl : Low lo hi B) {K : Nat → Env → Prop} (l : List Move) : ∀ {q : Now}, Covers B q.M → FieldsHold F q.M → ZerosHold Z q.M →
    MovesP B K l q.n q.ρ F Z → heedM L l q := by
  have hh := of_decide_eq_true (Bool.and_eq_true_iff.1 hL).1
  induction l with
  | nil => exact fun _ _ _ _ => trivial
  | cons a t ih =>
    intro q hc hF hZ h
    unfold heedM
    split
    · rename_i q' hr
      obtain ⟨h1, h2, h3, h4⟩ := moves_step a t hc hF hZ h hr
      refine ⟨?_, ih h2 h3 h4 h1⟩
      cases a with
      | load pc l a => exact ⟨reach_ok hL (in_low hl hh (bytes_pos _) h.1), want_ok hL _ _ _ _⟩
      | store pc mw a w v => exact reach_ok hL (in_low hl hh (bytes_pos _) h.1)
      | ask pc g => exact want_ok hL _ _ _ _
      | deal pc g D up as => exact want_ok hL _ _ _ _
      | _ => trivial
    · trivial

theorem body_heed (hL : nearAll lo hi L = true) (hl : Low lo hi B) {M : Mem} (hc : Covers B M) (hF : FieldsHold F M) (hZ : ZerosHold Z M) (p : Prog) :
    ∀ {n : Nat} {ρ : Env} {m : Mem}, BodyP B I (hushP p) n ρ F Z → heedB L (noCalls.on M) p n ρ m := by
  have hh := of_decide_eq_true (Bool.and_eq_true_iff.1 hL).1
  induction p with
  | ret e => exact fun _ => trivial
  | bind w r k ih => exact fun {n ρ m} h => ih (rhs_use (h (r.ev ρ w)))
  | ite c t f iht ihf =>
    intro n ρ m h
    unfold heedB
    split
    · rename_i hc; exact iht (h.1 ((cnd_iff ρ c).2 hc))
    · rename_i hc; exact ihf (h.2 (cnd_not ρ c (Bool.eq_false_iff.2 hc)))
  | jump h as => exact fun _ => trivial
  | callT w g as k ih => exact fun h => ih (h _)
  | callP w g as k ih =>
    intro n ρ m h
    unfold heedB
    unfold hushP at h
    split at h
    · rename_i pc ht
      rw [(trap_none (C := noCalls) (M := M) (ρ := ρ) (w := w) ht).1]
      trivial
    · rename_i ht
      clear ht
      unfold BodyP at h
      split at h
      · rename_i hg
        have hg : g < outBase := Nat.le_of_ble_eq_true hg
        have h1 (vs : List Val) : (noCalls.on M).p w g vs = none := ite_eq_left hg
        rw [h1]
        trivial
      · rename_i a t hg
        have hg : ¬ g < outBase := fun hh => by
          have : Nat.blt g outBase = true := Nat.ble_eq_true_of_le hh
          rw [this] at hg
          exact Bool.noConfusion hg
        generalize hl' : pullOf w (g - outBase) = l at h
        obtain ⟨h1, h2⟩ := h
        obtain ⟨v, h3, h4⟩ := pull_some hc l w h1
        have h5 : (noCalls.on M).p w g (argVals ρ ((.x, a) :: t)) = some v := by
          show (if g < outBase then _ else _) = _
          rw [ite_eq_right hg]
          show ((pullOf w (g - outBase)).raw _ _).map _ = _
          rw [hl']
          exact h3
        rw [h5]
        exact ⟨reach_ok hL (in_low hl hh (bytes_pos _) h1), want_ok hL _ _ _ _,
          ih (loadZero_use hZ h3 (fits_use (loadField_use hF h3 (h2 v)) h4))⟩
      · cases h
  | load w off k ih =>
    intro n ρ m h
    unfold heedB
    split
    · exact ih (h _)
    · trivial
  | store w size off v k ih =>
    intro n ρ m h
    unfold heedB
    split
    · exact ih h
    · trivial
  | loadN hf off k ih =>
    intro n ρ m h
    unfold heedB
    split
    · rename_i v hv; exact ih (h v (ldN_lt hv))
    · trivial
  | storeN hf size off v k ih =>
    intro n ρ m h
    unfold heedB
    split
    · exact ih h
    · trivial

theorem stays_heed {bs : List Blk} (hL : nearAll lo hi L = true) (hl : Low lo hi B) (hb : ∀ h as, I h as → BlkP B I (blockAt (hush bs) h) as F Z) (k : Nat) :
    ∀ {h : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {hp : HeapB}, I h as → Covers B M → FieldsHold F M → ZerosHold Z M → Heeds rw L bs k h as m M ans hp := by
  induction k with
  | zero => exact fun _ _ _ _ => trivial
  | succ k ih =>
    intro h as m M ans hp hi hc hF hZ
    have hb1 := hb h as hi
    rw [hush_at] at hb1
    unfold Heeds
    refine ⟨moves_heed (q := ⟨as.length, envOf as, M, ans, m, hp⟩) hL hl _ hc hF hZ hb1, ?_⟩
    split
    · trivial
    · rename_i q hr
      rcases moves_ok_all (ans := ans) (z := m) (hp := hp) _ hc hF hZ hb1 with ⟨q1, h1, h2, h3, h4, h7⟩ | ⟨e, h1, _⟩
      · rw [show runs (blockAt bs h).moves ⟨as.length, envOf as, M, ans, m, hp⟩ = .ok q1 from h1] at hr
        cases hr
        refine ⟨body_heed hL hl h3 h4 h7 _ h2, ?_⟩
        split
        · rename_i h' as' m' he
          rcases hush_go (rw := rw) (C := noCalls) (M := q.M) (blockAt bs h).body q.n q.ρ q.z with e | ⟨pc, _, h5⟩
          · rw [he] at e
            rcases body_ok_all (rw := rw) (C := noCalls) (m := q.z) h3 h4 h7 _ h2 with ⟨r, h5⟩ | ⟨h'', as'', m'', h5, h6⟩ | h5
            · rw [show (hushP (blockAt bs h).body).go (rw := rw) (noCalls.on q.M) q.n q.ρ q.z = _ from h5] at e; cases e
            · rw [show (hushP (blockAt bs h).body).go (rw := rw) (noCalls.on q.M) q.n q.ρ q.z = _ from h5] at e
              cases e
              exact ih h6 h3 h4 h7
            · rw [show (hushP (blockAt bs h).body).go (rw := rw) (noCalls.on q.M) q.n q.ρ q.z = _ from h5] at e; cases e
          · rw [he] at h5; cases h5
        · trivial
      · rw [show runs (blockAt bs h).moves ⟨as.length, envOf as, M, ans, m, hp⟩ = .error e from h1] at hr
        cases hr

end

def Quiet (rw : Width) (bs : List Blk) (ws : List Width) (pre : Ask) (L : List Want) : Prop :=
  ∀ k (as : List Val) M ans, as.map Val.wd = ws → meets as pre = true → Heeds rw L bs k 0 as noMem M ans → ∀ pc ∈ trapsOf bs, outer rw noCalls bs k 0 as noMem M ans ≠ .error (.outside pc)

theorem quiet_like {rw : Width} {c : Cfg} {P : List Nat} {z : Nat} {bs bs' : List Blk} {pre : Ask} {L : List Want} {ws : List Width}
    (hl : Like rw L ws.length bs' bs) (hk : clean c P z bs' pre L = true) (hps : c.ps[0]? = some ws) (ht : ((trapsOf bs).all fun pc => P.contains pc) = true) :
    Quiet rw bs ws pre L := by
  intro k as M ans hw hi hd pc hpc
  have e0 : as.length = ws.length := by rw [← hw, List.length_map]
  rw [← hl.run k _ noMem M ans e0]
  exact never_trap hk hi (hw ▸ hps) k M ans (hl.heed k _ noMem M ans e0 hd) (List.contains_iff_mem.1 (List.all_eq_true.1 ht pc hpc))

theorem quiet_of {rw : Width} {c : Cfg} {P : List Nat} {z : Nat} {bs : List Blk} {pre : Ask} {L : List Want} {ws : List Width}
    (hk : clean c P z bs pre L = true) (hps : c.ps[0]? = some ws) (ht : ((trapsOf bs).all fun pc => P.contains pc) = true) : Quiet rw bs ws pre L :=
  quiet_like (bs' := bs) ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ h => h⟩ hk hps ht

section

variable {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {B : Bufs} {F : Fields} {Z : Zeros}
  {I : Nat → List Val → Prop} {s : State} {as : List Val} {M : Mem} {L : List Want} {pre : Ask} {ws : List Width} {lo hi : Nat}

theorem calm_all (hq : Quiet o.u.sig.ret bs ws pre L) (hw : as.map Val.wd = ws) (hm : meets as pre = true) (hL : nearAll lo hi L = true) (hl : Low lo hi B)
    (hb : ∀ h as, I h as → BlkP B I (blockAt (hush bs) h) as F Z) (h0 : I 0 as) (hB : Covers B M) (hF : FieldsHold F M) (hZ : ZerosHold Z M) (k : Nat)
    (ans : List Answer) : ∀ pc, outer o.u.sig.ret noCalls bs k 0 as noMem M ans ≠ .error (.outside pc) :=
  calm_in (hq k as M ans hw hm (stays_heed hL hl hb k h0 hB hF hZ)) (stays_in_all hb k h0 hB hF hZ)

theorem calm_deal (hq : Quiet o.u.sig.ret bs ws pre L) (hws : as.map Val.wd = ws) (hm : meets as pre = true) (hL : nearAll lo hi L = true) (hl : Low lo hi B)
    (hc : o.check bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt (hush bs) h) as F Z) (h0 : I 0 as) (hB : Covers B M) (hF : FieldsHold F M) (hZ : ZerosHold Z M)
    (hs : Strange img base callee o M s) (k : Nat) : ∃ ans, Heard o.u base s ans ∧ Fine o bs s as M k ans := by
  obtain ⟨ans, _, ha, h⟩ := calls_out hc hpl (none_ok hn) noCalls_float hp hw ha hM hs k
  exact ⟨ans, ha, calm_all hq hws hm hL hl hb h0 hB hF hZ k ans, h⟩

theorem calm_deal_g {gs : List (BitVec 64)} (hq : Quiet o.u.sig.ret bs ws pre L) (hws : (as ++ gs.map Val.x).map Val.wd = ws) (hm : meets (as ++ gs.map Val.x) pre = true)
    (hL : nearAll lo hi L = true) (hl : Low lo hi B) (hc : o.checkG bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt (hush bs) h) as F Z) (h0 : I 0 (as ++ gs.map Val.x)) (hB : Covers B M) (hF : FieldsHold F M)
    (hZ : ZerosHold Z M) (hs : Strange img base callee o M s) (k : Nat) : ∃ ans, Heard o.u base s ans ∧ FineG o bs s as gs M k ans := by
  obtain ⟨ans, _, ha, h⟩ := calls_out_g hc hpl (none_ok hn) noCalls_float hp hw ha hM hs k
  exact ⟨ans, ha, calm_all hq hws hm hL hl hb h0 hB hF hZ k ans, h⟩

theorem calm_zeros (hq : Quiet o.u.sig.ret bs ws pre L) (hws : as.map Val.wd = ws) (hm : meets as pre = true) (hL : nearAll lo hi L = true) (hl : Low lo hi B)
    (hc : o.check bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt (hush bs) h) as F Z) (h0 : I 0 as) (hB : Covers B M) (hF : FieldsHold F M) (hZ : ZerosHold Z M)
    (k : Nat) (hy : dry bs = true := by kernel_rfl) : Fine o bs s as M k [] :=
  ⟨calm_all hq hws hm hL hl hb h0 hB hF hZ k [], by
    rw [loose_plain hf]
    exact calls_plain hc hf hy hpl (none_ok hn) noCalls_float hp hw ha hM k⟩

theorem calm_zeros_g {gs : List (BitVec 64)} (hq : Quiet o.u.sig.ret bs ws pre L) (hws : (as ++ gs.map Val.x).map Val.wd = ws) (hm : meets (as ++ gs.map Val.x) pre = true)
    (hL : nearAll lo hi L = true) (hl : Low lo hi B) (hc : o.checkG bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt (hush bs) h) as F Z) (h0 : I 0 (as ++ gs.map Val.x)) (hB : Covers B M) (hF : FieldsHold F M)
    (hZ : ZerosHold Z M) (k : Nat) (hy : dry bs = true := by kernel_rfl) : FineG o bs s as gs M k [] :=
  ⟨calm_all hq hws hm hL hl hb h0 hB hF hZ k [], by
    rw [loose_plain hf]
    exact calls_plain_g hc hf hy hpl (none_ok hn) noCalls_float hp hw ha hM k⟩

theorem calm_plain (hq : Quiet o.u.sig.ret bs ws pre L) (hws : as.map Val.wd = ws) (hm : meets as pre = true) (hL : nearAll lo hi L = true) (hl : Low lo hi B)
    (hc : o.check bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt (hush bs) h) as) (h0 : I 0 as) (hB : Covers B M) (k : Nat)
    (hy : dry bs = true := by kernel_rfl) : Fine o bs s as M k [] :=
  calm_zeros hq hws hm hL hl hc hf hn hpl hp hw ha hM hb h0 hB no_fields no_zeros k hy

theorem calm_plain_g {gs : List (BitVec 64)} (hq : Quiet o.u.sig.ret bs ws pre L) (hws : (as ++ gs.map Val.x).map Val.wd = ws) (hm : meets (as ++ gs.map Val.x) pre = true)
    (hL : nearAll lo hi L = true) (hl : Low lo hi B) (hc : o.checkG bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt (hush bs) h) as) (h0 : I 0 (as ++ gs.map Val.x)) (hB : Covers B M) (k : Nat)
    (hy : dry bs = true := by kernel_rfl) : FineG o bs s as gs M k [] :=
  calm_zeros_g hq hws hm hL hl hc hf hn hpl hp hw ha hM hb h0 hB no_fields no_zeros k hy

theorem calm_plain_fields (hq : Quiet o.u.sig.ret bs ws pre L) (hws : as.map Val.wd = ws) (hm : meets as pre = true) (hL : nearAll lo hi L = true) (hl : Low lo hi B)
    (hc : o.check bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt (hush bs) h) as F) (h0 : I 0 as) (hB : Covers B M) (hF : FieldsHold F M) (k : Nat)
    (hy : dry bs = true := by kernel_rfl) : Fine o bs s as M k [] :=
  calm_zeros hq hws hm hL hl hc hf hn hpl hp hw ha hM hb h0 hB hF no_zeros k hy

theorem calm_plain_fields_g {gs : List (BitVec 64)} (hq : Quiet o.u.sig.ret bs ws pre L) (hws : (as ++ gs.map Val.x).map Val.wd = ws)
    (hm : meets (as ++ gs.map Val.x) pre = true) (hL : nearAll lo hi L = true) (hl : Low lo hi B) (hc : o.checkG bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt (hush bs) h) as F) (h0 : I 0 (as ++ gs.map Val.x)) (hB : Covers B M) (hF : FieldsHold F M) (k : Nat)
    (hy : dry bs = true := by kernel_rfl) : FineG o bs s as gs M k [] :=
  calm_zeros_g hq hws hm hL hl hc hf hn hpl hp hw ha hM hb h0 hB hF no_zeros k hy

theorem calm_ask (hq : Quiet o.u.sig.ret bs ws pre L) (hws : as.map Val.wd = ws) (hm : meets as pre = true) (hL : nearAll lo hi L = true) (hl : Low lo hi B)
    (hc : o.check bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt (hush bs) h) as) (h0 : I 0 as) (hB : Covers B M) (hs : Strange img base callee o M s) (k : Nat) :
    ∃ ans, Heard o.u base s ans ∧ Fine o bs s as M k ans :=
  calm_deal hq hws hm hL hl hc hn hpl hp hw ha hM hb h0 hB no_fields no_zeros hs k

theorem calm_ask_g {gs : List (BitVec 64)} (hq : Quiet o.u.sig.ret bs ws pre L) (hws : (as ++ gs.map Val.x).map Val.wd = ws) (hm : meets (as ++ gs.map Val.x) pre = true)
    (hL : nearAll lo hi L = true) (hl : Low lo hi B) (hc : o.checkG bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkP B I (blockAt (hush bs) h) as) (h0 : I 0 (as ++ gs.map Val.x)) (hB : Covers B M) (hs : Strange img base callee o M s) (k : Nat) :
    ∃ ans, Heard o.u base s ans ∧ FineG o bs s as gs M k ans :=
  calm_deal_g hq hws hm hL hl hc hn hpl hp hw ha hM hb h0 hB no_fields no_zeros hs k

end

end A64Safe.Chk

#print axioms A64Safe.Chk.quiet_like
#print axioms A64Safe.Chk.calm_deal
#print axioms A64Safe.Chk.calm_deal_g
#print axioms A64Safe.Chk.calm_zeros
#print axioms A64Safe.Chk.calm_zeros_g

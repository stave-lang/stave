import A64Safe.ChkCopy

set_option autoImplicit false

namespace A64Safe.Chk

open A64 A64Run

structure Read where
  w : Width
  g : Nat
  a : E
  i : Nat
  deriving DecidableEq

def Read.is (w : Width) (g : Nat) (a : E) (x : Read) : Bool := decide (x.w = w ∧ x.g = g ∧ x.a = a)

def noted (S : List Read) (n : Nat) (w : Width) (g : Nat) (as : List (Width × E)) : List Read := match as with
  | (.x, a) :: _ => if outBase ≤ g ∧ ebelow n a = true then ⟨w, g, a, n⟩ :: S else S
  | _ => S

def known (S : List Read) (w : Width) (g : Nat) (as : List (Width × E)) : Option Read := match as with
  | (.x, a) :: _ => if outBase ≤ g then S.find? (Read.is w g a) else none
  | _ => none

def once (S : List Read) (n : Nat) (keep : Bool) : Prog → Prog
  | .ret e => .ret e
  | .bind w r k => .bind w r (once S (n + 1) false k)
  | .ite c t e => .ite c (once S n false t) (once S n false e)
  | .jump h as => .jump h as
  | .callT w g as k => .callT w g as (once S (n + 1) false k)
  | .callP w g as k => match keep, known S w g as with
    | false, some x => .bind w (.val (.var w x.i)) (once S (n + 1) (decide (spotB as k ≠ askedPc as)) k)
    | _, _ => .callP w g as (once (noted S n w g as) (n + 1) (decide (spotB as k ≠ askedPc as)) k)
  | .load w o k => .load w o (once S (n + 1) false k)
  | .store w z o v k => .store w z o v (once S n false k)
  | .loadN h o k => .loadN h o (once S (n + 1) false k)
  | .storeN h z o v k => .storeN h z o v (once S n false k)

def Known (S : List Read) (C : Calls) (n : Nat) (ρ : Env) : Prop :=
  ∀ x ∈ S, x.i < n ∧ ebelow n x.a = true ∧ outBase ≤ x.g ∧ ∀ t, C.p x.w x.g (.x (x.a.ev ρ .x) :: t) = some ((E.var x.w x.i).ev ρ x.w)

theorem ebelow_up {n k : Nat} (h : n ≤ k) (e : E) : ebelow n e = true → ebelow k e = true := by
  induction e with
  | var w i => intro h1; exact decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h1) h)
  | _ => simp_all [ebelow]

theorem Known.set {S : List Read} {C : Calls} {n : Nat} {ρ : Env} (h : Known S C n ρ) (v : Val) : Known S C (n + 1) (ρ.set n v) := by
  intro x hx
  obtain ⟨h1, h2, h3, h4⟩ := h x hx
  have ha : Agree n (ρ.set n v) ρ := (Agree.set (fun _ _ => rfl)).1
  refine ⟨by omega, ebelow_up (by omega) _ h2, h3, fun t => ?_⟩
  rw [ev_agree ha x.a h2, ev_agree ha (.var x.w x.i) (decide_eq_true h1)]
  exact h4 t

theorem known_ok {S : List Read} {C : Calls} {n : Nat} {ρ : Env} (h : Known S C n ρ) {w : Width} {g : Nat} {as : List (Width × E)} {x : Read}
    (e : known S w g as = some x) : x.i < n ∧ C.p w g (argVals ρ as) = some ((E.var w x.i).ev ρ w) := by
  unfold known at e
  split at e
  · rename_i a t
    split at e
    · have h1 := h x (List.mem_of_find?_eq_some e)
      have h0 : Read.is w g a x = true := List.find?_some e
      have h2 : x.w = w ∧ x.g = g ∧ x.a = a := of_decide_eq_true h0
      obtain ⟨rfl, rfl, rfl⟩ := h2
      exact ⟨h1.1, h1.2.2.2 _⟩
    · cases e
  · cases e

def Plain (C : Calls) : Prop := ∀ (w : Width) (g : Nat) (a : BitVec 64) (t u : List Val), outBase ≤ g → C.p w g (.x a :: t) = C.p w g (.x a :: u)

theorem on_plain (C : Calls) (M : Mem) : Plain (C.on M) := by
  intro w g a t u h
  unfold Calls.on
  dsimp only
  rw [ite_eq_right (Nat.not_lt.2 h), ite_eq_right (Nat.not_lt.2 h)]

theorem noted_ok {S : List Read} {C : Calls} {n : Nat} {ρ : Env} (hC : Plain C) (h : Known S C n ρ) {w : Width} {g : Nat} {as : List (Width × E)} {v : BitVec w.bits}
    (e : C.p w g (argVals ρ as) = some v) : Known (noted S n w g as) C (n + 1) (ρ.set n (Val.mk w v)) := by
  unfold noted
  split
  · rename_i a t
    split
    · rename_i hg
      intro x hx
      cases hx with
      | head =>
        have ha : Agree n (ρ.set n (Val.mk w v)) ρ := (Agree.set (fun _ _ => rfl)).1
        refine ⟨Nat.lt_succ_self _, ebelow_up (Nat.le_succ _) _ hg.2, hg.1, fun t' => ?_⟩
        show C.p w g (.x (a.ev (ρ.set n (Val.mk w v)) .x) :: t') = _
        rw [ev_agree ha a hg.2, mk_of_get]
        exact (hC w g _ t' (argVals ρ t) hg.1).trans e
      | tail _ hx => exact h.set _ x hx
    · exact h.set _
  · exact h.set _

theorem once_spot {S : List Read} {n : Nat} {keep : Bool} (as : List (Width × E)) (b : Prog) (h : spotB as b ≠ askedPc as → keep = true) :
    spotB as (once S n keep b) = spotB as b := by
  cases b with
  | callP w g bs k =>
    unfold once
    split
    · have h1 : spotB as (.callP w g bs k) = askedPc as := Classical.byContradiction fun hn => by cases h hn
      rw [h1]; rfl
    · rfl
  | _ => rfl

theorem once_go {rw : Width} {C : Calls} (hC : Plain C) (b : Prog) : ∀ (S : List Read) (n : Nat) (keep : Bool) (ρ : Env) (m : Mem), Known S C n ρ →
    (once S n keep b).go (rw := rw) C n ρ m = b.go C n ρ m := by
  induction b with
  | ret e => exact fun _ _ _ _ _ _ => rfl
  | bind w r k ih => exact fun S n _ ρ m h => ih _ _ _ _ _ (h.set _)
  | ite c t e iht ihe =>
    intro S n _ ρ m h
    simp only [once, Prog.go, iht _ _ _ _ _ h, ihe _ _ _ _ _ h]
  | jump h as => exact fun _ _ _ _ _ _ => rfl
  | callT w g as k ih => exact fun S n _ ρ m h => ih _ _ _ _ _ (h.set _)
  | callP w g as k ih =>
    intro S n keep ρ m h
    unfold once
    split
    · rename_i x e
      have h1 := (known_ok h e).2
      simp only [Prog.go, h1]
      exact ih _ _ _ _ _ (h.set _)
    · simp only [Prog.go]
      split
      · rename_i v e
        exact ih _ _ _ _ _ (noted_ok hC h e)
      · rfl
  | load w o k ih =>
    intro S n _ ρ m h
    simp only [once, Prog.go]
    split
    · exact ih _ _ _ _ _ (h.set _)
    · rfl
  | store w z o v k ih =>
    intro S n _ ρ m h
    simp only [once, Prog.go]
    split
    · exact ih _ _ _ _ _ h
    · rfl
  | loadN hf o k ih =>
    intro S n _ ρ m h
    simp only [once, Prog.go]
    split
    · exact ih _ _ _ _ _ (h.set _)
    · rfl
  | storeN hf z o v k ih =>
    intro S n _ ρ m h
    simp only [once, Prog.go]
    split
    · exact ih _ _ _ _ _ h
    · rfl

theorem once_heed {L : List Want} {C : Calls} (hC : Plain C) (b : Prog) : ∀ (S : List Read) (n : Nat) (keep : Bool) (ρ : Env) (m : Mem), Known S C n ρ →
    heedB L C b n ρ m → heedB L C (once S n keep b) n ρ m := by
  induction b with
  | ret e => exact fun _ _ _ _ _ _ h => h
  | bind w r k ih => exact fun S n _ ρ m h => ih _ _ _ _ _ (h.set _)
  | ite c t e iht ihe =>
    intro S n _ ρ m h
    simp only [once, heedB]
    split
    · exact iht _ _ _ _ _ h
    · exact ihe _ _ _ _ _ h
  | jump h as => exact fun _ _ _ _ _ _ h => h
  | callT w g as k ih => exact fun S n _ ρ m h => ih _ _ _ _ _ (h.set _)
  | callP w g as k ih =>
    intro S n keep ρ m h hd
    unfold once
    split
    · rename_i x e
      have h1 := (known_ok h e).2
      simp only [heedB, h1] at hd
      exact ih _ _ _ _ _ (h.set _) hd.2.2
    · simp only [heedB] at hd ⊢
      split
      · rename_i v e
        rw [e] at hd
        refine ⟨hd.1, ?_, ih _ _ _ _ _ (noted_ok hC h e) hd.2.2⟩
        rw [once_spot as k fun hn => decide_eq_true hn]
        exact hd.2.1
      · trivial
  | load w o k ih =>
    intro S n _ ρ m h
    simp only [once, heedB]
    split
    · exact ih _ _ _ _ _ (h.set _)
    · exact id
  | store w z o v k ih =>
    intro S n _ ρ m h
    simp only [once, heedB]
    split
    · exact ih _ _ _ _ _ h
    · exact id
  | loadN hf o k ih =>
    intro S n _ ρ m h
    simp only [once, heedB]
    split
    · exact ih _ _ _ _ _ (h.set _)
    · exact id
  | storeN hf z o v k ih =>
    intro S n _ ρ m h
    simp only [once, heedB]
    split
    · exact ih _ _ _ _ _ h
    · exact id

def grow : List Move → Nat
  | [] => 0
  | .store .. :: t => grow t
  | .live .. :: t => grow t
  | .ask .. :: t => 2 + grow t
  | .deal .. :: t => 2 + grow t
  | _ :: t => 1 + grow t

theorem runs_grow (l : List Move) : ∀ {q q' : Now}, runs l q = .ok q' → q'.n = q.n + grow l := by
  induction l with
  | nil => intro q q' h; cases h; rfl
  | cons a t ih =>
    intro q q' h
    unfold runs at h
    split at h
    · rename_i q1 h1
      have h2 := ih h
      cases a <;> simp only [Move.run] at h1 <;> (repeat' split at h1) <;> cases h1 <;> simp only [grow] at h2 ⊢ <;> omega
    · cases h

def lands (ns : List Nat) : Prog → Bool
  | .ret _ => true
  | .jump h as => decide (ns[h]? = some as.length)
  | .ite _ t e => lands ns t && lands ns e
  | .bind _ _ k | .callT _ _ _ k | .callP _ _ _ k | .load _ _ k | .store _ _ _ _ k | .loadN _ _ k | .storeN _ _ _ _ k => lands ns k

theorem lands_go {rw : Width} {ns : List Nat} {C : Calls} (b : Prog) : ∀ (n : Nat) (ρ : Env) (m : Mem) {h : Nat} {as : List Val} {m' : Mem}, lands ns b = true →
    b.go (rw := rw) C n ρ m = .ok (.jump h as m') → ns[h]? = some as.length := by
  induction b with
  | ret e => intro n ρ m h as m' _ e; cases e
  | bind w r k ih => exact fun n ρ m _ _ _ hl e => ih _ _ _ hl e
  | ite c t e iht ihe =>
    intro n ρ m h as m' hl e
    simp only [lands, Bool.and_eq_true] at hl
    simp only [Prog.go] at e
    split at e
    · exact iht _ _ _ hl.1 e
    · exact ihe _ _ _ hl.2 e
  | jump h as =>
    intro n ρ m h' as' m' hl e
    cases e
    have := of_decide_eq_true hl
    rw [this]
    unfold argVals
    rw [List.length_map]
  | callT w g as k ih => exact fun n ρ m _ _ _ hl e => ih _ _ _ hl e
  | callP w g as k ih =>
    intro n ρ m h as' m' hl e
    simp only [Prog.go] at e
    split at e
    · exact ih _ _ _ hl e
    · cases e
  | load w o k ih =>
    intro n ρ m h as' m' hl e
    simp only [Prog.go] at e
    split at e
    · exact ih _ _ _ hl e
    · cases e
  | store w z o v k ih =>
    intro n ρ m h as' m' hl e
    simp only [Prog.go] at e
    split at e
    · exact ih _ _ _ hl e
    · cases e
  | loadN hf o k ih =>
    intro n ρ m h as' m' hl e
    simp only [Prog.go] at e
    split at e
    · exact ih _ _ _ hl e
    · cases e
  | storeN hf z o v k ih =>
    intro n ρ m h as' m' hl e
    simp only [Prog.go] at e
    split at e
    · exact ih _ _ _ hl e
    · cases e

def onces (ns : List Nat) (bs : List Blk) : List Blk := bs.zipIdx.map fun (b, h) => ⟨b.moves, once [] (ns.getD h 0 + grow b.moves) false b.body⟩

theorem onces_at (ns : List Nat) (bs : List Blk) (h : Nat) :
    blockAt (onces ns bs) h = ⟨(blockAt bs h).moves, once [] (ns.getD h 0 + grow (blockAt bs h).moves) false (blockAt bs h).body⟩ := by
  unfold blockAt onces
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx]
  cases bs[h]? <;> simp [once]

structure Like (rw : Width) (L : List Want) (N : Nat) (bs' bs : List Blk) : Prop where
  run : ∀ k (as : List Val) m M ans, as.length = N → outer rw noCalls bs' k 0 as m M ans = outer rw noCalls bs k 0 as m M ans
  heed : ∀ k (as : List Val) m M ans, as.length = N → Heeds rw L bs k 0 as m M ans → Heeds rw L bs' k 0 as m M ans

theorem Like.trans {rw : Width} {L : List Want} {N : Nat} {a b c : List Blk} (h : Like rw L N a b) (h' : Like rw L N b c) : Like rw L N a c :=
  ⟨fun k as m M ans e => (h.run k as m M ans e).trans (h'.run k as m M ans e), fun k as m M ans e x => h.heed k as m M ans e (h'.heed k as m M ans e x)⟩

theorem like_copy {rw : Width} {L : List Want} {N : Nat} {tw : List (Nat × List Nat)} {bs : List Blk} (ht : copies tw bs = true) : Like rw L N (clone tw bs) bs := by
  have h0 : back tw bs 0 = 0 := by
    unfold copies at ht
    rw [Bool.and_eq_true] at ht
    exact of_decide_eq_true ht.1
  refine ⟨fun k as m M ans _ => ?_, fun k as m M ans _ h => ?_⟩
  · rw [clone_outer ht, h0]
  · rw [clone_heeds ht, h0]; exact h

def fitting (ns : List Nat) (bs : List Blk) : Bool := bs.all fun b => lands ns b.body

theorem fitting_at {ns : List Nat} {bs : List Blk} (h : fitting ns bs = true) (k : Nat) : lands ns (blockAt bs k).body = true := by
  unfold blockAt
  rw [List.getD_eq_getElem?_getD]
  cases e : bs[k]? with
  | none => rfl
  | some b => exact List.all_eq_true.1 h b (List.mem_of_getElem? e)

theorem onces_same {rw : Width} {L : List Want} {ns : List Nat} {bs : List Blk} (hf : fitting ns bs = true) (k : Nat) :
    ∀ (h : Nat) (as : List Val) (m M : Mem) (ans : List Answer) (hp : HeapB), ns[h]? = some as.length →
      outer rw noCalls (onces ns bs) k h as m M ans hp = outer rw noCalls bs k h as m M ans hp ∧
      (Heeds rw L bs k h as m M ans hp → Heeds rw L (onces ns bs) k h as m M ans hp) := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ => ⟨rfl, id⟩
  | succ k ih =>
    intro h as m M ans hp hn
    unfold outer Heeds
    rw [onces_at]
    dsimp only
    cases hr : runs (blockAt bs h).moves ⟨as.length, envOf as, M, ans, m, hp⟩ with
    | error e => exact ⟨rfl, id⟩
    | ok q =>
      have e1 := runs_grow _ hr
      have e2 : ns.getD h 0 + grow (blockAt bs h).moves = q.n := by
        rw [List.getD_eq_getElem?_getD, hn, e1]
        rfl
      have hk : Known [] (noCalls.on q.M) q.n q.ρ := fun _ hx => by cases hx
      have hpl := on_plain noCalls q.M
      dsimp only
      rw [e2, once_go hpl _ _ _ _ _ _ hk]
      have hh := once_heed (L := L) hpl (blockAt bs h).body [] q.n false q.ρ q.z hk
      have hl := fun {h' as' m'} => lands_go (rw := rw) (C := noCalls.on q.M) (blockAt bs h).body q.n q.ρ q.z (h := h') (as := as') (m' := m') (fitting_at hf h)
      generalize (blockAt bs h).body.go (rw := rw) (noCalls.on q.M) q.n q.ρ q.z = r at hl ⊢
      match r with
      | .error _ => exact ⟨rfl, fun x => ⟨x.1, hh x.2.1, x.2.2⟩⟩
      | .ok (.ret _) => exact ⟨rfl, fun x => ⟨x.1, hh x.2.1, x.2.2⟩⟩
      | .ok (.jump h' as' m') =>
        have := ih h' as' m' q.M q.ans q.hp (hl rfl)
        exact ⟨this.1, fun x => ⟨x.1, hh x.2.1, this.2 x.2.2⟩⟩

theorem like_once {rw : Width} {L : List Want} {N : Nat} {ns : List Nat} {bs : List Blk} (hf : fitting ns bs = true) (hn : ns[0]? = some N) :
    Like rw L N (onces ns bs) bs :=
  ⟨fun k as m M ans e => (onces_same (L := L) hf k 0 as m M ans [] (e ▸ hn)).1, fun k as m M ans e => (onces_same hf k 0 as m M ans [] (e ▸ hn)).2⟩

theorem proved_like {o : OFn} {c : Cfg} {P : List Nat} {z : Nat} {bs bs' : List Blk} {pre : Ask} {L : List Want}
    (hl : Like o.u.sig.ret L (o.u.sig.args.length + o.globs.length) bs' bs) (hk : clean c P z bs' pre L = true)
    (hps : c.ps[0]? = some (o.u.sig.args ++ List.replicate o.globs.length .x)) (hc : o.checkG bs = true) (hn : o.u.callees = []) : Proved o bs P pre L := by
  intro img base callee gs s as M hpl hp hw ha hM hs hi k
  obtain ⟨ans, _, ha, h⟩ := calls_out_g hc hpl (none_ok hn) noCalls_float hp hw ha hM hs k
  obtain ⟨data, _, _, hg, _⟩ := hpl
  have e0 : (as ++ gs.map Val.x).length = o.u.sig.args.length + o.globs.length := by
    rw [List.length_append, List.length_map, ← hw, List.length_map, ← hg]
  refine ⟨ans, ha, fun hd pc hpc => ?_, h⟩
  rw [← hl.run k _ noMem M ans e0]
  refine never_trap hk hi ?_ k M ans (hl.heed k _ noMem M ans e0 hd) hpc
  rw [hps, List.map_append, hw, ← hg, checked_on.all_x]

end A64Safe.Chk

#print axioms A64Safe.Chk.proved_like

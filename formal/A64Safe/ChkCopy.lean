import A64Safe.ChkRun

set_option autoImplicit false

namespace A64Safe.Chk

open A64 A64Run

def relab (f : Nat → Nat) : Prog → Prog
  | .ret e => .ret e
  | .bind w r k => .bind w r (relab f k)
  | .ite c t e => .ite c (relab f t) (relab f e)
  | .jump h as => .jump (f h) as
  | .callT w g as k => .callT w g as (relab f k)
  | .callP w g as k => .callP w g as (relab f k)
  | .load w o k => .load w o (relab f k)
  | .store w z o v k => .store w z o v (relab f k)
  | .loadN h o k => .loadN h o (relab f k)
  | .storeN h z o v k => .storeN h z o v (relab f k)

def given : List Nat → Prog → Prog × List Nat
  | l, .ret e => (.ret e, l)
  | l, .bind w r k => let p := given l k; (.bind w r p.1, p.2)
  | l, .ite c t e => let p := given l t; let q := given p.2 e; (.ite c p.1 q.1, q.2)
  | l, .jump _ as => (.jump (l.headD 0) as, l.drop 1)
  | l, .callT w g as k => let p := given l k; (.callT w g as p.1, p.2)
  | l, .callP w g as k => let p := given l k; (.callP w g as p.1, p.2)
  | l, .load w o k => let p := given l k; (.load w o p.1, p.2)
  | l, .store w z o v k => let p := given l k; (.store w z o v p.1, p.2)
  | l, .loadN h o k => let p := given l k; (.loadN h o p.1, p.2)
  | l, .storeN h z o v k => let p := given l k; (.storeN h z o v p.1, p.2)

def clone (tw : List (Nat × List Nat)) (bs : List Blk) : List Blk :=
  tw.map fun t => let b := blockAt bs t.1; ⟨b.moves, (given t.2 b.body).1⟩

def back (tw : List (Nat × List Nat)) (bs : List Blk) (h : Nat) : Nat := (tw[h]?.map Prod.fst).getD bs.length

def copies (tw : List (Nat × List Nat)) (bs : List Blk) : Bool :=
  decide (back tw bs 0 = 0) && tw.all fun t => decide (relab (back tw bs) (given t.2 (blockAt bs t.1).body).1 = (blockAt bs t.1).body)

def moved {rw : Width} (f : Nat → Nat) : Except Halt (Exit rw) → Except Halt (Exit rw)
  | .ok (.jump h as m) => .ok (.jump (f h) as m)
  | r => r

theorem relab_go {rw : Width} (f : Nat → Nat) (C : Calls) (b : Prog) : ∀ (n : Nat) (ρ : Env) (m : Mem),
    (relab f b).go (rw := rw) C n ρ m = moved f (b.go C n ρ m) := by
  induction b with
  | ret e => exact fun _ _ _ => rfl
  | bind w r k ih => exact fun n ρ m => ih _ _ _
  | ite c t e iht ihe =>
    intro n ρ m
    simp only [relab, Prog.go]
    split
    · exact iht _ _ _
    · exact ihe _ _ _
  | jump h as => exact fun _ _ _ => rfl
  | callT w g as k ih => exact fun n ρ m => ih _ _ _
  | callP w g as k ih =>
    intro n ρ m
    simp only [relab, Prog.go]
    split
    · exact ih _ _ _
    · rfl
  | load w o k ih =>
    intro n ρ m
    simp only [relab, Prog.go]
    split
    · exact ih _ _ _
    · rfl
  | store w z o v k ih =>
    intro n ρ m
    simp only [relab, Prog.go]
    split
    · exact ih _ _ _
    · rfl
  | loadN hf o k ih =>
    intro n ρ m
    simp only [relab, Prog.go]
    split
    · exact ih _ _ _
    · rfl
  | storeN hf z o v k ih =>
    intro n ρ m
    simp only [relab, Prog.go]
    split
    · exact ih _ _ _
    · rfl

theorem relab_spot (f : Nat → Nat) (as : List (Width × E)) (b : Prog) : spotB as (relab f b) = spotB as b := by
  cases b <;> rfl

theorem relab_heed (f : Nat → Nat) (L : List Want) (C : Calls) (b : Prog) : ∀ (n : Nat) (ρ : Env) (m : Mem),
    heedB L C (relab f b) n ρ m = heedB L C b n ρ m := by
  induction b with
  | ret e => exact fun _ _ _ => rfl
  | bind w r k ih => exact fun n ρ m => ih _ _ _
  | ite c t e iht ihe => exact fun n ρ m => by simp only [relab, heedB, iht, ihe]
  | jump h as => exact fun _ _ _ => rfl
  | callT w g as k ih => exact fun n ρ m => ih _ _ _
  | callP w g as k ih => exact fun n ρ m => by simp only [relab, heedB, relab_spot, ih]
  | load w o k ih => exact fun n ρ m => by simp only [relab, heedB, ih]
  | store w z o v k ih => exact fun n ρ m => by simp only [relab, heedB, ih]
  | loadN hf o k ih => exact fun n ρ m => by simp only [relab, heedB, ih]
  | storeN hf z o v k ih => exact fun n ρ m => by simp only [relab, heedB, ih]

theorem clone_at {tw : List (Nat × List Nat)} {bs : List Blk} (hc : copies tw bs = true) (h : Nat) :
    (blockAt (clone tw bs) h).moves = (blockAt bs (back tw bs h)).moves ∧
      relab (back tw bs) (blockAt (clone tw bs) h).body = (blockAt bs (back tw bs h)).body := by
  unfold copies at hc
  rw [Bool.and_eq_true, List.all_eq_true] at hc
  cases ht : tw[h]? with
  | none =>
    have e1 : blockAt (clone tw bs) h = ⟨[], .ret (.lit 0)⟩ := by
      unfold blockAt clone
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, ht]
      rfl
    have e2 : back tw bs h = bs.length := by unfold back; rw [ht]; rfl
    have e3 : blockAt bs bs.length = ⟨[], .ret (.lit 0)⟩ := by
      unfold blockAt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_refl _)]
      rfl
    rw [e2, e3, e1]
    exact ⟨rfl, rfl⟩
  | some t =>
    have e1 : blockAt (clone tw bs) h = ⟨(blockAt bs t.1).moves, (given t.2 (blockAt bs t.1).body).1⟩ := by
      show (clone tw bs).getD h _ = _
      unfold clone
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, ht]
      rfl
    have e2 : back tw bs h = t.1 := by unfold back; rw [ht]; rfl
    rw [e1, e2]
    exact ⟨rfl, of_decide_eq_true (hc.2 t (List.mem_of_getElem? ht))⟩

theorem clone_outer {tw : List (Nat × List Nat)} {bs : List Blk} (hc : copies tw bs = true) (rw : Width) (C : Calls) (k : Nat) :
    ∀ (h : Nat) (as : List Val) (m M : Mem) (ans : List Answer) (hp : HeapB),
      outer rw C (clone tw bs) k h as m M ans hp = outer rw C bs k (back tw bs h) as m M ans hp := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ => rfl
  | succ k ih =>
    intro h as m M ans hp
    obtain ⟨h1, h2⟩ := clone_at hc h
    unfold outer
    rw [h1, ← h2]
    split
    · rfl
    · rename_i q _
      rw [relab_go]
      generalize (blockAt (clone tw bs) h).body.go (rw := rw) (C.on q.M) q.n q.ρ q.z = r
      match r with
      | .error _ => rfl
      | .ok (.ret _) => rfl
      | .ok (.jump h' as' m') => exact ih _ _ _ _ _ _

theorem clone_heeds {tw : List (Nat × List Nat)} {bs : List Blk} (hc : copies tw bs = true) (rw : Width) (L : List Want) (k : Nat) :
    ∀ (h : Nat) (as : List Val) (m M : Mem) (ans : List Answer) (hp : HeapB),
      Heeds rw L (clone tw bs) k h as m M ans hp = Heeds rw L bs k (back tw bs h) as m M ans hp := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ => rfl
  | succ k ih =>
    intro h as m M ans hp
    obtain ⟨h1, h2⟩ := clone_at hc h
    unfold Heeds
    rw [h1, ← h2]
    generalize runs (blockAt bs (back tw bs h)).moves ⟨as.length, envOf as, M, ans, m, hp⟩ = s
    match s with
    | .error _ => rfl
    | .ok q =>
      dsimp only
      rw [relab_go, relab_heed]
      generalize (blockAt (clone tw bs) h).body.go (rw := rw) (noCalls.on q.M) q.n q.ρ q.z = r
      match r with
      | .error _ => rfl
      | .ok (.ret _) => rfl
      | .ok (.jump h' as' m') =>
        exact congrArg (fun x => _ ∧ _ ∧ x) (ih _ _ _ _ _ _)

theorem proved_copy {o : OFn} {c : Cfg} {P : List Nat} {z : Nat} {bs : List Blk} {pre : Ask} {L : List Want} {tw : List (Nat × List Nat)}
    (ht : copies tw bs = true) (hk : clean c P z (clone tw bs) pre L = true) (hps : c.ps[0]? = some (o.u.sig.args ++ List.replicate o.globs.length .x))
    (hc : o.checkG bs = true) (hn : o.u.callees = []) : Proved o bs P pre L := by
  intro img base callee gs s as M hpl hp hw ha hM hs hi k
  obtain ⟨ans, _, ha, h⟩ := calls_out_g hc hpl (none_ok hn) noCalls_float hp hw ha hM hs k
  have h0 : back tw bs 0 = 0 := by
    unfold copies at ht
    rw [Bool.and_eq_true] at ht
    exact of_decide_eq_true ht.1
  refine ⟨ans, ha, fun hd pc hpc => ?_, h⟩
  have e1 := clone_heeds ht o.u.sig.ret L k 0 (as ++ gs.map Val.x) noMem M ans []
  have e2 := clone_outer ht o.u.sig.ret noCalls k 0 (as ++ gs.map Val.x) noMem M ans []
  rw [h0] at e1 e2
  rw [← e2]
  refine never_trap hk hi ?_ k M ans (e1 ▸ hd) hpc
  obtain ⟨data, _, _, hg, _⟩ := hpl
  rw [hps, List.map_append, hw, ← hg, checked_on.all_x]

end A64Safe.Chk

#print axioms A64Safe.Chk.proved_copy

import A64Safe.HeapOnce
import A64Safe.ChkCalm

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Chk

open A64 A64Run

section

variable {rw : Width} {P : List Nat} {z : Nat} {c : Cfg} {bs bs' : List Blk} {pre : Ask} {L : List Want}

theorem never_h (hc : clean c P z bs pre L = true) {as : List Val} (hi : meets as pre = true) (hw : c.ps[0]? = some (as.map Val.wd)) (k : Nat) (M : Mem) (ans : List Answer)
    (H : HeapB) (hd : Heeds rw L bs k 0 as noMem M ans H) {pc : Nat} (hp : pc ∈ P) : outer rw noCalls bs k 0 as noMem M ans H ≠ .error (.outside pc) := by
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
          omega) k 0 ws I as [] noMem M ans H e1 e2 hb (by rw [h4]; trivial) (by rw [List.append_nil]; exact e3) hd
      rw [he] at h6
      simp only [tr, List.contains_iff_mem.2 hp, ite_true] at h6
      cases h6

theorem heedB_nil {C : Calls} (p : Prog) : ∀ {n : Nat} {ρ : Env} {m : Mem}, heedB [] C p n ρ m := by
  induction p with
  | ret e => exact trivial
  | jump h as => exact trivial
  | bind w r k ih => exact ih
  | ite c t f iht ihf =>
    intro n ρ m
    unfold heedB
    split
    · exact iht
    · exact ihf
  | callT w g as k ih => exact ih
  | callP w g as k ih =>
    intro n ρ m
    unfold heedB
    split
    · exact ⟨rfl, rfl, ih⟩
    · trivial
  | load w o k ih =>
    intro n ρ m
    unfold heedB
    split
    · exact ih
    · trivial
  | store w z o v k ih =>
    intro n ρ m
    unfold heedB
    split
    · exact ih
    · trivial
  | loadN h o k ih =>
    intro n ρ m
    unfold heedB
    split
    · exact ih
    · trivial
  | storeN h z o v k ih =>
    intro n ρ m
    unfold heedB
    split
    · exact ih
    · trivial

theorem heedM_nil (l : List Move) : ∀ q : Now, heedM [] l q := by
  induction l with
  | nil => exact fun _ => trivial
  | cons a t ih =>
    intro q
    unfold heedM
    split
    · refine ⟨?_, ih _⟩
      cases a with
      | load pc l a => exact ⟨rfl, rfl⟩
      | store pc mw a w v => exact rfl
      | ask pc g => exact rfl
      | deal pc g D up as => exact rfl
      | _ => trivial
    · trivial

theorem heeds_nil (k : Nat) : ∀ {h : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {hp : HeapB}, Heeds rw [] bs k h as m M ans hp := by
  induction k with
  | zero => exact trivial
  | succ k ih =>
    intro h as m M ans hp
    unfold Heeds
    refine ⟨heedM_nil _ _, ?_⟩
    split
    · trivial
    · refine ⟨heedB_nil _, ?_⟩
      split
      · exact ih
      · trivial

structure Alike (rw : Width) (L : List Want) (N : Nat) (bs' bs : List Blk) : Prop where
  run : ∀ k (as : List Val) m M ans (H : HeapB), as.length = N → outer rw noCalls bs' k 0 as m M ans H = outer rw noCalls bs k 0 as m M ans H
  heed : ∀ k (as : List Val) m M ans (H : HeapB), as.length = N → Heeds rw L bs k 0 as m M ans H → Heeds rw L bs' k 0 as m M ans H

theorem Alike.trans {N : Nat} {a b d : List Blk} (h : Alike rw L N a b) (h' : Alike rw L N b d) : Alike rw L N a d :=
  ⟨fun k as m M ans H e => (h.run k as m M ans H e).trans (h'.run k as m M ans H e), fun k as m M ans H e x => h.heed k as m M ans H e (h'.heed k as m M ans H e x)⟩

theorem alike_same {N : Nat} : Alike rw L N bs bs := ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ x => x⟩

theorem alike_copy {N : Nat} {tw : List (Nat × List Nat)} (ht : copies tw bs = true) : Alike rw L N (clone tw bs) bs := by
  have h0 : back tw bs 0 = 0 := by
    unfold copies at ht
    rw [Bool.and_eq_true] at ht
    exact of_decide_eq_true ht.1
  refine ⟨fun k as m M ans H _ => ?_, fun k as m M ans H _ h => ?_⟩
  · rw [clone_outer ht, h0]
  · rw [clone_heeds ht, h0]; exact h

theorem alike_once {N : Nat} {ns : List Nat} (hf : fitting ns bs = true) (hn : ns[0]? = some N) : Alike rw L N (onces ns bs) bs :=
  ⟨fun k as m M ans H e => (onces_same (L := L) hf k 0 as m M ans H (e ▸ hn)).1, fun k as m M ans H e => (onces_same hf k 0 as m M ans H (e ▸ hn)).2⟩

def Silent (rw : Width) (bs : List Blk) (ws : List Width) (pre : Ask) (L : List Want) : Prop :=
  ∀ k (as : List Val) M ans (H : HeapB), as.map Val.wd = ws → meets as pre = true → Heeds rw L bs k 0 as noMem M ans H →
    ∀ pc ∈ trapsOf bs, outer rw noCalls bs k 0 as noMem M ans H ≠ .error (.outside pc)

theorem silent_like {ws : List Width} (hl : Alike rw L ws.length bs' bs) (hk : clean c P z bs' pre L = true) (hps : c.ps[0]? = some ws)
    (ht : ((trapsOf bs).all fun pc => P.contains pc) = true) : Silent rw bs ws pre L := by
  intro k as M ans H hw hi hd pc hpc
  have e0 : as.length = ws.length := by rw [← hw, List.length_map]
  rw [← hl.run k _ noMem M ans H e0]
  exact never_h hk hi (hw ▸ hps) k M ans H (hl.heed k _ noMem M ans H e0 hd) (List.contains_iff_mem.1 (List.all_eq_true.1 ht pc hpc))

end

end A64Safe.Chk

namespace A64Safe.Heap

open A64 A64Run A64Safe
open A64Safe.Chk (Want Heeds Silent hush hushP hush_at hush_go hush_outer trapsOf trap_none trapIn_some onces fitting onces_same onces_calm heeds_nil)

theorem hush_body {rw : Width} {C : Calls} {M : Mem} (b : Prog) : ∀ (n : Nat) (ρ : Env) (m : Mem),
    calmBody rw (C.on M) (hushP b) n ρ m → calmBody rw (C.on M) b n ρ m := by
  induction b with
  | ret e => exact fun _ _ _ x => x
  | bind w r k ih => exact fun _ _ _ x => ⟨x.1, ih _ _ _ x.2⟩
  | ite c t e iht ihe =>
    intro n ρ m x
    refine ⟨x.1, ?_⟩
    have x2 := x.2
    by_cases hc : c.ev ρ = true
    · rw [if_pos hc] at x2 ⊢
      exact iht _ _ _ x2
    · rw [if_neg hc] at x2 ⊢
      exact ihe _ _ _ x2
  | jump h as => exact fun _ _ _ x => x
  | callT w g as k ih => exact fun _ _ _ x => ⟨x.1, ih _ _ _ x.2⟩
  | callP w g as k ih =>
    intro n ρ m x
    unfold hushP at x
    split at x
    · rename_i pc h
      have h1 := (trap_none (C := C) (M := M) (ρ := ρ) (w := w) h).1
      obtain ⟨_, rfl⟩ := trapIn_some h
      refine ⟨trivial, ?_⟩
      rw [h1]
      trivial
    · cases as with
      | nil => exact trivial
      | cons p t =>
        obtain ⟨wa, a⟩ := p
        refine ⟨x.1, ?_⟩
        have x2 := x.2
        cases e : (C.on M).p w g (argVals ρ ((wa, a) :: t)) with
        | none => exact trivial
        | some v =>
          rw [e] at x2
          exact ih _ _ _ x2
  | load w o k ih =>
    intro n ρ m x
    simp only [hushP, calmBody] at x ⊢
    cases e : ldW m (o.ev ρ .x) w with
    | none => trivial
    | some v => rw [e] at x; exact ih _ _ _ x
  | store w z o v k ih =>
    intro n ρ m x
    simp only [hushP, calmBody] at x ⊢
    cases e : stW z m (o.ev ρ .x) w (v.ev ρ w) with
    | none => trivial
    | some m' => rw [e] at x; exact ih _ _ _ x
  | loadN hf o k ih =>
    intro n ρ m x
    simp only [hushP, calmBody] at x ⊢
    cases e : ldN m (o.ev ρ .x) hf with
    | none => trivial
    | some v => rw [e] at x; exact ih _ _ _ x
  | storeN hf z o v k ih =>
    intro n ρ m x
    simp only [hushP, calmBody] at x ⊢
    cases e : stN z m (o.ev ρ .x) hf (v.ev ρ .w) with
    | none => trivial
    | some m' => rw [e] at x; exact ih _ _ _ x

theorem hush_calm {rw : Width} {C : Calls} {bs : List Blk} (k : Nat) : ∀ (h : Nat) (as : List Val) (m M : Mem) (ans : List Answer) (hp : HeapB),
    Calm rw C (hush bs) k h as m M ans hp → Calm rw C bs k h as m M ans hp := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ x => x
  | succ k ih =>
    intro h as m M ans hp x
    unfold Calm at x ⊢
    rw [hush_at] at x
    dsimp only at x
    refine ⟨x.1, ?_⟩
    have x2 := x.2
    cases hr : runs (blockAt bs h).moves ⟨as.length, envOf as, M, ans, m, hp⟩ with
    | error e => trivial
    | ok q =>
      rw [hr] at x2
      dsimp only at x2 ⊢
      refine ⟨hush_body _ _ _ _ x2.1, ?_⟩
      have x3 := x2.2
      rcases hush_go (rw := rw) (C := C) (M := q.M) (blockAt bs h).body q.n q.ρ q.z with e | ⟨pc, _, e⟩
      · rw [e] at x3
        generalize (blockAt bs h).body.go (rw := rw) (C.on q.M) q.n q.ρ q.z = r at x3 ⊢
        revert x3
        match r with
        | .error _ => exact fun _ => trivial
        | .ok (.ret _) => exact fun _ => trivial
        | .ok (.jump h' as' m') => exact fun x3 => ih _ _ _ _ _ _ x3
      · rw [e]
        trivial

structure Hushes (rw : Width) (N : Nat) (bs' bs : List Blk) : Prop where
  run : ∀ k (as : List Val) m M ans (H : HeapB), as.length = N → outer rw noCalls bs' k 0 as m M ans H = outer rw noCalls bs k 0 as m M ans H ∨
    ∃ pc ∈ trapsOf bs, outer rw noCalls bs k 0 as m M ans H = .error (.outside pc)
  calm : ∀ k (as : List Val) m M ans (H : HeapB), as.length = N → Calm rw noCalls bs' k 0 as m M ans H → Calm rw noCalls bs k 0 as m M ans H

theorem hushes {rw : Width} {N : Nat} {bs : List Blk} : Hushes rw N (hush bs) bs :=
  ⟨fun k as m M ans H _ => hush_outer k 0 as m M ans H, fun k as m M ans H _ x => hush_calm k 0 as m M ans H x⟩

theorem hushes_once {rw : Width} {N : Nat} {ns : List Nat} {bs : List Blk} (hf : fitting ns (hush bs) = true) (hn : ns[0]? = some N) :
    Hushes rw N (onces ns (hush bs)) bs :=
  ⟨fun k as m M ans H e => by
    rw [(onces_same (L := []) hf k 0 as m M ans H (e ▸ hn)).1]
    exact hush_outer k 0 as m M ans H, fun k as m M ans H e x => hush_calm k 0 as m M ans H (onces_calm hf k 0 as m M ans H (e ▸ hn) x)⟩

theorem beside {α : Type} {r r' : Except Halt α} {ts : List Nat} (h : r' = r ∨ ∃ pc ∈ ts, r = .error (.outside pc)) (h1 : ∀ pc, r' ≠ .error (.outside pc)) :
    ∀ pc, pc ∉ ts → r ≠ .error (.outside pc) := by
  intro pc hp he
  rcases h with h | ⟨pc', h2, h3⟩
  · exact h1 pc (h.trans he)
  · rw [h3] at he
    cases he
    exact hp h2

def FineC (o : OFn) (bs : List Blk) (L : List Want) (s : State) (as : List Val) (gs : List (BitVec 64)) (M : Mem) (H : HeapB) (k : Nat) (ans : List Answer) : Prop :=
  (∀ pc, pc ∉ trapsOf bs → outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans H ≠ .error (.outside pc)) ∧
  (Heeds o.u.sig.ret L bs k 0 (as ++ gs.map Val.x) noMem M ans H →
    ∀ pc, outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans H ≠ .error (.outside pc)) ∧
  outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans H ≠ .error .asked ∧
  (outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans H = .error .fuel → (runN k s).isSome = true) ∧
  (∀ r M', outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans H = .ok (r, M') →
    ∃ j t, runN j s = some t ∧ ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost (A64Run.Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep o.loose M M' s t H) ∧
  ∀ pc, outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans H = .error (.gone pc) → A64Run.Leaves o.u s.pc s pc

structure WholeC (base : BitVec 64) (o : OFn) (bs : List Blk) (L : List Want) (s : State) (as : List Val) (gs : List (BitVec 64)) (M : Mem) (H : HeapB) : Prop where
  ends : ∃ k ans, Heard o.u base s ans ∧
    ((∃ pc ∈ trapsOf bs, outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans H = .error (.outside pc)) ∨
      (∃ pc, outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans H = .error (.gone pc) ∧ A64Run.Leaves o.u s.pc s pc) ∨
      ∃ r M' j t, outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans H = .ok (r, M') ∧ runN j s = some t ∧
        ResAt t o.u.sig.ret r o.u.sig.fret ∧ OPost (A64Run.Held o.u s.pc s M t) o.u.sig.depth o.u.sig.keep o.loose M M' s t H) ∧
    (Heeds o.u.sig.ret L bs k 0 (as ++ gs.map Val.x) noMem M ans H →
      ∀ pc, outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans H ≠ .error (.outside pc))
  calm : ∀ k ans, Calm o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans H

section

variable {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs bs' : List Blk} {P : Plan} {T : Hints} {L : List Want} {pre : A64Safe.Ask}
  {ws : List Width} {s : State} {as : List Val} {gs : List (BitVec 64)} {M : Mem} {N : Blocks1} {H : HeapB}

theorem all_silent (hv : Hushes o.u.sig.ret (as ++ gs.map Val.x).length bs' bs) (hu : Silent o.u.sig.ret bs ws pre L)
    (hws : (as ++ gs.map Val.x).map Val.wd = ws) (hm : meets (as ++ gs.map Val.x) pre = true) {k : Nat} {ans : List Answer}
    (h1 : ∀ pc, outer o.u.sig.ret noCalls bs' k 0 (as ++ gs.map Val.x) noMem M ans H ≠ .error (.outside pc))
    (hd : Heeds o.u.sig.ret L bs k 0 (as ++ gs.map Val.x) noMem M ans H) :
    ∀ pc, outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans H ≠ .error (.outside pc) := by
  intro pc he
  by_cases hp : pc ∈ trapsOf bs
  · exact hu k _ M ans H hws hm hd pc hp he
  · exact beside (hv.run k _ noMem M ans H rfl) h1 pc hp he

theorem outside_calm_h (hv : Hushes o.u.sig.ret (as ++ gs.map Val.x).length bs' bs) (hu : Silent o.u.sig.ret bs ws pre [])
    (hws : (as ++ gs.map Val.x).map Val.wd = ws) (hpre : meets (as ++ gs.map Val.x) pre = true)
    (hc : o.checkG bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M) (hr : o.u.sig.ret = P.ret)
    (hb : ∀ h as Z L A N, P.I h as Z L A N → BlkH P (blockAt bs' h) (hintAt T h) h as Z L A N)
    (h0 : P.I 0 (as ++ gs.map Val.x) [] P.E1.top P.E1.top N) (hS : Shaped P.E1 N M []) (k : Nat)
    (hq : dry bs = true := by kernel_rfl) : FineG o bs s as gs M k [] :=
  ⟨all_silent hv hu hws hpre (stays_h hS.fixed hr hb k h0 hS.good).1 (heeds_nil k), by
    rw [loose_plain hf]
    exact calls_plain_g hc hf hq hpl (none_ok hn) noCalls_float hp hw ha hM k⟩

theorem outside_ask_calm_h (hv : Hushes o.u.sig.ret (as ++ gs.map Val.x).length bs' bs) (hu : Silent o.u.sig.ret bs ws pre L)
    (hws : (as ++ gs.map Val.x).map Val.wd = ws) (hpre : meets (as ++ gs.map Val.x) pre = true)
    (hc : o.checkG bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M) (hr : o.u.sig.ret = P.ret)
    (hb : ∀ h as Z L A N, P.I h as Z L A N → BlkH P (blockAt bs' h) (hintAt T h) h as Z L A N)
    (h0 : P.I 0 (as ++ gs.map Val.x) [] P.E1.top P.E1.top N) (hS : Shaped P.E1 N M H) (hs : Strange img base callee o M s H) (k : Nat) :
    ∃ ans, Heard o.u base s ans ∧ FineC o bs L s as gs M H k ans := by
  obtain ⟨ans, _, ha, h⟩ := calls_out_h hc hpl (none_ok hn) noCalls_float hp hw ha hM hs k
  have h1 := (stays_h (C := noCalls) (ans := ans) (m := noMem) hS.fixed hr hb k h0 hS.good).1
  exact ⟨ans, ha, beside (hv.run k _ noMem M ans H rfl) h1, all_silent hv hu hws hpre h1, h⟩

theorem whole_calm_h (hv : Hushes o.u.sig.ret (as ++ gs.map Val.x).length bs' bs) (hu : Silent o.u.sig.ret bs ws pre [])
    (hws : (as ++ gs.map Val.x).map Val.wd = ws) (hpre : meets (as ++ gs.map Val.x) pre = true)
    (hc : o.checkG bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M) (hr : o.u.sig.ret = P.ret)
    (hd : P.d ≠ 0) (hs : P.strict = true) (hq : bs.all quietBlk = true)
    (hb : ∀ h as Z L A N, P.I h as Z L A N → BlkH P (blockAt bs' h) (hintAt T h) h as Z L A N)
    (h0 : P.I 0 (as ++ gs.map Val.x) [] P.E1.top P.E1.top N) (hS : Shaped P.E1 N M [])
    (hq' : bs'.all quietBlk = true := by kernel_rfl) : Whole o bs s as gs M where
  ends := by
    obtain ⟨k, r, M', h1⟩ := ends_h (C := noCalls) hS.fixed hr hd hq' hb _ 0 (as ++ gs.map Val.x) noMem M [] [] _ _ N rfl h0 hS.good
    have h5 : outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M [] [] = .ok (r, M') := by
      rcases hv.run k _ noMem M [] [] rfl with e | ⟨pc, h6, e⟩
      · exact e.symm.trans h1
      · exact absurd e (hu k _ M [] [] hws hpre (heeds_nil k) pc h6)
    obtain ⟨j, t, h2, h3, h4⟩ := (calls_plain_g hc hf (dry_quiet hq) hpl (none_ok hn) noCalls_float hp hw ha hM k).2.2.1 r M' h5
    exact ⟨k, r, M', j, t, h5, h2, h3, h4⟩
  calm := fun k => hv.calm k _ _ _ _ _ rfl ((stays_h hS.fixed hr hb k h0 hS.good).2 hs)

theorem whole_ask_calm_h (hv : Hushes o.u.sig.ret (as ++ gs.map Val.x).length bs' bs) (hu : Silent o.u.sig.ret bs ws pre L)
    (hws : (as ++ gs.map Val.x).map Val.wd = ws) (hpre : meets (as ++ gs.map Val.x) pre = true)
    (hc : o.checkG bs = true) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M) (hr : o.u.sig.ret = P.ret)
    (hd : P.d ≠ 0) (hs : P.strict = true) (hm : P.many = true) (hq : bs.all plainB = true)
    (hb : ∀ h as Z L A N, P.I h as Z L A N → BlkH P (blockAt bs' h) (hintAt T h) h as Z L A N)
    (h0 : P.I 0 (as ++ gs.map Val.x) [] P.E1.top P.E1.top N) (hS : Shaped P.E1 N M H) (hst : Strange img base callee o M s H) : WholeC base o bs L s as gs M H where
  ends := by
    have h1 (ans : List Answer) := ends_first (C := noCalls) (ans := ans) (m := noMem) hS.fixed hr hd hm hb h0 hS.good
    obtain ⟨ans, _, h2, h3, _, h4, h9⟩ := calls_out_h hc hpl (none_ok hn) noCalls_float hp hw ha hM hst (lexN P.cap P.d (P.mes 0 (as ++ gs.map Val.x) []) + 1)
    have h5 := (stays_h (C := noCalls) (ans := ans) (m := noMem) hS.fixed hr hb (lexN P.cap P.d (P.mes 0 (as ++ gs.map Val.x) []) + 1) h0 hS.good).1
    generalize lexN P.cap P.d (P.mes 0 (as ++ gs.map Val.x) []) + 1 = k at h1 h3 h4 h5 h9
    have h10 := hv.run k _ noMem M ans H rfl
    refine ⟨k, ans, h2, ?_, all_silent hv hu hws hpre h5⟩
    rcases h10 with e | h10
    · cases hx : outer o.u.sig.ret noCalls bs k 0 (as ++ gs.map Val.x) noMem M ans H with
      | ok x =>
        obtain ⟨r, M'⟩ := x
        obtain ⟨j, t, h6, h7, h8⟩ := h4 r M' hx
        exact .inr (.inr ⟨r, M', j, t, rfl, h6, h7, h8⟩)
      | error x =>
        cases x with
        | fuel => exact absurd (e.trans hx) (h1 ans)
        | asked => exact absurd hx h3
        | outside pc => exact absurd (e.trans hx) (h5 pc)
        | inner => exact absurd hx (plain_outer hq k _ _ _ _ _ _)
        | gone pc => exact .inr (.inl ⟨pc, rfl, h9 pc hx⟩)
    · exact .inl h10
  calm := fun k ans => hv.calm k _ _ _ _ _ rfl ((stays_h hS.fixed hr hb k h0 hS.good).2 hs)

end

end A64Safe.Heap

#print axioms A64Safe.Heap.outside_calm_h
#print axioms A64Safe.Heap.outside_ask_calm_h
#print axioms A64Safe.Heap.whole_calm_h
#print axioms A64Safe.Heap.whole_ask_calm_h

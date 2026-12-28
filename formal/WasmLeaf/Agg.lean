import WasmLeaf.StepI

set_option autoImplicit false

namespace WasmLeaf

open Wasm (IntTy IntRel IntUn IntBin LoadOp StoreOp Memory Value ValTy Instr Label)
open Ir (IT Types Ty Val Key Op Act Tables Fixed Mem Region World)

def ladder (u : Ty) (z : Nat) : Nat → Nat → List (Ty × Nat)
  | _, 0 => []
  | c, k + 1 => (u, c) :: ladder u z (c + z) k

def fieldsOf (T : Types) (t : Ty) : Option (List (Ty × Nat)) :=
  match T.key t with
  | .array u k => some (ladder u (T.lay u).size 0 k)
  | .tuple us => some (us.zip ((T.lay t).offs.headD []))
  | .adt _ _ => match T.shape t with
    | .struct us => some (us.zip ((T.lay t).offs.headD []))
    | .enum _ => none
  | _ => none

def field (A : Tm) (o : Nat) : Tm := mkAdd .i64 A (.const (BitVec.ofNat 64 o))

def spread (T : Types) (A : Tm) (N : Nat) : Nat → List (Ty × Nat) → List Arg → Option (List Pend × List (Tm × Nat))
  | cur, [], [] => if cur ≤ N then some ([], []) else none
  | cur, (u, o) :: fs, (sh, ss) :: as =>
    if kind T u = some sh ∧ (T.lay u).size = sh.size ∧ sh.size ≠ 0 ∧ cur ≤ o ∧ o + sh.size ≤ N then
      (spread T A N (o + sh.size) fs as).map fun r => (storeP (field A o) sh ss ++ r.1, spans (field A o) sh ++ r.2)
    else none
  | _, _, _ => none

theorem enc_store {T : Types} {u : Ty} {sh : Sh} (hk : kind T u = some sh) (n : Nat) (v : Val) : T.encode (n + 1) u v = T.store u v := by
  unfold kind at hk
  unfold Types.store Types.depth Types.encode
  split at hk <;> first | (cases hk; done) | (rename_i h; simp only [h]; done) | (rename_i h; simp only [h]; cases v <;> rfl)

theorem fields_cons (E : Ty → Val → Ir.Cells) (c o : Nat) (u : Ty) (v : Val) (l : List ((Ty × Nat) × Val)) :
    Ir.fields E c (((u, o), v) :: l) = List.replicate (o - c) none ++ E u v ++ Ir.fields E (o + (E u v).length) l := rfl

theorem field_eval {θ : Env} {A : Tm} {x : W64} {o : Nat} (hA : eval θ A = x) (h : x.toNat + o < 2 ^ 64) :
    (eval θ (field A o)).toNat = x.toNat + o := by
  unfold field
  rw [mkAdd_eval, hA]
  simp only [binV, tot, IntBin.eval, eval, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem spread_ok {T : Types} {θ : Env} {A : Tm} {x : W64} {N cap : Nat} (hA : eval θ A = x) (hc : cap ≤ x.toNat) :
    ∀ {fs : List (Ty × Nat)} {as : List Arg} {cur : Nat} {xs : List Val} {r : List Pend × List (Tm × Nat)} {g : Memory},
    spread T A N cur fs as = some r → Ars θ as xs → x.toNat + N ≤ g.size → g.size ≤ 2 ^ 32 →
      (∀ y : Nat, y < x.toNat + cur ∨ x.toNat + N ≤ y → (doS θ r.1 g).get y = g.get y) ∧
      (∀ n i b, (Ir.fields (T.encode (n + 1)) cur (fs.zip xs))[i]? = some (some b) → (doS θ r.1 g).get (x.toNat + cur + i) = b) ∧
      (∀ n i b, (Ir.fields (T.encode (n + 1)) cur (fs.zip xs))[i]? = some (some b) → cur + i < N) ∧
      Mapped θ g.size cap r.2 := by
  intro fs
  induction fs with
  | nil =>
    intro as cur xs r g h hx _ _
    cases as with
    | cons _ _ => cases h
    | nil =>
      unfold spread at h
      split at h <;> cases h
      refine ⟨fun _ _ => rfl, fun n i b k => ?_, fun n i b k => ?_, fun p hp => nomatch hp⟩ <;>
      · rw [List.zip_nil_left] at k
        cases k
  | cons f fs ih =>
    intro as cur xs r g h hx hg hs
    obtain ⟨u, o⟩ := f
    cases as with
    | nil => cases h
    | cons a as =>
    obtain ⟨sh, ss⟩ := a
    cases xs with
    | nil => exact hx.elim
    | cons v xs =>
    unfold spread at h
    split at h
    · rename_i hq
      obtain ⟨q1, q2, q3, q4, q5⟩ := hq
      obtain ⟨r', h1, h2⟩ := Option.map_eq_some_iff.mp h
      subst h2
      obtain ⟨hv, hx⟩ := hx
      have he := field_eval (o := o) hA (by omega)
      obtain ⟨bs, k1, k2, k3⟩ := store_ok q1 q2 hv (x := eval θ (field A o)) rfl (by omega) g
      have hsz : (g.put (eval θ (field A o)).toNat bs).size = g.size := Memory.put_size _ _ _
      obtain ⟨i1, i2, i4, i3⟩ := ih (g := g.put (eval θ (field A o)).toNat bs) h1 hx (by omega) (by omega)
      have hz : ∀ n, Ir.fields (T.encode (n + 1)) cur (((u, o) :: fs).zip (v :: xs)) =
          List.replicate (o - cur) none ++ Ir.cells bs ++ Ir.fields (T.encode (n + 1)) (o + sh.size) (fs.zip xs) := by
        intro n
        rw [List.zip_cons_cons, fields_cons, enc_store q1, k1, show (Ir.cells bs).length = sh.size by simp [Ir.cells, k2]]
      have hl : (Ir.cells bs).length = sh.size := by simp [Ir.cells, k2]
      refine ⟨fun y hy => ?_, fun n i b k => ?_, fun n i b k => ?_, ?_⟩
      · dsimp only
        rw [doS_append, k3, i1 y (by omega), Memory.get_put, he]
        split
        · rw [List.getElem?_eq_none (by omega)]; rfl
        · rfl
      · dsimp only
        rw [doS_append, k3]
        rw [hz] at k
        rcases Nat.lt_or_ge i (o - cur) with l | l
        · rw [List.append_assoc, List.getElem?_append_left (by simpa using l), List.getElem?_replicate] at k
          simp [l] at k
        · rcases Nat.lt_or_ge i (o - cur + sh.size) with l2 | l2
          · rw [List.getElem?_append_left (by simp [hl]; omega), List.getElem?_append_right (by simpa using l), List.length_replicate, Ir.cells,
              List.getElem?_map] at k
            rw [i1 _ (by omega), Memory.get_put, he, ite_eq_left (by omega), show x.toNat + cur + i - (x.toNat + o) = i - (o - cur) by omega]
            cases hb : bs[i - (o - cur)]? with
            | none => rw [hb] at k; cases k
            | some c => rw [hb] at k; cases k; rfl
          · rw [List.getElem?_append_right (by simp [hl]; omega)] at k
            have hh := i2 n _ b k
            have e : x.toNat + (o + sh.size) + (i - (List.replicate (o - cur) none ++ Ir.cells bs).length) = x.toNat + cur + i := by
              rw [List.length_append, List.length_replicate, hl]; omega
            rw [e] at hh
            exact hh
      · rw [hz] at k
        rcases Nat.lt_or_ge i (o - cur + sh.size) with l2 | l2
        · omega
        · rw [List.getElem?_append_right (by simp [hl]; omega)] at k
          have hh := i4 n _ b k
          rw [List.length_append, List.length_replicate, hl] at hh
          omega
      · dsimp only
        rw [hsz] at i3
        exact (spans_ok rfl (by omega) (by omega) hs q3).append i3
    · cases h

theorem ladder_ok {T : Types} {θ : Env} {A : Tm} {N : Nat} {u : Ty} (hN : N ≤ 2 ^ 32) (g : Memory) (n : Nat) : ∀ {k c : Nat} {as : List Arg} {xs : List Val}
    {r : List Pend × List (Tm × Nat)}, spread T A N c (ladder u (T.lay u).size c k) as = some r → Ars θ as xs →
    xs.flatMap (T.encode (n + 1) u) = Ir.fields (T.encode (n + 1)) c ((ladder u (T.lay u).size c k).zip xs) := by
  intro k
  induction k with
  | zero =>
    intro c as xs r h hx
    cases as with
    | cons _ _ => cases h
    | nil => cases xs with
      | nil => rfl
      | cons _ _ => exact hx.elim
  | succ k ih =>
    intro c as xs r h hx
    cases as with
    | nil => cases h
    | cons a as => cases xs with
      | nil => exact hx.elim
      | cons v xs =>
        obtain ⟨sh, ss⟩ := a
        unfold ladder spread at h
        split at h
        · rename_i hq
          obtain ⟨q1, q2, q3, q4, q5⟩ := hq
          obtain ⟨r', h1, _⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨bs, k1, k2, _⟩ := store_ok q1 q2 hx.1 (a := .const 0) (x := 0) rfl (by have : (0 : W64).toNat = 0 := rfl; omega) g
          rw [← q2] at h1
          have := ih h1 hx.2
          unfold ladder
          rw [List.flatMap_cons, List.zip_cons_cons, fields_cons, this, enc_store q1, k1, show (Ir.cells bs).length = (T.lay u).size by simp [Ir.cells, k2, q2], Nat.sub_self]
          rfl
        · cases h

theorem fit_len (n : Nat) (c : Ir.Cells) : (Ir.fit n c).length = n := by unfold Ir.fit; simp; omega

theorem fit_get {n i : Nat} {c : Ir.Cells} {b : UInt8} (h : (Ir.fit n c)[i]? = some (some b)) : c[i]? = some (some b) := by
  unfold Ir.fit at h
  rw [List.getElem?_take] at h
  split at h
  · rcases Nat.lt_or_ge i c.length with l | l
    · rwa [List.getElem?_append_left l] at h
    · rw [List.getElem?_append_right l, List.getElem?_replicate] at h
      split at h <;> cases h
  · cases h

theorem make_ok {T : Types} {θ : Env} {A : Tm} {x : W64} {cap : Nat} {t : Ty} (hA : eval θ A = x) (hc : cap ≤ x.toNat) (hd : 0 < T.keys.size)
    {fs : List (Ty × Nat)} (hf : fieldsOf T t = some fs) {as : List Arg} {xs : List Val} {r : List Pend × List (Tm × Nat)} {g : Memory}
    (hs : spread T A (T.lay t).size 0 fs as = some r) (hx : Ars θ as xs) (hg : x.toNat + (T.lay t).size ≤ g.size) (hz : g.size ≤ 2 ^ 32) :
    (∀ y : Nat, y < x.toNat ∨ x.toNat + (T.lay t).size ≤ y → (doS θ r.1 g).get y = g.get y) ∧
    (T.store t (.agg xs)).length = (T.lay t).size ∧
    (∀ i b, (T.store t (.agg xs))[i]? = some (some b) → (doS θ r.1 g).get (x.toNat + i) = b) ∧ Mapped θ g.size cap r.2 := by
  obtain ⟨h1, h2, _, h3⟩ := spread_ok hA hc hs hx hg hz
  obtain ⟨n, hn⟩ : ∃ n, T.keys.size = n + 1 := ⟨T.keys.size - 1, by omega⟩
  have key : T.store t (.agg xs) = Ir.fit (T.lay t).size (Ir.fields (T.encode (n + 1)) 0 (fs.zip xs)) := by
    unfold Types.store Types.depth
    rw [hn]
    unfold fieldsOf at hf
    conv => lhs; unfold Types.encode
    dsimp only
    split at hf
    · rename_i u k hk
      cases hf
      simp only [hk]
      rw [ladder_ok (by omega) g n hs hx]
    · rename_i us hk
      cases hf
      simp only [hk]
    · rename_i hk
      split at hf
      · rename_i us hh
        cases hf
        simp only [hk, hh]
      · cases hf
    · cases hf
  refine ⟨fun y hy => h1 y (by omega), by rw [key, fit_len], fun i b k => ?_, h3⟩
  rw [key] at k
  exact h2 n i b (fit_get k)

def spT : Tm := .low (.atom 0)

def nookT (k : Nat) : Tm := .bin .i32 .add spT (.const (BitVec.ofNat 64 (2 ^ 32 - k)))

def depthOf (lb : Nat) : Tm → Option Nat
  | .bin .i32 .add (.low (.atom 0)) (.const c) => if c.toNat < 2 ^ 32 ∧ 2 ^ 32 - c.toNat ≤ lb then some (2 ^ 32 - c.toNat) else none
  | .bin .i64 .add (.bin .i32 .add (.low (.atom 0)) (.const c)) (.const o) =>
    if c.toNat < 2 ^ 32 ∧ 2 ^ 32 - c.toNat ≤ lb ∧ o.toNat ≤ 2 ^ 32 - c.toNat then some (2 ^ 32 - c.toNat - o.toNat) else none
  | _ => none

theorem down_ok {θ : Env} {c : W64} (hc : c.toNat < 2 ^ 32) (h : 2 ^ 32 - c.toNat ≤ (eval θ spT).toNat) :
    (eval θ (.bin .i32 .add spT (.const c))).toNat = (eval θ spT).toNat - (2 ^ 32 - c.toNat) := by
  have hv : (eval θ spT).toNat < 2 ^ 32 := by
    show (up (lo (θ.atom 0))).toNat < _
    have := up_le (lo (θ.atom 0)); omega
  have e : eval θ (.bin .i32 .add spT (.const c)) = up (lo (eval θ spT) + lo c) := rfl
  rw [e]
  generalize eval θ spT = v at *
  rw [up_toNat, BitVec.toNat_add, lo_toNat, lo_toNat]
  omega

theorem depthOf_ok {θ : Env} {lb : Nat} (hl : lb ≤ (eval θ spT).toNat) {t : Tm} {k : Nat} (h : depthOf lb t = some k) :
    k ≤ (eval θ spT).toNat ∧ (eval θ t).toNat = (eval θ spT).toNat - k := by
  unfold depthOf at h
  split at h
  · rename_i c
    split at h
    · rename_i hc
      cases h
      exact ⟨by omega, down_ok hc.1 (by omega)⟩
    · cases h
  · rename_i c o
    split at h
    · rename_i hc
      cases h
      refine ⟨by omega, ?_⟩
      have hd := down_ok (θ := θ) hc.1 (by omega)
      have hv := (eval θ spT).isLt
      show (eval θ (.bin .i32 .add spT (.const c)) + o).toNat = _
      rw [BitVec.toNat_add, hd]
      omega
    · cases h
  · cases h

def clears (lb k N : Nat) : List Tm → List Nat → Bool
  | t :: ts, m :: ms => (match depthOf lb t with | some j => decide (k + m ≤ j ∨ j + N ≤ k) | none => false) && clears lb k N ts ms
  | [], [] => true
  | _, _ => false

theorem clears_ok {θ : Env} {lb k N : Nat} (hl : lb ≤ (eval θ spT).toNat) (hk : k ≤ (eval θ spT).toNat) : ∀ {ts : List Tm} {ms : List Nat} {sl : List Region},
    clears lb k N ts ms = true → ts.map (eval θ) = sl.map (·.base) → sl.map (·.size) = ms →
    ∀ r ∈ sl, ∀ x : W64, r.has x 1 = true → x.toNat < (eval θ spT).toNat - k ∨ (eval θ spT).toNat - k + N ≤ x.toNat := by
  intro ts
  induction ts with
  | nil =>
    intro ms sl _ h2 _ r hr
    cases sl with
    | nil => cases hr
    | cons _ _ => cases h2
  | cons t ts ih =>
    intro ms sl h1 h2 h3 r hr x hx
    cases sl with
    | nil => cases hr
    | cons q sl =>
      subst h3
      rw [List.map_cons] at h1
      unfold clears at h1
      rw [Bool.and_eq_true] at h1
      rw [List.map_cons, List.map_cons, List.cons.injEq] at h2
      rcases List.mem_cons.mp hr with rfl | hr
      · have h1 := h1.1
        split at h1
        · rename_i j hj
          obtain ⟨e1, e2⟩ := depthOf_ok hl hj
          rw [h2.1] at e2
          rw [has_iff, e2] at hx
          have := of_decide_eq_true h1
          omega
        · cases h1
      · exact ih h1.2 h2.2 rfl r hr x hx

theorem lookup_filter {e : VEnv} {r v : Nat} {a : Arg} (h : (e.filter (·.1 != r)).lookup v = some a) : v ≠ r ∧ e.lookup v = some a := by
  induction e with
  | nil => cases h
  | cons p e ih =>
    rw [List.filter_cons] at h
    rw [List.lookup_cons]
    split at h
    · rename_i hp
      rw [List.lookup_cons] at h
      split at h
      · rename_i hv
        have hv' : v = p.1 := by simpa using hv
        exact ⟨by subst hv'; simpa using hp, h⟩
      · rename_i hv
        obtain ⟨h1, h2⟩ := ih h
        exact ⟨h1, h2⟩
    · rename_i hp
      obtain ⟨h1, h2⟩ := ih h
      refine ⟨h1, ?_⟩
      have : p.1 = r := by simpa using hp
      rw [show (v == p.1) = false by rw [this]; simpa using h1]
      exact h2

theorem EnvOk.drop {θ : Env} {e : VEnv} {m : Ir.Env} (h : EnvOk θ e m) (r : Ir.Vid) (x : Val) : EnvOk θ (e.filter (·.1 != r)) (m.insert r x) := by
  intro v a hv
  obtain ⟨h1, h2⟩ := lookup_filter hv
  obtain ⟨y, h3, h4⟩ := h v a h2
  refine ⟨y, ?_, h4⟩
  rw [Std.TreeMap.getElem?_insert]
  rw [ite_eq_right (by simpa using fun k => h1 k.symm)]
  exact h3

end WasmLeaf

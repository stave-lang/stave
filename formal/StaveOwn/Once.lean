import StaveOwn.Semantics

namespace StaveOwn

open StaveCore (nth? setNth)

def uids (ls : List Line) : List Nat := ls.filterMap Line.dropped

def cnt (u : Nat) (v : Val) : Nat := (uids v.drops).count u

def cntL (u : Nat) (vs : List Val) : Nat := (uids (dropsL vs)).count u

def cntO (u : Nat) : Option Val → Nat
  | none => 0
  | some v => cnt u v

def cntB (u : Nat) : List (VarId × Val) → Nat
  | [] => 0
  | b :: bs => cnt u b.2 + cntB u bs

def stored (u : Nat) : Store → Nat
  | [] => 0
  | (_, v) :: r => cntO u v + stored u r

def slots (j : Nat) : Store → Nat
  | [] => 0
  | (i, _) :: r => (if i = j then 1 else 0) + slots j r

def bal (u : Nat) (s : St) : Nat := stored u s.store + (uids s.out).count u

def lim (u : Nat) (s : St) : Nat := if u < s.made then 1 else 0

theorem uids_append (a b : List Line) : uids (a ++ b) = uids a ++ uids b :=
  List.filterMap_append

theorem uids_reverse (a : List Line) : uids a.reverse = (uids a).reverse :=
  List.filterMap_reverse

section Count

variable {u : Nat}

@[simp] theorem cnt_sc (v : StaveCore.Val) : cnt u (.sc v) = 0 := rfl

@[simp] theorem cnt_unit : cnt u Val.unit = 0 := rfl

@[simp] theorem cnt_ref (a : Addr) : cnt u (.ref a) = 0 := rfl

@[simp] theorem cnt_arr (vs : List Val) : cnt u (.arr vs) = cntL u vs := rfl

@[simp] theorem cnt_plain (k : Nat) (fs : List Val) : cnt u (.con k none fs) = cntL u fs := rfl

@[simp] theorem cnt_own (k : Nat) (o : Own) (fs : List Val) :
    cnt u (.con k (some o) fs) = (if o.uid = u then 1 else 0) + cntL u fs := by
  simp only [cnt, cntL, Val.drops, uids, List.filterMap_cons, Line.dropped, List.count_cons,
    beq_iff_eq]
  omega

@[simp] theorem cntL_nil : cntL u [] = 0 := rfl

@[simp] theorem cntL_cons (v : Val) (vs : List Val) : cntL u (v :: vs) = cnt u v + cntL u vs := by
  simp only [cntL, cnt, dropsL, uids_append, List.count_append]

theorem cntL_append (a b : List Val) : cntL u (a ++ b) = cntL u a + cntL u b := by
  induction a with
  | nil => simp
  | cons v vs ih => simp [ih]; omega

theorem cntB_append (a b : List (VarId × Val)) : cntB u (a ++ b) = cntB u a + cntB u b := by
  induction a with
  | nil => simp [cntB]
  | cons v vs ih => simp [cntB, ih]; omega

theorem cnt_of_isEmpty {v : Val} (h : v.drops.isEmpty = true) : cnt u v = 0 := by
  rw [List.isEmpty_iff] at h
  simp [cnt, h, uids]

theorem cntL_setNth {w v : Val} : ∀ {vs : List Val} {i : Nat}, nth? vs i = some v →
    cntL u (setNth vs i w) + cnt u v = cntL u vs + cnt u w
  | [], _, h => by simp [nth?] at h
  | a :: vs, 0, h => by
    simp only [nth?, Option.some.injEq] at h
    subst h
    simp only [setNth, cntL_cons]; omega
  | a :: vs, i + 1, h => by
    have := cntL_setNth (w := w) (vs := vs) (i := i) (by simpa [nth?] using h)
    simp only [setNth, cntL_cons]; omega

theorem cnt_put {w : Val} : ∀ {p : List Nat} {v old new : Val}, v.put p w = some (old, new) →
    cnt u new + cnt u old = cnt u v + cnt u w
  | [], v, old, new, h => by
    simp only [Val.put, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    omega
  | i :: p, .sc _, old, new, h => by simp [Val.put] at h
  | i :: p, .ref _, old, new, h => by simp [Val.put] at h
  | i :: p, .con k o fs, old, new, h => by
    simp only [Val.put] at h
    split at h
    · rename_i x hx
      split at h
      · rename_i a b hp
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have h1 := cnt_put hp
        have h2 := cntL_setNth (u := u) (w := b) hx
        cases o <;> simp only [cnt_plain, cnt_own] <;> omega
      · simp at h
    · simp at h
  | i :: p, .arr vs, old, new, h => by
    simp only [Val.put] at h
    split at h
    · rename_i x hx
      split at h
      · rename_i a b hp
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have h1 := cnt_put hp
        have h2 := cntL_setNth (u := u) (w := b) hx
        simp only [cnt_arr]; omega
      · simp at h
    · simp at h

end Count

section Store

variable {u j : Nat}

theorem stored_slotSet {i : Nat} {old v : Option Val} : ∀ {t : Store}, slotGet t i = some old →
    stored u (slotSet t i v) + cntO u old = stored u t + cntO u v
  | [], h => by simp [slotGet] at h
  | (k, w) :: r, h => by
    simp only [slotGet] at h
    simp only [slotSet]
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      simp only [*, ite_true, stored]; omega
    · have := stored_slotSet (v := v) h
      simp only [*, ite_false, stored]; omega

theorem slots_slotSet {i : Nat} {v : Option Val} : ∀ {t : Store},
    slots j (slotSet t i v) = slots j t
  | [] => rfl
  | (k, w) :: r => by
    simp only [slotSet]
    split
    · rfl
    · simp only [slots, slots_slotSet]

theorem stored_slotDel {i : Nat} : ∀ {t : Store},
    stored u (slotDel t i) + cntO u ((slotGet t i).getD none) = stored u t
  | [] => rfl
  | (k, w) :: r => by
    simp only [slotDel, slotGet]
    split
    · simp only [stored, Option.getD_some]; omega
    · have := stored_slotDel (i := i) (t := r)
      simp only [stored]; omega

theorem slots_slotDel {i : Nat} : ∀ {t : Store},
    slots j (slotDel t i) = slots j t - (if i = j then 1 else 0)
  | [] => by simp [slotDel, slots]
  | (k, w) :: r => by
    simp only [slotDel]
    split
    · subst_vars; simp only [slots]; omega
    · have := slots_slotDel (i := i) (t := r)
      simp only [slots, this]
      split <;> split <;> omega

theorem store_nil : ∀ {t : Store}, (∀ j, slots j t = 0) → t = []
  | [], _ => rfl
  | (i, _) :: r, h => by
    have := h i
    simp only [slots, ite_true] at this
    omega

end Store

section State

variable {u j : Nat}

@[simp] theorem bal_temps (s : St) (t : List Nat) : bal u { s with temps := t } = bal u s := rfl

@[simp] theorem lim_temps (s : St) (t : List Nat) : lim u { s with temps := t } = lim u s := rfl

@[simp] theorem bal_new (s : St) (v : Option Val) : bal u (s.new v) = bal u s + cntO u v := by
  simp only [bal, St.new, stored]; omega

@[simp] theorem lim_new (s : St) (v : Option Val) : lim u (s.new v) = lim u s := rfl

@[simp] theorem slots_new (s : St) (v : Option Val) :
    slots j (s.new v).store = (if s.next = j then 1 else 0) + slots j s.store := rfl

@[simp] theorem temps_new (s : St) (v : Option Val) : (s.new v).temps = s.temps := rfl

@[simp] theorem bal_drop (s : St) (v : Val) : bal u (s.drop v) = bal u s + cnt u v := by
  simp only [bal, St.drop, uids_append, uids_reverse, List.count_append, List.count_reverse, cnt]
  omega

@[simp] theorem lim_drop (s : St) (v : Val) : lim u (s.drop v) = lim u s := rfl

@[simp] theorem store_drop (s : St) (v : Val) : (s.drop v).store = s.store := rfl

@[simp] theorem temps_drop (s : St) (v : Val) : (s.drop v).temps = s.temps := rfl

@[simp] theorem bal_dropAll (vs : List Val) : ∀ s : St, bal u (s.dropAll vs) = bal u s + cntL u vs := by
  induction vs with
  | nil => intro s; rfl
  | cons v vs ih => intro s; simp only [St.dropAll, ih, bal_drop, cntL_cons]; omega

@[simp] theorem lim_dropAll (vs : List Val) : ∀ s : St, lim u (s.dropAll vs) = lim u s := by
  induction vs with
  | nil => intro s; rfl
  | cons v vs ih => intro s; simp only [St.dropAll, ih, lim_drop]

@[simp] theorem store_dropAll (vs : List Val) : ∀ s : St, (s.dropAll vs).store = s.store := by
  induction vs with
  | nil => intro s; rfl
  | cons v vs ih => intro s; simp only [St.dropAll, ih, store_drop]

@[simp] theorem temps_dropAll (vs : List Val) : ∀ s : St, (s.dropAll vs).temps = s.temps := by
  induction vs with
  | nil => intro s; rfl
  | cons v vs ih => intro s; simp only [St.dropAll, ih, temps_drop]

@[simp] theorem bal_free (s : St) (i : Nat) : bal u (s.free i) = bal u s := by
  have h := stored_slotDel (u := u) (i := i) (t := s.store)
  simp only [St.free]
  split
  · rename_i v hv
    simp only [hv, Option.getD_some, cntO] at h
    have := bal_drop (u := u) s v
    simp only [bal, store_drop] at this ⊢
    omega
  · rename_i hv
    have h0 : cntO u ((slotGet s.store i).getD none) = 0 := by
      rcases hg : slotGet s.store i with _ | _ | v
      · rfl
      · rfl
      · exact absurd hg (hv v)
    simp only [bal]
    omega

@[simp] theorem lim_free (s : St) (i : Nat) : lim u (s.free i) = lim u s := by
  simp only [St.free]; split <;> rfl

@[simp] theorem slots_free (s : St) (i : Nat) :
    slots j (s.free i).store = slots j s.store - (if i = j then 1 else 0) := by
  simp only [St.free]; split <;> exact slots_slotDel

@[simp] theorem temps_free (s : St) (i : Nat) : (s.free i).temps = s.temps := by
  simp only [St.free]; split <;> rfl

@[simp] theorem bal_freeAll (is : List Nat) : ∀ s : St, bal u (s.freeAll is) = bal u s := by
  induction is with
  | nil => intro s; rfl
  | cons i is ih => intro s; simp only [St.freeAll, ih, bal_free]

@[simp] theorem lim_freeAll (is : List Nat) : ∀ s : St, lim u (s.freeAll is) = lim u s := by
  induction is with
  | nil => intro s; rfl
  | cons i is ih => intro s; simp only [St.freeAll, ih, lim_free]

@[simp] theorem slots_freeAll (is : List Nat) : ∀ s : St,
    slots j (s.freeAll is).store = slots j s.store - is.count j := by
  induction is with
  | nil => intro s; rfl
  | cons i is ih =>
    intro s
    simp only [St.freeAll, ih, slots_free, List.count_cons, beq_iff_eq]
    omega

@[simp] theorem temps_freeAll (is : List Nat) : ∀ s : St, (s.freeAll is).temps = s.temps := by
  induction is with
  | nil => intro s; rfl
  | cons i is ih => intro s; simp only [St.freeAll, ih, temps_free]

theorem put_flow {s s' : St} {a : Addr} {v : Val} {old : Option Val} (h : s.put a v = some (old, s')) :
    bal u s' + cntO u old = bal u s + cnt u v ∧ lim u s' = lim u s ∧
      slots j s'.store = slots j s.store ∧ s'.temps = s.temps := by
  simp only [St.put] at h
  split at h
  · rename_i hg _
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := stored_slotSet (u := u) (v := some v) hg
    refine ⟨?_, rfl, slots_slotSet, rfl⟩
    simp only [bal, cntO] at this ⊢
    omega
  · rename_i w hg
    split at h
    · rename_i o n hp
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have h1 := stored_slotSet (u := u) (v := some n) hg
      have h2 := cnt_put (u := u) hp
      refine ⟨?_, rfl, slots_slotSet, rfl⟩
      simp only [bal, cntO] at h1 ⊢
      omega
    · simp at h
  · simp at h

theorem take_flow {s s' : St} {i : Nat} {v : Val} (h : s.take i = some (v, s')) :
    bal u s' + cnt u v = bal u s ∧ lim u s' = lim u s ∧
      slots j s'.store = slots j s.store ∧ s'.temps = s.temps := by
  simp only [St.take] at h
  split at h
  · rename_i w hg
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := stored_slotSet (u := u) (v := none) hg
    refine ⟨?_, rfl, slots_slotSet, rfl⟩
    simp only [bal, cntO] at this ⊢
    omega
  · simp at h

theorem exchange_flow {s s' : St} {a b : Addr} (h : exchange s a b = some s') :
    bal u s' = bal u s ∧ lim u s' = lim u s ∧
      slots j s'.store = slots j s.store ∧ s'.temps = s.temps := by
  simp only [exchange] at h
  split at h
  · rename_i v s1 h1
    split at h
    · rename_i w s2 h2
      split at h
      · rename_i s3 h3
        simp only [Option.some.injEq] at h
        subst h
        have f1 := put_flow (u := u) (j := j) h1
        have f2 := put_flow (u := u) (j := j) h2
        have f3 := put_flow (u := u) (j := j) h3
        simp only [cntO, cnt_unit, cnt_sc] at f1 f2 f3
        refine ⟨by omega, by omega, by omega, ?_⟩
        rw [f3.2.2.2, f2.2.2.2, f1.2.2.2]
      · simp at h
    · simp at h
  · simp at h

theorem build_flow {P : Prog} {s s' : St} {h : Head} {k : Nat} {vs : List Val} {v : Val}
    (hb : build P s h k vs = some (v, s')) :
    bal u s' + cnt u v + lim u s = bal u s + cntL u vs + lim u s' ∧
      slots j s'.store = slots j s.store ∧ s'.temps = s.temps := by
  unfold build at hb
  split at hb
  · split at hb
    · simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨by simp only [cnt_plain], rfl, rfl⟩
    · simp at hb
  · split at hb
    · simp at hb
    · split at hb
      · simp at hb
      · split at hb
        · split at hb
          · simp only [Option.some.injEq, Prod.mk.injEq] at hb
            obtain ⟨rfl, rfl⟩ := hb
            refine ⟨?_, rfl, rfl⟩
            simp only [cnt_own, bal, lim]
            split <;> split <;> split <;> omega
          · simp only [Option.some.injEq, Prod.mk.injEq] at hb
            obtain ⟨rfl, rfl⟩ := hb
            exact ⟨by simp only [cnt_plain], rfl, rfl⟩
        · simp at hb

end State

section Env

variable {u j : Nat}

def Grow (j : Nat) (E E' : Env) (n : Nat) : Prop := ∃ D : Env, E' = D ++ E ∧ n = (D.map Prod.snd).count j

theorem Grow.refl (E : Env) : Grow j E E 0 := ⟨[], rfl, rfl⟩

theorem Grow.same {E E' : Env} (h : E' = E) : Grow j E E' 0 := by
  subst h; exact .refl _

theorem Grow.trans {E E1 E2 : Env} {a b : Nat} (h1 : Grow j E E1 a) (h2 : Grow j E1 E2 b) :
    Grow j E E2 (a + b) := by
  obtain ⟨D1, rfl, rfl⟩ := h1
  obtain ⟨D2, rfl, rfl⟩ := h2
  exact ⟨D2 ++ D1, (List.append_assoc ..).symm, by simp only [List.map_append, List.count_append]; omega⟩

theorem Grow.newer {E E' : Env} {n : Nat} (h : Grow j E E' n) : (newer E E').count j = n := by
  obtain ⟨D, rfl, rfl⟩ := h
  have : (D ++ E).length - E.length = D.length := by simp
  simp only [StaveOwn.newer, this, List.take_left]

theorem Grow.one (E : Env) (x : VarId) (i : Nat) : Grow j E ((x, i) :: E) (if i = j then 1 else 0) :=
  ⟨[(x, i)], rfl, by simp [List.count_cons, List.count_nil]⟩

theorem declareAll_flow : ∀ {bs : List (VarId × Val)} {E E' : Env} {s s' : St},
    declareAll E s bs = (E', s') → ∃ n, Grow j E E' n ∧
      bal u s' = bal u s + cntB u bs ∧ lim u s' = lim u s ∧
      slots j s'.store = n + slots j s.store ∧ s'.temps = s.temps
  | [], E, E', s, s', h => by
    simp only [declareAll, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, .refl E, by simp only [cntB]; omega, rfl, by omega, rfl⟩
  | (x, v) :: r, E, E', s, s', h => by
    simp only [declareAll] at h
    obtain ⟨n, hg, h1, h2, h3, h4⟩ := declareAll_flow h
    refine ⟨_, (Grow.one E x s.next).trans hg, ?_, ?_, ?_, ?_⟩
    · simp only [bal_new, cntO, cntB] at h1 ⊢; omega
    · simpa only [lim_new] using h2
    · simp only [slots_new] at h3; omega
    · simpa only [temps_new] using h4

theorem bindParams_flow : ∀ {ps : List (VarId × Ty)} {vs : List Val} {E E' : Env} {s s' : St},
    bindParams E s ps vs = some (E', s') → ∃ n, Grow j E E' n ∧
      bal u s' = bal u s + cntL u vs ∧ lim u s' = lim u s ∧
      slots j s'.store = n + slots j s.store ∧ s'.temps = s.temps
  | [], [], E, E', s, s', h => by
    simp only [bindParams, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨0, .refl E, by simp only [cntL_nil]; omega, rfl, by omega, rfl⟩
  | [], _ :: _, _, _, _, _, h => by simp [bindParams] at h
  | _ :: _, [], _, _, _, _, h => by simp [bindParams] at h
  | (x, τ) :: ps, v :: vs, E, E', s, s', h => by
    simp only [bindParams] at h
    obtain ⟨n, hg, h1, h2, h3, h4⟩ := bindParams_flow h
    refine ⟨_, (Grow.one E x s.next).trans hg, ?_, ?_, ?_, ?_⟩
    · simp only [bal_new, cntO, cntL_cons] at h1 ⊢; omega
    · simpa only [lim_new] using h2
    · simp only [slots_new] at h3; omega
    · simpa only [temps_new] using h4

theorem copies_flow {v : Val} : ∀ {ns : List (VarId × List Nat)} {bs : List (VarId × Val)},
    copies v ns = some bs → cntB u bs = 0
  | [], bs, h => by
    simp only [copies, Option.some.injEq] at h
    subst h; rfl
  | (x, p) :: r, bs, h => by
    simp only [copies] at h
    split at h
    · rename_i w ws _ hr
      split at h
      · rename_i he
        simp only [Option.some.injEq] at h
        subst h
        simp only [cntB, cnt_of_isEmpty he, copies_flow hr]
      · simp at h
    · simp at h

theorem refs_flow (b : Addr) : ∀ ns : List (VarId × List Nat),
    cntB u (ns.map fun n => (n.1, Val.ref { b with path := b.path ++ n.2 })) = 0
  | [] => rfl
  | n :: ns => by simp only [List.map_cons, cntB, cnt_ref, refs_flow b ns]

mutual

theorem split_flow : ∀ (q : Pat) {v : Val} {r : Parts}, q.split v = some r →
    cntB u r.binds + cntL u r.rest = cnt u v
  | .bind m x, v, r, h => by
    simp only [Pat.split, Option.some.injEq] at h
    subst h
    simp only [cntB, cntL_nil]; omega
  | .wild, v, r, h => by
    simp only [Pat.split, Option.some.injEq] at h
    subst h
    simp only [cntB, cntL_nil, cntL_cons]; omega
  | .int z, v, r, h => by
    simp only [Pat.split, Option.some.injEq] at h
    subst h
    simp only [cntB, cntL_nil, cntL_cons]; omega
  | .bool z, v, r, h => by
    simp only [Pat.split, Option.some.injEq] at h
    subst h
    simp only [cntB, cntL_nil, cntL_cons]; omega
  | .con hd k ps, v, r, h => by
    simp only [Pat.split] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨bs, hb, rfl⟩ := h
      simp only [copies_flow hb, cntL_nil, cntL_cons]; omega
    · split at h
      · have := splitL_flow ps h
        simpa only [cnt_plain] using this
      · simp at h

theorem splitL_flow : ∀ (qs : List Pat) {vs : List Val} {r : Parts}, splitL qs vs = some r →
    cntB u r.binds + cntL u r.rest = cntL u vs
  | [], [], r, h => by
    simp only [splitL, Option.some.injEq] at h
    subst h; rfl
  | [], _ :: _, r, h => by simp [splitL] at h
  | _ :: _, [], r, h => by simp [splitL] at h
  | q :: qs, v :: vs, r, h => by
    simp only [splitL] at h
    split at h
    · rename_i a b ha hb
      simp only [Option.some.injEq] at h
      subst h
      have h1 := split_flow q ha
      have h2 := splitL_flow qs hb
      simp only [cntB_append, cntL_append, cntL_cons]; omega
    · simp at h

end

theorem bindPat_flow {E E' : Env} {s s' : St} {q : Pat} {a : Addr}
    (h : bindPat E s q a = some (E', s')) : ∃ n, Grow j E E' n ∧
      bal u s' = bal u s ∧ lim u s' = lim u s ∧
      slots j s'.store = n + slots j s.store ∧ s'.temps = s.temps := by
  simp only [bindPat] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · split at h
      · simp only [Option.some.injEq] at h
        obtain ⟨n, hg, h1, h2, h3, h4⟩ := declareAll_flow (u := u) (j := j) h
        exact ⟨n, hg, by rw [h1, refs_flow]; omega, h2, h3, h4⟩
      · split at h
        · split at h
          · rename_i w s1 _ ht
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨ps, hp, hd⟩ := h
            obtain ⟨n, hg, h1, h2, h3, h4⟩ := declareAll_flow (u := u) (j := j) hd
            have ft := take_flow (u := u) (j := j) ht
            have fs := split_flow (u := u) q hp
            simp only [bal_dropAll, lim_dropAll, store_dropAll, temps_dropAll] at h1 h2 h3 h4
            exact ⟨n, hg, by omega, by omega, by omega, by rw [h4, ft.2.2.2]⟩
          · simp at h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨bs, hb, hd⟩ := h
          obtain ⟨n, hg, h1, h2, h3, h4⟩ := declareAll_flow (u := u) (j := j) hd
          exact ⟨n, hg, by rw [h1, copies_flow hb]; omega, h2, h3, h4⟩

end Env

section Run

variable {u j : Nat} {α β : Type}

def Res.Sat (u b m : Nat) (Q : α → St → Prop) : Res α → Prop
  | .ok a s => Q a s
  | .trap _ _ s => bal u s + m ≤ b + lim u s
  | .stuck _ => True
  | .timeout => True

theorem Sat.step {r : Res α} {f : α → St → Res β} {Q1 : α → St → Prop} {Q : β → St → Prop}
    {b m b1 m1 : Nat} (h : r.Sat u b1 m1 Q1) (hb : b1 + m ≤ b + m1)
    (hf : ∀ a s, Q1 a s → (f a s).Sat u b m Q) : (r.bind f).Sat u b m Q := by
  cases r with
  | ok a s => exact hf a s h
  | trap k l s => simp only [Res.bind, Res.Sat] at h ⊢; omega
  | stuck l => trivial
  | timeout => trivial

theorem Sat.last {r : Res α} {Q1 Q : α → St → Prop} {b m b1 m1 : Nat} (h : r.Sat u b1 m1 Q1)
    (hb : b1 + m ≤ b + m1) (hf : ∀ a s, Q1 a s → Q a s) : r.Sat u b m Q := by
  cases r with
  | ok a s => exact hf a s h
  | trap k l s => simp only [Res.Sat] at h ⊢; omega
  | stuck l => trivial
  | timeout => trivial

theorem Sat.need {l : Nat} {o : Option α} {f : α → Res β} {Q : β → St → Prop} {b m : Nat}
    (h : ∀ a, o = some a → (f a).Sat u b m Q) : (need l o f).Sat u b m Q := by
  cases o with
  | none => trivial
  | some a => exact h a rfl

theorem Sat.core {l : Nat} {s : St} {r : StaveCore.Res StaveCore.Val} {Q : Val → St → Prop} {b m : Nat}
    (hb : bal u s + m ≤ b + lim u s) (h : ∀ v, Q (.sc v) s) : (core l s r).Sat u b m Q := by
  cases r with
  | ok v => exact h v
  | trap k => exact hb
  | stuck => trivial
  | timeout => trivial

abbrev Flow (u j : Nat) (s : St) (o e : Nat) (s' : St) : Prop :=
  bal u s' + o + lim u s = bal u s + lim u s' ∧
    slots j s'.store + s.temps.count j = s'.temps.count j + e + slots j s.store

abbrev Calm (u j : Nat) (s : St) (i o e : Nat) (s' : St) : Prop :=
  bal u s' + o + lim u s = bal u s + i + lim u s' ∧ slots j s'.store = e + slots j s.store ∧
    s'.temps = s.temps

def cntS (u : Nat) : Sig → Nat
  | .ret v => cnt u v
  | _ => 0

abbrev VSat (u j : Nat) (s : St) (w : α → Nat) (r : Res α) : Prop :=
  r.Sat u (bal u s) (lim u s) fun a s' => Flow u j s (w a) 0 s'

abbrev PSat (u j : Nat) (s : St) (r : Res α) : Prop :=
  r.Sat u (bal u s) (lim u s) fun _ s' => Flow u j s 0 0 s'

abbrev XSat (u j : Nat) (E : Env) (s : St) (r : Res (Sig × Env)) : Prop :=
  r.Sat u (bal u s) (lim u s) fun p s' => ∃ e, Grow j E p.2 e ∧ Flow u j s (cntS u p.1) e s'

abbrev BSat (u j : Nat) (E : Env) (s : St) (r : Res (Sig × Env)) : Prop :=
  r.Sat u (bal u s) (lim u s) fun p s' => ∃ e, Grow j E p.2 e ∧ Calm u j s 0 (cntS u p.1) e s'

abbrev LSat (u j : Nat) (E : Env) (s : St) (i : Nat) (r : Res (Sig × Env)) : Prop :=
  r.Sat u (bal u s + i) (lim u s) fun p s' => p.2 = E ∧ Calm u j s i (cntS u p.1) 0 s'

theorem Sat.value {f : St → Res Val} {s : St} (h : ∀ s, VSat u j s (cnt u) (f s)) :
    (stmtScope s f).Sat u (bal u s) (lim u s) fun v s' => Calm u j s 0 (cnt u v) 0 s' := by
  refine Sat.step (h { s with temps := [] }) (by simp) fun v s1 ⟨h1, h2⟩ => ?_
  simp only [bal_temps, lim_temps, List.count_nil] at h1 h2
  refine ⟨?_, ?_, rfl⟩
  · simp only [bal_temps, lim_temps, bal_freeAll, lim_freeAll]; omega
  · simp only [slots_freeAll]; omega

theorem Sat.stmt {f : St → Res (Sig × Env)} {E : Env} {s : St} (h : ∀ s, XSat u j E s (f s)) :
    BSat u j E s (stmtScope s f) := by
  refine Sat.step (h { s with temps := [] }) (by simp) fun v s1 ⟨e, hg, h1, h2⟩ => ?_
  simp only [bal_temps, lim_temps, List.count_nil] at h1 h2
  refine ⟨e, hg, ?_, ?_, rfl⟩
  · simp only [bal_temps, lim_temps, bal_freeAll, lim_freeAll]; omega
  · simp only [slots_freeAll]; omega

theorem Sat.scope {E E1 : Env} {s : St} {n : Nat} {r : Res (Sig × Env)} (hg : Grow j E E1 n)
    (h : BSat u j E1 s r) : (inScope E r).Sat u (bal u s) (lim u s) fun p s' =>
      p.2 = E ∧ bal u s' + cntS u p.1 + lim u s = bal u s + lim u s' ∧
        slots j s'.store = slots j s.store - n ∧ s'.temps = s.temps := by
  refine Sat.step h (by omega) fun p s1 ⟨e, he, h1, h2, h3⟩ => ?_
  have hn := (hg.trans he).newer
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [bal_freeAll, lim_freeAll]; omega
  · simp only [slots_freeAll, hn]; omega
  · simp only [temps_freeAll, h3]

structure Kept (P : Prog) (u j n : Nat) : Prop where
  eval : ∀ E l e s, VSat u j s (cnt u) (eval P n E l e s)
  args : ∀ E l es s, VSat u j s (cntL u) (evalArgs P n E l es s)
  place : ∀ E l p s, PSat u j s (evalPlace P n E l p s)
  words : ∀ E l ps s, PSat u j s (evalWords P n E l ps s)
  call : ∀ l f vs s, (callFn P n l f vs s).Sat u (bal u s + cntL u vs) (lim u s)
    fun v s' => Calm u j s (cntL u vs) (cnt u v) 0 s'
  stmt : ∀ E l st s, XSat u j E s (execS P n E l st s)
  range : ∀ E l x t body z stop s, LSat u j E s 0 (execRange P n E l x t body z stop s)
  items : ∀ E l q body vs s, LSat u j E s (cntL u vs) (execItems P n E l q body vs s)
  body : ∀ E l ss s, BSat u j E s (exec P n E l ss s)

theorem Kept.zero (P : Prog) : Kept P u j 0 :=
  ⟨fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial,
    fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ _ => trivial, fun _ _ _ _ => trivial⟩

variable {P : Prog} {n : Nat}

theorem flow_same {s : St} : Flow u j s 0 0 s := ⟨by omega, by omega⟩

theorem Kept.eval_succ (ih : Kept P u j n) (E : Env) (l : Nat) (e : Expr) (s : St) :
    VSat u j s (cnt u) (StaveOwn.eval P (n + 1) E l e s) := by
  cases e with
  | int t z => exact flow_same
  | «opaque» t z => exact flow_same
  | bool b => exact flow_same
  | copy p =>
    refine Sat.step (ih.place E l p s) (by omega) fun a s1 ⟨h1, k1⟩ => Sat.need fun v _ => ?_
    split
    · rename_i hv
      exact ⟨by rw [cnt_of_isEmpty hv]; omega, by omega⟩
    · trivial
  | move x =>
    refine Sat.need fun i _ => Sat.need fun r hr => ?_
    obtain ⟨v, s1⟩ := r
    obtain ⟨h1, h2, h3, h4⟩ := take_flow (u := u) (j := j) hr
    exact ⟨by simp only; omega, by simp only [h4]; omega⟩
  | ref b p =>
    refine Sat.step (ih.place E l p s) (by omega) fun a s1 h1 => ?_
    split
    · exact h1
    · trivial
  | sub b p e1 e2 =>
    refine Sat.step (ih.place E l p s) (by omega) fun a s1 ⟨h1, k1⟩ => ?_
    refine Sat.step (ih.eval E l e1 s1) (by omega) fun v1 s2 ⟨h2, k2⟩ => ?_
    refine Sat.step (ih.eval E l e2 s2) (by omega) fun v2 s3 ⟨h3, k3⟩ => ?_
    refine Sat.need fun w _ => Sat.need fun lo hlo => Sat.need fun hi hhi => ?_
    have z1 : cnt u v1 = 0 := by cases v1 <;> simp_all [Val.idx]
    have z2 : cnt u v2 = 0 := by cases v2 <;> simp_all [Val.idx]
    split
    · exact ⟨by simp only [cnt_ref]; omega, by omega⟩
    · simp only [Res.Sat]; omega
  | len p =>
    refine Sat.step (ih.place E l p s) (by omega) fun a s1 ⟨h1, k1⟩ => Sat.need fun w _ => ?_
    exact ⟨by simp only [cnt_sc]; omega, by omega⟩
  | un op e =>
    refine Sat.step (ih.eval E l e s) (by omega) fun v s1 ⟨h1, k1⟩ => Sat.need fun a ha => ?_
    have z1 : cnt u v = 0 := by cases v <;> simp_all [Val.scalar]
    exact Sat.core (by omega) fun w => ⟨by simp only [cnt_sc]; omega, by omega⟩
  | bin op e1 e2 =>
    refine Sat.step (ih.eval E l e1 s) (by omega) fun v1 s1 ⟨h1, k1⟩ => ?_
    refine Sat.step (ih.eval E l e2 s1) (by omega) fun v2 s2 ⟨h2, k2⟩ => ?_
    refine Sat.need fun a ha => Sat.need fun b hb => ?_
    have z1 : cnt u v1 = 0 := by cases v1 <;> simp_all [Val.scalar]
    have z2 : cnt u v2 = 0 := by cases v2 <;> simp_all [Val.scalar]
    exact Sat.core (by omega) fun w => ⟨by simp only [cnt_sc]; omega, by omega⟩
  | cmp op e1 e2 =>
    refine Sat.step (ih.eval E l e1 s) (by omega) fun v1 s1 ⟨h1, k1⟩ => ?_
    refine Sat.step (ih.eval E l e2 s1) (by omega) fun v2 s2 ⟨h2, k2⟩ => ?_
    refine Sat.need fun a ha => Sat.need fun b hb => ?_
    have z1 : cnt u v1 = 0 := by cases v1 <;> simp_all [Val.scalar]
    have z2 : cnt u v2 = 0 := by cases v2 <;> simp_all [Val.scalar]
    exact Sat.core (by omega) fun w => ⟨by simp only [cnt_sc]; omega, by omega⟩
  | land e1 e2 =>
    refine Sat.step (ih.eval E l e1 s) (by omega) fun v1 s1 ⟨h1, k1⟩ => Sat.need fun b hb => ?_
    split
    · have z1 : cnt u v1 = 0 := by cases v1 <;> simp_all [Val.truth]
      exact Sat.last (ih.eval E l e2 s1) (by omega) fun v2 s2 ⟨h2, k2⟩ => ⟨by omega, by omega⟩
    · exact ⟨h1, k1⟩
  | lor e1 e2 =>
    refine Sat.step (ih.eval E l e1 s) (by omega) fun v1 s1 ⟨h1, k1⟩ => Sat.need fun b hb => ?_
    split
    · exact ⟨h1, k1⟩
    · have z1 : cnt u v1 = 0 := by cases v1 <;> simp_all [Val.truth]
      exact Sat.last (ih.eval E l e2 s1) (by omega) fun v2 s2 ⟨h2, k2⟩ => ⟨by omega, by omega⟩
  | cast k e t =>
    refine Sat.step (ih.eval E l e s) (by omega) fun v s1 ⟨h1, k1⟩ => Sat.need fun a ha => ?_
    have z1 : cnt u v = 0 := by cases v <;> simp_all [Val.scalar]
    exact Sat.core (by omega) fun w => ⟨by simp only [cnt_sc]; omega, by omega⟩
  | ifte c e1 e2 =>
    refine Sat.step (Sat.value (ih.eval E l c)) (by omega) fun v s1 ⟨h1, k1, t1⟩ => Sat.need fun b hb => ?_
    have z1 : cnt u v = 0 := by cases v <;> simp_all [Val.truth]
    rw [z1] at h1
    split
    · refine Sat.last (Sat.value (ih.eval E l e1)) (by omega) fun v2 s2 ⟨h2, k2, t2⟩ => ⟨by omega, ?_⟩
      rw [t2, t1]; omega
    · refine Sat.last (Sat.value (ih.eval E l e2)) (by omega) fun v2 s2 ⟨h2, k2, t2⟩ => ⟨by omega, ?_⟩
      rw [t2, t1]; omega
  | con h k es =>
    refine Sat.step (ih.args E l es s) (by omega) fun vs s1 ⟨h1, k1⟩ => Sat.need fun r hr => ?_
    obtain ⟨v, s2⟩ := r
    obtain ⟨h2, h3, h4⟩ := build_flow (u := u) (j := j) hr
    exact ⟨by simp only; omega, by simp only [h4]; omega⟩
  | arr es => exact Sat.step (ih.args E l es s) (by omega) fun vs s1 h1 => h1
  | call f es =>
    refine Sat.step (ih.args E l es s) (by omega) fun vs s1 ⟨h1, k1⟩ => ?_
    exact Sat.last (ih.call l f vs s1) (by omega) fun v s2 ⟨h2, k2, t2⟩ =>
      ⟨by omega, by rw [t2]; omega⟩
  | replace r e =>
    refine Sat.step (ih.eval E l r s) (by omega) fun vr s1 ⟨h1, k1⟩ => ?_
    refine Sat.step (ih.eval E l e s1) (by omega) fun v s2 ⟨h2, k2⟩ => ?_
    refine Sat.need fun a ha => Sat.need fun p hp => Sat.need fun old ho => ?_
    have z1 : cnt u vr = 0 := by cases vr <;> simp_all [Val.addr]
    obtain ⟨o, s3⟩ := p
    dsimp only at ho
    subst ho
    obtain ⟨h3, h4, h5, h6⟩ := put_flow (u := u) (j := j) hp
    simp only [cntO] at h3
    exact ⟨by simp only; omega, by simp only [h6]; omega⟩
  | swap r1 r2 =>
    refine Sat.step (ih.eval E l r1 s) (by omega) fun v1 s1 ⟨h1, k1⟩ => ?_
    refine Sat.step (ih.eval E l r2 s1) (by omega) fun v2 s2 ⟨h2, k2⟩ => ?_
    refine Sat.need fun a ha => Sat.need fun b hb => Sat.need fun s3 hs => ?_
    have z1 : cnt u v1 = 0 := by cases v1 <;> simp_all [Val.addr]
    have z2 : cnt u v2 = 0 := by cases v2 <;> simp_all [Val.addr]
    obtain ⟨h3, h4, h5, h6⟩ := exchange_flow (u := u) (j := j) hs
    exact ⟨by simp only [cnt_unit]; omega, by rw [h6]; omega⟩
  | drop e =>
    refine Sat.step (ih.eval E l e s) (by omega) fun v s1 ⟨h1, k1⟩ => ?_
    exact ⟨by simp only [cnt_unit, bal_drop, lim_drop]; omega, by simp only [store_drop, temps_drop]; omega⟩

theorem Kept.args_succ (ih : Kept P u j n) (E : Env) (l : Nat) (es : List Expr) (s : St) :
    VSat u j s (cntL u) (StaveOwn.evalArgs P (n + 1) E l es s) := by
  cases es with
  | nil => exact flow_same
  | cons e es =>
    refine Sat.step (ih.eval E l e s) (by omega) fun v s1 ⟨h1, k1⟩ => ?_
    refine Sat.step (ih.args E l es s1) (by omega) fun vs s2 ⟨h2, k2⟩ => ?_
    exact ⟨by simp only [cntL_cons]; omega, by omega⟩

theorem Kept.place_succ (ih : Kept P u j n) (E : Env) (l : Nat) (p : Place) (s : St) :
    PSat u j s (StaveOwn.evalPlace P (n + 1) E l p s) := by
  cases p with
  | var x => exact Sat.need fun i _ => flow_same
  | tmp e =>
    refine Sat.step (ih.eval E l e s) (by omega) fun v s1 ⟨h1, k1⟩ => ⟨?_, ?_⟩
    · simp only [bal_temps, lim_temps, bal_new, lim_new, cntO]; omega
    · simp only [slots_new, List.count_cons, beq_iff_eq]; omega
  | field p i =>
    exact Sat.step (ih.place E l p s) (by omega) fun a s1 h1 => Sat.need fun _ _ => h1
  | index p e =>
    refine Sat.step (ih.place E l p s) (by omega) fun a s1 ⟨h1, k1⟩ => ?_
    refine Sat.step (ih.eval E l e s1) (by omega) fun v s2 ⟨h2, k2⟩ => ?_
    refine Sat.need fun w _ => Sat.need fun i hi => ?_
    have z1 : cnt u v = 0 := by cases v <;> simp_all [Val.idx]
    split
    · exact ⟨by omega, by omega⟩
    · simp only [Res.Sat]; omega
  | deref p =>
    exact Sat.step (ih.place E l p s) (by omega) fun a s1 h1 =>
      Sat.need fun _ _ => Sat.need fun _ _ => h1

theorem Kept.words_succ (ih : Kept P u j n) (E : Env) (l : Nat) (ps : List Place) (s : St) :
    PSat u j s (StaveOwn.evalWords P (n + 1) E l ps s) := by
  cases ps with
  | nil => exact flow_same
  | cons p ps =>
    refine Sat.step (ih.place E l p s) (by omega) fun a s1 ⟨h1, k1⟩ => ?_
    refine Sat.need fun _ _ => Sat.need fun _ _ => Sat.need fun _ _ => ?_
    refine Sat.step (ih.words E l ps s1) (by omega) fun ws s2 ⟨h2, k2⟩ => ?_
    exact ⟨by omega, by omega⟩

theorem Kept.call_succ (ih : Kept P u j n) (l : Nat) (f : FnId) (vs : List Val) (s : St) :
    (StaveOwn.callFn P (n + 1) l f vs s).Sat u (bal u s + cntL u vs) (lim u s)
      fun v s' => Calm u j s (cntL u vs) (cnt u v) 0 s' := by
  refine Sat.need fun fd _ => Sat.need fun r hr => ?_
  obtain ⟨E1, s1⟩ := r
  obtain ⟨m, hg, h1, h2, h3, h4⟩ := bindParams_flow (u := u) (j := j) hr
  refine Sat.step (Sat.scope hg (ih.body E1 l fd.body s1)) (by omega) fun p s2 ⟨_, h5, h6, h7⟩ => ?_
  obtain ⟨g, E2⟩ := p
  dsimp only at h5 ⊢
  cases g with
  | ret v =>
    simp only [cntS] at h5
    exact ⟨by omega, by omega, by rw [h7, h4]⟩
  | normal =>
    simp only [cntS] at h5
    simp only [finish]
    split
    · exact ⟨by simp only [cnt_unit]; omega, by omega, by rw [h7, h4]⟩
    · trivial
  | brk => trivial
  | cont => trivial

theorem calm_flow {s s' : St} {o e : Nat} (h : Calm u j s 0 o e s') : Flow u j s o e s' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by omega, by rw [h3]; omega⟩

theorem Kept.stmt_succ (ih : Kept P u j n) (E : Env) (l : Nat) (st : Stmt) (s : St) :
    XSat u j E s (StaveOwn.execS P (n + 1) E l st s) := by
  have inner : ∀ (ss : List Stmt) (s1 : St) (E1 : Env) (k : Nat), Grow j E E1 k →
      bal u s1 + lim u s = bal u s + lim u s1 →
      slots j s1.store + s.temps.count j = s1.temps.count j + k + slots j s.store →
      k ≤ slots j s1.store → XSat u j E s (inScope E (StaveOwn.exec P n E1 l ss s1)) := by
    intro ss s1 E1 k hg h1 k1 hk
    refine Sat.last (Sat.scope hg (ih.body E1 l ss s1)) (by omega) fun p s2 ⟨hp, h2, k2, t2⟩ => ?_
    refine ⟨0, .same hp, by omega, ?_⟩
    rw [t2]; omega
  cases st with
  | «at» l st => exact ih.stmt E l st s
  | decl x mt τ e =>
    cases e with
    | none =>
      refine ⟨_, Grow.one E x s.next, ?_, ?_⟩
      · simp only [declare, bal_new, lim_new, cntO, cntS]; omega
      · simp only [declare, slots_new, temps_new]; omega
    | some e =>
      refine Sat.step (ih.eval E l e s) (by omega) fun v s1 ⟨h1, k1⟩ => ?_
      refine ⟨_, Grow.one E x s1.next, ?_, ?_⟩
      · simp only [declare, bal_new, lim_new, cntO, cntS]; omega
      · simp only [declare, slots_new, temps_new]; omega
  | letP q p =>
    refine Sat.step (ih.place E l p s) (by omega) fun a s1 ⟨h1, k1⟩ => Sat.need fun r hr => ?_
    obtain ⟨E1, s2⟩ := r
    obtain ⟨k, hg, h2, h3, h4, h5⟩ := bindPat_flow (u := u) (j := j) hr
    exact ⟨k, hg, by simp only [cntS]; omega, by simp only [h5]; omega⟩
  | assign p e =>
    refine Sat.step (ih.place E l p s) (by omega) fun a s1 ⟨h1, k1⟩ => ?_
    refine Sat.step (ih.eval E l e s1) (by omega) fun v s2 ⟨h2, k2⟩ => Sat.need fun r hr => ?_
    obtain ⟨old, s3⟩ := r
    obtain ⟨h3, h4, h5, h6⟩ := put_flow (u := u) (j := j) hr
    cases old with
    | none =>
      simp only [cntO] at h3
      exact ⟨0, .refl E, by simp only [cntS]; omega, by simp only [h6]; omega⟩
    | some w =>
      simp only [cntO] at h3
      exact ⟨0, .refl E, by simp only [cntS, bal_drop, lim_drop]; omega,
        by simp only [store_drop, temps_drop, h6]; omega⟩
  | opAssign op p e =>
    refine Sat.step (ih.place E l p s) (by omega) fun a s1 ⟨h1, k1⟩ => Sat.need fun v1 _ => ?_
    refine Sat.step (ih.eval E l e s1) (by omega) fun v2 s2 ⟨h2, k2⟩ => ?_
    refine Sat.need fun x _ => Sat.need fun y hy => ?_
    have z2 : cnt u v2 = 0 := by cases v2 <;> simp_all [Val.scalar]
    refine Sat.step (Q1 := fun v s' => cnt u v = 0 ∧ s' = s2) (b1 := bal u s2) (m1 := lim u s2)
      (Sat.core (by omega) fun w => ⟨rfl, rfl⟩) (by omega) fun v s' ⟨z3, hs⟩ => Sat.need fun r hr => ?_
    subst hs
    obtain ⟨old, s3⟩ := r
    obtain ⟨h3, h4, h5, h6⟩ := put_flow (u := u) (j := j) hr
    dsimp only
    split
    · simp only [cntO, cnt_sc] at h3
      exact ⟨0, .refl E, by simp only [cntS]; omega, by simp only [h6]; omega⟩
    · trivial
  | expr e =>
    refine Sat.step (ih.eval E l e s) (by omega) fun v s1 ⟨h1, k1⟩ => ?_
    split
    · exact ⟨0, .refl E, by simpa only [cntS, cnt_sc] using h1, k1⟩
    · trivial
  | print tag ps =>
    refine Sat.step (ih.words E l ps s) (by omega) fun ws s1 ⟨h1, k1⟩ => ?_
    refine ⟨0, .refl E, ?_, k1⟩
    have : bal u { s1 with out := .print tag ws :: s1.out } = bal u s1 := rfl
    have : lim u { s1 with out := .print tag ws :: s1.out } = lim u s1 := rfl
    simp only [cntS, *]
  | ifte c a b =>
    refine Sat.step (Sat.value (ih.eval E l c)) (by omega) fun v s1 ⟨h1, k1, t1⟩ => Sat.need fun t ht => ?_
    have z1 : cnt u v = 0 := by cases v <;> simp_all [Val.truth]
    split
    · exact inner a s1 E 0 (.refl E) (by omega) (by rw [t1]; omega) (by omega)
    · exact inner b s1 E 0 (.refl E) (by omega) (by rw [t1]; omega) (by omega)
  | matchS p arms =>
    refine Sat.step (ih.place E l p s) (by omega) fun a s1 ⟨h1, k1⟩ => ?_
    refine Sat.need fun arm _ => Sat.need fun r hr => ?_
    obtain ⟨E1, s2⟩ := r
    obtain ⟨k, hg, h2, h3, h4, h5⟩ := bindPat_flow (u := u) (j := j) hr
    exact inner arm.2 s2 E1 k hg (by omega) (by rw [h5]; omega) (by omega)
  | whileS c body =>
    refine Sat.step (Sat.value (ih.eval E l c)) (by omega) fun v s1 ⟨h1, k1, t1⟩ => Sat.need fun t ht => ?_
    have z1 : cnt u v = 0 := by cases v <;> simp_all [Val.truth]
    have again : ∀ s2, bal u s2 + lim u s1 = bal u s1 + lim u s2 → slots j s2.store = slots j s1.store →
        s2.temps = s1.temps → XSat u j E s (StaveOwn.execS P n E l (.whileS c body) s2) := by
      intro s2 h2 k2 t2
      refine Sat.last (ih.stmt E l _ s2) (by omega) fun p s3 ⟨e, hg, h3, k3⟩ => ⟨e, hg, by omega, ?_⟩
      rw [t2, t1] at k3; omega
    split
    · refine Sat.step (Sat.scope (.refl E) (ih.body E l body s1)) (by omega)
        fun p s2 ⟨_, h2, k2, t2⟩ => ?_
      obtain ⟨g, E2⟩ := p
      cases g with
      | normal => exact again s2 (by simp only [cntS] at h2; omega) k2 t2
      | cont => exact again s2 (by simp only [cntS] at h2; omega) k2 t2
      | brk =>
        simp only [cntS] at h2
        exact ⟨0, .refl E, by simp only [cntS]; omega, by rw [t2, t1]; omega⟩
      | ret w =>
        simp only [cntS] at h2
        exact ⟨0, .refl E, by simp only [cntS]; omega, by rw [t2, t1]; omega⟩
    · exact ⟨0, .refl E, by simp only [cntS]; omega, by rw [t1]; omega⟩
  | loopS body =>
    have again : ∀ s2, bal u s2 + lim u s = bal u s + lim u s2 → slots j s2.store = slots j s.store →
        s2.temps = s.temps → XSat u j E s (StaveOwn.execS P n E l (.loopS body) s2) := by
      intro s2 h2 k2 t2
      refine Sat.last (ih.stmt E l _ s2) (by omega) fun p s3 ⟨e, hg, h3, k3⟩ => ⟨e, hg, by omega, ?_⟩
      rw [t2] at k3; omega
    refine Sat.step (Sat.scope (.refl E) (ih.body E l body s)) (by omega) fun p s2 ⟨_, h2, k2, t2⟩ => ?_
    obtain ⟨g, E2⟩ := p
    cases g with
    | normal => exact again s2 (by simp only [cntS] at h2; omega) k2 t2
    | cont => exact again s2 (by simp only [cntS] at h2; omega) k2 t2
    | brk =>
      simp only [cntS] at h2
      exact ⟨0, .refl E, by simp only [cntS]; omega, by rw [t2]; omega⟩
    | ret w =>
      simp only [cntS] at h2
      exact ⟨0, .refl E, by simp only [cntS]; omega, by rw [t2]; omega⟩
  | forRange x t lo hi incl body =>
    refine Sat.step (ih.eval E l lo s) (by omega) fun v1 s1 ⟨h1, k1⟩ => ?_
    refine Sat.step (ih.eval E l hi s1) (by omega) fun v2 s2 ⟨h2, k2⟩ => ?_
    split
    · simp only [cnt_sc] at h1 h2
      refine Sat.need fun a _ => Sat.need fun b _ => ?_
      refine Sat.last (ih.range E l x t body _ _ s2) (by omega) fun p s3 ⟨hp, h3, k3, t3⟩ => ?_
      exact ⟨0, .same hp, by omega, by rw [t3]; omega⟩
    · trivial
  | forArr q e body =>
    refine Sat.step (ih.eval E l e s) (by omega) fun v s1 ⟨h1, k1⟩ => ?_
    split
    · simp only [cnt_arr] at h1
      refine Sat.last (ih.items E l q body _ s1) (by omega) fun p s2 ⟨hp, h2, k2, t2⟩ => ?_
      exact ⟨0, .same hp, by omega, by rw [t2]; omega⟩
    · trivial
  | brk => exact ⟨0, .refl E, flow_same⟩
  | cont => exact ⟨0, .refl E, flow_same⟩
  | ret e =>
    cases e with
    | none => exact ⟨0, .refl E, flow_same⟩
    | some e =>
      exact Sat.step (ih.eval E l e s) (by omega) fun v s1 h1 => ⟨0, .refl E, h1⟩
  | block ss => exact inner ss s E 0 (.refl E) (by omega) (by omega) (by omega)

theorem Kept.range_succ (ih : Kept P u j n) (E : Env) (l : Nat) (x : VarId) (t : StaveCore.IntTy)
    (body : List Stmt) (z stop : Int) (s : St) :
    LSat u j E s 0 (StaveOwn.execRange P (n + 1) E l x t body z stop s) := by
  simp only [StaveOwn.execRange]
  split
  · have again : ∀ s2, bal u s2 + lim u s = bal u s + lim u s2 → slots j s2.store = slots j s.store →
        s2.temps = s.temps → LSat u j E s 0 (StaveOwn.execRange P n E l x t body (z + 1) stop s2) := by
      intro s2 h2 k2 t2
      refine Sat.last (ih.range E l x t body (z + 1) stop s2) (by omega)
        fun p s3 ⟨hp, h3, k3, t3⟩ => ⟨hp, by omega, by omega, by rw [t3, t2]⟩
    refine Sat.step (Sat.scope (Grow.one E x s.next) (ih.body _ l body _))
      (by simp only [bal_new, lim_new, cntO, cnt_sc]; omega) fun p s2 ⟨_, h2, k2, t2⟩ => ?_
    simp only [bal_new, lim_new, cntO, cnt_sc, slots_new, temps_new] at h2 k2 t2
    obtain ⟨g, E2⟩ := p
    cases g with
    | normal =>
      simp only [cntS] at h2
      exact again s2 (by omega) (by omega) t2
    | cont =>
      simp only [cntS] at h2
      exact again s2 (by omega) (by omega) t2
    | brk =>
      simp only [cntS] at h2
      exact ⟨rfl, by simp only [cntS]; omega, by omega, t2⟩
    | ret w =>
      simp only [cntS] at h2
      exact ⟨rfl, by simp only [cntS]; omega, by omega, t2⟩
  · exact ⟨rfl, by simp only [cntS], by omega, rfl⟩

theorem Kept.items_succ (ih : Kept P u j n) (E : Env) (l : Nat) (q : Pat) (body : List Stmt)
    (vs : List Val) (s : St) :
    LSat u j E s (cntL u vs) (StaveOwn.execItems P (n + 1) E l q body vs s) := by
  cases vs with
  | nil => exact ⟨rfl, by simp only [cntS, cntL_nil], by omega, rfl⟩
  | cons v vs =>
    refine Sat.need fun r hr => ?_
    obtain ⟨E1, s1⟩ := r
    obtain ⟨k, hg, h1, h2, h3, h4⟩ := bindPat_flow (u := u) (j := j) hr
    simp only [bal_new, lim_new, slots_new, temps_new, cntO] at h1 h2 h3 h4
    refine Sat.step (Sat.scope hg (ih.body E1 l body s1)) (by simp only [cntL_cons]; omega)
      fun p s2 ⟨_, h5, k5, t5⟩ => ?_
    have again : cntS u p.1 = 0 →
        LSat u j E s (cntL u (v :: vs)) (StaveOwn.execItems P n E l q body vs (s2.free s.next)) := by
      intro hz
      refine Sat.last (ih.items E l q body vs (s2.free s.next))
        (by simp only [bal_free, lim_free, cntL_cons]; omega) fun p s3 ⟨hp, h6, k6, t6⟩ => ?_
      simp only [bal_free, lim_free, slots_free, temps_free] at h6 k6 t6
      exact ⟨hp, by simp only [cntL_cons]; omega, by omega, by rw [t6, t5, h4]⟩
    have leave : ∀ g, cntS u g = cntS u p.1 →
        LSat u j E s (cntL u (v :: vs)) (.ok (g, E) ((s2.free s.next).dropAll vs)) := by
      intro g hz
      refine ⟨rfl, ?_, ?_, ?_⟩
      · simp only [bal_dropAll, lim_dropAll, bal_free, lim_free, cntL_cons]; omega
      · simp only [store_dropAll, slots_free]; omega
      · simp only [temps_dropAll, temps_free, t5, h4]
    obtain ⟨g, E2⟩ := p
    cases g with
    | normal => exact again rfl
    | cont => exact again rfl
    | brk => exact leave .normal rfl
    | ret w => exact leave (.ret w) rfl

theorem Kept.body_succ (ih : Kept P u j n) (E : Env) (l : Nat) (ss : List Stmt) (s : St) :
    BSat u j E s (StaveOwn.exec P (n + 1) E l ss s) := by
  cases ss with
  | nil => exact ⟨0, .refl E, by simp only [cntS], by omega, rfl⟩
  | cons st ss =>
    refine Sat.step (Sat.stmt (ih.stmt E l st)) (by omega) fun p s1 ⟨e, hg, h1, k1, t1⟩ => ?_
    obtain ⟨g, E1⟩ := p
    cases g with
    | normal =>
      simp only [cntS] at h1
      refine Sat.last (ih.body E1 l ss s1) (by omega) fun p s2 ⟨e2, hg2, h2, k2, t2⟩ => ?_
      exact ⟨e + e2, hg.trans hg2, by omega, by omega, by rw [t2, t1]⟩
    | brk => exact ⟨e, hg, h1, k1, t1⟩
    | cont => exact ⟨e, hg, h1, k1, t1⟩
    | ret w => exact ⟨e, hg, h1, k1, t1⟩

theorem kept (P : Prog) (u j : Nat) : ∀ n, Kept P u j n
  | 0 => .zero P
  | n + 1 =>
    have ih := kept P u j n
    ⟨ih.eval_succ, ih.args_succ, ih.place_succ, ih.words_succ, ih.call_succ, ih.stmt_succ,
      ih.range_succ, ih.items_succ, ih.body_succ⟩

end Run

section Whole

theorem out_le_bal (u : Nat) (s : St) : (uids s.out).count u ≤ bal u s := Nat.le_add_left _ _

theorem dropped_eq (m : Nat) (s : St) (e : End) : (Outcome.mk m s.out.reverse e).dropped = (uids s.out).reverse :=
  uids_reverse s.out

theorem run_flow (n : Nat) (P : Prog) (u j : Nat) :
    (callFn P n 0 P.main [] {}).Sat u 0 0 fun v s =>
      bal u s + cnt u v = lim u s ∧ slots j s.store = 0 :=
  Sat.last ((kept P u j n).call 0 P.main [] {}) (Nat.le_refl _) fun v s ⟨h, k, _⟩ => by
    have h0 : bal u {} = 0 := rfl
    have h1 : lim u {} = 0 := rfl
    have h2 : slots j ({} : St).store = 0 := rfl
    rw [h0, h1, cntL_nil] at h
    rw [h2] at k
    exact ⟨by omega, by omega⟩

theorem dropped_count_le (n : Nat) (P : Prog) (u : Nat) :
    (run n P).dropped.count u ≤ if u < (run n P).made then 1 else 0 := by
  have h := run_flow n P u 0
  have zero : ∀ e, (Outcome.mk 0 [] e).dropped.count u ≤ if u < 0 then 1 else 0 := fun _ => Nat.zero_le _
  unfold run
  generalize callFn P n 0 P.main [] {} = r at h
  unfold observe
  split
  · have := out_le_bal u ‹St›
    simp only [Res.Sat, cnt_sc] at h
    rw [dropped_eq, List.count_reverse]
    exact Nat.le_trans this (Nat.le_of_eq h.1)
  · have := out_le_bal u ‹St›
    simp only [Res.Sat, cnt_sc] at h
    rw [dropped_eq, List.count_reverse]
    exact Nat.le_trans this (Nat.le_of_eq h.1)
  · exact zero _
  · have := out_le_bal u ‹St›
    simp only [Res.Sat] at h
    rw [dropped_eq, List.count_reverse]
    exact Nat.le_trans this (by simpa [lim] using h)
  · exact zero _
  · exact zero _

theorem dropped_count_exit {n : Nat} {P : Prog} {c : Nat} (hc : (run n P).fin = .exit c) (u : Nat) :
    (run n P).dropped.count u = if u < (run n P).made then 1 else 0 := by
  have h := run_flow n P u
  revert hc
  unfold run
  generalize callFn P n 0 P.main [] {} = r at h
  have full : ∀ (v : StaveCore.Val) (s : St) (e : End), r = .ok (.sc v) s →
      (Outcome.mk s.made s.out.reverse e).dropped.count u = if u < s.made then 1 else 0 := by
    intro v s e hr
    subst hr
    simp only [Res.Sat, cnt_sc] at h
    have hs := store_nil fun j => (h j).2
    have hb := (h 0).1
    rw [dropped_eq, List.count_reverse]
    simp only [bal, hs, stored, lim] at hb
    omega
  unfold observe
  split
  · exact fun _ => full _ _ _ rfl
  · exact fun _ => full _ _ _ rfl
  · intro hc; cases hc
  · intro hc; cases hc
  · intro hc; cases hc
  · intro hc; cases hc

theorem dropped_nodup (n : Nat) (P : Prog) : (run n P).dropped.Nodup :=
  List.nodup_iff_count.mpr fun u => Nat.le_trans (dropped_count_le n P u) (by split <;> omega)

theorem dropped_made {n : Nat} {P : Prog} {u : Nat} (h : u ∈ (run n P).dropped) : u < (run n P).made := by
  have h1 := List.count_pos_iff.mpr h
  have h2 := dropped_count_le n P u
  split at h2
  · assumption
  · omega

theorem dropped_perm {n : Nat} {P : Prog} {c : Nat} (hc : (run n P).fin = .exit c) :
    (run n P).dropped.Perm (List.range (run n P).made) := by
  refine List.perm_iff_count.mpr fun u => ?_
  rw [dropped_count_exit hc, List.nodup_range.count]
  simp only [List.mem_range]

theorem once_of_exit {n : Nat} {P : Prog} {c : Nat} (hc : (run n P).fin = .exit c) :
    (run n P).once = true := by
  have hl := (dropped_perm hc).length_eq
  rw [List.length_range] at hl
  simp only [Outcome.once, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]
  exact ⟨fun u hu => by rw [dropped_count_exit hc, ite_eq_left hu], hl⟩

end Whole

end StaveOwn

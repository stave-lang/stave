import PtxThreads.Barrier

namespace PtxThreads

variable {n : Nat} {Loc Byte Key W A : Type}

def look [DecidableEq Loc] (x : Loc) : List (Loc × Option Byte) → Option (Option Byte)
  | [] => none
  | (y, v) :: t => if y = x then some v else look x t

def put [DecidableEq Loc] (x : Loc) (v : Option Byte) : List (Loc × Option Byte) → List (Loc × Option Byte)
  | [] => [(x, v)]
  | (y, u) :: t => if y = x then (y, v) :: t else (y, u) :: put x v t

theorem look_put [DecidableEq Loc] (x y : Loc) (v : Option Byte) (t : List (Loc × Option Byte)) :
    look y (put x v t) = if y = x then some v else look y t := by
  induction t with
  | nil =>
    simp only [put, look]
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  | cons p t ih =>
    obtain ⟨z, u⟩ := p
    simp only [put]
    by_cases h : z = x
    · subst h
      by_cases h2 : z = y
      · subst h2; simp [look]
      · simp [look, h2, Ne.symm h2]
    · by_cases h2 : z = y
      · subst h2; simp [look, h]
      · simp [look, h, h2, ih]

namespace Core

structure Runs (C : Core n Loc Byte Key W A) where
  foot : C.L → List (Loc × Bool)
  reads : ∀ {l x}, C.reads l x → ∃ w, (x, w) ∈ foot l
  writes : ∀ {l x}, C.writes l x → (x, true) ∈ foot l

structure Mark (n : Nat) (Loc : Type) where
  who : Fin n
  at_ : Loc
  wr : Bool
  cut : Fin n → Bool

structure St (C : Core n Loc Byte Key W A) where
  thr : Vector (Option C.L) n
  init : Loc → Option Byte
  tab : List (Loc × Option Byte)
  log : List (Mark n Loc)

variable {C : Core n Loc Byte Key W A} [DecidableEq Loc] [DecidableEq Key]

def St.mem (s : St C) : Loc → Option Byte := fun x => (look x s.tab).getD (s.init x)

def St.block (s : St C) : Block C.machine := ⟨fun i => s.thr[i], s.mem⟩

def save (m : Loc → Option Byte) : List (Loc × Bool) → List (Loc × Option Byte) → List (Loc × Option Byte)
  | [], t => t
  | (x, w) :: f, t => save m f (if w then put x (m x) t else t)

theorem look_save (m : Loc → Option Byte) (y : Loc) : ∀ (f : List (Loc × Bool)) (t : List (Loc × Option Byte)),
    look y (save m f t) = if (y, true) ∈ f then some (m y) else look y t := by
  intro f
  induction f with
  | nil => intro t; simp [save]
  | cons p f ih =>
    intro t
    obtain ⟨x, w⟩ := p
    simp only [save, ih]
    by_cases h : (y, true) ∈ f
    · simp [h]
    · cases w
      · simp [h]
      · by_cases h2 : y = x
        · subst h2; simp [h, look_put]
        · simp [h, look_put, h2]

def bad (j : Fin n) (f : List (Loc × Bool)) (k : Mark n Loc) : Bool :=
  decide (k.who ≠ j) && !k.cut j && f.any fun p => decide (p.1 = k.at_) && (p.2 || k.wr)

def marks (i : Fin n) (f : List (Loc × Bool)) : List (Mark n Loc) := f.map fun p => ⟨i, p.1, p.2, fun _ => false⟩

def cutAll (who : Fin n → Bool) (log : List (Mark n Loc)) : List (Mark n Loc) :=
  (log.map fun k => if who k.who then { k with cut := fun j => k.cut j || who j } else k).filter fun k =>
    !(List.finRange n).all fun j => decide (j = k.who) || k.cut j

def sameReq (r r' : Req n Key W) : Bool :=
  (List.finRange n).all (fun j => r'.who j == r.who j) && r'.clear == r.clear && decide (r'.key = r.key)

def joins (C : Core n Loc Byte Key W A) (t : Fin n → Option C.L) (r : Req n Key W) (g : Fin n → Option C.L) : Bool :=
  (List.finRange n).all fun j => !r.who j || match t j with
    | none => C.exits r.key == .free
    | some l => match C.view l with
      | .ask r' => sameReq r r' && (g j).isSome
      | _ => false

def tick (R : C.Runs) (s : St C) : Lab n → Option (St C)
  | .own i => match s.thr[i] with
    | some l => match C.view l with
      | .go => match C.step l s.mem with
        | some (l', m') =>
          let f := R.foot l
          if s.log.any (bad i f) then none
          else some { s with thr := s.thr.set i (some l'), tab := save m' f s.tab, log := marks i f ++ s.log }
        | none => none
      | _ => none
    | none => none
  | .fin i => match s.thr[i] with
    | some l => match C.view l with
      | .fin => some { s with thr := s.thr.set i none }
      | _ => none
    | none => none
  | .meet i => match s.thr[i] with
    | some l => match C.view l with
      | .ask r =>
        let t : Fin n → Option C.L := fun j => s.thr[j]
        let live := alive r.who t
        let g := Vector.ofFn (C.gives (only r.who t))
        if r.who i && joins C t r (fun j => g[j]) then
          some { s with
            thr := Vector.ofFn fun j => if live j then g[j] else s.thr[j]
            log := if r.clear then cutAll live s.log else s.log }
        else none
      | _ => none
    | none => none

def replay (R : C.Runs) (s : St C) : List (Lab n) → Option (St C)
  | [] => some s
  | a :: ls => (tick R s a).bind fun s' => replay R s' ls

def Open (R : C.Runs) (log : List (Mark n Loc)) (b : Block C.machine) (ls : List (Lab n)) : Prop :=
  ∀ k ∈ log, ∀ j, j ≠ k.who → k.cut j = false → ∀ l', Later C.machine k.who j l' b ls →
    ∀ p ∈ R.foot l', ¬ (p.1 = k.at_ ∧ (p.2 = true ∨ k.wr = true))

theorem sameReq_iff {r r' : Req n Key W} (h : sameReq r r' = true) : r'.who = r.who ∧ r'.clear = r.clear ∧ r'.key = r.key := by
  simp only [sameReq, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨funext fun j => h.1.1 j (List.mem_finRange j), h.1.2, h.2⟩

theorem step_to {K : Machine n} {b b' c : Block K} {a : Lab n} (h : Step K b a b') (h1 : b'.thr = c.thr)
    (h2 : b'.mem = c.mem) : Step K b a c := ext h1 h2 ▸ h

theorem tick_step (R : C.Runs) {s s' : St C} {a : Lab n} (h : tick R s a = some s') :
    Step C.machine s.block a s'.block := by
  cases a with
  | own i =>
    simp only [tick] at h
    split at h <;> try cases h
    rename_i l tl
    split at h <;> try cases h
    rename_i vl
    split at h <;> try cases h
    rename_i l' m' ho
    split at h <;> cases h
    have st : Step C.machine s.block (.own i) ⟨over (one i) (fun _ => some l') s.block.thr, m'⟩ :=
      .own tl (stand_go.2 vl) ho
    refine step_to st ?_ ?_
    · funext j
      show over (one i) (fun _ => some l') s.block.thr j = (s.thr.set i (some l'))[j]
      by_cases e : j = i
      · subst e; exact (over_same one_self).trans (by simp)
      · refine (over_other (one_not e)).trans ?_
        have : ¬ i.val = j.val := fun h => e (Fin.ext h.symm)
        simp [St.block, this]
    · funext x
      show m' x = (look x (save m' (R.foot l) s.tab)).getD (s.init x)
      rw [look_save]
      split
      · rfl
      · rename_i hx
        exact C.still ho x (fun hw => hx (R.writes hw))
  | fin i =>
    simp only [tick] at h
    split at h <;> try cases h
    rename_i l tl
    split at h <;> cases h
    rename_i vl
    have st : Step C.machine s.block (.fin i) ⟨over (one i) (fun _ => none) s.block.thr, s.block.mem⟩ :=
      .fin tl (stand_fin.2 vl)
    refine step_to st ?_ rfl
    funext j
    show over (one i) (fun _ => none) s.block.thr j = (s.thr.set i none)[j]
    by_cases e : j = i
    · subst e; exact (over_same one_self).trans (by simp; rfl)
    · refine (over_other (one_not e)).trans ?_
      have : ¬ i.val = j.val := fun h => e (Fin.ext h.symm)
      simp [St.block, this]
      rfl
  | meet i =>
    simp only [tick] at h
    split at h <;> try cases h
    rename_i l tl
    split at h <;> try cases h
    rename_i r vl
    split at h <;> cases h
    rename_i hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨wi, hj⟩ := hc
    simp only [joins, List.all_eq_true] at hj
    have hj' : ∀ j, r.who j = true → (match s.thr[j] with
        | none => C.exits r.key == .free
        | some l => match C.view l with
          | .ask r' => sameReq r r' && ((Vector.ofFn (C.gives (only r.who fun j => s.thr[j])))[j]).isSome
          | _ => false) = true := by
      intro j wj
      have := hj j (List.mem_finRange j)
      rw [wj] at this
      simpa using this
    have hl : ∀ j l', r.who j = true → s.thr[j] = some l' → ∃ r', C.view l' = .ask r' ∧ sameReq r r' = true ∧
        (C.gives (only r.who fun j => s.thr[j]) j).isSome = true := by
      intro j l' wj tj
      have h1 := hj' j wj
      rw [tj] at h1
      dsimp only at h1
      split at h1
      · rename_i r' v'
        simp only [Bool.and_eq_true] at h1
        exact ⟨r', v', h1.1, by simpa using h1.2⟩
      · cases h1
    have st := Core.meets (C := C) (b := s.block) tl vl wi
      (fun j l' wj tj => by
        obtain ⟨r', v', e, _⟩ := hl j l' wj tj
        obtain ⟨e1, e2, e3⟩ := sameReq_iff e
        exact ⟨r', v', e1, e2, e3⟩)
      (fun j l' wj tj => by
        obtain ⟨_, _, _, g⟩ := hl j l' wj tj
        exact Option.isSome_iff_ne_none.1 g)
      (by
        cases he : C.exits r.key with
        | free => exact .inl rfl
        | hold =>
          refine .inr (fun j wj tj => ?_)
          have h1 := hj' j wj
          rw [show s.thr[j] = none from tj] at h1
          simp [he] at h1)
    refine step_to st ?_ rfl
    funext j
    simp only [St.block, over, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta]
    rfl

theorem open_own (R : C.Runs) {s s' : St C} {i : Fin n} {l : C.L} (tl : s.thr[i] = some l)
    (h : tick R s (.own i) = some s') : s.log.any (bad i (R.foot l)) = false ∧ s'.log = marks i (R.foot l) ++ s.log := by
  simp only [tick] at h
  split at h <;> try cases h
  rename_i l1 tl1
  cases tl.symm.trans tl1
  split at h <;> try cases h
  split at h <;> try cases h
  split at h <;> cases h
  rename_i hb
  exact ⟨by simpa using hb, rfl⟩

omit [DecidableEq Loc] in
theorem mem_cut {who : Fin n → Bool} {log : List (Mark n Loc)} {k : Mark n Loc} (hk : k ∈ log) {j : Fin n} (hj : j ≠ k.who)
    (hc : k.cut j = false) (hn : ¬ (who k.who = true ∧ who j = true)) :
    ∃ k' ∈ cutAll who log, k'.who = k.who ∧ k'.at_ = k.at_ ∧ k'.wr = k.wr ∧ k'.cut j = false := by
  cases hw : who k.who
  · refine ⟨k, ?_, rfl, rfl, rfl, hc⟩
    simp only [cutAll, List.mem_filter, List.mem_map]
    refine ⟨⟨k, hk, by simp [hw]⟩, ?_⟩
    simp only [Bool.not_eq_true', List.all_eq_false]
    exact ⟨j, List.mem_finRange j, by simp [hj, hc]⟩
  · have hwj : who j = false := by
      cases e : who j
      · rfl
      · exact absurd ⟨hw, e⟩ hn
    refine ⟨{ k with cut := fun j => k.cut j || who j }, ?_, rfl, rfl, rfl, by simp [hc, hwj]⟩
    simp only [cutAll, List.mem_filter, List.mem_map]
    refine ⟨⟨k, hk, by simp [hw]⟩, ?_⟩
    simp only [Bool.not_eq_true', List.all_eq_false]
    exact ⟨j, List.mem_finRange j, by simp [hj, hc, hwj]⟩

theorem log_keeps (R : C.Runs) {s s' : St C} {a : Lab n} (h : tick R s a = some s') {k : Mark n Loc} (hk : k ∈ s.log)
    {j : Fin n} (hj : j ≠ k.who) (hc : k.cut j = false) (hn : ¬ Syncs s.block a k.who j) :
    ∃ k' ∈ s'.log, k'.who = k.who ∧ k'.at_ = k.at_ ∧ k'.wr = k.wr ∧ k'.cut j = false := by
  cases a with
  | own i =>
    simp only [tick] at h
    split at h <;> try cases h
    split at h <;> try cases h
    split at h <;> try cases h
    split at h <;> cases h
    exact ⟨k, List.mem_append_right _ hk, rfl, rfl, rfl, hc⟩
  | fin i =>
    simp only [tick] at h
    split at h <;> try cases h
    split at h <;> cases h
    exact ⟨k, hk, rfl, rfl, rfl, hc⟩
  | meet i =>
    simp only [tick] at h
    split at h <;> try cases h
    rename_i l tl
    split at h <;> try cases h
    rename_i r vl
    split at h <;> cases h
    dsimp only
    split
    · rename_i hcl
      refine mem_cut hk hj hc (fun hw => hn ?_)
      exact ⟨i, l, r.who, rfl, tl, stand_meet.2 ⟨r, vl, rfl, hcl⟩, hw.1, hw.2⟩
    · exact ⟨k, hk, rfl, rfl, rfl, hc⟩

omit [DecidableEq Loc] [DecidableEq Key] in
theorem apart_foot (R : C.Runs) {a b : C.L} (h : ∀ p ∈ R.foot a, ∀ q ∈ R.foot b, ¬ (q.1 = p.1 ∧ (q.2 = true ∨ p.2 = true))) :
    C.Apart a b := by
  intro x
  refine ⟨fun hw => ⟨fun hr => ?_, fun hw' => ?_⟩, fun hw => ⟨fun hr => ?_, fun hw' => ?_⟩⟩
  · obtain ⟨w, hm⟩ := R.reads hr; exact h _ (R.writes hw) _ hm ⟨rfl, .inr rfl⟩
  · exact h _ (R.writes hw) _ (R.writes hw') ⟨rfl, .inr rfl⟩
  · obtain ⟨w, hm⟩ := R.reads hr; exact h _ hm _ (R.writes hw) ⟨rfl, .inl rfl⟩
  · exact h _ (R.writes hw') _ (R.writes hw) ⟨rfl, .inr rfl⟩

theorem replay_clean (R : C.Runs) (ls : List (Lab n)) : ∀ {s f : St C}, replay R s ls = some f →
    Clean C.machine s.block ls f.block ∧ Open R s.log s.block ls := by
  induction ls with
  | nil =>
    intro s f h
    cases h
    exact ⟨.nil, fun k _ j _ _ l' hl => by cases hl⟩
  | cons a ls ih =>
    intro s f h
    simp only [replay, Option.bind_eq_some_iff] at h
    obtain ⟨s', ht, h⟩ := h
    obtain ⟨hc, ho⟩ := ih h
    have st := tick_step R ht
    refine ⟨.cons st ?_ hc, ?_⟩
    · rintro i l j l' rfl tl ne la
      obtain ⟨_, e⟩ := open_own R tl ht
      refine .inl (apart_foot R fun p hp q hq hx => ?_)
      exact ho ⟨i, p.1, p.2, fun _ => false⟩ (by
        rw [e]; exact List.mem_append_left _ (List.mem_map.2 ⟨p, hp, rfl⟩)) j ne rfl l' la q hq hx
    · intro k hk j ne hcut l' la p hp hx
      cases la with
      | here tj =>
        obtain ⟨e, _⟩ := open_own R tj ht
        have := List.any_eq_false.1 e k hk
        apply this
        simp only [bad, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_true, Bool.or_eq_true]
        exact ⟨⟨Ne.symm ne, hcut⟩, p, hp, hx⟩
      | later st' hn la =>
        cases step_det st st'
        obtain ⟨k', hk', e1, e2, e3, e4⟩ := log_keeps R ht hk ne hcut hn
        exact ho k' hk' j (e1 ▸ ne) e4 l' (e1 ▸ la) p hp (by rw [e2, e3]; exact hx)

theorem replay_all (R : C.Runs) {ls : List (Lab n)} {s f : St C} (h : replay R s ls = some f)
    (hf : (List.finRange n).all (fun i => f.thr[i].isNone) = true) {ks : List (Lab n)} {c : Block C.machine}
    (hr : Run C.machine s.block ks c) :
    ks.length ≤ ls.length ∧ (Final c ∨ ∃ a c', Step C.machine c a c') ∧ (Final c → c.mem = f.mem) := by
  have hcl := (replay_clean R ls h).1
  have fin : Final f.block := fun i => by
    exact Option.isNone_iff_eq_none.1 (List.all_eq_true.1 hf i (List.mem_finRange i))
  exact ⟨no_longer hcl fin hr, never_stuck hcl fin hr, fun hc => by rw [(any_schedule hcl fin hr hc).1]; rfl⟩

def next (C : Core n Loc Byte Key W A) (s : St C) (i : Fin n) : Option (Lab n) :=
  s.thr[i].bind fun l => match C.view l with
    | .go => some (.own i)
    | .fin => some (.fin i)
    | .ask _ => none

def alone (R : C.Runs) : Nat → St C → List (Lab n) → Fin n → St C × List (Lab n)
  | 0, s, ls, _ => (s, ls)
  | m + 1, s, ls, i => match next C s i with
    | none => (s, ls)
    | some a => match tick R s a with
      | some s' => alone R m s' (a :: ls) i
      | none => (s, ls)

def meetAll (R : C.Runs) (s : St C) (ls : List (Lab n)) : St C × List (Lab n) :=
  (List.finRange n).foldl (fun p i => match tick R p.1 (.meet i) with
    | some s' => (s', .meet i :: p.2)
    | none => p) (s, ls)

def rounds (R : C.Runs) (m : Nat) : Nat → St C → List (Lab n) → St C × List (Lab n)
  | 0, s, ls => (s, ls)
  | k + 1, s, ls =>
    let p := (List.finRange n).foldl (fun p i => alone R m p.1 p.2 i) (s, ls)
    let q := meetAll R p.1 p.2
    if q.2.length = ls.length then q else rounds R m k q.1 q.2

end Core

end PtxThreads

import IrArms.Kit
import IrMem.LoadCells
set_option autoImplicit false

namespace Ir.Opt.Load

open Tab Duo Arms

theorem at_shift (r : Raw) (o k n : Nat) : r.at (o + k) n = Raw.at (fun i => r (o + i)) k n := by
  unfold Raw.at
  exact List.map_congr_left fun i _ => by rw [Nat.add_assoc]

theorem decode_shift {T : Types} : ∀ (n : Nat) (t : Ty) (r : Raw) (o k : Nat), T.decode n t r (o + k) = T.decode n t (fun i => r (o + i)) k := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro t r o k
    have part : ∀ l : List (Ty × Nat), l.map (fun p => T.decode n p.1 r (o + k + p.2)) = l.map fun p => T.decode n p.1 (fun i => r (o + i)) (k + p.2) :=
      fun l => List.map_congr_left fun p _ => by rw [Nat.add_assoc]; exact ih _ _ _ _
    unfold Types.decode
    cases T.key t <;> simp only [Raw.nat, Raw.word, at_shift, Nat.add_assoc]
    case array u c => exact congrArg Val.agg (List.map_congr_left fun i _ => ih _ _ _ _)
    case tuple us => exact congrArg Val.agg (List.map_congr_left fun p _ => ih _ _ _ _)
    case adt => cases T.shape t <;> simp only [ih]

def steady (T : Types) : Nat → Ty → Bool
  | 0, _ => false
  | n + 1, t => match T.key t with
    | .array u _ => steady T n u
    | .tuple us => us.all (steady T n)
    | .adt _ _ => match T.shape t with
      | .struct us => us.all (steady T n)
      | .enum vs => vs.all fun us => us.all (steady T n)
    | _ => true

theorem steady_spec {T : Types} : ∀ (n : Nat) (t : Ty), steady T n t = true → ∀ (m : Nat), n ≤ m → ∀ (r : Raw) (o : Nat),
    T.decode m t r o = T.decode n t r o := by
  intro n
  induction n with
  | zero => intro t h; cases h
  | succ n ih =>
    intro t h m hm r o
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have part : ∀ (us : List Ty) (os : List Nat), us.all (steady T n) = true →
        (us.zip os).map (fun p => T.decode m p.1 r (o + p.2)) = (us.zip os).map fun p => T.decode n p.1 r (o + p.2) := fun us os h =>
      List.map_congr_left fun p hp => ih _ (List.all_eq_true.mp h _ (List.of_mem_zip hp).1) m (by omega) _ _
    unfold steady at h
    unfold Types.decode
    cases hk : T.key t <;> simp only [hk] at h ⊢
    case array u c => exact congrArg Val.agg (List.map_congr_left fun i _ => ih _ h m (by omega) _ _)
    case tuple us => rw [part _ _ h]
    case adt =>
      cases hs : T.shape t with
      | struct us => rw [hs] at h; dsimp only at h ⊢; rw [part _ _ h]
      | enum vs =>
        rw [hs] at h
        dsimp only at h ⊢
        rw [part]
        rw [List.getD_eq_getElem?_getD]
        cases e : vs[r.nat o 4]? with
        | none => rfl
        | some us => exact List.all_eq_true.mp h us (List.mem_of_getElem? e)

def among (T : Types) (d s : Nat) (l : List (Ty × Nat)) : Option (Nat × Ty × Nat) :=
  (l.zipIdx.find? fun p => decide (p.1.2 ≤ d) && decide (d + s ≤ p.1.2 + (T.lay p.1.1).size)).map fun p => (p.2, p.1.1, p.1.2)

theorem among_spec {T : Types} {d s i e : Nat} {u : Ty} {l : List (Ty × Nat)} (h : among T d s l = some (i, u, e)) : e ≤ d ∧ l[i]? = some (u, e) := by
  unfold among at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨⟨⟨a, b⟩, c⟩, h1, h2⟩ := h
  cases h2
  have h3 := List.find?_some h1
  rw [Bool.and_eq_true, decide_eq_true_eq] at h3
  exact ⟨h3.1, List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some h1)⟩

def fieldAt (T : Types) (t : Ty) (d s : Nat) : Option (Nat × Ty × Nat) :=
  match T.key t with
  | .array u k => if d / (T.lay u).size < k then some (d / (T.lay u).size, u, d / (T.lay u).size * (T.lay u).size) else none
  | .tuple us => among T d s (us.zip ((T.lay t).offs.headD []))
  | .adt _ _ => match T.shape t with
    | .struct us => among T d s (us.zip ((T.lay t).offs.headD []))
    | .enum _ => none
  | _ => none

theorem fieldAt_spec {T : Types} {t u : Ty} {d s i e : Nat} (h : fieldAt T t d s = some (i, u, e)) (n : Nat) (r : Raw) (o : Nat) :
    e ≤ d ∧ ∃ vs, T.decode (n + 1) t r o = .agg vs ∧ vs[i]? = some (T.decode n u r (o + e)) := by
  have part : ∀ l : List (Ty × Nat), among T d s l = some (i, u, e) →
      e ≤ d ∧ (l.map fun p => T.decode n p.1 r (o + p.2))[i]? = some (T.decode n u r (o + e)) := fun l h => by
    obtain ⟨h1, h2⟩ := among_spec h
    exact ⟨h1, by rw [List.getElem?_map, h2]; rfl⟩
  unfold fieldAt at h
  generalize hx : T.decode n u r (o + e) = x at part ⊢
  unfold Types.decode
  cases hk : T.key t <;> simp only [hk] at h ⊢
  all_goals first | (cases h; done) | skip
  case array v k =>
    split at h
    · rename_i lt
      cases h
      refine ⟨Nat.div_mul_le_self _ _, _, rfl, ?_⟩
      rw [List.getElem?_map, List.getElem?_range lt, ← hx]; rfl
    · cases h
  case tuple us => exact ⟨(part _ h).1, _, rfl, (part _ h).2⟩
  case adt =>
    cases hs : T.shape t with
    | struct us => rw [hs] at h; exact ⟨(part _ h).1, _, rfl, (part _ h).2⟩
    | enum vs => rw [hs] at h; cases h

variable {F : Fixed} {T : Tables} {tab : Tab} {φ : Nat → Val} {m : Mem}

theorem got_get {F : Fixed} {T : Tables} {ty : Option Ty} {tys : List (Option Ty)} {vs : List Val} {i : Nat} {x : Val} (h : vs[i]? = some x) :
    got F T .get ty tys [.agg vs, .int i] = .val (some x) := by
  have e : act F T ⟨∅, [], 0⟩ (fun _ => 0) .get ty tys [.agg vs, .int i] = match vs[((i : Int)).toNat]? with
      | some v => .val (some v) ⟨∅, [], 0⟩
      | none => .trap .bounds := rfl
  unfold got
  rw [e, Int.toNat_natCast, h]

def getRun (_ : Tables) (op : Op) (_ : Option Ty) (_ : List (Option Ty)) (as : List Tm) : Option Tm :=
  match op, as with
  | .get, [.app .make _ _ bs, .int (.ofNat i)] => bs[i]?
  | .enumTag, [.app (.enumMake k) _ _ _] => some (.int k)
  | .enumGet k f, [.app (.enumMake j) _ _ bs] => if j = k then bs[f]? else none
  | _, _ => none

theorem evals_at : ∀ {bs : List Tm} {i : Nat} {t : Tm}, bs[i]? = some t → (Tm.evals F T φ bs)[i]? = some (t.eval F T φ)
  | [], _, _, h => by simp at h
  | b :: bs, 0, t, h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; rfl
  | b :: bs, i + 1, t, h => by simp only [List.getElem?_cons_succ] at h ⊢; simpa [Tm.evals] using evals_at h

theorem getRun_spec {op : Op} {ty : Option Ty} {tys : List (Option Ty)} {as : List Tm} {t : Tm} (h : getRun T op ty tys as = some t) :
    got F T op ty tys (Tm.evals F T φ as) = .val (some (t.eval F T φ)) := by
  unfold getRun at h
  split at h
  · rename_i a b bs i
    have e := evals_at (F := F) (T := T) (φ := φ) h
    show got F T .get ty tys [.agg (Tm.evals F T φ bs), .int (i : Nat)] = _
    exact got_get e
  · rename_i k a b bs
    cases h
    rfl
  · rename_i k f j a b bs
    split at h
    · rename_i e
      subst e
      have e := evals_at (F := F) (T := T) (φ := φ) h
      have ev : ((Tm.app (.enumMake j) a b bs).eval F T φ) = .enm j (Tm.evals F T φ bs) := rfl
      simp only [Tm.evals, ev]
      have r : act F T ⟨∅, [], 0⟩ (fun _ => 0) (.enumGet j f) ty tys [.enm j (Tm.evals F T φ bs)] = if j = j then match (Tm.evals F T φ bs)[f]? with
          | some x => .val (some x) ⟨∅, [], 0⟩
          | none => .wrong .stuck
        else .val (some (T.types.load (ty.getD 0) (F.other (.enm j (Tm.evals F T φ bs)) j f))) ⟨∅, [], 0⟩ := rfl
      unfold got
      rw [r, ite_eq_left rfl, e]
    · cases h
  · cases h

def getRule : Rule where
  run := getRun
  sound _ h := getRun_spec h

def getAt (rs : List Rule) (depth : Nat) (T : Tables) (tab : Tab) (u s : Ty) (v : Tm) (i : Nat) : Tab × Tm :=
  match getRun T .get (some u) [some s] (tab.peek depth [v, .int i]) with
  | some t => if t.upto tab.size then tab.put t else tab.node (T := T) rs depth .get (some u) [some s] [v, .int i] false
  | none => tab.node (T := T) rs depth .get (some u) [some s] [v, .int i] false

theorem getAt_spec {rs : List Rule} {depth : Nat} (h : Fit F T tab φ) {u s : Ty} {v : Tm} {i : Nat} {x : Val} (hu : v.upto tab.size = true)
    (hv : got F T .get (some u) [some s] (Tm.evals F T φ [v, .int i]) = .val (some x)) :
    ∃ ψ, Grown F T tab φ (getAt rs depth T tab u s v i).1 (getAt rs depth T tab u s v i).2 x ψ := by
  have ups : Tm.uptos tab.size [v, .int i] = true := by simp only [Tm.uptos, hu, Tm.upto, Bool.and_true]
  have raw := node_spec (rs := rs) (depth := depth) h (op := .get) (ty := some u) (tys := [some s]) (as := [v, .int i]) (typed := false)
    ups (fun h => by cases h) hv
  unfold getAt
  split
  · rename_i t ht
    split
    · rename_i hup
      obtain ⟨ψ, g⟩ := put_spec t h hup
      have := getRun_spec (F := F) (φ := φ) (ty := some u) (tys := [some s]) ht
      rw [(peek_spec h depth _ ups).1, hv] at this
      cases this
      exact ⟨ψ, g⟩
    · exact raw
  · exact raw

def pluck (rs : List Rule) (depth : Nat) (T : Tables) (t : Ty) : Nat → Tab → Ty → Tm → Nat → Option (Tab × Tm)
  | 0, _, _, _, _ => none
  | n + 1, tab, s, v, d =>
    if s = t ∧ d = 0 then some (tab, v) else
    match fieldAt T.types s d (T.types.lay t).size with
    | some (i, u, e) =>
      let r := getAt rs depth T tab u s v i
      pluck rs depth T t n r.1 u r.2 (d - e)
    | none => none

theorem pluck_spec {rs : List Rule} {depth : Nat} {t : Ty} (st : steady T.types 8 t = true) : ∀ (n : Nat) (tab : Tab) (φ : Nat → Val) (s : Ty) (v : Tm)
    (d fuel : Nat) (r : Raw) (o : Nat) (tab' : Tab) (w : Tm), Fit F T tab φ → v.upto tab.size = true → 8 + n ≤ fuel → v.eval F T φ = T.types.decode fuel s r o →
    pluck rs depth T t n tab s v d = some (tab', w) → ∃ ψ, Grown F T tab φ tab' w (T.types.decode 8 t r (o + d)) ψ := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; cases h
  | succ n ih =>
    intro tab φ s v d fuel r o tab' w ht hu hf hv h
    unfold pluck at h
    split at h
    · rename_i e
      obtain ⟨rfl, rfl⟩ := e
      cases h
      exact ⟨φ, ht, fun _ _ => rfl, Nat.le_refl _, hu, by rw [hv, steady_spec 8 _ st fuel (by omega)]; rfl⟩
    · split at h
      · rename_i i u e he
        obtain ⟨fuel, rfl⟩ : ∃ k, fuel = k + 1 := ⟨fuel - 1, by omega⟩
        obtain ⟨h1, vs, h2, h3⟩ := fieldAt_spec he fuel r o
        dsimp only at h
        have ev : Tm.evals F T φ [v, .int i] = [.agg vs, .int i] := by simp only [Tm.evals, Tm.eval, hv, h2]
        obtain ⟨ψ, g⟩ := getAt_spec (rs := rs) (depth := depth) ht (u := u) (s := s) hu (by rw [ev]; exact got_get h3)
        obtain ⟨χ, k⟩ := ih _ ψ u _ (d - e) fuel r (o + e) tab' w g.fit g.upto (by omega) g.eval h
        rw [show o + e + (d - e) = o + d by omega] at k
        exact ⟨χ, k.fit, g.agree.trans k.agree g.size, Nat.le_trans g.size k.size, k.upto, k.eval⟩
      · cases h

def parted : Tm → Tm × Nat | .off b n => (b, n) | t => (t, 0)

theorem parted_word (t : Tm) : (t.eval F T φ).word = ((parted t).1.eval F T φ).word + BitVec.ofNat 64 (parted t).2 := by
  unfold parted
  split
  · rfl
  · simp

theorem reach_inner (hm : m.Ok) {q : Word} {s t d : Nat} (h : m.reach q s false = none) (l : d + t ≤ s) :
    m.reach (q + BitVec.ofNat 64 d) t false = none := by
  unfold Mem.reach at h ⊢
  split
  · rfl
  · rw [ite_eq_right (by omega)] at h
    split at h
    · rename_i h1
      rw [ite_eq_left]
      obtain ⟨r, h2, h3⟩ := List.any_eq_true.mp h1
      refine List.any_eq_true.mpr ⟨r, h2, ?_⟩
      have := hm.fits r h2
      simp only [Region.has, Bool.and_eq_true, decide_eq_true_eq, Bool.not_false, Bool.true_or, and_true] at h3 ⊢
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := d) (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · split at h <;> cases h

def home (slots : Std.TreeMap Nat Tm) (b : Tm) : Option Nat := (slots.toList.find? fun p => p.2.same b).map (·.1)

def inside (slots : Std.TreeMap Nat Tm) (lays : List Lay) (i : Nat) (b : Tm) (e : Nat) : Bool :=
  match slots[i]?, lays[i]? with
  | some t, some l => t.same b && decide (e ≤ l.size)
  | _, _ => false

theorem inside_spec {F : Fixed} {T : Tables} {N : Nat} {slots : Std.TreeMap Nat Tm} {lays : List Lay} {i c s e : Nat} {b : Tm} {rs : List Region}
    (hs : ∀ (k : Nat) (t : Tm), slots[k]? = some t → t.upto N = true ∧ ∃ r, rs[k]? = some r ∧ t.eval F T φ = .addr r.base)
    (hl : Placeds lays rs) (h : inside slots lays i b e = true) (he : c + s ≤ e) :
    ∃ r, rs[i]? = some r ∧ r.has ((b.eval F T φ).word + BitVec.ofNat 64 c) s = true := by
  unfold inside at h
  split at h
  · rename_i t l ht hl'
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨_, r, h1, h2⟩ := hs i t ht
    refine ⟨r, h1, ?_⟩
    have p := hl.get.2 i l r hl' h1
    rw [← Tm.same_eq h.1, h2]
    have := p.fits
    have := p.size
    simp only [Region.has, Val.word, Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := c) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · cases h

def roomIn (slots : Std.TreeMap Nat Tm) (lays : List Lay) (p : Tm) (s : Nat) : Bool :=
  match home slots (parted p).1 with
  | some i => inside slots lays i (parted p).1 ((parted p).2 + s)
  | none => false

theorem roomIn_spec {N : Nat} {slots : Std.TreeMap Nat Tm} {lays : List Lay} {p : Tm} {s : Nat} {rs : List Region}
    (hs : ∀ (k : Nat) (t : Tm), slots[k]? = some t → t.upto N = true ∧ ∃ r, rs[k]? = some r ∧ t.eval F T φ = .addr r.base)
    (hl : Placeds lays rs) (live : ∀ r ∈ rs, r ∈ m.live) (h : roomIn slots lays p s = true) : m.reach (p.eval F T φ).word s false = none := by
  unfold roomIn at h
  split at h
  · obtain ⟨r, h1, h2⟩ := inside_spec hs hl h (Nat.le_refl _)
    rw [← parted_word p] at h2
    unfold Mem.reach
    split
    · rfl
    · rw [ite_eq_left]
      exact List.any_eq_true.mpr ⟨r, live r (List.mem_of_getElem? h1), by rw [h2]; rfl⟩
  · cases h

theorem reach_read {n : Mem} {q : Word} {s : Nat} (h : n.reach q s true = none) : n.reach q s false = none := by
  unfold Mem.reach at h ⊢
  repeat' split at h
  all_goals first | (cases h; done) | skip
  all_goals simp_all
  all_goals
    rename_i h
    obtain ⟨r, h1, h2, _⟩ := h
    exact ⟨r, h1, h2⟩

end Ir.Opt.Load

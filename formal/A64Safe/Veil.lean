import A64Safe.Region

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Veil

open A64 A64Run

def inBufs (R : Bufs) (x : BitVec 64) : Bool := R.any fun b => decide ((x - b.1).toNat < b.2)

def only (R : Bufs) (M : Mem) : Mem := fun x => if inBufs R x then M x else none

def moveV (R : Bufs) (q : Now) : Move → Except Halt Now
  | .load pc l a => match l.get (only R q.M) (a.ev q.ρ .x) with
    | some v => .ok { q with n := q.n + 1, ρ := q.ρ.set q.n (Val.mk l.wd v) }
    | none => .error (.outside pc)
  | m => m.run q

def runsV (R : Bufs) : List Move → Now → Except Halt Now
  | [], q => .ok q
  | s :: t, q => match moveV R q s with
    | .ok q' => runsV R t q'
    | .error e => .error e

def outerV (rw : Width) (C : Calls) (R : Bufs) (bs : List Blk) :
    Nat → Nat → List Val → Mem → Mem → List Answer → (hp : HeapB := []) → Except Halt (BitVec rw.bits × Mem)
  | 0, _, _, _, _, _, _ => .error .fuel
  | k + 1, h, as, m, M, ans, hp =>
    match runsV R (blockAt bs h).moves ⟨as.length, envOf as, M, ans, m, hp⟩ with
    | .error e => .error e
    | .ok q =>
      match (blockAt bs h).body.go (rw := rw) (C.on (only R q.M)) q.n q.ρ q.z with
      | .error e => .error e
      | .ok (.ret r) => .ok (r, q.M)
      | .ok (.jump h' as' m') => outerV rw C R bs k h' as' m' q.M q.ans q.hp

def still : List Move → List Move
  | [] => []
  | .store _ _ _ _ _ :: t => still t
  | .bind w r :: t => .bind w r :: still t
  | .load pc l a :: t => .load pc l a :: still t
  | .ask pc g :: t => .ask pc g :: still t
  | .deal pc g D up as :: t => .deal pc g D up as :: still t
  | .live pc a :: t => .live pc a :: still t
  | .fop w g as :: t => .fop w g as :: still t
  | .free (k := k) :: t => .free (k := k) :: still t

def stillB (b : Blk) : Blk := ⟨still b.moves, b.body⟩

def lone : Move → Bool
  | .deal .. => false
  | _ => true

def calm (bs : List Blk) : Bool := bs.all fun b => b.moves.all lone

variable {R : Bufs} {M M' : Mem}

theorem covers_only (hc : Covers R M) : Covers R (only R M) := fun b hb x hx => by
  have h : inBufs R x = true := List.any_eq_true.2 ⟨b, hb, decide_eq_true hx⟩
  unfold only
  rw [h]
  exact hc b hb x hx

theorem in_bytes {k : Nat} {a : BitVec 64} : ∀ {R : Bufs}, InBufs k a R → ∀ i, i < k → inBufs R (a + BitVec.ofNat 64 i) = true
  | [], h, _, _ => by cases h
  | b :: t, h, i, hi => by
    unfold inBufs
    rw [List.any_cons, Bool.or_eq_true]
    rcases h with h | h
    · refine .inl (decide_eq_true ?_)
      have h1 : a + BitVec.ofNat 64 i - b.1 = (a - b.1) + BitVec.ofNat 64 i := by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 i)]
      rw [h1, BitVec.toNat_add, BitVec.toNat_ofNat]
      have h2 := Nat.mod_le ((a - b.1).toNat + i % 2 ^ 64) (2 ^ 64)
      have h3 := Nat.mod_le i (2 ^ 64)
      omega
    · exact .inr (in_bytes h i hi)

theorem raw_same (l : Pull) {s t : State} {a : BitVec 64} (h : ∀ i, i < l.mw.bytes → s.mem (a + BitVec.ofNat 64 i) = t.mem (a + BitVec.ofNat 64 i)) : l.raw s a = l.raw t a := by
  obtain ⟨mw, sg, wd⟩ := l
  replace h : ∀ i, i < mw.bytes → s.mem (a + BitVec.ofNat 64 i) = t.mem (a + BitVec.ofNat 64 i) := h
  have z : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  have e5 : a + 4#64 + 1#64 = a + 5#64 := by rw [BitVec.add_assoc]; rfl
  have e6 : a + 4#64 + 2#64 = a + 6#64 := by rw [BitVec.add_assoc]; rfl
  have e7 : a + 4#64 + 3#64 = a + 7#64 := by rw [BitVec.add_assoc]; rfl
  cases mw with
  | b =>
    have h0 := h 0 (by decide)
    rw [z] at h0
    simp only [Pull.raw, readMem, readMemSigned, State.readU8, h0]
  | h =>
    have h0 := h 0 (by decide)
    have h1 : s.mem (a + 1#64) = t.mem (a + 1#64) := h 1 (by decide)
    rw [z] at h0
    simp only [Pull.raw, readMem, readMemSigned, State.readU16, h0, h1]
  | w =>
    have h0 := h 0 (by decide)
    have h1 : s.mem (a + 1#64) = t.mem (a + 1#64) := h 1 (by decide)
    have h2 : s.mem (a + 2#64) = t.mem (a + 2#64) := h 2 (by decide)
    have h3 : s.mem (a + 3#64) = t.mem (a + 3#64) := h 3 (by decide)
    rw [z] at h0
    simp only [Pull.raw, readMem, readMemSigned, State.readU32, h0, h1, h2, h3]
  | x =>
    have h0 := h 0 (by decide)
    have h1 : s.mem (a + 1#64) = t.mem (a + 1#64) := h 1 (by decide)
    have h2 : s.mem (a + 2#64) = t.mem (a + 2#64) := h 2 (by decide)
    have h3 : s.mem (a + 3#64) = t.mem (a + 3#64) := h 3 (by decide)
    have h4 : s.mem (a + 4#64) = t.mem (a + 4#64) := h 4 (by decide)
    have h5 : s.mem (a + 5#64) = t.mem (a + 5#64) := h 5 (by decide)
    have h6 : s.mem (a + 6#64) = t.mem (a + 6#64) := h 6 (by decide)
    have h7 : s.mem (a + 7#64) = t.mem (a + 7#64) := h 7 (by decide)
    rw [z] at h0
    simp only [Pull.raw, readMem, readMemSigned, State.readU64, State.readU32, e5, e6, e7, h0, h1, h2, h3, h4, h5, h6, h7]

theorem raw_only (l : Pull) {a : BitVec 64} (h : InBufs l.mw.bytes a R) : l.raw { State.empty with mem := only R M } a = l.raw { State.empty with mem := M } a :=
  raw_same l fun i hi => by
    show only R M _ = M _
    unfold only
    rw [in_bytes h i hi]
    rfl

theorem get_only (l : Pull) {a : BitVec 64} (h : InBufs l.mw.bytes a R) : l.get (only R M) a = l.get M a :=
  congrArg (Option.map (of64 l.wd)) (raw_only l h)

theorem covers_push {mw : MemWidth} {a v : BitVec 64} (hc : Covers R M) (h : push M mw a v = some M') : Covers R M' := by
  unfold push at h
  split at h
  · rename_i h1
    cases h
    rw [List.all_eq_true] at h1
    intro b hb x hx
    rw [wr_isSome fun i hi => h1 i (List.mem_range.2 hi)]
    exact hc b hb x hx
  · cases h

theorem moves_same {K : Nat → Env → Prop} (l : List Move) : ∀ {n : Nat} {ρ : Env} {M : Mem} {ans : List Answer} {z : Mem} {hp : HeapB},
    l.all lone = true → Covers R M → MovesP R K (still l) n ρ →
    runsV R l ⟨n, ρ, M, ans, z, hp⟩ = runs l ⟨n, ρ, M, ans, z, hp⟩ ∧ ∀ q, runs l ⟨n, ρ, M, ans, z, hp⟩ = .ok q → K q.n q.ρ ∧ Covers R q.M := by
  induction l with
  | nil => exact fun _ hc h => ⟨rfl, fun q hq => by cases hq; exact ⟨h, hc⟩⟩
  | cons s t ih =>
    intro n ρ M ans z hp hl hc h
    rw [List.all_cons, Bool.and_eq_true] at hl
    cases s with
    | bind w r => exact ih hl.2 hc (rhs_use (h (r.ev ρ w)))
    | load pc l a =>
      obtain ⟨h1, h2⟩ := h
      obtain ⟨v, h3, h4⟩ := pull_some hc l l.wd h1
      have h3 : l.get M (a.ev ρ .x) = some v := h3
      have h5 : l.get (only R M) (a.ev ρ .x) = some v := (get_only l h1).trans h3
      have h6 : FitsP l v.toNat (MovesP R K (still t) (n + 1) (ρ.set n (Val.mk l.wd v))) := h2 v
      simp only [runsV, moveV, runs, Move.run, h3, h5]
      exact ih hl.2 hc (fits_use h6 h4)
    | store pc mw a w v =>
      have h : MovesP R K (still t) n ρ := h
      simp only [runsV, moveV, runs, Move.run]
      cases hp' : push M mw (a.ev ρ .x) (zx w (v.ev ρ w)) with
      | none => exact ⟨rfl, fun q hq => by cases hq⟩
      | some M2 => exact ih hl.2 (covers_push hc hp') h
    | ask pc g =>
      cases ans with
      | nil => exact ⟨rfl, fun q hq => by cases hq⟩
      | cons a u => exact ih hl.2 (covers_on hc a) (h a.r a.d)
    | deal pc g D up as => exact absurd hl.1 Bool.false_ne_true
    | live pc a =>
      have e : (Move.live pc a).run ⟨n, ρ, M, ans, z, hp⟩ = .ok ⟨n, ρ, M, ans, z, hp⟩ := ite_eq_right fun hh => h.1 (beq_iff_eq.1 hh)
      simp only [runsV, moveV, runs, e]
      exact ih hl.2 hc h.2
    | fop w g as => exact ih hl.2 hc (h _)
    | free =>
      cases ans with
      | nil => exact ⟨rfl, fun q hq => by cases hq⟩
      | cons a u => exact ih hl.2 hc (h a.r)

theorem on_t (C : Calls) (N : Mem) : (C.on N).t = C.t := rfl

theorem on_small (C : Calls) (N : Mem) (w : Width) {g : Nat} (hg : g < outBase) (vs : List Val) : (C.on N).p w g vs = C.p w g vs := ite_eq_left hg

theorem on_big (C : Calls) (N : Mem) (w : Width) {g : Nat} (hg : ¬ g < outBase) {l : Pull} (hl : pullOf w (g - outBase) = l) (a : BitVec 64) (vs : List Val) :
    (C.on N).p w g (.x a :: vs) = (l.raw { State.empty with mem := N } a).map (of64 w) := by
  show (if g < outBase then _ else _) = _
  rw [ite_eq_right hg]
  show ((pullOf w (g - outBase)).raw _ _).map _ = _
  rw [hl]

theorem body_same {rw : Width} {I : Nat → List Val → Prop} {C : Calls} (hc : Covers R M) (p : Prog) : ∀ {n : Nat} {ρ : Env} {m : Mem}, BodyP R I p n ρ →
    p.go (rw := rw) (C.on (only R M)) n ρ m = p.go (rw := rw) (C.on M) n ρ m ∧ ∀ h as m', p.go (rw := rw) (C.on M) n ρ m = .ok (.jump h as m') → I h as := by
  induction p with
  | ret e =>
    intro n ρ m _
    unfold Prog.go
    exact ⟨rfl, fun _ _ _ h => by cases h⟩
  | bind w r k ih =>
    intro n ρ m h
    unfold Prog.go
    exact ih (rhs_use (h (r.ev ρ w)))
  | ite c t f iht ihf =>
    intro n ρ m h
    unfold Prog.go
    cases hc : c.ev ρ with
    | true => exact iht (h.1 ((cnd_iff ρ c).2 hc))
    | false => exact ihf (h.2 (cnd_not ρ c hc))
  | jump h as =>
    intro n ρ m hi
    unfold Prog.go
    exact ⟨rfl, fun _ _ _ h => by cases h; exact hi⟩
  | callT w g as k ih =>
    intro n ρ m h
    unfold Prog.go
    rw [on_t, on_t]
    exact ih (h _)
  | callP w g as k ih =>
    intro n ρ m h
    unfold BodyP at h
    split at h
    · rename_i l _ _ hg
      have hg : g < outBase := Nat.le_of_ble_eq_true hg
      unfold Prog.go
      rw [on_small C _ w hg, on_small C _ w hg]
      cases C.p w g (argVals ρ l) with
      | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
      | some v => exact ih (h v)
    · rename_i a t hg
      have hg : ¬ g < outBase := fun hh => by
        have : Nat.blt g outBase = true := Nat.ble_eq_true_of_le hh
        rw [this] at hg
        exact Bool.noConfusion hg
      generalize hl : pullOf w (g - outBase) = l at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨v, h3, h4⟩ := pull_some hc l w h1
      have h5 : (C.on M).p w g (argVals ρ ((.x, a) :: t)) = some v := (on_big C M w hg hl _ _).trans h3
      have h7 : (C.on (only R M)).p w g (argVals ρ ((.x, a) :: t)) = some v := (on_big C (only R M) w hg hl _ _).trans ((congrArg (Option.map (of64 w)) (raw_only l h1)).trans h3)
      unfold Prog.go
      rw [h5, h7]
      exact ih (loadZero_use (Z := []) (fun _ hp => nomatch hp) h3 (fits_use (loadField_use (F := []) (fun _ hp => nomatch hp) h3 (h2 v)) h4))
    · cases h
  | load w off k ih =>
    intro n ρ m h
    unfold Prog.go
    cases ldW m (off.ev ρ .x) w with
    | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
    | some v => exact ih (h v)
  | store w size off v k ih =>
    intro n ρ m h
    unfold Prog.go
    cases stW size m (off.ev ρ .x) w (v.ev ρ w) with
    | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
    | some v => exact ih h
  | loadN hf off k ih =>
    intro n ρ m h
    unfold Prog.go
    cases hv : ldN m (off.ev ρ .x) hf with
    | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
    | some v => exact ih (h v (ldN_lt hv))
  | storeN hf size off v k ih =>
    intro n ρ m h
    unfold Prog.go
    cases stN size m (off.ev ρ .x) hf (v.ev ρ .w) with
    | none => exact ⟨rfl, fun _ _ _ h => by cases h⟩
    | some v => exact ih h

theorem at_still (bs : List Blk) (h : Nat) : blockAt (bs.map stillB) h = stillB (blockAt bs h) := by
  unfold blockAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bs[h]? <;> rfl

theorem calm_at {bs : List Blk} (hq : calm bs = true) (h : Nat) : (blockAt bs h).moves.all lone = true := by
  unfold blockAt
  rw [List.getD_eq_getElem?_getD]
  cases e : bs[h]? with
  | none => rfl
  | some b => exact List.all_eq_true.1 hq b (List.mem_of_getElem? e)

theorem same {rw : Width} {I : Nat → List Val → Prop} {C : Calls} {bs : List Blk} (hq : calm bs = true)
    (hb : ∀ h as, I h as → BlkP R I (blockAt (bs.map stillB) h) as) (k : Nat) : ∀ {h : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {hp : HeapB},
    I h as → Covers R M → outerV rw C R bs k h as m M ans hp = outer rw C bs k h as m M ans hp := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro h as m M ans hp hi hc
    have h1 := hb h as hi
    rw [at_still] at h1
    obtain ⟨h2, h3⟩ := moves_same (ans := ans) (z := m) (hp := hp) (blockAt bs h).moves (calm_at hq h) hc h1
    unfold outerV outer
    rw [h2]
    cases e : runs (blockAt bs h).moves ⟨as.length, envOf as, M, ans, m, hp⟩ with
    | error e => rfl
    | ok q =>
      obtain ⟨h4, h5⟩ := h3 q e
      obtain ⟨h6, h7⟩ := body_same (rw := rw) (C := C) (m := q.z) h5 (blockAt bs h).body h4
      dsimp only
      rw [h6]
      cases e2 : (blockAt bs h).body.go (rw := rw) (C.on q.M) q.n q.ρ q.z with
      | error e => rfl
      | ok x => cases x with
        | ret r => rfl
        | jump h' as' m' => exact ih (h7 h' as' m' e2) h5

theorem unread {rw : Width} {C : Calls} {bs : List Blk} {p : Lent.Plan} {z : List Nat} {c : Cfg} {a : Ask} {args : List Val} (hq : calm bs = true)
    (hc : Region.ok p z (bs.map stillB) c a = true) (hz : Lent.Stride.Even z p.B args) (hw : p.ws = args.map Val.wd) (hb : Lent.bufs p.B args = R) (hi : meets (args ++ args) a = true)
    (k : Nat) (m M : Mem) (ans : List Answer) (hM : Covers R M) : outerV rw C R bs k 0 args m M ans = outer rw C bs k 0 args m M ans :=
  same hq (Region.stays_of hc hz hw hb) k (Region.starts hc hw hi) hM

end A64Safe.Veil


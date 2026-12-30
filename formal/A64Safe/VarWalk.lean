import A64Safe.VarRun

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Var

open A64 A64Run

def leqV (g : Int) (z0 : Bool) : V → V → Bool
  | _, .junk => true
  | .old r, .old r' => decide (r = r')
  | .lin d a b c z, .lin d' a' b' c' z' => (d == false || d' == true) && decide (b = b' ∧ c = c') && (decide (a = a' ∧ z = z' + a * g) || (z0 && decide (g = 0 ∧ z = z')))
  | _, _ => false

def Env.adv (E : Env) (g : Int) : Env := { E with J := E.J + g }

theorem leqV_ok {E : Env} {g : Int} {z0 : Bool} (hz : z0 = true → E.J = 0) {x y : V} (h : leqV g z0 x y = true) {v : BitVec 64} (hx : x.Has E v) : y.Has (E.adv g) v := by
  cases y with
  | junk => trivial
  | old r' =>
    cases x with
    | old r =>
      have e : r = r' := of_decide_eq_true h
      subst e
      exact hx
    | junk => cases h
    | lin => cases h
  | lin d' a' b' c' z' =>
    cases x with
    | junk => cases h
    | old r => cases h
    | lin d a b c z =>
      simp only [leqV, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_iff, beq_iff_eq] at h
      obtain ⟨⟨h1, rfl, rfl⟩, h2⟩ := h
      have e : (E.adv g).val a' b c z' = E.val a b c z := by
        show a' * (E.J + g) + b * E.K + c * E.S + z' = a * E.J + b * E.K + c * E.S + z
        rcases h2 with ⟨rfl, h2⟩ | ⟨h3, rfl, rfl⟩
        · rw [Int.mul_add]
          omega
        · rw [hz h3]
          simp
      cases d' with
      | true =>
        show (4294967296 : Int) ∣ _
        rw [e]
        exact low_dvd hx
      | false =>
        have h1 : d = false := by simpa using h1
        subst h1
        show (18446744073709551616 : Int) ∣ _
        rw [e]
        exact hx

def leqF (g : Int) (z0 : Bool) : Fl → Fl → Bool
  | _, .no => true
  | .nz n, .nz m => decide (n = m)
  | .sub x y, .sub x' y' => leqV g z0 x x' && leqV g z0 y y'
  | _, _ => false

theorem leqF_ok {E : Env} {g : Int} {z0 : Bool} (hz : z0 = true → E.J = 0) {x y : Fl} (h : leqF g z0 x y = true) {n : Nzcv} (hx : FlOk E x n) : FlOk (E.adv g) y n := by
  cases y with
  | no => trivial
  | nz m =>
    cases x with
    | nz k =>
      have e : k = m := of_decide_eq_true h
      subst e
      exact hx
    | no => cases h
    | sub => cases h
  | sub x' y' =>
    cases x with
    | no => cases h
    | nz => cases h
    | sub x y =>
      unfold leqF at h
      rw [Bool.and_eq_true] at h
      obtain ⟨u, v, h1, h2, h3⟩ := hx
      exact ⟨u, v, leqV_ok hz h.1 h1, leqV_ok hz h.2 h2, h3⟩

def leqN (a b : Nat) : Bool := decide (8 ≤ b ∨ a = 0 ∨ 0 < b ∧ a ≤ b)

theorem leqN_ok {m : Int} {a b : Nat} {P : Nat → Prop} (h : leqN a b = true) (hk : Knows m a P) : Knows m b P := by
  rcases of_decide_eq_true h with h | h | ⟨h1, h2⟩
  · exact knows_none (by omega)
  · exact ⟨fun _ _ i hi => hk.full h i (by omega), fun _ => hk.full h⟩
  · exact ⟨fun k1 k2 => hk.low (by omega) (by omega), fun k => absurd k (by omega)⟩

def leqC (g : Int) (z0 : Bool) (A : St) (c : Cell) : Bool :=
  match cellAt A c.off with
  | some k => k.h == c.h && leqV g z0 k.v c.v && leqN k.n c.n
  | none => false

def enters (z0 : Bool) (A I : St) : Bool :=
  let g := A.t - I.t
  decide (0 ≤ g ∧ A.sp = I.sp ∧ (z0 = false → 0 < g)) && ((List.range 31).all fun r => leqV g z0 (at_ A.x r) (at_ I.x r) && leqN (need A.k r) (need I.k r)) && I.cells.all (leqC g z0 A) && leqF g z0 A.fl I.fl

theorem enters_ok {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A I : St} {s : State} (h : Good D E W R A s) {z0 : Bool} (hz : z0 = true → E.J = 0) (he : enters z0 A I = true) :
    Good D (E.adv (A.t - I.t)) W R I s ∧ (z0 = false → E.J < (E.adv (A.t - I.t)).J) := by
  simp only [enters, Bool.and_eq_true, decide_eq_true_iff] at he
  obtain ⟨⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩, h6⟩ := he
  refine ⟨⟨⟨?_, h.env.k, ?_, h.env.al, h.env.room, h.env.top⟩, fun r hr => ?_, ?_, fun c hc => ?_, leqF_ok hz h6 h.fl, h.mem, h.map, h.vr, fun r hr => ?_, h.zr⟩, fun e => ?_⟩
  · show 0 ≤ E.J + (A.t - I.t)
    have := h.env.j
    omega
  · show E.J + (A.t - I.t) + E.K + I.t = E.n
    have := h.env.n
    omega
  · exact leqV_ok hz (Bool.and_eq_true .. ▸ List.all_eq_true.mp h4 r (List.mem_range.mpr hr)).1 (h.x r hr)
  · have k := h.sp
    rw [h2] at k
    have k : (18446744073709551616 : Int) ∣ E.val 0 0 1 I.sp - s.sp.toNat := k
    show (18446744073709551616 : Int) ∣ (E.adv (A.t - I.t)).val 0 0 1 I.sp - s.sp.toNat
    have e : (E.adv (A.t - I.t)).val 0 0 1 I.sp = E.val 0 0 1 I.sp := by
      show 0 * _ + 0 * E.K + 1 * E.S + I.sp = 0 * _ + 0 * E.K + 1 * E.S + I.sp
      omega
    rw [e]
    exact k
  · have k := List.all_eq_true.mp h5 c hc
    unfold leqC at k
    split at k
    · next c' hc' =>
      rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at k
      obtain ⟨⟨hh, hv⟩, hn⟩ := k
      obtain ⟨k1, k2⟩ := cellAt_ok hc'
      have q := h.cell c' k1
      obtain ⟨u, q1, q2⟩ := q.val
      have ql := q.lo
      have qh := q.hi
      have qa := q.al
      have qw := q.wr
      rw [k2] at ql qh qa qw q2
      rw [hh] at q2
      exact ⟨ql, qh, qa, ⟨u, leqV_ok hz hv q1, q2⟩, fun h1 h2 i hi => (leqN_ok (P := fun i => i < 4 → W (E.pl (c.off + i))) hn ⟨fun h1 h2 i hi _ => qw h1 h2 i hi, fun h1 i _ hi => qw (by omega) (by
        have := (n_lt E).1
        omega) i hi⟩).low h1 h2 i hi hi⟩
    · cases k
  · exact leqN_ok (Bool.and_eq_true .. ▸ List.all_eq_true.mp h4 r (List.mem_range.mpr hr)).2 (h.kn r hr)
  · show E.J < E.J + (A.t - I.t)
    have := h3 e
    omega

inductive Runs (D : Nat) (s0 : State) : State → (BitVec 64 → Prop) → Regs → State → Prop
  | done (s : State) (W : BitVec 64 → Prop) (R : Regs) : Runs D s0 s W R s
  | step {s u t : State} {W : BitVec 64 → Prop} {R : Regs} {q : Act} : touch s = some q → Fair D s0 W q.acc → (∀ p, p ∈ q.asks → ∀ i, i < p.2 → R p.1 i) → next1 s = some u →
      Runs D s0 u (After R W q.acc) (Gain R q.gets) t → Runs D s0 s W R t

theorem runs_runN {D : Nat} {s0 s t : State} {W : BitVec 64 → Prop} {R : Regs} (h : Runs D s0 s W R t) : ∃ k, runN k s = some t := by
  induction h with
  | done s W R => exact ⟨0, rfl⟩
  | step _ _ _ h3 _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, by unfold runN; rw [h3]; exact hk⟩

structure Ends (D : Nat) (s0 : State) (W : BitVec 64 → Prop) (R : Regs) (s t : State) : Prop where
  runs : Runs D s0 s W R t
  back : Back s0 t
  vregs : t.vregs = s0.vregs
  mem : ∀ a, ¬ Fr D s0 a → t.mem a = s0.mem a

def explore (D : Nat) (code : List (BitVec 32)) (J : Option (Nat × St)) (z0 : Bool) : Nat → Nat → St → Bool
  | 0, _, _ => false
  | f + 1, i, A => match code[i]? with
    | none => false
    | some w => match wordV D code.length i A w with
      | none => false
      | some l => l.all fun p => match p.1 with
        | none => true
        | some j => (match J with | some (H, I) => j == H && enters z0 p.2.2 I | none => false) || explore D code J z0 f j p.2.2

structure Placed (D : Nat) (s0 : State) (code : List (BitVec 32)) (img : Mem) (base : BitVec 64) : Prop where
  al : base.toNat % 4 = 0
  word : ∀ i w, code[i]? = some w → wordAt img (pcOf base i) = some w
  sub : ∀ a b, img a = some b → s0.mem a = some b
  apart : ∀ a b, img a = some b → ¬ Fr D s0 a

theorem explore_ok {D : Nat} {code : List (BitVec 32)} {J : Option (Nat × St)} {z0 : Bool} {img : Mem} {base : BitVec 64} {s0 : State} (hP : Placed D s0 code img base) (hL : Lent s0) {j0 : Int}
    (hz : z0 = true → j0 = 0)
    (hJ : ∀ H I, J = some (H, I) → ∀ E W R s, E.s0 = s0 → Good D E W R I s → s.pc = pcOf base H → (z0 = false → j0 < E.J) → ∃ t, Ends D s0 W R s t) (f : Nat) :
    ∀ {i : Nat} {A : St} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {s : State}, explore D code J z0 f i A = true → E.s0 = s0 → E.J = j0 → Good D E W R A s → s.pc = pcOf base i → ∃ t, Ends D s0 W R s t := by
  induction f with
  | zero => intro i A E W R s h; cases h
  | succ f ih =>
    intro i A E W R s h he hj hg hp
    unfold explore at h
    split at h
    · cases h
    next w hw =>
    split at h
    · cases h
    next l hl =>
    have hr : s.readU32 s.pc = some w := by
      rw [hp]
      refine word_loaded (hP.word i w hw) fun a b hab => ?_
      rw [hg.mem a (by rw [he]; exact hP.apart a b hab), he]
      exact hP.sub a b hab
    obtain ⟨q, u, h1, h2, hk, h3, p, h4, h5, h6, h7⟩ := wordV_ok (by rw [he]; exact hL) hg hp (by rw [hp]; exact pc_aligned hP.al i) hr hl
    rw [he] at h2
    have hb := by_s0 E p.2.1
    have k := List.all_eq_true.mp h p h4
    have more : (∃ t, Ends D s0 (After R W q.acc) (Gain R q.gets) u t) → ∃ t, Ends D s0 W R s t := fun ⟨t, ht⟩ => ⟨t, .step h1 h2 hk h3 ht.runs, ht.back, ht.vregs, ht.mem⟩
    cases ho : p.1 with
    | none =>
      rw [ho] at h7
      have h7 : Back E.s0 u := h7
      rw [he] at h7
      refine more ⟨u, .done _ _ _, h7, ?_, fun a ha => ?_⟩
      · rw [h6.vr, hb.1, he]
      · rw [h6.mem a (by rw [hb.1, he]; exact ha), hb.1, he]
    | some j =>
      rw [ho] at h7 k
      simp only [Bool.or_eq_true] at k
      rcases k with k | k
      · split at k
        · next H I =>
          rw [Bool.and_eq_true, beq_iff_eq] at k
          obtain ⟨rfl, k⟩ := k
          obtain ⟨g1, g2⟩ := enters_ok h6 (fun e => by rw [hb.2, hj]; exact hz e) k
          exact more (hJ _ _ rfl ((E.by p.2.1).adv (p.2.2.t - I.t)) _ _ _ (hb.1.trans he) g1 h7 (fun e => by have k := g2 e; rw [hb.2, hj] at k; exact k))
        · cases k
      · exact more (ih k (hb.1.trans he) (hb.2.trans hj) h6 h7)

theorem tail_ok {D : Nat} {code : List (BitVec 32)} {H : Nat} {I : St} {f : Nat} (h : explore D code (some (H, I)) false f H I = true) {img : Mem} {base : BitVec 64} {s0 : State}
    (hP : Placed D s0 code img base) (hL : Lent s0) (n : Nat) :
    ∀ {E : Env} {W : BitVec 64 → Prop} {R : Regs} {s : State}, E.K.toNat ≤ n → E.s0 = s0 → Good D E W R I s → s.pc = pcOf base H → ∃ t, Ends D s0 W R s t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E W R s hn he hg hp
    refine explore_ok hP hL (z0 := false) (j0 := E.J) (fun e => by cases e) ?_ f h he rfl hg hp
    intro H' I' e E' W' R' s' he' hg' hp' hj
    cases e
    have hj := hj rfl
    have e1 := hg.env.n
    have e2 := hg'.env.n
    have e3 := hg.env.k
    have e4 := hg'.env.k
    have e5 : E'.n = E.n := by unfold Env.n; rw [he', he]
    exact ih E'.K.toNat (by omega) (Nat.le_refl _) he' hg' hp'

def entry : St := { x := .lin true 0 1 0 0 :: (List.range 30).map (fun k => .old (k + 1)), k := 0 :: ((List.range 7).map (· + 1) ++ List.replicate 10 8 ++ List.replicate 13 0), sp := 0, t := 0 }

def checkV (D : Nat) (code : List (BitVec 32)) (J : Option (Nat × St)) (f : Nat) : Bool :=
  explore D code J true f 0 entry && (match J with | some (H, I) => explore D code J false f H I | none => true)

structure Ready (D : Nat) (s : State) : Prop where
  al : s.sp.toNat % 16 = 0
  room : D ≤ s.sp.toNat
  frame : ∀ a, Fr D s a → (s.mem a).isSome = true
  top : s.sp.toNat + 8 * (countOf s - 7) ≤ 18446744073709551616
  lent : ∀ j i : Nat, j + 7 < countOf s → i < 4 → (s.mem (s.sp + BitVec.ofNat 64 (8 * j + i))).isSome = true

def Passed (a0 : Prop) (n : Nat) : Regs := fun r i => r = 0 ∧ a0 ∨ 18 ≤ r ∨ 1 ≤ r ∧ r ≤ 7 ∧ r ≤ n ∧ i < 4

theorem entry_need (r : Nat) (hr : r < 31) : need entry.k r = if r = 0 then 0 else if r ≤ 7 then r else if r < 18 then 8 else 0 := by
  have h : ∀ r : Fin 31, need entry.k r.val = if r.val = 0 then 0 else if r.val ≤ 7 then r.val else if r.val < 18 then 8 else 0 := by decide
  exact h ⟨r, hr⟩

theorem entry_knows {n r : Nat} {a0 : Prop} (h : r ≠ 0) (hr : r < 31) : Knows (n : Int) (need entry.k r) (Passed a0 n r) := by
  rw [entry_need r hr, ite_eq_right h]
  split
  · next h1 => exact ⟨fun _ h2 i hi => .inr (.inr ⟨by omega, h1, by omega, hi⟩), fun h2 => absurd h2 h⟩
  · split
    · exact knows_none (by decide)
    · exact knows_all fun i => .inr (.inl (by omega))

theorem entry_good {D : Nat} {s : State} (h : Ready D s) : Good D ⟨s, 0, (countOf s : Int)⟩ (fun _ => False) (Passed True (countOf s)) entry s := by
  refine ⟨⟨Int.le_refl _, ?_, ?_, ?_, ?_, ?_⟩, fun r hr => ?_, ?_, fun c hc => (by cases hc), trivial, fun a _ => rfl, h.frame, rfl, fun r hr => ?_, fun i => .inr (.inl (by decide))⟩
  · show (0 : Int) ≤ (countOf s : Int); omega
  · show (0 : Int) + (countOf s : Int) + 0 = (countOf s : Int); omega
  · show (s.sp.toNat : Int) % 16 = 0; have := h.al; omega
  · show (D : Int) ≤ (s.sp.toNat : Int); have := h.room; omega
  · show (s.sp.toNat : Int) + 8 * ((countOf s : Int) - 7) ≤ 18446744073709551616; have := h.top; omega
  · match r, hr with
    | 0, _ =>
      show (4294967296 : Int) ∣ (0 * 0 + 1 * (countOf s : Int) + 0 * _ + 0) - (gpr s 0).toNat
      unfold countOf
      omega
    | r + 1, hr =>
      have e : at_ entry.x (r + 1) = .old (r + 1) := by
        unfold at_ entry
        rw [List.getD_eq_getElem?_getD]
        simp [List.getElem?_cons_succ, show r < 30 by omega]
      rw [e]
      rfl
  · show (18446744073709551616 : Int) ∣ (0 * 0 + 0 * _ + 1 * (s.sp.toNat : Int) + 0) - (s.sp.toNat : Int)
    omega
  · by_cases e : r = 0
    · subst e
      exact knows_all fun i => .inl ⟨rfl, trivial⟩
    · exact entry_knows e hr

theorem walk_ok {D : Nat} {code : List (BitVec 32)} {J : Option (Nat × St)} {f : Nat} (h : checkV D code J f = true) {img : Mem} {base : BitVec 64} {s : State}
    (hP : Placed D s code img base) (hR : Ready D s) (hp : s.pc = pcOf base 0) : ∃ t, Ends D s (fun _ => False) (Passed True (countOf s)) s t := by
  unfold checkV at h
  rw [Bool.and_eq_true] at h
  have hL : Lent s := by
    rintro a ⟨j, i, h1, h2, rfl⟩
    exact hR.lent j i h1 h2
  refine explore_ok hP hL (z0 := true) (j0 := 0) (fun _ => rfl) ?_ f h.1 rfl rfl (entry_good hR) hp
  intro H I e E W R s' he hg hp' _
  subst e
  exact tail_ok h.2 hP hL _ (Nat.le_refl _) he hg hp'

theorem walk_inside {D : Nat} {code : List (BitVec 32)} {J : Option (Nat × St)} {f : Nat} (h : checkV D code J f = true) {img : Mem} {base : BitVec 64} {s : State}
    (hP : Placed D s code img base) (hR : Ready D s) (hp : s.pc = pcOf base 0) : ∃ t, Runs D s s (fun _ => False) (Passed True (countOf s)) t ∧ t.pc = gpr s 30 :=
  let ⟨t, ht⟩ := walk_ok h hP hR hp
  ⟨t, ht.runs, ht.back.pc⟩

theorem walk_whole {D : Nat} {code : List (BitVec 32)} {J : Option (Nat × St)} {f : Nat} (h : checkV D code J f = true) {img : Mem} {base : BitVec 64} {s : State}
    (hP : Placed D s code img base) (hR : Ready D s) (hp : s.pc = pcOf base 0) :
    ∃ k t, runN k s = some t ∧ Back s t ∧ t.vregs = s.vregs ∧ ∀ a, ¬ Fr D s a → t.mem a = s.mem a :=
  let ⟨t, ht⟩ := walk_ok h hP hR hp
  let ⟨k, hk⟩ := runs_runN ht.runs
  ⟨k, t, hk, ht.back, ht.vregs, ht.mem⟩

def blank (n : Nat) (s : State) : State := { s with gprs := fun i => if i.val = 0 then BitVec.ofNat 64 n else s.gprs i }

theorem blank_gpr (n : Nat) (s : State) {r : Nat} (h : r ≠ 0) : gpr (blank n s) r = gpr s r := by
  unfold gpr blank
  split
  · exact ite_eq_right h
  · rfl

theorem blank_count {n : Nat} (h : n ≤ 7) (s : State) : countOf (blank n s) = n := by
  show (BitVec.ofNat 64 n).toNat % 4294967296 = n
  rw [BitVec.toNat_ofNat]
  omega

def entryF (n : Nat) : St := { entry with x := .junk :: (List.range 30).map (fun k => .old (k + 1)), k := (if n = 0 then 0 else 8) :: entry.k.tail, t := n }

theorem entryF_need (n r : Nat) (h : r ≠ 0) : need (entryF n).k r = need entry.k r := by
  cases r with
  | zero => exact absurd rfl h
  | succ r => rfl

def checkF (D : Nat) (code : List (BitVec 32)) (n f : Nat) : Bool := decide (n ≤ 7) && explore D code none true f 0 (entryF n)

structure Room (D : Nat) (s : State) : Prop where
  al : s.sp.toNat % 16 = 0
  room : D ≤ s.sp.toNat
  frame : ∀ a, Fr D s a → (s.mem a).isSome = true

theorem free_ok {D : Nat} {code : List (BitVec 32)} {n f : Nat} (h : checkF D code n f = true) {img : Mem} {base : BitVec 64} {s : State}
    (hP : Placed D s code img base) (hR : Room D s) (hp : s.pc = pcOf base 0) : ∃ t, Ends D (blank n s) (fun _ => False) (Passed (n = 0) n) s t := by
  unfold checkF at h
  rw [Bool.and_eq_true, decide_eq_true_iff] at h
  obtain ⟨hn, h⟩ := h
  have hc := blank_count hn s
  have hS : Ready D (blank n s) := ⟨hR.al, hR.room, hR.frame, by
    show s.sp.toNat + 8 * (countOf (blank n s) - 7) ≤ _
    rw [hc]
    have := s.sp.isLt
    omega, fun j i h1 => by rw [hc] at h1; omega⟩
  have hL : Lent (blank n s) := by
    rintro a ⟨j, i, h1, h2, rfl⟩
    exact hS.lent j i h1 h2
  have g := entry_good hS
  refine explore_ok (s0 := blank n s) ⟨hP.al, hP.word, hP.sub, hP.apart⟩ hL (z0 := true) (j0 := 0) (fun _ => rfl) (fun H I e => by cases e) f h rfl rfl
    (E := ⟨blank n s, 0, 0⟩) ⟨⟨Int.le_refl _, Int.le_refl _, ?_, g.env.al, g.env.room, g.env.top⟩, fun r hr => ?_, ?_, fun c hc => (by cases hc), trivial, g.mem, g.map, g.vr, fun r hr => ?_, fun i => .inr (.inl (by decide))⟩ hp
  · show (0 : Int) + 0 + n = (countOf (blank n s) : Int)
    rw [hc]
    omega
  · match r, hr with
    | 0, _ => trivial
    | r + 1, hr =>
      have e : at_ (entryF n).x (r + 1) = .old (r + 1) := by
        unfold at_ entryF
        rw [List.getD_eq_getElem?_getD]
        simp [List.getElem?_cons_succ, show r < 30 by omega]
      rw [e]
      exact (blank_gpr n s (Nat.succ_ne_zero r)).symm
  · show (18446744073709551616 : Int) ∣ (0 * 0 + 0 * _ + 1 * (s.sp.toNat : Int) + 0) - (s.sp.toNat : Int)
    omega
  · show Knows (countOf (blank n s) : Int) _ _
    rw [hc]
    by_cases e : r = 0
    · subst e
      show Knows _ (if n = 0 then 0 else 8) _
      split
      · next e => exact knows_all fun i => .inl ⟨rfl, e⟩
      · exact knows_none (by decide)
    · rw [entryF_need n r e]
      exact entry_knows e hr

theorem free_inside {D : Nat} {code : List (BitVec 32)} {n f : Nat} (h : checkF D code n f = true) {img : Mem} {base : BitVec 64} {s : State}
    (hP : Placed D s code img base) (hR : Room D s) (hp : s.pc = pcOf base 0) : ∃ t, Runs D (blank n s) s (fun _ => False) (Passed (n = 0) n) t ∧ t.pc = gpr s 30 :=
  let ⟨t, ht⟩ := free_ok h hP hR hp
  ⟨t, ht.runs, ht.back.pc.trans (blank_gpr n s (by decide))⟩

theorem free_whole {D : Nat} {code : List (BitVec 32)} {n f : Nat} (h : checkF D code n f = true) {img : Mem} {base : BitVec 64} {s : State}
    (hP : Placed D s code img base) (hR : Room D s) (hp : s.pc = pcOf base 0) :
    ∃ k t, runN k s = some t ∧ Back s t ∧ t.vregs = s.vregs ∧ ∀ a, ¬ Fr D s a → t.mem a = s.mem a :=
  let ⟨t, ht⟩ := free_ok h hP hR hp
  let ⟨k, hk⟩ := runs_runN ht.runs
  ⟨k, t, hk, ⟨ht.back.pc.trans (blank_gpr n s (by decide)), ht.back.sp, fun r h1 h2 => (ht.back.keep r h1 h2).trans (blank_gpr n s (by omega))⟩, ht.vregs, ht.mem⟩

theorem own_only {D n : Nat} (hn : n ≤ 7) {s : State} {W : BitVec 64 → Prop} {l : List Acc} (h : Fair D (blank n s) W l) :
    ∀ q, q ∈ l → ∀ a, q.Has a → Fr D s a ∧ (q.st = false → W a) := by
  intro q hq a ha
  have k := h q hq a ha
  split at k
  · next e => exact ⟨k, fun e' => by rw [e] at e'; cases e'⟩
  · rcases k with ⟨j, i, h1, _⟩ | k
    · rw [blank_count hn] at h1
      omega
    · exact ⟨k.1, fun _ => k.2⟩

theorem late_word {a0 : Prop} {n r i : Nat} (h1 : n < r) (h2 : r < 18) : ¬ Passed a0 n r i := by
  rintro (⟨h, _⟩ | h | ⟨_, h, h4, _⟩) <;> omega

theorem high_half {a0 : Prop} {n r i : Nat} (h1 : 1 ≤ r) (h2 : r < 18) (h3 : 4 ≤ i) : ¬ Passed a0 n r i := by
  rintro (⟨h, _⟩ | h | ⟨_, _, _, h⟩) <;> omega

end A64Safe.Var

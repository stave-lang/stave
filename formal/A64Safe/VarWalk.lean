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

def leqC (g : Int) (z0 : Bool) (A : St) (c : Cell) : Bool :=
  match cellAt A c.off with
  | some k => k.h == c.h && leqV g z0 k.v c.v
  | none => false

def enters (z0 : Bool) (A I : St) : Bool :=
  let g := A.t - I.t
  decide (0 ≤ g ∧ A.sp = I.sp ∧ (z0 = false → 0 < g)) && ((List.range 31).all fun r => leqV g z0 (at_ A.x r) (at_ I.x r)) && I.cells.all (leqC g z0 A) && leqF g z0 A.fl I.fl

theorem enters_ok {D : Nat} {E : Env} {W : BitVec 64 → Prop} {A I : St} {s : State} (h : Good D E W A s) {z0 : Bool} (hz : z0 = true → E.J = 0) (he : enters z0 A I = true) :
    Good D (E.adv (A.t - I.t)) W I s ∧ (z0 = false → E.J < (E.adv (A.t - I.t)).J) := by
  simp only [enters, Bool.and_eq_true, decide_eq_true_iff] at he
  obtain ⟨⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩, h6⟩ := he
  refine ⟨⟨⟨?_, h.env.k, ?_, h.env.al, h.env.room, h.env.top⟩, fun r hr => ?_, ?_, fun c hc => ?_, leqF_ok hz h6 h.fl, h.mem, h.map, h.vr⟩, fun e => ?_⟩
  · show 0 ≤ E.J + (A.t - I.t)
    have := h.env.j
    omega
  · show E.J + (A.t - I.t) + E.K + I.t = E.n
    have := h.env.n
    omega
  · exact leqV_ok hz (List.all_eq_true.mp h4 r (List.mem_range.mpr hr)) (h.x r hr)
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
      rw [Bool.and_eq_true, beq_iff_eq] at k
      obtain ⟨k1, k2⟩ := cellAt_ok hc'
      have q := h.cell c' k1
      obtain ⟨u, q1, q2⟩ := q.val
      have ql := q.lo
      have qh := q.hi
      have qa := q.al
      have qw := q.wr
      rw [k2] at ql qh qa qw q2
      rw [k.1] at q2
      exact ⟨ql, qh, qa, ⟨u, leqV_ok hz k.2 q1, q2⟩, qw⟩
    · cases k
  · show E.J < E.J + (A.t - I.t)
    have := h3 e
    omega

inductive Runs (D : Nat) (s0 : State) : State → (BitVec 64 → Prop) → State → Prop
  | done (s : State) (W : BitVec 64 → Prop) : Runs D s0 s W s
  | step {s u t : State} {W : BitVec 64 → Prop} {l : List Acc} : touch s = some l → Fair D s0 W l → next1 s = some u → Runs D s0 u (After W l) t → Runs D s0 s W t

theorem runs_runN {D : Nat} {s0 s t : State} {W : BitVec 64 → Prop} (h : Runs D s0 s W t) : ∃ k, runN k s = some t := by
  induction h with
  | done s W => exact ⟨0, rfl⟩
  | step _ _ h3 _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, by unfold runN; rw [h3]; exact hk⟩

structure Ends (D : Nat) (s0 : State) (W : BitVec 64 → Prop) (s t : State) : Prop where
  runs : Runs D s0 s W t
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
    (hJ : ∀ H I, J = some (H, I) → ∀ E W s, E.s0 = s0 → Good D E W I s → s.pc = pcOf base H → (z0 = false → j0 < E.J) → ∃ t, Ends D s0 W s t) (f : Nat) :
    ∀ {i : Nat} {A : St} {E : Env} {W : BitVec 64 → Prop} {s : State}, explore D code J z0 f i A = true → E.s0 = s0 → E.J = j0 → Good D E W A s → s.pc = pcOf base i → ∃ t, Ends D s0 W s t := by
  induction f with
  | zero => intro i A E W s h; cases h
  | succ f ih =>
    intro i A E W s h he hj hg hp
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
    obtain ⟨q, u, h1, h2, h3, p, h4, h5, h6, h7⟩ := wordV_ok (by rw [he]; exact hL) hg hp (by rw [hp]; exact pc_aligned hP.al i) hr hl
    rw [he] at h2
    have hb := by_s0 E p.2.1
    have k := List.all_eq_true.mp h p h4
    have more : (∃ t, Ends D s0 (After W q) u t) → ∃ t, Ends D s0 W s t := fun ⟨t, ht⟩ => ⟨t, .step h1 h2 h3 ht.runs, ht.back, ht.vregs, ht.mem⟩
    cases ho : p.1 with
    | none =>
      rw [ho] at h7
      have h7 : Back E.s0 u := h7
      rw [he] at h7
      refine more ⟨u, .done _ _, h7, ?_, fun a ha => ?_⟩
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
          exact more (hJ _ _ rfl ((E.by p.2.1).adv (p.2.2.t - I.t)) _ _ (hb.1.trans he) g1 h7 (fun e => by have k := g2 e; rw [hb.2, hj] at k; exact k))
        · cases k
      · exact more (ih k (hb.1.trans he) (hb.2.trans hj) h6 h7)

theorem tail_ok {D : Nat} {code : List (BitVec 32)} {H : Nat} {I : St} {f : Nat} (h : explore D code (some (H, I)) false f H I = true) {img : Mem} {base : BitVec 64} {s0 : State}
    (hP : Placed D s0 code img base) (hL : Lent s0) (n : Nat) :
    ∀ {E : Env} {W : BitVec 64 → Prop} {s : State}, E.K.toNat ≤ n → E.s0 = s0 → Good D E W I s → s.pc = pcOf base H → ∃ t, Ends D s0 W s t := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E W s hn he hg hp
    refine explore_ok hP hL (z0 := false) (j0 := E.J) (fun e => by cases e) ?_ f h he rfl hg hp
    intro H' I' e E' W' s' he' hg' hp' hj
    cases e
    have hj := hj rfl
    have e1 := hg.env.n
    have e2 := hg'.env.n
    have e3 := hg.env.k
    have e4 := hg'.env.k
    have e5 : E'.n = E.n := by unfold Env.n; rw [he', he]
    exact ih E'.K.toNat (by omega) (Nat.le_refl _) he' hg' hp'

def entry : St := { x := .lin true 0 1 0 0 :: (List.range 30).map (fun k => .old (k + 1)), sp := 0, t := 0 }

def checkV (D : Nat) (code : List (BitVec 32)) (J : Option (Nat × St)) (f : Nat) : Bool :=
  explore D code J true f 0 entry && (match J with | some (H, I) => explore D code J false f H I | none => true)

structure Ready (D : Nat) (s : State) : Prop where
  al : s.sp.toNat % 16 = 0
  room : D ≤ s.sp.toNat
  frame : ∀ a, Fr D s a → (s.mem a).isSome = true
  top : s.sp.toNat + 8 * (countOf s - 7) ≤ 18446744073709551616
  lent : ∀ j i : Nat, j + 7 < countOf s → i < 4 → (s.mem (s.sp + BitVec.ofNat 64 (8 * j + i))).isSome = true

theorem entry_good {D : Nat} {s : State} (h : Ready D s) : Good D ⟨s, 0, (countOf s : Int)⟩ (fun _ => False) entry s := by
  refine ⟨⟨Int.le_refl _, ?_, ?_, ?_, ?_, ?_⟩, fun r hr => ?_, ?_, fun c hc => (by cases hc), trivial, fun a _ => rfl, h.frame, rfl⟩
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

theorem walk_ok {D : Nat} {code : List (BitVec 32)} {J : Option (Nat × St)} {f : Nat} (h : checkV D code J f = true) {img : Mem} {base : BitVec 64} {s : State}
    (hP : Placed D s code img base) (hR : Ready D s) (hp : s.pc = pcOf base 0) : ∃ t, Ends D s (fun _ => False) s t := by
  unfold checkV at h
  rw [Bool.and_eq_true] at h
  have hL : Lent s := by
    rintro a ⟨j, i, h1, h2, rfl⟩
    exact hR.lent j i h1 h2
  refine explore_ok hP hL (z0 := true) (j0 := 0) (fun _ => rfl) ?_ f h.1 rfl rfl (entry_good hR) hp
  intro H I e E W s' he hg hp' _
  subst e
  exact tail_ok h.2 hP hL _ (Nat.le_refl _) he hg hp'

theorem walk_inside {D : Nat} {code : List (BitVec 32)} {J : Option (Nat × St)} {f : Nat} (h : checkV D code J f = true) {img : Mem} {base : BitVec 64} {s : State}
    (hP : Placed D s code img base) (hR : Ready D s) (hp : s.pc = pcOf base 0) : ∃ t, Runs D s s (fun _ => False) t ∧ t.pc = gpr s 30 :=
  let ⟨t, ht⟩ := walk_ok h hP hR hp
  ⟨t, ht.runs, ht.back.pc⟩

theorem walk_whole {D : Nat} {code : List (BitVec 32)} {J : Option (Nat × St)} {f : Nat} (h : checkV D code J f = true) {img : Mem} {base : BitVec 64} {s : State}
    (hP : Placed D s code img base) (hR : Ready D s) (hp : s.pc = pcOf base 0) :
    ∃ k t, runN k s = some t ∧ Back s t ∧ t.vregs = s.vregs ∧ ∀ a, ¬ Fr D s a → t.mem a = s.mem a :=
  let ⟨t, ht⟩ := walk_ok h hP hR hp
  let ⟨k, hk⟩ := runs_runN ht.runs
  ⟨k, t, hk, ht.back, ht.vregs, ht.mem⟩

def blank (s : State) : State := { s with gprs := fun i => if i.val = 0 then 0#64 else s.gprs i }

theorem blank_gpr (s : State) {r : Nat} (h : r ≠ 0) : gpr (blank s) r = gpr s r := by
  unfold gpr blank
  split
  · exact ite_eq_right h
  · rfl

theorem blank_count (s : State) : countOf (blank s) = 0 := rfl

def entryF : St := { entry with x := .junk :: (List.range 30).map (fun k => .old (k + 1)) }

def checkF (D : Nat) (code : List (BitVec 32)) (f : Nat) : Bool := explore D code none true f 0 entryF

structure Room (D : Nat) (s : State) : Prop where
  al : s.sp.toNat % 16 = 0
  room : D ≤ s.sp.toNat
  frame : ∀ a, Fr D s a → (s.mem a).isSome = true

theorem free_ok {D : Nat} {code : List (BitVec 32)} {f : Nat} (h : checkF D code f = true) {img : Mem} {base : BitVec 64} {s : State}
    (hP : Placed D s code img base) (hR : Room D s) (hp : s.pc = pcOf base 0) : ∃ t, Ends D (blank s) (fun _ => False) s t := by
  have hS : Ready D (blank s) := ⟨hR.al, hR.room, hR.frame, by
    show s.sp.toNat + 8 * (countOf (blank s) - 7) ≤ _
    rw [blank_count]
    have := s.sp.isLt
    omega, fun j i h1 => by rw [blank_count] at h1; omega⟩
  have hL : Lent (blank s) := by
    rintro a ⟨j, i, h1, h2, rfl⟩
    exact hS.lent j i h1 h2
  have g := entry_good hS
  refine explore_ok (s0 := blank s) ⟨hP.al, hP.word, hP.sub, hP.apart⟩ hL (z0 := true) (j0 := 0) (fun _ => rfl) (fun H I e => by cases e) f h rfl rfl
    (E := ⟨blank s, 0, (countOf (blank s) : Int)⟩) ⟨g.env, fun r hr => ?_, g.sp, fun c hc => (by cases hc), trivial, g.mem, g.map, g.vr⟩ hp
  match r, hr with
  | 0, _ => trivial
  | r + 1, hr =>
    have e : at_ entryF.x (r + 1) = .old (r + 1) := by
      unfold at_ entryF
      rw [List.getD_eq_getElem?_getD]
      simp [List.getElem?_cons_succ, show r < 30 by omega]
    rw [e]
    exact (blank_gpr s (Nat.succ_ne_zero r)).symm

theorem free_inside {D : Nat} {code : List (BitVec 32)} {f : Nat} (h : checkF D code f = true) {img : Mem} {base : BitVec 64} {s : State}
    (hP : Placed D s code img base) (hR : Room D s) (hp : s.pc = pcOf base 0) : ∃ t, Runs D (blank s) s (fun _ => False) t ∧ t.pc = gpr s 30 :=
  let ⟨t, ht⟩ := free_ok h hP hR hp
  ⟨t, ht.runs, ht.back.pc.trans (blank_gpr s (by decide))⟩

theorem free_whole {D : Nat} {code : List (BitVec 32)} {f : Nat} (h : checkF D code f = true) {img : Mem} {base : BitVec 64} {s : State}
    (hP : Placed D s code img base) (hR : Room D s) (hp : s.pc = pcOf base 0) :
    ∃ k t, runN k s = some t ∧ Back s t ∧ t.vregs = s.vregs ∧ ∀ a, ¬ Fr D s a → t.mem a = s.mem a :=
  let ⟨t, ht⟩ := free_ok h hP hR hp
  let ⟨k, hk⟩ := runs_runN ht.runs
  ⟨k, t, hk, ⟨ht.back.pc.trans (blank_gpr s (by decide)), ht.back.sp, fun r h1 h2 => (ht.back.keep r h1 h2).trans (blank_gpr s (by omega))⟩, ht.vregs, ht.mem⟩

theorem own_only {D : Nat} {s : State} {W : BitVec 64 → Prop} {l : List Acc} (h : Fair D (blank s) W l) :
    ∀ q, q ∈ l → ∀ a, q.Has a → Fr D s a ∧ (q.st = false → W a) := by
  intro q hq a ha
  have k := h q hq a ha
  split at k
  · next e => exact ⟨k, fun e' => by rw [e] at e'; cases e'⟩
  · rcases k with ⟨j, i, h1, _⟩ | k
    · rw [blank_count] at h1
      omega
    · exact ⟨k.1, fun _ => k.2⟩

end A64Safe.Var

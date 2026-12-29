import IrLoops.Lanes
set_option autoImplicit false

namespace Ir.Loops

open Tab Duo Arms

section
variable {F : Fixed} {T : Tables} {tab : Tab} {φ ψ : Nat → Val} {n : Nat}

structure Addr where
  base : Tm
  idx : Option Tm := none
  step : Nat := 0
  off : Nat := 0
deriving DecidableEq, Repr

def Addr.turn (F : Fixed) (T : Tables) (φ : Nat → Val) (s : Addr) : Word :=
  match s.idx with
  | some i => BitVec.ofInt 64 ((i.eval F T φ).toInt * s.step)
  | none => 0

def Addr.word (F : Fixed) (T : Tables) (φ : Nat → Val) (s : Addr) : Word :=
  (s.base.eval F T φ).word + s.turn F T φ + BitVec.ofNat 64 s.off

def Addr.on (s : Addr) (n : Nat) : Addr := { s with off := s.off + n }

theorem Addr.on_word (s : Addr) (n : Nat) : (s.on n).word F T φ = s.word F T φ + BitVec.ofNat 64 n := by
  show _ + s.turn F T φ + BitVec.ofNat 64 (s.off + n) = _
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl

def Addr.upto (n : Nat) (s : Addr) : Bool := s.base.upto n && (match s.idx with | some i => i.upto n | none => true)

theorem Addr.congr {s : Addr} (h : Agree n φ ψ) (u : s.upto n = true) : s.word F T φ = s.word F T ψ := by
  unfold Addr.upto at u
  rw [Bool.and_eq_true] at u
  unfold Addr.word Addr.turn
  rw [Tm.eval_congr h _ u.1]
  cases e : s.idx with
  | none => rfl
  | some i => rw [e] at u; dsimp only at u ⊢; rw [Tm.eval_congr h _ u.2]

theorem Addr.upto_mono {s : Addr} {k : Nat} (h : n ≤ k) (u : s.upto n = true) : s.upto k = true := by
  unfold Addr.upto at u ⊢
  rw [Bool.and_eq_true] at u ⊢
  refine ⟨Tab.upto_mono h _ u.1, ?_⟩
  cases e : s.idx with
  | none => rfl
  | some i => rw [e] at u; exact Tab.upto_mono h _ u.2

def wide (T : Types) (ty : Option Ty) : Bool :=
  match ty with
  | some t => (match T.key t with | .int false w => w.bits == 64 | _ => false)
  | none => false

theorem wide_key {T : Types} {ty : Option Ty} (h : wide T ty = true) : ∃ w, T.key (ty.getD 0) = .int false w ∧ w.bits = 64 := by
  unfold wide at h
  split at h
  · split at h
    · rename_i w e; exact ⟨w, e, by simpa using h⟩
    · cases h
  · cases h

theorem int_int (z : Int) : (Val.int z).toInt = z := rfl

theorem wrap_wide (z : Int) : (IT.mk false 64).wrap z = z % 18446744073709551616 := by
  unfold IT.wrap IT.rep
  simp
  omega

theorem clamp_wide (z : Int) : (IT.mk false 64).clamp z = max 0 (min 18446744073709551615 z) := by
  unfold IT.clamp IT.lo IT.hi
  simp

theorem add_eval {ty : Option Ty} {tys : List (Option Ty)} {vs : List Val} (hp : T.types.plain (.total .addWrap) ty tys = true)
    (hw : wide T.types ty = true) :
    got F T (.total .addWrap) ty tys vs =
      .val (some (.int (((vs.getD 0 (.int 0)).toInt + (vs.getD 1 (.int 0)).toInt) % 18446744073709551616))) := by
  obtain ⟨w, hk, hb⟩ := wide_key hw
  rw [got_plain hp rfl]
  simp only [runScalar, Total.run, hk, Key.it, hb, Total.int, wrap_wide, Key.val]

theorem sat_eval {ty : Option Ty} {tys : List (Option Ty)} {vs : List Val} (hp : T.types.plain (.total .subSat) ty tys = true)
    (hw : wide T.types ty = true) :
    got F T (.total .subSat) ty tys vs =
      .val (some (.int (max 0 (min 18446744073709551615 ((vs.getD 0 (.int 0)).toInt - (vs.getD 1 (.int 0)).toInt))))) := by
  obtain ⟨w, hk, hb⟩ := wide_key hw
  rw [got_plain hp rfl]
  simp only [runScalar, Total.run, hk, Key.it, hb, Total.int, clamp_wide, Key.val]

def asks (T : Types) (o : Total) (ty : Option Ty) (tys : List (Option Ty)) : Bool := T.plain (.total o) ty tys && T.key (ty.getD 0) == .bool

theorem asks_eval {o : Total} {ty : Option Ty} {tys : List (Option Ty)} {vs : List Val} (h : asks T.types o ty tys = true) :
    got F T (.total o) ty tys vs = .val (some (o.run T.types (ty.getD 0) ((tys.getD 0 none).getD 0) (vs.getD 0 (.int 0)) (vs.getD 1 (.int 0)))) ∧
      T.types.key (ty.getD 0) = .bool := by
  unfold asks at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨by rw [got_plain h.1 rfl]; rfl, h.2⟩

theorem less_true {o : Total} {ty : Option Ty} {tys : List (Option Ty)} {a b : Tm} (h : asks T.types o ty tys = true) :
    (o = .lt → (((Tm.app (.total o) ty tys [a, b]).eval F T φ).isTrue = true ↔ (a.eval F T φ).toInt < (b.eval F T φ).toInt)) ∧
    (o = .le → (((Tm.app (.total o) ty tys [a, b]).eval F T φ).isTrue = true ↔ (a.eval F T φ).toInt ≤ (b.eval F T φ).toInt)) ∧
    (o = .ge → (((Tm.app (.total o) ty tys [a, b]).eval F T φ).isTrue = true ↔ (b.eval F T φ).toInt ≤ (a.eval F T φ).toInt)) := by
  have e := asks_eval (F := F) (vs := Tm.evals F T φ [a, b]) h
  have ev : (Tm.app (.total o) ty tys [a, b]).eval F T φ =
      o.run T.types (ty.getD 0) ((tys.getD 0 none).getD 0) (a.eval F T φ) (b.eval F T φ) := by
    show (got F T (.total o) ty tys (Tm.evals F T φ [a, b])).out = _
    rw [e.1]; rfl
  refine ⟨?_, ?_, ?_⟩ <;>
  · rintro rfl
    rw [ev]
    simp only [Total.run, e.2, Key.val, Total.int, Val.isTrue]
    split <;> simp_all

def met (tab : Tab) (p : Tm → Bool) (i : Nat) : Bool := match tab.nodes[i]? with | some t => p t | none => false

def fact (tab : Tab) (p : Tm → Bool) : Bool :=
  match tab.truth.foldl (fun r i v => if r.isSome || !v then r else if met tab p i then some i else none) none with
  | some i => tab.truth[i]? == some true && met tab p i
  | none => false

theorem fact_spec (h : Fit F T tab φ) {p : Tm → Bool} (hf : fact tab p = true) : ∃ t, p t = true ∧ (t.eval F T φ).isTrue = true := by
  unfold fact at hf
  split at hf
  · rename_i i _
    rw [Bool.and_eq_true, beq_iff_eq] at hf
    obtain ⟨h1, h2⟩ := hf
    unfold met at h2
    split at h2
    · rename_i t ht
      exact ⟨t, h2, by rw [h.node i t ht]; exact (h.truth i true h1).2⟩
    · cases h2
  · cases hf

def leqs (T : Tables) (n u : Tm) (t : Tm) : Bool :=
  match t with
  | .app (.total .le) ty tys [a, b] => asks T.types .le ty tys && a == n && b == u
  | .app (.total .ge) ty tys [b, a] => asks T.types .ge ty tys && a == n && b == u
  | .app (.total .lt) ty tys [a, b] => asks T.types .lt ty tys && a == n && b == u
  | _ => false

def leq (T : Tables) (tab : Tab) (n u : Tm) : Bool :=
  n == u || (match n, u with | .int a, .int b => decide (a ≤ b) | _, _ => false) || fact tab (leqs T n u)

theorem leq_spec (h : Fit F T tab φ) {a b : Tm} (hl : leq T tab a b = true) : (a.eval F T φ).toInt ≤ (b.eval F T φ).toInt := by
  unfold leq at hl
  rw [Bool.or_eq_true, Bool.or_eq_true] at hl
  rcases hl with (hl | hl) | hl
  · rw [eq_of_beq hl]; exact Int.le_refl _
  · split at hl
    · exact of_decide_eq_true hl
    · cases hl
  · obtain ⟨t, h1, h2⟩ := fact_spec h hl
    unfold leqs at h1
    split at h1
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨⟨h1, rfl⟩, rfl⟩ := h1
      exact ((less_true h1).2.1 rfl).mp h2
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨⟨h1, rfl⟩, rfl⟩ := h1
      exact ((less_true h1).2.2 rfl).mp h2
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨⟨h1, rfl⟩, rfl⟩ := h1
      exact Int.le_of_lt (((less_true h1).1 rfl).mp h2)
    · cases h1

def tops (T : Tables) (tab : Tab) (c : Nat) (u e : Tm) : Bool :=
  match e with
  | .int z => leq T tab (.int (z + c)) u
  | .name j => match tab.nodes[j]? with
    | some (.app (.total .subSat) ty tys [n, .int d]) => T.types.plain (.total .subSat) ty tys && wide T.types ty && decide ((c : Int) ≤ d) && leq T tab n u
    | _ => c == 0 && leq T tab e u
  | _ => false

theorem tops_spec (h : Fit F T tab φ) {c : Nat} {u e : Tm} (ht : tops T tab c u e = true) {b : Int} (h0 : 0 ≤ b)
    (hb : b < (e.eval F T φ).toInt) : b + c < (u.eval F T φ).toInt := by
  unfold tops at ht
  split at ht
  · rename_i z
    have := leq_spec h ht
    simp only [Tm.eval, int_int] at this hb
    omega
  · rename_i j
    split at ht
    · rename_i ty tys n d hn
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := ht
      have l := leq_spec h h4
      have e1 := h.node j _ hn
      simp only [Tm.eval, sat_eval h1 h2, Got.out, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, int_int] at e1
      simp only [Tm.eval, ← e1, int_int] at hb
      omega
    · rw [Bool.and_eq_true, beq_iff_eq] at ht
      have := leq_spec h ht.2
      omega
  · cases ht

def unders (T : Tables) (tab : Tab) (b : Tm) (c : Nat) (u : Tm) (t : Tm) : Bool :=
  match t with
  | .app (.total .lt) ty tys [a, e] => asks T.types .lt ty tys && (a == b && tops T tab c u e || match a, b with
    | .int (.ofNat z), .int 0 => decide (z ≤ c) && tops T tab (c - z) u e
    | _, _ => false)
  | _ => false

def below (T : Tables) (tab : Tab) (b : Tm) (c : Nat) (u : Tm) : Bool := fact tab (unders T tab b c u)

theorem below_spec (h : Fit F T tab φ) {b u : Tm} {c : Nat} (hb : below T tab b c u = true) (h0 : 0 ≤ (b.eval F T φ).toInt) :
    (b.eval F T φ).toInt + c < (u.eval F T φ).toInt := by
  obtain ⟨t, h1, h2⟩ := fact_spec h hb
  unfold unders at h1
  split at h1
  · rw [Bool.and_eq_true, Bool.or_eq_true] at h1
    obtain ⟨h1, h3⟩ := h1
    have lt := ((less_true h1).1 rfl).mp h2
    rcases h3 with h3 | h3
    · rw [Bool.and_eq_true, beq_iff_eq] at h3
      obtain ⟨rfl, h3⟩ := h3
      exact tops_spec h h3 h0 lt
    · split at h3
      · rename_i z
        rw [Bool.and_eq_true, decide_eq_true_eq] at h3
        have := tops_spec h h3.2 (b := z) (by omega) (by simpa [Tm.eval, int_int] using lt)
        simp only [Tm.eval, int_int]
        omega
      · cases h3
  · cases h1

def lin (T : Tables) (tab : Tab) : Nat → Tm → Tm × Nat
  | 0, t => (t, 0)
  | n + 1, t => match t with
    | .name k => match tab.nodes[k]? with
      | some (.app (.total .addWrap) ty tys [a, .int (.ofNat c)]) =>
        if T.types.plain (.total .addWrap) ty tys && wide T.types ty then let r := lin T tab n a; (r.1, r.2 + c) else (.name k, 0)
      | _ => (.name k, 0)
    | .int (.ofNat c) => (.int 0, c)
    | t => (t, 0)

structure Sums (F : Fixed) (T : Tables) (φ : Nat → Val) (t : Tm) (r : Tm × Nat) : Prop where
  word : (t.eval F T φ).toInt % 18446744073709551616 = ((r.1.eval F T φ).toInt + r.2) % 18446744073709551616
  le : 0 ≤ (r.1.eval F T φ).toInt → 0 ≤ (t.eval F T φ).toInt ∧ (t.eval F T φ).toInt ≤ (r.1.eval F T φ).toInt + r.2

theorem Sums.self (t : Tm) : Sums F T φ t (t, 0) := ⟨by simp, fun h => ⟨h, by simp⟩⟩

theorem lin_spec (h : Fit F T tab φ) : ∀ (n : Nat) (t : Tm), Sums F T φ t (lin T tab n t)
  | 0, t => .self t
  | n + 1, t => by
    unfold lin
    split
    · rename_i k
      split
      · rename_i ty tys a c hn
        split
        · rename_i hp
          rw [Bool.and_eq_true] at hp
          obtain ⟨w, l⟩ := lin_spec h n a
          have e1 := h.node k _ hn
          simp only [Tm.eval, add_eval hp.1 hp.2, Got.out, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, int_int, Int.ofNat_eq_natCast] at e1
          refine ⟨?_, fun h0 => ?_⟩
          · simp only [Tm.eval, ← e1, int_int]; push_cast; omega
          · have := l h0
            simp only [Tm.eval, ← e1, int_int]; push_cast; omega
        · exact .self _
      · exact .self _
    · rename_i c
      exact ⟨by simp [Tm.eval, int_int], fun _ => by simp [Tm.eval, int_int]⟩
    · exact .self _

theorem ofInt_congr {a b : Int} (h : a % 18446744073709551616 = b % 18446744073709551616) : BitVec.ofInt 64 a = BitVec.ofInt 64 b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofInt]
  exact congrArg Int.toNat h

theorem elem_split {i b : Int} {c s : Nat} (h : i % 18446744073709551616 = (b + c) % 18446744073709551616) :
    BitVec.ofInt 64 (i * s) = BitVec.ofInt 64 (b * s) + BitVec.ofNat 64 (c * s) := by
  rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
  apply ofInt_congr
  rw [Int.mul_emod, h, ← Int.mul_emod, Int.add_mul, Int.natCast_mul]

def Addr.at (p : Addr) (l : Tm × Nat) (s : Nat) : Option Addr :=
  if l.1 = .int 0 then some (p.on (l.2 * s))
  else if p.idx.isNone then some { p with idx := some l.1, step := s, off := p.off + l.2 * s }
  else none

theorem Addr.at_word {p r : Addr} {l : Tm × Nat} {s : Nat} (h : p.at l s = some r) {i : Int}
    (hi : i % 18446744073709551616 = ((l.1.eval F T φ).toInt + l.2) % 18446744073709551616) :
    r.word F T φ = p.word F T φ + BitVec.ofInt 64 (i * s) := by
  rw [elem_split hi]
  unfold Addr.at at h
  split at h
  · rename_i e
    cases h
    rw [Addr.on_word, e]
    simp [Tm.eval, int_int]
  · split at h
    · rename_i e
      cases h
      simp only [Option.isNone_iff_eq_none] at e
      simp only [Addr.word, Addr.turn, e, BitVec.ofNat_add]
      ac_rfl
    · cases h

def flat (T : Tables) (tab : Tab) : Nat → Tm → Addr
  | 0, t => { base := t }
  | n + 1, t => match t with
    | .name k => match tab.nodes[k]? with
      | some (.off b c) => (flat T tab n b).on c
      | some (.elem _ _ _) => { base := .name k }
      | some u => match u.strip T.types with | .name j => flat T tab n (.name j) | _ => { base := .name k }
      | none => { base := .name k }
    | t => { base := t }

def seat (a b : Addr) (l : Tm × Nat) (s : Nat) : Option Addr := (a.at l s).orElse fun _ => b.at l s

def spot (T : Tables) (tab : Tab) : Nat → Tm → Addr
  | 0, t => { base := t }
  | n + 1, t => match t with
    | .name k => match tab.nodes[k]? with
      | some (.off b c) => (spot T tab n b).on c
      | some (.elem b i s) => (seat (spot T tab n b) (flat T tab n b) (lin T tab n i) s).getD { base := .name k }
      | some u => match u.strip T.types with | .name j => spot T tab n (.name j) | _ => { base := .name k }
      | none => { base := .name k }
    | t => { base := t }

theorem Addr.self_word (t : Tm) : ({ base := t } : Addr).word F T φ = (t.eval F T φ).word := by
  simp [Addr.word, Addr.turn]

theorem flat_spec (h : Fit F T tab φ) : ∀ (n : Nat) (t : Tm), (flat T tab n t).word F T φ = (t.eval F T φ).word
  | 0, t => Addr.self_word t
  | n + 1, t => by
    unfold flat
    split
    · rename_i k
      split
      · rename_i b c hn
        rw [Addr.on_word, flat_spec h n b]
        have := h.node k _ hn
        simp only [Tm.eval] at this ⊢
        rw [← this]; rfl
      · exact Addr.self_word _
      · rename_i u _ _ hn
        split
        · rename_i j hj
          rw [flat_spec h n (.name j), ← hj, strip_word]
          exact congrArg Val.word (h.node k _ hn)
        · exact Addr.self_word _
      · exact Addr.self_word _
    · exact Addr.self_word _

theorem seat_word {a b r : Addr} {l : Tm × Nat} {s : Nat} (h : seat a b l s = some r) (e : a.word F T φ = b.word F T φ) {i : Int}
    (hi : i % 18446744073709551616 = ((l.1.eval F T φ).toInt + l.2) % 18446744073709551616) :
    r.word F T φ = a.word F T φ + BitVec.ofInt 64 (i * s) := by
  unfold seat at h
  cases ha : a.at l s with
  | some q => rw [ha] at h; cases h; exact Addr.at_word ha hi
  | none => rw [ha] at h; rw [e]; exact Addr.at_word h hi

theorem spot_spec (h : Fit F T tab φ) : ∀ (n : Nat) (t : Tm), (spot T tab n t).word F T φ = (t.eval F T φ).word
  | 0, t => Addr.self_word t
  | n + 1, t => by
    unfold spot
    split
    · rename_i k
      split
      · rename_i b c hn
        rw [Addr.on_word, spot_spec h n b]
        have := h.node k _ hn
        simp only [Tm.eval] at this ⊢
        rw [← this]; rfl
      · rename_i b i s hn
        cases ha : seat (spot T tab n b) (flat T tab n b) (lin T tab n i) s with
        | none => exact Addr.self_word _
        | some r =>
          rw [Option.getD_some, seat_word ha ((spot_spec h n b).trans (flat_spec h n b).symm) (lin_spec h n i).word, spot_spec h n b]
          have := h.node k _ hn
          simp only [Tm.eval] at this ⊢
          rw [← this]; rfl
      · rename_i u _ _ hn
        split
        · rename_i j hj
          rw [spot_spec h n (.name j), ← hj, strip_word]
          exact congrArg Val.word (h.node k _ hn)
        · exact Addr.self_word _
      · exact Addr.self_word _
    · exact Addr.self_word _

def known (T : Tables) (tab : Tab) (idx : Tm) (a : Inst) (as : List Tm) : Option (Option Tm) :=
  match a.op, as with
  | .checkBounds, [i, n] =>
    let l := lin T tab 4 i
    if l.1 == idx && below T tab l.1 l.2 n then some none else none
  | .total .lt, [i, n] =>
    let l := lin T tab 4 i
    if asks T.types .lt a.ty a.tys && l.1 == idx && below T tab l.1 l.2 n then some (some (.bool true)) else none
  | .total .addWrap, [i, .int (.ofNat c)] =>
    let l := lin T tab 4 i
    let s := slim T.types (.total .addWrap) a.ty a.tys
    if T.types.plain (.total .addWrap) a.ty a.tys && wide T.types a.ty && l.2 != 0 && l.1 != .int 0 && l.1.upto tab.size then
      some (some (.app (.total .addWrap) s.1 s.2 [l.1, .int (.ofNat (l.2 + c))])) else none
  | _, _ => none

theorem known_spec (h : Fit F T tab φ) {idx : Tm} {a : Inst} {as : List Tm} {r : Option Tm} (h0 : 0 ≤ (idx.eval F T φ).toInt)
    (hk : known T tab idx a as = some r) :
    got F T a.op a.ty a.tys (Tm.evals F T φ as) = .val (r.map (Tm.eval F T φ)) ∧ ∀ u, r = some u → u.upto tab.size = true := by
  unfold known at hk
  split at hk
  · rename_i i n ho
    dsimp only at hk
    split at hk
    · rename_i hc
      cases hk
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      have l := lin_spec h 4 i
      have b := below_spec h hc.2 (by rw [hc.1]; exact h0)
      have l2 := l.le (by rw [hc.1]; exact h0)
      refine ⟨?_, fun u e => by cases e⟩
      rw [ho]
      have e : act F T ⟨∅, [], 0⟩ (fun _ => 0) .checkBounds a.ty a.tys (Tm.evals F T φ [i, n]) =
          if (i.eval F T φ).toInt < (n.eval F T φ).toInt then Act.val none ⟨∅, [], 0⟩ else .trap .bounds := rfl
      unfold got
      rw [e, ite_eq_left (by omega)]; rfl
    · cases hk
  · rename_i i n ho
    dsimp only at hk
    split at hk
    · rename_i hc
      cases hk
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      have l := lin_spec h 4 i
      have b := below_spec h h3 (by rw [h2]; exact h0)
      have l2 := l.le (by rw [h2]; exact h0)
      refine ⟨?_, fun u e => by cases e; rfl⟩
      have e := asks_eval (F := F) (vs := Tm.evals F T φ [i, n]) h1
      rw [ho, e.1]
      simp only [Total.run, e.2, Key.val, Total.int, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, Option.map_some, Tm.eval]
      rw [ite_eq_left (by omega)]; rfl
    · cases hk
  · rename_i i c ho
    dsimp only at hk
    split at hk
    · rename_i hc
      cases hk
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨⟨⟨h1, h2⟩, _⟩, _⟩, h3⟩ := hc
      have l := (lin_spec h 4 i).word
      refine ⟨?_, fun u e => by cases e; simp only [Tm.upto, Tm.uptos, h3]; rfl⟩
      rw [ho, add_eval h1 h2]
      simp only [Option.map_some, Tm.eval, got_slim, add_eval h1 h2, Got.out, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, int_int,
        Int.ofNat_eq_natCast]
      congr 3
      push_cast
      omega
    · cases hk
  · cases hk

end

end Ir.Loops

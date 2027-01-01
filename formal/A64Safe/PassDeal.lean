import A64Run.Know
import A64Run.Own
import A64Safe.NeedRec

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Pass

open A64 A64Run A64Safe A64Safe.Need

structure Keys where
  n : Nat
  cells : List (Nat × Nat × Width)
  parts : List Part

def widOf : MemWidth → Option Width
  | .w => some .w
  | .x => some .x
  | _ => none

def ixOf (e : Nat × Nat × Width) : List (Nat × Nat × Width) → Nat → Option Nat
  | [], _ => none
  | c :: t, j => if c = e then some j else ixOf e t (j + 1)

def Keys.cellIx (K : Keys) (p off : Nat) (mw : MemWidth) : Option Nat :=
  match (nthP K.parts p).base, widOf mw with
  | .arg a, some w => if p < K.parts.length ∧ a < K.n then ixOf (a, off, w) K.cells K.n else none
  | _, _ => none

def Keys.baseIx (K : Keys) : Base → Option Nat
  | .arg i => if i < K.n then some i else none
  | .at p off => K.cellIx p off .x
  | .glob _ => none

def Keys.size (K : Keys) : Tm → Option Size
  | .lit n => some (.lit n)
  | .arg i => if i < K.n then some (.arg i) else none
  | .sarg i => if i < K.n then some (.sarg i) else none
  | .cell p off mw => (K.cellIx p off mw).map .arg
  | .first p => if p < K.parts.length ∧ (nthP K.parts p).zero = some .b then (K.baseIx (nthP K.parts p).base).map fun k => .sub (.str k) (.lit 1) else none
  | .add a b => (K.size a).bind fun x => (K.size b).map fun y => .add x y
  | .mul a b => (K.size a).bind fun x => (K.size b).map fun y => .mul x y
  | .sub a b => (K.size a).bind fun x => (K.size b).map fun y => .sub x y
  | .min a b => (K.size a).bind fun x => (K.size b).map fun y => .min x y
  | .max a b => (K.size a).bind fun x => (K.size b).map fun y => .add x (.sub y x)
  | .gap _ _ | .div _ _ | .up _ _ | .ite _ _ _ _ _ => none

def plain : Size → Bool
  | .str _ | .ret => false
  | .add a b | .mul a b | .sub a b | .min a b => plain a && plain b
  | _ => true

def Keys.test (K : Keys) (o : Rel1) (x y : Tm) : Option Test :=
  (K.size x).bind fun a => (K.size y).bind fun b => if plain a && plain b then
    some (match o with | .eq => .eq a b | .le => .not (.lt b a)) else none

def Keys.cond (K : Keys) : Cd → Option Test
  | .tt => some .tt
  | .rel o x y => K.test o x y
  | .not d => (K.cond d).map .not
  | .and a b => (K.cond a).bind fun x => (K.cond b).map fun y => .and x y
  | .or a b => (K.cond a).bind fun x => (K.cond b).map fun y => .or x y
  | _ => none

def conj : Test → Test → Test
  | .tt, t => t
  | s, t => .and s t

def nullTest (k : Nat) (o : Rel1) (x y : Tm) : Bool := decide (o = .eq) && decide (x = .arg k) && decide (y = .lit 0)

def Keys.legs (K : Keys) (k : Nat) (o : Size) (w : Bool) : Test → Bool → Tm → Option (List Span)
  | _, _, .lit 0 => some []
  | g, nl, .ite r x y a b =>
    if nullTest k r x y && decide (k < K.n) && decide (a = .lit 0) then K.legs k o w g true b
    else (K.test r x y).bind fun u => (K.legs k o w (conj g u) nl a).bind fun l => (K.legs k o w (conj g (.not u)) nl b).map (l ++ ·)
  | g, nl, t => (K.size t).map fun s => [{ at_ := k, off := o, size := s, wr := w, fill := if w then some (.lit 0) else none, null := nl, when_ := g }]

def Keys.part (K : Keys) (p : Part) : Option (List Span) :=
  match p.base with
  | .glob _ => match p.rd, p.wr, p.off, p.back, p.zero with
    | .lit _, .lit _, .lit _, .lit 0, none => some []
    | _, _, _, _, _ => none
  | b => if p.back = .lit 0 ∧ (p.zero = none ∨ (p.zero = some .b ∧ p.off = .lit 0)) then
      (K.baseIx b).bind fun k => (K.size p.off).bind fun o => (K.legs k o false .tt false p.rd).bind fun l => (K.legs k o true .tt false p.wr).map fun l' =>
        l ++ l' ++ (if p.zero = some .b then [{ at_ := k, size := .str k, zero := true }] else [])
    else none

def Keys.spans (K : Keys) : List Part → Option (List Span)
  | [] => some []
  | p :: t => (K.part p).bind fun l => (K.spans t).map (l ++ ·)

def never (t : Test) : Span := { at_ := 0, size := .lit (2 ^ 64), when_ := t }

def Keys.edge (K : Keys) (hi : Tm) : Option Size := (K.size hi).map fun s => .add s (.lit 1)

def Keys.span (K : Keys) : Tm → Tm → Option Size
  | .sub (.lit s) h, .sub h' (.lit s') => if h = h' ∧ s = s' ∧ 0 < s then (K.size h).map fun z => .sub z (.lit (s - 1)) else K.edge (.sub h' (.lit s'))
  | _, hi => K.edge hi

def Keys.back (K : Keys) (rw : Width) : Ret → Back
  | .num lo hi => match K.size hi with
    | some s =>
      if lo = hi then .is rw s
      else if lo = .lit 0 then .upTo rw s
      else match K.size lo with
        | some a => .between rw a s
        | none => .upTo rw s
    | none => .any
  | .into p lo hi null => match rw, K.baseIx (nthP K.parts p).base, K.span lo hi with
    | .x, some k, some s => if p < K.parts.length then (if null = true then .inside k s else .into k s) else .any
    | _, _, _ => .any
  | _ => .any

def tmCells (l : List Part) : Tm → List (Nat × Nat × Width)
  | .cell p off mw => match (nthP l p).base, widOf mw with
    | .arg a, some w => [(a, off, w)]
    | _, _ => []
  | .add a b | .mul a b | .sub a b | .min a b | .max a b => tmCells l a ++ tmCells l b
  | .div a _ | .up a _ => tmCells l a
  | .ite _ x y a b => tmCells l x ++ tmCells l y ++ tmCells l a ++ tmCells l b
  | _ => []

def cdCells (l : List Part) : Cd → List (Nat × Nat × Width)
  | .rel _ x y => tmCells l x ++ tmCells l y
  | .not d => cdCells l d
  | .and a b | .or a b => cdCells l a ++ cdCells l b
  | _ => []

def partCells (l : List Part) (p : Part) : List (Nat × Nat × Width) :=
  (match p.base with | .at q off => tmCells l (.cell q off .x) | _ => []) ++ tmCells l p.rd ++ tmCells l p.wr ++ tmCells l p.off

def retCells (l : List Part) : Ret → List (Nat × Nat × Width)
  | .num _ hi | .into _ _ hi _ => tmCells l hi
  | _ => []

def Contract.cells (c : Contract) : List (Nat × Nat × Width) :=
  ((c.parts.flatMap (partCells c.parts)) ++ cdCells c.parts c.cond ++ retCells c.parts c.ret).eraseDups

def cellHeld (l : List Span) (e : Nat × Nat × Width) : Bool :=
  l.any fun q => decide (q.at_ = e.1) && decide (q.off = .lit 0) && decide (q.when_ = .tt) && !q.null && !q.till && match q.size with
    | .lit s => Nat.ble (e.2.1 + e.2.2.bits / 8) s
    | _ => false

def quiet (p : Part) : Bool :=
  match p.base with
  | .glob _ => decide (p.wr = .lit 0)
  | _ => true

def dealOf (c : Contract) (rw : Width) : Option Deal :=
  let K : Keys := ⟨c.args.length, Contract.cells c, c.parts⟩
  if c.apart.isEmpty && decide (c.args.length ≤ 8) then
    (K.spans c.parts).bind fun l => (K.cond c.cond).bind fun t =>
      if K.cells.all (cellHeld l) then
        some { name := c.name, args := c.args, spans := if c.cond = .tt then l else l ++ [never (.not t)], back := K.back rw c.ret, tidy := c.parts.all quiet, cells := K.cells }
      else none
  else none

def gots (as : List Val) : List Got := as.map .val

theorem argAt_gots (as : List Val) (i : Nat) : (argAt (gots as) i).num = natV (nthV as i) ∧ (argAt (gots as) i).pos = posV (nthV as i) := by
  induction as generalizing i with
  | nil => exact ⟨rfl, rfl⟩
  | cons v t ih =>
    cases i with
    | zero =>
      refine ⟨by cases v <;> rfl, ?_⟩
      cases v with
      | w v =>
        show v.toInt.toNat = if v.toNat < 2 ^ 31 then v.toNat else 0
        rw [BitVec.toInt_eq_toNat_cond]
        have := v.isLt
        split <;> split <;> omega
      | x v =>
        show v.toInt.toNat = if v.toNat < 2 ^ 63 then v.toNat else 0
        rw [BitVec.toInt_eq_toNat_cond]
        have := v.isLt
        split <;> split <;> omega
    | succ i => exact ih i

theorem allIn_get {M : Mem} : ∀ (k : Nat) (a : BitVec 64), allIn M k a = true → ∀ i, i < k → (M (a + BitVec.ofNat 64 i)).isSome = true := by
  intro k
  induction k with
  | zero => exact fun a _ i hi => by omega
  | succ k ih =>
    intro a h i hi
    unfold allIn at h
    rw [Bool.and_eq_true] at h
    cases i with
    | zero => rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact h.1
    | succ i =>
      have := ih _ h.2 i (by omega)
      rwa [show a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) by
        rw [show (1#64) = BitVec.ofNat 64 1 from rfl, add_off, Nat.add_comm]] at this

theorem allIn_on {M : Mem} {k : Nat} {a x : BitVec 64} (h : allIn M k a = true) (hx : (x - a).toNat < k) : (M x).isSome = true := by
  have := allIn_get k a h _ hx
  rwa [show a + BitVec.ofNat 64 (x - a).toNat = x by bv_omega] at this

theorem argAt_word (as : List Val) (i : Nat) {a : BitVec 64} (h : argAt (gots as) i = .val (.x a)) : nthV as i = .x a := by
  induction as generalizing i with
  | nil => cases h
  | cons v t ih =>
    cases i with
    | zero => exact (Got.val.inj h)
    | succ i => exact ih i h

theorem argAt_val (as : List Val) (i : Nat) : ∃ v, argAt (gots as) i = .val v := by
  induction as generalizing i with
  | nil => exact ⟨_, rfl⟩
  | cons v t ih =>
    cases i with
    | zero => exact ⟨_, rfl⟩
    | succ i => exact ih i

theorem lentOk_at {m : Mem} {as : List Val} {q : Span} (h : q.lentOk m noMem (gots as) = true) (ha : q.asks m noMem (gots as) = true) :
    ∃ a, argAt (gots as) q.at_ = .val (.x a) ∧ allIn m (q.len m noMem (gots as)) (a + q.from_ m noMem (gots as)) = true := by
  unfold Span.lentOk at h
  rw [ha] at h
  simp only [Bool.not_true, Bool.false_or] at h
  obtain ⟨v, hv⟩ := argAt_val as q.at_
  rw [hv] at h ⊢
  cases v with
  | w v => cases h
  | x a =>
    rw [Bool.and_eq_true] at h
    exact ⟨a, rfl, h.2⟩

section

variable {K : Keys} {vs : List Val} {x : Ctx} {m : Mem}

structure Fit (K : Keys) (vs : List Val) (x : Ctx) (m : Mem) : Prop where
  arg : ∀ i, i < K.n → nthV vs i = nthV x.as i
  cell : ∀ p off mw j, K.cellIx p off mw = some j → natV (nthV vs j) = cellN x.M mw (at_ (nthB x.ps p) off)
  first : ∀ p k n, p < K.parts.length → (nthP K.parts p).zero = some .b → K.baseIx (nthP K.parts p).base = some k →
    (argAt (gots vs) k).str m noMem = some n → nthN x.zs p + 1 = n

theorem size_ok (F : Fit K vs x m) (r : BitVec 64) (t : Tm) : ∀ {s : Size}, K.size t = some s → s.ok m noMem (gots vs) = true →
    s.ev m noMem (gots vs) r = t.val x := by
  have two {f : Nat → Nat → Nat} {g : Size → Size → Size} {h : Tm} {a b : Tm} {s : Size}
      (hg : ∀ p q, (g p q).ev m noMem (gots vs) r = f (p.ev m noMem (gots vs) r) (q.ev m noMem (gots vs) r))
      (ho : ∀ p q, (g p q).ok m noMem (gots vs) = true → p.ok m noMem (gots vs) = true ∧ q.ok m noMem (gots vs) = true)
      (hh : h.val x = f (a.val x) (b.val x))
      (iha : ∀ {s : Size}, K.size a = some s → s.ok m noMem (gots vs) = true → s.ev m noMem (gots vs) r = a.val x)
      (ihb : ∀ {s : Size}, K.size b = some s → s.ok m noMem (gots vs) = true → s.ev m noMem (gots vs) r = b.val x)
      (h1 : ((K.size a).bind fun p => (K.size b).map fun q => g p q) = some s) (h2 : s.ok m noMem (gots vs) = true) :
      s.ev m noMem (gots vs) r = h.val x := by
    obtain ⟨p, h3, h4⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨q, h5, rfl⟩ := Option.map_eq_some_iff.1 h4
    obtain ⟨h6, h7⟩ := ho p q h2
    rw [hg, iha h3 h6, ihb h5 h7, hh]
  have pr {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by rwa [Bool.and_eq_true] at h
  induction t with
  | lit n => intro s h _; cases h; rfl
  | arg i =>
    intro s h _
    simp only [Keys.size] at h
    split at h
    · cases h
      show (argAt (gots vs) i).num = natV (nthV x.as i)
      rw [(argAt_gots vs i).1, F.arg i (by assumption)]
    · cases h
  | sarg i =>
    intro s h _
    simp only [Keys.size] at h
    split at h
    · cases h
      show (argAt (gots vs) i).pos = posV (nthV x.as i)
      rw [(argAt_gots vs i).2, F.arg i (by assumption)]
    · cases h
  | cell p off mw =>
    intro s h _
    obtain ⟨j, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    show (argAt (gots vs) j).num = _
    rw [(argAt_gots vs j).1]
    exact F.cell p off mw j h1
  | first p =>
    intro s h hs
    simp only [Keys.size] at h
    split at h
    · rename_i hp
      obtain ⟨k, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      have h2 : ((argAt (gots vs) k).str m noMem).isSome = true := (pr hs).1
      obtain ⟨n, h3⟩ := Option.isSome_iff_exists.1 h2
      have h4 := F.first p k n hp.1 hp.2 h1 h3
      show ((argAt (gots vs) k).str m noMem).getD 0 - 1 = nthN x.zs p
      rw [h3]
      show n - 1 = _
      omega
    · cases h
  | add a b iha ihb => exact fun h hs => two (f := (· + ·)) (g := .add) (fun _ _ => rfl) (fun _ _ h => pr h) rfl iha ihb h hs
  | mul a b iha ihb => exact fun h hs => two (f := (· * ·)) (g := .mul) (fun _ _ => rfl) (fun _ _ h => pr h) rfl iha ihb h hs
  | sub a b iha ihb => exact fun h hs => two (f := (· - ·)) (g := .sub) (fun _ _ => rfl) (fun _ _ h => pr h) rfl iha ihb h hs
  | min a b iha ihb => exact fun h hs => two (f := Nat.min) (g := .min) (fun _ _ => rfl) (fun _ _ h => pr h) rfl iha ihb h hs
  | max a b iha ihb =>
    intro s h hs
    refine two (f := fun p q => p + (q - p)) (g := fun p q => .add p (.sub q p)) (h := .max a b) (fun _ _ => rfl) (fun _ _ h => ⟨(pr h).1, (pr (pr h).2).1⟩) ?_ iha ihb h hs
    show max (a.val x) (b.val x) = a.val x + (b.val x - a.val x)
    omega
  | gap i j => intro s h; cases h
  | div a k => intro s h; cases h
  | up a k => intro s h; cases h
  | ite o p q a b => intro s h; cases h

theorem plain_ok (s : Size) : plain s = true → s.ok m noMem (gots vs) = true := by
  have val (i : Nat) : (argAt (gots vs) i).isVal = true := by
    obtain ⟨v, hv⟩ := argAt_val vs i
    rw [hv]
    rfl
  induction s with
  | lit n => exact fun _ => rfl
  | arg i => exact fun _ => val i
  | sarg i => exact fun _ => val i
  | str i => intro h; cases h
  | ret => intro h; cases h
  | add a b iha ihb | mul a b iha ihb | sub a b iha ihb | min a b iha ihb =>
    intro h
    simp only [plain, Bool.and_eq_true] at h
    simp only [Size.ok, Bool.and_eq_true]
    exact ⟨iha h.1, ihb h.2⟩

theorem test_ok (F : Fit K vs x m) {o : Rel1} {a b : Tm} {t : Test} (h : K.test o a b = some t) :
    (t.ev m noMem (gots vs) = true ↔ o.P (a.val x) (b.val x)) := by
  unfold Keys.test at h
  obtain ⟨p, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨q, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
  split at h4
  · rename_i hp
    rw [Bool.and_eq_true] at hp
    have e1 := size_ok F 0 a h1 (plain_ok p hp.1)
    have e2 := size_ok F 0 b h3 (plain_ok q hp.2)
    cases o with
    | eq =>
      cases h4
      show (p.ev m noMem (gots vs) 0 == q.ev m noMem (gots vs) 0) = true ↔ a.val x = b.val x
      rw [e1, e2, beq_iff_eq]
    | le =>
      cases h4
      show (!Nat.blt (q.ev m noMem (gots vs) 0) (p.ev m noMem (gots vs) 0)) = true ↔ a.val x ≤ b.val x
      rw [e1, e2, Bool.not_eq_true']
      constructor
      · intro h
        rcases Nat.lt_or_ge (b.val x) (a.val x) with h5 | h5
        · rw [show Nat.blt (b.val x) (a.val x) = true from Nat.ble_eq_true_of_le h5] at h
          cases h
        · exact h5
      · intro h
        cases h5 : Nat.blt (b.val x) (a.val x) with
        | false => rfl
        | true =>
          have := Nat.le_of_ble_eq_true h5
          omega
  · cases h4

theorem cond_iff (F : Fit K vs x m) (d : Cd) : ∀ {t : Test}, K.cond d = some t → (t.ev m noMem (gots vs) = true ↔ d.P x) := by
  induction d with
  | tt => intro t h; cases h; exact ⟨fun _ => True.intro, fun _ => rfl⟩
  | rel o a b =>
    intro t h
    rw [test_ok F h]
    cases o <;> rfl
  | not d ih =>
    intro t h
    obtain ⟨u, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    have := ih h1
    show (!u.ev m noMem (gots vs)) = true ↔ ¬ d.P x
    rw [← this]
    cases u.ev m noMem (gots vs) <;> simp
  | and a b iha ihb =>
    intro t h
    obtain ⟨p, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    show (p.ev m noMem (gots vs) && q.ev m noMem (gots vs)) = true ↔ a.P x ∧ b.P x
    rw [← iha h1, ← ihb h3, Bool.and_eq_true]
  | or a b iha ihb =>
    intro t h
    obtain ⟨p, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨q, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    show (p.ev m noMem (gots vs) || q.ev m noMem (gots vs)) = true ↔ a.P x ∨ b.P x
    rw [← iha h1, ← ihb h3, Bool.or_eq_true]
  | _ => intro t h; cases h

theorem conj_ev {g u : Test} : (conj g u).ev m noMem (gots vs) = (g.ev m noMem (gots vs) && u.ev m noMem (gots vs)) := by
  cases g with
  | tt => exact (Bool.true_and _).symm
  | _ => rfl

theorem ite_yes {o : Rel1} {p q a b : Tm} (h : o.P (p.val x) (q.val x)) : (Tm.ite o p q a b).val x = a.val x := ite_eq_left h

theorem ite_no {o : Rel1} {p q a b : Tm} (h : ¬ o.P (p.val x) (q.val x)) : (Tm.ite o p q a b).val x = b.val x := ite_eq_right h

theorem lit_leg {k : Nat} {o : Size} {w : Bool} {g : Test} {nl : Bool} {t : Tm} {l : List Span} (F : Fit K vs x m)
    (h : (K.size t).map (fun s => [({ at_ := k, off := o, size := s, wr := w, fill := if w then some (.lit 0) else none, null := nl, when_ := g } : Span)]) = some l)
    (hs : ∀ q, q ∈ l → q.ok m noMem (gots vs) = true) (hg : g.ev m noMem (gots vs) = true) (hn : nl = true → (argAt (gots vs) k).isNull = false) :
    ∃ q, q ∈ l ∧ q.asks m noMem (gots vs) = true ∧ q.len m noMem (gots vs) = t.val x ∧ q.off = o ∧ q.at_ = k ∧ q.wr = w := by
  obtain ⟨s, h1, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨_, List.mem_singleton.2 rfl, ?_, ?_, rfl, rfl, rfl⟩
  · show (g.ev m noMem (gots vs) && !(nl && (argAt (gots vs) k).isNull)) = true
    rw [hg]
    cases nl with
    | false => rfl
    | true => rw [hn rfl]; rfl
  · have := hs _ (List.mem_singleton.2 rfl)
    simp only [Span.ok, Bool.and_eq_true] at this
    exact size_ok F 0 t h1 this.1.1.2

theorem legs_ok (F : Fit K vs x m) {k : Nat} {o : Size} {w : Bool} (t : Tm) : ∀ {g : Test} {nl : Bool} {l : List Span}, K.legs k o w g nl t = some l →
    (∀ q, q ∈ l → q.ok m noMem (gots vs) = true) → g.ev m noMem (gots vs) = true → (nl = true → (argAt (gots vs) k).isNull = false) →
    t.val x = 0 ∨ ∃ q, q ∈ l ∧ q.asks m noMem (gots vs) = true ∧ q.len m noMem (gots vs) = t.val x ∧ q.off = o ∧ q.at_ = k ∧ q.wr = w := by
  induction t with
  | ite r p q a b _ _ iha ihb =>
    intro g nl l h hs hg hn
    unfold Keys.legs at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, nullTest] at hc
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hk⟩, rfl⟩ := hc
      by_cases hz : natV (nthV x.as k) = 0
      · exact .inl (ite_yes (o := .eq) (p := .arg k) (q := .lit 0) hz)
      · rw [ite_no (o := .eq) (p := .arg k) (q := .lit 0) hz]
        refine ihb h hs hg fun _ => ?_
        have h1 := (argAt_gots vs k).1
        rw [F.arg k hk] at h1
        obtain ⟨v, hv⟩ := argAt_val vs k
        rw [hv] at h1 ⊢
        cases v with
        | w v => rfl
        | x v =>
          refine beq_eq_false_iff_ne.2 fun hh => hz ?_
          rw [← h1, hh]
          rfl
    · obtain ⟨u, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨la, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
      obtain ⟨lb, h5, rfl⟩ := Option.map_eq_some_iff.1 h4
      have h6 := test_ok F h1
      by_cases hr : r.P (p.val x) (q.val x)
      · rw [ite_yes hr]
        rcases iha h3 (fun q hq => hs q (List.mem_append_left _ hq)) (by rw [conj_ev, hg, h6.2 hr]; rfl) hn with h7 | ⟨q, h7, h8⟩
        · exact .inl h7
        · exact .inr ⟨q, List.mem_append_left _ h7, h8⟩
      · rw [ite_no hr]
        have h9 : (Test.not u).ev m noMem (gots vs) = true := by
          show (!u.ev m noMem (gots vs)) = true
          cases hu : u.ev m noMem (gots vs) with
          | false => rfl
          | true => exact absurd (h6.1 hu) hr
        rcases ihb h5 (fun q hq => hs q (List.mem_append_right _ hq)) (by rw [conj_ev, hg, h9]; rfl) hn with h7 | ⟨q, h7, h8⟩
        · exact .inl h7
        · exact .inr ⟨q, List.mem_append_right _ h7, h8⟩
  | lit n =>
    intro g nl l h hs hg hn
    unfold Keys.legs at h
    split at h
    · exact .inl (by simp_all [Tm.val])
    · first
        | exact .inr (lit_leg F h hs hg hn)
        | simp_all
    all_goals exact .inr (lit_leg F h hs hg hn)
  | _ =>
    intro g nl l h hs hg hn
    exact .inr (lit_leg F h hs hg hn)

end

def topB : BitVec 64 := 0xffffffffffffffff#64

def spanP (m : Mem) (vs : List Val) (q : Span) (y : BitVec 64) : Prop :=
  q.asks m noMem (gots vs) = true ∧ ∃ a, argAt (gots vs) q.at_ = .val (.x a) ∧ (y - (a + q.from_ m noMem (gots vs))).toNat < q.len m noMem (gots vs)

def dealP (m : Mem) (vs : List Val) (D : Deal) (G : BitVec 64 → Prop) (y : BitVec 64) : Prop := (∃ q, q ∈ D.spans ∧ spanP m vs q y) ∨ G y

def Keys.addr (K : Keys) (vs : List Val) (gs : List (BitVec 64)) (p : Part) : BitVec 64 :=
  match K.baseIx p.base with
  | some k => wordV (nthV vs k)
  | none => match p.base with
    | .glob g => nthB gs g
    | _ => 0#64

def Keys.stop (K : Keys) (vs : List Val) (m : Mem) (p : Part) : Nat :=
  match K.baseIx p.base with
  | some k => ((argAt (gots vs) k).str m noMem).getD 1 - 1
  | none => 0

def litN : Tm → Nat
  | .lit n => n
  | _ => 0

def globs (gs : List (BitVec 64)) : List Part → Bufs
  | [] => []
  | p :: t => match p.base with
    | .glob g => (nthB gs g + BitVec.ofNat 64 (litN p.off), Nat.max (litN p.rd) (litN p.wr)) :: globs gs t
    | _ => globs gs t

theorem nthB_map (f : Part → BitVec 64) (l : List Part) : ∀ p, p < l.length → nthB (l.map f) p = f (nthP l p) := by
  induction l with
  | nil => exact fun p h => absurd h (Nat.not_lt_zero _)
  | cons a t ih =>
    intro p h
    cases p with
    | zero => rfl
    | succ p => exact ih p (Nat.lt_of_succ_lt_succ h)

theorem nthN_map (f : Part → Nat) (l : List Part) : ∀ p, p < l.length → nthN (l.map f) p = f (nthP l p) := by
  induction l with
  | nil => exact fun p h => absurd h (Nat.not_lt_zero _)
  | cons a t ih =>
    intro p h
    cases p with
    | zero => rfl
    | succ p => exact ih p (Nat.lt_of_succ_lt_succ h)

theorem nthV_app (as cv : List Val) : ∀ i, i < as.length → nthV (as ++ cv) i = nthV as i := by
  induction as with
  | nil => exact fun p h => absurd h (Nat.not_lt_zero _)
  | cons a t ih =>
    intro i h
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

theorem ixOf_at {e : Nat × Nat × Width} (l : List (Nat × Nat × Width)) : ∀ {n j : Nat}, ixOf e l n = some j → n ≤ j ∧ l[j - n]? = some e := by
  induction l with
  | nil => intro n j h; cases h
  | cons a t ih =>
    intro n j h
    unfold ixOf at h
    split at h
    · cases h
      rename_i h1
      rw [Nat.sub_self, h1]
      exact ⟨Nat.le_refl _, rfl⟩
    · obtain ⟨h1, h2⟩ := ih h
      refine ⟨by omega, ?_⟩
      rw [show j - n = (j - (n + 1)) + 1 by omega]
      exact h2

theorem at_add (p : BitVec 64) (o : Nat) : at_ p o = p + BitVec.ofNat 64 o := by
  cases o with
  | zero => exact (BitVec.add_zero p).symm
  | succ n => rfl

theorem strIn_at {M : Mem} : ∀ (k : Nat) (a : BitVec 64) {n : Nat}, strIn M k a = some n → 1 ≤ n ∧ n ≤ k ∧ M (a + BitVec.ofNat 64 (n - 1)) = some 0#8 := by
  intro k
  induction k with
  | zero => intro a n h; cases h
  | succ k ih =>
    intro a n h
    unfold strIn at h
    split at h
    · cases h
    · rename_i b hb
      split at h
      · cases h
        rename_i h0
        subst h0
        exact ⟨Nat.le_refl _, Nat.succ_le_succ (Nat.zero_le _), by rw [show 1 - 1 = 0 from rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hb⟩
      · obtain ⟨n', h1, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨h2, h3, h4⟩ := ih _ h1
        refine ⟨by omega, by omega, ?_⟩
        rwa [show (1#64) = BitVec.ofNat 64 1 from rfl, add_off, show 1 + (n' - 1) = n' + 1 - 1 by omega] at h4

theorem ld32_cut {P : BitVec 64 → Prop} {m : Mem} {a : BitVec 64} (h : ∀ i, i < 4 → P (a + BitVec.ofNat 64 i)) : ld32 (cut P m) a = ld32 m a := by
  have h0 := cut_in (m := m) (h 0 (by decide))
  have h1 := cut_in (m := m) (h 1 (by decide))
  have h2 := cut_in (m := m) (h 2 (by decide))
  have h3 := cut_in (m := m) (h 3 (by decide))
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  show State.readU32 _ _ = State.readU32 _ _
  unfold State.readU32
  dsimp only
  rw [h0, show a + 1#64 = a + BitVec.ofNat 64 1 from rfl, h1, show a + 2#64 = a + BitVec.ofNat 64 2 from rfl, h2, show a + 3#64 = a + BitVec.ofNat 64 3 from rfl, h3]

theorem ld64_cut {P : BitVec 64 → Prop} {m : Mem} {a : BitVec 64} (h : ∀ i, i < 8 → P (a + BitVec.ofNat 64 i)) : ld64 (cut P m) a = ld64 m a := by
  have h0 := ld32_cut (m := m) (P := P) (a := a) fun i hi => h i (by omega)
  have h1 := ld32_cut (m := m) (P := P) (a := a + 4#64) fun i hi => by
    rw [show (4#64) = BitVec.ofNat 64 4 from rfl, add_off]
    exact h (4 + i) (by omega)
  unfold ld32 at h0 h1
  show State.readU64 _ _ = State.readU64 _ _
  unfold State.readU64
  rw [h0, h1]

theorem cellN_cut {P : BitVec 64 → Prop} {m : Mem} {mw : MemWidth} {w : Width} {a : BitVec 64} {v : Val} (hw : widOf mw = some w)
    (hl : ldCell m a w = some v) (h : ∀ i, i < w.bits / 8 → P (a + BitVec.ofNat 64 i)) : natV v = cellN (cut P m) mw a := by
  cases mw with
  | b => cases hw
  | h => cases hw
  | w =>
    cases hw
    obtain ⟨u, h1, rfl⟩ := Option.map_eq_some_iff.1 hl
    rw [← ld32_cut (P := P) h] at h1
    unfold cellN readMem
    show u.toNat = _
    unfold ld32 at h1
    dsimp only
    rw [h1]
    show u.toNat = (u.setWidth 64).toNat
    have := u.isLt
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  | x =>
    cases hw
    obtain ⟨u, h1, rfl⟩ := Option.map_eq_some_iff.1 hl
    rw [← ld64_cut (P := P) h] at h1
    unfold cellN readMem
    show u.toNat = _
    unfold ld64 at h1
    dsimp only
    rw [h1]
    rfl

theorem cell_of {M : Mem} {a u : BitVec 64} (h : ld64 M a = some u) (hm : ∀ i, i < 8 → (M (a + BitVec.ofNat 64 i)).isSome = true) : Cell M 8 a u := by
  obtain ⟨t, h1, h2⟩ := cell_exists (M := M) (B := [(a, 8)]) (fun b hb y hy => by
    cases List.mem_singleton.1 hb
    have := hm _ hy
    rwa [show a + BitVec.ofNat 64 (y - a).toNat = y by bv_omega] at this) .x (a := a) (.inl (by
      show (a - a).toNat + 8 ≤ 8
      rw [BitVec.sub_self]
      exact Nat.le_refl _))
  have h3 := raw_cell h1
  have h4 : readMem { State.empty with mem := M } .x a = some u := h
  rw [h4] at h3
  cases Option.some.inj h3
  have h5 : t.toNat % 2 ^ (8 * MemWidth.x.bytes) = t.toNat := Nat.mod_eq_of_lt h2
  rw [h5, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact h1

theorem room_of {a : BitVec 64} {n : Nat} (h : ∀ y : BitVec 64, (y - a).toNat < n → y ≠ topB) : a.toNat + n < 2 ^ 64 := by
  have ha := a.isLt
  rcases Nat.lt_or_ge (a.toNat + n) (2 ^ 64) with h1 | h1
  · exact h1
  · refine absurd rfl (h topB ?_)
    unfold topB
    bv_omega

theorem argAt_nth (l : List Val) : ∀ i, i < l.length → argAt (gots l) i = .val (nthV l i) := by
  induction l with
  | nil => exact fun p h => absurd h (Nat.not_lt_zero _)
  | cons a t ih =>
    intro i h
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

theorem start_eq {x : Ctx} {p : Part} (hb : p.back = .lit 0) (b : BitVec 64) : p.start x b = b + BitVec.ofNat 64 (p.off.val x) := by
  unfold Part.start
  rw [hb]
  split
  · rename_i h7 _
    rw [h7]
    exact (BitVec.add_zero _).symm
  · rfl
  all_goals simp_all

theorem globs_mem {gs : List (BitVec 64)} {p : Part} {g : Nat} (hb : p.base = .glob g) (l : List Part) : p ∈ l →
    (nthB gs g + BitVec.ofNat 64 (litN p.off), Nat.max (litN p.rd) (litN p.wr)) ∈ globs gs l := by
  induction l with
  | nil => intro h; cases h
  | cons a t ih =>
    intro h
    unfold globs
    rcases List.mem_cons.1 h with rfl | h
    · rw [hb]
      exact List.mem_cons_self
    · split
      · exact List.mem_cons_of_mem _ (ih h)
      · exact ih h

noncomputable def Keys.ctx (K : Keys) (as vs : List Val) (gs : List (BitVec 64)) (m : Mem) (P : BitVec 64 → Prop) : Ctx :=
  ⟨as, K.parts.map (K.addr vs gs), K.parts.map (K.stop vs m), gs, cut P m⟩

theorem span_mapped {m : Mem} {vs : List Val} {q : Span} {y : BitVec 64} (h : q.lentOk m noMem (gots vs) = true) (hy : spanP m vs q y) : (m y).isSome = true := by
  obtain ⟨ha, a, h1, h2⟩ := hy
  obtain ⟨a', h3, h4⟩ := lentOk_at h ha
  rw [h1] at h3
  cases h3
  exact allIn_on h4 h2

section

variable {K : Keys} {as vs : List Val} {gs : List (BitVec 64)} {m : Mem} {D : Deal} {G : BitVec 64 → Prop} {x : Ctx}

structure Handed (K : Keys) (as vs : List Val) (gs : List (BitVec 64)) (m : Mem) (D : Deal) (G : BitVec 64 → Prop) : Prop where
  len : as.length = K.n
  more : ∃ cv, vs = as ++ cv
  ok : ∀ q, q ∈ D.spans → q.ok m noMem (gots vs) = true ∧ q.lentOk m noMem (gots vs) = true
  cell : ∀ j e, K.cells[j]? = some e → cellAt m noMem (gots as) e = some (.val (nthV vs (K.n + j)))
  held : K.cells.all (cellHeld D.spans) = true
  glob : ∀ b, b ∈ globs gs K.parts → ∀ y : BitVec 64, (y - b.1).toNat < b.2 → G y ∧ (m y).isSome = true
  top : ¬ dealP m vs D G topB

theorem Handed.nth (H : Handed K as vs gs m D G) {i : Nat} (hi : i < K.n) : nthV vs i = nthV as i := by
  obtain ⟨cv, rfl⟩ := H.more
  exact nthV_app as cv i (by rw [H.len]; exact hi)

theorem Handed.at_ (H : Handed K as vs gs m D G) {i : Nat} (hi : i < K.n) : argAt (gots vs) i = .val (nthV as i) := by
  rw [← H.nth hi]
  obtain ⟨cv, rfl⟩ := H.more
  exact argAt_nth _ i (by rw [List.length_append, H.len]; omega)

theorem Handed.load (H : Handed K as vs gs m D G) {a off j : Nat} {w : Width} (ha : a < K.n) (hj : ixOf (a, off, w) K.cells K.n = some j) :
    ∃ v, nthV as a = .x v ∧ ldCell m (v + BitVec.ofNat 64 off) w = some (nthV vs j) ∧
      ∀ i, i < w.bits / 8 → dealP m vs D G (v + BitVec.ofNat 64 off + BitVec.ofNat 64 i) ∧ (m (v + BitVec.ofNat 64 off + BitVec.ofNat 64 i)).isSome = true := by
  obtain ⟨h1, h2⟩ := ixOf_at K.cells hj
  have h3 := H.cell _ _ h2
  rw [show K.n + (j - K.n) = j by omega] at h3
  unfold cellAt at h3
  dsimp only at h3
  rw [argAt_nth as a (by rw [H.len]; exact ha)] at h3
  cases hv : nthV as a with
  | w v => rw [hv] at h3; cases h3
  | x v =>
    rw [hv] at h3
    obtain ⟨u, h4, h5⟩ := Option.map_eq_some_iff.1 h3
    refine ⟨v, rfl, by rw [h4]; exact congrArg some (Got.val.inj h5), fun i hi => ?_⟩
    have h6 := List.all_eq_true.1 H.held _ (List.mem_of_getElem? h2)
    unfold cellHeld at h6
    obtain ⟨q, hq, h7⟩ := List.any_eq_true.1 h6
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h7
    obtain ⟨⟨⟨⟨⟨h8, h9⟩, h10⟩, h11⟩, h16⟩, h12⟩ := h7
    split at h12
    · rename_i s hs
      have h13 : off + w.bits / 8 ≤ s := Nat.le_of_ble_eq_true h12
      have h14 : q.asks m noMem (gots vs) = true := by
        unfold Span.asks
        rw [h10, h11]
        rfl
      suffices hs : spanP m vs q (v + BitVec.ofNat 64 off + BitVec.ofNat 64 i) from ⟨.inl ⟨q, hq, hs⟩, span_mapped (H.ok q hq).2 hs⟩
      refine ⟨h14, v, by rw [h8]; exact (H.at_ ha).trans (by rw [hv]), ?_⟩
      unfold Span.from_ Span.len
      rw [h9, hs, h16]
      show (v + BitVec.ofNat 64 off + BitVec.ofNat 64 i - (v + 0#64)).toNat < s
      have h15 : (v + BitVec.ofNat 64 off + BitVec.ofNat 64 i - (v + 0#64)) = BitVec.ofNat 64 (off + i) := by
        rw [add_off]
        bv_omega
      rw [h15, BitVec.toNat_ofNat]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
    · cases h12

theorem Handed.base_ix (_H : Handed K as vs gs m D G) {a off j p : Nat} {mw : MemWidth} (hp : (nthP K.parts p).base = .arg a)
    (h : K.cellIx p off mw = some j) : ∃ w, widOf mw = some w ∧ p < K.parts.length ∧ a < K.n ∧ ixOf (a, off, w) K.cells K.n = some j := by
  unfold Keys.cellIx at h
  rw [hp] at h
  split at h
  · rename_i a' w h1 h2
    cases h1
    split at h
    · rename_i h3
      exact ⟨w, h2, h3.1, h3.2, h⟩
    · cases h
  · cases h

theorem Handed.addr_arg (H : Handed K as vs gs m D G) {p : Part} {a : Nat} (hp : p.base = .arg a) (ha : a < K.n) : K.addr vs gs p = wordV (nthV as a) := by
  unfold Keys.addr
  rw [hp]
  have h1 : K.baseIx (.arg a) = some a := ite_eq_left ha
  rw [h1]
  exact congrArg wordV (H.nth ha)

theorem Handed.fit (H : Handed K as vs gs m D G) : Fit K vs (K.ctx as vs gs m (dealP m vs D G)) m := by
  refine ⟨fun i hi => H.nth hi, fun p off mw j h => ?_, fun p k n hp hz hb hn => ?_⟩
  · cases hb : (nthP K.parts p).base with
    | arg a =>
      obtain ⟨w, h1, h2, h3, h4⟩ := H.base_ix hb h
      obtain ⟨v, h5, h6, h7⟩ := H.load h3 h4
      have h8 : nthB (K.ctx as vs gs m (dealP m vs D G)).ps p = v := by
        show nthB (K.parts.map _) p = v
        rw [nthB_map _ _ _ h2, H.addr_arg hb h3, h5]
        rfl
      rw [h8, at_add]
      exact cellN_cut h1 h6 fun i hi => (h7 i hi).1
    | «at» q o => unfold Keys.cellIx at h; rw [hb] at h; cases h
    | glob g => unfold Keys.cellIx at h; rw [hb] at h; cases h
  · show nthN (K.parts.map _) p + 1 = n
    rw [nthN_map _ _ _ hp]
    unfold Keys.stop
    rw [hb]
    show ((argAt (gots vs) k).str m noMem).getD 1 - 1 + 1 = n
    rw [hn]
    have h1 : 1 ≤ n := by
      obtain ⟨v, hv⟩ := argAt_val vs k
      rw [hv] at hn
      cases v with
      | w v => cases hn
      | x v => exact (strIn_at _ _ hn).1
    show n - 1 + 1 = n
    omega

theorem leg_in (F : Fit K vs x m) (ho : ∀ q, q ∈ D.spans → q.ok m noMem (gots vs) = true ∧ q.lentOk m noMem (gots vs) = true) {k : Nat} {o : Size} {w : Bool}
    {t e : Tm} {l : List Span} (h : K.legs k o w .tt false t = some l) (hl : ∀ q, q ∈ l → q ∈ D.spans) (he : K.size e = some o) (y : BitVec 64)
    (hy : (y - (wordV (nthV vs k) + BitVec.ofNat 64 (e.val x))).toNat < t.val x) : ∃ q, q ∈ l ∧ spanP m vs q y ∧ q.wr = w := by
  rcases legs_ok F t h (fun q hq => (ho q (hl q hq)).1) rfl (fun h => by cases h) with h1 | ⟨q, h1, h2, h3, h4, h5, h6⟩
  · rw [h1] at hy
    exact absurd hy (Nat.not_lt_zero _)
  · obtain ⟨h7, h8⟩ := ho q (hl q h1)
    obtain ⟨a, h9, _⟩ := lentOk_at h8 h2
    have h10 := argAt_word vs q.at_ h9
    simp only [Span.ok, Bool.and_eq_true] at h7
    refine ⟨q, h1, ⟨h2, a, h9, ?_⟩, h6⟩
    unfold Span.from_
    rw [size_ok F 0 e (by rw [he, h4]) h7.1.1.1, h3]
    rw [← h5, h10] at hy
    exact hy

theorem Handed.part (H : Handed K as vs gs m D G) (hx : x = K.ctx as vs gs m (dealP m vs D G)) {p : Part} (hp : p ∈ K.parts) {l : List Span} (h : K.part p = some l)
    (hl : ∀ q, q ∈ l → q ∈ D.spans) :
    p.base.is x K.parts (K.addr vs gs p) ∧ p.room x (K.addr vs gs p) ∧ p.ends x (K.addr vs gs p) (K.stop vs m p) ∧ p.mapped x (K.addr vs gs p) := by
  have F : Fit K vs x m := hx ▸ H.fit
  have hM : x.M = cut (dealP m vs D G) m := by rw [hx]; rfl
  have close (hb : p.back = .lit 0) (hr : ∀ y : BitVec 64, (y - (K.addr vs gs p + BitVec.ofNat 64 (p.off.val x))).toNat < p.rd.val x → dealP m vs D G y ∧ (m y).isSome = true)
      (hw : ∀ y : BitVec 64, (y - (K.addr vs gs p + BitVec.ofNat 64 (p.off.val x))).toNat < p.wr.val x → dealP m vs D G y ∧ (m y).isSome = true) :
      p.room x (K.addr vs gs p) ∧ p.mapped x (K.addr vs gs p) := by
    unfold Part.room Part.mapped
    rw [start_eq hb]
    refine ⟨⟨room_of fun y hy e => H.top (e ▸ (hr y hy).1), room_of fun y hy e => H.top (e ▸ (hw y hy).1)⟩, fun b hb y hy => ?_, fun b hb y hy => ?_⟩
    · cases List.mem_singleton.1 hb
      rw [hM, cut_in (hr y hy).1]
      exact (hr y hy).2
    · cases List.mem_singleton.1 hb
      rw [hM, cut_in (hw y hy).1]
      exact (hw y hy).2
  have rest (hg : ∀ g, p.base ≠ .glob g) (hi : ∀ k, K.baseIx p.base = some k → p.base.is x K.parts (wordV (nthV vs k)))
      (h : (if p.back = .lit 0 ∧ (p.zero = none ∨ (p.zero = some .b ∧ p.off = .lit 0)) then
        (K.baseIx p.base).bind fun k => (K.size p.off).bind fun o => (K.legs k o false .tt false p.rd).bind fun l => (K.legs k o true .tt false p.wr).map fun l' =>
          l ++ l' ++ (if p.zero = some .b then [{ at_ := k, size := .str k, zero := true }] else []) else none) = some l) :
      p.base.is x K.parts (K.addr vs gs p) ∧ p.room x (K.addr vs gs p) ∧ p.ends x (K.addr vs gs p) (K.stop vs m p) ∧ p.mapped x (K.addr vs gs p) := by
    split at h
    · rename_i hz
      obtain ⟨k, h1, h2⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨o, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
      obtain ⟨la, h5, h6⟩ := Option.bind_eq_some_iff.1 h4
      obtain ⟨lb, h7, h8⟩ := Option.map_eq_some_iff.1 h6
      have ha : K.addr vs gs p = wordV (nthV vs k) := by unfold Keys.addr; rw [h1]
      have hla : ∀ q, q ∈ la → q ∈ D.spans := fun q hq => hl q (by rw [← h8]; exact List.mem_append_left _ (List.mem_append_left _ hq))
      have hlb : ∀ q, q ∈ lb → q ∈ D.spans := fun q hq => hl q (by rw [← h8]; exact List.mem_append_left _ (List.mem_append_right _ hq))
      have hr : ∀ y : BitVec 64, (y - (K.addr vs gs p + BitVec.ofNat 64 (p.off.val x))).toNat < p.rd.val x → dealP m vs D G y ∧ (m y).isSome = true := fun y hy => by
        rw [ha] at hy
        obtain ⟨q, h9, h10, _⟩ := leg_in F H.ok h5 hla h3 y hy
        exact ⟨.inl ⟨q, hla q h9, h10⟩, span_mapped (H.ok q (hla q h9)).2 h10⟩
      have hw : ∀ y : BitVec 64, (y - (K.addr vs gs p + BitVec.ofNat 64 (p.off.val x))).toNat < p.wr.val x → dealP m vs D G y ∧ (m y).isSome = true := fun y hy => by
        rw [ha] at hy
        obtain ⟨q, h9, h10, _⟩ := leg_in F H.ok h7 hlb h3 y hy
        exact ⟨.inl ⟨q, hlb q h9, h10⟩, span_mapped (H.ok q (hlb q h9)).2 h10⟩
      obtain ⟨h9, h10⟩ := close hz.1 hr hw
      refine ⟨ha ▸ hi k h1, h9, ?_, h10⟩
      rcases hz.2 with h11 | ⟨h11, h12⟩
      · unfold Part.ends
        rw [h11]
        exact True.intro
      · unfold Part.ends
        rw [h11]
        dsimp only
        intro h13 i hi0
        have hi1 : i = 0 := Nat.lt_one_iff.1 hi0
        subst hi1
        rw [h11, ite_eq_left rfl] at h8
        have h14 := (H.ok _ (hl { at_ := k, size := .str k, zero := true } (by rw [← h8]; exact List.mem_append_right _ (List.mem_singleton.2 rfl)))).1
        simp only [Span.ok, Bool.and_eq_true, Size.ok] at h14
        obtain ⟨n, h15⟩ := Option.isSome_iff_exists.1 h14.1.1.2
        have h16 : K.stop vs m p = n - 1 := by
          unfold Keys.stop
          rw [h1]
          dsimp only
          rw [h15]
          rfl
        rw [h16] at h13 ⊢
        obtain ⟨v, hv⟩ := argAt_val vs k
        rw [hv] at h15
        cases v with
        | w v => cases h15
        | x v =>
          have h17 := argAt_word vs k hv
          obtain ⟨h18, h19, h20⟩ := strIn_at _ _ h15
          rw [ha, h17] at hr ⊢
          have h21 : 1 * (n - 1) + 1 ≤ p.rd.val x := h13
          rw [show MemWidth.b.bytes * (n - 1) = n - 1 from Nat.one_mul _, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hM]
          show cut _ m (v + BitVec.ofNat 64 (n - 1)) = _
          rw [cut_in (hr _ (by
            rw [h12]
            show (v + BitVec.ofNat 64 (n - 1) - (v + 0#64)).toNat < _
            have h22 : (BitVec.ofNat 64 (n - 1)).toNat = n - 1 := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
            rw [show v + BitVec.ofNat 64 (n - 1) - (v + 0#64) = BitVec.ofNat 64 (n - 1) by bv_omega, h22]
            omega)).1, h20]
          rfl
    · cases h
  cases hb : p.base with
  | glob g =>
    unfold Keys.part at h
    rw [hb] at h
    dsimp only at h
    split at h
    · rename_i r w o h1 h2 h3 h4 h5
      have ha : K.addr vs gs p = nthB gs g := by unfold Keys.addr; rw [hb]; rfl
      have h6 := H.glob _ (globs_mem (gs := gs) hb K.parts hp)
      rw [h1, h2, h3] at h6
      have h7 : ∀ y : BitVec 64, (y - (K.addr vs gs p + BitVec.ofNat 64 (p.off.val x))).toNat < max r w → dealP m vs D G y ∧ (m y).isSome = true := fun y hy => by
        rw [ha, h3] at hy
        obtain ⟨h8, h9⟩ := h6 y hy
        exact ⟨.inr h8, h9⟩
      obtain ⟨h8, h9⟩ := close h4 (fun y hy => h7 y (Nat.lt_of_lt_of_le hy (by rw [h1]; exact Nat.le_max_left _ _)))
        (fun y hy => h7 y (Nat.lt_of_lt_of_le hy (by rw [h2]; exact Nat.le_max_right _ _)))
      refine ⟨?_, h8, ?_, h9⟩
      · rw [ha]
        show nthB gs g = nthB x.gs g
        rw [hx]
        rfl
      · unfold Part.ends
        rw [h5]
        exact True.intro
    · cases h
  | arg i =>
    have h' := h
    unfold Keys.part at h'
    rw [hb] at h'
    dsimp only at h'
    rw [← hb] at h' ⊢
    refine rest (fun g e => by rw [hb] at e; cases e) (fun k hk => ?_) h'
    rw [hb] at hk ⊢
    have h1 : (if i < K.n then some i else none) = some k := hk
    split at h1
    · cases h1
      show wordV (nthV vs i) = wordV (nthV x.as i)
      rw [hx]
      exact congrArg wordV (H.nth (by assumption))
    · cases h1
  | «at» q off =>
    have h' := h
    unfold Keys.part at h'
    rw [hb] at h'
    dsimp only at h'
    rw [← hb] at h' ⊢
    refine rest (fun g e => by rw [hb] at e; cases e) (fun k hk => ?_) h'
    rw [hb] at hk ⊢
    intro _
    have hk' : K.cellIx q off .x = some k := hk
    cases hq : (nthP K.parts q).base with
    | arg a =>
      obtain ⟨w, h1, h2, h3, h4⟩ := H.base_ix hq hk'
      cases h1
      obtain ⟨v, h5, h6, h7⟩ := H.load h3 h4
      have h8 : nthB x.ps q = v := by
        rw [hx]
        show nthB (K.parts.map _) q = v
        rw [nthB_map _ _ _ h2, H.addr_arg hq h3, h5]
        rfl
      rw [h8, at_add, hM]
      obtain ⟨u, h9, h10⟩ := Option.map_eq_some_iff.1 h6
      rw [← h10]
      rw [← ld64_cut (P := dealP m vs D G) fun i hi => (h7 i hi).1] at h9
      exact cell_of h9 fun i hi => by rw [cut_in (h7 i hi).1]; exact (h7 i hi).2
    | «at» q' o => unfold Keys.cellIx at hk'; rw [hq] at hk'; cases hk'
    | glob g => unfold Keys.cellIx at hk'; rw [hq] at hk'; cases hk'

theorem Handed.parts (H : Handed K as vs gs m D G) (t : List Part) : (∀ p, p ∈ t → p ∈ K.parts) → ∀ {l : List Span}, K.spans t = some l → (∀ q, q ∈ l → q ∈ D.spans) →
    partsHold (K.ctx as vs gs m (dealP m vs D G)) K.parts t (t.map (K.addr vs gs)) (t.map (K.stop vs m)) := by
  induction t with
  | nil => exact fun _ _ _ _ => True.intro
  | cons p t ih =>
    intro hp l h hl
    obtain ⟨la, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨lb, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    exact ⟨H.part rfl (hp p List.mem_cons_self) h1 fun q hq => hl q (List.mem_append_left _ hq),
      ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) h3 fun q hq => hl q (List.mem_append_right _ hq)⟩

theorem Handed.still (H : Handed K as vs gs m D G) (hx : x = K.ctx as vs gs m (dealP m vs D G)) {y : BitVec 64} (hy : ∀ q, q ∈ D.spans → q.wr = true → ¬ spanP m vs q y)
    (t : List Part) : (∀ p, p ∈ t → p ∈ K.parts) → t.all quiet = true ∨ (∀ b, b ∈ globs gs K.parts → b.2 ≤ (y - b.1).toNat) → ∀ {l : List Span}, K.spans t = some l →
    (∀ q, q ∈ l → q ∈ D.spans) → ∀ b, b ∈ writes x t (t.map (K.addr vs gs)) → b.2 ≤ (y - b.1).toNat := by
  have F : Fit K vs x m := hx ▸ H.fit
  induction t with
  | nil => intro _ _ _ _ _ b hb; cases hb
  | cons p t ih =>
    intro hp hg l h hl b hb
    obtain ⟨la, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨lb, h3, rfl⟩ := Option.map_eq_some_iff.1 h2
    rcases List.mem_cons.1 hb with rfl | hb
    · show p.wr.val x ≤ (y - p.start x (K.addr vs gs p)).toNat
      have rest (h : (if p.back = .lit 0 ∧ (p.zero = none ∨ (p.zero = some .b ∧ p.off = .lit 0)) then
          (K.baseIx p.base).bind fun k => (K.size p.off).bind fun o => (K.legs k o false .tt false p.rd).bind fun l => (K.legs k o true .tt false p.wr).map fun l' =>
            l ++ l' ++ (if p.zero = some .b then [{ at_ := k, size := .str k, zero := true }] else []) else none) = some la) :
          p.wr.val x ≤ (y - p.start x (K.addr vs gs p)).toNat := by
        split at h
        · rename_i hz
          obtain ⟨k, h1, h2⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨o, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
          obtain ⟨ma, h5, h6⟩ := Option.bind_eq_some_iff.1 h4
          obtain ⟨mb, h7, h8⟩ := Option.map_eq_some_iff.1 h6
          have ha : K.addr vs gs p = wordV (nthV vs k) := by unfold Keys.addr; rw [h1]
          have hlb : ∀ q, q ∈ mb → q ∈ D.spans := fun q hq =>
            hl q (List.mem_append_left _ (by rw [← h8]; exact List.mem_append_left _ (List.mem_append_right _ hq)))
          rcases Nat.lt_or_ge (y - p.start x (K.addr vs gs p)).toNat (p.wr.val x) with h9 | h9
          · rw [start_eq hz.1, ha] at h9
            obtain ⟨q, h10, h11, h12⟩ := leg_in F H.ok h7 hlb h3 y h9
            exact absurd h11 (hy q (hlb q h10) h12)
          · exact h9
        · cases h
      cases hb : p.base with
      | glob g =>
        unfold Keys.part at h1
        rw [hb] at h1
        dsimp only at h1
        split at h1
        · rename_i r w o e1 e2 e3 e4 e5
          rcases hg with hg | hg
          · rw [List.all_cons, Bool.and_eq_true] at hg
            have := hg.1
            unfold quiet at this
            rw [hb] at this
            dsimp only at this
            rw [decide_eq_true_eq] at this
            rw [this]
            exact Nat.zero_le _
          · have h6 := hg _ (globs_mem (gs := gs) hb K.parts (hp p List.mem_cons_self))
            have ha : K.addr vs gs p = nthB gs g := by unfold Keys.addr; rw [hb]; rfl
            rw [e1, e2, e3] at h6
            rw [start_eq e4, ha, e3, e2]
            exact Nat.le_trans (Nat.le_max_right _ _) h6
        · cases h1
      | arg i =>
        have h' := h1
        unfold Keys.part at h'
        rw [hb] at h'
        dsimp only at h'
        rw [← hb] at h'
        exact rest h'
      | «at» q off =>
        have h' := h1
        unfold Keys.part at h'
        rw [hb] at h'
        dsimp only at h'
        rw [← hb] at h'
        exact rest h'
    · refine ih (fun q hq => hp q (List.mem_cons_of_mem _ hq)) ?_ h3 (fun q hq => hl q (List.mem_append_right _ hq)) b hb
      rcases hg with hg | hg
      · rw [List.all_cons, Bool.and_eq_true] at hg
        exact .inl hg.2
      · exact .inr hg

theorem not_hit {y : BitVec 64} (h : (D.writes m noMem (gots vs) 0#64).any (lentHit y) = false) : ∀ q, q ∈ D.spans → q.wr = true → ¬ spanP m vs q y := by
  intro q hq hw hs
  obtain ⟨h1, a, h2, h3⟩ := hs
  have h4 := List.any_eq_false.1 h
  refine h4 (.val (.x (a + q.from_ m noMem (gots vs))), q.len m noMem (gots vs), match q.fill with | some f => f.ev m noMem (gots vs) (D.back.whole 0#64) | none => q.len m noMem (gots vs)) ?_ ?_
  · refine List.mem_filterMap.2 ⟨q, hq, ?_⟩
    unfold Span.write
    rw [hw, h1, h2]
    rfl
  · exact Nat.ble_eq_true_of_le h3

end

def keysOf (c : Contract) : Keys := ⟨c.args.length, Contract.cells c, c.parts⟩

structure Made (c : Contract) (rw : Width) (D : Deal) : Prop where
  few : c.args.length ≤ 8
  alone : c.apart = []
  spans : ∃ l, (keysOf c).spans c.parts = some l ∧ ∀ q, q ∈ l → q ∈ D.spans
  cond : ∃ t, (keysOf c).cond c.cond = some t ∧ (c.cond = .tt ∨ never (.not t) ∈ D.spans)
  held : (keysOf c).cells.all (cellHeld D.spans) = true
  args : D.args = c.args
  back : D.back = (keysOf c).back rw c.ret
  tidy : D.tidy = c.parts.all quiet
  cells : D.cells = (keysOf c).cells
  comes : D.gone = false

theorem Made.keeping {c : Contract} {rw : Width} {D : Deal} (h : Made c rw D) (l : List Nat) : Made c rw { D with keeps := l } :=
  ⟨h.few, h.alone, h.spans, h.cond, h.held, h.args, h.back, h.tidy, h.cells, h.comes⟩

theorem made_of {c : Contract} {rw : Width} {D : Deal} (h : dealOf c rw = some D) : Made c rw D := by
  unfold dealOf at h
  dsimp only at h
  split at h
  · rename_i h1
    rw [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨l, h2, h3⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨t, h4, h5⟩ := Option.bind_eq_some_iff.1 h3
    split at h5
    · rename_i h6
      cases h5
      have h7 : ∀ q, q ∈ l → q ∈ (if c.cond = .tt then l else l ++ [never (.not t)]) := fun q hq => by
        split
        · exact hq
        · exact List.mem_append_left _ hq
      refine ⟨h1.2, List.isEmpty_iff.1 h1.1, ⟨l, h2, h7⟩, ⟨t, h4, ?_⟩, ?_, rfl, rfl, rfl, rfl, rfl⟩
      · by_cases hc : c.cond = .tt
        · exact .inl hc
        · refine .inr ?_
          show _ ∈ (if c.cond = .tt then l else l ++ [never (.not t)])
          rw [ite_eq_right hc]
          exact List.mem_append_right _ (List.mem_singleton.2 rfl)
      · refine List.all_eq_true.2 fun e he => ?_
        have h8 := List.all_eq_true.1 h6 e he
        unfold cellHeld at h8 ⊢
        obtain ⟨q, h9, h10⟩ := List.any_eq_true.1 h8
        exact List.any_eq_true.2 ⟨q, h7 q h9, h10⟩
    · cases h5
  · cases h

section

variable {c : Contract} {rw : Width} {as vs : List Val} {gs : List (BitVec 64)} {m : Mem} {D : Deal} {G : BitVec 64 → Prop}

theorem Made.holds (hD : Made c rw D) (H : Handed (keysOf c) as vs gs m D G) : c.GivenAt ((keysOf c).ctx as vs gs m (dealP m vs D G)) := by
  obtain ⟨l, h1, h2⟩ := hD.spans
  obtain ⟨t, h3, h4⟩ := hD.cond
  refine ⟨H.parts _ (fun _ h => h) h1 h2, ?_, ?_⟩
  · rw [hD.alone]
    exact True.intro
  · rcases h4 with h4 | h4
    · rw [h4]
      exact True.intro
    · refine Classical.byContradiction fun hn => H.top ?_
      have h5 := cond_iff H.fit c.cond h3
      have h6 : (never (.not t)).asks m noMem (gots vs) = true := by
        show (!t.ev m noMem (gots vs) && !(false && _)) = true
        cases ht : t.ev m noMem (gots vs) with
        | false => rfl
        | true => exact absurd (h5.1 ht) hn
      obtain ⟨a, h7, _⟩ := lentOk_at (H.ok _ h4).2 h6
      exact .inl ⟨_, h4, h6, a, h7, BitVec.isLt _⟩

theorem Made.kept (hD : Made c rw D) (H : Handed (keysOf c) as vs gs m D G) {M' : Mem} {r : BitVec 64}
    (hg : c.Gives ((keysOf c).ctx as vs gs m (dealP m vs D G)) r M') {y : BitVec 64} (hy : (D.writes m noMem (gots vs) 0#64).any (lentHit y) = false)
    (ht : D.tidy = true ∨ ∀ b, b ∈ globs gs c.parts → b.2 ≤ (y - b.1).toNat) : M' y = cut (dealP m vs D G) m y := by
  obtain ⟨l, h1, h2⟩ := hD.spans
  refine hg.2 y (H.still rfl (not_hit hy) _ (fun _ h => h) ?_ h1 h2)
  rcases ht with ht | ht
  · exact .inl (by rw [← hD.tidy]; exact ht)
  · exact .inr ht

theorem edge_ok {K : Keys} {vs : List Val} {x : Ctx} {m : Mem} (F : Fit K vs x m) (r : BitVec 64) {hi : Tm} {s : Size} {d : Nat} (h : K.edge hi = some s)
    (ho : s.ok m noMem (gots vs) = true) (h1 : d ≤ hi.val x) : d < s.ev m noMem (gots vs) r := by
  unfold Keys.edge at h
  obtain ⟨z, h2, rfl⟩ := Option.map_eq_some_iff.1 h
  have h3 := size_ok F r hi h2 (by simp only [Size.ok, Bool.and_eq_true] at ho; exact ho.1)
  show d < z.ev m noMem (gots vs) r + 1
  rw [h3]
  exact Nat.lt_succ_of_le h1

theorem span_ok {K : Keys} {vs : List Val} {x : Ctx} {m : Mem} (F : Fit K vs x m) (r : BitVec 64) {lo hi : Tm} {s : Size} {d : Nat} (h : K.span lo hi = some s)
    (ho : s.ok m noMem (gots vs) = true) (h0 : lo.val x ≤ d) (h1 : d ≤ hi.val x) : d < s.ev m noMem (gots vs) r := by
  unfold Keys.span at h
  split at h
  · rename_i a t t' a'
    split at h
    · rename_i hh
      obtain ⟨rfl, rfl, hp⟩ := hh
      obtain ⟨z, h2, rfl⟩ := Option.map_eq_some_iff.1 h
      have h3 := size_ok F r t h2 (by simp only [Size.ok, Bool.and_eq_true] at ho; exact ho.1)
      show d < z.ev m noMem (gots vs) r - (a - 1)
      rw [h3]
      have h0 : a - t.val x ≤ d := h0
      have h1 : d ≤ t.val x - a := h1
      omega
    · exact edge_ok F r h ho h1
  · exact edge_ok F r h ho h1

theorem Made.said (hD : Made c rw D) (H : Handed (keysOf c) as vs gs m D G) {M' : Mem} {r : BitVec rw.bits} {R : BitVec 64}
    (hg : c.Gives ((keysOf c).ctx as vs gs m (dealP m vs D G)) (zx rw r) M') (hr : of64 rw R = r) (hb : D.back.ok m noMem (gots vs) = true) :
    D.back.said m noMem (gots vs) R = true := by
  have h1 := hg.1
  rw [hD.back] at hb ⊢
  obtain ⟨e, he⟩ : ∃ e, e = c.ret := ⟨_, rfl⟩
  rw [← he] at h1 hb ⊢
  cases e with
  | num lo hi =>
    unfold Keys.back at hb ⊢
    dsimp only at hb ⊢
    cases hs : (keysOf c).size hi with
    | none => rfl
    | some s =>
      simp only [hs] at hb ⊢
      have h3 : (zx rw r).toNat ≤ hi.val _ := h1.2
      have h5 : r.toNat = (zx rw r).toNat := by
        cases rw with
        | w =>
          have : (r.setWidth 64).toNat = r.toNat := by
            have := r.isLt
            rw [BitVec.toNat_setWidth]
            exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le this (by decide))
          exact this.symm
        | x => rfl
      by_cases hq : lo = hi
      · rw [ite_eq_left hq] at hb ⊢
        have h2 := size_ok H.fit 0 hi hs hb
        show ((of64 rw R).toNat == s.ev m noMem (gots vs) 0) = true
        rw [beq_iff_eq, h2, hr, h5]
        exact Nat.le_antisymm h3 (hq ▸ h1.1)
      · rw [ite_eq_right hq] at hb ⊢
        by_cases h0 : lo = .lit 0
        · rw [ite_eq_left h0] at hb ⊢
          have h2 := size_ok H.fit 0 hi hs hb
          refine Nat.ble_eq_true_of_le ?_
          show (of64 rw R).toNat ≤ s.ev m noMem (gots vs) 0
          rw [h2, hr, h5]
          exact h3
        · rw [ite_eq_right h0] at hb ⊢
          cases ha : (keysOf c).size lo with
          | none =>
            simp only [ha] at hb ⊢
            have h2 := size_ok H.fit 0 hi hs hb
            refine Nat.ble_eq_true_of_le ?_
            show (of64 rw R).toNat ≤ s.ev m noMem (gots vs) 0
            rw [h2, hr, h5]
            exact h3
          | some a =>
            simp only [ha] at hb ⊢
            have hb'' : (a.ok m noMem (gots vs) && s.ok m noMem (gots vs)) = true := hb
            rw [Bool.and_eq_true] at hb''
            have h2a := size_ok H.fit 0 lo ha hb''.1
            have h2s := size_ok H.fit 0 hi hs hb''.2
            show (Nat.ble (a.ev m noMem (gots vs) 0) (of64 rw R).toNat && Nat.ble (of64 rw R).toNat (s.ev m noMem (gots vs) 0)) = true
            rw [h2a, h2s, hr, h5, Bool.and_eq_true]
            exact ⟨Nat.ble_eq_true_of_le h1.1, Nat.ble_eq_true_of_le h3⟩
  | into p lo hi null =>
    unfold Keys.back at hb ⊢
    dsimp only at hb ⊢
    split at hb
    · rename_i k s h2 h3
      split at hb
      · rename_i hp
        rw [ite_eq_left hp]
        have hb : s.ok m noMem (gots vs) = true := by cases null <;> exact hb
        subst hr
        have near (v : BitVec 64) (hv : argAt (gots vs) k = .val (.x v))
            (h0 : lo.val ((keysOf c).ctx as vs gs m (dealP m vs D G)) ≤ (zx .x R - nthB ((keysOf c).ctx as vs gs m (dealP m vs D G)).ps p).toNat)
            (h1 : (zx .x R - nthB ((keysOf c).ctx as vs gs m (dealP m vs D G)).ps p).toNat ≤ hi.val ((keysOf c).ctx as vs gs m (dealP m vs D G))) :
            Nat.blt (R - v).toNat (s.ev m noMem (gots vs) 0) = true := by
          have h5 := argAt_word vs k hv
          have h6 : nthB ((keysOf c).ctx as vs gs m (dealP m vs D G)).ps p = v := by
            show nthB ((keysOf c).parts.map _) p = v
            rw [nthB_map _ _ _ hp]
            unfold Keys.addr
            rw [h2]
            exact congrArg wordV h5
          rw [h6] at h0 h1
          exact Nat.ble_eq_true_of_le (span_ok H.fit 0 h3 hb h0 h1)
        cases null with
        | true =>
          show (R == 0#64 || match argAt (gots vs) k with | .val (.x v) => Nat.blt (R - v).toNat (s.ev m noMem (gots vs) 0) | _ => true) = true
          rcases h1 with ⟨_, h1⟩ | ⟨h0, h1⟩
          · have h1 : R = 0#64 := h1
            rw [h1]
            rfl
          · obtain ⟨v, hv⟩ := argAt_val vs k
            rw [hv]
            cases v with
            | w v => exact Bool.or_true _
            | x v =>
              rw [Bool.or_eq_true]
              exact .inr (near v hv h0 h1)
        | false =>
          show (match argAt (gots vs) k with | .val (.x v) => Nat.blt (R - v).toNat (s.ev m noMem (gots vs) 0) | _ => true) = true
          rcases h1 with ⟨h1, _⟩ | ⟨h0, h1⟩
          · cases h1
          · obtain ⟨v, hv⟩ := argAt_val vs k
            rw [hv]
            cases v with
            | w v => rfl
            | x v => exact near v hv h0 h1
      · rename_i hp
        rw [ite_eq_right hp]
        rfl
    · rfl
  | _ => rfl

end

end A64Safe.Pass

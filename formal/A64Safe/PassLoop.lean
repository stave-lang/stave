import A64Safe.PassNest
import A64Safe.ExclPass

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Pass

open A64 A64Run A64Safe A64Safe.Need

def flatS : Size → Bool
  | .lit _ | .arg _ => true
  | .sub a b => flatS a && flatS b
  | _ => false

def under (w : Size) (b : Nat) : Test := .not (.not (.not (.lt w (.lit b))))

def aim (w : Size) (b : Nat) (D : Deal) : Deal := { D with spans := D.spans ++ [never (under w b)] }

abbrev Meas := Nat → Option Size

def turnM (W : Meas) (b : Nat) : Move → Move
  | .deal pc g D up as => .deal pc g (match W g with | some w => aim w b D | none => D) up as
  | m => m

def turnB (W : Meas) (b : Nat) (k : Blk) : Blk := ⟨k.moves.map (turnM W b), k.body⟩

def isVal : Given → Bool
  | .val _ _ => true
  | _ => false

def ringOk (W : Meas) : Move → Bool
  | .deal _ g D _ as => match W g with
    | some w => flatS w && D.apart.isEmpty && D.cells.isEmpty && as.all isVal
    | none => true
  | _ => true

def pows : Nat → Nat
  | 0 => 0
  | b + 1 => 2 ^ b

def tops (c : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => c - c / 2 ^ b + 1

theorem odd_or (a : BitVec 32) : (a <<< 1) ||| 1#32 = (a <<< 1) + 1#32 := by
  refine (BitVec.add_eq_or_of_and_eq_zero _ _ ?_).symm
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft, BitVec.getElem_one, BitVec.getElem_zero]
  by_cases h : i = 0 <;> simp [h]

theorem odd_ins (a : BitVec 32) : (1#32 &&& 0x80000001#32) ||| (a <<< 1) = (a <<< 1) + 1#32 := by
  rw [show (1#32 &&& 0x80000001#32) = 1#32 from by decide, BitVec.or_comm, odd_or]

theorem pows_next {a b v : Nat} (h : a < pows (b + 1)) (hv : v * 2 ≤ a ∧ 0 < a) : v < pows b := by
  cases b with
  | zero =>
    have h : a < 1 := h
    omega
  | succ b =>
    have h : a < 2 ^ b * 2 := h
    show v < 2 ^ b
    generalize 2 ^ b = p at h ⊢
    omega

theorem tops_next {a b c v : Nat} (h : c - a < tops c (b + 1)) (hv : v ≤ c - (2 * a + 1) ∧ a < c) : v < tops c b := by
  cases b with
  | zero =>
    have h : c - a < c - c / 2 ^ 0 + 1 := h
    rw [Nat.pow_zero, Nat.div_one] at h
    omega
  | succ b =>
    have h : c - a < c - c / 2 ^ (b + 1) + 1 := h
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul] at h
    show v < c - c / 2 ^ b + 1
    have h1 : c / 2 ^ b ≤ c := Nat.div_le_self _ _
    generalize c / 2 ^ b = d at h h1 ⊢
    omega

def LessP (W : Meas) (N : Nat → Prop) (g : Nat) (vs : List Got) : Prop :=
  match W g with
  | some w => N (w.ev noMem noMem vs 0)
  | none => True

def FallM (W : Meas) (N : Nat → Prop) (K : Nat → Env → Prop) (l : List Move) (n : Nat) (ρ : Env) : Prop :=
  match l with
  | [] => K n ρ
  | .bind w r :: t => ∀ v : BitVec w.bits, RhsP ρ w v (FallM W N K t (n + 1) (ρ.set n (Val.mk w v))) r
  | .load _ l _ :: t => ∀ v : BitVec l.wd.bits, FallM W N K t (n + 1) (ρ.set n (Val.mk l.wd v))
  | .store _ _ _ _ _ :: t => FallM W N K t n ρ
  | .ask _ _ :: t => ∀ v d : BitVec 64, FallM W N K t (n + 2) ((ρ.set n (.x v)).set (n + 1) (.x d))
  | .deal _ g _ _ as :: t => LessP W N g (as.map (Given.ev ρ)) ∧ ∀ v d : BitVec 64, FallM W N K t (n + 2) ((ρ.set n (.x v)).set (n + 1) (.x d))
  | .live _ _ :: t => FallM W N K t n ρ
  | .free :: t => ∀ v : BitVec 64, FallM W N K t (n + 1) (ρ.set n (.x v))
  | .fop w _ _ :: t => ∀ v : BitVec w.bits, FallM W N K t (n + 1) (ρ.set n (Val.mk w v))

def FallB (J : Nat → List Val → Prop) (p : Prog) (n : Nat) (ρ : Env) : Prop :=
  match p with
  | .ret _ => True
  | .bind w r k => ∀ v : BitVec w.bits, RhsP ρ w v (FallB J k (n + 1) (ρ.set n (Val.mk w v))) r
  | .ite c t f => (CndP ρ c → FallB J t n ρ) ∧ (¬ CndP ρ c → FallB J f n ρ)
  | .jump h as => J h (argVals ρ as)
  | .callT w _ _ k => ∀ v : BitVec w.bits, FallB J k (n + 1) (ρ.set n (Val.mk w v))
  | .callP w _ _ k => ∀ v : BitVec w.bits, FallB J k (n + 1) (ρ.set n (Val.mk w v))
  | .load w _ k => ∀ v : BitVec w.bits, FallB J k (n + 1) (ρ.set n (Val.mk w v))
  | .store _ _ _ _ k => FallB J k n ρ
  | .loadN _ _ k => ∀ v : BitVec 32, FallB J k (n + 1) (ρ.set n (Val.mk .w v))
  | .storeN _ _ _ _ k => FallB J k n ρ

def FallP (W : Meas) (N : Nat → Prop) (J : Nat → List Val → Prop) (b : Blk) (as : List Val) : Prop :=
  FallM W N (fun n ρ => FallB J b.body n ρ) b.moves as.length (envOf as)

theorem flat_ev {M z : Mem} {vs : List Got} {r : BitVec 64} (w : Size) : flatS w = true → w.ev M z vs r = w.ev noMem noMem vs 0 := by
  induction w with
  | lit n => exact fun _ => rfl
  | arg i => exact fun _ => rfl
  | sub a b iha ihb =>
    intro h
    simp only [flatS, Bool.and_eq_true] at h
    simp only [Size.ev, iha h.1, ihb h.2]
  | _ => intro h; cases h

theorem flat_ok {M z : Mem} {vs : List Got} (hv : ∀ i, (argAt vs i).isVal = true) (w : Size) : flatS w = true → w.ok M z vs = true := by
  induction w with
  | lit n => exact fun _ => rfl
  | arg i => exact fun _ => hv i
  | sub a b iha ihb =>
    intro h
    simp only [flatS, Bool.and_eq_true] at h
    simp only [Size.ok, iha h.1, ihb h.2, Bool.and_self]
  | _ => intro h; cases h

theorem flat_strs (w : Size) : flatS w = true → w.strs = [] := by
  induction w with
  | lit n => exact fun _ => rfl
  | arg i => exact fun _ => rfl
  | sub a b iha ihb =>
    intro h
    simp only [flatS, Bool.and_eq_true] at h
    simp only [Size.strs, iha h.1, ihb h.2, List.append_nil]
  | _ => intro h; cases h

theorem all_val {ρ : Env} {as : List Given} (h : as.all isVal = true) (i : Nat) : (argAt (as.map (Given.ev ρ)) i).isVal = true := by
  unfold argAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ha : as[i]? with
  | none => rfl
  | some a =>
    have h1 := List.all_eq_true.1 h a (List.mem_of_getElem? ha)
    cases a with
    | val w e => rfl
    | own s o => cases h1

section

variable {w : Size} {b : Nat} {D : Deal} {M z : Mem} {vs : List Got}

theorem under_quiet (hw : flatS w = true) (hl : w.ev noMem noMem vs 0 < b) : (never (under w b)).asks M z vs = false := by
  have h1 : Nat.blt (w.ev M z vs 0) b = true := by
    rw [flat_ev w hw]
    exact Nat.ble_eq_true_of_le hl
  unfold Span.asks never under
  simp only [Test.ev, Size.ev, h1, Bool.not_true, Bool.not_false, Bool.false_and]

theorem under_ok (hw : flatS w = true) (hv : ∀ i, (argAt vs i).isVal = true) : (never (under w b)).ok M z vs = true := by
  unfold Span.ok never under
  simp only [Test.ok, Size.ok, flat_ok hv w hw, Bool.and_self]

theorem under_strs (hw : flatS w = true) : (never (under w b)).strs = [] := by
  unfold Span.strs Span.till never under
  simp only [Test.strs, Size.strs, flat_strs w hw, List.append_nil, Bool.false_and, Bool.false_eq_true, if_false]

theorem aim_strs (hw : flatS w = true) : (aim w b D).strs = D.strs := by
  unfold Deal.strs aim
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, under_strs hw, List.append_nil]

theorem aim_own (hw : flatS w = true) (ha : D.apart = []) (hl : w.ev noMem noMem vs 0 < b) : (aim w b D).ownOk M z vs = D.ownOk M z vs := by
  have h1 : (never (under w b)).ownOk M z vs = true := by
    unfold Span.ownOk
    rw [under_quiet hw hl]
    rfl
  unfold Deal.ownOk
  rw [aim_strs hw]
  simp only [aim, List.all_append, List.all_cons, List.all_nil, h1, Bool.and_true, ha]

theorem aim_lent {hp : HeapB} (hw : flatS w = true) (ha : D.apart = []) (hv : ∀ i, (argAt vs i).isVal = true) (hl : w.ev noMem noMem vs 0 < b) :
    (aim w b D).lentOk M z hp vs = D.lentOk M z hp vs := by
  have h1 : (never (under w b)).lentOk M z vs = true := by
    unfold Span.lentOk
    rw [under_quiet hw hl]
    rfl
  unfold Deal.lentOk Deal.needOk Deal.freesOk
  simp only [aim, List.all_append, List.all_cons, List.all_nil, h1, under_ok hw hv, Bool.and_true, ha]

theorem aim_writes {r : BitVec 64} : (aim w b D).writes M z vs r = D.writes M z vs r := by
  unfold Deal.writes aim
  simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  have h1 (r : BitVec 64) : (never (under w b)).write M z vs r = none := rfl
  rw [h1]
  exact List.append_nil _

theorem aim_run {pc g up : Nat} {as : List Given} {q : Now} (hv : as.all isVal = true) (hw : flatS w = true) (ha : D.apart = []) (hc : D.cells = [])
    (hl : w.ev noMem noMem (as.map (Given.ev q.ρ)) 0 < b) : (Move.deal pc g (aim w b D) up as).run q = (Move.deal pc g D up as).run q := by
  have h0 : ∀ X : Deal, X.cells = [] → X.all q.M q.z (as.map (Given.ev q.ρ)) = some (as.map (Given.ev q.ρ)) := fun X hX => by
    unfold Deal.all
    rw [hX]
    show some (_ ++ []) = _
    rw [List.append_nil]
  simp only [Move.run, h0 D hc, h0 (aim w b D) hc]
  rw [aim_own hw ha hl, aim_lent hw ha (all_val hv) hl]
  unfold Deal.lend Deal.own Deal.heap
  simp only [aim_writes]
  rfl

end

section

variable {W : Meas} {b : Nat} {N : Nat → Prop}

theorem turn_runs {K : Nat → Env → Prop} (hb : ∀ v, N v → v < b) (l : List Move) :
    ∀ {q : Now}, l.all (ringOk W) = true → FallM W N K l q.n q.ρ → runs (l.map (turnM W b)) q = runs l q ∧ ∀ q', runs l q = .ok q' → K q'.n q'.ρ := by
  induction l with
  | nil => exact fun _ h => ⟨rfl, fun q' h1 => by cases h1; exact h⟩
  | cons m t ih =>
    intro q hr h
    rw [List.all_cons, Bool.and_eq_true] at hr
    have key : (turnM W b m).run q = m.run q ∧ ∀ q1, m.run q = .ok q1 → FallM W N K t q1.n q1.ρ := by
      cases m with
      | bind w r => exact ⟨rfl, fun q1 h1 => by cases h1; exact rhs_use (h (r.ev q.ρ w))⟩
      | load pc l a =>
        refine ⟨rfl, fun q1 h1 => ?_⟩
        simp only [Move.run] at h1
        split at h1
        · rename_i v _
          cases h1
          exact h v
        · cases h1
      | store pc mw a w v =>
        refine ⟨rfl, fun q1 h1 => ?_⟩
        simp only [Move.run] at h1
        split at h1
        · cases h1; exact h
        · cases h1
      | ask pc g =>
        refine ⟨rfl, fun q1 h1 => ?_⟩
        simp only [Move.run] at h1
        split at h1
        · cases h1
        · cases h1; exact h _ _
      | live pc a =>
        refine ⟨rfl, fun q1 h1 => ?_⟩
        simp only [Move.run] at h1
        split at h1
        · cases h1
        · cases h1; exact h
      | fop w g as => exact ⟨rfl, fun q1 h1 => by cases h1; exact h _⟩
      | free =>
        refine ⟨rfl, fun q1 h1 => ?_⟩
        simp only [Move.run] at h1
        split at h1
        · cases h1
        · cases h1; exact h _
      | deal pc g D up as =>
        obtain ⟨h1, h2⟩ := h
        refine ⟨?_, fun q1 h3 => ?_⟩
        · have h4 : (match W g with | some w => flatS w && D.apart.isEmpty && D.cells.isEmpty && as.all isVal | none => true) = true := hr.1
          unfold LessP at h1
          show (Move.deal pc g (match W g with | some w => aim w b D | none => D) up as).run q = _
          cases hg : W g with
          | none => rfl
          | some w =>
            rw [hg] at h1 h4
            simp only [Bool.and_eq_true, List.isEmpty_iff] at h4
            exact aim_run h4.2 h4.1.1.1 h4.1.1.2 h4.1.2 (hb _ h1)
        · simp only [Move.run] at h3
          split at h3
          · cases h3
          · split at h3
            · split at h3
              · split at h3
                · cases h3
                · split at h3
                  · cases h3
                  · split at h3
                    · cases h3; exact h2 _ _
                    · cases h3
              · cases h3
            · cases h3
    show (match (turnM W b m).run q with | .ok q' => runs (t.map (turnM W b)) q' | .error e => .error e) = (match m.run q with | .ok q' => runs t q' | .error e => .error e) ∧
      ∀ q', (match m.run q with | .ok q' => runs t q' | .error e => .error e) = .ok q' → K q'.n q'.ρ
    rw [key.1]
    cases hm : m.run q with
    | error e => exact ⟨rfl, fun q' h1 => by cases h1⟩
    | ok q1 => exact ih hr.2 (key.2 q1 hm)

theorem fall_go {rw : Width} {J : Nat → List Val → Prop} {C : Calls} (p : Prog) :
    ∀ {n : Nat} {ρ : Env} {m : Mem} {h : Nat} {as : List Val} {m' : Mem}, FallB J p n ρ → p.go (rw := rw) C n ρ m = .ok (.jump h as m') → J h as := by
  induction p with
  | ret e => intro n ρ m h as m' _ h1; cases h1
  | bind w r k ih => exact fun h h1 => ih (rhs_use (h (r.ev _ w))) h1
  | ite c t f iht ihf =>
    intro n ρ m h as m' h0 h1
    unfold Prog.go at h1
    cases hc : c.ev ρ with
    | true => rw [hc] at h1; exact iht (h0.1 ((cnd_iff ρ c).2 hc)) h1
    | false => rw [hc] at h1; exact ihf (h0.2 (cnd_not ρ c hc)) h1
  | jump h as => intro n ρ m h' as' m' h0 h1; cases h1; exact h0
  | callT w g as k ih => exact fun h h1 => ih (h _) h1
  | callP w g as k ih =>
    intro n ρ m h as' m' h0 h1
    unfold Prog.go at h1
    split at h1
    · exact ih (h0 _) h1
    · cases h1
  | load w off k ih | loadN hf off k ih =>
    intro n ρ m h as' m' h0 h1
    unfold Prog.go at h1
    split at h1
    · exact ih (h0 _) h1
    · cases h1
  | store w size off v k ih | storeN hf size off v k ih =>
    intro n ρ m h as' m' h0 h1
    unfold Prog.go at h1
    split at h1
    · exact ih h0 h1
    · cases h1

theorem turn_at (bs : List Blk) (h : Nat) : blockAt (bs.map (turnB W b)) h = turnB W b (blockAt bs h) := by
  unfold blockAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bs[h]? <;> rfl

theorem turn_outer {rw : Width} {C : Calls} {J : Nat → List Val → Prop} {bs : List Blk} (hb : ∀ v, N v → v < b) (hr : bs.all (fun k => k.moves.all (ringOk W)) = true)
    (hj : ∀ h as, J h as → FallP W N J (blockAt bs h) as) (k : Nat) :
    ∀ {h : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {hp : HeapB}, J h as →
      outer rw C (bs.map (turnB W b)) k h as m M ans hp = outer rw C bs k h as m M ans hp := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro h as m M ans hp h0
    unfold outer
    have h1 : (blockAt bs h).moves.all (ringOk W) = true := by
      unfold blockAt
      rw [List.getD_eq_getElem?_getD]
      cases hx : bs[h]? with
      | none => rfl
      | some x => exact List.all_eq_true.1 hr x (List.mem_of_getElem? hx)
    obtain ⟨h2, h3⟩ := turn_runs (b := b) hb (blockAt bs h).moves (q := ⟨as.length, envOf as, M, ans, m, hp⟩) h1 (hj h as h0)
    rw [turn_at]
    have h2 : runs (turnB W b (blockAt bs h)).moves ⟨as.length, envOf as, M, ans, m, hp⟩ = runs (blockAt bs h).moves ⟨as.length, envOf as, M, ans, m, hp⟩ := h2
    rw [h2]
    cases hq : runs (blockAt bs h).moves ⟨as.length, envOf as, M, ans, m, hp⟩ with
    | error e => rfl
    | ok q =>
      dsimp only [turnB]
      cases hg : (blockAt bs h).body.go (rw := rw) (C.on q.M) q.n q.ρ q.z with
      | error e => rfl
      | ok x =>
        cases x with
        | ret r => rfl
        | jump h' as' m' => exact ih (fall_go _ (h3 q hq) hg)

end

theorem pre_to {img : Mem} {base : BitVec 64} {d e : Nat} {s : State} (h : Pre img base e s) (hd : d ≤ e) (hl : e < 2 ^ 64) : Pre img base d s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  exact pre_less h hl

theorem lends_to {img : Mem} {d e : Nat} {s : State} {M : Mem} (h : Lends img e s M) (hd : d ≤ e) (hl : e < 2 ^ 64) : Lends img d s M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  exact lends_less h hl

def turnO (o : OFn) (ds : List (Nat × Deal)) : OFn := { o with u := { o.u with deals := ds } }

def capped (c : Contract) (w : Tm) (b : Nat) : Contract := { c with cond := .not (.rel .le (.lit b) w) }

theorem capped_base {name : String} {ws : List Width} {rd wr : Bool} {ls : List Lens} {w : Tm} {b : Nat} {x : Ctx}
    (h : (capped (ofLens name ws rd wr ls) w b).GivenAt x) : (ofLens name ws rd wr ls).GivenAt x := ⟨h.1, h.2.1, True.intro⟩

theorem capped_give {name : String} {ws : List Width} {rd wr : Bool} {ls : List Lens} {w : Tm} {b : Nat} {x : Ctx}
    (h : (ofLens name ws rd wr ls).GivenAt x) (hw : w.val x < b) : (capped (ofLens name ws rd wr ls) w b).GivenAt x := ⟨h.1, h.2.1, Nat.not_le_of_lt hw⟩

theorem capped_less {c : Contract} {w : Tm} {b : Nat} {x : Ctx} (h : (capped c w b).GivenAt x) : w.val x < b := Nat.lt_of_not_le h.2.2

theorem gets_none {img : Mem} {entry : BitVec 64} {d : Nat} {c : Contract} {w : Tm} {rw : Width} {keep : List Nat} {gs : List (BitVec 64)} :
    Gets img entry d (capped c w 0) rw keep gs := fun _ _ _ _ _ _ _ _ _ _ _ h => absurd (capped_less h) (Nat.not_lt_zero _)

def Checks (o : OFn) (bs : List Blk) : Nat → Prop
  | 0 => True
  | h + 1 => o.block h = .ok (blockAt bs h) ∧ Checks o bs h

theorem checks_at {o : OFn} {bs : List Blk} : ∀ {n h : Nat}, Checks o bs n → h < n → o.block h = .ok (blockAt bs h)
  | 0, _, _, hh => absurd hh (Nat.not_lt_zero _)
  | n + 1, h, hc, hh => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hh with h1 | h1
    · exact checks_at hc.2 h1
    · subst h1; exact hc.1

theorem checkG_of {o : OFn} {bs : List Blk} (h1 : (o.u.shapeOk && !o.u.sig.exact && decide (o.u.callees.length ≤ outBase) && o.gmapOk && noTls o.u.code) = true)
    (h2 : Checks o bs o.u.heads.length)
    (h3 : ((List.range o.u.heads.length).all fun h => (jumpEs (blockAt bs h).body).all fun j => j.1 != 0 && gArgsOk (if h = 0 then o.u.sig.args.length else 0) o.globs.length j.2) = true) :
    o.checkG bs = true := by
  obtain ⟨h1, h0⟩ := Bool.and_eq_true_iff.1 h1
  unfold OFn.checkG OFn.checkT
  rw [h0, Bool.and_true, h1, Bool.true_and]
  refine List.all_eq_true.2 fun h hh => ?_
  have h4 := List.all_eq_true.1 h3 h hh
  dsimp only
  rw [checks_at h2 (List.mem_range.1 hh)]
  exact Bool.and_eq_true_iff.2 ⟨decide_eq_true rfl, h4⟩

section

variable {o : OFn} {bs : List SBlk} {bs' bt : List Blk} {a : Asm} {c : Cfg} {pre : Ask} {name : String} {ws : List Width} {rd wr : Bool} {ls : List Lens}
  {as : List Val} {ps : List (BitVec 64)} {zs : List Nat} {M : Mem} {img : Mem} {t : State} {entry : BitVec 64} {callee data : Nat → BitVec 64}
  {I J : Nat → List Val → Prop} {W : Meas} {w : Tm} {b d : Nat} {N : Nat → Prop} {ds : List (Nat × Deal)}

theorem gets_next (hH : (capped (ofLens name ws rd wr ls) w d).GivenAt ⟨as, ps, zs, [], M⟩) (hrw : (rd || wr) = true) (ho : ls.all Lens.ok = true)
    (hp : Pre img entry o.u.sig.depth t) (hM : Lends img o.u.sig.depth t M) (hc : All.certOf o bs a c pre = true) (hb : bs.map SBlk.strip = bs')
    (hw : c.ps[0]? = some (as.map Val.wd)) (hi : meets as pre = true) (ht : bs'.map (turnB W b) = bt) (hk : (turnO o ds).checkG bt = true) (hn : o.u.callees = [])
    (hl : Placed img entry o.u.code callee data) (hd : A64Run.Holds img o.u.data data) (hgm : GMapOk o [] data) (hwd : as.map Val.wd = o.u.sig.args)
    (ha : ArgsAt t as o.u.sig.locs) (hs : Strange img entry callee (turnO o ds) M t) (hr : o.u.sig.fret = false)
    (hj : ∀ h vs, I h vs → BlkP (bufsOf as [] ls) I (blockAt bs' h) vs) (h0 : I 0 as)
    (hq : bs'.all (fun b => b.moves.all noStore) = true ∨ (wr = true ∧ bs'.all (fun b => b.moves.all noAsk) = true))
    (hB : ∀ v, N v → v < b) (hro : bs'.all (fun k => k.moves.all (ringOk W)) = true) (hf : ∀ h vs, J h vs → FallP W N J (blockAt bs' h) vs) (hf0 : J 0 as) (hq0 : (turnO o ds).loose.h = false) (hg : backs bs = true := by kernel_rfl) :
    ∃ j u r M', runN j t = some u ∧ ResAt u o.u.sig.ret r ∧ Came img o.u.sig.keep M M' t u ∧
      (capped (ofLens name ws rd wr ls) w d).Gives ⟨as, ps, zs, [], M⟩ (zx o.u.sig.ret r) M' := by
  have hH := capped_base hH
  have hB1 := lens_covers hH hrw ho
  have hz : as ++ ([] : List (BitVec 64)).map Val.x = as := List.append_nil _
  obtain ⟨ans, k, r, M', h1, j, u, h2, h3, h4, h5⟩ := runs_out (P := fun _ _ => True)
    (Q := fun r M' => ∃ j u, runN j t = some u ∧ ResAt u o.u.sig.ret r o.u.sig.fret ∧ OPost (Held (turnO o ds).u t.pc t M u) o.u.sig.depth o.u.sig.keep (turnO o ds).loose M M' t u ∧
      ∀ a b, img a = some b → u.mem a = some b) hc hb hw hi (hg := hg) fun k => by
    obtain ⟨ans, _, _, e1, _, e2⟩ := calls_kept_g (o := turnO o ds) (gs := []) hk ⟨data, hl, hd, hgm⟩ (none_ok hn) noCalls_float hp hwd ha hM hs k
    rw [hz] at e1 e2
    have e3 := turn_outer (rw := o.u.sig.ret) (C := noCalls) hB hro hf k (m := noMem) (M := M) (ans := ans) (hp := []) hf0
    rw [ht] at e3
    exact ⟨ans, stays_in hj k h0 hB1, e3 ▸ e1, e3 ▸ e2⟩
  rw [hr] at h3
  refine ⟨j, u, r, M', h2, h3, came_of h4 hq0 (fun a b hb _ => h5 a b hb), lens_gives hH hrw ho ?_⟩
  rcases hq with hq | ⟨hq, ha⟩
  · exact .inl (outer_quiet hq k h1)
  · exact .inr ⟨hq, outer_keep (B := bufsOf as [] ls) hj ha k h0 hB1 h1⟩

theorem safe_next {Bs : Bufs} (hB1 : Covers Bs M) (hp : Pre img entry o.u.sig.depth t) (hM : Lends img o.u.sig.depth t M) (hc : All.certOf o bs a c pre = true)
    (hb : bs.map SBlk.strip = bs') (hw : c.ps[0]? = some (as.map Val.wd)) (hi : meets as pre = true) (ht : bs'.map (turnB W b) = bt)
    (hk : (turnO o ds).checkG bt = true) (hn : o.u.callees = []) (hl : Placed img entry o.u.code callee data) (hd : A64Run.Holds img o.u.data data)
    (hgm : GMapOk o [] data) (hwd : as.map Val.wd = o.u.sig.args) (ha : ArgsAt t as o.u.sig.locs) (hs : Strange img entry callee (turnO o ds) M t)
    (hj : ∀ h vs, I h vs → BlkP Bs I (blockAt bs' h) vs) (h0 : I 0 as) (hB : ∀ v, N v → v < b) (hro : bs'.all (fun k => k.moves.all (ringOk W)) = true)
    (hf : ∀ h vs, J h vs → FallP W N J (blockAt bs' h) vs) (hf0 : J 0 as) (hx : (turnO o ds).loose = o.loose) (hh : o.loose.h = false) (hg : backs bs = true := by kernel_rfl) :
    ∃ ans, Heard (turnO o ds).u entry t ans ∧ Safe o bs t as M ans ∧ All.Kept o bs a as M ans := by
  have hz : as ++ ([] : List (BitVec 64)).map Val.x = as := List.append_nil _
  refine All.settles hc hb hw hi hg fun k => ?_
  obtain ⟨ans, _, hd1, e1, e0, e2⟩ := calls_kept_g (o := turnO o ds) (gs := []) hk ⟨data, hl, hd, hgm⟩ (none_ok hn) noCalls_float hp hwd ha hM hs k
  rw [hz] at e0 e1 e2
  have e3 := turn_outer (rw := o.u.sig.ret) (C := noCalls) hB hro hf k (m := noMem) (M := M) (ans := ans) (hp := []) hf0
  rw [ht] at e3
  refine ⟨ans, hd1, stays_in hj k h0 hB1, e3 ▸ e1, e3 ▸ e0, fun r M' h1 => ?_, fun pc h1 => absurd h1 (by rw [← hb]; exact outer_back hg k)⟩
  obtain ⟨j, u, h2, h3, h4, _⟩ := (e3 ▸ e2) r M' h1
  have h5 := hx ▸ h4
  exact ⟨j, u, h2, h3, h5.pc, h5.sp, h5.regs, h5.fregs, h5.buf, h5.same, fun a ha => .inl (by rw [← h5.same hh]; exact ha), h5.rest, h5.mapped⟩

end

end A64Safe.Pass

#print axioms A64Safe.Pass.gets_next
#print axioms A64Safe.Pass.safe_next
#print axioms A64Safe.Pass.pows_next
#print axioms A64Safe.Pass.tops_next

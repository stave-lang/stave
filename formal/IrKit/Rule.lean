import IrKit.Term
set_option autoImplicit false

namespace Ir

def Tm.strip (T : Types) : Tm → Tm
  | .off b 0 => b
  | .app .slicePtr _ _ [b] => b
  | .app .sliceMake _ _ [b, _] => b
  | .app (.cast .exact) ty tys [b] => if T.plain (.cast .exact) ty tys && (T.key (ty.getD 0)).isPtr then b
      else .app (.cast .exact) ty tys [b]
  | t => t

section
variable {F : Fixed} {T : Tables} {φ : Nat → Val}

theorem cast_ptr_word {T : Types} {t : Ty} (h : (T.key t).isPtr = true) (v : Val) : (Cast.exact.run T t v).word = v.word := by
  unfold Key.isPtr at h
  unfold Cast.run
  dsimp only
  cases hk : T.key t <;> rw [hk] at h <;> first | (cases h; done) | skip
  all_goals
    cases v <;> first | rfl | skip
    dsimp only
    split <;> rfl

theorem strip_word (t : Tm) : ((t.strip T.types).eval F T φ).word = (t.eval F T φ).word := by
  unfold Tm.strip
  split
  · simp [Tm.eval, Val.word]
  · rfl
  · rfl
  · split
    · rename_i h
      rw [Bool.and_eq_true] at h
      simp only [Tm.eval, got_plain h.1 rfl, runScalar, Got.out, Tm.evals, List.getD_cons_zero]
      exact (cast_ptr_word h.2 _).symm
    · rfl
  · rfl

def mkOff (b : Tm) (n : Nat) : Tm := match b with | .off c m => .off c (m + n) | b => .off b n

theorem mkOff_eval (b : Tm) (n : Nat) : (mkOff b n).eval F T φ = .addr ((b.eval F T φ).word + BitVec.ofNat 64 n) := by
  unfold mkOff
  split
  · simp only [Tm.eval, Val.word]
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  · rfl

def mkElem (b i : Tm) (s : Nat) : Tm :=
  match i with
  | .int (.ofNat z) => mkOff b (z * s)
  | i => .elem b i s

theorem mkElem_eval (b i : Tm) (s : Nat) :
    (mkElem b i s).eval F T φ = .addr ((b.eval F T φ).word + BitVec.ofInt 64 ((i.eval F T φ).toInt * s)) := by
  unfold mkElem
  split
  · rename_i z
    rw [mkOff_eval]
    simp only [Tm.eval, Val.toInt, Int.ofNat_eq_natCast]
    rw [← Int.natCast_mul, BitVec.ofInt_natCast]
  · rfl

def addrRun (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option Tm :=
  match op, as with
  | .addrElem, [b, i] => some (mkElem (b.strip T.types) i (T.types.elem ((tys.getD 0 none).getD 0)))
  | .addrField k, [b] => some (mkOff (b.strip T.types) (T.types.offset ((tys.getD 0 none).getD 0) 0 k))
  | .addrEnumField v k, [b] => some (mkOff (b.strip T.types) (T.types.offset ((tys.getD 0 none).getD 0) v k))
  | .slicePtr, [b] => some (mkOff (b.strip T.types) 0)
  | .cast .exact, [b] => match ty, tys with
    | some t, some u :: _ =>
      if T.types.plain op ty tys then
        if T.types.thin t && T.types.thin u || T.types.fat t && T.types.fat u then some b
        else if T.types.thin t && T.types.fat u then some (mkOff (b.strip T.types) 0)
        else none
      else none
    | _, _ => none
  | _, _ => none

theorem thin_run {T : Types} {t : Ty} (h : T.thin t = true) (v : Val) : Cast.exact.run T t v = .addr v.word := by
  unfold Types.thin at h
  unfold Cast.run
  dsimp only
  cases hk : T.key t <;> rw [hk] at h <;> dsimp only at h <;> first | (cases h; done) | skip
  all_goals
    rw [Bool.not_eq_true'] at h
    cases v <;> first | rfl | skip
    dsimp only
    rw [h]; rfl

theorem fat_run {T : Types} {t : Ty} (h : T.fat t = true) (a n : Word) : Cast.exact.run T t (.fat a n) = .fat a n := by
  unfold Types.fat at h
  unfold Cast.run
  dsimp only
  cases hk : T.key t <;> rw [hk] at h <;> dsimp only at h <;> first | (cases h; done) | skip
  all_goals simp only [h, ite_true]

def addrRule : Rule where
  run := addrRun
  sound {F T φ op ty tys as t} h k := by
    unfold addrRun at k
    split at k
    · rename_i b i; cases k; rw [mkElem_eval, strip_word]; rfl
    · rename_i b; cases k; rw [mkOff_eval, strip_word]; rfl
    · rename_i b; cases k; rw [mkOff_eval, strip_word]; rfl
    · rename_i b; cases k; rw [mkOff_eval, strip_word, BitVec.add_zero]; rfl
    · rename_i b
      split at k
      · rename_i t' u tl
        split at k
        · rename_i hp
          rw [got_plain hp rfl]
          simp only [runScalar, Option.getD_some, Tm.evals, List.getD_cons_zero]
          have ty0 := h 0 u (b.eval F T φ) rfl rfl
          split at k
          · rename_i hc
            cases k
            rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hc
            rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · obtain ⟨a, ha⟩ := ok_thin ty0 h2
              rw [thin_run h1, ha]; rfl
            · obtain ⟨a, n, ha⟩ := ok_fat ty0 h2
              rw [ha, fat_run h1]
          · split at k
            · rename_i hc
              cases k
              rw [Bool.and_eq_true] at hc
              rw [thin_run hc.1, mkOff_eval, strip_word, BitVec.add_zero]
            · cases k
        · cases k
      · cases k
    · cases k

theorem evals_get (as : List Tm) (n : Nat) : (Tm.evals F T φ as)[n]? = (as[n]?).map (Tm.eval F T φ) := by
  rw [Tm.evals_map, List.getElem?_map]

def partRun (op : Op) (as : List Tm) : Option Tm :=
  match op, as with
  | .get, [.app .make _ _ es, .int z] => es[z.toNat]?
  | .enumTag, [.app (.enumMake v) _ _ _] => some (.int v)
  | .enumGet v f, [.app (.enumMake w) _ _ es] => if v = w then es[f]? else none
  | _, _ => none

def partRule : Rule where
  run _ op _ _ as := partRun op as
  sound {F T φ op ty tys as t} h k := by
    unfold partRun at k
    split at k
    · rename_i ty' tys' es z
      exact got_get (xs := Tm.evals F T φ es) rfl (by
        show (Tm.evals F T φ es)[z.toNat]? = _
        rw [evals_get, k]; rfl)
    · cases k; rfl
    · rename_i v f w ty' tys' es
      split at k
      · rename_i e
        subst e
        have e : act F T ⟨∅, [], 0⟩ (fun _ => 0) (.enumGet v f) ty tys (Tm.evals F T φ [.app (.enumMake v) ty' tys' es]) =
            .val (some (t.eval F T φ)) ⟨∅, [], 0⟩ := by
          show (if v = v then match (Tm.evals F T φ es)[f]? with
              | some x => Act.val (some x) _
              | none => .wrong .stuck
            else _) = _
          rw [ite_eq_left rfl, evals_get, k]; rfl
        unfold got; rw [e]
      · cases k
    · cases k

def pickRun (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option Tm :=
  match op, as with
  | .select, [c, a, b] => if T.types.plain op ty tys then match c with
      | .bool true => some a
      | .bool false => some b
      | _ => if a = b then some a else none
    else none
  | _, _ => none

def pickRule : Rule where
  run := pickRun
  sound {F T φ op ty tys as t} h k := by
    unfold pickRun at k
    split at k
    · rename_i c a b
      split at k
      · rename_i hp
        rw [got_plain hp rfl]
        simp only [runScalar, Tm.evals, List.getD_cons_zero, List.getD_cons_succ]
        split at k
        · cases k; rfl
        · cases k; rfl
        · split at k
          · rename_i e; cases k; subst e; split <;> rfl
          · cases k
      · cases k
    · cases k

def Tm.lit : Tm → Option Val
  | .int z => some (.int z)
  | .bool b => some (.bool b)
  | .word a => some (.addr a)
  | _ => none

def Tm.lits : List Tm → Option (List Val)
  | [] => some []
  | a :: as => match a.lit, Tm.lits as with | some v, some vs => some (v :: vs) | _, _ => none

def Tm.ofVal : Val → Option Tm
  | .int z => some (.int z)
  | .bool b => some (.bool b)
  | .addr a => some (.word a)
  | _ => none

theorem lit_eval {t : Tm} {v : Val} (h : t.lit = some v) : t.eval F T φ = v := by
  unfold Tm.lit at h; split at h <;> cases h <;> rfl

theorem lits_eval : ∀ {as : List Tm} {vs : List Val}, Tm.lits as = some vs → Tm.evals F T φ as = vs
  | [], _, h => by cases h; rfl
  | a :: as, vs, h => by
    simp only [Tm.lits] at h
    split at h
    · rename_i e1 e2; cases h; simp only [Tm.evals, lit_eval e1, lits_eval e2]
    · cases h

theorem ofVal_eval {t : Tm} {v : Val} (h : Tm.ofVal v = some t) : t.eval F T φ = v := by
  unfold Tm.ofVal at h; split at h <;> cases h <;> rfl

def foldRun (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option Tm :=
  if op.scalar && T.types.plain op ty tys then
    match Tm.lits as with
    | some vs => match runScalar T.types op ty tys vs with
      | .val (some v) => Tm.ofVal v
      | _ => none
    | none => none
  else none

def foldRule : Rule where
  run := foldRun
  sound {F T φ op ty tys as t} h k := by
    unfold foldRun at k
    split at k
    · rename_i hp
      rw [Bool.and_eq_true] at hp
      split at k
      · rename_i vs hv
        split at k
        · rename_i v hr
          rw [lits_eval hv, got_plain hp.2 hp.1, hr, ofVal_eval k]
        · cases k
      · cases k
    · cases k

def baseRules : List Rule := [addrRule, partRule, pickRule, foldRule]

theorem ok_int {T : Types} {t : Ty} {v : Val} {s : Bool} {w : IntW} (h : T.ok t v) (k : T.key t = .int s w) :
    ∃ z, v = .int z ∧ (IT.mk s w.bits).fits z = true := by
  unfold Types.ok Types.depth Types.has at h
  rw [k] at h
  cases v <;> dsimp only at h <;> first | (cases h; done) | exact ⟨_, rfl, h⟩

theorem ok_bool {T : Types} {t : Ty} {v : Val} (h : T.ok t v) (k : T.key t = .bool) : ∃ b, v = .bool b := by
  unfold Types.ok Types.depth Types.has at h
  rw [k] at h
  cases v <;> dsimp only at h <;> first | (cases h; done) | exact ⟨_, rfl⟩

end
end Ir

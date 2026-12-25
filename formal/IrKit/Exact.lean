import IrRun.Soft
import IrRun.Setup
import IrRun.Linux
import IrKit.Table
set_option autoImplicit false

namespace Ir

namespace Soft

def folds : Op → Bool
  | .arith .add | .arith .sub | .arith .mul | .arith .div | .arith .neg => true
  | .total .eq | .total .ne | .total .lt | .total .le | .total .gt | .total .ge => true
  | .cast .exact | .cast .round | .cast .sat => true
  | .flt .abs | .flt .min | .flt .max => true
  | _ => false

def small : Key → Bool
  | .float .f32 | .float .f64 | .int _ _ | .bool => true
  | _ => false

def settled (k : Key) (bs : List UInt8) : Bool :=
  match k with
  | .float w => !(fmt w).isNan (nat bs)
  | _ => true

end Soft

def Fixed.Exact (F : Fixed) (T : Types) : Prop :=
  ∀ (op : Op) (ks : List Key) (as : List Val) (bs : List UInt8), Soft.folds op = true → ks.all Soft.small = true →
    Soft.eval T op ks as = .ok bs → Soft.settled (ks.headD .bool) bs = true → ∀ (i : Nat) (b : UInt8), bs[i]? = some b → F.pure op ks as i = b

def Exact (W : World) (A : Module) : Prop := W.toFixed.Exact A.tab.types

theorem Soft.exact (F : Fixed) (T : Types) (h : F.pure = Soft.pure 0 T) : F.Exact T := by
  intro op ks as bs _ _ e _ i b hb
  rw [h]
  simp only [Soft.pure, e, Soft.read, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ite_false]
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, hb]; rfl

def Soft.world (T : Types) : World where
  fnAddr _ := 0
  fnAt _ := none
  strAddr _ := 0
  staticAddr _ := 0
  table _ := 0
  pure := Soft.pure 0 T
  trap := Soft.trap T
  other _ _ _ := fun _ => 0
  outside _ _ _ _ _ _ := False
  less h _ := h.elim
  slots h := h.elim
  ok h := h.elim

theorem Exact.possible (A : Module) : ∃ W : World, Exact W A := ⟨Soft.world A.tab.types, Soft.exact _ _ rfl⟩

theorem Exact.running (A : Module) (n : Nat) (P : Params) (args env : List (List UInt8)) (h : P.pure = Soft.pure 0) :
    Exact (Linux.world (Setting.make A.tab n P args env).1.fixed) A :=
  Soft.exact _ _ (congrFun h A.tab.types)

namespace Soft

variable {F : Fixed} {T : Tables} {φ : Nat → Val}

def result (k : Key) (bs : List UInt8) : Option Tm :=
  match k with
  | .float w => if bs = bytes w.bytes (nat bs) then some (.cst (.float w (nat bs))) else none
  | .bool => match bs with | b :: _ => some (.bool (b != 0)) | [] => none
  | .int s w => if bs.length = w.bits / 8 then some (.int ((IT.mk s w.bits).wrap (nat bs))) else none
  | _ => none

theorem at_all {r : Raw} {bs : List UInt8} (h : ∀ (i : Nat) (b : UInt8), bs[i]? = some b → r i = b) {n : Nat} (hn : bs.length = n) :
    r.at 0 n = bs := by
  subst hn
  refine List.ext_getElem (by simp [Raw.at]) fun i h1 h2 => ?_
  simp only [Raw.at, List.getElem_map, List.getElem_range, Nat.zero_add]
  exact h i _ (List.getElem?_eq_getElem h2)

theorem bytes_length : ∀ (n z : Nat), (bytes n z).length = n
  | 0, _ => rfl
  | n + 1, z => by simp [bytes, bytes_length n]

theorem result_spec {k : Key} {t : Ty} {bs : List UInt8} {r : Raw} {u : Tm} (hk : T.types.key t = k)
    (h : ∀ (i : Nat) (b : UInt8), bs[i]? = some b → r i = b) (hr : result k bs = some u) :
    T.types.load t r = u.eval F T φ ∧ u.atom = true ∧ ∀ n, u.upto n = true := by
  unfold result at hr
  split at hr
  · split at hr
    · rename_i w e
      cases hr
      refine ⟨?_, rfl, fun _ => rfl⟩
      have := at_all h (n := w.bytes) (by rw [e, bytes_length])
      simp only [Types.load, Types.depth, Types.decode, hk, this, Tm.eval, opnd, bytesF]
      rw [← e]
    · cases hr
  · split at hr
    · rename_i b tl
      cases hr
      refine ⟨?_, rfl, fun _ => rfl⟩
      simp only [Types.load, Types.depth, Types.decode, hk, h 0 b rfl, Tm.eval]
    · cases hr
  · split at hr
    · rename_i s w e
      cases hr
      refine ⟨?_, rfl, fun _ => rfl⟩
      simp only [Types.load, Types.depth, Types.decode, hk, Raw.nat, at_all h e, Tm.eval]
    · cases hr
  · cases hr

def value : Tm → Option Val
  | .int z => some (.int z)
  | .bool b => some (.bool b)
  | .cst (.float w n) => some (bytesF w n)
  | _ => none

theorem value_spec {t : Tm} {v : Val} (h : value t = some v) : t.eval F T φ = v := by
  unfold value at h
  split at h <;> cases h <;> rfl

theorem values_spec : ∀ {as : List Tm} {vs : List Val}, as.mapM value = some vs → Tm.evals F T φ as = vs
  | [], vs, h => by cases h; rfl
  | a :: as, vs, h => by
    rw [List.mapM_cons] at h
    cases e : value a with
    | none => rw [e] at h; cases h
    | some v =>
      cases e2 : as.mapM value with
      | none => rw [e, e2] at h; cases h
      | some us =>
        rw [e, e2] at h
        cases h
        simp only [Tm.evals, value_spec e, values_spec e2]

def keys (T : Types) (ty : Option Ty) (tys : List (Option Ty)) : List Key := T.key (ty.getD 0) :: (T.keysOf tys).map Key.plain

def opened (T : Types) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) : Bool :=
  folds op && T.param op (ty.getD 0) (T.keysOf tys) && (keys T ty tys).all small

theorem got_lanes {op : Op} {ty : Option Ty} {tys : List (Option Ty)} {vs : List Val} (h : opened T.types op ty tys = true) :
    got F T op ty tys vs = .val (some (T.types.load (ty.getD 0) (F.pure op (keys T.types ty tys) vs))) := by
  unfold opened at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, _⟩ := h
  have ht : op.mayTrap = false := by unfold folds at h1; split at h1 <;> first | rfl | cases h1
  have e : act F T ⟨∅, [], 0⟩ (fun _ => 0) op ty tys vs = F.lanes T.types op (ty.getD 0) (T.types.keysOf tys) vs ⟨∅, [], 0⟩ := by
    unfold act
    exact ite_eq_left h2
  unfold Fixed.lanes at e
  simp only [ht, Bool.false_eq_true, ite_false] at e
  unfold got; rw [e]; rfl

def fold (T : Types) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option Tm :=
  if opened T op ty tys then
    (as.mapM value).bind fun vs => match eval T op (keys T ty tys) vs with
      | .ok bs => if settled (T.key (ty.getD 0)) bs then result (T.key (ty.getD 0)) bs else none
      | .error _ => none
  else none

theorem fold_got {op : Op} {ty : Option Ty} {tys : List (Option Ty)} {as : List Tm} {t : Tm} (E : F.Exact T.types)
    (h : fold T.types op ty tys as = some t) :
    got F T op ty tys (Tm.evals F T φ as) = .val (some (t.eval F T φ)) ∧ t.atom = true ∧ ∀ n, t.upto n = true := by
  unfold fold at h
  split at h
  · rename_i ho
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨vs, hv, h⟩ := h
    split at h
    · rename_i bs he
      split at h
      · rename_i hs
        have ho' := ho
        unfold opened at ho'
        simp only [Bool.and_eq_true] at ho'
        obtain ⟨r1, r2, r3⟩ := result_spec (F := F) (φ := φ) (T := T) (t := ty.getD 0) (r := F.pure op (keys T.types ty tys) vs) rfl
          (E op _ vs bs ho'.1.1 ho'.2 he hs) h
        exact ⟨by rw [values_spec hv, got_lanes ho, r1], r2, r3⟩
      · cases h
    · cases h
  · cases h

def tested (T : Types) (o : Total) (ty : Option Ty) (tys : List (Option Ty)) : Bool :=
  opened T (.total o) ty tys && T.key (ty.getD 0) == .bool && match T.keysOf tys with | .float _ :: _ => true | _ => false

theorem tested_got {o : Total} {ty : Option Ty} {tys : List (Option Ty)} {vs : List Val} (E : F.Exact T.types)
    (h : tested T.types o ty tys = true) : ∃ w a b, T.types.keysOf tys = .float w :: (T.types.keysOf tys).tail ∧
      a = (lanes ⟨.flt w, 1⟩ (vs.getD 0 (.int 0))).headD 0 ∧
      b = (lanes (match (keys T.types ty tys).getD 2 .bool with | .int _ _ => ⟨.int ⟨true, 128⟩, 1⟩ | k => shape T.types k) (vs.getD 1 (.int 0))).headD 0 ∧
      got F T (.total o) ty tys vs = .val (some (.bool (UInt8.ofNat (total (.flt w) o a b) != 0))) := by
  unfold tested at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  split at h3
  · rename_i w l hg
    refine ⟨w, _, _, by rw [hg]; rfl, rfl, rfl, ?_⟩
    have hk : keys T.types ty tys = .bool :: .float w :: l.map Key.plain := by unfold keys; rw [h2, hg]; rfl
    have he : eval T.types (.total o) (keys T.types ty tys) vs =
        .ok [UInt8.ofNat (total (.flt w) o ((lanes ⟨.flt w, 1⟩ (vs.getD 0 (.int 0))).headD 0)
          ((lanes (match (keys T.types ty tys).getD 2 .bool with | .int _ _ => ⟨.int ⟨true, 128⟩, 1⟩ | k => shape T.types k)
            (vs.getD 1 (.int 0))).headD 0))] := by
      rw [hk]; rfl
    have h1' := h1
    unfold opened at h1'
    simp only [Bool.and_eq_true] at h1'
    rw [got_lanes h1]
    have hl := (result_spec (F := F) (φ := fun _ => .int 0) (T := T) (t := ty.getD 0) h2
      (E _ _ vs _ h1'.1.1 h1'.2 he (by rw [hk]; rfl)) rfl).1
    rw [hl]; rfl
  · cases h3

theorem eq_ne {ty : Option Ty} {tys : List (Option Ty)} {vs : List Val} (E : F.Exact T.types)
    (h1 : tested T.types .eq ty tys = true) (h2 : tested T.types .ne ty tys = true) :
    ∃ b, got F T (.total .eq) ty tys vs = .val (some (.bool b)) ∧ got F T (.total .ne) ty tys vs = .val (some (.bool !b)) := by
  obtain ⟨w, a, b, e1, e2, e3, e4⟩ := tested_got (vs := vs) E h1
  obtain ⟨w', a', b', f1, f2, f3, f4⟩ := tested_got (vs := vs) E h2
  have : w = w' := by rw [e1] at f1; simpa using f1
  subst this
  rw [← e2] at f2
  rw [← e3] at f3
  subst f2 f3
  refine ⟨_, e4, ?_⟩
  rw [f4]
  simp only [total]
  cases (fmt w).order a' b' with
  | none => rfl
  | some o => cases o <;> rfl

end Soft
end Ir

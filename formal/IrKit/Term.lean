import IrKit.Move
set_option autoImplicit false

namespace Ir

inductive Tm
  | name (v : Nat) | int (z : Int) | bool (b : Bool) | word (a : Word) | cst (o : Opnd)
  | app (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm)
  | elem (base idx : Tm) (step : Nat)
  | off (base : Tm) (n : Nat)
deriving Repr

mutual
def Tm.same : Tm → Tm → Bool
  | .name a, .name b => a == b
  | .int a, .int b => a == b
  | .bool a, .bool b => a == b
  | .word a, .word b => a == b
  | .cst a, .cst b => decide (a = b)
  | .app o t u as, .app p v w bs => decide (o = p) && decide (t = v) && decide (u = w) && Tm.sames as bs
  | .elem a b c, .elem d e f => Tm.same a d && Tm.same b e && c == f
  | .off a b, .off c d => Tm.same a c && b == d
  | _, _ => false
def Tm.sames : List Tm → List Tm → Bool
  | [], [] => true
  | a :: as, b :: bs => Tm.same a b && Tm.sames as bs
  | _, _ => false
end

mutual
theorem Tm.same_refl : ∀ a : Tm, a.same a = true
  | .name _ | .int _ | .bool _ | .word _ | .cst _ => by simp [Tm.same]
  | .app _ _ _ as => by simp [Tm.same, Tm.sames_refl as]
  | .elem a b _ => by simp [Tm.same, Tm.same_refl a, Tm.same_refl b]
  | .off a _ => by simp [Tm.same, Tm.same_refl a]
theorem Tm.sames_refl : ∀ as : List Tm, Tm.sames as as = true
  | [] => rfl
  | a :: as => by simp [Tm.sames, Tm.same_refl a, Tm.sames_refl as]
end

mutual
theorem Tm.same_eq : ∀ {a b : Tm}, a.same b = true → a = b := by
  intro a b h
  cases a <;> cases b <;> first | (cases h; done) | simp only [Tm.same, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  · rw [h]
  · rw [h]
  · rw [h]
  · rw [h]
  · rw [h]
  · obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h; rw [Tm.sames_eq h]
  · obtain ⟨⟨h1, h2⟩, rfl⟩ := h; rw [Tm.same_eq h1, Tm.same_eq h2]
  · obtain ⟨h1, rfl⟩ := h; rw [Tm.same_eq h1]
theorem Tm.sames_eq : ∀ {as bs : List Tm}, Tm.sames as bs = true → as = bs := by
  intro as bs h
  cases as <;> cases bs <;> first | rfl | (cases h; done) | simp only [Tm.sames, Bool.and_eq_true] at h
  rw [Tm.same_eq h.1, Tm.sames_eq h.2]
end

instance : DecidableEq Tm := fun a b =>
  if h : a.same b = true then .isTrue (Tm.same_eq h) else .isFalse fun e => h (e ▸ Tm.same_refl a)

def Got.out : Got → Val
  | .val (some v) => v
  | _ => .int 0

section
variable (F : Fixed) (T : Tables) (φ : Nat → Val)

mutual
def Tm.eval : Tm → Val
  | .name v => φ v
  | .int z => .int z
  | .bool b => .bool b
  | .word a => .addr a
  | .cst o => opnd F T ∅ o
  | .app op ty tys as => (got F T op ty tys (Tm.evals as)).out
  | .elem b i s => .addr ((Tm.eval b).word + BitVec.ofInt 64 ((Tm.eval i).toInt * s))
  | .off b n => .addr ((Tm.eval b).word + BitVec.ofNat 64 n)
def Tm.evals : List Tm → List Val
  | [] => []
  | a :: as => Tm.eval a :: Tm.evals as
end

theorem Tm.evals_map (as : List Tm) : Tm.evals F T φ as = as.map (Tm.eval F T φ) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [Tm.evals, ih]

mutual
def Tm.upto (n : Nat) : Tm → Bool
  | .name v => decide (v < n)
  | .app _ _ _ as => Tm.uptos n as
  | .elem b i _ => Tm.upto n b && Tm.upto n i
  | .off b _ => Tm.upto n b
  | _ => true
def Tm.uptos (n : Nat) : List Tm → Bool
  | [] => true
  | a :: as => Tm.upto n a && Tm.uptos n as
end

mutual
theorem Tm.eval_congr {F : Fixed} {T : Tables} {φ ψ : Nat → Val} {n : Nat} (h : ∀ i < n, φ i = ψ i) :
    ∀ t : Tm, t.upto n = true → t.eval F T φ = t.eval F T ψ
  | .name v, k => h v (by simpa [Tm.upto] using k)
  | .int _, _ => rfl
  | .bool _, _ => rfl
  | .word _, _ => rfl
  | .cst _, _ => rfl
  | .app _ _ _ as, k => by simp only [Tm.eval, Tm.evals_congr h as (by simpa [Tm.upto] using k)]
  | .elem b i _, k => by
    simp only [Tm.upto, Bool.and_eq_true] at k
    simp only [Tm.eval, Tm.eval_congr h b k.1, Tm.eval_congr h i k.2]
  | .off b _, k => by simp only [Tm.eval, Tm.eval_congr h b (by simpa [Tm.upto] using k)]
theorem Tm.evals_congr {F : Fixed} {T : Tables} {φ ψ : Nat → Val} {n : Nat} (h : ∀ i < n, φ i = ψ i) :
    ∀ as : List Tm, Tm.uptos n as = true → Tm.evals F T φ as = Tm.evals F T ψ as
  | [], _ => rfl
  | a :: as, k => by
    simp only [Tm.uptos, Bool.and_eq_true] at k
    simp only [Tm.evals, Tm.eval_congr h a k.1, Tm.evals_congr h as k.2]
end
end

def Typed (T : Tables) (tys : List (Option Ty)) (vs : List Val) : Prop :=
  ∀ (k : Nat) (t : Ty) (v : Val), tys[k]? = some (some t) → vs[k]? = some v → T.types.ok t v

structure Rule where
  run : Tables → Op → Option Ty → List (Option Ty) → List Tm → Option Tm
  sound : ∀ {F : Fixed} {T : Tables} {φ : Nat → Val} {op ty tys as t}, Typed T tys (Tm.evals F T φ as) →
    run T op ty tys as = some t → got F T op ty tys (Tm.evals F T φ as) = .val (some (t.eval F T φ))

def rewrite (rs : List Rule) (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Tm) : Option Tm :=
  match rs with
  | [] => none
  | r :: rs => match r.run T op ty tys as with
    | some t => some t
    | none => rewrite rs T op ty tys as

theorem rewrite_sound {F : Fixed} {T : Tables} {φ : Nat → Val} {op : Op} {ty : Option Ty} {tys : List (Option Ty)}
    {as : List Tm} {t : Tm} (h : Typed T tys (Tm.evals F T φ as)) : ∀ {rs : List Rule}, rewrite rs T op ty tys as = some t →
      got F T op ty tys (Tm.evals F T φ as) = .val (some (t.eval F T φ))
  | [], k => by cases k
  | r :: rs, k => by
    unfold rewrite at k
    split at k
    · rename_i e; cases k; exact r.sound h e
    · exact rewrite_sound h k

def Types.plain (T : Types) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) : Bool :=
  let ks := tys.map fun u => match u with | some u => T.key u | none => .int true .w64
  !op.lanewise && op != .cast .try &&
    if op = .select then !(ks.getD 0 .bool).opaque else !(T.key (ty.getD 0)).opaque && !ks.any Key.opaque

def runScalar (T : Types) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (vs : List Val) : Got :=
  match op with
  | .arith o => match o.run (T.key (ty.getD 0)).it (vs.getD 0 (.int 0)).toInt (vs.getD 1 (.int 0)).toInt with
    | .ok z => .val (some ((T.key (ty.getD 0)).val z))
    | .trap k => .trap k
  | .total o => .val (some (o.run T (ty.getD 0) ((tys.getD 0 none).getD 0) (vs.getD 0 (.int 0)) (vs.getD 1 (.int 0))))
  | .cast c => .val (some (c.run T (ty.getD 0) (vs.getD 0 (.int 0))))
  | .select => .val (some (if (vs.getD 0 (.int 0)).isTrue then vs.getD 1 (.int 0) else vs.getD 2 (.int 0)))
  | _ => .wrong .stuck

set_option linter.unusedSimpArgs false in
theorem got_plain {F : Fixed} {T : Tables} {op : Op} {ty : Option Ty} {tys : List (Option Ty)} {vs : List Val}
    (h : T.types.plain op ty tys = true) (hs : op.scalar = true) :
    got F T op ty tys vs = runScalar T.types op ty tys vs := by
  unfold runScalar
  unfold Types.plain at h
  dsimp only at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  unfold got act
  dsimp only
  rw [ite_eq_right]
  case hnc =>
    first | unfold Types.param | skip
    generalize (tys.map fun u => match u with | some u => T.types.key u | none => .int true .w64) = ks at h3 ⊢
    by_cases he : op = .select
    · subst he
      rw [ite_eq_left rfl, Bool.not_eq_true'] at h3
      simp only [h1, h3, Bool.false_or, Bool.and_false, bne_self_eq_false, Bool.or_false, ite_true]
      exact Bool.noConfusion
    · rw [ite_eq_right he, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at h3
      have h4 : (op == .select) = false := by simpa using he
      have h5 : decide (op = .cast .try) = false := by simpa using h2
      simp only [h1, h3.1, h3.2, h4, h5, he, Bool.false_or, Bool.false_and, Bool.and_false, ite_false]
      exact Bool.noConfusion
  cases op <;> first | rfl | (cases hs; done) | skip
  rename_i o
  dsimp only
  cases o.run (T.types.key (ty.getD 0)).it (vs.getD 0 (.int 0)).toInt (vs.getD 1 (.int 0)).toInt <;> rfl

theorem got_try {F : Fixed} {T : Tables} {ty : Option Ty} {tys : List (Option Ty)} (vs : List Val)
    (h : T.types.param (.cast .try) (ty.getD 0) (T.types.keysOf tys) = false) :
    got F T (.cast .try) ty tys vs = .val (some (Cast.try.run T.types (ty.getD 0) (vs.getD 0 (.int 0)))) := by
  have e : act F T ⟨∅, [], 0⟩ (fun _ => 0) (.cast .try) ty tys vs = .val (some (Cast.try.run T.types (ty.getD 0) (vs.getD 0 (.int 0)))) ⟨∅, [], 0⟩ := by
    unfold act
    exact ite_eq_right fun k => by
      have : T.types.param (.cast .try) (ty.getD 0) (T.types.keysOf tys) = true := k
      rw [h] at this; cases this
  unfold got; rw [e]

def blank (T : Types) (u : Option Ty) : Option Ty :=
  match u with
  | some u => match T.key u with | .int _ _ => none | _ => some u
  | none => none

def loose (T : Types) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) : List (Option Ty) :=
  if T.param op (ty.getD 0) (T.keysOf tys) then tys.map (blank T) else tys

theorem blank_plain (T : Types) (tys : List (Option Ty)) : (T.keysOf (tys.map (blank T))).map Key.plain = (T.keysOf tys).map Key.plain := by
  unfold Types.keysOf
  rw [List.map_map, List.map_map, List.map_map]
  refine List.map_congr_left fun u _ => ?_
  cases u with
  | none => rfl
  | some u =>
    simp only [Function.comp, blank]
    cases h : T.key u <;> simp only [h] <;> rfl

theorem got_loose (F : Fixed) (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (vs : List Val) :
    got F T op ty (loose T.types op ty tys) vs = got F T op ty tys vs := by
  unfold loose
  split
  · rename_i h
    unfold got
    rw [act_plain F T _ _ op ty _ tys vs (blank_plain T.types tys) ((T.types.param_plain op _ (blank_plain T.types tys)).trans h)]
  · rfl

def slim (T : Types) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) : Option Ty × List (Option Ty) :=
  match op with
  | .make | .get | .set | .enumMake _ | .enumTag | .sliceMake | .sliceLen | .slicePtr | .checkBounds | .panic _
  | .fnMake _ | .staticAddr _ | .prefetch _ | .fenceStream => (none, [])
  | .total .mulWide => (ty, tys)
  | .cast .try => if !T.param (.cast .try) (ty.getD 0) (T.keysOf tys) && !T.param (.cast .try) (ty.getD 0) (T.keysOf []) then (ty, []) else (ty, loose T op ty tys)
  | .cast _ => if T.plain op ty tys && T.plain op ty [] then (ty, []) else (ty, loose T op ty tys)
  | .arith _ | .total _ => if T.plain op ty tys && T.plain op ty [] then (ty, []) else (ty, tys)
  | .select => if T.plain op ty tys then (none, []) else (ty, tys)
  | .table _ | .axis _ => (ty, [])
  | _ => (ty, tys)

theorem got_slim (F : Fixed) (T : Tables) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (vs : List Val) :
    got F T op (slim T.types op ty tys).1 (slim T.types op ty tys).2 vs = got F T op ty tys vs := by
  have hsel : T.types.plain .select none [] = true := by
    simp [Types.plain, Op.lanewise, Key.opaque]
  unfold slim
  split <;> first | rfl | skip
  all_goals split
  all_goals first | rfl | exact got_loose F T _ ty tys vs | skip
  all_goals rename_i h
  · rw [Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true'] at h; rw [got_try vs h.1, got_try vs h.2]
  · rw [Bool.and_eq_true] at h; rw [got_plain h.1 rfl, got_plain h.2 rfl]; rfl
  · rw [Bool.and_eq_true] at h; rw [got_plain h.1 rfl, got_plain h.2 rfl]; rfl
  · rename_i o hne
    rw [Bool.and_eq_true] at h; rw [got_plain h.1 rfl, got_plain h.2 rfl]
    cases o <;> first | rfl | exact absurd rfl hne
  · rw [got_plain hsel rfl, got_plain h rfl]; rfl

def Op.sure : Op → Bool
  | .total _ | .cast _ | .select | .make | .enumMake _ | .enumTag | .addrField _ | .addrEnumField _ _ | .addrElem
  | .sliceMake | .slicePtr | .fnMake _ | .staticAddr _ | .table _ | .axis _ => true
  | _ => false

theorem got_sure {op : Op} (h : op.sure = true) (F : Fixed) (T : Tables) (ty : Option Ty) (tys : List (Option Ty))
    (vs : List Val) : ∃ v, got F T op ty tys vs = .val (some v) := by
  have key : (∃ v m, act F T ⟨∅, [], 0⟩ (fun _ => 0) op ty tys vs = .val (some v) m) := by
    unfold act
    dsimp only
    split
    · have : op.mayTrap = false := by cases op <;> first | rfl | (cases h; done)
      unfold Fixed.lanes
      simp only [this, Bool.false_eq_true, ite_false]
      exact ⟨_, _, rfl⟩
    · cases op <;> first | (cases h; done) | exact ⟨_, _, rfl⟩
  obtain ⟨v, m, hv⟩ := key
  exact ⟨v, by unfold got; rw [hv]⟩

def Types.fields (T : Types) (t : Ty) : Option Nat :=
  match T.key t with
  | .tuple us => some us.length
  | .array _ k => some k
  | .adt _ _ => match T.shape t with | .struct us => some us.length | .enum _ => none
  | _ => none

def Types.fat (T : Types) (t : Ty) : Bool := match T.key t with | .ref _ u | .ptr _ u => T.wide u | _ => false
def Types.thin (T : Types) (t : Ty) : Bool := match T.key t with | .ref _ u | .ptr _ u => !T.wide u | _ => false

theorem all2_length {α β : Type} {p : α → β → Bool} : ∀ {as : List α} {bs : List β}, all2 p as bs = true → bs.length = as.length
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
    simp only [all2, Bool.and_eq_true] at h
    simp [all2_length h.2]

theorem ok_fields {T : Types} {t : Ty} {v : Val} {n : Nat} (h : T.ok t v) (k : T.fields t = some n) :
    ∃ vs, v = .agg vs ∧ vs.length = n := by
  unfold Types.ok Types.depth Types.has at h
  unfold Types.fields at k
  cases hk : T.key t <;> rw [hk] at h k <;> dsimp only at k <;> first | (cases k; done) | skip
  · cases v <;> dsimp only at h <;> first | (cases h; done) | skip
    cases k; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨_, rfl, h.1⟩
  · cases v <;> dsimp only at h <;> first | (cases h; done) | skip
    cases k; exact ⟨_, rfl, all2_length h⟩
  · cases hs : T.shape t <;> rw [hs] at h k <;> dsimp only at k <;> first | (cases k; done) | skip
    cases v <;> dsimp only at h <;> first | (cases h; done) | skip
    cases k; exact ⟨_, rfl, all2_length h⟩

theorem ok_fat {T : Types} {t : Ty} {v : Val} (h : T.ok t v) (k : T.fat t = true) : ∃ a n, v = .fat a n := by
  unfold Types.ok Types.depth Types.has at h
  unfold Types.fat at k
  cases hk : T.key t <;> rw [hk] at h k <;> dsimp only at k <;> first | (cases k; done) | skip
  all_goals cases v <;> dsimp only at h <;> first | (cases h; done) | exact ⟨_, _, rfl⟩ | (rw [k] at h; cases h)

theorem ok_thin {T : Types} {t : Ty} {v : Val} (h : T.ok t v) (k : T.thin t = true) : ∃ a, v = .addr a := by
  unfold Types.ok Types.depth Types.has at h
  unfold Types.thin at k
  cases hk : T.key t <;> rw [hk] at h k <;> dsimp only at k <;> first | (cases k; done) | skip
  all_goals cases v <;> dsimp only at h <;> first | (cases h; done) | exact ⟨_, rfl⟩ | (rw [h] at k; cases k)

def certain (T : Tables) (op : Op) (tys : List (Option Ty)) (as : List Tm) : Bool :=
  op.sure || match op, tys, as with
    | .get, some t :: _, [_, .int z] => match T.types.fields t with | some n => decide (z.toNat < n) | none => false
    | .sliceLen, some t :: _, [_] => T.types.fat t
    | _, _, _ => false

theorem got_get {F : Fixed} {T : Tables} {ty : Option Ty} {tys : List (Option Ty)} {vs xs : List Val} {v : Val}
    (h : vs.getD 0 (.int 0) = .agg xs) (k : xs[(vs.getD 1 (.int 0)).toInt.toNat]? = some v) :
    got F T .get ty tys vs = .val (some v) := by
  have e : act F T ⟨∅, [], 0⟩ (fun _ => 0) .get ty tys vs = .val (some v) ⟨∅, [], 0⟩ := by
    show (match vs.getD 0 (.int 0) with
      | .agg xs => (match xs[(vs.getD 1 (.int 0)).toInt.toNat]? with
        | some v => Act.val (some v) _
        | none => .trap .bounds)
      | _ => .wrong .stuck) = _
    rw [h]; dsimp only; rw [k]
  unfold got; rw [e]

theorem got_len {F : Fixed} {T : Tables} {ty : Option Ty} {tys : List (Option Ty)} {vs : List Val} {a n : Word}
    (h : vs.getD 0 (.int 0) = .fat a n) : got F T .sliceLen ty tys vs = .val (some (.int n.toNat)) := by
  have e : act F T ⟨∅, [], 0⟩ (fun _ => 0) .sliceLen ty tys vs = .val (some (.int n.toNat)) ⟨∅, [], 0⟩ := by
    show (match vs.getD 0 (.int 0) with | .fat _ n => Act.val (some (.int n.toNat)) _ | _ => .wrong .stuck) = _
    rw [h]
  unfold got; rw [e]

theorem certain_sound {F : Fixed} {T : Tables} {φ : Nat → Val} {op : Op} {ty : Option Ty} {tys : List (Option Ty)}
    {as : List Tm} (h : certain T op tys as = true) (k : Typed T tys (Tm.evals F T φ as)) :
    ∃ v, got F T op ty tys (Tm.evals F T φ as) = .val (some v) := by
  unfold certain at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact got_sure h F T ty tys _
  · split at h
    · rename_i t tl x z
      split at h
      · rename_i n hn
        have hz : z.toNat < n := of_decide_eq_true h
        obtain ⟨vs, hv, hl⟩ := ok_fields (k 0 t _ rfl (by simp [Tm.evals]; rfl)) hn
        exact ⟨_, got_get (xs := vs) (v := vs[z.toNat]'(hl ▸ hz)) (by simpa [Tm.evals] using hv)
          (by simp [Tm.evals, Tm.eval, Val.toInt])⟩
      · cases h
    · rename_i t _ x
      obtain ⟨a, n, hv⟩ := ok_fat (k 0 t _ rfl (by simp [Tm.evals]; rfl)) h
      exact ⟨_, got_len (by simpa [Tm.evals] using hv)⟩
    · cases h

end Ir

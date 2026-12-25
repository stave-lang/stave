import IrWf.Result
set_option autoImplicit false

namespace Ir.Wf

variable {T : Types} {r : Array Nat}

def Fair (T : Types) (ty : Option Ty) : Act → Prop
  | .val v _ => ∀ t, ty = some t → ∃ x, v = some x ∧ T.ok t x
  | .wrong w => w ≠ .stuck
  | .call _ _ st => st = true → ∀ t, ty = some t → word T t = true
  | _ => True

structure Given (T : Types) (r : Array Nat) (args : List Opnd) (tys : List (Option Ty)) (as : List Val) : Prop where
  len : as.length = tys.length
  size : args.length = as.length
  ok : ∀ k t, tys.getD k none = some t → T.ok t (as.getD k (.int 0))
  sized : ∀ k t, tys.getD k none = some t → solid r t = true
  lit : ∀ k z u, args[k]? = some (.int z u) → (as.getD k (.int 0)).toInt = z
  fn : ∀ f l, args = .fn f :: l → ∃ a b, as.getD 0 (.int 0) = .code a b

theorem reach_ne (m : Mem) (a : Word) (n : Nat) (w : Bool) : m.reach a n w ≠ some .stuck := by
  unfold Mem.reach
  repeat' split
  all_goals simp

theorem fair_ok {t : Ty} {m : Mem} {x : Val} (h : T.ok t x) : Fair T (some t) (.val (some x) m) :=
  fun _ e => ⟨x, rfl, by cases e; exact h⟩

theorem fair_load (S : Sane T r) {t : Ty} (h : solid r t = true) (m : Mem) (fill : Raw) (a : Word) :
    Fair T (some t) (loadAt T m fill a t) := by
  unfold loadAt
  split
  · rename_i w hw; exact fun e => reach_ne _ _ _ _ (e ▸ hw)
  · exact fair_ok (load_ok S h _)

theorem loadLanes_ne (m : Mem) (fill : Raw) (w : Nat) : ∀ (ps : List (Option Word)) (k : Nat), loadLanes m fill w k ps ≠ .error .stuck
  | [], _ => by simp [loadLanes]
  | none :: ps, k => by
    unfold loadLanes
    intro h
    cases hr : loadLanes m fill w (k + 1) ps with
    | ok => rw [hr] at h; cases h
    | error => rw [hr] at h; cases h; exact loadLanes_ne m fill w ps _ hr
  | some a :: ps, k => by
    unfold loadLanes
    split
    · rename_i e he; exact fun h => by cases h; exact reach_ne _ _ _ _ he
    · intro h
      cases hr : loadLanes m fill w (k + 1) ps with
      | ok => rw [hr] at h; cases h
      | error => rw [hr] at h; cases h; exact loadLanes_ne m fill w ps _ hr

theorem storeLanes_ne (w : Nat) : ∀ (ps : List (Option Word × List UInt8)) (m : Mem), storeLanes m w ps ≠ .error .stuck
  | [], _ => by simp [storeLanes]
  | (none, _) :: ps, m => by unfold storeLanes; exact storeLanes_ne w ps m
  | (some a, bs) :: ps, m => by
    unfold storeLanes
    split
    · rename_i e he; exact fun h => by cases h; exact reach_ne _ _ _ _ he
    · exact storeLanes_ne w ps _

theorem plan_ty {o : VecMem} {ty : Option Ty} {tys : List (Option Ty)} {as : List Val} {p : Plan}
    (h : vecPlan T o ty tys as = some p) (ho : o.loads = true) : p.ty = ty.getD 0 := by
  unfold vecPlan at h
  simp only [ho, ite_true, Option.ite_none_left_eq_some, Option.some.injEq] at h
  rw [← h.2.2]

theorem getD_all {tys : List (Option Ty)} {t : Option Ty} (h : tys.all (· == t) = true) {k : Nat} (hk : k < tys.length) :
    tys.getD k none = t := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  exact eq_of_beq (List.all_eq_true.mp h _ (List.getElem_mem hk))

theorem getD_get {α : Type} {l : List α} {k : Nat} {x d : α} (h : l[k]? = some x) : l.getD k d = x := by
  rw [List.getD_eq_getElem?_getD, h]; rfl

theorem members_record {t u : Ty} {i : Nat} (h : (T.members t)[i]? = some u) : record T t = true := by
  unfold Types.members at h
  unfold record
  cases hk : T.key t <;> simp only [hk] at h ⊢ <;> try cases h
  cases hsh : T.shape t <;> simp only [hsh] at h ⊢
  cases h

theorem variant_sums {t : Ty} {v : Nat} {us : List Ty} (h : T.variant t v = some us) :
    sums T t = true ∧ (variants T t)[v]? = some us := by
  unfold Types.variant at h
  unfold sums variants
  cases hk : T.key t <;> simp only [hk] at h ⊢ <;> try cases h
  cases hsh : T.shape t <;> simp only [hsh] at h ⊢
  · cases h
  · exact ⟨trivial, h⟩

variable {args : List Opnd} {tys : List (Option Ty)} {as : List Val}

theorem Given.each (G : Given T r args tys as) {us : List Ty} (h : us.map some = tys) : Fits T us as := by
  refine ⟨by rw [G.len, ← h, List.length_map], fun i t v ht hv => ?_⟩
  have := G.ok i t (by rw [← h]; exact getD_get (by rw [List.getElem?_map, ht]; rfl))
  rwa [getD_get hv] at this

theorem member_cases {ta t : Ty} {o : Option Opnd} (h : member T ta o = some t) :
    (∃ k, T.key ta = .array t k) ∨ ∃ z u, o = some (.int z u) ∧ 0 ≤ z ∧ (T.members ta)[z.toNat]? = some t := by
  unfold member at h
  split at h
  · rename_i u k hk; cases h; exact .inl ⟨k, hk⟩
  · split at h
    · rename_i z u
      split at h
      · cases h
      · exact .inr ⟨z, u, rfl, by omega, h⟩
    · cases h

theorem Given.head (G : Given T r args tys as) {p : Ty → Bool} (h : Wf.head tys p = true) :
    ∃ t, tys.getD 0 none = some t ∧ p t = true ∧ solid r t = true ∧ T.ok t (as.getD 0 (.int 0)) := by
  unfold Wf.head at h
  cases ht : tys.getD 0 none with
  | none => rw [ht] at h; cases h
  | some t => rw [ht] at h; exact ⟨t, rfl, h, G.sized 0 t ht, G.ok 0 t ht⟩

theorem get_fair (S : Sane T r) (G : Given T r args tys as) {t : Ty} {m : Mem}
    (h : Wf.head tys (fun ta => member T ta args[1]? == some t) = true) :
    Fair T (some t) (match as.getD 0 (.int 0) with
      | .agg vs => match vs[(as.getD 1 (.int 0)).toInt.toNat]? with
        | some v => Act.val (some v) m
        | none => .trap .bounds
      | _ => .wrong .stuck) := by
  obtain ⟨ta, _, h1, h2, h3⟩ := G.head h
  rcases member_cases (eq_of_beq h1) with ⟨k, hk⟩ | ⟨z, u, hz, _, hm⟩
  · obtain ⟨vs, hv, _, ha⟩ := (ok_array S h2 hk).mp h3
    simp only [hv]
    split
    · rename_i v hx; exact fair_ok (ha v (List.mem_of_getElem? hx))
    · trivial
  · obtain ⟨vs, hv, hf⟩ := (ok_record S h2 (members_record hm)).mp h3
    simp only [hv, G.lit 1 z u hz]
    split
    · rename_i v hx; exact fair_ok (hf.2 _ _ _ hm hx)
    · trivial

theorem set_fair (S : Sane T r) (G : Given T r args tys as) {t : Ty} {m : Mem} (hs : solid r t = true)
    (h1 : tys.getD 0 none = some t) (h2 : (tys.getD 2 none).isSome = true) (h3 : member T t args[1]? = tys.getD 2 none) :
    Fair T (some t) (match as.getD 0 (.int 0) with
      | .agg vs => if (as.getD 1 (.int 0)).toInt.toNat < vs.length then
          .val (some (.agg (vs.set (as.getD 1 (.int 0)).toInt.toNat (as.getD 2 (.int 0))))) m else .trap .bounds
      | _ => .wrong .stuck) := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h2
  have hc := G.ok 2 u hu
  have ha := G.ok 0 t h1
  rw [hu] at h3
  rcases member_cases h3 with ⟨k, hk⟩ | ⟨z, w, hz, _, hm⟩
  · obtain ⟨vs, hv, hl, hx⟩ := (ok_array S hs hk).mp ha
    simp only [hv]
    split
    · refine fair_ok ((ok_array S hs hk).mpr ⟨_, rfl, by simp [hl], fun x hm => ?_⟩)
      rcases List.mem_or_eq_of_mem_set hm with h | rfl
      · exact hx x h
      · exact hc
    · trivial
  · have hr := members_record hm
    obtain ⟨vs, hv, hf⟩ := (ok_record S hs hr).mp ha
    simp only [hv, G.lit 1 z w hz]
    split
    · refine fair_ok ((ok_record S hs hr).mpr ⟨_, rfl, by simp [hf.1], fun i a b h4 h5 => ?_⟩)
      rw [List.getElem?_set] at h5
      split at h5
      · rename_i he
        cases h5
        rw [← he, hm] at h4
        cases h4
        exact hc
      · exact hf.2 i a b h4 h5
    · trivial

theorem cast_ok (S : Sane T r) {s : Option Ty} {t : Ty} {c : Cast} {v : Val} (ht : solid r t = true) (hs : ∀ u, s = some u → T.ok u v)
    (h : casts T c s t = true) : T.ok t (c.run T t v) := by
  have wrap : ∀ {z}, num T t = true → T.ok t ((T.key t).val ((T.key t).it.wrap z)) :=
    fun hn => val_ok hn (IT.fits_wrap (Key.it_pos _) _)
  cases c with
  | wrap => exact wrap h
  | sat => exact val_ok h (IT.fits_clamp (Key.it_pos _) _)
  | round => exact hs t (eq_of_beq h)
  | «try» =>
    refine option_ok S ht h _ fun x hx => ?_
    split at hx
    · rename_i hf
      cases hx
      exact (Bool.and_eq_true _ _ ▸ hf).1
    · cases hx
  | exact =>
    have ptr : ∀ {b u}, (T.key t = .ref b u ∨ T.key t = .ptr b u) → (!T.wide u || s.any (fat T)) = true →
        T.ok t (match v with | .fat a n => if T.wide u then .fat a n else .addr a | v => .addr v.word) := by
      intro b u hk h
      cases hw : T.wide u with
      | false =>
        have : thin T t = true := by rcases hk with hk | hk <;> simp [thin, hk, hw]
        cases v <;> exact addr_ok this _
      | true =>
        have : fat T t = true := by rcases hk with hk | hk <;> simp [fat, hk, hw]
        rw [hw] at h
        cases s with
        | none => cases h
        | some s =>
          obtain ⟨a, n, rfl⟩ := ok_fat (by simpa using h) (hs s rfl)
          exact fat_ok this a n
    unfold casts at h
    unfold Cast.run
    dsimp only at h ⊢
    cases hk : T.key t
    case ref b u =>
      simp only [hk] at h
      have := ptr (.inl hk) h
      cases v <;> exact this
    case ptr b u =>
      simp only [hk] at h
      have := ptr (.inr hk) h
      cases v <;> exact this
    all_goals
      simp only [hk, Bool.or_eq_true, beq_iff_eq] at h
      dsimp only
      by_cases hn : num T t = true
      · have hi := hn
        unfold num at hi
        rw [hk] at hi
        rw [ite_eq_left hi]
        have := wrap (z := v.toInt) hn
        rw [hk] at this
        exact this
      · have hi := hn
        unfold num at hi
        rw [hk] at hi
        rw [ite_eq_right hi]
        exact hs t (h.resolve_left hi)

theorem total_ok (S : Sane T r) (G : Given T r args tys as) {t ta : Ty} {o : Total} (ht : solid r t = true)
    (hl : 0 < tys.length) (h : value T (.total o) t tys args = .ok ()) :
    T.ok t (o.run T t ta (as.getD 0 (.int 0)) (as.getD 1 (.int 0))) := by
  have opt : optional T t = true → ∀ z : Int, T.ok t (T.option t (if (T.payload t).fits z then some z else none)) := by
    intro h z
    refine option_ok S ht h _ fun x hx => ?_
    split at hx
    · rename_i hf; cases hx; exact hf
    · cases hx
  have bool : ∀ {z : Int}, T.key t = .bool → T.ok t ((T.key t).val z) := by
    intro z hk; rw [hk]; exact bool_ok hk _
  have plain : (num T t && tys.all (· == some t)) = true → o ∉ [Total.lt, .le, .gt, .ge] →
      T.ok t ((T.key t).val (o.int (T.key t).it (as.getD 0 (.int 0)).toInt (as.getD 1 (.int 0)).toInt)) := by
    intro h ho
    rw [Bool.and_eq_true] at h
    exact val_ok h.1 (Total.int_fits h.1 (int_fits h.1 (G.ok 0 t (getD_all h.2 hl))) ho)
  cases o <;> simp only [value, need_ok] at h <;> dsimp only [Total.run, Total.run.opt]
  case eq | ne => exact bool_ok (eq_of_beq (Bool.and_eq_true _ _ ▸ h).1) _
  case lt | le | gt | ge => exact bool (eq_of_beq (Bool.and_eq_true _ _ ▸ h).1)
  case checkedAdd | checkedSub | checkedMul => exact opt h _
  case mulWide =>
    split at h
    · rename_i x y hk
      have hr : record T t = true := by simp [record, hk]
      have hm : T.members t = [x, y] := by simp [Types.members, hk]
      rw [ok_record S ht hr, hm]
      simp only [hk]
      refine ⟨[_, _], rfl, rfl, ?_⟩
      have w : ∀ {u z}, whole T u = true → T.ok u (.int ((T.key u).it.wrap z)) := by
        intro u z hu
        have hn : num T u = true := by
          unfold whole at hu; unfold num
          cases hk : T.key u <;> simp only [hk] at hu ⊢ <;> first | rfl | cases hu
        have := val_ok (z := (T.key u).it.wrap z) hn (IT.fits_wrap (Key.it_pos _) _)
        unfold whole at hu
        cases hk : T.key u <;> simp only [hk] at hu this <;> first | exact this | cases hu
      rw [Bool.and_eq_true] at h
      intro i a b ha hb
      match i with
      | 0 => cases ha; cases hb; exact w h.1
      | 1 => cases ha; cases hb; exact w h.2
      | n + 2 => cases ha
    · cases h
  all_goals exact plain h (by simp)

end Ir.Wf

import IrWf.Rule
set_option autoImplicit false

namespace Ir.Wf

theorem need_ok {b : Bool} {s : String} : need b s = .ok () ↔ b = true := by cases b <;> simp [need]

theorem say_bind {a : Say} {f : Unit → Say} : (a >>= f) = .ok () ↔ a = .ok () ∧ f () = .ok () := by
  cases a with
  | ok u => cases u; simp [Bind.bind, Except.bind]
  | error e => simp [Bind.bind, Except.bind]

structure Sane (T : Types) (r : Array Nat) : Prop where
  bare : ∀ t, solid r t = true → bare T t = false
  inner : ∀ t, solid r t = true → ∀ u ∈ inner T t, solid r u = true ∧ rankAt r u < rankAt r t
  laid : ∀ t, solid r t = true → laid T t = true
  small : ∀ t, rankAt r t ≤ T.keys.size

theorem firstBad_none {α : Type} {f : α → Say} : ∀ {l : List α}, firstBad f l = none → ∀ a ∈ l, f a = .ok ()
  | a :: as, h, b, hb => by
    unfold firstBad at h
    split at h
    · rename_i h1
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h1
      · exact firstBad_none h b hb
    · cases h

theorem sane_of {T : Types} {r : Array Nat} (h : typesBad T r = none) : Sane T r := by
  unfold typesBad at h
  split at h
  · rename_i hs
    have key : ∀ t, t < T.keys.size → typeOk T r t = .ok () := fun t ht => firstBad_none h t (List.mem_range.mpr ht)
    have lt : ∀ t, solid r t = true → t < T.keys.size := by
      intro t ht
      refine Nat.lt_of_not_le fun hle => ?_
      simp [solid, rankAt, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (hs ▸ hle)] at ht
    have all : ∀ t, solid r t = true → (Wf.bare T t = false ∧ ∀ u ∈ Wf.inner T t, solid r u = true ∧ rankAt r u < rankAt r t) ∧
        Wf.laid T t = true := by
      intro t ht
      have := key t (lt t ht)
      simp only [typeOk, say_bind, need_ok, ht, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
        List.all_eq_true, decide_eq_true_eq] at this
      exact ⟨this.1, this.2.1⟩
    refine ⟨fun t ht => (all t ht).1.1, fun t ht => (all t ht).1.2, fun t ht => (all t ht).2, fun t => ?_⟩
    by_cases ht : solid r t = true
    · have := key t (lt t ht)
      simp only [typeOk, say_bind, need_ok, decide_eq_true_eq] at this
      exact this.2.2.2
    · simp [solid] at ht
      omega
  · cases h

variable {T : Types} {r : Array Nat}

theorem solid_pos {t : Ty} (h : solid r t = true) : 0 < rankAt r t := by simp [solid] at h; omega

theorem all2_iff {α β : Type} {p : α → β → Bool} : ∀ {as : List α} {bs : List β},
    all2 p as bs = true ↔ as.length = bs.length ∧ ∀ (i : Nat) a b, as[i]? = some a → bs[i]? = some b → p a b = true
  | [], [] => by simp [all2]
  | [], _ :: _ => by simp [all2]
  | _ :: _, [] => by simp [all2]
  | a :: as, b :: bs => by
    simp only [all2, Bool.and_eq_true, all2_iff (as := as), List.length_cons, Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h2, fun i x y hx hy => ?_⟩
      cases i with
      | zero => cases hx; cases hy; exact h1
      | succ i => exact h3 i x y hx hy
    · rintro ⟨h2, h3⟩
      exact ⟨h3 0 a b rfl rfl, h2, fun i x y hx hy => h3 (i + 1) x y hx hy⟩

theorem all2_congr {α β : Type} {p q : α → β → Bool} {as : List α} {bs : List β} (h : ∀ a ∈ as, ∀ b, p a b = q a b) :
    all2 p as bs = all2 q as bs := by
  rw [Bool.eq_iff_iff, all2_iff, all2_iff]
  refine and_congr Iff.rfl ⟨fun k i a b ha hb => ?_, fun k i a b ha hb => ?_⟩
  · rw [← h a (List.mem_of_getElem? ha)]; exact k i a b ha hb
  · rw [h a (List.mem_of_getElem? ha)]; exact k i a b ha hb

theorem getD_mem {α : Type} {l : List (List α)} {k : Nat} {u : α} (h : u ∈ l.getD k []) : u ∈ l.flatten := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[k]? with
  | none => rw [e] at h; cases h
  | some x => rw [e] at h; exact List.mem_flatten.mpr ⟨x, List.mem_of_getElem? e, h⟩

theorem has_same (S : Sane T r) : ∀ (n m : Nat) (t : Ty) (v : Val), solid r t = true → rankAt r t ≤ n → rankAt r t ≤ m →
    T.has n t v = T.has m t v := by
  intro n
  induction n with
  | zero => intro m t v hs h1; have := solid_pos hs; omega
  | succ n ih =>
    intro m t v hs h1 h2
    cases m with
    | zero => have := solid_pos hs; omega
    | succ m =>
      have hi := S.inner t hs
      have go : ∀ u ∈ inner T t, ∀ w, T.has n u w = T.has m u w := by
        intro u hu w
        obtain ⟨a, b⟩ := hi u hu
        exact ih m u w a (by omega) (by omega)
      unfold Types.has
      unfold inner at go
      cases hk : T.key t <;> simp only [hk] at go ⊢ <;> cases v <;> try rfl
      · rename_i u k vs
        dsimp only
        rw [show T.has n u = T.has m u from funext fun w => go u (by simp) w]
      · exact all2_congr go
      · cases hsh : T.shape t <;> simp only [hsh] at go ⊢
        exact all2_congr go
      · cases hsh : T.shape t <;> simp only [hsh] at go ⊢
        rename_i k _ ts
        rw [all2_congr (p := T.has n) (q := T.has m) (as := ts.getD k []) fun u hu => go u (getD_mem hu)]

theorem ok_iff (S : Sane T r) {t : Ty} {v : Val} (hs : solid r t = true) {n : Nat} (hn : rankAt r t ≤ n) :
    T.ok t v ↔ T.has n t v = true := by
  unfold Types.ok
  rw [has_same S T.depth n t v hs (Nat.le_succ_of_le (S.small t)) hn]

theorem ok_part (S : Sane T r) {t u : Ty} {v : Val} (hs : solid r t = true) (hu : u ∈ inner T t) :
    T.ok u v ↔ T.has T.keys.size u v = true := by
  obtain ⟨a, b⟩ := S.inner t hs u hu
  exact ok_iff S a (by have := S.small t; omega)

def Fits (T : Types) (ts : List Ty) (vs : List Val) : Prop :=
  ts.length = vs.length ∧ ∀ (i : Nat) t v, ts[i]? = some t → vs[i]? = some v → T.ok t v

theorem all2_fits (S : Sane T r) {t : Ty} (hs : solid r t = true) {us : List Ty} (hu : ∀ u ∈ us, u ∈ inner T t) {vs : List Val} :
    all2 (T.has T.keys.size) us vs = true ↔ Fits T us vs := by
  rw [all2_iff]
  refine and_congr Iff.rfl ⟨fun k i a b ha hb => ?_, fun k i a b ha hb => ?_⟩
  · exact (ok_part S hs (hu a (List.mem_of_getElem? ha))).mpr (k i a b ha hb)
  · exact (ok_part S hs (hu a (List.mem_of_getElem? ha))).mp (k i a b ha hb)

theorem ok_array (S : Sane T r) {t u : Ty} {k : Nat} (hs : solid r t = true) (hk : T.key t = .array u k) {v : Val} :
    T.ok t v ↔ ∃ vs, v = .agg vs ∧ vs.length = k ∧ ∀ w ∈ vs, T.ok u w := by
  have hu : u ∈ inner T t := by simp [inner, hk]
  have e : T.ok t v ↔ T.has (T.keys.size + 1) t v = true := Iff.rfl
  rw [e]
  unfold Types.has
  rw [hk]
  cases v <;> simp [ok_part S hs hu]

theorem ok_record (S : Sane T r) {t : Ty} (hs : solid r t = true) (hr : record T t = true) {v : Val} :
    T.ok t v ↔ ∃ vs, v = .agg vs ∧ Fits T (T.members t) vs := by
  have hu : ∀ u ∈ T.members t, u ∈ inner T t := by
    unfold record at hr
    unfold Types.members inner
    cases hk : T.key t <;> simp only [hk] at hr ⊢ <;> try cases hr
    · exact fun u h => h
    · cases hsh : T.shape t <;> simp only [hsh] at hr ⊢
      · exact fun u h => h
      · cases hr
  have e : T.ok t v ↔ T.has (T.keys.size + 1) t v = true := Iff.rfl
  rw [e]
  have a2 : ∀ {vs}, all2 (T.has T.keys.size) (T.members t) vs = true ↔ Fits T (T.members t) vs := all2_fits S hs hu
  unfold Types.has
  unfold record at hr
  unfold Types.members at a2 ⊢
  cases hk : T.key t <;> simp only [hk] at hr a2 ⊢ <;> try cases hr
  · cases v <;> simp [a2]
  · cases hsh : T.shape t <;> simp only [hsh] at hr a2 ⊢
    · cases v <;> simp [a2]
    · cases hr

def variants (T : Types) (t : Ty) : List (List Ty) := match T.shape t with | .enum vs => vs | .struct _ => []

theorem ok_sum (S : Sane T r) {t : Ty} (hs : solid r t = true) (hr : sums T t = true) {v : Val} :
    T.ok t v ↔ ∃ k vs, v = .enm k vs ∧ k < 2 ^ 32 ∧ Fits T ((variants T t).getD k []) vs := by
  unfold sums at hr
  cases hk : T.key t <;> simp only [hk] at hr <;> try cases hr
  cases hsh : T.shape t <;> simp only [hsh] at hr
  · cases hr
  · rename_i d args ts
    have hu : ∀ k, ∀ u ∈ ts.getD k [], u ∈ inner T t := by
      intro k u h
      simp only [inner, hk, hsh]
      exact getD_mem h
    have e : T.ok t v ↔ T.has (T.keys.size + 1) t v = true := Iff.rfl
    rw [e]
    unfold Types.has
    simp only [hk, hsh, variants]
    cases v with
    | enm k vs =>
      dsimp only
      rw [Bool.and_eq_true, decide_eq_true_eq, all2_fits S hs (hu k)]
      exact ⟨fun h => ⟨k, vs, rfl, h⟩, fun ⟨_, _, e, h⟩ => by cases e; exact h⟩
    | _ => simp

theorem count_lt (S : Sane T r) {t : Ty} (hs : solid r t = true) (hr : sums T t = true) : (variants T t).length < 2 ^ 32 := by
  have := S.laid t hs
  unfold sums at hr
  unfold laid at this
  cases hk : T.key t <;> simp only [hk] at hr this <;> try cases hr
  cases hsh : T.shape t <;> simp only [hsh] at hr this
  · cases hr
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    simpa [variants, hsh] using this.1

end Ir.Wf

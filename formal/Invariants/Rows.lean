import Invariants.Types

namespace Invariants.Rows

structure Lin where
  const : Int
  coefs : List Int := []
deriving DecidableEq, Repr

def dot : List Int → List Int → Int
  | c :: cs, x :: xs => c * x + dot cs xs
  | _, _ => 0

def sum : List Int → List Int → List Int
  | x :: xs, y :: ys => (x + y) :: sum xs ys
  | [], ys => ys
  | xs, [] => xs

def Lin.at (e : Lin) (x : List Int) : Int := e.const + dot e.coefs x

def Lin.add (a b : Lin) : Lin := ⟨a.const + b.const, sum a.coefs b.coefs⟩

def Lin.mul (k : Int) (a : Lin) : Lin := ⟨k * a.const, a.coefs.map (k * ·)⟩

def Lin.sub (a b : Lin) : Lin := a.add (b.mul (-1))

def Lin.var (i : Nat) : Lin := ⟨0, List.replicate i 0 ++ [1]⟩

theorem dot_nil {cs : List Int} : dot cs [] = 0 := by cases cs <;> rfl

theorem dot_sum : ∀ {a b x : List Int}, dot (sum a b) x = dot a x + dot b x
  | [], b, x => by simp [sum, dot]
  | a :: as, [], x => by cases x <;> simp [sum, dot]
  | a :: as, b :: bs, [] => by simp [dot]
  | a :: as, b :: bs, x :: xs => by
    simp only [sum, dot, dot_sum (a := as) (b := bs) (x := xs), Int.add_mul]; omega

theorem dot_mul {k : Int} : ∀ {a x : List Int}, dot (a.map (k * ·)) x = k * dot a x
  | [], x => by simp [dot]
  | a :: as, [] => by simp [dot]
  | a :: as, x :: xs => by
    simp only [List.map_cons, dot, dot_mul (a := as) (x := xs), Int.mul_add, Int.mul_assoc]

theorem dot_append : ∀ {cs x y : List Int}, dot cs (x ++ y) = dot (cs.take x.length) x + dot (cs.drop x.length) y
  | cs, [], y => by simp [dot_nil]
  | [], x :: xs, y => by simp [dot]
  | c :: cs, x :: xs, y => by simp [dot, dot_append (cs := cs) (x := xs) (y := y), Int.add_assoc]

theorem dot_zeros : ∀ {i : Nat} {x : List Int}, dot (List.replicate i 0) x = 0
  | 0, x => rfl
  | i + 1, [] => rfl
  | i + 1, x :: xs => by simp [List.replicate_succ, dot, dot_zeros (i := i) (x := xs)]

theorem dot_all_zero : ∀ {cs x : List Int}, cs.all (· = 0) = true → dot cs x = 0
  | [], x, _ => rfl
  | c :: cs, [], _ => rfl
  | c :: cs, x :: xs, h => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [dot, h.1, dot_all_zero (cs := cs) (x := xs) h.2]

theorem dot_var : ∀ {i : Nat} {x : List Int}, dot (List.replicate i 0 ++ [1]) x = x.getD i 0
  | 0, [] => rfl
  | 0, x :: xs => by simp [dot]
  | i + 1, [] => rfl
  | i + 1, x :: xs => by
    have h := dot_var (i := i) (x := xs)
    simp only [List.getD_eq_getElem?_getD] at h
    simp [List.replicate_succ, dot, h]

theorem at_add {a b : Lin} {x : List Int} : (a.add b).at x = a.at x + b.at x := by
  simp only [Lin.at, Lin.add, dot_sum]; omega

theorem at_mul {k : Int} {a : Lin} {x : List Int} : (a.mul k).at x = k * a.at x := by
  simp only [Lin.at, Lin.mul, dot_mul, Int.mul_add]

theorem at_sub {a b : Lin} {x : List Int} : (a.sub b).at x = a.at x - b.at x := by
  simp only [Lin.sub, at_add, at_mul]; omega

theorem at_var {i : Nat} {x : List Int} : (Lin.var i).at x = x.getD i 0 := by
  simp only [Lin.at, Lin.var, dot_var]; omega

def weigh : List Int → List Lin → Lin
  | c :: cs, e :: es => (e.mul c).add (weigh cs es)
  | _, _ => ⟨0, []⟩

theorem weigh_at {x : List Int} : ∀ {cs : List Int} {es : List Lin},
    (weigh cs es).at x = dot cs (es.map (·.at x))
  | [], es => by simp [weigh, Lin.at, dot]
  | c :: cs, [] => by simp [weigh, Lin.at, dot]
  | c :: cs, e :: es => by simp [weigh, at_add, at_mul, dot, weigh_at (cs := cs) (es := es)]

def subst (σ : List Lin) (e : Lin) : Lin :=
  (Lin.mk e.const (List.replicate σ.length 0 ++ e.coefs.drop σ.length)).add (weigh (e.coefs.take σ.length) σ)

theorem subst_at {σ : List Lin} {e : Lin} {x a : List Int} (hx : x.length = σ.length) :
    (subst σ e).at (x ++ a) = e.at (σ.map (·.at (x ++ a)) ++ a) := by
  have h1 : dot (List.replicate σ.length 0 ++ e.coefs.drop σ.length) (x ++ a) = dot (e.coefs.drop σ.length) a := by
    rw [dot_append]
    have h2 : (List.replicate σ.length (0 : Int) ++ e.coefs.drop σ.length).take x.length = List.replicate σ.length 0 := by
      rw [hx]; simp
    have h3 : (List.replicate σ.length (0 : Int) ++ e.coefs.drop σ.length).drop x.length = e.coefs.drop σ.length := by
      rw [hx]; simp
    rw [h2, h3, dot_zeros]; omega
  rw [subst, at_add, weigh_at]
  simp only [Lin.at]
  rw [h1, dot_append (x := σ.map _)]
  simp only [List.length_map]
  omega

inductive Code where
  | ret
  | trap
  | set (f : Nat) (e : Lin) (k : Code)
  | ask (e : Lin) (yes no : Code)
  | out (reachable : Bool) (k : Code)
deriving Repr

def Code.run : Code → Obj → List Int → Body
  | .ret, x, _ => .ret x
  | .trap, x, _ => .trap x
  | .set f e k, x, a => k.run (x.set f (e.at (x ++ a))) a
  | .ask e y n, x, a => if 0 ≤ e.at (x ++ a) then y.run x a else n.run x a
  | .out r k, x, a => .out x r (fun y => k.run y a)

inductive Why where
  | ret (ms : List (List Nat))
  | trap
  | set (k : Why)
  | ask (yes no : Why)
  | out (ms : List (List Nat)) (k : Why)
deriving Repr

def combine : List Nat → List Lin → Lin
  | m :: ms, e :: es => (e.mul m).add (combine ms es)
  | _, _ => ⟨0, []⟩

def proves (facts : List Lin) (ms : List Nat) (goal : Lin) : Bool :=
  let r := goal.sub (combine ms facts)
  0 ≤ r.const ∧ r.coefs.all (· = 0)

def provesAll (facts : List Lin) : List (List Nat) → List Lin → Bool
  | _, [] => true
  | m :: ms, g :: gs => proves facts m g && provesAll facts ms gs
  | [], _ :: _ => false

theorem combine_at {x : List Int} : ∀ {ms : List Nat} {es : List Lin}, (∀ e ∈ es, 0 ≤ e.at x) →
    0 ≤ (combine ms es).at x
  | [], es, _ => by simp [combine, Lin.at, dot]
  | m :: ms, [], _ => by simp [combine, Lin.at, dot]
  | m :: ms, e :: es, h => by
    rw [combine, at_add, at_mul]
    have h1 := combine_at (ms := ms) (fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    have h2 := Int.mul_nonneg (Int.natCast_nonneg m) (h e List.mem_cons_self)
    omega

theorem proves_at {facts : List Lin} {ms : List Nat} {goal : Lin} {x : List Int} (h : proves facts ms goal = true)
    (hf : ∀ e ∈ facts, 0 ≤ e.at x) : 0 ≤ goal.at x := by
  simp only [proves, decide_eq_true_eq] at h
  have h1 := combine_at (ms := ms) hf
  have h2 : (goal.sub (combine ms facts)).at x = (goal.sub (combine ms facts)).const := by
    rw [Lin.at, dot_all_zero h.2]; omega
  rw [at_sub] at h2
  omega

theorem provesAll_at {facts : List Lin} {x : List Int} (hf : ∀ e ∈ facts, 0 ≤ e.at x) :
    ∀ {ms : List (List Nat)} {gs : List Lin}, provesAll facts ms gs = true → ∀ g ∈ gs, 0 ≤ g.at x
  | _, [], _, g, hg => by cases hg
  | [], _ :: _, h, _, _ => by cases h
  | m :: ms, g :: gs, h, g', hg => by
    simp only [provesAll, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hg with rfl | hg
    · exact proves_at h.1 hf
    · exact provesAll_at hf h.2 g' hg

structure Shape where
  width : Nat
  rows : List Lin
deriving DecidableEq, Repr

def Shape.Holds (s : Shape) (x : Obj) : Prop := x.length = s.width ∧ ∀ r ∈ s.rows, 0 ≤ r.at x

def Shape.narrow (s : Shape) : Bool := s.rows.all (fun r => r.coefs.length ≤ s.width)

def start (w : Nat) : List Lin := (List.range w).map Lin.var

def argsOnly (w : Nat) (e : Lin) : Bool := (e.coefs.take w).all (· = 0)

def negated (e : Lin) : Lin := (Lin.mk (-1) []).sub e

def verify (s : Shape) : List Lin → List Lin → Code → Why → Bool
  | σ, facts, .ret, .ret ms => provesAll facts ms (s.rows.map (subst σ))
  | _, _, .trap, .trap => true
  | σ, facts, .set f e k, .set why => verify s (σ.set f (subst σ e)) facts k why
  | σ, facts, .ask e y n, .ask wy wn =>
    verify s σ (subst σ e :: facts) y wy && verify s σ (negated (subst σ e) :: facts) n wn
  | σ, facts, .out r k, .out ms why =>
    if r then
      provesAll facts ms (s.rows.map (subst σ)) &&
        verify s (start s.width) (s.rows ++ facts.filter (argsOnly s.width)) k why
    else verify s σ facts k why
  | _, _, _, _ => false

theorem start_at {x a : List Int} : (start x.length).map (·.at (x ++ a)) = x := by
  refine List.ext_getElem (by simp [start]) (fun i h1 h2 => ?_)
  simp only [start, List.getElem_map, List.getElem_range, at_var]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h2]
  simp [h2]

theorem narrow_at {s : Shape} (hn : s.narrow = true) {x a : List Int} (hx : x.length = s.width) :
    ∀ r ∈ s.rows, r.at (x ++ a) = r.at x := by
  intro r hr
  have h1 := List.all_eq_true.mp hn r hr
  simp only [decide_eq_true_eq] at h1
  simp only [Lin.at, dot_append]
  rw [List.take_of_length_le (by omega), List.drop_eq_nil_of_le (by omega)]
  simp [dot]

theorem argsOnly_at {w : Nat} {e : Lin} (h : argsOnly w e = true) {x y a : List Int} (hx : x.length = w)
    (hy : y.length = w) : e.at (x ++ a) = e.at (y ++ a) := by
  simp only [Lin.at, dot_append]
  rw [hx, hy, dot_all_zero (cs := e.coefs.take w) (x := x) h, dot_all_zero (cs := e.coefs.take w) (x := y) h]

theorem negated_at {e : Lin} {x : List Int} (h : ¬ 0 ≤ e.at x) : 0 ≤ (negated e).at x := by
  rw [negated, at_sub]
  simp only [Lin.at, dot] at h ⊢
  omega

theorem verify_right {s : Shape} (hn : s.narrow = true) {a : List Int} : ∀ {k : Code} {why : Why} {σ facts : List Lin}
    {x₀ x : List Int}, verify s σ facts k why = true → x₀.length = s.width → σ.length = s.width →
    x = σ.map (·.at (x₀ ++ a)) → (∀ e ∈ facts, 0 ≤ e.at (x₀ ++ a)) → Restores s.Holds (k.run x a) := by
  have final : ∀ {ms : List (List Nat)} {σ facts : List Lin} {x₀ : List Int},
      provesAll facts ms (s.rows.map (subst σ)) = true → x₀.length = s.width → σ.length = s.width →
      (∀ e ∈ facts, 0 ≤ e.at (x₀ ++ a)) → s.Holds (σ.map (·.at (x₀ ++ a))) := by
    intro ms σ facts x₀ h h₀ hσ hf
    refine ⟨by simp [hσ], fun r hr => ?_⟩
    have h1 := provesAll_at hf h _ (List.mem_map_of_mem hr)
    rw [subst_at (by omega), narrow_at hn (by simp [hσ]) r hr] at h1
    exact h1
  intro k
  induction k with
  | ret =>
    intro why σ facts x₀ x h h₀ hσ hx hf
    cases why <;> simp only [verify, Bool.false_eq_true] at h
    subst hx
    exact .ret (final h h₀ hσ hf)
  | trap => intros; exact .trap
  | set f e k ih =>
    intro why σ facts x₀ x h h₀ hσ hx hf
    cases why <;> simp only [verify, Bool.false_eq_true] at h
    refine ih h h₀ (by simp [hσ]) ?_ hf
    rw [List.map_set, subst_at (by omega), ← hx]
  | ask e y n ihy ihn =>
    intro why σ facts x₀ x h h₀ hσ hx hf
    cases why <;> simp only [verify, Bool.false_eq_true, Bool.and_eq_true] at h
    have he : (subst σ e).at (x₀ ++ a) = e.at (x ++ a) := by rw [subst_at (by omega), hx]
    unfold Code.run
    split
    · rename_i hc
      refine ihy h.1 h₀ hσ hx (fun e' he' => ?_)
      rcases List.mem_cons.mp he' with rfl | he'
      · rw [he]; exact hc
      · exact hf e' he'
    · rename_i hc
      refine ihn h.2 h₀ hσ hx (fun e' he' => ?_)
      rcases List.mem_cons.mp he' with rfl | he'
      · exact negated_at (by rw [he]; exact hc)
      · exact hf e' he'
  | out r k ih =>
    intro why σ facts x₀ x h h₀ hσ hx hf
    cases why <;> simp only [verify, Bool.false_eq_true] at h
    cases r with
    | false => exact .hidden (ih h h₀ hσ hx hf)
    | true =>
      simp only [ite_true, Bool.and_eq_true] at h
      refine .shared (hx ▸ final h.1 h₀ hσ hf) (fun y hy => ?_)
      refine ih h.2 hy.1 (by simp [start]) (by rw [← hy.1, start_at]) (fun e he => ?_)
      rcases List.mem_append.mp he with he | he
      · rw [narrow_at hn hy.1 e he]; exact hy.2 e he
      · obtain ⟨h1, h2⟩ := List.mem_filter.mp he
        rw [argsOnly_at h2 hy.1 h₀]; exact hf e h1

def untouched (s : Shape) (f : Nat) : Bool := s.rows.all (fun r => r.coefs.getD f 0 = 0)

theorem dot_set : ∀ {cs x : List Int} {f : Nat} {v : Int}, cs.getD f 0 = 0 → dot cs (x.set f v) = dot cs x
  | [], x, f, v, _ => by cases f <;> cases x <;> simp [dot]
  | c :: cs, [], f, v, _ => by simp
  | c :: cs, x :: xs, 0, v, h => by simp at h; simp [dot, h]
  | c :: cs, x :: xs, f + 1, v, h => by
    simp only [List.getD_cons_succ] at h
    simp [dot, dot_set (cs := cs) (x := xs) (v := v) h]

theorem untouched_holds {s : Shape} {f : Nat} (h : untouched s f = true) {x : Obj} {v : Int} (hx : s.Holds x) :
    s.Holds (x.set f v) := by
  refine ⟨by simp [hx.1], fun r hr => ?_⟩
  have h1 := List.all_eq_true.mp h r hr
  simp only [decide_eq_true_eq] at h1
  simp only [Lin.at, dot_set h1]
  exact hx.2 r hr

structure Coded where
  code : Code
  why : Why
  lends : List Nat := []

structure Decl where
  shape : Shape
  make : Coded
  methods : List Coded
  shown : List Nat := []

def built (w : Nat) (k : Code) (a : List Int) : Option Obj :=
  match k.run (List.replicate w 0) a with
  | .ret x => some x
  | _ => none

def Decl.type (d : Decl) : TypeDecl where
  make := built d.shape.width d.make.code
  methods := d.methods.map (fun m => { run := m.code.run, lends := m.lends })
  shown := d.shown

def Decl.ok (d : Decl) : Bool :=
  d.shape.narrow &&
  verify d.shape (List.replicate d.shape.width ⟨0, []⟩) [] d.make.code d.make.why &&
  d.methods.all (fun m =>
    verify d.shape (start d.shape.width) d.shape.rows m.code m.why && m.lends.all (untouched d.shape)) &&
  d.shown.all (untouched d.shape)

theorem rows_kept {d : Decl} (h : d.ok = true) : Kept d.type d.shape.Holds := by
  simp only [Decl.ok, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hn, hmake⟩, hms⟩, hshown⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a x hx
    have hr := verify_right (a := a) (x₀ := List.replicate d.shape.width 0) (x := List.replicate d.shape.width 0) hn hmake
      (by simp) (by simp) (by simp [Lin.at, dot]) (fun e he => by cases he)
    simp only [Decl.type, built] at hx
    split at hx
    · rename_i y hy
      rw [hy] at hr
      cases hx
      cases hr with
      | ret hx => exact hx
    · cases hx
  · intro m hm x a hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    have h1 := List.all_eq_true.mp hms c hc
    simp only [Bool.and_eq_true] at h1
    exact verify_right hn h1.1 hx.1 (by simp [start]) (by rw [← hx.1, start_at])
      (fun e he => by rw [narrow_at hn hx.1 e he]; exact hx.2 e he)
  · intro m hm f hf x v hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
    have h1 := List.all_eq_true.mp hms c hc
    simp only [Bool.and_eq_true] at h1
    exact untouched_holds (List.all_eq_true.mp h1.2 f hf) hx
  · intro f hf x v hx
    exact untouched_holds (List.all_eq_true.mp hshown f hf) hx

theorem rows_reach_clients {d : Decl} (h : d.ok = true) {s : Store} {o : Nat} {x : Obj}
    (hc : Client d.type (fun _ => False) (fun _ => none) (.go s)) (hx : s o = some x) : d.shape.Holds x :=
  method_sees_invariant (rows_kept h) hc hx

end Invariants.Rows

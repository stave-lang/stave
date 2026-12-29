import IrLoops.Block
set_option autoImplicit false

namespace Ir.Loops

open Tab Duo Arms

theorem write_same (cs : Cells) : ∀ (n m : Mem) (p x : Word), (n.byte x = m.byte x ∨ ∃ y < cs.length, x = p + BitVec.ofNat 64 y) →
    (n.write p cs).byte x = (m.write p cs).byte x := by
  induction cs with
  | nil =>
    intro n m p x h
    rcases h with h | ⟨y, h, _⟩
    · exact h
    · exact absurd h (Nat.not_lt_zero y)
  | cons c cs ih =>
    intro n m p x h
    refine ih _ _ (p + 1) x ?_
    simp only [Mem.poke_byte]
    rcases h with h | ⟨y, h1, h2⟩
    · left; rw [h]
    · cases y with
      | zero => left; rw [ite_eq_left (by rw [h2]; simp), ite_eq_left (by rw [h2]; simp)]
      | succ y =>
        right
        refine ⟨y, by simpa using h1, h2.trans ?_⟩
        rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 y)]; rfl

theorem laid_congr {to : Nat → Word} {cs ds : Nat → Cells} {m : Mem} : ∀ i, (∀ l < i, cs l = ds l) → laid to cs m i = laid to ds m i
  | 0, _ => rfl
  | i + 1, h => by
    show (laid to cs m i).write (to i) (cs i) = (laid to ds m i).write (to i) (ds i)
    rw [laid_congr i fun l hl => h l (Nat.lt_succ_of_lt hl), h i (Nat.lt_succ_self i)]

theorem laid_from {to : Nat → Word} {cs : Nat → Cells} {m : Mem} {s d : Nat} (len : ∀ l, (cs l).length = s) (x : Word) : ∀ c,
    (∀ i, d ≤ i → i < d + c → ∀ y < s, x ≠ to i + BitVec.ofNat 64 y) → (laid to cs m (d + c)).byte x = (laid to cs m d).byte x
  | 0, _ => rfl
  | c + 1, h => (Opt.write_byte _ _ _ _ (by rw [len]; exact h (d + c) (by omega) (by omega))).trans
      (laid_from len x c fun i h1 h2 => h i h1 (by omega))

theorem write_thread (cs : Cells) : ∀ (m : Mem) (p : Word), (m.write p cs).thread = m.thread := by
  induction cs with
  | nil => intro m p; rfl
  | cons c cs ih => intro m p; exact (ih _ _).trans (by cases c <;> rfl)

def join (d : Nat) (cs ds : Nat → Cells) (i : Nat) : Cells := if i < d then cs i else ds (i - d)

theorem cover {to : Nat → Word} {cs ds : Nat → Cells} {m n : Mem} {s l d e : Nat} (len : ∀ l, (cs l).length = s) (len' : ∀ l, (ds l).length = s)
    (h : (laid to cs m e).Less n) (h1 : d ≤ e) (h2 : e ≤ d + l) :
    (laid to (join d cs ds) m (d + l)).Less (laid (fun k => to (d + k)) ds n l) := by
  have main : ∀ j ≤ l, ∀ x b, (∀ i, d + j ≤ i → i < e → ∀ y < s, x ≠ to i + BitVec.ofNat 64 y) →
      (laid to (join d cs ds) m (d + j)).byte x = some b → (laid (fun k => to (d + k)) ds n j).byte x = some b := by
    intro j
    induction j with
    | zero =>
      intro _ x b hx hb
      refine h.1 x b ?_
      have e0 : e = d + (e - d) := by omega
      rw [e0, laid_from len x (e - d) fun i a1 a2 => hx i (by omega) (by omega)]
      rw [← hb]
      exact congrArg (fun m : Mem => m.byte x) (laid_congr d fun i hi => by unfold join; rw [ite_eq_left hi])
    | succ j ih =>
      intro hj x b hx hb
      have w : join d cs ds (d + j) = ds j := by unfold join; rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
      have hb : ((laid to (join d cs ds) m (d + j)).write (to (d + j)) (join d cs ds (d + j))).byte x = some b := hb
      show ((laid (fun k => to (d + k)) ds n j).write (to (d + j)) (ds j)).byte x = some b
      rw [w] at hb
      by_cases hy : ∃ y < (ds j).length, x = to (d + j) + BitVec.ofNat 64 y
      · rw [← hb]; exact (write_same _ _ _ _ _ (.inr hy)).symm
      · have out : ∀ y < (ds j).length, x ≠ to (d + j) + BitVec.ofNat 64 y := fun y h1 h2 => hy ⟨y, h1, h2⟩
        rw [Opt.write_byte _ _ _ _ out] at hb ⊢
        refine ih (by omega) x b (fun i a1 a2 y hy' => ?_) hb
        by_cases hi : i = d + j
        · rw [hi]; exact out y (by rw [len']; exact hy')
        · exact hx i (by omega) a2 y hy'
  refine ⟨fun x b hb => main l (Nat.le_refl _) x b (fun i a1 a2 => by omega) hb, ?_, ?_⟩
  · intro r hr
    rw [laid_live] at hr ⊢
    exact h.2.1 r (by rw [laid_live]; exact hr)
  · have t : ∀ (to : Nat → Word) (cs : Nat → Cells) (m : Mem) (i : Nat), (laid to cs m i).thread = m.thread := by
      intro to cs m i
      induction i with
      | zero => rfl
      | succ i ih => exact (write_thread _ _ _).trans ih
    rw [t, t, ← h.2.2, t]

inductive Row (F : Fixed) (T : Tables) (M : Module) (to : Word) (v : Val) (s l : Nat) : Frame → List Nat → Frame → Prop
  | nil {g : Frame} : Row F T M to v s l g [] g
  | cons {g g' : Frame} {b : Inst} {d : Nat} {ds : List Nat} (code : M.code g = some (.inl b)) (slot : b.op ≠ .slot)
      (act : ∀ m fill, act F T m fill b.op b.ty b.tys (b.args.map (opnd F T g.env)) =
        match storeLanes m s ((List.range' 0 l).map fun k => (some (to + BitVec.ofNat 64 ((d + k) * s)), v.lane s k)) with
        | .ok m => .val none m
        | .error e => .wrong e)
      (rest : Row F T M to v s l (g.after b.res none) ds g') : Row F T M to v s l g (d :: ds) g'

theorem row_slots {F : Fixed} {T : Tables} {M : Module} {to : Word} {v : Val} {s l : Nat} {g g' : Frame} {ds : List Nat}
    (h : Row F T M to v s l g ds g') : g'.slots = g.slots ∧ g'.dest = g.dest := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ _ _ ih => exact ih

def Tight (l : Nat) : Nat → List Nat → Nat → Prop
  | e, [], n => e = n
  | e, d :: ds, n => d ≤ e ∧ e ≤ d + l ∧ Tight l (d + l) ds n

theorem Tight.le {l : Nat} : ∀ {ds : List Nat} {e n : Nat}, Tight l e ds n → e ≤ n
  | [], _, _, h => Nat.le_of_eq h
  | _ :: _, _, _, h => Nat.le_trans h.2.1 (le h.2.2)

def more (T : Tables) (a : Aims) : Nat → Tab → Half → Nat → List Nat × Tab × Half × Nat
  | 0, tab, h, e => ([], tab, h, e)
  | n + 1, tab, h, e => match h.code with
    | some (.inl b) => match aims T tab h b (some a.idx) with
      | some c =>
        let d := (c.to.off - a.to.off) / a.cut.size
        if c.to = a.to.on (d * a.cut.size) ∧ c.val = a.val ∧ c.vec = a.vec ∧ d ≤ e ∧ e ≤ d + a.cut.lanes then
          let r := more T a n c.tab (Half.on c.out) (d + a.cut.lanes)
          (d :: r.1, r.2)
        else ([], tab, h, e)
      | none => ([], tab, h, e)
    | _ => ([], tab, h, e)

variable {F : Fixed} {T : Tables} {M : Module}

theorem CutOk.same {t : Ty} {a b : Cut} (h : CutOk T.types t a) (k : CutOk T.types t b) : a.lanes = b.lanes ∧ a.size = b.size := by
  have k0 := h.key.symm.trans k.key
  have e : a.elem = b.elem ∧ a.lanes = b.lanes := by injection k0 with h1 h2; exact ⟨h1, h2⟩
  exact ⟨e.2, by rw [← h.size, ← k.size, e.1]⟩

theorem more_spec (hT : M.tab = T) {a : Aims} {to : Word} {v : Val} (cut : CutOk T.types a.vec a.cut) :
    ∀ (n : Nat) (tab : Tab) (φ : Nat → Val) (h : Half) (g : Frame) (e : Nat), Fit F T tab φ → HalfOk F T M tab.size φ h g →
      a.to.upto tab.size = true → a.idx.upto tab.size = true → a.val.upto tab.size = true →
      a.to.word F T φ = to → a.val.eval F T φ = v → 0 ≤ (a.idx.eval F T φ).toInt →
      ∃ ψ g', Moved F T M tab φ h (more T a n tab h e).2.1 (more T a n tab h e).2.2.1 g' ψ ∧
        Row F T M to v a.cut.size a.cut.lanes g (more T a n tab h e).1 g' ∧
        Tight a.cut.lanes e (more T a n tab h e).1 (more T a n tab h e).2.2.2 := by
  intro n
  induction n with
  | zero => intro tab φ h g e ht o _ _ _ _ _ _; exact ⟨φ, g, ⟨ht, fun _ _ => rfl, Nat.le_refl _, o, rfl, rfl⟩, .nil, rfl⟩
  | succ n ih =>
    intro tab φ h g e ht o u1 u2 u3 e1 e2 e3
    have stop : ∃ ψ g', Moved F T M tab φ h tab h g' ψ ∧ Row F T M to v a.cut.size a.cut.lanes g [] g' ∧ Tight a.cut.lanes e [] e :=
      ⟨φ, g, ⟨ht, fun _ _ => rfl, Nat.le_refl _, o, rfl, rfl⟩, .nil, rfl⟩
    unfold more
    split
    · rename_i b hb
      split
      · rename_i c hc
        dsimp only
        split
        · rename_i k
          obtain ⟨k1, k2, k3, k4, k5⟩ := k
          obtain ⟨ψ, A⟩ := aims_spec ht o hT (fun h => by cases h) (fun i hi => by cases hi; exact ⟨u2, e3⟩) hb hc
          have ag := A.moved.agree
          have sz := A.moved.size
          have cu := A.cut
          rw [k3] at cu
          obtain ⟨c1, c2⟩ := cu.same cut
          have w1 : a.to.word F T ψ = to := (Addr.congr ag u1).symm.trans e1
          have w2 : a.val.eval F T ψ = v := (Tm.eval_congr ag _ u3).symm.trans e2
          obtain ⟨χ, g', m2, r2, t2⟩ := ih c.tab ψ (Half.on c.out) _ (((c.to.off - a.to.off) / a.cut.size) + a.cut.lanes) A.moved.fit A.moved.half
            (Addr.upto_mono sz u1) (Tab.upto_mono sz _ u2) (Tab.upto_mono sz _ u3) w1 w2
            (by rw [← Tm.eval_congr ag _ u2]; exact e3)
          refine ⟨χ, g', A.moved.trans m2, .cons (o.code.trans hb) A.slot (fun m fill => ?_) r2, k4, k5, t2⟩
          rw [A.act m fill, c1, c2, k2, w2]
          have : ∀ k, c.to.word F T ψ + BitVec.ofNat 64 (k * a.cut.size) =
              to + BitVec.ofNat 64 (((c.to.off - a.to.off) / a.cut.size + k) * a.cut.size) := fun k => by
            rw [congrArg (Addr.word F T ψ) k1, Addr.on_word, w1, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_mul]
          simp only [this]
          split <;> (rename_i h; rw [h])
        · exact stop
      · exact stop
    · exact stop

section
variable {K : Duo} {k : Nat} {g g' : Frame} {ts : List Frame} {m m1 : Mem} {to : Word} {v : Val} {s l N : Nat} {S : State} {i o : Bool}

theorem row_walk (H : K.Sane)
    (main : ∀ cs : Nat → Cells, (∀ i < N, ∃ j < l, cs i = fit s (cells (v.lane s j))) → WrongBy K.W K.A S [] ∨
      ((∀ i < N, m.reach (to + BitVec.ofNat 64 (i * s)) s true = none) ∧ ∃ x, Plus K.W K.A S x ∧
        ∀ m2, (laid (fun i => to + BitVec.ofNat 64 (i * s)) cs m N).Less m2 → m2.live = m.live → Reached K.W K.B ⟨g' :: ts, m2⟩ →
          Walk K.W K.A K.B K.Cut k true true x ⟨g' :: ts, m2⟩)) :
    ∀ {ds : List Nat} {g : Frame}, Row K.W.toFixed K.A.tab K.B to v s l g ds g' → ∀ {i o : Bool} {e : Nat} {m1 : Mem} (cs : Nat → Cells),
      Tight l e ds N → (∀ i, (cs i).length = s) → (∀ i < e, ∃ j < l, cs i = fit s (cells (v.lane s j))) → (laid (fun i => to + BitVec.ofNat 64 (i * s)) cs m e).Less m1 →
      m1.live = m.live → Reached K.W K.B ⟨g :: ts, m1⟩ → (o = true ∨ ds ≠ []) →
      Walk K.W K.A K.B K.Cut (k + 1 + ds.length) i o S ⟨g :: ts, m1⟩ := by
  intro ds g R
  induction R with
  | nil =>
    intro i o e m1 cs ht len hc hm live hr ho
    rcases ho with rfl | ho
    · cases ht
      rcases main cs hc with hw | ⟨_, x, plus, next⟩
      · exact .inr (.inl hw)
      · exact .inr (.inr (.inl ⟨x, plus, next m1 hm live hr⟩))
    · exact absurd rfl ho
  | @cons g g2 b d ds code slot act rest ih =>
    intro i o e m1 cs ht len hc hm live hr ho
    obtain ⟨t1, t2, t3⟩ := ht
    have hO := fun c => step_act (F := K.W.toFixed) (c := c) (ss := ts) (n := m1) code slot
    rw [← H.tab] at hO
    simp only [act] at hO
    rcases store_row (to := fun k => to + BitVec.ofNat 64 ((d + k) * s)) (bs := fun k => v.lane s k) (m := m1) (w := s) l 0 with ⟨_, h2⟩ | ⟨⟨j, _, h1, h2⟩, er, h3⟩
    · simp only [laid] at h2
      simp only [h2, Nat.zero_add] at hO
      refine .inr (.inr (.inr ⟨fun {c t'} e' => ?_, fun {c _} e' => ?_, fun {c _ _ _} e' => ?_⟩))
      · have st := e'
        rw [hO c] at e'
        cases e'
        refine ih main (join d cs fun k => fit s (cells (v.lane s k))) t3 (fun i => ?_) (fun i hi => ?_)
          (cover (to := fun i => to + BitVec.ofNat 64 (i * s)) len (fun i => fit_length _ _) hm t1 t2) ((laid_live _ _ _ _).trans live)
          (hr.step (.silent st)) (.inl rfl)
        · unfold join
          split
          · exact len i
          · exact fit_length _ _
        · unfold join
          split
          · rename_i h; exact hc i (by omega)
          · exact ⟨i - d, by omega, rfl⟩
      · rw [hO c] at e'; cases e'
      · rw [hO c] at e'; cases e'
    · simp only [laid] at h3
      simp only [h3] at hO
      refine .inr (.inr (.inr ⟨fun {c t'} e' => ?_, fun {c _} e' => ?_, fun {c _ _ _} e' => ?_⟩))
      · rw [hO c] at e'; cases e'
      · rcases main (fun _ => fit s (cells (v.lane s 0))) (fun i _ => ⟨0, by omega, rfl⟩) with hw | ⟨all, _⟩
        · exact .inr hw
        · have lt : d + j < N := Nat.lt_of_lt_of_le (by omega) t3.le
          exact absurd ((reach_live live _ _ _).trans (all (d + j) lt)) h2
      · rw [hO c] at e'; cases e'
end

end Ir.Loops

import IrWf.Move
set_option autoImplicit false

namespace Ir.Wf

variable {M : Module} {r : Array Nat}

def retOf (M : Module) (f : FnId) : Option Ty := (M.head? f).bind (·.ret)

def Below (M : Module) (r : Array Nat) : FnId → Dest → List Frame → Prop
  | _, _, [] => True
  | f, d, g :: tl => Nonempty (In M r g d (retOf M f)) ∧ Below M r g.fn g.dest tl

structure Inv (M : Module) (r : Array Nat) (s : State) : Prop where
  mem : s.mem.Ok
  top : ∃ fr tl, s.frames = fr :: tl ∧ Nonempty (In M r fr .none none) ∧ Below M r fr.fn fr.dest tl

def Next (M : Module) (r : Array Nat) : Out → Prop
  | .next s => Inv M r s
  | .ask _ _ k => ∀ a m, m.Ok → Inv M r (k a m)
  | .fin e => e ≠ .wrong .stuck
  | .noChoice => True

theorem takes_ok {T : Types} : ∀ {ps : List Ty} {as : List Val}, takes T ps as = true →
    ∀ (i : Nat) t v, ps[i]? = some t → as[i]? = some v → T.ok t v
  | p :: ps, a :: as, h, i, t, v, h1, h2 => by
    simp only [takes, Bool.and_eq_true] at h
    cases i with
    | zero => cases h1; cases h2; exact h.1
    | succ i => exact takes_ok h.2 i t v h1 h2

theorem front_length {α : Type} {q : α → Bool} : ∀ {l : List α} {p : Nat}, (∀ j, j ≤ p → ∃ x, l[j]? = some x ∧ q x = true) →
    p < (l.takeWhile q).length
  | [], p, h => by obtain ⟨x, hx, _⟩ := h 0 (Nat.zero_le _); cases hx
  | a :: l, p, h => by
    obtain ⟨x, hx, hq⟩ := h 0 (Nat.zero_le _)
    cases hx
    rw [List.takeWhile_cons, hq]
    cases p with
    | zero => simp
    | succ p =>
      have := front_length (l := l) (p := p) fun j hj => h (j + 1) (by omega)
      simp only [ite_true, List.length_cons]
      omega

variable {fr : Frame} {tl : List Frame} {m : Mem} {F : Fixed} {c : Choice}

theorem slot_next (I : In M r fr .none none) (hb : Below M r fr.fn fr.dest tl) (hm : m.Ok) {i : Inst}
    (hi : I.k.insts[fr.pos]? = some i) (hs : i.op = .slot) : Next M r (stepInst F M c fr tl m i) := by
  obtain ⟨_, h2, h3⟩ := I.inst hi
  obtain ⟨h4, h5⟩ := h3 hs
  have hk : I.H.bs[0]? = some I.k := by rw [← h4]; exact I.hk
  have hl : fr.pos < fr.slots.length := by
    rw [I.slots _ hk, slotLays, List.length_map]
    refine front_length fun j hj => ?_
    by_cases e : j = fr.pos
    · subst e; exact ⟨i, by simpa using hi, by simp [hs]⟩
    · have hj : j < I.k.insts.size := by have := pos_lt hi; omega
      refine ⟨I.k.insts[j], by simp [hj], ?_⟩
      simp [h5 j _ (by omega) (Array.getElem?_eq_getElem hj)]
  unfold stepInst
  rw [ite_eq_left hs, List.getElem?_eq_getElem hl]
  refine ⟨hm, _, tl, rfl, I.after hi fun t ht => ⟨_, rfl, ?_⟩, hb⟩
  rcases result_cases (inst_result h2).2 with ⟨u, h6, _, h7⟩ | ⟨h6, _⟩
  · rw [ht] at h6
    cases h6
    rw [hs] at h7
    rcases h7 with h7 | ⟨_, h7⟩
    · cases h7
    · exact addr_ok (need_ok.mp h7) _
  · rw [ht] at h6; cases h6

theorem act_next (C : Checked M r) (I : In M r fr .none none) (hb : Below M r fr.fn fr.dest tl) (hm : m.Ok) {i : Inst}
    (hi : I.k.insts[fr.pos]? = some i) (hs : i.op ≠ .slot) : Next M r (stepInst F M c fr tl m i) := by
  unfold stepInst
  rw [ite_eq_right hs]
  have fair := act_fair C I (F := F) (fill := c.fill) (m := m) hi hs
  have answered : ∀ a m', m'.Ok → Inv M r ⟨fr.after i.res (answer M.tab.types i.ty a) :: tl, m'⟩ := by
    intro a m' hm'
    refine ⟨hm', _, tl, rfl, I.after hi fun t ht => ?_, hb⟩
    rcases result_cases (inst_result (I.inst hi).2.1).2 with ⟨u, h6, h7, _⟩ | ⟨h6, _⟩
    · rw [ht] at h6
      cases h6
      exact ⟨_, by rw [ht]; rfl, load_ok C.sane h7 _⟩
    · rw [ht] at h6; cases h6
  cases ha : act F M.tab m c.fill i.op i.ty i.tys (i.args.map (Ir.opnd F M.tab fr.env)) with
  | val v m' =>
    rw [ha] at fair
    exact ⟨act_ok F M.tab hm _ _ _ _ _ ha, _, tl, rfl, I.after hi fair, hb⟩
  | trap k => exact fun e => by cases e
  | wrong w => rw [ha] at fair; exact fun e => by cases e; exact fair rfl
  | ask o as => exact answered
  | call q as st =>
    rw [ha] at fair
    unfold stepAct
    dsimp only
    split
    · exact fun e => by cases e
    · split
      · exact fun e => by cases e
      · rename_i g hg
        split
        · exact answered
        · rename_i bs hbs
          split
          · rename_i hf
            cases he : enter M c q as (dest i.res st) m with
            | go fr' m' =>
              obtain ⟨b, h1, h2, h3, h4, h5⟩ := enter_go he
              obtain ⟨h6, h7, _⟩ := place_some h3
              obtain ⟨H⟩ := C.home q (by unfold Module.body?; rw [hg]; simp [hbs])
              have hh : H.h = g.head := by
                have := H.head
                unfold Module.head? at this
                rw [hg] at this
                exact (Option.some.inj this).symm
              unfold Head.fits at hf
              rw [Bool.and_eq_true] at hf
              rw [h4, h5]
              refine ⟨Mem.open_ok hm h6 h7, _, _, rfl, In.start H h1 h2 h6.get.1.symm (by rw [hh]; exact takes_ok hf.1),
                I.wait hi fair fun t ht => ?_, hb⟩
              have : retOf M q = g.head.ret := by unfold retOf Module.head?; rw [hg]; rfl
              rw [this]
              have := hf.2
              rw [ht] at this
              simpa using this
            | noRoom => trivial
            | bad => exact fun e => by cases e
          · exact fun e => by cases e

theorem jump_next (I : In M r fr .none none) (hb : Below M r fr.fn fr.dest tl) (hm : m.Ok) (hp : fr.pos = I.k.insts.size)
    {g : Target} (he : g.blk ∈ I.k.term.succs) (hg : target M.tab.types I.H.N I.H.bs g = true)
    (hu : ∀ v ∈ g.uses, (fr.env[v]?).isSome = true) : Next M r (jump F M fr tl m g) := by
  obtain ⟨b, h1, h2⟩ := I.goto (F := F) he hg hp hu
  unfold jump
  rw [h1]
  exact ⟨hm, _, tl, rfl, h2, hb⟩

theorem term_next (I : In M r fr .none none) (hb : Below M r fr.fn fr.dest tl) (hm : m.Ok) (hp : fr.pos = I.k.insts.size) :
    Next M r (stepTerm F M fr tl m I.k.term) := by
  obtain ⟨_, h1, h2⟩ := I.parts
  have hu := I.has (by rw [hp]) h1
  have go := fun g => jump_next (F := F) I hb hm hp (g := g)
  cases ht : I.k.term with
  | unreachable => exact fun e => by cases e
  | br g =>
    rw [ht] at h2 hu
    exact go g (by rw [ht]; simp [Term.succs]) (need_ok.mp h2) hu
  | cbr c g h =>
    rw [ht] at h2 hu
    simp only [term, say_bind, need_ok, Bool.and_eq_true] at h2
    unfold stepTerm
    dsimp only
    split
    · exact go g (by rw [ht]; simp [Term.succs]) h2.2.1 fun v hv => hu v (by simp [Term.uses, hv])
    · exact go h (by rw [ht]; simp [Term.succs]) h2.2.2 fun v hv => hu v (by simp [Term.uses, hv])
  | switch c cs d =>
    rw [ht] at h2 hu
    simp only [term, say_bind, need_ok, Bool.and_eq_true, List.all_eq_true] at h2
    unfold stepTerm
    dsimp only
    cases hf : cs.find? (·.1 == (Ir.opnd F M.tab fr.env c).toInt) with
    | none => exact go d (by rw [ht]; simp [Term.succs]) h2.2.2.2 fun v hv => hu v (by simp [Term.uses, hv])
    | some x =>
      have hx := List.mem_of_find?_eq_some hf
      refine go x.2 ?_ (h2.2.2.1 x hx) fun v hv => hu v ?_
      · rw [ht]
        simp only [Term.succs, List.mem_append, List.mem_map]
        exact .inl ⟨x, hx, rfl⟩
      · simp only [Term.uses, List.mem_append, List.mem_flatMap]
        exact .inl (.inr ⟨x, hx, hv⟩)
  | ret o =>
    rw [ht] at h2 hu
    unfold stepTerm
    dsimp only
    cases tl with
    | nil => exact fun e => by cases e
    | cons g tl =>
      obtain ⟨⟨J⟩, h3⟩ := hb
      refine ⟨Mem.close_ok hm _, _, tl, rfl, J.gave fun t hr => ?_, h3⟩
      have h2 := need_ok.mp h2
      unfold retOf at hr
      rw [I.H.head] at hr
      simp only [Option.bind_some] at hr
      rw [hr] at h2
      cases o with
      | none => cases h2
      | some a => exact ⟨_, rfl, opnd_ok I h2 fun v hv => hu v (by simpa [Term.uses] using hv)⟩

theorem step_next (C : Checked M r) {s : State} (h : Inv M r s) : Next M r (step F M c s) := by
  obtain ⟨hm, fr, tl, hs, ⟨I⟩, hb⟩ := h
  unfold step
  rw [hs]
  dsimp only
  rw [I.H.block, I.hk]
  dsimp only
  split
  · rename_i i hi
    by_cases e : i.op = .slot
    · exact slot_next I hb hm hi e
    · exact act_next C I hb hm hi e
  · rename_i hi
    have hp : fr.pos = I.k.insts.size := by have := Array.getElem?_eq_none_iff.mp hi; have := I.le; omega
    exact term_next I hb hm hp

theorem start_inv (C : Checked M r) {f : FnId} {as : List Val} {t : State} (ha : ArgsOk M f as) (hm : m.Ok)
    (h : start M c f as m = some t) : Inv M r t := by
  unfold start at h
  cases he : enter M c f as .none m with
  | noRoom => rw [he] at h; cases h
  | bad => rw [he] at h; cases h
  | go fr m' =>
    rw [he] at h
    cases h
    obtain ⟨b, h1, h2, h3, h4, h5⟩ := enter_go he
    obtain ⟨h6, h7, _⟩ := place_some h3
    obtain ⟨H⟩ := C.home f (by
      unfold Module.block? at h1
      cases e : M.body? f with
      | none => rw [e] at h1; cases h1
      | some _ => rfl)
    obtain ⟨hd, h8, _, h9⟩ := ha
    have hh : H.h = hd := Option.some.inj (H.head.symm.trans h8)
    rw [h4, h5]
    exact ⟨Mem.open_ok hm h6 h7, _, _, rfl, In.start H h1 h2 h6.get.1.symm (by rw [hh]; exact h9), trivial⟩

theorem runs_inv (C : Checked M r) {W : World} {s t : State} {tr : List Event} (h : Inv M r s) (k : Runs W M s tr t) :
    Inv M r t := by
  induction k with
  | here => exact h
  | more a _ ih =>
    refine ih ?_
    cases a with
    | silent e => exact show Next M r (.next _) from e ▸ step_next C h
    | outside e o => exact (show Next M r (.ask _ _ _) from e ▸ step_next C h) _ _ (W.ok o h.mem)

theorem fine {M : Module} (h : check M = .ok ()) (W : World) : Fine W M := by
  obtain ⟨r, C⟩ := checked_of h
  intro f as m c t tr t' ha hm hs hr
  obtain ⟨h1, fr, tl, h2, ⟨I⟩, _⟩ := runs_inv C (start_inv C ha hm hs) hr
  refine ⟨h1, fun g hg => ?_⟩
  rw [h2] at hg
  cases hg
  exact I.fine

theorem never_stuck {M : Module} (h : check M = .ok ()) (W : World) {f : FnId} {as : List Val} {m : Mem} {c : Choice}
    {t : State} {tr : List Event} (ha : ArgsOk M f as) (hm : m.Ok) (hs : start M c f as m = some t) :
    ¬ Ends W M t tr (.wrong .stuck) := by
  obtain ⟨r, C⟩ := checked_of h
  rintro ⟨s, c', hr, he⟩
  have := step_next (F := W.toFixed) (c := c') C (runs_inv C (start_inv C ha hm hs) hr)
  rw [he] at this
  exact this rfl

theorem starts {M : Module} (h : check M = .ok ()) {f : FnId} {k : Block} {as : List Val} {m : Mem} {ws : List Word}
    (ha : ArgsOk M f as) (hb : M.block? f 0 = some k) (hp : (place (slotLays M.tab.types k) ws m.live).isSome = true) (fill : Raw) :
    ∃ t, start M ⟨false, ws, fill⟩ f as m = some t := by
  obtain ⟨r, C⟩ := checked_of h
  exact Module.starts_of_flaw C.flaw ha hb hp fill

end Ir.Wf

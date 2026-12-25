import IrCode.Must
set_option autoImplicit false

namespace Ir.Code

abbrev Names := List (Vid × Val)

def Names.val : Names → Vid → Val
  | [], _ => .int 0
  | (w, x) :: e, v => if w = v then x else Names.val e v

def Names.opnd (F : Fixed) (B : Tables) (e : Names) : Opnd → Val
  | .val v => e.val v
  | o => Ir.opnd F B ∅ o

def Names.set (e : Names) (d : Option Vid) (v : Option Val) : Names :=
  match d, v with | some r, some v => (r, v) :: e | _, _ => e

def Names.give (e : Names) (d : Option Vid) (v : Option Val) : Names :=
  match d with | some r => (r, v.getD (.int 0)) :: e | none => e

def Names.bind : List (Vid × Ty) → List Val → Names → Names
  | p :: ps, v :: vs, e => Names.bind ps vs ((p.1, v) :: e)
  | _, _, e => e

abbrev Post := Option Val → Mem → Prop
abbrev Calls := Option Ty → FnId → List Val → Mem → Post → Prop

def wpAct (call : FnId → List Val → Mem → Post → Prop) (m : Mem) (k : Names → Mem → Prop) (e : Names) (r : Option Vid) : Act → Prop
  | .val v n => k (e.set r v) n
  | .call f as false => call f as m fun v n => k (e.give r v) n
  | _ => False

def wpInsts (F : Fixed) (B : Tables) (call : Calls) (last : Names → Mem → Prop) : List Inst → Names → Mem → Prop
  | [], e, m => last e m
  | i :: is, e, m => i.op ≠ .slot ∧ ∀ fill, wpAct (call i.ty) m (wpInsts F B call last is) e i.res
      (act F B m fill i.op i.ty i.tys (i.args.map (e.opnd F B)))

def wpTerm (F : Fixed) (B : Tables) (go : Bid → List Val → Names → Mem → Prop) (Q : Post) : Term → Names → Mem → Prop
  | .br t, e, m => go t.blk (t.args.map (e.opnd F B)) e m
  | .cbr c t f, e, m => ((e.opnd F B c).isTrue = true → go t.blk (t.args.map (e.opnd F B)) e m) ∧
      ((e.opnd F B c).isTrue = false → go f.blk (f.args.map (e.opnd F B)) e m)
  | .ret o, e, m => Q (o.map (e.opnd F B)) m
  | _, _, _ => False

def blockAt (bs : List Block) (b : Bid) : Option Block := bs[b]?

def wpOpen (F : Fixed) (B : Tables) (call : Calls) (go : Bid → List Val → Names → Mem → Prop) (Q : Post) (e : Names) (m : Mem)
    (as : List Val) : Option Block → Prop
  | none => False
  | some x => wpInsts F B call (wpTerm F B go Q x.term) x.insts.toList (Names.bind x.params as e) m

def wpBlock (F : Fixed) (B : Tables) (call : Calls) (Q : Post) (bs : List Block) :
    Nat → Bid → List Val → Names → Mem → Prop
  | 0, _, _, _, _ => False
  | n + 1, b, as, e, m => wpOpen F B call (wpBlock F B call Q bs n) Q e m as (blockAt bs b)

def Agree (env : Env) (e : Names) : Prop := ∀ v, env.val v = e.val v

theorem Agree.insert {env : Env} {e : Names} (h : Agree env e) (r : Vid) (x : Val) : Agree (env.insert r x) ((r, x) :: e) := by
  intro v
  simp only [Env.val, Names.val, Std.TreeMap.getD_insert, Nat.compare_eq_eq]
  split
  · rfl
  · exact h v

theorem Agree.set {env : Env} {e : Names} (h : Agree env e) (d : Option Vid) (v : Option Val) : Agree (env.set d v) (e.set d v) := by
  cases d <;> cases v <;> first | exact h | exact h.insert _ _

theorem Agree.give {env : Env} {e : Names} (h : Agree env e) (d : Option Vid) (v : Option Val) :
    Agree (Ir.give env (dest d false) v) (e.give d v) := by
  cases d with
  | none => exact h
  | some r => exact h.insert _ _

theorem Agree.bind : ∀ {ps : List (Vid × Ty)} {as : List Val} {env : Env} {e : Names}, Agree env e →
    Agree (Ir.bind ps as env) (Names.bind ps as e)
  | [], _, _, _, h => h
  | _ :: _, [], _, _, h => h
  | p :: ps, a :: as, env, e, h => by
    have := Agree.bind (ps := ps) (as := as) (h.insert p.1 a)
    simpa [Ir.bind, Names.bind] using this

theorem Agree.opnd {env : Env} {e : Names} (h : Agree env e) (F : Fixed) (B : Tables) (o : Opnd) :
    Ir.opnd F B env o = e.opnd F B o := by
  cases o <;> first | exact h _ | rfl

theorem Agree.opnds {env : Env} {e : Names} (h : Agree env e) (F : Fixed) (B : Tables) :
    Ir.opnd F B env = e.opnd F B := funext (h.opnd F B)

theorem close_nil (m : Mem) : m.close [] = m := by
  have := congrFun (congrFun Mem.close_quick m) []
  exact this

def Callee (W : World) (M : Module) (ty : Option Ty) (f : FnId) (as : List Val) (m : Mem) (K : Post) : Prop :=
  (∃ g bs, M.fn? f = some g ∧ g.body = some bs ∧ g.head.fits M.tab.types as ty = true) ∧ Spec W M f as m K

structure At (f : FnId) (b : Bid) (d : Dest) (p : Nat) (e : Names) (fr : Frame) : Prop where
  fn : fr.fn = f
  blk : fr.blk = b
  pos : fr.pos = p
  dest : fr.dest = d
  slots : fr.slots = []
  env : Agree fr.env e

section
variable {W : World} {M : Module} {f : FnId} {b : Bid} {d : Dest} {x : Block} {Q : Post} {rest : List Frame}

theorem wpInsts_must (hx : M.block? f b = some x) {K : Names → Mem → Prop}
    (last : ∀ fr e m, At f b d x.insts.size e fr → K e m → Must W M (Back W M rest d Q) ⟨fr :: rest, m⟩) :
    ∀ (is : List Inst) (p : Nat) (fr : Frame) (e : Names) (m : Mem), x.insts.toList.drop p = is → p ≤ x.insts.size →
      At f b d p e fr → wpInsts W.toFixed M.tab (Callee W M) K is e m → Must W M (Back W M rest d Q) ⟨fr :: rest, m⟩
  | [], p, fr, e, m, hd, hp, ha, h => by
    have : p = x.insts.size := by
      have := congrArg List.length hd
      simp only [List.length_drop, Array.length_toList, List.length_nil] at this
      omega
    exact last fr e m (this ▸ ha) h
  | i :: is, p, fr, e, m, hd, hp, ha, h => by
    have hi : x.insts[p]? = some i := by
      have := congrArg (·[0]?) hd
      simpa using this
    have lt : p < x.insts.size := (Array.getElem?_eq_some_iff.mp hi).1
    have hd' : x.insts.toList.drop (p + 1) = is := by
      rw [← List.drop_drop, hd]; rfl
    obtain ⟨hs, h⟩ := h
    have run : ∀ c, step W.toFixed M c ⟨fr :: rest, m⟩ = stepAct M c fr rest m i
        (act W.toFixed M.tab m c.fill i.op i.ty i.tys (i.args.map (e.opnd W.toFixed M.tab))) := by
      intro c
      unfold step
      dsimp only
      rw [ha.fn, ha.blk, hx]
      dsimp only
      rw [ha.pos, hi]
      dsimp only
      unfold stepInst
      rw [ite_eq_right hs, ha.env.opnds]
    have next := fun fr e m => wpInsts_must hx last is (p + 1) fr e m hd' lt
    have one : ∀ c, (step W.toFixed M c ⟨fr :: rest, m⟩).Calm ∧
        ∀ s', step W.toFixed M c ⟨fr :: rest, m⟩ = .next s' → Must W M (Back W M rest d Q) s' := by
      intro c
      have h := h c.fill
      rw [run]
      generalize act W.toFixed M.tab m c.fill i.op i.ty i.tys (i.args.map (e.opnd W.toFixed M.tab)) = a at h
      cases a with
      | val v n =>
        refine ⟨.inr (.inr ⟨_, rfl⟩), fun s' e' => ?_⟩
        cases e'
        exact next _ _ _ ⟨ha.fn, ha.blk, by simp only [Frame.after, ha.pos], ha.dest, ha.slots, ha.env.set _ _⟩ h
      | call g as st =>
        cases st with
        | true => cases h
        | false =>
          obtain ⟨⟨g', bs, h1, h2, h3⟩, h4⟩ := h
          unfold stepAct
          dsimp only
          by_cases ho : c.overflow = true
          · rw [ite_eq_left ho]
            exact ⟨.inr (.inl ⟨_, rfl⟩), fun _ e' => by cases e'⟩
          · rw [ite_eq_right ho, h1]
            dsimp only
            rw [h2]
            dsimp only
            rw [ite_eq_left (by simpa [wants] using h3)]
            cases he : enter M c g as (dest i.res false) m with
            | bad => exact absurd he (h4.good _ _)
            | noRoom => exact ⟨.inl rfl, fun _ e' => by cases e'⟩
            | go fr' n =>
              refine ⟨.inr (.inr ⟨_, rfl⟩), fun s' e' => ?_⟩
              cases e'
              refine (h4.runs c _ fr' n (fr.after none none :: rest) he).then ?_
              rintro ⟨_, mem⟩ ⟨fr'', b', o, rfl, hdest, hb, hi', ht, hK⟩
              refine .one (s' := ⟨{ fr.after none none with env := Ir.give (fr.after none none).env fr''.dest (o.map (Ir.opnd W.toFixed M.tab fr''.env)) } :: rest, mem.close fr''.slots⟩) ?_ ?_
              · intro c
                unfold step
                dsimp only
                rw [hb]
                dsimp only
                rw [hi', ht]
                rfl
              · refine next _ _ _ ⟨ha.fn, ha.blk, by simp only [Frame.after, ha.pos], ha.dest, ha.slots, ?_⟩ hK
                rw [hdest]
                exact ha.env.give _ _
      | trap k => cases h
      | wrong w => cases h
      | ask o as => cases h
    by_cases hn : ∃ c s', step W.toFixed M c ⟨fr :: rest, m⟩ = .next s'
    · exact .more hn (fun c => (one c).1) fun c => (one c).2
    · exfalso
      have h := h fun _ => 0
      cases hact : act W.toFixed M.tab m (fun _ => 0) i.op i.ty i.tys (i.args.map (e.opnd W.toFixed M.tab)) with
      | val v n => exact hn ⟨⟨false, [], fun _ => 0⟩, _, by rw [run, hact]; rfl⟩
      | trap k => rw [hact] at h; cases h
      | wrong w => rw [hact] at h; cases h
      | ask o as => rw [hact] at h; cases h
      | call g as st =>
        rw [hact] at h
        cases st with
        | true => cases h
        | false =>
          obtain ⟨⟨g', bs, h1, h2, h3⟩, h4⟩ := h
          obtain ⟨c, hc⟩ := h4.enters
          obtain ⟨fr', n, hc⟩ := hc (dest i.res false)
          refine hn ⟨⟨false, c.slots, fun _ => 0⟩, ⟨fr' :: fr.after none none :: rest, n⟩, ?_⟩
          rw [run, hact]
          unfold stepAct
          dsimp only
          rw [ite_eq_right Bool.false_ne_true, h1]
          dsimp only
          rw [h2]
          dsimp only
          rw [ite_eq_left (by simpa [wants] using h3)]
          have : enter M ⟨false, c.slots, fun _ => 0⟩ g as (dest i.res false) m = .go fr' n := hc
          rw [this]

theorem jump_must {fr : Frame} {t : Target} {e : Names} {m : Mem} {p : Nat} (ha : At f b d p e fr)
    (hx : M.block? f t.blk = some x) {R : State → Prop}
    (h : ∀ fr, At f t.blk d 0 (Names.bind x.params (t.args.map (e.opnd W.toFixed M.tab)) e) fr → Must W M R ⟨fr :: rest, m⟩) :
    ∃ s', jump W.toFixed M fr rest m t = .next s' ∧ Must W M R s' := by
  unfold jump
  rw [ha.fn, hx]
  refine ⟨_, rfl, h _ ⟨rfl, rfl, rfl, ha.dest, ha.slots, ?_⟩⟩
  rw [ha.env.opnds]
  exact ha.env.bind

theorem wpBlock_some {F : Fixed} {B : Tables} {call : Calls} {bs : List Block} {n : Nat} {as : List Val} {e : Names} {m : Mem}
    (h : wpBlock F B call Q bs n b as e m) : ∃ k x, n = k + 1 ∧ bs[b]? = some x ∧
      wpInsts F B call (wpTerm F B (wpBlock F B call Q bs k) Q x.term) x.insts.toList (Names.bind x.params as e) m := by
  cases n with
  | zero => cases h
  | succ k =>
    unfold wpBlock wpOpen blockAt at h
    cases hb : bs[b]? with
    | none => rw [hb] at h; cases h
    | some x => rw [hb] at h; exact ⟨k, x, rfl, rfl, h⟩

theorem wpBlock_must {bs : Array Block} (hf : M.body? f = some bs) : ∀ (n : Nat) (b : Bid) (as : List Val) (e : Names)
    (m : Mem) (fr : Frame) (x : Block), bs[b]? = some x → At f b d 0 (Names.bind x.params as e) fr →
      wpBlock W.toFixed M.tab (Callee W M) Q bs.toList n b as e m → Must W M (Back W M rest d Q) ⟨fr :: rest, m⟩
  | 0, _, _, _, _, _, _, _, _, h => by cases h
  | n + 1, b, as, e, m, fr, x, hx, ha, h => by
    have block : ∀ b, M.block? f b = bs[b]? := fun b => by unfold Module.block?; rw [hf]; rfl
    have hx' := (block b).trans hx
    obtain ⟨k, y, hk, hy, h⟩ := wpBlock_some h
    cases hk
    rw [Array.getElem?_toList, hx] at hy
    cases hy
    refine wpInsts_must hx' ?_ x.insts.toList 0 fr _ m rfl (Nat.zero_le _) ha h
    intro fr e m ha h
    have run : ∀ c, step W.toFixed M c ⟨fr :: rest, m⟩ = stepTerm W.toFixed M fr rest m x.term := by
      intro c
      unfold step
      dsimp only
      rw [ha.fn, ha.blk, hx']
      dsimp only
      rw [ha.pos, Array.getElem?_eq_none (Nat.le_refl _)]
    have go : ∀ t : Target, wpBlock W.toFixed M.tab (Callee W M) Q bs.toList n t.blk (t.args.map (e.opnd W.toFixed M.tab)) e m →
        ∃ s', jump W.toFixed M fr rest m t = .next s' ∧ Must W M (Back W M rest d Q) s' := by
      intro t h
      obtain ⟨_, y, _, hy, _⟩ := wpBlock_some h
      rw [Array.getElem?_toList] at hy
      exact jump_must ha ((block _).trans hy) fun fr ha => wpBlock_must hf n t.blk _ e m fr y hy ha h
    cases ht : x.term with
    | br t =>
      rw [ht] at h run
      obtain ⟨s', h1, h2⟩ := go t h
      exact .one (fun c => (run c).trans h1) h2
    | cbr c t u =>
      rw [ht] at h run
      obtain ⟨h1, h2⟩ := h
      have cond : ∀ c', step W.toFixed M c' ⟨fr :: rest, m⟩ =
          jump W.toFixed M fr rest m (if (e.opnd W.toFixed M.tab c).isTrue then t else u) := by
        intro c'
        rw [run]
        unfold stepTerm
        dsimp only
        rw [ha.env.opnd]
      cases hc : (e.opnd W.toFixed M.tab c).isTrue with
      | true =>
        rw [hc] at cond
        obtain ⟨s', h3, h4⟩ := go t (h1 hc)
        exact .one (fun c => (cond c).trans h3) h4
      | false =>
        rw [hc] at cond
        obtain ⟨s', h3, h4⟩ := go u (h2 hc)
        exact .one (fun c => (cond c).trans h3) h4
    | switch c cs d => rw [ht] at h; cases h
    | unreachable => rw [ht] at h; cases h
    | ret o =>
      rw [ht] at h
      refine .here ⟨fr, x, o, rfl, ha.dest, by rw [ha.fn, ha.blk]; exact hx', by rw [ha.pos]; exact Array.getElem?_eq_none (Nat.le_refl _), ht, ?_⟩
      rw [ha.slots, close_nil, ha.env.opnds]
      exact h

end

theorem Spec.of_wp {W : World} {M : Module} {f : FnId} {as : List Val} {m : Mem} {Q : Post} {bs : Array Block}
    (hf : M.body? f = some bs) {x : Block} (hx : bs[0]? = some x) (hs : slotLays M.tab.types x = [])
    (hl : x.params.length ≤ as.length) (n : Nat)
    (h : wpBlock W.toFixed M.tab (Callee W M) Q bs.toList n 0 as [] m) : Spec W M f as m Q := by
  have block : M.block? f 0 = some x := by unfold Module.block?; rw [hf]; exact hx
  have full : ∀ c d, enter M c f as d m = match place [] c.slots m.live with
      | none => .noRoom
      | some rs => .go ⟨f, 0, 0, Ir.bind x.params as ∅, rs, d⟩ (m.open rs) := by
    intro c d
    unfold enter
    rw [block]
    dsimp only
    rw [ite_eq_right (Nat.not_lt.mpr hl), hs]
    rfl
  constructor
  · exact ⟨⟨false, [], fun _ => 0⟩, fun d => ⟨_, _, full _ d⟩⟩
  · intro c d
    rw [full]
    split <;> simp
  · intro c d fr n' rest he
    rw [full] at he
    split at he
    · cases he
    · rename_i rs hr
      cases he
      cases hc : c.slots with
      | cons => rw [hc] at hr; cases hr
      | nil =>
        rw [hc] at hr
        cases hr
        exact wpBlock_must hf n 0 as [] m _ x hx ⟨rfl, rfl, rfl, rfl, rfl, Agree.bind fun v => by
          simp [Env.val, Names.val]⟩ h

theorem Must.meet {W : World} {M : Module} {p q : Post} {s : State} (h : Must W M (Done W M p) s)
    (k : Must W M (Done W M q) s) : ∃ v n, p v n ∧ q v n := by
  obtain ⟨v, n, ⟨s', c, r, e⟩, a⟩ := h.run
  rcases (k.runs r).2.last (c := c) with (h | ⟨m, h⟩ | ⟨s, h⟩) | ⟨v', n', h, b⟩ <;> rw [h] at e <;> cases e
  exact ⟨v, n, a, b⟩

theorem Spec.meet {W : World} {M : Module} {f : FnId} {as : List Val} {m : Mem} {p q : Post} (h : Spec W M f as m p)
    (k : Spec W M f as m q) : ∃ v n, p v n ∧ q v n := by
  obtain ⟨c, e⟩ := h.enters
  obtain ⟨fr, n, e⟩ := e .none
  exact Must.meet ((h.runs c _ fr n [] e).mono fun _ => Back.done) ((k.runs c _ fr n [] e).mono fun _ => Back.done)

theorem Spec.iff {W : World} {M : Module} {f : FnId} {as : List Val} {m : Mem} {v : Option Val} {n : Mem} {K : Post}
    (h : Spec W M f as m fun v' n' => v' = v ∧ n' = n) : Spec W M f as m K ↔ K v n := by
  constructor
  · intro k
    obtain ⟨_, _, ⟨rfl, rfl⟩, k⟩ := h.meet k
    exact k
  · intro k
    exact h.mono fun _ _ ⟨a, b⟩ => a ▸ b ▸ k

def Fn.gives (x : Fn) (ty : Option Ty) : Bool := ty.isNone || x.head.ret == ty

theorem Callee.iff {W : World} {M : Module} {f : FnId} {as : List Val} {m : Mem} {v : Option Val} {n : Mem} {K : Post} {x : Fn}
    {bs : Array Block} {ty : Option Ty} (h : Spec W M f as m fun v' n' => v' = v ∧ n' = n) (hx : M.fn? f = some x)
    (hb : x.body = some bs) (ha : takes M.tab.types x.head.params as = true) (hr : Fn.gives x ty = true) :
    Callee W M ty f as m K ↔ K v n := by
  unfold Callee
  rw [h.iff]
  refine and_iff_right ⟨x, bs, hx, hb, ?_⟩
  unfold Head.fits
  rw [ha]
  exact hr

end Ir.Code

import IrLate.Verify
set_option autoImplicit false

namespace Ir.Late

open Elide
open Duo (inputs)
open Pass (Base Copied Hop hop_goal)

section
variable {I : FnId → Bool} {Z : Starts} {W : World} {A B : Module} {σ : FnId → Past}

def Soft (I : FnId → Bool) (Z : Starts) (W : World) (A M : Module) (ρ : Past) (f : FnId) : Prop :=
  ∀ (s : State) (fr : Frame) (a : Inst), From Z W A s → s.frames.head? = some fr → fr.fn = f → Given A (needs I A M f) fr → A.code fr = some (.inl a) →
    (∀ (r : Vid) (p : Arith × Option Nat) (t : Total), a.res = some r → ρ.old[r]? = some p → a.op = .arith p.1 → loosen p.1 = some t → ∀ (m : Mem) (fill : Raw),
      act W.toFixed A.tab m fill a.op a.ty a.tys (a.args.map (opnd W.toFixed A.tab fr.env)) =
          act W.toFixed A.tab m fill (.total t) a.ty a.tys (a.args.map (opnd W.toFixed A.tab fr.env)) ∧
        ∃ v, act W.toFixed A.tab m fill a.op a.ty a.tys (a.args.map (opnd W.toFixed A.tab fr.env)) = .val v m) ∧
    (a.op = .checkBounds → ρ.held a = true → ∀ (m : Mem) (fill : Raw),
      act W.toFixed A.tab m fill a.op a.ty a.tys (a.args.map (opnd W.toFixed A.tab fr.env)) = .val none m)

def joint (I : FnId → Bool) (Z : Starts) (W : World) (A B : Module) (σ : FnId → Past) (fs : List Frame) (h : Frame) (_ _ : Mem) : Prop :=
  ∃ f g, fs = [f] ∧ Near I Z W A (over B σ) f g ∧ Lag B σ g h

def latePass (I : FnId → Bool) (Z : Starts) (W : World) (A B : Module) (σ : FnId → Past) : Pass := ⟨W, A, B, fun a b => a = b, joint I Z W A B σ⟩

theorem left_next {f : Frame} {a : Inst} (h : A.code f = some (.inl a)) (e : Env) : left A { f with pos := f.pos + 1, env := e } < left A f := by
  unfold Module.code at h
  cases hb : A.block? f.fn f.blk with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb] at h
    simp only [Option.map_some] at h
    have : f.pos < b.insts.size := by
      refine Classical.byContradiction fun no => ?_
      rw [Array.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt no)] at h
      cases h
    simp only [left, hb, Option.map_some, Option.getD_some]
    omega

theorem over_has {f : FnId} (h : ((over B σ).fn? f).isSome = true) : (B.fn? f).isSome = true := by
  rw [over_fn] at h; simpa using h

theorem Near.own (keeps : ∀ u, (B.fn? u).isSome = true → (A.fn? u).isSome = true) {f g : Frame} (h : Near I Z W A (over B σ) f g) : f.fn = g.fn := by
  obtain ⟨_, _, c, x, y, bs, p, q, p0, S, _⟩ := h
  refine Classical.byContradiction fun e => ?_
  have lost := S.lost e
  simp only [unknown, Bool.and_eq_true] at lost
  obtain ⟨z, hz, _⟩ := body_has S.right
  have := keeps g.fn (over_has (σ := σ) (by rw [hz]; rfl))
  rw [Option.isNone_iff_eq_none.mp lost.1.1.1] at this
  cases this

theorem late_goal (H' : Base (latePass I Z W A B σ) (From Z W A) (Reached W B)) (keeps : ∀ u, (B.fn? u).isSome = true → (A.fn? u).isSome = true)
    (soft : ∀ f, Soft I Z W A (over B σ) (σ f) f) : ∀ (L : Nat) {f g h : Frame}, Near I Z W A (over B σ) f g → Lag B σ g h →
    left A f ≤ L → ∀ (n m : Mem) (i o : Bool) (s t : State), (latePass I Z W A B σ).duo.On [f] h n m s t → From Z W A s →
      Walk W A B (latePass I Z W A B σ).duo.Cut (L + 2) i o s t := by
  have H := H'.sane
  have tab : A.tab = B.tab := H.tab
  intro L
  induction L using Nat.strongRecOn with
  | _ L ih =>
  intro f g h near lag hL n m i o s t hon from_
  have cut : ∀ {f' g' h' : Frame} {k} (n m : Mem), Near I Z W A (over B σ) f' g' → Lag B σ g' h' → (latePass I Z W A B σ).duo.Goal k true true [f'] h' n m :=
    fun n m h1 h2 => Duo.Goal.cut (.inr ⟨_, _, rfl, h1, h2⟩)
  have env : h.env = f.env := lag.env.trans near.env
  have top : s.frames.head? = some f := by obtain ⟨_, _, _⟩ := hon; rfl
  have good := good_from H.fineA from_ f top
  cases near.view good with
  | gap a cA a1 a2 safe next lt =>
    cases L with
    | zero => omega
    | succ L =>
      obtain ⟨s', st, hon'⟩ := on_skipIn (K := (latePass I Z W A B σ).duo) (fill := fun _ => 0) hon cA (by rw [a1]; decide) (safe n _)
      rw [a2] at hon'
      exact .inr (.inr (.inl ⟨s', ⟨_, st, .here _⟩, ih L (Nat.lt_succ_self L) next lag (by omega) n m true o s' t hon' (from_.step st)⟩))
  | jump e e' x u b b' cA cM hp hp' h1 h2 h3 =>
    refine (?_ : (latePass I Z W A B σ).duo.Goal (L + 2) i o _ _ n m) s t hon
    have cB := lag.term cM
    have hp' : e'.pick W.toFixed B.tab h.env = some u := by rw [← tab, env]; exact hp'
    refine Duo.Goal.jumpIn (K := (latePass I Z W A B σ).duo) cA hp fun b1 hb => ?_
    change A.block? f.fn x.blk = some b1 at hb
    rw [h1] at hb; cases hb
    rw [over_block] at h2
    obtain ⟨b2, found, rfl⟩ := Option.map_eq_some_iff.mp h2
    refine Duo.Goal.jumpOut (K := (latePass I Z W A B σ).duo) cB hp' (show B.block? h.fn u.blk = some b2 by rw [lag.fn]; exact found) (cut n m h3 ?_)
    refine Lag.fresh (k := b2) found lag.fn rfl ?_ lag.slots rfl rfl
    show bind b2.params (u.args.map (opnd W.toFixed B.tab h.env)) h.env = bind b2.params (u.args.map (opnd W.toFixed A.tab g.env)) g.env
    rw [tab, lag.env]
  | stop e cA cM hp =>
    refine (?_ : (latePass I Z W A B σ).duo.Goal (L + 2) i o _ _ n m) s t hon
    have cB := lag.term cM
    cases e with
    | br => cases hp
    | cbr => cases hp
    | switch => cases hp
    | unreachable => exact Duo.Goal.dead (K := (latePass I Z W A B σ).duo) cA
    | ret a =>
      exact Duo.Goal.ret H cA cB (by
        show a.map (opnd W.toFixed A.tab f.env) = a.map (opnd W.toFixed B.tab h.env); rw [tab, env])
  | swap a q u cA cM ao ho hn met plain next =>
    obtain ⟨z, hz, _⟩ := Option.bind_eq_some_iff.mp ho
    have := keeps u (over_has (σ := σ) (by rw [hz]; rfl))
    rw [Option.isNone_iff_eq_none.mp hn] at this; cases this
  | inst a cA cM pos plain next =>
    have own := Near.own keeps near
    have owed : Given A (needs I A (over B σ) g.fn) f := by
      obtain ⟨_, _, c, x, y, bs, p, q, p0, S, _, _, _, _, _, hp0, owed⟩ := near
      intro p1 h1
      simp only [Module.block?, S.left, Option.bind_some] at h1
      rw [hp0] at h1; cases h1
      exact owed
    have easy := soft g.fn s f a from_ top own owed cA
    rcases lag.inst cM with ⟨b, cB, firmed, even, nextL⟩ | ⟨c1, c2, lag'⟩
    · refine (?_ : (latePass I Z W A B σ).duo.Goal (L + 2) i o _ _ n m) s t hon
      rcases firm_spec (σ g.fn).old b with e | ⟨r, p, t', k1, k2, k3, k4, k5⟩
      · rw [e] at firmed
        subst firmed
        by_cases sa : b.op = .slot
        · refine Duo.Goal.slotIn (K := (latePass I Z W A B σ).duo) cA sa fun r hr => ?_
          refine Duo.Goal.slotOut (K := (latePass I Z W A B σ).duo) cB sa (r := r) (by rw [lag.slots, near.slots, even sa, pos sa]; exact hr) ?_
          have e : ∀ w, Env.set f.env b.res (some w) = f.env ∧ b.res = none ∨ ∃ s, b.res = some s ∧ Env.set f.env b.res (some w) = f.env.insert s w := by
            intro w; cases b.res with
            | none => exact .inl ⟨rfl, rfl⟩
            | some s => exact .inr ⟨s, rfl, rfl⟩
          have := next (f.env.set b.res (some (.addr r.base))) (.slot sa ((e _).imp (fun h => ⟨h.2, h.1⟩) fun ⟨s, h1, h2⟩ => ⟨s, _, h1, h2⟩))
          refine cut n m this ?_
          show Lag B σ _ { h with pos := h.pos + 1, env := h.env.set b.res (some (.addr r.base)) }
          rw [env]; exact nextL _
        · have eq : inputs W.toFixed B h b = inputs W.toFixed A f b := by simp only [inputs, tab, env]
          have same : ∀ m fill, act W.toFixed A.tab m fill b.op b.ty b.tys (inputs W.toFixed A f b) =
              act W.toFixed B.tab m fill b.op b.ty b.tys (inputs W.toFixed B h b) := by
            intro m fill; rw [eq, tab]
          by_cases call : ∃ q as st, act W.toFixed A.tab n (fun _ => 0) b.op b.ty b.tys (inputs W.toFixed A f b) = .call q as st
          · obtain ⟨q, as, st, call⟩ := call
            obtain ⟨c1, _⟩ := act_call call
            refine Duo.Goal.at_least (hop_goal (k := 0) H cA cB sa (fun fill => c1 n fill) (fun fill => (same m fill).symm.trans (c1 m fill))
              (H'.hop hon from_ (by obtain ⟨_, _, h⟩ := hon; exact h) cA cB eq.symm call fun _ => rfl) (fun r n' m' => ?_) (fun v n' m' _ _ _ _ _ _ _ => ?_)) (Nat.le_add_left 2 L)
            · have := next _ (.open call (by simp) (by simp) (by simp) (set_split plain A.tab.types f.env r))
              refine cut n' m' this ?_
              show Lag B σ _ { h with pos := h.pos + 1, env := h.env.set b.res (answer B.tab.types b.ty r) }
              rw [env, ← tab]; exact nextL _
            · refine .inr ⟨_, _, rfl, next _ (.open call (by simp) (by simp) (by simp) (give_split f.env b.res st v)), ?_⟩
              show Lag B σ _ { h with pos := h.pos + 1, env := give (h.env.set none none) (dest b.res st) v }
              rw [env]; exact nextL _
          · refine Duo.Goal.at_least (Duo.Goal.both (k := 0) H cA cB sa sa same rfl (.inl rfl) ?_ fun v n' m' d _ _ _ _ => ?_) (Nat.le_add_left 2 L)
            · intro m fill q as st h
              exact call ⟨q, as, st, (act_call h).1 _ _⟩
            · have := next _ (Made.did plain d)
              refine cut n' m' this ?_
              show Lag B σ _ { h with pos := h.pos + 1, env := h.env.set b.res v }
              rw [env]; exact nextL _
      · rw [k5] at firmed
        have easy : ∀ m fill, act W.toFixed A.tab m fill a.op a.ty a.tys (inputs W.toFixed A f a) =
            act W.toFixed B.tab m fill b.op b.ty b.tys (inputs W.toFixed B h b) ∧
              ∃ v, act W.toFixed A.tab m fill a.op a.ty a.tys (inputs W.toFixed A f a) = .val v m := by
          intro m fill
          have := easy.1 r p t' (by rw [← firmed]; exact k1) k2 (by rw [← firmed]) k4 m fill
          refine ⟨this.1.trans ?_, this.2⟩
          subst firmed
          rw [k3, inputs, tab, env]
        have sa : a.op ≠ .slot := by rw [← firmed]; simp
        refine Duo.Goal.at_least (Duo.Goal.both (k := 0) H cA cB sa (by rw [k3]; simp) (fun m fill => (easy m fill).1) (by rw [← firmed])
          (.inr fun m fill q e => ?_) (fun m fill q as st e => ?_) fun v n' m' d _ _ _ _ => ?_) (Nat.le_add_left 2 L)
        · obtain ⟨v, h⟩ := (easy m fill).2
          cases h.symm.trans e
        · obtain ⟨v, h⟩ := (easy m fill).2
          cases h.symm.trans e
        · have := next _ (Made.did plain d)
          have res : b.res = a.res := by rw [← firmed]
          refine cut n' m' this ?_
          show Lag B σ _ { h with pos := h.pos + 1, env := h.env.set b.res v }
          rw [env, res]; exact nextL _
    · simp only [isCheck, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at c1
      obtain ⟨a1, a2⟩ := c1
      have safe := easy.2 a1 c2
      cases L with
      | zero => have := left_next cA f.env; omega
      | succ L =>
        obtain ⟨s', st, hon'⟩ := on_skipIn (K := (latePass I Z W A B σ).duo) (fill := fun _ => 0) hon cA (by rw [a1]; decide) (safe n _)
        have near' := next _ (.val (safe n fun _ => 0))
        have lag'' : Lag B σ { g with env := f.env.set a.res none, pos := g.pos + 1 } h := by
          rw [a2]
          have : ({ g with env := f.env, pos := g.pos + 1 } : Frame) = { g with pos := g.pos + 1 } := by rw [← near.env]
          show Lag B σ { g with env := f.env, pos := g.pos + 1 } h
          rw [this]; exact lag'
        have lt := left_next cA (f.env.set a.res none)
        exact .inr (.inr (.inl ⟨s', ⟨_, st, .here _⟩, ih L (Nat.lt_succ_self L) near' lag'' (by omega) n m true o s' t hon' (from_.step st)⟩))

inductive Done (I : FnId → Bool) (Z : Starts) (W : World) (A B : Module) (σ : FnId → Past) (f : FnId) : Prop
  | same : I f = false → A.head? f = B.head? f → A.body? f = B.body? f → Done I Z W A B σ f
  | shown {c x y bs} : I f = false → Shown I Z W A (over B σ) f f c x y bs → Done I Z W A B σ f
  | lax {c x y bs} : I f = true → Shown I Z W A (over B σ) f f c x y bs → shut A f = true → Meets Z W A f (rowsOf (over B σ) f) → Done I Z W A B σ f

theorem over_sig (f : FnId) : (over B σ).sig f = B.sig f := by unfold Module.sig; rw [over_head]

theorem shown_start {f : FnId} {c : Elide.Cert} {x y : Array Block} {bs : List Checked.Block} (S : Shown I Z W A (over B σ) f f c x y bs)
    (tab : A.tab = B.tab) : ∃ p q, A.block? f 0 = some p ∧ B.block? f 0 = some q ∧ p.params = q.params ∧
      slotLays A.tab.types p = slotLays B.tab.types q ∧ ∀ (as : List Val) (rs : List Region) (d e : Dest), Met (needs I A (over B σ) f) as →
        p.params.length ≤ as.length → ∃ g, Near I Z W A (over B σ) ⟨f, 0, 0, bind p.params as ∅, rs, d⟩ g ∧ Lag B σ g ⟨f, 0, 0, bind q.params as ∅, rs, e⟩ := by
  obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := S.start (W := W) (show A.tab = (over B σ).tab from tab)
  rw [over_block] at h2
  obtain ⟨q', found, rfl⟩ := Option.map_eq_some_iff.mp h2
  exact ⟨p, q', h1, found, h3, h4.trans (firm_lays _ _ _), fun as rs d e m1 m2 => ⟨_, h5 as rs d e m1 m2, Lag.fresh found rfl rfl rfl rfl rfl rfl⟩⟩

theorem shown_copied {f : FnId} {c : Elide.Cert} {x y : Array Block} {bs : List Checked.Block} (S : Shown I Z W A (over B σ) f f c x y bs)
    (tab : A.tab = B.tab) : Copied (latePass I Z W A B σ).duo (Met (needs I A (over B σ) f)) f f := by
  obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := shown_start (W := W) S tab
  refine ⟨body_has S.left, ?_, S.sig.trans (over_sig f), enters_if (K := (latePass I Z W A B σ).duo) h1 h2 h3 h4
      fun as rs d e _ _ met hl => have ⟨g, k1, k2⟩ := h5 as rs d e met hl; .inr ⟨_, g, rfl, k1, k2⟩⟩
  have := S.right
  rw [over_body] at this
  obtain ⟨y', h, _⟩ := Option.map_eq_some_iff.mp this
  exact body_has h

theorem late_ok (hA : Fine W A) (hB : Fine W B) (tab : A.tab = B.tab) (keeps : ∀ u, (B.fn? u).isSome = true → (A.fn? u).isSome = true)
    (soft : ∀ f, Soft I Z W A (over B σ) (σ f) f) (all : ∀ f, Done I Z W A B σ f) (aims : ∀ f, I f = true → Aims Z W A) :
    Base (latePass I Z W A B σ) (From Z W A) (Reached W B) ∧ (∀ f, I f = false → (latePass I Z W A B σ).duo.Link f f) ∧
    ∃ N, ∀ fs g n m, joint I Z W A B σ fs g n m → ∀ s t, (latePass I Z W A B σ).duo.On fs g n m s t → From Z W A s → Reached W B t →
      Walk W A B (latePass I Z W A B σ).duo.Cut N false false s t := by
  have link : ∀ f, I f = false → (latePass I Z W A B σ).duo.Link f f := by
    intro f hI
    refine Pass.link tab ?_
    cases all f with
    | same _ h1 h2 => exact same_pair (P := latePass I Z W A B σ) (fun _ _ _ _ _ _ _ _ _ _ => rfl) h1 h2
    | shown _ S =>
      have C := shown_copied S tab
      obtain ⟨y, h, hy⟩ := C.right
      obtain ⟨y', hy⟩ := Option.isSome_iff_exists.mp hy
      exact .changed S.left (show B.body? f = some y' by simp only [Module.body?, show B.fn? f = some y from h, Option.bind_some, hy]) C.sig
        (EntersIf.all C.enters (S.own hI))
    | lax h => rw [hI] at h; cases h
  have base : Base (latePass I Z W A B σ) (From Z W A) (Reached W B) := by
    refine ⟨⟨hA, hB, tab⟩, fun {f g a q as st fs n m s t} hon from_ _ cA _ _ call _ => ?_⟩
    cases hI : I q with
    | false => exact .link (link q hI)
    | true =>
      cases all q with
      | same h => rw [hI] at h; cases h
      | shown h => rw [hI] at h; cases h
      | lax _ S closed meets =>
        refine .given (shown_copied S tab) (Met.rows ?_)
        have top : s.frames.head? = some f := by obtain ⟨_, _, _⟩ := hon; rfl
        have mem : s.mem = n := by obtain ⟨_, _, _⟩ := hon; rfl
        by_cases ho : a.op = .call q
        · have e : as = a.args.map (opnd W.toFixed A.tab f.env) := by
            have := call.symm.trans (act_op ho)
            cases this; rfl
          rw [e]; exact meets s from_ f top a cA ho
        · have := aims q hI s from_ f top a cA (fun _ => 0) q as st (by rw [mem]; exact call) ho
          rw [closed] at this; cases this
  refine ⟨base, link, ?_⟩
  obtain ⟨N, hN⟩ := sizes A
  refine ⟨N + 2, fun fs g n m h s t hon from_ _ => ?_⟩
  obtain ⟨f, g', rfl, near, lag⟩ := h
  exact late_goal base keeps soft N near lag (hN f) n m false false s t hon from_

theorem Done.head {f : FnId} (h : Done I Z W A B σ f) : A.head? f = B.head? f := by
  cases h with
  | same _ h _ => exact h
  | shown _ S => exact (S.head rfl).trans (over_head f)
  | lax _ S => exact (S.head rfl).trans (over_head f)

theorem Done.starts {f : FnId} (h : Done I Z W A B σ f) (tab : A.tab = B.tab) {as : List Val} (hs : A.Starts f as) : B.Starts f as := by
  have shown : ∀ {c x y bs}, Shown I Z W A (over B σ) f f c x y bs → B.Starts f as := fun S => by
    obtain ⟨p, q, h1, h2, h3, h4, _⟩ := shown_start (W := W) S tab
    exact starts_same h1 h2 h3 h4 hs
  cases h with
  | same _ _ h2 =>
    obtain ⟨c, hc⟩ := hs
    obtain ⟨b, h3, h4, h5⟩ := start_iff.mp hc
    exact ⟨c, start_iff.mpr ⟨b, by simpa only [Module.block?, h2] using h3, h4, tab ▸ h5⟩⟩
  | shown _ S => exact shown S
  | lax _ S => exact shown S

theorem late_from (hA : Fine W A) (hB : Fine W B) (tab : A.tab = B.tab) (keeps : ∀ u, (B.fn? u).isSome = true → (A.fn? u).isSome = true)
    (soft : ∀ f, Soft I Z W A (over B σ) (σ f) f) (all : ∀ f, Done I Z W A B σ f) (aims : ∀ f, I f = true → Aims Z W A)
    (hI : ∀ f as m, Z f as m → I f = false) : RefinesFrom Z W A B where
  tab := tab
  head f _ _ _ _ e := (all f).head ▸ e
  starts f _ _ _ _ s := (all f).starts tab s
  run f as m c t z ha hm ht := by
    obtain ⟨base, link, walk⟩ := late_ok hA hB tab keeps soft all aims
    exact base.follows (fun h k => h.step k) (fun h k => h.step k) (fun h => h.reached) id walk (link f (hI f as m z)) ha (.refl m) hm hm ht
      (fun c' s hs => ⟨f, as, m, c', s, [], z, ha, hm, hs, .here _⟩)
      ⟨f, as, m, c, t, [], starts_ok ha tab (all f).head, hm, ht, .here _⟩

end

end Ir.Late

import Calls.Together

open Checked Model

namespace Calls

structure Audited (n : Nat) (M : Module) (X : Nat → Pact) : Prop where
  named : ∀ g, g < n → ∀ args, (X g).pre args
  calls : ∀ g P args σ₀ b j σ h ys, progAt M g = some P → Init P args σ₀ → (X g).pre (args.map seen) →
    XReach P (Keeps X) σ₀ (.run b j σ) → CallAt P ⟨g, b, j, σ⟩ h ys → (X h).pre (ys.map seen)
  post : ∀ g P args σ₀ v, progAt M g = some P → Init P args σ₀ → (X g).pre (args.map seen) →
    XReach P (Keeps X) σ₀ (.ret v) → (X g).post (args.map seen) (v.map seen)

structure Vetted (n : Nat) (M : Module) (X : Nat → Pact) : Prop where
  calls : ∀ g P args σ₀ b j σ h ys, progAt M g = some P → Init P args σ₀ → (X g).pre (args.map seen) →
    XReach P (Keeps X) σ₀ (.run b j σ) → NamedConf n (.run ⟨g, b, j, σ⟩ []) → SentAt P ⟨g, b, j, σ⟩ h ys →
    (X h).pre (ys.map seen)
  post : ∀ g P args σ₀ v, progAt M g = some P → Init P args σ₀ → (X g).pre (args.map seen) →
    XReach P (Keeps X) σ₀ (.ret v) → (X g).post (args.map seen) (v.map seen)

def Holds (M : Module) (X : Nat → Pact) (f : Frame) (args : List Val) : Prop :=
  ∃ P σ₀, progAt M f.fn = some P ∧ Init P args σ₀ ∧ (X f.fn).pre (args.map seen) ∧
    XReach P (Keeps X) σ₀ (.run f.blk f.ix f.env)

def Waiting (M : Module) (X : Nat → Pact) : Nat → List Val → List Frame → Prop
  | _, _, [] => True
  | g, ys, f :: fs => ∃ P args zs, progAt M f.fn = some P ∧ SentAt P f g zs ∧ zs.map seen = ys.map seen ∧
      Holds M X f args ∧ Waiting M X f.fn args fs

def Keeping (M : Module) (X : Nat → Pact) : Conf → Prop
  | .run f fs => ∃ args, Holds M X f args ∧ Waiting M X f.fn args fs
  | .ret v fs => ∃ g ys, (X g).post (ys.map seen) (v.map seen) ∧ Waiting M X g ys fs
  | .trap _ => True

section
variable {n : Nat} {M : Module} {X : Nat → Pact} {F : Foreign}

theorem keeping_put (h : Vetted n M X) {g : Nat} {P : Prog} {σ₀ : Env} {args : List Val} {s : St} {fs : List Frame}
    (hP : progAt M g = some P) (h₀ : Init P args σ₀) (hpre : (X g).pre (args.map seen))
    (hr : XReach P (Keeps X) σ₀ s) (hl : Waiting M X g args fs) : Keeping M X (put g fs s) := by
  cases s with
  | run b i σ => exact ⟨args, ⟨P, σ₀, hP, h₀, hpre, hr⟩, hl⟩
  | ret v => exact ⟨g, args, h.post g P args σ₀ v hP h₀ hpre hr, hl⟩
  | trap k => trivial

theorem keeping_enter {f f' : Frame} {fs : List Frame} {P : Prog} {args : List Val} {g : Nat} {ys : List Val}
    (hP : progAt M f.fn = some P) (hf : Holds M X f args) (hl : Waiting M X f.fn args fs) (hs : SentAt P f g ys)
    (hpre : (X g).pre (ys.map seen)) (h₁ : Enter M g ys f') : Keeping M X (.run f' (f :: fs)) := by
  obtain ⟨Q, args₁, hQ, ha, hi, hfn, hb, hx⟩ := h₁
  subst hfn
  refine ⟨args₁, ⟨Q, f'.env, hQ, hi, by rw [ha]; exact hpre, by rw [hb, hx]; exact .init⟩, P, args, ys, hP, hs, ha.symm, hf, hl⟩

theorem keeping_back {f f' : Frame} {fs : List Frame} {P : Prog} {args : List Val} {g : Nat} {zs : List Val}
    {v : Option Val} (hP : progAt M f.fn = some P) (hf : Holds M X f args) (hl : Waiting M X f.fn args fs)
    (hs : SentAt P f g zs) (hpost : (X g).post (zs.map seen) (v.map seen)) (h₂ : Resume P f v f') :
    Keeping M X (.run f' fs) := by
  obtain ⟨Q, σ₀, hQ, h₀, hpre, hr⟩ := hf
  rw [hP] at hQ; cases hQ
  have ⟨hr₂, e⟩ := back_step hr hs hpost h₂
  exact ⟨args, ⟨P, σ₀, by rw [e]; exact hP, h₀, by rw [e]; exact hpre, hr₂⟩, by rw [e]; exact hl⟩

theorem Holds.asks (h : Vetted n M X) {f : Frame} {P : Prog} {args : List Val} (hP : progAt M f.fn = some P)
    (hf : Holds M X f args) (hn : NamedConf n (.run f [])) {g : Nat} {ys : List Val} (hs : SentAt P f g ys) :
    (X g).pre (ys.map seen) := by
  obtain ⟨Q, σ₀, hQ, h₀, hpre, hr⟩ := hf
  rw [hP] at hQ; cases hQ
  exact h.calls _ _ _ _ _ _ _ _ _ hP h₀ hpre hr hn hs

theorem keeping_move (h : Vetted n M X) (hF : ForeignKeeps M X F) {c d : Conf} {e : Option Event} (hk : Keeping M X c)
    (hn : NamedConf n c) (hm : Move M F c e d) : Keeping M X d := by
  cases hm with
  | @inner Q f fs s hQ _ hx =>
    obtain ⟨args, ⟨P, σ₀, hP, h₀, hpre, hr⟩, hl⟩ := hk
    rw [hP] at hQ; cases hQ
    exact keeping_put h hP h₀ hpre (.step hr (xstep_of_noCall hx)) hl
  | @enter Q f fs g ys f' hQ hc h₁ =>
    obtain ⟨args, hf, hl⟩ := hk
    exact keeping_enter hQ hf hl (.inl hc) (hf.asks h hQ hn (.inl hc)) h₁
  | @foreign Q f fs g ys v f' hQ hc hnone hans h₂ =>
    obtain ⟨args, hf, hl⟩ := hk
    exact keeping_back hQ hf hl (.inl hc) (hF _ _ _ hnone hans) h₂
  | foreignTrap => trivial
  | @back Q f fs v f' hQ h₂ =>
    obtain ⟨g, ys, hpost, P, args, zs, hP, hs, hz, hf, hl⟩ := hk
    rw [hP] at hQ; cases hQ
    exact keeping_back hP hf hl hs (by rw [hz]; exact hpost) h₂

theorem value_names {P : Prog} {f : Frame} {fs : List Frame} {g : Nat} {ys : List Val} (hn : NamedConf n (.run f fs))
    (hc : ∀ (B : Block) (I : Inst) (h : Nat) (rest : List Opnd), P.bs[f.blk]? = some B → I ∈ B.insts → I.op = .other CALL_IND → I.args = .func h :: rest → h < n)
    (hv : ValueCallAt P f g ys) : g < n := by
  obtain ⟨B, I, zs, hB, hI, hop, hx, _⟩ := hv
  cases ha : I.args with
  | nil => rw [ha] at hx; have := evalArgs_nil hx; cases this
  | cons o rest =>
    rw [ha] at hx
    obtain ⟨x, ws, e, h1, _⟩ := evalArgs_cons hx
    cases e
    cases o with
    | val v => exact hn v _ h1 g rfl
    | func h => simp only [evalO, Option.some.injEq, Val.fn.injEq] at h1; subst h1; exact hc B I h rest hB (List.mem_of_getElem? hI) hop ha
    | const c =>
      simp only [evalO] at h1
      split at h1 <;> cases h1
    | str _ => cases h1
    | type => cases h1

def ValuesNamed (n : Nat) (M : Module) : Prop :=
  ∀ (g : Nat) (P : Prog) (b : Nat) (B : Block) (I : Inst) (h : Nat) (rest : List Opnd), progAt M g = some P → P.bs[b]? = some B → I ∈ B.insts → I.op = .other CALL_IND →
    I.args = .func h :: rest → h < n

theorem Audited.vetted (h : Audited n M X) (hv : ValuesNamed n M) : Vetted n M X where
  calls := fun g P args σ₀ b j σ k ys hP h₀ hpre hr hn hs => by
    rcases hs with hc | hc
    · exact h.calls _ _ _ _ _ _ _ _ _ hP h₀ hpre hr hc
    · exact h.named k (value_names hn (fun B I i rest hB hI hop ha => hv _ _ _ _ _ _ _ hP hB hI hop ha) hc) _
  post := h.post

theorem keeping_go (h : Vetted n M X) (hF : ForeignKeeps M X F) {c d : Conf} {e : Option Event}
    (hk : Keeping M X c) (hn : NamedConf n c) (hm : Go M F c e d) : Keeping M X d := by
  cases hm with
  | plain _ hm => exact keeping_move h hF hk hn hm
  | @enter Q f fs g ys f' hQ hc h₁ =>
    obtain ⟨args, hf, hl⟩ := hk
    exact keeping_enter hQ hf hl (.inr hc) (hf.asks h hQ hn (.inr hc)) h₁
  | @foreign Q f fs g ys v f' hQ hc hnone hans h₂ =>
    obtain ⟨args, hf, hl⟩ := hk
    exact keeping_back hQ hf hl (.inr hc) (hF _ _ _ hnone hans) h₂
  | foreignTrap => trivial

theorem keeping_start {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀) (hpre : (X g).pre (ys.map seen)) :
    Keeping M X (.run f₀ []) := by
  obtain ⟨P, args, hP, ha, hi, hfn, hb, hx⟩ := h₀
  subst hfn
  exact ⟨args, ⟨P, f₀.env, hP, hi, by rw [ha]; exact hpre, by rw [hb, hx]; exact .init⟩, trivial⟩

theorem vetted_rules_hold_everywhere (h : Vetted n M X) (hF : ForeignKeeps M X F)
    {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀) (hpre : (X g).pre (ys.map seen))
    (hn : NamedConf n (.run f₀ [])) {tr : List Event} {c : Conf} (hr : Runs (GStep n M F) (.run f₀ []) tr c) :
    Keeping M X c := by
  have key : Keeping M X c ∧ NamedConf n c := by
    induction hr with
    | init => exact ⟨keeping_start h₀ hpre, hn⟩
    | step _ hs ih => exact ⟨keeping_go h hF ih.1 ih.2 hs.1, hs.2⟩
  exact key.1

theorem audited_rules_hold_everywhere (h : Audited n M X) (hv : ValuesNamed n M) (hF : ForeignKeeps M X F)
    {g : Nat} {ys : List Val} {f₀ : Frame} (h₀ : Enter M g ys f₀) (hpre : (X g).pre (ys.map seen))
    (hn : NamedConf n (.run f₀ [])) {tr : List Event} {c : Conf} (hr : Runs (GStep n M F) (.run f₀ []) tr c) :
    Keeping M X c := vetted_rules_hold_everywhere (h.vetted hv) hF h₀ hpre hn hr

end

end Calls

import IrLoops.Land
import IrLoops.Wide
set_option autoImplicit false

namespace Ir.Loops

open Tab Duo Arms

variable {J : Court} {K : Duo} {x x' y : Cfg} {k : Nat} {i o : Bool} {g : Frame}

def At (K : Duo) (g : Frame) (x : Cfg) (k : Nat) (o : Bool) : Prop :=
  ∀ i φ f fs n m, Shows K x φ f fs g → K.Goal k i o (f :: fs) g n m

theorem soloTop_at (H : Fair J K) {a : Inst} (hc : x.top.code = some (.inl a)) (hs : Arms.soloTop J x a = some x')
    (next : At K g x' k o) : At K g x (k + 1) o := by
  intro i φ f fs n m sh
  refine Goal.on fun s t on => ?_
  unfold Arms.soloTop at hs
  simp only [Option.map_eq_some_iff] at hs
  obtain ⟨⟨tab', h'⟩, h1, h2⟩ := hs
  rw [← H.a] at h1
  obtain ⟨hp, v, ψ, h3, h4⟩ := Arms.solo_spec sh.fit sh.top (on.fineIn H.sane) rfl hc h1
  refine Goal.pureIn (sh.top.code.trans hc) hp (fun q e => by rw [show inputs K.W.toFixed K.A f a = _ from rfl, h3] at e; cases e)
    fun u hu => ?_
  rw [show inputs K.W.toFixed K.A f a = _ from rfl, h3] at hu
  cases hu
  exact next true ψ _ fs n m (h2 ▸ H.a ▸ sh.moveTop (tidy_moved H.good (d := a.res) (r := (tab', h')) h4) rfl rfl)

theorem goTop_at (H : Fits J.toJudge K) {e : Term} (hc : x.top.code = some (.inr e)) (hs : goTop J x e = some x')
    (next : At K g x' k o) : At K g x (k + 1) o := by
  intro i φ f fs n m sh
  unfold goTop at hs
  dsimp only at hs
  rw [← H.a] at hs
  obtain ⟨ψ, m1, h1⟩ := way_spec sh.fit sh.top e
  split at hs
  · rename_i t ht
    refine Goal.jumpIn (sh.top.code.trans hc) (h1 t ht) fun b hb => ?_
    obtain ⟨tab', h', χ, h2, m2⟩ := jump_spec m1.fit m1.half hb
    rw [h2] at hs
    cases hs
    exact next true χ _ fs n m (sh.moveTop (m1.trans m2) rfl rfl)
  · cases hs

theorem dropTop_at {a : Inst} (hc : x.top.code = some (.inl a)) (hs : dropTop x a = some x') (next : At K g x' k o) :
    At K g x (k + 1) o := by
  intro i φ f fs n m sh
  unfold dropTop at hs
  split at hs
  · rename_i hd
    cases hs
    have ne : a.op ≠ .slot := by rintro e; rw [e] at hd; cases hd
    rcases act_drops hd K.W.toFixed K.A.tab n (fun _ => 0) a.ty a.tys (inputs K.W.toFixed K.A f a) with ⟨v, hv⟩ | ⟨w, hw⟩
    · refine Goal.skipIn (sh.top.code.trans hc) ne hv ?_
      obtain ⟨ψ, s⟩ := sh.stampTop a.res v
      rw [Frame.after_put (.inr rfl)]
      exact next true ψ _ fs n m s
    · exact Goal.wrongIn (sh.top.code.trans hc) ne hw
  · cases hs

def ahead (J : Court) (x : Cfg) : Option Cfg :=
  match x.top.code with
  | some (.inl a) => match Arms.soloTop J x a with | some y => some y | none => dropTop x a
  | some (.inr e) => goTop J x e
  | none => none

theorem ahead_at (H : Fair J K) (hs : ahead J x = some x') (next : At K g x' k o) : At K g x (k + 1) o := by
  unfold ahead at hs
  split at hs
  · rename_i a ha
    split at hs
    · rename_i z hz; cases hs; exact soloTop_at H ha hz next
    · exact dropTop_at ha hs next
  · rename_i e he; exact goTop_at H.toFits he hs next
  · cases hs

def aheads (J : Court) : Nat → Cfg → Option Cfg
  | 0, x => some x
  | n + 1, x => (ahead J x).bind (aheads J n)

def meets (J : Court) (x : Cfg) (b : Inst) : Bool :=
  match x.top.code with
  | some (.inl a) => decide (a.site = b.site) && (readBoth J.forms J.A.tab x a b).isSome
  | _ => false

theorem meets_at (H : Fair J K) {b : Inst} (hb : x.out.code = some (.inl b)) (hp : b.op.pure = true) (hm : meets J x b = true)
    (N : ∀ v, got K.W.toFixed K.A.tab b.op b.ty b.tys (inputs K.W.toFixed K.B g b) ≠ .val v) : At K g x 2 o := by
  intro i φ f fs n m sh
  unfold meets at hm
  split at hm
  · rename_i a ha
    rw [Bool.and_eq_true, decide_eq_true_eq, ← H.a] at hm
    obtain ⟨site, hr⟩ := hm
    obtain ⟨p, hr⟩ := Option.isSome_iff_exists.mp hr
    obtain ⟨ψ, _, _, _, _, _, pa, pt, po, _, _⟩ := readBoth_spec H.sane sh hr
    have pu : a.op.pure = true := po ▸ hp
    refine Goal.both (k := 0) H.sane (sh.top.code.trans ha) (sh.out.code.trans hb) (Op.pure_slot pu) (Op.pure_slot hp) pa pt.symm
      (.inl site.symm) (fun m fill q as st e => ?_) fun v n' m' d1 _ _ _ _ => ?_
    · rw [act_pure pu] at e
      cases hg : got K.W.toFixed K.A.tab a.op a.ty a.tys (inputs K.W.toFixed K.A f a) <;> rw [hg] at e <;> cases e
    · have e1 : got K.W.toFixed K.A.tab a.op a.ty a.tys (inputs K.W.toFixed K.A f a) = .val v := by
        cases d1 with
        | val e =>
          rw [act_pure pu] at e
          cases hg : got K.W.toFixed K.A.tab a.op a.ty a.tys (inputs K.W.toFixed K.A f a) <;> rw [hg] at e <;> cases e; rfl
        | ask e =>
          rw [act_pure pu] at e
          cases hg : got K.W.toFixed K.A.tab a.op a.ty a.tys (inputs K.W.toFixed K.A f a) <;> rw [hg] at e <;> cases e
      refine absurd ?_ (N v)
      have := pa ⟨∅, [], 0⟩ (fun _ => 0)
      rw [← H.sane.tab] at this
      rw [← e1]; unfold got; rw [this]
  · cases hm

theorem ahead_out (hs : ahead J x = some x') : x'.out = x.out := by
  unfold ahead at hs
  split at hs
  · split at hs
    · rename_i z hz
      cases hs
      unfold Arms.soloTop at hz
      simp only [Option.map_eq_some_iff] at hz
      obtain ⟨_, _, rfl⟩ := hz
      rfl
    · unfold dropTop at hs
      split at hs <;> cases hs
      rfl
  · unfold goTop at hs
    dsimp only at hs
    split at hs
    · simp only [Option.map_eq_some_iff] at hs
      obtain ⟨_, _, rfl⟩ := hs
      rfl
    · cases hs
  · cases hs

theorem aheads_at (H : Fair J K) {b : Inst} (hp : b.op.pure = true)
    (N : ∀ v, got K.W.toFixed K.A.tab b.op b.ty b.tys (inputs K.W.toFixed K.B g b) ≠ .val v) :
    ∀ (c : Nat) {x y : Cfg}, x.out.code = some (.inl b) → aheads J c x = some y → meets J y b = true → At K g x (c + 2) o
  | 0, x, y, hb, hs, hm => by cases hs; exact meets_at H hb hp hm N
  | c + 1, x, y, hb, hs, hm => by
    simp only [aheads, Option.bind_eq_some_iff] at hs
    obtain ⟨z, h1, h2⟩ := hs
    exact ahead_at H h1 (aheads_at H hp N c (by rw [ahead_out h1]; exact hb) h2 hm)

def traps (J : Court) (x : Cfg) (c : Nat) (b : Inst) : Bool :=
  match aheads J c x with | some y => meets J y b | none => false

def early (J : Court) (x : Cfg) (c : Nat) : Option Cfg :=
  match x.out.code with
  | some (.inl b) =>
    if b.op.pure && traps J x c b then
      let r := x.out.reads J.A.tab x.tab b.args
      (settle J.rules J.depth J.A.tab r.1 r.2.1 b r.2.2 (x.out.typed J.A.tab b.args (mask J.A.tab.types b.args b.tys))).map fun r =>
        x.withOut (Arms.tidy J.aid J.A.tab.types b.res r)
    else block J x c b
  | _ => none

theorem early_good (H : Fair J K) {c : Nat} (hs : early J x c = some x') (next : Good K x' k i true) :
    Good K x (k + c + 4) i o := by
  intro φ f fs g n m sh
  unfold early at hs
  split at hs
  · rename_i b hb
    split at hs
    · rename_i hc
      rw [Bool.and_eq_true] at hc
      obtain ⟨hp, hc⟩ := hc
      unfold traps at hc
      split at hc
      · rename_i y hy
        by_cases N : ∃ v, got K.W.toFixed K.A.tab b.op b.ty b.tys (inputs K.W.toFixed K.B g b) = .val v
        · obtain ⟨v, hv⟩ := N
          refine Goal.at_least (k := k + 1) ?_ (by omega)
          refine Goal.on fun s t on => ?_
          simp only [Option.map_eq_some_iff] at hs
          obtain ⟨⟨tab', h'⟩, h1, h2⟩ := hs
          rw [← H.a] at h1
          have e : inputs K.W.toFixed K.B g b = b.args.map (opnd K.W.toFixed K.A.tab g.env) := by simp only [inputs, H.sane.tab]
          obtain ⟨ψ, q⟩ := reads_spec b.args sh.fit sh.out
          have ty := typed_mask sh.out (on.fineOut H.sane) H.sane.tab.symm hb
          obtain ⟨χ, w⟩ := settle_spec q.grown.fit q.half hp q.grown.uptos q.grown.evals ty (e ▸ hv) h1
          refine Goal.pureOut (v := v) (sh.out.code.trans hb) hp (by rw [← H.sane.tab]; exact hv) ?_
          exact next χ f fs _ n m (h2 ▸ H.a ▸ sh.moveOut (tidy_moved H.good (d := b.res) (r := (tab', h')) (w.after_reads q)) rfl)
        · exact (aheads_at H hp (fun v e => N ⟨v, e⟩) c hb hy hc i φ f fs n m sh).at_least (by omega)
      · cases hc
    · exact block_good H (fun h => by cases h) hb hs next φ f fs g n m sh
  · cases hs

end Ir.Loops

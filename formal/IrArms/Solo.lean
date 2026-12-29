import IrArms.Learn
set_option autoImplicit false

namespace Ir.Arms

open Tab Duo

variable {F : Fixed} {T : Tables} {M : Module} {tab tab' : Tab} {φ : Nat → Val} {h h' : Half} {f : Frame}

def mask (T : Types) : List Opnd → List (Option Ty) → List (Option Ty)
  | .fn _ :: as, some t :: ts => (match T.key t with | .fn _ _ _ => none | _ => some t) :: mask T as ts
  | _ :: as, t :: ts => t :: mask T as ts
  | _, ts => ts

theorem mask_typed {e : Env} : ∀ {as : List Opnd} {ts : List (Option Ty)},
    Typed T (mask T.types as ts) (as.map (opnd F T e)) → Typed T ts (as.map (opnd F T e)) := by
  intro as
  induction as with
  | nil => intro ts h k t v _ hv; simp at hv
  | cons a as ih =>
    intro ts h
    cases ts with
    | nil => intro k t v ht; simp at ht
    | cons u ts =>
      have tail : Typed T (mask T.types as ts) (as.map (opnd F T e)) := by
        intro k t v h1 h2
        refine h (k + 1) t v ?_ (by simpa using h2)
        cases a <;> cases u <;> simpa [mask] using h1
      intro k t v h1 h2
      cases k with
      | succ k => exact ih tail k t v (by simpa using h1) (by simpa using h2)
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h1
        subst h1
        cases a with
        | fn g =>
          cases hk : T.types.key t with
          | fn x y z =>
            simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq] at h2
            subst h2
            unfold Types.ok Types.depth Types.has
            simp only [opnd, hk]
          | _ => exact h 0 t v (by simp [mask, hk]) h2
        | _ => exact h 0 t v (by simp [mask]) h2

def solo (rs : List Rule) (ss : List Sure) (depth : Nat) (T : Tables) (tab : Tab) (h : Half) (a : Inst) : Option (Tab × Half) :=
  if a.op.pure then
    let r := h.reads T tab a.args
    let ty := h.typed T a.args (mask T.types a.args a.tys)
    if r.1.seen (T := T) a.op a.ty a.tys r.2.2 || r.1.clear (T := T) rs ss depth (ownOf (r.2.1.owned T.types)) a.op a.ty a.tys r.2.2 ty then
      settle rs depth T r.1 r.2.1 a r.2.2 ty
    else none
  else none

theorem typed_mask (o : HalfOk F T M tab.size φ h f) (hf : f.Fine M) (hT : M.tab = T) {a : Inst} (hc : h.code = some (.inl a))
    (ht : h.typed T a.args (mask T.types a.args a.tys) = true) : Typed T a.tys (a.args.map (opnd F T f.env)) := by
  have hb : ∃ b, M.block? f.fn f.blk = some b ∧ b.insts[f.pos]? = some a := by
    rw [← o.code] at hc
    simp only [Module.code, Option.map_eq_some_iff] at hc
    obtain ⟨b, h1, h2⟩ := hc
    refine ⟨b, h1, ?_⟩
    split at h2
    · rename_i e; cases h2; exact e
    · cases h2
  obtain ⟨b, h1, h2⟩ := hb
  have hu : b.usesAt f.pos = a.args.flatMap Opnd.uses := by simp only [Block.usesAt, h2]
  exact mask_typed (typed_spec o hf hT (vs := b.usesAt f.pos) (fun v hv => hf.bound b v h1 hv)
    (fun a ha v hv => by rw [hu]; exact List.mem_flatMap.mpr ⟨a, ha, hv⟩) ht)

theorem solo_spec {rs : List Rule} {ss : List Sure} {depth : Nat} {a : Inst} (ht : Fit F T tab φ) (o : HalfOk F T M tab.size φ h f)
    (hf : f.Fine M) (hT : M.tab = T) (hc : h.code = some (.inl a)) (hs : solo rs ss depth T tab h a = some (tab', h')) :
    a.op.pure = true ∧ ∃ v ψ, got F T a.op a.ty a.tys (a.args.map (opnd F T f.env)) = .val v ∧
      Moved F T M tab φ h tab' h' (f.after a.res v) ψ := by
  unfold solo at hs
  split at hs
  · rename_i hp
    refine ⟨hp, ?_⟩
    dsimp only at hs
    split at hs
    · rename_i hk
      obtain ⟨ψ, g⟩ := reads_spec a.args ht o
      have ty := typed_mask o hf hT hc
      have hv : ∃ v, got F T a.op a.ty a.tys (a.args.map (opnd F T f.env)) = .val v := by
        rw [Bool.or_eq_true] at hk
        rcases hk with h1 | h1
        · obtain ⟨v, hv⟩ := seen_spec g.grown.fit h1
          exact ⟨v, by rw [g.grown.evals] at hv; exact hv⟩
        · obtain ⟨v, hv⟩ := clear_spec g.grown.fit (own_spec g.half hf hT) g.grown.uptos (fun h => by rw [g.grown.evals]; exact ty h) h1
          exact ⟨v, by rw [g.grown.evals] at hv; exact hv⟩
      obtain ⟨v, hv⟩ := hv
      obtain ⟨χ, m⟩ := settle_spec g.grown.fit g.half hp g.grown.uptos g.grown.evals ty hv hs
      exact ⟨v, χ, hv, m.after_reads g⟩
    · cases hs
  · cases hs

def echo (T : Types) (tab : Tab) (k : Nat) : Option Bool :=
  match sharp T tab k with
  | some b => some b
  | none => if firm T tab k then ((mirror T tab k).bind (sharp T tab)).map not else none

theorem echo_spec {k : Nat} {b : Bool} (ht : Fit F T tab φ) (h : echo T.types tab k = some b) : φ k = .bool b := by
  unfold echo at h
  split at h
  · rename_i c hc
    cases h
    exact sharp_spec ht hc
  · split at h
    · rename_i hf
      simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
      obtain ⟨d, ⟨m, hm, hd⟩, rfl⟩ := h
      obtain ⟨c, hc⟩ := firm_spec ht hf
      have e := (mirror_spec ht hm hc).2
      rw [sharp_spec ht hd, Val.bool.injEq] at e
      rw [hc, e, Bool.not_not]
    · cases h

def swap : Total → Option Total
  | .eq => some .ne
  | .ne => some .eq
  | _ => none

def joint (T : Types) (o p : Total) (ty : Option Ty) (tys : List (Option Ty)) : Bool := Soft.tested T o ty tys && Soft.tested T p ty tys

def twin (T : Types) (tab : Tab) (k : Nat) : Option Nat :=
  match tab.nodes[k]? with
  | some (.app (.total .eq) ty tys [.name j, .bool false]) => if T.plain (.total .eq) ty tys then match tab.nodes[j]? with
      | some (.app (.total o) u us as) => (swap o).bind fun p => if joint T o p u us then tab.look (.app (.total p) u us as) else none
      | _ => none
    else none
  | some (.app (.total o) u us as) => (swap o).bind fun p => if joint T o p u us && T.plain (.total .eq) u [] then
      (tab.look (.app (.total p) u us as)).bind fun j => tab.look (.app (.total .eq) u [] [.name j, .bool false])
    else none
  | _ => none

theorem swap_got {o p : Total} {ty : Option Ty} {tys : List (Option Ty)} {vs : List Val} (E : F.Exact T.types) (hs : swap o = some p)
    (h : joint T.types o p ty tys = true) :
    ∃ b, got F T (.total o) ty tys vs = .val (some (.bool b)) ∧ got F T (.total p) ty tys vs = .val (some (.bool !b)) := by
  unfold joint at h
  rw [Bool.and_eq_true] at h
  unfold swap at hs
  split at hs <;> cases hs
  · exact Soft.eq_ne E h.1 h.2
  · obtain ⟨b, h1, h2⟩ := Soft.eq_ne (vs := vs) E h.2 h.1
    exact ⟨!b, h2, by rw [Bool.not_not]; exact h1⟩

theorem twin_spec {k m : Nat} (E : F.Exact T.types) (ht : Fit F T tab φ) (h : twin T.types tab k = some m) : m < tab.size ∧ φ k = φ m := by
  unfold twin at h
  split at h
  · rename_i ty tys j hn
    split at h
    · rename_i hp
      split at h
      · rename_i o u us as hj
        rw [Option.bind_eq_some_iff] at h
        obtain ⟨p, hs, h⟩ := h
        split at h
        · rename_i hq
          have hm := look_spec h
          refine ⟨(Array.getElem?_eq_some_iff.mp hm).1, ?_⟩
          obtain ⟨b, h1, h2⟩ := swap_got (vs := Tm.evals F T φ as) E hs hq
          have e1 := ht.node j _ hj
          have e2 := ht.node m _ hm
          simp only [Tm.eval, h1, h2, Got.out] at e1 e2
          rw [← ht.node k _ hn, ← e2]
          simp only [Tm.eval, got_plain hp rfl, runScalar, Got.out, Total.run, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, ← e1, same_false]
        · cases h
      · cases h
    · cases h
  · rename_i o u us as _ hn
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨p, hs, h⟩ := h
    split at h
    · rename_i hq
      rw [Bool.and_eq_true] at hq
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨j, hj, h⟩ := h
      have hm := look_spec h
      have hj := look_spec hj
      refine ⟨(Array.getElem?_eq_some_iff.mp hm).1, ?_⟩
      obtain ⟨b, h1, h2⟩ := swap_got (vs := Tm.evals F T φ as) E hs hq.1
      have e1 := ht.node j _ hj
      have e2 := ht.node k _ hn
      simp only [Tm.eval, h1, h2, Got.out] at e1 e2
      rw [← ht.node m _ hm, ← e2]
      simp only [Tm.eval, got_plain hq.2 rfl, runScalar, Got.out, Total.run, Tm.evals, List.getD_cons_zero, List.getD_cons_succ, ← e1, same_false,
        Bool.not_not]
    · cases h
  · cases h

def softly (T : Types) (tab : Tab) (k : Nat) : Option Tm :=
  match tab.nodes[k]? with
  | some (.app op ty tys as) => match Soft.fold T op ty tys (as.map (plainly T tab)) with
    | some t => some t
    | none => (twin T tab k).map .name
  | _ => none

theorem softly_spec {k : Nat} {t : Tm} (E : F.Exact T.types) (ht : Fit F T tab φ) (h : softly T.types tab k = some t) :
    t.upto tab.size = true ∧ φ k = t.eval F T φ := by
  unfold softly at h
  split at h
  · rename_i op ty tys as hn
    split at h
    · rename_i u hu
      cases h
      obtain ⟨h1, _, h3⟩ := Soft.fold_got (φ := φ) E hu
      refine ⟨h3 _, ?_⟩
      rw [plainly_evals ht] at h1
      rw [← ht.node k _ hn, Tm.eval, h1]; rfl
    · rw [Option.map_eq_some_iff] at h
      obtain ⟨m, hm, rfl⟩ := h
      obtain ⟨h1, h2⟩ := twin_spec E ht hm
      exact ⟨by simpa [Tm.upto] using h1, h2⟩
  · cases h

def better (rs : Aid) (T : Types) (tab : Tab) (k : Nat) : Option Tm :=
  match echo T tab k with
  | some b => some (.bool b)
  | none => if rs.soft then softly T tab k else none

theorem better_spec {rs : Aid} {k : Nat} {t : Tm} (E : rs.Good F T) (ht : Fit F T tab φ) (h : better rs T.types tab k = some t) :
    t.upto tab.size = true ∧ φ k = t.eval F T φ := by
  unfold better at h
  split at h
  · rename_i b hb
    cases h
    exact ⟨rfl, echo_spec ht hb⟩
  · split at h
    · rename_i e; exact softly_spec (E e) ht h
    · cases h

def tidy (rs : Aid) (T : Types) (d : Option Vid) (r : Tab × Half) : Tab × Half :=
  match d with
  | some v => match r.2.env[v]? with
    | some (.name k) => match better rs T r.1 k with
      | some t => (r.1, { r.2 with env := r.2.env.insert v t })
      | none => r
    | _ => r
  | none => r

theorem tidy_moved {rs : Aid} (E : rs.Good F T) {d : Option Vid} {r : Tab × Half} {f' : Frame} {ψ : Nat → Val}
    (m : Moved F T M tab φ h r.1 r.2 f' ψ) : Moved F T M tab φ h (tidy rs T.types d r).1 (tidy rs T.types d r).2 f' ψ := by
  unfold tidy
  split
  · split
    · rename_i v k hk
      split
      · rename_i t hb
        have e := (m.half.env _ _ hk).2
        obtain ⟨h1, h2⟩ := better_spec E m.fit hb
        exact ⟨m.fit, m.agree, m.size, m.half.bindTo h1 (by rw [e]; exact h2), m.pick, m.dest⟩
      · exact m
    · exact m
  · exact m

variable {J : Court} {K : Duo} {x x' : Cfg} {k : Nat} {i o : Bool}

def soloTop (J : Court) (x : Cfg) (a : Inst) : Option Cfg :=
  (solo J.rules J.sures J.depth J.A.tab x.tab x.top a).map fun r => x.withTop (tidy J.aid J.A.tab.types a.res r)

def soloOut (J : Court) (x : Cfg) (a : Inst) : Option Cfg :=
  (solo J.rules J.sures J.depth J.A.tab x.tab x.out a).map fun r => x.withOut (tidy J.aid J.A.tab.types a.res r)

theorem soloTop_good (H : Fair J K) {a : Inst} (hc : x.top.code = some (.inl a)) (hs : soloTop J x a = some x')
    (next : Good K x' k true o) : Good K x (k + 1) i o := by
  intro φ f fs g n m sh
  refine Goal.on fun s t on => ?_
  unfold soloTop at hs
  simp only [Option.map_eq_some_iff] at hs
  obtain ⟨⟨tab', h'⟩, h1, h2⟩ := hs
  rw [← H.a] at h1
  obtain ⟨hp, v, ψ, h3, h4⟩ := solo_spec sh.fit sh.top (on.fineIn H.sane) rfl hc h1
  refine Goal.pureIn (sh.top.code.trans hc) hp (fun q e => by rw [show inputs K.W.toFixed K.A f a = _ from rfl, h3] at e; cases e)
    fun u hu => ?_
  rw [show inputs K.W.toFixed K.A f a = _ from rfl, h3] at hu
  cases hu
  exact next ψ _ fs g n m (h2 ▸ H.a ▸ sh.moveTop (tidy_moved H.good (d := a.res) (r := (tab', h')) h4) rfl rfl)

theorem soloOut_good (H : Fair J K) {a : Inst} (hc : x.out.code = some (.inl a)) (hs : soloOut J x a = some x')
    (next : Good K x' k i true) : Good K x (k + 1) i o := by
  intro φ f fs g n m sh
  refine Goal.on fun s t on => ?_
  unfold soloOut at hs
  simp only [Option.map_eq_some_iff] at hs
  obtain ⟨⟨tab', h'⟩, h1, h2⟩ := hs
  rw [← H.a] at h1
  obtain ⟨hp, v, ψ, h3, h4⟩ := solo_spec sh.fit sh.out (on.fineOut H.sane) H.sane.tab.symm hc h1
  refine Goal.pureOut (v := v) (sh.out.code.trans hc) hp ?_ (next ψ f fs _ n m (h2 ▸ H.a ▸ sh.moveOut (tidy_moved H.good (d := a.res) (r := (tab', h')) h4) rfl))
  have e : inputs K.W.toFixed K.B g a = a.args.map (opnd K.W.toFixed K.A.tab g.env) := by simp only [inputs, H.sane.tab]
  rw [← H.sane.tab, e]
  exact h3

def oneTop (J : Court) (x : Cfg) : Option Cfg :=
  match x.top.code with
  | some (.inl a) => if a.op = .slot then slotTop x a else soloTop J x a
  | some (.inr e) => goTop J x e
  | none => none

def oneOut (J : Court) (x : Cfg) : Option Cfg :=
  match x.out.code with
  | some (.inl a) => if a.op = .slot then slotOut x a else soloOut J x a
  | some (.inr e) => goOut J x e
  | none => none

end Ir.Arms

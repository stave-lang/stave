import IrMem.WordFlow
set_option autoImplicit false

namespace Ir.Opt.Word

variable {W : World} {w : Word} {P : Plan} {A B : Module} {hd : Head}

def Stands (F : Fixed) (T : Tables) (sh : Shape) (w : Word) (n : Mem) : Prop := ∃ v, ∀ n', Aside w n n' → Ready F T sh w n' v

def Shows (F : Fixed) (T : Tables) (gt : Getter) (w : Word) (n : Mem) : Prop := ∃ v, Given F T gt w n v

def Shy (W : World) (w : Word) (n : Mem) (o : Ask) (as : List Val) : Prop :=
  ∀ m r seen m', Off w n m → W.outside o as m r seen m' →
    ∃ n', W.outside o as n r seen n' ∧ Off w n' m' ∧ held w n' = held w n ∧ held w m' = held w m

structure Watched (W : World) (A : Module) (P : Plan) (w : Word) (s : State) : Prop where
  placed : ∀ a q, W.fnAt a = some q → P.isOpen q = true
  blind : ∀ f fs, s.frames = f :: fs → P.isFree f.fn = false → (∀ i, A.code f = some (.inl i) → P.strong f.fn i = false ∧ P.call? i = none) →
    Blind W.toFixed A w s
  shy : ∀ f fs i o c as k, s.frames = f :: fs → A.code f = some (.inl i) → P.strong f.fn i = false → i.op = .sys o →
    step W.toFixed A c s = .ask (.sys o) as k → Shy W w s.mem (.sys o) as
  stands : ∀ f fs, s.frames = f :: fs → sited P A f.fn = true → Stands W.toFixed A.tab P.shape w s.mem ∧
    ∀ g gt, P.get = some (g, gt) → Shows W.toFixed A.tab gt w s.mem

def Spotted (P : Plan) (T : Types) (w : Word) (f : Frame) : Prop :=
  ∀ v a x o, P.shape.off T = some o → P.spot f.fn v = some a → f.env[v]? = some x → x.word + o = w + a

def Echoed (P : Plan) (f : Frame) : Prop := ∀ p ∈ P.near f.fn f.blk, ∀ r, P.echo f.fn p = some r → ∀ x, f.env[p]? = some x → f.env[r]? = some x

structure Kept (W : World) (A : Module) (P : Plan) (w : Word) (s : State) : Prop extends Watched W A P w s where
  bound : ∀ f fs a v, s.frames = f :: fs → A.block? f.fn f.blk = some a → v ∈ a.usesAt f.pos → (f.env[v]?).isSome = true
  spotted : ∀ f fs, s.frames = f :: fs → Spotted P A.tab.types w f
  echoed : ∀ f fs, s.frames = f :: fs → Echoed P f

def Good (W : World) (A : Module) (P : Plan) (w : Word) (s : State) : Prop := ∀ tr s', Runs W A s tr s' → Kept W A P w s'

theorem Good.runs {s s' : State} {tr : List Event} (h : Good W A P w s) (k : Runs W A s tr s') : Good W A P w s' := fun _ _ x => h _ _ (k.append x)
theorem Good.here {s : State} (h : Good W A P w s) : Kept W A P w s := h _ _ (.here s)

theorem thread_mem {F : Fixed} {T : Tables} {m m' : Mem} {fill : Raw} {ty : Option Ty} {tys : List (Option Ty)} {as : List Val} {v : Option Val}
    (h : act F T m fill .threadBlock ty tys as = .val v m') : m' = m := by
  unfold act at h
  dsimp only at h
  rw [ite_eq_right (by simp [Types.param, Op.lanewise, Op.scalar])] at h
  split at h
  · exact loadAt_val h
  · cases h; rfl

theorem Stands.off {F : Fixed} {T : Tables} {sh : Shape} {n m : Mem} (h : Stands F T sh w n) (k : Off w n m) : ∃ v, Ready F T sh w m v := by
  obtain ⟨v, h⟩ := h
  obtain ⟨h1, h2, h3⟩ := h (sans w n) (sans_aside n)
  have hl := sans_less k
  refine ⟨v, Mem.reach_less hl h1, fun fill => ?_, h3⟩
  obtain ⟨fill', q⟩ := act_less F T hl fill .threadBlock sh.first.ty sh.first.tys []
  rw [h2 fill'] at q
  generalize ha : act F T m fill .threadBlock sh.first.ty sh.first.tys [] = a at q
  cases q with
  | val q => rw [thread_mem ha]
  | same _ q => exact absurd rfl (q _ _)

def like (w : Word) (n m : Mem) : Mem := n.write w (held w m)

theorem held_length {n : Mem} : (held w n).length = 4 := by simp [held, Mem.cells]

theorem like_aside {n m : Mem} : Aside w n (like w n m) := (write_aside n held_length).symm

theorem held_like {n m : Mem} : held w (like w n m) = held w m := held_write n held_length

theorem like_less {n m : Mem} (h : Off w n m) : (like w n m).Less m :=
  less_of_held (like_aside.symm.off h) fun _ _ _ e => by rw [held_like] at e; exact e

structure After (word : Bool) (φ : Fact) (w : Word) (n m n1 m1 : Mem) : Prop where
  off : Off w n1 m1
  less : φ.e = true → n1.Less m1
  held : word = true → held w n1 = held w n
  out : word = true → Within (Word.held w m) (Word.held w m1)

theorem After.ext {b : Bool} {φ : Fact} {n m n1 m1 : Mem} (h : After b φ w n m n1 m1) (hb : b = true) : Ext (seen w n m) (seen w n1 m1) := ⟨h.held hb, h.out hb⟩

theorem past_fixed (φ : Fact) (b : Bool) : fixed (φ.past b).v = (φ.past b).v := by
  cases b
  · rfl
  · exact fixed_fixed φ.v

theorem After.holds {F : Fixed} {φ : Fact} {b : Bool} {e e' : Env} {n m n1 m1 : Mem} (h : After b φ w n m n1 m1) (k : Holds P A hd w F φ e n m) :
    Holds P A hd w F (φ.past b) e' n1 m1 := by
  refine ⟨h.off, h.less, fun x hx => ?_, fun he z t hx i hi x hb => ?_⟩
  rotate_left
  · cases b with
    | false => cases hx
    | true => exact h.out rfl i hi x (k.out he z t hx i hi x hb)
  cases b with
  | false => cases hx
  | true =>
    obtain ⟨h1, z, t, rfl⟩ := fixed_spec hx
    rw [h.held rfl]
    obtain ⟨k1, k2, _⟩ := k.word _ h1
    exact ⟨k1, k2, fun v e => by cases e⟩

theorem Mate.mono {F : Fixed} {σ : FnId → Sub} {R R' : Mem → Mem → Prop} {E E' : End → End → Prop} {i j : Inst} {f g : Frame} {fs gs : List Frame} {a o : Out}
    (h : Mate A B F σ R E i j f fs g gs a o) (hR : ∀ x y, R x y → R' x y) (hE : ∀ x y, E x y → E' x y) : Mate A B F σ R' E' i j f fs g gs a o := by
  cases h with
  | go h1 h2 => exact .go h1 (hR _ _ h2)
  | call h1 h2 h3 h4 h6 h5 => exact .call h1 h2 h3 h4 h6 (hR _ _ h5)
  | sys h => exact .sys h
  | extern h1 h2 => exact .extern h1 h2
  | fin h => exact .fin (hE _ _ h)
  | bad => exact .bad

theorem MateT.mono {F : Fixed} {σ : FnId → Sub} {R R' : Mem → Mem → Prop} {E E' : End → End → Prop} {e : Term} {f g : Frame} {fs gs : List Frame} {a o : Out}
    (h : MateT A B F σ R E e f g fs gs a o) (hR : ∀ x y, R x y → R' x y) (hE : ∀ x y, E x y → E' x y) : MateT A B F σ R' E' e f g fs gs a o := by
  cases h with
  | jump h1 h2 h3 h5 h4 => exact .jump h1 h2 h3 h5 (hR _ _ h4)
  | ret h1 h2 => exact .ret h1 (hR _ _ h2)
  | bad => exact .bad
  | fin h => exact .fin (hE _ _ h)

theorem beside_next {n m : Mem} {a : Out} {X : List Frame} {n1 m1 : Mem} {φ : Fact} (h : Beside w n (like w n m) a (.next ⟨X, n1⟩)) (hl : n1.Less m1)
    (he : φ.e = true → n.Less m) : ∃ y, a = .next ⟨X, y⟩ ∧ After true φ w n m y m1 := by
  cases h with
  | next h1 h2 h3 =>
    have out : Within (held w m) (held w m1) := by rw [← held_like (n := n), ← h3]; exact held_less hl
    exact ⟨_, rfl, h1.off (.of_less hl), fun e => less_of_held (h1.off (.of_less hl)) fun i hi b hb => out i hi b (held_less (he e) i hi b (by rw [← h2]; exact hb)), fun _ => h2, fun _ => out⟩

theorem beside_fin {n n0 : Mem} {a : Out} {e e' : End} (h : Beside w n n0 a (.fin e)) (hl : e.Less e') : ∃ y, a = .fin y ∧ EndOff w y e' := by
  cases h with
  | ret h =>
    cases e' with
    | ret => exact ⟨_, rfl, hl.1, h.off (.of_less hl.2)⟩
    | trap => exact hl.elim
    | wrong => exact hl.elim
  | trap h =>
    cases e' with
    | ret => exact hl.elim
    | trap => exact ⟨_, rfl, hl.1, hl.2.1, h.off (.of_less hl.2.2)⟩
    | wrong => exact hl.elim
  | wrong => exact ⟨_, rfl, trivial⟩

theorem beside_wrong {n n0 : Mem} {a : Out} {x : Wrong} (h : Beside w n n0 a (.fin (.wrong x))) : a = .fin (.wrong x) := by cases h; rfl

theorem mate_beside {F : Fixed} {σ : FnId → Sub} {n m : Mem} {a a0 o : Out} {φ : Fact} {i j : Inst} {f g : Frame} {fs gs : List Frame} (hb : Beside w n (like w n m) a a0)
    (hm : Mate A B F σ Mem.Less End.Less i j f fs g gs a0 o) (he : φ.e = true → n.Less m) :
    Mate A B F σ (After true φ w n m) (EndOff w) i j f fs g gs a o := by
  cases hm with
  | go h1 h2 => obtain ⟨y, rfl, h⟩ := beside_next hb h2 he; exact .go h1 h
  | call h1 h2 h3 h4 h6 h5 => obtain ⟨y, rfl, h⟩ := beside_next hb h5 he; exact .call h1 h2 h3 h4 h6 h
  | sys h => cases hb; exact .sys h
  | extern h1 h2 => cases hb; exact .extern h1 h2
  | fin h => obtain ⟨y, rfl, h⟩ := beside_fin hb h; exact .fin h
  | bad => cases beside_wrong hb; exact .bad

theorem mateT_beside {F : Fixed} {σ : FnId → Sub} {n m : Mem} {a a0 o : Out} {φ : Fact} {e : Term} {f g : Frame} {fs gs : List Frame} (hb : Beside w n (like w n m) a a0)
    (hm : MateT A B F σ Mem.Less End.Less e f g fs gs a0 o) (he : φ.e = true → n.Less m) :
    MateT A B F σ (After true φ w n m) (EndOff w) e f g fs gs a o := by
  cases hm with
  | jump h1 h2 h3 h5 h4 => obtain ⟨y, rfl, h⟩ := beside_next hb h4 he; exact .jump h1 h2 h3 h5 h
  | ret h1 h2 => obtain ⟨y, rfl, h⟩ := beside_next hb h2 he; exact .ret h1 h
  | fin h => obtain ⟨y, rfl, h⟩ := beside_fin hb h; exact .fin h
  | bad => cases beside_wrong hb; exact .bad

theorem uses_inst {f : Frame} {fs : List Frame} {n : Mem} (kept : Kept W A P w ⟨f :: fs, n⟩) {i : Inst} (ca : A.code f = some (.inl i)) :
    ∀ v, .val v ∈ i.args → (f.env[v]?).isSome = true := by
  intro v hv
  unfold Module.code at ca
  obtain ⟨a, h1, h2⟩ := Option.map_eq_some_iff.mp ca
  refine kept.bound f fs a v rfl h1 ?_
  unfold Block.usesAt
  split at h2
  · rename_i e; cases h2; rw [e]; exact List.mem_flatMap.mpr ⟨_, hv, by simp [Opnd.uses]⟩
  · cases h2

theorem uses_term {f : Frame} {fs : List Frame} {n : Mem} (kept : Kept W A P w ⟨f :: fs, n⟩) {x : Term} (ca : A.code f = some (.inr x)) :
    ∀ v ∈ x.uses, (f.env[v]?).isSome = true := by
  intro v hv
  unfold Module.code at ca
  obtain ⟨a, h1, h2⟩ := Option.map_eq_some_iff.mp ca
  refine kept.bound f fs a v rfl h1 ?_
  unfold Block.usesAt
  split at h2
  · cases h2
  · rename_i e; cases h2; rw [e]; exact hv

theorem echo_some {q : FnId} {v r : Vid} (h : P.echo q v = some r) : ∃ s, P.echoes.getD q none = some s := by
  unfold Plan.echo at h
  cases k : P.echoes.getD q none with
  | none => rw [k] at h; cases h
  | some s => exact ⟨s, rfl⟩

theorem echoesOk_spec {q : FnId} (h : P.echoesOk A q = true) {v r : Vid} (k : P.echo q v = some r) : P.near q 0 = [] ∧ ∀ (b : Bid) (a : Block), A.block? q b = some a → P.echoBlock A q b a = true := by
  obtain ⟨s, hs⟩ := echo_some k
  unfold Plan.echoesOk at h
  rw [hs] at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, List.isEmpty_iff] at h
  refine ⟨h.1, fun b a ha => ?_⟩
  have := h.2 b (by
    unfold Module.block? at ha
    obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.mp ha
    rw [h1]; exact (Array.getElem?_eq_some_iff.mp h2).1)
  rw [ha] at this; exact this

theorem heard_near {q : FnId} {k : Bid} {v r : Vid} (h : P.heardIn q k v = true) (e : P.echo q v = some r) : v ∈ P.near q k := by
  unfold Plan.heardIn at h
  rw [e] at h
  simpa using h

theorem hears_of {f : Frame} {fs : List Frame} {n : Mem} (kept : Kept W A P w ⟨f :: fs, n⟩) {v : Vid} (some_ : (f.env[v]?).isSome = true)
    (ok : ∀ r, P.echo f.fn v = some r → P.heardIn f.fn f.blk v = true) : Hears (P.hear f.fn) f.env v := by
  unfold Hears Plan.hear
  split
  · exact ⟨v, rfl, rfl⟩
  · cases he : P.echo f.fn v with
    | none => exact ⟨v, rfl, rfl⟩
    | some r =>
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp some_
      exact ⟨r, rfl, by rw [hx, kept.echoed f fs rfl v (heard_near (ok r he) he) r he x hx]⟩

theorem hears_inst (H : P.Ok A B) {f : Frame} {fs : List Frame} {n : Mem} (kept : Kept W A P w ⟨f :: fs, n⟩) {i : Inst} (ca : A.code f = some (.inl i)) :
    ∀ v, .val v ∈ i.args → Hears (P.hear f.fn) f.env v := by
  intro v hv
  refine hears_of kept (uses_inst kept ca v hv) fun r he => ?_
  unfold Module.code at ca
  obtain ⟨a, h1, h2⟩ := Option.map_eq_some_iff.mp ca
  have ok := (echoesOk_spec (H.echoes f.fn) he).2 _ a h1
  simp only [Plan.echoBlock, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, List.all_eq_true] at ok
  split at h2
  · rename_i e; cases h2
    exact (ok.1.1 i (Array.mem_of_getElem? e)).2 _ hv
  · cases h2

theorem hears_term (H : P.Ok A B) {f : Frame} {fs : List Frame} {n : Mem} (kept : Kept W A P w ⟨f :: fs, n⟩) {x : Term} (ca : A.code f = some (.inr x)) :
    ∀ v ∈ x.uses, Hears (P.hear f.fn) f.env v := by
  intro v hv
  refine hears_of kept (uses_term kept ca v hv) fun r he => ?_
  unfold Module.code at ca
  obtain ⟨a, h1, h2⟩ := Option.map_eq_some_iff.mp ca
  have ok := (echoesOk_spec (H.echoes f.fn) he).2 _ a h1
  simp only [Plan.echoBlock, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, List.all_eq_true] at ok
  split at h2
  · cases h2
  · cases h2; exact ok.1.2 v hv

theorem heard_uses {κ : Sub} {e : Env} {as : List Opnd} (h : ∀ v, .val v ∈ as → Hears κ e v) (k : ∀ v, .val v ∈ as → (e[v]?).isSome = true) :
    ∀ u, .val u ∈ as.map (reOp κ) → (e[u]?).isSome = true := by
  intro u hu
  obtain ⟨a, ha, e1⟩ := List.mem_map.mp hu
  cases a with
  | val v =>
    obtain ⟨z, h1, h2⟩ := h v ha
    have : z = u := by have := h1.symm.trans e1; cases this; rfl
    subst this
    rw [h2]; exact k v ha
  | _ => cases e1

theorem opnd_uses {κ : Sub} {a : Opnd} {u : Vid} (h : u ∈ (reOp κ a).uses) (k : ∀ v ∈ a.uses, ∃ z, κ v = .val z) : ∃ v ∈ a.uses, κ v = .val u := by
  cases a with
  | val v =>
    obtain ⟨z, hz⟩ := k v (by simp [Opnd.uses])
    have h : u ∈ (κ v).uses := h
    rw [hz] at h
    simp only [Opnd.uses, List.mem_singleton] at h
    subst h
    exact ⟨v, by simp [Opnd.uses], hz⟩
  | _ => simp [reOp, Opnd.uses] at h

theorem target_uses {κ : Sub} {t : Target} {u : Vid} (h : u ∈ (reTarget κ t).uses) (k : ∀ v ∈ t.uses, ∃ z, κ v = .val z) : ∃ v ∈ t.uses, κ v = .val u := by
  obtain ⟨b, hb, h1⟩ := List.mem_flatMap.mp h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
  obtain ⟨v, h2, h3⟩ := opnd_uses h1 fun v hv => k v (List.mem_flatMap.mpr ⟨a, ha, hv⟩)
  exact ⟨v, List.mem_flatMap.mpr ⟨a, ha, h2⟩, h3⟩

theorem term_uses {κ : Sub} {x : Term} {u : Vid} (h : u ∈ (reTerm κ x).uses) (k : ∀ v ∈ x.uses, ∃ z, κ v = .val z) : ∃ v ∈ x.uses, κ v = .val u := by
  cases x with
  | br t => exact target_uses h k
  | cbr c s t =>
    simp only [reTerm, Term.uses, List.mem_append] at h k ⊢
    rcases h with (h | h) | h
    · obtain ⟨v, h1, h2⟩ := opnd_uses h fun v hv => k v (.inl (.inl hv)); exact ⟨v, .inl (.inl h1), h2⟩
    · obtain ⟨v, h1, h2⟩ := target_uses h fun v hv => k v (.inl (.inr hv)); exact ⟨v, .inl (.inr h1), h2⟩
    · obtain ⟨v, h1, h2⟩ := target_uses h fun v hv => k v (.inr hv); exact ⟨v, .inr h1, h2⟩
  | switch c cs d =>
    simp only [reTerm, Term.uses, List.mem_append, List.mem_flatMap] at h k ⊢
    rcases h with (h | ⟨p, hp, h⟩) | h
    · obtain ⟨v, h1, h2⟩ := opnd_uses h fun v hv => k v (.inl (.inl hv)); exact ⟨v, .inl (.inl h1), h2⟩
    · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
      obtain ⟨v, h1, h2⟩ := target_uses h fun v hv => k v (.inl (.inr ⟨p0, hp0, hv⟩)); exact ⟨v, .inl (.inr ⟨p0, hp0, h1⟩), h2⟩
    · obtain ⟨v, h1, h2⟩ := target_uses h fun v hv => k v (.inr hv); exact ⟨v, .inr h1, h2⟩
  | ret o =>
    cases o with
    | none => simp [reTerm, Term.uses] at h
    | some a => exact opnd_uses h k
  | unreachable => simp [reTerm, Term.uses] at h

theorem load_step {F : Fixed} {M : Module} {c : Choice} {f : Frame} {fs X : List Frame} {n n1 : Mem} {i : Inst} (ca : M.code f = some (.inl i)) (hi : i.op = .load)
    (h : step F M c ⟨f :: fs, n⟩ = .next ⟨X, n1⟩) : n1 = n := by
  rw [step_inst ca] at h
  unfold stepInst at h
  rw [ite_eq_right (by rw [hi]; simp), hi, act_load] at h
  unfold loadAt at h
  split at h <;> cases h
  rfl

theorem mate_load {F : Fixed} {σ : FnId → Sub} {n m : Mem} {a o : Out} {φ : Fact} {i j : Inst} {f g : Frame} {fs gs : List Frame}
    (hm : Mate A B F σ Mem.Less End.Less i j f fs g gs a o) (ha : ∀ X n1, a = .next ⟨X, n1⟩ → n1 = n) (ho : ∀ X m1, o = .next ⟨X, m1⟩ → m1 = m) :
    Mate A B F σ (After true φ w n m) (EndOff w) i j f fs g gs a o := by
  cases hm with
  | go h1 h2 => have x := ha _ _ rfl; have y := ho _ _ rfl; subst x y; exact .go h1 ⟨.of_less h2, fun _ => h2, fun _ => rfl, fun _ _ _ _ => id⟩
  | call h1 h2 h3 h4 h6 h5 => have x := ha _ _ rfl; have y := ho _ _ rfl; subst x y; exact .call h1 h2 h3 h4 h6 ⟨.of_less h5, fun _ => h5, fun _ => rfl, fun _ _ _ _ => id⟩
  | sys h => exact .sys h
  | extern h1 h2 => exact .extern h1 h2
  | fin h => exact .fin (.of_less h)
  | bad => exact .bad

theorem lift_inst (H : P.Ok A B) {f g : Frame} {fs gs : List Frame} {n m : Mem} {φ : Fact} {e : Env} (kept : Kept W A P w ⟨f :: fs, n⟩)
    (holds : Holds P A hd w W.toFixed φ e n m) (same : Same W.toFixed A.tab (P.sub f.fn) f g) {i j : Inst} (re : ReInst (P.sub f.fn) (heard (P.hear f.fn) i) j) (pos : i.op = .slot → f.pos = g.pos)
    (ca : A.code f = some (.inl i)) (cb : B.code g = some (.inl j)) (no : P.call? i = none) (hs : P.strong f.fn i = true → φ.e = true) {c : Choice} {o : Out}
    (hB : step W.toFixed B c ⟨g :: gs, m⟩ = o) (ho : o ≠ .noChoice) :
    ∃ c', Mate A B W.toFixed P.sub (After (P.keeps f.fn i) φ w n m) (EndOff w) i j f fs g gs (step W.toFixed A c' ⟨f :: fs, n⟩) o := by
  have hB' := hB
  rw [step_inst cb] at hB
  have hears := hears_inst H kept ca
  have uses := heard_uses hears (uses_inst kept ca)
  cases h : P.strong f.fn i with
  | true =>
    have hl := holds.less (hs h)
    obtain ⟨c', k⟩ := inst_mate (fs := fs) H.peers hl same re uses pos hB ho
    rw [stepInst_heard hears, ← step_inst ca] at k
    replace k := k.heard
    refine ⟨c', ?_⟩
    by_cases hi : i.op = .load
    · have : P.keeps f.fn i = true := by unfold Plan.keeps; simp [hi]
      rw [this]
      exact mate_load k (fun X n1 e => load_step ca hi e) fun X m1 e => load_step cb (re.op ▸ hi) (hB'.trans e)
    · have : P.keeps f.fn i = false := by unfold Plan.keeps; simp [hi, h]
      rw [this]
      exact k.mono (fun x y l => ⟨.of_less l, fun _ => l, fun e => (by cases e), fun e => by cases e⟩) fun _ _ => EndOff.of_less
  | false =>
    have : P.keeps f.fn i = true := by unfold Plan.keeps; simp [h]
    rw [this]
    have free : P.isFree f.fn = false := by
      unfold Plan.strong at h
      exact (Bool.or_eq_false_iff.mp h).1
    have blind := kept.blind f fs rfl free fun j hj => by rw [ca] at hj; cases hj; exact ⟨h, no⟩
    obtain ⟨c', k⟩ := inst_mate (fs := fs) H.peers (like_less holds.off) same re uses pos hB ho
    rw [stepInst_heard hears, ← step_inst ca] at k
    replace k := k.heard
    exact ⟨c', mate_beside (blind (like w n m) like_aside c') k holds.less⟩

theorem lift_term (H : P.Ok A B) {f g : Frame} {fs gs : List Frame} {n m : Mem} {φ : Fact} {e : Env} (kept : Kept W A P w ⟨f :: fs, n⟩)
    (holds : Holds P A hd w W.toFixed φ e n m) (same : Same W.toFixed A.tab (P.sub f.fn) f g) (len : fs = [] ↔ gs = []) {x u : Term} (ca : A.code f = some (.inr x))
    (cb : B.code g = some (.inr u)) (near : reaches B f.fn (P.outs A f.fn x) u = true) (hs : P.isFree f.fn = true → φ.e = true) {c : Choice} {o : Out}
    (hB : step W.toFixed B c ⟨g :: gs, m⟩ = o) :
    ∃ c' o', Late W.toFixed B o' o ∧ MateT A B W.toFixed P.sub (After (!P.isFree f.fn) φ w n m) (EndOff w) (reTerm (P.hear f.fn) x) f g fs gs (step W.toFixed A c' ⟨f :: fs, n⟩) o' := by
  rw [step_term cb] at hB
  subst hB
  have hears := hears_term H kept ca
  have uses : ∀ v ∈ (reTerm (P.hear f.fn) x).uses, (f.env[v]?).isSome = true ∧ lost (P.sub f.fn v) = false := fun u hu => by
    refine ⟨?_, ?_⟩
    · obtain ⟨v, hv, e⟩ := term_uses hu fun v hv => (hears v hv).imp fun _ h => h.1
      obtain ⟨z, h1, h2⟩ := hears v hv
      have : z = u := by have := h1.symm.trans e; cases this; rfl
      subst this
      rw [h2]; exact uses_term kept ca v hv
    · have ca := ca
      unfold Module.code at ca
      obtain ⟨a, h1, h2⟩ := Option.map_eq_some_iff.mp ca
      split at h2
      · cases h2
      · cases h2; exact H.told h1 u hu
  have late : Late W.toFixed B (stepTerm W.toFixed B g gs m (P.outs A f.fn x)) (stepTerm W.toFixed B g gs m u) := term_late (by rw [← same.fn]; exact near)
  cases h : P.isFree f.fn with
  | true =>
    have hl := holds.less (hs h)
    have k := term_mate (F := W.toFixed) H.peers hl same _ uses len
    rw [stepTerm_heard hears] at k
    exact ⟨c, _, late, by rw [step_term ca]; exact k.mono (fun x y l => ⟨.of_less l, fun _ => l, fun e => (by cases e), fun e => by cases e⟩) fun _ _ => EndOff.of_less⟩
  | false =>
    have blind := kept.blind f fs rfl h fun j hj => by rw [ca] at hj; cases hj
    have k := term_mate (F := W.toFixed) H.peers (like_less holds.off) same _ uses len
    rw [stepTerm_heard hears, ← step_term (c := c) ca] at k
    exact ⟨c, _, late, mateT_beside (blind (like w n m) like_aside c) k holds.less⟩

theorem Lined.gave {F : Fixed} {c : Bool} {N : Nat} {f g : Frame} {φ : Fact} {la lb : List Inst} (h : Lined P A B F c N f g φ la lb) (inj : Inj (P.sub f.fn)) {d d' : Dest}
    (k : Dests (P.sub f.fn) d d') (v : Option Val) : Lined P A B F c N (f.gave d v) (g.gave d' v) φ la lb := ⟨h.loud, h.same.gave inj k v, h.lines⟩

theorem Lined.body {F : Fixed} {c : Bool} {N : Nat} {f g : Frame} {φ : Fact} {la lb : List Inst} (h : Lined P A B F c N f g φ la lb) : (A.body? f.fn).isSome = true := by
  obtain ⟨a, _, _, _, h1, _⟩ := h.lines
  exact block_body h1

theorem Under.gave (H : P.Ok A B) {F : Fixed} {φ : Fact} {κ : Cells × Cells} {f g : Frame} {fs gs : List Frame} (h : Under P A B hd F φ κ (f :: fs) (g :: gs)) {d d' : Dest}
    (k : Dests (P.sub f.fn) d d') (v : Option Val) : Under P A B hd F φ κ (f.gave d v :: fs) (g.gave d' v :: gs) := by
  cases h with
  | loud h1 h2 h3 h4 h5 h6 h7 h8 => exact .loud h1 h2 (h3.gave (H.inj h3.body) k v) h4 h5 h6 h7 h8
  | quiet h1 h2 h3 h4 h5 h6 => rw [sub_quiet h1] at k; exact .quiet h1 (h2.gave inj_val k v) h3 h4 h5 h6

inductive Core (W : World) (P : Plan) (A B : Module) (hd : Head) (w : Word) : State → State → Prop
  | mk {φ : Fact} {f g : Frame} {fs gs : List Frame} {n m : Mem} : Holds P A hd w W.toFixed φ f.env n m → Under P A B hd W.toFixed φ (seen w n m) (f :: fs) (g :: gs) →
      Core W P A B hd w ⟨f :: fs, n⟩ ⟨g :: gs, m⟩

def left (B : Module) (t : State) : Nat :=
  match t.frames with
  | g :: _ => match B.block? g.fn g.blk with | some b => b.insts.size - g.pos | none => 0
  | [] => 0

inductive Meets (W : World) (P : Plan) (A B : Module) (hd : Head) (w : Word) (n m : Mem) : Out → Out → Prop
  | next {x y : State} : Core W P A B hd w x y → Meets W P A B hd w n m (.next x) (.next y)
  | hop {x y z : State} : Core W P A B hd w x z → (∀ c, step W.toFixed B c y = .next z) → Meets W P A B hd w n m (.next x) (.next y)
  | ask {o : Ask} {as : List Val} {k k' : List UInt8 → Mem → State} : Off w n m → (∀ r seen m', W.outside o as m r seen m' →
      ∃ n', W.outside o as n r seen n' ∧ Core W P A B hd w (k r n') (k' r m')) → Meets W P A B hd w n m (.ask o as k) (.ask o as k')
  | fin {e e' : End} : EndOff w e e' → Meets W P A B hd w n m (.fin e) (.fin e')
  | bad {x : Wrong} {o : Out} : Meets W P A B hd w n m (.fin (.wrong x)) o

theorem past_le {φ ψ : Fact} {b : Bool} (h1 : ψ.e = true → φ.e = true) (h2 : ψ.v = none ∧ ψ.o = none ∨ (b = true ∧ ψ.v = fixed φ.v ∧ ψ.o = φ.o ∧ (φ.e = true → ψ.e = true))) :
    ψ.le (φ.past b) = true := by
  rw [Fact.le_iff]
  rcases h2 with ⟨h2, h3⟩ | ⟨rfl, h2, h3, h4⟩
  · exact ⟨h1, fun k e => (by rw [h2] at e; cases e), fun _ k e => by rw [h3] at e; cases e⟩
  · refine ⟨h1, fun k e => h2.symm.trans e, fun e k e' => ?_⟩
    have : φ.e = false := by
      cases h : φ.e with
      | false => rfl
      | true => rw [h4 h] at e; cases e
    unfold Fact.out Fact.past
    rw [this]; exact h3.symm.trans e'

theorem strong_rule {q : FnId} {i : Inst} {φ ψ : Fact} (h : P.rule A q i φ = some ψ) (hs : P.strong q i = true) : φ.e = true := by
  unfold Plan.rule at h
  rw [ite_eq_left hs] at h
  split at h
  · assumption
  · cases h

theorem into_quiet {g : FnId} {φ ψ : Fact} (h : P.into A g φ = some ψ) (hq : P.isQuiet g = true) : ψ = φ.past true := by
  unfold Plan.into at h
  rw [ite_eq_left hq] at h; cases h; rfl

theorem into_extern {g : FnId} {φ ψ : Fact} (h : P.into A g φ = some ψ) (hb : A.body? g = none) (hq : P.isQuiet g = false) : φ.e = true ∧ ψ = ⟨true, none, none⟩ := by
  unfold Plan.into at h
  rw [hq, hb] at h
  simp only [Bool.false_eq_true, ite_false, Option.isNone_none, ite_true] at h
  split at h
  · rename_i he; cases h; exact ⟨he, rfl⟩
  · cases h

theorem into_loud {g : FnId} {φ ψ : Fact} (h : P.into A g φ = some ψ) (hb : (A.body? g).isSome = true) (hq : P.isQuiet g = false) :
    (P.needs g = true → φ.e = true) ∧ ψ = ⟨P.gives φ.e g, if P.isStill g then fixed φ.v else none, if P.isStill g then φ.out else none⟩ := by
  unfold Plan.into at h
  rw [hq] at h
  simp only [Bool.false_eq_true, ite_false] at h
  split at h
  · rename_i hn; rw [Option.isNone_iff_eq_none] at hn; rw [hn] at hb; cases hb
  · split at h
    · cases h
    · rename_i hn
      cases h
      refine ⟨fun k => ?_, rfl⟩
      cases he : φ.e
      · simp [k, he] at hn
      · rfl

theorem hook_spec {g : FnId} {φ ψ : Fact} (h : P.hook A φ = some ψ) (t : A.tab.init = some g) : ∃ ψ', P.into A g φ = some ψ' ∧ ψ = if P.isQuiet g then ⟨ψ'.e && φ.e, ψ'.v, ψ'.o⟩ else ⟨ψ'.e && φ.e, none, none⟩ := by
  unfold Plan.hook at h
  rw [t] at h
  obtain ⟨ψ', h1, h2⟩ := Option.map_eq_some_iff.mp h
  exact ⟨ψ', h1, h2.symm⟩

def Carry (P : Plan) (b : Bool) (φ : Fact) (g : FnId) (ψ : Fact) : Prop :=
  (∀ k, ψ.v = some k → b = true ∧ P.isStill g = true ∧ fixed φ.v = some k) ∧ ∀ k, ψ.o = some k → b = true ∧ P.isStill g = true ∧ φ.out = some k

theorem Carry.none {b : Bool} {φ : Fact} {g : FnId} {e : Bool} : Carry P b φ g ⟨e, .none, .none⟩ := ⟨fun _ e => (by cases e), fun _ e => by cases e⟩

theorem Carry.kept {φ : Fact} {g : FnId} {e : Bool} : Carry P true φ g ⟨e, if P.isStill g then fixed φ.v else .none, if P.isStill g then φ.out else .none⟩ := by
  cases h : P.isStill g with
  | false => exact ⟨fun _ e => (by cases e), fun _ e => by cases e⟩
  | true => exact ⟨fun k e => ⟨rfl, h, e⟩, fun k e => ⟨rfl, h, e⟩⟩

theorem keeps_soft {q : FnId} {i : Inst} (h : P.strong q i = false) : P.keeps q i = true := by unfold Plan.keeps; rw [h]; rfl

theorem rule_go {q : FnId} {i : Inst} {φ ψ : Fact} (h : P.rule A q i φ = some ψ) (hc : ∀ g, i.op ≠ .call g) : ψ.le (φ.past (P.keeps q i)) = true := by
  unfold Plan.rule at h
  split at h
  · rename_i hs
    split at h
    · rename_i he
      split at h
      · rename_i g e; exact absurd e (hc g)
      all_goals first | (cases h; done) | (cases h; exact past_le (fun _ => he) (.inl ⟨rfl, rfl⟩))
    · cases h
  · rename_i hs
    have hs : P.strong q i = false := by simpa using hs
    rw [keeps_soft hs]
    split at h
    · rename_i g e; exact absurd e (hc g)
    · cases t : A.tab.init with
      | none => unfold Plan.hook at h; rw [t] at h; cases h; exact past_le id (.inr ⟨rfl, rfl, rfl, id⟩)
      | some g =>
      obtain ⟨ψ', h1, rfl⟩ := hook_spec h t
      cases hq : P.isQuiet g with
      | true => rw [ite_eq_left rfl, into_quiet h1 hq]; exact past_le (fun e => (Bool.and_eq_true_iff.mp e).2) (.inr ⟨rfl, rfl, rfl, fun e => by unfold Fact.past; simp [e]⟩)
      | false => exact past_le (fun e => (Bool.and_eq_true_iff.mp e).2) (.inl ⟨rfl, rfl⟩)
    iterate 2
      split at h
      · rename_i he; cases h; exact past_le (fun _ => he) (.inl ⟨rfl, rfl⟩)
      · cases h
    · cases h; exact past_le id (.inr ⟨rfl, rfl, rfl, id⟩)

theorem rule_extern {F : Fixed} {q g : FnId} {i : Inst} {φ ψ : Fact} (h : P.rule A q i φ = some ψ) (hc : Calls F A.tab i g) (hb : A.body? g = none) (hq : P.isQuiet g = false) :
    φ.e = true ∧ ψ.v = none ∧ ψ.o = none := by
  unfold Plan.rule at h
  split at h
  · split at h
    · rename_i he
      refine ⟨he, ?_⟩
      split at h
      · split at h <;> cases h; exact ⟨rfl, rfl⟩
      all_goals first | (cases h; done) | (cases h; exact ⟨rfl, rfl⟩)
    · cases h
  · cases hc with
    | named e =>
      rw [e] at h
      dsimp only at h
      split at h
      · cases h
      · obtain ⟨h1, rfl⟩ := into_extern h hb hq; exact ⟨h1, rfl, rfl⟩
    | init e t =>
      rw [e] at h
      obtain ⟨ψ', h1, rfl⟩ := hook_spec h t
      rw [hq]; exact ⟨(into_extern h1 hb hq).1, rfl, rfl⟩
    | other e o =>
      rcases e with e | e <;>
      · rw [e] at h
        dsimp only at h
        split at h
        · rename_i he; cases h; exact ⟨he, rfl, rfl⟩
        · cases h

theorem rule_call {F : Fixed} {q g : FnId} {i : Inst} {φ ψ : Fact} (h : P.rule A q i φ = some ψ) (hc : Calls F A.tab i g) (hb : (A.body? g).isSome = true) :
    (P.isQuiet g = true → ψ.le (φ.past (P.keeps q i)) = true) ∧
      (P.isQuiet g = false → (P.needs g = true → φ.e = true) ∧ Carry P (P.keeps q i) φ g ψ ∧ (ψ.e = true → P.gives φ.e g = true ∨
        (φ.e = true ∧ P.all = true ∧ ((∃ a, F.fnAt a = some g) ∨ A.tab.main = some g)))) := by
  unfold Plan.rule at h
  split at h
  · split at h
    · rename_i he
      refine ⟨fun hq => ?_, fun hq => ⟨fun _ => he, ?_⟩⟩
      · split at h
        · split at h <;> cases h; exact past_le (fun _ => he) (.inl ⟨rfl, rfl⟩)
        all_goals first | (cases h; done) | (cases h; exact past_le (fun _ => he) (.inl ⟨rfl, rfl⟩))
      · cases hc with
        | named e =>
          rw [e] at h
          dsimp only at h
          split at h <;> cases h
          exact ⟨.none, fun k => .inl (by rw [he]; simpa [hq] using k)⟩
        | init e t => rw [e] at h; cases h
        | other e o =>
          rcases e with e | e <;>
          · rw [e] at h
            cases h
            exact ⟨.none, fun k => .inr ⟨he, k, o⟩⟩
    · cases h
  · rename_i hs
    have hs : P.strong q i = false := by simpa using hs
    cases hc with
    | named e =>
      rw [e] at h
      dsimp only at h
      split at h
      · cases h
      · refine ⟨fun hq => ?_, fun hq => ?_⟩
        · rw [keeps_soft hs, into_quiet h hq]; exact Fact.le_refl _
        · obtain ⟨h1, rfl⟩ := into_loud h hb hq; rw [keeps_soft hs]; exact ⟨h1, .kept, .inl⟩
    | init e t =>
      rw [e] at h
      obtain ⟨ψ', h1, rfl⟩ := hook_spec h t
      refine ⟨fun hq => ?_, fun hq => ?_⟩
      · rw [hq, ite_eq_left rfl, keeps_soft hs, into_quiet h1 hq]; exact past_le (fun e => (Bool.and_eq_true_iff.mp e).2) (.inr ⟨rfl, rfl, rfl, fun e => by unfold Fact.past; simp [e]⟩)
      · obtain ⟨h2, rfl⟩ := into_loud h1 hb hq; rw [hq]; exact ⟨h2, .none, fun e => .inl (Bool.and_eq_true_iff.mp e).1⟩
    | other e o =>
      rcases e with e | e <;>
      · rw [e] at h
        dsimp only at h
        split at h
        · rename_i he
          cases h
          exact ⟨fun _ => past_le (fun _ => he) (.inl ⟨rfl, rfl⟩), fun _ => ⟨fun _ => he, .none, fun k => .inr ⟨he, k, o⟩⟩⟩
        · cases h

end Ir.Opt.Word

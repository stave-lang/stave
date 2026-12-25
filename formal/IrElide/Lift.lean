import IrElide.Guarded
import IrElide.Begin
import IrElide.Seek
set_option autoImplicit false

namespace Ir.Elide

open Duo (inputs)
open Pass (Base Copied Hop hop_goal)

theorem Made.did {W : World} {B : Tables} {i : Inst} {e : Env} {m m' : Mem} {v : Option Val} (hp : Inst.plain i = true)
    (h : Duo.Did W B i (i.args.map (opnd W.toFixed B e)) m v m') : Made W.toFixed B i e (e.set i.res v) := by
  cases h with
  | val h => exact .val h
  | ask h _ => exact .open h (by simp) (by simp) (by simp) (set_split hp _ _ _)

section
variable {I : FnId → Bool} {Z : Starts} {W : World} {A B : Module}

def Known (W : World) (A : Module) : Prop := ∀ w f, W.fnAt w = some f → (A.fn? f).isSome

def there (I : FnId → Bool) (Z : Starts) (W : World) (A B : Module) (fs : List Frame) (g : Frame) (_ _ : Mem) : Prop := ∃ f, fs = [f] ∧ Near I Z W A B f g
def backward (I : FnId → Bool) (Z : Starts) (W : World) (A B : Module) (fs : List Frame) (f : Frame) (_ _ : Mem) : Prop := ∃ g, fs = [g] ∧ Near I Z W A B f g

def forthPass (I : FnId → Bool) (Z : Starts) (W : World) (A B : Module) : Pass := ⟨W, A, B, fun a b => a = b, there I Z W A B⟩
def backPass (I : FnId → Bool) (Z : Starts) (W : World) (A B : Module) : Pass := ⟨W, B, A, fun a b => a = b, backward I Z W A B⟩

def Calls (W : World) (T : Tables) (a : Inst) (q : FnId) : Prop :=
  a.op = .call q ∨ (∃ w, W.fnAt w = some q) ∨ T.init = some q ∨ T.main = some q

theorem forth_goal (H' : Base (forthPass I Z W A B) (From Z W A) (Reached W B))
    (copies : ∀ u q, origin A B u = some q → (A.fn? u).isNone = true → Copied (forthPass I Z W A B).duo (Met (needs I A B u)) q u) : ∀ (L : Nat) {f g : Frame}, Near I Z W A B f g →
    left A f ≤ L → ∀ (n m : Mem) (i o : Bool) (s t : State), (forthPass I Z W A B).duo.On [f] g n m s t → From Z W A s →
      Walk W A B (forthPass I Z W A B).duo.Cut (L + 2) i o s t := by
  have H := H'.sane
  have tab : A.tab = B.tab := H.tab
  intro L
  induction L using Nat.strongRecOn with
  | _ L ih =>
  intro f g near hL n m i o s t hon from_
  have cut : ∀ {f' g' : Frame} {k} (n m : Mem), Near I Z W A B f' g' → (forthPass I Z W A B).duo.Goal k true true [f'] g' n m := fun n m h =>
    Duo.Goal.cut (.inr ⟨_, rfl, h⟩)
  cases near.view (good_from H.fineA from_ f (by obtain ⟨_, _, _⟩ := hon; rfl)) with
  | gap a cA a1 a2 safe next lt =>
    cases L with
    | zero => omega
    | succ L =>
      obtain ⟨s', st, hon'⟩ := on_skipIn (K := (forthPass I Z W A B).duo) (fill := fun _ => 0) hon cA (by rw [a1]; decide) (safe n _)
      rw [a2] at hon'
      exact .inr (.inr (.inl ⟨s', ⟨_, st, .here _⟩, ih L (Nat.lt_succ_self L) next (by omega) n m true o s' t hon' (from_.step st)⟩))
  | jump e e' x u b b' cA cB hp hp' h1 h2 h3 =>
    refine (?_ : (forthPass I Z W A B).duo.Goal (L + 2) i o _ _ n m) s t hon
    have hp' : e'.pick W.toFixed B.tab g.env = some u := by rw [← tab, near.env]; exact hp'
    refine Duo.Goal.jumpIn (K := (forthPass I Z W A B).duo) cA hp fun b1 hb => ?_
    change A.block? f.fn x.blk = some b1 at hb
    rw [h1] at hb; cases hb
    refine Duo.Goal.jumpOut (K := (forthPass I Z W A B).duo) cB hp' h2 (cut n m ?_)
    show Near I Z W A B _ (g.goto W.toFixed B.tab u b')
    rw [← tab]; exact h3
  | stop e cA cB hp =>
    refine (?_ : (forthPass I Z W A B).duo.Goal (L + 2) i o _ _ n m) s t hon
    cases e with
    | br => cases hp
    | cbr => cases hp
    | switch => cases hp
    | unreachable => exact Duo.Goal.dead (K := (forthPass I Z W A B).duo) cA
    | ret a =>
      exact Duo.Goal.ret H cA cB (by
        show a.map (opnd W.toFixed A.tab f.env) = a.map (opnd W.toFixed B.tab g.env); rw [tab, near.env])
  | swap a q u cA cB ao ho hn met plain next =>
    refine (?_ : (forthPass I Z W A B).duo.Goal (L + 2) i o _ _ n m) s t hon
    have sa : a.op ≠ .slot := by rw [ao]; simp
    have call : ∀ m fill, act W.toFixed A.tab m fill a.op a.ty a.tys (a.args.map (opnd W.toFixed A.tab f.env)) = .call q (a.args.map (opnd W.toFixed A.tab f.env)) false :=
      fun m fill => act_op ao
    obtain ⟨⟨x, x1, x2⟩, ⟨y, y1, y2⟩, sig, enters⟩ := copies u q ho hn
    refine Duo.Goal.at_least (Duo.Goal.callIf (K := (forthPass I Z W A B).duo) (k := 0) (b := { a with op := .call u }) H cA cB sa (by simp)
      (fun fill => call n fill) (fun fill => ?_) rfl x1 x2 y1 y2 sig enters met (fun v n' m' _ _ _ _ _ _ _ => ?_)) (Nat.le_add_left 2 L)
    · show act W.toFixed B.tab m fill (.call u) a.ty a.tys (a.args.map (opnd W.toFixed B.tab g.env)) = _
      rw [← tab, near.env]; rfl
    · refine .inr ⟨_, rfl, ?_⟩
      have := next _ (.open (call ⟨∅, [], 0⟩ fun _ => 0) (by simp) (by simp) (by simp) (give_split f.env a.res false v))
      show Near I Z W A B _ { g with pos := g.pos + 1, env := give (g.env.set none none) (dest a.res false) v }
      rw [near.env]; exact this
  | inst a cA cB pos plain next =>
    refine (?_ : (forthPass I Z W A B).duo.Goal (L + 2) i o _ _ n m) s t hon
    by_cases sa : a.op = .slot
    · refine Duo.Goal.slotIn (K := (forthPass I Z W A B).duo) cA sa fun r hr => ?_
      refine Duo.Goal.slotOut (K := (forthPass I Z W A B).duo) cB sa (r := r) (by rw [near.slots, pos sa]; exact hr) (cut n m ?_)
      have e : ∀ w, Env.set f.env a.res (some w) = f.env ∧ a.res = none ∨ ∃ s, a.res = some s ∧ Env.set f.env a.res (some w) = f.env.insert s w := by
        intro w; cases a.res with
        | none => exact .inl ⟨rfl, rfl⟩
        | some s => exact .inr ⟨s, rfl, rfl⟩
      have := next (f.env.set a.res (some (.addr r.base))) (.slot sa ((e _).imp (fun h => ⟨h.2, h.1⟩) fun ⟨s, h1, h2⟩ => ⟨s, _, h1, h2⟩))
      show Near I Z W A B _ { g with pos := g.pos + 1, env := g.env.set a.res (some (.addr r.base)) }
      rw [near.env]; exact this
    · have eq : inputs W.toFixed B g a = inputs W.toFixed A f a := by simp only [inputs, tab, near.env]
      have same : ∀ m fill, act W.toFixed A.tab m fill a.op a.ty a.tys (inputs W.toFixed A f a) =
          act W.toFixed B.tab m fill a.op a.ty a.tys (inputs W.toFixed B g a) := by
        intro m fill; rw [eq, tab]
      by_cases call : ∃ q as st, act W.toFixed A.tab n (fun _ => 0) a.op a.ty a.tys (inputs W.toFixed A f a) = .call q as st
      · obtain ⟨q, as, st, call⟩ := call
        obtain ⟨c1, _⟩ := act_call call
        refine Duo.Goal.at_least (hop_goal (k := 0) H cA cB sa (fun fill => c1 n fill) (fun fill => (same m fill).symm.trans (c1 m fill))
          (H'.hop hon from_ (by obtain ⟨_, _, h⟩ := hon; exact h) cA cB eq.symm call fun _ => rfl) (fun r n' m' => ?_) (fun v n' m' _ _ _ _ _ _ _ => ?_)) (Nat.le_add_left 2 L)
        · refine cut n' m' ?_
          have := next _ (.open call (by simp) (by simp) (by simp) (set_split plain A.tab.types f.env r))
          show Near I Z W A B _ { g with pos := g.pos + 1, env := g.env.set a.res (answer B.tab.types a.ty r) }
          rw [near.env, ← tab]; exact this
        · refine .inr ⟨_, rfl, ?_⟩
          have := next _ (.open call (by simp) (by simp) (by simp) (give_split f.env a.res st v))
          show Near I Z W A B _ { g with pos := g.pos + 1, env := give (g.env.set none none) (dest a.res st) v }
          rw [near.env]; exact this
      · refine Duo.Goal.at_least (Duo.Goal.both (k := 0) H cA cB sa sa same rfl (.inl rfl) ?_ fun v n' m' d _ _ _ _ => cut n' m' ?_) (Nat.le_add_left 2 L)
        · intro m fill q as st h
          exact call ⟨q, as, st, (act_call h).1 _ _⟩
        · have := next _ (Made.did plain d)
          show Near I Z W A B _ { g with pos := g.pos + 1, env := g.env.set a.res v }
          rw [near.env]; exact this

theorem back_goal (H' : Base (backPass I Z W A B) (Reached W B) (From Z W A))
    (copies : ∀ u q, origin A B u = some q → (A.fn? u).isNone = true → Copied (backPass I Z W A B).duo (Met (needs I A B u)) u q) : ∀ (L : Nat) {f g : Frame}, Near I Z W A B f g →
    left A f ≤ L → ∀ (n m : Mem) (i o : Bool) (s t : State), (backPass I Z W A B).duo.On [g] f n m s t → From Z W A t →
      Walk W B A (backPass I Z W A B).duo.Cut (L + 2) i o s t := by
  have H := H'.sane
  have tab : A.tab = B.tab := H.tab.symm
  intro L
  induction L using Nat.strongRecOn with
  | _ L ih =>
  intro f g near hL n m i o s t hon from_
  have cut : ∀ {f' g' : Frame} {k} (n m : Mem), Near I Z W A B f' g' → (backPass I Z W A B).duo.Goal k true true [g'] f' n m := fun n m h =>
    Duo.Goal.cut (.inr ⟨_, rfl, h⟩)
  cases near.view (good_from H.fineB from_ f (by obtain ⟨_, _, _⟩ := hon; rfl)) with
  | gap a cA a1 a2 safe next lt =>
    cases L with
    | zero => omega
    | succ L =>
      refine on_skipOut (K := (backPass I Z W A B).duo) (v := none) hon cA (by rw [a1]; decide) (fun fill => safe m fill) fun t' st hon' => ?_
      rw [a2] at hon'
      exact ih L (Nat.lt_succ_self L) next (by omega) n m i true s t' hon' (from_.step st)
  | jump e e' x u b b' cA cB hp hp' h1 h2 h3 =>
    refine (?_ : (backPass I Z W A B).duo.Goal (L + 2) i o _ _ n m) s t hon
    have hp' : e'.pick W.toFixed B.tab g.env = some u := by rw [← tab, near.env]; exact hp'
    refine Duo.Goal.jumpIn (K := (backPass I Z W A B).duo) cB hp' fun b1 hb => ?_
    change B.block? g.fn u.blk = some b1 at hb
    rw [h2] at hb; cases hb
    refine Duo.Goal.jumpOut (K := (backPass I Z W A B).duo) cA hp h1 (cut n m ?_)
    show Near I Z W A B _ (g.goto W.toFixed B.tab u b')
    rw [← tab]; exact h3
  | stop e cA cB hp =>
    refine (?_ : (backPass I Z W A B).duo.Goal (L + 2) i o _ _ n m) s t hon
    cases e with
    | br => cases hp
    | cbr => cases hp
    | switch => cases hp
    | unreachable => exact Duo.Goal.dead (K := (backPass I Z W A B).duo) cB
    | ret a =>
      exact Duo.Goal.ret H cB cA (by
        show a.map (opnd W.toFixed B.tab g.env) = a.map (opnd W.toFixed A.tab f.env); rw [tab, near.env])
  | swap a q u cA cB ao ho hn met plain next =>
    refine (?_ : (backPass I Z W A B).duo.Goal (L + 2) i o _ _ n m) s t hon
    have sa : a.op ≠ .slot := by rw [ao]; simp
    have call : ∀ m fill, act W.toFixed A.tab m fill a.op a.ty a.tys (a.args.map (opnd W.toFixed A.tab f.env)) = .call q (a.args.map (opnd W.toFixed A.tab f.env)) false :=
      fun m fill => act_op ao
    obtain ⟨⟨x, x1, x2⟩, ⟨y, y1, y2⟩, sig, enters⟩ := copies u q ho hn
    refine Duo.Goal.at_least (Duo.Goal.callIf (K := (backPass I Z W A B).duo) (k := 0) (a := { a with op := .call u }) H cB cA (by simp) sa
      (fun fill => ?_) (fun fill => call m fill) rfl x1 x2 y1 y2 sig enters met (fun v n' m' _ _ _ _ _ _ _ => ?_)) (Nat.le_add_left 2 L)
    · show act W.toFixed B.tab n fill (.call u) a.ty a.tys (a.args.map (opnd W.toFixed B.tab g.env)) = _
      rw [← tab, near.env]; rfl
    · refine .inr ⟨_, rfl, ?_⟩
      have := next _ (.open (call ⟨∅, [], 0⟩ fun _ => 0) (by simp) (by simp) (by simp) (give_split f.env a.res false v))
      show Near I Z W A B _ { g with pos := g.pos + 1, env := give (g.env.set none none) (dest a.res false) v }
      rw [near.env]; exact this
  | inst a cA cB pos plain next =>
    refine (?_ : (backPass I Z W A B).duo.Goal (L + 2) i o _ _ n m) s t hon
    by_cases sa : a.op = .slot
    · refine Duo.Goal.slotIn (K := (backPass I Z W A B).duo) cB sa fun r hr => ?_
      refine Duo.Goal.slotOut (K := (backPass I Z W A B).duo) cA sa (r := r) (by rw [← near.slots, ← pos sa]; exact hr) (cut n m ?_)
      have e : ∀ w, Env.set f.env a.res (some w) = f.env ∧ a.res = none ∨ ∃ s, a.res = some s ∧ Env.set f.env a.res (some w) = f.env.insert s w := by
        intro w; cases a.res with
        | none => exact .inl ⟨rfl, rfl⟩
        | some s => exact .inr ⟨s, rfl, rfl⟩
      have := next (f.env.set a.res (some (.addr r.base))) (.slot sa ((e _).imp (fun h => ⟨h.2, h.1⟩) fun ⟨s, h1, h2⟩ => ⟨s, _, h1, h2⟩))
      show Near I Z W A B _ { g with pos := g.pos + 1, env := g.env.set a.res (some (.addr r.base)) }
      rw [near.env]; exact this
    · have eq : inputs W.toFixed B g a = inputs W.toFixed A f a := by simp only [inputs, tab, near.env]
      have same : ∀ m fill, act W.toFixed B.tab m fill a.op a.ty a.tys (inputs W.toFixed B g a) =
          act W.toFixed A.tab m fill a.op a.ty a.tys (inputs W.toFixed A f a) := by
        intro m fill; rw [eq, tab]
      by_cases call : ∃ q as st, act W.toFixed B.tab n (fun _ => 0) a.op a.ty a.tys (inputs W.toFixed B g a) = .call q as st
      · obtain ⟨q, as, st, call⟩ := call
        obtain ⟨c1, _⟩ := act_call call
        have call' := (same n fun _ => 0).symm.trans call
        refine Duo.Goal.at_least (hop_goal (k := 0) H cB cA sa (fun fill => c1 n fill) (fun fill => (same m fill).symm.trans (c1 m fill))
          (H'.hop hon (by obtain ⟨_, h, _⟩ := hon; exact h) from_ cB cA eq call fun _ => rfl) (fun r n' m' => ?_) (fun v n' m' _ _ _ _ _ _ _ => ?_)) (Nat.le_add_left 2 L)
        · refine cut n' m' ?_
          have := next _ (.open call' (by simp) (by simp) (by simp) (set_split plain A.tab.types f.env r))
          show Near I Z W A B _ { g with pos := g.pos + 1, env := g.env.set a.res (answer B.tab.types a.ty r) }
          rw [near.env, ← tab]; exact this
        · refine .inr ⟨_, rfl, ?_⟩
          have := next _ (.open call' (by simp) (by simp) (by simp) (give_split f.env a.res st v))
          show Near I Z W A B _ { g with pos := g.pos + 1, env := give (g.env.set none none) (dest a.res st) v }
          rw [near.env]; exact this
      · refine Duo.Goal.at_least (Duo.Goal.both (k := 0) H cB cA sa sa same rfl (.inl rfl) ?_ fun v n' m' d _ _ _ _ => cut n' m' ?_) (Nat.le_add_left 2 L)
        · intro m fill q as st h
          exact call ⟨q, as, st, (act_call h).1 _ _⟩
        · change Duo.Did W B.tab a (inputs W.toFixed B g a) n v n' at d
          rw [eq, ← tab] at d
          have := next _ (Made.did plain d)
          show Near I Z W A B _ { g with pos := g.pos + 1, env := g.env.set a.res v }
          rw [near.env]; exact this

theorem Shown.firsts {f u : FnId} {c : Cert} {x y : Array Block} {bs : List Checked.Block} (S : Shown I Z W A B f u c x y bs)
    (tab : A.tab = B.tab) : ∃ p q, A.block? f 0 = some p ∧ B.block? u 0 = some q ∧ p.params = q.params ∧
      slotLays A.tab.types p = slotLays B.tab.types q := by
  obtain ⟨p, q, hp, hq, hs, _⟩ := S.first
  exact ⟨p, q, by simp only [Module.block?, S.left, Option.bind_some, hp], by simp only [Module.block?, S.right, Option.bind_some, hq],
    (S.block _ _ _ hp (by rw [S.root]; exact hq)).1, tab ▸ hs⟩

theorem Shown.start {f u : FnId} {c : Cert} {x y : Array Block} {bs : List Checked.Block} (S : Shown I Z W A B f u c x y bs)
    (tab : A.tab = B.tab) : ∃ p q, A.block? f 0 = some p ∧ B.block? u 0 = some q ∧ p.params = q.params ∧
      slotLays A.tab.types p = slotLays B.tab.types q ∧ ∀ (as : List Val) (rs : List Region) (d e : Dest), Met (needs I A B u) as →
        p.params.length ≤ as.length → Near I Z W A B ⟨f, 0, 0, bind p.params as ∅, rs, d⟩ ⟨u, 0, 0, bind q.params as ∅, rs, e⟩ := by
  obtain ⟨p, q, hp, hq, hs, hw⟩ := S.first
  have hq' : y[c.at 0]? = some q := by rw [S.root]; exact hq
  obtain ⟨h1, h2, h3⟩ := S.block _ _ _ hp hq'
  refine ⟨p, q, by simp only [Module.block?, S.left, Option.bind_some, hp], by simp only [Module.block?, S.right, Option.bind_some, hq],
    h1, tab ▸ hs, fun as rs d e met hl => ⟨by rw [h1], rfl, c, x, y, bs, p, q, p, S, S.root.symm, hp, hq', Nat.zero_le _, h3, hp, ?_⟩⟩
  have : p.params.map (fun q => absV ((bind p.params as ∅).val q.1)) = (as.take p.params.length).map absV := by
    refine List.ext_getElem? fun i => ?_
    cases h : p.params[i]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp h
      rw [List.getElem?_map, h, List.getElem?_eq_none_iff.mpr (by simp; omega)]; rfl
    | some r =>
      have lt := (List.getElem?_eq_some_iff.mp h).1
      have ha := List.getElem?_eq_getElem (Nat.lt_of_lt_of_le lt hl)
      rw [List.getElem?_map, h, List.getElem?_map, List.getElem?_take_of_lt lt, ha]
      simp only [Option.map_some, val_get (bind_get _ _ ∅ (S.valid.model.nodup hp) h ha)]
  unfold Owed; rw [this]
  exact met.take hw

theorem Shown.own {f : FnId} {c : Cert} {x y : Array Block} {bs : List Checked.Block} (hI : I f = false) (S : Shown I Z W A B f f c x y bs) (as : List Val) :
    Met (needs I A B f) as := by
  have : (A.fn? f).isSome = true := by
    obtain ⟨z, hz, _⟩ := Option.bind_eq_some_iff.mp S.left
    rw [hz]; rfl
  intro r hr
  simp [needs, this, hI] at hr

theorem starts_same {M N : Module} {f : FnId} {p q : Block} (hp : M.block? f 0 = some p) (hq : N.block? f 0 = some q)
    (h : p.params = q.params) (hs : slotLays M.tab.types p = slotLays N.tab.types q) {as : List Val} (h : M.Starts f as) : N.Starts f as := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨b, h1, h2, h3⟩ := start_iff.mp hc
  rw [hp] at h1; cases h1
  exact ⟨c, start_iff.mpr ⟨q, hq, h ▸ h2, hs ▸ h3⟩⟩

theorem enters_if {K : Duo} {C : List Val → Prop} {f u : FnId} {p q : Block} (hp : K.A.block? f 0 = some p) (hq : K.B.block? u 0 = some q)
    (h : p.params = q.params) (hs : slotLays K.A.tab.types p = slotLays K.B.tab.types q)
    (hr : ∀ (as : List Val) (rs : List Region) (d e : Dest) (n m : Mem), C as → p.params.length ≤ as.length →
      K.rel [⟨f, 0, 0, bind p.params as ∅, rs, d⟩] ⟨u, 0, 0, bind q.params as ∅, rs, e⟩ n m) : K.EntersIf C f u where
  takes k := by simp only [Module.takes, hp, hq, Option.some.injEq, exists_eq_left', h]
  go {c as d e n m g m'} hc hl _ _ he := by
    obtain ⟨b, e1, e2, e3, e4, rfl⟩ := enter_go he
    rw [hq] at e1; cases e1
    refine ⟨c.slots, _, enter_of (M := K.A) (c := ⟨false, c.slots, c.fill⟩) d hp (h ▸ e2) (place_sub (hs ▸ e3) hl.2.1), Mem.open_same hl _, ?_⟩
    rw [e4]
    exact hr as g.slots d e _ _ hc (h ▸ e2)

theorem EntersIf.all {K : Duo} {C : List Val → Prop} {f u : FnId} (h : K.EntersIf C f u) (hC : ∀ as, C as) : K.Enters f u :=
  ⟨h.takes, fun hl hn hm he => h.go (hC _) hl hn hm he⟩

theorem sizes (M : Module) : ∃ N, ∀ f : Frame, left M f ≤ N := by
  have key : ∀ (l : List Nat) (n : Nat), n ∈ l → n ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => intro n h; cases h
    | cons a l ih =>
      intro n h
      rcases List.mem_cons.mp h with rfl | h
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih n h) (Nat.le_max_right _ _)
  let all := M.fns.toList.flatMap fun f => match f.bind (·.body) with | some x => x.toList.map (·.insts.size) | none => []
  refine ⟨all.foldr max 0, fun f => ?_⟩
  unfold left
  cases h : M.block? f.fn f.blk with
  | none => simp
  | some b =>
    refine Nat.le_trans (Nat.sub_le _ _) (key all _ ?_)
    simp only [Module.block?, Module.body?, Module.fn?, Option.bind_eq_some_iff, Option.join_eq_some_iff] at h
    obtain ⟨x, ⟨g, h1, h2⟩, h3⟩ := h
    refine List.mem_flatMap.mpr ⟨some g, ?_, ?_⟩
    · rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? h1
    · show b.insts.size ∈ (match g.body with | some x => _ | none => _)
      rw [h2]
      exact List.mem_map_of_mem (by rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? h3)

inductive Settled (I : FnId → Bool) (Z : Starts) (W : World) (A B : Module) (f : FnId) : Prop
  | same : I f = false → A.head? f = B.head? f → A.body? f = B.body? f → Settled I Z W A B f
  | shown {c x y bs} : I f = false → Shown I Z W A B f f c x y bs → Settled I Z W A B f
  | copy {q c x y bs} : origin A B f = some q → A.fn? f = none → Shown I Z W A B q f c x y bs → Settled I Z W A B f
  | lax {c x y bs} : I f = true → Shown I Z W A B f f c x y bs → shut A f = true → Meets Z W A f (rowsOf B f) → Settled I Z W A B f

theorem judged_settled {wide : Bool} (hw : wide = true → Steady Z W A) {f : FnId} (hI : I f = false) (h : judged A B f wide = .ok ()) :
    Settled I Z W A B f := by
  unfold judged at h
  split at h
  · cases h
  · rename_i q hq
    split at h
    · cases h
    · split at h
      · rename_i hv
        simp only [Bool.and_eq_true, Bool.or_eq_true] at hv
        obtain ⟨x, y, bs, S⟩ := verify_shown (I := I) (fun _ => hI.symm) hv.1 (hv.2.symm.imp id hw)
        unfold partner at hq
        split at hq
        · cases hq; exact .shown hI S
        · rename_i hn
          exact .copy hq (by simpa using hn) S
      · cases h

theorem check_judged {u : FnId} (h : check A B u = .ok ()) : judged A B u false = .ok () := by
  unfold check at h
  split at h
  · assumption
  · cases h

theorem settled (h : Pairwise check A B) (f : FnId) : Settled (fun _ => false) Z W A B f := by
  rcases h.2.2 f with ⟨h1, h2⟩ | ⟨_, h2⟩
  · exact .same rfl h1 h2
  · exact judged_settled (fun e => by cases e) rfl (check_judged h2)

theorem head_fn {M N : Module} {f : FnId} (h : M.head? f = N.head? f) : (M.fn? f).isSome = (N.fn? f).isSome := by
  have := congrArg Option.isSome h
  simpa [Module.head?] using this

theorem body_has {M : Module} {f : FnId} {bs : Array Block} (h : M.body? f = some bs) : ∃ x, M.fn? f = some x ∧ x.body.isSome = true := by
  obtain ⟨x, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨x, h1, by rw [h2]; rfl⟩

theorem same_pair {P : Pass} {f : FnId} (hp : ∀ bs, P.A.body? f = some bs → P.Closed bs) (h1 : P.A.head? f = P.B.head? f)
    (h2 : P.A.body? f = P.B.body? f) : P.Pair f f := by
  cases ha : P.A.fn? f with
  | none => exact .gone ha
  | some x =>
    have := head_fn h1
    rw [ha] at this
    obtain ⟨y, hb⟩ := Option.isSome_iff_exists.mp this.symm
    have ea : P.A.body? f = x.body := by simp only [Module.body?, ha, Option.bind_some]
    have eb : P.B.body? f = y.body := by simp only [Module.body?, hb, Option.bind_some]
    cases hx : x.body with
    | none => exact .outside rfl ha hx hb (by rw [← eb, ← h2, ea, hx])
    | some bs => exact .same rfl (ea.trans hx) (h2 ▸ ea.trans hx) (hp bs (ea.trans hx)) (by simp only [Module.sig, h1])

theorem forth_ok (hA : Fine W A) (hB : Fine W B) (tab : A.tab = B.tab) (all : ∀ f, Settled I Z W A B f) (aims : ∀ f, I f = true → Aims Z W A) :
    Base (forthPass I Z W A B) (From Z W A) (Reached W B) ∧ (∀ f, I f = false → (forthPass I Z W A B).duo.Link f f) ∧
    ∃ N, ∀ fs g n m, there I Z W A B fs g n m → ∀ s t, (forthPass I Z W A B).duo.On fs g n m s t → From Z W A s → Reached W B t →
      Walk W A B (forthPass I Z W A B).duo.Cut N false false s t := by
  have link : ∀ f, I f = false → (forthPass I Z W A B).duo.Link f f := by
    intro f hI
    refine Pass.link tab ?_
    cases all f with
    | same _ h1 h2 => exact same_pair (P := forthPass I Z W A B) (fun _ _ _ _ _ _ _ _ _ _ => rfl) h1 h2
    | shown _ S =>
      obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := S.start (W := W) tab
      exact .changed S.left S.right S.sig (EntersIf.all (enters_if (K := (forthPass I Z W A B).duo) h1 h2 h3 h4
        fun as rs d e _ _ met hl => .inr ⟨_, rfl, h5 as rs d e met hl⟩) (S.own hI))
    | copy _ hn _ => exact .gone hn
    | lax h => rw [hI] at h; cases h
  have copied : ∀ {q u : FnId} {c : Cert} {x y : Array Block} {bs : List Checked.Block}, Shown I Z W A B q u c x y bs →
      Copied (forthPass I Z W A B).duo (Met (needs I A B u)) q u := by
    intro q u c x y bs S
    obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := S.start (W := W) tab
    exact ⟨body_has S.left, body_has S.right, S.sig, enters_if (K := (forthPass I Z W A B).duo) h1 h2 h3 h4
      fun as rs d e _ _ met hl => .inr ⟨_, rfl, h5 as rs d e met hl⟩⟩
  have copies : ∀ u q, origin A B u = some q → (A.fn? u).isNone = true → Copied (forthPass I Z W A B).duo (Met (needs I A B u)) q u := by
    intro u q ho hn
    have hn : A.fn? u = none := by simpa using hn
    obtain ⟨z, hz, _⟩ := Option.bind_eq_some_iff.mp ho
    cases all u with
    | same _ h1 _ => have := head_fn h1; rw [hn, hz] at this; cases this
    | shown _ S => obtain ⟨z, h, _⟩ := body_has S.left; rw [hn] at h; cases h
    | lax _ S => obtain ⟨z, h, _⟩ := body_has S.left; rw [hn] at h; cases h
    | copy h1 _ S => rw [ho] at h1; cases h1; exact copied S
  have base : Base (forthPass I Z W A B) (From Z W A) (Reached W B) := by
    refine ⟨⟨hA, hB, tab⟩, fun {f g a q as st fs n m s t} hon from_ _ cA _ _ call _ => ?_⟩
    cases hI : I q with
    | false => exact .link (link q hI)
    | true =>
      cases all q with
      | same h => rw [hI] at h; cases h
      | shown h => rw [hI] at h; cases h
      | copy h1 hn _ => exact .link (.gone hn)
      | lax _ S closed meets =>
        refine .given (copied S) (Met.rows ?_)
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
  obtain ⟨f, rfl, near⟩ := h
  exact forth_goal base copies N near (hN f) n m false false s t hon from_

theorem Settled.lost {f : FnId} (h : Settled I Z W A B f) (hb : (B.fn? f).isSome = true) (ha : ¬ (A.fn? f).isSome = true) : unknown A f = true := by
  cases h with
  | same _ h1 _ => have := head_fn h1; rw [hb] at this; exact absurd this ha
  | shown _ S => obtain ⟨z, h, _⟩ := body_has S.left; rw [h] at ha; exact absurd rfl ha
  | lax _ S => obtain ⟨z, h, _⟩ := body_has S.left; rw [h] at ha; exact absurd rfl ha
  | copy _ hn S =>
    refine S.lost fun e => ?_
    obtain ⟨z, h, _⟩ := body_has S.left
    rw [e, hn] at h; cases h

theorem back_ok (known : ∀ w f, W.fnAt w = some f → (B.fn? f).isSome = true → (A.fn? f).isSome = true) (hA : Fine W A) (hB : Fine W B)
    (tab : A.tab = B.tab) (all : ∀ f, Settled I Z W A B f) (aims : ∀ f, I f = true → Aims Z W A) :
    Base (backPass I Z W A B) (Reached W B) (From Z W A) ∧
    (∀ f, I f = false → ((B.fn? f).isSome = true → (A.fn? f).isSome = true) → (backPass I Z W A B).duo.Link f f) ∧
    ∃ N, ∀ fs g n m, backward I Z W A B fs g n m → ∀ s t, (backPass I Z W A B).duo.On fs g n m s t → Reached W B s → From Z W A t →
      Walk W B A (backPass I Z W A B).duo.Cut N false false s t := by
  have calls : ∀ {f : FnId} {bs : Array Block}, A.body? f = some bs → ∀ (b : Nat) (k : Block) (p : Nat) (i : Inst) (q : FnId),
      bs[b]? = some k → k.insts[p]? = some i → i.op = .call q → (B.fn? q).isSome = true → (A.fn? q).isSome = true := by
    intro f bs hf b k p i q h1 h2 h3 hb
    refine Classical.byContradiction fun ha => ?_
    exact unknown_call ((all q).lost hb ha) hf h1 h2 h3
  have booted : ∀ q, A.tab.init = some q ∨ A.tab.main = some q → (B.fn? q).isSome = true → (A.fn? q).isSome = true := by
    intro q h hb
    refine Classical.byContradiction fun ha => ?_
    have := (all q).lost hb ha
    simp only [unknown, Bool.and_eq_true, decide_eq_true_eq] at this
    exact h.elim this.1.1.2 this.1.2
  have link : ∀ f, I f = false → ((B.fn? f).isSome = true → (A.fn? f).isSome = true) → (backPass I Z W A B).duo.Link f f := by
    intro f hI hf
    refine Pass.link tab.symm ?_
    cases all f with
    | lax h => rw [hI] at h; cases h
    | same _ h1 h2 => exact same_pair (P := backPass I Z W A B) (fun _ _ _ _ _ _ _ _ _ _ => rfl) h1.symm h2.symm
    | shown _ S =>
      obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := S.start (W := W) tab
      exact .changed S.right S.left S.sig.symm (EntersIf.all (enters_if (K := (backPass I Z W A B).duo) h2 h1 h3.symm h4.symm
        fun as rs d e _ _ met hl => .inr ⟨_, rfl, h5 as rs e d met (h3 ▸ hl)⟩) (S.own hI))
    | copy _ hn S =>
      obtain ⟨z, h, _⟩ := body_has S.right
      have := hf (by rw [h]; rfl)
      rw [hn] at this; cases this
  have copied : ∀ {q u : FnId} {c : Cert} {x y : Array Block} {bs : List Checked.Block}, Shown I Z W A B q u c x y bs →
      Copied (backPass I Z W A B).duo (Met (needs I A B u)) u q := by
    intro q u c x y bs S
    obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := S.start (W := W) tab
    exact ⟨body_has S.right, body_has S.left, S.sig.symm, enters_if (K := (backPass I Z W A B).duo) h2 h1 h3.symm h4.symm
      fun as rs d e _ _ met hl => .inr ⟨_, rfl, h5 as rs e d met (h3 ▸ hl)⟩⟩
  have copies : ∀ u q, origin A B u = some q → (A.fn? u).isNone = true → Copied (backPass I Z W A B).duo (Met (needs I A B u)) u q := by
    intro u q ho hn
    have hn : A.fn? u = none := by simpa using hn
    obtain ⟨z, hz, _⟩ := Option.bind_eq_some_iff.mp ho
    cases all u with
    | same _ h1 _ => have := head_fn h1; rw [hn, hz] at this; cases this
    | shown _ S => obtain ⟨z, h, _⟩ := body_has S.left; rw [hn] at h; cases h
    | lax _ S => obtain ⟨z, h, _⟩ := body_has S.left; rw [hn] at h; cases h
    | copy h1 _ S => rw [ho] at h1; cases h1; exact copied S
  have reach : ∀ (f : Frame) (a : Inst) (q : FnId), A.code f = some (.inl a) → Calls W A.tab a q → (B.fn? q).isSome = true → (A.fn? q).isSome = true := by
    intro f a q cA hq
    rcases hq with h | ⟨w, h⟩ | h | h
    · simp only [Module.code, Module.block?, Option.map_eq_some_iff] at cA
      obtain ⟨k, hk, e⟩ := cA
      obtain ⟨bs, h1, h2⟩ := Option.bind_eq_some_iff.mp hk
      split at e
      · rename_i e'; cases e; exact calls h1 _ k _ _ q h2 e' h
      · cases e
    · exact known w q h
    · exact booted q (.inl h)
    · exact booted q (.inr h)
  have base : Base (backPass I Z W A B) (Reached W B) (From Z W A) := by
    refine ⟨⟨hB, hA, tab.symm⟩, fun {g f a q as st fs n m s t} hon _ from_ _ cA eq call _ => ?_⟩
    change inputs W.toFixed B g a = inputs W.toFixed A f a at eq
    change act W.toFixed B.tab n (fun _ => 0) a.op a.ty a.tys (inputs W.toFixed B g a) = _ at call
    have cA : A.code f = some (.inl a) := cA
    have has := reach f a q cA (by rw [tab]; exact (act_call call).2)
    cases hI : I q with
    | false => exact .link (link q hI has)
    | true =>
      cases all q with
      | same h => rw [hI] at h; cases h
      | shown h => rw [hI] at h; cases h
      | copy _ hn S =>
        obtain ⟨z, h, _⟩ := body_has S.right
        have := has (by rw [h]; rfl)
        rw [hn] at this; cases this
      | lax _ S closed meets =>
        refine .given (copied S) (Met.rows ?_)
        have top : t.frames.head? = some f := by obtain ⟨_, _, _⟩ := hon; rfl
        rw [← tab, eq] at call
        have call := (act_call call).1 t.mem (fun _ => 0)
        by_cases ho : a.op = .call q
        · have e : as = a.args.map (opnd W.toFixed A.tab f.env) := by
            have := call.symm.trans (act_op ho)
            cases this; rfl
          rw [e]; exact meets t from_ f top a cA ho
        · have := aims q hI t from_ f top a cA (fun _ => 0) q as st call ho
          rw [closed] at this; cases this
  refine ⟨base, link, ?_⟩
  obtain ⟨N, hN⟩ := sizes A
  refine ⟨N + 2, fun fs g n m h s t hon _ from_ => ?_⟩
  obtain ⟨f, rfl, near⟩ := h
  exact back_goal base copies N near (hN g) n m false false s t hon from_

theorem Settled.head {f : FnId} (h : Settled I Z W A B f) (ha : (A.fn? f).isSome = true) : A.head? f = B.head? f := by
  cases h with
  | same _ h _ => exact h
  | shown _ S => exact S.head rfl
  | lax _ S => exact S.head rfl
  | copy _ hn _ => rw [hn] at ha; cases ha

theorem Settled.starts {f : FnId} (h : Settled I Z W A B f) (ha : (A.fn? f).isSome = true) (tab : A.tab = B.tab) {as : List Val} :
    A.Starts f as ↔ B.Starts f as := by
  cases h with
  | same _ _ h2 =>
    have e : ∀ b, A.block? f b = B.block? f b := fun b => by simp only [Module.block?, h2]
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨b, h3, h4, h5⟩ := start_iff.mp hc
      exact ⟨c, start_iff.mpr ⟨b, e 0 ▸ h3, h4, tab ▸ h5⟩⟩
    · rintro ⟨c, hc⟩
      obtain ⟨b, h3, h4, h5⟩ := start_iff.mp hc
      exact ⟨c, start_iff.mpr ⟨b, e 0 ▸ h3, h4, tab ▸ h5⟩⟩
  | shown _ S =>
    obtain ⟨p, q, h1, h2, h3, h4⟩ := S.firsts tab
    exact ⟨starts_same h1 h2 h3 h4, starts_same h2 h1 h3.symm h4.symm⟩
  | lax _ S =>
    obtain ⟨p, q, h1, h2, h3, h4⟩ := S.firsts tab
    exact ⟨starts_same h1 h2 h3 h4, starts_same h2 h1 h3.symm h4.symm⟩
  | copy _ hn _ => rw [hn] at ha; cases ha

theorem args_has {M : Module} {f : FnId} {as : List Val} (h : ArgsOk M f as) : (M.fn? f).isSome = true := by
  obtain ⟨x, h, _⟩ := h
  obtain ⟨y, h, _⟩ := Option.map_eq_some_iff.mp h
  rw [h]; rfl

theorem head_has {M : Module} {f : FnId} {x : Head} (h : M.head? f = some x) : (M.fn? f).isSome = true := by
  obtain ⟨y, h, _⟩ := Option.map_eq_some_iff.mp h
  rw [h]; rfl

theorem starts_ok {M N : Module} {f : FnId} {as : List Val} (h : ArgsOk M f as) (tab : M.tab = N.tab) (head : M.head? f = N.head? f) : ArgsOk N f as := by
  obtain ⟨x, h1, h2, h3⟩ := h
  exact ⟨x, head ▸ h1, h2, tab ▸ h3⟩

theorem follows_from (hA : Fine W A) (hB : Fine W B) (tab : A.tab = B.tab) (all : ∀ f, Settled I Z W A B f) (aims : ∀ f, I f = true → Aims Z W A)
    {f : FnId} {as : List Val} {m : Mem} {c : Choice} {t : State} (z : Z f as m) (hI : I f = false) (ha : ArgsOk A f as) (hm : m.Ok)
    (ht : start B c f as m = some t) : ∃ c' s, start A c' f as m = some s ∧ Follows W A s B t := by
  obtain ⟨base, link, walk⟩ := forth_ok hA hB tab all aims
  exact base.follows (fun h k => h.step k) (fun h k => h.step k) (fun h => h.reached) id walk (link f hI) ha (.refl m) hm hm ht
    (fun c' s hs => ⟨f, as, m, c', s, [], z, ha, hm, hs, .here _⟩)
    ⟨f, as, m, c, t, [], starts_ok ha tab ((all f).head (args_has ha)), hm, ht, .here _⟩

theorem followed_from (known : ∀ w f, W.fnAt w = some f → (B.fn? f).isSome = true → (A.fn? f).isSome = true) (hA : Fine W A) (hB : Fine W B)
    (tab : A.tab = B.tab) (all : ∀ f, Settled I Z W A B f) (aims : ∀ f, I f = true → Aims Z W A) {f : FnId} {as : List Val} {m : Mem} {c : Choice}
    {t : State} (z : Z f as m) (hI : I f = false) (has : (A.fn? f).isSome = true) (ha : ArgsOk B f as) (hm : m.Ok) (ht : start A c f as m = some t) :
    ∃ c' s, start B c' f as m = some s ∧ Follows W B s A t := by
  obtain ⟨base, link, walk⟩ := back_ok known hA hB tab all aims
  exact base.follows (fun h k => h.step k) (fun h k => h.step k) id (fun h => h.reached) walk (link f hI fun _ => has)
    ha (.refl m) hm hm ht (fun c' s hs => ⟨f, as, m, c', s, [], ha, hm, hs, .here _⟩)
    ⟨f, as, m, c, t, [], z, starts_ok ha tab.symm ((all f).head has).symm, hm, ht, .here _⟩

theorem refines_from (hA : Fine W A) (hB : Fine W B) (tab : A.tab = B.tab) (all : ∀ f, Settled I Z W A B f)
    (aims : ∀ f, I f = true → Aims Z W A) (hI : ∀ f as m, Z f as m → I f = false) : RefinesFrom Z W A B where
  tab := tab
  head f _ _ _ _ e := (all f).head (head_has e) ▸ e
  starts f _ _ _ h s := ((all f).starts (args_has h) tab).mp s
  run f as m _ _ z ha hm ht := follows_from hA hB tab all aims z (hI f as m z) ha hm ht

theorem refined_from (hZ : ∀ f as m, Z f as m → (B.fn? f).isSome = true → (A.fn? f).isSome = true)
    (known : ∀ w f, W.fnAt w = some f → (B.fn? f).isSome = true → (A.fn? f).isSome = true) (hA : Fine W A) (hB : Fine W B) (tab : A.tab = B.tab)
    (all : ∀ f, Settled I Z W A B f) (aims : ∀ f, I f = true → Aims Z W A) (hI : ∀ f as m, Z f as m → I f = false) :
    RefinesFrom Z W B A where
  tab := tab.symm
  head f as m _ z e := (all f).head (hZ f as m z (head_has e)) ▸ e
  starts f as m z h s := ((all f).starts (hZ f as m z (args_has h)) tab).mpr s
  run f as m _ _ z ha hm ht := followed_from known hA hB tab all aims z (hI f as m z) (hZ f as m z (args_has ha)) ha hm ht

theorem refined_on {Q : FnId → Prop} (hQ : ∀ f, Q f → (B.fn? f).isSome = true → (A.fn? f).isSome = true)
    (known : ∀ w f, W.fnAt w = some f → (B.fn? f).isSome = true → (A.fn? f).isSome = true) (hA : Fine W A) (hB : Fine W B) (tab : A.tab = B.tab)
    (all : ∀ f, Settled (fun _ => false) (fun f _ _ => Q f) W A B f) : RefinesOn Q W B A :=
  (refined_from (Z := fun f _ _ => Q f) (fun f _ _ => hQ f) known hA hB tab all (fun _ h => by cases h) fun _ _ _ _ => rfl).on fun _ _ _ q => q

theorem refines_of (hA : Fine W A) (hB : Fine W B) (tab : A.tab = B.tab) (all : ∀ f, Settled (fun _ => false) (fun _ _ _ => True) W A B f) :
    Refines W A B :=
  (refines_from hA hB tab all (fun _ h => by cases h) fun _ _ _ _ => rfl).on fun _ _ _ q => q

theorem refined_by (same : ∀ f, (B.fn? f).isSome = true → (A.fn? f).isSome = true) (hA : Fine W A) (hB : Fine W B) (tab : A.tab = B.tab)
    (all : ∀ f, Settled (fun _ => false) (fun _ _ _ => True) W A B f) : Refines W B A :=
  refined_on (fun f _ => same f) (fun _ f _ => same f) hA hB tab all

theorem sound (hA : Fine W A) (hB : Fine W B) (h : Pairwise check A B) : Refines W A B := refines_of hA hB h.1 (settled h)

theorem back (known : Known W A) (hA : Fine W A) (hB : Fine W B) (h : Pairwise check A B) : RefinesOn (Had A) W B A :=
  refined_on (fun _ h _ => h) (fun w f h _ => known w f h) hA hB h.1 (settled h)

def stage : Stage := .of "elide" check sound

end

end Ir.Elide

import IrElide.Wide
import IrElide.Promised
import Ir.Real
import IrWf.Real
set_option autoImplicit false

namespace Ir.Elide.Trial

def tyShop : Types := ⟨#[.int false .w64, .adt 1 [], .ref false 1, .ptr true 1, .ref false 0, .ptr true 0, .bool],
  #[none, some (.struct [0]), none, none, none, none, none],
  #[⟨8, 8, []⟩, ⟨8, 8, [[0]]⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩, ⟨8, 8, []⟩, ⟨1, 1, []⟩]⟩

def tabShop (main : Option FnId) : Tables := ⟨"x86_64-linux-v2", true, tyShop, [(1, false, "main.Shop")], #[], #[], #[], main, none, none⟩

def field (r p : Vid) (t pt : Ty) : Inst := ⟨some r, .addrField 0, some t, [.val p], [some pt], none⟩
def loads (r p : Vid) : Inst := ⟨some r, .load, some 0, [.val p], [some 4], none⟩
def tests (i n : Vid) (s : Nat) : Inst := ⟨none, .checkBounds, none, [.val i, .val n], [some 0, some 0], some s⟩

def reader (between : List Inst) (second : Bool) : Array Block :=
  #[⟨[(0, 2), (1, 0)], ([field 2 0 4 2, loads 3 2, tests 1 3 7] ++ between ++ [field 4 0 4 2, loads 5 4] ++ (if second then [tests 1 5 8] else [])).toArray,
    .ret (some (.val 1))⟩]

def owner : Array Block := #[⟨[], #[⟨some 0, .slot, some 3, [], [], none⟩, field 1 0 5 3, ⟨none, .store, none, [.val 1, .int 3 (some 0)], [some 5, some 0], none⟩,
  ⟨some 3, .cast .exact, some 2, [.val 0], [some 3], none⟩, ⟨some 2, .call 1, some 0, [.val 3, .int 1 (some 0)], [some 2, some 0], some 9⟩], .ret (some (.val 2))⟩]

def spoiler : Array Block := #[⟨[(0, 3)], #[field 1 0 5 3, ⟨none, .store, none, [.val 1, .int 0 (some 0)], [some 5, some 0], none⟩], .ret none⟩]

def shop (l : Level) (main : Option FnId) (between : List Inst) (second : Bool) : Module := ⟨tabShop main, l, #[
  some ⟨headFind 0 "main.main" [] 0, [], some owner⟩,
  some ⟨headFind 1 "main.reader" [2, 0] 0, [], some (reader between second)⟩,
  some ⟨{ headFind 2 "main.spoiler" [3] 0 with ret := none }, [], some spoiler⟩]⟩

def clean : Module := shop .lowered (some 0) [] true
def opt : Module := shop .checked (some 0) [] false

def spoil : List Inst := [⟨some 6, .cast .exact, some 3, [.val 0], [some 2], none⟩, ⟨none, .call 2, none, [.val 6], [some 3], some 10⟩]

def spoilt : Module := shop .lowered (some 0) spoil true

#guard Planted.said (check clean opt 1) == "unsupported: a field behind a shared reference that has to stay the same"
#guard Planted.said (wider clean opt 1) == "accepted"
#guard Planted.said (wider spoilt (shop .checked (some 0) spoil false) 1) == "accepted"

def trace (F : Fixed) (A : Module) : List Choice → State → List Seen → Option (State × List Seen)
  | [], s, G => some (s, G)
  | c :: cs, s, G => match step F A c s with
    | .next t => trace F A cs t (notes F A s t G)
    | _ => none

theorem trace_watched {Z : Starts} {W : World} {A : Module} : ∀ {cs : List Choice} {s t : State} {G H : List Seen}, Watched Z W A s G →
    trace W.toFixed A cs s G = some (t, H) → Watched Z W A t H
  | [], _, _, _, _, h, e => by cases e; exact h
  | c :: cs, _, _, _, _, h, e => by
    unfold trace at e
    split at e
    · rename_i hs; exact trace_watched (h.step (.silent hs)) e
    · cases e

def differ (A : Module) (g : Place) (f : Frame) (e : Seen) : Bool := shares A f.fn g && match e.at A f.fn g with
  | some a => e.log.any fun x => e.log.any fun y => x.spot == a && y.spot == a && x.ty == g.ty && y.ty == g.ty && x.got != y.got
  | none => false

def broken (F : Fixed) (A : Module) (f : FnId) (as : List Val) (m : Mem) (c : Choice) (cs : List Choice) (g : Place) : Bool :=
  match start A c f as m with
  | some s => match trace F A cs s [arrived s] with
    | some (⟨f :: _, _⟩, e :: _) => differ A g f e
    | _ => false
  | none => false

theorem unsteady {Z : Starts} {W : World} {A : Module} {f : FnId} {as : List Val} {m : Mem} {c : Choice} {cs : List Choice} {g : Place}
    (z : Z f as m) (ha : ArgsOk A f as) (hm : m.Ok) (h : broken W.toFixed A f as m c cs g = true) : ¬ Steady Z W A := by
  intro k
  unfold broken at h
  split at h
  · rename_i s hs
    split at h
    · rename_i f fs n e G ht
      have w := trace_watched (.start z ha hm hs) ht
      unfold differ at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h⟩ := h
      split at h
      · rename_i a h2
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
        obtain ⟨x, hx, y, hy, ⟨⟨⟨rfl, h3⟩, h4⟩, h5⟩, h6⟩ := h
        obtain ⟨xs, xt, xg⟩ := x
        obtain ⟨ys, yt, yg⟩ := y
        dsimp only at h3 h4 h5 h6 h2
        subst h3 h4 h5
        exact h6 (k _ _ w 0 f e rfl rfl g h1 _ h2 _ _ hx hy)
      · cases h
    · cases h
  · cases h

theorem empty_ok : Mem.empty.Ok := ⟨.nil, fun _ h => (by cases h), fun a b h => by
  rw [show Mem.empty.byte a = none from Bytes.getElem?_empty _] at h; cases h⟩

def slack (z : UInt8) : Choice := ⟨false, [], fun _ => z⟩

theorem spoilt_breaks : ¬ Held (fun _ _ _ => True) quiet spoilt :=
  unsteady (f := 0) (as := []) (m := .empty) (c := choice) (cs := List.replicate 15 (slack 0)) (g := ⟨0, 0, 0⟩) ⟨trivial, rfl⟩
    ⟨_, rfl, rfl, fun i t v h _ => by cases h⟩ empty_ok (by decide +kernel)

def unset : Mem := ⟨∅, [⟨16, 8, .heap⟩], 0⟩

theorem unset_ok : unset.Ok := ⟨List.pairwise_singleton _ _, fun r h => by cases List.mem_singleton.mp h; decide, fun a b h => by
  rw [show unset.byte a = none from Bytes.getElem?_empty _] at h; cases h⟩

theorem any_start_breaks : ¬ Steady (fun _ _ _ => True) quiet clean :=
  unsteady (f := 1) (as := [.addr 16, .int 0]) (m := unset) (c := slack 0) (cs := [slack 1, slack 1, slack 1, slack 2, slack 2]) (g := ⟨0, 0, 0⟩) trivial
    ⟨_, rfl, rfl, fun i t v h k => by
      match i with
      | 0 => cases h; cases k; rfl
      | 1 => cases h; cases k; rfl
      | i + 2 => cases h⟩ unset_ok (by decide +kernel)

def Three (m : Mem) (a : Word) : Prop := ∀ fill, tyShop.load 0 (m.raw a fill) = .int 3

theorem stored (m : Mem) (a : Word) : Three (m.write a (tyShop.store 0 (.int 3))) a := by
  intro fill
  have key : ∀ i : Nat, i < 8 → (m.write a (tyShop.store 0 (.int 3))).raw a fill i = if i = 0 then 3 else 0 := by
    intro i hi
    have hs : tyShop.store 0 (.int 3) = [some 3, some 0, some 0, some 0, some 0, some 0, some 0, some 0] := by decide +kernel
    unfold Mem.raw
    rw [hs]
    simp only [Mem.write, Mem.poke_byte]
    have cases8 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases cases8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [BitVec.add_assoc]
  have ex : (List.range 8).map (fun i => (m.write a (tyShop.store 0 (.int 3))).raw a fill (0 + i)) = [3, 0, 0, 0, 0, 0, 0, 0] := by
    have : (List.range 8).map (fun i => (m.write a (tyShop.store 0 (.int 3))).raw a fill (0 + i)) = (List.range 8).map fun i => if i = 0 then (3 : UInt8) else 0 := by
      refine List.map_congr_left fun i hi => ?_
      rw [Nat.zero_add]; exact key i (List.mem_range.mp hi)
    rw [this]; rfl
  show Val.int ((IT.mk false 64).wrap (nat ((List.range 8).map fun i => (m.write a (tyShop.store 0 (.int 3))).raw a fill (0 + i)))) = _
  rw [ex]; rfl

abbrev at0 (b : Word) : Word := b + BitVec.ofNat 64 0

def own (k : Nat) (e : Env) (r : Region) : Frame := ⟨0, 0, k, e, [r], .none⟩
def red (k : Nat) (e : Env) : Frame := ⟨1, 0, k, e, [], .reg 2⟩

def o1 (b : Word) : Env := (∅ : Env).insert 0 (.addr b)
def o2 (b : Word) : Env := (o1 b).insert 1 (.addr (at0 b))
def o3 (b : Word) : Env := (o2 b).insert 3 (.addr b)
def r0 (b : Word) : Env := bind [(0, 2), (1, 0)] [.addr b, .int 1] ∅
def r1 (b : Word) : Env := (r0 b).insert 2 (.addr (at0 b))
def r2 (b : Word) : Env := (r1 b).insert 3 (.int 3)
def r4 (b : Word) : Env := (r2 b).insert 4 (.addr (at0 b))
def r5 (b : Word) : Env := (r4 b).insert 5 (.int 3)

def Quiet (e : Seen) : Prop := ∀ x ∈ e.log, x.got = 3

inductive Calm : State → List Seen → Prop
  | early {k env r m e} : (k, env) ∈ [(0, (∅ : Env)), (1, o1 r.base), (2, o2 r.base)] → Quiet e → Calm ⟨[own k env r], m⟩ [e]
  | ready {k env r m e} : (k, env) ∈ [(3, o2 r.base), (4, o3 r.base)] → Three m (at0 r.base) → Quiet e → Calm ⟨[own k env r], m⟩ [e]
  | reading {k env r m e e'} : (k, env) ∈ [(0, r0 r.base), (1, r1 r.base), (2, r2 r.base), (3, r2 r.base), (4, r4 r.base), (5, r5 r.base), (6, r5 r.base)] →
      Three m (at0 r.base) → Quiet e → Quiet e' → Calm ⟨[red k env, own 5 (o3 r.base) r], m⟩ [e, e']
  | done {env r m e} : Quiet e → Calm ⟨[own 5 env r], m⟩ [e]

theorem Quiet.saw {e : Seen} {l : List Glance} (h : Quiet e) (k : ∀ x ∈ l, x.got = 3) : Quiet (e.saw l) := fun x hx =>
  (List.mem_append.mp hx).elim (h x) (k x)

section
variable {W : World} {c : Choice} {m : Mem} {r : Region}

abbrev go (W : World) (c : Choice) (fs : List Frame) (m : Mem) : Out := step W.toFixed clean c ⟨fs, m⟩

theorem go0 : go W c [own 0 ∅ r] m = .next ⟨[own 1 (o1 r.base) r], m⟩ := rfl
theorem go1 : go W c [own 1 (o1 r.base) r] m = .next ⟨[own 2 (o2 r.base) r], m⟩ := rfl

theorem go2 : (∃ w, go W c [own 2 (o2 r.base) r] m = .fin (.wrong w)) ∨
    go W c [own 2 (o2 r.base) r] m = .next ⟨[own 3 (o2 r.base) r], m.write (at0 r.base) (tyShop.store 0 (.int 3))⟩ := by
  have e : go W c [own 2 (o2 r.base) r] m = stepAct clean c (own 2 (o2 r.base) r) [] m ⟨none, .store, none, [.val 1, .int 3 (some 0)], [some 5, some 0], none⟩
    (storeAt tyShop m (at0 r.base) 0 (.int 3)) := rfl
  rw [e]; unfold storeAt
  split
  · exact .inl ⟨_, rfl⟩
  · exact .inr rfl

theorem go3 : go W c [own 3 (o2 r.base) r] m = .next ⟨[own 4 (o3 r.base) r], m⟩ := rfl

theorem go4 : (∃ x, go W c [own 4 (o3 r.base) r] m = .fin x) ∨ go W c [own 4 (o3 r.base) r] m = .noChoice ∨
    go W c [own 4 (o3 r.base) r] m = .next ⟨[red 0 (r0 r.base), own 5 (o3 r.base) r], m⟩ := by
  obtain ⟨o, ws, fill⟩ := c
  cases o with
  | true => exact .inl ⟨_, rfl⟩
  | false => cases ws with
    | nil => exact .inr (.inr rfl)
    | cons => exact .inr (.inl rfl)

theorem in0 {fs : List Frame} : go W c (red 0 (r0 r.base) :: fs) m = .next ⟨red 1 (r1 r.base) :: fs, m⟩ := rfl
theorem in2 {fs : List Frame} : go W c (red 2 (r2 r.base) :: fs) m = .next ⟨red 3 (r2 r.base) :: fs, m⟩ := rfl
theorem in3 {fs : List Frame} : go W c (red 3 (r2 r.base) :: fs) m = .next ⟨red 4 (r4 r.base) :: fs, m⟩ := rfl
theorem in5 {fs : List Frame} : go W c (red 5 (r5 r.base) :: fs) m = .next ⟨red 6 (r5 r.base) :: fs, m⟩ := rfl
theorem in6 {env : Env} : go W c [red 6 (r5 r.base), own 5 env r] m = .next ⟨[own 5 (env.insert 2 (.int 1)) r], m.close []⟩ := rfl
theorem out4 {env : Env} : ∃ x, go W c [own 5 env r] m = .fin x := ⟨_, rfl⟩

theorem in1 {fs : List Frame} (h : Three m (at0 r.base)) : (∃ w, go W c (red 1 (r1 r.base) :: fs) m = .fin (.wrong w)) ∨
    go W c (red 1 (r1 r.base) :: fs) m = .next ⟨red 2 (r2 r.base) :: fs, m⟩ := by
  have e : go W c (red 1 (r1 r.base) :: fs) m = stepAct clean c (red 1 (r1 r.base)) fs m (loads 3 2) (loadAt tyShop m c.fill (at0 r.base) 0) := rfl
  rw [e]; unfold loadAt
  split
  · exact .inl ⟨_, rfl⟩
  · rw [h c.fill]; exact .inr rfl

theorem in4 {fs : List Frame} (h : Three m (at0 r.base)) : (∃ w, go W c (red 4 (r4 r.base) :: fs) m = .fin (.wrong w)) ∨
    go W c (red 4 (r4 r.base) :: fs) m = .next ⟨red 5 (r5 r.base) :: fs, m⟩ := by
  have e : go W c (red 4 (r4 r.base) :: fs) m = stepAct clean c (red 4 (r4 r.base)) fs m (loads 5 4) (loadAt tyShop m c.fill (at0 r.base) 0) := rfl
  rw [e]; unfold loadAt
  split
  · exact .inl ⟨_, rfl⟩
  · rw [h c.fill]; exact .inr rfl

theorem one (a : Word) : ∀ x ∈ [(⟨a, 0, 3⟩ : Glance)], x.got = 3 := by simp

theorem one_slot {l : Lay} {rs : List Region} (p : Placeds [l] rs) : ∃ r, rs = [r] := by
  cases p with
  | cons _ p => cases p; exact ⟨_, rfl⟩

theorem calm_step {s t : State} {tr : List Event} {G : List Seen} (h : Calm s G) (st : Step W clean s tr t) : Calm t (notes W.toFixed clean s t G) := by
  have none_ : ∀ {l : List Glance}, l = [] → ∀ x ∈ l, x.got = 3 := fun h x hx => by rw [h] at hx; cases hx
  have done_ : ∀ {o : Out}, (∃ x, o = .fin x) → o = .next t ∨ (∃ q as k, o = .ask q as k) → False := by
    rintro _ ⟨_, rfl⟩ (h | ⟨_, _, _, h⟩) <;> cases h
  have key : ∃ c, step W.toFixed clean c s = .next t ∨ ∃ q as k, step W.toFixed clean c s = .ask q as k := by
    cases st with
    | silent h => exact ⟨_, .inl h⟩
    | outside h _ => exact ⟨_, .inr ⟨_, _, _, h⟩⟩
  obtain ⟨c, key⟩ := key
  have next : ∀ {o : State}, step W.toFixed clean c s = .next o → t = o := by
    intro o e; rw [e] at key; rcases key with h | ⟨_, _, _, h⟩ <;> cases h; rfl
  cases h with
  | early hk q =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases next go0; exact .early (by simp) (q.saw (none_ rfl))
    · cases next go1; exact .early (by simp) (q.saw (none_ rfl))
    · rcases go2 with ⟨w, e⟩ | e
      · exact (done_ ⟨_, e⟩ key).elim
      · cases next e; exact .ready (by simp) (stored _ _) (q.saw (none_ rfl))
  | ready hk h q =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases next go3; exact .ready (by simp) h (q.saw (none_ rfl))
    rcases go4 with e | e | e
    · exact (done_ e key).elim
    · rcases key with k | ⟨_, _, _, k⟩ <;> exact absurd (e.symm.trans k) (by simp)
    · cases next e; exact .reading (by simp) h (fun x hx => by cases hx) q
  | reading hk h q q' =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases next in0; exact .reading (by simp) h (q.saw (none_ rfl)) (q'.saw (none_ rfl))
    · rcases in1 h with ⟨w, e⟩ | e
      · exact (done_ ⟨_, e⟩ key).elim
      · cases next e
        exact .reading (by simp) h (q.saw (one _)) (q'.saw (one _))
    · cases next in2; exact .reading (by simp) h (q.saw (none_ rfl)) (q'.saw (none_ rfl))
    · cases next in3; exact .reading (by simp) h (q.saw (none_ rfl)) (q'.saw (none_ rfl))
    · rcases in4 h with ⟨w, e⟩ | e
      · exact (done_ ⟨_, e⟩ key).elim
      · cases next e
        exact .reading (by simp) h (q.saw (one _)) (q'.saw (one _))
    · cases next in5; exact .reading (by simp) h (q.saw (none_ rfl)) (q'.saw (none_ rfl))
    · cases next in6; exact .done q'
  | done q => exact (done_ out4 key).elim

theorem begins_clean {f : FnId} (h : begins clean f = true) : f = 0 := by
  match f with
  | 0 => rfl
  | 1 => exact absurd h (by decide +kernel)
  | 2 => exact absurd h (by decide +kernel)
  | f + 3 =>
    have e : clean.head? (f + 3) = none := rfl
    simp only [begins, e, Option.any_none, Bool.or_false] at h
    exact (Option.some.inj (beq_iff_eq.mp h)).symm

theorem calm {Z : Starts} {s : State} {G : List Seen} (h : Watched (atDoor Z clean) W clean s G) : Calm s G := by
  induction h with
  | step _ st ih => exact calm_step ih st
  | start z a _ e =>
    cases begins_clean z.2
    obtain ⟨_, h1, h2, _⟩ := a
    cases h1
    cases List.length_eq_zero_iff.mp h2.symm
    unfold start at e
    split at e
    · rename_i hg
      cases e
      obtain ⟨b, b1, _, b2, b3, _⟩ := enter_go hg
      cases b1
      obtain ⟨p, _, _⟩ := place_some b2
      obtain ⟨r, hr⟩ := one_slot (l := ⟨8, 8, [[0]]⟩) p
      rw [hr] at b3
      have b3 : _ = own 0 ∅ r := b3
      rw [b3]
      exact .early (k := 0) (by simp) fun x hx => by cases hx
    · cases e

theorem clean_holds {Z : Starts} : Held Z W clean := by
  intro s G w k f e hf he g _ a _ y z hy hz
  have all : ∀ e ∈ G, Quiet e := by
    cases calm w with
    | early _ q => intro e h; cases List.mem_singleton.mp h; exact q
    | ready _ _ q => intro e h; cases List.mem_singleton.mp h; exact q
    | reading _ _ q q' =>
      intro e h
      rcases List.mem_cons.mp h with rfl | h
      · exact q
      · cases List.mem_singleton.mp h; exact q'
    | done q => intro e h; cases List.mem_singleton.mp h; exact q
  have := all e (List.mem_of_getElem? he)
  exact (this _ hy).trans (this _ hz).symm

end

def same : Cert where
  vt := #[10, 3, 10, 3, 10, 3]
  cs := []
  hints := ⟨#[0], #[true], #[some (.param 0 0), some (.param 0 1), some (.inst 0 0), some (.inst 0 1), some (.inst 0 3), some (.inst 0 4)]⟩
  roots := [0, 1]
  places := [⟨0, 0, 0⟩]
  fields := [(2, 0), (4, 0)]
  gaps := [⟨0, 5, [edge (Checked.nodeVal 1) (Checked.nodeVal 3) Checked.W128.neg1 Checked.SRC_CHECK 2,
    ⟨1, 3, 0, 1, 5, 0, Checked.W128.zero, Checked.SRC_FIELD_LOAD, 4, 1, 1⟩]⟩]

theorem same_verified : verify false clean opt 1 1 same = true := by decide +kernel

theorem clean_settled {Z : Starts} {W : World} (f : FnId) : Settled (fun _ => false) (atDoor Z clean) W clean opt f := by
  match f with
  | 1 =>
    obtain ⟨x, y, bs, S⟩ := verify_shown (I := fun _ => false) (fun _ => rfl) same_verified (.inr (clean_holds (Z := Z) (W := W)))
    exact .shown rfl S
  | 0 => exact .same rfl rfl rfl
  | f + 2 => exact .same rfl rfl rfl

theorem clean_opt (W : World) : RefinesOn (fun f => begins clean f = true) W clean opt :=
  have all : ∀ f, Settled (fun _ => false) (atDoor (fun _ _ _ => True) clean) W clean opt f := clean_settled
  have h : RefinesFrom (atDoor (fun _ _ _ => True) clean) W clean opt :=
    refines_from (Wf.fine (Wf.good_ok (by decide +kernel)) W) (Wf.fine (Wf.good_ok (by decide +kernel)) W) rfl all (fun _ h => by cases h) fun _ _ _ _ => rfl
  h.on fun _ _ _ h => ⟨trivial, h⟩

end Ir.Elide.Trial

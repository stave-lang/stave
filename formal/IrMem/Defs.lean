import IrKit.Sound
set_option autoImplicit false

namespace Ir.Opt

structure Place where
  base : Opnd
  steps : List (Opnd × Nat) := []
  off : Nat := 0
deriving DecidableEq, Repr

def Place.at (F : Fixed) (T : Tables) (e : Env) (p : Place) : Word :=
  p.steps.foldl (fun a i => a + BitVec.ofInt 64 ((opnd F T e i.1).toInt * i.2)) (opnd F T e p.base).word + BitVec.ofNat 64 p.off

def Fits (n : Mem) (a : Word) (k : Nat) (r : Raw) : Prop := ∀ i < k, ∀ b, n.byte (a + BitVec.ofNat 64 i) = some b → r i = b

def Reads (T : Types) (n : Mem) (a : Word) (t : Ty) (v : Val) : Prop :=
  n.reach a (T.lay t).size false = none ∧ ∃ r, Fits n a (T.lay t).size r ∧ T.load t r = v

theorem Reads.of_load {T : Types} {n n' : Mem} {fill : Raw} {a : Word} {t : Ty} {v : Val} (h : loadAt T n fill a t = .val (some v) n') :
    Reads T n a t v := by
  unfold loadAt at h
  split at h
  · cases h
  · rename_i hr
    cases h
    exact ⟨hr, n.raw a fill, fun i _ b hb => by simp only [Mem.raw, hb, Option.getD_some], rfl⟩

theorem Reads.keep {T : Types} {n n' : Mem} {a : Word} {t : Ty} {v : Val} (h : Reads T n a t v)
    (reach : n'.reach a (T.lay t).size false = none)
    (same : ∀ i < (T.lay t).size, n'.byte (a + BitVec.ofNat 64 i) = n.byte (a + BitVec.ofNat 64 i)) : Reads T n' a t v := by
  obtain ⟨_, r, h1, h2⟩ := h
  exact ⟨reach, r, fun i hi b hb => h1 i hi b (same i hi ▸ hb), h2⟩

theorem Reads.less {T : Types} {n m : Mem} {a : Word} {t : Ty} {v : Val} (h : Reads T m a t v) (l : n.Less m)
    (reach : n.reach a (T.lay t).size false = none) : Reads T n a t v := by
  obtain ⟨_, r, h1, h2⟩ := h
  exact ⟨reach, r, fun i hi b hb => h1 i hi b (l.1 _ _ hb), h2⟩

structure Fact where
  place : Place
  ty : Ty
  val : Opnd
deriving DecidableEq, Repr

def Fact.Holds (F : Fixed) (T : Tables) (e : Env) (n : Mem) (k : Fact) : Prop :=
  Reads T.types n (k.place.at F T e) k.ty (opnd F T e k.val)

def Place.clear (p q : Place) (k l : Nat) : Bool :=
  p.base == q.base && p.steps == q.steps && (decide (p.off + k ≤ q.off) || decide (q.off + l ≤ p.off)) &&
    decide (p.off + k < 2 ^ 64) && decide (q.off + l < 2 ^ 64)

def Sep (a : Word) (k : Nat) (b : Word) (l : Nat) : Prop := ∀ i < k, ∀ j < l, a + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j

theorem Place.clear_sep {F : Fixed} {T : Tables} {e : Env} {p q : Place} {k l : Nat} (h : p.clear q k l = true) :
    Sep (p.at F T e) k (q.at F T e) l := by
  simp only [Place.clear, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  intro i hi j hj he
  unfold Place.at at he
  rw [h1, h2, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_right_inj, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at he
  have := congrArg BitVec.toNat he
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem write_byte (cs : Cells) : ∀ (m : Mem) (b x : Word), (∀ j < cs.length, x ≠ b + BitVec.ofNat 64 j) → (m.write b cs).byte x = m.byte x := by
  induction cs with
  | nil => intro m b x _; rfl
  | cons c cs ih =>
    intro m b x h
    rw [Mem.write, ih, Mem.poke_byte, ite_eq_right]
    · intro e; exact h 0 (by simp) (by rw [e]; simp)
    · intro j hj e
      refine h (j + 1) (by simpa using hj) (e.trans ?_)
      rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 j)]; rfl

def Narrow (T : Types) (t : Ty) : Prop := ∀ r s : Raw, (∀ i < (T.lay t).size, r i = s i) → T.load t r = T.load t s

theorem Reads.give {T : Types} {n : Mem} {a : Word} {t : Ty} {v : Val} (h : Reads T n a t v) (k : Narrow T t) :
    ∃ fill, loadAt T n fill a t = .val (some v) n := by
  obtain ⟨h1, r, h2, h3⟩ := h
  refine ⟨r, ?_⟩
  unfold loadAt
  rw [h1]
  dsimp only
  rw [k (n.raw a r) r fun i hi => ?_, h3]
  unfold Mem.raw
  cases e : n.byte (a + BitVec.ofNat 64 i) with
  | none => rfl
  | some b => exact (h2 i hi b e).symm

theorem Raw.nat_congr {r s : Raw} {o k : Nat} (h : ∀ i < k, r (o + i) = s (o + i)) : r.nat o k = s.nat o k := by
  unfold Raw.nat Raw.at
  exact congrArg Ir.nat (List.map_congr_left fun i hi => h i (List.mem_range.mp hi))

theorem Narrow.int {T : Types} {t : Ty} {s : Bool} {w : IntW} (h : T.key t = .int s w) (k : (T.lay t).size = w.bits / 8) : Narrow T t := by
  intro r r' e
  unfold Types.load Types.depth Types.decode
  rw [h]
  dsimp only
  have same : r.nat 0 (w.bits / 8) = r'.nat 0 (w.bits / 8) := Raw.nat_congr fun i hi => by rw [Nat.zero_add]; exact e i (k ▸ hi)
  rw [same]

theorem load_reads {T : Types} {n n' : Mem} {fill : Raw} {a : Word} {t : Ty} {v : Option Val} (h : loadAt T n fill a t = .val v n') :
    n' = n ∧ ∃ z, v = some z ∧ Reads T n a t z := by
  have k := h
  unfold loadAt at h
  split at h <;> cases h
  exact ⟨rfl, _, rfl, .of_load k⟩

theorem Did.reads {W : World} {T : Tables} {i : Inst} {as : List Val} {n n' : Mem} {v : Option Val} (hi : i.op = .load)
    (h : Duo.Did W T i as n v n') : n' = n ∧ ∃ z, v = some z ∧ Reads T.types n (as.getD 0 (.int 0)).word (i.ty.getD 0) z := by
  cases h with
  | val e => rw [hi, act_load] at e; exact load_reads e
  | ask e =>
    rw [hi, act_load] at e
    unfold loadAt at e
    split at e <;> cases e

theorem reach_write (m : Mem) (b : Word) (cs : Cells) (a : Word) (k : Nat) (w : Bool) : (m.write b cs).reach a k w = m.reach a k w := by
  unfold Mem.reach
  rw [Mem.write_live]

theorem Reads.write {T : Types} {n : Mem} {a b : Word} {t : Ty} {v : Val} {cs : Cells} (h : Reads T n a t v)
    (sep : Sep a (T.lay t).size b cs.length) : Reads T (n.write b cs) a t v :=
  h.keep (by rw [reach_write]; exact h.1) fun i hi => write_byte cs n b _ (sep i hi)

structure Told where
  res : Vid
  op : Op
  ty : Ty
  args : List Opnd
  tys : List (Option Ty) := []
deriving DecidableEq, Repr

def Told.Holds (F : Fixed) (T : Tables) (e : Env) (k : Told) : Prop :=
  got F T k.op (some k.ty) k.tys (k.args.map (opnd F T e)) = .val (some (e.val k.res))

structure Meet where
  a : Bid
  b : Bid
  names : List (Vid × Opnd)
  facts : List Fact := []
  told : List Told := []
  atA : Nat := 0
  atB : Nat := 0
  homes : List (Vid × Nat) := []
deriving DecidableEq, Repr

structure Meet.Rel (F : Fixed) (T : Tables) (x : Meet) (f g : Frame) (n : Mem) : Prop where
  fn : f.fn = g.fn
  blkA : f.blk = x.a
  blkB : g.blk = x.b
  posA : f.pos = x.atA
  posB : g.pos = x.atB
  slots : f.slots = g.slots
  names : ∀ p ∈ x.names, f.env.val p.1 = opnd F T g.env p.2
  facts : ∀ k ∈ x.facts, k.Holds F T g.env n
  told : ∀ k ∈ x.told, k.Holds F T g.env
  homes : ∀ p ∈ x.homes, ∃ r, g.slots[p.2]? = some r ∧ g.env.val p.1 = .addr r.base

theorem Region.apart_sep {r s : Region} (h : r.apart s = true) (fr : r.base.toNat + r.size ≤ 2 ^ 64) (fs : s.base.toNat + s.size ≤ 2 ^ 64) {a b : Word} {k l : Nat} (hr : r.has a k = true) (hs : s.has b l = true) :
    Sep a k b l := by
  simp only [Region.apart, Region.has, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h hr hs
  intro i hi j hj e
  have := congrArg BitVec.toNat e
  have ha := a.isLt
  have hb := b.isLt
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := i) (by omega),
    Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem live_apart {m : Mem} (h : m.Ok) {r s : Region} (hr : r ∈ m.live) (hs : s ∈ m.live) (ne : r ≠ s) : r.apart s = true ∨ s.apart r = true := by
  have := h.apart
  rw [List.pairwise_iff_getElem] at this
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
  rcases Nat.lt_trichotomy i j with l | l | l
  · exact .inl (this i j hi hj l)
  · subst l; exact absurd rfl ne
  · exact .inr (this j i hj hi l)

theorem live_sep {m : Mem} (h : m.Ok) {r s : Region} (hr : r ∈ m.live) (hs : s ∈ m.live) (ne : r ≠ s) {a b : Word} {k l : Nat}
    (ha : r.has a k = true) (hb : s.has b l = true) : Sep a k b l := by
  rcases live_apart h hr hs ne with e | e
  · exact Region.apart_sep e (h.fits r hr) (h.fits s hs) ha hb
  · exact fun i hi j hj q => Region.apart_sep e (h.fits s hs) (h.fits r hr) hb ha j hj i hi q.symm

theorem slots_ne {rs : List Region} {m0 m : Mem} (h : Owns rs m0 m) {i j : Nat} {r s : Region} (hr : rs[i]? = some r) (hs : rs[j]? = some s)
    (ne : i ≠ j) : r ∈ m.live ∧ s ∈ m.live ∧ r ≠ s := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hr
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hs
  refine ⟨h.live (List.getElem_mem hi), h.live (List.getElem_mem hj), fun e => ?_⟩
  have once := List.pairwise_iff_getElem.mp h.once
  rcases Nat.lt_trichotomy i j with l | l | l
  · exact once i j hi hj l e
  · exact ne l
  · exact once j i hj hi l e.symm

def first (b : Block) : Meet := { a := 0, b := 0, names := b.params.map fun p => (p.1, .val p.1) }

def pass (W : World) (A B : Module) (meets : FnId → List Meet) : Pass where
  W := W
  A := A
  B := B
  pairs a b := a = b
  rel fs g n _ := ∃ x ∈ meets g.fn, ∃ f, fs = [f] ∧ x.Rel W.toFixed A.tab f g n

structure Entry (A B : Module) (meets : FnId → List Meet) (q : FnId) : Prop where
  intro ::
  body : ∃ x y x0 y0, A.body? q = some x ∧ B.body? q = some y ∧ x[0]? = some x0 ∧ y[0]? = some y0 ∧ x0.params = y0.params ∧
    slotLays A.tab.types x0 = slotLays A.tab.types y0 ∧ roomy (slotLays A.tab.types y0) = true ∧ first x0 ∈ meets q

structure Walks (W : World) (A B : Module) (meets : FnId → List Meet) (N : Nat) : Prop where
  walk : ∀ q, ∀ x ∈ meets q, ∀ f g n m, g.fn = q → x.Rel W.toFixed A.tab f g n → (pass W A B meets).duo.Goal N false false [f] g n m

def Paired (A B : Module) (meets : FnId → List Meet) (q : FnId) : Prop :=
  (A.head? q = B.head? q ∧ A.body? q = B.body? q) ∨ (A.head? q = none ∨ A.head? q = B.head? q ∧ Entry A B meets q)

theorem Paired.pair {W : World} {A B : Module} {meets : FnId → List Meet} (tab : A.tab = B.tab) (all : ∀ q, Paired A B meets q) (q : FnId) :
    (pass W A B meets).Pair q q := by
  rcases all q with ⟨h1, h2⟩ | h | ⟨h1, ⟨x, y, x0, y0, e1, e2, e3, e4, e5, e6, e7, e8⟩⟩
  · cases ha : A.fn? q with
    | none => exact .gone ha
    | some x =>
      cases hb : B.fn? q with
      | none => simp only [Module.head?, ha, hb] at h1; cases h1
      | some y =>
        have b1 : A.body? q = x.body := by simp only [Module.body?, ha, Option.bind_some]
        have b2 : B.body? q = y.body := by simp only [Module.body?, hb, Option.bind_some]
        cases hx : x.body with
        | none => exact .outside rfl ha hx hb (by rw [← b2, ← h2, b1, hx])
        | some bs => exact .same rfl (b1.trans hx) (h2 ▸ b1.trans hx) (fun _ _ _ _ _ _ _ _ => rfl) (by
            show Option.map _ (A.head? q) = Option.map _ (B.head? q); rw [h1])
  · refine .gone ?_
    cases ha : A.fn? q with
    | none => exact ha
    | some x => simp only [Module.head?, ha, Option.map_some] at h; cases h
  · refine .changed e1 e2 (by show Option.map _ (A.head? q) = Option.map _ (B.head? q); rw [h1]) ?_
    have ba : A.block? q 0 = some x0 := by simp only [Module.block?, e1, Option.bind_some, e3]
    have bb : B.block? q 0 = some y0 := by simp only [Module.block?, e2, Option.bind_some, e4]
    refine ⟨fun k => ?_, fun {c as d e n m g m'} hl hn hm he => ?_⟩
    · show A.takes q k ↔ B.takes q k
      simp only [Module.takes, ba, bb, Option.some.injEq, exists_eq_left', e5]
    · obtain ⟨b, h2, h3, h4, h5, rfl⟩ := enter_go he
      change B.block? q 0 = some b at h2
      change place (slotLays B.tab.types b) c.slots m.live = some g.slots at h4
      rw [bb] at h2; cases h2
      rw [← tab, ← e6] at h4
      refine ⟨c.slots, _, enter_of (M := A) (c := ⟨false, c.slots, c.fill⟩) d ba (e5 ▸ h3) (place_sub h4 hl.2.1), Mem.open_same hl _, .inr ?_⟩
      refine ⟨first x0, by rw [h5]; exact e8, _, rfl, ?_⟩
      rw [h5]
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun p hp => ?_, fun k hk => (by cases hk), fun k hk => (by cases hk), fun k hk => (by cases hk)⟩
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
      show Env.val _ _ = Env.val _ _
      rw [e5]

theorem Paired.head {A B : Module} {meets : FnId → List Meet} {f : FnId} {h : Head} (all : Paired A B meets f) (hh : A.head? f = some h) :
    B.head? f = some h := by
  rcases all with ⟨h1, _⟩ | h1 | ⟨h1, _⟩
  · exact h1 ▸ hh
  · rw [h1] at hh; cases hh
  · exact h1 ▸ hh

theorem Paired.starts {A B : Module} {meets : FnId → List Meet} (tab : A.tab = B.tab) {f : FnId} {as : List Val} (all : Paired A B meets f)
    (ha : ArgsOk A f as) (hs : A.Starts f as) : B.Starts f as := by
  obtain ⟨c, hc⟩ := hs
  obtain ⟨b, h1, h2, h3⟩ := start_iff.mp hc
  rcases all with ⟨_, e⟩ | h | ⟨_, ⟨x, y, x0, y0, e1, e2, e3, e4, e5, _, e7, _⟩⟩
  · exact ⟨c, start_iff.mpr ⟨b, by simpa only [Module.block?, e] using h1, h2, tab ▸ h3⟩⟩
  · obtain ⟨_, e, _⟩ := ha
    rw [h] at e; cases e
  · simp only [Module.block?, e1, Option.bind_some, e3] at h1
    cases h1
    exact Starts.of_roomy (b := y0) (by simp only [Module.block?, e2, Option.bind_some, e4]) (e5 ▸ h2) (tab ▸ e7)

theorem refines {W : World} {A B : Module} {meets : FnId → List Meet} {N : Nat} (hA : Fine W A) (hB : Fine W B) (tab : A.tab = B.tab)
    (all : ∀ q, Paired A B meets q)
    (walks : Walks W A B meets N) : Refines W A B := by
  have ok : (pass W A B meets).Ok := by
    refine ⟨⟨hA, hB, tab⟩, fun _ _ _ => rfl, fun _ _ => rfl, ?_, N, ?_⟩
    · rintro q _ rfl
      exact Paired.pair tab all q
    · rintro fs g n m ⟨x, hx, f, rfl, hr⟩
      exact walks.walk _ x hx f g n m rfl hr
  exact Pass.refinesOn ok (fun _ _ => rfl) (fun f h _ hh => Paired.head (all f) hh) fun f as _ ha hs => Paired.starts tab (all f) ha hs

end Ir.Opt

import IrMem.LoadWhole
set_option autoImplicit false

namespace Ir.Opt.Load

open Tab Duo Arms

structure Know where
  place : Tm
  ty : Ty
  val : Option Tm
deriving Repr

def Room (T : Tables) (m : Mem) (a : Word) (t : Ty) : Prop := m.reach a (T.types.lay t).size false = none

def Know.Holds (F : Fixed) (T : Tables) (N : Nat) (φ : Nat → Val) (m : Mem) (k : Know) : Prop :=
  k.place.upto N = true ∧ Room T m (k.place.eval F T φ).word k.ty ∧
    ∀ v, k.val = some v → v.upto N = true ∧ Reads T.types m (k.place.eval F T φ).word k.ty (v.eval F T φ)

theorem Know.Holds.mono {F : Fixed} {T : Tables} {N M : Nat} {φ ψ : Nat → Val} {m : Mem} {k : Know} (h : k.Holds F T N φ m)
    (a : Agree N φ ψ) (s : N ≤ M) : k.Holds F T M ψ m := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨upto_mono s _ h1, by rw [← Tm.eval_congr a _ h1]; exact h2, fun v e => ?_⟩
  obtain ⟨h4, h5⟩ := h3 v e
  exact ⟨upto_mono s _ h4, by rw [← Tm.eval_congr a _ h1, ← Tm.eval_congr a _ h4]; exact h5⟩

structure Sit extends Cfg where
  facts : List Know := []

instance : Coe Sit Cfg := ⟨Sit.toCfg⟩

def Knows (K : Duo) (ks : List Know) (N : Nat) (φ : Nat → Val) (m : Mem) : Prop := ∀ k ∈ ks, k.Holds K.W.toFixed K.A.tab N φ m

variable {K : Duo} {x : Sit} {y : Cfg} {n m : Mem} {k d : Nat} {i o i' o' : Bool} {φ ψ : Nat → Val} {f g : Frame} {fs : List Frame} {ks : List Know}

theorem Knows.mono {N M : Nat} (h : Knows K ks N φ m) (a : Agree N φ ψ) (s : N ≤ M) : Knows K ks M ψ m := fun k hk => (h k hk).mono a s
theorem Knows.nil {N : Nat} : Knows K [] N φ m := fun _ h => by cases h

def GoodF (K : Duo) (x : Sit) (k : Nat) (i o : Bool) : Prop :=
  ∀ φ f fs g n m, Shows K x.toCfg φ f fs g → Knows K x.facts x.tab.size φ m → K.Goal k i o (f :: fs) g n m

theorem GoodF.at_least {j : Nat} (h : GoodF K x k i o) (l : k ≤ j) : GoodF K x j i o :=
  fun φ f fs g n m s e => (h φ f fs g n m s e).at_least l

theorem GoodF.of_good (h : Good K x.toCfg k i o) : GoodF K x k i o := fun φ f fs g n m s _ => h φ f fs g n m s
theorem GoodF.bare (h : GoodF K ⟨y, []⟩ k i o) : Good K y k i o := fun φ f fs g n m s => h φ f fs g n m s .nil

def Step (K : Duo) (x y : Cfg) (d : Nat) (i o i' o' : Bool) : Prop :=
  ∀ φ f fs g n m k, Shows K x φ f fs g → (∀ ψ f' fs' g', Shows K y ψ f' fs' g' → Agree x.tab.size φ ψ → x.tab.size ≤ y.tab.size →
    K.Goal k i' o' (f' :: fs') g' n m) → K.Goal (k + d) i o (f :: fs) g n m

theorem Step.good (h : Step K x.toCfg y d i o i' o') (next : GoodF K ⟨y, x.facts⟩ k i' o') : GoodF K x (k + d) i o :=
  fun φ f fs g n m s e => h φ f fs g n m k s fun ψ f' fs' g' s' a l => next ψ f' fs' g' n m s' (e.mono a l)

variable {J : Court} {a b : Inst}

theorem slotTop_step (hc : y.top.code = some (.inl a)) (sa : a.op = .slot) {z : Cfg} (hs : slotTop y a = some z) : Step K y z 1 i o true o := by
  intro φ f fs g n m k sh next
  refine Goal.slotIn (a := a) (sh.top.code.trans hc) sa fun r hr => ?_
  unfold slotTop at hs
  split at hs
  · rename_i j hj
    split at hs
    · rename_i t ht
      cases hs
      obtain ⟨u, q, h1, h2⟩ := sh.slots j t ht
      have hq : r = q := by
        rw [sh.topSlots, sh.top.pos] at hr
        simp only [pickSlots, List.getElem?_map, hj, h1, Option.map_some, Option.getD_some, Option.some.injEq] at hr
        exact hr.symm
      subst hq
      refine next φ (f.after a.res (some (.addr r.base))) fs g
        (sh.moveTop (tab' := y.tab) (ψ := φ) ⟨sh.fit, fun _ _ => rfl, Nat.le_refl _, ?_, ?_, ?_⟩ rfl rfl) (fun _ _ => rfl) (Nat.le_refl _)
      · cases hr : a.res with
        | none => exact sh.top.go _ _ (by simp only [Frame.after, Env.set, sh.top.blk, sh.top.pos])
        | some v => exact sh.top.assign u h2 (by simp only [Frame.after, Env.set, sh.top.blk, sh.top.pos])
      · cases a.res <;> rfl
      · cases a.res <;> rfl
    · cases hs
  · cases hs

theorem slotOut_step (hc : y.out.code = some (.inl a)) (sa : a.op = .slot) {z : Cfg} (hs : slotOut y a = some z) : Step K y z 1 i o i true := by
  intro φ f fs g n m k sh next
  unfold slotOut at hs
  split at hs
  · rename_i v hv
    split at hs
    · rename_i hl
      cases hs
      have hl' : g.pos < g.slots.length := by rw [sh.out.pos, ← sh.lays.get.1]; exact hl
      have hr : g.slots[g.pos]? = some g.slots[g.pos] := List.getElem?_eq_getElem hl'
      refine Goal.slotOut (sh.out.code.trans hc) sa hr ?_
      obtain ⟨ψ, w⟩ := free_spec sh.fit (.addr (g.slots[g.pos]).base)
      have := sh.moveOut (g' := g.after a.res (some (.addr (g.slots[g.pos]).base))) (tab' := y.tab.free.1) (ψ := ψ)
        (h' := { y.out with blk := y.out.blk, pos := y.out.pos + 1, env := y.out.env.insert v y.tab.free.2 })
        ⟨w.fit, w.agree, w.size, (sh.out.mono w.agree w.size).assign w.upto w.eval
          (by simp only [Frame.after, Env.set, hv, sh.out.blk, sh.out.pos]), rfl, rfl⟩ rfl
      refine next ψ f fs _ { this with slots := fun j t e => ?_ } w.agree w.size
      simp only [Std.TreeMap.getElem?_insert] at e
      split at e
      · rename_i c
        cases Nat.compare_eq_eq.mp c
        cases e
        exact ⟨w.upto, _, by rw [← sh.out.pos]; exact hr, w.eval⟩
      · exact this.slots j t e
    · cases hs
  · cases hs

theorem soloTop_step (H : Fair J K) (hc : y.top.code = some (.inl a)) {z : Cfg} (hs : Arms.soloTop J y a = some z) : Step K y z 1 i o true o := by
  intro φ f fs g n m k sh next
  refine Goal.on fun s t on => ?_
  unfold Arms.soloTop at hs
  rw [← H.a] at hs
  simp only [Option.map_eq_some_iff] at hs
  obtain ⟨⟨tab', h'⟩, h1, rfl⟩ := hs
  obtain ⟨hp, v, ψ, h3, h4⟩ := Arms.solo_spec sh.fit sh.top (on.fineIn H.sane) rfl hc h1
  refine Goal.pureIn (sh.top.code.trans hc) hp (fun q e => by rw [show inputs K.W.toFixed K.A f a = _ from rfl, h3] at e; cases e)
    fun u hu => ?_
  rw [show inputs K.W.toFixed K.A f a = _ from rfl, h3] at hu
  cases hu
  have mv := tidy_moved H.good (d := a.res) (r := (tab', h')) h4
  exact next ψ _ fs g (sh.moveTop mv rfl rfl) mv.agree mv.size

theorem soloOut_step (H : Fair J K) (hc : y.out.code = some (.inl a)) {z : Cfg} (hs : Arms.soloOut J y a = some z) : Step K y z 1 i o i true := by
  intro φ f fs g n m k sh next
  refine Goal.on fun s t on => ?_
  unfold Arms.soloOut at hs
  rw [← H.a] at hs
  simp only [Option.map_eq_some_iff] at hs
  obtain ⟨⟨tab', h'⟩, h1, rfl⟩ := hs
  obtain ⟨hp, v, ψ, h3, h4⟩ := Arms.solo_spec sh.fit sh.out (on.fineOut H.sane) H.sane.tab.symm hc h1
  have mv := tidy_moved H.good (d := a.res) (r := (tab', h')) h4
  refine Goal.pureOut (v := v) (sh.out.code.trans hc) hp ?_ (next ψ f fs _ (sh.moveOut mv rfl) mv.agree mv.size)
  have e : inputs K.W.toFixed K.B g a = a.args.map (opnd K.W.toFixed K.A.tab g.env) := by simp only [inputs, H.sane.tab]
  rw [← H.sane.tab, e]
  exact h3

theorem goTop_step (H : Ir.Fits J.toJudge K) {e : Term} (hc : y.top.code = some (.inr e)) {z : Cfg} (hs : goTop J.toJudge y e = some z) :
    Step K y z 1 i o true o := by
  intro φ f fs g n m k sh next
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
    exact next χ _ fs g (sh.moveTop (m1.trans m2) rfl rfl) (m1.trans m2).agree (m1.trans m2).size
  · cases hs

theorem goOut_step (H : Ir.Fits J.toJudge K) {e : Term} (hc : y.out.code = some (.inr e)) {z : Cfg} (hs : goOut J.toJudge y e = some z) :
    Step K y z 1 i o i true := by
  intro φ f fs g n m k sh next
  unfold goOut at hs
  dsimp only at hs
  rw [← H.a] at hs
  obtain ⟨ψ, m1, h1⟩ := way_spec sh.fit sh.out e
  split at hs
  · rename_i t ht
    simp only [Option.map_eq_some_iff] at hs
    obtain ⟨r, hr, rfl⟩ := hs
    obtain ⟨b, hb⟩ := jump_block hr
    have hb' : K.B.block? g.fn t.blk = some b := (m1.half.block _).trans hb
    obtain ⟨tab', h', χ, h2, m2⟩ := jump_spec m1.fit m1.half hb'
    rw [h2] at hr
    cases hr
    refine Goal.jumpOut (sh.out.code.trans hc) (by rw [← H.sane.tab]; exact h1 t ht) hb' ?_
    rw [← H.sane.tab]
    exact next χ f fs _ (sh.moveOut (m1.trans m2) rfl) (m1.trans m2).agree (m1.trans m2).size
  · cases hs

theorem forkTop_step (H : Ir.Fits J.toJudge K) {e : Term} {cs : List Cfg} (hs : forkTop J.toJudge y e = some cs)
    (next : ∀ c ∈ cs, GoodF K ⟨c, ks⟩ k i o) : GoodF K ⟨y, ks⟩ k i o := by
  intro φ f fs g n m sh kn
  unfold forkTop at hs
  dsimp only at hs
  rw [← H.a] at hs
  obtain ⟨ψ, m1, _⟩ := way_spec sh.fit sh.top e
  split at hs
  · rename_i j hj
    split at hs
    · rename_i hl
      cases hs
      refine Goal.fork (ψ j) (fun h => ?_) fun h => ?_
      · exact next _ (.head _) ψ f fs g n m (sh.moveTop (m1.know hl h) rfl rfl) (kn.mono m1.agree m1.size)
      · exact next _ (.tail _ (.head _)) ψ f fs g n m (sh.moveTop (m1.know hl h) rfl rfl) (kn.mono m1.agree m1.size)
    · cases hs
  · cases hs

theorem forkOut_step (H : Ir.Fits J.toJudge K) {e : Term} {cs : List Cfg} (hs : forkOut J.toJudge y e = some cs)
    (next : ∀ c ∈ cs, GoodF K ⟨c, ks⟩ k i o) : GoodF K ⟨y, ks⟩ k i o := by
  intro φ f fs g n m sh kn
  unfold forkOut at hs
  dsimp only at hs
  rw [← H.a] at hs
  obtain ⟨ψ, m1, _⟩ := way_spec sh.fit sh.out e
  split at hs
  · rename_i j hj
    split at hs
    · rename_i hl
      cases hs
      refine Goal.fork (ψ j) (fun h => ?_) fun h => ?_
      · exact next _ (.head _) ψ f fs g n m (sh.moveOut (m1.know hl h) rfl) (kn.mono m1.agree m1.size)
      · exact next _ (.tail _ (.head _)) ψ f fs g n m (sh.moveOut (m1.know hl h) rfl) (kn.mono m1.agree m1.size)
    · cases hs
  · cases hs

theorem taught_size (H : Fair J K) (s : Shows K y φ f fs g) {j : Nat} {c : Bool} (hj : j < y.tab.size) (hb : φ j = .bool c) :
    (taught J y j c).tab.size = y.tab.size := by
  obtain ⟨_, h2⟩ := learn_spec H.good s.fit hj hb
  unfold taught
  rw [← H.a]
  exact h2

theorem teach_step (H : Fair J K) {j : Nat} {u z : Cfg} (hs : teach J y j = some (u, z)) (h1 : GoodF K ⟨u, ks⟩ k i o)
    (h2 : GoodF K ⟨z, ks⟩ k i o) : GoodF K ⟨y, ks⟩ k i o := by
  unfold teach at hs
  split at hs
  · rename_i hc
    cases hs
    rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
    obtain ⟨hj, hc⟩ := hc
    intro φ f fs g n m sh kn
    refine Goal.on fun s t on => ?_
    have hb : ∃ b, φ j = .bool b := by
      rw [← H.a] at hc
      rcases hc with hc | hc
      · exact boolAt_spec sh.top (on.fineIn H.sane) rfl hc
      · exact boolAt_spec sh.out (on.fineOut H.sane) H.sane.tab.symm hc
    refine Goal.fork (φ j) (fun e => ?_) fun e => ?_
    · obtain ⟨b, hb⟩ := hb
      rw [hb] at e
      cases b
      · cases e
      · exact h1 φ f fs g n m (taught_shows H sh hj hb) (kn.mono (fun _ _ => rfl) (Nat.le_of_eq (taught_size H sh hj hb).symm))
    · obtain ⟨b, hb⟩ := hb
      rw [hb] at e
      cases b
      · exact h2 φ f fs g n m (taught_shows H sh hj hb) (kn.mono (fun _ _ => rfl) (Nat.le_of_eq (taught_size H sh hj hb).symm))
      · cases e
  · cases hs

theorem strip_upto {T : Types} {N : Nat} {t : Tm} (h : t.upto N = true) : (t.strip T).upto N = true := by
  unfold Tm.strip
  split
  · simpa [Tm.upto] using h
  · simpa [Tm.upto, Tm.uptos] using h
  · simp only [Tm.upto, Tm.uptos, Bool.and_eq_true] at h; exact h.1
  · split
    · simpa [Tm.upto, Tm.uptos] using h
    · exact h
  · exact h

def norm (T : Types) (tab : Tab) : Nat → Tm → Tm
  | 0, t => t
  | n + 1, t => match t.strip T with
    | .name i => match tab.nodes[i]? with
      | some (.off b k) => norm T tab n (.off b k)
      | some (.app op ty tys as) => if ((Tm.app op ty tys as).strip T).atom then norm T tab n ((Tm.app op ty tys as).strip T) else .name i
      | some (.elem b j s) => .elem b j s
      | _ => .name i
    | .off b k => mkOff (norm T tab n b) k
    | u => u

theorem mkOff_upto {N : Nat} {b : Tm} {k : Nat} (h : b.upto N = true) : (mkOff b k).upto N = true := by
  unfold mkOff
  split
  · simpa [Tm.upto] using h
  · simpa [Tm.upto] using h

theorem norm_spec {F : Fixed} {T : Tables} {tab : Tab} {φ : Nat → Val} (ht : Fit F T tab φ) : ∀ (n : Nat) (t : Tm),
    ((norm T.types tab n t).eval F T φ).word = (t.eval F T φ).word ∧ (t.upto tab.size = true → (norm T.types tab n t).upto tab.size = true)
  | 0, _ => ⟨rfl, id⟩
  | n + 1, t => by
    have h1 := strip_word (F := F) (T := T) (φ := φ) t
    have h2 := fun h => strip_upto (T := T.types) (N := tab.size) (t := t) h
    unfold norm
    generalize t.strip T.types = u at h1 h2
    split
    · rename_i i
      have node : ∀ w, tab.nodes[i]? = some w → w.eval F T φ = φ i ∧ w.upto tab.size = true := fun w hw =>
        ⟨ht.node i w hw, upto_mono (Nat.succ_le_of_lt (Array.getElem?_eq_some_iff.mp hw).1) _ (ht.bound i w hw)⟩
      split
      · rename_i b k hn
        obtain ⟨e1, e2⟩ := node _ hn
        obtain ⟨i1, i2⟩ := norm_spec ht n (.off b k)
        exact ⟨by rw [i1, e1, ← h1]; rfl, fun _ => i2 e2⟩
      · rename_i op ty tys as hn
        obtain ⟨e1, e2⟩ := node _ hn
        split
        · obtain ⟨i1, i2⟩ := norm_spec ht n ((Tm.app op ty tys as).strip T.types)
          exact ⟨by rw [i1, strip_word, e1, ← h1]; rfl, fun _ => i2 (strip_upto e2)⟩
        · exact ⟨h1, h2⟩
      · rename_i b j s hn
        obtain ⟨e1, e2⟩ := node _ hn
        exact ⟨by rw [e1, ← h1]; rfl, fun _ => e2⟩
      · exact ⟨h1, h2⟩
    · rename_i b k
      obtain ⟨i1, i2⟩ := norm_spec ht n b
      refine ⟨?_, fun h => mkOff_upto (i2 (by simpa [Tm.upto] using h2 h))⟩
      rw [mkOff_eval, i1, ← h1]; rfl
    · exact ⟨h1, h2⟩

def told (ks : List Know) (p : Tm) (t : Ty) : Option Tm := (ks.find? fun k => k.ty == t && k.place.same p && k.val.isSome).bind (·.val)

theorem told_spec {p : Tm} {t : Ty} {v : Tm} (h : told ks p t = some v) : ⟨p, t, some v⟩ ∈ ks := by
  unfold told at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨q, h1, h3⟩ := h
  have h2 := List.find?_some h1
  rw [Bool.and_eq_true, Bool.and_eq_true] at h2
  have := List.mem_of_find?_eq_some h1
  obtain ⟨a, b, c⟩ := q
  dsimp only at h2 h3 ⊢
  rw [← eq_of_beq h2.1.1, ← Tm.same_eq h2.1.2, ← h3]
  exact this

def whole (T : Types) (ks : List Know) (p : Tm) (t : Ty) : Option (Ty × Tm × Nat) :=
  let q := parted p
  ks.findSome? fun k => match k.val with
    | some v => if (parted k.place).1.same q.1 && decide ((parted k.place).2 ≤ q.2) && decide (q.2 + (T.lay t).size ≤ (parted k.place).2 + (T.lay k.ty).size)
        && (fieldAt T k.ty (q.2 - (parted k.place).2) (T.lay t).size).isSome then some (k.ty, v, q.2 - (parted k.place).2) else none
    | none => none

theorem whole_spec {F : Fixed} {T : Tables} {p v : Tm} {t s : Ty} {d N : Nat} (kn : ∀ k ∈ ks, k.Holds F T N φ m) (h : whole T.types ks p t = some (s, v, d)) :
    v.upto N = true ∧ ∃ a, (p.eval F T φ).word = a + BitVec.ofNat 64 d ∧ d + (T.types.lay t).size ≤ (T.types.lay s).size ∧ Reads T.types m a s (v.eval F T φ) := by
  obtain ⟨k, h1, h2⟩ := List.exists_of_findSome?_eq_some h
  split at h2
  · rename_i w hw
    split at h2
    · rename_i h3
      cases h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
      obtain ⟨⟨⟨h4, h5⟩, h6⟩, _⟩ := h3
      obtain ⟨_, _, h7⟩ := kn k h1
      obtain ⟨h8, h9⟩ := h7 v hw
      refine ⟨h8, _, ?_, by omega, h9⟩
      rw [parted_word p, parted_word k.place, Tm.same_eq h4, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    · cases h2
  · cases h2

def tell (rs : List Rule) (depth : Nat) (T : Tables) (tab : Tab) (ks : List Know) (p : Tm) (t : Ty) : Option (Tab × Tm) :=
  match told ks p t with
  | some v => some (tab, v)
  | none => if decide (14 ≤ T.types.depth) && steady T.types 8 t then
      (whole T.types ks p t).bind fun r => pluck rs depth T t 6 tab r.1 r.2.1 r.2.2 else none

theorem tell_spec {F : Fixed} {T : Tables} {rs : List Rule} {depth : Nat} {tab tab' : Tab} {p w : Tm} {t : Ty} (hm : m.Ok) (ht : Fit F T tab φ)
    (kn : ∀ k ∈ ks, k.Holds F T tab.size φ m) (h : tell rs depth T tab ks p t = some (tab', w)) :
    ∃ v ψ, Grown F T tab φ tab' w v ψ ∧ Reads T.types m (p.eval F T φ).word t v := by
  unfold tell at h
  split at h
  · rename_i v hv
    cases h
    obtain ⟨_, _, h3⟩ := kn _ (told_spec hv)
    obtain ⟨h4, h5⟩ := h3 _ rfl
    exact ⟨_, φ, ⟨ht, fun _ _ => rfl, Nat.le_refl _, h4, rfl⟩, h5⟩
  · split at h
    · rename_i h1
      rw [Bool.and_eq_true, decide_eq_true_eq] at h1
      rw [Option.bind_eq_some_iff] at h
      obtain ⟨⟨s, v, d⟩, h2, h3⟩ := h
      obtain ⟨h4, a, h5, h6, h7, r, h8, h9⟩ := whole_spec kn h2
      obtain ⟨ψ, g⟩ := pluck_spec h1.2 6 tab φ s v d T.types.depth r 0 tab' w ht h4 (by omega) h9.symm h3
      refine ⟨_, ψ, g, ?_, fun i => r (d + i), fun i hi b hb => ?_, ?_⟩
      · rw [h5]; exact reach_inner hm h7 h6
      · rw [h5, BitVec.add_assoc, ← BitVec.ofNat_add] at hb
        exact h8 _ (by omega) b hb
      · unfold Types.load
        rw [steady_spec 8 t h1.2 _ (by omega), show 0 + d = d + 0 by omega, decode_shift]
    · cases h

def leaves (T : Types) : Nat → Ty → Nat → List (Nat × Ty)
  | 0, _, _ => []
  | n + 1, t, d =>
    let go := fun (l : List (Ty × Nat)) => l.flatMap fun p => (d + p.2, p.1) :: leaves T n p.1 (d + p.2)
    match T.key t with
    | .tuple us => go (us.zip ((T.lay t).offs.headD []))
    | .adt _ _ => match T.shape t with
      | .struct us => go (us.zip ((T.lay t).offs.headD []))
      | .enum _ => []
    | _ => []

def derive (rs : List Rule) (depth : Nat) (T : Tables) (p : Tm) (r : Tab × List Know) (l : Nat × Ty) : Tab × List Know :=
  let q := norm T.types r.1 8 (.off p l.1)
  match tell rs depth T r.1 r.2 q l.2 with
  | some u => (u.1, ⟨q, l.2, some u.2⟩ :: r.2)
  | none => r

theorem derive_spec {F : Fixed} {T : Tables} {rs : List Rule} {depth N : Nat} {p : Tm} {r : Tab × List Know} (hm : m.Ok) (hp : p.upto N = true) (l : Nat × Ty)
    (hN : N ≤ r.1.size) (ht : Fit F T r.1 φ) (kn : ∀ k ∈ r.2, k.Holds F T r.1.size φ m) :
    ∃ ψ, Fit F T (derive rs depth T p r l).1 ψ ∧ Agree r.1.size φ ψ ∧ r.1.size ≤ (derive rs depth T p r l).1.size ∧
      ∀ k ∈ (derive rs depth T p r l).2, k.Holds F T (derive rs depth T p r l).1.size ψ m := by
  unfold derive
  dsimp only
  split
  · rename_i u hu
    obtain ⟨v, ψ, g, h⟩ := tell_spec hm ht kn hu
    refine ⟨ψ, g.fit, g.agree, g.size, fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · have hq : (norm T.types r.1 8 (.off p l.1)).upto r.1.size = true := (norm_spec ht 8 _).2 (upto_mono hN _ hp)
      have e := Tm.eval_congr (F := F) (T := T) g.agree _ hq
      refine ⟨upto_mono g.size _ hq, ?_, fun w ew => ?_⟩
      · unfold Room; dsimp only; rw [← e]; exact h.1
      · cases ew
        exact ⟨g.upto, by dsimp only; rw [← e, g.eval]; exact h⟩
    · exact (kn k hk).mono g.agree g.size
  · exact ⟨φ, ht, fun _ _ => rfl, Nat.le_refl _, kn⟩

theorem derives_spec {F : Fixed} {T : Tables} {rs : List Rule} {depth N : Nat} {p : Tm} (hm : m.Ok) (hp : p.upto N = true) : ∀ (ls : List (Nat × Ty))
    (r : Tab × List Know) (φ : Nat → Val), N ≤ r.1.size → Fit F T r.1 φ → (∀ k ∈ r.2, k.Holds F T r.1.size φ m) →
    ∃ ψ, Fit F T (ls.foldl (derive rs depth T p) r).1 ψ ∧ Agree r.1.size φ ψ ∧ r.1.size ≤ (ls.foldl (derive rs depth T p) r).1.size ∧
      ∀ k ∈ (ls.foldl (derive rs depth T p) r).2, k.Holds F T (ls.foldl (derive rs depth T p) r).1.size ψ m
  | [], r, φ, _, ht, kn => ⟨φ, ht, fun _ _ => rfl, Nat.le_refl _, kn⟩
  | l :: ls, r, φ, hN, ht, kn => by
    obtain ⟨ψ, h1, h2, h3, h4⟩ := derive_spec (rs := rs) (depth := depth) hm hp l hN ht kn
    obtain ⟨χ, k1, k2, k3, k4⟩ := derives_spec hm hp ls _ ψ (Nat.le_trans hN h3) h1 h4
    exact ⟨χ, k1, h2.trans k2 h3, Nat.le_trans h3 k3, k4⟩

def shoots (T : Types) (n : Nat) (k : Know) : List (Nat × Ty) := if k.val.isSome && k.place.upto n then leaves T 3 k.ty 0 else []

def bloom (rs : List Rule) (depth : Nat) (T : Tables) (x : Sit) : Sit :=
  match x.facts with
  | k :: _ =>
    let ls := shoots T.types x.tab.size k
    if ls.isEmpty || decide (12 < ls.length) then x else
      let r := ls.foldl (derive rs depth T k.place) (x.tab, x.facts)
      { x with tab := r.1, facts := r.2 }
  | [] => x

def loadTop (rs : List Rule) (depth : Nat) (T : Tables) (x : Sit) (a : Inst) : Option Sit :=
  match a.args with
  | [p] =>
    let r := x.top.read T x.tab p
    match tell rs depth T r.1 x.facts (norm T.types r.1 8 r.2.2) (a.ty.getD 0) with
    | some u => if narrow T.types (a.ty.getD 0) then some { x with tab := u.1, top := r.2.1.put a.res u.2 } else none
    | none => none
  | _ => none

theorem act_at {F : Fixed} {T : Tables} {fill : Raw} {as : List Val} {ty : Option Ty} {tys : List (Option Ty)} :
    act F T m fill .load ty tys as = loadAt T.types m fill (as.getD 0 (.int 0)).word (ty.getD 0) := rfl

theorem load_wrong {T : Types} {fill : Raw} {q : Word} {t : Ty} {w : Wrong} (h : n.reach q (T.lay t).size false = some w) :
    loadAt T n fill q t = .wrong w := by
  unfold loadAt; rw [h]

theorem loadTop_good {rs : List Rule} {depth : Nat} (H : Ir.Fits J.toJudge K) (hc : x.top.code = some (.inl a)) (ha : a.op = .load) {z : Sit} (hs : loadTop rs depth J.A.tab x a = some z)
    (next : GoodF K z k true o) : GoodF K x (k + 1) i o := by
  intro φ f fs g n m sh kn
  refine Goal.on fun s t on => ?_
  rw [← H.a] at hs
  unfold loadTop at hs
  split at hs
  · rename_i p hp
    dsimp only at hs
    split at hs
    · rename_i u hu
      split at hs
      · rename_i nr
        cases hs
        obtain ⟨ψ, r⟩ := read_spec sh.fit sh.top p
        have kn' := kn.mono r.grown.agree r.grown.size
        obtain ⟨v, χ, gr, h3⟩ := tell_spec (on.okOut H.sane) r.grown.fit kn' hu
        rw [(norm_spec r.grown.fit 8 _).1, r.grown.eval] at h3
        have ne : a.op ≠ .slot := by rw [ha]; exact fun h => by cases h
        have ev : ∀ fill, act K.W.toFixed K.A.tab n fill a.op a.ty a.tys (inputs K.W.toFixed K.A f a) =
            loadAt K.A.tab.types n fill (opnd K.W.toFixed K.A.tab f.env p).word (a.ty.getD 0) := fun fill => by rw [ha, inputs, hp]; rfl
        cases hr : n.reach (opnd K.W.toFixed K.A.tab f.env p).word (K.A.tab.types.lay (a.ty.getD 0)).size false with
        | some w => exact Goal.wrongIn (fill := fun _ => 0) (w := w) (sh.top.code.trans hc) ne (by rw [ev]; exact load_wrong hr)
        | none =>
          obtain ⟨fill, hl⟩ := (h3.less on.less hr).give (narrow_spec nr)
          refine Goal.skipIn (fill := fill) (sh.top.code.trans hc) ne (v := some v) (by rw [ev]; exact hl) ?_
          rw [Frame.after_put (.inr rfl)]
          have kn2 := kn'.mono gr.agree gr.size
          refine next χ _ fs g n m (sh.moveTop (f' := f.put a.res v) (ψ := χ)
            ⟨gr.fit, r.grown.agree.trans gr.agree r.grown.size, Nat.le_trans r.grown.size gr.size, (r.half.mono gr.agree gr.size).put a.res gr.upto gr.eval, ?_, ?_⟩
            (f.put_slots _ _) (f.put_dest _ _)) kn2
          · rw [Half.put_pick, r.same]
          · rw [Half.put_dest, r.same]
      · cases hs
    · cases hs
  · cases hs

def learnLoad (T : Tables) (tab : Tab) (p : Tm) (t : Ty) (v : Tm) (ks : List Know) : List Know := ⟨norm T.types tab 8 p, t, some v⟩ :: ks

theorem learnLoad_spec {F : Fixed} {T : Tables} {tab : Tab} {p v : Tm} {t : Ty} (ht : Fit F T tab φ) (h : ∀ k ∈ ks, k.Holds F T tab.size φ m)
    (h1 : p.upto tab.size = true) (h2 : v.upto tab.size = true) (h3 : Reads T.types m (p.eval F T φ).word t (v.eval F T φ)) :
    ∀ k ∈ learnLoad T tab p t v ks, k.Holds F T tab.size φ m := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl | hk
  · refine ⟨(norm_spec ht 8 p).2 h1, by dsimp only; rw [(norm_spec ht 8 p).1]; exact h3.1, fun u e => ?_⟩
    cases e
    exact ⟨h2, by dsimp only; rw [(norm_spec ht 8 p).1]; exact h3⟩
  · exact h k hk

def dropF (T : Tables) (x : Sit) (a : Inst) : Option Sit :=
  if a.op = .load then
    match a.args with
    | [p] =>
      let r := x.top.read T x.tab p
      let v := r.1.free
      some { x with tab := v.1, top := r.2.1.put a.res v.2, facts := learnLoad T v.1 r.2.2 (a.ty.getD 0) v.2 x.facts }
    | _ => none
  else (dropTop x a).map fun y => ⟨y, []⟩

theorem raw_less (h : n.Less m) (q : Word) (r : Raw) : n.raw q (m.raw q r) = m.raw q r := by
  funext i
  unfold Mem.raw
  cases e : n.byte (q + BitVec.ofNat 64 i) with
  | none => rfl
  | some b => rw [h.1 _ _ e]; rfl

theorem dropF_good (H : Ir.Fits J.toJudge K) (hc : x.top.code = some (.inl a)) {z : Sit} (hs : dropF J.A.tab x a = some z)
    (next : GoodF K z k true o) : GoodF K x (k + 1) i o := by
  unfold dropF at hs
  split at hs
  · rename_i ha
    intro φ f fs g n m sh kn
    refine Goal.on fun s t on => ?_
    rw [← H.a] at hs
    split at hs
    · rename_i p hp
      cases hs
      have ne : a.op ≠ .slot := by rw [ha]; exact fun h => by cases h
      have ev : ∀ fill, act K.W.toFixed K.A.tab n fill a.op a.ty a.tys (inputs K.W.toFixed K.A f a) =
          loadAt K.A.tab.types n fill (opnd K.W.toFixed K.A.tab f.env p).word (a.ty.getD 0) := fun fill => by rw [ha, inputs, hp]; rfl
      cases hr : n.reach (opnd K.W.toFixed K.A.tab f.env p).word (K.A.tab.types.lay (a.ty.getD 0)).size false with
      | some w => exact Goal.wrongIn (fill := fun _ => 0) (w := w) (sh.top.code.trans hc) ne (by rw [ev]; exact load_wrong hr)
      | none =>
        let v := K.A.tab.types.load (a.ty.getD 0) (m.raw (opnd K.W.toFixed K.A.tab f.env p).word fun _ => 0)
        have rm : Reads K.A.tab.types m (opnd K.W.toFixed K.A.tab f.env p).word (a.ty.getD 0) v :=
          ⟨Mem.reach_less on.less hr, _, fun i _ b hb => by simp only [Mem.raw, hb, Option.getD_some], rfl⟩
        refine Goal.skipIn (fill := m.raw (opnd K.W.toFixed K.A.tab f.env p).word fun _ => 0) (v := some v) (sh.top.code.trans hc) ne ?_ ?_
        · rw [ev]; unfold loadAt; rw [hr, raw_less on.less]
        obtain ⟨ψ, r⟩ := read_spec sh.fit sh.top p
        obtain ⟨χ, w⟩ := free_spec r.grown.fit v
        rw [Frame.after_put (.inr rfl)]
        refine next χ _ fs g n m (sh.moveTop (f' := f.put a.res v) (ψ := χ)
          ⟨w.fit, r.grown.agree.trans w.agree r.grown.size, Nat.le_trans r.grown.size w.size,
            (r.half.mono w.agree w.size).put a.res w.upto w.eval, ?_, ?_⟩ (f.put_slots _ _) (f.put_dest _ _)) ?_
        · rw [Half.put_pick, r.same]
        · rw [Half.put_dest, r.same]
        · exact learnLoad_spec w.fit ((kn.mono r.grown.agree r.grown.size).mono w.agree w.size) (upto_mono w.size _ r.grown.upto) w.upto
            (by rw [w.eval, ← Tm.eval_congr w.agree _ r.grown.upto, r.grown.eval]; exact rm)
    · cases hs
  · rw [Option.map_eq_some_iff] at hs
    obtain ⟨y, hy, rfl⟩ := hs
    exact .of_good (dropTop_good hc hy next.bare)

def covers (T : Types) (ks : List Know) (p : Tm) (t : Ty) : Bool :=
  let q := parted p
  ks.any fun k => (parted k.place).1.same q.1 && decide ((parted k.place).2 ≤ q.2) && decide (q.2 + (T.lay t).size ≤ (parted k.place).2 + (T.lay k.ty).size)

theorem covers_spec {F : Fixed} {T : Tables} {N : Nat} {p : Tm} {t : Ty} (hm : m.Ok) (h : ∀ k ∈ ks, k.Holds F T N φ m) (hr : covers T.types ks p t = true) :
    m.reach (p.eval F T φ).word (T.types.lay t).size false = none := by
  obtain ⟨k, h1, h2⟩ := List.any_eq_true.mp hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
  obtain ⟨⟨h3, h4⟩, h5⟩ := h2
  have h6 := (h k h1).2.1
  unfold Room at h6
  have := reach_inner (d := (parted p).2 - (parted k.place).2) (t := (T.types.lay t).size) hm h6 (by omega)
  rw [parted_word k.place, Tm.same_eq h3, BitVec.add_assoc, ← BitVec.ofNat_add, show (parted k.place).2 + ((parted p).2 - (parted k.place).2) = (parted p).2 by omega,
    ← parted_word p] at this
  exact this

theorem bloom_good {rs : List Rule} {depth : Nat} (H : Ir.Fits J.toJudge K) (h : GoodF K (bloom rs depth J.A.tab x) k i o) : GoodF K x k i o := by
  intro φ f fs g n m sh kn
  refine Goal.on fun s t on => ?_
  rw [← H.a] at h
  unfold bloom at h
  split at h
  · rename_i q ks hq
    dsimp only at h
    split at h
    · exact h φ f fs g n m sh kn
    · rename_i hl
      have hp : q.place.upto x.tab.size = true := by
        by_cases e : (q.val.isSome && q.place.upto x.tab.size) = true
        · rw [Bool.and_eq_true] at e; exact e.2
        · unfold shoots at hl; rw [ite_eq_right e] at hl; simp at hl
      obtain ⟨ψ, h1, h2, h3, h4⟩ := derives_spec (rs := rs) (depth := depth) (on.okOut H.sane) hp
        (shoots K.A.tab.types x.tab.size q) (x.tab, x.facts) φ (Nat.le_refl _) sh.fit kn
      exact h ψ f fs g n m (sh.moveTab h1 h2 h3) h4
  · exact h φ f fs g n m sh kn

def missingAt (T : Tables) (x : Sit) (p : Tm) (l : Nat × Ty) : Bool :=
  !(x.facts.any fun q => q.ty == l.2 && q.val.isSome && q.place.same (norm T.types x.tab 8 (.off p l.1)))

def rends (rs : List Rule) (depth : Nat) (T : Tables) (x : Sit) (a : Inst) : Sit :=
  match a.op, a.args with
  | .store, p :: _ =>
    let base := (parted (norm T.types x.tab 8 (x.top.read T x.tab p).2.2)).1
    match x.facts.find? fun k => (parted k.place).1.same base && !(shoots T.types x.tab.size k).isEmpty with
    | some k =>
      let ls := (shoots T.types x.tab.size k).filter (missingAt T x k.place)
      if ls.isEmpty || decide (12 < ls.length) then x else
        let r := ls.foldl (derive rs depth T k.place) (x.tab, x.facts)
        { x with tab := r.1, facts := r.2 }
    | none => x
  | _, _ => x

theorem rends_top (rs : List Rule) (depth : Nat) (T : Tables) (x : Sit) (a : Inst) : (rends rs depth T x a).top = x.top ∧ (rends rs depth T x a).out = x.out := by
  unfold rends
  split
  · dsimp only
    split
    · split <;> exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem rends_good {rs : List Rule} {depth : Nat} (H : Ir.Fits J.toJudge K) (h : GoodF K (rends rs depth J.A.tab x a) k i o) : GoodF K x k i o := by
  intro φ f fs g n m sh kn
  refine Goal.on fun s t on => ?_
  rw [← H.a] at h
  unfold rends at h
  split at h
  · dsimp only at h
    split at h
    · rename_i q hq
      split at h
      · exact h φ f fs g n m sh kn
      · have hp : q.place.upto x.tab.size = true := by
          have := List.find?_some hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
          have hl := this.2
          by_cases e : (q.val.isSome && q.place.upto x.tab.size) = true
          · rw [Bool.and_eq_true] at e; exact e.2
          · unfold shoots at hl; rw [ite_eq_right e] at hl; simp at hl
        obtain ⟨ψ, h1, h2, h3, h4⟩ := derives_spec (rs := rs) (depth := depth) (on.okOut H.sane) hp
          ((shoots K.A.tab.types x.tab.size q).filter (missingAt K.A.tab x q.place)) (x.tab, x.facts) φ (Nat.le_refl _) sh.fit kn
        exact h ψ f fs g n m (sh.moveTab h1 h2 h3) h4
    · exact h φ f fs g n m sh kn
  · exact h φ f fs g n m sh kn

def loadOut (T : Tables) (x : Sit) (a : Inst) : Option Sit :=
  match a.args with
  | [p] =>
    let r := x.out.read T x.tab p
    let v := r.1.free
    if covers T.types x.facts (norm T.types r.1 8 r.2.2) (a.ty.getD 0) || roomIn x.slots x.lays (norm T.types r.1 8 r.2.2) (T.types.lay (a.ty.getD 0)).size then
      some { x with tab := v.1, out := r.2.1.put a.res v.2, facts := learnLoad T v.1 r.2.2 (a.ty.getD 0) v.2 x.facts }
    else none
  | _ => none

theorem loadOut_good (H : Ir.Fits J.toJudge K) (hc : x.out.code = some (.inl a)) (ha : a.op = .load) {z : Sit} (hs : loadOut J.A.tab x a = some z)
    (next : GoodF K z k i true) : GoodF K x (k + 1) i o := by
  intro φ f fs g n m sh kn
  refine Goal.on fun s t on => ?_
  rw [← H.a] at hs
  unfold loadOut at hs
  split at hs
  · rename_i p hp
    dsimp only at hs
    split at hs
    · rename_i rm
      cases hs
      obtain ⟨ψ, r⟩ := read_spec sh.fit sh.out p
      have kn' := kn.mono r.grown.agree r.grown.size
      have hr : m.reach ((norm K.A.tab.types (x.out.read K.A.tab x.tab p).1 8 (x.out.read K.A.tab x.tab p).2.2).eval K.W.toFixed K.A.tab ψ).word
          (K.A.tab.types.lay (a.ty.getD 0)).size false = none := by
        rcases Bool.or_eq_true _ _ ▸ rm with rm | rm
        · exact covers_spec (on.okOut H.sane) kn' rm
        · refine roomIn_spec (N := x.tab.size) (rs := g.slots) (fun k t e => ?_) sh.lays (fun r hr => (on.slotsOut hr).1) rm
          obtain ⟨c1, r', c2, c3⟩ := sh.slots k t e
          exact ⟨c1, r', c2, by rw [← Tm.eval_congr r.grown.agree _ c1]; exact c3⟩
      rw [(norm_spec r.grown.fit 8 _).1, r.grown.eval] at hr
      have ne : a.op ≠ .slot := by rw [ha]; exact fun h => by cases h
      refine Goal.output (g' := fun c => g.after a.res (some (K.A.tab.types.load (a.ty.getD 0) (m.raw (opnd K.W.toFixed K.A.tab g.env p).word c.fill))))
        (m' := fun _ => m) (fun c ts => ?_) (fun _ => rfl) (fun _ => id) (fun _ _ h => h) fun c => ?_
      · rw [step_act (sh.out.code.trans hc) ne, ← H.sane.tab, ha, hp, act_at]
        unfold loadAt
        simp only [List.map_cons, List.getD_cons_zero]
        rw [hr]; rfl
      · generalize hv : K.A.tab.types.load (a.ty.getD 0) (m.raw (opnd K.W.toFixed K.A.tab g.env p).word c.fill) = v
        obtain ⟨χ, w⟩ := free_spec r.grown.fit v
        rw [Frame.after_put (.inr rfl)]
        refine next χ f fs _ n m (sh.moveOut (g' := g.put a.res v) (ψ := χ)
          ⟨w.fit, r.grown.agree.trans w.agree r.grown.size, Nat.le_trans r.grown.size w.size,
            (r.half.mono w.agree w.size).put a.res w.upto w.eval, ?_, ?_⟩ (g.put_slots _ _)) ?_
        · rw [Half.put_pick, r.same]
        · rw [Half.put_dest, r.same]
        · refine learnLoad_spec w.fit (kn'.mono w.agree w.size) (upto_mono w.size _ r.grown.upto) w.upto ?_
          rw [w.eval, ← Tm.eval_congr w.agree _ r.grown.upto, r.grown.eval]
          exact ⟨hr, _, fun i _ b hb => by simp only [Mem.raw, hb, Option.getD_some], hv⟩
    · cases hs
  · cases hs

def peek (T : Tables) (x : Sit) : Sit :=
  match x.top.code with
  | some (.inl a) => match a.op, a.args with
    | .load, [p] =>
      let r := x.top.read T x.tab p
      { x with tab := r.1, top := r.2.1, facts := ⟨norm T.types r.1 8 r.2.2, a.ty.getD 0, none⟩ :: x.facts }
    | _, _ => x
  | _ => x

theorem peek_good (H : Ir.Fits J.toJudge K) (h : GoodF K (peek J.A.tab x) (k + 1) i o) : GoodF K x (k + 1) i o := by
  intro φ f fs g n m sh kn
  rw [← H.a] at h
  unfold peek at h
  split at h
  · rename_i a hc
    split at h
    · rename_i p ha hp
      have ne : a.op ≠ .slot := by rw [ha]; exact fun h => by cases h
      have ev : ∀ fill, act K.W.toFixed K.A.tab n fill a.op a.ty a.tys (inputs K.W.toFixed K.A f a) =
          loadAt K.A.tab.types n fill (opnd K.W.toFixed K.A.tab f.env p).word (a.ty.getD 0) := fun fill => by rw [ha, inputs, hp]; rfl
      cases hr : n.reach (opnd K.W.toFixed K.A.tab f.env p).word (K.A.tab.types.lay (a.ty.getD 0)).size false with
      | some w => exact Goal.wrongIn (fill := fun _ => 0) (w := w) (sh.top.code.trans hc) ne (by rw [ev]; exact load_wrong hr)
      | none =>
        refine Goal.on fun s t on => ?_
        obtain ⟨ψ, r⟩ := read_spec sh.fit sh.top p
        refine h ψ f fs g n m (sh.moveTop (Moved.of_read r) rfl rfl) fun k hk => ?_
        rcases List.mem_cons.mp hk with rfl | hk
        · refine ⟨(norm_spec r.grown.fit 8 _).2 r.grown.upto, ?_, fun v e => by cases e⟩
          unfold Room
          dsimp only
          rw [(norm_spec r.grown.fit 8 _).1, r.grown.eval]
          exact Mem.reach_less on.less hr
        · exact (kn.mono r.grown.agree r.grown.size) k hk
    · exact h φ f fs g n m sh kn
  · exact h φ f fs g n m sh kn

theorem peek_out (T : Tables) : (peek T x).out = x.out := by
  unfold peek
  split
  · split <;> rfl
  · rfl

end Ir.Opt.Load

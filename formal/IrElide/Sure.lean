import IrKit.Sound
set_option autoImplicit false

namespace Ir.Elide

def denies (T : Types) (p : Vid) (i : Inst) : Bool :=
  i.op == .total .not && i.args == [.val p] && T.key (i.ty.getD 0) == .bool &&
    i.tys.all fun t => match t with | some t => !(T.key t).opaque | none => true

def denials (T : Types) (p : Vid) (b : Block) : List Vid := b.insts.toList.filterMap fun i => if denies T p i then i.res else none

def goals : Term → List Bid
  | .br t => [t.blk]
  | .cbr _ t f => [t.blk, f.blk]
  | .switch _ cs d => cs.map (·.2.blk) ++ [d.blk]
  | _ => []

def nexts (T : Types) (p : Vid) (b : Block) : List Bid :=
  match b.term with
  | .cbr (.val c) t f => if c = p then [f.blk] else if (denials T p b).contains c then [t.blk] else [t.blk, f.blk]
  | e => goals e

def region (T : Types) (bs : Array Block) (p : Vid) : Nat → List Bid → List Bid
  | 0, R => R
  | n + 1, R =>
    let new := (R.flatMap fun b => match bs[b]? with | some b => nexts T p b | none => []).eraseDups.filter fun b => !R.contains b
    if new.isEmpty then R else region T bs p n (R ++ new)

def Term.leaves : Term → Bool | .ret _ => true | _ => false

def quietBlock (T : Types) (p : Vid) (R : List Bid) (j : Bid) (b : Block) : Bool :=
  (b.insts.toList.all fun i => i.res != some p) && (j == 0 || (b.params.map (·.1)).all (· != p)) && !(goals b.term).contains 0 &&
    decide (b.insts.toList.filterMap (·.res)).Nodup && (!R.contains j || (!Term.leaves b.term && (nexts T p b).all R.contains))

def sureIn (T : Types) (bs : Array Block) (k : Nat) : Bool :=
  match bs[0]? with
  | none => false
  | some b0 => match b0.params[k]? with
    | none => false
    | some p =>
      let R := region T bs p.1 bs.size [0]
      decide (b0.params.map (·.1)).Nodup && R.contains 0 && bs.toList.zipIdx.all fun q => quietBlock T p.1 R q.2 q.1

def sure (A : Module) (q : FnId) (k : Nat) : Bool :=
  match A.body? q with
  | none => false
  | some bs => sureIn A.tab.types bs k

structure Quiet (T : Types) (bs : Array Block) (k : Nat) (p : Vid) (R : List Bid) : Prop where
  first : ∃ b t, bs[0]? = some b ∧ b.params[k]? = some (p, t) ∧ (b.params.map (·.1)).Nodup
  start : 0 ∈ R
  block : ∀ (j : Bid) (b : Block), bs[j]? = some b → (∀ i ∈ b.insts.toList, i.res ≠ some p) ∧ (j = 0 ∨ p ∉ b.params.map (·.1)) ∧
    0 ∉ goals b.term ∧ (b.insts.toList.filterMap (·.res)).Nodup ∧ (j ∈ R → Term.leaves b.term = false ∧ ∀ t ∈ nexts T p b, t ∈ R)

theorem sure_quiet {A : Module} {q : FnId} {k : Nat} (h : sure A q k = true) : ∃ bs p R, A.body? q = some bs ∧ Quiet A.tab.types bs k p R := by
  unfold sure at h
  split at h
  · cases h
  · rename_i bs hb
    unfold sureIn at h
    split at h
    · cases h
    · rename_i b0 h0
      split at h
      · cases h
      · rename_i p hp
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        refine ⟨bs, p.1, _, hb, ⟨b0, p.2, h0, hp, h1⟩, h2, fun j b hj => ?_⟩
        have := List.all_eq_true.mp h3 (b, j) (List.mem_zipIdx_iff_getElem?.mpr (by rw [Array.getElem?_toList]; exact hj))
        simp only [quietBlock, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
          Bool.not_eq_true', List.contains_iff_mem, ← Bool.not_eq_true] at this
        obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := this
        refine ⟨g1, g2.imp id fun g m => g p.1 m rfl, g3, g4, fun hR => ?_⟩
        rcases g5 with g5 | g5
        · exact absurd hR g5
        · exact ⟨by simpa using g5.1, g5.2⟩

structure Denied (T : Types) (bs : Array Block) (p : Vid) (R : List Bid) (w : Val) (f : Frame) : Prop where
  arg : f.env[p]? = some w
  blk : f.blk ∈ R
  nots : ∀ (b : Block) (j : Nat) (i : Inst) (r : Vid), bs[f.blk]? = some b → j < f.pos → b.insts[j]? = some i → denies T p i = true → i.res = some r →
    ∃ v, f.env[r]? = some v ∧ v.isTrue = true

def Kept (A : Module) (as : List Val) (f : Frame) : Prop :=
  ∀ k bs p R, A.body? f.fn = some bs → Quiet A.tab.types bs k p R → ∃ w, as[k]? = some w ∧
    (w.isTrue = true ∨ Denied A.tab.types bs p R w f)

theorem res_apart {l : List Inst} (h : (l.filterMap (·.res)).Nodup) : ∀ {j k : Nat} {i i' : Inst} {r : Vid}, l[j]? = some i → l[k]? = some i' →
    i.res = some r → i'.res = some r → j = k := by
  induction l with
  | nil => intro j k i i' r h1; simp at h1
  | cons a l ih =>
    intro j k i i' r h1 h2 h3 h4
    have mem : ∀ {m : Nat} {x : Inst}, l[m]? = some x → x.res = some r → r ∈ l.filterMap (·.res) := fun hm hx =>
      List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hm, hx⟩
    have hn : (l.filterMap (·.res)).Nodup := by
      rw [List.filterMap_cons] at h; split at h
      · exact h
      · exact (List.nodup_cons.mp h).2
    have off : a.res = some r → r ∉ l.filterMap (·.res) := by
      intro e
      rw [List.filterMap_cons, e] at h
      exact (List.nodup_cons.mp h).1
    cases j <;> cases k
    · rfl
    · simp at h1 h2; subst h1; exact absurd (mem h2 h4) (off h3)
    · simp at h1 h2; subst h2; exact absurd (mem h1 h3) (off h4)
    · simp at h1 h2; rw [ih hn h1 h2 h3 h4]

theorem denied {F : Fixed} {B : Tables} {p : Vid} {i : Inst} (h : denies B.types p i = true) {e : Env} {w : Val} (hw : e[p]? = some w)
    (hf : w.isTrue = false) {m m' : Mem} {fill : Raw} {v : Option Val} (ha : act F B m fill i.op i.ty i.tys (i.args.map (opnd F B e)) = .val v m') :
    ∃ x, v = some x ∧ x.isTrue = true := by
  simp only [denies, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have zero : w.toInt = 0 := by
    cases w <;> simp_all [Val.isTrue, Val.toInt]
  have ev : opnd F B e (.val p) = w := by simp [opnd, Env.val, Std.TreeMap.getD_eq_getD_getElem?, hw]
  rw [h1, h2] at ha
  unfold act at ha
  dsimp only at ha
  split at ha
  · rename_i hp
    exfalso
    have hk : (i.tys.map fun u => match u with | some u => B.types.key u | none => Key.int true .w64).any Key.opaque = false := by
      simp only [List.any_map, List.any_eq_false, Function.comp_apply]
      intro t ht
      have := List.all_eq_true.mp h4 t ht
      cases t with
      | none => simp [Key.opaque]
      | some t => simpa using this
    have calm : ∀ ks : List Key, ks.any Key.opaque = false → B.types.param (.total .not) (i.ty.getD 0) ks = false := by
      intro ks h
      unfold Types.param
      rw [h, h3]
      simp [Op.lanewise, Key.opaque]
    exact absurd ((calm _ hk).symm.trans hp) (by decide)
  · simp only [List.map_cons, List.map_nil, List.getD_cons_zero, ev, Total.run, h3, Total.int, Key.it, zero, Key.val] at ha
    cases ha
    exact ⟨_, rfl, by decide⟩

theorem kept_enter {A : Module} {q : FnId} {as : List Val} {b : Block} {d : Dest} {rs : List Region} (hb : A.block? q 0 = some b)
    (hl : b.params.length ≤ as.length) (get : ∀ (e : Env) {i : Nat} {p : Vid × Ty} {v : Val}, (b.params.map (·.1)).Nodup →
      b.params[i]? = some p → as[i]? = some v → (bind b.params as e)[p.1]? = some v) :
    Kept A as ⟨q, 0, 0, bind b.params as ∅, rs, d⟩ := by
  intro k bs p R hbs Q
  obtain ⟨b', t, h1, h2, h3⟩ := Q.first
  simp only [Module.block?, show A.body? q = some bs from hbs, Option.bind_some, h1] at hb
  cases hb
  have hk : k < as.length := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp h2).1 hl
  exact ⟨as[k], List.getElem?_eq_getElem hk, .inr ⟨get ∅ h3 h2 (List.getElem?_eq_getElem hk), Q.start, fun _ j _ _ _ hj => absurd hj (Nat.not_lt_zero j)⟩⟩

theorem kept_put {A : Module} {as : List Val} {f : Frame} {bs : Array Block} {b : Block} {i : Inst} {n : Nat} (h : Kept A as f)
    (hbs : A.body? f.fn = some bs) (hb : bs[f.blk]? = some b) (hi : b.insts[n]? = some i) {e : Env} {pos : Nat}
    (he : i.res = none ∧ e = f.env ∨ ∃ r w, i.res = some r ∧ e = f.env.insert r w) (hp : pos ≤ n + 1) (hq : pos ≤ f.pos + 1)
    (hn : n ≤ f.pos) (new : pos = f.pos + 1 → ∀ k p R w, Quiet A.tab.types bs k p R → Denied A.tab.types bs p R w f → denies A.tab.types p i = true →
      ∀ r, i.res = some r → w.isTrue = true ∨ ∃ v, e[r]? = some v ∧ v.isTrue = true) (old : pos ≠ f.pos + 1 → ∀ p, denies A.tab.types p i = false) :
    Kept A as { f with env := e, pos := pos } := by
  intro k bs' p R hbs' Q
  have hbs' : A.body? f.fn = some bs' := hbs'
  rw [hbs] at hbs'; cases hbs'
  obtain ⟨w, h1, h2⟩ := h k bs p R hbs Q
  refine ⟨w, h1, ?_⟩
  by_cases hw : w.isTrue = true
  · exact .inl hw
  rcases h2 with h2 | H
  · exact .inl h2
  obtain ⟨g1, _, _, g4, _⟩ := Q.block _ _ hb
  have mem : i ∈ b.insts.toList := by rw [Array.mem_toList_iff]; exact Array.mem_of_getElem? hi
  have hi' : b.insts.toList[n]? = some i := by rw [Array.getElem?_toList]; exact hi
  have other : ∀ v x, e[v]? ≠ some x → f.env[v]? = some x → i.res = some v := by
    intro v x h3 h4
    rcases he with ⟨_, rfl⟩ | ⟨r, u, h5, rfl⟩
    · exact absurd h4 h3
    · rw [Env.get_insert] at h3
      by_cases hr : r = v
      · subst hr; exact h5
      · rw [ite_eq_right hr] at h3; exact absurd h4 h3
  refine .inr ⟨Classical.byContradiction fun h3 => g1 i mem (other p w h3 H.arg), H.blk, ?_⟩
  intro b' j i' r hb' hj hi2 hd hr
  have hb' : bs[f.blk]? = some b' := hb'
  rw [hb] at hb'; cases hb'
  have hj : j < pos := hj
  have hi2' : b.insts.toList[j]? = some i' := by rw [Array.getElem?_toList]; exact hi2
  by_cases hjn : j = n
  · subst hjn
    rw [hi] at hi2; cases hi2
    by_cases hpos : pos = f.pos + 1
    · rcases new hpos k p R w Q H hd r hr with h | h
      · exact absurd h hw
      · exact h
    · rw [old hpos p] at hd; cases hd
  · obtain ⟨v, h3, h4⟩ := H.nots b j i' r hb (by omega) hi2 hd hr
    refine ⟨v, Classical.byContradiction fun h5 => hjn ?_, h4⟩
    exact res_apart g4 hi2' hi' hr (other r v h5 h3)

theorem kept_jump {A : Module} {F : Fixed} {as : List Val} {f : Frame} {bs : Array Block} {b c : Block} (h : Kept A as f)
    (hbs : A.body? f.fn = some bs) (hb : bs[f.blk]? = some b) (hp : b.insts[f.pos]? = none) {t : Target}
    (ht : b.term.pick F A.tab f.env = some t) (hc : bs[t.blk]? = some c)
    (off : ∀ (e : Env) (vs : List Val) {r : Vid}, r ∉ c.params.map (·.1) → (bind c.params vs e)[r]? = e[r]?) : Kept A as (f.goto F A.tab t c) := by
  intro k bs' p R hbs' Q
  have hbs' : A.body? f.fn = some bs' := hbs'
  rw [hbs] at hbs'; cases hbs'
  obtain ⟨w, h1, h2⟩ := h k bs p R hbs Q
  refine ⟨w, h1, ?_⟩
  by_cases hw : w.isTrue = true
  · exact .inl hw
  rcases h2 with h2 | H
  · exact .inl h2
  obtain ⟨_, _, g3, _, g5⟩ := Q.block _ _ hb
  have goal : t.blk ∈ goals b.term := by
    cases hq : b.term with
    | br t' => rw [hq] at ht; cases ht; simp [goals]
    | cbr c a d =>
      rw [hq] at ht; simp only [Term.pick, Option.some.injEq] at ht
      split at ht <;> subst ht <;> simp [goals]
    | switch c cs d =>
      rw [hq] at ht; simp only [Term.pick, Option.some.injEq] at ht
      cases hf : cs.find? (·.1 == (opnd F A.tab f.env c).toInt) with
      | none => rw [hf] at ht; simp at ht; subst ht; simp [goals]
      | some q => rw [hf] at ht; simp at ht; subst ht; simp [goals]; exact .inl ⟨_, _, List.mem_of_find?_eq_some hf, rfl⟩
    | ret => rw [hq] at ht; cases ht
    | unreachable => rw [hq] at ht; cases ht
  have inR : t.blk ∈ R := by
    refine (g5 H.blk).2 _ ?_
    unfold nexts
    split
    · rename_i c' a d hq
      rw [hq] at ht
      simp only [Term.pick, Option.some.injEq] at ht
      split
      · rename_i e; subst e
        have : (opnd F A.tab f.env (.val c')).isTrue = false := by
          simpa [opnd, Env.val, Std.TreeMap.getD_eq_getD_getElem?, H.arg] using hw
        rw [this] at ht; simp at ht; simp [ht]
      · split
        · rename_i e
          rw [List.contains_iff_mem] at e
          obtain ⟨i, h3, h4⟩ := List.mem_filterMap.mp e
          split at h4
          · rename_i hd
            obtain ⟨j, h5⟩ := List.getElem?_of_mem h3
            rw [Array.getElem?_toList] at h5
            have lt : j < f.pos := by
              have := (Array.getElem?_eq_some_iff.mp h5).1
              have := Array.getElem?_eq_none_iff.mp hp
              omega
            obtain ⟨v, h6, h7⟩ := H.nots b j i c' hb lt h5 hd h4
            have : (opnd F A.tab f.env (.val c')).isTrue = true := by
              simpa [opnd, Env.val, Std.TreeMap.getD_eq_getD_getElem?, h6] using h7
            rw [this] at ht; simp at ht; simp [ht]
          · cases h4
        · split at ht <;> subst ht <;> simp
    · exact goal
  have ne : t.blk ≠ 0 := fun e => g3 (e ▸ goal)
  have np : p ∉ c.params.map (·.1) := (Q.block _ _ hc).2.1.resolve_left ne
  exact .inr ⟨(off _ _ np).trans H.arg, inR, fun _ j _ _ _ hj => absurd hj (Nat.not_lt_zero j)⟩

theorem kept_ret {A : Module} {as : List Val} {f : Frame} {bs : Array Block} {b : Block} {o : Option Opnd} (h : Kept A as f)
    (hbs : A.body? f.fn = some bs) (hb : bs[f.blk]? = some b) (ht : b.term = .ret o) {k : Nat} (hs : sure A f.fn k = true) :
    ∃ w, as[k]? = some w ∧ w.isTrue = true := by
  obtain ⟨bs', p, R, h1, Q⟩ := sure_quiet hs
  rw [hbs] at h1; cases h1
  obtain ⟨w, h1, h2 | H⟩ := h k bs p R hbs Q
  · exact ⟨w, h1, h2⟩
  · have := ((Q.block _ _ hb).2.2.2.2 H.blk).1
    rw [ht] at this; cases this

end Ir.Elide

import Leaf.AggSound
import Leaf.AggStore

set_option autoImplicit false

namespace Leaf.Agg

open A64Leaf (isScalarTy IrEndsInit IrRunsInit IrRunsInitN IrStepInit IrForeverInit AllLoadedBytesInit initLeafIrState)

structure Split (C : Cfg) (M M' : Ir.Module) (f : Ir.FnId) (bs bs' : List Ir.Block) : Prop where
  tab : M'.tab = M.tab
  kit : C.kit.ok M.tab.types = true
  base : 0 < C.base
  old : ∀ i, M.block? f i = bs[i]?
  new : ∀ (i : Nat) (b' : Ir.Block), bs'[i]? = some b' → ∃ b2, M'.block? f i = some b2 ∧ b2.insts = b'.insts ∧ b2.term = b'.term ∧
    (C.out = none ∨ i ≠ 0 → b2.params = b'.params)
  gives : ∀ O, C.out = some O → O.ok M.tab.types C.kit = true ∧ C.ret = shapeOf M.tab.types 6 O.ty
  blocks : splitBlocks M.tab.types C bs C.shapes = some bs'

theorem blocks_at {T : Ir.Types} {C : Cfg} : ∀ {bs : List Ir.Block} {ss : List (List Shape)} {bs' : List Ir.Block},
    splitBlocks T C bs ss = some bs' → ∀ (i : Nat) (b : Ir.Block), bs[i]? = some b →
      ∃ s b', ss[i]? = some s ∧ bs'[i]? = some b' ∧ splitBlock T C b s = some b'
  | [], _, _, _, i, b, hb => by cases hb
  | _ :: _, [], _, h, _, _, _ => by cases h
  | x :: bs, s :: ss, bs', h, i, b, hb => by
    simp only [splitBlocks] at h
    split at h
    · rename_i y ys h1 h2
      cases h
      cases i with
      | zero => cases hb; exact ⟨s, y, rfl, rfl, h1⟩
      | succ i => exact blocks_at h2 i b hb
    · cases h

theorem Split.at {C : Cfg} {M M' : Ir.Module} {f : Ir.FnId} {bs bs' : List Ir.Block} (S : Split C M M' f bs bs')
    {k : Nat} {b : Ir.Block} (hb : M.block? f k = some b) :
    ∃ s b' b2, C.shapes[k]? = some s ∧ splitBlock M.tab.types C b s = some b' ∧ M'.block? f k = some b2 ∧
      b2.insts = b'.insts ∧ b2.term = b'.term ∧ (C.out = none ∨ k ≠ 0 → b2.params = b'.params) := by
  rw [S.old] at hb
  obtain ⟨s, b', h1, h2, h3⟩ := blocks_at S.blocks k b hb
  obtain ⟨b2, h4, h5⟩ := S.new k b' h2
  exact ⟨s, b', b2, h1, h3, h4, h5⟩

def Keep (C : Cfg) (A : BitVec 64) (e : Ir.Env) : Prop := ∀ O, C.out = some O → e.val O.ptr = .addr A

def Place (T : Ir.Types) (C : Cfg) (A : BitVec 64) (m : Ir.Mem) : Prop :=
  ∀ O, C.out = some O → Room A (T.lay O.ty).size m

theorem Cfg.free_out {C : Cfg} {ws : List Ir.Vid} (h : C.free ws = true) {O : Out} (ho : C.out = some O) : O.ptr ∉ ws := by
  unfold Cfg.free at h
  rw [ho] at h
  simpa using h

theorem Keep.does {C : Cfg} {A : BitVec 64} {F : Ir.Fixed} {B : Ir.Tables} {is : List Ir.Inst} {e e1 : Ir.Env} {m m1 : Ir.Mem}
    (h : Keep C A e) (hd : Does F B is e m e1 m1) (hf : C.free (written is) = true) : Keep C A e1 :=
  fun O ho => (hd.kept _ (Cfg.free_out hf ho)).trans (h O ho)

theorem bind_none : ∀ (ps : List (Ir.Vid × Ir.Ty)) (vs : List Ir.Val) (e : Ir.Env) (x : Ir.Vid), x ∉ ps.map Prod.fst →
    (Ir.bind ps vs e).val x = e.val x := fun ps vs e x h => Leaf.Live.bind_other _ _ _ _ h

abbrev one (f : Ir.FnId) (k pos : Nat) (e : Ir.Env) (m : Ir.Mem) : Ir.State := ⟨[⟨f, k, pos, e, [], .none⟩], m⟩

inductive Sim (C : Cfg) (A : BitVec 64) (M M' : Ir.Module) (f : Ir.FnId) : Nat → Ir.State → Ir.State → Prop where
  | mk {k pos pos' : Nat} {b b' : Ir.Block} {D E : Dict} {is js ex : List Ir.Inst} {e e' : Ir.Env} {m : Ir.Mem} :
      M.block? f k = some b → M'.block? f k = some b' → b.insts.toList.drop pos = is →
      splitInsts M.tab.types C D is = some (js, E) → b'.insts.toList.drop pos' = js ++ ex →
      splitEnd C E b.term = some (ex, b'.term) → Rel M.tab.types D e e' → Fits m → Keep C A e' → Place M.tab.types C A m →
      Sim C A M M' f is.length (one f k pos e m) (one f k pos' e' m)

theorem drop_head {α : Type} {l : List α} {n : Nat} {x : α} {xs : List α} (h : l.drop n = x :: xs) :
    l[n]? = some x ∧ l.drop (n + 1) = xs := by
  constructor
  · have := congrArg (fun l => l[0]?) h
    simpa using this
  · have := congrArg (List.drop 1) h
    simpa [List.drop_drop] using this

theorem drop_nil {α : Type} {l : List α} {n : Nat} (h : l.drop n = []) : l[n]? = none := by
  have := congrArg (fun l => l[0]?) h
  simpa using this

theorem step_at {F : Ir.Fixed} {M : Ir.Module} {f k pos : Nat} {b : Ir.Block} {i : Ir.Inst} {c : Ir.Choice} {e : Ir.Env}
    {m : Ir.Mem} (hb : M.block? f k = some b) (hi : b.insts[pos]? = some i) (hop : i.op ≠ .slot) :
    Ir.step F M c (one f k pos e m) = Ir.stepAct M c ⟨f, k, pos, e, [], .none⟩ [] m i
      (Ir.act F M.tab m c.fill i.op i.ty i.tys (i.args.map (Ir.opnd F M.tab e))) := by
  unfold Ir.step
  dsimp only
  rw [hb]
  dsimp only
  rw [hi]
  dsimp only
  unfold Ir.stepInst
  rw [ite_eq_right hop]

theorem step_end {F : Ir.Fixed} {M : Ir.Module} {f k pos : Nat} {b : Ir.Block} {c : Ir.Choice} {e : Ir.Env} {m : Ir.Mem}
    (hb : M.block? f k = some b) (hi : b.insts[pos]? = none) :
    Ir.step F M c (one f k pos e m) = Ir.stepTerm F M ⟨f, k, pos, e, [], .none⟩ [] m b.term := by
  unfold Ir.step
  dsimp only
  rw [hb]
  dsimp only
  rw [hi]

theorem loaded_at {M : Ir.Module} {f k pos : Nat} {b : Ir.Block} {i : Ir.Inst} {e : Ir.Env} {m : Ir.Mem}
    (hb : M.block? f k = some b) (hi : b.insts[pos]? = some i) :
    AllLoadedBytesInit M (one f k pos e m) ↔ LoadOk M.tab i e m := by
  unfold AllLoadedBytesInit
  dsimp only
  rw [hb]
  dsimp only
  rw [hi]
  dsimp only
  unfold LoadOk
  by_cases hop : i.op = .load
  · rw [ite_eq_left (by rw [hop]; rfl)]
    exact ⟨fun h => ⟨fun _ => h, fun h1 => (by rw [hop] at h1; cases h1)⟩, fun h => h.1 hop⟩
  · rw [ite_eq_right (by simpa using hop)]
    by_cases ht : (i.op == .threadBlock && M.tab.selfThread) = true
    · rw [ite_eq_left ht]
      have hb := Bool.and_eq_true_iff.mp ht
      exact ⟨fun h => ⟨fun h1 => absurd h1 hop, fun _ _ => h⟩, fun h => h.2 (by simpa using hb.1) hb.2⟩
    · rw [ite_eq_right ht]
      exact ⟨fun _ => ⟨fun h => absurd h hop, fun h1 h2 => absurd (by rw [h1, h2]; rfl) ht⟩, fun _ => trivial⟩

theorem loaded_end {M : Ir.Module} {f k pos : Nat} {b : Ir.Block} {e : Ir.Env} {m : Ir.Mem}
    (hb : M.block? f k = some b) (hi : b.insts[pos]? = none) : AllLoadedBytesInit M (one f k pos e m) := by
  unfold AllLoadedBytesInit
  dsimp only
  rw [hb]
  dsimp only
  rw [hi]
  trivial

theorem does_runs {W : Ir.World} {M : Ir.Module} {f k : Nat} {b : Ir.Block} (hb : M.block? f k = some b)
    {is : List Ir.Inst} {e e1 : Ir.Env} {m m1 : Ir.Mem} (h : Does W.toFixed M.tab is e m e1 m1) :
    ∀ {pos : Nat} {rest : List Ir.Inst}, b.insts.toList.drop pos = is ++ rest →
      IrRunsInitN W M is.length (one f k pos e m) (one f k (pos + is.length) e1 m1) ∧
        b.insts.toList.drop (pos + is.length) = rest := by
  induction h with
  | nil => intro pos rest hd; exact ⟨.zero _, hd⟩
  | @cons i is e e1 m m1 m2 v fill hop ha hl _ ih =>
    intro pos rest hd
    obtain ⟨h1, h2⟩ := drop_head hd
    obtain ⟨h3, h4⟩ := ih h2
    have h1 : b.insts[pos]? = some i := by rw [← Array.getElem?_toList]; exact h1
    refine ⟨?_, ?_⟩
    · rw [List.length_cons, Nat.add_comm is.length 1, ← Nat.add_assoc, Nat.add_comm 1 is.length]
      refine .succ ⟨(loaded_at hb h1).mpr hl, ⟨false, [], fill⟩, ?_⟩ h3
      rw [step_at hb h1 hop]
      dsimp only
      rw [ha]
      rfl
    · rw [List.length_cons, Nat.add_comm is.length 1, ← Nat.add_assoc]
      exact h4

section Main

variable {W : Ir.World} {C : Cfg} {M M' : Ir.Module} {f : Ir.FnId} {bs bs' : List Ir.Block} {A : BitVec 64}

theorem jump_sim (S : Split C M M' f bs bs') {D : Dict} {e e' : Ir.Env} (R : Rel M.tab.types D e e') {m : Ir.Mem}
    (hf : Fits m) (hA : Keep C A e') (hP : Place M.tab.types C A m) {k pos pos' : Nat} {t t' : Ir.Target} (ht : splitTarget C D t = some t') {F : Ir.Fixed} :
    (∃ w, Ir.jump F M ⟨f, k, pos, e, [], .none⟩ [] m t = .fin (.wrong w)) ∨
      ∃ n s s', Ir.jump F M ⟨f, k, pos, e, [], .none⟩ [] m t = .next s ∧
        Ir.jump F M' ⟨f, k, pos', e', [], .none⟩ [] m t' = .next s' ∧ Sim C A M M' f n s s' := by
  unfold splitTarget at ht
  split at ht
  · cases ht
  · rename_i ss hss
    split at ht
    · cases ht
    · rename_i hz
      simp only [Option.map_eq_some_iff] at ht
      obtain ⟨as, has, rfl⟩ := ht
      unfold Ir.jump
      dsimp only
      cases hb : M.block? f t.blk with
      | none => exact .inl ⟨_, rfl⟩
      | some b =>
        obtain ⟨s, b', b2, h1, h3, h2, g1, g2, g3⟩ := S.at hb
        cases h1.symm.trans hss
        rw [h2]
        obtain ⟨p1, p2, p3, p0, is, E, ex, p4, p5, p6, p7⟩ := block_parts h3
        obtain ⟨h4, h5⟩ := args_pieces (F := F) (B := M.tab) R has
        have hpar : b2.params = b'.params := g3 (by
          cases ho : C.out with
          | none => exact .inl rfl
          | some O => exact .inr fun h0 => hz ⟨by rw [ho]; rfl, h0⟩)
        refine .inr ⟨_, _, _, rfl, rfl, .mk (D := (splitParams C b.params ss).1) hb h2 rfl p4 (by rw [g1]; exact p7)
          (by rw [g2]; exact p5) ?_ hf ?_ hP⟩
        · rw [S.tab, hpar]
          exact params_go h3 e e' h4 (by rw [List.length_map, h5, p1])
        · intro O ho
          rw [hpar, p6, bind_none _ _ _ _ (Cfg.free_out p0 ho)]
          exact hA O ho

theorem cases_find {D : Dict} (z : Int) : ∀ {cs cs' : List (Int × Ir.Target)} {d d' : Ir.Target}, splitCases C D cs = some cs' →
    splitTarget C D d = some d' →
    splitTarget C D (((cs.find? (·.1 == z)).map (·.2)).getD d) = some (((cs'.find? (·.1 == z)).map (·.2)).getD d')
  | [], _, d, d', h, hd => by cases h; exact hd
  | (y, t) :: cs, cs', d, d', h, hd => by
    simp only [splitCases] at h
    split at h
    · rename_i t' xs h1 h2
      cases h
      rw [List.find?_cons, List.find?_cons]
      dsimp only
      cases hy : y == z with
      | true => exact h1
      | false => exact cases_find z h2 hd
    · cases h

def EndRel (T : Ir.Types) (C : Cfg) (A : BitVec 64) : Ir.End → Ir.End → Prop
  | .ret none m, e => e = .ret none m ∧ C.ret = none ∧ C.out = none
  | .ret (some v) m, e =>
    match C.out with
    | none => ∃ s vs x, C.ret = some s ∧ pieces s v = some vs ∧ vs[C.word]? = some x ∧ e = .ret (some x) m
    | some O => ∃ m', e = .ret (if O.back then some (.addr A) else none) m' ∧ m'.live = m.live ∧ m'.thread = m.thread ∧
        Outside A (T.lay O.ty).size m m' ∧
        ∀ (j : Nat) (b : UInt8), (T.store O.ty v)[j]? = some (some b) → m'.byte (A + BitVec.ofNat 64 j) = some b
  | .trap k st m, e => e = .trap k st m
  | .wrong _, _ => False

theorem end_cases {C : Cfg} {D : Dict} {t t' : Ir.Term} {ex : List Ir.Inst} (h : splitEnd C D t = some (ex, t')) :
    (ex = [] ∧ splitTerm C D t = some t' ∧ (C.out = none ∨ ∀ o, t ≠ .ret o)) ∨
      ∃ O o tr s, C.out = some O ∧ t = .ret (some o) ∧ treeOf D o = some tr ∧ C.ret = some s ∧ tr.fits s = true ∧
        storesOf C.kit O tr.flat C.top O.order = some ex ∧ tr.avoids (written ex) = true ∧ C.free (written ex) = true ∧
        t' = .ret (if O.back then some (.val O.ptr) else none) := by
  have plain : (splitTerm C D t).map (fun t' => (([] : List Ir.Inst), t')) = some (ex, t') → ex = [] ∧ splitTerm C D t = some t' := by
    intro h
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨x, h1, h2⟩ := h
    cases h2
    exact ⟨rfl, h1⟩
  unfold splitEnd at h
  split at h
  · rename_i O o ho
    split at h
    · rename_i tr s h1 h2
      split at h
      · rename_i h3
        split at h
        · rename_i js h4
          split at h
          · rename_i h5
            cases h
            exact .inr ⟨O, o, tr, s, ho, rfl, h1, h2, h3, h4, h5.1, h5.2, rfl⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h
  · rename_i h1 h2
    obtain ⟨h3, h4⟩ := plain h
    refine .inl ⟨h3, h4, ?_⟩
    cases ho : C.out with
    | none => exact .inl rfl
    | some O =>
      refine .inr fun o he => ?_
      cases o with
      | none => exact h2 O ho he
      | some o => exact h1 O o ho he

theorem term_sim (S : Split C M M' f bs bs') {D : Dict} {e e' : Ir.Env} (R : Rel M.tab.types D e e') {m : Ir.Mem}
    (hf : Fits m) (hA : Keep C A e') (hP : Place M.tab.types C A m) {k pos pos' : Nat} {t t' : Ir.Term}
    (ht : splitTerm C D t = some t') (ho : C.out = none ∨ ∀ o, t ≠ .ret o) {F : Ir.Fixed} :
    (∃ w, Ir.stepTerm F M ⟨f, k, pos, e, [], .none⟩ [] m t = .fin (.wrong w)) ∨
      (∃ n s s', Ir.stepTerm F M ⟨f, k, pos, e, [], .none⟩ [] m t = .next s ∧
        Ir.stepTerm F M' ⟨f, k, pos', e', [], .none⟩ [] m t' = .next s' ∧ Sim C A M M' f n s s') ∨
      ∃ x x', Ir.stepTerm F M ⟨f, k, pos, e, [], .none⟩ [] m t = .fin x ∧
        Ir.stepTerm F M' ⟨f, k, pos', e', [], .none⟩ [] m t' = .fin x' ∧ EndRel M.tab.types C A x x' := by
  have put : ∀ {g g' : Ir.Target}, splitTarget C D g = some g' →
      (∃ w, Ir.jump F M ⟨f, k, pos, e, [], .none⟩ [] m g = .fin (.wrong w)) ∨
        (∃ n s s', Ir.jump F M ⟨f, k, pos, e, [], .none⟩ [] m g = .next s ∧
          Ir.jump F M' ⟨f, k, pos', e', [], .none⟩ [] m g' = .next s' ∧ Sim C A M M' f n s s') ∨
        ∃ x x', Ir.jump F M ⟨f, k, pos, e, [], .none⟩ [] m g = .fin x ∧
          Ir.jump F M' ⟨f, k, pos', e', [], .none⟩ [] m g' = .fin x' ∧ EndRel M.tab.types C A x x' := by
    intro g g' hg
    rcases jump_sim S R hf hA hP (k := k) (pos := pos) (pos' := pos') hg (F := F) with h | h
    · exact .inl h
    · exact .inr (.inl h)
  cases t with
  | br t =>
    simp only [splitTerm, Option.map_eq_some_iff] at ht
    obtain ⟨g, hg, rfl⟩ := ht
    exact put hg
  | cbr c t1 t2 =>
    simp only [splitTerm] at ht
    split at ht
    · rename_i c' g1 g2 hc h1 h2
      cases ht
      unfold Ir.stepTerm
      dsimp only
      rw [S.tab, ev_opnd (ev_one R hc F) F]
      split
      · exact put h1
      · exact put h2
    · cases ht
  | switch c cs d =>
    simp only [splitTerm] at ht
    split at ht
    · rename_i c' g1 g2 hc h1 h2
      cases ht
      unfold Ir.stepTerm
      dsimp only
      rw [S.tab, ev_opnd (ev_one R hc F) F]
      exact put (cases_find _ h1 h2)
    · cases ht
  | ret o =>
    cases o with
    | none =>
      simp only [splitTerm] at ht
      split at ht
      · rename_i hr
        cases ht
        exact .inr (.inr ⟨_, _, rfl, rfl, rfl, Option.isNone_iff_eq_none.mp hr, ho.resolve_right fun h => h _ rfl⟩)
      · cases ht
    | some o =>
      simp only [splitTerm] at ht
      split at ht
      · rename_i g s hg hs
        split at ht
        · rename_i hfit
          simp only [Option.map_eq_some_iff] at ht
          obtain ⟨x, hx, rfl⟩ := ht
          obtain ⟨vs, h1, h2⟩ := pieces_of (holds_tree R hg F) hfit
          have h3 := congrArg (fun l => l[C.word]?) (ev_opnds F h2)
          simp only [List.getElem?_map, hx, Option.map_some] at h3
          have hn : C.out = none := ho.resolve_right fun h => h _ rfl
          refine .inr (.inr ⟨_, _, rfl, rfl, ?_⟩)
          unfold EndRel
          dsimp only [Option.map_some]
          rw [hn]
          refine ⟨s, vs, _, hs, h1, h3.symm, ?_⟩
          rw [S.tab]
        · cases ht
      · cases ht
  | unreachable =>
    exact .inl ⟨_, rfl⟩

theorem fits_live {m m1 : Ir.Mem} (h : Fits m) (hl : m1.live = m.live) : Fits m1 := by
  unfold Fits
  rw [hl]
  exact h

theorem Place.same {T : Ir.Types} {C : Cfg} {A : BitVec 64} {m m1 : Ir.Mem} (h : Place T C A m) (hl : m1.live = m.live) :
    Place T C A m1 := fun O ho => (h O ho).same hl

theorem out_stores {F : Ir.Fixed} {B : Ir.Tables} {C : Cfg} {A : BitVec 64} {D : Dict} {e e' : Ir.Env} {m : Ir.Mem}
    (hK : C.kit.ok B.types = true) (R : Rel B.types D e e') (hA : Keep C A e') (hP : Place B.types C A m) {O : Out}
    (hO : C.out = some O) (hok : O.ok B.types C.kit = true) {o : Ir.Opnd} {tr : Tree} {s : Shape} {ex : List Ir.Inst}
    (h1 : treeOf D o = some tr) (h2 : shapeOf B.types 6 O.ty = some s) (h3 : tr.fits s = true)
    (h4 : storesOf C.kit O tr.flat C.top O.order = some ex) (h5 : tr.avoids (written ex) = true)
    (h6 : C.free (written ex) = true) :
    ∃ e1 m1, Does F B ex e' m e1 m1 ∧ m1.live = m.live ∧ m1.thread = m.thread ∧ Outside A (B.types.lay O.ty).size m m1 ∧
      e1.val O.ptr = .addr A ∧ ∀ (j : Nat) (b : UInt8), (B.types.store O.ty (Ir.opnd F B e o))[j]? = some (some b) →
        m1.byte (A + BitVec.ofNat 64 j) = some b := by
  unfold Out.ok at hok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := hok
  obtain ⟨vs, p1, p2⟩ := pieces_of (holds_tree R h1 F) h3
  obtain ⟨q1, q2⟩ := leaf_cells hK 6 (m := B.types.depth) (Nat.le_succ_of_le k5) k1 h2 p1
  obtain ⟨e1, m1, d1, d2, d3, d4, d5, d6⟩ := stores_do (F := F) hK (A := A) k6
    (fun i l hl => List.all_eq_true.mp k2 l (List.mem_of_getElem? hl)) k3 (vs := vs) O.order (fun _ => False) h4 (hP O hO)
    (hA O hO) (Cfg.free_out h6 hO)
    (fun i x hx y hy => by
      have := List.all_eq_true.mp h5 x (List.mem_of_getElem? hx)
      rw [hy] at this
      simpa using this)
    (fun i x hx => by
      have := congrArg (fun l => l[i]?) p2
      simp only [List.getElem?_map, hx, Option.map_some] at this
      cases hv : vs[i]? with
      | none => rw [hv] at this; cases this
      | some v => rw [hv] at this; exact ⟨v, rfl, Option.some.inj this⟩)
    (fun i h => h.elim)
  refine ⟨e1, m1, d1, d2, d3, d4, d5, fun j b hj => ?_⟩
  obtain ⟨i, t, q, v, k, e2, e3, e4, e5⟩ := q2 j b hj
  rw [List.getElem?_map] at e2
  cases hl : O.leaves[i]? with
  | none => rw [hl] at e2; cases e2
  | some l =>
    rw [hl] at e2
    cases e2
    have hi := (List.getElem?_eq_some_iff.mp hl).1
    have hm := List.all_eq_true.mp k4 i (List.mem_range.mpr hi)
    rw [Nat.zero_add] at e4
    rw [e4]
    exact d6 i (.inr (by simpa using hm)) l v hl e3 k b e5

theorem sim_step (S : Split C M M' f bs bs') {n : Nat} {s s' t : Ir.State} (H : Sim C A M M' f n s s')
    (h : IrStepInit W M s t) : ∃ k t' n', IrRunsInitN W M' k s' t' ∧ Sim C A M M' f n' t t' ∧ (k = 0 → n' < n) := by
  obtain ⟨hl, c, hst⟩ := h
  cases H with
  | @mk k pos pos' b b' D E is js ex e e' m hb hb' hd hs hj ht R hf hA hP =>
    cases is with
    | nil =>
      cases hs
      have h1 : b.insts[pos]? = none := by rw [← Array.getElem?_toList]; exact drop_nil hd
      rw [step_end hb h1] at hst
      rcases end_cases ht with ⟨rfl, ht, ho⟩ | ⟨O, o, tr, s, _, h, _⟩
      · have h2 : b'.insts[pos']? = none := by rw [← Array.getElem?_toList]; exact drop_nil hj
        rcases term_sim S R hf hA hP (k := k) (pos := pos) (pos' := pos') ht ho (F := W.toFixed) with
          ⟨w, h⟩ | ⟨n, x, x', h, h', H⟩ | ⟨x, x', h, _⟩
        · rw [h] at hst; cases hst
        · rw [h] at hst; cases hst
          refine ⟨1, x', n, .succ ⟨loaded_end hb' h2, c, ?_⟩ (.zero _), H, fun h => by cases h⟩
          rw [step_end hb' h2]
          exact h'
        · rw [h] at hst; cases hst
      · rw [h] at hst; cases hst
    | cons i is =>
      obtain ⟨j1, ot, j2, h1, h2, h0, h3, rfl⟩ := insts_cons hs
      obtain ⟨h4, h5⟩ := drop_head hd
      have h4 : b.insts[pos]? = some i := by rw [← Array.getElem?_toList]; exact h4
      have hlo := (loaded_at hb h4).mp hl
      have hop : i.op ≠ .slot := by
        rcases inst_cases (F := W.toFixed) (m := m) h1 R with ⟨_, _, _, _, h, _⟩ | ⟨h, _⟩ <;> exact h
      rw [step_at hb h4 hop] at hst
      obtain ⟨v, m1, ha, rfl⟩ : ∃ v m1, Ir.act W.toFixed M.tab m c.fill i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed M.tab e)) =
          .val v m1 ∧ t = one f k (pos + 1) (e.set i.res v) m1 := by
        rcases inst_cases (F := W.toFixed) (m := m) h1 R with ⟨_, _, _, _, _, _, _, hc⟩ | ⟨_, h⟩
        · cases ha : Ir.act W.toFixed M.tab m c.fill i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed M.tab e)) with
          | val v m1 => rw [ha] at hst; cases hst; exact ⟨v, m1, rfl, rfl⟩
          | trap k => rw [ha] at hst; cases hst
          | wrong w => rw [ha] at hst; cases hst
          | call g as st => exact absurd ha ((act_calm hc).1 g as st)
          | ask o as => exact absurd ha ((act_calm hc).2 o as)
        · rcases h c.fill with ⟨v, ha⟩ | ⟨w, ha⟩
          · rw [ha] at hst; cases hst; exact ⟨v, m, ha, rfl⟩
          · rw [ha] at hst; cases hst
      obtain ⟨e1, hd1, hlive, hres⟩ := inst_val S.kit S.base hf R h1 h2 ha hlo
      rw [← S.tab] at hd1
      rw [List.append_assoc] at hj
      obtain ⟨hrun, hrest⟩ := does_runs hb' hd1 hj
      rw [S.tab] at hd1
      exact ⟨j1.length, _, is.length, hrun, .mk hb hb' h5 h3 hrest ht (rel_after R h2 hd1 hres) (fits_live hf hlive)
        (hA.does hd1 h0) (hP.same hlive),
        fun _ => Nat.lt_succ_self _⟩

theorem sim_end (S : Split C M M' f bs bs') {n : Nat} {s s' : Ir.State} {c : Ir.Choice} {x : Ir.End}
    (H : Sim C A M M' f n s s') (hl : AllLoadedBytesInit M s) (hst : Ir.step W.toFixed M c s = .fin x)
    (hw : ∀ w, x ≠ .wrong w) : ∃ k u x', IrRunsInitN W M' k s' u ∧ AllLoadedBytesInit M' u ∧
      Ir.step W.toFixed M' c u = .fin x' ∧ EndRel M.tab.types C A x x' := by
  cases H with
  | @mk k pos pos' b b' D E is js ex e e' m hb hb' hd hs hj ht R hf hA hP =>
    cases is with
    | nil =>
      cases hs
      have h1 : b.insts[pos]? = none := by rw [← Array.getElem?_toList]; exact drop_nil hd
      rw [step_end hb h1] at hst
      rcases end_cases ht with ⟨rfl, ht, ho⟩ | ⟨O, o, tr, s, hO, h, g1, g2, g3, g4, g5, g6, g7⟩
      · have h2 : b'.insts[pos']? = none := by rw [← Array.getElem?_toList]; exact drop_nil hj
        rcases term_sim S R hf hA hP (k := k) (pos := pos) (pos' := pos') ht ho (F := W.toFixed) with
          ⟨w, h⟩ | ⟨n, x, x', h, _, _⟩ | ⟨x, x', h, h', H⟩
        · rw [h] at hst; cases hst; exact absurd rfl (hw w)
        · rw [h] at hst; cases hst
        · rw [h] at hst; cases hst
          exact ⟨0, _, x', .zero _, loaded_end hb' h2, by rw [step_end hb' h2]; exact h', H⟩
      · obtain ⟨k1, k2⟩ := S.gives O hO
        obtain ⟨e1, m1, d1, d2, d3, d4, d5, d6⟩ := out_stores (F := W.toFixed) S.kit R hA hP hO k1 g1 (k2.symm.trans g2) g3 g4 g5 g6
        rw [← S.tab] at d1
        obtain ⟨hrun, hrest⟩ := does_runs hb' (rest := []) d1 (by rw [List.append_nil]; exact hj)
        have h2 : b'.insts[pos' + ex.length]? = none := by rw [← Array.getElem?_toList]; exact drop_nil hrest
        rw [h] at hst
        cases hst
        refine ⟨_, _, .ret (if O.back then some (.addr A) else none) m1, hrun, loaded_end hb' h2, ?_, ?_⟩
        · rw [step_end hb' h2, g7]
          change Ir.Out.fin (.ret _ (m1.close [])) = _
          rw [A64Leaf.mem_close_nil]
          cases O.back
          · rfl
          · change Ir.Out.fin (.ret (some (e1.val O.ptr)) m1) = _
            rw [d5]; rfl
        · change EndRel M.tab.types C A (.ret (some _) (m.close [])) _
          rw [A64Leaf.mem_close_nil]
          unfold EndRel
          dsimp only
          rw [hO]
          exact ⟨m1, rfl, d2, d3, d4, d6⟩
    | cons i is =>
      obtain ⟨j1, ot, j2, h1, h2, h0, h3, rfl⟩ := insts_cons hs
      obtain ⟨h4, h5⟩ := drop_head hd
      have h4 : b.insts[pos]? = some i := by rw [← Array.getElem?_toList]; exact h4
      have hlo := (loaded_at hb h4).mp hl
      rcases inst_cases (F := W.toFixed) (m := m) h1 R with ⟨i', h6, hsite, hop', hop, hlo', hsame, hc⟩ | ⟨hop, h⟩
      · subst h6
        obtain ⟨h7, _⟩ := drop_head hj
        have h7 : b'.insts[pos']? = some i' := by rw [← Array.getElem?_toList]; exact h7
        rw [step_at hb h4 hop] at hst
        refine ⟨0, _, x, .zero _, (loaded_at hb' h7).mpr (by rw [S.tab]; exact hlo' hlo), ?_, ?_⟩
        · rw [step_at hb' h7 hop', S.tab, hsame]
          cases ha : Ir.act W.toFixed M.tab m c.fill i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed M.tab e)) with
          | val v m1 => rw [ha] at hst; cases hst
          | trap k => rw [ha] at hst; cases hst; change Ir.Out.fin (.trap k i'.site m) = _; rw [hsite]
          | wrong w => rw [ha] at hst; cases hst; exact absurd rfl (hw w)
          | call g as st => exact absurd ha ((act_calm hc).1 g as st)
          | ask o as => exact absurd ha ((act_calm hc).2 o as)
        · cases ha : Ir.act W.toFixed M.tab m c.fill i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed M.tab e)) with
          | val v m1 => rw [ha] at hst; cases hst
          | trap k => rw [ha] at hst; cases hst; rfl
          | wrong w => rw [ha] at hst; cases hst; exact absurd rfl (hw w)
          | call g as st => exact absurd ha ((act_calm hc).1 g as st)
          | ask o as => exact absurd ha ((act_calm hc).2 o as)
      · rw [step_at hb h4 hop] at hst
        rcases h c.fill with ⟨v, ha⟩ | ⟨w, ha⟩
        · rw [ha] at hst; cases hst
        · rw [ha] at hst; cases hst; exact absurd rfl (hw w)

theorem runs_of_n {M : Ir.Module} {k : Nat} {a b : Ir.State} (h : IrRunsInitN W M k a b) : ∀ {u : Ir.State},
    IrRunsInit W M b u → IrRunsInit W M a u := by
  induction h with
  | zero => exact fun h => h
  | succ h1 _ ih => exact fun h => .more h1 (ih h)

theorem sim_ends (S : Split C M M' f bs bs') {n : Nat} {s s' : Ir.State} {x : Ir.End} (H : Sim C A M M' f n s s')
    (h : IrEndsInit W M s x) (hw : ∀ w, x ≠ .wrong w) : ∃ x', IrEndsInit W M' s' x' ∧ EndRel M.tab.types C A x x' := by
  obtain ⟨t, c, hr, hl, hst⟩ := h
  induction hr generalizing n s' with
  | here s =>
    obtain ⟨k, u, x', h0, h1, h2, h3⟩ := sim_end S H hl hst hw
    exact ⟨x', ⟨u, c, runs_of_n h0 (.here _), h1, h2⟩, h3⟩
  | more hs _ ih =>
    obtain ⟨k, t', n', h1, h2, _⟩ := sim_step S H hs
    obtain ⟨x', ⟨u, c', h3, h4, h5⟩, h6⟩ := ih h2 hl hst
    exact ⟨x', ⟨u, c', runs_of_n h1 h3, h4, h5⟩, h6⟩

theorem sim_goes (S : Split C M M' f bs bs') : ∀ (n : Nat) {s s' : Ir.State}, Sim C A M M' f n s s' → IrForeverInit W M s →
    ∃ k u, 0 < k ∧ IrRunsInitN W M' k s' u ∧ ∃ n' t, Sim C A M M' f n' t u ∧ IrForeverInit W M t := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s s' H h
    obtain ⟨t, h1, h2⟩ := A64Leaf.irForeverInit_tail h
    obtain ⟨k, t', n', h3, h4, h5⟩ := sim_step S H h1
    cases k with
    | zero =>
      cases h3
      exact ih n' (h5 rfl) h4 h2
    | succ k => exact ⟨k + 1, t', Nat.succ_pos _, h3, n', t, h4, h2⟩

theorem forever_n {M : Ir.Module} {P : Ir.State → Prop}
    (h : ∀ a, P a → ∃ k b, 0 < k ∧ IrRunsInitN W M k a b ∧ P b) {a : Ir.State} (ha : P a) : IrForeverInit W M a := by
  let Q : Ir.State → Prop := fun a => ∃ k b, IrRunsInitN W M k a b ∧ P b
  have start : ∀ a, P a → Q a := fun a hp => ⟨0, a, .zero _, hp⟩
  have next : ∀ a, Q a → ∃ b, IrStepInit W M a b ∧ Q b := by
    intro a hq
    have : ∃ k b, 0 < k ∧ IrRunsInitN W M k a b ∧ P b := by
      obtain ⟨k, b, hs, hp⟩ := hq
      cases hs with
      | zero => exact h a hp
      | succ h1 h2 => exact ⟨_, b, Nat.succ_pos _, .succ h1 h2, hp⟩
    obtain ⟨k, b, hk, hs, hp⟩ := this
    cases hs with
    | zero => omega
    | succ h1 h2 => exact ⟨_, h1, _, b, h2, hp⟩
  let step : {a // Q a} → {a // Q a} := fun x =>
    ⟨Classical.choose (next x.1 x.2), (Classical.choose_spec (next x.1 x.2)).2⟩
  let g : Nat → {a // Q a} := fun n => Nat.rec ⟨a, start a ha⟩ (fun _ x => step x) n
  exact ⟨fun n => (g n).1, rfl, fun i => (Classical.choose_spec (next (g i).1 (g i).2)).1⟩

theorem sim_forever (S : Split C M M' f bs bs') {n : Nat} {s s' : Ir.State} (H : Sim C A M M' f n s s')
    (h : IrForeverInit W M s) : IrForeverInit W M' s' :=
  forever_n (P := fun s' => ∃ n s, Sim C A M M' f n s s' ∧ IrForeverInit W M s)
    (fun _ ⟨n, _, H, h⟩ => sim_goes S n H h) ⟨n, s, H, h⟩

theorem init_one {M : Ir.Module} {f : Ir.FnId} {b : Ir.Block} (hb : M.block? f 0 = some b) (args : List Ir.Val) (m : Ir.Mem) :
    initLeafIrState M f args m = one f 0 0 (Ir.bind b.params args ∅) m := by
  unfold initLeafIrState
  rw [hb]

theorem sim_init (S : Split C M M' f bs bs') {b b2 : Ir.Block} {ss : List Shape} {args ws ws' : List Ir.Val} {m : Ir.Mem}
    (hb : M.block? f 0 = some b) (hss : C.shapes[0]? = some ss) (hl : args.length = b.params.length)
    (hp : piecesAll ss args = some ws) (hf : Fits m) (hP : Place M.tab.types C A m) (hb2 : M'.block? f 0 = some b2)
    (hw : ∀ b', splitBlock M.tab.types C b ss = some b' →
      b'.params.map (fun p => (Ir.bind b2.params ws' ∅).val p.1) = ws)
    (hA : Keep C A (Ir.bind b2.params ws' ∅)) :
    ∃ n, Sim C A M M' f n (initLeafIrState M f args m) (initLeafIrState M' f ws' m) := by
  obtain ⟨s, b', b3, h1, h3, h2, g1, g2, _⟩ := S.at hb
  cases h1.symm.trans hss
  obtain rfl : b3 = b2 := Option.some.inj (h2.symm.trans hb2)
  rw [init_one hb, init_one h2]
  obtain ⟨p1, _, p3, _, is, E, ex, p4, p5, p6, p7⟩ := block_parts h3
  refine ⟨_, .mk (D := (splitParams C b.params ss).1) hb h2 rfl p4 (by rw [g1]; exact p7) (by rw [g2]; exact p5) ?_ hf hA hP⟩
  refine params_rel C p1 (ws := ws) ?_ ?_
  · rw [bind_vals ∅ p3 hl]; exact hp
  · rw [← p6]; exact hw b' h3

end Main

structure Made (C : Cfg) (M M' : Ir.Module) (f : Ir.FnId) (w : Nat) (h : Ir.Head) (bs bs' : List Ir.Block) : Prop where
  split : Split C M M' f bs bs'
  word : C.word = w
  head : M.head? f = some h
  head' : M'.head? f = some (headOf C h bs')
  shapes : shapesOf M.tab.types bs = some C.shapes
  ret : retShape M.tab.types h = some C.ret
  kit : kitOf M.tab.types = some C.kit
  out : C.out = none

theorem fn_new {M : Ir.Module} {f : Ir.FnId} {g : Ir.Fn} (hg : M.fn? f = some g) (g' : Ir.Fn) (bs : Array Ir.Block) :
    (Leaf.Live.withBody M f g' bs).fn? f = some { g' with body := some bs } := by
  have hlt : f < M.fns.size := by
    unfold Ir.Module.fn? at hg
    by_cases hl : f < M.fns.size
    · exact hl
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hl)] at hg; cases hg
  unfold Leaf.Live.withBody Ir.Module.fn?
  simp [hlt]

theorem block_new {M : Ir.Module} {f : Ir.FnId} {g : Ir.Fn} {bs : Array Ir.Block} (hg : M.fn? f = some g)
    (hb : g.body = some bs) (i : Nat) : M.block? f i = bs.toList[i]? := by
  unfold Ir.Module.block? Ir.Module.body?
  rw [hg]
  dsimp only [Option.bind_some]
  rw [hb]
  simp

theorem made_of {M M' : Ir.Module} {f : Ir.FnId} {w : Nat} {C : Cfg} (h : splitFn M f w = some (C, M')) :
    ∃ hd bs bs', Made C M M' f w hd bs bs' := by
  unfold splitFn at h
  split at h
  · cases h
  · rename_i g hg
    split at h
    · cases h
    · rename_i bs hbs
      split at h
      · cases h
      · rename_i C' hC
        split at h
        · rename_i hk
          split at h
          · cases h
          · rename_i bs' hbs'
            cases h
            have hnew := fn_new hg { g with head := headOf C g.head bs' } bs'.toArray
            unfold cfgOf at hC
            split at hC
            · rename_i k ss r h1 h2 h3
              cases hC
              refine ⟨g.head, bs.toList, bs', ⟨rfl, hk, Nat.succ_pos _, block_new hg hbs, fun i b' hi => ?_, nofun, hbs'⟩, rfl,
                ?_, ?_, h2, h3, h1, rfl⟩
              · exact ⟨b', by rw [block_new hnew rfl]; exact hi, rfl, rfl, fun _ => rfl⟩
              · unfold Ir.Module.head?
                rw [hg]; rfl
              · unfold Ir.Module.head?
                rw [hnew]; rfl
            · cases hC
        · cases h

structure MadeOut (C : Cfg) (O : Out) (M M' : Ir.Module) (f : Ir.FnId) (h : Ir.Head) (bs bs' : List Ir.Block)
    (lead trail : Params) (b2 b' : Ir.Block) : Prop where
  split : Split C M M' f bs bs'
  head : M.head? f = some h
  head' : M'.head? f = some (outHead C.kit O h b2)
  shapes : shapesOf M.tab.types bs = some C.shapes
  out : C.out = some O
  ty : h.ret = some O.ty
  first : bs'[0]? = some b'
  start : M'.block? f 0 = some b2
  params : b2.params = lead ++ b'.params ++ trail
  names : (b2.params.map Prod.fst).Nodup

theorem out_of {M M' : Ir.Module} {f : Ir.FnId} {mk : Cfg → Ir.Ty → Option (Out × Params × Params)} {C : Cfg}
    (h : splitOut M f mk = some (C, M')) : ∃ C0 t O lead trail hd bs bs' b2 b', mk C0 t = some (O, lead, trail) ∧
      C = { C0 with out := some O } ∧ MadeOut C O M M' f hd bs bs' lead trail b2 b' := by
  unfold splitOut at h
  split at h
  · cases h
  · rename_i g hg
    split at h
    · rename_i bs t hbs ht
      split at h
      · cases h
      · rename_i C0 hC
        split at h
        · cases h
        · rename_i O lead trail hmk
          dsimp only at h
          split at h
          · rename_i hk
            split at h
            · rename_i b rest hbs'
              split at h
              · rename_i hnd
                cases h
                have hnew := fn_new hg
                  { g with head := outHead C0.kit O g.head { b with params := lead ++ b.params ++ trail } }
                  ({ b with params := lead ++ b.params ++ trail } :: rest).toArray
                unfold cfgOf at hC
                split at hC
                · rename_i k ss r h1 h2 h3
                  cases hC
                  obtain ⟨k1, k2, k3⟩ := hk
                  subst k3
                  have hr : r = shapeOf M.tab.types 6 O.ty := by
                    unfold retShape at h3
                    rw [ht] at h3
                    simp only [Option.map_eq_some_iff] at h3
                    obtain ⟨x, h4, h5⟩ := h3
                    rw [h4, h5]
                  refine ⟨_, _, O, lead, trail, g.head, bs.toList, b :: rest, { b with params := lead ++ b.params ++ trail }, b, hmk, rfl, ⟨rfl, k1, Nat.succ_pos _,
                    block_new hg hbs, fun i b' hi => ?_, fun O' ho => ?_, hbs'⟩, ?_, ?_, h2, rfl, ht, rfl, ?_, rfl, hnd⟩
                  · rw [block_new hnew rfl]
                    cases i with
                    | zero => cases hi; exact ⟨_, rfl, rfl, rfl, fun h => absurd rfl (h.resolve_left nofun)⟩
                    | succ i => exact ⟨b', hi, rfl, rfl, fun _ => rfl⟩
                  · cases ho; exact ⟨k2, hr⟩
                  · unfold Ir.Module.head?
                    rw [hg]; rfl
                  · unfold Ir.Module.head?
                    rw [hnew]; rfl
                  · rw [block_new hnew rfl]; rfl
                · cases hC
              · cases h
            · cases h
          · cases h
    · cases h

def EndIn (C : Cfg) : Ir.End → Ir.End → Prop
  | .ret none m, e => e = .ret none m ∧ C.ret = none
  | .ret (some v) m, e => ∃ s vs x, C.ret = some s ∧ pieces s v = some vs ∧ vs[C.word]? = some x ∧ e = .ret (some x) m
  | .trap k st m, e => e = .trap k st m
  | .wrong _, _ => False

theorem end_in {T : Ir.Types} {C : Cfg} {A : BitVec 64} (h : C.out = none) {x x' : Ir.End} (H : EndRel T C A x x') :
    EndIn C x x' := by
  cases x with
  | ret v m =>
    cases v with
    | none => exact ⟨H.1, H.2.1⟩
    | some v => unfold EndRel at H; dsimp only at H; rw [h] at H; exact H
  | trap k st m => exact H
  | wrong w => exact H

section Whole

variable {W : Ir.World} {M M' : Ir.Module} {f : Ir.FnId} {C : Cfg} {h : Ir.Head} {bs bs' : List Ir.Block} {b : Ir.Block}
  {ss : List Shape} {args ws : List Ir.Val} {m : Ir.Mem}

theorem in_init {w : Nat} (H : Made C M M' f w h bs bs') (hb : M.block? f 0 = some b) (hss : C.shapes[0]? = some ss)
    (hl : args.length = b.params.length) (hp : piecesAll ss args = some ws) (hf : Fits m) :
    ∃ n, Sim C 0#64 M M' f n (initLeafIrState M f args m) (initLeafIrState M' f ws m) := by
  obtain ⟨s, b', b2, h1, h3, h2, _, _, h4⟩ := H.split.at hb
  cases h1.symm.trans hss
  have h4 := h4 (.inl H.out)
  refine sim_init H.split hb hss hl hp hf (fun O ho => ?_) h2 (fun b1 h5 => ?_) fun O ho => ?_
  · rw [H.out] at ho; cases ho
  · cases h3.symm.trans h5
    obtain ⟨p1, p2, _, _, _, _, _, _, _, p6, _⟩ := block_parts h3
    rw [h4]
    refine bind_vals ∅ (by rw [p6]; exact p2) ?_
    rw [p6]
    exact params_len C p1 hp
  · rw [H.out] at ho; cases ho

theorem split_ends {w : Nat} (H : Made C M M' f w h bs bs') {x : Ir.End} (hb : M.block? f 0 = some b)
    (hss : C.shapes[0]? = some ss) (hl : args.length = b.params.length)
    (hp : piecesAll ss args = some ws) (hf : Fits m) (he : IrEndsInit W M (initLeafIrState M f args m) x)
    (hw : ∀ w, x ≠ .wrong w) : ∃ x', IrEndsInit W M' (initLeafIrState M' f ws m) x' ∧ EndIn C x x' := by
  obtain ⟨n, hs⟩ := in_init H hb hss hl hp hf
  obtain ⟨x', h1, h2⟩ := sim_ends H.split hs he hw
  exact ⟨x', h1, end_in H.out h2⟩

theorem split_forever {w : Nat} (H : Made C M M' f w h bs bs') (hb : M.block? f 0 = some b)
    (hss : C.shapes[0]? = some ss) (hl : args.length = b.params.length)
    (hp : piecesAll ss args = some ws) (hf : Fits m) (he : IrForeverInit W M (initLeafIrState M f args m)) :
    IrForeverInit W M' (initLeafIrState M' f ws m) := by
  obtain ⟨n, hs⟩ := in_init H hb hss hl hp hf
  exact sim_forever H.split hs he

theorem out_init {O : Out} {lead trail : Params} {b2 b' : Ir.Block} (H : MadeOut C O M M' f h bs bs' lead trail b2 b')
    {A : BitVec 64} {lv tv : List Ir.Val} (hb : M.block? f 0 = some b) (hss : C.shapes[0]? = some ss)
    (hl : args.length = b.params.length) (hp : piecesAll ss args = some ws) (hf : Fits m)
    (hA : Room A (M.tab.types.lay O.ty).size m) (h1 : lv.length = lead.length) (h2 : tv.length = trail.length)
    (hv : ∃ (i : Nat) (t : Ir.Ty), b2.params[i]? = some (O.ptr, t) ∧ (lv ++ ws ++ tv)[i]? = some (Ir.Val.addr A)) :
    ∃ n, Sim C A M M' f n (initLeafIrState M f args m) (initLeafIrState M' f (lv ++ ws ++ tv) m) := by
  obtain ⟨s, b1, b3, k1, k3, k2, _⟩ := H.split.at hb
  cases k1.symm.trans hss
  have hb1 : b1 = b' := by
    have h0 := hb
    rw [H.split.old] at h0
    obtain ⟨s2, b4, e1, e2, e3⟩ := blocks_at H.split.blocks 0 b h0
    cases k1.symm.trans e1
    cases k3.symm.trans e3
    exact Option.some.inj (e2.symm.trans H.first)
  subst hb1
  obtain ⟨p1, p2, _, _, _, _, _, _, _, p6, _⟩ := block_parts k3
  have hlen : ws.length = b1.params.length := by rw [p6]; exact params_len C p1 hp
  have hall := bind_vals (ps := b2.params) (vs := lv ++ ws ++ tv) ∅ H.names (by
    rw [H.params]; simp only [List.length_append]; omega)
  refine sim_init H.split hb hss hl hp hf (fun O' ho => ?_) H.start (fun b4 h5 => ?_) fun O' ho => ?_
  · rw [H.out] at ho; cases ho; exact hA
  · cases k3.symm.trans h5
    generalize Ir.bind b2.params (lv ++ ws ++ tv) ∅ = env at hall ⊢
    rw [H.params, List.map_append, List.map_append] at hall
    obtain ⟨h6, _⟩ := List.append_inj hall (by simp only [List.length_append, List.length_map]; omega)
    exact (List.append_inj h6 (by simp only [List.length_map]; omega)).2
  · rw [H.out] at ho
    cases ho
    obtain ⟨i, t, h6, h7⟩ := hv
    have := congrArg (fun l => l[i]?) hall
    simp only [List.getElem?_map, h6, h7, Option.map_some, Option.some.injEq] at this
    exact this

end Whole

end Leaf.Agg

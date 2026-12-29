import A64Leaf.WholeSound
import Ir.Less

set_option autoImplicit false

namespace A64Leaf

theorem checkLeafBodyOps_leaf {M : Ir.Module} {blocks : Array Ir.Block}
    (hbo : checkLeafBodyOps M blocks = .ok ()) :
    ∀ (bi : Nat) (b : Ir.Block), blocks[bi]? = some b →
      ∀ inst ∈ b.insts.toList, isLeafOp inst.op = true ∧ inst.op ≠ .slot := by
  intro bi b hbi
  have hlt : bi < blocks.size := by
    cases hle : decide (blocks.size ≤ bi) with
    | true => rw [Array.getElem?_eq_none (of_decide_eq_true hle)] at hbi; cases hbi
    | false => exact Nat.lt_of_not_ge (of_decide_eq_false hle)
  unfold checkLeafBodyOps at hbo
  simp only [Bind.bind, Except.bind, pure, Except.pure] at hbo
  by_cases hsized : (!loadsSized M.tab.types blocks) = true
  · rw [ite_eq_left hsized] at hbo; cases hbo
  rw [ite_eq_right hsized] at hbo
  cases hf : forIn (m := Except Refusal) [:blocks.size] () _ with
  | error e => rw [hf] at hbo; cases hbo
  | ok u =>
    have hbi_st := forIn_range_except_ok blocks.size _
      (fun j _ st hst => by
        cases hbj : blocks[j]? with
        | none => simp [hbj] at hst
        | some bj =>
          simp only [hbj] at hst
          split at hst
          · cases hst
          · cases h1 : forIn (m := Except Refusal) bj.params () _ with
            | error _ => rw [h1] at hst; cases hst
            | ok _ =>
              rw [h1] at hst; dsimp only at hst
              cases h2 : forIn (m := Except Refusal) [:bj.insts.size] () _ with
              | error _ => rw [h2] at hst; cases hst
              | ok _ =>
                rw [h2] at hst; dsimp only at hst
                cases htm : bj.term <;> (simp only [htm, Except.ok.injEq] at hst; exact hst.symm))
      hf bi hlt
    rw [hbi] at hbi_st; dsimp only at hbi_st
    split at hbi_st
    · cases hbi_st
    cases hp : forIn (m := Except Refusal) b.params () _ with
    | error _ => rw [hp] at hbi_st; cases hbi_st
    | ok _ =>
      rw [hp] at hbi_st; dsimp only at hbi_st
      cases hi : forIn (m := Except Refusal) [:b.insts.size] () _ with
      | error _ => rw [hi] at hbi_st; cases hbi_st
      | ok _ =>
        intro inst hmem
        have hidx : ∃ pi, pi < b.insts.size ∧ b.insts[pi]? = some inst := by
          rw [List.mem_iff_getElem] at hmem
          obtain ⟨pi, hpi, rfl⟩ := hmem
          have hpi' : pi < b.insts.size := by simpa using hpi
          exact ⟨pi, hpi', by rw [Array.getElem?_eq_getElem hpi']; rfl⟩
        obtain ⟨pi, hpi, hget⟩ := hidx
        have hpis := forIn_range_except_ok b.insts.size _
          (fun j _ st hst => by
            cases hgj : b.insts[j]? with
            | none => simp [hgj] at hst
            | some ij =>
              simp only [hgj] at hst
              cases hop : ij.op with
              | call _ => rw [hop] at hst; cases hst
              | callInd => rw [hop] at hst; cases hst
              | cpuInit => rw [hop] at hst; cases hst
              | callOnStack => rw [hop] at hst; cases hst
              | slot => rw [hop] at hst; cases hst
              | _ =>
                rw [hop] at hst; dsimp only at hst
                split at hst
                · cases hst
                · cases hty : ij.ty with
                  | none =>
                    rw [hty] at hst; dsimp only at hst
                    split at hst
                    · cases hst
                    · cases hst; rfl
                  | some t =>
                    rw [hty] at hst; dsimp only at hst
                    split at hst
                    · cases hst
                    · split at hst
                      · cases hst
                      · cases hst; rfl)
          hi pi hpi
        rw [hget] at hpis; dsimp only at hpis
        cases hop : inst.op with
        | call _ => rw [hop] at hpis; cases hpis
        | callInd => rw [hop] at hpis; cases hpis
        | cpuInit => rw [hop] at hpis; cases hpis
        | callOnStack => rw [hop] at hpis; cases hpis
        | slot => rw [hop] at hpis; cases hpis
        | _ =>
          rw [hop] at hpis; dsimp only at hpis
          split at hpis
          · cases hpis
          · rename_i hl
            exact ⟨by simpa using hl, by intro h; cases h⟩

structure Extra (p : Ir.Word) (x : UInt8) (n m : Ir.Mem) : Prop where
  bytes : ∀ a, a ≠ p → m.byte a = n.byte a
  live : m.live = ⟨p, 1, .heap⟩ :: n.live.filter (fun r => r.size != 0)
  kept : m.byte p = some x
  away : ∀ r ∈ n.live, r.has p 1 = false
  fits : ∀ r ∈ n.live, r.base.toNat + r.size ≤ 2 ^ 64
  thread : m.thread = n.thread

theorem Extra.reach {p : Ir.Word} {x : UInt8} {n m : Ir.Mem} (h : Extra p x n m)
    {a : Ir.Word} {k : Nat} {w : Bool} (hn : n.reach a k w = none) : m.reach a k w = none := by
  unfold Ir.Mem.reach at hn ⊢
  by_cases hk : k = 0
  · rw [ite_eq_left hk]
  · rw [ite_eq_right hk] at hn ⊢
    split at hn
    · rename_i hr
      obtain ⟨r, hr, hp⟩ := List.any_eq_true.mp hr
      have hs : (r.size != 0) = true := by
        have hh : r.has a k = true := (Bool.and_eq_true _ _ ▸ hp).1
        unfold Ir.Region.has at hh
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
        simp only [bne_iff_ne, ne_eq]
        omega
      rw [ite_eq_left (List.any_eq_true.mpr ⟨r, by rw [h.live]; exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hr, hs⟩), hp⟩)]
    · split at hn <;> cases hn

theorem Extra.miss {p : Ir.Word} {x : UInt8} {n m : Ir.Mem} (h : Extra p x n m)
    {a : Ir.Word} {k : Nat} {w : Bool} (hn : n.reach a k w = none) {j : Nat} (hj : j < k) :
    p ≠ a + BitVec.ofNat 64 j := by
  intro he
  obtain ⟨r, hr, hh⟩ := Ir.Mem.reach_region hn (by omega)
  have := h.away r hr
  have hf := h.fits r hr
  unfold Ir.Region.has at this hh
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not] at this hh
  have ht : p.toNat = a.toNat + j := by
    rw [he, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  omega

theorem Extra.write {p : Ir.Word} {x : UInt8} {n m : Ir.Mem} (h : Extra p x n m)
    {a : Ir.Word} {cs : Ir.Cells} {w : Bool} (hn : n.reach a cs.length w = none) :
    Extra p x (n.write a cs) (m.write a cs) where
  bytes q hq := by
    suffices ∀ (cs : Ir.Cells) (n m : Ir.Mem) (a : Ir.Word), m.byte q = n.byte q →
        (m.write a cs).byte q = (n.write a cs).byte q from this cs n m a (h.bytes q hq)
    intro cs
    induction cs with
    | nil => intro n m a h; exact h
    | cons c cs ih =>
      intro n m a h
      exact ih _ _ _ (by rw [Ir.Mem.poke_byte, Ir.Mem.poke_byte, h])
  live := by rw [Ir.Mem.write_live, Ir.Mem.write_live]; exact h.live
  kept := by rw [mem_byte_write_other m a cs p (fun j hj => h.miss hn hj)]; exact h.kept
  away := by rw [Ir.Mem.write_live]; exact h.away
  fits := by rw [Ir.Mem.write_live]; exact h.fits
  thread := by rw [mem_thread_write, mem_thread_write]; exact h.thread

theorem load_local {T : Ir.Types} {t : Ir.Ty} {n : Nat} {r s : Ir.Raw}
    (hs : scalarByteWidth T t = some n) (h : ∀ j, j < n → r j = s j) : T.load t r = T.load t s := by
  have hat : ∀ k, k ≤ n → r.nat 0 k = s.nat 0 k := by
    intro k hk
    unfold Ir.Raw.nat Ir.Raw.at
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [Nat.zero_add]
    exact h i (Nat.lt_of_lt_of_le (List.mem_range.mp hi) hk)
  unfold Ir.Types.load Ir.Types.depth Ir.Types.decode
  unfold scalarByteWidth at hs
  cases hk : T.key t <;> rw [hk] at hs <;> dsimp only at hs ⊢ <;> try (cases hs; done)
  case int sg bw => cases hs; rw [hat _ (Nat.le_refl _)]
  case bool => cases hs; rw [h 0 (by omega)]
  case char => cases hs; rw [hat _ (Nat.le_refl _)]
  case ref wr u =>
    split at hs
    · rename_i hw
      cases hs
      have hw' : T.wide u = false := by simpa using hw
      rw [hw']
      simp only [Bool.false_eq_true, ite_false, Ir.Raw.word]
      rw [hat _ (Nat.le_refl _)]
    · cases hs
  case ptr wr u =>
    split at hs
    · rename_i hw
      cases hs
      have hw' : T.wide u = false := by simpa using hw
      rw [hw']
      simp only [Bool.false_eq_true, ite_false, Ir.Raw.word]
      rw [hat _ (Nat.le_refl _)]
    · cases hs

theorem act_extra {p : Ir.Word} {x : UInt8} {n m : Ir.Mem} (h : Extra p x n m)
    {F : Ir.Fixed} {B : Ir.Tables} {fill : Ir.Raw} {op : Ir.Op} {ty : Option Ir.Ty}
    {tys : List (Option Ir.Ty)} {as : List Ir.Val}
    (hl : isLeafOp op = true)
    (hty : op = .load ∨ op = .threadBlock → scalarByteWidth B.types (ty.getD 0) = some (B.types.lay (ty.getD 0)).size) :
    (∀ v n', Ir.act F B n fill op ty tys as = .val v n' →
      ∃ m', Ir.act F B m fill op ty tys as = .val v m' ∧ Extra p x n' m') ∧
    (∀ k, Ir.act F B n fill op ty tys as = .trap k → Ir.act F B m fill op ty tys as = .trap k) ∧
    (∀ g as' st, Ir.act F B n fill op ty tys as ≠ .call g as' st) ∧
    (∀ o as', Ir.act F B n fill op ty tys as ≠ .ask o as') := by
  unfold Ir.act
  dsimp only
  split
  · unfold Ir.Fixed.lanes
    dsimp only
    split
    · refine ⟨fun _ _ e => (by cases e), fun _ e => e, fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
    · refine ⟨fun v n' e => ?_, fun _ e => (by cases e), fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
      cases e
      exact ⟨m, rfl, h⟩
  · cases op <;> try (cases hl; done)
    case load =>
      dsimp only
      unfold Ir.loadAt
      split
      · exact ⟨fun _ _ e => (by cases e), fun _ e => (by cases e), fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
      · rename_i hr
        refine ⟨fun v n' e => ?_, fun _ e => (by cases e), fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
        cases e
        refine ⟨m, ?_, h⟩
        rw [h.reach hr]
        dsimp only
        rw [load_local (hty (.inl rfl)) fun j hj => ?_]
        unfold Ir.Mem.raw
        rw [h.bytes _ fun he => h.miss hr hj he.symm]
    case threadBlock =>
      dsimp only
      rw [h.thread]
      split
      · unfold Ir.loadAt
        split
        · exact ⟨fun _ _ e => (by cases e), fun _ e => (by cases e), fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
        · rename_i hr
          refine ⟨fun v n' e => ?_, fun _ e => (by cases e), fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
          cases e
          refine ⟨m, ?_, h⟩
          rw [h.reach hr]
          dsimp only
          rw [load_local (hty (.inr rfl)) fun j hj => ?_]
          unfold Ir.Mem.raw
          rw [h.bytes _ fun he => h.miss hr hj he.symm]
      · refine ⟨fun v n' e => ?_, fun _ e => (by cases e), fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
        cases e
        exact ⟨m, rfl, h⟩
    case store =>
      dsimp only
      unfold Ir.storeAt
      split
      · exact ⟨fun _ _ e => (by cases e), fun _ e => (by cases e), fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
      · rename_i hr
        refine ⟨fun v n' e => ?_, fun _ e => (by cases e), fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
        cases e
        refine ⟨_, by rw [h.reach hr], h.write (w := true) ?_⟩
        rw [Ir.store_length]
        exact hr
    case arith o =>
      dsimp only
      generalize Ir.Arith.run _ _ _ _ = r
      cases r with
      | ok z =>
        refine ⟨fun v n' e => ?_, fun _ e => (by cases e), fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
        cases e
        exact ⟨m, rfl, h⟩
      | trap k => exact ⟨fun _ _ e => (by cases e), fun _ e => e, fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
    case checkBounds =>
      dsimp only
      split
      · refine ⟨fun v n' e => ?_, fun _ e => (by cases e), fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
        cases e
        exact ⟨m, rfl, h⟩
      · exact ⟨fun _ _ e => (by cases e), fun _ e => e, fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
    case panic k =>
      exact ⟨fun _ _ e => (by cases e), fun _ e => e, fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
    case get =>
      dsimp only
      repeat' split
      all_goals first
        | exact ⟨fun _ _ e => (by cases e), fun _ e => e, fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
        | (refine ⟨fun v n' e => ?_, fun _ e => (by cases e), fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
           cases e
           exact ⟨m, rfl, h⟩)
    all_goals
      refine ⟨fun v n' e => ?_, fun _ e => (by cases e), fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
      cases e
      exact ⟨m, rfl, h⟩

def LeafBody (M : Ir.Module) (f : Ir.FnId) : Prop :=
  ∀ (bi : Nat) (b : Ir.Block), M.block? f bi = some b → ∀ i ∈ b.insts.toList, isLeafOp i.op = true ∧ i.op ≠ .slot

def LoadsSized (M : Ir.Module) (f : Ir.FnId) : Prop :=
  ∀ (bi : Nat) (b : Ir.Block), M.block? f bi = some b → ∀ i ∈ b.insts.toList, i.op = .load ∨ i.op = .threadBlock →
    scalarByteWidth M.tab.types (i.ty.getD 0) = some (M.tab.types.lay (i.ty.getD 0)).size

theorem checkLeafBodyOps_sized {M : Ir.Module} {blocks : Array Ir.Block}
    (hbo : checkLeafBodyOps M blocks = .ok ()) : loadsSized M.tab.types blocks = true := by
  unfold checkLeafBodyOps at hbo
  simp only [Bind.bind, Except.bind] at hbo
  cases h : loadsSized M.tab.types blocks with
  | true => rfl
  | false => rw [h] at hbo; cases hbo

theorem loadsSized_sound {M : Ir.Module} {f : Ir.FnId} {blocks : Array Ir.Block} (hbody : M.body? f = some blocks)
    (h : loadsSized M.tab.types blocks = true) : LoadsSized M f := by
  intro bi b hb i hi hop
  unfold Ir.Module.block? at hb
  rw [hbody] at hb
  unfold loadsSized at h
  have hm : b ∈ blocks.toList := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h b hm) i hi
  rcases hop with hop | hop <;> rw [hop] at h1 <;> simpa using h1

theorem close_nil (m : Ir.Mem) : m.close [] = m := by
  show Ir.Mem.mk m.bytes (m.live.filter fun x => decide (x ∉ [])) m.thread = m
  rw [List.filter_eq_self.mpr fun x _ => decide_eq_true List.not_mem_nil]

theorem jump_extra {F : Ir.Fixed} {M : Ir.Module} {fr : Ir.Frame} {n m : Ir.Mem} {t : Ir.Target}
    {p : Ir.Word} {x : UInt8} (h : Extra p x n m) (hs : fr.slots = []) :
    (∀ s', Ir.jump F M fr [] n t = .next s' → ∃ fr' n' m', s' = ⟨[fr'], n'⟩ ∧ fr'.fn = fr.fn ∧ fr'.slots = [] ∧
      Ir.jump F M fr [] m t = .next ⟨[fr'], m'⟩ ∧ Extra p x n' m') ∧
    (∀ v n', Ir.jump F M fr [] n t ≠ .fin (.ret v n')) ∧
    (∀ k s n', Ir.jump F M fr [] n t ≠ .fin (.trap k s n')) := by
  unfold Ir.jump
  split
  · exact ⟨fun _ e => (by cases e), fun _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
  · refine ⟨fun s' e => ?_, fun _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
    cases e
    exact ⟨_, n, m, rfl, rfl, hs, rfl, h⟩

theorem step_extra {F : Ir.Fixed} {M : Ir.Module} {c : Ir.Choice} {fr : Ir.Frame} {n m : Ir.Mem}
    {p : Ir.Word} {x : UInt8} (h : Extra p x n m) (hs : fr.slots = [])
    (hb : LeafBody M fr.fn) (hz : LoadsSized M fr.fn) :
    (∀ s', Ir.step F M c ⟨[fr], n⟩ = .next s' → ∃ fr' n' m', s' = ⟨[fr'], n'⟩ ∧ fr'.fn = fr.fn ∧ fr'.slots = [] ∧
      Ir.step F M c ⟨[fr], m⟩ = .next ⟨[fr'], m'⟩ ∧ Extra p x n' m') ∧
    (∀ v n', Ir.step F M c ⟨[fr], n⟩ = .fin (.ret v n') →
      ∃ m', Ir.step F M c ⟨[fr], m⟩ = .fin (.ret v m') ∧ Extra p x n' m') ∧
    (∀ k s n', Ir.step F M c ⟨[fr], n⟩ = .fin (.trap k s n') →
      ∃ m', Ir.step F M c ⟨[fr], m⟩ = .fin (.trap k s m') ∧ Extra p x n' m') := by
  unfold Ir.step
  dsimp only
  cases hbk : M.block? fr.fn fr.blk with
  | none => exact ⟨fun _ e => (by cases e), fun _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
  | some b =>
    dsimp only
    cases hi : b.insts[fr.pos]? with
    | some i =>
      dsimp only
      have hm := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi)
      obtain ⟨hl, hns⟩ := hb _ b hbk i hm
      unfold Ir.stepInst
      rw [ite_eq_right hns, ite_eq_right hns]
      obtain ⟨h1, h2, h3, h4⟩ := act_extra (F := F) (B := M.tab) (fill := c.fill) (ty := i.ty) (tys := i.tys)
        (as := i.args.map (Ir.opnd F M.tab fr.env)) h hl (hz _ b hbk i hm)
      cases ha : Ir.act F M.tab n c.fill i.op i.ty i.tys (i.args.map (Ir.opnd F M.tab fr.env)) with
      | val v n' =>
        obtain ⟨m', hm', he⟩ := h1 v n' ha
        rw [hm']
        refine ⟨fun s' e => ?_, fun _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
        cases e
        exact ⟨_, n', m', rfl, rfl, hs, rfl, he⟩
      | trap k =>
        rw [h2 k ha]
        refine ⟨fun _ e => (by cases e), fun _ _ e => (by cases e), fun _ _ _ e => ?_⟩
        cases e
        exact ⟨m, rfl, h⟩
      | wrong w => exact ⟨fun _ e => (by cases e), fun _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩
      | call g as' st => exact absurd ha (h3 g as' st)
      | ask o as' => exact absurd ha (h4 o as')
    | none =>
      dsimp only
      unfold Ir.stepTerm
      cases b.term with
      | br t =>
        obtain ⟨j1, j2, j3⟩ := jump_extra (F := F) (M := M) (t := t) h hs
        exact ⟨j1, fun v n' e => absurd e (j2 v n'), fun k s n' e => absurd e (j3 k s n')⟩
      | cbr o t u =>
        obtain ⟨j1, j2, j3⟩ := jump_extra (F := F) (M := M) (t := if (Ir.opnd F M.tab fr.env o).isTrue then t else u) h hs
        exact ⟨j1, fun v n' e => absurd e (j2 v n'), fun k s n' e => absurd e (j3 k s n')⟩
      | switch o cs d =>
        obtain ⟨j1, j2, j3⟩ := jump_extra (F := F) (M := M)
          (t := ((cs.find? (·.1 == (Ir.opnd F M.tab fr.env o).toInt)).map (·.2)).getD d) h hs
        exact ⟨j1, fun v n' e => absurd e (j2 v n'), fun k s n' e => absurd e (j3 k s n')⟩
      | ret o =>
        dsimp only
        rw [hs, close_nil, close_nil]
        refine ⟨fun _ e => (by cases e), fun v n' e => ?_, fun _ _ _ e => (by cases e)⟩
        cases e
        exact ⟨m, rfl, h⟩
      | unreachable => exact ⟨fun _ e => (by cases e), fun _ _ e => (by cases e), fun _ _ _ e => (by cases e)⟩

theorem init_extra {M : Ir.Module} {fr : Ir.Frame} {n m : Ir.Mem} {p : Ir.Word} {x : UInt8}
    (h : Extra p x n m) (hi : AllLoadedBytesInit M ⟨[fr], n⟩) : AllLoadedBytesInit M ⟨[fr], m⟩ := by
  unfold AllLoadedBytesInit at hi ⊢
  dsimp only at hi ⊢
  cases hb : M.block? fr.fn fr.blk with
  | none => trivial
  | some b =>
    rw [hb] at hi
    dsimp only at hi ⊢
    cases hp : b.insts[fr.pos]? with
    | none => trivial
    | some i =>
      rw [hp] at hi
      dsimp only at hi ⊢
      by_cases ho : (i.op == Ir.Op.load) = true
      · rw [ite_eq_left ho] at hi ⊢
        intro j hj
        have hn := hi j hj
        revert hn
        generalize Ir.Val.word _ + BitVec.ofNat 64 j = q
        intro hn
        by_cases he : q = p
        · rw [he, h.kept]; rfl
        · rw [h.bytes _ he]; exact hn
      · rw [ite_eq_right ho] at hi ⊢
        by_cases ht : (i.op == Ir.Op.threadBlock && M.tab.selfThread) = true
        · rw [ite_eq_left ht] at hi ⊢
          intro j hj
          have hn := hi j hj
          rw [h.thread]
          by_cases he : n.thread + BitVec.ofNat 64 j = p
          · rw [he, h.kept]; rfl
          · rw [h.bytes _ he]; exact hn
        · rw [ite_eq_right ht]; trivial

theorem ends_extra {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {p : Ir.Word} {x : UInt8}
    (hb : LeafBody M f) (hz : LoadsSized M f) {s : Ir.State} {e : Ir.End} (hr : IrEndsInit W M s e) :
    ∀ {fr : Ir.Frame} {n m : Ir.Mem}, s = ⟨[fr], n⟩ → fr.fn = f → fr.slots = [] → Extra p x n m →
      (∀ v n', e = .ret v n' → ∃ m', IrEndsInit W M ⟨[fr], m⟩ (.ret v m') ∧ Extra p x n' m') ∧
      (∀ k st n', e = .trap k st n' → ∃ m', IrEndsInit W M ⟨[fr], m⟩ (.trap k st m') ∧ Extra p x n' m') := by
  obtain ⟨s', c, hr, hi, hf⟩ := hr
  induction hr with
  | here s =>
    intro fr n m hs hfn hsl h
    subst hs
    subst hfn
    obtain ⟨_, h2, h3⟩ := step_extra (F := W.toFixed) (c := c) h hsl hb hz
    refine ⟨fun v n' he => ?_, fun k st n' he => ?_⟩
    · subst he
      obtain ⟨m', hm, hx⟩ := h2 v n' hf
      exact ⟨m', ⟨_, c, .here _, init_extra h hi, hm⟩, hx⟩
    · subst he
      obtain ⟨m', hm, hx⟩ := h3 k st n' hf
      exact ⟨m', ⟨_, c, .here _, init_extra h hi, hm⟩, hx⟩
  | more hst _ ih =>
    intro fr n m hs hfn hsl h
    subst hs
    subst hfn
    obtain ⟨hi1, d, hst⟩ := hst
    obtain ⟨fr', n', m', he, hfn', hsl', hm, hx⟩ := (step_extra (F := W.toFixed) (c := d) h hsl hb hz).1 _ hst
    obtain ⟨i1, i2⟩ := ih hi hf he hfn' hsl' hx
    refine ⟨fun v n'' he => ?_, fun k st n'' he => ?_⟩
    · obtain ⟨m'', ⟨t, c', r, a, b⟩, hx'⟩ := i1 v n'' he
      exact ⟨m'', ⟨t, c', .more ⟨init_extra h hi1, d, hm⟩ r, a, b⟩, hx'⟩
    · obtain ⟨m'', ⟨t, c', r, a, b⟩, hx'⟩ := i2 k st n'' he
      exact ⟨m'', ⟨t, c', .more ⟨init_extra h hi1, d, hm⟩ r, a, b⟩, hx'⟩

def extraMem (m0 : Ir.Mem) (p : Ir.Word) (x : UInt8) : Ir.Mem where
  bytes := (m0.poke p (some x)).bytes
  live := ⟨p, 1, .heap⟩ :: m0.live.filter (fun r => r.size != 0)
  thread := m0.thread

theorem extraMem_byte (m0 : Ir.Mem) (p : Ir.Word) (x : UInt8) (a : Ir.Word) :
    (extraMem m0 p x).byte a = if p = a then some x else m0.byte a :=
  Ir.Mem.poke_byte m0 p a (some x)

theorem extraMem_extra {m0 : Ir.Mem} {p : Ir.Word} {x : UInt8} (hok : m0.Ok)
    (haway : ∀ r ∈ m0.live, r.has p 1 = false) : Extra p x m0 (extraMem m0 p x) where
  bytes a ha := by rw [extraMem_byte, ite_eq_right fun h => ha h.symm]
  live := rfl
  kept := by rw [extraMem_byte, ite_eq_left rfl]
  away := haway
  fits := hok.fits
  thread := rfl

theorem has_of_byte {r : Ir.Region} {i : Nat} (hf : r.base.toNat + r.size ≤ 2 ^ 64) (hi : i < r.size) :
    r.has (r.base + BitVec.ofNat 64 i) 1 = true := by
  unfold Ir.Region.has
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem extraMem_ok {m0 : Ir.Mem} {p : Ir.Word} {x : UInt8} (hok : m0.Ok)
    (haway : ∀ r ∈ m0.live, r.has p 1 = false) : (extraMem m0 p x).Ok where
  apart := by
    refine List.pairwise_cons.mpr ⟨fun r hr => ?_, hok.apart.filter _⟩
    obtain ⟨hr, hs⟩ := List.mem_filter.mp hr
    have ha := haway r hr
    have hs : r.size ≠ 0 := by simpa using hs
    unfold Ir.Region.has at ha
    unfold Ir.Region.apart
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at ha
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, decide_eq_true_eq]
    refine ⟨fun h => ?_, by omega⟩
    rw [h] at ha
    omega
  fits := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact p.isLt
    · exact hok.fits r (List.mem_filter.mp hr).1
  tidy := by
    intro a b hb
    rw [extraMem_byte] at hb
    by_cases he : p = a
    · refine ⟨_, List.mem_cons_self, ?_⟩
      subst he
      unfold Ir.Region.has
      simp
    · rw [ite_eq_right he] at hb
      obtain ⟨r, hr, hh⟩ := hok.tidy a b hb
      refine ⟨r, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hr, ?_⟩), hh⟩
      unfold Ir.Region.has at hh
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      simp only [bne_iff_ne, ne_eq]
      omega

def Layout.unguarded (L : Layout) : Layout := { L with guardSpan := ⟨0#64, 0, []⟩ }

def Untouched (L : Layout) (m0 : Ir.Mem) (a0 : A64.State) (mem' : BitVec 64 → Option (BitVec 8)) : Prop :=
  ∀ (p : BitVec 64) (b : BitVec 8), a0.mem p = some b → L.frameSpan.contains p 1 = false →
    (∀ r ∈ m0.live, r.has p 1 = false) → mem' p = some b

theorem u8ToBv_ofNat (b : BitVec 8) : u8ToBv (UInt8.ofNat b.toNat) = b := by
  unfold u8ToBv
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, UInt8.toNat_ofNat']
  have := b.isLt
  omega

theorem entry_extra {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {args : List Ir.Val}
    {m0 : Ir.Mem} {a0 : A64.State} (hEntry : EntryRel M f L c args m0 a0)
    {p : BitVec 64} {b : BitVec 8} (hb : a0.mem p = some b) (hf : L.frameSpan.contains p 1 = false)
    (hc : c.inBounds p 1 = false) (haway : ∀ r ∈ m0.live, r.has p 1 = false) :
    EntryRel M f L.unguarded c args (extraMem m0 p (UInt8.ofNat b.toNat)) a0 := by
  obtain ⟨h, b0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hok, hL, hdis, hcode, htext, hfr, hag, h13, h14, h15⟩ := hEntry
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hL
  have hp := p.isLt
  have hz : ∀ s : Span, s.disjoint ⟨0#64, 0, []⟩ = true := by
    intro s
    unfold Span.disjoint
    simp
  refine ⟨h, b0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, extraMem_ok hok haway,
    ⟨l1, l2, l3, l4, rfl, l6, hz _, hz _, l9, l10, l11⟩, ?_, hcode, ?_, ⟨⟨hfr.mapped, hfr.block⟩, hfr.seat⟩, ?_, h13, h14, h15⟩
  · refine ⟨hdis.thread, fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · refine ⟨?_, hz _, fun _ => ?_⟩
      · show Span.disjoint ⟨p, 1, []⟩ L.frameSpan = true
        unfold Span.contains at hf
        unfold Span.disjoint
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hf
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        rcases hf with (hf | hf) | hf | hf
        · omega
        · omega
        · omega
        · exact .inr (.inr (Holes.within_of_byte hf))
      · show Span.disjoint ⟨p, 1, []⟩ L.codeSpan = true
        rw [l1] at l3 ⊢
        have l3 : c.base.toNat + c.bytes.size ≤ 2 ^ 64 := of_decide_eq_true l3
        unfold Code.inBounds at hc
        unfold Span.disjoint
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hc
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        unfold Code.size
        rcases hc with (hc | hc) | hc
        · exact .inl (.inr (by omega))
        · exact .inr (.inl (by omega))
        · exact absurd l3 hc
    · obtain ⟨d1, _, d3⟩ := hdis r (List.mem_filter.mp hr).1
      exact ⟨d1, hz _, d3⟩
  · intro r hr hk i hi
    rcases List.mem_cons.mp hr with rfl | hr
    · cases hk
    · have hr := (List.mem_filter.mp hr).1
      dsimp only
      intro hin
      rw [extraMem_byte, ite_eq_right ?_]
      · exact htext r hr hk i hi hin
      · intro he
        have hh := has_of_byte (hok.fits r hr) hi
        rw [← he, haway r hr] at hh
        cases hh
  · intro r hr i hi
    dsimp only
    rcases List.mem_cons.mp hr with rfl | hr
    · have hi : i = 0 := by
        have : i < 1 := hi
        omega
      subst hi
      have he : p + BitVec.ofNat 64 0 = p := by simp
      refine ⟨⟨b, by rw [he]; exact hb⟩, fun x hx => ?_⟩
      dsimp only at hx ⊢
      rw [he] at hx ⊢
      rw [extraMem_byte, ite_eq_left rfl] at hx
      cases hx
      rw [u8ToBv_ofNat]
      exact hb
    · have hr := (List.mem_filter.mp hr).1
      obtain ⟨g1, g2⟩ := hag r hr i hi
      refine ⟨g1, fun x hx => g2 x ?_⟩
      rw [extraMem_byte, ite_eq_right ?_] at hx
      · exact hx
      · intro he
        have hh := has_of_byte (hok.fits r hr) hi
        rw [← he, haway r hr] at hh
        cases hh

theorem stepsUntil_unique {Stop : A64.State → Prop} {n k : Nat} {s a b : A64.State}
    (ha : A64StepsUntil Stop n s a) (hsa : Stop a) (hb : A64StepsUntil Stop k s b) (hsb : Stop b) : a = b := by
  induction ha generalizing k b with
  | zero =>
    cases hb with
    | zero => rfl
    | succ hn _ _ => exact absurd hsa hn
  | succ hn hs _ ih =>
    cases hb with
    | zero => exact absurd hsb hn
    | succ _ hs' hb' =>
      rw [hs] at hs'
      cases hs'
      exact ih hsa hb' hsb

def A64Term.state : A64Term → A64.State
  | .ret s | .brk _ s | .udf _ s | .callTrap _ _ _ s => s

theorem kept_of_agree {n' m' : Ir.Mem} {p : BitVec 64} {b : BitVec 8} {a : A64.State}
    (hx : Extra p (UInt8.ofNat b.toNat) n' m') (hag : MemAgree m' a) : a.mem p = some b := by
  have hr : (⟨p, 1, .heap⟩ : Ir.Region) ∈ m'.live := by rw [hx.live]; exact List.mem_cons_self
  have he : p + BitVec.ofNat 64 0 = p := by simp
  have h2 := (hag _ hr 0 Nat.one_pos).2 (UInt8.ofNat b.toNat)
  dsimp only at h2
  rw [he] at h2
  rw [h2 hx.kept, u8ToBv_ofNat]

theorem code_kept {c : Code} {a a' : A64.State} {p : BitVec 64} (h : CodeLoaded c a) (h' : CodeLoaded c a')
    (hc : c.inBounds p 1 = true) : a'.mem p = a.mem p := by
  rw [code_readU8_eq_mem h hc, code_readU8_eq_mem h' hc]

theorem checkClosed_leafBody {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv}
    {f : Ir.FnId} (hCheck : checkClosed cfg M c hint tenv f = .ok ()) : LeafBody M f ∧ LoadsSized M f := by
  unfold checkClosed checkClosedAt at hCheck
  dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hCheck
  cases hres : resolveCuts M c hint tenv f with
  | error e => rw [hres] at hCheck; cases hCheck
  | ok pair =>
    rw [hres] at hCheck; dsimp only at hCheck
    cases hbody : M.body? f with
    | none => rw [hbody] at hCheck; cases hCheck
    | some blocks =>
      rw [hbody] at hCheck; dsimp only at hCheck
      cases hbodyOps : checkLeafBodyOps M blocks with
      | error e => rw [hbodyOps] at hCheck; cases hCheck
      | ok _ =>
        refine ⟨?_, loadsSized_sound hbody (checkLeafBodyOps_sized hbodyOps)⟩
        intro bi b hb
        refine checkLeafBodyOps_leaf hbodyOps bi b ?_
        unfold Ir.Module.block? at hb
        rw [hbody] at hb
        exact hb

theorem checkLeaf_leafBody {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv}
    {f : Ir.FnId} (hCheck : checkLeaf cfg M c hint tenv f = .ok ()) : LeafBody M f ∧ LoadsSized M f := by
  obtain ⟨M', hM, hck⟩ := accepted_closed hCheck
  obtain ⟨h1, h2⟩ := checkClosed_leafBody hck
  have C := close_same hM
  refine ⟨fun bi b hb i hi => ?_, fun bi b hb i hi hl => ?_⟩
  · obtain ⟨b', hb', he⟩ := C.insts bi b hb
    exact h1 bi b' hb' i (by rw [he]; exact hi)
  · obtain ⟨b', hb', he⟩ := C.insts bi b hb
    have := h2 bi b' hb' i (by rw [he]; exact hi) hl
    rwa [C.tab] at this

theorem init_frame {M : Ir.Module} {f : Ir.FnId} {args : List Ir.Val} {m0 : Ir.Mem} {b0 : Ir.Block}
    (h : M.block? f 0 = some b0) :
    initLeafIrState M f args m0 = ⟨[⟨f, 0, 0, Ir.bind b0.params args ∅, [], .none⟩], m0⟩ := by
  unfold initLeafIrState
  rw [h]

theorem ret_same {c : Code} {tenv : TrapEnv} {lr : BitVec 64} {n k : Nat} {s a b : A64.State} (ho : c.inBounds lr 1 = false)
    (h1 : A64StepsToTerm c tenv lr n s (.ret a)) (h2 : A64StepsToTerm c tenv lr k s (.ret b)) : a = b :=
  stepsUntil_unique h1.1 (.inl ⟨h1.2, ho⟩) h2.1 (.inl ⟨h2.2, ho⟩)

theorem checkLeaf_sound_ret_footprint
    {cfg : CheckConfig} {M : Ir.Module} {c : Code}
    {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    {L : Layout} {W : Ir.World} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    {retVal : Option Ir.Val} {m' : Ir.Mem}
    (hCheck : checkLeaf cfg M c hint tenv f = .ok ())
    (hfm : L.frameMode = hint.frameMode)
    (hEntry : EntryRel M f L c args m0 a0)
    (hIr : IrEndsInit W M (initLeafIrState M f args m0) (.ret retVal m')) :
    ∃ (k : Nat) (a' : A64.State),
      A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 (.ret a') ∧
      ExitRel M f L c a0 retVal m' a' ∧
      Untouched L m0 a0 a'.mem := by
  obtain ⟨k, a', hsteps, hexit⟩ := checkLeaf_sound hCheck hfm hEntry hIr
  refine ⟨k, a', hsteps, hexit, ?_⟩
  intro p b hb hfr haway
  obtain ⟨_, b0, _, hb0, _, _, _, _, _, _, _, _, _, _, hok, _, _, hcode, _⟩ := id hEntry
  obtain ⟨_, _, _, _, _, _, _, hcode', _⟩ := id hexit
  cases hc : c.inBounds p 1 with
  | true => rw [code_kept hcode hcode' hc, hb]
  | false =>
    have hx := extraMem_extra (x := UInt8.ofNat b.toNat) hok haway
    rw [init_frame hb0] at hIr
    obtain ⟨m'', hIr', hx'⟩ := (ends_extra (checkLeaf_leafBody hCheck).1 (checkLeaf_leafBody hCheck).2 hIr rfl rfl rfl hx).1 _ _ rfl
    rw [← init_frame hb0] at hIr'
    obtain ⟨k2, a2, hsteps2, hexit2⟩ := checkLeaf_sound (L := L.unguarded) hCheck hfm (entry_extra hEntry hb hfr hc haway) hIr'
    have he : a' = a2 := ret_same hEntry.outside hsteps hsteps2
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hag, _⟩ := hexit2
    rw [he]
    exact kept_of_agree hx' hag

theorem trap_state_unique {c : Code} {tenv : TrapEnv} {lr : BitVec 64} {L1 L2 : Layout} {a0 : A64.State}
    {kind : Ir.TrapKind} {site : Option Nat} {m1 m2 : Ir.Mem} {k1 k2 : Nat} {t1 t2 : A64Term}
    (h1 : A64StepsToTerm c tenv lr k1 a0 t1) (r1 : TrapRel tenv L1 c a0 kind site m1 t1)
    (h2 : A64StepsToTerm c tenv lr k2 a0 t2) (r2 : TrapRel tenv L2 c a0 kind site m2 t2) :
    t1.state = t2.state := by
  have hstub : ∀ {j1 j2 : Nat} {s1 s2 : A64.State},
      A64StepsUntil (leafStop c tenv lr) j1 a0 s1 → (decodeTrapStub c tenv s1.pc).isSome = true →
      A64StepsUntil (leafStop c tenv lr) j2 a0 s2 → (decodeTrapStub c tenv s2.pc).isSome = true → s1 = s2 :=
    fun g1 d1 g2 d2 => stepsUntil_unique g1 (.inr d1) g2 (.inr d2)
  have hgo : ∀ {hpc : BitVec 64} {j : Nat} {s s' : A64.State}, 0 < j →
      A64StepsUntil (fun s => s.pc = hpc) j s s' → ∃ s1, A64.step s = .next s1 := by
    intro hpc j s s' hj hs
    cases hs with
    | zero => exact absurd hj (Nat.lt_irrefl 0)
    | succ _ hst _ => exact ⟨_, hst⟩
  cases t1 with
  | ret _ => exact r1.2.2.elim
  | brk _ s1 =>
    obtain ⟨_, a1, _, g1, d1, e1⟩ := h1
    cases t2 with
    | ret _ => exact r2.2.2.elim
    | brk _ s2 =>
      obtain ⟨_, a2, _, g2, d2, e2⟩ := h2
      cases hstub g1 d1 g2 d2
      rw [e1] at e2
      cases e2
      rfl
    | udf _ s2 =>
      obtain ⟨_, a2, _, g2, d2, e2⟩ := h2
      cases hstub g1 d1 g2 d2
      rw [e1] at e2
      cases e2
    | callTrap _ _ _ s2 =>
      obtain ⟨_, _, a2, _, p2, g2, d2, e2, _⟩ := h2
      cases hstub g1 d1 g2 d2
      obtain ⟨_, e2⟩ := hgo p2 e2
      rw [e1] at e2
      cases e2
  | udf _ s1 =>
    obtain ⟨_, a1, _, g1, d1, e1⟩ := h1
    cases t2 with
    | ret _ => exact r2.2.2.elim
    | brk _ s2 =>
      obtain ⟨_, a2, _, g2, d2, e2⟩ := h2
      cases hstub g1 d1 g2 d2
      rw [e1] at e2
      cases e2
    | udf _ s2 =>
      obtain ⟨_, a2, _, g2, d2, e2⟩ := h2
      cases hstub g1 d1 g2 d2
      rw [e1] at e2
      cases e2
      rfl
    | callTrap _ _ _ s2 =>
      obtain ⟨_, _, a2, _, p2, g2, d2, e2, _⟩ := h2
      cases hstub g1 d1 g2 d2
      obtain ⟨_, e2⟩ := hgo p2 e2
      rw [e1] at e2
      cases e2
  | callTrap hp1 _ _ s1 =>
    obtain ⟨_, _, a1, _, p1, g1, d1, e1, q1, _⟩ := h1
    cases t2 with
    | ret _ => exact r2.2.2.elim
    | brk _ s2 =>
      obtain ⟨_, a2, _, g2, d2, e2⟩ := h2
      cases hstub g1 d1 g2 d2
      obtain ⟨_, e1⟩ := hgo p1 e1
      rw [e1] at e2
      cases e2
    | udf _ s2 =>
      obtain ⟨_, a2, _, g2, d2, e2⟩ := h2
      cases hstub g1 d1 g2 d2
      obtain ⟨_, e1⟩ := hgo p1 e1
      rw [e1] at e2
      cases e2
    | callTrap hp2 _ _ s2 =>
      obtain ⟨_, _, a2, _, p2, g2, d2, e2, q2, _⟩ := h2
      cases hstub g1 d1 g2 d2
      have w1 := r1.2.2.1
      have w2 := r2.2.2.1
      rw [w1] at w2
      cases w2
      exact stepsUntil_unique e1 q1 e2 q2

theorem trap_facts {tenv : TrapEnv} {L : Layout} {c : Code} {a0 : A64.State} {kind : Ir.TrapKind}
    {site : Option Nat} {m : Ir.Mem} {t : A64Term} (h : TrapRel tenv L c a0 kind site m t) :
    CodeLoaded c t.state ∧ MemAgree m t.state := by
  obtain ⟨_, _, h⟩ := h
  cases t with
  | ret _ => exact h.elim
  | brk _ _ => exact ⟨h.2.2.1, h.2.2.2.2.2⟩
  | udf _ _ => exact ⟨h.2.2.1, h.2.2.2.2.2⟩
  | callTrap _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, hc, _, _, hm⟩ := h
    exact ⟨hc, hm⟩

theorem checkLeaf_sound_trap_footprint
    {cfg : CheckConfig} {M : Ir.Module} {c : Code}
    {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    {L : Layout} {W : Ir.World} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    {kind : Ir.TrapKind} {site : Option Nat} {m' : Ir.Mem}
    (hCheck : checkLeaf cfg M c hint tenv f = .ok ())
    (hfm : L.frameMode = hint.frameMode)
    (hEntry : EntryRel M f L c args m0 a0)
    (hIr : IrEndsInit W M (initLeafIrState M f args m0) (.trap kind site m')) :
    ∃ (k : Nat) (aTerm : A64Term),
      A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 aTerm ∧
      TrapRel tenv L c a0 kind site m' aTerm ∧
      Untouched L m0 a0 aTerm.state.mem := by
  obtain ⟨k, t, hsteps, hrel⟩ := checkLeaf_sound hCheck hfm hEntry hIr
  refine ⟨k, t, hsteps, hrel, ?_⟩
  intro p b hb hfr haway
  obtain ⟨_, b0, _, hb0, _, _, _, _, _, _, _, _, _, _, hok, _, _, hcode, _⟩ := id hEntry
  cases hc : c.inBounds p 1 with
  | true => rw [code_kept hcode (trap_facts hrel).1 hc, hb]
  | false =>
    have hx := extraMem_extra (x := UInt8.ofNat b.toNat) hok haway
    rw [init_frame hb0] at hIr
    obtain ⟨m'', hIr', hx'⟩ := (ends_extra (checkLeaf_leafBody hCheck).1 (checkLeaf_leafBody hCheck).2 hIr rfl rfl rfl hx).2 _ _ _ rfl
    rw [← init_frame hb0] at hIr'
    obtain ⟨k2, t2, hsteps2, hrel2⟩ := checkLeaf_sound (L := L.unguarded) hCheck hfm (entry_extra hEntry hb hfr hc haway) hIr'
    rw [trap_state_unique hsteps hrel hsteps2 hrel2]
    exact kept_of_agree hx' (trap_facts hrel2).2

end A64Leaf

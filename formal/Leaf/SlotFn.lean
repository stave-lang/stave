import Leaf.AggWays

set_option autoImplicit false

namespace Leaf.SlotFn

open A64Leaf (IrEndsInit IrForeverInit IrRunsInit IrStepInit AllLoadedBytesInit initLeafIrState)
open Leaf.Agg (calm calm_acts one init_one)
open Leaf.Live (termTargets bind_cons bind_append)
open Leaf.Live.Mapped (find_mem)

def lead (b : Ir.Block) : List Ir.Inst := b.insts.toList.takeWhile (·.op == .slot)

def seat (i : Ir.Inst) : Ir.Vid × Ir.Ty := (i.res.getD 0, i.ty.getD 0)

def seats (b : Ir.Block) : List (Ir.Vid × Ir.Ty) := (lead b).map seat

def thin (T : Ir.Types) (t : Ir.Ty) : Bool :=
  match T.key t with
  | .ref _ u | .ptr _ u => !T.wide u
  | _ => false

def seatOk (T : Ir.Types) (i : Ir.Inst) : Bool := i.res.isSome && i.ty.isSome && thin T (i.ty.getD 0)

def openBlock (b : Ir.Block) : Ir.Block :=
  { b with params := b.params ++ seats b, insts := (b.insts.toList.dropWhile (·.op == .slot)).toArray }

def openHead (h : Ir.Head) (b : Ir.Block) : Ir.Head := { h with params := h.params ++ (seats b).map Prod.snd }

def openFn (M : Ir.Module) (f : Ir.FnId) (g : Ir.Fn) (bs : Array Ir.Block) (b : Ir.Block) : Ir.Module :=
  { M with fns := M.fns.setIfInBounds f (some { g with head := openHead g.head b, body := some (bs.setIfInBounds 0 (openBlock b)) }) }

def calmFn (M : Ir.Module) (f : Ir.FnId) : Bool := ((M.body? f).getD #[]).toList.all fun b => b.insts.toList.all fun i => calm i.op

theorem calm_fn {M : Ir.Module} {f : Ir.FnId} (h : calmFn M f = true) {k : Nat} {b : Ir.Block} (hb : M.block? f k = some b)
    {i : Ir.Inst} (hi : i ∈ b.insts.toList) : calm i.op = true := by
  unfold calmFn at h
  unfold Ir.Module.block? at hb
  cases hd : M.body? f with
  | none => rw [hd] at hb; cases hb
  | some bs =>
    rw [hd] at h hb
    have hb : bs[k]? = some b := hb
    rw [← Array.getElem?_toList] at hb
    exact List.all_eq_true.mp (List.all_eq_true.mp h b (List.mem_of_getElem? hb)) i hi

def slotFn (M : Ir.Module) (f : Ir.FnId) : Option (Ir.Module × Ir.Block) :=
  match M.fn? f with
  | none => none
  | some g =>
    match g.body with
    | none => none
    | some bs =>
      match bs[0]? with
      | none => none
      | some b =>
        if (lead b).all (seatOk M.tab.types) && bs.toList.all (fun b => (termTargets b.term).all (fun t => t.blk != 0)) &&
          calmFn (openFn M f g bs b) f then some (openFn M f g bs b, b) else none

structure Opened (M M' : Ir.Module) (f : Ir.FnId) (g : Ir.Fn) (bs : Array Ir.Block) (b : Ir.Block) : Prop where
  tab : M'.tab = M.tab
  old : M.fn? f = some g
  body : g.body = some bs
  first : bs[0]? = some b
  new : M'.fn? f = some { g with head := openHead g.head b, body := some (bs.setIfInBounds 0 (openBlock b)) }
  seated : ∀ i ∈ lead b, seatOk M.tab.types i = true
  away : ∀ x ∈ bs.toList, ∀ t ∈ termTargets x.term, t.blk ≠ 0
  tame : calmFn M' f = true

theorem opened_of {M M' : Ir.Module} {f : Ir.FnId} {b : Ir.Block} (h : slotFn M f = some (M', b)) :
    ∃ g bs, Opened M M' f g bs b := by
  unfold slotFn at h
  split at h
  · cases h
  · rename_i g hg
    split at h
    · cases h
    · rename_i bs hbs
      split at h
      · cases h
      · rename_i x hx
        split at h
        · rename_i hk
          cases h
          simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hk
          have hlt : f < M.fns.size := by
            unfold Ir.Module.fn? at hg
            by_cases hl : f < M.fns.size
            · exact hl
            · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hl)] at hg; cases hg
          refine ⟨g, bs, rfl, hg, hbs, hx, ?_, hk.1.1, hk.1.2, hk.2⟩
          unfold openFn Ir.Module.fn?
          simp [hlt]
        · cases h

theorem after_lead {α : Type} (p : α → Bool) : ∀ (l : List α) (k : Nat), (l.dropWhile p)[k]? = l[k + (l.takeWhile p).length]?
  | [], _ => by simp
  | x :: l, k => by
    cases hx : p x with
    | true =>
      rw [List.dropWhile_cons_of_pos hx, List.takeWhile_cons_of_pos hx, after_lead p l k, List.length_cons, ← Nat.add_assoc,
        List.getElem?_cons_succ]
    | false => rw [List.dropWhile_cons_of_neg (by simp [hx]), List.takeWhile_cons_of_neg (by simp [hx])]; rfl

theorem in_lead {α : Type} (p : α → Bool) : ∀ (l : List α) (k : Nat), k < (l.takeWhile p).length → l[k]? = (l.takeWhile p)[k]?
  | [], _, h => by simp at h
  | x :: l, k, h => by
    cases hx : p x with
    | true =>
      rw [List.takeWhile_cons_of_pos hx] at h ⊢
      cases k with
      | zero => rfl
      | succ k =>
        rw [List.getElem?_cons_succ, List.getElem?_cons_succ]
        exact in_lead p l k (by simpa using h)
    | false => rw [List.takeWhile_cons_of_neg (by simp [hx])] at h; simp at h

def spot (n k pos : Nat) : Nat := if k = 0 then pos + n else pos

def wide (f : Ir.FnId) (n : Nat) (rs : List Ir.Region) (k pos : Nat) (e : Ir.Env) (m : Ir.Mem) : Ir.State :=
  ⟨[⟨f, k, spot n k pos, e, rs, .none⟩], m⟩

def shut (rs : List Ir.Region) : Ir.End → Ir.End
  | .ret v m => .ret v (m.close rs)
  | x => x

theorem close_none (m : Ir.Mem) : m.close [] = m := by
  show Ir.Mem.mk m.bytes (m.live.filter fun x => decide (x ∉ [])) m.thread = m
  rw [List.filter_eq_self.mpr fun x _ => decide_eq_true List.not_mem_nil]

namespace Opened

variable {M M' : Ir.Module} {f : Ir.FnId} {g : Ir.Fn} {bs : Array Ir.Block} {b : Ir.Block}

theorem block (H : Opened M M' f g bs b) (k : Nat) : M.block? f k = bs[k]? := by
  unfold Ir.Module.block? Ir.Module.body?
  rw [H.old]
  simp [H.body]

theorem block' (H : Opened M M' f g bs b) (k : Nat) : M'.block? f k = if k = 0 then some (openBlock b) else bs[k]? := by
  unfold Ir.Module.block? Ir.Module.body?
  rw [H.new]
  have h0 : 0 < bs.size := by
    by_cases hl : 0 < bs.size
    · exact hl
    · have := H.first
      rw [Array.getElem?_eq_none (Nat.le_of_not_lt hl)] at this; cases this
  show (bs.setIfInBounds 0 (openBlock b))[k]? = _
  rw [Array.getElem?_setIfInBounds]
  by_cases hk : k = 0
  · subst hk; simp [h0]
  · simp [hk, Ne.symm hk]

theorem same_block (H : Opened M M' f g bs b) (k pos : Nat) :
    (M.block? f k = none ∧ M'.block? f k = none) ∨
      ∃ x x', M.block? f k = some x ∧ M'.block? f k = some x' ∧ x'.term = x.term ∧
        x'.insts[pos]? = x.insts[spot (lead b).length k pos]? ∧ x ∈ bs.toList := by
  rw [H.block, H.block']
  by_cases hk : k = 0
  · subst hk
    refine .inr ⟨b, openBlock b, H.first, by simp, rfl, ?_, Array.mem_toList_iff.mpr (Array.mem_of_getElem? H.first)⟩
    unfold openBlock spot lead
    simp only [List.getElem?_toArray, ite_true]
    rw [after_lead, Array.getElem?_toList]
  · cases hb : bs[k]? with
    | none => exact .inl ⟨rfl, by simp [hk]⟩
    | some x =>
      exact .inr ⟨x, x, rfl, by simp [hk], rfl, by simp [spot, hk], Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)⟩

theorem jump (H : Opened M M' f g bs b) (F : Ir.Fixed) (rs : List Ir.Region) (k pos p : Nat) (e : Ir.Env) (m : Ir.Mem) {t : Ir.Target}
    (ht : t.blk ≠ 0) :
    (∃ k' pos' e' m', Ir.jump F M' ⟨f, k, pos, e, [], .none⟩ [] m t = .next (one f k' pos' e' m') ∧
      Ir.jump F M ⟨f, k, p, e, rs, .none⟩ [] m t = .next (wide f (lead b).length rs k' pos' e' m')) ∨
    ∃ x, Ir.jump F M' ⟨f, k, pos, e, [], .none⟩ [] m t = .fin x ∧ Ir.jump F M ⟨f, k, p, e, rs, .none⟩ [] m t = .fin (shut rs x) := by
  unfold Ir.jump
  dsimp only
  rw [H.block, H.block', ite_eq_right ht, H.tab]
  cases bs[t.blk]? with
  | none => exact .inr ⟨_, rfl, rfl⟩
  | some x =>
    refine .inl ⟨t.blk, 0, _, m, rfl, ?_⟩
    unfold wide spot
    rw [ite_eq_right ht]

theorem step (H : Opened M M' f g bs b) (F : Ir.Fixed) (c : Ir.Choice) (rs : List Ir.Region) (k pos : Nat) (e : Ir.Env) (m : Ir.Mem) :
    (∃ k' pos' e' m', Ir.step F M' c (one f k pos e m) = .next (one f k' pos' e' m') ∧
      Ir.step F M c (wide f (lead b).length rs k pos e m) = .next (wide f (lead b).length rs k' pos' e' m')) ∨
    ∃ x, Ir.step F M' c (one f k pos e m) = .fin x ∧
      Ir.step F M c (wide f (lead b).length rs k pos e m) = .fin (shut rs x) := by
  unfold Ir.step one wide
  dsimp only
  rcases H.same_block k pos with ⟨h1, h2⟩ | ⟨x, x', h1, h2, ht, hi, hx⟩
  · rw [h1, h2]
    exact .inr ⟨_, rfl, rfl⟩
  · rw [h1, h2]
    dsimp only
    rw [hi, ht]
    cases hp : x.insts[spot (lead b).length k pos]? with
    | some i =>
      dsimp only
      rw [hp] at hi
      have T := calm_fn H.tame h2 (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hi))
      have A := calm_acts (F := F) (B := M.tab) (m := m) (fill := c.fill) (ty := i.ty) (tys := i.tys)
        (as := i.args.map (Ir.opnd F M.tab e)) T
      unfold Ir.stepInst
      rw [ite_eq_right A.2.2, ite_eq_right A.2.2, H.tab]
      dsimp only
      cases h : Ir.act F M.tab m c.fill i.op i.ty i.tys (i.args.map (Ir.opnd F M.tab e)) with
      | val v m1 =>
        refine .inl ⟨k, pos + 1, _, m1, rfl, ?_⟩
        unfold Ir.stepAct Ir.Frame.after spot
        dsimp only
        by_cases hk : k = 0
        · rw [ite_eq_left hk, ite_eq_left hk, Nat.add_right_comm]
        · rw [ite_eq_right hk, ite_eq_right hk]
      | trap q => exact .inr ⟨_, rfl, rfl⟩
      | wrong w => exact .inr ⟨_, rfl, rfl⟩
      | call q as st => exact absurd h (A.1 q as st)
      | ask o as => exact absurd h (A.2.1 o as)
    | none =>
      dsimp only
      have hw := H.away x hx
      cases hq : x.term with
      | br t => exact H.jump F rs k pos _ e m (hw t (by rw [hq]; exact List.mem_cons_self))
      | cbr q t s =>
        unfold Ir.stepTerm
        dsimp only
        rw [H.tab]
        refine H.jump F rs k pos _ e m ?_
        split
        · exact hw t (by rw [hq]; exact List.mem_cons_self)
        · exact hw s (by rw [hq]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      | switch q cs d =>
        unfold Ir.stepTerm
        dsimp only
        rw [H.tab]
        exact H.jump F rs k pos _ e m (hw _ (by rw [hq]; exact find_mem cs _ d))
      | ret o =>
        refine .inr ⟨_, rfl, ?_⟩
        unfold Ir.stepTerm shut
        dsimp only
        rw [H.tab, close_none]
      | unreachable => exact .inr ⟨_, rfl, rfl⟩

theorem loaded (H : Opened M M' f g bs b) (rs : List Ir.Region) (k pos : Nat) (e : Ir.Env) (m : Ir.Mem) :
    AllLoadedBytesInit M (wide f (lead b).length rs k pos e m) = AllLoadedBytesInit M' (one f k pos e m) := by
  unfold AllLoadedBytesInit one wide
  dsimp only
  rcases H.same_block k pos with ⟨h1, h2⟩ | ⟨x, x', h1, h2, _, hi, _⟩
  · rw [h1, h2]
  · rw [h1, h2]
    dsimp only
    rw [hi, H.tab]

theorem next (H : Opened M M' f g bs b) {W : Ir.World} {rs : List Ir.Region} {k pos : Nat} {e : Ir.Env} {m : Ir.Mem} {t : Ir.State}
    (h : IrStepInit W M (wide f (lead b).length rs k pos e m) t) :
    ∃ k' pos' e' m', t = wide f (lead b).length rs k' pos' e' m' ∧ IrStepInit W M' (one f k pos e m) (one f k' pos' e' m') := by
  obtain ⟨hl, c, hst⟩ := h
  rcases H.step W.toFixed c rs k pos e m with ⟨k', pos', e', m', h1, h2⟩ | ⟨x, _, h2⟩
  · rw [hst] at h2
    cases h2
    exact ⟨k', pos', e', m', rfl, H.loaded rs k pos e m ▸ hl, c, h1⟩
  · rw [hst] at h2; cases h2

theorem endsAt (H : Opened M M' f g bs b) {W : Ir.World} {rs : List Ir.Region} {k pos : Nat} {e : Ir.Env} {m : Ir.Mem} {y : Ir.End}
    (h : IrEndsInit W M (wide f (lead b).length rs k pos e m) y) : ∃ x, y = shut rs x ∧ IrEndsInit W M' (one f k pos e m) x := by
  obtain ⟨t, c, hr, hl, hst⟩ := h
  generalize hs : wide f (lead b).length rs k pos e m = s at hr
  induction hr generalizing k pos e m with
  | here s =>
    subst hs
    rcases H.step W.toFixed c rs k pos e m with ⟨k', pos', e', m', _, h2⟩ | ⟨x, h1, h2⟩
    · rw [hst] at h2; cases h2
    · rw [hst] at h2
      cases h2
      exact ⟨x, rfl, _, c, .here _, H.loaded rs k pos e m ▸ hl, h1⟩
  | more hs1 _ ih =>
    subst hs
    obtain ⟨k', pos', e', m', rfl, h1⟩ := H.next hs1
    obtain ⟨x, hx, u, c', hr', hl', hst'⟩ := ih hl hst rfl
    exact ⟨x, hx, u, c', .more h1 hr', hl', hst'⟩

theorem foreverAt (H : Opened M M' f g bs b) {W : Ir.World} {rs : List Ir.Region} {k pos : Nat} {e : Ir.Env} {m : Ir.Mem}
    (h : IrForeverInit W M (wide f (lead b).length rs k pos e m)) : IrForeverInit W M' (one f k pos e m) := by
  obtain ⟨r, h0, hr⟩ := h
  let P : Nat → Type := fun n => {q : Nat × Nat × Ir.Env × Ir.Mem // r n = wide f (lead b).length rs q.1 q.2.1 q.2.2.1 q.2.2.2}
  have step1 : ∀ n (q : P n), ∃ q' : P (n + 1), IrStepInit W M' (one f q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2)
      (one f q'.1.1 q'.1.2.1 q'.1.2.2.1 q'.1.2.2.2) := by
    intro n q
    obtain ⟨k', pos', e', m', h1, h2⟩ := H.next (q.2 ▸ hr n)
    exact ⟨⟨(k', pos', e', m'), h1⟩, h2⟩
  let q : ∀ n, P n := fun n => Nat.rec ⟨(k, pos, e, m), h0⟩ (fun n q => Classical.choose (step1 n q)) n
  exact ⟨fun n => one f (q n).1.1 (q n).1.2.1 (q n).1.2.2.1 (q n).1.2.2.2, rfl, fun n => Classical.choose_spec (step1 n (q n))⟩

theorem prev (H : Opened M M' f g bs b) {W : Ir.World} (rs : List Ir.Region) {k pos : Nat} {e : Ir.Env} {m : Ir.Mem} {t : Ir.State}
    {tr : List Ir.Event} (h : Ir.Step W M' (one f k pos e m) tr t) (htr : tr = []) :
    ∃ k' pos' e' m', t = one f k' pos' e' m' ∧
      Ir.Step W M (wide f (lead b).length rs k pos e m) [] (wide f (lead b).length rs k' pos' e' m') := by
  cases h with
  | outside _ _ => cases htr
  | @silent c _ _ hst =>
    rcases H.step W.toFixed c rs k pos e m with ⟨k', pos', e', m', h1, h2⟩ | ⟨x, h1, _⟩
    · rw [hst] at h1
      cases h1
      exact ⟨k', pos', e', m', rfl, .silent h2⟩
    · rw [hst] at h1; cases h1

theorem endsBack (H : Opened M M' f g bs b) {W : Ir.World} (rs : List Ir.Region) {k pos : Nat} {e : Ir.Env} {m : Ir.Mem} {x : Ir.End}
    (h : Ir.Ends W M' (one f k pos e m) [] x) : Ir.Ends W M (wide f (lead b).length rs k pos e m) [] (shut rs x) := by
  obtain ⟨t, c, hr, hst⟩ := h
  generalize htr : ([] : List Ir.Event) = tr at hr
  generalize hs : one f k pos e m = s at hr
  induction hr generalizing k pos e m with
  | here s =>
    subst hs
    rcases H.step W.toFixed c rs k pos e m with ⟨k', pos', e', m', h1, _⟩ | ⟨y, h1, h2⟩
    · rw [hst] at h1; cases h1
    · rw [hst] at h1
      cases h1
      exact ⟨_, c, .here _, h2⟩
  | more hs1 _ ih =>
    subst hs
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp htr.symm
    subst h1; subst h2
    obtain ⟨k', pos', e', m', rfl, h4⟩ := H.prev rs hs1 rfl
    obtain ⟨u, c', hr', hst'⟩ := ih hst rfl rfl
    exact ⟨u, c', .more h4 hr', hst'⟩

theorem foreverBack (H : Opened M M' f g bs b) {W : Ir.World} (rs : List Ir.Region) {k pos : Nat} {e : Ir.Env} {m : Ir.Mem}
    (h : Ir.Forever W M' (one f k pos e m)) : Ir.Forever W M (wide f (lead b).length rs k pos e m) := by
  obtain ⟨r, h0, hr⟩ := h
  let P : Nat → Type := fun n => {q : Nat × Nat × Ir.Env × Ir.Mem // r n = one f q.1 q.2.1 q.2.2.1 q.2.2.2}
  have step1 : ∀ n (q : P n), ∃ q' : P (n + 1), Ir.Step W M (wide f (lead b).length rs q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2) []
      (wide f (lead b).length rs q'.1.1 q'.1.2.1 q'.1.2.2.1 q'.1.2.2.2) := by
    intro n q
    obtain ⟨k', pos', e', m', h1, h2⟩ := H.prev rs (q.2 ▸ hr n) rfl
    exact ⟨⟨(k', pos', e', m'), h1⟩, h2⟩
  let q : ∀ n, P n := fun n => Nat.rec ⟨(k, pos, e, m), h0⟩ (fun n q => Classical.choose (step1 n q)) n
  exact ⟨fun n => wide f (lead b).length rs (q n).1.1 (q n).1.2.1 (q n).1.2.2.1 (q n).1.2.2.2, rfl,
    fun n => Classical.choose_spec (step1 n (q n))⟩

theorem runsBack (H : Opened M M' f g bs b) {W : Ir.World} (rs : List Ir.Region) {k pos : Nat} {e : Ir.Env} {m : Ir.Mem} {t : Ir.State}
    (h : IrRunsInit W M' (one f k pos e m) t) : ∃ k' pos' e' m', t = one f k' pos' e' m' ∧
      IrRunsInit W M (wide f (lead b).length rs k pos e m) (wide f (lead b).length rs k' pos' e' m') := by
  generalize hs : one f k pos e m = s at h
  induction h generalizing k pos e m with
  | here s => exact ⟨k, pos, e, m, hs.symm, .here _⟩
  | more hs1 _ ih =>
    subst hs
    obtain ⟨hl, c, hst⟩ := hs1
    rcases H.step W.toFixed c rs k pos e m with ⟨k', pos', e', m', h1, h2⟩ | ⟨x, h1, _⟩
    · rw [hst] at h1
      cases h1
      obtain ⟨k2, pos2, e2, m2, h3, h4⟩ := ih rfl
      exact ⟨k2, pos2, e2, m2, h3, .more ⟨H.loaded rs k pos e m ▸ hl, c, h2⟩ h4⟩
    · rw [hst] at h1; cases h1

end Opened

structure Same (W : Ir.World) (M : Ir.Module) (s t : Ir.State) : Prop where
  ends : ∀ y, IrEndsInit W M s y → IrEndsInit W M t y
  forever : IrForeverInit W M s → IrForeverInit W M t
  back : ∀ y, Ir.Ends W M t [] y → Ir.Ends W M s [] y
  backForever : Ir.Forever W M t → Ir.Forever W M s
  runs : ∀ u, IrRunsInit W M t u → IrRunsInit W M s u

theorem Same.refl {W : Ir.World} {M : Ir.Module} (s : Ir.State) : Same W M s s :=
  ⟨fun _ h => h, id, fun _ h => h, id, fun _ h => h⟩

theorem Same.trans {W : Ir.World} {M : Ir.Module} {s t u : Ir.State} (h : Same W M s t) (k : Same W M t u) : Same W M s u :=
  ⟨fun y x => k.ends y (h.ends y x), fun x => k.forever (h.forever x), fun y x => h.back y (k.back y x),
    fun x => h.backForever (k.backForever x), fun y x => h.runs y (k.runs y x)⟩

theorem same_step {W : Ir.World} {M : Ir.Module} {s t : Ir.State} (hl : AllLoadedBytesInit M s)
    (h : ∀ c, Ir.step W.toFixed M c s = .next t) : Same W M s t := by
  have c0 : Ir.Choice := ⟨false, [], fun _ => 0⟩
  refine ⟨fun y hy => ?_, fun hy => ?_, fun y hy => ?_, fun hy => ?_, fun u hu => .more ⟨hl, c0, h c0⟩ hu⟩
  · obtain ⟨u, c, hr, hl', hst⟩ := hy
    cases hr with
    | here _ => rw [h c] at hst; cases hst
    | more h1 h2 =>
      obtain ⟨_, c', h3⟩ := h1
      rw [h c'] at h3
      cases h3
      exact ⟨u, c, h2, hl', hst⟩
  · obtain ⟨r, h0, hr⟩ := hy
    refine ⟨fun n => r (n + 1), ?_, fun n => hr (n + 1)⟩
    obtain ⟨_, c', h3⟩ := hr 0
    rw [h0, h c'] at h3
    cases h3
    rfl
  · obtain ⟨u, c, hr, hst⟩ := hy
    exact ⟨u, c, .more (.silent (h c0)) hr, hst⟩
  · obtain ⟨r, h0, hr⟩ := hy
    refine ⟨fun n => match n with | 0 => s | n + 1 => r n, rfl, fun n => ?_⟩
    cases n with
    | zero => show Ir.Step W M s [] (r 0); rw [h0]; exact .silent (h c0)
    | succ n => exact hr n

namespace Opened

variable {M M' : Ir.Module} {f : Ir.FnId} {g : Ir.Fn} {bs : Array Ir.Block} {b : Ir.Block}

theorem sit (H : Opened M M' f g bs b) (W : Ir.World) (rs : List Ir.Region) (m : Ir.Mem) : ∀ (suf pre : List Ir.Inst) (qs : List Ir.Region)
    (e : Ir.Env), lead b = pre ++ suf → (∀ j, rs[pre.length + j]? = qs[j]?) → qs.length = suf.length →
    Same W M ⟨[⟨f, 0, pre.length, e, rs, .none⟩], m⟩
      ⟨[⟨f, 0, (lead b).length, Ir.bind (suf.map seat) (qs.map fun r => .addr r.base) e, rs, .none⟩], m⟩
  | [], pre, qs, e, hl, _, _ => by
    rw [hl, List.append_nil]
    exact .refl _
  | i :: suf, pre, [], e, _, _, hn => by simp at hn
  | i :: suf, pre, q :: qs, e, hl, hq, hn => by
    have hi : (lead b)[pre.length]? = some i := by rw [hl]; simp
    have hlt := (List.getElem?_eq_some_iff.mp hi).1
    have hi' : b.insts[pre.length]? = some i := by
      rw [← Array.getElem?_toList, in_lead _ _ _ hlt]; exact hi
    have hop : i.op = .slot := by
      have := List.all_takeWhile (p := fun i : Ir.Inst => i.op == .slot) (l := b.insts.toList)
      have := List.all_eq_true.mp this i (List.mem_of_getElem? hi)
      simpa using this
    have hs := H.seated i (List.mem_of_getElem? hi)
    unfold seatOk at hs
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hs
    obtain ⟨⟨⟨v, hv⟩, _⟩, _⟩ := hs
    have hr : rs[pre.length]? = some q := by simpa using hq 0
    have hb : M.block? f 0 = some b := by rw [H.block]; exact H.first
    refine (same_step (t := ⟨[⟨f, 0, pre.length + 1, e.insert v (.addr q.base), rs, .none⟩], m⟩) ?_ fun c => ?_).trans ?_
    · unfold AllLoadedBytesInit
      dsimp only
      rw [hb]
      dsimp only
      rw [hi']
      dsimp only
      rw [hop]
      trivial
    · unfold Ir.step
      dsimp only
      rw [hb]
      dsimp only
      rw [hi']
      dsimp only
      unfold Ir.stepInst
      rw [ite_eq_left hop]
      dsimp only
      rw [hr, hv]
      rfl
    · have := H.sit W rs m suf (pre ++ [i]) qs (e.insert v (.addr q.base)) (by rw [hl]; simp)
        (fun j => by
          have := hq (j + 1)
          rw [List.getElem?_cons_succ] at this
          rw [← this, List.length_append]
          congr 1
          simp only [List.length_cons, List.length_nil]
          omega) (by simpa using hn)
      rw [List.length_append] at this
      rw [List.map_cons, List.map_cons, bind_cons]
      have hv' : (seat i).1 = v := by unfold seat; rw [hv]; rfl
      rw [hv']
      exact this

theorem start (H : Opened M M' f g bs b) (W : Ir.World) {args : List Ir.Val} (rs : List Ir.Region) (m : Ir.Mem)
    (ha : args.length = b.params.length) (hr : rs.length = (lead b).length) :
    Same W M ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, rs, .none⟩], m⟩
      (wide f (lead b).length rs 0 0 (Ir.bind (openBlock b).params (args ++ rs.map fun r => .addr r.base) ∅) m) := by
  have := H.sit W rs m (lead b) [] rs (Ir.bind b.params args ∅) rfl (fun j => by simp) hr
  unfold wide spot openBlock seats
  rw [ite_eq_left rfl, Nat.zero_add, bind_append _ _ _ _ _ ha]
  exact this

theorem head_new (H : Opened M M' f g bs b) : M'.head? f = (M.head? f).map (openHead · b) := by
  unfold Ir.Module.head?
  rw [H.old, H.new]; rfl

theorem first_old (H : Opened M M' f g bs b) : M.block? f 0 = some b := by rw [H.block]; exact H.first

theorem first_new (H : Opened M M' f g bs b) : M'.block? f 0 = some (openBlock b) := by rw [H.block']; rfl

theorem no_slots (H : Opened M M' f g bs b) : Ir.slotLays M'.tab.types (openBlock b) = [] := by
  unfold Ir.slotLays
  have : (openBlock b).insts.toList.takeWhile (·.op == .slot) = [] := by
    cases hl : (openBlock b).insts.toList with
    | nil => rfl
    | cons i l =>
      have T := calm_fn H.tame H.first_new (i := i) (by rw [hl]; exact List.mem_cons_self)
      have A := calm_acts (F := ⟨fun _ => 0#64, fun _ => none, fun _ => 0#64, fun _ => 0#64, fun _ => 0#64, fun _ _ _ _ => 0, fun _ _ _ => none, fun _ _ _ _ => 0, Ir.Axis.probe⟩) (B := M.tab) (m := Ir.Mem.empty) (fill := fun _ => 0) (ty := none) (tys := [])
        (as := []) T
      exact List.takeWhile_cons_of_neg (by simpa using A.2.2)
  rw [this]
  rfl

end Opened

theorem start_of {M : Ir.Module} {f : Ir.FnId} {b : Ir.Block} {args : List Ir.Val} {m0 : Ir.Mem} {rs : List Ir.Region}
    (hb : M.block? f 0 = some b) (ha : args.length = b.params.length) {ch : Ir.Choice}
    (hp : Ir.place (Ir.slotLays M.tab.types b) ch.slots m0.live = some rs) :
    Ir.start M ch f args m0 = some ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, rs, .none⟩], m0.open rs⟩ := by
  unfold Ir.start Ir.enter
  rw [hb]
  dsimp only
  rw [ite_eq_right (by omega), hp]

structure Slotted (W : Ir.World) (M M' : Ir.Module) (f : Ir.FnId) (b : Ir.Block) : Prop where
  tab : M'.tab = M.tab
  old : M.block? f 0 = some b
  new : M'.block? f 0 = some (openBlock b)
  head : M'.head? f = (M.head? f).map (openHead · b)
  none : Ir.slotLays M'.tab.types (openBlock b) = []
  seated : ∀ i ∈ lead b, seatOk M.tab.types i = true
  tame : calmFn M' f = true
  ends : ∀ (args : List Ir.Val) (rs : List Ir.Region) (m : Ir.Mem) (y : Ir.End), args.length = b.params.length → rs.length = (lead b).length →
    IrEndsInit W M ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, rs, .none⟩], m⟩ y →
    ∃ x, y = shut rs x ∧ IrEndsInit W M' (initLeafIrState M' f (args ++ rs.map fun r => .addr r.base) m) x
  forever : ∀ (args : List Ir.Val) (rs : List Ir.Region) (m : Ir.Mem), args.length = b.params.length → rs.length = (lead b).length →
    IrForeverInit W M ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, rs, .none⟩], m⟩ →
    IrForeverInit W M' (initLeafIrState M' f (args ++ rs.map fun r => .addr r.base) m)
  back : ∀ (args : List Ir.Val) (rs : List Ir.Region) (m : Ir.Mem) (x : Ir.End), args.length = b.params.length → rs.length = (lead b).length →
    Ir.Ends W M' (initLeafIrState M' f (args ++ rs.map fun r => .addr r.base) m) [] x →
    Ir.Ends W M ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, rs, .none⟩], m⟩ [] (shut rs x)
  backForever : ∀ (args : List Ir.Val) (rs : List Ir.Region) (m : Ir.Mem), args.length = b.params.length → rs.length = (lead b).length →
    Ir.Forever W M' (initLeafIrState M' f (args ++ rs.map fun r => .addr r.base) m) →
    Ir.Forever W M ⟨[⟨f, 0, 0, Ir.bind b.params args ∅, rs, .none⟩], m⟩

theorem slot_goal (W : Ir.World) {M M' : Ir.Module} {f : Ir.FnId} {b : Ir.Block} (h : slotFn M f = some (M', b)) : Slotted W M M' f b := by
  obtain ⟨g, bs, H⟩ := opened_of h
  refine ⟨H.tab, H.first_old, H.first_new, H.head_new, H.no_slots, H.seated, H.tame, fun args rs m y ha hr hy => ?_,
    fun args rs m ha hr hy => ?_, fun args rs m x ha hr hy => ?_, fun args rs m ha hr hy => ?_⟩
  · rw [init_one H.first_new]
    exact H.endsAt ((H.start W rs m ha hr).ends y hy)
  · rw [init_one H.first_new]
    exact H.foreverAt ((H.start W rs m ha hr).forever hy)
  · rw [init_one H.first_new] at hy
    exact (H.start W rs m ha hr).back _ (H.endsBack rs hy)
  · rw [init_one H.first_new] at hy
    exact (H.start W rs m ha hr).backForever (H.foreverBack rs hy)

end Leaf.SlotFn

import IrElide.Stray
import IrWf.Pair
set_option autoImplicit false

namespace Ir.Gate.Sole

def enters (G : FnId → Bool) (M : Module) (i : Inst) : Bool :=
  match i.op with
  | .call q => G q
  | .cpuInit => M.tab.init.all G
  | .callInd | .callOnStack => (List.range M.fns.size).all G
  | _ => true

def stays (G : FnId → Bool) (M : Module) (g : FnId) : Bool :=
  match M.body? g with
  | some bs => bs.all fun b => b.insts.all (enters G M)
  | none => true

def Closed (G : FnId → Bool) (M : Module) : Prop := ∀ g, G g = true → stays G M g = true

structure Alike (G : FnId → Bool) (M N : Module) : Prop where
  tab : M.tab = N.tab
  size : M.fns.size = N.fns.size
  head : ∀ g, G g = true → M.head? g = N.head? g
  body : ∀ g, G g = true → M.body? g = N.body? g

section
variable {G : FnId → Bool} {M N : Module} {F : Fixed}

theorem Alike.symm (h : Alike G M N) : Alike G N M := ⟨h.tab.symm, h.size.symm, fun g k => (h.head g k).symm, fun g k => (h.body g k).symm⟩

theorem Closed.inst (h : Closed G M) {g : FnId} (hg : G g = true) {b : Bid} {k : Block} (hb : M.block? g b = some k) {p : Nat} {i : Inst} (hi : k.insts[p]? = some i) :
    enters G M i = true := by
  obtain ⟨bs, h1, h2⟩ := Option.bind_eq_some_iff.mp hb
  have := h g hg
  unfold stays at this
  rw [h1] at this
  have := Array.all_eq_true_iff_forall_mem.mp this _ (Array.mem_of_getElem? h2)
  exact Array.all_eq_true_iff_forall_mem.mp this _ (Array.mem_of_getElem? hi)

theorem target {m : Mem} {fill : Raw} {i : Inst} {as bs : List Val} {q : FnId} {st : Bool} (h : enters G M i = true)
    (a : act F M.tab m fill i.op i.ty i.tys as = .call q bs st) : G q = true ∨ M.fns.size ≤ q := by
  have all : (List.range M.fns.size).all G = true → G q = true ∨ M.fns.size ≤ q := fun k => by
    by_cases l : q < M.fns.size
    · exact .inl (List.all_eq_true.mp k q (List.mem_range.mpr l))
    · exact .inr (Nat.le_of_not_lt l)
  cases t : Elide.Trial.turns i.op with
  | false =>
    have := Elide.Trial.act_straight a t
    unfold enters at h
    rw [this] at h
    exact .inl h
  | true =>
    unfold enters at h
    cases e : i.op <;> rw [e] at t h a <;> first | cases t | skip
    · exact all h
    · left
      unfold act at a
      dsimp only at a
      split at a
      · unfold Fixed.lanes at a
        dsimp only at a
        split at a <;> cases a
      · cases hi : M.tab.init with
        | none => rw [hi] at a; cases a
        | some f => rw [hi] at a h; cases a; simpa using h
    · exact all h

theorem Alike.at_ (h : Alike G M N) {q : FnId} (k : G q = true ∨ M.fns.size ≤ q) : M.head? q = N.head? q ∧ M.body? q = N.body? q := by
  rcases k with k | k
  · exact ⟨h.head q k, h.body q k⟩
  · have a := Pair.past k
    have b := Pair.past (M := N) (h.size ▸ k)
    exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩

theorem fn_same {q : FnId} (h : M.head? q = N.head? q) (b : M.body? q = N.body? q) :
    (M.fn? q = none ∧ N.fn? q = none) ∨ ∃ x y, M.fn? q = some x ∧ N.fn? q = some y ∧ x.head = y.head ∧ x.body = y.body := by
  simp only [Module.head?, Module.body?] at h b
  cases hx : M.fn? q with
  | none =>
    cases hy : N.fn? q with
    | none => exact .inl ⟨rfl, rfl⟩
    | some y => rw [hx, hy] at h; cases h
  | some x =>
    cases hy : N.fn? q with
    | none => rw [hx, hy] at h; cases h
    | some y =>
      rw [hx, hy] at h b
      simp only [Option.map_some, Option.some.injEq, Option.bind_some] at h b
      exact .inr ⟨x, y, rfl, rfl, h, b⟩

theorem block_same {q : FnId} (b : M.body? q = N.body? q) (k : Bid) : M.block? q k = N.block? q k := by simp only [Module.block?, b]

theorem enter_same {q : FnId} (tab : M.tab = N.tab) (b : M.body? q = N.body? q) (c : Choice) (as : List Val) (d : Dest) (m : Mem) : enter M c q as d m = enter N c q as d m := by
  unfold enter
  rw [block_same b, tab]

def Inside (G : FnId → Bool) (s : State) : Prop := ∀ f ∈ s.frames, G f.fn = true

def Stays (G : FnId → Bool) : Out → Prop
  | .next t => Inside G t
  | .ask _ _ k => ∀ r m, Inside G (k r m)
  | _ => True

theorem enter_in {q : FnId} {c : Choice} {as : List Val} {d : Dest} {m m' : Mem} {fr : Frame} (h : enter M c q as d m = .go fr m') : fr.fn = q := by
  obtain ⟨_, _, _, _, e, _⟩ := enter_go h
  rw [e]

theorem jump_same (al : Alike G M N) {f : Frame} {fs : List Frame} {n : Mem} (hf : G f.fn = true) (hs : ∀ g ∈ fs, G g.fn = true) (t : Target) :
    jump F M f fs n t = jump F N f fs n t ∧ Stays G (jump F M f fs n t) := by
  unfold jump
  rw [block_same (al.body _ hf), al.tab]
  refine ⟨rfl, ?_⟩
  split
  · trivial
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hf
    · exact hs g hg

theorem act_same (al : Alike G M N) {f : Frame} {fs : List Frame} {n : Mem} {c : Choice} {i : Inst} (hf : G f.fn = true) (hs : ∀ g ∈ fs, G g.fn = true) {a : Act}
    (h : ∀ q bs st, a = .call q bs st → G q = true ∨ M.fns.size ≤ q) : stepAct M c f fs n i a = stepAct N c f fs n i a ∧ Stays G (stepAct M c f fs n i a) := by
  have here : ∀ d v m, Inside G ⟨f.after d v :: fs, m⟩ := fun d v m g hg => by
    rcases List.mem_cons.mp hg with rfl | hg
    · exact hf
    · exact hs g hg
  cases a with
  | val v m => exact ⟨rfl, here _ _ _⟩
  | trap => exact ⟨rfl, trivial⟩
  | wrong => exact ⟨rfl, trivial⟩
  | ask o as => exact ⟨by simp only [stepAct, al.tab], fun _ _ => here _ _ _⟩
  | call q as st =>
    have k := h q as st rfl
    obtain ⟨k1, k2⟩ := al.at_ k
    simp only [stepAct]
    split
    · exact ⟨rfl, trivial⟩
    rcases fn_same k1 k2 with ⟨e1, e2⟩ | ⟨x, y, e1, e2, e3, e4⟩
    · rw [e1, e2]; exact ⟨rfl, trivial⟩
    rw [e1, e2]
    dsimp only
    rw [← e3, ← e4]
    cases hb : x.body with
    | none => exact ⟨by simp only [al.tab], fun _ _ => here _ _ _⟩
    | some bs =>
      dsimp only
      rw [enter_same al.tab k2, al.tab]
      refine ⟨rfl, ?_⟩
      split
      · split
        · rename_i fr m' e
          intro g hg
          rcases List.mem_cons.mp hg with rfl | hg
          · rw [enter_in e]
            refine k.resolve_right fun l => ?_
            have := (Pair.past l).2
            rw [Module.body?, e1] at this
            simp [hb] at this
          · exact here none none n g hg
        · trivial
        · trivial
      · trivial

theorem step_same (al : Alike G M N) (cl : Closed G M) {s : State} (hs : Inside G s) (c : Choice) :
    step F M c s = step F N c s ∧ Stays G (step F M c s) := by
  obtain ⟨fs, n⟩ := s
  cases fs with
  | nil => exact ⟨rfl, trivial⟩
  | cons f fs =>
    have hf := hs f (by simp)
    have rest : ∀ g ∈ fs, G g.fn = true := fun g hg => hs g (by simp [hg])
    simp only [step]
    rw [← block_same (al.body _ hf)]
    cases hb : M.block? f.fn f.blk with
    | none => exact ⟨rfl, trivial⟩
    | some b =>
      dsimp only
      cases hi : b.insts[f.pos]? with
      | some i =>
        dsimp only
        unfold stepInst
        split
        · split
          · refine ⟨rfl, fun g hg => ?_⟩
            rcases List.mem_cons.mp hg with rfl | hg
            · exact hf
            · exact rest g hg
          · exact ⟨rfl, trivial⟩
        · rw [← al.tab]
          exact act_same al hf rest fun q bs st e => target (cl.inst hf hb hi) e
      | none =>
        dsimp only
        unfold stepTerm
        rw [← al.tab]
        cases b.term with
        | br t => exact jump_same al hf rest t
        | cbr v t u => exact jump_same al hf rest _
        | switch v cs d => exact jump_same al hf rest _
        | unreachable => exact ⟨rfl, trivial⟩
        | ret o =>
          dsimp only
          cases fs with
          | nil => exact ⟨rfl, trivial⟩
          | cons g tl =>
            refine ⟨rfl, fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx
            · exact rest g (by simp)
            · exact rest x (by simp [hx])

variable {W : World}

theorem move_step (al : Alike G M N) (cl : Closed G M) {s t : State} {tr : List Event} (hs : Inside G s) (h : Step W M s tr t) : Step W N s tr t ∧ Inside G t := by
  cases h with
  | silent e =>
    obtain ⟨h1, h2⟩ := step_same (F := W.toFixed) al cl hs _
    rw [e] at h1 h2
    exact ⟨.silent h1.symm, h2⟩
  | outside e w =>
    obtain ⟨h1, h2⟩ := step_same (F := W.toFixed) al cl hs _
    rw [e] at h1 h2
    exact ⟨.outside h1.symm w, h2 _ _⟩

theorem move_runs (al : Alike G M N) (cl : Closed G M) {s t : State} {tr : List Event} (hs : Inside G s) (h : Runs W M s tr t) : Runs W N s tr t ∧ Inside G t := by
  induction h with
  | here => exact ⟨.here _, hs⟩
  | more a _ ih =>
    obtain ⟨h1, h2⟩ := move_step al cl hs a
    obtain ⟨h3, h4⟩ := ih h2
    exact ⟨.more h1 h3, h4⟩

theorem move_follows (al : Alike G M N) (cl : Closed G M) {s : State} (hs : Inside G s) : Follows W N s M s where
  ends tr e he := by
    obtain ⟨t, c, h1, h2⟩ := he
    obtain ⟨h3, h4⟩ := move_runs al cl hs h1
    exact .inl ⟨e, ⟨t, c, h3, (step_same al cl h4 c).1 ▸ h2⟩, .refl e⟩
  part tr t h := .inl ⟨t, (move_runs al cl hs h).1⟩
  asks tr o as m h := by
    obtain ⟨t, c, k, h1, h2, h3⟩ := h
    obtain ⟨h4, h5⟩ := move_runs al cl hs h1
    exact .inl ⟨m, ⟨t, c, k, h4, (step_same al cl h5 c).1 ▸ h2, h3⟩, .refl m⟩
  loops tr t h k := by
    obtain ⟨h1, h2⟩ := move_runs al cl hs h
    obtain ⟨f, f0, hf⟩ := k
    have all : ∀ i, Inside G (f i) := fun i => by
      induction i with
      | zero => exact f0 ▸ h2
      | succ i ih => exact (move_step al cl ih (hf i)).2
    exact .inl ⟨t, h1, f, f0, fun i => (move_step al cl (all i) (hf i)).1⟩
  streams es h := by
    obtain ⟨f, f0, hf⟩ := h
    have all : ∀ i, Inside G (f i) := fun i => by
      induction i with
      | zero => exact f0 ▸ hs
      | succ i ih => exact (move_runs al cl ih (hf i)).2
    exact .inl ⟨f, f0, fun i => (move_runs al cl (all i) (hf i)).1⟩

theorem start_same (al : Alike G M N) {f : FnId} (hf : G f = true) (c : Choice) (as : List Val) (m : Mem) : start M c f as m = start N c f as m := by
  unfold start
  rw [enter_same al.tab (al.body f hf)]

theorem start_in {f : FnId} (hf : G f = true) {c : Choice} {as : List Val} {m : Mem} {t : State} (h : start M c f as m = some t) : Inside G t := by
  unfold start at h
  split at h
  · rename_i fr m' e
    cases h
    intro g hg
    cases List.mem_singleton.mp hg
    rw [enter_in e]
    exact hf
  · cases h

theorem alike_refines (al : Alike G M N) (cl : Closed G M) (W : World) : RefinesOn (fun g => G g = true) W N M where
  tab := al.tab.symm
  head _ _ p e := (al.head _ p).trans e
  starts _ as p _ := fun ⟨c, t, h⟩ => ⟨c, t, (start_same al p c as .empty).trans h⟩
  run _ as m c t p _ _ h := ⟨c, t, (start_same al p c as m) ▸ h, move_follows al cl (start_in p h)⟩

end

end Ir.Gate.Sole

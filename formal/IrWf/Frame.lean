import IrWf.Place
set_option autoImplicit false

namespace Ir.Wf

variable {M : Module} {r : Array Nat}

def owed : Dest → Option Vid | .none => none | .reg v | .status v => some v

def Awaits (T : Types) (N : Names) : Dest → Option Ty → Prop
  | .none, _ => True
  | .reg v, t => ∃ u, N.ty v = some u ∧ t = some u
  | .status v, _ => ∃ u, N.ty v = some u ∧ word T u = true

structure In (M : Module) (r : Array Nat) (fr : Frame) (d : Dest) (ret : Option Ty) where
  H : Home M r fr.fn
  k : Block
  live : H.D.depth fr.blk ≠ 0
  hk : H.bs[fr.blk]? = some k
  le : fr.pos ≤ k.insts.size
  slots : ∀ b, H.bs[0]? = some b → fr.slots.length = (slotLays M.tab.types b).length
  typed : ∀ (v : Vid) x t, fr.env[v]? = some x → H.N.ty v = some t → M.tab.types.ok t x
  bound : ∀ v, Seen H fr.blk (k.params.length + fr.pos) v → owed d ≠ some v → (fr.env[v]?).isSome = true
  waits : Awaits M.tab.types H.N d ret

theorem Home.block {f : FnId} (H : Home M r f) (b : Bid) : M.block? f b = H.bs[b]? := by
  unfold Module.block?; rw [H.body]; rfl

theorem defs_in {bs : Array Block} {v : Vid} {t : Ty} (h : (v, t) ∈ bs.toList.flatMap Block.defs) :
    ∃ (b : Nat) (k : Block), bs[b]? = some k ∧ (v, t) ∈ k.defs := by
  obtain ⟨k, hk, hd⟩ := List.mem_flatMap.mp h
  obtain ⟨b, hb, he⟩ := List.getElem_of_mem hk
  exact ⟨b, k, by rw [← he, ← Array.getElem?_toList, List.getElem?_eq_getElem hb], hd⟩

theorem Home.tyOf {f : FnId} (H : Home M r f) {v : Vid} {t : Ty} (h : M.tyOf f v = some t) : H.N.ty v = some t := by
  unfold Module.tyOf at h
  rw [H.body] at h
  obtain ⟨b, k, hk, hd⟩ := defs_in (lookup_mem h)
  exact Names.block_def (H.names b k hk).1 hd

variable {fr : Frame}

theorem In.code (I : In M r fr .none none) : block M r I.H.N I.H.D I.H.bs I.H.h.ret fr.blk I.k = .ok () :=
  I.H.code fr.blk I.k I.hk I.live

theorem In.closed (I : In M r fr .none none) : Wf.closed I.k = true := by
  have h := I.code
  unfold Wf.block at h
  rw [ite_eq_left (by simpa [Dom.reached] using I.live)] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i h2
      rw [say_bind, need_ok] at h2
      exact h2.1

theorem In.parts (I : In M r fr .none none) :
    body M r I.H.N I.H.D fr.blk I.k.params.length true 0 I.k.insts.toList = .ok () ∧
      seenAll I.H.N I.H.D fr.blk (I.k.params.length + I.k.insts.size) I.k.term.uses = true ∧
      term M.tab.types I.H.N I.H.bs I.H.h.ret I.k.term = .ok () := by
  have h := I.code
  unfold Wf.block at h
  rw [ite_eq_left (by simpa [Dom.reached] using I.live)] at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      rw [say_bind, say_bind, need_ok, need_ok] at h2
      exact ⟨h1, h2.2⟩

theorem In.inst (I : In M r fr .none none) {i : Inst} (hi : I.k.insts[fr.pos]? = some i) :
    seenAll I.H.N I.H.D fr.blk (I.k.params.length + fr.pos) (i.args.flatMap Opnd.uses) = true ∧ Wf.inst M r I.H.N i = .ok () ∧
      (i.op = .slot → fr.blk = 0 ∧ ∀ (j : Nat) x, j < fr.pos → I.k.insts[j]? = some x → x.op = .slot) := by
  have := body_get I.parts.1 (q := fr.pos) (i := i) (by simpa using hi)
  rw [Nat.zero_add] at this
  exact ⟨this.1, this.2.1, fun e => ⟨(this.2.2 e).2.1, fun j x hj hx => (this.2.2 e).2.2 j x hj (by simpa using hx)⟩⟩

theorem In.has (I : In M r fr .none none) {n : Nat} {vs : List Vid} (hn : n = I.k.params.length + fr.pos)
    (h : seenAll I.H.N I.H.D fr.blk n vs = true) : ∀ v ∈ vs, (fr.env[v]?).isSome = true :=
  fun v hv => I.bound v (hn ▸ seen_of (List.all_eq_true.mp h v hv)) (by simp [owed])

theorem In.fine (I : In M r fr .none none) : fr.Fine M where
  typed v x t hx ht := I.typed v x t hx (I.H.tyOf ht)
  bound b v hb hv := by
    rw [I.H.block, I.hk] at hb
    cases hb
    unfold Block.usesAt at hv
    split at hv
    · rename_i i hi; exact I.has rfl (I.inst hi).1 v hv
    · rename_i hi
      have : fr.pos = I.k.insts.size := by have := Array.getElem?_eq_none_iff.mp hi; have := I.le; omega
      exact I.has (by rw [this]) I.parts.2.1 v hv

variable {F : Fixed} {fill : Raw}

theorem opnd_ok (I : In M r fr .none none) {o : Opnd} {t : Ty} (h : Wf.opnd M.tab.types I.H.N t o = true)
    (hu : ∀ v ∈ o.uses, (fr.env[v]?).isSome = true) : M.tab.types.ok t (Ir.opnd F M.tab fr.env o) := by
  cases o with
  | val v =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hu v (by simp [Opnd.uses]))
    have : Ir.opnd F M.tab fr.env (.val v) = x := by
      show fr.env.getD v (.int 0) = x
      rw [Std.TreeMap.getD_eq_getD_getElem?, hx]; rfl
    rw [this]
    exact I.typed v x t hx (eq_of_beq h)
  | int z u =>
    simp only [Wf.opnd, Bool.and_eq_true] at h
    cases eq_of_beq h.1
    exact val_ok (holds_ok h.2).1 (holds_ok h.2).2
  | float w n =>
    unfold Types.ok Types.depth Types.has
    rw [eq_of_beq h]
    show ((bytes w.bytes n).length == w.bytes) = true
    have : ∀ (k z : Nat), (bytes k z).length = k := by
      intro k
      induction k with
      | zero => intro z; rfl
      | succ k ih => intro z; simp [bytes, ih]
    rw [this]; simp
  | str s => exact fat_ok h _ _
  | fn f => exact code_ok h _ _
  | ty t => cases h

theorem In.given (I : In M r fr .none none) {i : Inst} (h1 : Wf.inst M r I.H.N i = .ok ())
    (h2 : ∀ v ∈ i.args.flatMap Opnd.uses, (fr.env[v]?).isSome = true) :
    Given M.tab.types r i.args i.tys (i.args.map (Ir.opnd F M.tab fr.env)) := by
  unfold Wf.inst at h1
  simp only [say_bind, need_ok] at h1
  obtain ⟨h3, h4, _⟩ := h1
  rw [all2_iff] at h3
  have at_ : ∀ k t, i.tys.getD k none = some t → i.tys[k]? = some (some t) ∧ ∃ o, i.args[k]? = some o := by
    intro k t h
    rw [List.getD_eq_getElem?_getD] at h
    cases e : i.tys[k]? with
    | none => rw [e] at h; cases h
    | some x =>
      rw [e] at h
      have : k < i.args.length := by rw [h3.1]; exact (List.getElem?_eq_some_iff.mp e).1
      exact ⟨by rw [← h]; rfl, _, List.getElem?_eq_getElem this⟩
  have uses : ∀ (k : Nat) o, i.args[k]? = some o → ∀ v ∈ o.uses, (fr.env[v]?).isSome = true :=
    fun k o hk v hv => h2 v (List.mem_flatMap.mpr ⟨o, List.mem_of_getElem? hk, hv⟩)
  refine ⟨by simp [h3.1], by simp, fun k t hk => ?_, fun k t hk => ?_, fun k z u hk => ?_, fun f l hl => ?_⟩
  · obtain ⟨h5, o, h6⟩ := at_ k t hk
    have := opnd_ok (F := F) I (h3.2 k o (some t) h6 h5) (uses k o h6)
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, h6]
    exact this
  · have := List.all_eq_true.mp h4 _ (List.mem_of_getElem? (at_ k t hk).1)
    exact this
  · rw [List.getD_eq_getElem?_getD, List.getElem?_map, hk]
    have hl : k < i.tys.length := by rw [← h3.1]; exact (List.getElem?_eq_some_iff.mp hk).1
    have := h3.2 k _ _ hk (List.getElem?_eq_getElem hl)
    unfold loose at this
    split at this
    · rename_i t _
      simp only [Wf.opnd, Bool.and_eq_true] at this
      cases eq_of_beq this.1
      exact holds_int this.2
    · cases this
  · rw [hl]; exact ⟨_, _, rfl⟩

end Ir.Wf

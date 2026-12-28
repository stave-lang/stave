import X64Leaf.AggOut

set_option autoImplicit false

namespace X64Leaf.Agg

open A64Leaf (Code TrapEnv CheckConfig IrEndsInit initLeafIrState extraMem extraMem_byte Span)
open Leaf.Agg (tameFn EndGrown Side has_iff grow_run extra_over)

theorem side_kept {n0 n m : Ir.Mem} {p : BitVec 64} {b : BitVec 8} {g : X64.MemFn}
    (S : Side n0 (extraMem n0 p (UInt8.ofNat b.toNat)) n m) (haway : ∀ r ∈ n0.live, r.has p 1 = false) (hag : MemAgree m g) :
    g p = some b := by
  have hr : (⟨p, 1, .heap⟩ : Ir.Region) ∈ m.live := by rw [S.live']; exact List.mem_cons_self
  have he : p + BitVec.ofNat 64 0 = p := by simp
  have h2 := (hag _ hr 0 Nat.one_pos).2 (UInt8.ofNat b.toNat)
  dsimp only at h2
  rw [he] at h2
  rw [h2 (by rw [S.rest p haway, extraMem_byte, ite_eq_left rfl]), A64Leaf.u8ToBv_ofNat]

theorem quiet_ok {L : Layout} {c : Code} (hL : L.Ok c) : L.unguarded.Ok c := by
  have hz : ∀ s : Span, s.disjoint ⟨0#64, 0, []⟩ = true := by
    intro s
    unfold Span.disjoint
    simp
  exact ⟨hL.code, hL.codeAlign, hL.codeFits, hL.frameFits, rfl, hL.codeFrame, hz _, hz _, hL.align, hL.frame, hL.size, hL.holes,
    hL.base, hL.top⟩

variable {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv}
  {f : Ir.FnId} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}

theorem agg_extra (hE : AggEntry M f L c args m0 a0) {p : BitVec 64} {b : BitVec 8} (hb : a0.mem p = some b)
    (hf : L.frameSpan.contains p 1 = false) (hc : c.inBounds p 1 = false) (haway : ∀ r ∈ m0.live, r.has p 1 = false) :
    AggEntry M f L.unguarded c args (extraMem m0 p (UInt8.ofNat b.toNat)) a0 :=
  ⟨hE.head, quiet_ok hE.layout, mem_extra hE.layout hE.mem hb hf hc haway, hE.pc, hE.sp, hE.retOut, hE.fs⟩

def Apart (M : Ir.Module) (f : Ir.FnId) (A p : BitVec 64) : Prop :=
  ∀ h t, M.head? f = some h → h.ret = some t → ∀ i : Nat, i < (M.tab.types.lay t).size → p ≠ A + BitVec.ofNat 64 i

theorem out_extra (hE : OutEntry M f L c args m0 a0) {p : BitVec 64} {b : BitVec 8} (hb : a0.mem p = some b)
    (hf : L.frameSpan.contains p 1 = false) (hc : c.inBounds p 1 = false) (haway : ∀ r ∈ m0.live, r.has p 1 = false)
    (hp : Apart M f (a0.gprs X64.Reg.rdi) p) :
    OutEntry M f L.unguarded c args (extraMem m0 p (UInt8.ofNat b.toNat)) a0 := by
  refine ⟨agg_extra hE.entry hb hf hc haway, fun h t hh ht => ?_⟩
  have S := hE.space h t hh ht
  refine ⟨S.fits, S.pos, fun i hi => ?_⟩
  obtain ⟨s1, s2, _, s4, s5⟩ := S.free i hi
  refine ⟨s1, s2, ?_, s4, fun r hr => ?_⟩
  · unfold Layout.unguarded Span.solid Span.contains
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    refine .inl (.inr ?_)
    have : (0#64 : BitVec 64).toNat = 0 := rfl
    omega
  · rcases List.mem_cons.mp hr with rfl | hr
    · cases h1 : Ir.Region.has ⟨p, 1, .heap⟩ (a0.gprs X64.Reg.rdi + BitVec.ofNat 64 i) 1 with
      | false => rfl
      | true =>
        have h2 := has_iff.mp h1
        dsimp only at h2
        exact absurd (BitVec.eq_of_toNat_eq (by omega)) (hp h t hh ht i hi)
    · exact s5 r (List.mem_filter.mp hr).1

theorem extra_run (T : tameFn M f = true) (hE : AggEntry M f L c args m0 a0) {p : BitVec 64} {x : UInt8}
    (haway : ∀ r ∈ m0.live, r.has p 1 = false) {e : Ir.End} (h : IrEndsInit W M (initLeafIrState M f args m0) e)
    (hw : ∀ w, e ≠ .wrong w) :
    ∃ e', IrEndsInit W M (initLeafIrState M f args (extraMem m0 p x)) e' ∧ EndGrown m0 (extraMem m0 p x) e e' := by
  obtain ⟨_, b0, _, h2, _⟩ := hE.head
  exact grow_run (Leaf.Agg.tame_fn T) h2 (extra_over haway) hE.mem.ok h hw

theorem checkAgg_ret_footprint {v : Option Ir.Val} {m : Ir.Mem} (hck : checkAgg cfg M c hint tenv f = .ok ())
    (hL : L.frame = frameOfHint hint) (hE : AggEntry M f L c args m0 a0)
    (hend : IrEndsInit W M (initLeafIrState M f args m0) (.ret v m)) :
    ∃ a', ReachStop (leafStop c tenv (retAddr L a0)) a0 a' ∧ AggExit M f L c a0 v m a' ∧ Untouched L m0 a0 a'.mem := by
  obtain ⟨a', hr, hx⟩ := checkAgg_sound hck hL hE hend
  obtain ⟨_, _, _, _, _, T, _⟩ := accepted_words hck
  refine ⟨a', hr, hx, fun p b hb hfr haway => ?_⟩
  cases hc : c.inBounds p 1 with
  | true => rw [code_kept hE.mem.code hx.mem.code hc, hb]
  | false =>
    obtain ⟨e, h1, m', rfl, S⟩ := extra_run T hE haway hend nofun
    obtain ⟨a2, hr2, hx2⟩ := checkAgg_sound (L := L.unguarded) hck hL (agg_extra hE hb hfr hc haway) h1
    have he : a' = a2 := reach_same hr (.inl hx.pc) hr2 (.inl hx2.pc)
    rw [he]
    exact side_kept S haway hx2.mem.agree

theorem checkAgg_trap_footprint {k : Ir.TrapKind} {site : Option Nat} {m : Ir.Mem} (hck : checkAgg cfg M c hint tenv f = .ok ())
    (hL : L.frame = frameOfHint hint) (hE : AggEntry M f L c args m0 a0)
    (hend : IrEndsInit W M (initLeafIrState M f args m0) (.trap k site m)) :
    ∃ a' t, ReachStop (leafStop c tenv (retAddr L a0)) a0 a' ∧ runTrapStub c tenv a' = some t ∧
      TrapRelX64 tenv L c a0 k site m t ∧ Untouched L m0 a0 t.state.mem := by
  obtain ⟨a', t, hr, ht, hx⟩ := checkAgg_sound hck hL hE hend
  obtain ⟨_, _, _, _, _, T, _⟩ := accepted_words hck
  refine ⟨a', t, hr, ht, hx, fun p b hb hfr haway => ?_⟩
  cases hc : c.inBounds p 1 with
  | true => rw [code_kept hE.mem.code hx.mem.code hc, hb]
  | false =>
    obtain ⟨e, h1, m', rfl, S⟩ := extra_run T hE haway hend nofun
    obtain ⟨a2, t2, hr2, ht2, hx2⟩ := checkAgg_sound (L := L.unguarded) hck hL (agg_extra hE hb hfr hc haway) h1
    have he : a' = a2 := reach_same hr (.inr (stub_stop ht)) hr2 (.inr (stub_stop ht2))
    subst he
    rw [ht] at ht2
    cases ht2
    exact side_kept S haway hx2.mem.agree

def UntouchedOut (M : Ir.Module) (f : Ir.FnId) (L : Layout) (m0 : Ir.Mem) (a0 : X64.State) (g : X64.MemFn) : Prop :=
  ∀ (p : BitVec 64) (b : BitVec 8), a0.mem p = some b → L.frameSpan.contains p 1 = false →
    (∀ r ∈ m0.live, r.has p 1 = false) → Apart M f (a0.gprs X64.Reg.rdi) p → g p = some b

theorem checkOut_ret_footprint {v : Option Ir.Val} {m : Ir.Mem} (hck : checkOut cfg M c hint tenv f = .ok ())
    (hL : L.frame = frameOfHint hint) (hE : OutEntry M f L c args m0 a0)
    (hend : IrEndsInit W M (initLeafIrState M f args m0) (.ret v m)) :
    ∃ a', ReachStop (leafStop c tenv (retAddr L a0)) a0 a' ∧ OutExit M f L c a0 v m a' ∧ UntouchedOut M f L m0 a0 a'.mem := by
  obtain ⟨a', hr, hx⟩ := checkOut_sound hck hL hE hend
  obtain ⟨_, _, _, _, _, _, T, _⟩ := accepted_out hck
  refine ⟨a', hr, hx, fun p b hb hfr haway hp => ?_⟩
  cases hc : c.inBounds p 1 with
  | true => rw [code_kept hE.entry.mem.code hx.mem.code hc, hb]
  | false =>
    obtain ⟨e, h1, m', rfl, S⟩ := extra_run T hE.entry haway hend nofun
    obtain ⟨a2, hr2, hx2⟩ := checkOut_sound (L := L.unguarded) hck hL (out_extra hE hb hfr hc haway hp) h1
    have he : a' = a2 := reach_same hr (.inl hx.pc) hr2 (.inl hx2.pc)
    rw [he]
    exact side_kept S haway hx2.mem.agree

theorem checkOut_trap_footprint {k : Ir.TrapKind} {site : Option Nat} {m : Ir.Mem} (hck : checkOut cfg M c hint tenv f = .ok ())
    (hL : L.frame = frameOfHint hint) (hE : OutEntry M f L c args m0 a0)
    (hend : IrEndsInit W M (initLeafIrState M f args m0) (.trap k site m)) :
    ∃ a' t, ReachStop (leafStop c tenv (retAddr L a0)) a0 a' ∧ runTrapStub c tenv a' = some t ∧
      TrapRelX64 tenv L c a0 k site m t ∧ UntouchedOut M f L m0 a0 t.state.mem := by
  obtain ⟨a', t, hr, ht, hx⟩ := checkOut_sound hck hL hE hend
  obtain ⟨_, _, _, _, _, _, T, _⟩ := accepted_out hck
  refine ⟨a', t, hr, ht, hx, fun p b hb hfr haway hp => ?_⟩
  cases hc : c.inBounds p 1 with
  | true => rw [code_kept hE.entry.mem.code hx.mem.code hc, hb]
  | false =>
    obtain ⟨e, h1, m', rfl, S⟩ := extra_run T hE.entry haway hend nofun
    obtain ⟨a2, t2, hr2, ht2, hx2⟩ := checkOut_sound (L := L.unguarded) hck hL (out_extra hE hb hfr hc haway hp) h1
    have he : a' = a2 := reach_same hr (.inr (stub_stop ht)) hr2 (.inr (stub_stop ht2))
    subst he
    rw [ht] at ht2
    cases ht2
    exact side_kept S haway hx2.mem.agree

end X64Leaf.Agg

import A64Leaf.AggOut

set_option autoImplicit false

namespace A64Leaf.Agg

open Leaf.Agg (tameFn EndGrown Side has_iff grow_run extra_over)

theorem side_kept {n0 n m : Ir.Mem} {p : BitVec 64} {b : BitVec 8} {a : A64.State}
    (S : Side n0 (extraMem n0 p (UInt8.ofNat b.toNat)) n m) (haway : ∀ r ∈ n0.live, r.has p 1 = false) (hag : MemAgree m a) :
    a.mem p = some b := by
  have hr : (⟨p, 1, .heap⟩ : Ir.Region) ∈ m.live := by rw [S.live']; exact List.mem_cons_self
  have he : p + BitVec.ofNat 64 0 = p := by simp
  have h2 := (hag _ hr 0 Nat.one_pos).2 (UInt8.ofNat b.toNat)
  dsimp only at h2
  rw [he] at h2
  rw [h2 (by rw [S.rest p haway, extraMem_byte, ite_eq_left rfl]), u8ToBv_ofNat]

theorem agg_extra {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {args : List Ir.Val}
    {m0 : Ir.Mem} {a0 : A64.State} (hEntry : AggEntry M f L c args m0 a0)
    {p : BitVec 64} {b : BitVec 8} (hb : a0.mem p = some b) (hf : L.frameSpan.contains p 1 = false)
    (hc : c.inBounds p 1 = false) (haway : ∀ r ∈ m0.live, r.has p 1 = false) :
    AggEntry M f L.unguarded c args (extraMem m0 p (UInt8.ofNat b.toNat)) a0 := by
  obtain ⟨h, b0, h1, h2, h3, h4, hok, hL, hdis, hcode, htext, hfr, hag, h13, h14, h15⟩ := hEntry
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hL
  have hp := p.isLt
  have hz : ∀ s : Span, s.disjoint ⟨0#64, 0, []⟩ = true := by
    intro s
    unfold Span.disjoint
    simp
  refine ⟨h, b0, h1, h2, h3, h4, extraMem_ok hok haway,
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

variable {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv}
  {f : Ir.FnId} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}

theorem extra_run (T : tameFn M f = true) (hE : AggEntry M f L c args m0 a0) {p : BitVec 64} {x : UInt8}
    (haway : ∀ r ∈ m0.live, r.has p 1 = false) {e : Ir.End} (h : IrEndsInit W M (initLeafIrState M f args m0) e)
    (hw : ∀ w, e ≠ .wrong w) :
    ∃ e', IrEndsInit W M (initLeafIrState M f args (extraMem m0 p x)) e' ∧ EndGrown m0 (extraMem m0 p x) e e' := by
  obtain ⟨_, b0, _, h2, _, _, hok, _⟩ := hE
  exact grow_run (Leaf.Agg.tame_fn T) h2 (extra_over haway) hok h hw

theorem checkAgg_ret_footprint {v : Option Ir.Val} {m : Ir.Mem} (hck : checkAgg cfg M c hint tenv f = .ok ())
    (hfm : L.frameMode = hint.frameMode) (hE : AggEntry M f L c args m0 a0)
    (hend : IrEndsInit W M (initLeafIrState M f args m0) (.ret v m)) :
    ∃ (k : Nat) (a' : A64.State), A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 (.ret a') ∧ AggExit M f L c a0 v m a' ∧
      Untouched L m0 a0 a'.mem := by
  obtain ⟨k, a', hs, hx⟩ := checkAgg_sound hck hfm hE hend
  obtain ⟨_, _, _, _, _, T, _⟩ := accepted_words hck
  refine ⟨k, a', hs, hx, fun p b hb hfr haway => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hcode, _⟩ := id hE
  obtain ⟨_, _, _, _, _, _, _, hcode', _⟩ := id hx
  cases hc : c.inBounds p 1 with
  | true => rw [code_kept hcode hcode' hc, hb]
  | false =>
    obtain ⟨e, h1, m', rfl, S⟩ := extra_run T hE haway hend nofun
    obtain ⟨k2, a2, hs2, hx2⟩ := checkAgg_sound (L := L.unguarded) hck hfm (agg_extra hE hb hfr hc haway) h1
    have he : a' = a2 := ret_same hE.outside hs hs2
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hag, _⟩ := hx2
    rw [he]
    exact side_kept S haway hag

theorem checkAgg_trap_footprint {kind : Ir.TrapKind} {site : Option Nat} {m : Ir.Mem}
    (hck : checkAgg cfg M c hint tenv f = .ok ()) (hfm : L.frameMode = hint.frameMode) (hE : AggEntry M f L c args m0 a0)
    (hend : IrEndsInit W M (initLeafIrState M f args m0) (.trap kind site m)) :
    ∃ (k : Nat) (t : A64Term), A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 t ∧ TrapRel tenv L c a0 kind site m t ∧
      Untouched L m0 a0 t.state.mem := by
  obtain ⟨k, t, hs, hr⟩ := checkAgg_sound hck hfm hE hend
  obtain ⟨_, _, _, _, _, T, _⟩ := accepted_words hck
  refine ⟨k, t, hs, hr, fun p b hb hfr haway => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hcode, _⟩ := id hE
  cases hc : c.inBounds p 1 with
  | true => rw [code_kept hcode (trap_facts hr).1 hc, hb]
  | false =>
    obtain ⟨e, h1, m', rfl, S⟩ := extra_run T hE haway hend nofun
    obtain ⟨k2, t2, hs2, hr2⟩ := checkAgg_sound (L := L.unguarded) hck hfm (agg_extra hE hb hfr hc haway) h1
    rw [trap_state_unique hs hr hs2 hr2]
    exact side_kept S haway (trap_facts hr2).2

def Apart (M : Ir.Module) (f : Ir.FnId) (A p : BitVec 64) : Prop :=
  ∀ h t, M.head? f = some h → h.ret = some t → ∀ i : Nat, i < (M.tab.types.lay t).size → p ≠ A + BitVec.ofNat 64 i

theorem out_extra (hE : OutEntry M f L c args m0 a0) {p : BitVec 64} {b : BitVec 8} (hb : a0.mem p = some b)
    (hf : L.frameSpan.contains p 1 = false) (hc : c.inBounds p 1 = false) (haway : ∀ r ∈ m0.live, r.has p 1 = false)
    (hp : Apart M f (readReg a0 8#5) p) :
    OutEntry M f L.unguarded c args (extraMem m0 p (UInt8.ofNat b.toNat)) a0 := by
  refine ⟨agg_extra hE.1 hb hf hc haway, fun h t hh ht => ?_⟩
  have S := hE.2 h t hh ht
  refine ⟨S.fits, S.pos, fun i hi => ?_⟩
  obtain ⟨s1, s2, _, s4, s5⟩ := S.free i hi
  refine ⟨s1, s2, ?_, s4, fun r hr => ?_⟩
  · unfold Layout.unguarded Span.solid Span.contains
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    refine .inl (.inr ?_)
    have : (0#64 : BitVec 64).toNat = 0 := rfl
    omega
  · rcases List.mem_cons.mp hr with rfl | hr
    · cases h1 : Ir.Region.has ⟨p, 1, .heap⟩ (readReg a0 8#5 + BitVec.ofNat 64 i) 1 with
      | false => rfl
      | true =>
        have h2 := has_iff.mp h1
        dsimp only at h2
        exact absurd (BitVec.eq_of_toNat_eq (by omega)) (hp h t hh ht i hi)
    · exact s5 r (List.mem_filter.mp hr).1

def UntouchedOut (M : Ir.Module) (f : Ir.FnId) (L : Layout) (m0 : Ir.Mem) (a0 : A64.State) (g : BitVec 64 → Option (BitVec 8)) :
    Prop :=
  ∀ (p : BitVec 64) (b : BitVec 8), a0.mem p = some b → L.frameSpan.contains p 1 = false →
    (∀ r ∈ m0.live, r.has p 1 = false) → Apart M f (readReg a0 8#5) p → g p = some b

theorem checkOut_ret_footprint {v : Option Ir.Val} {m : Ir.Mem} (hck : checkOut cfg M c hint tenv f = .ok ())
    (hfm : L.frameMode = hint.frameMode) (hE : OutEntry M f L c args m0 a0)
    (hend : IrEndsInit W M (initLeafIrState M f args m0) (.ret v m)) :
    ∃ (k : Nat) (a' : A64.State), A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 (.ret a') ∧ OutExit M f L c a0 v m a' ∧
      UntouchedOut M f L m0 a0 a'.mem := by
  obtain ⟨k, a', hs, hx⟩ := checkOut_sound hck hfm hE hend
  obtain ⟨_, _, _, _, _, _, T, _⟩ := accepted_out hck
  refine ⟨k, a', hs, hx, fun p b hb hfr haway hp => ?_⟩
  cases hc : c.inBounds p 1 with
  | true => rw [code_kept hE.1.holds.code hx.2.2.2.1.code hc, hb]
  | false =>
    obtain ⟨e, h1, m', rfl, S⟩ := extra_run T hE.1 haway hend nofun
    obtain ⟨k2, a2, hs2, hx2⟩ := checkOut_sound (L := L.unguarded) hck hfm (out_extra hE hb hfr hc haway hp) h1
    have he : a' = a2 := ret_same hE.1.outside hs hs2
    rw [he]
    exact side_kept S haway hx2.2.2.2.1.agree

theorem checkOut_trap_footprint {kind : Ir.TrapKind} {site : Option Nat} {m : Ir.Mem}
    (hck : checkOut cfg M c hint tenv f = .ok ()) (hfm : L.frameMode = hint.frameMode) (hE : OutEntry M f L c args m0 a0)
    (hend : IrEndsInit W M (initLeafIrState M f args m0) (.trap kind site m)) :
    ∃ (k : Nat) (t : A64Term), A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 t ∧ TrapRel tenv L c a0 kind site m t ∧
      UntouchedOut M f L m0 a0 t.state.mem := by
  obtain ⟨k, t, hs, hr⟩ := checkOut_sound hck hfm hE hend
  obtain ⟨_, _, _, _, _, _, T, _⟩ := accepted_out hck
  refine ⟨k, t, hs, hr, fun p b hb hfr haway hp => ?_⟩
  cases hc : c.inBounds p 1 with
  | true => rw [code_kept hE.1.holds.code (trap_facts hr).1 hc, hb]
  | false =>
    obtain ⟨e, h1, m', rfl, S⟩ := extra_run T hE.1 haway hend nofun
    obtain ⟨k2, t2, hs2, hr2⟩ := checkOut_sound (L := L.unguarded) hck hfm (out_extra hE hb hfr hc haway hp) h1
    rw [trap_state_unique hs hr hs2 hr2]
    exact side_kept S haway (trap_facts hr2).2

end A64Leaf.Agg

import X64Leaf.Sound
import A64Leaf.Footprint

set_option autoImplicit false

namespace X64Leaf

open A64Leaf (Code TrapEnv CheckConfig Span LeafBody LoadsSized extraMem extraMem_extra extraMem_ok extraMem_byte
  has_of_byte u8ToBv u8ToBv_ofNat ends_extra init_frame initLeafIrState IrEndsInit checkLeafBodyOps
  checkLeafBodyOps_leaf checkLeafBodyOps_sized loadsSized_sound)

theorem StepsUntil.unique {Stop : X64.State → Prop} {n k : Nat} {s a b : X64.State}
    (ha : StepsUntil Stop n s a) (hsa : Stop a) (hb : StepsUntil Stop k s b) (hsb : Stop b) : a = b := by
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

theorem closed_leafBody {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv}
    {f : Ir.FnId} (h : checkClosedX64 cfg M c hint tenv f = .ok ()) : LeafBody M f ∧ LoadsSized M f := by
  unfold checkClosedX64 at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i blocks hbody
      split at h
      · cases h
      · rename_i u hops
        have hops : checkLeafBodyOps M blocks = .ok () := hops
        refine ⟨?_, loadsSized_sound hbody (checkLeafBodyOps_sized hops)⟩
        intro bi b hb
        refine checkLeafBodyOps_leaf hops bi b ?_
        unfold Ir.Module.block? at hb
        rw [hbody] at hb
        exact hb

theorem accepted_leafBody {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv}
    {f : Ir.FnId} (h : checkLeafX64 cfg M c hint tenv f = .ok ()) : LeafBody M f ∧ LoadsSized M f := by
  obtain ⟨_, M', hM, hck⟩ := accepted_parts h
  obtain ⟨xs, bs, g, H⟩ := mapped_of_close hM
  obtain ⟨h1, h2⟩ := closed_leafBody hck
  have key : ∀ (bi : Nat) (b : Ir.Block), M.block? f bi = some b → ∃ b', M'.block? f bi = some b' ∧ b'.insts = b.insts := by
    intro bi b hb
    have hi := H.insts f bi
    rw [hb] at hi
    cases hb' : M'.block? f bi with
    | none => rw [hb'] at hi; cases hi
    | some b' =>
      rw [hb'] at hi
      exact ⟨b', rfl, Option.some.inj hi⟩
  refine ⟨fun bi b hb => ?_, fun bi b hb => ?_⟩
  · obtain ⟨b', hb', he⟩ := key bi b hb
    exact he ▸ h1 bi b' hb'
  · obtain ⟨b', hb', he⟩ := key bi b hb
    rw [← H.tab]
    exact he ▸ h2 bi b' hb'

def Layout.unguarded (L : Layout) : Layout := { L with guardSpan := ⟨0#64, 0⟩ }

def Untouched (L : Layout) (m0 : Ir.Mem) (a0 : X64.State) (g : X64.MemFn) : Prop :=
  ∀ (p : BitVec 64) (b : BitVec 8), a0.mem p = some b → L.frameSpan.contains p 1 = false →
    (∀ r ∈ m0.live, r.has p 1 = false) → g p = some b

theorem code_kept {c : Code} {g g' : X64.MemFn} {p : BitVec 64} (h : CodeLoaded c g) (h' : CodeLoaded c g')
    (hc : c.inBounds p 1 = true) : g' p = g p := by
  unfold Code.inBounds at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have hi : p.toNat - c.base.toNat < c.size := by unfold Code.size; omega
  have he : c.base + BitVec.ofNat 64 (p.toNat - c.base.toNat) = p := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := c.base.isLt
    omega
  have h1 := h _ hi
  have h2 := h' _ hi
  rw [he] at h1 h2
  rw [h1, h2]

theorem kept_of_agree {n' m' : Ir.Mem} {p : BitVec 64} {b : BitVec 8} {g : X64.MemFn}
    (hx : A64Leaf.Extra p (UInt8.ofNat b.toNat) n' m') (hag : MemAgree m' g) : g p = some b := by
  have hr : (⟨p, 1, .heap⟩ : Ir.Region) ∈ m'.live := by rw [hx.live]; exact List.mem_cons_self
  have he : p + BitVec.ofNat 64 0 = p := by simp
  have h2 := (hag _ hr 0 Nat.one_pos).2 (UInt8.ofNat b.toNat)
  dsimp only at h2
  rw [he] at h2
  rw [h2 hx.kept, u8ToBv_ofNat]

theorem mem_extra {L : Layout} {c : Code} {m0 : Ir.Mem} {g : X64.MemFn} (hL : L.Ok c) (H : MemRel L c m0 g)
    {p : BitVec 64} {b : BitVec 8} (hb : g p = some b) (hf : L.frameSpan.contains p 1 = false)
    (hc : c.inBounds p 1 = false) (haway : ∀ r ∈ m0.live, r.has p 1 = false) :
    MemRel L.unguarded c (extraMem m0 p (UInt8.ofNat b.toNat)) g := by
  have hp := p.isLt
  have hz : ∀ s : Span, s.disjoint ⟨0#64, 0⟩ = true := by
    intro s
    unfold Span.disjoint
    simp
  refine ⟨extraMem_ok H.ok haway, ?_, H.code, ?_, H.frame, ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · refine ⟨?_, hz _, fun _ => ?_⟩
      · show Span.disjoint ⟨p, 1⟩ L.frameSpan = true
        unfold Span.contains at hf
        unfold Span.disjoint
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hf
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        omega
      · show Span.disjoint ⟨p, 1⟩ L.codeSpan = true
        have l3 := hL.codeFits
        rw [hL.code] at l3 ⊢
        have l3 : c.base.toNat + c.bytes.size ≤ 2 ^ 64 := of_decide_eq_true l3
        unfold Code.inBounds at hc
        unfold Span.disjoint
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hc
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        unfold Code.size
        rcases hc with (hc | hc) | hc
        · exact .inl (.inr (by omega))
        · exact .inr (by omega)
        · exact absurd l3 hc
    · obtain ⟨d1, _, d3⟩ := H.disjoint r (List.mem_filter.mp hr).1
      exact ⟨d1, hz _, d3⟩
  · intro r hr hk i hi
    rcases List.mem_cons.mp hr with rfl | hr
    · cases hk
    · have hr := (List.mem_filter.mp hr).1
      dsimp only
      intro hin
      rw [extraMem_byte, ite_eq_right ?_]
      · exact H.text r hr hk i hi hin
      · intro he
        have hh := has_of_byte (H.ok.fits r hr) hi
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
      obtain ⟨g1, g2⟩ := H.agree r hr i hi
      refine ⟨g1, fun x hx => g2 x ?_⟩
      rw [extraMem_byte, ite_eq_right ?_] at hx
      · exact hx
      · intro he
        have hh := has_of_byte (H.ok.fits r hr) hi
        rw [← he, haway r hr] at hh
        cases hh

theorem entry_extra {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {args : List Ir.Val}
    {m0 : Ir.Mem} {a0 : X64.State} (H : EntryRelX64 M f L c args m0 a0)
    {p : BitVec 64} {b : BitVec 8} (hb : a0.mem p = some b) (hf : L.frameSpan.contains p 1 = false)
    (hc : c.inBounds p 1 = false) (haway : ∀ r ∈ m0.live, r.has p 1 = false) :
    EntryRelX64 M f L.unguarded c args (extraMem m0 p (UInt8.ofNat b.toNat)) a0 := by
  have hz : ∀ s : Span, s.disjoint ⟨0#64, 0⟩ = true := by
    intro s
    unfold Span.disjoint
    simp
  have hL := H.layout
  exact ⟨H.head, ⟨hL.code, hL.codeAlign, hL.codeFits, hL.frameFits, rfl, hL.codeFrame, hz _, hz _, hL.align,
    hL.frame, hL.size, hL.base, hL.top⟩, mem_extra hL H.mem hb hf hc haway, H.pc, H.sp, H.retOut⟩

theorem checkLeafX64_ret_footprint {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {c : Code}
    {hint : A64Leaf.FnHint} {tenv : TrapEnv} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}
    {v : Option Ir.Val} {m : Ir.Mem} (hck : checkLeafX64 cfg M c hint tenv f = .ok ()) (hL : L.frame = frameOfHint hint)
    (hE : EntryRelX64 M f L c args m0 a0) (hend : IrEndsInit W M (initLeafIrState M f args m0) (.ret v m)) :
    ∃ a', ReachStop (leafStop c tenv (retAddr L a0)) a0 a' ∧ ExitRelX64 M f L c a0 v m a' ∧ Untouched L m0 a0 a'.mem := by
  obtain ⟨a', hr, hx⟩ := checkLeafX64_sound hck hL hE hend
  refine ⟨a', hr, hx, ?_⟩
  intro p b hb hfr haway
  obtain ⟨hd, b0, hh⟩ := hE.head
  cases hc : c.inBounds p 1 with
  | true => rw [code_kept hE.mem.code hx.mem.code hc, hb]
  | false =>
    have hm := extraMem_extra (x := UInt8.ofNat b.toNat) hE.mem.ok haway
    rw [init_frame hh.block] at hend
    obtain ⟨m'', hend', hm'⟩ := (ends_extra (accepted_leafBody hck).1 (accepted_leafBody hck).2 hend rfl rfl rfl hm).1 _ _ rfl
    rw [← init_frame hh.block] at hend'
    obtain ⟨a2, ⟨k2, hr2⟩, hx2⟩ := checkLeafX64_sound (L := L.unguarded) hck hL (entry_extra hE hb hfr hc haway) hend'
    obtain ⟨k, hr⟩ := hr
    have he : a' = a2 := hr.unique (.inl hx.pc) hr2 (.inl hx2.pc)
    rw [he]
    exact kept_of_agree hm' hx2.mem.agree

theorem stub_stop {c : Code} {tenv : TrapEnv} {a : X64.State} {t : Term} (h : runTrapStub c tenv a = some t) :
    (decodeTrapStub c tenv a.rip).isSome = true := by
  unfold runTrapStub at h
  cases hd : decodeTrapStub c tenv a.rip with
  | none => rw [hd] at h; cases h
  | some _ => rfl

theorem checkLeafX64_trap_footprint {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {c : Code}
    {hint : A64Leaf.FnHint} {tenv : TrapEnv} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}
    {k : Ir.TrapKind} {site : Option Nat} {m : Ir.Mem} (hck : checkLeafX64 cfg M c hint tenv f = .ok ())
    (hL : L.frame = frameOfHint hint) (hE : EntryRelX64 M f L c args m0 a0)
    (hend : IrEndsInit W M (initLeafIrState M f args m0) (.trap k site m)) :
    ∃ a' t, ReachStop (leafStop c tenv (retAddr L a0)) a0 a' ∧ runTrapStub c tenv a' = some t ∧
      TrapRelX64 tenv L c a0 k site m t ∧ Untouched L m0 a0 t.state.mem := by
  obtain ⟨a', t, hr, ht, hx⟩ := checkLeafX64_sound hck hL hE hend
  refine ⟨a', t, hr, ht, hx, ?_⟩
  intro p b hb hfr haway
  obtain ⟨hd, b0, hh⟩ := hE.head
  cases hc : c.inBounds p 1 with
  | true => rw [code_kept hE.mem.code hx.mem.code hc, hb]
  | false =>
    have hm := extraMem_extra (x := UInt8.ofNat b.toNat) hE.mem.ok haway
    rw [init_frame hh.block] at hend
    obtain ⟨m'', hend', hm'⟩ := (ends_extra (accepted_leafBody hck).1 (accepted_leafBody hck).2 hend rfl rfl rfl hm).2 _ _ _ rfl
    rw [← init_frame hh.block] at hend'
    obtain ⟨a2, t2, ⟨k2, hr2⟩, ht2, hx2⟩ := checkLeafX64_sound (L := L.unguarded) hck hL (entry_extra hE hb hfr hc haway) hend'
    obtain ⟨k, hr⟩ := hr
    have he : a' = a2 := hr.unique (.inr (stub_stop ht)) hr2 (.inr (stub_stop ht2))
    subst he
    rw [ht] at ht2
    cases ht2
    exact kept_of_agree hm' hx2.mem.agree

end X64Leaf

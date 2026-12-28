import Leaf.CallSetRun
import Leaf.CallLeafA64
import A64Leaf.AggOut

set_option autoImplicit false

namespace Leaf.A

open Ir (World Module Mem Val FnId Region Frame Env)
open A64Leaf (Code TrapEnv LeafBody LoadsSized Layout CutSpec CutRel EntryAt DisjointMem CodeMatchesText CodeLoaded FrameMapped MemAgree
  Known BlockStepRes RunLen IrEndsInitN ExitAt TrapRel leafStop A64StepsUntil A64StepsToTerm A64StepsToExit readReg GoesWrong Span
  extraMem extraMem_ok extraMem_byte has_of_byte u8ToBv_ofNat FrameMode CheckConfig FnHint resolveCuts checkLeafBodyOps checkPrologue
  hasNonNopSetup checkBlock cuts_blocks initLeafIrState init_frame)
open A64Leaf.Agg (MemHolds)

structure Foot (L : Layout) (m : Mem) (g : BitVec 64 → Option (BitVec 8)) (m' : Mem) (g' : BitVec 64 → Option (BitVec 8)) : Prop where
  keeps : Keeps m m'
  far : ∀ (p : BitVec 64) (b : BitVec 8), g p = some b → L.frameSpan.contains p 1 = false →
    (∀ r ∈ m.live, r.has p 1 = false) → g' p = some b

structure Off (L : Layout) (c : Code) (m : Mem) (g : BitVec 64 → Option (BitVec 8)) (p : BitVec 64) : Prop where
  mapped : ∃ b, g p = some b
  frame : L.frameSpan.contains p 1 = false
  code : c.inBounds p 1 = false
  away : ∀ r ∈ m.live, r.has p 1 = false

def byteOf (g : BitVec 64 → Option (BitVec 8)) (p : BitVec 64) : UInt8 := UInt8.ofNat ((g p).getD 0#8).toNat

theorem holds_add {L : Layout} {c : Code} {m : Mem} {a : A64.State} (hL : L.Ok c) (hg : L.guardSpan = ⟨0#64, 0, []⟩) (h : MemHolds L c m a)
    {p : BitVec 64} {b : BitVec 8} (hb : a.mem p = some b) (hf : L.frameSpan.contains p 1 = false) (hc : c.inBounds p 1 = false)
    (haway : ∀ r ∈ m.live, r.has p 1 = false) : MemHolds L c (extraMem m p (UInt8.ofNat b.toNat)) a := by
  obtain ⟨hok, hdis, hcode, htext, hfr, hag⟩ := h
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11⟩ := hL
  have hp := p.isLt
  have hz : ∀ s : Span, s.disjoint L.guardSpan = true := by
    intro s
    rw [hg]
    unfold Span.disjoint
    simp
  refine ⟨extraMem_ok hok haway, ⟨hdis.thread, fun r hr => ?_⟩, hcode, ?_, hfr, ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr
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
        · exact .inr (.inr (A64Leaf.Holes.within_of_byte hf))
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
    · exact hdis r (List.mem_filter.mp hr).1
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

theorem big_holds {L : Layout} {c : Code} {m : Mem} {a : A64.State} (hL : L.Ok c) (hg : L.guardSpan = ⟨0#64, 0, []⟩) (H : MemHolds L c m a) :
    ∀ {ps : List (BitVec 64)}, ps.Nodup → (∀ p ∈ ps, Off L c m a.mem p) → MemHolds L c (bigMem (byteOf a.mem) m ps) a
  | [], _, _ => H
  | p :: ps, hn, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    have ih := big_holds hL hg H h2 fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    obtain ⟨b, hb⟩ := hp.mapped
    have e : byteOf a.mem p = UInt8.ofNat b.toNat := by unfold byteOf; rw [hb]; rfl
    show MemHolds L c (extraMem (bigMem (byteOf a.mem) m ps) p (byteOf a.mem p)) a
    rw [e]
    exact holds_add hL hg ih hb hp.frame hp.code (big_away h1 hp.away)

theorem small_holds {L : Layout} {c : Code} {m n m' : Mem} {b : A64.State} {v : BitVec 64 → UInt8} {ps : List (BitVec 64)}
    (hok : m.Ok) (hdis : DisjointMem L m) (htext : CodeMatchesText c m) (hk : Stays m n) (hc : Chain v ps n m')
    (hp : ∀ p ∈ ps, ∀ r ∈ m.live, r.has p 1 = false) (H' : MemHolds L c m' b) : MemHolds L c n b := by
  obtain ⟨h1, _, h3⟩ := hc.live
  have hl := hk.keeps.live
  refine ⟨hk.ok hok, ⟨h3.symm.trans H'.disjoint.thread, fun r hr => hdis r (hl ▸ hr)⟩, H'.code, fun r hr hkd i hi => ?_, H'.frame,
    fun r hr i hi => ?_⟩
  · have h4 : r ∈ m.live := hl ▸ hr
    dsimp only
    rw [hk.keeps.text r h4 hkd _ (has_byte hok h4 hi)]
    exact htext r h4 hkd i hi
  · have h4 : r ∈ m.live := hl ▸ hr
    have h5 := has_byte hok h4 hi
    have h6 := H'.agree r (h1 r hr (by omega)) i hi
    dsimp only at h6 ⊢
    rw [hc.byte fun h => by rw [hp _ h r h4] at h5; cases h5] at h6
    exact h6

theorem foot_of {L : Layout} {c : Code} {m n m' : Mem} {a b : A64.State} {ps : List (BitVec 64)}
    (hc : CodeLoaded c a) (hk : Stays m n) (hx : Chain (byteOf a.mem) ps n m') (hp : ∀ p, Off L c m a.mem p → p ∈ ps)
    (H' : MemHolds L c m' b) : Foot L m a.mem n b.mem := by
  refine ⟨hk.keeps, fun p x hb hf ha => ?_⟩
  cases hin : c.inBounds p 1 with
  | true => rw [A64Leaf.code_kept hc H'.code hin, hb]
  | false =>
    obtain ⟨h1, h2⟩ := hx.live.2.1 p (hp p ⟨⟨x, hb⟩, hf, hin, ha⟩)
    have h3 := (H'.agree _ h1 0 Nat.one_pos).2 (byteOf a.mem p)
    have e : p + BitVec.ofNat 64 0 = p := by simp
    dsimp only at h3
    rw [e] at h3
    rw [h3 h2]
    unfold byteOf
    rw [hb]
    exact congrArg some (u8ToBv_ofNat x)

theorem cut_holds {T : Ir.Types} {L : Layout} {c : Code} {f : FnId} {cs : CutSpec} {a0 a : A64.State} {fr : Frame} {m : Mem}
    (h : CutRel T L c f cs a0 ⟨[fr], m⟩ a) : MemHolds L c m a := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h1, h2, h3, h4, h5, h6, _⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem cut_other {T : Ir.Types} {L : Layout} {c : Code} {f : FnId} {cs : CutSpec} {a0 a : A64.State} {fr : Frame} {m n : Mem}
    (h : CutRel T L c f cs a0 ⟨[fr], m⟩ a) (H : MemHolds L c n a) : CutRel T L c f cs a0 ⟨[fr], n⟩ a := by
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, _, _, _, _, _, _, g10⟩ := h
  exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, H.ok, H.disjoint, H.code, H.text, H.frame, H.agree, g10⟩

inductive Seg (W : World) (M : Module) (f : FnId) (L : Layout) (c : Code) (tenv : TrapEnv) (cuts : List CutSpec) (setup : Bool)
    (tbl : Known) (a0 : A64.State) (s : Ir.State) (a : A64.State) : Prop
  | wrong : GoesWrong W M s → Seg W M f L c tenv cuts setup tbl a0 s a
  | ret (v : Option Val) (m : Mem) (b : A64.State) (k : Nat) : Ir.Ends W M s [] (.ret v m) →
      A64StepsToExit c tenv (readReg a0 A64.Reg.lr) k a b → ExitAt tbl.ret M f L c a0 v m b → Foot L s.mem a.mem m b.mem →
      Seg W M f L c tenv cuts setup tbl a0 s a
  | trap (q : Ir.TrapKind) (st : Option Nat) (m : Mem) (t : A64Leaf.A64Term) (k : Nat) : Ir.Ends W M s [] (.trap q st m) →
      A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a t → TrapRel tenv L c a0 q st m t → Foot L s.mem a.mem m t.state.mem →
      Seg W M f L c tenv cuts setup tbl a0 s a
  | go (cs' : CutSpec) (e : Env) (m : Mem) (b : A64.State) (k : Nat) : cs' ∈ cuts → (cs'.blk = 0 → setup = false) →
      Ir.Plus W M s ⟨[⟨f, cs'.blk, 0, e, [], .none⟩], m⟩ → 0 < k → A64StepsUntil (leafStop c tenv (readReg a0 A64.Reg.lr)) k a b →
      CutRel M.tab.types L c f cs' a0 ⟨[⟨f, cs'.blk, 0, e, [], .none⟩], m⟩ b → tbl.Holds cs'.blk e b → Foot L s.mem a.mem m b.mem →
      Seg W M f L c tenv cuts setup tbl a0 s a

theorem trap_state_facts {tenv : TrapEnv} {L : Layout} {c : Code} {a0 : A64.State} {q : Ir.TrapKind} {st : Option Nat} {m : Mem} {t : A64Leaf.A64Term}
    (h : TrapRel tenv L c a0 q st m t) : MemHolds L c m t.state := by
  cases t with
  | ret _ => exact h.2.2.elim
  | brk _ _ => obtain ⟨g1, g2, _, _, g3, g4, g5, g6⟩ := h; exact ⟨g1, g2, g3, g4, g5, g6⟩
  | udf _ _ => obtain ⟨g1, g2, _, _, g3, g4, g5, g6⟩ := h; exact ⟨g1, g2, g3, g4, g5, g6⟩
  | callTrap _ _ _ _ => obtain ⟨g1, g2, _, _, _, _, _, _, _, _, g3, g4, g5, g6⟩ := h; exact ⟨g1, g2, g3, g4, g5, g6⟩

theorem trap_state_with {tenv : TrapEnv} {L : Layout} {c : Code} {a0 : A64.State} {q : Ir.TrapKind} {st : Option Nat} {m n : Mem} {t : A64Leaf.A64Term}
    (h : TrapRel tenv L c a0 q st m t) (H : MemHolds L c n t.state) : TrapRel tenv L c a0 q st n t := by
  cases t with
  | ret _ => exact h.2.2.elim
  | brk _ _ => obtain ⟨_, _, g1, g2, _⟩ := h; exact ⟨H.ok, H.disjoint, g1, g2, H.code, H.text, H.frame, H.agree⟩
  | udf _ _ => obtain ⟨_, _, g1, g2, _⟩ := h; exact ⟨H.ok, H.disjoint, g1, g2, H.code, H.text, H.frame, H.agree⟩
  | callTrap _ _ _ _ =>
    obtain ⟨_, _, g1, g2, g3, g4, g5, g6, g7, g8, _⟩ := h
    exact ⟨H.ok, H.disjoint, g1, g2, g3, g4, g5, g6, g7, g8, H.code, H.text, H.frame, H.agree⟩

section Segments

variable {W : World} {M : Module} {f : FnId} {L : Layout} {c : Code} {tenv : TrapEnv} {cuts : List CutSpec} {setup : Bool} {tbl : Known}
  {a0 a : A64.State} {fr : Frame} {m : Mem}

theorem seg_of (hL : L.Ok c) (hg : L.guardSpan = ⟨0#64, 0, []⟩) (hb : LeafBody M f) (hz : LoadsSized M f) (hf : fr.fn = f) (hs : fr.slots = [])
    (H : MemHolds L c m a)
    (hrun : ∀ (big : Mem) (E : Ir.End → Prop), MemHolds L c big a → (∀ w, ¬ E (.wrong w)) →
      IrEndsInitN W M (.after ⟨[fr], big⟩ 0) ⟨[fr], big⟩ E →
      ∃ k, 0 < k ∧ BlockStepRes W M f L c tenv cuts setup tbl a0 (.after ⟨[fr], big⟩ 0) E k a) :
    Seg W M f L c tenv cuts setup tbl a0 ⟨[fr], m⟩ a := by
  have hT : Tidy m := ⟨H.ok.apart, H.ok.fits⟩
  obtain ⟨ps, hnd, hps⟩ := words_of (Off L c m a.mem)
  have haway : ∀ p ∈ ps, ∀ r ∈ m.live, r.has p 1 = false := fun p hp => ((hps p).mp hp).away
  have hbig := big_holds hL hg H hnd fun p hp => (hps p).mp hp
  obtain ⟨_, hchain⟩ := big_ok (v := byteOf a.mem) H.ok hnd haway
  by_cases hw : GoesWrong W M ⟨[fr], m⟩
  · exact .wrong hw
  have hends := fun out (h : Ir.Ends W M ⟨[fr], bigMem (byteOf a.mem) m ps⟩ [] out) => (ends_back hb hz h hf hs hT hchain).resolve_left hw
  obtain ⟨k, hk, hres⟩ := hrun (bigMem (byteOf a.mem) m ps) (fun out => Ir.Ends W M ⟨[fr], bigMem (byteOf a.mem) m ps⟩ [] out) hbig
    (fun w h => (hends _ h).1 w rfl) ⟨.here, fun _ h => h⟩
  cases hres with
  | ret v m' b he hst hx =>
    obtain ⟨n', h4, h5, h6⟩ := (hends _ he).2.1 v m' rfl
    obtain ⟨hd, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11⟩ := hx
    have hm : MemHolds L c m' b := ⟨x5, x6, x7, x8, x9, x10⟩
    have hn := small_holds H.ok H.disjoint H.text h6 h5 haway hm
    exact .ret v n' b k h4 hst ⟨hd, x1, x2, x3, x4, hn.ok, hn.disjoint, hn.code, hn.text, hn.frame, hn.agree, x11⟩
      (foot_of H.code h6 h5 (fun p hp => (hps p).mpr hp) hm)
  | trap q st m' t he hst hx =>
    obtain ⟨n', h4, h5, h6⟩ := (hends _ he).2.2 q st m' rfl
    have hm := trap_state_facts hx
    exact .trap q st n' t k h4 hst (trap_state_with hx (small_holds H.ok H.disjoint H.text h6 h5 haway hm))
      (foot_of H.code h6 h5 (fun p hp => (hps p).mpr hp) hm)
  | jump cs' e m' b n' hin h0 hlt hst hcut hrs hkn =>
    obtain ⟨i, rfl, hi⟩ := RunLen.lt_after hlt
    have hp := hrs.1.plus hi
    obtain ⟨fr', n', m2, h4, h5, h6, h7, h8, h9⟩ := (plus_back hb hz hp hf hs hT hchain).resolve_left hw
    cases h4
    have hm := cut_holds hcut
    exact .go cs' e n' b k hin h0 h7 hk hst (cut_other hcut (small_holds H.ok H.disjoint H.text h9 h8 haway hm)) hkn
      (foot_of H.code h9 h8 (fun p hp => (hps p).mpr hp) hm)

end Segments

end Leaf.A

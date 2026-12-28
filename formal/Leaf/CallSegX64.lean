import Leaf.CallSetRun

set_option autoImplicit false

namespace Leaf.X

open Ir (World Module Mem Val FnId Region)
open A64Leaf (Code LeafBody LoadsSized)
open X64Leaf (CodeLoaded MemAgree Layout MemRel CutSpec CutRelX64 ExitAtX64 TrapRelX64 ReachStop StepsUntil runTrapStub)
open X64Leaf.Sim (Ctx LeafOk BlockOk)

structure Foot (L : Layout) (m : Mem) (g : X64.MemFn) (m' : Mem) (g' : X64.MemFn) : Prop where
  keeps : Keeps m m'
  far : ∀ (p : BitVec 64) (b : BitVec 8), g p = some b → L.frameSpan.contains p 1 = false →
    (∀ r ∈ m.live, r.has p 1 = false) → g' p = some b

inductive Seg (X : Ctx) (cs : CutSpec) (s : Ir.State) (a : X64.State) : Prop
  | wrong : GoesWrong X.W X.M s → Seg X cs s a
  | ret (v : Option Val) (m : Mem) (b : X64.State) : Ir.Ends X.W X.M s [] (.ret v m) → ReachStop X.Stop a b →
      ExitAtX64 X.rr X.M X.f X.L X.c X.a0 v m b → Foot X.L s.mem a.mem m b.mem → Seg X cs s a
  | trap (k : Ir.TrapKind) (st : Option Nat) (m : Mem) (b : X64.State) (t : X64Leaf.Term) :
      Ir.Ends X.W X.M s [] (.trap k st m) → ReachStop X.Stop a b → runTrapStub X.c X.tenv b = some t →
      TrapRelX64 X.tenv X.L X.c X.a0 k st m t → Foot X.L s.mem a.mem m t.state.mem → Seg X cs s a
  | go (cs' : CutSpec) (t : Ir.State) (b : X64.State) (k : Nat) : cs' ∈ X.cuts → Ir.Plus X.W X.M s t →
      (0 < k ∨ cs.blk < cs'.blk) → StepsUntil X.Stop k a b → CutRelX64 X.T X.L X.c X.f cs' X.a0 t b →
      Foot X.L s.mem a.mem t.mem b.mem → Seg X cs s a

theorem unguarded_ok {L : Layout} {c : Code} (hL : L.Ok c) : L.unguarded.Ok c := by
  have hz : ∀ s : A64Leaf.Span, s.disjoint ⟨0#64, 0, []⟩ = true := by
    intro s
    unfold A64Leaf.Span.disjoint
    simp
  exact ⟨hL.code, hL.codeAlign, hL.codeFits, hL.frameFits, rfl, hL.codeFrame, hz _, hz _, hL.align,
    hL.frame, hL.size, hL.holes, hL.base, hL.top⟩

def byteOf (g : X64.MemFn) (p : BitVec 64) : UInt8 := UInt8.ofNat ((g p).getD 0#8).toNat

structure Off (L : Layout) (c : Code) (m : Mem) (g : X64.MemFn) (p : BitVec 64) : Prop where
  mapped : ∃ b, g p = some b
  frame : L.frameSpan.contains p 1 = false
  code : c.inBounds p 1 = false
  away : ∀ r ∈ m.live, r.has p 1 = false

theorem big_rel {L : Layout} {c : Code} {m : Mem} {g : X64.MemFn} (hL : L.Ok c) (H : MemRel L c m g) :
    ∀ {ps : List (BitVec 64)}, ps.Nodup → (∀ p ∈ ps, Off L c m g p) → MemRel L.unguarded c (bigMem (byteOf g) m ps) g
  | [], _, _ => by
    have hz : ∀ s : A64Leaf.Span, s.disjoint ⟨0#64, 0, []⟩ = true := by
      intro s
      unfold A64Leaf.Span.disjoint
      simp
    exact ⟨H.ok, fun r hr => ⟨(H.disjoint r hr).1, hz _, (H.disjoint r hr).2.2⟩, H.code, H.text, H.frame, H.agree, H.thread⟩
  | p :: ps, hn, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    have ih := big_rel hL H h2 fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    obtain ⟨b, hb⟩ := hp.mapped
    have e : byteOf g p = UInt8.ofNat b.toNat := by unfold byteOf; rw [hb]; rfl
    show MemRel L.unguarded c (A64Leaf.extraMem (bigMem (byteOf g) m ps) p (byteOf g p)) g
    rw [e]
    exact X64Leaf.mem_extra (L := L.unguarded) (unguarded_ok hL) ih hb hp.frame hp.code (big_away h1 hp.away)

theorem small_rel {L : Layout} {c : Code} {m n m' : Mem} {g g' : X64.MemFn} {v : BitVec 64 → UInt8} {ps : List (BitVec 64)}
    (H : MemRel L c m g) (hk : Stays m n) (hc : Chain v ps n m') (hp : ∀ p ∈ ps, ∀ r ∈ m.live, r.has p 1 = false)
    (H' : MemRel L.unguarded c m' g') : MemRel L c n g' := by
  obtain ⟨h1, _, h3⟩ := hc.live
  have hl := hk.keeps.live
  refine ⟨hk.ok H.ok, fun r hr => H.disjoint r (hl ▸ hr), H'.code, fun r hr hkd i hi => ?_, H'.frame, fun r hr i hi => ?_,
    h3.symm.trans H'.thread⟩
  · have h4 : r ∈ m.live := hl ▸ hr
    dsimp only
    rw [hk.keeps.text r h4 hkd _ (has_byte H.ok h4 hi)]
    exact H.text r h4 hkd i hi
  · have h4 : r ∈ m.live := hl ▸ hr
    have h5 := has_byte H.ok h4 hi
    have h6 := H'.agree r (h1 r hr (by omega)) i hi
    dsimp only at h6 ⊢
    rw [hc.byte fun h => by rw [hp _ h r h4] at h5; cases h5] at h6
    exact h6

theorem foot_of {L : Layout} {c : Code} {m n m' : Mem} {g g' : X64.MemFn} {ps : List (BitVec 64)}
    (hc : CodeLoaded c g) (hk : Stays m n) (hx : Chain (byteOf g) ps n m') (hp : ∀ p, Off L c m g p → p ∈ ps)
    (H' : MemRel L.unguarded c m' g') : Foot L m g n g' := by
  refine ⟨hk.keeps, fun p b hb hf ha => ?_⟩
  cases hin : c.inBounds p 1 with
  | true => rw [X64Leaf.code_kept hc H'.code hin, hb]
  | false =>
    obtain ⟨h1, h2⟩ := hx.live.2.1 p (hp p ⟨⟨b, hb⟩, hf, hin, ha⟩)
    have h3 := (H'.agree _ h1 0 Nat.one_pos).2 (byteOf g p)
    have e : p + BitVec.ofNat 64 0 = p := by simp
    dsimp only at h3
    rw [e] at h3
    rw [h3 h2]
    unfold byteOf
    rw [hb]
    exact congrArg some (A64Leaf.u8ToBv_ofNat b)

structure Twin (L K : Layout) : Prop where
  frame : L.frame = K.frame
  sp : L.entrySp = K.entrySp

theorem Twin.saved {L K : Layout} (h : Twin L K) {a0 a : X64.State} (x : X64Leaf.SavedOk L a0 a) : X64Leaf.SavedOk K a0 a := by
  obtain ⟨_, _, _, e, r, _⟩ := L
  obtain ⟨_, _, _, e', r', _⟩ := K
  obtain ⟨h1, h2⟩ := h
  cases h1; cases h2
  exact ⟨x.ret, x.rbpSlot, x.rbp, x.saved, x.kept⟩

theorem Twin.at_ {L K : Layout} (h : Twin L K) (rel : Int) : L.at rel = K.at rel := by unfold Layout.at; rw [h.sp]

theorem Twin.entry {L K : Layout} (h : Twin L K) {a0 a : X64.State} (x : X64Leaf.AtEntry L a0 a) : X64Leaf.AtEntry K a0 a := by
  obtain ⟨_, _, _, e, r, _⟩ := L
  obtain ⟨_, _, _, e', r', _⟩ := K
  obtain ⟨h1, h2⟩ := h
  cases h1; cases h2
  exact ⟨x.sp, x.ret, x.regs⟩

theorem Twin.body {L K : Layout} (h : Twin L K) {a0 a : X64.State} (x : X64Leaf.AtBody L a0 a) : X64Leaf.AtBody K a0 a :=
  ⟨by rw [x.sp, h.at_, h.frame], h.saved x.saved⟩

theorem Twin.trap {L K : Layout} (h : Twin L K) {tenv : A64Leaf.TrapEnv} {a0 : X64.State} {k : Ir.TrapKind} {st : Option Nat}
    {t : X64Leaf.Term} (x : X64Leaf.TrapAt tenv L a0 k st t) : X64Leaf.TrapAt tenv K a0 k st t := by
  cases t with
  | ud2 a => exact x
  | call a =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := x
    exact ⟨h1, h2, h3, by rw [h4, h.at_, h.frame], h.saved h5⟩

theorem seg_run {X : Ctx} (hX : LeafOk X) {cs : CutSpec} (hcs : cs ∈ X.cuts) (hB : BlockOk X cs) {s : Ir.State} {a : X64.State}
    (hcut : CutRelX64 X.T X.L X.c X.f cs X.a0 s a) (hb : LeafBody X.M X.f) (hz : LoadsSized X.M X.f) : Seg X cs s a := by
  obtain ⟨frames, m⟩ := s
  obtain ⟨e, hfr, hbd⟩ := hcut.frame
  dsimp only at hfr
  subst hfr
  have H := hcut.mem
  have hT : Tidy m := ⟨H.ok.apart, H.ok.fits⟩
  obtain ⟨ps, hnd, hps⟩ := words_of (Off X.L X.c m a.mem)
  have haway : ∀ p ∈ ps, ∀ r ∈ m.live, r.has p 1 = false := fun p hp => ((hps p).mp hp).away
  have hbig := big_rel hcut.layout H hnd fun p hp => (hps p).mp hp
  obtain ⟨_, hchain⟩ := big_ok (v := byteOf a.mem) H.ok hnd haway
  let Y : Ctx := { X with L := X.L.unguarded }
  have T1 : Twin X.L X.L.unguarded := ⟨rfl, rfl⟩
  have T2 : Twin X.L.unguarded X.L := ⟨rfl, rfl⟩
  have hY : LeafOk Y := ⟨hX.body, hX.ops, hX.cuts, unguarded_ok hX.layout, hX.retOut, hX.sp⟩
  let big := bigMem (byteOf a.mem) m ps
  have hcut2 : CutRelX64 Y.T Y.L Y.c Y.f cs Y.a0 ⟨[⟨X.f, cs.blk, 0, e, [], .none⟩], big⟩ a :=
    ⟨unguarded_ok hcut.layout, ⟨e, rfl, hbd⟩, hcut.facts, hcut.pc, hbig,
      fun h => T1.entry (hcut.entry h), fun h => T1.body (hcut.body h), hcut.fs⟩
  by_cases hw : GoesWrong X.W X.M ⟨[⟨X.f, cs.blk, 0, e, [], .none⟩], m⟩
  · exact .wrong hw
  have hends := fun out (h : Ir.Ends X.W X.M ⟨[⟨X.f, cs.blk, 0, e, [], .none⟩], big⟩ [] out) =>
    (ends_back hb hz h rfl rfl hT hchain).resolve_left hw
  have hgo := X64Leaf.Sim.block_go X64Leaf.goals hY (cs := cs) hcs hB hcut2
    (E := fun out => Ir.Ends X.W X.M ⟨[⟨X.f, cs.blk, 0, e, [], .none⟩], big⟩ [] out) (n := .after _ 0)
    (fun w h => (hends _ h).1 w rfl) ⟨.here, fun _ h => h⟩
  have jump : ∀ (cs' : CutSpec) (t : Ir.State) (b : X64.State) (k : Nat) (j : A64Leaf.RunLen), cs' ∈ X.cuts →
      j < .after ⟨[⟨X.f, cs.blk, 0, e, [], .none⟩], big⟩ 0 → (0 < k ∨ cs.blk < cs'.blk) → StepsUntil Y.Stop k a b →
      CutRelX64 Y.T Y.L Y.c Y.f cs' Y.a0 t b →
      A64Leaf.IrEndsInitN X.W X.M j t (fun out => Ir.Ends X.W X.M ⟨[⟨X.f, cs.blk, 0, e, [], .none⟩], big⟩ [] out) →
      Seg X cs ⟨[⟨X.f, cs.blk, 0, e, [], .none⟩], m⟩ a := by
    intro cs' t b k j hin hj hk hrun hcr hend
    obtain ⟨i, rfl, hi⟩ := A64Leaf.RunLen.lt_after hj
    have hp := hend.1.plus hi
    obtain ⟨fr', n', m', rfl, h5, h6, h7, h8, h9⟩ := (plus_back hb hz hp rfl rfl hT hchain).resolve_left hw
    have hm := small_rel H h9 h8 haway hcr.mem
    obtain ⟨e', h10, h11⟩ := hcr.frame
    cases h10
    exact .go cs' _ b k hin h7 hk hrun ⟨hX.layout, ⟨e', rfl, h11⟩, hcr.facts, hcr.pc, hm,
        fun h => T2.entry (hcr.entry h), fun h => T2.body (hcr.body h), hcr.fs⟩
      (foot_of H.code h9 h8 (fun p hp => (hps p).mpr hp) hcr.mem)
  cases hgo with
  | stop out he hr =>
    obtain ⟨h1, h2, h3⟩ := hends out he
    cases out with
    | wrong w => exact absurd rfl (h1 w)
    | ret v m' =>
      obtain ⟨n', h4, h5, h6⟩ := h2 v m' rfl
      obtain ⟨b, hr, hx⟩ := hr
      exact .ret v n' b h4 hr ⟨hx.pc, hx.sp, hx.regs, small_rel H h6 h5 haway hx.mem, hx.value, hx.fs⟩
        (foot_of H.code h6 h5 (fun p hp => (hps p).mpr hp) hx.mem)
    | trap k st m' =>
      obtain ⟨n', h4, h5, h6⟩ := h3 k st m' rfl
      obtain ⟨b, t, hr, ht, hx⟩ := hr
      exact .trap k st n' b t h4 hr ht ⟨T2.trap hx.place, small_rel H h6 h5 haway hx.mem, hx.fs⟩
        (foot_of H.code h6 h5 (fun p hp => (hps p).mpr hp) hx.mem)
  | jump cs' t b k j hin hj hk hrun hcr hend => exact jump cs' t b k j hin hj (.inl hk) hrun hcr hend
  | fall cs' t b k j hin hj hlt hrun hcr hend => exact jump cs' t b k j hin hj (.inr hlt) hrun hcr hend

end Leaf.X

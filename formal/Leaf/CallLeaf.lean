import Leaf.PartX64
import Leaf.Probed
import X64Leaf.Footprint
import X64Leaf.EveryRun

set_option autoImplicit false

namespace Leaf

open Ir (World Module Mem Val FnId Region Frame)
open A64Leaf (LeafBody LoadsSized isLeafOp Extra)

theorem apart_of {l : List Region} (h : l.Pairwise fun a b => a.apart b = true) {a b : Region} (ha : a ∈ l) (hb : b ∈ l)
    (hn : a ≠ b) : a.apart b = true ∨ b.apart a = true := by
  induction h with
  | nil => cases ha
  | cons h1 _ ih =>
    rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
    · exact absurd (ha.trans hb.symm) hn
    · exact .inl (ha ▸ h1 _ hb)
    · exact .inr (hb ▸ h1 _ ha)
    · exact ih ha hb

structure Tidy (n : Mem) : Prop where
  apart : n.live.Pairwise fun a b => a.apart b = true
  fits : ∀ r ∈ n.live, r.base.toNat + r.size ≤ 2 ^ 64

structure Keeps (n m : Mem) : Prop where
  live : m.live = n.live
  text : ∀ r ∈ n.live, r.kind = .text → ∀ x, r.has x 1 = true → m.byte x = n.byte x

theorem Keeps.refl (n : Mem) : Keeps n n := ⟨rfl, fun _ _ _ _ _ => rfl⟩

theorem Keeps.trans {a b c : Mem} (h : Keeps a b) (k : Keeps b c) : Keeps a c :=
  ⟨k.live.trans h.live, fun r hr hk x hx => (k.text r (h.live ▸ hr) hk x hx).trans (h.text r hr hk x hx)⟩

theorem Keeps.tidy {a b : Mem} (h : Keeps a b) (k : Tidy a) : Tidy b := ⟨h.live ▸ k.apart, h.live ▸ k.fits⟩

theorem Keeps.write {n : Mem} (h : Tidy n) {a : Ir.Word} {cs : Ir.Cells} (hr : n.reach a cs.length true = none) :
    Keeps n (n.write a cs) := by
  refine ⟨Ir.Mem.write_live _ _ _, fun r hm hk x hx => A64Leaf.mem_byte_write_other _ _ _ _ fun j hj e => ?_⟩
  obtain ⟨q, hq, hh, ht⟩ := A64Leaf.mem_reach_write_some (by omega) hr
  have h1 := h.fits q hq
  have hne : r ≠ q := fun e => ht (e ▸ hk)
  have h2 : r.base.toNat + r.size ≤ q.base.toNat ∨ q.base.toNat + q.size ≤ r.base.toNat := by
    rcases apart_of h.apart hm hq hne with h2 | h2 <;>
      simp only [Region.apart, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h2 <;> omega
  unfold Region.has at hx hh
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx hh
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat] at hx
  omega

theorem act_keeps {F : Ir.Fixed} {B : Ir.Tables} {n : Mem} (h : Tidy n) {fill : Ir.Raw} {op : Ir.Op} {ty : Option Ir.Ty}
    {tys : List (Option Ir.Ty)} {as : List Val} (hl : isLeafOp op = true) {v : Option Val} {n' : Mem}
    (ha : Ir.act F B n fill op ty tys as = .val v n') : Keeps n n' := by
  by_cases hs : op = .store
  · subst hs
    unfold Ir.act at ha
    dsimp only at ha
    split at ha
    · unfold Ir.Fixed.lanes at ha
      dsimp only at ha
      split at ha <;> cases ha
      exact .refl _
    · unfold Ir.storeAt at ha
      split at ha
      · cases ha
      · rename_i hr
        cases ha
        refine Keeps.write h ?_
        rw [Ir.store_length]
        exact hr
  · have e : n' = n := by
      unfold Ir.act at ha
      dsimp only at ha
      split at ha
      · unfold Ir.Fixed.lanes at ha
        dsimp only at ha
        split at ha <;> cases ha
        rfl
      · cases op <;> try (cases hl; done)
        case store => exact absurd rfl hs
        case load => exact Ir.loadAt_val ha
        case threadBlock =>
          dsimp only at ha
          split at ha
          · exact Ir.loadAt_val ha
          · cases ha; rfl
        all_goals
          dsimp only at ha
          repeat' split at ha
          all_goals first | cases ha; rfl | cases ha
    rw [e]
    exact .refl _

theorem act_here {F : Ir.Fixed} {B : Ir.Tables} {n : Mem} {fill : Ir.Raw} {op : Ir.Op} {ty : Option Ir.Ty}
    {tys : List (Option Ir.Ty)} {as : List Val} (hl : isLeafOp op = true) :
    (∀ g as' st, Ir.act F B n fill op ty tys as ≠ .call g as' st) ∧ (∀ o as', Ir.act F B n fill op ty tys as ≠ .ask o as') := by
  unfold Ir.act
  dsimp only
  split
  · unfold Ir.Fixed.lanes
    dsimp only
    split <;> exact ⟨fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
  · cases op <;> try (cases hl; done)
    case load => dsimp only; unfold Ir.loadAt; split <;> exact ⟨fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
    case threadBlock =>
      dsimp only
      unfold Ir.loadAt
      split <;> (try split) <;> exact ⟨fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
    case store => dsimp only; unfold Ir.storeAt; split <;> exact ⟨fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
    case arith o =>
      dsimp only
      generalize Ir.Arith.run _ _ _ _ = r
      cases r <;> exact ⟨fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩
    all_goals
      dsimp only
      repeat' split
      all_goals exact ⟨fun _ _ _ e => (by cases e), fun _ _ e => (by cases e)⟩

inductive Plain (n : Mem) (fr : Frame) : Ir.Out → Prop
  | wrong (w : Ir.Wrong) : Plain n fr (.fin (.wrong w))
  | next (fr' : Frame) (n' : Mem) : fr'.fn = fr.fn → fr'.slots = [] → Keeps n n' → Plain n fr (.next ⟨[fr'], n'⟩)
  | ret (v : Option Val) (n' : Mem) : Keeps n n' → Plain n fr (.fin (.ret v n'))
  | trap (k : Ir.TrapKind) (s : Option Nat) (n' : Mem) : Keeps n n' → Plain n fr (.fin (.trap k s n'))

theorem jump_plain {F : Ir.Fixed} {M : Module} {fr : Frame} {n : Mem} {t : Ir.Target} (hs : fr.slots = []) :
    Plain n fr (Ir.jump F M fr [] n t) := by
  unfold Ir.jump
  split
  · exact .wrong _
  · exact .next _ _ rfl hs (.refl _)

theorem step_plain {F : Ir.Fixed} {M : Module} {c : Ir.Choice} {fr : Frame} {n : Mem} (h : Tidy n) (hs : fr.slots = [])
    (hb : LeafBody M fr.fn) (hz : LoadsSized M fr.fn) : Plain n fr (Ir.step F M c ⟨[fr], n⟩) := by
  unfold Ir.step
  dsimp only
  cases hbk : M.block? fr.fn fr.blk with
  | none => exact .wrong _
  | some b =>
    dsimp only
    cases hi : b.insts[fr.pos]? with
    | some i =>
      dsimp only
      have hm := Array.mem_toList_iff.mpr (Array.mem_of_getElem? hi)
      obtain ⟨hl, hns⟩ := hb _ b hbk i hm
      unfold Ir.stepInst
      rw [ite_eq_right hns]
      cases ha : Ir.act F M.tab n c.fill i.op i.ty i.tys (i.args.map (Ir.opnd F M.tab fr.env)) with
      | val v n' => exact .next _ _ rfl hs (act_keeps h hl ha)
      | trap k => exact .trap _ _ _ (.refl _)
      | wrong w => exact .wrong _
      | call g as' st => exact absurd ha ((act_here hl).1 g as' st)
      | ask o as' => exact absurd ha ((act_here hl).2 o as')
    | none =>
      dsimp only
      unfold Ir.stepTerm
      cases b.term with
      | br t => exact jump_plain hs
      | cbr o t u => exact jump_plain hs
      | switch o cs d => exact jump_plain hs
      | ret o =>
        dsimp only
        rw [hs, A64Leaf.close_nil]
        exact .ret _ _ (.refl _)
      | unreachable => exact .wrong _

def GoesWrong (W : World) (M : Module) (s : Ir.State) : Prop := ∃ w, Ir.Ends W M s [] (.wrong w)

theorem wrong_pre {W : World} {M : Module} {s t : Ir.State} (h : Ir.Step W M s [] t) (k : GoesWrong W M t) : GoesWrong W M s := by
  obtain ⟨w, s', c, h1, h2⟩ := k
  exact ⟨w, s', c, .more (tr := []) h h1, h2⟩

theorem leaf_keeps {W : World} {M : Module} {f : FnId} (hb : LeafBody M f) (hz : LoadsSized M f) {s : Ir.State} {e : Ir.End}
    (h : Ir.Ends W M s [] e) : ∀ {fr : Frame} {n : Mem}, s = ⟨[fr], n⟩ → fr.fn = f → fr.slots = [] → Tidy n →
      (∀ v n', e = .ret v n' → Keeps n n') ∧ (∀ k st n', e = .trap k st n' → Keeps n n') := by
  obtain ⟨s', c, hr, hf⟩ := h
  generalize ht : ([] : List Ir.Event) = tr at hr
  induction hr with
  | here s =>
    rintro fr n rfl rfl hs hn
    have k := step_plain (F := W.toFixed) (c := c) hn hs hb hz
    rw [hf] at k
    refine ⟨?_, ?_⟩
    · rintro v n' rfl; cases k; assumption
    · rintro v st n' rfl; cases k; assumption
  | more h1 _ ih =>
    obtain ⟨h2, h3⟩ := List.append_eq_nil_iff.mp ht.symm
    subst h2 h3
    rintro fr n rfl rfl hs hn
    cases h1 with
    | @silent d _ _ h1 =>
      have k := step_plain (F := W.toFixed) (c := d) hn hs hb hz
      rw [h1] at k
      cases k with
      | next fr' n' h4 h5 h6 =>
        obtain ⟨i1, i2⟩ := ih hf rfl rfl h4 h5 (h6.tidy hn)
        exact ⟨fun v m e => h6.trans (i1 v m e), fun k st m e => h6.trans (i2 k st m e)⟩

theorem leaf_back {W : World} {M : Module} {f : FnId} (hb : LeafBody M f) (hz : LoadsSized M f) {p : Ir.Word} {x : UInt8}
    {s : Ir.State} {e : Ir.End} (h : Ir.Ends W M s [] e) :
    ∀ {fr : Frame} {n m : Mem}, s = ⟨[fr], m⟩ → fr.fn = f → fr.slots = [] → Tidy n → Extra p x n m →
      GoesWrong W M ⟨[fr], n⟩ ∨ ((∀ w, e ≠ .wrong w) ∧ (∀ v m', e = .ret v m' → ∃ n', Extra p x n' m') ∧
        (∀ k st m', e = .trap k st m' → ∃ n', Extra p x n' m')) := by
  obtain ⟨s', c, hr, hf⟩ := h
  generalize ht : ([] : List Ir.Event) = tr at hr
  induction hr with
  | here s =>
    rintro fr n m rfl rfl hs hn hx
    have k := step_plain (F := W.toFixed) (c := c) hn hs hb hz
    obtain ⟨g1, g2, g3⟩ := A64Leaf.step_extra (F := W.toFixed) (c := c) hx hs hb hz
    cases ho : Ir.step W.toFixed M c ⟨[fr], n⟩ with
    | next t =>
      obtain ⟨fr', n', m', _, _, _, h1, _⟩ := g1 _ ho
      rw [h1] at hf
      cases hf
    | noChoice => rw [ho] at k; cases k
    | ask o as r => rw [ho] at k; cases k
    | fin e' =>
      cases e' with
      | wrong w => exact .inl ⟨w, _, c, .here _, ho⟩
      | ret v n' =>
        obtain ⟨m', h1, h2⟩ := g2 _ _ ho
        rw [h1] at hf
        cases hf
        exact .inr ⟨fun w e => (by cases e), fun v m' e => (by cases e; exact ⟨_, h2⟩), fun _ _ _ e => (by cases e)⟩
      | trap q st n' =>
        obtain ⟨m', h1, h2⟩ := g3 _ _ _ ho
        rw [h1] at hf
        cases hf
        exact .inr ⟨fun w e => (by cases e), fun _ _ e => (by cases e), fun _ _ m' e => (by cases e; exact ⟨_, h2⟩)⟩
  | more h1 _ ih =>
    obtain ⟨h2, h3⟩ := List.append_eq_nil_iff.mp ht.symm
    subst h2 h3
    rintro fr n m rfl rfl hs hn hx
    cases h1 with
    | @silent d _ _ h1 =>
      have k := step_plain (F := W.toFixed) (c := d) hn hs hb hz
      obtain ⟨g1, g2, g3⟩ := A64Leaf.step_extra (F := W.toFixed) (c := d) hx hs hb hz
      cases ho : Ir.step W.toFixed M d ⟨[fr], n⟩ with
      | next t =>
        rw [ho] at k
        cases k with
        | next fr' n' h4 h5 h6 =>
          obtain ⟨fr2, n2, m2, e1, _, _, h7, h8⟩ := g1 _ ho
          cases e1
          rw [h1] at h7
          cases h7
          rcases ih hf rfl rfl h4 h5 (h6.tidy hn) h8 with h9 | h9
          · exact .inl (wrong_pre (.silent ho) h9)
          · exact .inr h9
      | noChoice => rw [ho] at k; cases k
      | ask o as r => rw [ho] at k; cases k
      | fin e' =>
        cases e' with
        | wrong w => exact .inl ⟨w, _, d, .here _, ho⟩
        | ret v n' =>
          obtain ⟨m', h7, _⟩ := g2 _ _ ho
          rw [h1] at h7
          cases h7
        | trap q st n' =>
          obtain ⟨m', h7, _⟩ := g3 _ _ _ ho
          rw [h1] at h7
          cases h7

end Leaf

namespace Leaf.X

open Ir (World Module Mem Val FnId Region)
open A64Leaf (Code TrapEnv CheckConfig FnHint initLeafIrState extraMem extraMem_extra init_frame u8ToBv)
open X64Leaf (CodeLoaded MemAgree Layout EntryRelX64 ExitRelX64 TrapRelX64 checkLeafX64 frameOfHint retAddr leafStop
  ReachStop StepsUntil runTrapStub decodeTrapStub Untouched argRegs decodeAt Term Shape)

theorem read_in {c : Code} {x : BitVec 64} {b : BitVec 8} (h : c.readU8 x = some b) :
    c.base.toNat ≤ x.toNat ∧ x.toNat < c.base.toNat + c.size := by
  unfold Code.readU8 at h
  split at h
  · rename_i h1; unfold Code.size; omega
  · cases h

theorem in_iff {c : Code} (hf : c.base.toNat + c.size ≤ 2 ^ 64) {x : BitVec 64} :
    c.inBounds x 1 = true ↔ c.base.toNat ≤ x.toNat ∧ x.toNat < c.base.toNat + c.size := by
  unfold Code.inBounds
  unfold Code.size at hf ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem read_some {c : Code} {x : BitVec 64} (h : c.inBounds x 1 = true) : ∃ b, c.readU8 x = some b := by
  unfold Code.inBounds at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold Code.readU8
  rw [dite_eq_left ⟨by omega, by omega⟩]
  exact ⟨_, rfl⟩

theorem out_none {c : Code} {x : BitVec 64} (hf : c.base.toNat + c.size ≤ 2 ^ 64) (h : c.inBounds x 1 = false) :
    c.readU8 x = none := by
  cases hr : c.readU8 x with
  | none => rfl
  | some b => rw [(in_iff hf).mpr (read_in hr)] at h; cases h

theorem loaded_at {c : Code} {g : X64.MemFn} (h : CodeLoaded c g) {x : BitVec 64} (hx : c.inBounds x 1 = true) :
    g x = c.readU8 x := by
  unfold Code.inBounds at hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
  have h1 := h (x.toNat - c.base.toNat) (by unfold Code.size; omega)
  have e : c.base + BitVec.ofNat 64 (x.toNat - c.base.toNat) = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := x.isLt
    omega
  rw [e] at h1
  exact h1

theorem loaded_of {c : Code} (hf : c.base.toNat + c.size ≤ 2 ^ 64) {g : X64.MemFn}
    (h : ∀ x, c.inBounds x 1 = true → g x = c.readU8 x) : CodeLoaded c g := by
  intro i hi
  refine h _ ((in_iff hf).mpr ?_)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem decode_out {c : Code} (hf : c.base.toNat + c.size ≤ 2 ^ 64) {pc : BitVec 64} (h : c.inBounds pc 1 = false) : decodeAt c pc = none := by
  have h1 : c.readU8 pc = none := by
    cases hr : c.readU8 pc with
    | none => rfl
    | some b =>
      have h2 := read_in hr
      have h3 := pc.isLt
      unfold Code.inBounds at h
      unfold Code.size at h2 hf
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at h
      omega
  have h2 : X64.fetch c.readU8 pc X64.maxLen = [] := by
    show (match c.readU8 pc with
      | some b => b :: X64.fetch c.readU8 (pc + 1#64) 14
      | none => []) = _
    rw [h1]
  unfold decodeAt
  rw [h2]
  rfl

theorem no_stub {c : Code} (hf : c.base.toNat + c.size ≤ 2 ^ 64) {tenv : TrapEnv} {pc : BitVec 64} (h : c.inBounds pc 1 = false) :
    (decodeTrapStub c tenv pc).isSome = false := by
  unfold decodeTrapStub X64Leaf.stubSet
  rw [decode_out hf h]
  dsimp only
  cases tenv.handlerPc with
  | none => rfl
  | some h => dsimp only; split <;> rfl

section Leaves

variable {cfg : CheckConfig} {W : World} {M : Module} {f : FnId} {c : Code} {hint : FnHint} {tenv : TrapEnv} {L : Layout}
  {args : List Val} {m0 : Mem} {a0 : X64.State}

theorem leaf_untouched (hck : checkLeafX64 cfg M c hint tenv f = .ok ()) (hL : L.frame = frameOfHint hint)
    (hE : EntryRelX64 M f L c args m0 a0) (hw : ¬ GoesWrong W M (initLeafIrState M f args m0)) {a' : X64.State}
    (hr : ReachStop (leafStop c tenv (retAddr L a0)) a0 a') :
    (a'.rip = retAddr L a0 → CodeLoaded c a'.mem → Untouched L m0 a0 a'.mem) ∧
      (∀ t, runTrapStub c tenv a' = some t → CodeLoaded c t.state.mem → Untouched L m0 a0 t.state.mem) := by
  have hb := X64Leaf.accepted_leafBody hck
  have hf : c.base.toNat + c.size ≤ 2 ^ 64 := by
    have h1 := hE.layout.codeFits
    rw [hE.layout.code] at h1
    exact of_decide_eq_true h1
  have hT : Tidy m0 := ⟨hE.mem.ok.apart, hE.mem.ok.fits⟩
  obtain ⟨hd, b0, hh⟩ := hE.head
  have key : ∀ (p : BitVec 64) (b : BitVec 8), a0.mem p = some b → L.frameSpan.contains p 1 = false →
      c.inBounds p 1 = false → (∀ r ∈ m0.live, r.has p 1 = false) → leafStop c tenv (retAddr L a0) a' →
      (∃ v m, ExitRelX64 M f L.unguarded c a0 v m a' ∧ a'.mem p = some b) ∨
        (∃ t, runTrapStub c tenv a' = some t ∧ t.state.mem p = some b) := by
    intro p b hb1 hfr hc haway hs
    have hx := extraMem_extra (x := UInt8.ofNat b.toNat) hE.mem.ok haway
    have hE2 := X64Leaf.entry_extra hE hb1 hfr hc haway
    cases X64Leaf.leaf_machine_run (W := W) (L := L.unguarded) hck hL hE2 with
    | wrong h =>
      obtain ⟨w, h⟩ := h
      rw [init_frame hh.block] at h hw
      rcases leaf_back hb.1 hb.2 h rfl rfl rfl hT hx with h1 | ⟨h1, _⟩
      · exact absurd h1 hw
      · exact absurd rfl (h1 w)
    | forever _ h =>
      obtain ⟨k, hk⟩ := hr
      exact (X64Leaf.forever_not_stop hk hs h).elim
    | ends e he hn hre =>
      rw [init_frame hh.block] at he hw
      rcases leaf_back hb.1 hb.2 he rfl rfl rfl hT hx with h1 | ⟨_, h2, h3⟩
      · exact absurd h1 hw
      · obtain ⟨k, hk⟩ := hr
        cases e with
        | wrong w => exact absurd rfl (hn w)
        | ret v m =>
          obtain ⟨a2, ⟨k2, hr2⟩, hx2⟩ := hre
          have e : a' = a2 := hk.unique hs hr2 (.inl hx2.pc)
          subst e
          obtain ⟨n', hn'⟩ := h2 v m rfl
          exact .inl ⟨v, m, hx2, X64Leaf.kept_of_agree hn' hx2.mem.agree⟩
        | trap q st m =>
          obtain ⟨a2, t2, ⟨k2, hr2⟩, ht2, hx2⟩ := hre
          have e : a' = a2 := hk.unique hs hr2 (.inr (X64Leaf.stub_stop ht2))
          subst e
          obtain ⟨n', hn'⟩ := h3 q st m rfl
          exact .inr ⟨t2, ht2, X64Leaf.kept_of_agree hn' hx2.mem.agree⟩
  refine ⟨fun hpc hcode p b hb1 hfr haway => ?_, fun t ht hcode p b hb1 hfr haway => ?_⟩
  · cases hc : c.inBounds p 1 with
    | true => rw [X64Leaf.code_kept hE.mem.code hcode hc, hb1]
    | false =>
      rcases key p b hb1 hfr hc haway (.inl hpc) with ⟨_, _, _, h⟩ | ⟨t, ht, _⟩
      · exact h
      · have h1 := X64Leaf.stub_stop ht
        rw [hpc, no_stub hf hE.retOut] at h1
        cases h1
  · cases hc : c.inBounds p 1 with
    | true => rw [X64Leaf.code_kept hE.mem.code hcode hc, hb1]
    | false =>
      rcases key p b hb1 hfr hc haway (.inr (X64Leaf.stub_stop ht)) with ⟨_, _, h1, _⟩ | ⟨t2, ht2, h⟩
      · have h2 := X64Leaf.stub_stop ht
        rw [h1.pc] at h2
        have h3 : retAddr L.unguarded a0 = retAddr L a0 := rfl
        rw [h3, no_stub hf hE.retOut] at h2
        cases h2
      · rw [ht] at ht2
        cases ht2
        exact h

end Leaves

structure Inside (c d : Code) : Prop where
  low : d.base.toNat ≤ c.base.toNat
  high : c.base.toNat + c.size ≤ d.base.toNat + d.size
  same : ∀ x, c.inBounds x 1 = true → c.readU8 x = d.readU8 x

def leafAbi (h : Ir.Head) : Abi X64.Reg where
  args := (argRegs.take h.params.length).map fun r => [.reg r]
  ret := if h.ret.isSome then [X64.Reg.rax] else []
  stack := 0
  out := none

theorem path_of {Stop : X64.State → Prop} {n : Nat} {a b : X64.State} (h : StepsUntil Stop n a b) : Path n a b := by
  induction h with
  | zero => exact .here _
  | succ _ h1 _ ih => exact .more h1 ih

theorem path_of_run : ∀ {n : Nat} {a b : X64.State}, X64Leaf.runSteps n a = some b → Path n a b
  | 0, a, b, h => by cases h; exact .here _
  | n + 1, a, b, h => by
    unfold X64Leaf.runSteps at h
    split at h
    · rename_i s hs; exact .more hs (path_of_run h)
    · cases h

theorem reach_of {P : Prog X64.Reg} {M : Module} {n : Nat} {a b : X64.State} (h : Path n a b) : Reach (contract P M) a b := by
  induction h with
  | here => exact .here _
  | more h1 _ ih => exact .more h1 ih

theorem overlap {r : Region} {s : A64Leaf.Span} (hr : r.base.toNat + r.size ≤ 2 ^ 64) (hs : s.base.toNat + s.size ≤ 2 ^ 64)
    (h : ∀ x : BitVec 64, r.has x 1 = true → s.base.toNat ≤ x.toNat → x.toNat < s.base.toNat + s.size → False) :
    (A64Leaf.regionSpan r).disjoint s = true := by
  unfold A64Leaf.Span.disjoint A64Leaf.regionSpan
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  by_cases h1 : r.size = 0
  · exact .inl (.inl (.inl h1))
  by_cases h2 : s.size = 0
  · exact .inl (.inl (.inr h2))
  by_cases h3 : r.base.toNat + r.size ≤ s.base.toNat
  · exact .inl (.inr h3)
  by_cases h4 : s.base.toNat + s.size ≤ r.base.toNat
  · exact .inr (.inl h4)
  exfalso
  by_cases h5 : r.base.toNat ≤ s.base.toNat
  · refine h s.base ?_ (Nat.le_refl _) (by omega)
    unfold Region.has
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  · refine h r.base ?_ (by omega) (by omega)
    unfold Region.has
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega

def Lack (P : Prog X64.Reg) (s own : Nat) (x : BitVec 64) : Prop := s ≤ x.toNat + own ∧ x.toNat < P.lo

instance (P : Prog X64.Reg) (s own : Nat) (x : BitVec 64) : Decidable (Lack P s own x) := inferInstanceAs (Decidable (_ ∧ _))

def fill (P : Prog X64.Reg) (s own : Nat) (g : X64.MemFn) : X64.MemFn := fun x => if Lack P s own x then some 0#8 else g x

section Fits

variable {cfg : CheckConfig} {W : World} {P : Prog X64.Reg} {M : Module} {f : FnId} {hint : FnHint} {args : List Val} {m0 : Mem}
  {a0 : X64.State}

theorem fill_part {own : Nat} (hP : P.Ok) (ho : P.lo + own + 16 ≤ (sp a0).toNat + P.guard) (hs : P.lo ≤ (sp a0).toNat) {t : Nat}
    (hm : MemOk P t m0 a0.mem) : Part P.InGuard (Lack P (sp a0).toNat own) a0.mem (fill P (sp a0).toNat own a0.mem) := by
  have hl := hP.low
  refine ⟨hm.guard, fun x hx => (ite_eq_right hx).symm, fun x hx => ?_, fun x i hi hx => ?_⟩
  · unfold Lack at hx; unfold Prog.InGuard; omega
  · unfold Lack at hx
    unfold Prog.InGuard
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hx
    have := x.isLt
    omega

theorem leaf_entry (hP : P.Ok) (hck : checkLeafX64 cfg M (P.body f) hint P.tenv f = .ok ()) (hin : Inside (P.body f) P.code)
    (habi : ∀ h, M.head? f = some h → P.abi f = leafAbi h) (hloop : P.loops f = false)
    (ho : P.lo + (24 + (frameOfHint hint).locals) + 16 ≤ (sp a0).toNat + P.guard) (E : Enter P M f args m0 a0) :
    EntryRelX64 M f (X64Leaf.Sim.quietLayout (P.body f) (sp a0) (frameOfHint hint) a0.fs) (P.body f) args m0
      { a0 with mem := fill P (sp a0).toNat (24 + (frameOfHint hint).locals) a0.mem } := by
  obtain ⟨⟨hd, b0, S⟩, M', _, hck'⟩ := X64Leaf.accepted_parts hck
  obtain ⟨hok, hal⟩ := X64Leaf.Sim.closed_frame X64Leaf.goals.cut.frame hck'
  obtain ⟨h, b, h1, h2, _, _, _, hargs⟩ := E.head
  rw [S.head] at h1; cases h1
  rw [S.block] at h2; cases h2
  have ha := habi hd S.head
  have hst : (P.abi f).stack = 0 := by rw [ha]; rfl
  have hlow := E.low
  have hhigh := E.high
  have htop : P.top f (sp a0).toNat = (sp a0).toNat + 8 := by unfold Prog.top; rw [hst]
  rw [htop] at hhigh
  have hh := hP.hi
  have hg := hP.low
  have hfit := hP.fits
  have hi1 := hin.low
  have hi2 := hin.high
  have hap := hP.apart
  have hcf : (P.body f).base.toNat + (P.body f).size ≤ 2 ^ 64 := by omega
  have hz : ∀ s : A64Leaf.Span, s.disjoint ⟨0#64, 0, []⟩ = true := by
    intro s; unfold A64Leaf.Span.disjoint; simp
  have hb : (sp a0 - BitVec.ofNat 64 (24 + (frameOfHint hint).locals)).toNat =
      (sp a0).toNat - (24 + (frameOfHint hint).locals) := sub_toNat (by omega)
  have hsize : (frameOfHint hint).bytes = 32 + (frameOfHint hint).locals := rfl
  have hB : ∀ x : BitVec 64, (sp a0).toNat ≤ x.toNat + (24 + (frameOfHint hint).locals) → x.toNat < (sp a0).toNat + 8 →
      Below P (P.top f (sp a0).toNat) x := by
    intro x h3 h4
    unfold Below
    omega
  have hC : ∀ x, (P.body f).inBounds x 1 = true → P.code.inBounds x 1 = true ∧
      ¬ Lack P (sp a0).toNat (24 + (frameOfHint hint).locals) x := by
    intro x hx
    have h3 := (in_iff hcf).mp hx
    refine ⟨(in_iff hfit).mpr (by omega), ?_⟩
    unfold Lack
    omega
  refine ⟨⟨hd, _, S.entry hargs.1 ?_⟩, ⟨rfl, hal, decide_eq_true hcf, ?_, rfl, ?_, hz _, hz _, E.align, hok, rfl, rfl, ?_,
    by show (sp a0).toNat + 8 < 2 ^ 64; omega⟩, ⟨E.mem.ok, ?_, ?_, ?_, ?_, ?_, E.block.symm⟩, E.pc, rfl, ?_, rfl⟩
  · intro k t v x ht hv hx
    rw [X64Leaf.argWord_plain (X64Leaf.accepted_clean hck)] at hx
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hx
    have h3 : (P.abi f).args[k]? = some [.reg r] := by
      rw [ha]
      show ((argRegs.take hd.params.length).map fun r => [Loc.reg r])[k]? = _
      have hk : k < hd.params.length := (List.getElem?_eq_some_iff.mp ht).1
      rw [List.getElem?_map, List.getElem?_take_of_lt hk, hr]
      rfl
    obtain ⟨w, h4, h5⟩ := (held_scalar (S.scalar t (List.mem_of_getElem? ht))).mp (hargs.2.2 k t v _ ht hv h3)
    cases h4
    exact h5
  · refine decide_eq_true ?_
    show (sp a0 - BitVec.ofNat 64 (24 + (frameOfHint hint).locals)).toNat + (32 + (frameOfHint hint).locals) ≤ 2 ^ 64
    omega
  · unfold X64Leaf.Sim.quietLayout A64Leaf.Span.disjoint
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  · show (sp a0 - BitVec.ofNat 64 (24 + (frameOfHint hint).locals)).toNat + 24 + (frameOfHint hint).locals = (sp a0).toNat
    omega
  · intro r hr
    refine ⟨overlap (E.mem.ok.fits r hr) ?_ fun x hx h3 h4 => ?_, hz _, fun hk => overlap (E.mem.ok.fits r hr) hcf fun x hx h3 h4 => ?_⟩
    · show (sp a0 - BitVec.ofNat 64 (24 + (frameOfHint hint).locals)).toNat + (32 + (frameOfHint hint).locals) ≤ 2 ^ 64
      omega
    · have h3 : (sp a0 - BitVec.ofNat 64 (24 + (frameOfHint hint).locals)).toNat ≤ x.toNat := h3
      have h4 : x.toNat < (sp a0 - BitVec.ofNat 64 (24 + (frameOfHint hint).locals)).toNat + (32 + (frameOfHint hint).locals) := h4
      exact (E.mem.off r hr x hx).1 (hB x (by omega) (by omega))
    · have h5 := (E.mem.off r hr x hx).2 hk
      rw [(hC x ((in_iff hcf).mpr ⟨h3, h4⟩)).1] at h5
      cases h5
  · refine loaded_of hcf fun x hx => ?_
    obtain ⟨h3, h4⟩ := hC x hx
    show fill P _ _ a0.mem x = _
    unfold fill
    rw [ite_eq_right h4, loaded_at E.mem.code h3, hin.same x hx]
  · intro r hr hk i hi x hx
    rw [E.mem.text r hr hk i hi (hC x hx).1, hin.same x hx]
  · intro i hi
    have hi : i < 32 + (frameOfHint hint).locals := hi
    show ∃ b, fill P _ _ a0.mem (sp a0 - BitVec.ofNat 64 (24 + (frameOfHint hint).locals) + BitVec.ofNat 64 i) = some b
    have h3 : (sp a0 - BitVec.ofNat 64 (24 + (frameOfHint hint).locals) + BitVec.ofNat 64 i).toNat =
        (sp a0).toNat - (24 + (frameOfHint hint).locals) + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, hb]
      omega
    revert h3
    generalize sp a0 - BitVec.ofNat 64 (24 + (frameOfHint hint).locals) + BitVec.ofNat 64 i = x
    intro h3
    unfold fill
    by_cases h4 : Lack P (sp a0).toNat (24 + (frameOfHint hint).locals) x
    · rw [ite_eq_left h4]; exact ⟨_, rfl⟩
    · rw [ite_eq_right h4]
      unfold Lack at h4
      exact E.mem.stack x (by omega) (by omega)
  · intro r hr i hi
    have h3 := has_byte E.mem.ok hr hi
    dsimp only
    have h4 : ¬ Lack P (sp a0).toNat (24 + (frameOfHint hint).locals) (r.base + BitVec.ofNat 64 i) := by
      intro h4
      unfold Lack at h4
      exact (E.mem.off r hr _ h3).1 (hB _ h4.1 (by omega))
    show (∃ b, fill P _ _ a0.mem _ = some b) ∧ ∀ b : UInt8, _ → fill P _ _ a0.mem _ = _
    unfold fill
    rw [ite_eq_right h4]
    exact E.mem.agree r hr i hi
  · have h3 : X64.load64 (fill P (sp a0).toNat (24 + (frameOfHint hint).locals) a0.mem) (sp a0) = X64.load64 a0.mem (sp a0) := by
      refine load64_congr fun j hj => ?_
      have h4 := off_add (a := sp a0) (by omega) hj
      unfold fill
      rw [ite_eq_right]
      unfold Lack
      omega
    obtain ⟨r, hr⟩ := load64_some (E.mem.mapped (a := sp a0) hlow (by omega) hh)
    show (P.body f).inBounds ((X64.load64 (fill P _ _ a0.mem) (sp a0)).getD 0#64) 1 = false
    rw [h3, hr]
    exact E.back hloop r hr

theorem agree_byte {m : Mem} {g : X64.MemFn} (h : MemAgree m g) {r : Region} (hr : r ∈ m.live) {x : BitVec 64}
    (hx : r.has x 1 = true) : ∃ b : BitVec 8, g x = some b := by
  unfold Region.has at hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
  have h1 := (h r hr (x.toNat - r.base.toNat) (by omega)).1
  have e : r.base + BitVec.ofNat 64 (x.toNat - r.base.toNat) = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := x.isLt
    omega
  rw [e] at h1
  exact h1

theorem cut_same {E D : BitVec 64 → Prop} {b b' : X64.State} (h : Cut E D b b') :
    b.gprs = b'.gprs ∧ b.rip = b'.rip ∧ (b.fs = b'.fs ∧ ∀ x, E x → b.mem x = none) ∧ ∀ x, ¬ D x → b.mem x = b'.mem x := by
  obtain ⟨g, rfl, h⟩ := h
  exact ⟨rfl, rfl, ⟨rfl, h.gone⟩, h.same⟩

theorem leaf_code (hP : P.Ok) (hin : Inside (P.body f) P.code)
    (ho : P.lo + (24 + (frameOfHint hint).locals) + 16 ≤ (sp a0).toNat + P.guard) (E : Enter P M f args m0 a0) (hst : (P.abi f).stack = 0) {m : Mem} {g' g : X64.MemFn} (K : Keeps m0 m)
    (hc : CodeLoaded (P.body f) g') (ha : MemAgree m g')
    (hU : Untouched (X64Leaf.Sim.quietLayout (P.body f) (sp a0) (frameOfHint hint) a0.fs) m0
      { a0 with mem := fill P (sp a0).toNat (24 + (frameOfHint hint).locals) a0.mem } g')
    (hg : ∀ x, ¬ Lack P (sp a0).toNat (24 + (frameOfHint hint).locals) x → g x = g' x) :
    CodeLoaded P.code g ∧ MemAgree m g ∧
      ∀ (x : BitVec 64) (b : BitVec 8), a0.mem x = some b → ¬ Below P (P.top f (sp a0).toNat) x →
        (∀ r ∈ m0.live, r.has x 1 = false) → g x = some b := by
  have hlow := E.low
  have hhigh := E.high
  have htop : P.top f (sp a0).toNat = (sp a0).toNat + 8 := by unfold Prog.top; rw [hst]
  rw [htop] at hhigh ⊢
  have hh := hP.hi
  have hgl := hP.low
  have hfit := hP.fits
  have hap := hP.apart
  have hb : (sp a0 - BitVec.ofNat 64 (24 + (frameOfHint hint).locals)).toNat =
      (sp a0).toNat - (24 + (frameOfHint hint).locals) := sub_toNat (by omega)
  have hF : ∀ x : BitVec 64, ¬ Below P ((sp a0).toNat + 8) x →
      (X64Leaf.Sim.quietLayout (P.body f) (sp a0) (frameOfHint hint) a0.fs).frameSpan.contains x 1 = false ∧
        ¬ Lack P (sp a0).toNat (24 + (frameOfHint hint).locals) x := by
    intro x hx
    unfold Below at hx
    refine ⟨?_, by unfold Lack; omega⟩
    unfold X64Leaf.Sim.quietLayout A64Leaf.Span.contains
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    have hsize : (frameOfHint hint).bytes = 32 + (frameOfHint hint).locals := rfl
    omega
  have hfill : ∀ x : BitVec 64, ¬ Lack P (sp a0).toNat (24 + (frameOfHint hint).locals) x →
      fill P (sp a0).toNat (24 + (frameOfHint hint).locals) a0.mem x = a0.mem x := fun x hx => ite_eq_right hx
  have hkept : ∀ (x : BitVec 64) (b : BitVec 8), a0.mem x = some b → ¬ Below P ((sp a0).toNat + 8) x →
        (∀ r ∈ m0.live, r.has x 1 = false) → g x = some b := by
    intro x b hb1 hx haway
    obtain ⟨h1, h2⟩ := hF x hx
    rw [hg x h2]
    exact hU x b (by rw [← hb1]; exact hfill x h2) h1 haway
  refine ⟨loaded_of hfit fun x hx => ?_, fun r hr i hi => ?_, hkept⟩
  · have h1 := (in_iff hfit).mp hx
    have h2 : ¬ Below P ((sp a0).toNat + 8) x := by unfold Below; omega
    obtain ⟨b, h3⟩ := read_some hx
    by_cases h4 : ∃ r ∈ m0.live, r.has x 1 = true
    · obtain ⟨r, hr, h5⟩ := h4
      have hk : r.kind = .text := by
        cases hk : r.kind with
        | text => rfl
        | _ =>
          have h6 := (E.mem.off r hr x h5).2 (by rw [hk]; exact fun e => by cases e)
          rw [hx] at h6
          cases h6
      have h6 := h5
      unfold Region.has at h6
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h6
      have e : r.base + BitVec.ofNat 64 (x.toNat - r.base.toNat) = x := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have := x.isLt
        omega
      have h7 := E.mem.text r hr hk (x.toNat - r.base.toNat) (by omega)
      have h8 := (ha r (K.live ▸ hr) (x.toNat - r.base.toNat) (by omega)).2
      dsimp only at h7 h8
      rw [e] at h7 h8
      have h9 := h7 hx
      rw [h3] at h9
      rw [hg x (hF x h2).2, h8 (UInt8.ofNat b.toNat) (by rw [K.text r hr hk x h5, h9]; rfl), h3, A64Leaf.u8ToBv_ofNat]
    · have h5 : ∀ r ∈ m0.live, r.has x 1 = false := fun r hr => Bool.eq_false_iff.mpr fun h => h4 ⟨r, hr, h⟩
      rw [h3]
      exact hkept x b (by rw [loaded_at E.mem.code hx, h3]) h2 h5
  · have hr0 : r ∈ m0.live := K.live ▸ hr
    have h1 := has_byte E.mem.ok hr0 hi
    dsimp only
    have h2 := (E.mem.off r hr0 _ h1).1
    rw [htop] at h2
    rw [hg _ (hF _ h2).2]
    exact ha r hr i hi

theorem Inside.loaded {c d : Code} (h : Inside c d) (hf : d.base.toNat + d.size ≤ 2 ^ 64) {g : X64.MemFn}
    (hg : CodeLoaded d g) : CodeLoaded c g := by
  have h1 := h.low
  have h2 := h.high
  refine loaded_of (by omega) fun x hx => ?_
  have h3 := (in_iff (by omega)).mp hx
  rw [loaded_at hg ((in_iff hf).mpr (by omega)), h.same x hx]

theorem accepted_probed (hP : P.Ok) (hck : checkLeafX64 cfg M (P.body f) hint P.tenv f = .ok ()) (hin : Inside (P.body f) P.code)
    (hown : P.own f = 24 + (frameOfHint hint).locals) (hg : 4120 ≤ P.guard) : Probed P M f := by
  obtain ⟨_, M', _, hck'⟩ := X64Leaf.accepted_parts hck
  have h16 := (X64Leaf.frame_ok_locals (X64Leaf.Sim.closed_frame X64Leaf.goals.cut.frame hck').1).1
  by_cases h : 4096 ≤ (frameOfHint hint).locals
  · exact climbed_probed hP (fun _ => hin.loaded hP.fits) (X64Leaf.Sim.closed_climbed X64Leaf.goals.cut.frame hck' h)
      (Nat.le_of_eq hown) (by omega)
  · exact .small (by omega)

theorem leaf_meets_probed (hP : P.Ok) (hck : checkLeafX64 cfg M (P.body f) hint P.tenv f = .ok ()) (hin : Inside (P.body f) P.code)
    (habi : ∀ h, M.head? f = some h → P.abi f = leafAbi h) (hloop : P.loops f = false)
    (hown : 24 + (frameOfHint hint).locals ≤ P.own f) (hpr : Probed P M f) : Meets (contract P M) W M f := by
  intro n args m0 a0 E _
  have E : Enter P M f args m0 a0 := E
  obtain ⟨⟨hd, b0, S⟩, _, _, _⟩ := X64Leaf.accepted_parts hck
  have ha := habi hd S.head
  have hst : (P.abi f).stack = 0 := by rw [ha]; rfl
  have hout : (P.abi f).out = none := by rw [ha]; rfl
  have hstart : Ir.start M ⟨false, [], fun _ => 0⟩ f args m0 = some (initLeafIrState M f args m0) := by
    have hlen : ¬ args.length < b0.params.length := by
      obtain ⟨h, b, h1, _, _, _, _, h2⟩ := E.head
      rw [S.head] at h1; cases h1
      have h3 := h2.1
      have h4 := congrArg List.length S.params
      rw [List.length_map] at h4
      omega
    rw [init_frame S.block]
    unfold Ir.start Ir.enter
    rw [S.block]
    dsimp only
    rw [ite_eq_right hlen, S.slots]
    rfl
  by_cases ho' : P.lo + P.own f + 16 ≤ (sp a0).toNat + P.guard
  case neg =>
    obtain ⟨h1, b, h2, h3⟩ := hpr.tight hP E ho'
    exact ⟨_, _, hstart, .tight b h1 h2 h3⟩
  have ho : P.lo + (24 + (frameOfHint hint).locals) + 16 ≤ (sp a0).toNat + P.guard := by omega
  have hE := leaf_entry hP hck hin habi hloop ho E
  have hcut : Cut P.InGuard (Lack P (sp a0).toNat (24 + (frameOfHint hint).locals)) a0
      { a0 with mem := fill P (sp a0).toNat (24 + (frameOfHint hint).locals) a0.mem } :=
    ⟨_, rfl, fill_part hP ho E.low E.mem⟩
  refine ⟨_, _, hstart, ?_⟩
  by_cases hw : GoesWrong W M (initLeafIrState M f args m0)
  · obtain ⟨w, hw⟩ := hw
    exact .wrong w a0 hw (.here _)
  have hfall : ∀ {a : X64.State}, Falls P.InGuard (Lack P (sp a0).toNat (24 + (frameOfHint hint).locals)) a0 →
      Done (contract P M) W M f args m0 a0 (initLeafIrState M f args m0) a0 := by
    rintro _ ⟨⟨y, hy⟩, k, b, x, h1, h2, i, h3, h4⟩
    refine .tight b ?_ (reach_of h1) ⟨x, i, h2, h3, h4⟩
    show (sp a0).toNat - P.lo < P.own f
    have := E.low
    unfold Lack at hy
    omega
  have hbody := X64Leaf.accepted_leafBody hck
  have hT : Tidy m0 := ⟨E.mem.ok.apart, E.mem.ok.fits⟩
  have hU := fun a' => leaf_untouched (W := W) (a' := a') hck rfl hE hw
  cases X64Leaf.leaf_machine_run (W := W) hck rfl hE with
  | wrong h => exact absurd h hw
  | forever h1 h2 =>
    obtain ⟨g, h3, h4⟩ := h2
    rcases hcut.endless h3 fun i => (h4 i).2 with h5 | h5
    · exact hfall (a := a0) h5
    · exact .forever (.of_silent h1 h5)
  | ends e he hn hre =>
    have hK := he
    rw [init_frame S.block] at hK
    obtain ⟨k1, k2⟩ := leaf_keeps hbody.1 hbody.2 hK rfl rfl rfl hT
    cases e with
    | wrong w => exact absurd rfl (hn w)
    | ret v m =>
      obtain ⟨a', hr, hx⟩ := hre
      have K := k1 v m rfl
      have hu := (hU a' hr).1 hx.pc hx.mem.code
      obtain ⟨j, hj⟩ := hr
      rcases hcut.path (path_of hj) with h5 | ⟨b, h5, h6⟩
      · exact hfall (a := a0) h5
      obtain ⟨e1, e2, ⟨e5, e3⟩, e4⟩ := cut_same h6
      obtain ⟨c1, c2, c3⟩ := leaf_code hP hin ho E hst K hx.mem.code hx.mem.agree hu e4
      have hhigh := E.high
      have hlow := E.low
      have hh := hP.hi
      have hgl := hP.low
      have htop : P.top f (sp a0).toNat = (sp a0).toNat + 8 := by unfold Prog.top; rw [hst]
      refine .ret v m b he (reach_of h5) ?_
      have hmaps : ∀ x : BitVec 64, P.lo ≤ x.toNat → (∃ c : BitVec 8, a0.mem x = some c) → (∀ r ∈ m0.live, r.has x 1 = false) →
          ∃ c : BitVec 8, b.mem x = some c := by
        intro x h7 h8 h9
        have h10 : ¬ Lack P (sp a0).toNat (24 + (frameOfHint hint).locals) x := by unfold Lack; omega
        obtain ⟨c, h8⟩ := h8
        rw [e4 x h10]
        by_cases h11 : (X64Leaf.Sim.quietLayout (P.body f) (sp a0) (frameOfHint hint) a0.fs).frameSpan.contains x 1 = true
        · unfold A64Leaf.Span.contains at h11
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h11
          have h12 := hx.mem.frame (x.toNat - (X64Leaf.Sim.quietLayout (P.body f) (sp a0) (frameOfHint hint) a0.fs).frameSpan.base.toNat)
            (by omega)
          have e5 : (X64Leaf.Sim.quietLayout (P.body f) (sp a0) (frameOfHint hint) a0.fs).frameSpan.base +
              BitVec.ofNat 64 (x.toNat - (X64Leaf.Sim.quietLayout (P.body f) (sp a0) (frameOfHint hint) a0.fs).frameSpan.base.toNat) = x := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_ofNat]
            have := x.isLt
            omega
          rw [e5] at h12
          exact h12
        · exact ⟨c, hu x c (by show fill P _ _ a0.mem x = _; unfold fill; rw [ite_eq_right h10, h8]) (Bool.eq_false_iff.mpr h11) h9⟩
      have hback : ∀ x : BitVec 64, (∃ r ∈ m0.live, r.has x 1 = true) ∨ ∀ r ∈ m0.live, r.has x 1 = false := by
        intro x
        by_cases h : ∃ r ∈ m0.live, r.has x 1 = true
        · exact .inl h
        · exact .inr fun r hr => Bool.eq_false_iff.mpr fun h1 => h ⟨r, hr, h1⟩
      have hret : X64.load64 a0.mem (sp a0) = some b.rip := by
        obtain ⟨r, hr⟩ := load64_some (E.mem.mapped (a := sp a0) hlow (by omega) hh)
        have h7 := hx.pc
        have h8 : X64.load64 (fill P (sp a0).toNat (24 + (frameOfHint hint).locals) a0.mem) (sp a0) = X64.load64 a0.mem (sp a0) := by
          refine load64_congr fun j hj => ?_
          have h4 := off_add (a := sp a0) (by omega) hj
          unfold fill
          rw [ite_eq_right]
          unfold Lack
          omega
        rw [e2, h7]
        show _ = some ((X64.load64 (fill P _ _ a0.mem) (sp a0)).getD 0#64)
        rw [h8, hr]
        rfl
      refine ⟨hret, ?_, fun r hr => ?_, ⟨hx.mem.ok, c1, ?_, c2, ?_, e3, ?_, fun r hr => E.mem.bare r (K.live ▸ hr)⟩, fun r hr => .inl (K.live ▸ hr),
        fun r hr _ => K.live ▸ hr, ?_, ?_, fun x b' h7 h8 h9 _ => c3 x b' h7 h8 h9, e5.trans hx.fs, hx.mem.thread.trans E.block⟩
      · show b.gprs X64.Reg.rsp = _
        rw [e1]; exact hx.sp
      · rw [e1]; exact hx.regs r hr
      · intro r hr hk i hi x hin'
        have hr0 : r ∈ m0.live := K.live ▸ hr
        rw [K.text r hr0 hk _ (has_byte E.mem.ok hr0 hi)]
        exact E.mem.text r hr0 hk i hi hin'
      · intro x h7 h8
        rcases hback x with ⟨r, hr, h9⟩ | h9
        · exact agree_byte c2 (K.live ▸ hr) h9
        · exact hmaps x h7 (E.mem.stack x h7 h8) h9
      · exact fun r hr => E.mem.off r (K.live ▸ hr)
      · intro x b' h7 h9
        by_cases h8 : P.lo ≤ x.toNat
        · exact hmaps x h8 ⟨b', h7⟩ h9
        · refine ⟨b', c3 x b' h7 (fun h10 => ?_) h9⟩
          unfold Below at h10
          rw [E.mem.guard x ⟨h10.1, by omega⟩] at h7
          cases h7
      · obtain ⟨h, h7, h8⟩ := hx.value
        rw [S.head] at h7
        cases h7
        refine ⟨hd, S.head, ?_⟩
        cases hr : hd.ret with
        | none =>
          rw [hr] at h8
          cases v with
          | none => trivial
          | some v => exact h8
        | some t =>
          rw [hr] at h8
          cases v with
          | none => exact h8
          | some v =>
            have h9 : (P.abi f).ret = [X64.Reg.rax] := by rw [ha]; unfold leafAbi; rw [hr]; rfl
            dsimp only
            rw [hout, h9]
            exact (held_scalar (S.scalarRet t hr)).mpr ⟨_, rfl, by rw [e1]; exact h8⟩
    | trap k st m =>
      obtain ⟨a', t, hr, ht, hx⟩ := hre
      have K := k2 k st m rfl
      have hu := (hU a' hr).2 t ht hx.mem.code
      obtain ⟨j, hj⟩ := hr
      rcases hcut.path (path_of hj) with h5 | ⟨b, h5, h6⟩
      · exact hfall (a := a0) h5
      unfold runTrapStub at ht
      split at ht
      · rename_i i hstub
        split at ht
        · rename_i s hs
          cases ht
          have e : s = a' := fault_state hs
          subst e
          rcases h6.ud2 hs with h7 | h7
          · exact hfall (a := a0) (h7.after h5)
          obtain ⟨e1, e2, ⟨e5, e3⟩, e4⟩ := cut_same h6
          obtain ⟨c1, c2, _⟩ := leaf_code hP hin ho E hst K hx.mem.code hx.mem.agree hu e4
          have h9 : P.tenv.siteAt b.rip = some (k, st) := by rw [e2]; exact hx.place
          exact .trap k st m b he (reach_of h5) ⟨c1, c2, .inl ⟨h7, h9⟩⟩
            fun h10 h11 => hP.named b.rip (h9.trans (by rw [h10, h11]))
        · cases ht
      · split at ht
        · rename_i s hs
          split at ht
          · cases ht
            rcases h6.path (path_of_run hs) with h7 | ⟨d, h7, h8⟩
            · exact hfall (a := a0) (h7.after h5)
            obtain ⟨q, h9⟩ := h5.trans h7
            obtain ⟨e1, e2, ⟨e5, e3⟩, e4⟩ := cut_same h8
            obtain ⟨c1, c2, _⟩ := leaf_code hP hin ho E hst K hx.mem.code hx.mem.agree hu e4
            obtain ⟨p1, p2, p3, _, _⟩ := hx.place
            refine .trap k st m d he (reach_of h9) ⟨c1, c2, .inr ⟨by rw [e2]; exact p1, by rw [e1]; exact p2, by rw [e1]; exact p3⟩⟩ ?_
            obtain ⟨n, h10, _⟩ := p3
            intro _ h11
            rw [h11] at h10
            cases h10
          · cases ht
        · cases ht
      · cases ht

theorem leaf_meets (hP : P.Ok) (hck : checkLeafX64 cfg M (P.body f) hint P.tenv f = .ok ()) (hin : Inside (P.body f) P.code)
    (habi : ∀ h, M.head? f = some h → P.abi f = leafAbi h) (hloop : P.loops f = false)
    (hown : P.own f = 24 + (frameOfHint hint).locals) (ho : P.own f + 16 ≤ P.guard) : Meets (contract P M) W M f :=
  leaf_meets_probed hP hck hin habi hloop (Nat.le_of_eq hown.symm) (.small ho)

theorem leaf_meets_any (hP : P.Ok) (hck : checkLeafX64 cfg M (P.body f) hint P.tenv f = .ok ()) (hin : Inside (P.body f) P.code)
    (habi : ∀ h, M.head? f = some h → P.abi f = leafAbi h) (hloop : P.loops f = false)
    (hown : P.own f = 24 + (frameOfHint hint).locals) (hg : 4120 ≤ P.guard) : Meets (contract P M) W M f :=
  leaf_meets_probed hP hck hin habi hloop (Nat.le_of_eq hown.symm) (accepted_probed hP hck hin hown hg)

end Fits

end Leaf.X

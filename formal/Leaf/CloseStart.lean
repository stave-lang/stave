import Leaf.CloseSetX64
import Leaf.CloseSetA64

set_option autoImplicit false

namespace Leaf.CloseSet

open Ir (World Module Mem Val FnId Region Event)
open A64Leaf (Code u8ToBv)

variable {Reg : Type}

def startMem (P : Prog Reg) (m : Mem) : X64.MemFn := fun x =>
  if P.code.inBounds x 1 = true then P.code.readU8 x
  else if P.lo ≤ x.toNat ∧ x.toNat < P.hi then some 0#8
  else if m.live.any (fun r => r.has x 1) = true then some (((m.byte x).map u8ToBv).getD 0#8)
  else none

structure Away (P : Prog Reg) (m : Mem) : Prop where
  ok : m.Ok
  off : ∀ r ∈ m.live, ∀ x : BitVec 64, Touch r x → P.code.inBounds x 1 = false ∧ ¬ (P.lo ≤ x.toNat + P.guard ∧ x.toNat < P.hi)

theorem away_empty (P : Prog Reg) : Away P Mem.empty := ⟨X64Leaf.Witness.empty_ok, fun _ h => nomatch h⟩

theorem code_low {P : Prog Reg} (hP : P.Ok) (hl : P.lo ≤ P.hi) {x : BitVec 64} (h : P.lo ≤ x.toNat + P.guard) (hx : x.toNat < P.hi) :
    P.code.inBounds x 1 = false := by
  refine Bool.eq_false_iff.mpr fun h1 => ?_
  have h2 := (Leaf.X.in_iff hP.fits).mp h1
  rcases hP.apart with h3 | h3 <;> omega

theorem start_ok {P : Prog Reg} (hP : P.Ok) (hl : P.lo ≤ P.hi) {m : Mem} (hm : Away P m) {t : Nat} (ht : t ≤ P.hi) :
    MemOk P t m (startMem P m) := by
  have hfree : ∀ r ∈ m.live, ∀ x : BitVec 64, r.has x 1 = true →
      startMem P m x = some (((m.byte x).map u8ToBv).getD 0#8) := by
    intro r hr x hx
    obtain ⟨h1, h2⟩ := hm.off r hr x (.inl hx)
    unfold startMem
    rw [ite_eq_right (by rw [h1]; decide), ite_eq_right (fun h => h2 ⟨by omega, h.2⟩),
      ite_eq_left (List.any_eq_true.mpr ⟨r, hr, hx⟩)]
  refine ⟨hm.ok, fun i hi => ?_, fun r hr _ i hi => ?_, fun r hr i hi => ?_, fun x h1 h2 => ?_, fun x h1 => ?_, fun r hr x hx => ?_, fun r hr hz h1 => ?_⟩
  · unfold startMem
    refine ite_eq_left ((Leaf.X.in_iff hP.fits).mpr ?_)
    rw [code_addr hP hi]
    omega
  · intro addr h1
    rw [(hm.off r hr _ (.inl (has_byte hm.ok hr hi))).1] at h1
    cases h1
  · have h1 := hfree r hr _ (has_byte hm.ok hr hi)
    refine ⟨⟨_, h1⟩, fun b hb => ?_⟩
    rw [h1, hb]
    rfl
  · unfold startMem
    rw [ite_eq_right (by rw [code_low hP hl (by omega) h2]; decide), ite_eq_left ⟨h1, h2⟩]
    exact ⟨_, rfl⟩
  · obtain ⟨h2, h3⟩ := h1
    unfold startMem
    rw [ite_eq_right (by rw [code_low hP hl h2 (by omega)]; decide), ite_eq_right (by omega), ite_eq_right ?_]
    intro h4
    obtain ⟨r, hr, hx⟩ := List.any_eq_true.mp h4
    exact (hm.off r hr x (.inl hx)).2 ⟨h2, by omega⟩
  · obtain ⟨h1, h2⟩ := hm.off r hr x (.inl hx)
    exact ⟨fun h => h2 ⟨h.1, Nat.lt_of_lt_of_le h.2 ht⟩, fun _ => h1⟩
  · refine (hm.off r hr r.base (.inr ⟨hz, rfl⟩)).2 ⟨h1.1, ?_⟩
    rcases h1.2 with h | h <;> omega

theorem start_word {P : Prog Reg} (hP : P.Ok) {m : Mem} {s : BitVec 64} (h1 : P.lo ≤ s.toNat) (h2 : s.toNat + 8 ≤ P.hi) :
    X64.load64 (startMem P m) s = some 0#64 := by
  have hh := hP.hi
  refine (X64Leaf.load_of_bytes (wd := .q) (v := 0#64) fun j hj => ?_).trans rfl
  have hj : j < 8 := hj
  have h5 := off_add (a := s) (by omega) hj
  unfold startMem
  rw [ite_eq_right (by rw [code_low hP (by omega) (by omega) (by omega)]; decide), ite_eq_left (by omega)]
  simp

def starts (M : Module) (f : FnId) : Bool :=
  scalarHead M f && match M.head? f, M.block? f 0 with
    | some h, some b => h.hasBody && !h.variadic && h.params.isEmpty && b.params.isEmpty
    | _, _ => false

theorem starts_ok {M : Module} {f : FnId} (h : starts M f = true) :
    scalarHead M f = true ∧ ∃ hd b, M.head? f = some hd ∧ M.block? f 0 = some b ∧ hd.hasBody = true ∧ hd.variadic = false ∧
      hd.params = [] ∧ b.params = [] := by
  unfold starts at h
  obtain ⟨h1, h⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨h1, ?_⟩
  split at h
  · rename_i hd b e1 e2
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at h
    exact ⟨hd, b, e1, e2, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · cases h

def Outcome (C : Contract) (W : World) (M : Module) (f : FnId) (args : List Val) (m0 : Mem) (a0 : C.State) (s0 : Ir.State) : Prop :=
  (∃ tr w b, Ir.Ends W M s0 tr (.wrong w) ∧ Goes C a0 tr b) ∨
    (∃ tr v m b, Ir.Ends W M s0 tr (.ret v m) ∧ Goes C a0 tr b ∧ C.leave f args m0 a0 v m b) ∨
    (∃ tr k st m b, Ir.Ends W M s0 tr (.trap k st m) ∧ Goes C a0 tr b ∧ C.trap k st m b ∧ (k = .stackOverflow → st ≠ none)) ∨
    (∃ tr m b, Deep C W M s0 tr (C.room a0) ∧ Ir.Ends W M s0 tr (.trap .stackOverflow none m) ∧ Goes C a0 tr b ∧ C.fault b) ∨
    (∃ tr o as m b, Unanswered W M s0 tr o as m ∧ Goes C a0 tr b ∧ C.halt o as m b) ∨
    Together C W M s0 a0

theorem Outcome.loose {C : Contract} {Z : C.State → Prop} {W : World} {M : Module} {f : FnId} {args : List Val} {m0 : Mem} {a0 : C.State}
    {s0 : Ir.State} (h : Outcome (C.steady Z) W M f args m0 a0 s0) : Outcome C W M f args m0 a0 s0 := by
  have k : Carry (C.steady Z) C id := carry_loose
  rcases h with ⟨tr, w, b, h1, h2⟩ | ⟨tr, v, m, b, h1, h2, h3⟩ | ⟨tr, q, st, m, b, h1, h2, h3, h4⟩ | ⟨tr, m, b, h1, h2, h3, h4⟩ |
    ⟨tr, o, as, m, b, h1, h2, h3⟩ | ⟨f, g, t, h2, h3, h4⟩
  · exact .inl ⟨tr, w, b, h1, k.goes h2⟩
  · exact .inr (.inl ⟨tr, v, m, b, h1, k.goes h2, h3⟩)
  · exact .inr (.inr (.inl ⟨tr, q, st, m, b, h1, k.goes h2, h3, h4⟩))
  · exact .inr (.inr (.inr (.inl ⟨tr, m, b, k.deep h1, h2, k.goes h3, h4⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨tr, o, as, m, b, h1, k.goes h2, h3⟩))))
  · exact .inr (.inr (.inr (.inr (.inr ⟨f, g, t, h2, h3, fun i => ⟨(h4 i).1, k.moves (h4 i).2⟩⟩))))

end Leaf.CloseSet

namespace Leaf.CloseX

open Ir (World Module FnId Val Mem Event Ask)
open Leaf.X
open Leaf.CallX (callAbi)
open Leaf.CloseSet

def Unfit {H : Type} (I : Linked) (gs : List FnId) (Pre : FnId → X64.State → Prop) : X64.State × H → Prop := fun a =>
  ∃ g ∈ gs, a.1.rip = (I.body g).base ∧ ¬ Pre g a.1

theorem unfit_pre {H : Type} {Q : Ask → List Val → X64.State → Prop} {K : H → X64.State → Option (Event × X64.State × H)}
    {I : Linked} {gs : List FnId} {Pre : FnId → X64.State → Prop} {P : Prog X64.Reg} {M : Module} {a : X64.State × H}
    (h : Calm ((contract P M).heard H Q K) (Unfit I gs Pre) a) {g : FnId} (hg : g ∈ gs) (hp : a.1.rip = (I.body g).base) : Pre g a.1 :=
  Classical.byContradiction fun hn => h _ _ (.here _) ⟨g, hg, hp, hn⟩

def startState (P : Prog X64.Reg) (f : FnId) (m : Mem) (s : BitVec 64) : X64.State where
  gprs r := if r = X64.Reg.rsp then s else 0#64
  xmm _ := 0#128
  rip := (P.body f).base
  flags := X64.Flags.unknown
  mem := startMem P m
  fs := m.thread

section Start

variable {I : Linked} {lo hi guard : Nat} {W : World}

theorem start_enter (S : Stack I lo hi guard) (h0 : 0 < I.code.base.toNat) {f : FnId} (hf : starts I.M f = true) {m : Mem}
    (hm : Away (prog I lo hi guard) m) {s : BitVec 64} (hs : s.toNat % 16 = 8) (hl : lo ≤ s.toNat) (hu : s.toNat + 8 ≤ hi) :
    Enter (prog I lo hi guard) I.M f [] m (startState (prog I lo hi guard) f m s) := by
  have hP := prog_ok S
  obtain ⟨h1, hd, b, h2, h3, h4, h5, h6, h7⟩ := starts_ok hf
  have ha : (prog I lo hi guard).abi f = callAbi hd := table_call h1 h2
  have hstk : (prog I lo hi guard).top f s.toNat = s.toNat + 8 := by
    unfold Prog.top
    rw [ha]
    show s.toNat + 8 + 8 * (hd.params.length - _) = _
    rw [h6]
    simp
  have hout : ((prog I lo hi guard).abi f).out = none := by rw [ha]; rfl
  refine ⟨⟨hd, b, h2, h3, h4, h5, by rw [h6, h7]; rfl, by rw [h6]; rfl, by rw [h6, ha]; show 0 = ((List.range hd.params.length).map _).length; rw [h6]; rfl,
      fun k t v p h8 => by rw [h6] at h8; cases h8⟩,
    ⟨hd, h2, by rw [h6]; rfl, fun i t v h8 => by rw [h6] at h8; cases h8⟩, rfl, hs, hl, ?_, ?_, fun _ r hr => ?_,
    ⟨fun r hr => ?_, fun x hx => ?_⟩, rfl⟩
  · show (prog I lo hi guard).top f s.toNat ≤ hi
    omega
  · show MemOk _ ((prog I lo hi guard).top f s.toNat) m _
    exact start_ok hP (by show lo ≤ hi; omega) hm (by show _ ≤ hi; omega)
  · have h8 : X64.load64 (startMem (prog I lo hi guard) m) s = some r := hr
    rw [start_word hP hl hu] at h8
    cases h8
    refine Bool.eq_false_iff.mpr fun h9 => ?_
    have h10 := (I.inside f).low
    have h11 := (I.inside f).high
    have h12 := (in_iff (Nat.le_trans h11 I.fits)).mp h9
    have : (0#64 : BitVec 64).toNat = 0 := rfl
    omega
  · rw [hout] at hr
    cases hr
  · obtain ⟨r, hr, _⟩ := hx
    rw [hout] at hr
    cases hr

theorem start_runs {H : Type} {Q : Ask → List Val → X64.State → Prop} {K : H → X64.State → Option (Event × X64.State × H)}
    (hk : Heeds Q K) (S : Stack I lo hi guard) (h0 : 0 < I.code.base.toNat) {gs names : List FnId} {Z : X64.State × H → Prop}
    (runtime : ∀ g ∈ (closed I gs names).asked, Meets (((contract (prog I lo hi guard) I.M).heard H Q K).steady Z) W I.M g)
    {r : Row} (hr : r ∈ (closed I gs names).rows) (hf : starts I.M r.1 = true) {m : Mem} (hm : Away (prog I lo hi guard) m)
    {s : BitVec 64} (hs : s.toNat % 16 = 8) (hl : lo + r.2.own ≤ s.toNat) (hu : s.toNat + 8 ≤ hi) (h : H)
    (calm : Calm ((contract (prog I lo hi guard) I.M).heard H Q K) Z (startState (prog I lo hi guard) r.1 m s, h)) :
    ∃ c s0, Ir.start I.M c r.1 [] m = some s0 ∧
      Outcome ((contract (prog I lo hi guard) I.M).heard H Q K) W I.M r.1 [] m (startState (prog I lo hi guard) r.1 m s, h) s0 := by
  have hw : (prog I lo hi guard).own r.1 ≤ s.toNat - lo := by
    rw [(row_size hr).2]
    omega
  obtain ⟨c, s0, h1, h2⟩ := root (args := []) (m0 := m) (a0 := (startState (prog I lo hi guard) r.1 m s, h))
    ((set_sound hk S runtime).1 r hr) ⟨start_enter S h0 hf hm hs (by omega) hu, calm⟩ hw
  exact ⟨c, s0, h1, Outcome.loose h2⟩

end Start

end Leaf.CloseX

namespace Leaf.CloseA

open Ir (World Module FnId Val Mem Event Ask)
open Leaf.A
open Leaf.CallA (callAbi)
open Leaf.CloseSet

def Unfit {H : Type} (I : Linked) (gs : List FnId) (Pre : FnId → A64.State → Prop) : A64.State × H → Prop := fun a =>
  ∃ g ∈ gs, a.1.pc = (I.body g).base ∧ ¬ Pre g a.1

theorem unfit_pre {H : Type} {Q : Ask → List Val → A64.State → Prop} {K : H → A64.State → Option (Event × A64.State × H)}
    {I : Linked} {gs : List FnId} {Pre : FnId → A64.State → Prop} {P : Prog A64.Reg} {M : Module} {a : A64.State × H}
    (h : Calm ((contract P M).heard H Q K) (Unfit I gs Pre) a) {g : FnId} (hg : g ∈ gs) (hp : a.1.pc = (I.body g).base) : Pre g a.1 :=
  Classical.byContradiction fun hn => h _ _ (.here _) ⟨g, hg, hp, hn⟩

def startState (t : String) (P : Prog A64.Reg) (f : FnId) (m : Mem) (s : BitVec 64) : A64.State where
  gprs i := if A64Leaf.inX28 t && i.val == 28 then m.thread else 0#64
  sp := s
  pc := (P.body f).base
  nzcv := A64.Nzcv.zero
  mem := startMem P m
  sysregs _ := m.thread

section Start

variable {I : Linked} {lo hi guard : Nat} {W : World}

theorem start_enter (S : Stack I lo hi guard) (h0 : 0 < I.code.base.toNat) {f : FnId} (hf : starts I.M f = true) {m : Mem}
    (hm : Away (prog I lo hi guard) m) {s : BitVec 64} (hs : s.toNat % 16 = 0) (hl : lo ≤ s.toNat) (hu : s.toNat ≤ hi) :
    Enter (prog I lo hi guard) I.M f [] m (startState I.M.tab.target (prog I lo hi guard) f m s) := by
  have hP := prog_ok S
  obtain ⟨h1, hd, b, h2, h3, h4, h5, h6, h7⟩ := starts_ok hf
  have ha : (prog I lo hi guard).abi f = callAbi hd := table_call h1 h2
  have hstk : (prog I lo hi guard).edge f s.toNat = s.toNat := by
    unfold Prog.edge
    rw [ha]
    show s.toNat + 8 * (hd.params.length - _) = _
    rw [h6]
    simp
  have hout : ((prog I lo hi guard).abi f).out = none := by rw [ha]; rfl
  refine ⟨⟨hd, b, h2, h3, h4, h5, by rw [h6, h7]; rfl, by rw [h6]; rfl, by rw [h6, ha]; show 0 = ((List.range hd.params.length).map _).length; rw [h6]; rfl,
      fun k t v p h8 => by rw [h6] at h8; cases h8⟩,
    ⟨hd, h2, by rw [h6]; rfl, fun i t v h8 => by rw [h6] at h8; cases h8⟩, rfl, hs, Nat.le_trans hl (Nat.le_add_right _ _), ?_, ?_, fun _ => ?_,
    ⟨fun r hr => ?_, fun x hx => ?_⟩, Leaf.A.Block.of (fun _ => rfl) fun t => ?_⟩
  · show (prog I lo hi guard).edge f s.toNat ≤ hi
    omega
  · show MemOk _ ((prog I lo hi guard).edge f s.toNat) m _
    exact start_ok hP (by show lo ≤ hi; omega) hm (by show _ ≤ hi; omega)
  · have hz : A64Leaf.readReg (startState I.M.tab.target (prog I lo hi guard) f m s) A64.Reg.lr = 0#64 := by
      show (if A64Leaf.inX28 I.M.tab.target && (30 == 28) then m.thread else 0#64) = 0#64
      rw [show ((30 : Nat) == 28) = false from rfl, Bool.and_false]
      rfl
    rw [hz]
    show ((prog I lo hi guard).body f).inBounds 0#64 1 = false
    refine Bool.eq_false_iff.mpr fun h9 => ?_
    have h10 := (I.inside f).low
    have h11 := (I.inside f).high
    have h12 := (Leaf.X.in_iff (Nat.le_trans h11 I.fits)).mp h9
    have : (0#64 : BitVec 64).toNat = 0 := rfl
    omega
  · rw [hout] at hr
    cases hr
  · obtain ⟨r, hr, _⟩ := hx
    rw [hout] at hr
    cases hr
  · show (if A64Leaf.inX28 I.M.tab.target && (28 == 28) then m.thread else 0#64) = m.thread
    rw [t]
    rfl

theorem start_runs_at {H : Type} {Q : Ask → List Val → A64.State → Prop} {K : H → A64.State → Option (Event × A64.State × H)}
    {D : Doors} (hk : HeedsAt D Q K) (S : Stack I lo hi guard) (h0 : 0 < I.code.base.toNat) {gs names : List FnId} {Z : A64.State × H → Prop}
    (runtime : ∀ g ∈ (closed I gs names).asked, Meets (((contract (prog I lo hi guard) I.M).heard H Q K).steady Z) W I.M g)
    {r : Row} (hr : r ∈ (closed I gs names).rows) (hf : starts I.M r.1 = true) {m : Mem} (hm : Away (prog I lo hi guard) m)
    {s : BitVec 64} (hs : s.toNat % 16 = 0) (hl : lo + r.2.own ≤ s.toNat) (hu : s.toNat ≤ hi) (h : H)
    (calm : Calm ((contract (prog I lo hi guard) I.M).heard H Q K) Z (startState I.M.tab.target (prog I lo hi guard) r.1 m s, h)) :
    ∃ c s0, Ir.start I.M c r.1 [] m = some s0 ∧
      Outcome ((contract (prog I lo hi guard) I.M).heard H Q K) W I.M r.1 [] m (startState I.M.tab.target (prog I lo hi guard) r.1 m s, h) s0 := by
  have hw : (prog I lo hi guard).own r.1 ≤ s.toNat - lo := by
    rw [(row_size hr).2]
    omega
  obtain ⟨c, s0, h1, h2⟩ := root (args := []) (m0 := m) (a0 := (startState I.M.tab.target (prog I lo hi guard) r.1 m s, h))
    ((set_sound_at hk S runtime).1 r hr) ⟨start_enter S h0 hf hm hs (by omega) hu, calm⟩ hw
  exact ⟨c, s0, h1, Outcome.loose h2⟩

theorem start_runs {H : Type} {Q : Ask → List Val → A64.State → Prop} {K : H → A64.State → Option (Event × A64.State × H)}
    (hk : Heeds Q K) (S : Stack I lo hi guard) (h0 : 0 < I.code.base.toNat) {gs names : List FnId} {Z : A64.State × H → Prop}
    (runtime : ∀ g ∈ (closed I gs names).asked, Meets (((contract (prog I lo hi guard) I.M).heard H Q K).steady Z) W I.M g)
    {r : Row} (hr : r ∈ (closed I gs names).rows) (hf : starts I.M r.1 = true) {m : Mem} (hm : Away (prog I lo hi guard) m)
    {s : BitVec 64} (hs : s.toNat % 16 = 0) (hl : lo + r.2.own ≤ s.toNat) (hu : s.toNat ≤ hi) (h : H)
    (calm : Calm ((contract (prog I lo hi guard) I.M).heard H Q K) Z (startState I.M.tab.target (prog I lo hi guard) r.1 m s, h)) :
    ∃ c s0, Ir.start I.M c r.1 [] m = some s0 ∧
      Outcome ((contract (prog I lo hi guard) I.M).heard H Q K) W I.M r.1 [] m (startState I.M.tab.target (prog I lo hi guard) r.1 m s, h) s0 :=
  start_runs_at (hk.anywhere ⟨I.M.tab.types, fun _ => none⟩) S h0 runtime hr hf hm hs hl hu h calm

end Start

end Leaf.CloseA

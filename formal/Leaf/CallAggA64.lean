import Leaf.CallKeptA64
import Leaf.CallSetAgg
import A64Leaf.AggFoot

set_option autoImplicit false

namespace Leaf.A

open Ir (World Module Mem Val FnId Region)
open A64Leaf (Code CheckConfig FnHint FrameMode initLeafIrState IrEndsInit IrForeverInit readReg calleeSavedNoLr calleeSavedRegs
  A64StepsToTerm A64Term TrapRel RunsForever)
open A64Leaf.Agg (abiOf checkAgg checkOut MemHolds)
open X64Leaf (CodeLoaded MemAgree)
open Leaf.X (Inside in_iff read_some)
open Leaf.Whole (whole wholeFn Ways EndLow whole_live whole_thread whole_less whole_ok whole_byte whole_ways)

section Lower

variable {P : Prog A64.Reg} {M : Module} {f : FnId} {args : List Val} {m0 m n : Mem} {a0 b : A64.State} {v : Option Val}

theorem live_small (hP : P.Ok) {t : Nat} {g : X64.MemFn} (h : MemOk P t m g) {x : BitVec 64} (hx : Below P t x) :
    ∀ r ∈ m.live, r.size < 2 ^ 64 := by
  intro r hr
  have h1 := h.ok.fits r hr
  refine Classical.byContradiction fun hn => ?_
  refine (h.off r hr x ?_).1 hx
  refine has_one.mpr ?_
  have := x.isLt
  omega

theorem Enter.small (hP : P.Ok) (E : Enter P M f args m0 a0) : ∀ r ∈ m0.live, r.size < 2 ^ 64 := by
  have h1 := E.low
  have h2 := hP.low
  have h3 := hP.guard
  have h5 : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have h6 := a0.sp.isLt
  have h4 : (a0.sp - 1#64).toNat = a0.sp.toNat - 1 := by
    rw [BitVec.toNat_sub]
    have : (1#64 : BitVec 64).toNat = 1 := rfl
    omega
  refine live_small hP E.mem (x := a0.sp - 1#64) ?_
  unfold Below
  omega

theorem Enter.whole (hP : P.Ok) (E : Enter P M f args m0 a0) : Enter P M f args (Leaf.Whole.whole a0.mem m0) a0 := by
  have hz := E.small hP
  have hm := E.mem
  have hl : (Leaf.Whole.whole a0.mem m0).live = m0.live := whole_live
  refine ⟨E.head, E.typed, E.pc, E.align, E.low, E.high, ⟨whole_ok hm.ok hz, hm.code, fun r hr hk i hi hx => ?_, fun r hr i hi => ?_, hm.stack,
    hm.guard, fun r hr => hm.off r (hl ▸ hr), fun r hr => hm.bare r (hl ▸ hr)⟩, E.back,
    ⟨E.out.1, fun x hx => ⟨(E.out.2 x hx).1, (E.out.2 x hx).2.1, (E.out.2 x hx).2.2.1, fun r hr => (E.out.2 x hx).2.2.2 r (hl ▸ hr)⟩⟩,
    Eq.trans (show holder M.tab.target a0 = m0.thread from E.block) whole_thread.symm⟩
  · have hr0 : r ∈ m0.live := hl ▸ hr
    have h1 := hm.text r hr0 hk i hi hx
    try dsimp only at h1
    rw [whole_byte hm.ok hz ⟨r, hr0, has_byte hm.ok hr0 hi⟩]
    obtain ⟨d, h2⟩ := read_some hx
    show _ = (P.code.readU8 (r.base + BitVec.ofNat 64 i)).map _
    rw [h1]
    rw [show P.code.readU8 (r.base + BitVec.ofNat 64 i) = some d from h2]
    rfl
  · have hr0 : r ∈ m0.live := hl ▸ hr
    obtain ⟨⟨d, h1⟩, h2⟩ := hm.agree r hr0 i hi
    refine ⟨⟨d, h1⟩, fun c hc => ?_⟩
    try dsimp only at hc
    try dsimp only at h1
    try dsimp only at h2
    rw [whole_byte hm.ok hz ⟨r, hr0, has_byte hm.ok hr0 hi⟩] at hc
    cases hb : m0.byte (r.base + BitVec.ofNat 64 i) with
    | some e =>
      rw [hb] at hc
      cases hc
      exact h2 _ hb
    | none =>
      rw [hb, h1] at hc
      cases hc
      rw [h1]
      show _ = some (A64Leaf.u8ToBv (UInt8.ofNat d.toNat))
      rw [A64Leaf.u8ToBv_ofNat]

theorem agree_less {g : X64.MemFn} (h : n.Less m) (k : MemAgree m g) : MemAgree n g := by
  intro r hr i hi
  obtain ⟨h1, h2⟩ := k r (h.2.1 r hr) i hi
  exact ⟨h1, fun b hb => h2 b (h.1 _ _ hb)⟩

theorem Leave.lower (E : Enter P M f args m0 a0) {m1 : Mem} (h1 : m1.live = m0.live) (h2 : m1.thread = m0.thread) (hl : n.Less m)
    (hv : m.live = n.live) (K : Keeps m0 n) (L : Leave P M f m1 a0 v m b) : Leave P M f m0 a0 v n b := by
  have e : m1.live = n.live := h1.trans K.live.symm
  refine ⟨L.pc, L.sp, L.regs, ⟨⟨by rw [K.live]; exact E.mem.ok.apart, by rw [K.live]; exact E.mem.ok.fits, fun x d hx => ?_⟩, L.mem.code,
    fun r hr hk i hi hx => ?_, agree_less hl L.mem.agree, L.mem.stack, L.mem.guard, fun r hr => L.mem.off r (hv ▸ hr), fun r hr => L.mem.bare r (hv ▸ hr)⟩,
    fun r hr => .inl (K.live ▸ hr), fun r hr _ => K.live ▸ hr, fun x d hx hn => L.maps x d hx (by rw [h1]; exact hn), L.value,
    fun x d hx h3 h4 h5 => L.kept x d hx h3 (by rw [h1]; exact h4) h5, L.sys, hl.2.2.trans (L.thread.trans h2)⟩
  · obtain ⟨r, h3, h4⟩ := L.mem.ok.tidy x d (hl.1 _ _ hx)
    exact ⟨r, hv ▸ h3, h4⟩
  · have hr0 : r ∈ m0.live := K.live ▸ hr
    rw [K.text r hr0 hk _ (has_byte E.mem.ok hr0 hi)]
    exact E.mem.text r hr0 hk i hi hx

end Lower

def Gives (P : Prog A64.Reg) (M : Module) (f : FnId) (a0 : A64.State) (v : Option Val) (b : A64.State) : Prop :=
  ∃ h, M.head? f = some h ∧
    match h.ret, v with
    | none, none => True
    | some t, some v => match (P.abi f).out with
      | none => Held (fun r => some (readReg b r)) M.tab.types t v (P.abi f).ret
      | some r => M.tab.types.ok t v ∧ ImageAt b.mem (M.tab.types.store t v) (readReg a0 r)
    | _, _ => False

abbrev fullOf (P : Prog A64.Reg) (fm : FrameMode) (a0 : A64.State) : A64.State :=
  { a0 with mem := fill P a0.sp.toNat fm.totalSize a0.mem }

def Far (P : Prog A64.Reg) (M : Module) (f : FnId) (fm : FrameMode) (m : Mem) (a0 : A64.State) (g : X64.MemFn) : Prop :=
  ∀ (p : BitVec 64) (b : BitVec 8), (fullOf P fm a0).mem p = some b → (lay M P f fm m a0).frameSpan.contains p 1 = false →
    (∀ r ∈ m.live, r.has p 1 = false) → ¬ InOut P M f a0 p → g p = some b

structure Served (W : World) (P : Prog A64.Reg) (M : Module) (f : FnId) (fm : FrameMode) (args : List Val) (m : Mem) (a0 : A64.State) : Prop where
  ret : ∀ v m', IrEndsInit W M (initLeafIrState M f args m) (.ret v m') →
    ∃ k a', A64StepsToTerm (P.body f) P.tenv (readReg a0 A64.Reg.lr) k (fullOf P fm a0) (.ret a') ∧
      a'.pc = readReg a0 A64.Reg.lr ∧ a'.sp = a0.sp ∧ (∀ r ∈ calleeSavedNoLr, readReg a' r = readReg a0 r) ∧
      MemHolds (lay M P f fm m a0) (P.body f) m' a' ∧ Far P M f fm m a0 a'.mem ∧
      (∀ x, InOut P M f a0 x → ∃ d : BitVec 8, a'.mem x = some d) ∧
      ∀ b : A64.State, b.gprs = a'.gprs → (∀ x, InOut P M f a0 x → b.mem x = a'.mem x) → Gives P M f a0 v b
  trap : ∀ k st m', IrEndsInit W M (initLeafIrState M f args m) (.trap k st m') →
    ∃ j t, A64StepsToTerm (P.body f) P.tenv (readReg a0 A64.Reg.lr) j (fullOf P fm a0) t ∧
      TrapRel P.tenv (lay M P f fm m a0) (P.body f) (fullOf P fm a0) k st m' t ∧ Far P M f fm m a0 t.state.mem
  forever : IrForeverInit W M (initLeafIrState M f args m) → RunsForever (P.body f) P.tenv (fullOf P fm a0) (fullOf P fm a0)

theorem tame_start {M : Module} {f : FnId} {b : Ir.Block} {args : List Val} (hT : Leaf.Agg.tameFn M f = true) (hb : M.block? f 0 = some b)
    (hl : b.params.length ≤ args.length) (m : Mem) :
    Ir.start M ⟨false, [], fun _ => 0⟩ f args m = some (initLeafIrState M f args m) := by
  have hs : Ir.slotLays M.tab.types b = [] := by
    unfold Ir.slotLays
    have h1 : b.insts.toList.takeWhile (·.op == .slot) = [] := by
      cases hi : b.insts.toList with
      | nil => rfl
      | cons i is =>
        have h2 := (Leaf.Agg.tame_fn hT 0 b hb i (by rw [hi]; exact List.mem_cons_self)).1
        rw [List.takeWhile_cons_of_neg]
        intro h3
        have h3 : i.op = .slot := by simpa using h3
        rw [h3] at h2
        cases h2
    rw [h1]
    rfl
  rw [Leaf.Agg.init_one hb]
  unfold Ir.start Ir.enter
  rw [hb]
  dsimp only
  rw [ite_eq_right (by omega), hs]
  rfl

section Meet

variable {W : World} {P : Prog A64.Reg} {M : Module} {f : FnId} {fm : FrameMode}

theorem served_meets (hP : P.Ok) (hwf : Ir.Wf.check M = .ok ()) (hT : Leaf.Agg.tameFn M f = true) (hw : wholeFn M f = true)
    (hown : fm.totalSize ≤ P.own f) (hpr : Probed P M f)
    (serve : ∀ args m a0, Enter P M f args m a0 → P.lo + fm.totalSize + 16 ≤ a0.sp.toNat + P.guard → Served W P M f fm args m a0) :
    Meets (contract P M) W M f := by
  intro _ args m0 a0 E _
  have E : Enter P M f args m0 a0 := E
  obtain ⟨hd, b0, h1, h2, _, _, h3, h4⟩ := E.head
  have hlen : b0.params.length ≤ args.length := by
    have h5 := congrArg List.length h3
    rw [List.length_map] at h5
    have := h4.1
    omega
  have hst := tame_start hT h2 hlen
  by_cases ho' : P.lo + P.own f + 16 ≤ a0.sp.toNat + P.guard
  case neg =>
    obtain ⟨h1, b, h2, h3⟩ := hpr.tight hP E ho'
    exact ⟨_, _, hst m0, .tight b h1 h2 h3⟩
  have ho : P.lo + fm.totalSize + 16 ≤ a0.sp.toNat + P.guard := by omega
  have E1 := E.whole hP
  have S := serve args _ a0 E1 ho
  have hhi := E.high
  have hh := hP.hi
  have hgl := hP.low
  have htop : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have hcut : Cut P.InGuard (Lack P a0.sp.toNat fm.totalSize) a0 (fullOf P fm a0) := ⟨_, rfl, fill_part hP ho E.mem⟩
  have hO : ∀ x, InOut P M f a0 x → P.code.inBounds x 1 = false := fun x hx => (E.out.2 x hx).2.2.1
  have hnl : ∀ {b b' : A64.State}, Cut P.InGuard (Lack P a0.sp.toNat fm.totalSize) b b' → ∀ x, InOut P M f a0 x → b.mem x = b'.mem x := by
    intro b b' h x hx
    refine (cut_facts h).2.2.2.2.2 x fun h1 => (E.out.2 x hx).2.1 ?_
    unfold Lack at h1
    unfold Below
    omega
  refine ⟨_, _, hst m0, ?_⟩
  have hfall : Falls P.InGuard (Lack P a0.sp.toNat fm.totalSize) a0 →
      Done (contract P M) W M f args m0 a0 (initLeafIrState M f args m0) a0 := by
    rintro ⟨⟨y, hy⟩, k, b, x, h1, h2, i, h3, h4⟩
    refine .tight b ?_ (reach_of h1) ⟨x, i, h2, h3, h4⟩
    show a0.sp.toNat - P.lo < P.own f
    unfold Lack at hy
    omega
  cases whole_ways (W := W) hwf hT hw h2 E.typed E.mem.ok (E.small hP) hst a0.mem with
  | wrong h => obtain ⟨w, h⟩ := h; exact .wrong w a0 h (.here _)
  | forever h1 h2 =>
    obtain ⟨g, h3, h4⟩ := S.forever h2
    rcases hcut.endless h3 fun i => (h4 i).2 with h5 | h5
    · exact hfall h5
    · exact .forever (.of_silent h1 h5)
  | ends x' x he hi hL =>
    cases hL with
    | @ret v n m hl hv k1 k2 =>
      obtain ⟨j, a', hj, s1, s2, s3, s4, s6, s7, s8⟩ := S.ret v m hi
      rcases hcut.path (path_of hj.1) with h5 | ⟨b, h5, h6⟩
      · exact hfall h5
      obtain ⟨e1, e2, e3, _, _, _⟩ := cut_facts h6
      have K := Kept.seg_but (O := InOut P M f a0) hP hhi ho (Kept.start E1) hcut k2 s6 (fun x hx => ⟨hO x hx, s7 x hx, hx⟩) s4 h6 E1.block
      exact .ret v n b he (reach_of h5) (Leave.lower E whole_live whole_thread hl hv k1
        ⟨e3.trans s1, e2.trans s2, fun r hr => (reg_gprs e1 r).trans (s3 r hr), K.mem, K.live, K.slots, K.maps, s8 b e1 (hnl h6), K.kept, K.sys,
          K.thread⟩)
    | @trap k st n m hl hv k1 k2 =>
      obtain ⟨j, t, hr, hx, s6⟩ := S.trap k st m hi
      have hfact := A64Leaf.trap_facts hx
      have code : ∀ {d : A64.State}, Cut P.InGuard (Lack P a0.sp.toNat fm.totalSize) d t.state → CodeLoaded P.code d.mem ∧ MemAgree n d.mem := by
        intro d h7
        obtain ⟨_, p2, p3⟩ := seg_code (O := InOut P M f a0) hP hhi ho (Kept.start E1) hcut k2 s6 hO hfact.2 h7
        exact ⟨p3, agree_less hl p2⟩
      cases t with
      | ret a => exact hx.2.2.elim
      | brk imm a =>
        obtain ⟨_, s, _, h1, _, h2⟩ := hr
        cases halt_state.1 _ h2
        obtain ⟨y1, y2, _⟩ := hx.2.2
        subst y1
        rcases hcut.path (path_of h1) with h5 | ⟨b, h5, h6⟩
        · exact hfall h5
        rcases h6.brk h2 with h7 | ⟨b', h7, _⟩
        · exact hfall (h7.after h5)
        cases halt_state.1 _ h7
        obtain ⟨c1, c2⟩ := code h6
        have h9 : P.tenv.siteAt b.pc = some (k, st) := by rw [(cut_facts h6).2.2.1]; exact y2
        exact .trap k st n b he (reach_of h5) ⟨c1, c2, .inl ⟨.inl h7, h9⟩⟩
          fun h10 h11 => hP.named b.pc (h9.trans (by rw [h10, h11]))
      | udf imm a =>
        obtain ⟨_, s, _, h1, _, h2⟩ := hr
        cases halt_state.2 _ h2
        obtain ⟨y1, y2, _⟩ := hx.2.2
        subst y1
        rcases hcut.path (path_of h1) with h5 | ⟨b, h5, h6⟩
        · exact hfall h5
        rcases h6.udf h2 with h7 | ⟨b', h7, _⟩
        · exact hfall (h7.after h5)
        cases halt_state.2 _ h7
        obtain ⟨c1, c2⟩ := code h6
        have h9 : P.tenv.siteAt b.pc = some (k, st) := by rw [(cut_facts h6).2.2.1]; exact y2
        exact .trap k st n b he (reach_of h5) ⟨c1, c2, .inl ⟨.inr h7, h9⟩⟩
          fun h10 h11 => hP.named b.pc (h9.trans (by rw [h10, h11]))
      | callTrap hpc kBv sBv a =>
        obtain ⟨_, _, s, _, _, h1, _, h2, _⟩ := hr
        obtain ⟨j, h3⟩ := (path_of h1).trans (path_of h2)
        obtain ⟨y1, y2, y3, y4, y5, _, _, ⟨i, z1, z2, z3⟩, _⟩ := hx.2.2
        rcases hcut.path h3 with h5 | ⟨b, h5, h6⟩
        · exact hfall h5
        obtain ⟨e1, e2, e3, e4, e5, e6⟩ := cut_facts h6
        obtain ⟨c1, c2⟩ := code h6
        have hw0 : ∀ r, b.readGpr r .w = a.readGpr r .w := fun r => by unfold A64.State.readGpr; rw [e1]
        refine .trap k st n b he (reach_of h5) ⟨c1, c2, .inr ⟨by rw [e3, y2]; exact y1, ?_, i, z1, z2, ?_⟩⟩ ?_
        · rw [hw0, y4, y3, word_code (kind_small k)]
        · rw [hw0, y5, z3, word_code z2]
        · intro _ h11
          rw [h11] at z1
          cases z1

end Meet

theorem held_map {Q R : Type} {read : R → Option (BitVec 64)} {g : Q → R} {T : Ir.Types} {t : Ir.Ty} {v : Val} {ps : List Q}
    (h : Held read T t v (ps.map g)) : Held (fun q => read (g q)) T t v ps := by
  obtain ⟨ws, h1, h2⟩ := h
  refine ⟨ws, ?_, h2⟩
  rw [← h1]
  unfold readAll
  rw [List.mapM_map]
  rfl

theorem arg_regs {Reg : Type} {T : Ir.Types} : ∀ {ts : List Ir.Ty} {rs : List Reg}, ∀ q ∈ Leaf.Agg.argLocs T rs ts, ∀ p ∈ q, ∃ r, p = .reg r
  | [], _, _, h, _, _ => by cases h
  | t :: ts, rs, q, h, p, hp => by
    unfold Leaf.Agg.argLocs at h
    rcases List.mem_cons.mp h with rfl | h
    · obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨r, rfl⟩
    · exact arg_regs q h p hp

section Checked

variable {W : World} {P : Prog A64.Reg} {M : Module} {f : FnId} {fm : FrameMode}

theorem abi_regs {h : Ir.Head} (hh : M.head? f = some h) : ∀ q ∈ (abiOf M f).args, ∀ p ∈ q, ∃ r, p = .reg r := by
  intro q hq p hp
  unfold abiOf at hq
  rw [hh] at hq
  dsimp only at hq
  split at hq
  · exact arg_regs q hq p hp
  · unfold Leaf.Agg.abiFrom at hq
    rw [hh] at hq
    exact arg_regs q hq p hp

theorem agg_entry (hP : P.Ok) (hin : Inside (P.body f) P.code) (habi : P.abi f = abiOf M f) (hloop : P.loops f = false)
    (hfm : Even16 fm) (hal : (P.body f).base.toNat % 4 = 0) {args : List Val} {m : Mem} {a0 : A64.State} (E : Enter P M f args m a0)
    (ho : P.lo + fm.totalSize + 16 ≤ a0.sp.toNat + P.guard) :
    A64Leaf.Agg.AggEntry M f (lay M P f fm m a0) (P.body f) args m (fullOf P fm a0) := by
  obtain ⟨hd, b0, h1, h2, _, _, h3, h4⟩ := E.head
  have O := opens (M := M) hP hin hal hfm ho E.align E.high E.mem
  refine ⟨hd, b0, h1, h2, h3, E.back hloop, E.mem.ok, O.layout, O.apart, O.code, O.text, ⟨⟨O.mapped, fun h => E.block.sys (lay_linux h)⟩, lay_seat E.block⟩, O.agree, E.pc, rfl, ?_⟩
  rw [← habi]
  refine args_congr h4 fun q hq p hp => ?_
  rw [habi] at hq
  obtain ⟨r, rfl⟩ := abi_regs h1 q hq p hp
  rfl

theorem agg_served {cfg : CheckConfig} {hint : FnHint} (hP : P.Ok) (hin : Inside (P.body f) P.code)
    (hck : checkAgg cfg M (P.body f) hint P.tenv f = .ok ()) (habi : P.abi f = abiOf M f) (hloop : P.loops f = false)
    (hfm : Even16 hint.frameMode) (hal : (P.body f).base.toNat % 4 = 0) {args : List Val} {m : Mem} {a0 : A64.State}
    (E : Enter P M f args m a0) (ho : P.lo + hint.frameMode.totalSize + 16 ≤ a0.sp.toNat + P.guard) :
    Served W P M f hint.frameMode args m a0 := by
  have hE := agg_entry hP hin habi hloop hfm hal E ho
  obtain ⟨hd, _, hh, hplain, _⟩ := A64Leaf.Agg.accepted_words hck
  have hout : (P.abi f).out = none := by
    rw [habi, A64Leaf.Agg.abi_plain hh hplain]
    unfold Leaf.Agg.abiFrom
    rw [hh]
  have hno : ∀ x, ¬ InOut P M f a0 x := by
    rintro x ⟨r, h, _⟩
    rw [hout] at h
    cases h
  refine ⟨fun v m' h => ?_, fun k st m' h => ?_, fun h => A64Leaf.Agg.checkAgg_forever hck rfl hE h⟩
  · obtain ⟨k, a', h1, ⟨h0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11⟩, h2⟩ := A64Leaf.Agg.checkAgg_ret_footprint hck rfl hE h
    refine ⟨k, a', h1, x2, x3, fun r hr => x4 r (List.mem_append_left _ hr), ⟨x5, x6, x7, x8, x9, x10⟩, fun p b h3 h4 h5 _ => h2 p b h3 h4 h5,
      fun p hp => (hno p hp).elim, fun b hb _ => ⟨h0, x1, ?_⟩⟩
    rw [hout, habi]
    cases hr : h0.ret with
    | none =>
      rw [hr] at x11
      cases v with
      | none => trivial
      | some _ => exact x11
    | some t =>
      rw [hr] at x11
      cases v with
      | none => exact x11
      | some v =>
        dsimp only at x11 ⊢
        have e : (fun r => some (readReg b r)) = fun r => some (readReg a' r) := funext fun r => congrArg some (reg_gprs hb r)
        rw [e]
        exact held_map (read := Leaf.Agg.regRead (readReg a')) (g := Loc.reg) x11
  · obtain ⟨j, t, h1, h2, h4⟩ := A64Leaf.Agg.checkAgg_trap_footprint hck rfl hE h
    exact ⟨j, t, h1, h2, fun p b h5 h6 h7 _ => h4 p b h5 h6 h7⟩

theorem out_served {cfg : CheckConfig} {hint : FnHint} (hP : P.Ok) (hin : Inside (P.body f) P.code) (hwf : Ir.Wf.check M = .ok ())
    (hck : checkOut cfg M (P.body f) hint P.tenv f = .ok ()) (habi : P.abi f = abiOf M f) (hloop : P.loops f = false)
    (hfm : Even16 hint.frameMode) (hal : (P.body f).base.toNat % 4 = 0) {args : List Val} {m : Mem} {a0 : A64.State}
    (E : Enter P M f args m a0) (ho : P.lo + hint.frameMode.totalSize + 16 ≤ a0.sp.toNat + P.guard) :
    Served W P M f hint.frameMode args m a0 := by
  have hE0 := agg_entry hP hin habi hloop hfm hal E ho
  obtain ⟨hd, _, _, hh, _, hhid, hT, _⟩ := A64Leaf.Agg.accepted_out hck
  have hout : (P.abi f).out = some 8#5 := by
    rw [habi]
    unfold abiOf
    rw [hh]
    dsimp only
    rw [ite_eq_left hhid]
    rfl
  have hsize : ∀ h t, M.head? f = some h → h.ret = some t → outSize M f = (M.tab.types.lay t).size := by
    intro h t h1 h2
    unfold outSize
    rw [h1]
    show ((h.ret.map _).getD 0) = _
    rw [h2]
    rfl
  have hos : hint.frameMode.totalSize ≤ a0.sp.toNat := by have := hP.low; omega
  have hed : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have hE : A64Leaf.Agg.OutEntry M f (lay M P f hint.frameMode m a0) (P.body f) args m (fullOf P hint.frameMode a0) := by
    refine ⟨hE0, fun h t h1 h2 => ⟨?_, ?_, fun i hi => ?_⟩⟩
    · have := E.out.1 _ hout
      rw [hsize h t h1 h2] at this
      exact this
    · cases hh.symm.trans h1
      unfold Leaf.Agg.hidden at hhid
      rw [h2] at hhid
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhid
      omega
    · obtain ⟨⟨d, h3⟩, h4, h5, h6⟩ := E.out.2 (readReg a0 8#5 + BitVec.ofNat 64 i) ⟨_, hout, i, by rw [hsize h t h1 h2]; exact hi, rfl⟩
      have h7 : ¬ Lack P a0.sp.toNat hint.frameMode.totalSize (readReg a0 8#5 + BitVec.ofNat 64 i) := by
        intro h7
        refine h4 ?_
        unfold Lack at h7
        unfold Below
        omega
      refine ⟨⟨d, (ite_eq_right h7).trans h3⟩, Bool.eq_false_iff.mpr fun h8 => h4 ?_, ?_, Bool.eq_false_iff.mpr fun h8 => ?_, h6⟩
      · have h8 : (lay M P f hint.frameMode m a0).frameSpan.solid.contains (readReg a0 8#5 + BitVec.ofNat 64 i) 1 = true := h8
        have h8 := solid_has hos h8
        unfold Below
        omega
      · unfold lay layoutOf A64Leaf.Span.solid A64Leaf.Span.contains
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        refine .inl (.inr ?_)
        have : (0#64 : BitVec 64).toNat = 0 := rfl
        omega
      · have hfit := hP.fits
        have h9 := hin.high
        have h10 := hin.low
        have h8 : (P.body f).inBounds (readReg a0 8#5 + BitVec.ofNat 64 i) 1 = true := h8
        rw [(in_iff hfit).mpr (by have := (in_iff (by omega)).mp h8; omega)] at h5
        cases h5
  have hfar : ∀ {g : X64.MemFn}, A64Leaf.Agg.UntouchedOut M f (lay M P f hint.frameMode m a0) m (fullOf P hint.frameMode a0) g →
      Far P M f hint.frameMode m a0 g := by
    intro g h p b h3 h4 h5 h6
    refine h p b h3 h4 h5 fun h' t h1 h2 i hi e => h6 ⟨_, hout, i, by rw [hsize h' t h1 h2]; exact hi, e⟩
  refine ⟨fun v m' h => ?_, fun k st m' h => ?_, fun h => A64Leaf.Agg.checkOut_forever hck rfl hE h⟩
  · obtain ⟨j, a', h1, ⟨x1, x2, x3, x4, h0, t, w, k1, k2, rfl, k3, k4⟩, h2⟩ := A64Leaf.Agg.checkOut_ret_footprint hck rfl hE h
    refine ⟨j, a', h1, x1, x2, fun r hr => x3 r (List.mem_append_left _ hr), x4, hfar h2, ?_, fun b hb hb' => ⟨h0, k1, ?_⟩⟩
    · rintro p ⟨r, h3, i, hi, rfl⟩
      rw [hout] at h3
      cases h3
      exact k3 i (by rw [hsize h0 t k1 k2] at hi; exact hi)
    · rw [k2, hout]
      dsimp only
      refine ⟨?_, fun j c hj => ?_⟩
      · obtain ⟨u, c, hr, _, hs⟩ := h
        obtain ⟨_, b0, h3, h4, _, _, h5, h6⟩ := E.head
        have hlen : b0.params.length ≤ args.length := by
          have h7 := congrArg List.length h5
          rw [List.length_map] at h7
          have := h6.1
          omega
        have hrun := A64Leaf.ir_runs_of_init hr
        obtain ⟨k, pos, e, n, hu⟩ : ∃ k pos e n, u = Leaf.Agg.one f k pos e n := by
          have key : ∀ {s u : Ir.State}, A64Leaf.IrRunsInit W M s u → (∃ k pos e n, s = Leaf.Agg.one f k pos e n) →
              ∃ k pos e n, u = Leaf.Agg.one f k pos e n := by
            intro s u h
            induction h with
            | here => exact fun h => h
            | more h _ ih =>
              rintro ⟨k, pos, e, n, rfl⟩
              refine ih ?_
              obtain ⟨_, d, h⟩ := h
              rcases Leaf.Agg.tame_step (W := W) (Leaf.Agg.tame_fn hT) d k pos e n with ⟨x, h7⟩ | ⟨k', pos', e', n', h7⟩
              · rw [h] at h7; cases h7
              · rw [h] at h7; cases h7; exact ⟨_, _, _, _, rfl⟩
          exact key hr ⟨_, _, _, _, Leaf.Agg.init_one h4 args m⟩
        obtain ⟨y, hy, hok⟩ := Leaf.Whole.checked_ret hwf E.typed E.mem.ok (tame_start hT h4 hlen m) hrun hu hs k1 k2
        cases hy
        exact hok
      · have hj1 : j < (M.tab.types.lay t).size := by
          have := (List.getElem?_eq_some_iff.mp hj).1
          rwa [Ir.store_length] at this
        rw [hb' _ ⟨_, hout, j, by rw [hsize h0 t k1 k2]; exact hj1, rfl⟩]
        exact k4 j c hj
  · obtain ⟨j, t, h1, h2, h4⟩ := A64Leaf.Agg.checkOut_trap_footprint hck rfl hE h
    exact ⟨j, t, h1, h2, hfar h4⟩

theorem closed_probed {cfg : CheckConfig} {M' : Module} {hint hint' : FnHint} (hP : P.Ok) (hin : Inside (P.body f) P.code)
    (hck : A64Leaf.checkClosed cfg M' (P.body f) hint' P.tenv f = .ok ()) (he : hint'.frameMode = hint.frameMode)
    (hc : hint.frameMode.holes = []) (hown : P.own f = hint.frameMode.totalSize) (hg : 8256 ≤ P.guard) : Even16 hint.frameMode ∧ Probed P M f := by
  obtain ⟨blocks, fm, cuts, hbody, hres⟩ : ∃ blocks fm cuts, M'.body? f = some blocks ∧
      A64Leaf.resolveCuts M' (P.body f) hint' P.tenv f = .ok (fm, cuts) := by
    unfold A64Leaf.checkClosed A64Leaf.checkClosedAt at hck
    dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at hck
    cases hres : A64Leaf.resolveCuts M' (P.body f) hint' P.tenv f with
    | error e => rw [hres] at hck; cases hck
    | ok pair =>
      rw [hres] at hck; dsimp only at hck
      cases hbody : M'.body? f with
      | none => rw [hbody] at hck; cases hck
      | some blocks => exact ⟨blocks, pair.1, pair.2, rfl, rfl⟩
  obtain ⟨hd, b', _, _, _, _, _, _, _, _, _, _, h11⟩ := A64Leaf.resolveCuts_head hres hbody
  refine ⟨frame_shape he.symm hc h11, ?_⟩
  have ht : hint.frameMode.totalSize ≤ 16 + hint.frameMode.locals := by
    cases hint.frameMode with
    | frameless => exact Nat.zero_le _
    | leafFrame n _ => exact Nat.le_refl _
  by_cases hd : 4096 < hint.frameMode.locals
  · obtain ⟨e, h1⟩ := A64Leaf.closed_deep hck (by rw [he]; exact hd)
    rw [he] at h1
    have h2 := Inside.follow hin hP.fits h1
    have h3 : P.own f ≤ 16 + hint.frameMode.locals := Nat.le_trans (Nat.le_of_eq hown) ht
    exact frame_probed hP (.line h2) h3 (by omega)
  · exact .small hP (by omega)

theorem agg_meets {cfg : CheckConfig} {hint : FnHint} (hP : P.Ok) (hin : Inside (P.body f) P.code) (hwf : Ir.Wf.check M = .ok ())
    (hw : wholeFn M f = true) (hck : checkAgg cfg M (P.body f) hint P.tenv f = .ok ()) (habi : P.abi f = abiOf M f)
    (hloop : P.loops f = false) (hbase : (P.body f).base.toNat % 4 = 0) (hown : P.own f = hint.frameMode.totalSize)
    (hg : 8256 ≤ P.guard) : Meets (contract P M) W M f := by
  obtain ⟨hd, M1, hh, _, _, hT, h1⟩ := A64Leaf.Agg.accepted_words hck
  obtain ⟨_, M', hint', _, h2, h3⟩ := A64Leaf.Agg.word_ok (h1 0 0#5 (by
    obtain ⟨n, h⟩ : ∃ n, max 1 (Leaf.Agg.retLen M.tab.types hd) = n + 1 := ⟨max 1 (Leaf.Agg.retLen M.tab.types hd) - 1, by omega⟩
    rw [h]
    rfl))
  obtain ⟨p1, p3⟩ := closed_probed (M := M) hP hin h3 h2 (A64Leaf.Agg.hint_plain (A64Leaf.Agg.agg_plain hck).1) hown hg
  exact served_meets hP hwf hT hw (Nat.le_of_eq hown.symm) p3 fun args m a0 E ho => agg_served hP hin hck habi hloop p1 hbase E ho

theorem out_meets {cfg : CheckConfig} {hint : FnHint} (hP : P.Ok) (hin : Inside (P.body f) P.code) (hwf : Ir.Wf.check M = .ok ())
    (hw : wholeFn M f = true) (hck : checkOut cfg M (P.body f) hint P.tenv f = .ok ()) (habi : P.abi f = abiOf M f)
    (hloop : P.loops f = false) (hbase : (P.body f).base.toNat % 4 = 0) (hown : P.own f = hint.frameMode.totalSize)
    (hg : 8256 ≤ P.guard) : Meets (contract P M) W M f := by
  obtain ⟨hd, M1, ov, hh, _, _, hT, _, h1, hc⟩ := A64Leaf.Agg.accepted_out hck
  obtain ⟨_, _, M', hint', _, _, h2, h3⟩ := A64Leaf.Agg.stored_ok h1
  obtain ⟨p1, p3⟩ := closed_probed (M := M) hP hin h3 h2 (A64Leaf.Agg.hint_plain hc) hown hg
  exact served_meets hP hwf hT hw (Nat.le_of_eq hown.symm) p3 fun args m a0 E ho => out_served hP hin hwf hck habi hloop p1 hbase E ho

theorem follow_mode {c : Code} {hint : FnHint} {tenv : A64Leaf.TrapEnv} : (A64Leaf.followHint M c tenv f hint).frameMode = hint.frameMode := by
  unfold A64Leaf.followHint A64Leaf.FnHint.frameMode
  rfl

theorem both_ok {cfg : CheckConfig} {c : Code} {hint : FnHint} {tenv : A64Leaf.TrapEnv} (h : A64Leaf.checkBoth cfg M c hint tenv f = .ok ()) :
    ∃ hint', hint'.frameMode = hint.frameMode ∧ A64Leaf.checkLeaf cfg M c hint' tenv f = .ok () := by
  unfold A64Leaf.checkBoth at h
  split at h
  · cases h
  · cases h1 : A64Leaf.checkLeaf cfg M c hint tenv f with
    | ok u => exact ⟨hint, rfl, h1⟩
    | error e =>
      rw [h1] at h
      dsimp only at h
      cases h2 : A64Leaf.checkLeaf cfg M c (A64Leaf.followHint M c tenv f hint) tenv f with
      | ok u => exact ⟨A64Leaf.followHint M c tenv f hint, follow_mode, h2⟩
      | error e' =>
        rw [h2] at h
        split at h <;> cases h

theorem all_meets {cfg : CheckConfig} {hint : FnHint} (hP : P.Ok) (hin : Inside (P.body f) P.code)
    (hck : A64Leaf.Agg.checkAll cfg M (P.body f) hint P.tenv f = .ok ())
    (hw : A64Leaf.checkBoth cfg M (P.body f) hint P.tenv f = .ok () ∨ (Ir.Wf.check M = .ok () ∧ wholeFn M f = true))
    (hfew : ∀ h, M.head? f = some h → h.params.length ≤ 8) (habi : P.abi f = abiOf M f) (hloop : P.loops f = false)
    (hbase : (P.body f).base.toNat % 4 = 0) (hown : P.own f = hint.frameMode.totalSize) (hg : 8256 ≤ P.guard) :
    Meets (contract P M) W M f := by
  have leaf : A64Leaf.checkBoth cfg M (P.body f) hint P.tenv f = .ok () → Meets (contract P M) W M f := by
    intro h
    obtain ⟨hint', h1, h2⟩ := both_ok h
    obtain ⟨hd, bs, b0, S⟩ := A64Leaf.Source.accepted_shape h2
    refine leaf_meets_any hP h2 hin hbase (fun h hh => ?_) hloop (by rw [hown, h1]) hg
    cases S.head.symm.trans hh
    rw [habi]
    exact A64Leaf.Agg.abiOf_leaf S.head S.scalar S.ret (hfew _ S.head)
  rcases hw with h | ⟨hwf, hw⟩
  · exact leaf h
  rcases A64Leaf.Agg.checkAll_ok hck with h | h | h
  · exact leaf h
  · exact agg_meets hP hin hwf hw h habi hloop hbase hown hg
  · exact out_meets hP hin hwf hw h habi hloop hbase hown hg

end Checked

end Leaf.A

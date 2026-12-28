import Leaf.CallKeptX64
import Leaf.CallSetAgg
import X64Leaf.AggWays
import Leaf.AggLeaf

set_option autoImplicit false

namespace Leaf.X

open Ir (World Module Mem Val FnId Region)
open A64Leaf (Code CheckConfig FnHint initLeafIrState IrEndsInit IrForeverInit)
open X64Leaf (CodeLoaded MemAgree Layout MemRel calleeSaved ReachStop ForeverStop leafStop retAddr runTrapStub TrapRelX64 frameOfHint)
open X64Leaf.Sim (quietLayout)
open X64Leaf.Agg (abiOf checkAgg checkOut)
open Leaf.Whole (whole wholeFn Ways EndLow whole_live whole_thread whole_less whole_ok whole_byte whole_ways)

section Lower

variable {P : Prog X64.Reg} {M : Module} {f : FnId} {args : List Val} {m0 m n : Mem} {a0 b : X64.State} {v : Option Val}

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
  refine live_small hP E.mem (x := sp a0) ⟨by omega, ?_⟩
  unfold Prog.top
  omega

theorem Enter.mended (hP : P.Ok) (E : Enter P M f args m0 a0) : Enter P M f args (whole a0.mem m0) a0 := by
  have hz := E.small hP
  have hm := E.mem
  have hl : (whole a0.mem m0).live = m0.live := whole_live
  refine ⟨E.head, E.typed, E.pc, E.align, E.low, E.high, ⟨whole_ok hm.ok hz, hm.code, fun r hr hk i hi hx => ?_, fun r hr i hi => ?_, hm.stack,
    hm.guard, fun r hr => hm.off r (hl ▸ hr), fun r hr => hm.bare r (hl ▸ hr)⟩, E.back,
    ⟨E.out.1, fun x hx => ⟨(E.out.2 x hx).1, (E.out.2 x hx).2.1, (E.out.2 x hx).2.2.1, fun r hr => (E.out.2 x hx).2.2.2 r (hl ▸ hr)⟩⟩,
    E.block.trans whole_thread.symm⟩
  · have hr0 : r ∈ m0.live := hl ▸ hr
    have h1 := hm.text r hr0 hk i hi hx
    rw [whole_byte hm.ok hz ⟨r, hr0, has_byte hm.ok hr0 hi⟩]
    obtain ⟨d, h2⟩ := read_some hx
    show _ = (P.code.readU8 (r.base + BitVec.ofNat 64 i)).map _
    rw [h1]
    rw [show P.code.readU8 (r.base + BitVec.ofNat 64 i) = some d from h2]
    rfl
  · have hr0 : r ∈ m0.live := hl ▸ hr
    obtain ⟨⟨d, h1⟩, h2⟩ := hm.agree r hr0 i hi
    refine ⟨⟨d, h1⟩, fun c hc => ?_⟩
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
    fun x d hx h3 h4 h5 => L.kept x d hx h3 (by rw [h1]; exact h4) h5, L.fs, hl.2.2.trans (L.thread.trans h2)⟩
  · obtain ⟨r, h3, h4⟩ := L.mem.ok.tidy x d (hl.1 _ _ hx)
    exact ⟨r, hv ▸ h3, h4⟩
  · have hr0 : r ∈ m0.live := K.live ▸ hr
    rw [K.text r hr0 hk _ (has_byte E.mem.ok hr0 hi)]
    exact E.mem.text r hr0 hk i hi hx

end Lower

def Gives (P : Prog X64.Reg) (M : Module) (f : FnId) (a0 : X64.State) (v : Option Val) (b : X64.State) : Prop :=
  ∃ h, M.head? f = some h ∧
    match h.ret, v with
    | none, none => True
    | some t, some v => match (P.abi f).out with
      | none => Held (fun r => some (b.gprs r)) M.tab.types t v (P.abi f).ret
      | some r => b.gprs X64.Reg.rax = a0.gprs r ∧ M.tab.types.ok t v ∧ ImageAt b.mem (M.tab.types.store t v) (a0.gprs r)
    | _, _ => False

abbrev layOf (P : Prog X64.Reg) (f : FnId) (fr : X64Leaf.Frame) (a0 : X64.State) : Layout := quietLayout (P.body f) (sp a0) fr a0.fs

abbrev fullOf (P : Prog X64.Reg) (fr : X64Leaf.Frame) (a0 : X64.State) : X64.State :=
  { a0 with mem := fill P (sp a0).toNat (ownOf fr) a0.mem }

def Far (P : Prog X64.Reg) (M : Module) (f : FnId) (fr : X64Leaf.Frame) (m : Mem) (a0 : X64.State) (g : X64.MemFn) : Prop :=
  ∀ (p : BitVec 64) (b : BitVec 8), (fullOf P fr a0).mem p = some b → (layOf P f fr a0).frameSpan.contains p 1 = false →
    (∀ r ∈ m.live, r.has p 1 = false) → ¬ InOut P M f a0 p → g p = some b

structure Served (W : World) (P : Prog X64.Reg) (M : Module) (f : FnId) (fr : X64Leaf.Frame) (args : List Val) (m : Mem) (a0 : X64.State) : Prop where
  ret : ∀ v m', IrEndsInit W M (initLeafIrState M f args m) (.ret v m') →
    ∃ a', ReachStop (leafStop (P.body f) P.tenv (retAddr (layOf P f fr a0) (fullOf P fr a0))) (fullOf P fr a0) a' ∧
      a'.rip = retAddr (layOf P f fr a0) (fullOf P fr a0) ∧ sp a' = sp a0 + 8#64 ∧ (∀ r ∈ calleeSaved, a'.gprs r = a0.gprs r) ∧
      MemRel (layOf P f fr a0) (P.body f) m' a'.mem ∧ a'.fs = a0.fs ∧ Far P M f fr m a0 a'.mem ∧
      (∀ x, InOut P M f a0 x → ∃ d : BitVec 8, a'.mem x = some d) ∧
      ∀ b : X64.State, b.gprs = a'.gprs → (∀ x, InOut P M f a0 x → b.mem x = a'.mem x) → Gives P M f a0 v b
  trap : ∀ k st m', IrEndsInit W M (initLeafIrState M f args m) (.trap k st m') →
    ∃ a' t, ReachStop (leafStop (P.body f) P.tenv (retAddr (layOf P f fr a0) (fullOf P fr a0))) (fullOf P fr a0) a' ∧
      runTrapStub (P.body f) P.tenv a' = some t ∧ TrapRelX64 P.tenv (layOf P f fr a0) (P.body f) (fullOf P fr a0) k st m' t ∧
      Far P M f fr m a0 t.state.mem
  forever : IrForeverInit W M (initLeafIrState M f args m) →
    ForeverStop (leafStop (P.body f) P.tenv (retAddr (layOf P f fr a0) (fullOf P fr a0))) (fullOf P fr a0)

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

variable {W : World} {P : Prog X64.Reg} {M : Module} {f : FnId} {fr : X64Leaf.Frame}

theorem served_meets (hP : P.Ok) (hin : Inside (P.body f) P.code) (hwf : Ir.Wf.check M = .ok ()) (hT : Leaf.Agg.tameFn M f = true)
    (hw : wholeFn M f = true) (hinn : fr.inn ≤ (P.abi f).stack) (hown : ownOf fr ≤ P.own f) (hpr : Probed P M f)
    (serve : ∀ args m a0, Enter P M f args m a0 → P.lo + ownOf fr + 16 ≤ (sp a0).toNat + P.guard → Served W P M f fr args m a0) :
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
  by_cases ho' : P.lo + P.own f + 16 ≤ (sp a0).toNat + P.guard
  case neg =>
    obtain ⟨h1, b, h2, h3⟩ := hpr.tight hP E ho'
    exact ⟨_, _, hst m0, .tight b h1 h2 h3⟩
  have ho : P.lo + ownOf fr + 16 ≤ (sp a0).toNat + P.guard := by omega
  have E1 := E.mended hP
  have S := serve args _ a0 E1 ho
  have hhi := E.high
  have hlow := E.low
  have hh := hP.hi
  have hgl := hP.low
  have htop : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  have hcut : Cut P.InGuard (Lack P (sp a0).toNat (ownOf fr)) a0 (fullOf P fr a0) := ⟨_, rfl, fill_part hP ho hlow E.mem⟩
  have hO : ∀ x, InOut P M f a0 x → P.code.inBounds x 1 = false := fun x hx => (E.out.2 x hx).2.2.1
  have hnl : ∀ {b b' : X64.State}, Cut P.InGuard (Lack P (sp a0).toNat (ownOf fr)) b b' → ∀ x, InOut P M f a0 x → b.mem x = b'.mem x := by
    intro b b' h x hx
    refine (cut_same h).2.2.2 x fun h1 => (E.out.2 x hx).2.1 ?_
    unfold Lack at h1
    unfold Below
    omega
  refine ⟨_, _, hst m0, ?_⟩
  have hfall : Falls P.InGuard (Lack P (sp a0).toNat (ownOf fr)) a0 →
      Done (contract P M) W M f args m0 a0 (initLeafIrState M f args m0) a0 := by
    rintro ⟨⟨y, hy⟩, k, b, x, h1, h2, i, h3, h4⟩
    refine .tight b ?_ (reach_of h1) ⟨x, i, h2, h3, h4⟩
    show (sp a0).toNat - P.lo < P.own f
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
      obtain ⟨a', ⟨j, hj⟩, s1, s2, s3, s4, s5, s6, s7, s8⟩ := S.ret v m hi
      rcases hcut.path (path_of hj) with h5 | ⟨b, h5, h6⟩
      · exact hfall h5
      obtain ⟨e1, e2, _, _⟩ := cut_same h6
      have K := Kept.seg_but (O := InOut P M f a0) hP hinn hlow hhi ho (Kept.start E1) hcut k2 s6 (fun x hx => ⟨hO x hx, s7 x hx, hx⟩) s4 h6
        s5 E1.block
      obtain ⟨r, q1, q2⟩ := ret_of (fr := fr) (c := P.body f) (own := ownOf fr) hP E
      refine .ret v n b he (reach_of h5) (Leave.lower E whole_live whole_thread hl hv k1
        ⟨by rw [q1, e2, s1, q2], ?_, fun r hr => by rw [e1]; exact s3 r hr, K.mem, K.live, K.slots, K.maps, s8 b e1 (hnl h6), K.kept, K.fs, K.thread⟩)
      show b.gprs X64.Reg.rsp = _
      rw [e1]
      exact s2
    | @trap k st n m hl hv k1 k2 =>
      obtain ⟨a', t, ⟨j, hj⟩, ht, hx, s6⟩ := S.trap k st m hi
      rcases hcut.path (path_of hj) with h5 | ⟨b, h5, h6⟩
      · exact hfall h5
      have code : ∀ {d : X64.State}, Cut P.InGuard (Lack P (sp a0).toNat (ownOf fr)) d t.state → MemAgree n d.mem ∧ CodeLoaded P.code d.mem := by
        intro d h7
        obtain ⟨_, p2, p3⟩ := seg_code (O := InOut P M f a0) hP hinn hlow hhi ho (Kept.start E1) hcut k2 s6 hO hx.mem.agree h7
        exact ⟨agree_less hl p2, p3⟩
      unfold runTrapStub at ht
      split at ht
      · split at ht
        · rename_i s hs
          cases ht
          have e : s = a' := fault_state hs
          subst e
          rcases h6.ud2 hs with h7 | h7
          · exact hfall (h7.after h5)
          obtain ⟨c2, c1⟩ := code h6
          have h9 : P.tenv.siteAt b.rip = some (k, st) := by rw [(cut_same h6).2.1]; exact hx.place
          exact .trap k st n b he (reach_of h5) ⟨c1, c2, .inl ⟨h7, h9⟩⟩
            fun h10 h11 => hP.named b.rip (h9.trans (by rw [h10, h11]))
        · cases ht
      · split at ht
        · rename_i s hs
          split at ht
          · cases ht
            rcases h6.path (path_of_run hs) with h7 | ⟨d, h7, h8⟩
            · exact hfall (h7.after h5)
            obtain ⟨q, h9⟩ := h5.trans h7
            obtain ⟨c2, c1⟩ := code h8
            obtain ⟨e1, e2, _, _⟩ := cut_same h8
            obtain ⟨p1, p2, p3, _, _⟩ := hx.place
            refine .trap k st n d he (reach_of h9) ⟨c1, c2, .inr ⟨by rw [e2]; exact p1, by rw [e1]; exact p2, by rw [e1]; exact p3⟩⟩ ?_
            obtain ⟨n, h10, _⟩ := p3
            intro _ h11
            rw [h11] at h10
            cases h10
          · cases ht
        · cases ht
      · cases ht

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
    (hinn : fr.inn ≤ (P.abi f).stack) (hfr : fr.ok = true) (hal : (P.body f).base.toNat % 16 = 0) {args : List Val} {m : Mem} {a0 : X64.State}
    (E : Enter P M f args m a0) (ho : P.lo + ownOf fr + 16 ≤ (sp a0).toNat + P.guard) :
    X64Leaf.Agg.AggEntry M f (layOf P f fr a0) (P.body f) args m (fullOf P fr a0) := by
  obtain ⟨hd, b0, h1, h2, _, _, h3, h4⟩ := E.head
  refine ⟨⟨hd, b0, h1, h2, h3, ?_⟩, layout_ok hP hinn E.low E.high ho hin hal E.align hfr,
    Kept.rel hP hinn E.low E.high ho hin E.block (Kept.start E), E.pc, rfl, ?_, rfl⟩
  · rw [← habi]
    refine args_congr h4 fun q hq p hp => ?_
    rw [habi] at hq
    obtain ⟨r, rfl⟩ := abi_regs h1 q hq p hp
    rfl
  · obtain ⟨r, q1, q2⟩ := ret_of (fr := fr) (c := P.body f) (own := ownOf fr) hP E
    rw [q2]
    exact E.back hloop r q1

theorem agg_served {cfg : CheckConfig} {hint : FnHint} (hP : P.Ok) (hin : Inside (P.body f) P.code)
    (hck : checkAgg cfg M (P.body f) hint P.tenv f = .ok ()) (habi : P.abi f = abiOf M f) (hloop : P.loops f = false)
    (hfr : (frameOfHint hint).ok = true) (hal : (P.body f).base.toNat % 16 = 0) {args : List Val} {m : Mem} {a0 : X64.State}
    (E : Enter P M f args m a0) (ho : P.lo + ownOf (frameOfHint hint) + 16 ≤ (sp a0).toNat + P.guard) :
    Served W P M f (frameOfHint hint) args m a0 := by
  have hE := agg_entry hP hin habi hloop (Nat.zero_le _) hfr hal E ho
  obtain ⟨hd, _, hh, hplain, _⟩ := X64Leaf.Agg.accepted_words hck
  have hout : (P.abi f).out = none := by
    rw [habi, X64Leaf.Agg.abi_plain hh hplain]
    unfold Leaf.Agg.abiFrom
    rw [hh]
  have hno : ∀ x, ¬ InOut P M f a0 x := by
    rintro x ⟨r, h, _⟩
    rw [hout] at h
    cases h
  refine ⟨fun v m' h => ?_, fun k st m' h => ?_, fun h => X64Leaf.Agg.checkAgg_forever hck rfl hE h⟩
  · obtain ⟨a', h1, x, h2⟩ := X64Leaf.Agg.checkAgg_ret_footprint hck rfl hE h
    refine ⟨a', h1, x.pc, x.sp, x.regs, x.mem, x.fs, fun p b h3 h4 h5 _ => h2 p b h3 h4 h5, fun p hp => (hno p hp).elim, fun b hb _ => ?_⟩
    obtain ⟨h, h3, h4⟩ := x.value
    refine ⟨h, h3, ?_⟩
    cases hr : h.ret with
    | none =>
      rw [hr] at h4
      cases v with
      | none => trivial
      | some v => exact h4
    | some t =>
      rw [hr] at h4
      cases v with
      | none => exact h4
      | some v =>
        dsimp only
        rw [hout, habi, hb]
        dsimp only at h4
        exact held_map (read := Leaf.Agg.regRead a'.gprs) (g := Loc.reg) h4
  · obtain ⟨a', t, h1, h2, h3, h4⟩ := X64Leaf.Agg.checkAgg_trap_footprint hck rfl hE h
    exact ⟨a', t, h1, h2, h3, fun p b h5 h6 h7 _ => h4 p b h5 h6 h7⟩

theorem out_served {cfg : CheckConfig} {hint : FnHint} (hP : P.Ok) (hin : Inside (P.body f) P.code) (hwf : Ir.Wf.check M = .ok ())
    (hck : checkOut cfg M (P.body f) hint P.tenv f = .ok ()) (habi : P.abi f = abiOf M f) (hloop : P.loops f = false)
    (hfr : (frameOfHint hint).ok = true) (hal : (P.body f).base.toNat % 16 = 0) {args : List Val} {m : Mem} {a0 : X64.State}
    (E : Enter P M f args m a0) (ho : P.lo + ownOf (frameOfHint hint) + 16 ≤ (sp a0).toNat + P.guard) :
    Served W P M f (frameOfHint hint) args m a0 := by
  have hE0 := agg_entry hP hin habi hloop (Nat.zero_le _) hfr hal E ho
  obtain ⟨hd, _, _, hh, _, hhid, hT, _⟩ := X64Leaf.Agg.accepted_out hck
  have hout : (P.abi f).out = some X64.Reg.rdi := by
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
  have hos : ownOf (frameOfHint hint) ≤ (sp a0).toNat := by have := hP.low; omega
  have hE : X64Leaf.Agg.OutEntry M f (layOf P f (frameOfHint hint) a0) (P.body f) args m (fullOf P (frameOfHint hint) a0) := by
    refine ⟨hE0, fun h t h1 h2 => ⟨?_, ?_, fun i hi => ?_⟩⟩
    · have := E.out.1 _ hout
      rw [hsize h t h1 h2] at this
      exact this
    · cases hh.symm.trans h1
      unfold Leaf.Agg.hidden at hhid
      rw [h2] at hhid
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhid
      omega
    · obtain ⟨⟨d, h3⟩, h4, h5, h6⟩ := E.out.2 (a0.gprs X64.Reg.rdi + BitVec.ofNat 64 i) ⟨_, hout, i, by rw [hsize h t h1 h2]; exact hi, rfl⟩
      show (∃ b : BitVec 8, fill P (sp a0).toNat (ownOf (frameOfHint hint)) a0.mem (a0.gprs X64.Reg.rdi + BitVec.ofNat 64 i) = some b) ∧
        (layOf P f (frameOfHint hint) a0).frameSpan.solid.contains (a0.gprs X64.Reg.rdi + BitVec.ofNat 64 i) 1 = false ∧
        (layOf P f (frameOfHint hint) a0).guardSpan.solid.contains (a0.gprs X64.Reg.rdi + BitVec.ofNat 64 i) 1 = false ∧
        (P.body f).inBounds (a0.gprs X64.Reg.rdi + BitVec.ofNat 64 i) 1 = false ∧
        ∀ r ∈ m.live, r.has (a0.gprs X64.Reg.rdi + BitVec.ofNat 64 i) 1 = false
      revert h3 h4 h5 h6
      generalize a0.gprs X64.Reg.rdi + BitVec.ofNat 64 i = x
      intro h3 h4 h5 h6
      have h7 : ¬ Lack P (sp a0).toNat (ownOf (frameOfHint hint)) x := by
        intro h7
        refine h4 ?_
        unfold Lack at h7
        have := E.low
        unfold Below Prog.top
        omega
      refine ⟨⟨d, (ite_eq_right h7).trans h3⟩, Bool.eq_false_iff.mpr fun h8 => h4 ?_, ?_, Bool.eq_false_iff.mpr fun h8 => ?_, h6⟩
      · have h8 := solid_has hos h8
        have hinn : (frameOfHint hint).inn = 0 := rfl
        rw [hinn] at h8
        unfold Below Prog.top
        omega
      · unfold layOf quietLayout A64Leaf.Span.solid A64Leaf.Span.contains
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        refine .inl (.inr ?_)
        have : (0#64 : BitVec 64).toNat = 0 := rfl
        omega
      · have hfit := hP.fits
        have h9 := hin.high
        have h10 := hin.low
        rw [(in_iff hfit).mpr (by have := (in_iff (by omega)).mp h8; omega)] at h5
        cases h5
  have hfar : ∀ {g : X64.MemFn}, X64Leaf.Agg.UntouchedOut M f (layOf P f (frameOfHint hint) a0) m (fullOf P (frameOfHint hint) a0) g →
      Far P M f (frameOfHint hint) m a0 g := by
    intro g h p b h3 h4 h5 h6
    refine h p b h3 h4 h5 fun h' t h1 h2 i hi e => h6 ⟨_, hout, i, by rw [hsize h' t h1 h2]; exact hi, e⟩
  refine ⟨fun v m' h => ?_, fun k st m' h => ?_, fun h => X64Leaf.Agg.checkOut_forever hck rfl hE h⟩
  · obtain ⟨a', h1, x, h2⟩ := X64Leaf.Agg.checkOut_ret_footprint hck rfl hE h
    obtain ⟨h0, t, w, k1, k2, rfl, k3, k4⟩ := x.value
    refine ⟨a', h1, x.pc, x.sp, x.regs, x.mem, x.fs, hfar h2, ?_, fun b hb hb' => ⟨h0, k1, ?_⟩⟩
    · rintro p ⟨r, h3, i, hi, rfl⟩
      rw [hout] at h3
      cases h3
      exact x.held h0 t k1 k2 i (by rw [hsize h0 t k1 k2] at hi; exact hi)
    · rw [k2, hout]
      dsimp only
      refine ⟨by rw [hb]; exact k3, ?_, fun j c hj => ?_⟩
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
  · obtain ⟨a', t, h1, h2, h3, h4⟩ := X64Leaf.Agg.checkOut_trap_footprint hck rfl hE h
    exact ⟨a', t, h1, h2, h3, hfar h4⟩

theorem closed_probed {cfg : CheckConfig} {M' : Module} {hint hint' : FnHint} (hP : P.Ok) (hin : Inside (P.body f) P.code)
    (hck : X64Leaf.checkClosedX64 cfg M' (P.body f) hint' P.tenv f = .ok ()) (he : frameOfHint hint' = frameOfHint hint)
    (hown : P.own f = ownOf (frameOfHint hint)) (hg : 4120 ≤ P.guard) :
    (frameOfHint hint).ok = true ∧ (P.body f).base.toNat % 16 = 0 ∧ Probed P M f := by
  obtain ⟨h1, h2⟩ := X64Leaf.Sim.closed_frame X64Leaf.goals.cut.frame hck
  rw [he] at h1
  have h3 := (X64Leaf.frame_ok_locals h1).1
  unfold ownOf at hown
  refine ⟨h1, h2, ?_⟩
  by_cases h : 4096 ≤ (frameOfHint hint).locals
  · have h4 := X64Leaf.Sim.closed_climbed X64Leaf.goals.cut.frame hck (by rw [he]; exact h)
    rw [he] at h4
    exact climbed_probed hP (fun _ => hin.loaded hP.fits) h4 (Nat.le_of_eq hown) (by omega)
  · exact .small (by omega)

theorem agg_meets {cfg : CheckConfig} {hint : FnHint} (hP : P.Ok) (hin : Inside (P.body f) P.code) (hwf : Ir.Wf.check M = .ok ())
    (hw : wholeFn M f = true) (hck : checkAgg cfg M (P.body f) hint P.tenv f = .ok ()) (habi : P.abi f = abiOf M f)
    (hloop : P.loops f = false) (hown : P.own f = ownOf (frameOfHint hint)) (hg : 4120 ≤ P.guard) : Meets (contract P M) W M f := by
  obtain ⟨hd, M1, hh, _, _, hT, h1⟩ := X64Leaf.Agg.accepted_words hck
  obtain ⟨_, M', hint', _, h2, _, h3⟩ := X64Leaf.Agg.word_ok (h1 0 X64.Reg.rax (by
    obtain ⟨n, h⟩ : ∃ n, max 1 (Leaf.Agg.retLen M.tab.types hd) = n + 1 := ⟨max 1 (Leaf.Agg.retLen M.tab.types hd) - 1, by omega⟩
    rw [h]
    rfl))
  obtain ⟨p1, p2, p3⟩ := closed_probed (M := M) hP hin h3 h2 hown hg
  exact served_meets hP hin hwf hT hw (Nat.zero_le _) (Nat.le_of_eq hown.symm) p3 fun args m a0 E ho =>
    agg_served hP hin hck habi hloop p1 p2 E ho

theorem out_meets {cfg : CheckConfig} {hint : FnHint} (hP : P.Ok) (hin : Inside (P.body f) P.code) (hwf : Ir.Wf.check M = .ok ())
    (hw : wholeFn M f = true) (hck : checkOut cfg M (P.body f) hint P.tenv f = .ok ()) (habi : P.abi f = abiOf M f)
    (hloop : P.loops f = false) (hown : P.own f = ownOf (frameOfHint hint)) (hg : 4120 ≤ P.guard) : Meets (contract P M) W M f := by
  obtain ⟨hd, M1, ov, hh, _, _, hT, _, h1, _⟩ := X64Leaf.Agg.accepted_out hck
  obtain ⟨_, _, M', hint', _, _, h2, _, h3⟩ := X64Leaf.Agg.stored_ok h1
  obtain ⟨p1, p2, p3⟩ := closed_probed (M := M) hP hin h3 h2 hown hg
  exact served_meets hP hin hwf hT hw (Nat.zero_le _) (Nat.le_of_eq hown.symm) p3 fun args m a0 E ho =>
    out_served hP hin hwf hck habi hloop p1 p2 E ho

theorem all_meets {cfg : CheckConfig} {hint : FnHint} (hP : P.Ok) (hin : Inside (P.body f) P.code)
    (hck : X64Leaf.Agg.checkAll cfg M (P.body f) hint P.tenv f = .ok ())
    (hw : X64Leaf.checkBoth cfg M (P.body f) hint P.tenv f = .ok () ∨ (Ir.Wf.check M = .ok () ∧ wholeFn M f = true))
    (habi : P.abi f = abiOf M f) (hloop : P.loops f = false) (hown : P.own f = ownOf (frameOfHint hint)) (hg : 4120 ≤ P.guard) :
    Meets (contract P M) W M f := by
  have leaf : X64Leaf.checkBoth cfg M (P.body f) hint P.tenv f = .ok () → Meets (contract P M) W M f := by
    intro h
    obtain ⟨hint', h1, h2⟩ := X64Leaf.both_ok h
    obtain ⟨⟨hd, b0, S⟩, _, _, _⟩ := X64Leaf.accepted_parts h2
    refine leaf_meets_any hP h2 hin (fun h hh => ?_) hloop (by rw [hown, ← h1]; rfl) hg
    cases S.head.symm.trans hh
    rw [habi]
    exact X64Leaf.Agg.abiOf_leaf S.head S.scalar S.scalarRet
      (Nat.le_trans S.few (by rw [show hint'.frame.holes = [] from X64Leaf.accepted_clean h2]; exact Nat.le_refl _))
  rcases hw with h | ⟨hwf, hw⟩
  · exact leaf h
  rcases X64Leaf.Agg.checkAll_ok hck with h | h | h
  · exact leaf h
  · exact agg_meets hP hin hwf hw h habi hloop hown hg
  · exact out_meets hP hin hwf hw h habi hloop hown hg

end Meet

end Leaf.X

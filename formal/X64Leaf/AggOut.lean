import X64Leaf.AggSound
import Leaf.AggRoom

set_option autoImplicit false

namespace X64Leaf.Agg

open A64Leaf (Code TrapEnv CheckConfig ValRep IrEndsInit IrForeverInit initLeafIrState Span regionSpan CodeMatchesText)
open Leaf (Loc Abi Held ArgsHeld ImageAt)
open Leaf.Agg (Cfg Out Params splitOut flatOf hidden tameFn shapeOf MadeOut out_of piecesAll pieces EndRel EndGrown regRead Side
  Away roomMem room_ok room_over room_room out_same has_iff point_in apart_of grow_run grow_run_forever)
open Sim (ReachesAt)

structure Space (L : Layout) (c : Code) (m0 : Ir.Mem) (g : X64.MemFn) (A : BitVec 64) (n : Nat) : Prop where
  fits : A.toNat + n ≤ 2 ^ 64
  pos : 0 < n
  free : ∀ i : Nat, i < n → (∃ b : BitVec 8, g (A + BitVec.ofNat 64 i) = some b) ∧
    L.frameSpan.solid.contains (A + BitVec.ofNat 64 i) 1 = false ∧ L.guardSpan.solid.contains (A + BitVec.ofNat 64 i) 1 = false ∧
    c.inBounds (A + BitVec.ofNat 64 i) 1 = false ∧ ∀ r ∈ m0.live, r.has (A + BitVec.ofNat 64 i) 1 = false

theorem Space.away {L : Layout} {c : Code} {m0 : Ir.Mem} {g : X64.MemFn} {A : BitVec 64} {n : Nat} (H : Space L c m0 g A n) :
    Away m0 A n := ⟨H.fits, H.pos, fun r hr i hi => (H.free i hi).2.2.2.2 r hr⟩

theorem span_apart {A : BitVec 64} {n : Nat} {s : Span} (hf : A.toNat + n ≤ 2 ^ 64) (hn : 0 < n)
    (h : ∀ i : Nat, i < n → s.solid.contains (A + BitVec.ofNat 64 i) 1 = false) : (⟨A, n, []⟩ : Span).disjoint s = true := by
  refine Span.solid_disjoint ?_
  unfold Span.disjoint
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  by_cases hz : s.solid.size = 0
  · exact .inl (.inl (.inr hz))
  · rcases apart_of (b := s.solid.base.toNat) (k := s.solid.size) hf hn (by omega) (fun i hi hc => by
      have h1 := h i hi
      unfold Span.contains at h1
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at h1
      have := (A + BitVec.ofNat 64 i).isLt
      rcases h1 with (h1 | h1) | h1 | h1
      · omega
      · omega
      · omega
      · cases h1) with h | h
    · exact .inl (.inr h)
    · exact .inr (.inl h)

theorem mem_room {L : Layout} {c : Code} {m0 : Ir.Mem} {g : X64.MemFn} {A : BitVec 64} {n : Nat} (hL : L.Ok c)
    (H : MemRel L c m0 g) (S : Space L c m0 g A n) : MemRel L c (roomMem m0 A n) g := by
  refine ⟨room_ok S.away H.ok, fun r hr => ?_, H.code, fun r hr hk i hi => ?_, H.frame, fun r hr i hi => ?_, H.thread⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · refine ⟨span_apart S.fits S.pos fun i hi => (S.free i hi).2.1, span_apart S.fits S.pos fun i hi => (S.free i hi).2.2.1,
        fun _ => span_apart S.fits S.pos fun i hi => ?_⟩
      have h1 := (S.free i hi).2.2.2.1
      have l3 := hL.codeFits
      rw [hL.code] at l3 ⊢
      have l3 : c.base.toNat + c.bytes.size ≤ 2 ^ 64 := of_decide_eq_true l3
      have h2 : ¬ (c.base.toNat ≤ (A + BitVec.ofNat 64 i).toNat ∧ (A + BitVec.ofNat 64 i).toNat + 1 ≤ c.base.toNat + c.bytes.size) := by
        unfold Code.inBounds at h1
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at h1
        omega
      unfold Span.solid Span.contains Code.size
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h3 : c.base.toNat ≤ (A + BitVec.ofNat 64 i).toNat
      · exact .inl (.inr fun h4 => h2 ⟨h3, h4⟩)
      · exact .inl (.inl h3)
    · exact H.disjoint r (List.mem_filter.mp hr).1
  · rcases List.mem_cons.mp hr with rfl | hr
    · cases hk
    · exact H.text r (List.mem_filter.mp hr).1 hk i hi
  · rcases List.mem_cons.mp hr with rfl | hr
    · refine ⟨(S.free i hi).1, fun b hb => ?_⟩
      obtain ⟨r, h1, h2⟩ := H.ok.tidy _ b hb
      rw [(S.free i hi).2.2.2.2 r h1] at h2
      cases h2
    · exact H.agree r (List.mem_filter.mp hr).1 i hi

theorem mem_back {L : Layout} {c : Code} {n0 m0 n m m' : Ir.Mem} {g0 g : X64.MemFn} (H0 : MemRel L c n0 g0)
    (S : Side n0 m0 n m) (hl : m'.live = m.live)
    (ho : ∀ a, (∃ r ∈ n0.live, r.has a 1 = true) → m'.byte a = m.byte a) (H : MemRel L c m' g) : MemRel L c n g := by
  have key : ∀ r ∈ n.live, ∀ i : Nat, i < r.size → r ∈ m'.live ∧
      m'.byte (r.base + BitVec.ofNat 64 i) = n.byte (r.base + BitVec.ofNat 64 i) := by
    intro r hr i hi
    have hr0 : r ∈ n0.live := S.live ▸ hr
    have hh : ∃ r ∈ n0.live, r.has (r.base + BitVec.ofNat 64 i) 1 = true := ⟨r, hr0, A64Leaf.has_of_byte (H0.ok.fits r hr0) hi⟩
    refine ⟨?_, ?_⟩
    · rw [hl, S.live']
      exact S.over.live r hr0 (by omega)
    · have hh : ∃ q ∈ n0.live, q.has (r.base + BitVec.ofNat 64 i) 1 = true :=
        ⟨r, hr0, A64Leaf.has_of_byte (H0.ok.fits r hr0) hi⟩
      rw [ho _ hh, S.same _ hh]
  refine ⟨S.ok, fun r hr => H0.disjoint r (S.live ▸ hr), H.code, fun r hr hk i hi => ?_, H.frame, fun r hr i hi => ?_, S.thread.trans H0.thread⟩
  · obtain ⟨h1, h2⟩ := key r hr i hi
    have h3 := H.text r h1 hk i hi
    dsimp only at h3 ⊢
    rw [← h2]
    exact h3
  · obtain ⟨h1, h2⟩ := key r hr i hi
    have h3 := H.agree r h1 i hi
    dsimp only at h3 ⊢
    rw [← h2]
    exact h3

theorem stored_ok {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    {ov : Bool} (h : checkStored cfg M c hint tenv f ov = .ok ()) :
    ∃ C M1 M2 hint', splitOut M f (mkOut M.tab.types ov) = some (C, M1) ∧ closeFn M1 f = .ok M2 ∧
      frameOfHint hint' = frameOfHint hint ∧ checkHead M2 f hint.frame.holes.length = .ok () ∧
      checkClosedAtX64 X64.Reg.rax cfg M2 c hint' tenv f = .ok () := by
  unfold checkStored at h
  split at h
  · cases h
  · rename_i C M1 h1
    split at h
    · cases h
    · rename_i M2 h2
      split at h
      · cases h
      · rename_i h3
        obtain ⟨x, hx, hk⟩ := tryHints_ok h
        exact ⟨C, M1, M2, x, h1, h2, hints_frame hx, h3, hk⟩

theorem accepted_out {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (h : checkOut cfg M c hint tenv f = .ok ()) :
    ∃ hd M1 ov, M.head? f = some hd ∧ Leaf.Agg.flatArgs M.tab.types hd = true ∧ hidden M.tab.types 17 hd = true ∧
      tameFn M f = true ∧ closeFn M f = .ok M1 ∧ checkStored cfg M1 c hint tenv f ov = .ok () ∧ hint.frame.holes = [] := by
  unfold checkOut at h
  split at h
  · cases h
  · rename_i hd hh
    split at h
    · rename_i hp
      simp only [Bool.and_eq_true] at hp
      split at h
      · cases h
      · rename_i M1 hM
        split at h
        · rename_i hk; exact ⟨hd, M1, _, hh, hp.1.1.2, hp.1.2, hp.2, hM, hk, List.isEmpty_iff.mp hp.1.1.1⟩
        · split at h
          · rename_i hk; exact ⟨hd, M1, _, hh, hp.1.1.2, hp.1.2, hp.2, hM, hk, List.isEmpty_iff.mp hp.1.1.1⟩
          · cases h
    · cases h

structure OutEntry (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (args : List Ir.Val) (m0 : Ir.Mem)
    (a0 : X64.State) : Prop where
  entry : AggEntry M f L c args m0 a0
  space : ∀ h t, M.head? f = some h → h.ret = some t → Space L c m0 a0.mem (a0.gprs X64.Reg.rdi) (M.tab.types.lay t).size

structure OutExit (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (a0 : X64.State) (v : Option Ir.Val) (m : Ir.Mem)
    (a : X64.State) : Prop where
  pc : a.rip = retAddr L a0
  sp : a.gprs X64.Reg.rsp = a0.gprs X64.Reg.rsp + 8#64
  regs : ∀ r ∈ calleeSaved, a.gprs r = a0.gprs r
  mem : MemRel L c m a.mem
  fs : a.fs = L.thread
  value : ∃ (h : Ir.Head) (t : Ir.Ty) (w : Ir.Val), M.head? f = some h ∧ h.ret = some t ∧ v = some w ∧
    a.gprs X64.Reg.rax = a0.gprs X64.Reg.rdi ∧ ImageAt a.mem (M.tab.types.store t w) (a0.gprs X64.Reg.rdi)
  held : ∀ (h : Ir.Head) (t : Ir.Ty), M.head? f = some h → h.ret = some t → ∀ i : Nat, i < (M.tab.types.lay t).size →
    ∃ b : BitVec 8, a.mem (a0.gprs X64.Reg.rdi + BitVec.ofNat 64 i) = some b

def OutReached (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (tenv : TrapEnv) (a0 : X64.State) : Ir.End → Prop
  | .ret v m => ∃ a', ReachStop (leafStop c tenv (retAddr L a0)) a0 a' ∧ OutExit M f L c a0 v m a'
  | .trap k site m => Sim.ReachTrap L c tenv a0 a0 k site m
  | .wrong _ => True

section Out

variable {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv}
  {f : Ir.FnId} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}

theorem out_core (hCheck : checkOut cfg M c hint tenv f = .ok ()) (hL : L.frame = frameOfHint hint)
    (hE : OutEntry M f L c args m0 a0) : ∃ (hd : Ir.Head) (t : Ir.Ty) (C : Cfg) (O : Out) (M3 : Ir.Module),
      M.head? f = some hd ∧ hd.ret = some t ∧ O.ty = t ∧ O.back = true ∧ C.out = some O ∧
      C.kit.ok M.tab.types = true ∧ M3.head? f = some (Leaf.Agg.outHead C.kit O hd ((M3.block? f 0).getD ⟨[], #[], .ret none⟩)) ∧
      M3.tab = M.tab ∧
      (∀ x, IrEndsInit W M (initLeafIrState M f args m0) x → (∀ w, x ≠ .wrong w) →
        ∃ x1 x2, EndGrown m0 (roomMem m0 (a0.gprs X64.Reg.rdi) (M.tab.types.lay t).size) x x1 ∧
          EndRel M.tab.types C (a0.gprs X64.Reg.rdi) x1 x2 ∧ ReachesAt X64.Reg.rax M3 f L c tenv a0 a0 x2) ∧
      (IrForeverInit W M (initLeafIrState M f args m0) → ForeverStop (leafStop c tenv (retAddr L a0)) a0) := by
  obtain ⟨hd, M1, ov, hh, hflat, hhid, htame, hM, hst, hholes⟩ := accepted_out hCheck
  obtain ⟨C, M2, M3, hint', hsp, hM3, hfr, hhd, hck⟩ := stored_ok hst
  obtain ⟨C0, t, O, lead, trail, h1, bs, bs', b2, b', hmk, rfl, H⟩ := out_of hsp
  have hC := close_goal W M M1 f hM
  have hC3 := close_goal W M2 M3 f hM3
  obtain ⟨hd', b3, hS⟩ := head_shape hhd
  have hh1 : h1 = hd := by
    have := H.head
    rw [hC.head, hh] at this
    exact (Option.some.inj this).symm
  subst hh1
  unfold mkOut at hmk
  simp only [Option.map_eq_some_iff] at hmk
  obtain ⟨O', hO', hmk⟩ := hmk
  cases hmk
  have hback : O.back = true := by
    unfold Leaf.Agg.outOf at hO'
    split at hO'
    · cases hO'
    · simp only [Option.map_eq_some_iff] at hO'
      obtain ⟨_, _, rfl⟩ := hO'
      rfl
  have hkit := H.split.kit
  rw [hC.tab] at hkit
  have hS2 := hE.space _ _ hh H.ty
  have hE1 := hE.entry
  obtain ⟨hd2, b0, h1a, h2, h3, h4⟩ := hE1.head
  cases hh.symm.trans h1a
  obtain ⟨b1, hb1, hpar, _⟩ := hC.first b0 h2
  have hbs := hb1
  rw [H.split.old] at hbs
  obtain ⟨ss, hs1, hs2⟩ := Leaf.Agg.all_at H.shapes 0 b1 hbs
  rw [Leaf.Agg.all_map (f := shapeOf M1.tab.types 6) (g := Prod.snd), hpar, h3, hC.tab] at hs2
  have habi : (abiOf M f).args = Leaf.Agg.argLocs M.tab.types (argRegs.drop 1) h1.params := by
    unfold abiOf
    rw [hh]
    dsimp only
    rw [ite_eq_left hhid]
    rfl
  rw [habi] at h4
  unfold Leaf.Agg.flatArgs at hflat
  rw [List.all_eq_true] at hflat
  obtain ⟨ws, hw1, hw2, hw3⟩ := Leaf.Agg.args_words (C := { C0 with out := some O }) (g := a0.gprs) (rs := argRegs.drop 1)
    hkit h4 hs2 hflat
  have hlen : args.length = b1.params.length := by
    rw [← h4.1, ← h3, hpar, List.length_map]
  obtain ⟨s, b4, _, g1, g3, _⟩ := H.split.at hb1
  cases g1.symm.trans hs1
  have hb4 : b4 = b' := by
    obtain ⟨s2, b5, e1, e2, e3⟩ := Leaf.Agg.blocks_at H.split.blocks 0 b1 hbs
    cases e1.symm.trans hs1
    cases g3.symm.trans e3
    exact Option.some.inj (e2.symm.trans H.first)
  subst hb4
  obtain ⟨p1, p2, p3, _, is, E, ex, p4, p5, p6, p7⟩ := Leaf.Agg.block_parts g3
  have hwl : ws.length = b4.params.length := by rw [p6]; exact Leaf.Agg.params_len _ p1 hw1
  have hpt : b4.params.map Prod.snd = ss.flatMap (·.types { C0 with out := some O }) := by
    rw [p6]; exact Leaf.Agg.params_types _ p1
  obtain ⟨b5, k1, k2, _⟩ := hC3.first b2 H.start
  have hhead3 : M3.head? f = some (Leaf.Agg.outHead C0.kit O h1 b2) := by rw [hC3.head]; exact H.head'
  have hb35 : b3 = b5 := Option.some.inj (hS.block.symm.trans k1)
  have hd3 : hd'.params = C0.kit.ptr :: ss.flatMap (·.types { C0 with out := some O }) := by
    rw [← hS.params, hb35, k2, H.params, List.append_nil, List.map_append, hpt]
    rfl
  have htab : M3.tab = M.tab := by rw [hC3.tab, H.split.tab, hC.tab]
  obtain ⟨sg, u, q1, q2, _⟩ := Leaf.Agg.ptr_key (T := M.tab.types) (t := C0.kit.ptr) (by
    simp only [Leaf.Agg.Kit.ok, Bool.and_eq_true] at hkit; exact hkit.1.2)
  have hE3 : EntryRelX64 M3 f L c ([.addr (a0.gprs X64.Reg.rdi)] ++ ws ++ [])
      (roomMem m0 (a0.gprs X64.Reg.rdi) (M.tab.types.lay O.ty).size) a0 := by
    refine ⟨⟨hd', b3, Shape.entry (L := L) (by rw [hL]; exact hS) ?_ fun k t v x ht hv hx => ?_⟩, hE1.layout, mem_room hE1.layout hE1.mem hS2, hE1.pc, hE1.sp, hE1.retOut, hE1.fs⟩
    · rw [hd3, ← hpt]
      simp only [List.length_cons, List.length_map, List.append_nil, List.cons_append, List.nil_append, hwl]
    · rw [htab]
      rw [argWord_plain (by rw [hL]; exact hholes)] at hx
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hx
      rw [hd3] at ht
      simp only [List.append_nil, List.cons_append, List.nil_append] at hv
      cases k with
      | zero =>
        cases ht; cases hv; cases hr
        unfold ValRep
        rw [q1]
        exact ⟨q2, rfl⟩
      | succ k => exact hw3 k t v r ht hv hr
  have hroom := room_room hS2.away hE1.mem.ok
  obtain ⟨n, hsim⟩ := Leaf.Agg.out_init H (A := a0.gprs X64.Reg.rdi) (lv := [.addr (a0.gprs X64.Reg.rdi)]) (tv := [])
    (m := roomMem m0 (a0.gprs X64.Reg.rdi) (M.tab.types.lay O.ty).size) hb1 hs1 hlen hw1 hroom.fits
    (by rw [hC.tab]; exact hroom) rfl rfl
    ⟨0, C0.kit.ptr, by rw [H.params]; rfl, rfl⟩
  refine ⟨h1, O.ty, { C0 with out := some O }, O, M3, hh, H.ty, rfl, hback, rfl, hkit, ?_, htab, fun x hx hw => ?_, fun hx => ?_⟩
  · rw [hhead3]
    unfold Leaf.Agg.outHead
    rw [k1, Option.getD_some, k2]
  · obtain ⟨x1, e1, e2⟩ := grow_run (Leaf.Agg.tame_fn htame) h2 room_over hE1.mem.ok hx hw
    have hw1 : ∀ w, x1 ≠ .wrong w := by
      intro w he
      subst he
      cases x with
      | ret v m => obtain ⟨_, h, _⟩ := e2; cases h
      | trap k st m => obtain ⟨_, h, _⟩ := e2; cases h
      | wrong w => exact hw w rfl
    obtain ⟨x2, e3, e4⟩ := Leaf.Agg.sim_ends H.split hsim (hC.ends _ _ _ e1) hw1
    rw [hC.tab] at e4
    exact ⟨x1, x2, e2, e4, Sim.closedAt_sound goals hck (hL.trans hfr.symm) hE3 (hC3.ends _ _ _ e3)⟩
  · exact Sim.closedAt_forever goals hck (hL.trans hfr.symm) hE3
      (hC3.forever _ _ (Leaf.Agg.sim_forever H.split hsim (hC.forever _ _ (grow_run_forever (Leaf.Agg.tame_fn htame) h2 room_over hE1.mem.ok hx))))

theorem checkOut_sound {x : Ir.End} (hCheck : checkOut cfg M c hint tenv f = .ok ()) (hL : L.frame = frameOfHint hint)
    (hE : OutEntry M f L c args m0 a0) (hIr : IrEndsInit W M (initLeafIrState M f args m0) x) :
    OutReached M f L c tenv a0 x := by
  obtain ⟨hd, t, C, O, M3, hh, ht, rfl, hb, hC, hkit, hh3, htab, hends, _⟩ := out_core (W := W) hCheck hL hE
  have hS := hE.space _ _ hh ht
  have hm0 := hE.entry.mem
  cases x with
  | wrong w => trivial
  | trap k st n =>
    obtain ⟨x1, x2, ⟨m, rfl, S⟩, h2, h3⟩ := hends _ hIr nofun
    cases h2
    obtain ⟨a', t', r1, r2, r3⟩ := h3
    exact ⟨a', t', r1, r2, r3.place, mem_back hm0 S rfl (fun _ _ => rfl) r3.mem, r3.fs⟩
  | ret v n =>
    obtain ⟨x1, x2, ⟨m, rfl, S⟩, h2, h3⟩ := hends _ hIr nofun
    cases v with
    | none =>
      obtain ⟨_, _, h⟩ := h2
      rw [hC] at h
      cases h
    | some v =>
      unfold EndRel at h2
      dsimp only at h2
      rw [hC] at h2
      obtain ⟨m', rfl, l1, _, l2, l3⟩ := h2
      rw [hb] at h3
      obtain ⟨a', r1, r2⟩ := h3
      refine ⟨a', r1, r2.pc, r2.sp, r2.regs, mem_back hm0 S l1 (fun a ha => out_same hS.away l2 ha) r2.mem, r2.fs,
        ⟨hd, O.ty, v, hh, ht, rfl, ?_, fun j b hj => ?_⟩, fun h t hh1 ht1 i hi => ?_⟩
      · obtain ⟨h, q1, q2⟩ := r2.value
        rw [hh3] at q1
        cases q1
        unfold Leaf.Agg.outHead at q2
        rw [hb] at q2
        dsimp only [ite_true] at q2
        obtain ⟨sg, u, q3, _⟩ := Leaf.Agg.ptr_key (T := M.tab.types) (t := C.kit.ptr) (by
          simp only [Leaf.Agg.Kit.ok, Bool.and_eq_true] at hkit; exact hkit.1.2)
        rw [htab] at q2
        unfold ValRep at q2
        simp only [q3, ite_true] at q2
        exact q2.2
      · have hj1 : j < (M.tab.types.lay O.ty).size := by
          have := (List.getElem?_eq_some_iff.mp hj).1
          rwa [Ir.store_length] at this
        have h5 := l3 j b hj
        have h6 := (r2.mem.agree ⟨a0.gprs X64.Reg.rdi, (M.tab.types.lay O.ty).size, .slot⟩ (by
          rw [l1, S.live']; exact List.mem_cons_self) j hj1).2 b h5
        exact h6
      · cases hh.symm.trans hh1
        cases ht.symm.trans ht1
        exact (r2.mem.agree ⟨a0.gprs X64.Reg.rdi, (M.tab.types.lay O.ty).size, .slot⟩ (by
          rw [l1, S.live']; exact List.mem_cons_self) i hi).1

theorem checkOut_forever (hCheck : checkOut cfg M c hint tenv f = .ok ()) (hL : L.frame = frameOfHint hint)
    (hE : OutEntry M f L c args m0 a0) (hIr : IrForeverInit W M (initLeafIrState M f args m0)) :
    ForeverStop (leafStop c tenv (retAddr L a0)) a0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := out_core (W := W) hCheck hL hE
  exact h hIr

end Out

end X64Leaf.Agg

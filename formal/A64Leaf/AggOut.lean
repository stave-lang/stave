import A64Leaf.AggSound
import Leaf.AggRoom

set_option autoImplicit false

namespace A64Leaf.Agg

open Leaf (Loc Abi Held ArgsHeld ImageAt)
open Leaf.Agg (Cfg Out Params splitOut flatOf hidden tameFn shapeOf MadeOut out_of piecesAll pieces EndRel EndGrown regRead Side
  Away roomMem room_ok room_over room_room out_same has_iff point_in apart_of grow_run grow_run_forever)

structure MemHolds (L : Layout) (c : Code) (m : Ir.Mem) (a : A64.State) : Prop where
  ok : m.Ok
  disjoint : DisjointMem L m
  code : CodeLoaded c a
  text : CodeMatchesText c m
  frame : FrameMapped L a
  agree : MemAgree m a

structure Space (L : Layout) (c : Code) (m0 : Ir.Mem) (a : A64.State) (A : BitVec 64) (n : Nat) : Prop where
  fits : A.toNat + n ≤ 2 ^ 64
  pos : 0 < n
  free : ∀ i : Nat, i < n → (∃ b : BitVec 8, a.mem (A + BitVec.ofNat 64 i) = some b) ∧
    L.frameSpan.solid.contains (A + BitVec.ofNat 64 i) 1 = false ∧ L.guardSpan.solid.contains (A + BitVec.ofNat 64 i) 1 = false ∧
    c.inBounds (A + BitVec.ofNat 64 i) 1 = false ∧ ∀ r ∈ m0.live, r.has (A + BitVec.ofNat 64 i) 1 = false

theorem Space.away {L : Layout} {c : Code} {m0 : Ir.Mem} {a : A64.State} {A : BitVec 64} {n : Nat} (H : Space L c m0 a A n) :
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

theorem mem_room {L : Layout} {c : Code} {m0 : Ir.Mem} {a : A64.State} {A : BitVec 64} {n : Nat} (hL : L.Ok c)
    (H : MemHolds L c m0 a) (S : Space L c m0 a A n) : MemHolds L c (roomMem m0 A n) a := by
  refine ⟨room_ok S.away H.ok, ⟨H.disjoint.thread, fun r hr => ?_⟩, H.code, fun r hr hk i hi => ?_, H.frame, fun r hr i hi => ?_⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · refine ⟨span_apart S.fits S.pos fun i hi => (S.free i hi).2.1, span_apart S.fits S.pos fun i hi => (S.free i hi).2.2.1,
        fun _ => span_apart S.fits S.pos fun i hi => ?_⟩
      have h1 := (S.free i hi).2.2.2.1
      obtain ⟨l1, _, l3, _⟩ := hL
      rw [l1] at l3 ⊢
      have l3 : c.base.toNat + c.bytes.size ≤ 2 ^ 64 := of_decide_eq_true l3
      have h2 : ¬ (c.base.toNat ≤ (A + BitVec.ofNat 64 i).toNat ∧ (A + BitVec.ofNat 64 i).toNat + 1 ≤ c.base.toNat + c.bytes.size) := by
        unfold Code.inBounds at h1
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at h1
        omega
      unfold Span.contains Code.size
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h3 : c.base.toNat ≤ (A + BitVec.ofNat 64 i).toNat
      · exact .inl (.inr fun h4 => h2 ⟨h3, h4⟩)
      · exact .inl (.inl h3)
    · exact H.disjoint.apart r (List.mem_filter.mp hr).1
  · rcases List.mem_cons.mp hr with rfl | hr
    · cases hk
    · exact H.text r (List.mem_filter.mp hr).1 hk i hi
  · rcases List.mem_cons.mp hr with rfl | hr
    · refine ⟨(S.free i hi).1, fun b hb => ?_⟩
      obtain ⟨r, h1, h2⟩ := H.ok.tidy _ b hb
      rw [(S.free i hi).2.2.2.2 r h1] at h2
      cases h2
    · exact H.agree r (List.mem_filter.mp hr).1 i hi

theorem mem_back {L : Layout} {c : Code} {n0 m0 n m m' : Ir.Mem} {a0 a : A64.State} (H0 : MemHolds L c n0 a0)
    (S : Side n0 m0 n m) (hl : m'.live = m.live)
    (ho : ∀ a, (∃ r ∈ n0.live, r.has a 1 = true) → m'.byte a = m.byte a) (H : MemHolds L c m' a) : MemHolds L c n a := by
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
  refine ⟨S.ok, ⟨S.thread.trans H0.disjoint.thread, fun r hr => H0.disjoint.apart r (S.live ▸ hr)⟩, H.code, fun r hr hk i hi => ?_, H.frame, fun r hr i hi => ?_⟩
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

theorem stored_ok {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    {ov : Bool} (h : checkStored cfg M c hint tenv f ov = .ok ()) :
    ∃ C M1 M2 hint', splitOut M f (mkOut M.tab.types ov) = some (C, M1) ∧ closeFn M1 f = .ok M2 ∧
      hint'.frameMode = hint.frameMode ∧ checkClosedAt 0#5 cfg M2 c hint' tenv f = .ok () := by
  unfold checkStored at h
  split at h
  · cases h
  · rename_i C M1 h1
    split at h
    · cases h
    · rename_i M2 h2
      obtain ⟨x, hx, hk⟩ := tryHints_ok h
      have hf := hints_frame hx
      exact ⟨C, M1, M2, { x with wide := true }, h1, h2, hf, hk⟩

theorem accepted_out {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (h : checkOut cfg M c hint tenv f = .ok ()) :
    ∃ hd M1 ov, M.head? f = some hd ∧ Leaf.Agg.flatArgs M.tab.types hd = true ∧ hidden M.tab.types 1 hd = true ∧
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

def OutEntry (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (args : List Ir.Val) (m0 : Ir.Mem) (a0 : A64.State) :
    Prop :=
  AggEntry M f L c args m0 a0 ∧ ∀ h t, M.head? f = some h → h.ret = some t →
    Space L c m0 a0 (readReg a0 8#5) (M.tab.types.lay t).size

def OutExit (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (a0 : A64.State) (v : Option Ir.Val) (m : Ir.Mem)
    (a : A64.State) : Prop :=
  a.pc = readReg a0 A64.Reg.lr ∧ a.sp = a0.sp ∧ (∀ r ∈ calleeSavedRegs, readReg a r = readReg a0 r) ∧ MemHolds L c m a ∧
    ∃ (h : Ir.Head) (t : Ir.Ty) (w : Ir.Val), M.head? f = some h ∧ h.ret = some t ∧ v = some w ∧
      (∀ i, i < (M.tab.types.lay t).size → ∃ b : BitVec 8, a.mem (readReg a0 8#5 + BitVec.ofNat 64 i) = some b) ∧
      ImageAt a.mem (M.tab.types.store t w) (readReg a0 8#5)

def OutReached (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (tenv : TrapEnv) (a0 : A64.State) : Ir.End → Prop
  | .ret v m => ∃ (k : Nat) (a' : A64.State),
      A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 (.ret a') ∧ OutExit M f L c a0 v m a'
  | .trap kind site m => ∃ (k : Nat) (t : A64Term),
      A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 t ∧ TrapRel tenv L c a0 kind site m t
  | .wrong _ => True

theorem AggEntry.holds {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {args : List Ir.Val} {m0 : Ir.Mem}
    {a0 : A64.State} (h : AggEntry M f L c args m0 a0) : MemHolds L c m0 a0 := by
  obtain ⟨_, _, _, _, _, _, h5, _, h7, h8, h9, h10, h11, _⟩ := h
  exact ⟨h5, h7, h8, h9, h10, h11⟩

theorem trap_back {tenv : TrapEnv} {L : Layout} {c : Code} {a0 : A64.State} {k : Ir.TrapKind} {site : Option Nat}
    {n0 m0 n m : Ir.Mem} {t : A64Term} (H0 : MemHolds L c n0 a0) (S : Side n0 m0 n m) (h : TrapRel tenv L c a0 k site m t) :
    TrapRel tenv L c a0 k site n t := by
  have key : ∀ {a : A64.State}, CodeLoaded c a → CodeMatchesText c m → FrameMapped L a → MemAgree m a → m.Ok →
      DisjointMem L m → MemHolds L c n a := fun h1 h2 h3 h4 h5 h6 =>
    mem_back H0 S rfl (fun _ _ => rfl) ⟨h5, h6, h1, h2, h3, h4⟩
  obtain ⟨h1, h2, h⟩ := h
  cases t with
  | ret _ => exact h.elim
  | brk _ a =>
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h
    have K := key g3 g4 g5 g6 h1 h2
    exact ⟨K.ok, K.disjoint, g1, g2, g3, K.text, g5, K.agree⟩
  | udf _ a =>
    obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h
    have K := key g3 g4 g5 g6 h1 h2
    exact ⟨K.ok, K.disjoint, g1, g2, g3, K.text, g5, K.agree⟩
  | callTrap _ _ _ a =>
    obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩ := h
    have K := key g9 g10 g11 g12 h1 h2
    exact ⟨K.ok, K.disjoint, g1, g2, g3, g4, g5, g6, g7, g8, g9, K.text, g11, K.agree⟩

section Out

variable {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv}
  {f : Ir.FnId} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}

theorem out_core (hCheck : checkOut cfg M c hint tenv f = .ok ()) (hfm : L.frameMode = hint.frameMode)
    (hE : OutEntry M f L c args m0 a0) : ∃ (hd : Ir.Head) (t : Ir.Ty) (C : Cfg) (O : Out) (M3 : Ir.Module),
      M.head? f = some hd ∧ hd.ret = some t ∧ O.ty = t ∧ O.back = false ∧ C.out = some O ∧
      (∀ x, IrEndsInit W M (initLeafIrState M f args m0) x → (∀ w, x ≠ .wrong w) →
        ∃ x1 x2, EndGrown m0 (roomMem m0 (readReg a0 8#5) (M.tab.types.lay t).size) x x1 ∧
          EndRel M.tab.types C (readReg a0 8#5) x1 x2 ∧ EndReachedAt 0#5 M3 f L c tenv a0 a0 x2) ∧
      (IrForeverInit W M (initLeafIrState M f args m0) → RunsForever c tenv a0 a0) := by
  obtain ⟨hd, M1, ov, hh, hflat, hhid, htame, hM, hst, hholes⟩ := accepted_out hCheck
  obtain ⟨C, M2, M3, hint', hsp, hM3, hfr, hck⟩ := stored_ok hst
  obtain ⟨C0, t, O, lead, trail, h1, bs, bs', b2, b', hmk, rfl, H⟩ := out_of hsp
  have hC := close_same hM
  have hC3 := close_same hM3
  have G := close_goal W M M1 f hM
  have G3 := close_goal W M2 M3 f hM3
  obtain ⟨hd', arr, b3, hS⟩ := closedAt_shape hck
  have hh1 : h1 = hd := by
    have := H.head
    rw [hC.head, hh] at this
    exact (Option.some.inj this).symm
  subst hh1
  unfold mkOut at hmk
  split at hmk
  · rename_i hcount
    simp only [Option.map_eq_some_iff] at hmk
    obtain ⟨O', hO', hmk⟩ := hmk
    cases hmk
    have hback : O.back = false := by
      unfold Leaf.Agg.outOf at hO'
      split at hO'
      · cases hO'
      · simp only [Option.map_eq_some_iff] at hO'
        obtain ⟨_, _, rfl⟩ := hO'
        rfl
    have hkit := H.split.kit
    rw [hC.tab] at hkit
    have hS2 := hE.2 _ _ hh H.ty
    have hE1 := hE.1
    have hold := hE1.holds
    obtain ⟨hd2, b0, h1a, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hE1
    cases hh.symm.trans h1a
    obtain ⟨b1, hb1, _⟩ := hC.insts 0 b0 h2
    obtain ⟨b, hb, hpar, _⟩ := hC.first b1 hb1
    cases h2.symm.trans hb
    have hbs := hb1
    rw [H.split.old] at hbs
    obtain ⟨ss, hs1, hs2⟩ := Leaf.Agg.all_at H.shapes 0 b1 hbs
    rw [Leaf.Agg.all_map (f := shapeOf M1.tab.types 6) (g := Prod.snd), hpar, h3, hC.tab] at hs2
    have habi : (abiOf M f).args = Leaf.Agg.argLocs M.tab.types argRegs h1.params := by
      unfold abiOf
      rw [hh]
      dsimp only
      rw [ite_eq_left hhid]
      rfl
    rw [habi] at h14
    unfold Leaf.Agg.flatArgs at hflat
    rw [List.all_eq_true] at hflat
    obtain ⟨ws, hw1, hw2, hw3⟩ := Leaf.Agg.args_words (C := { C0 with out := some O }) (g := readReg a0) (rs := argRegs)
      hkit h14 hs2 hflat
    have hlen : args.length = b1.params.length := by
      rw [← h14.1, ← h3, hpar, List.length_map]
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
    have hwords : wordsIn C0 = ws.length := by
      rw [hwl, ← List.length_map (f := Prod.snd), hpt]
      unfold wordsIn
      rw [show C0.shapes[0]? = some ss from hs1, Option.getD_some]
      refine congrArg (fun g : Leaf.Agg.Shape → List Ir.Ty => (ss.flatMap g).length) (funext fun s => ?_)
      exact Leaf.Agg.types_kit (C := C0) (D := { C0 with out := some O }) rfl s
    obtain ⟨b5, k1, _⟩ := hC3.insts 0 b2 H.start
    obtain ⟨b6, k3, k2, _⟩ := hC3.first b5 k1
    cases H.start.symm.trans k3
    have hb3 : M3.block? f 0 = some b3 := by
      unfold Ir.Module.block?
      rw [hS.body]
      exact hS.first
    have hhead3 : M3.head? f = some (Leaf.Agg.outHead C0.kit O h1 b2) := by rw [hC3.head]; exact H.head'
    have hb35 : b3 = b5 := Option.some.inj (hb3.symm.trans k1)
    have hd3 : hd'.params = ss.flatMap (·.types { C0 with out := some O }) ++
        ((List.range (8 - wordsIn C0)).map (fun _ => C0.kit.len) ++ [C0.kit.ptr]) := by
      rw [← hS.params, hb35, k2, H.params, List.nil_append, List.map_append, hpt]
      unfold fillers
      simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
      rfl
    have htab : M3.tab = M.tab := by rw [hC3.tab, H.split.tab, hC.tab]
    have hkit' := hkit
    simp only [Leaf.Agg.Kit.ok, Bool.and_eq_true] at hkit'
    obtain ⟨sg, u, q1, q2, _⟩ := Leaf.Agg.ptr_key (T := M.tab.types) (t := C0.kit.ptr) hkit'.1.2
    obtain ⟨q3, _⟩ := Leaf.Agg.len_key (T := M.tab.types) (t := C0.kit.len) hkit'.1.1.2
    let fs := (List.range (8 - wordsIn C0)).map fun i => Ir.Val.int (readReg a0 (BitVec.ofNat 5 (ws.length + i))).toNat
    have hfs : fs.length = 8 - wordsIn C0 := by simp [fs]
    have hE3 : EntryRel M3 f L c ([] ++ ws ++ (fs ++ [.addr (readReg a0 8#5)]))
        (roomMem m0 (readReg a0 8#5) (M.tab.types.lay O.ty).size) a0 := by
      have hr := mem_room h6 hold hS2
      refine ⟨hd', b3, hS.head, hb3, hS.variadic, hS.altstack, hS.hasBody, hS.params, hS.slots, ?_, (by rw [hfm, ← hfr]; exact hS.few), hS.scalar, hS.ret,
        h4, hr.ok, h6, hr.disjoint, hr.code, hr.text, h10.of_tab htab, hr.agree, h12, h13, fun k t v ht hv => ?_⟩
      · rw [hd3, ← hpt]
        simp only [List.length_append, List.length_map, List.length_range, List.nil_append, List.length_cons, List.length_nil,
          hfs, hwl]
      · rw [htab, argWord_plain (by rw [hfm]; exact hint_plain hholes)]
        rw [hd3] at ht
        rw [List.nil_append] at hv
        have hpl : (ss.flatMap (·.types { C0 with out := some O })).length = ws.length := by rw [← hpt, List.length_map, hwl]
        by_cases c1 : k < ws.length
        · rw [List.getElem?_append_left (by omega)] at ht
          rw [List.getElem?_append_left c1] at hv
          exact hw3 k t v _ ht hv (arg_reg k (by omega))
        · rw [List.getElem?_append_right (by omega), hpl] at ht
          rw [List.getElem?_append_right (by omega)] at hv
          by_cases c2 : k - ws.length < 8 - wordsIn C0
          · rw [List.getElem?_append_left (by simpa using c2)] at ht
            rw [List.getElem?_append_left (by omega)] at hv
            simp only [fs, List.getElem?_map, List.getElem?_range c2, Option.map_some, Option.some.injEq] at ht hv
            subst ht
            subst hv
            rw [show ws.length + (k - ws.length) = k by omega]
            unfold ValRep
            rw [q3]
            have := (readReg a0 (BitVec.ofNat 5 k)).isLt
            refine ⟨?_, by rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
            simp only [Ir.IT.fits, Ir.IT.lo, Ir.IT.hi, Ir.IntW.bits, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq]
            omega
          · rw [List.getElem?_append_right (by simp; omega)] at ht
            rw [List.getElem?_append_right (by omega)] at hv
            simp only [List.length_map, List.length_range] at ht
            rw [hfs] at hv
            have hk8 : k = 8 := by
              have := (List.getElem?_eq_some_iff.mp hv).1
              simp only [List.length_cons, List.length_nil] at this
              omega
            subst hk8
            rw [show 8 - ws.length - (8 - wordsIn C0) = 0 by omega] at ht hv
            cases ht; cases hv
            unfold ValRep
            rw [q1]
            exact ⟨q2, rfl⟩
    have hroom := room_room hS2.away hold.ok
    obtain ⟨n, hsim⟩ := Leaf.Agg.out_init H (A := readReg a0 8#5) (lv := []) (tv := fs ++ [.addr (readReg a0 8#5)])
      (m := roomMem m0 (readReg a0 8#5) (M.tab.types.lay O.ty).size) hb1 hs1 hlen hw1 hroom.fits
      (by rw [hC.tab]; exact hroom) rfl
      (by unfold fillers; simp only [List.length_append, List.length_map, List.length_range, List.length_cons, List.length_nil, hfs])
      ⟨8, C0.kit.ptr, by
        rw [H.params, List.nil_append, List.getElem?_append_right (by omega), List.getElem?_append_right (by
          unfold fillers; simp only [List.length_map, List.length_range]; omega)]
        unfold fillers
        simp only [List.length_map, List.length_range]
        rw [show 8 - b4.params.length - (8 - wordsIn C0) = 0 by omega]
        rfl, by
        rw [List.nil_append, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hfs,
          show 8 - ws.length - (8 - wordsIn C0) = 0 by omega]
        rfl⟩
    refine ⟨h1, O.ty, { C0 with out := some O }, O, M3, hh, H.ty, rfl, hback, rfl, fun x hx hw => ?_, fun hx => ?_⟩
    · obtain ⟨x1, e1, e2⟩ := grow_run (Leaf.Agg.tame_fn htame) h2 room_over hold.ok hx hw
      have hw1 : ∀ w, x1 ≠ .wrong w := by
        intro w he
        subst he
        cases x with
        | ret v m => obtain ⟨_, h, _⟩ := e2; cases h
        | trap k st m => obtain ⟨_, h, _⟩ := e2; cases h
        | wrong w => exact hw w rfl
      obtain ⟨x2, e3, e4⟩ := Leaf.Agg.sim_ends H.split hsim (G.ends _ _ _ e1) hw1
      rw [hC.tab] at e4
      refine ⟨x1, x2, e2, e4, ?_⟩
      have := checkClosedAt_sound hck (hfm.trans hfr.symm) hE3 (G3.ends _ _ _ e3)
      cases x2 with
      | ret v m => exact this
      | trap k st m => exact this
      | wrong w =>
        cases x1 with
        | ret v m =>
          cases v with
          | none => cases e4.1
          | some v =>
            unfold EndRel at e4
            obtain ⟨_, h, _⟩ := e4
            cases h
        | trap k st m => cases e4
        | wrong w => exact e4.elim
    · exact closedAt_forever hck (hfm.trans hfr.symm) hE3
        (G3.forever _ _ (Leaf.Agg.sim_forever H.split hsim (G.forever _ _ (grow_run_forever (Leaf.Agg.tame_fn htame) h2 room_over hold.ok hx))))
  · cases hmk

theorem checkOut_sound {x : Ir.End} (hCheck : checkOut cfg M c hint tenv f = .ok ()) (hfm : L.frameMode = hint.frameMode)
    (hE : OutEntry M f L c args m0 a0) (hIr : IrEndsInit W M (initLeafIrState M f args m0) x) :
    OutReached M f L c tenv a0 x := by
  obtain ⟨hd, t, C, O, M3, hh, ht, rfl, hb, hC, hends, _⟩ := out_core (W := W) hCheck hfm hE
  have hS := hE.2 _ _ hh ht
  have hm0 := hE.1.holds
  cases x with
  | wrong w => trivial
  | trap k st n =>
    obtain ⟨x1, x2, ⟨m, rfl, S⟩, h2, h3⟩ := hends _ hIr nofun
    cases h2
    obtain ⟨j, t', r1, r2⟩ := h3
    exact ⟨j, t', r1, trap_back hm0 S r2⟩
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
      obtain ⟨j, a', r1, _, _, r2, r3, r4, r5, r6, r7, r8, r9, r10, _⟩ := h3
      refine ⟨j, a', r1, r2, r3, r4, mem_back hm0 S l1 (fun a ha => out_same hS.away l2 ha) ⟨r5, r6, r7, r8, r9, r10⟩,
        hd, O.ty, v, hh, ht, rfl, fun i hi => (r10 ⟨readReg a0 8#5, (M.tab.types.lay O.ty).size, .slot⟩ (by
          rw [l1, S.live']; exact List.mem_cons_self) i hi).1, fun j b hj => ?_⟩
      have hj1 : j < (M.tab.types.lay O.ty).size := by
        have := (List.getElem?_eq_some_iff.mp hj).1
        rwa [Ir.store_length] at this
      exact (r10 ⟨readReg a0 8#5, (M.tab.types.lay O.ty).size, .slot⟩ (by
        rw [l1, S.live']; exact List.mem_cons_self) j hj1).2 b (l3 j b hj)

theorem checkOut_forever (hCheck : checkOut cfg M c hint tenv f = .ok ()) (hfm : L.frameMode = hint.frameMode)
    (hE : OutEntry M f L c args m0 a0) (hIr : IrForeverInit W M (initLeafIrState M f args m0)) :
    RunsForever c tenv a0 a0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h⟩ := out_core (W := W) hCheck hfm hE
  exact h hIr

end Out

end A64Leaf.Agg

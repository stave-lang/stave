import Leaf.CallCheckA64
import Leaf.CallFirstA64
import Leaf.CallKeptA64
import Leaf.CallSetA
import Leaf.CallSetAMove

set_option autoImplicit false

namespace Leaf.CallA

open Ir (World Module Mem Val FnId Vid Ty Inst Block Frame Head)
open A64Leaf (Code CheckConfig FnHint LeafBody LoadsSized ValRep CutSpec CutBinding CutPlace CutRel FrameMode Known EntryAt ExitAt TrapRel
  Layout readReg readSlot readPlace slotOf calleeSavedNoLr calleeSavedRegs CalleeSavedOk initLeafIrState init_frame checkBlock cuts_blocks
  resolveCuts_ok_spec resolveCuts_head trapKindCode hasNonNopSetup)
open A64Leaf.Agg (argRegs leafAbi MemHolds)
open A64Leaf.Descend (follow Asm.push)
open Leaf.Split (Piece Same Split sited)
open Leaf.X (Inside)
open Leaf.A (contract Enter Leave Lack fill Cut Falls Kept KeptSlots Takes Places Foot Seg lay cut_facts reg_gprs path_of reach_of halt_state
  Stops Fault)

theorem slot_same {s t : A64.State} {x : BitVec 64} {k : Nat} (h : ∀ j : Nat, j < k → s.mem (x + BitVec.ofNat 64 j) = t.mem (x + BitVec.ofNat 64 j)) :
    readSlot s x k = readSlot t x k := by
  unfold readSlot
  split
  · have h0 := h 0 (by decide)
    rw [BitVec.add_zero] at h0
    unfold A64.State.readU8
    rw [h0]
  · rw [Leaf.A.u16_same h]
  · rw [Leaf.A.u32_same h]
  · exact Leaf.A.u64_same h
  · rfl

theorem slotOf_mem {sv : List (Fin 31 × Nat)} {i off : Nat} (h : slotOf sv i = some off) : ∃ p ∈ sv, p.2 = off := by
  unfold slotOf at h
  cases hf : sv.find? (fun p => p.1.val == i) with
  | none => rw [hf] at h; cases h
  | some p => rw [hf] at h; cases h; exact ⟨p, List.mem_of_find?_eq_some hf, rfl⟩

theorem call_of {I : Inst} {g : FnId} (h : Leaf.Split.calls I = some g) : I.op = .call g := by
  unfold Leaf.Split.calls at h
  split at h
  · cases h; assumption
  · cases h

structure Hop (tbl : Known) (blocks : Array Block) (src : Array Piece) (N N' : CutSpec) : Prop where
  pc : N'.pc = N.pc
  sp : N'.spDelta = N.spDelta
  saved : N'.saved = N.saved
  later : N.blk ≠ 0
  free : sited src N.blk = false
  facts : A64Leaf.factsAt tbl N.blk = []
  held : A64Leaf.heldAt tbl N.blk = []
  step : ∃ C D t, blocks[N'.blk]? = some C ∧ C.insts = #[] ∧ C.term = .br t ∧ t.blk = N.blk ∧ blocks[N.blk]? = some D
  binds : ∀ C D t, blocks[N'.blk]? = some C → C.term = .br t → blocks[N.blk]? = some D → ∀ q ∈ N.bindings, ∃ (q' : CutBinding) (j : Nat) (v : Vid), q' ∈ N'.bindings ∧
    D.params[j]? = some (q.vid, q.ty) ∧ t.args[j]? = some (Ir.Opnd.val v) ∧ q' = { q with vid := v }

theorem mapM_mem {α β : Type} {g : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM g = some r → ∀ x ∈ l, ∃ y ∈ r, g x = some y
  | [], _, _, _, hx => by cases hx
  | z :: l, r, h, x, hx => by
    rw [List.mapM_cons] at h
    cases h1 : g z with
    | none => rw [h1] at h; cases h
    | some y =>
      cases h2 : l.mapM g with
      | none => rw [h1, h2] at h; cases h
      | some ys =>
        rw [h1, h2] at h
        cases h
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨y, List.mem_cons_self, h1⟩
        · obtain ⟨u, h3, h4⟩ := mapM_mem h2 x hx
          exact ⟨u, List.mem_cons_of_mem _ h3, h4⟩

theorem hop_ok {locals : Nat} {tbl : Known} {cuts : List CutSpec} {blocks cs : Array Block} {src : Array Piece} {hd : Head} {I : Inst}
    {K N : CutSpec} {b i : Nat} (h : hopOk locals tbl cuts blocks cs src hd I K b i N = true) :
    ∃ N', nextOk locals tbl cuts cs src hd I K b i N' = true ∧ Hop tbl blocks src N N' := by
  unfold hopOk at h
  split at h
  case h_2 => cases h
  rename_i C hC
  split at h
  case h_2 => cases h
  rename_i t ht
  split at h
  case h_2 => cases h
  rename_i D qs hD hqs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2, h3, h4, h5, h6⟩, h7⟩ := h
  refine ⟨_, h7, rfl, rfl, rfl, h3, h4, h5, h6, ⟨C, D, t, hC, h1, ht, h2, by rw [← h2]; exact hD⟩, ?_⟩
  intro C' D' t' k1 k2 k3 q hq
  have k1 : blocks[K.blk + 1]? = some C' := k1
  rw [hC] at k1; cases k1
  rw [ht] at k2; cases k2
  rw [← h2, hD] at k3; cases k3
  rw [hD] at hqs
  obtain ⟨q', h8, h9⟩ := mapM_mem hqs q hq
  unfold sentBind at h9
  obtain ⟨⟨p, o⟩, h10, h11⟩ := List.exists_of_findSome?_eq_some h9
  obtain ⟨j, hj⟩ := List.getElem?_of_mem h10
  obtain ⟨h12, h13⟩ := List.getElem?_zip_eq_some.mp hj
  dsimp only at h11
  split at h11
  case h_2 => cases h11
  rename_i v
  split at h11
  · rename_i h14
    cases h11
    exact ⟨_, j, v, h8, h12.trans (congrArg some h14), h13, rfl⟩
  · cases h11

def Pushes (P : Prog A64.Reg) (g : FnId) : Prop := (follow P.code (P.body g).base [Asm.push]).isSome = true

theorem word_eq {s : A64.State} {x : BitVec 64} : readSlot s x 8 = X64.load64 s.mem x := rfl

theorem callAbi_leaf {h : Head} (hf : h.params.length ≤ argRegs.length) : callAbi h = leafAbi h := by
  unfold callAbi leafAbi areaOf
  rw [Nat.sub_eq_zero_of_le hf]
  congr 1
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map, List.getElem?_map]
  by_cases hj : j < h.params.length
  · rw [List.getElem?_range hj, List.getElem?_take_of_lt hj]
    have h1 : argRegs[j]? = some argRegs[j] := List.getElem?_eq_getElem (by omega)
    rw [h1]
    show some [argLoc j] = _
    unfold argLoc
    rw [h1]
    rfl
  · rw [List.getElem?_eq_none (by rw [List.length_range]; omega), List.getElem?_eq_none (by rw [List.length_take]; omega)]
    rfl

theorem bl_push {P : Prog A64.Reg} {g : FnId} {a : A64.State} (hP : P.Ok) (hc : X64Leaf.CodeLoaded P.code a.mem)
    (hcode : ∃ w imm, P.code.decodeAt a.pc = some (w, .bl imm) ∧ a.pc + (imm.signExtend 64 <<< 2) = (P.body g).base)
    (h4 : a.pc.toNat % 4 = 0) (hi : P.code.inBounds a.pc 4 = true) (hal : a.sp.toNat % 16 = 0) (hp : Pushes P g)
    (hg : ∀ x, P.InGuard x → a.mem x = none) (h1 : P.lo ≤ a.sp.toNat + P.guard / 2) (h2 : a.sp.toNat < P.lo) :
    ∃ b, A64.step a = .next b ∧ Fault P b := by
  have hgg := hP.guard
  have hgl := hP.low
  obtain ⟨w, imm, hdec, htgt⟩ := hcode
  have hs := A64Leaf.code_step_eq_execInstr (a := a) hc h4 hi hdec
  obtain ⟨w1, w2⟩ := Leaf.A.write_same (a := a) (r := A64.Reg.lr) (v := a.pc + 4#64)
  let b : A64.State := (a.writeGpr A64.Reg.lr .x (a.pc + 4#64)).setPc (a.pc + (imm.signExtend 64 <<< 2))
  have b1 : b.sp = a.sp := w1
  have b2 : b.mem = a.mem := w2
  have b3 : b.pc = (P.body g).base := htgt
  refine ⟨b, hs, ?_⟩
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hp
  obtain ⟨h5, _⟩ := A64Leaf.Descend.follow_cons he
  have hc' : A64Leaf.CodeLoaded P.code b := by rw [← b2] at hc; exact hc
  obtain ⟨w', h6⟩ := h5.step hc' b3
  have h16 : (b.sp - 16#64).toNat = a.sp.toNat - 16 := by rw [b1]; exact Leaf.X.sub_toNat (k := 16) (by omega)
  have h7 : P.InGuard (b.sp - 16#64) := ⟨by omega, by omega⟩
  rw [A64Leaf.Descend.push_eq w' (by rw [b1]; exact hal), A64Leaf.Descend.checkMapped_none (by rw [b2]; exact hg _ h7)] at h6
  exact Fault.of h6 h7

section Sim

variable {cfg : CheckConfig} {W : World} {P : Prog A64.Reg} {M M1 M' : Module} {hint : FnHint} {who : FnId → Option Callee} {f : FnId}
  {info : Info} {n : Nat} {bs cs blocks : Array Block} {src : Array Piece} {fm : FrameMode} {cuts : List CutSpec} {cut0 : CutSpec}
  {after : BitVec 64} {setup : Bool} {tbl : Known} {first : Option CutSpec} {args : List Val} {m0 : Mem} {a0 : A64.State} {calls : FnId → List FnId}

abbrev full (P : Prog A64.Reg) (fm : FrameMode) (a0 a : A64.State) : A64.State := { a with mem := fill P a0.sp.toNat fm.totalSize a.mem }

abbrev Close (P : Prog A64.Reg) (fm : FrameMode) (a0 : A64.State) : A64.State → A64.State → Prop :=
  Cut P.InGuard (Lack P a0.sp.toNat fm.totalSize)

structure Scene (P : Prog A64.Reg) (M M1 M' : Module) (cfg : CheckConfig) (hint : FnHint) (who : FnId → Option Callee) (f : FnId)
    (info : Info) (n : Nat) (bs cs blocks : Array Block) (src : Array Piece) (fm : FrameMode) (cuts : List CutSpec) (cut0 : CutSpec)
    (after : BitVec 64) (setup : Bool) (tbl : Known) (first : Option CutSpec) (args : List Val) (m0 : Mem) (a0 : A64.State) (calls : FnId → List FnId) : Prop where
  ok : P.Ok
  good : CallGood cfg M M1 M' (P.body f) hint P.tenv who f info n bs cs blocks src fm cuts cut0 after setup tbl first
  enter : Enter P M f args m0 a0
  inside : Inside (P.body f) P.code
  base : (P.body f).base.toNat % 4 = 0
  abi : ∀ h, M.head? f = some h → P.abi f = leafAbi h
  callee : ∀ g ∈ info.calls, (∀ h, M.head? g = some h → P.abi g = callAbi h) ∧
    ∀ d, who g = some d → (P.body g).base = d.base ∧ (P.body g).size = d.size ∧ (d.push = true → Pushes P g)
  loops : f ∈ info.calls → P.loops f = true
  size : P.size f = info.size
  own : P.own f = info.own
  within : ∀ g ∈ info.calls, g ∈ calls f
  deep : P.lo + fm.totalSize ≤ a0.sp.toNat + P.guard / 2
  top : 0 < fm.totalSize → P.lo + 16 ≤ a0.sp.toNat

structure Spot (W : World) (P : Prog A64.Reg) (M M' : Module) (f : FnId) (n : Nat) (bs cs : Array Block) (src : Array Piece)
    (fm : FrameMode) (setup : Bool) (tbl : Known) (m0 : Mem) (a0 : A64.State) (K : CutSpec) (φ φ1 : Frame) (m : Mem) (a a' : A64.State) :
    Prop where
  same : Same W.toFixed M.tab f n bs cs src φ φ1
  cut : CutRel M'.tab.types (lay M P f fm m0 a0) (P.body f) f K (full P fm a0 a0) ⟨[φ1], m⟩ a'
  near : Close P fm a0 a a'
  kept : Kept P M f m0 a0 m a
  since : Reach (contract P M) a0 a ∨ P.lo + fm.totalSize ≤ a0.sp.toNat
  first : K.blk = 0 → setup = false
  known : tbl.Holds K.blk φ1.env a'

inductive Rel (W : World) (P : Prog A64.Reg) (M M' : Module) (f : FnId) (n : Nat) (bs cs : Array Block) (src : Array Piece)
    (fm : FrameMode) (cuts : List CutSpec) (setup : Bool) (tbl : Known) (args : List Val) (m0 : Mem) (a0 : A64.State) :
    Ir.State → A64.State → Prop
  | wrong (s : Ir.State) (a : A64.State) : GoesWrong W M s → Rel W P M M' f n bs cs src fm cuts setup tbl args m0 a0 s a
  | start (φ φ1 : Frame) : initLeafIrState M' f args m0 = ⟨[φ1], m0⟩ → Same W.toFixed M.tab f n bs cs src φ φ1 →
      Rel W P M M' f n bs cs src fm cuts setup tbl args m0 a0 ⟨[φ], m0⟩ a0
  | spot (s : Ir.State) (K : CutSpec) (φ φ1 : Frame) (m : Mem) (a a' : A64.State) : Ir.Runs W M s [] ⟨[φ], m⟩ → K ∈ cuts →
      sited src K.blk = false → Spot W P M M' f n bs cs src fm setup tbl m0 a0 K φ φ1 m a a' →
      Rel W P M M' f n bs cs src fm cuts setup tbl args m0 a0 s a

variable (H : Scene P M M1 M' cfg hint who f info n bs cs blocks src fm cuts cut0 after setup tbl first args m0 a0 calls)

include H

theorem Scene.nums : P.hi < 2 ^ 64 ∧ P.guard ≤ P.lo ∧ 4096 ≤ P.guard ∧ a0.sp.toNat ≤ P.hi ∧ a0.sp.toNat % 16 = 0 ∧
    P.lo + fm.totalSize + 16 ≤ a0.sp.toNat + P.guard ∧ fm.totalSize ≤ a0.sp.toNat := by
  have h1 := H.enter.high
  have h2 := H.ok.guard
  have h3 := H.ok.low
  have h4 := H.deep
  unfold Prog.edge at h1
  exact ⟨H.ok.hi, h3, h2, by omega, H.enter.align, by omega, by omega⟩

theorem Scene.tab : M'.tab = M.tab := by
  obtain ⟨xs, bs', G, K⟩ := Leaf.Live.mapped_of_close (A64Leaf.close_live H.good.close)
  exact K.tab.trans H.good.split.tab

theorem Scene.headSame : M'.head? f = M.head? f := by
  obtain ⟨xs, bs', G, K⟩ := Leaf.Live.mapped_of_close (A64Leaf.close_live H.good.close)
  exact (head_same K f).trans H.good.headSame

theorem Scene.mode : fm = hint.frameMode := (resolveCuts_ok_spec H.good.found H.good.body).1

theorem Scene.start_close : Close P fm a0 a0 (full P fm a0 a0) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := H.nums
  exact ⟨_, rfl, Leaf.A.fill_part H.ok n6 H.enter.mem⟩

theorem Scene.filled : ∀ x, Lack P a0.sp.toNat fm.totalSize x → ∃ d : BitVec 8, (full P fm a0 a0).mem x = some d := by
  intro x hx
  exact ⟨0#8, ite_eq_left hx⟩

theorem Scene.holds {m : Mem} {a a' : A64.State} (K : Kept P M f m0 a0 m a) (h : Close P fm a0 a a')
    (hf : ∀ x, Lack P a0.sp.toNat fm.totalSize x → ∃ d : BitVec 8, a'.mem x = some d) :
    MemHolds (lay M P f fm m0 a0) (P.body f) m a' := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := H.nums
  obtain ⟨_, _, _, e4, _, e6⟩ := cut_facts h
  exact Leaf.A.holds_of H.ok H.enter.high n6 H.inside K.mem K.thread (fun t => by rw [← e4]; exact (K.sys t).trans (H.enter.block.sys t)) e6 hf

theorem Scene.layout : (lay M P f fm m0 a0).Ok (P.body f) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := H.nums
  obtain ⟨hd, b0, _, _, _, _, _, _, _, _, _, _, h⟩ := resolveCuts_head H.good.found H.good.body
  have hi1 := H.inside.low
  have hi2 := H.inside.high
  have hfit := H.ok.fits
  have hap := H.ok.apart
  exact Leaf.A.layout_ok H.base (by omega) n5 n7 (Leaf.A.frame_shape H.mode (probe_clean H.good.probed) h) (by omega)

theorem Scene.entry {big : Mem} (B : MemHolds (lay M P f fm m0 a0) (P.body f) big (full P fm a0 a0)) :
    EntryAt M' f (lay M P f fm m0 a0) (P.body f) args big (full P fm a0 a0) := by
  obtain ⟨hd, b0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11⟩ := resolveCuts_head H.good.found H.good.body
  have hT := H.tab
  have g1' : M.head? f = some hd := H.headSame.symm.trans g1
  obtain ⟨h, b, h1, h2, _, _, _, hargs⟩ := H.enter.head
  rw [g1'] at h1; cases h1
  have ha := H.abi hd g1'
  have hb : M'.block? f 0 = some b0 := by unfold Ir.Module.block?; rw [H.good.body]; exact g2
  refine ⟨hd, b0, g1, hb, g3, g4, g5, g6, g7, hargs.1, by show _ ≤ 9 + fm.holes.length; rw [H.mode]; exact g8, g9, g10, B.ok, H.layout, B.disjoint, B.code, B.text,
    ⟨B.frame, by rw [hT]; exact Leaf.A.lay_seat (a := full P fm a0 a0) H.enter.block⟩, B.agree, H.enter.pc, rfl, fun k t v ht hv => ?_⟩
  have hk : k < hd.params.length := (List.getElem?_eq_some_iff.mp ht).1
  have h3 := hargs.2.1
  rw [ha] at h3
  unfold leafAbi at h3
  simp only [List.length_map, List.length_take] at h3
  have h8 : argRegs.length = 8 := rfl
  have hk8 : k < argRegs.length := by omega
  have h4 : (P.abi f).args[k]? = some [.reg (argRegs[k]'hk8)] := by
    rw [ha]
    show ((argRegs.take hd.params.length).map fun r => [Loc.reg r])[k]? = _
    rw [List.getElem?_map, List.getElem?_take_of_lt hk, List.getElem?_eq_getElem hk8]
    rfl
  have h9 := g9 t (List.mem_of_getElem? ht)
  rw [hT] at h9 ⊢
  obtain ⟨w, h5, h6⟩ := (held_scalar h9).mp (hargs.2.2 k t v _ ht hv h4)
  cases h5
  rw [Leaf.A.reg_eq (a := a0) (List.getElem?_eq_getElem hk8)] at h6
  rw [A64Leaf.argWord_plain (show (lay M P f fm m0 a0).frameMode.holes = [] from probe_clean H.good.probed)]
  exact h6

theorem Scene.fall {s : Ir.State} {a1 a : A64.State} {R : Ir.State → A64.State → Prop} (h1 : Reach (contract P M) a0 a ∨ P.lo + fm.totalSize ≤ a0.sp.toNat)
    (h2 : Falls P.InGuard (Lack P a0.sp.toNat fm.totalSize) a) : Way (contract P M) W M calls f args m0 a0 R s a1 := by
  obtain ⟨⟨y, hy⟩, k, b, x, h3, h4, i, h5, h6⟩ := h2
  unfold Lack at hy
  rcases h1 with h1 | h1
  case inr => omega
  refine .turn (.tight b ?_ (h1.trans (reach_of h3)) ⟨x, i, h4, h5, h6⟩)
  show a0.sp.toNat - P.lo < P.own f
  rw [H.own, H.good.own]
  omega

theorem Scene.leave {m' : Mem} {b b' : A64.State} {v : Option Val} (K : Kept P M f m0 a0 m' b) (h : Close P fm a0 b b')
    (x : ExitAt tbl.ret M' f (lay M P f fm m0 a0) (P.body f) (full P fm a0 a0) v m' b') : Leave P M f m0 a0 v m' b := by
  obtain ⟨hd, x1, x2, x3, x4, _, _, _, _, _, _, x11⟩ := x
  have x1 : M.head? f = some hd := H.headSame.symm.trans x1
  have ha := H.abi hd x1
  obtain ⟨hd', b0, g1, _, _, _, _, _, _, _, _, g10, _⟩ := resolveCuts_head H.good.found H.good.body
  rw [H.headSame, x1] at g1; cases g1
  rw [H.good.ret, H.tab] at x11
  rw [H.tab] at g10
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := cut_facts h
  refine ⟨e3.trans x2, e2.trans x3, fun r hr => (reg_gprs e1 r).trans (x4 r (List.mem_append_left _ hr)), K.mem, K.live, K.slots, K.maps,
    ⟨hd, x1, ?_⟩, K.kept, K.sys, K.thread⟩
  cases hr : hd.ret with
  | none =>
    rw [hr] at x11
    cases v with
    | none => trivial
    | some v => exact x11
  | some t =>
    rw [hr] at x11
    cases v with
    | none => exact x11
    | some v =>
      have h5 : (P.abi f).ret = [0#5] := by rw [ha]; unfold leafAbi; rw [hr]; rfl
      have h6 : (P.abi f).out = none := by rw [ha]; rfl
      dsimp only
      rw [h6, h5]
      exact (held_scalar (g10 t hr)).mpr ⟨_, rfl, by rw [reg_gprs e1]; exact x11⟩

theorem Scene.halts {s : Ir.State} {a1 b : A64.State} {R : Ir.State → A64.State → Prop} {q : Ir.TrapKind} {st : Option Nat} {m' : Mem}
    (hends : Ir.Ends W M s [] (.trap q st m')) (hm : Reach (contract P M) a1 b) (K : Kept P M f m0 a0 m' b)
    (hs : A64.step b = .trap (.brk (BitVec.ofNat 16 (0x100 + trapKindCode q))) b ∨ A64.step b = .fault (.udf 0#16) b)
    (hsite : P.tenv.siteAt b.pc = some (q, st)) : Way (contract P M) W M calls f args m0 a0 R s a1 :=
  .turn (.trap q st m' b hends hm ⟨K.mem.code, K.mem.agree, .inl ⟨hs, hsite⟩⟩
    fun h10 h11 => H.ok.named b.pc (hsite.trans (by rw [h10, h11])))

theorem Scene.back {locals b i : Nat} {K N : CutSpec} {φ φ1 : Frame} {m m' : Mem} {a a' b1 b' : A64.State} {g : FnId} {v : Option Val}
    {I : Inst} {hd : Head} (S : Spot W P M M' f n bs cs src fm setup tbl m0 a0 K φ φ1 m a a') (hblk : φ.blk = b) (hpos : φ.pos = i)
    (hfm : fm = .leafFrame locals []) (hbot : K.spDelta = -((16 + locals : Nat) : Int)) (hsaved : ∀ p ∈ K.saved, 8 ≤ p.2 ∧ p.2 + areaOf hd ≤ locals)
    (h1 : b1.sp = a.sp) (h2 : b1.mem = a.mem) (h3 : readReg b1 A64.Reg.lr = a.pc + 4#64)
    (h4 : ∀ r, r ≠ A64.Reg.lr → readReg b1 r = readReg a r)
    (hstk : (P.abi g).stack = areaOf hd) (harea : areaOf hd ≤ locals) (hout : (P.abi g).out = none) (hhead : M.head? g = some hd)
    (hret : ∀ t, hd.ret = some t → (P.abi g).ret = [0#5]) (hsc : ∀ t, hd.ret = some t → A64Leaf.isScalarTy M.tab.types t = true)
    (hN : nextOk locals tbl cuts cs src hd I K b i N = true) (K1 : Kept P M f m0 a0 m b1)
    (L : Leave P M g m b1 v m' b') (K2 : Kept P M f m0 a0 m' b') (hsince : Reach (contract P M) a0 b' ∨ P.lo + fm.totalSize ≤ a0.sp.toNat) :
    ∃ φ2 b2, sited src N.blk = false ∧ Spot W P M M' f n bs cs src fm setup tbl m0 a0 N
      { φ.after none none with env := Ir.give (φ.after none none).env (Ir.dest I.res false) v } φ2 m' b' b2 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := H.nums
  have hT := H.tab
  have hsz : fm.totalSize = 16 + locals := by rw [hfm]; rfl
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17⟩ := S.cut
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := cut_facts S.near
  unfold nextOk at hN
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hN
  obtain ⟨⟨⟨k1, k2, k3, k4, k5, k6, k7⟩, k8⟩, k9⟩ := hN
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp k8
  have hoff : ∀ (x : BitVec 64) (j : Nat), x.toNat + j < 2 ^ 64 → (x + BitVec.ofNat 64 j).toNat = x.toNat + j := by
    intro x j hj
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hedf : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have hedg : P.edge g b1.sp.toNat = b1.sp.toNat + (P.abi g).stack := rfl
  have hab : a'.sp.toNat = a0.sp.toNat - fm.totalSize := by
    have h : ((a0.sp.toNat : Int)) + K.spDelta = (a'.sp.toNat : Int) := c7
    rw [hbot] at h
    omega
  have hasp : b1.sp.toNat = a0.sp.toNat - fm.totalSize := by rw [h1, e2]; exact hab
  have hsp : b'.sp = a'.sp := (L.sp.trans h1).trans e2
  obtain ⟨g', hg'⟩ : ∃ g' : X64.MemFn, g' = fun x => if Lack P a0.sp.toNat fm.totalSize x then a'.mem x else b'.mem x := ⟨_, rfl⟩
  have hgl : ∀ x, Lack P a0.sp.toNat fm.totalSize x → g' x = a'.mem x := fun x hx => by rw [hg']; exact ite_eq_left hx
  have hgr : ∀ x, ¬ Lack P a0.sp.toNat fm.totalSize x → g' x = b'.mem x := fun x hx => by rw [hg']; exact ite_eq_right hx
  have hframe : ∀ x : BitVec 64, a0.sp.toNat + areaOf hd ≤ x.toNat + fm.totalSize → x.toNat < a0.sp.toNat → g' x = a'.mem x := by
    intro x h5 h6
    by_cases h7 : Lack P a0.sp.toNat fm.totalSize x
    · exact hgl x h7
    · have h8 : P.lo ≤ x.toNat := by unfold Lack at h7; omega
      rw [hgr x h7, Leaf.A.frame_same H.ok H.enter.high K1.mem L hout h8 (by omega) (by omega), h2]
      exact e6 x h7
  have hword : ∀ x : BitVec 64, a0.sp.toNat + areaOf hd ≤ x.toNat + fm.totalSize → x.toNat + 8 ≤ a0.sp.toNat →
      ({ b' with mem := g' } : A64.State).readU64 x = a'.readU64 x := by
    intro x h5 h6
    refine Leaf.A.u64_same fun j hj => hframe _ ?_ ?_
    · rw [hoff x j (by omega)]; omega
    · rw [hoff x j (by omega)]; omega
  have hne : ∀ r ∈ calleeSavedNoLr, r ≠ A64.Reg.lr := by decide
  have hreg : ∀ r ∈ calleeSavedNoLr, readReg ({ b' with mem := g' } : A64.State) r = readReg a' r := fun r hr =>
    ((L.regs r hr).trans (h4 r (hne r hr))).trans (reg_gprs e1 r)
  have hcl : Close P fm a0 b' { b' with mem := g' } := Leaf.A.close_at H.ok n6 K2.mem fun x hx => (hgr x hx).symm
  have B := H.holds K2 hcl fun x hx => by
    show ∃ d, g' x = some d
    rw [hgl x hx]
    unfold Lack at hx
    exact Leaf.A.frame_byte n7 c14 ⟨hx.1, hx.2.2⟩
  have hbase : (lay M P f fm m0 a0).frameSpan.base.toNat = a0.sp.toNat - fm.totalSize := Leaf.X.sub_toNat n7
  have hmode : (lay M P f fm m0 a0).frameMode = .leafFrame locals [] := hfm
  have hfpa : (lay M P f fm m0 a0).savedFpAddr.toNat = a0.sp.toNat - 16 := by
    unfold Layout.savedFpAddr
    rw [hmode]
    show (_ + BitVec.ofNat 64 locals).toNat = _
    rw [hoff _ _ (by omega), hbase]
    omega
  have hlra : (lay M P f fm m0 a0).savedLrAddr.toNat = a0.sp.toNat - 8 := by
    unfold Layout.savedLrAddr
    show (_ + BitVec.ofNat 64 8).toNat = _
    rw [hoff _ _ (by omega), hfpa]
    omega
  have henv : ∀ q : Vid, I.res ≠ some q → (Ir.give φ1.env (Ir.dest I.res false) v)[q]? = φ1.env[q]? := by
    intro q hq
    cases hr : I.res with
    | none => rfl
    | some r =>
      show (φ1.env.insert r (v.getD (.int 0)))[q]? = _
      rw [Std.TreeMap.getElem?_insert]
      split
      · rename_i h
        exact absurd (by rw [hr, Std.LawfulEqCmp.eq_of_compare h]) hq
      · rfl
  refine ⟨⟨f, N.blk, 0, Ir.give φ1.env (Ir.dest I.res false) v, [], .none⟩, { b' with mem := g' }, by unfold sited; rw [k1]; rfl,
    ⟨⟨S.same.fn, rfl, S.same.slots, rfl, ?_, C, hC, ?_⟩, ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, H.layout, B.ok, B.disjoint, B.code, B.text,
      B.frame, B.agree, ?_, ?_⟩, hcl, K2, hsince, fun h => absurd h k2, ?_⟩⟩
  · show Leaf.Split.LowEq n (Ir.give φ.env _ v) (Ir.give φ1.env _ v)
    have := S.same.env
    cases I.res with
    | none => exact this
    | some r => exact this.insert _ _
  · show match src[N.blk]? with | some (.part b i) => _ | some (.site b i) => _ | none => False
    rw [k1]
    exact ⟨hblk, congrArg (· + 1) hpos, Nat.zero_le _⟩
  · show b'.pc = N.pc
    rw [L.pc, h3, k3, e3, c6]
  · show ((a0.sp.toNat : Int)) + N.spDelta = (b'.sp.toNat : Int)
    rw [k5, hsp]
    exact c7
  · show b'.sp.toNat % 16 = 0
    rw [hsp]
    exact c8
  · rw [k4]
    intro r hr
    have h := c16 r hr
    rw [hmode] at h ⊢
    dsimp only at h ⊢
    by_cases h5 : (r == A64.Reg.fp) = true
    · rw [ite_eq_left h5] at h ⊢
      exact ⟨(hword _ (by omega) (by omega)).trans h.1, (hreg _ (by decide)).trans h.2⟩
    · rw [ite_eq_right h5] at h ⊢
      by_cases h6 : (r == A64.Reg.lr) = true
      · rw [ite_eq_left h6] at h ⊢
        exact (hword _ (by omega) (by omega)).trans h
      · rw [ite_eq_right h6] at h ⊢
        have h7 : r ∈ calleeSavedNoLr := by
          rcases List.mem_append.mp hr with h7 | h7
          · exact h7
          · exact absurd (by rw [List.mem_singleton.mp h7]; rfl) h6
        cases hs : slotOf K.saved r.toNat with
        | none =>
          rw [hs] at h
          exact (hreg r h7).trans h
        | some off =>
          rw [hs] at h
          obtain ⟨p, hp, rfl⟩ := slotOf_mem hs
          obtain ⟨h8, h9⟩ := hsaved p hp
          have h10 : ((lay M P f fm m0 a0).savedFpAddr - BitVec.ofNat 64 p.2).toNat = a0.sp.toNat - 16 - p.2 := by
            rw [Leaf.X.sub_toNat (by omega), hfpa]
          exact (hword _ (by omega) (by omega)).trans h
  · intro q hq
    have h5 := k9 q hq
    unfold nextBind at h5
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h5
    rcases h5 with ⟨h5, h6, h7, h8⟩ | ⟨⟨h5, h6⟩, h7⟩
    · obtain ⟨hd', h9, h10⟩ := L.value
      rw [hhead] at h9; cases h9
      rw [h6] at h10
      cases v with
      | none => exact h10.elim
      | some v =>
        dsimp only at h10
        rw [hout] at h10
        dsimp only at h10
        rw [hret _ h6] at h10
        obtain ⟨w, h11, h12⟩ := (held_scalar (hsc _ h6)).mp h10
        cases h11
        refine ⟨by unfold A64Leaf.CutPlaceOk; rw [h7]; show (0#5 : BitVec 5).toNat < 31; decide, v, readReg b' 0#5, ?_, by rw [h7]; rfl, by rw [h8, hT]; exact h12⟩
        rw [h5]
        show (φ1.env.insert q.vid v)[q.vid]? = _
        exact Std.TreeMap.getElem?_insert_self
    · obtain ⟨p1, w, x, p2, p3, p4⟩ := c17 q h6
      have hboth : A64Leaf.CutPlaceOk M'.tab.types (lay M P f fm m0 a0) { b' with mem := g' } q ∧
          readPlace ({ b' with mem := g' } : A64.State) q.place = readPlace a' q.place := by
        unfold A64Leaf.CutPlaceOk at p1 ⊢
        cases hp : q.place with
        | const z => exact ⟨trivial, rfl⟩
        | addr off total => rw [hp] at h7; exact absurd h7 Bool.false_ne_true
        | reg r =>
          rw [hp] at p1 h7
          refine ⟨p1, ?_⟩
          show (if r.toNat < 31 then some (readReg ({ b' with mem := g' } : A64.State) r) else none) = if r.toNat < 31 then some (readReg a' r) else none
          rw [hreg r (of_decide_eq_true h7)]
        | slotSp off size =>
          rw [hp] at p1
          dsimp only at p1 ⊢
          rw [hsp]
          refine ⟨p1, ?_⟩
          show readSlot _ (a'.sp + BitVec.ofNat 64 off) size = readSlot a' (a'.sp + BitVec.ofNat 64 off) size
          have p5 := p1.2.1
          have h7 : decide (areaOf hd ≤ off ∧ off + size ≤ locals) = true := by rw [hp] at h7; exact h7
          obtain ⟨p7, p8⟩ := of_decide_eq_true h7
          have p9 := hoff a'.sp off (by omega)
          unfold A64Leaf.Span.contains Layout.localsSpan at p5
          rw [hmode] at p5
          simp only [Bool.and_eq_true, decide_eq_true_eq] at p5
          have p6 : (FrameMode.leafFrame locals []).locals = locals := rfl
          rw [p6, hbase] at p5
          refine slot_same fun j hj => hframe _ ?_ ?_
          · rw [hoff _ j (by omega)]; omega
          · rw [hoff _ j (by omega)]; omega
      exact ⟨hboth.1, w, x, (henv _ h5).trans p2, hboth.2.trans p3, p4⟩
  · show A64Leaf.FactsHold _ _ ∧ A64Leaf.RegsHold _ _
    rw [k6, k7]
    exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

theorem Scene.hop (hb1 : LeafBody M1 f) {N N' : CutSpec} {φ φ1 : Frame} {m : Mem} {a a' : A64.State} (h : Hop tbl blocks src N N')
    (S : Spot W P M M' f n bs cs src fm setup tbl m0 a0 N' φ φ1 m a a') :
    ∃ φ2 φ3, Ir.Runs W M ⟨[φ], m⟩ [] ⟨[φ2], m⟩ ∧ Spot W P M M' f n bs cs src fm setup tbl m0 a0 N φ2 φ3 m a a' := by
  obtain ⟨C, D, t, g1, g2, g3, g4, g5⟩ := h.step
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17⟩ := S.cut
  obtain ⟨e, he⟩ : ∃ e, φ1 = ⟨f, N'.blk, 0, e, [], .none⟩ := by
    obtain ⟨x1, x2, x3, x4, x5, x6⟩ := φ1
    dsimp only at c1 c2 c3 c4 c5
    subst c1 c2 c3 c4 c5
    exact ⟨x4, rfl⟩
  have hsame := S.same
  subst he
  have hblk : ∀ b, M'.block? f b = blocks[b]? := fun b => by unfold Ir.Module.block?; rw [H.good.body]; rfl
  have hstep : Ir.step W.toFixed M' ⟨false, [], fun _ => 0⟩ ⟨[⟨f, N'.blk, 0, e, [], .none⟩], m⟩ =
      .next ⟨[⟨f, N.blk, 0, Ir.bind D.params (t.args.map (Ir.opnd W.toFixed M'.tab e)) e, [], .none⟩], m⟩ := by
    unfold Ir.step
    dsimp only
    rw [hblk N'.blk, g1]
    dsimp only
    rw [g2]
    dsimp only [Array.getElem?_empty]
    rw [g3]
    unfold Ir.stepTerm Ir.jump
    dsimp only
    rw [g4, hblk N.blk, g5]
  obtain ⟨xs, cs', G', J⟩ := Leaf.Live.mapped_of_close (A64Leaf.close_live H.good.close)
  obtain ⟨t1, h3, h4⟩ := plus_back (W := W) J ⟨_, .silent hstep, .here _⟩
  obtain ⟨ψ, rfl, h5⟩ := frEq_of h4
  obtain ⟨φ2, φ3, m2, h6, h7, h8, _⟩ := Leaf.Split.plus_same H.good.split hb1 h3 hsame
  cases h6
  refine ⟨φ2, _, h8, ⟨Same.move h7 h5, ⟨rfl, rfl, rfl, rfl, rfl, c6.trans h.pc, by rw [← h.sp]; exact c7, c8, c9, c10, c11, c12, c13, c14, c15,
    by rw [← h.saved]; exact c16, fun q hq => ?_⟩, S.near, S.kept, S.since, fun h0 => absurd h0 h.later, ?_⟩⟩
  · obtain ⟨q', j, v, k1, k2, k3, rfl⟩ := h.binds C D t g1 g3 g5 q hq
    obtain ⟨p1, w, x, p2, p3, p4⟩ := c17 _ k1
    have p2 : e[v]? = some w := p2
    refine ⟨p1, w, x, ?_, p3, p4⟩
    refine bind_has _ _ _ j (q.vid, q.ty) _ (A64Leaf.checkLeafBodyOps_block_props H.good.ops N.blk D g5).1 k2 ?_
    rw [List.getElem?_map, k3]
    show some (e.val v) = _
    unfold Ir.Env.val
    rw [Std.TreeMap.getD_eq_getD_getElem?, p2]
    rfl
  · show A64Leaf.FactsHold _ _ ∧ A64Leaf.RegsHold _ _
    rw [h.facts, h.held]
    exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩

theorem Scene.site (hleaf : LeafBody M1 f) {K : CutSpec} {φ φ1 : Frame} {m : Mem} {a a' : A64.State} {s0 : Ir.State} {a1 : A64.State} (hK : K ∈ first.toList ++ cuts)
    (hs : sited src K.blk = true) (S : Spot W P M M' f n bs cs src fm setup tbl m0 a0 K φ φ1 m a a')
    (hr : Ir.Runs W M s0 [] ⟨[φ], m⟩) (hm : Reach (contract P M) a1 a) :
    Way (contract P M) W M calls f args m0 a0 (Rel W P M M' f n bs cs src fm cuts setup tbl args m0 a0) s0 a1 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := H.nums
  have hT := H.tab
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17⟩ := S.cut
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := cut_facts S.near
  have hk := H.good.each K hK
  unfold checkCut at hk
  rw [ite_eq_left hs] at hk
  obtain ⟨hhome, hk⟩ : A64Leaf.homeKept M K = true ∧ (siteCheck M f (P.body f) who fm tbl cuts bs blocks cs src K).map (fun _ => ()) = .ok () := by
    split at hk
    · rename_i h
      exact ⟨h, hk⟩
    · cases hk
  obtain ⟨g, hg⟩ : ∃ g, siteCheck M f (P.body f) who fm tbl cuts bs blocks cs src K = .ok g := by
    cases h : siteCheck M f (P.body f) who fm tbl cuts bs blocks cs src K with
    | error e => rw [h] at hk; cases hk
    | ok g => exact ⟨g, rfl⟩
  obtain ⟨locals, b, i, B, C, b0, I, hd, d, w, imm, hfm, Q⟩ := site_good hg
  have hsz : fm.totalSize = 16 + locals := by rw [hfm]; rfl
  have hcall : siteCallee bs src K = some g := by
    unfold siteCallee callAt
    rw [Q.piece]
    dsimp only
    rw [Q.block]
    exact (congrArg (fun x : Option Inst => x.bind Leaf.Split.calls) Q.inst).trans Q.call
  obtain ⟨hin, hsize⟩ := H.good.calls K hK g hcall
  obtain ⟨habi, hbase⟩ := H.callee g hin
  have habi := habi hd Q.head
  obtain ⟨hb1, hb2, hb3⟩ := hbase d Q.who
  obtain ⟨C', hC', hat⟩ := S.same.at_
  rw [c2, Q.here] at hC'; cases hC'
  rw [c2, Q.piece] at hat
  obtain ⟨hblk, hpos, _, B', I', hB', hI', hval⟩ := hat
  rw [Q.block] at hB'; cases hB'
  rw [Q.inst] at hI'; cases hI'
  have hab : a.sp.toNat = a0.sp.toNat - fm.totalSize := by
    have h : ((a0.sp.toNat : Int)) + K.spDelta = (a'.sp.toNat : Int) := c7
    rw [Q.bottom] at h
    rw [e2]
    omega
  have hpc : a.pc = K.pc := e3.trans c6
  have hcf : (P.body f).base.toNat + (P.body f).size ≤ 2 ^ 64 := by
    have := H.inside.high; have := H.ok.fits; omega
  have hop : I.op = .call g := call_of Q.call
  let as : List Val := I.args.map (Ir.opnd W.toFixed M.tab φ.env)
  have hlen : as.length = hd.params.length := by rw [List.length_map]; exact Q.count
  have hheld : ∀ (j : Nat) (t : Ty), hd.params[j]? = some t →
      ∃ v w, as[j]? = some v ∧ readPlace a' (argPlace j) = some w ∧ ValRep M.tab.types t v w := by
    intro j t ht
    have hj : j < hd.params.length := (List.getElem?_eq_some_iff.mp ht).1
    have h1 := Q.args j hj
    unfold argOk at h1
    rw [ht] at h1
    split at h1
    · rename_i p t' hp ht'
      cases ht'
      obtain ⟨_, v, x, h2, h3, h4⟩ := c17 _ (of_decide_eq_true h1)
      have hjl : j < I.args.length := by rw [Q.count]; exact hj
      have ho : I.args[j]? = some I.args[j] := List.getElem?_eq_getElem hjl
      have h5 := hval j p _ hp ho
      refine ⟨v, x, ?_, h3, by rw [← hT]; exact h4⟩
      show (I.args.map _)[j]? = _
      rw [List.getElem?_map, ho, Option.map_some, ← h5]
      unfold Ir.Env.val
      rw [Std.TreeMap.getD_eq_getD_getElem?]
      exact congrArg some (congrArg (fun x : Option Val => x.getD (.int 0)) h2)
    · cases h1
  have hφ : φ.fn = f := S.same.fn
  have hbk : M.block? φ.fn φ.blk = some B := by rw [hφ, hblk, H.good.split.old]; exact Q.block
  have hik : B.insts[φ.pos]? = some I := by rw [hpos]; exact Q.inst
  obtain ⟨G, hG, hGh⟩ : ∃ G, M.fn? g = some G ∧ G.head = hd := by
    have := Q.head
    unfold Ir.Module.head? at this
    cases h : M.fn? g with
    | none => rw [h] at this; cases this
    | some G => rw [h] at this; cases this; exact ⟨G, rfl, rfl⟩
  have hbody : G.body.isSome = true := by
    have := Q.first
    unfold Ir.Module.block? Ir.Module.body? at this
    rw [hG] at this
    cases h : G.body with
    | none => simp [h] at this
    | some _ => rfl
  have hok : ∀ (j : Nat) (t : Ty), hd.params[j]? = some t → ∃ v, as[j]? = some v ∧ M.tab.types.ok t v := by
    intro j t ht
    obtain ⟨v, _, h2, _, h3⟩ := hheld j t ht
    exact ⟨v, h2, rep_ok h3⟩
  have hfit : G.head.fits M.tab.types as (Ir.wants I false) = true := by
    rw [hGh]
    show (Ir.takes M.tab.types hd.params as && (I.ty.isNone || hd.ret == I.ty)) = true
    rw [Bool.and_eq_true]
    refine ⟨takes_of hok, ?_⟩
    have := Q.ty
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this ⊢
    exact this
  have hc : AtCall W.toFixed M ⟨[φ], m⟩ g as (Ir.dest I.res false) [φ.after none none] :=
    atCall_of hbk hik (by rw [hop]; exact fun h => nomatch h) (fun fill => by rw [hop]; rfl) hG hbody hfit
  have hstk : (P.abi g).stack = areaOf hd := by rw [habi]; rfl
  have hout : (P.abi g).out = none := by rw [habi]; rfl
  have hargs : (P.abi g).args = (List.range hd.params.length).map fun j => [argLoc j] := by rw [habi]; rfl
  have hedf : P.edge f a0.sp.toNat = a0.sp.toNat + (P.abi f).stack := rfl
  have hedg : P.edge g a.sp.toNat = a.sp.toNat + (P.abi g).stack := rfl
  have htop := H.top (by omega)
  have hdeep := H.deep
  have hback : P.loops g = false → (P.body g).inBounds (a.pc + 4#64) 1 = false := by
    intro hl
    have hne : g ≠ f := fun h => by subst h; rw [H.loops hin] at hl; cases hl
    have h1 := Q.away hne
    unfold outside at h1
    have h1 := of_decide_eq_true h1
    rw [hpc]
    unfold Code.inBounds
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    unfold Code.size at hb2
    rw [hb1, hb2]
    omega
  have hplaces : Places (P.abi g) := by
    refine ⟨fun q hq => ?_⟩
    rw [hargs] at hq
    obtain ⟨j, hr1, rfl⟩ := List.mem_map.mp hq
    intro h2
    have h2 := List.mem_singleton.mp h2
    unfold argLoc at h2
    split at h2
    · rename_i r hr2
      cases h2
      have h1 := List.mem_of_getElem? hr2
      revert h1; decide
    · cases h2
  have hcode : ∃ w imm, P.code.decodeAt a.pc = some (w, .bl imm) ∧ a.pc + (imm.signExtend 64 <<< 2) = (P.body g).base :=
    ⟨w, imm, by rw [hpc, ← Leaf.A.Inside.decode H.inside H.ok.fits Q.inside]; exact Q.code, by rw [hpc, hb1]; exact Q.target⟩
  have hal4 : a.pc.toNat % 4 = 0 := by rw [hpc]; exact Q.aligned
  have hin4 : P.code.inBounds a.pc 4 = true := by rw [hpc]; exact Leaf.A.Inside.bounds H.inside H.ok.fits Q.inside
  have hroom := Q.room
  by_cases hlow : areaOf hd = 0 ∨ P.lo ≤ a.sp.toNat
  case neg =>
    have hpush : Pushes P g := by
      refine hb3 (Q.few.resolve_left fun h => hlow (.inl ?_))
      unfold areaOf
      omega
    obtain ⟨b1, h1, h2⟩ := bl_push H.ok S.kept.mem.code hcode hal4 hin4 (by rw [e2]; exact c8) hpush S.kept.mem.guard (by omega) (by omega)
    refine .turn (.full _ g as _ (φ.after none none) b1 hr hc hφ ?_ (Moves.of_goes hm h1).goes h2)
    show a0.sp.toNat - P.lo < P.size f + P.own g
    rw [H.size, hsize]
    omega
  have htakes : Takes M (P.abi g) g as a := by
    refine ⟨⟨hd, b0, Q.head, Q.first, Q.hasBody, Q.variadic, Q.params, hlen.symm, ?_, fun k t v p h1 h2 h3 => ?_⟩,
      ⟨hd, Q.head, hlen.symm, fun j t v h1 h2 => ?_⟩⟩
    · rw [hargs, List.length_map, List.length_range]
    · obtain ⟨v', x, h5, h4, h6⟩ := hheld k t h1
      rw [h2] at h5; cases h5
      have hk1 : k < hd.params.length := (List.getElem?_eq_some_iff.mp h1).1
      rw [hargs, List.getElem?_map, List.getElem?_range hk1] at h3
      cases h3
      refine (held_scalar (Q.scalar t (List.mem_of_getElem? h1))).mpr ⟨x, ?_, h6⟩
      unfold argPlace at h4
      unfold argLoc
      cases hreg : argRegs[k]? with
      | some r =>
        rw [hreg] at h4
        have hr31 : r.toNat < 31 := (by decide : ∀ r ∈ argRegs, r.toNat < 31) r (List.mem_of_getElem? hreg)
        have h4 : (if r.toNat < 31 then some (readReg a' r) else none) = some x := h4
        rw [ite_eq_left hr31] at h4
        show some (readReg a r) = some x
        rw [reg_gprs e1]
        exact h4
      | none =>
        rw [hreg] at h4
        have h8 : argRegs.length ≤ k := List.getElem?_eq_none_iff.mp hreg
        have h9 : areaOf hd = 8 * (hd.params.length - argRegs.length) := rfl
        have h10 := hlow.resolve_left (by omega)
        have h12 : (a0.sp.toNat : Int) + K.spDelta = (a'.sp.toNat : Int) := c7
        rw [Q.bottom] at h12
        have h13 := a0.sp.isLt
        rw [e2] at h10
        have h4 : readSlot a' (a'.sp + BitVec.ofNat 64 (8 * (k - argRegs.length))) 8 = some x := h4
        show X64.load64 a.mem (a.sp + BitVec.ofNat 64 (8 * (k - argRegs.length))) = some x
        rw [← h4, ← word_eq, e2]
        refine slot_same fun j hj => e6 _ ?_
        unfold Lack
        have h11 : (a'.sp + BitVec.ofNat 64 (8 * (k - argRegs.length)) + BitVec.ofNat 64 j).toNat = a'.sp.toNat + 8 * (k - argRegs.length) + j := by
          rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          omega
        rw [h11]
        omega
    · obtain ⟨v', h3, h4⟩ := hok j t h1
      rw [h2] at h3; cases h3
      exact h4
  have hseat : A64Leaf.inX28 M.tab.target = true → readReg a 28#5 = readReg a0 28#5 := by
    intro t
    refine (reg_gprs e1 _).trans ?_
    have h1 := c16 28#5 (by decide)
    rw [show (lay M P f fm m0 a0).frameMode = .leafFrame locals [] from hfm] at h1
    have h2 : slotOf K.saved (28#5 : BitVec 5).toNat = none := A64Leaf.homeKept_slot hhome t
    dsimp only at h1
    rw [ite_eq_right (by decide), ite_eq_right (by decide), h2] at h1
    exact h1
  obtain ⟨b1, x1, x2, x3, x4, x5, x6, x7⟩ := Leaf.A.enter_callee (g := g) (as := as) H.ok H.enter.high (KeptSlots.nil S.kept)
    hcode hal4 hin4
    (by rw [e2]; exact c8) (by omega) (by omega) hback (fun _ h => nomatch h) hplaces hout htakes H.enter.block hseat
  have K1 : Kept P M f m0 a0 m b1 := ⟨by rw [x4]; exact S.kept.mem, S.kept.live, S.kept.slots, by rw [x4]; exact S.kept.maps,
    by rw [x4]; exact S.kept.kept, (Leaf.A.SysSame.of x6).trans S.kept.sys, S.kept.thread⟩
  refine .call _ g as _ (φ.after none none) b1 hr hc hφ (H.within g hin) (Moves.of_goes hm x1) ⟨x2, ?_, ?_, ?_⟩
  · show b1.sp.toNat - P.lo < a0.sp.toNat - P.lo
    rw [x3]
    omega
  · show a0.sp.toNat - P.lo ≤ b1.sp.toNat - P.lo + P.size f
    rw [x3, H.size, hsize]
    omega
  · intro c s1 tr v m' b' _ _ hgo L
    have L : Leave P M g m b1 v m' b' := L
    have hsince : Reach (contract P M) a0 b' ∨ P.lo + fm.totalSize ≤ a0.sp.toNat := by
      rcases hgo with h | h
      · exact S.since.imp_left fun h1 => h1.trans (.more x1 h)
      · have h : 0 < b1.sp.toNat - P.lo := h
        rw [x3] at h
        exact .inr (by omega)
    have K2 : Kept P M f m0 a0 m' b' := ((KeptSlots.nil K1).call H.enter.high L hout (by rw [x3]; omega)).bare
    rcases Q.next with ⟨N, hN, h1⟩ | ⟨N, hN, h1⟩ | ⟨h1, h2⟩
    · obtain ⟨φ2, b2, h3, h4⟩ := H.back S hblk hpos hfm Q.bottom Q.saved x3 x4 x5 x7 hstk Q.room hout Q.head
        (fun t ht => by rw [habi]; unfold callAbi; rw [ht]; rfl) Q.scalarRet h1 K1 L K2 hsince
      exact .spot _ N _ φ2 m' b' b2 (.here _) hN h3 h4
    · obtain ⟨N', h2, h5⟩ := hop_ok h1
      obtain ⟨φ2, b2, h3, h4⟩ := H.back S hblk hpos hfm Q.bottom Q.saved x3 x4 x5 x7 hstk Q.room hout Q.head
        (fun t ht => by rw [habi]; unfold callAbi; rw [ht]; rfl) Q.scalarRet h2 K1 L K2 hsince
      obtain ⟨φ3, φ4, h6, h7⟩ := H.hop hleaf h5 h4
      exact .spot _ N _ φ4 m' b' b2 h6 hN h5.free h7
    · refine .wrong _ _ ⟨.unreachable, _, ⟨false, [], fun _ => 0⟩, .here _, ?_⟩
      unfold Ir.step
      dsimp only
      rw [show M.block? (φ.after none none).fn (φ.after none none).blk = some B from hbk]
      dsimp only
      rw [show B.insts[(φ.after none none).pos]? = none from Array.getElem?_eq_none (by
        show B.insts.size ≤ φ.pos + 1
        omega)]
      dsimp only
      rw [h2]
      rfl

theorem Scene.step (hb1 : LeafBody M1 f) {φ φ1 : Frame} {m : Mem} {a a' : A64.State}
    (hS : Same W.toFixed M.tab f n bs cs src φ φ1) (hn : Close P fm a0 a a') (hK : Kept P M f m0 a0 m a)
    (hsince : Reach (contract P M) a0 a ∨ P.lo + fm.totalSize ≤ a0.sp.toNat) {ks : List CutSpec} (hks : ∀ K ∈ ks, K ∈ first.toList ++ cuts ∧ (sited src K.blk = false → K ∈ cuts))
    (G : Seg W M' f (lay M P f fm m0 a0) (P.body f) P.tenv ks setup tbl (full P fm a0 a0) ⟨[φ1], m⟩ a') :
    Way (contract P M) W M calls f args m0 a0 (Rel W P M M' f n bs cs src fm cuts setup tbl args m0 a0) ⟨[φ], m⟩ a := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := H.nums
  obtain ⟨xs, cs', G', J⟩ := Leaf.Live.mapped_of_close (A64Leaf.close_live H.good.close)
  have hends : ∀ {e : Ir.End}, Ir.Ends W M' ⟨[φ1], m⟩ [] e → Ir.Ends W M ⟨[φ], m⟩ [] e := fun h =>
    Leaf.Split.ends_same H.good.split hb1 (J.endsBack (.refl _) h) hS
  have hkeep : ∀ {m' : Mem} {b b' : A64.State}, Foot (lay M P f fm m0 a0) m a'.mem m' b'.mem → MemHolds (lay M P f fm m0 a0) (P.body f) m' b' →
      Close P fm a0 b b' → Kept P M f m0 a0 m' b := fun F B h =>
    hK.seg H.ok H.enter.high n6 hn F B h H.enter.block
  cases G with
  | wrong h =>
    obtain ⟨w, h⟩ := h
    exact .turn (.wrong w a (hends h) (.here _))
  | ret v m' b' k he hst hx hf =>
    rcases hn.path (path_of hst.1) with h1 | ⟨b, h1, h2⟩
    · exact H.fall hsince h1
    have B : MemHolds (lay M P f fm m0 a0) (P.body f) m' b' := by
      obtain ⟨_, _, _, _, _, x5, x6, x7, x8, x9, x10, _⟩ := hx
      exact ⟨x5, x6, x7, x8, x9, x10⟩
    exact .turn (.ret v m' b (hends he) (reach_of h1) (H.leave (hkeep hf B h2) h2 hx))
  | trap q st m' t k he hst hx hf =>
    have B := Leaf.A.trap_state_facts hx
    cases t with
    | ret a => exact hx.2.2.elim
    | brk imm b' =>
      obtain ⟨_, s, _, h1, _, h2⟩ := hst
      cases halt_state.1 _ h2
      obtain ⟨y1, y2, _⟩ := hx.2.2
      subst y1
      rcases hn.path (path_of h1) with h5 | ⟨b, h5, h6⟩
      · exact H.fall hsince h5
      rcases h6.brk h2 with h7 | ⟨b', h7, _⟩
      · exact H.fall hsince (h7.after h5)
      cases halt_state.1 _ h7
      exact H.halts (hends he) (reach_of h5) (hkeep hf B h6) (.inl h7) (by rw [(cut_facts h6).2.2.1]; exact y2)
    | udf imm b' =>
      obtain ⟨_, s, _, h1, _, h2⟩ := hst
      cases halt_state.2 _ h2
      obtain ⟨y1, y2, _⟩ := hx.2.2
      subst y1
      rcases hn.path (path_of h1) with h5 | ⟨b, h5, h6⟩
      · exact H.fall hsince h5
      rcases h6.udf h2 with h7 | ⟨b', h7, _⟩
      · exact H.fall hsince (h7.after h5)
      cases halt_state.2 _ h7
      exact H.halts (hends he) (reach_of h5) (hkeep hf B h6) (.inr h7) (by rw [(cut_facts h6).2.2.1]; exact y2)
    | callTrap hpc kBv sBv b' =>
      obtain ⟨_, _, s, _, _, h1, _, h2, _⟩ := hst
      obtain ⟨j, h3⟩ := (path_of h1).trans (path_of h2)
      obtain ⟨y1, y2, y3, y4, y5, _, _, ⟨i, z1, z2, z3⟩, _⟩ := hx.2.2
      rcases hn.path h3 with h5 | ⟨b, h5, h6⟩
      · exact H.fall hsince h5
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := cut_facts h6
      have K2 := hkeep hf B h6
      have hw0 : ∀ r, b.readGpr r .w = b'.readGpr r .w := fun r => by unfold A64.State.readGpr; rw [e1]
      refine .turn (.trap q st m' b (hends he) (reach_of h5) ⟨K2.mem.code, K2.mem.agree, .inr ⟨by rw [e3, y2]; exact y1, ?_, i, z1, z2, ?_⟩⟩ ?_)
      · rw [hw0, y4, y3, Leaf.A.word_code (Leaf.A.kind_small q)]
      · rw [hw0, y5, z3, Leaf.A.word_code z2]
      · intro _ h11
        rw [h11] at z1
        cases z1
  | go K' e m' b' k hin h0 hplus hk hst hcr hkn hf =>
    rcases hn.path (path_of hst) with h1 | ⟨b, h1, h2⟩
    · exact H.fall hsince h1
    obtain ⟨t1, h3, h4⟩ := plus_back J hplus
    obtain ⟨ψ, rfl, h5⟩ := frEq_of h4
    obtain ⟨φ2, φ3, m2, h6, h7, h8, h9⟩ := Leaf.Split.plus_same H.good.split hb1 h3 hS
    cases h6
    have K2 := hkeep hf (Leaf.A.cut_holds hcr) h2
    have hs2 : Reach (contract P M) a0 b ∨ P.lo + fm.totalSize ≤ a0.sp.toNat := hsince.imp_left fun h => h.trans (reach_of h1)
    have S2 : Spot W P M M' f n bs cs src fm setup tbl m0 a0 K' φ2 ⟨f, K'.blk, 0, e, [], .none⟩ m' b b' := ⟨Same.move h7 h5, hcr, h2, K2, hs2, h0, hkn⟩
    cases hs3 : sited src K'.blk with
    | true => exact H.site hb1 (hks K' hin).1 hs3 S2 h8 (reach_of h1)
    | false =>
      refine .turn (.go _ b (h9 ?_) ?_ (.spot _ K' φ2 _ m' b b' (.here _) ((hks K' hin).2 hs3) hs3 S2))
      · rw [← hs3]; exact congrArg (sited src) h5.blk.symm
      · cases h1 with
        | here => exact absurd hk (Nat.lt_irrefl 0)
        | more h1 h2 => exact .inl ⟨_, h1, reach_of h2⟩

theorem Scene.turn (hb : LeafBody M' f) (hz : LoadsSized M' f) (hb1 : LeafBody M1 f) {s : Ir.State} {a : A64.State}
    (R : Rel W P M M' f n bs cs src fm cuts setup tbl args m0 a0 s a) :
    Way (contract P M) W M calls f args m0 a0 (Rel W P M M' f n bs cs src fm cuts setup tbl args m0 a0) s a := by
  have hcheck : ∀ K ∈ cuts, (sited src K.blk = false ∧ (K.blk = 0 → first = none)) →
      checkBlock cfg M' f (P.body f) P.tenv fm cuts blocks after setup tbl K = .ok () := by
    rintro K hK ⟨hs, hz⟩
    have h := H.good.each K (List.mem_append_right _ hK)
    unfold checkCut at h
    rwa [ite_eq_right (by rw [hs]; decide), ite_eq_right ?_] at h
    intro h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    rw [hz h1.2] at h1
    exact absurd h1.1 (by decide)
  have hks : ∀ K ∈ cuts, K ∈ first.toList ++ cuts ∧ (sited src K.blk = false → K ∈ cuts) := fun K h =>
    ⟨List.mem_append_right _ h, fun _ => h⟩
  have hready : setup = false → first = none ∧ (fm != .frameless && hasNonNopSetup (P.body f) cut0.pc 16 after) = false := by
    intro h
    have h1 := H.good.ready
    rw [h] at h1
    obtain ⟨h2, h3⟩ := Bool.or_eq_false_iff.mp h1.symm
    refine ⟨?_, h3⟩
    cases hf : first with
    | none => rfl
    | some _ => rw [hf] at h2; cases h2
  have hpk : setup = false → sited src cut0.blk = false ∧ (cut0.blk = 0 → first = none) := fun h => ⟨H.good.start, fun _ => (hready h).1⟩
  have hB := H.holds (Kept.start H.enter) H.start_close H.filled
  cases R with
  | wrong _ _ h =>
    obtain ⟨w, h⟩ := h
    exact .turn (.wrong w a h (.here _))
  | start φ φ1 hi hS =>
    cases hfirst : first with
    | some K =>
      have hnd : ∀ (b : Nat) (B : Block), blocks[b]? = some B → (B.params.map Prod.fst).Nodup := fun b B h =>
        (A64Leaf.checkLeafBodyOps_block_props H.good.ops b B h).1
      have hfirst' : firstCall fm tbl cuts blocks src cut0 after = some K := H.good.early.symm.trans hfirst
      have hsite : sited src K.blk = true := (firstCall_site hfirst').2
      refine H.step hb1 hS H.start_close (Kept.start H.enter) (.inl (.here _)) (ks := [K]) ?_ (Leaf.A.seg_of H.layout rfl hb hz hS.fn1 hS.slots1 hB ?_)
      · intro K' h
        cases List.mem_singleton.mp h
        exact ⟨List.mem_append_left _ (by rw [hfirst]; exact List.mem_singleton_self _), fun h => by rw [hsite] at h; cases h⟩
      · intro big E B hE hinit
        obtain ⟨hd, b0, _, h1, _⟩ := resolveCuts_head H.good.found H.good.body
        have hb0 : M'.block? f 0 = some b0 := by unfold Ir.Module.block?; rw [H.good.body]; exact h1
        have he : initLeafIrState M' f args big = ⟨[φ1], big⟩ := by
          rw [init_frame hb0] at hi ⊢
          cases hi
          rfl
        refine (first_run (H.entry B) H.good.body hnd rfl H.good.prologue hfirst' ?_).2.2
        rw [he]
        exact hinit
    | none =>
    refine H.step hb1 hS H.start_close (Kept.start H.enter) (.inl (.here _)) hks (Leaf.A.seg_of H.layout rfl hb hz hS.fn1 hS.slots1 hB ?_)
    intro big E B hE hinit
    obtain ⟨hd, b0, _, h1, _⟩ := resolveCuts_head H.good.found H.good.body
    have hb0 : M'.block? f 0 = some b0 := by unfold Ir.Module.block?; rw [H.good.body]; exact h1
    have he : initLeafIrState M' f args big = ⟨[φ1], big⟩ := by
      rw [init_frame hb0] at hi ⊢
      cases hi
      rfl
    refine (cuts_blocks (W := W) (pick := fun K => sited src K.blk = false ∧ (K.blk = 0 → first = none)) H.good.found H.good.body H.good.ops
      H.good.entry H.good.prologue (fun h => (hready h).2) hcheck hpk H.mode (H.entry B)).1 ⟨H.good.start, fun _ => hfirst⟩ (fun h => ?_) E _ hE ?_
    · rw [H.good.ready, hfirst, h]
      rfl
    rw [he]
    exact hinit
  | spot s K φ φ1 m a a' hrun hK hs S =>
    refine Way.pre hrun ?_
    refine H.step hb1 S.same S.near S.kept S.since hks (Leaf.A.seg_of H.layout rfl hb hz S.same.fn1 S.same.slots1 (Leaf.A.cut_holds S.cut) ?_)
    intro big E B hE hinit
    have hcut := Leaf.A.cut_other S.cut B
    obtain ⟨e, he⟩ : ∃ e, φ1 = ⟨f, K.blk, 0, e, [], .none⟩ := by
      obtain ⟨c1, c2, c3, c4, c5, _⟩ := S.cut
      obtain ⟨x1, x2, x3, x4, x5, x6⟩ := φ1
      dsimp only at c1 c2 c3 c4 c5
      subst c1 c2 c3 c4 c5
      exact ⟨x4, rfl⟩
    have hk := S.known
    subst he
    exact (cuts_blocks (W := W) (pick := fun K => sited src K.blk = false ∧ (K.blk = 0 → first = none)) H.good.found H.good.body H.good.ops
      H.good.entry H.good.prologue (fun h => (hready h).2) hcheck hpk H.mode (H.entry hB)).2 E hE _ K e big a' hK
      ⟨hs, fun h => (hready (S.first h)).1⟩ S.first hcut hinit hk

theorem Scene.begin (W : World) : ∃ s0, Ir.start M ⟨false, [], fun _ => 0⟩ f args m0 = some s0 ∧
    Rel W P M M' f n bs cs src fm cuts setup tbl args m0 a0 s0 a0 := by
  obtain ⟨hd, b1, g1, g2, _, _, _, g6, g7, _, _, _, _⟩ := resolveCuts_head H.good.found H.good.body
  have g1 : M.head? f = some hd := H.headSame.symm.trans g1
  obtain ⟨h, b0, h1, h2, _, _, h5, h6⟩ := H.enter.head
  rw [g1] at h1; cases h1
  have hb1 : M'.block? f 0 = some b1 := by unfold Ir.Module.block?; rw [H.good.body]; exact g2
  have h0 : bs[0]? = some b0 := by rw [← H.good.split.old]; exact h2
  obtain ⟨p1, C, p2, p3⟩ := H.good.split.ok.base 0 b0 h0
  obtain ⟨xs, cs', G, J⟩ := Leaf.Live.mapped_of_close (A64Leaf.close_live H.good.close)
  have hp : b1.params = b0.params := by
    rcases J.entry f with ⟨h4, _⟩ | ⟨x, y, h4, h5, h6, _⟩
    · rw [H.good.split.new, p2] at h4; cases h4
    · rw [H.good.split.new, p2] at h4; cases h4
      rw [hb1] at h5
      cases h5
      rw [h6, p3]
  have hs0 : Ir.slotLays M.tab.types b0 = [] := H.good.flat b0 h0
  have hlen : ¬ args.length < b0.params.length := by
    have h3 := h6.1
    have h4 := congrArg List.length h5
    rw [List.length_map] at h4
    omega
  refine ⟨_, ?_, .start ⟨f, 0, 0, Ir.bind b0.params args ∅, [], .none⟩ ⟨f, 0, 0, Ir.bind b1.params args ∅, [], .none⟩ (init_frame hb1)
    ⟨rfl, rfl, rfl, rfl, fun _ _ => by rw [hp], C, p2, ?_⟩⟩
  · unfold Ir.start Ir.enter
    rw [h2]
    dsimp only
    rw [ite_eq_right hlen, hs0]
    rfl
  · show match (src[0]? : Option Piece) with | some (.part b i) => _ | some (.site b i) => _ | none => False
    rw [p1]
    exact ⟨rfl, rfl, Nat.zero_le _⟩

end Sim

theorem probe_room {P : Prog A64.Reg} {M : Module} {f : FnId} {fm : FrameMode} {args : List Val} {m0 : Mem} {a0 : A64.State} (hP : P.Ok)
    (E : Enter P M f args m0 a0) (hin : Inside (P.body f) P.code) (hg : 8256 ≤ P.guard) (h : probeOk (P.body f) fm = true) :
    (P.lo + fm.totalSize ≤ a0.sp.toNat + P.guard / 2 ∧ (0 < fm.totalSize → P.lo + 16 ≤ a0.sp.toNat)) ∨
      (a0.sp.toNat - P.lo < fm.totalSize ∧ Stops P M a0) := by
  have hlow := E.low
  cases fm with
  | frameless => exact .inl ⟨hlow, fun h => absurd h (Nat.lt_irrefl 0)⟩
  | leafFrame locals hls =>
    cases probe_clean h
    have hsz : (FrameMode.leafFrame locals []).totalSize = 16 + locals := rfl
    rw [hsz]
    by_cases hr : P.lo + (16 + locals) ≤ a0.sp.toNat + P.guard / 2 ∧ P.lo + 16 ≤ a0.sp.toNat
    · exact .inl ⟨hr.1, fun _ => hr.2⟩
    refine .inr ?_
    unfold probeOk at h
    rw [Bool.and_eq_true] at h
    replace h := h.2
    split at h
    · obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h
      refine ⟨by omega, ?_⟩
      rcases Leaf.A.Down.start hP E (Leaf.A.Inside.follow hin hP.fits he) with ⟨_, _, D, _⟩ | h1
      · have := D.room
        omega
      · exact h1
    · obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h
      refine ⟨by omega, ?_⟩
      rcases Leaf.A.Sinks.down (.line (Leaf.A.Inside.follow hin hP.fits he)) hP E with ⟨_, D⟩ | h1
      · have := D.room
        omega
      · exact h1

theorem calls_way {cfg : CheckConfig} (W : World) {P : Prog A64.Reg} {M : Module} {hint : FnHint} {who : FnId → Option Callee}
    {f : FnId} {info : Info} {calls : FnId → List FnId} (hP : P.Ok) (hck : checkCallsA64 cfg M (P.body f) hint P.tenv who f = .ok info)
    (hin : Inside (P.body f) P.code) (hbase : (P.body f).base.toNat % 4 = 0) (hg : 8256 ≤ P.guard)
    (habi : ∀ h, M.head? f = some h → P.abi f = callAbi h)
    (hcallee : ∀ g ∈ info.calls, (∀ h, M.head? g = some h → P.abi g = callAbi h) ∧
      ∀ d, who g = some d → (P.body g).base = d.base ∧ (P.body g).size = d.size ∧ (d.push = true → Pushes P g))
    (hloop : f ∈ info.calls → P.loops f = true) (hsize : P.size f = info.size) (hown : P.own f = info.own)
    (hcalls : ∀ g ∈ info.calls, g ∈ calls f) {args : List Val} {m0 : Mem} {a0 : A64.State} (E : Enter P M f args m0 a0) :
    ∃ R, FnWay (contract P M) W M calls f args m0 a0 R := by
  obtain ⟨hint', M1, M', n, bs, cs, blocks, src, fm, cuts, cut0, after, setup, tbl, first, _, G⟩ := calls_good hck
  have hb : LeafBody M' f := by
    intro bi b hb
    refine A64Leaf.checkLeafBodyOps_leaf G.ops bi b ?_
    unfold Ir.Module.block? at hb
    rw [G.body] at hb
    exact hb
  have hz : LoadsSized M' f := A64Leaf.loadsSized_sound G.body (A64Leaf.checkLeafBodyOps_sized G.ops)
  have hb1 : LeafBody M1 f := by
    obtain ⟨xs, cs', J, J'⟩ := Leaf.Live.mapped_of_close (A64Leaf.close_live G.close)
    intro bi b h
    have hi := J'.insts f bi
    rw [h] at hi
    cases h' : M'.block? f bi with
    | none => rw [h'] at hi; cases hi
    | some b' =>
      rw [h'] at hi
      exact Option.some.inj hi ▸ hb bi b' h'
  have hscene : P.lo + fm.totalSize ≤ a0.sp.toNat + P.guard / 2 → (0 < fm.totalSize → P.lo + 16 ≤ a0.sp.toNat) →
      Scene P M M1 M' cfg hint' who f info n bs cs blocks src fm cuts cut0 after setup tbl first args m0 a0 calls := fun h1 h2 =>
    ⟨hP, G, E, hin, hbase, fun h hh => (habi h hh).trans (callAbi_leaf (G.fewer h hh)), hcallee, hloop, hsize, hown, hcalls, h1, h2⟩
  rcases probe_room hP E hin hg G.probed with ⟨h1, h2⟩ | ⟨h1, b, h2, h3⟩
  · have H := hscene h1 h2
    obtain ⟨s0, h3, h4⟩ := H.begin W
    exact ⟨_, ⟨_, s0, h3, h4⟩, fun s a R => H.turn hb hz hb1 R⟩
  · obtain ⟨hd, b0, g1, g2, _, _, g3, g4⟩ := E.head
    have h0 : bs[0]? = some b0 := by rw [← G.split.old]; exact g2
    refine ⟨fun _ a => a = a0, ⟨⟨false, [], fun _ => 0⟩, ⟨[⟨f, 0, 0, Ir.bind b0.params args ∅, [], .none⟩], m0⟩, ?_, rfl⟩, ?_⟩
    · have hlen : ¬ args.length < b0.params.length := by
        have h3 := g4.1
        have h4 := congrArg List.length g3
        rw [List.length_map] at h4
        omega
      unfold Ir.start Ir.enter
      rw [g2]
      dsimp only
      rw [ite_eq_right hlen, G.flat b0 h0]
      rfl
    · rintro s a rfl
      refine .turn (.tight b ?_ h2 h3)
      show a.sp.toNat - P.lo < P.own f
      rw [hown, G.own]
      exact h1

theorem calls_goal {cfg : CheckConfig} {W : World} {P : Prog A64.Reg} {M : Module} {hint : FnHint} {who : FnId → Option Callee}
    {f : FnId} {info : Info} {calls : FnId → List FnId} (hP : P.Ok) (hck : checkCallsA64 cfg M (P.body f) hint P.tenv who f = .ok info)
    (hin : Inside (P.body f) P.code) (hbase : (P.body f).base.toNat % 4 = 0) (hg : 8256 ≤ P.guard)
    (habi : ∀ h, M.head? f = some h → P.abi f = callAbi h)
    (hcallee : ∀ g ∈ info.calls, (∀ h, M.head? g = some h → P.abi g = callAbi h) ∧
      ∀ d, who g = some d → (P.body g).base = d.base ∧ (P.body g).size = d.size ∧ (d.push = true → Pushes P g))
    (hloop : f ∈ info.calls → P.loops f = true) (hsize : P.size f = info.size) (hown : P.own f = info.own)
    (hcalls : ∀ g ∈ info.calls, g ∈ calls f) : FnGoal (contract P M) W M calls f :=
  fn_goal_way (fun _ _ _ h => h) fun _ _ _ E => calls_way W hP hck hin hbase hg habi hcallee hloop hsize hown hcalls E

end Leaf.CallA

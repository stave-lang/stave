import Leaf.CallPassX64

set_option autoImplicit false

namespace Leaf.CallX

open Ir (World Module Mem Val FnId Bid Vid Ty Opnd Inst Block Frame Head)
open A64Leaf (Code CheckConfig FnHint LeafBody LoadsSized ValRep)
open X64Leaf (Layout CutSpec CutBinding CutRelX64 BindingHolds decodeAt argRegs calleeSaved savable checkBlock Shape)
open X64Leaf.Sim (Ctx LeafOk BlockOk quietLayout)
open Leaf.Split (Piece Same Split sited)
open Leaf.X (sp ownOf Lack fill Kept Enter contract Inside InFrame SlotFrame SlotBack Site Takes Places Cut Falls leafAbi Seg Path)

theorem Same.move {F : Ir.Fixed} {T : Ir.Tables} {f : FnId} {n : Nat} {bs cs : Array Block} {src : Array Piece} {fr fr1 fr2 : Frame}
    (h : Same F T f n bs cs src fr fr1) (k : Leaf.Live.FrEq fr1 fr2) : Same F T f n bs cs src fr fr2 := by
  refine ⟨h.fn, k.fn.trans h.fn1, h.slots, k.slots.trans h.slots1, fun v hv => (k.env v).symm.trans (h.env v hv), ?_⟩
  obtain ⟨C, h1, h2⟩ := h.at_
  refine ⟨C, by rw [k.blk]; exact h1, ?_⟩
  rw [k.blk]
  cases hs : src[fr1.blk]? with
  | none => rw [hs] at h2; exact h2.elim
  | some q =>
    rw [hs] at h2
    cases q with
    | part b i => exact ⟨h2.1, by rw [k.pos]; exact h2.2.1, by rw [k.pos]; exact h2.2.2⟩
    | site b i =>
      obtain ⟨h3, h4, h5, B, I, h6, h7, h8⟩ := h2
      exact ⟨h3, h4, k.pos.trans h5, B, I, h6, h7, fun j p o h9 h10 => (k.env p.1).symm.trans (h8 j p o h9 h10)⟩

theorem frEq_of {φ : Frame} {m : Mem} {t : Ir.State} (h : Leaf.Live.StEq t ⟨[φ], m⟩) :
    ∃ ψ, t = ⟨[ψ], m⟩ ∧ Leaf.Live.FrEq ψ φ := by
  obtain ⟨fs, m'⟩ := t
  obtain ⟨h1, h2⟩ := h
  dsimp only at h1 h2
  subst h2
  cases h1 with
  | cons h3 h4 => cases h4; exact ⟨_, rfl, h3⟩

theorem head_same {M1 M' : Module} {xs : Leaf.Live.Extra} {cs : Array Block} {f : FnId} {G : Ir.Fn}
    (H : Leaf.Live.Mapped xs cs M1 M' f G) (k : FnId) : M'.head? k = M1.head? k := by
  unfold Ir.Module.head?
  rcases H.fnHead k with ⟨h1, h2⟩ | ⟨x, x', h1, h2, h3, _⟩
  · rw [h1, h2]
  · rw [h1, h2]
    exact congrArg some h3

theorem runs_back {W : World} {M1 M' : Module} {xs : Leaf.Live.Extra} {cs : Array Block} {f : FnId} {G : Ir.Fn}
    (H : Leaf.Live.Mapped xs cs M1 M' f G) {s' t' : Ir.State} {tr : List Ir.Event} (h : Ir.Runs W M' s' tr t') :
    ∀ {s}, Leaf.Live.StEq s s' → tr = [] → ∃ t, Ir.Runs W M1 s [] t ∧ Leaf.Live.StEq t t' := by
  induction h with
  | here => exact fun h _ => ⟨_, .here _, h⟩
  | more h1 _ ih =>
    intro s hs ht
    obtain ⟨h2, h3⟩ := List.append_eq_nil_iff.mp ht
    obtain ⟨t, h4, h5⟩ := H.prev hs h1 h2
    obtain ⟨u, h6, h7⟩ := ih h5 h3
    exact ⟨u, .more (tr := []) h4 h6, h7⟩

theorem plus_back {W : World} {M1 M' : Module} {xs : Leaf.Live.Extra} {cs : Array Block} {f : FnId} {G : Ir.Fn}
    (H : Leaf.Live.Mapped xs cs M1 M' f G) {s' t' : Ir.State} (h : Ir.Plus W M' s' t') :
    ∃ t, Ir.Plus W M1 s' t ∧ Leaf.Live.StEq t t' := by
  obtain ⟨x, h1, h2⟩ := h
  obtain ⟨t, h4, h5⟩ := H.prev (.refl _) h1 rfl
  obtain ⟨u, h6, h7⟩ := runs_back H h2 h5 rfl
  exact ⟨u, ⟨t, h4, h6⟩, h7⟩

theorem takes_of {T : Ir.Types} : ∀ {ts : List Ty} {vs : List Val},
    (∀ (j : Nat) (t : Ty), ts[j]? = some t → ∃ v, vs[j]? = some v ∧ T.ok t v) → Ir.takes T ts vs = true
  | [], _, _ => rfl
  | t :: ts, vs, h => by
    obtain ⟨v, h1, h2⟩ := h 0 t rfl
    cases vs with
    | nil => cases h1
    | cons w vs =>
      cases h1
      show (T.has T.depth t _ && Ir.takes T ts vs) = true
      rw [Bool.and_eq_true]
      exact ⟨h2, takes_of fun j u hj => h (j + 1) u hj⟩

section Sim

variable {cfg : CheckConfig} {W : World} {P : Prog X64.Reg} {M M1 M' : Module} {hint : FnHint} {who : FnId → Option Callee} {f : FnId}
  {info : Info} {n : Nat} {bs cs blocks : Array Block} {src : Array Piece} {fr : X64Leaf.Frame} {cuts : List CutSpec}
  {args : List Val} {m0 : Mem} {a0 : X64.State} {calls : FnId → List FnId} {hd : Head} {hint1 : FnHint} {ats : List SiteAt}

abbrev lay (P : Prog X64.Reg) (f : FnId) (fr : X64Leaf.Frame) (a0 : X64.State) : Layout := quietLayout (P.body f) (sp a0) fr a0.fs

abbrev full (P : Prog X64.Reg) (fr : X64Leaf.Frame) (a0 a : X64.State) : X64.State :=
  { a with mem := fill P (sp a0).toNat (ownOf fr) a.mem }

abbrev Close (P : Prog X64.Reg) (fr : X64Leaf.Frame) (a0 : X64.State) : X64.State → X64.State → Prop :=
  Cut P.InGuard (Lack P (sp a0).toNat (ownOf fr))

structure Scene (P : Prog X64.Reg) (M M1 M' : Module) (cfg : CheckConfig) (hint : FnHint) (who : FnId → Option Callee) (f : FnId)
    (info : Info) (n : Nat) (bs cs blocks : Array Block) (src : Array Piece) (fr : X64Leaf.Frame) (cuts : List CutSpec)
    (args : List Val) (m0 : Mem) (a0 : X64.State) (calls : FnId → List FnId) (hd : Head) (hint1 : FnHint) (ats : List SiteAt) : Prop where
  ok : P.Ok
  good : CallGood cfg M M1 M' (P.body f) hint P.tenv who f info n bs cs blocks src fr cuts hd hint1 ats
  enter : Enter P M f args m0 a0
  inside : Inside (P.body f) P.code
  even : P.lo % 16 = 0
  abi : P.abi f = callAbi hd
  inn : fr.inn = areaOf hd
  callee : ∀ g ∈ info.calls, (∀ h, M.head? g = some h → P.abi g = callAbi h) ∧
    ∀ d, who g = some d → (P.body g).base = d.base ∧ (P.body g).size = d.size
  loops : f ∈ info.calls → P.loops f = true
  size : P.size f = info.size
  own : P.own f = info.own
  within : ∀ g ∈ info.calls, g ∈ calls f
  room : P.lo + ownOf fr + 16 ≤ (sp a0).toNat + P.guard
  wide : P.lo + ownOf fr + info.out + 16 ≤ (sp a0).toNat + P.guard
  layout : (lay P f fr a0).Ok (P.body f)

structure Spot (W : Ir.World) (P : Prog X64.Reg) (M M' : Module) (f : FnId) (n : Nat) (bs cs : Array Block) (src : Array Piece)
    (fr : X64Leaf.Frame) (m0 : Mem) (a0 : X64.State) (K : CutSpec) (φ φ1 : Frame) (m : Mem) (a a' : X64.State) : Prop where
  same : Same W.toFixed M.tab f n bs cs src φ φ1
  cut : CutRelX64 M'.tab.types (lay P f fr a0) (P.body f) f K (full P fr a0 a0) ⟨[φ1], m⟩ a'
  near : Close P fr a0 a a'
  kept : Kept P M f m0 a0 m a
  since : Reach (contract P M) a0 a ∨ P.lo + ownOf fr ≤ (sp a0).toNat

inductive Rel (W : Ir.World) (P : Prog X64.Reg) (M M' : Module) (f : FnId) (n : Nat) (bs cs : Array Block) (src : Array Piece)
    (fr : X64Leaf.Frame) (cuts : List CutSpec) (m0 : Mem) (a0 : X64.State) : Ir.State → X64.State → Prop
  | wrong (s : Ir.State) (a : X64.State) : GoesWrong W M s → Rel W P M M' f n bs cs src fr cuts m0 a0 s a
  | spot (K : CutSpec) (φ φ1 : Frame) (m : Mem) (a1 a a' : X64.State) : K ∈ cuts → sited src K.blk = false →
      Reach (contract P M) a1 a → Spot W P M M' f n bs cs src fr m0 a0 K φ φ1 m a a' →
      Rel W P M M' f n bs cs src fr cuts m0 a0 ⟨[φ], m⟩ a1

variable (H : Scene P M M1 M' cfg hint who f info n bs cs blocks src fr cuts args m0 a0 calls hd hint1 ats)

include H

omit H in
theorem at_up {k : Nat} : (lay P f fr a0).at (X64Leaf.Frame.arg k) = sp a0 + BitVec.ofNat 64 (8 + k) := by
  show sp a0 + BitVec.ofInt 64 ((8 + k : Nat) : Int) = _
  rw [BitVec.ofInt_natCast]

omit H in
theorem args_at {h : Head} {k : Nat} (hk : k < h.params.length) : (callAbi h).args[k]? = some [argLoc k] := by
  show ((List.range h.params.length).map fun j => [argLoc j])[k]? = _
  rw [List.getElem?_map, List.getElem?_range hk]
  rfl

theorem Scene.nums : P.hi < 2 ^ 64 ∧ P.guard ≤ P.lo ∧ 4096 ≤ P.guard ∧ P.lo ≤ (sp a0).toNat ∧ (sp a0).toNat + 8 ≤ P.hi ∧
    (sp a0).toNat % 16 = 8 ∧ fr.locals % 16 = 0 ∧ P.lo % 16 = 0 ∧ P.lo + (24 + fr.locals) + 16 ≤ (sp a0).toNat + P.guard := by
  have h1 := H.enter.high
  unfold Prog.top at h1
  exact ⟨H.ok.hi, H.ok.low, H.ok.guard, H.enter.low, by omega, H.enter.align, (X64Leaf.frame_ok_locals (fr := fr) H.layout.frame).1,
    H.even, H.room⟩

theorem Scene.tab : M'.tab = M.tab := by
  obtain ⟨xs, bs', G, K⟩ := Leaf.Live.mapped_of_close (X64Leaf.close_live H.good.close)
  exact K.tab.trans H.good.split.tab

theorem Scene.inned : fr.inn ≤ (P.abi f).stack := by
  rw [H.abi, H.inn]
  exact Nat.le_refl _

theorem Scene.close_ (a : X64.State) (hm : MemOk P (P.top f (sp a0).toNat) m0 a.mem ∨ ∃ m, MemOk P (P.top f (sp a0).toNat) m a.mem) :
    Close P fr a0 a (full P fr a0 a) := by
  rcases hm with hm | ⟨m, hm⟩ <;> exact ⟨_, rfl, Leaf.X.fill_at H.ok H.room H.enter.low hm⟩

theorem Scene.fall {a : X64.State} (h1 : Reach (contract P M) a0 a ∨ P.lo + ownOf fr ≤ (sp a0).toNat)
    (h2 : Falls P.InGuard (Lack P (sp a0).toNat (ownOf fr)) a) :
    ∃ b, (sp a0).toNat - P.lo < P.own f ∧ Reach (contract P M) a0 b ∧ Leaf.X.Fault P b := by
  obtain ⟨⟨y, hy⟩, k, b, x, h3, h4, i, h5, h6⟩ := h2
  have h7 := H.enter.low
  unfold Lack at hy
  rcases h1 with h1 | h1
  · refine ⟨b, ?_, h1.trans (Leaf.X.reach_of h3), x, i, h4, h5, h6⟩
    rw [H.own, H.good.own]
    unfold ownOf at hy
    omega
  · omega

omit H in
abbrev wideFr (fr : X64Leaf.Frame) (w : Nat) : X64Leaf.Frame := { fr with locals := fr.locals + w }

theorem Scene.wideOk {w : Nat} (hw : w ≤ info.out) (h : (wideFr fr w).ok = true) :
    (lay P f (wideFr fr w) a0).Ok (P.body f) ∧ P.lo + ownOf (wideFr fr w) + 16 ≤ (sp a0).toNat + P.guard := by
  have h1 := H.wide
  have h2 : P.lo + ownOf (wideFr fr w) + 16 ≤ (sp a0).toNat + P.guard := by
    unfold ownOf at h1 ⊢
    show P.lo + (24 + (fr.locals + w)) + 16 ≤ _
    omega
  exact ⟨Leaf.X.layout_ok H.ok H.inned H.enter.low H.enter.high h2 H.inside H.layout.codeAlign H.enter.align h, h2⟩

theorem Scene.up {b' : X64.State} {pc N : BitVec 64} {w : Nat} {s0 : BitVec 64} (hc : X64Leaf.CodeLoaded P.code b'.mem) (hpc : b'.rip = pc)
    (h : backPc (P.body f) pc w = some N) (hsp : sp b' = s0 - BitVec.ofNat 64 w) :
    ∃ b1, Reach (contract P M) b' b1 ∧ b1.rip = N ∧ b1.mem = b'.mem ∧ b1.fs = b'.fs ∧ (∀ r, r ≠ X64.Reg.rsp → b1.gprs r = b'.gprs r) ∧
      sp b1 = s0 := by
  have hcf : (P.body f).base.toNat + (P.body f).size ≤ 2 ^ 64 := by
    have := H.inside.high; have := H.ok.fits; omega
  unfold backPc at h
  split at h
  · rename_i h0
    subst h0
    cases h
    exact ⟨b', .here _, hpc, rfl, rfl, fun _ _ => rfl, hsp.trans (BitVec.sub_zero _)⟩
  · split at h
    · rename_i r v k hd
      split at h
      · rename_i hr
        obtain ⟨rfl, rfl⟩ := hr
        cases h
        obtain ⟨b1, D⟩ := do_addi hc hpc (H.inside.decode hcf hd)
        refine ⟨b1, .more D.step (.here _), D.rip, D.mem, D.fs, fun r hr => by rw [D.gprs]; exact Leaf.X.upd_other hr, ?_⟩
        show b1.gprs X64.Reg.rsp = _
        rw [D.gprs, Leaf.X.upd_same]
        show sp b' + _ = _
        rw [hsp, BitVec.sub_add_cancel]
      · cases h
    · cases h

theorem Scene.back {K A N : CutSpec} {φ φ1 : Frame} {m m' : Mem} {a a' aK aK' b' : X64.State} {g : FnId} {v : Option Val} {b i n' w : Nat}
    {I : Inst} {hdg : Head} {e : Ir.Env} (S : Spot W P M M' f n bs cs src fr m0 a0 K φ φ1 m aK aK') (hblk : φ.blk = b) (hpos : φ.pos = i)
    (hL : (lay P f (wideFr fr w) a0).Ok (P.body f)) (KA : Kept P M f m0 a0 m a) (near : Close P (wideFr fr w) a0 a a')
    (he : ∀ q, Ir.Env.val e q = Ir.Env.val φ1.env q)
    (hbd : ∀ q ∈ A.bindings, BindingHolds M'.tab.types (lay P f (wideFr fr w) a0) a' e q)
    (hroom : P.lo + 16 + (fr.locals + w) ≤ (sp a0).toNat) (hsp : sp a = sp a0 - BitVec.ofNat 64 (8 + (fr.locals + w)))
    (hstk : (P.abi g).stack ≤ w) (hhead : M.head? g = some hdg) (hret : ∀ t, hdg.ret = some t → (P.abi g).ret = [X64.Reg.rax])
    (hsc : ∀ t, hdg.ret = some t → A64Leaf.isScalarTy M.tab.types t = true)
    (hN : nextOk (P.body f) w fr cs src hdg I K A b i (a.rip + BitVec.ofNat 64 n') N = true)
    (Z : SlotBack P M f g fr.saved [] m0 a0 a (a.rip + BitVec.ofNat 64 n') v m' b') :
    ∃ φ2 b1 b2, sited src N.blk = false ∧ Reach (contract P M) b' b1 ∧ Spot W P M M' f n bs cs src fr m0 a0 N
      { φ.after none none with env := Ir.give (φ.after none none).env (Ir.dest I.res false) v } φ2 m' b1 b2 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := H.nums
  have hT := H.tab
  obtain ⟨e0, hfr, hbd0⟩ := S.cut.frame
  cases hfr
  have hinn : fr.inn = (P.abi f).stack := by rw [H.abi]; exact H.inn
  have hhi := H.enter.high
  have hspn : (sp a).toNat = (sp a0).toNat - (8 + (fr.locals + w)) := by rw [hsp]; exact Leaf.X.sub_toNat (by omega)
  have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
  unfold nextOk at hN
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hN
  obtain ⟨⟨⟨k1, k2, k3, k4⟩, k5⟩, k6⟩ := hN
  obtain ⟨C, hC⟩ := Option.isSome_iff_exists.mp k5
  have F0 := Z.frame.bare
  obtain ⟨b1, u1, u2, u3, u4, u5, u6⟩ := H.up (s0 := sp a0 - BitVec.ofNat 64 (8 + fr.locals)) F0.mem.code Z.pc k3 (by
    rw [Z.sp, hsp]
    apply BitVec.eq_of_toNat_eq
    rw [Leaf.X.sub_toNat (by omega), Leaf.X.sub_toNat (by rw [Leaf.X.sub_toNat (by omega)]; omega), Leaf.X.sub_toNat (by omega)]
    omega)
  have hcs : ∀ r ∈ calleeSaved, b1.gprs r = b'.gprs r := fun r hr => u5 r fun h => by subst h; revert hr; decide
  have F : InFrame P M f fr.saved m0 a0 m' b1 := F0.regs_only u3 hcs u4
  have K2 := Leaf.X.InFrame.toKept F
  have hclose := H.close_ b1 (.inr ⟨_, F.mem⟩)
  obtain ⟨c1, _, _, c5⟩ := Leaf.X.cut_same near
  obtain ⟨d1, _, _, d5⟩ := Leaf.X.cut_same hclose
  have henv : ∀ q : Vid, I.res ≠ some q → (Ir.give e0 (Ir.dest I.res false) v)[q]? = e0[q]? := by
    intro q hq
    cases hr : I.res with
    | none => rfl
    | some r =>
      show (e0.insert r (v.getD (.int 0)))[q]? = _
      rw [Std.TreeMap.getElem?_insert]
      split
      · rename_i h
        exact absurd (by rw [hr, Std.LawfulEqCmp.eq_of_compare h]) hq
      · rfl
  have hword : ∀ {x : BitVec 64}, (sp a).toNat + w ≤ x.toNat → x.toNat + 8 ≤ P.top f (sp a0).toNat → ∀ wd,
      X64.load (full P fr a0 b1).mem wd x = X64.load a'.mem wd x := by
    intro x h1 h2 wd
    obtain ⟨z, h9⟩ := load64_some (KA.mem.mapped (a := x) (by omega) (by omega) n1)
    refine Leaf.X.load_from (v := z) ?_ ?_ wd
    · rw [← Leaf.X.lack_load d5 (by omega) (by omega), u3, Z.words _ (by omega) (by omega) (fun _ h => nomatch h), h9]
    · rw [← Leaf.X.lack_load c5 (by omega) (by omega), h9]
  refine ⟨⟨f, N.blk, 0, Ir.give e0 (Ir.dest I.res false) v, [], .none⟩, b1, full P fr a0 b1, by unfold sited; rw [k1]; rfl, u1,
    ⟨S.same.fn, rfl, S.same.slots, rfl, ?_, C, hC, ?_⟩, ⟨H.layout, ⟨_, rfl, fun q hq => ?_⟩, ?_, u2, ?_, fun h => absurd h k2, fun _ => ?_, ?_⟩,
    hclose, K2, .inr ?_⟩
  · show Leaf.Split.LowEq n (Ir.give φ.env _ v) (Ir.give e0 _ v)
    have := S.same.env
    cases I.res with
    | none => exact this
    | some r => exact this.insert _ _
  · show match src[N.blk]? with | some (.part b i) => _ | some (.site b i) => _ | none => False
    rw [k1]
    exact ⟨hblk, congrArg (· + 1) hpos, Nat.zero_le _⟩
  · have h1 := k6 q hq
    unfold nextBind at h1
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h1
    rcases h1 with ⟨h1, h2, h3, h4⟩ | ⟨⟨⟨h1, h2⟩, q0, h0, h0'⟩, h3⟩
    · obtain ⟨hd', h5, h6⟩ := Z.value
      rw [hhead] at h5; cases h5
      rw [h2] at h6
      cases v with
      | none => exact h6.elim
      | some v =>
        dsimp only at h6
        rw [hret _ h2] at h6
        obtain ⟨w, h7, h8⟩ := (held_scalar (hsc _ h2)).mp h6
        cases h7
        refine ⟨v, b1.gprs X64.Reg.rax, ?_, by rw [h3]; rfl, by rw [h4, hT, u5 _ (by decide)]; exact h8⟩
        rw [h1]
        show (e0.insert q.vid v)[q.vid]? = _
        exact Std.TreeMap.getElem?_insert_self
    · obtain ⟨y, x, h5, h6, h7⟩ := hbd q h2
      obtain ⟨y0, _, h5', _, _⟩ := hbd0 q0 h0
      rw [h0'] at h5'
      have hy : y0 = y := by
        have h8 := he q.vid
        unfold Ir.Env.val at h8
        rw [Std.TreeMap.getD_eq_getD_getElem?, Std.TreeMap.getD_eq_getD_getElem?, h5] at h8
        have h8 : y = (e0[q.vid]?).getD (.int 0) := h8
        rw [h5'] at h8
        exact h8.symm
      refine ⟨y, x, (henv _ h1).trans (hy ▸ h5'), ?_, h7⟩
      rw [← h6]
      cases hp : q.place with
      | const z => rfl
      | addr rel => rw [hp] at h3; exact absurd h3 Bool.false_ne_true
      | reg r =>
        rw [hp] at h3
        have h3 : r ∈ calleeSaved := of_decide_eq_true h3
        show some (b1.gprs r) = some (a'.gprs r)
        rw [hcs r h3, Z.regs r h3, c1]
      | slot below wd =>
        rw [hp] at h3
        have h3 : below ≤ fr.locals := of_decide_eq_true h3
        have h8 : (sp a0 - BitVec.ofNat 64 (8 + below)).toNat = (sp a0).toNat - (8 + below) := Leaf.X.sub_toNat (by omega)
        show X64.load (full P fr a0 b1).mem wd ((lay P f fr a0).at (X64Leaf.Frame.slot below)) =
          X64.load a'.mem wd ((lay P f (wideFr fr w) a0).at (X64Leaf.Frame.slot below))
        rw [show X64Leaf.Frame.slot below = -((8 + below : Nat) : Int) from rfl,
          Leaf.X.at_eq (k := 8 + below) H.layout (by show _ ≤ 24 + fr.locals; omega),
          Leaf.X.at_eq (k := 8 + below) hL (by show _ ≤ 24 + (fr.locals + w); omega)]
        exact hword (x := sp a0 - BitVec.ofNat 64 (8 + below)) (by omega) (by omega) wd
      | arg off wd =>
        rw [hp] at h3
        have h3 : off + 8 ≤ fr.inn := of_decide_eq_true h3
        have h8 : (sp a0 + BitVec.ofNat 64 (8 + off)).toNat = (sp a0).toNat + (8 + off) := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        show X64.load (full P fr a0 b1).mem wd ((lay P f fr a0).at (X64Leaf.Frame.arg off)) =
          X64.load a'.mem wd ((lay P f (wideFr fr w) a0).at (X64Leaf.Frame.arg off))
        rw [at_up, at_up]
        exact hword (by omega) (by omega) wd
  · intro ψ _
    rw [k4]
    exact fun _ h => nomatch h
  · exact Kept.rel H.ok H.inned n4 H.enter.high H.room H.inside H.enter.block K2
  · refine ⟨?_, Leaf.X.frame_saved H.ok H.enter H.layout (by omega) F hclose⟩
    show sp b1 = _
    rw [u6]
    exact (Leaf.X.at_eq (k := 8 + fr.locals) H.layout (by show _ ≤ 24 + fr.locals; omega)).symm
  · exact F.fs
  · unfold ownOf
    omega

theorem Scene.ready {K A : CutSpec} {φ φ1 : Frame} {m : Mem} {a' : X64.State} {L : Layout} {g : FnId} {b i n' w : Nat} {B C b0 : Block} {I : Inst}
    {hdg : Head} {d : Callee} {rel : BitVec 64} {e : Ir.Env} (Q : SiteGood M f (P.body f) who fr cuts bs cs src K A w g b i B C b0 I hdg d rel n')
    (S : Same W.toFixed M.tab f n bs cs src φ φ1) (hK : φ1.blk = K.blk) (he : ∀ q, Ir.Env.val e q = Ir.Env.val φ1.env q)
    (hbd : ∀ q ∈ A.bindings, BindingHolds M'.tab.types L a' e q) :
    φ.blk = b ∧ φ.pos = i ∧ M.block? φ.fn φ.blk = some B ∧
      AtCall W.toFixed M ⟨[φ], m⟩ g (I.args.map (Ir.opnd W.toFixed M.tab φ.env)) (Ir.dest I.res false) [φ.after none none] ∧
      ∀ (j : Nat) (t : Ty), hdg.params[j]? = some t → ∃ v x, (I.args.map (Ir.opnd W.toFixed M.tab φ.env))[j]? = some v ∧
        X64Leaf.readPlace L a' (argPlace fr w j) = some x ∧ ValRep M.tab.types t v x := by
  have hT := H.tab
  obtain ⟨C', hC', hat⟩ := S.at_
  rw [hK, Q.here] at hC'; cases hC'
  rw [hK, Q.piece] at hat
  obtain ⟨hblk, hpos, _, B', I', hB', hI', hval⟩ := hat
  rw [Q.block] at hB'; cases hB'
  rw [Q.inst] at hI'; cases hI'
  have hop : I.op = .call g := by
    have := Q.call
    unfold Leaf.Split.calls at this
    split at this
    · cases this; assumption
    · cases this
  have hheld : ∀ (j : Nat) (t : Ty), hdg.params[j]? = some t → ∃ v x, (I.args.map (Ir.opnd W.toFixed M.tab φ.env))[j]? = some v ∧
      X64Leaf.readPlace L a' (argPlace fr w j) = some x ∧ ValRep M.tab.types t v x := by
    intro j t hj'
    have hj : j < hdg.params.length := (List.getElem?_eq_some_iff.mp hj').1
    have h1 := Q.args j hj
    unfold argOk at h1
    rw [hj'] at h1
    split at h1
    · rename_i p t' hp ht'
      cases ht'
      obtain ⟨v, x, h2, h3, h4⟩ := hbd _ (of_decide_eq_true h1)
      have hjl : j < I.args.length := by rw [Q.count]; exact hj
      have ho : I.args[j]? = some I.args[j] := List.getElem?_eq_getElem hjl
      have h5 := hval j p _ hp ho
      refine ⟨v, x, ?_, h3, by rw [← hT]; exact h4⟩
      rw [List.getElem?_map, ho, Option.map_some, ← h5, ← he]
      unfold Ir.Env.val
      rw [Std.TreeMap.getD_eq_getD_getElem?]
      exact congrArg some (congrArg (fun x : Option Val => x.getD (.int 0)) h2)
    · cases h1
  have hφ : φ.fn = f := S.fn
  have hbk : M.block? φ.fn φ.blk = some B := by rw [hφ, hblk, H.good.split.old]; exact Q.block
  have hik : B.insts[φ.pos]? = some I := by rw [hpos]; exact Q.inst
  obtain ⟨G, hG, hGh⟩ : ∃ G, M.fn? g = some G ∧ G.head = hdg := by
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
  have hfit : G.head.fits M.tab.types (I.args.map (Ir.opnd W.toFixed M.tab φ.env)) (Ir.wants I false) = true := by
    rw [hGh]
    show (Ir.takes M.tab.types hdg.params (I.args.map (Ir.opnd W.toFixed M.tab φ.env)) && (I.ty.isNone || hdg.ret == I.ty)) = true
    rw [Bool.and_eq_true]
    refine ⟨takes_of fun j t hj => ?_, ?_⟩
    · obtain ⟨v, x, h1, _, h2⟩ := hheld j t hj
      exact ⟨v, h1, Leaf.X.rep_ok h2⟩
    · have := Q.ty
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this ⊢
      exact this
  exact ⟨hblk, hpos, hbk, atCall_of hbk hik (by rw [hop]; exact fun h => nomatch h) (fun fill => by rw [hop]; rfl) hG hbody hfit, hheld⟩

theorem Scene.call {K A : CutSpec} {φ φ1 : Frame} {m : Mem} {a a' aK aK' : X64.State} {s0 : Ir.State} {a1 : X64.State} {g : FnId}
    {b i n' w : Nat} {B C b0 : Block} {I : Inst} {hdg : Head} {d : Callee} {rel : BitVec 64} {e : Ir.Env} (hK : K ∈ cuts) (hw : w ≤ info.out)
    (Q : SiteGood M f (P.body f) who fr cuts bs cs src K A w g b i B C b0 I hdg d rel n')
    (S : Spot W P M M' f n bs cs src fr m0 a0 K φ φ1 m aK aK') (hL : (lay P f (wideFr fr w) a0).Ok (P.body f))
    (KA : Kept P M f m0 a0 m a) (near : Close P (wideFr fr w) a0 a a') (he : ∀ q, Ir.Env.val e q = Ir.Env.val φ1.env q)
    (hbd : ∀ q ∈ A.bindings, BindingHolds M'.tab.types (lay P f (wideFr fr w) a0) a' e q) (hpc' : a'.rip = A.pc)
    (hat' : X64Leaf.AtBody (lay P f (wideFr fr w) a0) (full P (wideFr fr w) a0 a0) a')
    (hr : Ir.Runs W M s0 [] ⟨[φ], m⟩) (hm : Reach (contract P M) a1 a) :
    Turn (contract P M) W M calls f args m0 a0 (Rel W P M M' f n bs cs src fr cuts m0 a0) s0 a1 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := H.nums
  have hwd := H.wide
  unfold ownOf at hwd
  have hT := H.tab
  obtain ⟨hblk, hpos, hbk, hc, hheld⟩ := H.ready (m := m) Q S.same (by obtain ⟨e, h, _⟩ := S.cut.frame; cases h; rfl) he hbd
  have hcall : siteCallee bs src K = some g := by
    unfold siteCallee callAt
    rw [Q.piece]
    dsimp only
    rw [Q.block]
    exact (congrArg (fun x : Option Inst => x.bind Leaf.Split.calls) Q.inst).trans Q.call
  obtain ⟨hin, hsize⟩ := H.good.calls K hK g hcall
  obtain ⟨habi, hbase⟩ := H.callee g hin
  have habi := habi hdg Q.head
  obtain ⟨hb1, hb2⟩ := hbase d Q.who
  obtain ⟨c1, c2, ⟨c3, c4⟩, c5⟩ := Leaf.X.cut_same near
  have hsp : sp a = sp a0 - BitVec.ofNat 64 (8 + (fr.locals + w)) := by
    show a.gprs X64.Reg.rsp = _
    rw [c1, hat'.sp]
    exact Leaf.X.at_eq (k := 8 + (fr.locals + w)) hL (by show _ ≤ 24 + (fr.locals + w); omega)
  have hspn : (sp a).toNat = (sp a0).toNat - (8 + (fr.locals + w)) := by rw [hsp]; exact Leaf.X.sub_toNat (by omega)
  have hpc : a.rip = A.pc := c2.trans hpc'
  have hcf : (P.body f).base.toNat + (P.body f).size ≤ 2 ^ 64 := by
    have := H.inside.high; have := H.ok.fits; omega
  have hdec : decodeAt P.code a.rip = some (.flow (.call rel), n') := by rw [hpc]; exact H.inside.decode hcf Q.code
  have hφ : φ.fn = f := S.same.fn
  have hlen : (I.args.map (Ir.opnd W.toFixed M.tab φ.env)).length = hdg.params.length := by rw [List.length_map]; exact Q.count
  obtain ⟨hfew, hw16⟩ := Q.few
  by_cases hroom : P.lo + 16 + (fr.locals + w) ≤ (sp a0).toNat
  case neg =>
    have hx : P.InGuard (sp a - 8#64) := by
      have h8 : (sp a - 8#64).toNat = (sp a).toNat - 8 := Leaf.X.sub_toNat (k := 8) (by omega)
      unfold Prog.InGuard
      omega
    refine .full _ g _ _ (φ.after none none) a hr hc hφ ?_ hm
      (Leaf.X.Fault.of (Leaf.X.no_call KA.mem.code rfl hdec (KA.mem.unmapped hx.1 hx.2)) hx)
    show (sp a0).toNat - P.lo < P.size f + P.own g
    rw [H.size, hsize]
    omega
  have F := Leaf.X.saved_frame H.ok H.enter hL hroom KA near hat'.saved
  have F : InFrame P M f fr.saved m0 a0 m a := F
  have hsv : ∀ p ∈ fr.saved, p.2 ≤ fr.locals := fun p hp => ((X64Leaf.Sim.Pair.frame_ok_parts (fr := fr) H.layout.frame).2 p hp).2.2
  have hstk : (P.abi g).stack = areaOf hdg := by rw [habi]; rfl
  have hargs : (P.abi g).args = (List.range hdg.params.length).map fun j => [argLoc j] := by rw [habi]; rfl
  have hsent : ∀ (j : Nat) (x : BitVec 64), j < hdg.params.length → X64Leaf.readPlace (lay P f (wideFr fr w) a0) a' (argPlace fr w j) = some x →
      Leaf.X.sent a (argLoc j) = some x := by
    intro j x hj h1
    unfold argPlace at h1
    unfold argLoc
    split at h1
    · rename_i r h2
      show some (a.gprs r) = _
      rw [c1]
      exact h1
    · rename_i h2
      have h3 : argRegs.length ≤ j := List.getElem?_eq_none_iff.mp h2
      have h4 : 8 * (j - argRegs.length) + 8 ≤ w := by unfold areaOf at hfew; omega
      have h5 : (sp a + BitVec.ofNat 64 (8 * (j - argRegs.length))).toNat = (sp a).toNat + 8 * (j - argRegs.length) := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      show X64.load64 a.mem (sp a + BitVec.ofNat 64 (8 * (j - argRegs.length))) = _
      rw [Leaf.X.lack_load c5 (by omega) (by omega), ← h1]
      show _ = X64.load64 a'.mem ((lay P f (wideFr fr w) a0).at (X64Leaf.Frame.slot (fr.locals + w - 8 * (j - argRegs.length))))
      rw [show X64Leaf.Frame.slot (fr.locals + w - 8 * (j - argRegs.length)) =
          -((8 + (fr.locals + w - 8 * (j - argRegs.length)) : Nat) : Int) from rfl,
        Leaf.X.at_eq (k := 8 + (fr.locals + w - 8 * (j - argRegs.length))) hL (by show _ ≤ 24 + (fr.locals + w); omega)]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [h5]
      show _ = (sp a0 - _).toNat
      rw [Leaf.X.sub_toNat (by omega)]
      omega
  refine Leaf.X.turn_slots H.ok H.enter hr hc hφ (H.within g hin) hm (SlotFrame.nil F) (n := n')
    ⟨⟨rel, hdec, by rw [hpc, hb1]; exact Q.target⟩, by omega, by omega, fun p hp => by have := hsv p hp; omega, by rw [H.size, hsize]; omega,
      by omega, fun hl => ?_⟩ (fun _ h => nomatch h) ⟨fun q hq => ?_, fun q hq off ho => ?_⟩ (by rw [habi]; rfl)
    ⟨⟨hdg, b0, Q.head, Q.first, Q.hasBody, Q.variadic, Q.params, hlen.symm, ?_, ?_⟩, ⟨hdg, Q.head, hlen.symm, fun j t v h1 h2 => ?_⟩⟩ ?_
  · have hne : g ≠ f := fun h => by subst h; rw [H.loops hin] at hl; cases hl
    have h1 := Q.away hne
    unfold outside at h1
    have h1 := of_decide_eq_true h1
    rw [hpc]
    unfold Code.inBounds
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    unfold Code.size at hb2
    rw [hb1, hb2]
    omega
  · rw [hargs] at hq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    intro h2
    have h2 := List.mem_singleton.mp h2
    unfold argLoc at h2
    split at h2
    · rename_i r h3
      cases h2
      have h1 := List.mem_of_getElem? h3
      revert h1; decide
    · cases h2
  · rw [hargs] at hq
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    have hj := List.mem_range.mp hj
    have h2 := List.mem_singleton.mp ho
    unfold argLoc at h2
    split at h2
    · cases h2
    · rename_i h3
      cases h2
      have h3 := List.getElem?_eq_none_iff.mp h3
      rw [hstk]
      unfold areaOf
      omega
  · rw [hargs, List.length_map, List.length_range]
  · intro k t v p h1 h2 h3
    obtain ⟨v', x, h4, h5, h6⟩ := hheld k t h1
    rw [h2] at h4; cases h4
    have hk1 : k < hdg.params.length := (List.getElem?_eq_some_iff.mp h1).1
    rw [hargs, List.getElem?_map, List.getElem?_range hk1] at h3
    cases h3
    exact (held_scalar (Q.scalar t (List.mem_of_getElem? h1))).mpr ⟨x, hsent k x hk1 h5, h6⟩
  · obtain ⟨v', x, h3, _, h4⟩ := hheld j t h1
    rw [h2] at h3; cases h3
    exact Leaf.X.rep_ok h4
  · intro v m' b' Z
    rcases Q.next with ⟨N, hN, h1⟩ | ⟨h1, h2⟩
    · rw [← hpc] at h1
      obtain ⟨φ2, b1, b2, h3, h4, h5⟩ := H.back S hblk hpos hL KA near he hbd hroom hsp (by rw [hstk]; exact hfew) Q.head
        (fun t ht => by rw [habi]; unfold callAbi; rw [ht]; rfl) Q.scalarRet h1 Z
      exact .spot N _ φ2 m' b' b1 b2 hN h3 h4 h5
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

omit H in
theorem site_callee {c : Code} {K A : CutSpec} {w : Nat} {g : FnId} {b i n' : Nat} {B C b0 : Block} {I : Inst} {hdg : Head} {d : Callee}
    {rel : BitVec 64} (Q : SiteGood M f c who fr cuts bs cs src K A w g b i B C b0 I hdg d rel n') : siteCallee bs src K = some g := by
  unfold siteCallee callAt
  rw [Q.piece]
  dsimp only
  rw [Q.block]
  exact (congrArg (fun x : Option Inst => x.bind Leaf.Split.calls) Q.inst).trans Q.call

omit H in
theorem with_body {G : Ir.Fn} {bs2 : Array Block} (h : M'.fn? f = some G) :
    (Leaf.Live.withBody M' f G bs2).body? f = some bs2 ∧ ∀ k, (Leaf.Live.withBody M' f G bs2).block? f k = bs2[k]? := by
  have hlt : f < M'.fns.size := by
    unfold Ir.Module.fn? at h
    by_cases hl : f < M'.fns.size
    · exact hl
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hl)] at h; cases h
  have hnew : (Leaf.Live.withBody M' f G bs2).fn? f = some { G with body := some bs2 } := by
    unfold Leaf.Live.withBody Ir.Module.fn?
    simp [hlt]
  refine ⟨?_, fun k => ?_⟩
  · unfold Ir.Module.body?; rw [hnew]; rfl
  · unfold Ir.Module.block? Ir.Module.body?; rw [hnew]; rfl

omit H in
theorem pass_good {c : Code} {tenv : A64Leaf.TrapEnv} {w : Nat} {hint2 : Nat → FnHint} {ps : List (Vid × Ty)} {K : CutSpec} {cuts2 : List CutSpec}
    (h : passCheck cfg M' f c tenv fr w hint2 ps K = .ok cuts2) :
    ∃ G k R, M'.fn? f = some G ∧ decodeAt c K.pc = some (.alu (.bin .sub .q (.reg X64.Reg.rsp) (.imm (BitVec.ofNat 64 w))), k) ∧
      X64Leaf.resolveCuts (Leaf.Live.withBody M' f G (passBlocks ps)) c (hint2 k) tenv f fr.inn = .ok (wideFr fr w, cuts2) ∧
      A64Leaf.checkLeafBodyOps (Leaf.Live.withBody M' f G (passBlocks ps)) (passBlocks ps) = .ok () ∧ R ∈ cuts2 ∧ R.blk = 1 ∧
      R.pc = K.pc + BitVec.ofNat 64 k ∧ R.facts = [] ∧ (∀ q ∈ R.bindings, q ∈ K.bindings ∧ q.place ≠ .reg X64.Reg.rsp) ∧
      checkBlock X64.Reg.rax cfg (Leaf.Live.withBody M' f G (passBlocks ps)) f c tenv (wideFr fr w) cuts2 (passBlocks ps) R = .ok () := by
  unfold passCheck at h
  split at h
  case h_2 => cases h
  rename_i G r v k hG hd
  split at h
  · cases h
  rename_i h1
  have h1 : r = X64.Reg.rsp ∧ v = BitVec.ofNat 64 w := by simpa using h1
  obtain ⟨rfl, rfl⟩ := h1
  split at h
  · cases h
  rename_i fr2 cuts3 hrc
  split at h
  · cases h
  rename_i h2
  have h2 : fr2 = wideFr fr w := by simpa using h2
  subst h2
  split at h
  · cases h
  · cases h
  rename_i R hops hR
  split at h
  · cases h
  rename_i h3
  split at h
  · cases h
  rename_i hck
  cases h
  have h3 : (decide (R.pc = K.pc + BitVec.ofNat 64 k ∧ R.facts = []) &&
      R.bindings.all fun q => decide (q ∈ K.bindings ∧ q.place ≠ .reg X64.Reg.rsp)) = true := by simpa using h3
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h3
  exact ⟨G, k, R, hG, hd, hrc, hops, List.mem_of_find?_eq_some hR, by simpa using List.find?_some hR, h3.1.1, h3.1.2, h3.2, hck⟩

theorem Scene.pass {K : CutSpec} {φ φ1 : Frame} {m : Mem} {a a' : X64.State} {s0 : Ir.State} {a1 : X64.State} {w k : Nat} {G : Ir.Fn}
    {ps : List (Vid × Ty)} {cuts2 : List CutSpec} {R : CutSpec} {hint2 : FnHint} (hK : K ∈ cuts) (hs : sited src K.blk = true)
    (S : Spot W P M M' f n bs cs src fr m0 a0 K φ φ1 m a a') (hr : Ir.Runs W M s0 [] ⟨[φ], m⟩) (hm : Reach (contract P M) a1 a)
    (p1 : M'.fn? f = some G) (p2 : decodeAt (P.body f) K.pc = some (.alu (.bin .sub .q (.reg X64.Reg.rsp) (.imm (BitVec.ofNat 64 w))), k))
    (p3 : X64Leaf.resolveCuts (Leaf.Live.withBody M' f G (passBlocks ps)) (P.body f) hint2 P.tenv f fr.inn = .ok (wideFr fr w, cuts2))
    (p4 : A64Leaf.checkLeafBodyOps (Leaf.Live.withBody M' f G (passBlocks ps)) (passBlocks ps) = .ok ()) (p5 : R ∈ cuts2) (p6 : R.blk = 1)
    (p7 : R.pc = K.pc + BitVec.ofNat 64 k) (p8 : R.facts = []) (p9 : ∀ q ∈ R.bindings, q ∈ K.bindings ∧ q.place ≠ .reg X64.Reg.rsp)
    (p10 : checkBlock X64.Reg.rax cfg (Leaf.Live.withBody M' f G (passBlocks ps)) f (P.body f) P.tenv (wideFr fr w) cuts2 (passBlocks ps) R = .ok ())
    (hL : (lay P f (wideFr fr w) a0).Ok (P.body f)) (hroom2 : P.lo + ownOf (wideFr fr w) + 16 ≤ (sp a0).toNat + P.guard) (hout : w ≤ info.out)
    (hsites : ∀ A ∈ cuts2, A.blk = 2 → ∃ g b i B C b0 I hdg d rel n', SiteGood M f (P.body f) who fr cuts bs cs src K A w g b i B C b0 I hdg d rel n') :
    Turn (contract P M) W M calls f args m0 a0 (Rel W P M M' f n bs cs src fr cuts m0 a0) s0 a1 := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := H.nums
  have hcf : (P.body f).base.toNat + (P.body f).size ≤ 2 ^ 64 := by
    have := H.inside.high; have := H.ok.fits; omega
  have hK0 : K.blk ≠ 0 := by
    intro h
    obtain ⟨b0, S0⟩ := form_of H.good.head
    have h0 : bs[0]? = some b0 := by rw [← H.good.split.old]; exact S0.block
    unfold sited at hs
    rw [h, (H.good.split.ok.base 0 b0 h0).1] at hs
    cases hs
  obtain ⟨e, hfr, hbd⟩ := S.cut.frame
  cases hfr
  have hat := S.cut.body hK0
  obtain ⟨c1, c2, ⟨c3, c4⟩, c5⟩ := Leaf.X.cut_same S.near
  have hsp : sp a = sp a0 - BitVec.ofNat 64 (8 + fr.locals) := by
    show a.gprs X64.Reg.rsp = _
    rw [c1, hat.sp]
    exact Leaf.X.at_eq (k := 8 + fr.locals) H.layout (by show _ ≤ 24 + fr.locals; omega)
  have hpc : a.rip = K.pc := c2.trans S.cut.pc
  obtain ⟨b1, D⟩ := Leaf.X.do_sub S.kept.mem.code rfl (by rw [hpc]; exact H.inside.decode hcf p2)
  have hle : ownOf fr ≤ ownOf (wideFr fr w) := by unfold ownOf; show _ ≤ 24 + (fr.locals + w); omega
  have hoth : ∀ r, r ≠ X64.Reg.rsp → b1.gprs r = a'.gprs r := fun r hr => by rw [D.gprs, Leaf.X.upd_other hr, c1]
  let b1' : X64.State := { b1 with mem := more P (sp a0).toNat (ownOf (wideFr fr w)) a'.mem }
  have near1 : Close P (wideFr fr w) a0 b1 b1' :=
    ⟨_, rfl, by rw [D.mem]; exact more_part H.ok hroom2 n4 S.kept.mem c5 hle⟩
  have KB : Kept P M f m0 a0 m b1 := ⟨by rw [D.mem]; exact S.kept.mem, S.kept.live, S.kept.slots, by rw [D.mem]; exact S.kept.maps,
    by rw [D.mem]; exact S.kept.kept, D.fs.trans S.kept.fs, S.kept.thread⟩
  let X : Ctx := ⟨cfg, W, Leaf.Live.withBody M' f G (passBlocks ps), f, P.body f, hint2, P.tenv, lay P f (wideFr fr w) a0,
    full P (wideFr fr w) a0 a0, cuts2, passBlocks ps, X64.Reg.rax, !P.loops f⟩
  have hX : LeafOk X := by
    refine ⟨(with_body p1).1, p4, p3, hL, fun hl => ?_, rfl⟩
    obtain ⟨r, h1, h2⟩ := Leaf.X.ret_of (fr := wideFr fr w) (c := P.body f) (own := ownOf (wideFr fr w)) H.ok H.enter
    show (P.body f).inBounds (X64Leaf.retAddr _ _) 1 = false
    rw [h2]
    refine H.enter.back ?_ r h1
    have hl : (!P.loops f) = true := hl
    simpa using hl
  have hsaved : X64Leaf.SavedOk X.L X.a0 b1' := by
    have Q := hat.saved
    obtain ⟨r, h1, h2⟩ := Leaf.X.ret_of (fr := fr) (c := P.body f) (own := ownOf fr) H.ok H.enter
    obtain ⟨r', h1', h2'⟩ := Leaf.X.ret_of (fr := wideFr fr w) (c := P.body f) (own := ownOf (wideFr fr w)) H.ok H.enter
    rw [h1] at h1'; cases h1'
    refine ⟨?_, more_load (wd := .q) Q.rbpSlot, (hoth _ (by decide)).trans Q.rbp, fun p hp => more_load (wd := .q) (Q.saved p hp), fun r hr hn => ?_⟩
    · show X64.load64 _ (sp a0) = some (X64Leaf.retAddr _ _)
      rw [h2']
      refine more_load (wd := .q) (Eq.trans Q.ret ?_)
      rw [h2]
    · exact (hoth r (Leaf.X.saved_not r hr).1).trans (Q.kept r hr hn)
  have hcut : CutRelX64 X.T X.L X.c X.f R X.a0 (at1 f 1 e m) b1' := by
    refine ⟨hL, ⟨e, by rw [p6]; rfl, fun q hq => ?_⟩, fun _ _ => (by rw [p8]; exact fun _ h => (nomatch h)), ?_, ?_,
      fun h => absurd (p6.symm.trans h) (by decide), fun _ => ⟨?_, hsaved⟩, ?_⟩
    · obtain ⟨hq1, hq2⟩ := p9 q hq
      obtain ⟨v, x, h1, h2, h3⟩ := hbd q hq1
      refine ⟨v, x, h1, ?_, h3⟩
      cases hp : q.place with
      | const z => rw [hp] at h2; exact h2
      | addr rel => rw [hp] at h2; exact h2
      | reg r =>
        rw [hp] at h2 hq2
        exact (congrArg some (hoth r fun h => hq2 (by rw [h]))).trans h2
      | slot below wd => rw [hp] at h2; exact more_load h2
      | arg off wd => rw [hp] at h2; exact more_load h2
    · show b1.rip = _
      rw [D.rip, hpc, p7]
    · exact more_rel S.cut.mem (Kept.rel H.ok H.inned n4 H.enter.high hroom2 H.inside H.enter.block S.kept) c5 hle
    · show b1.gprs X64.Reg.rsp = _
      refine Eq.trans ?_ (Leaf.X.at_eq (k := 8 + (fr.locals + w)) hL (by show _ ≤ 24 + (fr.locals + w); omega)).symm
      rw [D.gprs, Leaf.X.upd_same]
      show sp a - _ = sp a0 - _
      rw [hsp, BitVec.sub_sub, ← BitVec.ofNat_add, Nat.add_assoc]
    · exact (D.fs.trans c3).trans S.cut.fs
  have hb2 : LeafBody X.M X.f := by
    intro bi b hb
    refine A64Leaf.checkLeafBodyOps_leaf p4 bi b ?_
    rw [← (with_body p1).2 bi]
    exact hb
  have hz2 : LoadsSized X.M X.f := A64Leaf.loadsSized_sound (with_body p1).1 (A64Leaf.checkLeafBodyOps_sized p4)
  have hloop : Loop X.M X.f ps := ⟨(with_body p1).2 1, (with_body p1).2 2⟩
  obtain ⟨A, e', b', j, hA, hA2, hrun, hcr, he', hft⟩ := pass_run hloop (Leaf.X.seg_run hX (cs := R) p5 p10 hcut hb2 hz2)
  obtain ⟨g, b, i, B, C, b0, I, hdg, d, rel, n', Q⟩ := hsites A hA hA2
  obtain ⟨e2, h, hbd2⟩ := hcr.frame
  have h : e' = e2 := congrArg Ir.Frame.env (List.cons.inj h).1
  subst h
  rcases near1.path (Leaf.X.path_of hrun) with ⟨⟨y, hy⟩, k', b2, x, h3, h4, i', h5, h6⟩ | ⟨b2, h1, h2⟩
  · obtain ⟨_, _, _, hc, _⟩ := H.ready (m := m) Q S.same rfl he' hbd2
    refine .full _ g _ _ _ b2 hr hc S.same.fn ?_ (hm.trans (.more D.step (Leaf.X.reach_of h3))) ⟨x, i', h4, h5, h6⟩
    show (sp a0).toNat - P.lo < P.size f + P.own g
    rw [H.size, (H.good.calls K hK g (site_callee Q)).2]
    have h7 := Q.few.2
    unfold Lack ownOf at hy
    have h8 : (sp a0).toNat ≤ y.toNat + (24 + (fr.locals + w)) := hy.1
    have h9 := hy.2
    omega
  · have K2 := Kept.seg (fr := wideFr fr w) H.ok H.inned n4 H.enter.high hroom2 KB near1 hft hcr.mem h2 hcr.fs H.enter.block
    exact H.call hK hout Q S hL K2 h2 he' hbd2 hcr.pc (hcr.body (by rw [hA2]; decide)) hr (hm.trans (.more D.step (Leaf.X.reach_of h1)))

theorem Scene.site {K : CutSpec} {φ φ1 : Frame} {m : Mem} {a a' : X64.State} {s0 : Ir.State} {a1 : X64.State} (hK : K ∈ cuts)
    (hs : sited src K.blk = true) (S : Spot W P M M' f n bs cs src fr m0 a0 K φ φ1 m a a')
    (hr : Ir.Runs W M s0 [] ⟨[φ], m⟩) (hm : Reach (contract P M) a1 a) :
    Turn (contract P M) W M calls f args m0 a0 (Rel W P M M' f n bs cs src fr cuts m0 a0) s0 a1 := by
  have hk := H.good.each K hK
  have hout := H.good.out K hK
  unfold checkCut at hk
  rw [ite_eq_left hs] at hk
  unfold siteOk at hk
  dsimp only at hk
  have hgood : ∀ {A : CutSpec} {w : Nat}, (siteCheck M f (P.body f) who fr cuts bs cs src K A w).map (fun _ => ()) = .ok () →
      ∃ g, siteCheck M f (P.body f) who fr cuts bs cs src K A w = .ok g := by
    intro A w h
    cases h1 : siteCheck M f (P.body f) who fr cuts bs cs src K A w with
    | error e => rw [h1] at h; cases h
    | ok g => exact ⟨g, rfl⟩
  obtain ⟨e, hfr, hbd⟩ := S.cut.frame
  split at hk
  · obtain ⟨g, hg⟩ := hgood hk
    obtain ⟨b, i, B, C, b0, I, hdg, d, rel, n', Q⟩ := site_good hg
    cases hfr
    exact H.call (w := 0) hK (Nat.zero_le _) Q S H.layout S.kept S.near (fun _ => rfl) hbd S.cut.pc (S.cut.body Q.later.1) hr hm
  · rename_i hw0
    split at hk
    · cases hk
    rename_i cuts2 hp
    have hk := X64Leaf.eachOk_ok hk
    generalize hw : wideAt M bs src K = w at hp hk hout hw0
    obtain ⟨G, k, R, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := pass_good hp
    obtain ⟨_, hok2, _, _, _⟩ := X64Leaf.goals.cut.frame _ _ _ _ _ _ _ _ p3
    obtain ⟨hL, hroom2⟩ := H.wideOk hout hok2
    exact H.pass hK hs S hr hm p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 hL hroom2 hout fun A hA hb => by
      have h1 := hk A hA
      rw [ite_eq_left hb] at h1
      obtain ⟨g, hg⟩ := hgood h1
      exact ⟨g, site_good hg⟩

theorem Scene.ends {K : CutSpec} {φ φ1 : Frame} {m m' : Mem} {a a' b b' : X64.State} (S : Spot W P M M' f n bs cs src fr m0 a0 K φ φ1 m a a')
    (F : Leaf.X.Foot (lay P f fr a0) m a'.mem m' b'.mem) (R : X64Leaf.MemRel (lay P f fr a0) (P.body f) m' b'.mem) (hfs : b'.fs = a0.fs)
    (h : Close P fr a0 b b') : Kept P M f m0 a0 m' b :=
  S.kept.seg H.ok H.inned H.enter.low H.enter.high H.room S.near F R h hfs H.enter.block

theorem Scene.leave {φ : Frame} {m m' : Mem} {a b b' : X64.State} {v : Option Val} (K : Kept P M f m0 a0 m' b) (h : Close P fr a0 b b')
    (x : X64Leaf.ExitAtX64 X64.Reg.rax M' f (lay P f fr a0) (P.body f) (full P fr a0 a0) v m' b')
    (hhead : M'.head? f = M.head? f) : Leaf.X.Leave P M f m0 a0 v m' b := by
  obtain ⟨b0, S⟩ := form_of H.good.head
  have ha := H.abi
  obtain ⟨e1, e2, _, _⟩ := Leaf.X.cut_same h
  obtain ⟨r, h1, h2⟩ := Leaf.X.ret_of (fr := fr) (c := P.body f) (own := ownOf fr) H.ok H.enter
  refine ⟨by rw [h1, e2, x.pc, h2], ?_, fun r hr => by rw [e1]; exact x.regs r hr, K.mem, K.live, K.slots, K.maps, ?_, K.kept, K.fs, K.thread⟩
  · show b.gprs X64.Reg.rsp = _
    rw [e1]; exact x.sp
  · obtain ⟨h, h3, h4⟩ := x.value
    rw [hhead, S.head] at h3
    cases h3
    refine ⟨hd, S.head, ?_⟩
    rw [H.tab] at h4
    cases hr : hd.ret with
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
        have h5 : (P.abi f).ret = [X64.Reg.rax] := by rw [ha]; unfold callAbi; rw [hr]; rfl
        have h6 : (P.abi f).out = none := by rw [ha]; rfl
        dsimp only
        rw [h6, h5]
        exact (held_scalar (S.scalarRet t hr)).mpr ⟨_, rfl, by rw [e1]; exact h4⟩

omit H in
abbrev ctx (cfg : CheckConfig) (W : Ir.World) (P : Prog X64.Reg) (M' : Module) (hint1 : FnHint) (f : FnId)
    (blocks : Array Block) (fr : X64Leaf.Frame) (cuts : List CutSpec) (a0 : X64.State) : Ctx :=
  ⟨cfg, W, M', f, P.body f, hint1, P.tenv, lay P f fr a0, full P fr a0 a0, cuts, blocks, X64.Reg.rax, !P.loops f⟩

theorem Scene.leafOk (W : Ir.World) {hint2 : FnHint} {cuts2 : List CutSpec}
    (h : X64Leaf.resolveCuts M' (P.body f) hint2 P.tenv f (areaOf hd) = .ok (fr, cuts2)) : LeafOk (ctx cfg W P M' hint2 f blocks fr cuts2 a0) := by
  refine ⟨H.good.body, H.good.ops, by show X64Leaf.resolveCuts _ _ _ _ _ fr.inn = _; rw [H.inn]; exact h, H.layout, fun hl => ?_, rfl⟩
  obtain ⟨r, h1, h2⟩ := Leaf.X.ret_of (fr := fr) (c := P.body f) (own := ownOf fr) H.ok H.enter
  show (P.body f).inBounds (X64Leaf.retAddr _ _) 1 = false
  rw [h2]
  refine H.enter.back ?_ r h1
  have hl : (!P.loops f) = true := hl
  simpa using hl

theorem Scene.turn (hb : LeafBody M' f) (hz : LoadsSized M' f) (hb1 : LeafBody M1 f) : ∀ (k : Nat) {K : CutSpec} {φ φ1 : Frame} {m : Mem}
    {a a' : X64.State} {s0 : Ir.State} {a1 : X64.State}, cs.size - K.blk < k → K ∈ cuts → sited src K.blk = false →
    Spot W P M M' f n bs cs src fr m0 a0 K φ φ1 m a a' → Ir.Runs W M s0 [] ⟨[φ], m⟩ → Reach (contract P M) a1 a →
    Turn (contract P M) W M calls f args m0 a0 (Rel W P M M' f n bs cs src fr cuts m0 a0) s0 a1
  | 0, _, _, _, _, _, _, _, _, h, _, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, K, φ, φ1, m, a, a', s0, a1, hk, hK, hs, S, hr, hm => by
    obtain ⟨hint2, cuts2, hfound, hK2, hsub, hB⟩ : ∃ hint2 cuts2, X64Leaf.resolveCuts M' (P.body f) hint2 P.tenv f (areaOf hd) = .ok (fr, cuts2) ∧
        K ∈ cuts2 ∧ (∀ q ∈ cuts2, q ∈ cuts) ∧ BlockOk (ctx cfg W P M' hint2 f blocks fr cuts2 a0) K := by
      have h := H.good.each K hK
      unfold checkCut at h
      rw [ite_eq_right (by rw [hs]; decide)] at h
      exact plain_ok h H.good.found hK
    have hX := H.leafOk W hfound
    obtain ⟨xs, cs', G, J⟩ := Leaf.Live.mapped_of_close (X64Leaf.close_live H.good.close)
    have hfall : ∀ {b : X64.State}, (Reach (contract P M) a0 b ∨ P.lo + ownOf fr ≤ (sp a0).toNat) →
        Falls P.InGuard (Lack P (sp a0).toNat (ownOf fr)) b →
        Turn (contract P M) W M calls f args m0 a0 (Rel W P M M' f n bs cs src fr cuts m0 a0) s0 a1 := by
      intro b h1 h2
      obtain ⟨d, h3, h4, h5⟩ := H.fall h1 h2
      exact .tight d h3 h4 h5
    have hafter : ∀ {k : Nat} {b : X64.State}, Path k a b → (Reach (contract P M) a0 b ∨ P.lo + ownOf fr ≤ (sp a0).toNat) :=
      fun h => S.since.imp_left fun h1 => h1.trans (Leaf.X.reach_of h)
    have hends : ∀ {e : Ir.End}, Ir.Ends W M' ⟨[φ1], m⟩ [] e → Ir.Ends W M s0 [] e := fun h =>
      (Leaf.Split.ends_same H.good.split hb1 (J.endsBack (.refl _) h) S.same).pre hr
    cases Leaf.X.seg_run hX (cs := K) hK2 hB S.cut hb hz with
    | wrong h =>
      obtain ⟨w, h⟩ := h
      exact .wrong w a1 (hends h) (.here _)
    | ret v m' b' he hstop hx hf =>
      obtain ⟨j, hj⟩ := hstop
      rcases S.near.path (Leaf.X.path_of hj) with h1 | ⟨b, h1, h2⟩
      · exact hfall S.since h1
      exact .ret v m' b (hends he) (hm.trans (Leaf.X.reach_of h1))
        (H.leave (φ := φ) (m := m) (a := a) (H.ends S hf hx.mem hx.fs h2) h2 hx ((head_same J f).trans H.good.headSame))
    | trap q st m' b' t he hstop ht hx hf =>
      obtain ⟨j, hj⟩ := hstop
      rcases S.near.path (Leaf.X.path_of hj) with h1 | ⟨b, h1, h2⟩
      · exact hfall S.since h1
      unfold X64Leaf.runTrapStub at ht
      split at ht
      · split at ht
        · rename_i s hs
          cases ht
          have e : s = b' := Leaf.X.fault_state hs
          subst e
          rcases h2.ud2 hs with h7 | h7
          · exact hfall S.since (h7.after h1)
          have K2 := H.ends S hf hx.mem hx.fs h2
          have h9 : P.tenv.siteAt b.rip = some (q, st) := by rw [(Leaf.X.cut_same h2).2.1]; exact hx.place
          exact .trap q st m' b (hends he) (hm.trans (Leaf.X.reach_of h1)) ⟨K2.mem.code, K2.mem.agree, .inl ⟨h7, h9⟩⟩
            fun h10 h11 => H.ok.named b.rip (h9.trans (by rw [h10, h11]))
        · cases ht
      · split at ht
        · rename_i s hs
          split at ht
          · cases ht
            rcases h2.path (Leaf.X.path_of_run hs) with h7 | ⟨d, h7, h8⟩
            · exact hfall S.since (h7.after h1)
            obtain ⟨i, h9⟩ := h1.trans h7
            obtain ⟨e1, e2, _, _⟩ := Leaf.X.cut_same h8
            have K2 := H.ends S hf hx.mem hx.fs h8
            obtain ⟨p1, p2, p3, _, _⟩ := hx.place
            refine .trap q st m' d (hends he) (hm.trans (Leaf.X.reach_of h9))
              ⟨K2.mem.code, K2.mem.agree, .inr ⟨by rw [e2]; exact p1, by rw [e1]; exact p2, by rw [e1]; exact p3⟩⟩ ?_
            obtain ⟨n, h10, _⟩ := p3
            intro _ h11
            rw [h11] at h10
            cases h10
          · cases ht
        · cases ht
      · cases ht
    | go K' t b' j hin hplus hj hrun hcr hf =>
      have hin := hsub K' hin
      rcases S.near.path (Leaf.X.path_of hrun) with h1 | ⟨b, h1, h2⟩
      · exact hfall S.since h1
      obtain ⟨t1, h3, h4⟩ := plus_back J hplus
      obtain ⟨e, he, _⟩ := hcr.frame
      obtain ⟨tf, tm⟩ := t
      dsimp only at he
      subst he
      obtain ⟨ψ, rfl, h5⟩ := frEq_of h4
      obtain ⟨φ2, φ3, m2, h6, h7, h8, h9⟩ := Leaf.Split.plus_same H.good.split hb1 h3 S.same
      cases h6
      have K2 := H.ends S hf hcr.mem hcr.fs h2
      have S2 : Spot W P M M' f n bs cs src fr m0 a0 K' φ2 _ tm b b' := ⟨Leaf.CallX.Same.move h7 h5, hcr, h2, K2, hafter h1⟩
      cases hs2 : sited src K'.blk with
      | true => exact H.site hin hs2 S2 (hr.append h8) (hm.trans (Leaf.X.reach_of h1))
      | false =>
        cases j with
        | zero =>
          have hlt : @LT.lt Nat _ K.blk K'.blk := hj.resolve_left (Nat.lt_irrefl 0)
          have hsz : @LT.lt Nat _ K.blk cs.size := by
            obtain ⟨C, hC, _⟩ := S.same.at_
            obtain ⟨e, he, _⟩ := S.cut.frame
            cases he
            exact Leaf.Split.lt_of_get hC
          exact Scene.turn hb hz hb1 k (by omega) hin hs2 S2 (hr.append h8) (hm.trans (Leaf.X.reach_of h1))
        | succ j =>
          refine .go _ b ((h9 ?_).pre hr) (.pre hm ?_) (.spot K' φ2 _ tm b b b' hin hs2 (.here _) S2)
          · rw [← h5.blk]; exact hs2
          · cases h1 with
            | more h1 h2 => exact .inl ⟨_, h1, Leaf.X.reach_of h2⟩

theorem Scene.first (W : Ir.World) : ∃ s0, Ir.start M ⟨false, [], fun _ => 0⟩ f args m0 = some s0 ∧
    ∃ K ∈ cuts, K.blk = 0 ∧ ∃ φ, s0 = ⟨[φ], m0⟩ ∧ ∃ φ1, Spot W P M M' f n bs cs src fr m0 a0 K φ φ1 m0 a0 (full P fr a0 a0) := by
  obtain ⟨b0, S⟩ := form_of H.good.head
  obtain ⟨h, b, h1, h2, _, _, _, h3⟩ := H.enter.head
  rw [S.head] at h1; cases h1
  rw [S.block] at h2; cases h2
  have hlen := congrArg List.length S.params
  rw [List.length_map] at hlen
  have hcnt := h3.1
  have hstart : Ir.start M ⟨false, [], fun _ => 0⟩ f args m0 = some ⟨[⟨f, 0, 0, Ir.bind b0.params args ∅, [], .none⟩], m0⟩ := by
    unfold Ir.start Ir.enter
    rw [S.block]
    dsimp only
    rw [ite_eq_right (by omega), S.slots]
    rfl
  obtain ⟨xs, cs', G, J⟩ := Leaf.Live.mapped_of_close (X64Leaf.close_live H.good.close)
  have R := X64Leaf.Sim.Cut.resolved H.good.found
  obtain ⟨blocks', b1, hbody, hb1, hnd, hin⟩ := R.entry
  have h0 : bs[0]? = some b0 := by rw [← H.good.split.old]; exact S.block
  obtain ⟨p1, C, p2, p3⟩ := H.good.split.ok.base 0 b0 h0
  have hp : b1.params = b0.params := by
    rcases J.entry f with ⟨h4, _⟩ | ⟨x, y, h4, h5, h6, _⟩
    · rw [H.good.split.new, p2] at h4; cases h4
    · rw [H.good.split.new, p2] at h4; cases h4
      unfold Ir.Module.block? at h5
      rw [hbody, Option.bind_some, hb1] at h5
      cases h5
      rw [h6, p3]
  have ha := H.abi
  have K := Leaf.X.Kept.start H.enter
  have hrel := Kept.rel H.ok H.inned H.enter.low H.enter.high H.room H.inside H.enter.block K
  refine ⟨_, hstart, _, hin, rfl, _, rfl, ⟨f, 0, 0, Ir.bind b0.params args ∅, [], .none⟩,
    ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl, C, p2, ?_⟩, ⟨H.layout, ⟨_, rfl, ?_⟩, fun _ _ _ h => (nomatch h), H.enter.pc, hrel, fun _ => ?_, fun h => absurd rfl h, rfl⟩,
    H.close_ a0 (.inl H.enter.mem), K, .inl (.here _)⟩
  · show match (src[0]? : Option Piece) with | some (.part b i) => _ | some (.site b i) => _ | none => False
    rw [p1]
    exact ⟨rfl, rfl, Nat.zero_le _⟩
  · obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ := H.nums
    have ht : P.top f (sp a0).toNat = (sp a0).toNat + 8 + (P.abi f).stack := rfl
    have hhi := H.enter.high
    have hinn := H.inned
    have hget : ∀ (k : Nat) (p : Vid × Ty), b0.params[k]? = some p → ∃ v w, args[k]? = some v ∧
        (Ir.bind b0.params args ∅)[p.1]? = some v ∧ Leaf.X.place a0 (argLoc k) = some w ∧ ValRep M.tab.types p.2 v w := by
      intro k p hk1
      have hty : hd.params[k]? = some p.2 := by rw [← S.params, List.getElem?_map, hk1]; rfl
      have hkl : k < hd.params.length := (List.getElem?_eq_some_iff.mp hty).1
      have hlt : k < args.length := by omega
      have hv : args[k]? = some args[k] := List.getElem?_eq_getElem hlt
      have h4 : (P.abi f).args[k]? = some [argLoc k] := by rw [ha]; exact args_at hkl
      obtain ⟨w, h5, h6⟩ := (held_scalar (S.scalar _ (List.mem_of_getElem? hty))).mp (h3.2.2 k _ _ _ hty hv h4)
      exact ⟨_, w, hv, X64Leaf.Sim.Cut.bind_get _ _ _ k _ _ (hp ▸ hnd) hk1 hv, h5, h6⟩
    intro bd hbd
    rcases List.mem_append.mp hbd with hbd | hbd
    · simp only [X64Leaf.Cuts.entryBinds] at hbd
      obtain ⟨⟨pr, k⟩, hpr, hbd⟩ := List.mem_filterMap.mp hbd
      have hk1 : b1.params[k]? = some pr := by simpa using List.mem_zipIdx_iff_getElem?.mp hpr
      dsimp only at hbd
      rw [X64Leaf.argPlace_plain H.good.clean] at hbd
      cases hk2 : X64Leaf.argRegs[k]? with
      | none => rw [hk2] at hbd; cases hbd
      | some r =>
        rw [hk2] at hbd
        cases hbd
        rw [hp] at hk1
        obtain ⟨v, w, _, h4, h5, h6⟩ := hget k _ hk1
        unfold argLoc at h5
        rw [hk2] at h5
        cases h5
        exact ⟨v, _, h4, rfl, by rw [H.tab]; exact h6⟩
    · unfold X64Leaf.Cuts.stackBinds at hbd
      obtain ⟨k, hk, hbd⟩ := List.mem_filterMap.mp hbd
      obtain ⟨pr, hk1, rfl⟩ := Option.map_eq_some_iff.mp hbd
      rw [hp] at hk1
      obtain ⟨v, w, h7, h4, h5, h6⟩ := hget _ _ hk1
      have hkl : argRegs.length + k < hd.params.length := by
        have := (List.getElem?_eq_some_iff.mp h7).1
        omega
      have hoff : 8 * k + 8 ≤ fr.inn := by rw [H.inn]; unfold areaOf; omega
      have h8 : argLoc (argRegs.length + k) = .mem (8 * k) := by
        unfold argLoc
        rw [List.getElem?_eq_none (Nat.le_add_right _ _)]
        dsimp only
        rw [Nat.add_sub_cancel_left]
      rw [h8] at h5
      refine ⟨v, w, h4, ?_, by rw [H.tab]; exact h6⟩
      show X64.load64 (fill P (sp a0).toNat (ownOf fr) a0.mem) ((lay P f fr a0).at (X64Leaf.Frame.arg (8 * k))) = some w
      have h9 : (sp a0 + BitVec.ofNat 64 (8 + 8 * k)).toNat = (sp a0).toNat + (8 + 8 * k) := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      rw [at_up, ← Leaf.X.lack_load (P := P) (s := (sp a0).toNat) (own := ownOf fr) (g := a0.mem)
        (g' := fill P (sp a0).toNat (ownOf fr) a0.mem) (fun x hx => (ite_eq_right hx).symm) (by omega) (by omega)]
      exact h5
  · exact ⟨rfl, X64Leaf.Sim.Cut.ret_there H.layout hrel.frame, fun _ _ => rfl⟩

end Sim

theorem calls_sim {cfg : CheckConfig} (W : Ir.World) {P : Prog X64.Reg} {M : Module} {hint : FnHint} {who : FnId → Option Callee}
    {f : FnId} {info : Info} {calls : FnId → List FnId} (hP : P.Ok) (hck : checkCallsX64 cfg M (P.body f) hint P.tenv who f = .ok info)
    (hin : Inside (P.body f) P.code) (h16 : P.lo % 16 = 0) (hg : 4120 + info.out ≤ P.guard)
    (habi : ∀ h, M.head? f = some h → P.abi f = callAbi h)
    (hcallee : ∀ g ∈ info.calls, (∀ h, M.head? g = some h → P.abi g = callAbi h) ∧
      ∀ d, who g = some d → (P.body g).base = d.base ∧ (P.body g).size = d.size)
    (hloop : f ∈ info.calls → P.loops f = true) (hsize : P.size f = info.size) (hown : P.own f = info.own)
    (hcalls : ∀ g ∈ info.calls, g ∈ calls f) {args : List Val} {m0 : Mem} {a0 : X64.State} (E : Enter P M f args m0 a0) :
    ∃ R, FnSim (contract P M) W M calls f args m0 a0 R := by
  obtain ⟨M1, M', n, bs, cs, blocks, src, fr, cuts, hd, hint1, ats, G⟩ := calls_good hck
  obtain ⟨hfe, hfr, _, hal, hcl⟩ := X64Leaf.goals.cut.frame _ _ _ _ _ _ _ _ G.found
  have hfit : (P.body f).base.toNat + (P.body f).size ≤ 2 ^ 64 := by have := hin.high; have := hP.fits; omega
  have h24 : P.own f = 24 + fr.locals := hown.trans G.own
  obtain ⟨b0, S⟩ := form_of G.head
  have hinn : fr.inn = areaOf hd := by rw [hfe]
  have ha := habi hd S.head
  have hlow := E.low
  have h1 := (X64Leaf.frame_ok_locals hfr).1
  by_cases ho : P.lo + ownOf fr + info.out + 16 ≤ (sp a0).toNat + P.guard
  case neg =>
    unfold ownOf at ho
    have h4 : 4096 ≤ fr.locals := by omega
    rcases Leaf.X.climbed hP (fun _ => hin.loaded hP.fits) (hcl h4) E with h | ⟨b, h2, h3⟩
    · omega
    refine ⟨fun _ a => a = a0, ⟨⟨false, [], fun _ => 0⟩, ⟨[⟨f, 0, 0, Ir.bind b0.params args ∅, [], .none⟩], m0⟩, ?_, rfl⟩, ?_⟩
    · obtain ⟨h, b, h4, h5, _, _, _, h6⟩ := E.head
      rw [S.head] at h4; cases h4
      have hlen := congrArg List.length S.params
      rw [List.length_map] at hlen
      have hcnt := h6.1
      unfold Ir.start Ir.enter
      rw [S.block]
      dsimp only
      rw [ite_eq_right (by omega), S.slots]
      rfl
    · rintro s a rfl
      refine .tight b ?_ h2 h3
      show (sp a).toNat - P.lo < P.own f
      omega
  have hroom : P.lo + ownOf fr + 16 ≤ (sp a0).toNat + P.guard := by omega
  have H : Scene P M M1 M' cfg hint who f info n bs cs blocks src fr cuts args m0 a0 calls hd hint1 ats :=
    ⟨hP, G, E, hin, h16, ha, hinn, hcallee, hloop, hsize, hown, hcalls, hroom, ho,
      Leaf.X.layout_ok hP (by rw [ha, hinn]; exact Nat.le_refl _) E.low E.high hroom hin hal E.align hfr⟩
  have hb : LeafBody M' f := by
    intro bi b hb
    refine A64Leaf.checkLeafBodyOps_leaf G.ops bi b ?_
    unfold Ir.Module.block? at hb
    rw [G.body] at hb
    exact hb
  have hz : LoadsSized M' f := A64Leaf.loadsSized_sound G.body (A64Leaf.checkLeafBodyOps_sized G.ops)
  have hb1 : LeafBody M1 f := by
    obtain ⟨xs, cs', J, J'⟩ := Leaf.Live.mapped_of_close (X64Leaf.close_live G.close)
    intro bi b h
    have hi := J'.insts f bi
    rw [h] at hi
    cases h' : M'.block? f bi with
    | none => rw [h'] at hi; cases hi
    | some b' =>
      rw [h'] at hi
      exact Option.some.inj hi ▸ hb bi b' h'
  obtain ⟨s0, h1, K, hK, hK0, φ, rfl, φ1, S1⟩ := H.first W
  refine ⟨Rel W P M M' f n bs cs src fr cuts m0 a0, ⟨⟨_, _, h1, .spot K φ φ1 m0 a0 a0 _ hK ?_ (.here _) S1⟩, ?_⟩⟩
  · have h0 : bs[0]? = some b0 := by rw [← G.split.old]; exact S.block
    unfold sited
    rw [hK0, (G.split.ok.base 0 b0 h0).1]
    rfl
  · intro s a h
    cases h with
    | wrong _ _ h =>
      obtain ⟨w, h⟩ := h
      exact .wrong w a h (.here _)
    | spot K φ φ1 m a1 a a' hK hs hm S => exact H.turn hb hz hb1 _ (Nat.lt_succ_self _) hK hs S (.here _) hm

theorem calls_goal {cfg : CheckConfig} {W : Ir.World} {P : Prog X64.Reg} {M : Module} {hint : FnHint} {who : FnId → Option Callee}
    {f : FnId} {info : Info} {calls : FnId → List FnId} (hP : P.Ok) (hck : checkCallsX64 cfg M (P.body f) hint P.tenv who f = .ok info)
    (hin : Inside (P.body f) P.code) (h16 : P.lo % 16 = 0) (hg : 4120 + info.out ≤ P.guard)
    (habi : ∀ h, M.head? f = some h → P.abi f = callAbi h)
    (hcallee : ∀ g ∈ info.calls, (∀ h, M.head? g = some h → P.abi g = callAbi h) ∧
      ∀ d, who g = some d → (P.body g).base = d.base ∧ (P.body g).size = d.size)
    (hloop : f ∈ info.calls → P.loops f = true) (hsize : P.size f = info.size) (hown : P.own f = info.own)
    (hcalls : ∀ g ∈ info.calls, g ∈ calls f) : FnGoal (contract P M) W M calls f :=
  fn_goal fun _ _ _ E => calls_sim W hP hck hin h16 hg habi hcallee hloop hsize hown hcalls E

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

end Leaf.CallX

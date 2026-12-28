import X64Leaf.Agg
import X64Leaf.Sound
import X64Leaf.Footprint
import Leaf.SlotSeat

set_option autoImplicit false

namespace X64Leaf.Agg

open A64Leaf (Code TrapEnv CheckConfig ValRep IrEndsInit IrForeverInit initLeafIrState)
open Leaf (Loc Abi Held ArgsHeld)
open Leaf.Agg (tameFn Cfg splitFn plain abiFrom retLen flatOf shapeOf Made made_of piecesAll pieces EndIn regRead argLocs)
open Leaf.Seat (wordsOf held_more flat_len)
open Sim (ReachesAt)

structure AggEntry (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (args : List Ir.Val) (m0 : Ir.Mem)
    (a0 : X64.State) : Prop where
  head : ∃ h b0, M.head? f = some h ∧ M.block? f 0 = some b0 ∧ b0.params.map Prod.snd = h.params ∧
    ArgsHeld (regRead a0.gprs) M.tab.types h.params args (abiOf M f).args
  layout : L.Ok c
  mem : MemRel L c m0 a0.mem
  pc : a0.rip = c.base
  sp : a0.gprs X64.Reg.rsp = L.entrySp
  retOut : c.inBounds (retAddr L a0) 1 = false
  fs : a0.fs = L.thread

def spotSrcs (hls : A64Leaf.Holes) (w : Nat) : List (X64.Reg ⊕ Nat) := (argRegs.take w).map .inl ++ hls.map fun h => .inr h.1

def spotRead (L : Layout) (a0 : X64.State) : X64.Reg ⊕ Nat → BitVec 64
  | .inl r => a0.gprs r
  | .inr off => L.at (L.frame.low + (off : Int))

structure SpotEntry (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (args : List Ir.Val) (m0 : Ir.Mem)
    (a0 : X64.State) : Prop where
  head : ∃ h b0, M.head? f = some h ∧ M.block? f 0 = some b0 ∧ b0.params.map Prod.snd = h.params ∧
    ArgsHeld (regRead (spotRead L a0)) M.tab.types h.params args (argLocs M.tab.types
      (spotSrcs L.frame.holes (wordsOf M.tab.types h.params - L.frame.holes.length)) h.params)
  layout : L.Ok c
  mem : MemRel L c m0 a0.mem
  pc : a0.rip = c.base
  sp : a0.gprs X64.Reg.rsp = L.entrySp
  retOut : c.inBounds (retAddr L a0) 1 = false
  fs : a0.fs = L.thread

structure AggExit (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (a0 : X64.State) (v : Option Ir.Val) (m : Ir.Mem)
    (a : X64.State) : Prop where
  pc : a.rip = retAddr L a0
  sp : a.gprs X64.Reg.rsp = a0.gprs X64.Reg.rsp + 8#64
  regs : ∀ r ∈ calleeSaved, a.gprs r = a0.gprs r
  mem : MemRel L c m a.mem
  fs : a.fs = L.thread
  value : ∃ h : Ir.Head, M.head? f = some h ∧
    match h.ret, v with
    | none, none => True
    | some t, some v => Leaf.Held (regRead a.gprs) M.tab.types t v ((abiOf M f).ret.map .reg)
    | _, _ => False

def AggReached (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (tenv : TrapEnv) (a0 : X64.State) : Ir.End → Prop
  | .ret v m => ∃ a', ReachStop (leafStop c tenv (retAddr L a0)) a0 a' ∧ AggExit M f L c a0 v m a'
  | .trap k site m => Sim.ReachTrap L c tenv a0 a0 k site m
  | .wrong _ => True

theorem abi_plain {M : Ir.Module} {f : Ir.FnId} {h : Ir.Head} (hh : M.head? f = some h) (hp : plain M.tab.types h = true) :
    abiOf M f = abiFrom argRegs retRegs M f := by
  unfold abiOf
  rw [hh]
  dsimp only
  rw [Leaf.Agg.not_hidden hp]
  rfl

theorem AggEntry.spot {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}
    (hE : AggEntry M f L c args m0 a0) (hh : L.frame.holes = [])
    (hp : ∀ hd, M.head? f = some hd → plain M.tab.types hd = true) : SpotEntry M f L c args m0 a0 := by
  obtain ⟨hd, b0, h1, h2, h3, h4⟩ := hE.head
  have hpl := hp hd h1
  have habi : (abiOf M f).args = argLocs M.tab.types argRegs hd.params := by
    rw [abi_plain h1 hpl]
    unfold abiFrom
    rw [h1]
  rw [habi] at h4
  simp only [plain, Bool.and_eq_true, List.all_eq_true] at hpl
  have h15 := held_more (g' := spotRead L a0) (i := .inl) (fun _ => rfl) (ps := []) (as := []) (tail := [])
    ⟨rfl, rfl, fun _ _ _ _ h => by cases h⟩ h4 hpl.1
  rw [List.append_nil, List.append_nil, List.append_nil] at h15
  refine ⟨⟨hd, b0, h1, h2, h3, ?_⟩, hE.layout, hE.mem, hE.pc, hE.sp, hE.retOut, hE.fs⟩
  unfold spotSrcs
  rw [hh, List.map_nil, List.append_nil, List.length_nil, Nat.sub_zero]
  exact h15

theorem src_word {L : Layout} {a0 : X64.State} {n k : Nat} {r : X64.Reg ⊕ Nat} {w : BitVec 64} (hk : k < n)
    (hn : n ≤ (spotSrcs L.frame.holes (n - L.frame.holes.length)).length)
    (h : (spotSrcs L.frame.holes (n - L.frame.holes.length))[k]? = some r) (hw : L.argWord a0 n k = some w) :
    spotRead L a0 r = w := by
  have h8 : argRegs.length = 6 := rfl
  unfold spotSrcs at hn h
  rw [List.length_append, List.length_map, List.length_map, List.length_take, h8] at hn
  have h9 : ((argRegs.take (n - L.frame.holes.length)).map (Sum.inl (β := Nat))).length = n - L.frame.holes.length := by
    rw [List.length_map, List.length_take, h8]
    omega
  unfold Layout.argWord Frame.argHole A64Leaf.argHole at hw
  rw [show (A64Leaf.FrameMode.leafFrame (16 + L.frame.locals) L.frame.holes).holes = L.frame.holes from rfl] at hw
  by_cases c1 : n - L.frame.holes.length ≤ k
  · rw [List.getElem?_append_right (by omega), h9, List.getElem?_map] at h
    rw [ite_eq_left c1] at hw
    cases hx : L.frame.holes[k - (n - L.frame.holes.length)]? with
    | none => rw [hx] at h; cases h
    | some p => rw [hx] at h hw; cases h; cases hw; rfl
  · rw [List.getElem?_append_left (by omega), List.getElem?_map, List.getElem?_take_of_lt (by omega)] at h
    rw [ite_eq_right c1] at hw
    dsimp only at hw
    cases hx : argRegs[k]? with
    | none => rw [hx] at h; cases h
    | some p => rw [hx] at h hw; cases h; cases hw; rfl

theorem tryHints_ok {check : A64Leaf.FnHint → Except Refusal Unit} : ∀ {hs : List A64Leaf.FnHint},
    tryHints check hs = .ok () → ∃ h ∈ hs, check h = .ok ()
  | [], h => by cases h
  | [h], hc => ⟨h, List.mem_cons_self, hc⟩
  | h :: g :: hs, hc => by
    simp only [tryHints] at hc
    split at hc
    · rename_i hk; exact ⟨h, List.mem_cons_self, hk⟩
    · split at hc
      · obtain ⟨x, hx, hk⟩ := tryHints_ok hc
        exact ⟨x, List.mem_cons_of_mem _ hx, hk⟩
      · cases hc

theorem hints_frame {C : Cfg} {M : Ir.Module} {hint : A64Leaf.FnHint} {f : Ir.FnId} {h : A64Leaf.FnHint}
    (hm : h ∈ hintsFor C M hint f) : frameOfHint h = frameOfHint hint := by
  simp only [hintsFor, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> rfl

theorem word_ok {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    {w : Nat} {r : X64.Reg} (h : checkWord cfg M c hint tenv f w r = .ok ()) :
    ∃ C M' hint', splitFn M f w = some (C, M') ∧ frameOfHint hint' = frameOfHint hint ∧ checkHead M' f hint.frame.holes.length = .ok () ∧
      checkClosedAtX64 r cfg M' c hint' tenv f = .ok () := by
  unfold checkWord at h
  split at h
  · cases h
  · rename_i C M' hs
    split at h
    · cases h
    · rename_i hh
      obtain ⟨x, hx, hk⟩ := tryHints_ok h
      exact ⟨C, M', x, hs, hints_frame hx, hh, hk⟩

theorem words_ok {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv} {f : Ir.FnId} :
    ∀ {rs : List X64.Reg} {w : Nat}, checkWords cfg M c hint tenv f w rs = .ok () → ∀ (k : Nat) (r : X64.Reg),
      rs[k]? = some r → checkWord cfg M c hint tenv f (w + k) r = .ok ()
  | [], _, _, _, _, h => by cases h
  | x :: rs, w, h, k, r, hr => by
    simp only [checkWords] at h
    split at h
    · cases h
    · rename_i hk
      cases k with
      | zero => cases hr; exact hk
      | succ k => rw [Nat.add_comm k 1, ← Nat.add_assoc]; exact words_ok h k r hr

theorem word_entry {W : Ir.World} {M M1 M' : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {args : List Ir.Val}
    {m0 : Ir.Mem} {a0 : X64.State} {C : Cfg} {w : Nat} {h : Ir.Head} {bs bs' : List Ir.Block} {hd' : Ir.Head}
    {b0' : Ir.Block} (hE : SpotEntry M f L c args m0 a0) (hC : Leaf.Live.Closed W M M1 f)
    (hp : ∀ hd, M.head? f = some hd → plain M.tab.types hd = true) (H : Made C M1 M' f w h bs bs')
    (hS : Shape M' f L.frame.holes.length hd' b0') :
    ∃ ss ws b1, M1.block? f 0 = some b1 ∧ C.shapes[0]? = some ss ∧ args.length = b1.params.length ∧
      piecesAll ss args = some ws ∧ EntryRelX64 M' f L c ws m0 a0 := by
  obtain ⟨hd, b0, h1, h2, h3, h4⟩ := hE.head
  obtain ⟨b1, hb1, hpar, _⟩ := hC.first b0 h2
  have hbs := hb1
  rw [H.split.old] at hbs
  obtain ⟨ss, hs1, hs2⟩ := Leaf.Agg.all_at H.shapes 0 b1 hbs
  rw [Leaf.Agg.all_map (f := shapeOf M1.tab.types 6) (g := Prod.snd), hpar, h3, hC.tab] at hs2
  have hk := H.split.kit
  rw [hC.tab] at hk
  have hpl := hp hd h1
  simp only [plain, Bool.and_eq_true, List.all_eq_true] at hpl
  obtain ⟨ws, hw1, hw2, hw3⟩ := Leaf.Agg.args_words (C := C) (g := spotRead L a0) hk h4 hs2 hpl.1
  have hlen : args.length = b1.params.length := by
    rw [← h4.1, ← h3, hpar, List.length_map]
  obtain ⟨s, b', b2, g1, g3, g2, _, _, g4⟩ := H.split.at hb1
  cases g1.symm.trans hs1
  obtain ⟨p1, p2, p3, _, is, E, ex, p4, p5, p6, p7⟩ := Leaf.Agg.block_parts g3
  have p6 := (g4 (.inl H.out)).trans p6
  obtain rfl : b2 = b0' := Option.some.inj (g2.symm.trans hS.block)
  have hpt : hd'.params = ss.flatMap (·.types C) := by
    rw [← hS.params, p6]
    exact Leaf.Agg.params_types C p1
  have hwl : hd'.params.length = ws.length := by
    rw [← hS.params, List.length_map, p6, Leaf.Agg.params_len C p1 hw1]
  refine ⟨ss, ws, b1, hb1, hs1, hlen, hw1,
    ⟨⟨hd', b2, hS.entry hwl fun k t v x ht hv hx => ?_⟩, hE.layout, hE.mem, hE.pc, hE.sp, hE.retOut, hE.fs⟩⟩
  have hN : wordsOf M.tab.types hd.params = hd'.params.length := by rw [hpt]; exact (flat_len C hs2 hpl.1).symm
  rw [hN, hwl] at hw2 hw3
  rw [hwl] at hx
  have hkw : k < ws.length := (List.getElem?_eq_some_iff.mp hv).1
  obtain ⟨r, hr⟩ : ∃ r, (spotSrcs L.frame.holes (ws.length - L.frame.holes.length))[k]? = some r :=
    ⟨_, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hkw hw2)⟩
  rw [H.split.tab, hC.tab, ← src_word hkw hw2 hr hx]
  exact hw3 k t v r (by rw [← hpt]; exact ht) hv hr

theorem accepted_plain {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (h : checkPlain cfg M c hint tenv f = .ok ()) :
    ∃ hd M1, M.head? f = some hd ∧ plain M.tab.types hd = true ∧ closeFn M f = .ok M1 ∧ tameFn M f = true ∧
      ∀ (k : Nat) (r : X64.Reg), (retRegs.take (max 1 (retLen M.tab.types hd)))[k]? = some r →
        checkWord cfg M1 c hint tenv f k r = .ok () := by
  unfold checkPlain at h
  split at h
  · cases h
  · rename_i hd hh
    split at h
    · rename_i hp
      split at h
      · cases h
      · rename_i M1 hM
        simp only [Bool.and_eq_true] at hp
        refine ⟨hd, M1, hh, hp.1, hM, hp.2, fun k r hr => ?_⟩
        have := words_ok h k r hr
        rwa [Nat.zero_add] at this
    · cases h

theorem agg_plain {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (h : checkAgg cfg M c hint tenv f = .ok ()) : hint.frame.holes = [] ∧ checkPlain cfg M c hint tenv f = .ok () := by
  unfold checkAgg at h
  split at h
  · rename_i hk; exact ⟨List.isEmpty_iff.mp hk, h⟩
  · cases h

theorem accepted_words {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (h : checkAgg cfg M c hint tenv f = .ok ()) :
    ∃ hd M1, M.head? f = some hd ∧ plain M.tab.types hd = true ∧ closeFn M f = .ok M1 ∧ tameFn M f = true ∧
      ∀ (k : Nat) (r : X64.Reg), (retRegs.take (max 1 (retLen M.tab.types hd)))[k]? = some r →
        checkWord cfg M1 c hint tenv f k r = .ok () := accepted_plain (agg_plain h).2

structure WordRun (W : Ir.World) (M : Ir.Module) (c : Code) (tenv : TrapEnv) (f : Ir.FnId) (L : Layout) (args : List Ir.Val)
    (m0 : Ir.Mem) (a0 : X64.State) (M1 : Ir.Module) (w : Nat) (r : X64.Reg) (C : Cfg) (M' : Ir.Module) (h : Ir.Head)
    (bs bs' : List Ir.Block) : Prop where
  made : Made C M1 M' f w h bs bs'
  ends : ∀ x, IrEndsInit W M (initLeafIrState M f args m0) x → (∀ w, x ≠ .wrong w) →
    ∃ x', EndIn C x x' ∧ ReachesAt r M' f L c tenv a0 a0 x'
  forever : IrForeverInit W M (initLeafIrState M f args m0) → ForeverStop (leafStop c tenv (retAddr L a0)) a0

theorem word_run {cfg : CheckConfig} {W : Ir.World} {M M1 : Ir.Module} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv}
    {f : Ir.FnId} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State} (hL : L.frame = frameOfHint hint)
    (hE : SpotEntry M f L c args m0 a0) (hp : ∀ hd, M.head? f = some hd → plain M.tab.types hd = true)
    (hM : closeFn M f = .ok M1) {w : Nat} {r : X64.Reg} (h : checkWord cfg M1 c hint tenv f w r = .ok ()) :
    ∃ C M' h bs bs', WordRun W M c tenv f L args m0 a0 M1 w r C M' h bs bs' := by
  obtain ⟨C, M', hint', hs, hfr, hhd, hck⟩ := word_ok h
  obtain ⟨h1, bs, bs', H⟩ := made_of hs
  obtain ⟨hd', b0', hS⟩ := head_shape hhd
  have G := close_goal W M M1 f hM
  obtain ⟨ss, ws, b1, g1, g2, g3, g4, hE'⟩ := word_entry hE G hp H (by rw [hL]; exact hS)
  have hf : Leaf.Agg.Fits m0 := hE.mem.ok.fits
  refine ⟨C, M', h1, bs, bs', H, fun x hx hw => ?_, fun hx => ?_⟩
  · obtain ⟨x', e1, e2⟩ := Leaf.Agg.split_ends H g1 g2 g3 g4 hf (G.ends args m0 x hx) hw
    exact ⟨x', e2, Sim.closedAt_sound goals hck (hL.trans hfr.symm) hE' e1⟩
  · exact Sim.closedAt_forever goals hck (hL.trans hfr.symm) hE'
      (Leaf.Agg.split_forever H g1 g2 g3 g4 hf (G.forever args m0 hx))

theorem ret_len {T : Ir.Types} {h : Ir.Head} {t : Ir.Ty} (ht : h.ret = some t) (hf : (flatOf T t).isSome = true) :
    max 1 (retLen T h) = Leaf.Agg.lenOf T t ∧ retLen T h = Leaf.Agg.lenOf T t := by
  have h2 : retLen T h = Leaf.Agg.lenOf T t := by
    unfold retLen
    rw [ht]
    rfl
  rw [h2]
  unfold Leaf.Agg.lenOf
  rcases Leaf.Agg.flat_cases hf with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> exact ⟨rfl, rfl⟩

theorem reach_same {Stop : X64.State → Prop} {s a b : X64.State} (ha : ReachStop Stop s a) (hsa : Stop a)
    (hb : ReachStop Stop s b) (hsb : Stop b) : a = b := by
  obtain ⟨_, ha⟩ := ha
  obtain ⟨_, hb⟩ := hb
  exact ha.unique hsa hb hsb

theorem plain_sound {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv}
    {f : Ir.FnId} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State} {x : Ir.End}
    (hCheck : checkPlain cfg M c hint tenv f = .ok ()) (hL : L.frame = frameOfHint hint)
    (hE : SpotEntry M f L c args m0 a0) (hIr : IrEndsInit W M (initLeafIrState M f args m0) x) :
    AggReached M f L c tenv a0 x := by
  obtain ⟨hd, M1, hh, hpl, hM, _, hall⟩ := accepted_plain hCheck
  have hp : ∀ hd', M.head? f = some hd' → plain M.tab.types hd' = true := fun hd' h => by cases hh.symm.trans h; exact hpl
  have hC := close_goal W M M1 f hM
  have hfirst : (retRegs.take (max 1 (retLen M.tab.types hd)))[0]? = some X64.Reg.rax := by
    have : max 1 (retLen M.tab.types hd) = (max 1 (retLen M.tab.types hd) - 1) + 1 := by omega
    rw [this]; rfl
  obtain ⟨C, M', h, bs, bs', R⟩ := word_run (W := W) hL hE hp hM (hall 0 _ hfirst)
  have hret : Leaf.Agg.retShape M.tab.types hd = some C.ret := by
    have := R.made.ret
    have hh1 := R.made.head
    rw [hC.head, hh] at hh1
    cases hh1
    rw [← hC.tab]; exact this
  cases x with
  | wrong w => trivial
  | trap k st m =>
    obtain ⟨x', e1, e2⟩ := R.ends _ hIr nofun
    cases e1
    exact e2
  | ret v m =>
    obtain ⟨x', e1, e2⟩ := R.ends _ hIr nofun
    cases v with
    | none =>
      obtain ⟨rfl, hr⟩ := e1
      obtain ⟨a', hs, hx⟩ := e2
      refine ⟨a', hs, hx.pc, hx.sp, hx.regs, hx.mem, hx.fs, hd, hh, ?_⟩
      rw [hr] at hret
      unfold Leaf.Agg.retShape at hret
      split at hret
      · rename_i hn; rw [hn]; trivial
      · simp only [Option.map_eq_some_iff] at hret
        obtain ⟨_, _, h⟩ := hret
        cases h
    | some v =>
      obtain ⟨s, vs, y, hr, hpv, hy, rfl⟩ := e1
      obtain ⟨a', hs, hx⟩ := e2
      refine ⟨a', hs, hx.pc, hx.sp, hx.regs, hx.mem, hx.fs, hd, hh, ?_⟩
      rw [hr] at hret
      unfold Leaf.Agg.retShape at hret
      split at hret
      · cases hret
      · rename_i t ht
        simp only [Option.map_eq_some_iff] at hret
        obtain ⟨s', hsh, h⟩ := hret
        cases h
        rw [ht]
        dsimp only
        have hft : (flatOf M.tab.types t).isSome = true := by
          simp only [plain, Bool.and_eq_true, List.all_eq_true] at hpl
          exact hpl.2 t (by rw [ht]; exact List.mem_singleton_self t)
        obtain ⟨l1, l2⟩ := ret_len ht hft
        have habi : (abiOf M f).ret = retRegs.take (Leaf.Agg.lenOf M.tab.types t) := by
          rw [abi_plain hh hpl]
          unfold abiFrom
          rw [hh, ← l2]
        rw [habi]
        refine Leaf.Agg.ret_words (C := C) (by rw [← hC.tab]; exact R.made.split.kit) hft hsh hpv (Nat.le_refl 2)
          fun w t' y' r ht' hy' hr' => ?_
        rw [← l1] at hr'
        obtain ⟨C2, M2, h2, bs2, bs2', R2⟩ := word_run (W := W) hL hE hp hM (hall w r hr')
        obtain ⟨x2, f1, f2⟩ := R2.ends _ hIr nofun
        obtain ⟨s2, vs2, y2, q1, q2, q3, rfl⟩ := f1
        have hkit : C2.kit = C.kit := Option.some.inj (R2.made.kit.symm.trans R.made.kit)
        have hs2 : s2 = s := by
          have h3 := R2.made.ret
          have hh3 := R2.made.head
          rw [R.made.head] at hh3
          cases hh3
          rw [R.made.ret, hr, q1] at h3
          cases h3; rfl
        subst hs2
        cases hpv.symm.trans q2
        rw [R2.made.word] at q3
        cases hy'.symm.trans q3
        obtain ⟨a2, hst2, hx2⟩ := f2
        have hsame : a2 = a' := reach_same hst2 (.inl hx2.pc) hs (.inl hx.pc)
        subst hsame
        obtain ⟨hd2, q4, q5⟩ := hx2.value
        rw [R2.made.head'] at q4
        cases q4
        have hrt : (Leaf.Agg.headOf C2 h2 bs2').ret = some t' := by
          change C2.ret.bind (fun s => (s.types C2)[C2.word]?) = some t'
          rw [q1, R2.made.word, Option.bind_some, Leaf.Agg.types_kit hkit]
          exact ht'
        rw [hrt, R2.made.split.tab, hC.tab] at q5
        exact q5

theorem checkAgg_sound {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv}
    {f : Ir.FnId} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State} {x : Ir.End}
    (hCheck : checkAgg cfg M c hint tenv f = .ok ()) (hL : L.frame = frameOfHint hint)
    (hE : AggEntry M f L c args m0 a0) (hIr : IrEndsInit W M (initLeafIrState M f args m0) x) :
    AggReached M f L c tenv a0 x := by
  obtain ⟨hh, hk⟩ := agg_plain hCheck
  exact plain_sound hk hL (hE.spot (by rw [hL]; exact hh) fun hd h => by
    obtain ⟨hd', _, h1, h2, _⟩ := accepted_plain hk
    cases h1.symm.trans h
    exact h2) hIr

theorem plain_forever {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {c : Code} {hint : A64Leaf.FnHint}
    {tenv : TrapEnv} {f : Ir.FnId} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}
    (hCheck : checkPlain cfg M c hint tenv f = .ok ()) (hL : L.frame = frameOfHint hint)
    (hE : SpotEntry M f L c args m0 a0) (hIr : IrForeverInit W M (initLeafIrState M f args m0)) :
    ForeverStop (leafStop c tenv (retAddr L a0)) a0 := by
  obtain ⟨hd, M1, hh, hpl, hM, _, hall⟩ := accepted_plain hCheck
  have hp : ∀ hd', M.head? f = some hd' → plain M.tab.types hd' = true := fun hd' h => by cases hh.symm.trans h; exact hpl
  have hfirst : (retRegs.take (max 1 (retLen M.tab.types hd)))[0]? = some X64.Reg.rax := by
    have : max 1 (retLen M.tab.types hd) = (max 1 (retLen M.tab.types hd) - 1) + 1 := by omega
    rw [this]; rfl
  obtain ⟨C, M', h, bs, bs', R⟩ := word_run (W := W) hL hE hp hM (hall 0 _ hfirst)
  exact R.forever hIr

theorem checkAgg_forever {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {c : Code} {hint : A64Leaf.FnHint}
    {tenv : TrapEnv} {f : Ir.FnId} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}
    (hCheck : checkAgg cfg M c hint tenv f = .ok ()) (hL : L.frame = frameOfHint hint)
    (hE : AggEntry M f L c args m0 a0) (hIr : IrForeverInit W M (initLeafIrState M f args m0)) :
    ForeverStop (leafStop c tenv (retAddr L a0)) a0 := by
  obtain ⟨hh, hk⟩ := agg_plain hCheck
  exact plain_forever hk hL (hE.spot (by rw [hL]; exact hh) fun hd h => by
    obtain ⟨hd', _, h1, h2, _⟩ := accepted_plain hk
    cases h1.symm.trans h
    exact h2) hIr

theorem checkAll_ok {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (h : checkAll cfg M c hint tenv f = .ok ()) :
    checkBoth cfg M c hint tenv f = .ok () ∨ checkAgg cfg M c hint tenv f = .ok () ∨ checkOut cfg M c hint tenv f = .ok () := by
  unfold checkAll at h
  split at h
  · rename_i hk; exact .inl hk
  · split at h
    · cases h
    · split at h
      · rename_i hk; exact .inr (.inl hk)
      · split at h
        · rename_i hk; exact .inr (.inr hk)
        · cases h
        · cases h
      · cases h

end X64Leaf.Agg

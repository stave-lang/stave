import A64Leaf.Agg
import A64Leaf.Forever
import A64Leaf.Footprint
import A64Leaf.Source
import Leaf.SlotSeat

set_option autoImplicit false

namespace A64Leaf.Agg

open Leaf (Loc Abi Held ArgsHeld)
open Leaf.Agg (tameFn Cfg splitFn plain abiFrom retLen flatOf shapeOf Made made_of piecesAll pieces EndIn regRead argLocs)
open Leaf.Seat (wordsOf held_more flat_len)

def AggEntry (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (args : List Ir.Val) (m0 : Ir.Mem) (a0 : A64.State) :
    Prop :=
  ∃ (h : Ir.Head) (b0 : Ir.Block),
    M.head? f = some h ∧
    M.block? f 0 = some b0 ∧
    b0.params.map Prod.snd = h.params ∧
    c.inBounds (readReg a0 A64.Reg.lr) 1 = false ∧
    m0.Ok ∧
    L.Ok c ∧
    DisjointMem L m0 ∧
    CodeLoaded c a0 ∧
    CodeMatchesText c m0 ∧
    Homed M.tab.target L a0 ∧
    MemAgree m0 a0 ∧
    a0.pc = c.base ∧
    a0.sp = L.entrySp ∧
    ArgsHeld (regRead (readReg a0)) M.tab.types h.params args (abiOf M f).args

def spotSrcs (hls : Holes) (w : Nat) : List (A64.Reg ⊕ Nat) := (argRegs.take w).map .inl ++ hls.map fun h => .inr h.1

def spotRead (L : Layout) (a0 : A64.State) : A64.Reg ⊕ Nat → BitVec 64
  | .inl r => readReg a0 r
  | .inr off => L.frameSpan.base + BitVec.ofNat 64 off

def SpotEntry (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (args : List Ir.Val) (m0 : Ir.Mem) (a0 : A64.State) :
    Prop :=
  ∃ (h : Ir.Head) (b0 : Ir.Block),
    M.head? f = some h ∧
    M.block? f 0 = some b0 ∧
    b0.params.map Prod.snd = h.params ∧
    c.inBounds (readReg a0 A64.Reg.lr) 1 = false ∧
    m0.Ok ∧
    L.Ok c ∧
    DisjointMem L m0 ∧
    CodeLoaded c a0 ∧
    CodeMatchesText c m0 ∧
    Homed M.tab.target L a0 ∧
    MemAgree m0 a0 ∧
    a0.pc = c.base ∧
    a0.sp = L.entrySp ∧
    ArgsHeld (regRead (spotRead L a0)) M.tab.types h.params args (argLocs M.tab.types
      (spotSrcs L.frameMode.holes (wordsOf M.tab.types h.params - L.frameMode.holes.length)) h.params)

theorem AggEntry.outside {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    (h : AggEntry M f L c args m0 a0) : c.inBounds (readReg a0 A64.Reg.lr) 1 = false := by
  obtain ⟨_, _, _, _, _, ho, _⟩ := h
  exact ho

theorem SpotEntry.outside {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    (h : SpotEntry M f L c args m0 a0) : c.inBounds (readReg a0 A64.Reg.lr) 1 = false := by
  obtain ⟨_, _, _, _, _, ho, _⟩ := h
  exact ho

def AggExit (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (a0 : A64.State) (v : Option Ir.Val) (m : Ir.Mem)
    (a : A64.State) : Prop :=
  ∃ h : Ir.Head,
    M.head? f = some h ∧
    a.pc = readReg a0 A64.Reg.lr ∧
    a.sp = a0.sp ∧
    (∀ r ∈ calleeSavedRegs, readReg a r = readReg a0 r) ∧
    m.Ok ∧
    DisjointMem L m ∧
    CodeLoaded c a ∧
    CodeMatchesText c m ∧
    FrameMapped L a ∧
    MemAgree m a ∧
    match h.ret, v with
    | none, none => True
    | some t, some v => Leaf.Held (regRead (readReg a)) M.tab.types t v ((abiOf M f).ret.map .reg)
    | _, _ => False

def AggReached (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (tenv : TrapEnv) (a0 : A64.State) : Ir.End → Prop
  | .ret v m => ∃ (k : Nat) (a' : A64.State),
      A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 (.ret a') ∧ AggExit M f L c a0 v m a'
  | .trap kind site m => ∃ (k : Nat) (t : A64Term),
      A64StepsToTerm c tenv (readReg a0 A64.Reg.lr) k a0 t ∧ TrapRel tenv L c a0 kind site m t
  | .wrong _ => True

theorem abi_plain {M : Ir.Module} {f : Ir.FnId} {h : Ir.Head} (hh : M.head? f = some h) (hp : plain M.tab.types h = true) :
    abiOf M f = abiFrom argRegs retRegs M f := by
  unfold abiOf
  rw [hh]
  dsimp only
  rw [Leaf.Agg.not_hidden hp]
  rfl

theorem arg_reg : ∀ k : Nat, k < 8 → argRegs[k]? = some (BitVec.ofNat 5 k) := by decide

theorem AggEntry.spot {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    (hE : AggEntry M f L c args m0 a0) (hh : L.frameMode.holes = [])
    (hp : ∀ hd, M.head? f = some hd → plain M.tab.types hd = true) : SpotEntry M f L c args m0 a0 := by
  obtain ⟨hd, b0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hE
  have hpl := hp hd h1
  have habi : (abiOf M f).args = argLocs M.tab.types argRegs hd.params := by
    rw [abi_plain h1 hpl]
    unfold abiFrom
    rw [h1]
  rw [habi] at h14
  simp only [plain, Bool.and_eq_true, List.all_eq_true] at hpl
  have h15 := held_more (g' := spotRead L a0) (i := .inl) (fun _ => rfl) (ps := []) (as := []) (tail := [])
    ⟨rfl, rfl, fun _ _ _ _ h => by cases h⟩ h14 hpl.1
  rw [List.append_nil, List.append_nil, List.append_nil] at h15
  refine ⟨hd, b0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, ?_⟩
  unfold spotSrcs
  rw [hh, List.map_nil, List.append_nil, List.length_nil, Nat.sub_zero]
  exact h15

theorem src_word {L : Layout} {a0 : A64.State} {n k : Nat} {r : A64.Reg ⊕ Nat} (hk : k < n)
    (hn : n ≤ (spotSrcs L.frameMode.holes (n - L.frameMode.holes.length)).length)
    (h : (spotSrcs L.frameMode.holes (n - L.frameMode.holes.length))[k]? = some r) : spotRead L a0 r = L.argWord a0 n k := by
  have h8 : argRegs.length = 8 := rfl
  unfold spotSrcs at hn h
  rw [List.length_append, List.length_map, List.length_map, List.length_take, h8] at hn
  have h9 : ((argRegs.take (n - L.frameMode.holes.length)).map (Sum.inl (β := Nat))).length = n - L.frameMode.holes.length := by
    rw [List.length_map, List.length_take, h8]
    omega
  unfold Layout.argWord argHole
  by_cases c1 : n - L.frameMode.holes.length ≤ k
  · rw [List.getElem?_append_right (by omega), h9, List.getElem?_map] at h
    rw [ite_eq_left c1]
    cases hx : L.frameMode.holes[k - (n - L.frameMode.holes.length)]? with
    | none => rw [hx] at h; cases h
    | some p => rw [hx] at h; cases h; rfl
  · rw [List.getElem?_append_left (by omega), List.getElem?_map, List.getElem?_take_of_lt (by omega), arg_reg k (by omega)] at h
    cases h
    rw [ite_eq_right c1]
    rfl

theorem tryHints_ok {check : FnHint → Except Refusal Unit} : ∀ {hs : List FnHint}, tryHints check hs = .ok () →
    ∃ h ∈ hs, check h = .ok ()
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

theorem hints_frame {C : Cfg} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId} {h : FnHint}
    (hm : h ∈ hintsFor C M c hint tenv f) : h.frameMode = hint.frameMode := by
  simp only [hintsFor, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> rfl

theorem word_ok {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId} {w : Nat}
    {r : A64.Reg} (h : checkWord cfg M c hint tenv f w r = .ok ()) :
    ∃ C M' hint', splitFn M f w = some (C, M') ∧ hint'.frameMode = hint.frameMode ∧
      checkClosedAt r cfg M' c hint' tenv f = .ok () := by
  unfold checkWord at h
  split at h
  · cases h
  · rename_i C M' hs
    obtain ⟨x, hx, hk⟩ := tryHints_ok h
    exact ⟨C, M', x, hs, hints_frame hx, hk⟩

theorem words_ok {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId} :
    ∀ {rs : List A64.Reg} {w : Nat}, checkWords cfg M c hint tenv f w rs = .ok () → ∀ (k : Nat) (r : A64.Reg),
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

theorem closedAt_shape {rr : A64.Reg} {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv}
    {f : Ir.FnId} (h : checkClosedAt rr cfg M c hint tenv f = .ok ()) : ∃ hd bs b0, Source.Shape M f hint.frameMode.holes.length hd bs b0 := by
  unfold checkClosedAt at h
  obtain ⟨⟨fm, cuts⟩, h1, _⟩ := except_bind_ok h
  exact Source.resolveCuts_shape h1

theorem word_entry {M M1 M' : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {args : List Ir.Val} {m0 : Ir.Mem}
    {a0 : A64.State} {C : Cfg} {w : Nat} {h : Ir.Head} {bs bs' : List Ir.Block} {hd' : Ir.Head} {arr : Array Ir.Block}
    {b0' : Ir.Block} (hE : SpotEntry M f L c args m0 a0) (hC : CloseSame M M1 f)
    (hp : ∀ hd, M.head? f = some hd → plain M.tab.types hd = true) (H : Made C M1 M' f w h bs bs')
    (hS : Source.Shape M' f L.frameMode.holes.length hd' arr b0') :
    ∃ ss ws b1, M1.block? f 0 = some b1 ∧ C.shapes[0]? = some ss ∧ args.length = b1.params.length ∧
      piecesAll ss args = some ws ∧ EntryRel M' f L c ws m0 a0 := by
  obtain ⟨hd, b0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hE
  obtain ⟨b1, hb1, _⟩ := hC.insts 0 b0 h2
  obtain ⟨b, hb, hpar, _⟩ := hC.first b1 hb1
  cases h2.symm.trans hb
  have hbs := hb1
  rw [H.split.old] at hbs
  obtain ⟨ss, hs1, hs2⟩ := Leaf.Agg.all_at H.shapes 0 b1 hbs
  rw [Leaf.Agg.all_map (f := shapeOf M1.tab.types 6) (g := Prod.snd), hpar, h3, hC.tab] at hs2
  have hk := H.split.kit
  rw [hC.tab] at hk
  have hpl := hp hd h1
  simp only [plain, Bool.and_eq_true, List.all_eq_true] at hpl
  obtain ⟨ws, hw1, hw2, hw3⟩ := Leaf.Agg.args_words (C := C) (g := spotRead L a0) hk h14 hs2 hpl.1
  have hlen : args.length = b1.params.length := by
    rw [← h14.1, ← h3, hpar, List.length_map]
  obtain ⟨s, b', b2, g1, g3, g2, _, _, g4⟩ := H.split.at hb1
  cases g1.symm.trans hs1
  obtain ⟨p1, p2, p3, _, is, E, ex, p4, p5, p6, p7⟩ := Leaf.Agg.block_parts g3
  have p6 := (g4 (.inl H.out)).trans p6
  have hb0' : M'.block? f 0 = some b0' := by
    unfold Ir.Module.block?
    rw [hS.body]
    exact hS.first
  obtain rfl : b2 = b0' := Option.some.inj (g2.symm.trans hb0')
  have hpt : hd'.params = ss.flatMap (·.types C) := by
    rw [← hS.params, p6]
    exact Leaf.Agg.params_types C p1
  have hwl : hd'.params.length = ws.length := by
    rw [← hS.params, List.length_map, p6, Leaf.Agg.params_len C p1 hw1]
  refine ⟨ss, ws, b1, hb1, hs1, hlen, hw1, hd', b2, hS.head, g2, hS.variadic, hS.altstack, hS.hasBody, hS.params, hS.slots,
    hwl, hS.few, hS.scalar, hS.ret, h4, h5, h6, h7, h8, h9, h10.of_tab (H.split.tab.trans hC.tab), h11, h12, h13, fun k t v ht hv => ?_⟩
  have hN : wordsOf M.tab.types hd.params = hd'.params.length := by rw [hpt]; exact (flat_len C hs2 hpl.1).symm
  rw [hN, hwl] at hw2 hw3
  have hkw : k < ws.length := (List.getElem?_eq_some_iff.mp hv).1
  obtain ⟨r, hr⟩ : ∃ r, (spotSrcs L.frameMode.holes (ws.length - L.frameMode.holes.length))[k]? = some r :=
    ⟨_, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hkw hw2)⟩
  rw [H.split.tab, hC.tab, hwl, ← src_word hkw hw2 hr]
  exact hw3 k t v r (by rw [← hpt]; exact ht) hv hr

theorem accepted_plain {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (h : checkPlain cfg M c hint tenv f = .ok ()) :
    ∃ hd M1, M.head? f = some hd ∧ plain M.tab.types hd = true ∧ closeFn M f = .ok M1 ∧ tameFn M f = true ∧
      ∀ (k : Nat) (r : A64.Reg), (retRegs.take (max 1 (retLen M.tab.types hd)))[k]? = some r →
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

theorem hint_plain {hint : FnHint} (h : hint.frame.holes = []) : hint.frameMode.holes = [] := by
  unfold FnHint.frameMode
  split
  · rfl
  · exact h

theorem agg_plain {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (h : checkAgg cfg M c hint tenv f = .ok ()) : hint.frame.holes = [] ∧ checkPlain cfg M c hint tenv f = .ok () := by
  unfold checkAgg at h
  split at h
  · rename_i hk; exact ⟨List.isEmpty_iff.mp hk, h⟩
  · cases h

theorem accepted_words {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (h : checkAgg cfg M c hint tenv f = .ok ()) :
    ∃ hd M1, M.head? f = some hd ∧ plain M.tab.types hd = true ∧ closeFn M f = .ok M1 ∧ tameFn M f = true ∧
      ∀ (k : Nat) (r : A64.Reg), (retRegs.take (max 1 (retLen M.tab.types hd)))[k]? = some r →
        checkWord cfg M1 c hint tenv f k r = .ok () := accepted_plain (agg_plain h).2

structure WordRun (W : Ir.World) (M : Ir.Module) (c : Code) (tenv : TrapEnv) (f : Ir.FnId) (L : Layout) (args : List Ir.Val)
    (m0 : Ir.Mem) (a0 : A64.State) (M1 : Ir.Module) (w : Nat) (r : A64.Reg) (C : Cfg) (M' : Ir.Module) (h : Ir.Head)
    (bs bs' : List Ir.Block) : Prop where
  made : Made C M1 M' f w h bs bs'
  ends : ∀ x, IrEndsInit W M (initLeafIrState M f args m0) x → (∀ w, x ≠ .wrong w) →
    ∃ x', EndIn C x x' ∧ EndReachedAt r M' f L c tenv a0 a0 x'
  forever : IrForeverInit W M (initLeafIrState M f args m0) → RunsForever c tenv a0 a0

theorem word_run {cfg : CheckConfig} {W : Ir.World} {M M1 : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State} (hfm : L.frameMode = hint.frameMode)
    (hE : SpotEntry M f L c args m0 a0) (hp : ∀ hd, M.head? f = some hd → plain M.tab.types hd = true)
    (hM : closeFn M f = .ok M1) {w : Nat} {r : A64.Reg} (h : checkWord cfg M1 c hint tenv f w r = .ok ()) :
    ∃ C M' h bs bs', WordRun W M c tenv f L args m0 a0 M1 w r C M' h bs bs' := by
  obtain ⟨C, M', hint', hs, hfr, hck⟩ := word_ok h
  obtain ⟨h1, bs, bs', H⟩ := made_of hs
  obtain ⟨hd', arr, b0', hS⟩ := closedAt_shape hck
  have hC := close_same hM
  obtain ⟨ss, ws, b1, g1, g2, g3, g4, hE'⟩ := word_entry hE hC hp H ((hfm.trans hfr.symm) ▸ hS)
  have hf : Leaf.Agg.Fits m0 := by
    obtain ⟨_, _, _, _, _, _, hm, _⟩ := hE
    exact hm.fits
  have G := close_goal W M M1 f hM
  refine ⟨C, M', h1, bs, bs', H, fun x hx hw => ?_, fun hx => ?_⟩
  · obtain ⟨x', e1, e2⟩ := Leaf.Agg.split_ends H g1 g2 g3 g4 hf (G.ends args m0 x hx) hw
    refine ⟨x', e2, ?_⟩
    have := checkClosedAt_sound hck (hfm.trans hfr.symm) hE' e1
    cases x' with
    | ret v m => exact this
    | trap k st m => exact this
    | wrong w =>
      cases x with
      | ret v m =>
        cases v with
        | none => cases e2.1
        | some v => obtain ⟨_, _, _, _, _, _, h⟩ := e2; cases h
      | trap k st m => cases e2
      | wrong w => exact e2.elim
  · exact closedAt_forever hck (hfm.trans hfr.symm) hE'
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

theorem plain_sound {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv}
    {f : Ir.FnId} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State} {x : Ir.End}
    (hCheck : checkPlain cfg M c hint tenv f = .ok ()) (hfm : L.frameMode = hint.frameMode)
    (hE : SpotEntry M f L c args m0 a0) (hIr : IrEndsInit W M (initLeafIrState M f args m0) x) :
    AggReached M f L c tenv a0 x := by
  obtain ⟨hd, M1, hh, hpl, hM, _, hall⟩ := accepted_plain hCheck
  have hp : ∀ hd', M.head? f = some hd' → plain M.tab.types hd' = true := fun hd' h => by cases hh.symm.trans h; exact hpl
  have hC := close_same hM
  have hfirst : (retRegs.take (max 1 (retLen M.tab.types hd)))[0]? = some 0#5 := by
    have : max 1 (retLen M.tab.types hd) = (max 1 (retLen M.tab.types hd) - 1) + 1 := by omega
    rw [this]; rfl
  obtain ⟨C, M', h, bs, bs', R⟩ := word_run (W := W) hfm hE hp hM (hall 0 _ hfirst)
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
      obtain ⟨k, a', hs, hd', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, _⟩ := e2
      refine ⟨k, a', hs, hd, hh, g2, g3, g4, g5, g6, g7, g8, g9, g10, ?_⟩
      rw [hr] at hret
      unfold Leaf.Agg.retShape at hret
      split at hret
      · rename_i hn; rw [hn]; trivial
      · simp only [Option.map_eq_some_iff] at hret
        obtain ⟨_, _, h⟩ := hret
        cases h
    | some v =>
      obtain ⟨s, vs, y, hr, hpv, hy, rfl⟩ := e1
      obtain ⟨k, a', hs, hd', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, _⟩ := e2
      refine ⟨k, a', hs, hd, hh, g2, g3, g4, g5, g6, g7, g8, g9, g10, ?_⟩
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
        obtain ⟨C2, M2, h2, bs2, bs2', R2⟩ := word_run (W := W) hfm hE hp hM (hall w r hr')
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
        obtain ⟨k2, a2, hst2, hd2, q4, _, _, _, _, _, _, _, _, _, q5⟩ := f2
        have hsame : a2 = a' := ret_same hE.outside hst2 hs
        subst hsame
        rw [R2.made.head'] at q4
        cases q4
        have hrt : (Leaf.Agg.headOf C2 h2 bs2').ret = some t' := by
          change C2.ret.bind (fun s => (s.types C2)[C2.word]?) = some t'
          rw [q1, R2.made.word, Option.bind_some, Leaf.Agg.types_kit hkit]
          exact ht'
        rw [hrt, R2.made.split.tab, hC.tab] at q5
        exact q5

theorem checkAgg_sound {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv}
    {f : Ir.FnId} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State} {x : Ir.End}
    (hCheck : checkAgg cfg M c hint tenv f = .ok ()) (hfm : L.frameMode = hint.frameMode)
    (hE : AggEntry M f L c args m0 a0) (hIr : IrEndsInit W M (initLeafIrState M f args m0) x) :
    AggReached M f L c tenv a0 x := by
  obtain ⟨hh, hk⟩ := agg_plain hCheck
  exact plain_sound hk hfm (hE.spot (by rw [hfm]; exact hint_plain hh) fun hd h => by
    obtain ⟨hd', _, h1, h2, _⟩ := accepted_plain hk
    cases h1.symm.trans h
    exact h2) hIr

theorem plain_forever {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv}
    {f : Ir.FnId} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    (hCheck : checkPlain cfg M c hint tenv f = .ok ()) (hfm : L.frameMode = hint.frameMode)
    (hE : SpotEntry M f L c args m0 a0) (hIr : IrForeverInit W M (initLeafIrState M f args m0)) :
    RunsForever c tenv a0 a0 := by
  obtain ⟨hd, M1, hh, hpl, hM, _, hall⟩ := accepted_plain hCheck
  have hp : ∀ hd', M.head? f = some hd' → plain M.tab.types hd' = true := fun hd' h => by cases hh.symm.trans h; exact hpl
  have hfirst : (retRegs.take (max 1 (retLen M.tab.types hd)))[0]? = some 0#5 := by
    have : max 1 (retLen M.tab.types hd) = (max 1 (retLen M.tab.types hd) - 1) + 1 := by omega
    rw [this]; rfl
  obtain ⟨C, M', h, bs, bs', R⟩ := word_run (W := W) hfm hE hp hM (hall 0 _ hfirst)
  exact R.forever hIr

theorem checkAgg_forever {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv}
    {f : Ir.FnId} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    (hCheck : checkAgg cfg M c hint tenv f = .ok ()) (hfm : L.frameMode = hint.frameMode)
    (hE : AggEntry M f L c args m0 a0) (hIr : IrForeverInit W M (initLeafIrState M f args m0)) :
    RunsForever c tenv a0 a0 := by
  obtain ⟨hh, hk⟩ := agg_plain hCheck
  exact plain_forever hk hfm (hE.spot (by rw [hfm]; exact hint_plain hh) fun hd h => by
    obtain ⟨hd', _, h1, h2, _⟩ := accepted_plain hk
    cases h1.symm.trans h
    exact h2) hIr

theorem checkAll_ok {cfg : CheckConfig} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (h : checkAll cfg M c hint tenv f = .ok ()) :
    checkBoth cfg M c hint tenv f = .ok () ∨ checkAgg cfg M c hint tenv f = .ok () ∨ checkOut cfg M c hint tenv f = .ok () := by
  unfold checkAll at h
  split at h
  · rename_i hk; exact .inl hk
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · rename_i hk; exact .inr (.inl hk)
        · split at h
          · rename_i hk; exact .inr (.inr hk)
          · cases h
          · cases h
        · cases h

end A64Leaf.Agg

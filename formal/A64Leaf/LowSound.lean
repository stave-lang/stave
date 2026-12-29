import A64Leaf.Low
import A64Leaf.AggOut
import Leaf.LowerMade

set_option autoImplicit false

namespace A64.StepOut

def Still (s : State) : StepOut → Prop
  | .fault _ s' => s' = s
  | .trap _ s' => s' = s
  | _ => True

theorem exec_still (s : State) (raw : BitVec 32) (i : Instr) : (execInstr s raw i).Still s := by
  cases i <;> unfold execInstr <;> (try dsimp only) <;> (repeat' split) <;> first | trivial | rfl

theorem step_still (s : State) : (step s).Still s := by
  unfold step
  split
  · rfl
  · split
    · rfl
    · split
      · split
        · split
          · trivial
          · unfold execQuad
            dsimp only
            repeat' (first | split | dsimp only)
            all_goals first | trivial | rfl
        · trivial
      · exact exec_still _ _ _

end A64.StepOut

namespace A64Leaf.Low

open Leaf (Loc Abi Held ArgsHeld ImageAt)
open Leaf.Agg (hidden lenOf argLocs retLen regRead roomMem room_over room_room room_ok Side out_same grow_run grow_run_forever EndGrown)
open Leaf.Lower (Cfg Out MadeLow EndRel EndKept Kept Spill One Strayed made_low low_init args_spill mild_fn mildFn noStray lowerFn headOf
  tyOne wordsOf ty_one len_is num_rep ptr_rep param_types ret_held len_two regsOf)
open A64Leaf.Agg (AggEntry SpotEntry src_word AggExit AggReached OutEntry OutExit OutReached Space MemHolds mem_room tryHints_ok argRegs retRegs abiOf closedAt_shape arg_reg)

theorem no_trap {c : Code} {tenv : TrapEnv} (h : noStray tenv c = true) {L : Layout} {M : Ir.Module} {f : Ir.FnId} {rr : A64.Reg}
    {a0 a : A64.State} {m : Ir.Mem} : ¬ EndReachedAt rr M f L c tenv a0 a (.trap .divByZero none m) := by
  have out : ∀ {s : A64.State}, (decodeTrapStub c tenv s.pc).isSome = true → tenv.siteAt s.pc = some (.divByZero, none) → False := by
    intro s hd hp
    unfold decodeTrapStub at hd
    split at hd
    · cases hd
    · rename_i hb
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_false] at hb
      have hb := hb.2
      unfold Code.inBounds at hb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
      have := List.all_eq_true.mp h (s.pc.toNat - c.base.toNat) (List.mem_range.mpr (by omega))
      unfold Leaf.Lower.isStray at this
      rw [show c.base + BitVec.ofNat 64 (s.pc.toNat - c.base.toNat) = s.pc by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have := s.pc.isLt
        omega, hp] at this
      cases this
  rintro ⟨k, t, h1, _, _, h4⟩
  cases t with
  | ret _ => exact h4
  | brk imm a' =>
    obtain ⟨_, s, _, _, h5, h6⟩ := h1
    have := A64.StepOut.step_still s
    rw [h6] at this
    cases this
    exact out h5 h4.2.1
  | udf imm a' =>
    obtain ⟨_, s, _, _, h5, h6⟩ := h1
    have := A64.StepOut.step_still s
    rw [h6] at this
    cases this
    exact out h5 h4.2.1
  | callTrap _ _ _ a' =>
    obtain ⟨_, _, _, _, _, _, _, ⟨_, h5, _⟩, _⟩ := h4
    cases h5

theorem mem_low {L : Layout} {c : Code} {n0 n m' : Ir.Mem} {a0 a : A64.State} (H0 : MemHolds L c n0 a0) (K : Kept n0 n)
    (hb : ∀ a b, (∃ r ∈ n0.live, r.has a 1 = true) → n.byte a = some b → m'.byte a = some b)
    (hl : ∀ r ∈ n0.live, r.size ≠ 0 → r ∈ m'.live) (H : MemHolds L c m' a) : MemHolds L c n a := by
  have inn : ∀ r ∈ n0.live, ∀ i : Nat, i < r.size → r.has (r.base + BitVec.ofNat 64 i) 1 = true := fun r hr i hi =>
    A64Leaf.has_of_byte (H0.ok.fits r hr) hi
  refine ⟨K.ok, ⟨K.thread.trans H0.disjoint.thread, fun r hr => H0.disjoint.apart r (K.live ▸ hr)⟩, H.code, fun r hr hk i hi => ?_, H.frame,
    fun r hr i hi => ?_⟩
  · have hr0 : r ∈ n0.live := K.live ▸ hr
    have h3 := H0.text r hr0 hk i hi
    dsimp only at h3 ⊢
    rw [K.text r hr0 hk _ (inn r hr0 i hi)]
    exact h3
  · have hr0 : r ∈ n0.live := K.live ▸ hr
    obtain ⟨h1, h2⟩ := H.agree r (hl r hr0 (by omega)) i hi
    exact ⟨h1, fun b h => h2 b (hb _ b ⟨r, hr0, inn r hr0 i hi⟩ h)⟩

theorem trap_low {tenv : TrapEnv} {L : Layout} {c : Code} {a0 : A64.State} {k : Ir.TrapKind} {site : Option Nat} {n m' : Ir.Mem}
    {t : A64Term} (H : ∀ a, MemHolds L c m' a → MemHolds L c n a) (h : TrapRel tenv L c a0 k site m' t) : TrapRel tenv L c a0 k site n t := by
  have key : ∀ {a : A64.State}, CodeLoaded c a → CodeMatchesText c m' → FrameMapped L a → MemAgree m' a → m'.Ok →
      DisjointMem L m' → MemHolds L c n a := fun h1 h2 h3 h4 h5 h6 => H _ ⟨h5, h6, h1, h2, h3, h4⟩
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

theorem ways_frame {C : Cfg} {M : Ir.Module} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId} {h : FnHint}
    (hm : h ∈ ways C M c hint tenv f) : h.frameMode = hint.frameMode := by
  unfold ways at hm
  rcases List.mem_append.mp hm with hm | hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> rfl
  · replace hm := (List.mem_filter.mp hm).1
    unfold Leaf.Lower.roundHints at hm
    dsimp only at hm
    split at hm
    · cases hm
    · cases List.mem_singleton.mp hm; rfl

theorem word_ok {cfg : CheckConfig} {M : Ir.Module} {r : Array Nat} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    {w : Nat} {rr : A64.Reg} (h : runWord cfg M r c hint tenv f w rr = .ok ()) :
    ∃ C M' hint', lowerFn M r f w (false, false) (fun _ => ([], [])) = some (C, M') ∧ hint'.frameMode = hint.frameMode ∧
      checkClosedAt rr cfg M' c hint' tenv f = .ok () := by
  unfold runWord at h
  split at h
  · cases h
  · rename_i C M' hs
    obtain ⟨x, hx, hk⟩ := tryHints_ok h
    exact ⟨C, M', x, hs, ways_frame hx, hk⟩

theorem words_ok {cfg : CheckConfig} {M : Ir.Module} {r : Array Nat} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId} :
    ∀ {rs : List A64.Reg} {w : Nat}, runWords cfg M r c hint tenv f w rs = .ok () → ∀ (k : Nat) (x : A64.Reg),
      rs[k]? = some x → runWord cfg M r c hint tenv f (w + k) x = .ok ()
  | [], _, _, _, _, h => by cases h
  | x :: rs, w, h, k, y, hr => by
    simp only [runWords] at h
    split at h
    · cases h
    · rename_i hk
      cases k with
      | zero => cases hr; exact hk
      | succ k => rw [Nat.add_comm k 1, ← Nat.add_assoc]; exact words_ok h k y hr

theorem out_ok {cfg : CheckConfig} {M : Ir.Module} {r : Array Nat} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId} {n : Nat}
    (h : runOut cfg M r c hint tenv f n = .ok ()) :
    ∃ C M1 M2 hint', lowerFn M r f 0 (true, false) (fillers n) = some (C, M1) ∧ closeFn M1 f = .ok M2 ∧
      hint'.frameMode = hint.frameMode ∧ checkClosedAt 0#5 cfg M2 c hint' tenv f = .ok () := by
  unfold runOut at h
  split at h
  · cases h
  · rename_i C M1 h1
    split at h
    · cases h
    · rename_i M2 h2
      obtain ⟨x, hx, hk⟩ := tryHints_ok h
      have hf := ways_frame hx
      exact ⟨C, M1, M2, { x with wide := true }, h1, h2, hf, hk⟩

theorem low_parts {cfg : CheckConfig} {M : Ir.Module} {r : Array Nat} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (h : checkLow cfg M r c hint tenv f = .ok ()) :
    ∃ hd M1, M.head? f = some hd ∧ noStray tenv c = true ∧ mildFn M f = true ∧ closeFn M f = .ok M1 ∧
      (hidden M.tab.types 1 hd = true → runOut cfg M1 r c hint tenv f (hd.params.map (regsOf M.tab.types)).sum = .ok ()) ∧
      (hidden M.tab.types 1 hd = false → runWords cfg M1 r c hint tenv f 0 (retRegs.take (max 1 (retLen M.tab.types hd))) = .ok ()) := by
  unfold checkLow at h
  split at h
  · cases h
  · rename_i hd hh
    dsimp only at h
    split at h
    · cases h
    · rename_i h1
      split at h
      · cases h
      · rename_i h2
        have h1 : noStray tenv c = true := by simpa using h1
        have h2 : mildFn M f = true := by simpa using h2
        cases ho : hidden M.tab.types 1 hd <;> rw [ho] at h <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h <;> split at h <;>
          first
          | (cases h; done)
          | (split at h
             · cases h
             · rename_i M1 hM
               exact ⟨hd, M1, hh, h1, h2, hM, fun h3 => (by first | exact h | (rw [ho] at h3; cases h3)),
                 fun h3 => (by first | exact h | (rw [ho] at h3; cases h3))⟩)

theorem lens_sum {T : Ir.Types} {K : Leaf.Lower.Tools} : ∀ ts : List Ir.Ty, (ts.map (lenOf T)).sum = (ts.flatMap (tyOne T K)).length
  | [] => rfl
  | t :: ts => by rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, lens_sum (K := K) ts, ty_one]

section Words

variable {cfg : CheckConfig} {W : Ir.World} {M M1 : Ir.Module} {r : Array Nat} {c : Code} {hint : FnHint} {tenv : TrapEnv}
  {f : Ir.FnId} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}

theorem abi_words {hd : Ir.Head} (hh : M.head? f = some hd) (hp : hidden M.tab.types 1 hd = false) :
    (abiOf M f).args = argLocs M.tab.types argRegs hd.params ∧ (abiOf M f).ret = retRegs.take (retLen M.tab.types hd) := by
  unfold abiOf
  rw [hh]
  dsimp only
  rw [hp, ite_eq_right (by decide)]
  unfold Leaf.Agg.abiFrom
  rw [hh]
  exact ⟨rfl, rfl⟩

theorem not_wrong {T : Ir.Types} {C : Cfg} {A : BitVec 64} {x : Ir.End} {w : Ir.Wrong} (h : EndRel T C A x (.wrong w)) : False := by
  unfold EndRel at h
  split at h
  · obtain ⟨_, h, _⟩ := h; cases h
  · split at h
    · obtain ⟨_, _, _, _, _, _, _, h, _⟩ := h; cases h
    · obtain ⟨_, _, _, _, h, _⟩ := h; cases h
  · obtain ⟨_, h, _⟩ := h; cases h
  · exact h

theorem reached {rr : A64.Reg} {M' : Ir.Module} {x : Ir.End} {us : List Ir.Val} {m : Ir.Mem} {hint' : FnHint}
    (hck : checkClosedAt rr cfg M' c hint' tenv f = .ok ()) (hf : L.frameMode = hint'.frameMode) (hE : EntryRel M' f L c us m a0)
    (h : IrEndsInit W M' (initLeafIrState M' f us m) x) (hw : ∀ w, x ≠ .wrong w) : EndReachedAt rr M' f L c tenv a0 a0 x := by
  have := checkClosedAt_sound hck hf hE h
  cases x with
  | ret v m => exact this
  | trap k st m => exact this
  | wrong w => exact absurd rfl (hw w)

def WordEntry (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (args : List Ir.Val) (m0 : Ir.Mem) (a0 : A64.State) : Prop :=
  ∃ (h : Ir.Head) (b0 : Ir.Block) (Reg : Type) (g : Reg → BitVec 64) (rs : List Reg),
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
    ArgsHeld (Leaf.Agg.regRead g) M.tab.types h.params args (argLocs M.tab.types rs h.params) ∧
    ∀ (n k : Nat) (x : Reg), n = (h.params.map (lenOf M.tab.types)).sum → n ≤ rs.length → k < n → rs[k]? = some x → g x = L.argWord a0 n k

theorem WordEntry.holds (h : WordEntry M f L c args m0 a0) : MemHolds L c m0 a0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h5, _, h7, h8, h9, h10, h11, _⟩ := h
  exact ⟨h5, h7, h8, h9, h10, h11⟩

theorem WordEntry.outside (h : WordEntry M f L c args m0 a0) : c.inBounds (readReg a0 A64.Reg.lr) 1 = false := by
  obtain ⟨_, _, _, _, _, _, _, _, ho, _⟩ := h
  exact ho

theorem reg_entry (hE : AggEntry M f L c args m0 a0) (hH : L.frameMode.holes = [])
    (hp : ∀ hd, M.head? f = some hd → hidden M.tab.types 1 hd = false) : WordEntry M f L c args m0 a0 := by
  obtain ⟨hd, b0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hE
  rw [(abi_words h1 (hp hd h1)).1] at h14
  refine ⟨hd, b0, _, _, argRegs, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, fun n k x _ hn hk hx => ?_⟩
  have h8 : argRegs.length = 8 := rfl
  rw [argWord_plain hH]
  rw [arg_reg k (by omega)] at hx
  cases hx
  rfl

theorem spot_entry (hE : SpotEntry M f L c args m0 a0) : WordEntry M f L c args m0 a0 := by
  obtain ⟨hd, b0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hE
  refine ⟨hd, b0, _, _, _, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, fun n k x hw hn hk hx => ?_⟩
  subst hw
  exact src_word hk hn hx

theorem word_run (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hL : L.frameMode = hint.frameMode) (hE : WordEntry M f L c args m0 a0)
    {hd : Ir.Head} (hh : M.head? f = some hd) (hp : hidden M.tab.types 1 hd = false) (hs : noStray tenv c = true)
    (hM : closeFn M f = .ok M1) {w : Nat} {rr : A64.Reg} (h : runWord cfg M1 r c hint tenv f w rr = .ok ()) :
    ∃ C M' h1, C.word = w ∧ C.out = none ∧ C.ret = hd.ret ∧ C.tools.ok M.tab.types = true ∧ M'.tab = M.tab ∧
      M'.head? f = some (headOf M.tab.types C hd h1) ∧
      (∀ x, IrEndsInit W M (initLeafIrState M f args m0) x → (∀ w, x ≠ .wrong w) →
        ∃ x', EndRel M.tab.types C 0#64 x x' ∧ EndReachedAt rr M' f L c tenv a0 a0 x') ∧
      (IrForeverInit W M (initLeafIrState M f args m0) → RunsForever c tenv a0 a0) := by
  obtain ⟨C, M', hint', hlo, hfr, hck⟩ := word_ok h
  have hC := close_same hM
  have Gc := close_goal W M M1 f hM
  have hS := Leaf.Lower.ranks_sane hr
  obtain ⟨h1, bs', H⟩ := made_low (by rw [hC.tab]; exact hS) (fun _ _ => rfl) hlo
  obtain ⟨hd', arr, b2, G⟩ := closedAt_shape hck
  have hh1 : h1 = hd := by
    have := H.head
    rw [hC.head, hh] at this
    exact (Option.some.inj this).symm
  subst hh1
  obtain ⟨hd2, b0, _, _, rs, h1a, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hE
  cases hh.symm.trans h1a
  obtain ⟨b1, hb1, _⟩ := hC.insts 0 b0 h2
  obtain ⟨b, hb, hpar, _⟩ := hC.first b1 hb1
  cases h2.symm.trans hb
  have hT := H.low.tools
  rw [hC.tab] at hT
  obtain ⟨us, k1, k2, k3, k4⟩ := args_spill hT h14
  have k5 : us.length = (h1.params.map (lenOf M.tab.types)).sum := by
    rw [k2]
    exact (lens_sum _).symm
  rw [← h3, ← hpar] at k1 k2 k4
  have hb2 : M'.block? f 0 = some b2 := by
    unfold Ir.Module.block?
    rw [G.body]
    exact G.first
  obtain ⟨p1, _, _⟩ := H.first hb1 hb2
  rw [List.nil_append, List.append_nil] at p1
  have hpt : hd'.params = (b1.params.map Prod.snd).flatMap (tyOne M.tab.types C.tools) := by
    rw [← G.params, p1, param_types, hC.tab]
  have htab : M'.tab = M.tab := H.low.tab.trans hC.tab
  have hout : C.out = none := H.out
  have hE' : EntryRel M' f L c us m0 a0 := by
    refine ⟨hd', b2, G.head, hb2, G.variadic, G.altstack, G.hasBody, G.params, G.slots, by rw [hpt, k2], by rw [hL, ← hfr]; exact G.few, G.scalar, G.ret,
      h4, h5, h6, h7, h8, h9, h10.of_tab htab, h11, h12, h13, fun k t v a b => ?_⟩
    rw [htab]
    have hku : k < us.length := (List.getElem?_eq_some_iff.mp b).1
    obtain ⟨x, hx⟩ : ∃ x, rs[k]? = some x := ⟨_, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hku k3)⟩
    rw [show hd'.params.length = us.length by rw [hpt, k2], ← h15 _ k x k5 k3 hku hx]
    exact k4 k t v x (by rw [← hpt]; exact a) b hx
  obtain ⟨n, hsim⟩ := low_init (A := 0#64) H (lv := []) (tv := []) hb1 hb2 (by rw [hC.tab]; exact k1) (by rw [hC.tab]; exact k2)
    h5.fits rfl rfl (fun _ _ h => by rw [hout] at h; cases h) (fun O h => by rw [hout] at h; cases h)
  rw [List.nil_append, List.append_nil] at hsim
  have hns : ¬ Strayed W M' (initLeafIrState M' f us m0) := fun ⟨m, hm⟩ =>
    no_trap hs (reached hck (hL.trans hfr.symm) hE' hm nofun)
  refine ⟨C, M', _, H.word, hout, H.ret, hT, htab, by rw [← hC.tab]; exact H.head', fun x hx hw => ?_, fun hx => ?_⟩
  · obtain ⟨x', e1, e2⟩ := Leaf.Lower.sim_ends H.low hsim hns (Gc.ends _ _ _ hx) hw
    rw [hC.tab] at e2
    exact ⟨x', e2, reached hck (hL.trans hfr.symm) hE' e1 fun w h => not_wrong (h ▸ e2)⟩
  · exact closedAt_forever hck (hL.trans hfr.symm) hE' (Leaf.Lower.sim_forever H.low hsim hns (Gc.forever _ _ hx))

theorem first_reg (n : Nat) : (retRegs.take (max 1 n))[0]? = some 0#5 := by
  have : max 1 n = (max 1 n - 1) + 1 := by omega
  rw [this]; rfl

theorem mem_less (H0 : MemHolds L c m0 a0) {n m' : Ir.Mem} {a : A64.State} (K : Kept m0 n) (hl : n.Less m') (hv : m'.live = n.live)
    (H : MemHolds L c m' a) : MemHolds L c n a :=
  mem_low H0 K (fun a b _ h => hl.1 a b h) (fun r hr _ => by rw [hv, K.live]; exact hr) H

theorem lowWords_sound {x : Ir.End} (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hCheck : checkLow cfg M r c hint tenv f = .ok ())
    (hp : ∀ hd, M.head? f = some hd → hidden M.tab.types 1 hd = false) (hL : L.frameMode = hint.frameMode)
    (hE : WordEntry M f L c args m0 a0) (hIr : IrEndsInit W M (initLeafIrState M f args m0) x) : AggReached M f L c tenv a0 x := by
  obtain ⟨hd, M1, hh, hns, hmi, hM, _, hall⟩ := low_parts hCheck
  have hp := hp hd hh
  have hall := words_ok (hall hp)
  have hold := hE.holds
  have hE' := hE
  obtain ⟨_, b0, _, _, _, _, hb0, _⟩ := hE'
  have hk := Leaf.Lower.kept_run (mild_fn hmi) hb0 hold.ok hIr
  obtain ⟨C, M', h1, q1, q2, q3, q4, q5, q6, R, _⟩ := word_run (W := W) hr hL hE hh hp hns hM (hall 0 _ (first_reg _))
  cases x with
  | wrong w => trivial
  | trap k st m =>
    obtain ⟨x', ⟨m', rfl, e1, e2⟩, j, t, r1, r2⟩ := R _ hIr nofun
    exact ⟨j, t, r1, trap_low (fun _ h => mem_less hold hk e1 e2 h) r2⟩
  | ret v m =>
    obtain ⟨x', e1, e2⟩ := R _ hIr nofun
    cases v with
    | none =>
      obtain ⟨m', rfl, e3, e4, e5, _⟩ := e1
      obtain ⟨k, a', hs, hd', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, _⟩ := e2
      have K := mem_less hold hk e3 e4 ⟨g5, g6, g7, g8, g9, g10⟩
      refine ⟨k, a', hs, hd, hh, g2, g3, g4, K.ok, K.disjoint, K.code, K.text, K.frame, K.agree, ?_⟩
      rw [← q3, e5]; trivial
    | some v =>
      unfold EndRel at e1
      dsimp only at e1
      rw [q2] at e1
      obtain ⟨t, us, y, m', e3, e4, e5, rfl, e6, e7⟩ := e1
      obtain ⟨k, a', hs, hd', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, _⟩ := e2
      have K := mem_less hold hk e6 e7 ⟨g5, g6, g7, g8, g9, g10⟩
      refine ⟨k, a', hs, hd, hh, g2, g3, g4, K.ok, K.disjoint, K.code, K.text, K.frame, K.agree, ?_⟩
      have ht : hd.ret = some t := q3.symm.trans e3
      rw [ht]
      dsimp only
      rw [(abi_words hh hp).2]
      have hrl : retLen M.tab.types hd = lenOf M.tab.types t := by unfold retLen; rw [ht]; rfl
      rw [hrl] at hall ⊢
      refine ret_held (rs := retRegs) ?_ ⟨us, e4⟩ fun w rr hr' => ?_
      · unfold hidden at hp
        rw [ht] at hp
        exact len_two hp
      · have := hall w rr hr'
        rw [Nat.zero_add] at this
        obtain ⟨C2, M2, h2, s1, s2, s3, s4, s5, s6, R2, _⟩ := word_run (W := W) hr hL hE hh hp hns hM this
        obtain ⟨x2, f1, f2⟩ := R2 _ hIr nofun
        unfold EndRel at f1
        dsimp only at f1
        rw [s2] at f1
        obtain ⟨t2, us2, y2, m2, v1, v2, v3, rfl, _, _⟩ := f1
        cases (s3.symm.trans v1).symm.trans ht
        obtain ⟨k2, a2, hst2, hd2, z1, _, _, _, _, _, _, _, _, _, z2⟩ := f2
        obtain rfl : a2 = a' := ret_same hE.outside hst2 hs
        rw [s6] at z1
        cases z1
        have hrt : (headOf M.tab.types C2 hd h2).ret = (tyOne M.tab.types C2.tools t)[w]? := by
          unfold headOf
          dsimp only
          rw [s2, s3, ht, s1]
          rfl
        rw [hrt, s5] at z2
        cases hty : (tyOne M.tab.types C2.tools t)[w]? with
        | none => rw [hty] at z2; exact z2.elim
        | some t' => rw [hty] at z2; exact ⟨us2, y2, C2.tools, t', v2, s1 ▸ v3, s4, hty, z2⟩

theorem lowWords_forever (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hCheck : checkLow cfg M r c hint tenv f = .ok ())
    (hp : ∀ hd, M.head? f = some hd → hidden M.tab.types 1 hd = false) (hL : L.frameMode = hint.frameMode)
    (hE : WordEntry M f L c args m0 a0) (hIr : IrForeverInit W M (initLeafIrState M f args m0)) : RunsForever c tenv a0 a0 := by
  obtain ⟨hd, M1, hh, hns, _, hM, _, hall⟩ := low_parts hCheck
  have hall := words_ok (hall (hp hd hh))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, R⟩ := word_run (W := W) hr hL hE hh (hp hd hh) hns hM (hall 0 _ (first_reg _))
  exact R hIr

end Words

section Out

variable {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {r : Array Nat} {c : Code} {hint : FnHint} {tenv : TrapEnv}
  {f : Ir.FnId} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}

theorem regs_sum {T : Ir.Types} {K : Leaf.Lower.Tools} : ∀ ts : List Ir.Ty, (ts.map (regsOf T)).sum = (ts.flatMap (tyOne T K)).length
  | [] => rfl
  | t :: ts => by
    rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, regs_sum (K := K) ts, ty_one, len_is]
    rfl

theorem out_core (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hCheck : checkLow cfg M r c hint tenv f = .ok ())
    (hp : ∀ hd, M.head? f = some hd → hidden M.tab.types 1 hd = true) (hL : L.frameMode = hint.frameMode) (hH : L.frameMode.holes = [])
    (hE : OutEntry M f L c args m0 a0) :
    ∃ (hd : Ir.Head) (t : Ir.Ty) (C : Cfg) (O : Out) (M3 : Ir.Module),
      M.head? f = some hd ∧ hd.ret = some t ∧ C.ret = some t ∧ O.back = false ∧ C.out = some O ∧ mildFn M f = true ∧
      (∀ x, IrEndsInit W M (initLeafIrState M f args m0) x → (∀ w, x ≠ .wrong w) →
        ∃ x1 x2, EndGrown m0 (roomMem m0 (readReg a0 8#5) (M.tab.types.lay t).size) x x1 ∧
          EndRel M.tab.types C (readReg a0 8#5) x1 x2 ∧ EndReachedAt 0#5 M3 f L c tenv a0 a0 x2) ∧
      (IrForeverInit W M (initLeafIrState M f args m0) → RunsForever c tenv a0 a0) := by
  obtain ⟨hd, M1, hh, hns, hmi, hM, hst, _⟩ := low_parts hCheck
  have hhid := hp hd hh
  obtain ⟨C, M2, M3, hint', hlo, hM3, hfr, hck⟩ := out_ok (hst hhid)
  have hC := close_same hM
  have hC3 := close_same hM3
  have Gc := close_goal W M M1 f hM
  have G3 := close_goal W M2 M3 f hM3
  have hS := Leaf.Lower.ranks_sane hr
  obtain ⟨h1, bs', H⟩ := made_low (by rw [hC.tab]; exact hS) (fun C h => by unfold fillers; rw [h]; rfl) hlo
  obtain ⟨hd', arr, b3, G⟩ := closedAt_shape hck
  have hh1 : h1 = hd := by
    have := H.head
    rw [hC.head, hh] at this
    exact (Option.some.inj this).symm
  subst hh1
  have hout : C.out = some ⟨C.base * 4096, false⟩ := H.out
  obtain ⟨t, ht⟩ : ∃ t, h1.ret = some t := by
    unfold hidden at hhid
    split at hhid
    · rename_i t h; exact ⟨t, h⟩
    · cases hhid
  have hS2 := hE.2 _ _ hh ht
  have hE1 := hE.1
  have hold := hE1.holds
  obtain ⟨hd2, b0, h1a, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := hE1
  cases hh.symm.trans h1a
  obtain ⟨b1, hb1, _⟩ := hC.insts 0 b0 h2
  obtain ⟨b, hb, hpar, _⟩ := hC.first b1 hb1
  cases h2.symm.trans hb
  have habi : (abiOf M f).args = argLocs M.tab.types argRegs h1.params := by
    unfold abiOf
    rw [hh]
    dsimp only
    rw [ite_eq_left hhid]
    rfl
  rw [habi] at h14
  have hT := H.low.tools
  rw [hC.tab] at hT
  obtain ⟨us, k1, k2, k3, k4⟩ := args_spill hT h14
  rw [regs_sum (K := C.tools), ← k2] at H
  have k3 : us.length ≤ 8 := k3
  rw [← h3, ← hpar] at k1 k2 k4
  obtain ⟨_, b2, _, hb2, _⟩ := H.start b1 hb1
  obtain ⟨b5, hb5, _⟩ := hC3.insts 0 b2 hb2
  obtain ⟨b6, hb6, hp5, _⟩ := hC3.first b5 hb5
  cases hb2.symm.trans hb6
  have hb3 : M3.block? f 0 = some b3 := by
    unfold Ir.Module.block?
    rw [G.body]
    exact G.first
  obtain rfl : b5 = b3 := Option.some.inj (hb5.symm.trans hb3)
  obtain ⟨p1, _, _⟩ := H.first hb1 hb2
  unfold fillers at p1
  rw [hout] at p1
  simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append] at p1
  have hlp : (b1.params.flatMap (Leaf.Lower.paramOf M1.tab.types C)).length = us.length := by
    rw [k2, ← List.length_map (f := Prod.snd), param_types, hC.tab]
  have hpt : hd'.params = (b1.params.map Prod.snd).flatMap (tyOne M.tab.types C.tools) ++
      ((List.range (8 - us.length)).map (fun _ => C.tools.kit.len) ++ [C.tools.kit.ptr]) := by
    rw [← G.params, hp5, p1, List.map_append, param_types, hC.tab]
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
    rfl
  have htab : M3.tab = M.tab := (hC3.tab.trans H.low.tab).trans hC.tab
  let fs := (List.range (8 - us.length)).map fun i => Ir.Val.int (readReg a0 (BitVec.ofNat 5 (us.length + i))).toNat
  have hfs : fs.length = 8 - us.length := by simp [fs]
  have hE3 : EntryRel M3 f L c ([] ++ us ++ (fs ++ [.addr (readReg a0 8#5)]))
      (roomMem m0 (readReg a0 8#5) (M.tab.types.lay t).size) a0 := by
    have hr := mem_room h6 hold hS2
    refine ⟨hd', b5, G.head, hb3, G.variadic, G.altstack, G.hasBody, G.params, G.slots, ?_, by rw [hL, ← hfr]; exact G.few, G.scalar, G.ret,
      h4, hr.ok, h6, hr.disjoint, hr.code, hr.text, h10.of_tab htab, hr.agree, h12, h13, fun k t v ht hv => ?_⟩
    · rw [hpt]
      simp only [List.length_append, List.length_map, List.length_range, List.nil_append, List.length_cons, List.length_nil, hfs, k2]
    · rw [htab, argWord_plain hH]
      rw [hpt] at ht
      rw [List.nil_append] at hv
      by_cases c1 : k < us.length
      · rw [List.getElem?_append_left (by omega)] at ht
        rw [List.getElem?_append_left c1] at hv
        exact k4 k t v _ ht hv (arg_reg k (by omega))
      · rw [List.getElem?_append_right (by omega), ← k2] at ht
        rw [List.getElem?_append_right (by omega)] at hv
        by_cases c2 : k - us.length < 8 - us.length
        · rw [List.getElem?_append_left (by simpa using c2)] at ht
          rw [List.getElem?_append_left (by omega)] at hv
          simp only [fs, List.getElem?_map, List.getElem?_range c2, Option.map_some, Option.some.injEq] at ht hv
          subst ht
          subst hv
          rw [show us.length + (k - us.length) = k by omega]
          exact num_rep hT _
        · rw [List.getElem?_append_right (by simp; omega)] at ht
          rw [List.getElem?_append_right (by omega)] at hv
          simp only [List.length_map, List.length_range] at ht
          rw [hfs] at hv
          have hk8 : k = 8 := by
            have := (List.getElem?_eq_some_iff.mp hv).1
            simp only [List.length_cons, List.length_nil] at this
            omega
          subst hk8
          rw [show 8 - us.length - (8 - us.length) = 0 by omega] at ht hv
          cases ht; cases hv
          exact ptr_rep hT _
  have hroom := room_room hS2.away hold.ok
  have hret : C.ret = some t := H.ret.trans ht
  obtain ⟨n, hsim⟩ := low_init (A := readReg a0 8#5) H (lv := []) (tv := fs ++ [.addr (readReg a0 8#5)])
    (m := roomMem m0 (readReg a0 8#5) (M.tab.types.lay t).size) hb1 hb2 (by rw [hC.tab]; exact k1) (by rw [hC.tab]; exact k2)
    hroom.fits (by unfold fillers; rfl) (by
      unfold fillers
      rw [hout]
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_map, List.length_range,
        List.length_cons, List.length_nil, hfs])
    (fun t' h _ => by rw [hret] at h; cases h; rw [hC.tab]; exact hroom)
    (fun O h => ⟨8, C.tools.kit.ptr, by
      rw [hout] at h
      cases h
      rw [p1, List.getElem?_append_right (by omega), List.getElem?_append_right (by simp only [List.length_map, List.length_range]; omega)]
      simp only [List.length_map, List.length_range]
      rw [hlp, show 8 - us.length - (8 - us.length) = 0 by omega]
      rfl, by
      rw [List.nil_append, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hfs,
        show 8 - us.length - (8 - us.length) = 0 by omega]
      rfl⟩)
  have hns : ¬ Strayed W M2 (initLeafIrState M2 f ([] ++ us ++ (fs ++ [.addr (readReg a0 8#5)]))
      (roomMem m0 (readReg a0 8#5) (M.tab.types.lay t).size)) := fun ⟨m, hm⟩ =>
    no_trap hns (reached hck (hL.trans hfr.symm) hE3 (G3.ends _ _ _ hm) nofun)
  refine ⟨h1, t, C, _, M3, hh, ht, hret, rfl, hout, hmi, fun x hx hw => ?_, fun hx => ?_⟩
  · obtain ⟨x1, e1, e2⟩ := grow_run (mild_fn hmi) h2 room_over hold.ok hx hw
    have hw1 : ∀ w, x1 ≠ .wrong w := by
      intro w he
      subst he
      cases x with
      | ret v m => obtain ⟨_, h, _⟩ := e2; cases h
      | trap k st m => obtain ⟨_, h, _⟩ := e2; cases h
      | wrong w => exact hw w rfl
    obtain ⟨x2, e3, e4⟩ := Leaf.Lower.sim_ends H.low hsim hns (Gc.ends _ _ _ e1) hw1
    rw [hC.tab] at e4
    exact ⟨x1, x2, e2, e4, reached hck (hL.trans hfr.symm) hE3 (G3.ends _ _ _ e3) fun w h => not_wrong (h ▸ e4)⟩
  · exact closedAt_forever hck (hL.trans hfr.symm) hE3
      (G3.forever _ _ (Leaf.Lower.sim_forever H.low hsim hns (Gc.forever _ _ (grow_run_forever (mild_fn hmi) h2 room_over hold.ok hx))))

theorem mem_out {A : BitVec 64} {k : Nat} (H0 : MemHolds L c m0 a0) (hS : Space L c m0 a0 A k) {n m m1 m' : Ir.Mem} {a : A64.State}
    (K : Kept m0 n) (S : Side m0 (roomMem m0 A k) n m) (hl : m.Less m1) (hv : m1.live = m.live) (hv' : m'.live = m1.live)
    (ho : Leaf.Agg.Outside A k m1 m') (H : MemHolds L c m' a) : MemHolds L c n a :=
  mem_low H0 K (fun a b ha h => by
    rw [out_same hS.away ho ha]
    exact hl.1 a b ((S.same a ha).trans h)) (fun r hr hz => by rw [hv', hv, S.live']; exact S.over.live r hr hz) H

theorem lowOut_sound {x : Ir.End} (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hCheck : checkLow cfg M r c hint tenv f = .ok ())
    (hp : ∀ hd, M.head? f = some hd → hidden M.tab.types 1 hd = true) (hL : L.frameMode = hint.frameMode) (hH : L.frameMode.holes = [])
    (hE : OutEntry M f L c args m0 a0) (hIr : IrEndsInit W M (initLeafIrState M f args m0) x) : OutReached M f L c tenv a0 x := by
  obtain ⟨hd, t, C, O, M3, hh, ht, hret, hb, hC, hmi, hends, _⟩ := out_core (W := W) hr hCheck hp hL hH hE
  have hS := hE.2 _ _ hh ht
  have hm0 := hE.1.holds
  have hE1 := hE.1
  obtain ⟨_, b0, _, hb0, _⟩ := hE1
  have hk := Leaf.Lower.kept_run (mild_fn hmi) hb0 hm0.ok hIr
  cases x with
  | wrong w => trivial
  | trap k st n =>
    obtain ⟨x1, x2, ⟨m, rfl, S⟩, ⟨m', rfl, e1, e2⟩, j, t', r1, r2⟩ := hends _ hIr nofun
    exact ⟨j, t', r1, trap_low (fun _ h => mem_out hm0 hS hk S e1 e2 rfl (fun _ _ => rfl) h) r2⟩
  | ret v n =>
    obtain ⟨x1, x2, ⟨m, rfl, S⟩, h2, h3⟩ := hends _ hIr nofun
    cases v with
    | none =>
      obtain ⟨_, _, _, _, _, h⟩ := h2
      rw [hC] at h
      cases h
    | some v =>
      unfold EndRel at h2
      dsimp only at h2
      rw [hC] at h2
      obtain ⟨t2, m1, m', g1, rfl, l1, l2, l3, _, l5, l6⟩ := h2
      cases hret.symm.trans g1
      rw [hb] at h3
      obtain ⟨j, a', r1, _, _, r2, r3, r4, r5, r6, r7, r8, r9, r10, _⟩ := h3
      refine ⟨j, a', r1, r2, r3, r4, mem_out hm0 hS hk S l1 l2 l3 l5 ⟨r5, r6, r7, r8, r9, r10⟩, hd, t, v, hh, ht, rfl,
        fun i hi => (r10 ⟨readReg a0 8#5, (M.tab.types.lay t).size, .slot⟩ (by rw [l3, l2, S.live']; exact List.mem_cons_self) i hi).1,
        fun j b hj => ?_⟩
      have hj1 : j < (M.tab.types.lay t).size := by
        have := (List.getElem?_eq_some_iff.mp hj).1
        rwa [Ir.store_length] at this
      exact (r10 ⟨readReg a0 8#5, (M.tab.types.lay t).size, .slot⟩ (by
        rw [l3, l2, S.live']; exact List.mem_cons_self) j hj1).2 b (l6 j b hj)

theorem lowOut_forever (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hCheck : checkLow cfg M r c hint tenv f = .ok ())
    (hp : ∀ hd, M.head? f = some hd → hidden M.tab.types 1 hd = true) (hL : L.frameMode = hint.frameMode) (hH : L.frameMode.holes = [])
    (hE : OutEntry M f L c args m0 a0) (hIr : IrForeverInit W M (initLeafIrState M f args m0)) : RunsForever c tenv a0 a0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩ := out_core (W := W) hr hCheck hp hL hH hE
  exact h hIr

end Out

theorem checkMore_ok {cfg : CheckConfig} {M : Ir.Module} {rs : Option (Array Nat)} {c : Code} {hint : FnHint} {tenv : TrapEnv}
    {f : Ir.FnId} (h : checkMore cfg M rs c hint tenv f = .ok ()) :
    A64Leaf.Agg.checkAll cfg M c hint tenv f = .ok () ∨ ∃ r, rs = some r ∧ checkLow cfg M r c hint tenv f = .ok () := by
  unfold checkMore at h
  split at h
  · rename_i hk; exact .inl hk
  · split at h
    · cases h
    · rename_i r
      split at h
      · cases h
      · split at h
        · rename_i hk; exact .inr ⟨r, rfl, hk⟩
        · cases h

end A64Leaf.Low

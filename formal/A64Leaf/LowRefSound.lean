import A64Leaf.LowSound
import A64Leaf.LowRef
import A64Leaf.Area

set_option autoImplicit false

namespace A64Leaf.Low

open Leaf (Loc Abi Held ArgsHeld ImageAt)
open Leaf.Agg (hidden lenOf argLocs retLen regRead roomMem room_over room_room room_ok Side out_same grow_run grow_run_forever EndGrown Over Away)
open Leaf.Lower (Cfg Out MadeRef EndRel EndKept Kept One Strayed made_ref ref_init ref_spill mild_fn mildFn noStray lowerRef headOf RefArgs refTys
  refParam ref_snd tyOne wordsOf ty_one len_is num_rep ptr_rep ret_held len_two regsOf byRef)
open A64Leaf.Agg (AggExit AggReached OutExit OutReached Space MemHolds mem_room tryHints_ok argRegs retRegs abiOf closedAt_shape arg_reg)

def RefEntry (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (args : List Ir.Val) (m0 : Ir.Mem) (a0 : A64.State)
    (as : List (BitVec 64 × Nat)) : Prop :=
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
    RefArgs M.tab.types (readReg a0) a0.mem h.params args argRegs as ∧
    Clear L c a0 m0 as

def RefOutEntry (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (args : List Ir.Val) (m0 : Ir.Mem) (a0 : A64.State)
    (as : List (BitVec 64 × Nat)) : Prop :=
  RefEntry M f L c args m0 a0 as ∧ ∀ h t, M.head? f = some h → h.ret = some t →
    Space L c (areasMem a0.mem m0 as) a0 (readReg a0 8#5) (M.tab.types.lay t).size

theorem RefEntry.outside {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    {as : List (BitVec 64 × Nat)} (h : RefEntry M f L c args m0 a0 as) : c.inBounds (readReg a0 A64.Reg.lr) 1 = false := by
  obtain ⟨_, _, _, _, _, ho, _⟩ := h
  exact ho

theorem RefEntry.holds {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    {as : List (BitVec 64 × Nat)} (h : RefEntry M f L c args m0 a0 as) : MemHolds L c m0 a0 := by
  obtain ⟨_, _, _, _, _, _, h5, _, h7, h8, h9, h10, h11, _⟩ := h
  exact ⟨h5, h7, h8, h9, h10, h11⟩

theorem RefEntry.areas {M : Ir.Module} {f : Ir.FnId} {L : Layout} {c : Code} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State}
    {as : List (BitVec 64 × Nat)} (h : RefEntry M f L c args m0 a0 as) : MemHolds L c (areasMem a0.mem m0 as) a0 ∧
      Over m0 (areasMem a0.mem m0 as) ∧ ∀ a ∈ as, Leaf.Lower.Shown (areasMem a0.mem m0 as) a0.mem a := by
  have h0 := h.holds
  obtain ⟨_, _, _, _, _, _, _, h6, _, _, _, _, _, _, _, _, h15⟩ := h
  exact areas_ok h6 h0 h15

theorem mem_ref {L : Layout} {c : Code} {m0 mA n m m1 m' : Ir.Mem} {a0 a : A64.State} (H0 : MemHolds L c m0 a0) (K : Kept m0 n) (S : Side m0 mA n m)
    (hl : m.Less m1) (hv : m1.live = m.live) (hv' : m'.live = m1.live) (hs : ∀ x, (∃ r ∈ m0.live, r.has x 1 = true) → m'.byte x = m1.byte x)
    (H : MemHolds L c m' a) : MemHolds L c n a :=
  mem_low H0 K (fun a b ha h => by
    rw [hs a ha]
    exact hl.1 a b ((S.same a ha).trans h)) (fun r hr hz => by rw [hv', hv, S.live']; exact S.over.live r hr hz) H

theorem ref_word_ok {cfg : CheckConfig} {M : Ir.Module} {r : Array Nat} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    {w : Nat} {rr : A64.Reg} (h : refWord cfg M r c hint tenv f w rr = .ok ()) :
    ∃ C M' hint', lowerRef M r f w (false, false) (fun _ => ([], [])) = some (C, M') ∧ hint'.frameMode = hint.frameMode ∧
      checkClosedAt rr cfg M' c hint' tenv f = .ok () := by
  unfold refWord at h
  split at h
  · cases h
  · rename_i C M' hs
    obtain ⟨x, hx, hk⟩ := tryHints_ok h
    exact ⟨C, M', x, hs, ways_frame hx, hk⟩

theorem ref_words_ok {cfg : CheckConfig} {M : Ir.Module} {r : Array Nat} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId} :
    ∀ {rs : List A64.Reg} {w : Nat}, refWords cfg M r c hint tenv f w rs = .ok () → ∀ (k : Nat) (x : A64.Reg),
      rs[k]? = some x → refWord cfg M r c hint tenv f (w + k) x = .ok ()
  | [], _, _, _, _, h => by cases h
  | x :: rs, w, h, k, y, hr => by
    simp only [refWords] at h
    split at h
    · cases h
    · rename_i hk
      cases k with
      | zero => cases hr; exact hk
      | succ k => rw [Nat.add_comm k 1, ← Nat.add_assoc]; exact ref_words_ok h k y hr

theorem ref_out_ok {cfg : CheckConfig} {M : Ir.Module} {r : Array Nat} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId} {n : Nat}
    (h : refOut cfg M r c hint tenv f n = .ok ()) :
    ∃ C M1 M2 hint', lowerRef M r f 0 (true, false) (fillers n) = some (C, M1) ∧ closeFn M1 f = .ok M2 ∧
      hint'.frameMode = hint.frameMode ∧ checkClosedAt 0#5 cfg M2 c hint' tenv f = .ok () := by
  unfold refOut at h
  split at h
  · cases h
  · rename_i C M1 h1
    split at h
    · cases h
    · rename_i M2 h2
      obtain ⟨x, hx, hk⟩ := tryHints_ok h
      have hf := ways_frame hx
      exact ⟨C, M1, M2, { x with wide := true }, h1, h2, hf, hk⟩

theorem ref_parts {cfg : CheckConfig} {M : Ir.Module} {r : Array Nat} {c : Code} {hint : FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (h : checkRef cfg M r c hint tenv f = .ok ()) :
    ∃ hd M1, M.head? f = some hd ∧ noStray tenv c = true ∧ mildFn M f = true ∧ closeFn M f = .ok M1 ∧
      (hidden M.tab.types 1 hd = true → refOut cfg M1 r c hint tenv f (hd.params.map (refLen M.tab.types)).sum = .ok ()) ∧
      (hidden M.tab.types 1 hd = false → refWords cfg M1 r c hint tenv f 0 (retRegs.take (max 1 (retLen M.tab.types hd))) = .ok ()) := by
  unfold checkRef at h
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

theorem grown_right {n0 m0 : Ir.Mem} {x x1 : Ir.End} (h : EndGrown n0 m0 x x1) (hw : ∀ w, x ≠ .wrong w) : ∀ w, x1 ≠ .wrong w := by
  intro w he
  subst he
  cases x with
  | ret v m => obtain ⟨_, h, _⟩ := h; cases h
  | trap k st m => obtain ⟨_, h, _⟩ := h; cases h
  | wrong w => exact hw w rfl

theorem ends_back {W : Ir.World} {M : Ir.Module} {n : Nat} {s s' : Ir.State} {x : Ir.End} (h : IrRunsInitN W M n s s') (k : IrEndsInit W M s' x) :
    IrEndsInit W M s x := by
  obtain ⟨u, c, h1, h2⟩ := k
  exact ⟨u, c, Leaf.Agg.runs_of_n h h1, h2⟩

theorem forever_back {W : Ir.World} {M : Ir.Module} {n : Nat} {s s' : Ir.State} (h : IrRunsInitN W M n s s') (k : IrForeverInit W M s') :
    IrForeverInit W M s := by
  induction h with
  | zero _ => exact k
  | succ h1 _ ih =>
    obtain ⟨g, h2, h3⟩ := ih k
    refine ⟨fun i => match i with | 0 => _ | i + 1 => g i, rfl, fun i => ?_⟩
    cases i with
    | zero => rw [← h2] at h1; exact h1
    | succ i => exact h3 i

section Words

variable {cfg : CheckConfig} {W : Ir.World} {M M1 : Ir.Module} {r : Array Nat} {c : Code} {hint : FnHint} {tenv : TrapEnv}
  {f : Ir.FnId} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State} {as : List (BitVec 64 × Nat)}

theorem ref_word_run (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hL : L.frameMode = hint.frameMode) (hH : L.frameMode.holes = []) (hE : RefEntry M f L c args m0 a0 as)
    {hd : Ir.Head} (hh : M.head? f = some hd) (hs : noStray tenv c = true) (hmi : mildFn M f = true)
    (hM : closeFn M f = .ok M1) {w : Nat} {rr : A64.Reg} (h : refWord cfg M1 r c hint tenv f w rr = .ok ()) :
    ∃ C M' h1, C.word = w ∧ C.out = none ∧ C.ret = hd.ret ∧ C.tools.ok M.tab.types = true ∧ M'.tab = M.tab ∧
      M'.head? f = some h1 ∧ h1.ret = (headOf M.tab.types C hd []).ret ∧
      (∀ x, IrEndsInit W M (initLeafIrState M f args m0) x → (∀ w, x ≠ .wrong w) →
        ∃ x1 x', EndGrown m0 (areasMem a0.mem m0 as) x x1 ∧ EndRel M.tab.types C 0#64 x1 x' ∧ EndReachedAt rr M' f L c tenv a0 a0 x') ∧
      (IrForeverInit W M (initLeafIrState M f args m0) → RunsForever c tenv a0 a0) := by
  obtain ⟨C, M', hint', hlo, hfr, hck⟩ := ref_word_ok h
  have hC := close_same hM
  have Gc := close_goal W M M1 f hM
  have hS := Leaf.Lower.ranks_sane hr
  obtain ⟨h1, h1', H⟩ := made_ref (by rw [hC.tab]; exact hS) hlo
  obtain ⟨hd', arr, b2, G⟩ := closedAt_shape hck
  have hh1 : h1 = hd := by
    have := H.head
    rw [hC.head, hh] at this
    exact (Option.some.inj this).symm
  subst hh1
  obtain ⟨hA, hov, hsh⟩ := hE.areas
  have hold := hE.holds
  obtain ⟨hd2, b0, h1a, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _⟩ := hE
  cases hh.symm.trans h1a
  obtain ⟨b1, hb1, _⟩ := hC.insts 0 b0 h2
  obtain ⟨b, hb, hpar, _⟩ := hC.first b1 hb1
  cases h2.symm.trans hb
  have hT := H.low.tools
  rw [hC.tab] at hT
  obtain ⟨k0, us, k1, k2, k3, k4⟩ := ref_spill hT h14 hsh
  rw [← h3, ← hpar] at k0 k1 k2 k4
  have hb2 : M'.block? f 0 = some b2 := by
    unfold Ir.Module.block?
    rw [G.body]
    exact G.first
  have p1 := H.first hb1 hb2
  rw [List.nil_append, List.append_nil] at p1
  have hpt : hd'.params = (b1.params.map Prod.snd).flatMap (refTys M.tab.types C.tools) := by
    rw [← G.params, p1, ref_snd, hC.tab]
  have htab : M'.tab = M.tab := H.low.tab.trans hC.tab
  have hout : C.out = none := H.out
  have hE' : EntryRel M' f L c us (areasMem a0.mem m0 as) a0 := by
    refine ⟨hd', b2, G.head, hb2, G.variadic, G.altstack, G.hasBody, G.params, G.slots, by rw [hpt, k2], by rw [hL, ← hfr]; exact G.few, G.scalar, G.ret,
      h4, hA.ok, h6, hA.disjoint, hA.code, hA.text, h10.of_tab htab, hA.agree, h12, h13, fun k t v a b => ?_⟩
    rw [htab, argWord_plain hH]
    have hk8 : k < 8 := by
      have := (List.getElem?_eq_some_iff.mp b).1
      have : argRegs.length = 8 := rfl
      omega
    exact k4 k t v _ (by rw [← hpt]; exact a) b (arg_reg k hk8)
  obtain ⟨j, n, s', hrun, hsim⟩ := ref_init (W := W) (A := 0#64) H (lv := []) (tv := []) hb1 hb2 (by rw [hC.tab]; exact k1)
    (by rw [k0, List.length_map]) (by rw [hC.tab]; exact k2)
    hA.ok.fits rfl rfl (fun _ _ h => by rw [hout] at h; cases h) (fun O h => by rw [hout] at h; cases h)
  rw [List.nil_append, List.append_nil] at hrun
  have hns : ¬ Strayed W M' s' := fun hst => by
    obtain ⟨m, hm⟩ := hst.back hrun
    exact no_trap hs (reached hck (hL.trans hfr.symm) hE' hm nofun)
  refine ⟨C, M', _, H.word, hout, H.ret, hT, htab, H.head', by rw [H.ret', hC.tab], fun x hx hw => ?_, fun hx => ?_⟩
  · obtain ⟨x1, e0, g0⟩ := grow_run (mild_fn hmi) h2 hov hold.ok hx hw
    obtain ⟨x', e1, e2⟩ := Leaf.Lower.sim_ends H.low hsim hns (Gc.ends _ _ _ e0) (grown_right g0 hw)
    rw [hC.tab] at e2
    exact ⟨x1, x', g0, e2, reached hck (hL.trans hfr.symm) hE' (ends_back hrun e1) fun w h => not_wrong (h ▸ e2)⟩
  · exact closedAt_forever hck (hL.trans hfr.symm) hE'
      (forever_back hrun (Leaf.Lower.sim_forever H.low hsim hns (Gc.forever _ _ (grow_run_forever (mild_fn hmi) h2 hov hold.ok hx))))

theorem refWords_sound {x : Ir.End} (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hCheck : checkRef cfg M r c hint tenv f = .ok ())
    (hp : ∀ hd, M.head? f = some hd → hidden M.tab.types 1 hd = false) (hL : L.frameMode = hint.frameMode) (hH : L.frameMode.holes = [])
    (hE : RefEntry M f L c args m0 a0 as) (hIr : IrEndsInit W M (initLeafIrState M f args m0) x) : AggReached M f L c tenv a0 x := by
  obtain ⟨hd, M1, hh, hns, hmi, hM, _, hall⟩ := ref_parts hCheck
  have hp := hp hd hh
  have hall := ref_words_ok (hall hp)
  have hold := hE.holds
  have hE' := hE
  obtain ⟨_, b0, _, hb0, _⟩ := hE'
  have hk := Leaf.Lower.kept_run (mild_fn hmi) hb0 hold.ok hIr
  obtain ⟨C, M', h1, q1, q2, q3, q4, q5, q6, _, R, _⟩ := ref_word_run (W := W) hr hL hH hE hh hns hmi hM (hall 0 _ (first_reg _))
  cases x with
  | wrong w => trivial
  | trap k st m =>
    obtain ⟨x1, x', ⟨m1, rfl, S⟩, ⟨m', rfl, e1, e2⟩, j, t, r1, r2⟩ := R _ hIr nofun
    exact ⟨j, t, r1, trap_low (fun _ h => mem_ref hold hk S e1 e2 rfl (fun _ _ => rfl) h) r2⟩
  | ret v m =>
    obtain ⟨x1, x', ⟨m1, rfl, S⟩, e1, e2⟩ := R _ hIr nofun
    cases v with
    | none =>
      obtain ⟨m', rfl, e3, e4, e5, _⟩ := e1
      obtain ⟨k, a', hs, hd', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, _⟩ := e2
      have K := mem_ref hold hk S e3 e4 rfl (fun _ _ => rfl) ⟨g5, g6, g7, g8, g9, g10⟩
      refine ⟨k, a', hs, hd, hh, g2, g3, g4, K.ok, K.disjoint, K.code, K.text, K.frame, K.agree, ?_⟩
      rw [← q3, e5]; trivial
    | some v =>
      unfold EndRel at e1
      dsimp only at e1
      rw [q2] at e1
      obtain ⟨t, us, y, m', e3, e4, e5, rfl, e6, e7⟩ := e1
      obtain ⟨k, a', hs, hd', g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, _⟩ := e2
      have K := mem_ref hold hk S e6 e7 rfl (fun _ _ => rfl) ⟨g5, g6, g7, g8, g9, g10⟩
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
        obtain ⟨C2, M2, h2, s1, s2, s3, s4, s5, s6, s7, R2, _⟩ := ref_word_run (W := W) hr hL hH hE hh hns hmi hM this
        obtain ⟨x3, x2, ⟨m3, rfl, _⟩, f1, f2⟩ := R2 _ hIr nofun
        unfold EndRel at f1
        dsimp only at f1
        rw [s2] at f1
        obtain ⟨t2, us2, y2, m2, v1, v2, v3, rfl, _, _⟩ := f1
        cases (s3.symm.trans v1).symm.trans ht
        obtain ⟨k2, a2, hst2, hd2, z1, _, _, _, _, _, _, _, _, _, z2⟩ := f2
        obtain rfl : a2 = a' := ret_same hE.outside hst2 hs
        rw [s6] at z1
        cases z1
        have hrt : h2.ret = (tyOne M.tab.types C2.tools t)[w]? := by
          rw [s7]
          unfold headOf
          dsimp only
          rw [s2, s3, ht, s1]
          rfl
        rw [hrt, s5] at z2
        cases hty : (tyOne M.tab.types C2.tools t)[w]? with
        | none => rw [hty] at z2; exact z2.elim
        | some t' => rw [hty] at z2; exact ⟨us2, y2, C2.tools, t', v2, s1 ▸ v3, s4, hty, z2⟩

theorem refWords_forever (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hCheck : checkRef cfg M r c hint tenv f = .ok ())
    (hp : ∀ hd, M.head? f = some hd → hidden M.tab.types 1 hd = false) (hL : L.frameMode = hint.frameMode) (hH : L.frameMode.holes = [])
    (hE : RefEntry M f L c args m0 a0 as) (hIr : IrForeverInit W M (initLeafIrState M f args m0)) : RunsForever c tenv a0 a0 := by
  obtain ⟨hd, M1, hh, hns, hmi, hM, _, hall⟩ := ref_parts hCheck
  have hall := ref_words_ok (hall (hp hd hh))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, R⟩ := ref_word_run (W := W) hr hL hH hE hh hns hmi hM (hall 0 _ (first_reg _))
  exact R hIr

end Words

theorem away_back {m n : Ir.Mem} {A : BitVec 64} {k : Nat} (h : Over m n) (H : Away n A k) : Away m A k where
  fits := H.fits
  pos := H.pos
  away r hr i hi := by
    cases hc : r.has (A + BitVec.ofNat 64 i) 1 with
    | false => rfl
    | true =>
      have := H.away r (h.live r hr (by simpa using Leaf.Agg.nonzero_of_has hc)) i hi
      rw [hc] at this
      cases this

theorem reach_over {m n : Ir.Mem} {P : BitVec 64} {k : Nat} (h : Over m n) (H : m.reach P k false = none) : n.reach P k false = none := by
  unfold Ir.Mem.reach at H ⊢
  split at H
  · rename_i hz; rw [ite_eq_left hz]
  · rename_i hz
    rw [ite_eq_right hz]
    split at H
    · rename_i ha
      obtain ⟨r, h2, h3⟩ := List.any_eq_true.mp ha
      rw [ite_eq_left]
      refine List.any_eq_true.mpr ⟨r, h.live r h2 fun h0 => ?_, h3⟩
      unfold Ir.Region.has at h3
      simp only [Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at h3
      omega
    · split at H <;> cases H

theorem spill_over {T : Ir.Types} {m n : Ir.Mem} {ts : List Ir.Ty} {vs us : List Ir.Val} (H : Leaf.Lower.RefSpill T m ts vs us) (hk : m.Ok) (h : Over m n) :
    Leaf.Lower.RefSpill T n ts vs us := by
  have key : ∀ {a : BitVec 64} {b : UInt8}, m.byte a = some b → n.byte a = some b := fun hb => (h.same _ (hk.tidy _ _ hb)).trans hb
  induction H with
  | nil => exact .nil
  | plain h1 h2 _ ih => exact .plain h1 h2 ih
  | ref h1 h2 _ ih =>
    refine .ref h1 ⟨h2.ok, h2.many, reach_over h h2.reach, fun j hj => ?_, fun j b hj => key (h2.image j b hj)⟩ ih
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h2.full j hj)
    rw [key hb]; rfl

section Out

variable {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {r : Array Nat} {c : Code} {hint : FnHint} {tenv : TrapEnv}
  {f : Ir.FnId} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : A64.State} {as : List (BitVec 64 × Nat)}

theorem refs_sum {T : Ir.Types} {K : Leaf.Lower.Tools} : ∀ ts : List Ir.Ty, (ts.map (refLen T)).sum = (ts.flatMap (refTys T K)).length
  | [] => rfl
  | t :: ts => by
    rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, refs_sum (K := K) ts]
    congr 1
    unfold refLen refTys
    split
    · rfl
    · rw [ty_one, len_is]; rfl

theorem ref_core (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hCheck : checkRef cfg M r c hint tenv f = .ok ())
    (hp : ∀ hd, M.head? f = some hd → hidden M.tab.types 1 hd = true) (hL : L.frameMode = hint.frameMode) (hH : L.frameMode.holes = []) (hE : RefOutEntry M f L c args m0 a0 as) :
    ∃ (hd : Ir.Head) (t : Ir.Ty) (C : Cfg) (O : Out) (M3 : Ir.Module),
      M.head? f = some hd ∧ hd.ret = some t ∧ C.ret = some t ∧ O.back = false ∧ C.out = some O ∧ mildFn M f = true ∧
      (∀ x, IrEndsInit W M (initLeafIrState M f args m0) x → (∀ w, x ≠ .wrong w) →
        ∃ x1 x2, EndGrown m0 (roomMem (areasMem a0.mem m0 as) (readReg a0 8#5) (M.tab.types.lay t).size) x x1 ∧
          EndRel M.tab.types C (readReg a0 8#5) x1 x2 ∧ EndReachedAt 0#5 M3 f L c tenv a0 a0 x2) ∧
      (IrForeverInit W M (initLeafIrState M f args m0) → RunsForever c tenv a0 a0) := by
  obtain ⟨hd, M1, hh, hns, hmi, hM, hst, _⟩ := ref_parts hCheck
  have hhid := hp hd hh
  obtain ⟨C, M2, M3, hint', hlo, hM3, hfr, hck⟩ := ref_out_ok (hst hhid)
  have hC := close_same hM
  have hC3 := close_same hM3
  have Gc := close_goal W M M1 f hM
  have G3 := close_goal W M2 M3 f hM3
  have hS := Leaf.Lower.ranks_sane hr
  obtain ⟨h1, h1', H⟩ := made_ref (by rw [hC.tab]; exact hS) hlo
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
  obtain ⟨hA, hov, hsh⟩ := hE1.areas
  obtain ⟨hd2, b0, h1a, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, _⟩ := hE1
  cases hh.symm.trans h1a
  obtain ⟨b1, hb1, _⟩ := hC.insts 0 b0 h2
  obtain ⟨b, hb, hpar, _⟩ := hC.first b1 hb1
  cases h2.symm.trans hb
  have hT := H.low.tools
  rw [hC.tab] at hT
  obtain ⟨k0, us, k1, k2, k3, k4⟩ := ref_spill hT h14 hsh
  rw [refs_sum (K := C.tools), ← k2] at H
  have k3 : us.length ≤ 8 := k3
  rw [← h3, ← hpar] at k0 k1 k2 k4
  obtain ⟨_, b2, _, hb2, _⟩ := H.start b1 hb1
  obtain ⟨b5, hb5, _⟩ := hC3.insts 0 b2 hb2
  obtain ⟨b6, hb6, hp5, _⟩ := hC3.first b5 hb5
  cases hb2.symm.trans hb6
  have hb3 : M3.block? f 0 = some b3 := by
    unfold Ir.Module.block?
    rw [G.body]
    exact G.first
  obtain rfl : b5 = b3 := Option.some.inj (hb5.symm.trans hb3)
  have p1 := H.first hb1 hb2
  unfold fillers at p1
  rw [hout] at p1
  simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append] at p1
  have hlp : (b1.params.flatMap (refParam M1.tab.types C)).length = us.length := by
    rw [k2, ← List.length_map (f := Prod.snd), ref_snd, hC.tab]
  have hpt : hd'.params = (b1.params.map Prod.snd).flatMap (refTys M.tab.types C.tools) ++
      ((List.range (8 - us.length)).map (fun _ => C.tools.kit.len) ++ [C.tools.kit.ptr]) := by
    rw [← G.params, hp5, p1, List.map_append, ref_snd, hC.tab]
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
    rfl
  have htab : M3.tab = M.tab := (hC3.tab.trans H.low.tab).trans hC.tab
  let fs := (List.range (8 - us.length)).map fun i => Ir.Val.int (readReg a0 (BitVec.ofNat 5 (us.length + i))).toNat
  have hfs : fs.length = 8 - us.length := by simp [fs]
  have hE3 : EntryRel M3 f L c ([] ++ us ++ (fs ++ [.addr (readReg a0 8#5)]))
      (roomMem (areasMem a0.mem m0 as) (readReg a0 8#5) (M.tab.types.lay t).size) a0 := by
    have hr := mem_room h6 hA hS2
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
  have hroom := room_room hS2.away hA.ok
  have hov2 : Over m0 (roomMem (areasMem a0.mem m0 as) (readReg a0 8#5) (M.tab.types.lay t).size) := over_trans hov room_over
  have hret : C.ret = some t := H.ret.trans ht
  obtain ⟨j, n, s', hrun, hsim⟩ := ref_init (W := W) (A := readReg a0 8#5) H (lv := []) (tv := fs ++ [.addr (readReg a0 8#5)])
    (m := roomMem (areasMem a0.mem m0 as) (readReg a0 8#5) (M.tab.types.lay t).size) hb1 hb2
    (by rw [hC.tab]; exact spill_over k1 hA.ok room_over) (by rw [k0, List.length_map]) (by rw [hC.tab]; exact k2)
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
  have hns : ¬ Strayed W M2 s' := fun hst => by
    obtain ⟨m, hm⟩ := hst.back hrun
    exact no_trap hns (reached hck (hL.trans hfr.symm) hE3 (G3.ends _ _ _ hm) nofun)
  refine ⟨h1, t, C, _, M3, hh, ht, hret, rfl, hout, hmi, fun x hx hw => ?_, fun hx => ?_⟩
  · obtain ⟨x1, e1, e2⟩ := grow_run (mild_fn hmi) h2 hov2 hold.ok hx hw
    obtain ⟨x2, e3, e4⟩ := Leaf.Lower.sim_ends H.low hsim hns (Gc.ends _ _ _ e1) (grown_right e2 hw)
    rw [hC.tab] at e4
    exact ⟨x1, x2, e2, e4, reached hck (hL.trans hfr.symm) hE3 (G3.ends _ _ _ (ends_back hrun e3)) fun w h => not_wrong (h ▸ e4)⟩
  · exact closedAt_forever hck (hL.trans hfr.symm) hE3
      (G3.forever _ _ (forever_back hrun (Leaf.Lower.sim_forever H.low hsim hns
        (Gc.forever _ _ (grow_run_forever (mild_fn hmi) h2 hov2 hold.ok hx)))))

theorem refOut_sound {x : Ir.End} (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hCheck : checkRef cfg M r c hint tenv f = .ok ())
    (hp : ∀ hd, M.head? f = some hd → hidden M.tab.types 1 hd = true) (hL : L.frameMode = hint.frameMode) (hH : L.frameMode.holes = [])
    (hE : RefOutEntry M f L c args m0 a0 as) (hIr : IrEndsInit W M (initLeafIrState M f args m0) x) : OutReached M f L c tenv a0 x := by
  obtain ⟨hd, t, C, O, M3, hh, ht, hret, hb, hC, hmi, hends, _⟩ := ref_core (W := W) hr hCheck hp hL hH hE
  have hS := hE.2 _ _ hh ht
  have hm0 := hE.1.holds
  have hE1 := hE.1
  obtain ⟨hA, hov, _⟩ := hE1.areas
  have hAw := away_back hov hS.away
  obtain ⟨_, b0, _, hb0, _⟩ := hE1
  have hk := Leaf.Lower.kept_run (mild_fn hmi) hb0 hm0.ok hIr
  cases x with
  | wrong w => trivial
  | trap k st n =>
    obtain ⟨x1, x2, ⟨m, rfl, S⟩, ⟨m', rfl, e1, e2⟩, j, t', r1, r2⟩ := hends _ hIr nofun
    exact ⟨j, t', r1, trap_low (fun _ h => mem_ref hm0 hk S e1 e2 rfl (fun _ _ => rfl) h) r2⟩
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
      refine ⟨j, a', r1, r2, r3, r4, mem_ref hm0 hk S l1 l2 l3 (fun x hx => out_same hAw l5 hx) ⟨r5, r6, r7, r8, r9, r10⟩, hd, t, v, hh, ht, rfl,
        fun i hi => (r10 ⟨readReg a0 8#5, (M.tab.types.lay t).size, .slot⟩ (by rw [l3, l2, S.live']; exact List.mem_cons_self) i hi).1,
        fun j b hj => ?_⟩
      have hj1 : j < (M.tab.types.lay t).size := by
        have := (List.getElem?_eq_some_iff.mp hj).1
        rwa [Ir.store_length] at this
      exact (r10 ⟨readReg a0 8#5, (M.tab.types.lay t).size, .slot⟩ (by
        rw [l3, l2, S.live']; exact List.mem_cons_self) j hj1).2 b (l6 j b hj)

theorem refOut_forever (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hCheck : checkRef cfg M r c hint tenv f = .ok ())
    (hp : ∀ hd, M.head? f = some hd → hidden M.tab.types 1 hd = true) (hL : L.frameMode = hint.frameMode) (hH : L.frameMode.holes = [])
    (hE : RefOutEntry M f L c args m0 a0 as) (hIr : IrForeverInit W M (initLeafIrState M f args m0)) : RunsForever c tenv a0 a0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩ := ref_core (W := W) hr hCheck hp hL hH hE
  exact h hIr

end Out

theorem checkEvery_ok {cfg : CheckConfig} {M : Ir.Module} {rs : Option (Array Nat)} {c : Code} {hint : FnHint} {tenv : TrapEnv}
    {f : Ir.FnId} (h : checkEvery cfg M rs c hint tenv f = .ok ()) :
    A64Leaf.Agg.checkAll cfg M c hint tenv f = .ok () ∨
      ∃ r, rs = some r ∧ (checkLow cfg M r c hint tenv f = .ok () ∨ checkRef cfg M r c hint tenv f = .ok ()) := by
  unfold checkEvery at h
  split at h
  · rename_i hk
    rcases checkMore_ok hk with h1 | ⟨r, h1, h2⟩
    · exact .inl h1
    · exact .inr ⟨r, h1, .inl h2⟩
  · split at h
    · rename_i r _ _ _
      split at h
      · cases h
      · split at h
        · rename_i hk; exact .inr ⟨_, rfl, .inr hk⟩
        · cases h
    · cases h

end A64Leaf.Low

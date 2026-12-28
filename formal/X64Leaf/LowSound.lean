import X64Leaf.Low
import X64Leaf.AggOut
import Leaf.LowerMade

set_option autoImplicit false

namespace X64Leaf.Low

open A64Leaf (Code TrapEnv CheckConfig ValRep IrEndsInit IrForeverInit initLeafIrState isScalarTy CodeMatchesText)
open Leaf (Loc Abi Held ArgsHeld ImageAt Image Words)
open Leaf.Agg (hidden lenOf argLocs retLen regRead roomMem room_over room_room room_ok Side out_same grow_run grow_run_forever EndGrown read_regs)
open Leaf.Lower (Cfg Out MadeLow Params EndRel EndKept Kept Spill One Strayed made_low low_init args_spill mild_fn mildFn noStray lowerFn headOf
  tyOne wordsOf ty_one len_is num_rep ptr_rep param_types ret_held len_two)
open X64Leaf.Agg (AggEntry SpotEntry src_word AggExit AggReached OutEntry OutExit OutReached Space mem_room tryHints_ok retRegs abiOf bodyOf reach_same)
open Sim (ReachesAt ReachTrap)

theorem read_in {c : Code} {a : BitVec 64} {b : BitVec 8} (h : c.readU8 a = some b) : ∃ i, i < c.bytes.size ∧ a = c.base + BitVec.ofNat 64 i := by
  unfold Code.readU8 at h
  split at h
  · rename_i hb
    refine ⟨a.toNat - c.base.toNat, by omega, BitVec.eq_of_toNat_eq ?_⟩
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := a.isLt
    omega
  · cases h

theorem fault_same {a s : X64.State} {k : X64.FaultKind} (h : X64.step a = .fault k s) : s = a := by
  unfold X64.step at h
  dsimp only at h
  split at h
  · cases h; rfl
  · split at h
    · cases h
    · split at h <;> cases h
      rfl

theorem no_trap {c : Code} {tenv : TrapEnv} (h : noStray tenv c = true) {L : Layout} {a0 a : X64.State} {m : Ir.Mem} :
    ¬ ReachTrap L c tenv a0 a .divByZero none m := by
  rintro ⟨a', t, _, h2, h3⟩
  have hp := h3.place
  cases t with
  | call s =>
    obtain ⟨_, _, ⟨n, hn, _⟩, _⟩ := hp
    cases hn
  | ud2 s =>
    have hp : tenv.siteAt s.rip = some (.divByZero, none) := hp
    unfold runTrapStub at h2
    split at h2
    · rename_i hd
      split at h2
      · rename_i s' hs
        cases h2
        have hs := fault_same hs
        subst hs
        obtain ⟨b, hb⟩ : ∃ b, c.readU8 s.rip = some b := by
          cases hr : c.readU8 s.rip with
          | some b => exact ⟨b, rfl⟩
          | none =>
            have hn : decodeAt c s.rip = none := by
              unfold decodeAt X64.maxLen X64.fetch
              rw [hr]
              exact X64.decode_nil
            unfold decodeTrapStub at hd
            rw [hn] at hd
            dsimp only at hd
            split at hd
            · cases hd
            · split at hd
              · cases hd
              · unfold stubSet at hd
                rw [hn] at hd
                cases hd
        obtain ⟨i, h4, h5⟩ := read_in hb
        have := List.all_eq_true.mp h i (List.mem_range.mpr h4)
        unfold Leaf.Lower.isStray at this
        rw [← h5, hp] at this
        cases this
      · cases h2
    · split at h2
      · split at h2 <;> cases h2
      · cases h2
    · cases h2

theorem mem_low {L : Layout} {c : Code} {n0 n m' : Ir.Mem} {g0 g : X64.MemFn} (H0 : MemRel L c n0 g0) (K : Kept n0 n)
    (hb : ∀ a b, (∃ r ∈ n0.live, r.has a 1 = true) → n.byte a = some b → m'.byte a = some b)
    (hl : ∀ r ∈ n0.live, r.size ≠ 0 → r ∈ m'.live) (H : MemRel L c m' g) : MemRel L c n g := by
  have inn : ∀ r ∈ n0.live, ∀ i : Nat, i < r.size → r.has (r.base + BitVec.ofNat 64 i) 1 = true := fun r hr i hi =>
    A64Leaf.has_of_byte (H0.ok.fits r hr) hi
  refine ⟨K.ok, fun r hr => H0.disjoint r (K.live ▸ hr), H.code, fun r hr hk i hi => ?_, H.frame, fun r hr i hi => ?_, K.thread.trans H0.thread⟩
  · have hr0 : r ∈ n0.live := K.live ▸ hr
    have h3 := H0.text r hr0 hk i hi
    dsimp only at h3 ⊢
    rw [K.text r hr0 hk _ (inn r hr0 i hi)]
    exact h3
  · have hr0 : r ∈ n0.live := K.live ▸ hr
    obtain ⟨h1, h2⟩ := H.agree r (hl r hr0 (by omega)) i hi
    exact ⟨h1, fun b h => h2 b (hb _ b ⟨r, hr0, inn r hr0 i hi⟩ h)⟩

theorem ways_frame {C : Cfg} {M : Ir.Module} {hint : A64Leaf.FnHint} {f : Ir.FnId} {h : A64Leaf.FnHint}
    (hm : h ∈ ways C M hint f) : frameOfHint h = frameOfHint hint := by
  unfold ways at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl <;> rfl

theorem word_ok {cfg : CheckConfig} {M : Ir.Module} {r : Array Nat} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    {w : Nat} {rr : X64.Reg} (h : runWord cfg M r c hint tenv f w rr = .ok ()) :
    ∃ C M' hint', lowerFn M r f w (false, false) (fun _ => ([], [])) = some (C, M') ∧ frameOfHint hint' = frameOfHint hint ∧
      checkHead M' f hint.frame.holes.length = .ok () ∧ checkClosedAtX64 rr cfg M' c hint' tenv f = .ok () := by
  unfold runWord at h
  split at h
  · cases h
  · rename_i C M' hs
    split at h
    · cases h
    · rename_i hh
      obtain ⟨x, hx, hk⟩ := tryHints_ok h
      exact ⟨C, M', x, hs, ways_frame hx, hh, hk⟩

theorem words_ok {cfg : CheckConfig} {M : Ir.Module} {r : Array Nat} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv} {f : Ir.FnId} :
    ∀ {rs : List X64.Reg} {w : Nat}, runWords cfg M r c hint tenv f w rs = .ok () → ∀ (k : Nat) (x : X64.Reg),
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

theorem out_ok {cfg : CheckConfig} {M : Ir.Module} {r : Array Nat} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (h : runOut cfg M r c hint tenv f = .ok ()) :
    ∃ C M1 M2 hint', lowerFn M r f 0 (true, true) (fun C => (C.out.toList.map fun O => (O.ptr, C.tools.kit.ptr), [])) = some (C, M1) ∧
      closeFn M1 f = .ok M2 ∧ frameOfHint hint' = frameOfHint hint ∧ checkHead M2 f hint.frame.holes.length = .ok () ∧
      checkClosedAtX64 X64.Reg.rax cfg M2 c hint' tenv f = .ok () := by
  unfold runOut at h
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
        exact ⟨C, M1, M2, x, h1, h2, ways_frame hx, h3, hk⟩

theorem low_parts {cfg : CheckConfig} {M : Ir.Module} {r : Array Nat} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv} {f : Ir.FnId}
    (h : checkLow cfg M r c hint tenv f = .ok ()) :
    ∃ hd M1, M.head? f = some hd ∧ noStray tenv c = true ∧ mildFn M f = true ∧ closeFn M f = .ok M1 ∧
      (hidden M.tab.types 17 hd = true → runOut cfg M1 r c hint tenv f = .ok ()) ∧
      (hidden M.tab.types 17 hd = false → runWords cfg M1 r c hint tenv f 0 (retRegs.take (max 1 (retLen M.tab.types hd))) = .ok ()) := by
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
        cases ho : hidden M.tab.types 17 hd <;> rw [ho] at h <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h <;> split at h <;>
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

variable {cfg : CheckConfig} {W : Ir.World} {M M1 : Ir.Module} {r : Array Nat} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv}
  {f : Ir.FnId} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}

theorem abi_words {hd : Ir.Head} (hh : M.head? f = some hd) (hp : hidden M.tab.types 17 hd = false) :
    (abiOf M f).args = argLocs M.tab.types argRegs hd.params ∧ (abiOf M f).ret = retRegs.take (retLen M.tab.types hd) := by
  unfold abiOf
  rw [hh]
  dsimp only
  rw [hp, ite_eq_right (by decide)]
  unfold Leaf.Agg.abiFrom
  rw [hh]
  exact ⟨rfl, rfl⟩

structure WordEntry (M : Ir.Module) (f : Ir.FnId) (L : Layout) (c : Code) (args : List Ir.Val) (m0 : Ir.Mem) (a0 : X64.State) : Prop where
  head : ∃ (h : Ir.Head) (b0 : Ir.Block) (Reg : Type) (g : Reg → BitVec 64) (rs : List Reg),
    M.head? f = some h ∧ M.block? f 0 = some b0 ∧ b0.params.map Prod.snd = h.params ∧
    ArgsHeld (Leaf.Agg.regRead g) M.tab.types h.params args (argLocs M.tab.types rs h.params) ∧
    ∀ (n k : Nat) (x : Reg) (w : BitVec 64), n = (h.params.map (lenOf M.tab.types)).sum → n ≤ rs.length → k < n → rs[k]? = some x →
      L.argWord a0 n k = some w → g x = w
  layout : L.Ok c
  mem : MemRel L c m0 a0.mem
  pc : a0.rip = c.base
  sp : a0.gprs X64.Reg.rsp = L.entrySp
  retOut : c.inBounds (retAddr L a0) 1 = false
  fs : a0.fs = L.thread

theorem reg_entry (hE : AggEntry M f L c args m0 a0) (hH : L.frame.holes = [])
    (hp : ∀ hd, M.head? f = some hd → hidden M.tab.types 17 hd = false) : WordEntry M f L c args m0 a0 := by
  obtain ⟨hd, b0, h1, h2, h3, h4⟩ := hE.head
  rw [(abi_words h1 (hp hd h1)).1] at h4
  refine ⟨⟨hd, b0, _, _, argRegs, h1, h2, h3, h4, fun n k x w _ hn hk hx hw => ?_⟩, hE.layout, hE.mem, hE.pc, hE.sp, hE.retOut, hE.fs⟩
  rw [argWord_plain hH, hx] at hw
  exact Option.some.inj hw

theorem spot_entry (hE : SpotEntry M f L c args m0 a0) : WordEntry M f L c args m0 a0 := by
  obtain ⟨hd, b0, h1, h2, h3, h4⟩ := hE.head
  refine ⟨⟨hd, b0, _, _, _, h1, h2, h3, h4, fun n k x w hw hn hk hx hy => ?_⟩, hE.layout, hE.mem, hE.pc, hE.sp, hE.retOut, hE.fs⟩
  subst hw
  exact src_word hk hn hx hy

theorem word_run (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hL : L.frame = frameOfHint hint) (hE : WordEntry M f L c args m0 a0)
    {hd : Ir.Head} (hh : M.head? f = some hd) (hp : hidden M.tab.types 17 hd = false) (hs : noStray tenv c = true)
    (hM : closeFn M f = .ok M1) {w : Nat} {rr : X64.Reg} (h : runWord cfg M1 r c hint tenv f w rr = .ok ()) :
    ∃ C M' h1, C.word = w ∧ C.out = none ∧ C.ret = hd.ret ∧ C.tools.ok M.tab.types = true ∧ M'.tab = M.tab ∧
      M'.head? f = some (headOf M.tab.types C hd h1) ∧
      (∀ x, IrEndsInit W M (initLeafIrState M f args m0) x → (∀ w, x ≠ .wrong w) →
        ∃ x', EndRel M.tab.types C 0#64 x x' ∧ ReachesAt rr M' f L c tenv a0 a0 x') ∧
      (IrForeverInit W M (initLeafIrState M f args m0) → ForeverStop (leafStop c tenv (retAddr L a0)) a0) := by
  obtain ⟨C, M', hint', hlo, hfr, hhd, hck⟩ := word_ok h
  have hC := close_goal W M M1 f hM
  have hS := Leaf.Lower.ranks_sane hr
  obtain ⟨h1, bs', H⟩ := made_low (by rw [hC.tab]; exact hS) (fun _ _ => rfl) hlo
  obtain ⟨hd', b2, G⟩ := X64Leaf.head_shape hhd
  have hh1 : h1 = hd := by
    have := H.head
    rw [hC.head, hh] at this
    exact (Option.some.inj this).symm
  subst hh1
  obtain ⟨hd2, b0, _, _, rs, h1a, h2, h3, h4, h15⟩ := hE.head
  cases hh.symm.trans h1a
  obtain ⟨b1, hb1, hpar, _⟩ := hC.first b0 h2
  have hT := H.low.tools
  rw [hC.tab] at hT
  obtain ⟨us, k1, k2, k3, k4⟩ := args_spill hT h4
  have k5 : us.length = (h1.params.map (lenOf M.tab.types)).sum := by
    rw [k2]
    exact (lens_sum _).symm
  rw [← h3, ← hpar] at k1 k2 k4
  obtain ⟨p1, _, _⟩ := H.first hb1 G.block
  rw [List.nil_append, List.append_nil] at p1
  have hpt : hd'.params = (b1.params.map Prod.snd).flatMap (tyOne M.tab.types C.tools) := by
    rw [← G.params, p1, param_types, hC.tab]
  have htab : M'.tab = M.tab := H.low.tab.trans hC.tab
  have hout : C.out = none := H.out
  have hE' : EntryRelX64 M' f L c us m0 a0 := by
    refine ⟨⟨hd', b2, Shape.entry (L := L) (by rw [hL]; exact G) (by rw [hpt, k2]) fun k t v x a b d => ?_⟩,
      hE.layout, hE.mem, hE.pc, hE.sp, hE.retOut, hE.fs⟩
    have hku : k < us.length := (List.getElem?_eq_some_iff.mp b).1
    obtain ⟨y, hy⟩ : ∃ y, rs[k]? = some y := ⟨_, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le hku k3)⟩
    rw [show hd'.params.length = us.length by rw [hpt, k2]] at d
    rw [htab, ← h15 _ k y x k5 k3 hku hy d]
    exact k4 k t v y (by rw [← hpt]; exact a) b hy
  obtain ⟨n, hsim⟩ := low_init (A := 0#64) H (lv := []) (tv := []) hb1 G.block (by rw [hC.tab]; exact k1) (by rw [hC.tab]; exact k2)
    hE.mem.ok.fits rfl rfl (fun _ _ h => by rw [hout] at h; cases h) (fun O h => by rw [hout] at h; cases h)
  rw [List.nil_append, List.append_nil] at hsim
  have hns : ¬ Strayed W M' (initLeafIrState M' f us m0) := fun ⟨m, hm⟩ =>
    no_trap hs (Sim.closedAt_sound goals hck (hL.trans hfr.symm) hE' hm)
  refine ⟨C, M', _, H.word, hout, H.ret, hT, htab, by rw [← hC.tab]; exact H.head', fun x hx hw => ?_, fun hx => ?_⟩
  · obtain ⟨x', e1, e2⟩ := Leaf.Lower.sim_ends H.low hsim hns (hC.ends _ _ _ hx) hw
    rw [hC.tab] at e2
    exact ⟨x', e2, Sim.closedAt_sound goals hck (hL.trans hfr.symm) hE' e1⟩
  · exact Sim.closedAt_forever goals hck (hL.trans hfr.symm) hE' (Leaf.Lower.sim_forever H.low hsim hns (hC.forever _ _ hx))

theorem first_reg (n : Nat) : (retRegs.take (max 1 n))[0]? = some X64.Reg.rax := by
  have : max 1 n = (max 1 n - 1) + 1 := by omega
  rw [this]; rfl

theorem mem_less (H0 : MemRel L c m0 a0.mem) {n m' : Ir.Mem} {g : X64.MemFn} (K : Kept m0 n) (hl : n.Less m') (hv : m'.live = n.live)
    (H : MemRel L c m' g) : MemRel L c n g :=
  mem_low H0 K (fun a b _ h => hl.1 a b h) (fun r hr _ => by rw [hv, K.live]; exact hr) H

theorem lowWords_sound {x : Ir.End} (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hCheck : checkLow cfg M r c hint tenv f = .ok ())
    (hp : ∀ hd, M.head? f = some hd → hidden M.tab.types 17 hd = false) (hL : L.frame = frameOfHint hint)
    (hE : WordEntry M f L c args m0 a0) (hIr : IrEndsInit W M (initLeafIrState M f args m0) x) : AggReached M f L c tenv a0 x := by
  obtain ⟨hd, M1, hh, hns, hmi, hM, _, hall⟩ := low_parts hCheck
  have hp := hp hd hh
  have hall := words_ok (hall hp)
  obtain ⟨_, b0, _, _, _, _, hb0, _⟩ := hE.head
  have hk := Leaf.Lower.kept_run (mild_fn hmi) hb0 hE.mem.ok hIr
  obtain ⟨C, M', h1, q1, q2, q3, q4, q5, q6, R, _⟩ := word_run (W := W) hr hL hE hh hp hns hM (hall 0 _ (first_reg _))
  cases x with
  | wrong w => trivial
  | trap k st m =>
    obtain ⟨x', ⟨m', rfl, e1, e2⟩, a', t, r1, r2, r3⟩ := R _ hIr nofun
    exact ⟨a', t, r1, r2, r3.place, mem_less hE.mem hk e1 e2 r3.mem, r3.fs⟩
  | ret v m =>
    obtain ⟨x', e1, e2⟩ := R _ hIr nofun
    cases v with
    | none =>
      obtain ⟨m', rfl, e3, e4, e5, _⟩ := e1
      obtain ⟨a', hs, hx⟩ := e2
      refine ⟨a', hs, hx.pc, hx.sp, hx.regs, mem_less hE.mem hk e3 e4 hx.mem, hx.fs, hd, hh, ?_⟩
      rw [← q3, e5]; trivial
    | some v =>
      unfold EndRel at e1
      dsimp only at e1
      rw [q2] at e1
      obtain ⟨t, us, y, m', e3, e4, e5, rfl, e6, e7⟩ := e1
      obtain ⟨a', hs, hx⟩ := e2
      refine ⟨a', hs, hx.pc, hx.sp, hx.regs, mem_less hE.mem hk e6 e7 hx.mem, hx.fs, hd, hh, ?_⟩
      have ht : hd.ret = some t := q3.symm.trans e3
      rw [ht]
      dsimp only
      rw [(abi_words hh hp).2]
      have hrl : retLen M.tab.types hd = lenOf M.tab.types t := by unfold retLen; rw [ht]; rfl
      rw [hrl] at hall ⊢
      have each : ∀ (w : Nat) (rr : X64.Reg), (retRegs.take (max 1 (lenOf M.tab.types t)))[w]? = some rr → ∃ us z K t', One M.tab.types t v us ∧
          us[w]? = some z ∧ K.ok M.tab.types = true ∧ (tyOne M.tab.types K t)[w]? = some t' ∧ ValRep M.tab.types t' z (a'.gprs rr) := by
        intro w rr hr'
        have := hall w rr hr'
        rw [Nat.zero_add] at this
        obtain ⟨C2, M2, h2, s1, s2, s3, s4, s5, s6, R2, _⟩ := word_run (W := W) hr hL hE hh hp hns hM this
        obtain ⟨x2, f1, f2⟩ := R2 _ hIr nofun
        unfold EndRel at f1
        dsimp only at f1
        rw [s2] at f1
        obtain ⟨t2, us2, y2, m2, g1, g2, g3, rfl, _, _⟩ := f1
        cases (s3.symm.trans g1).symm.trans ht
        obtain ⟨a2, hst2, hx2⟩ := f2
        obtain rfl : a2 = a' := reach_same hst2 (.inl hx2.pc) hs (.inl hx.pc)
        obtain ⟨hd2, z1, z2⟩ := hx2.value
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
        | some t' => rw [hty] at z2; exact ⟨us2, y2, C2.tools, t', g2, s1 ▸ g3, s4, hty, z2⟩
      refine ret_held (rs := retRegs) ?_ ⟨us, e4⟩ each
      unfold hidden at hp
      rw [ht] at hp
      exact len_two hp

theorem lowWords_forever (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hCheck : checkLow cfg M r c hint tenv f = .ok ())
    (hp : ∀ hd, M.head? f = some hd → hidden M.tab.types 17 hd = false) (hL : L.frame = frameOfHint hint)
    (hE : WordEntry M f L c args m0 a0) (hIr : IrForeverInit W M (initLeafIrState M f args m0)) :
    ForeverStop (leafStop c tenv (retAddr L a0)) a0 := by
  obtain ⟨hd, M1, hh, hns, _, hM, _, hall⟩ := low_parts hCheck
  have hall := words_ok (hall (hp hd hh))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, R⟩ := word_run (W := W) hr hL hE hh (hp hd hh) hns hM (hall 0 _ (first_reg _))
  exact R hIr

end Words

section Out

variable {cfg : CheckConfig} {W : Ir.World} {M : Ir.Module} {r : Array Nat} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv}
  {f : Ir.FnId} {L : Layout} {args : List Ir.Val} {m0 : Ir.Mem} {a0 : X64.State}

theorem out_core (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hCheck : checkLow cfg M r c hint tenv f = .ok ())
    (hp : ∀ hd, M.head? f = some hd → hidden M.tab.types 17 hd = true) (hL : L.frame = frameOfHint hint) (hH : L.frame.holes = [])
    (hE : OutEntry M f L c args m0 a0) :
    ∃ (hd : Ir.Head) (t : Ir.Ty) (C : Cfg) (O : Out) (M3 : Ir.Module) (h1 : List Ir.Block),
      M.head? f = some hd ∧ hd.ret = some t ∧ C.ret = some t ∧ O.back = true ∧ C.out = some O ∧
      C.tools.ok M.tab.types = true ∧ M3.head? f = some (headOf M.tab.types C hd h1) ∧ M3.tab = M.tab ∧ mildFn M f = true ∧
      (∀ x, IrEndsInit W M (initLeafIrState M f args m0) x → (∀ w, x ≠ .wrong w) →
        ∃ x1 x2, EndGrown m0 (roomMem m0 (a0.gprs X64.Reg.rdi) (M.tab.types.lay t).size) x x1 ∧
          EndRel M.tab.types C (a0.gprs X64.Reg.rdi) x1 x2 ∧ ReachesAt X64.Reg.rax M3 f L c tenv a0 a0 x2) ∧
      (IrForeverInit W M (initLeafIrState M f args m0) → ForeverStop (leafStop c tenv (retAddr L a0)) a0) := by
  obtain ⟨hd, M1, hh, hns, hmi, hM, hst, _⟩ := low_parts hCheck
  have hhid := hp hd hh
  obtain ⟨C, M2, M3, hint', hlo, hM3, hfr, hhd, hck⟩ := out_ok (hst hhid)
  have hC := close_goal W M M1 f hM
  have hC3 := close_goal W M2 M3 f hM3
  have hS := Leaf.Lower.ranks_sane hr
  obtain ⟨h1, bs', H⟩ := made_low (by rw [hC.tab]; exact hS) (fun C h => by rw [h]; rfl) hlo
  obtain ⟨hd', b3, G⟩ := X64Leaf.head_shape hhd
  have hh1 : h1 = hd := by
    have := H.head
    rw [hC.head, hh] at this
    exact (Option.some.inj this).symm
  subst hh1
  have hout : C.out = some ⟨C.base * 4096, true⟩ := H.out
  obtain ⟨t, ht⟩ : ∃ t, h1.ret = some t := by
    unfold hidden at hhid
    split at hhid
    · rename_i t h; exact ⟨t, h⟩
    · cases hhid
  have hS2 := hE.space _ _ hh ht
  have hE1 := hE.entry
  obtain ⟨hd2, b0, h1a, h2, h3, h4⟩ := hE1.head
  cases hh.symm.trans h1a
  obtain ⟨b1, hb1, hpar, _⟩ := hC.first b0 h2
  have habi : (abiOf M f).args = argLocs M.tab.types (argRegs.drop 1) h1.params := by
    unfold abiOf
    rw [hh]
    dsimp only
    rw [ite_eq_left hhid]
    rfl
  rw [habi] at h4
  have hT := H.low.tools
  rw [hC.tab] at hT
  obtain ⟨us, k1, k2, k3, k4⟩ := args_spill hT h4
  rw [← h3, ← hpar] at k1 k2 k4
  obtain ⟨_, b2, _, hb2, _⟩ := H.start b1 hb1
  obtain ⟨b5, hb5, hp5, _⟩ := hC3.first b2 hb2
  obtain rfl : b5 = b3 := Option.some.inj (hb5.symm.trans G.block)
  obtain ⟨p1, _, _⟩ := H.first hb1 hb2
  rw [hout] at p1
  simp only [Option.toList_some, List.map_cons, List.map_nil, List.append_nil, List.singleton_append] at p1
  have hpt : hd'.params = C.tools.kit.ptr :: (b1.params.map Prod.snd).flatMap (tyOne M.tab.types C.tools) := by
    rw [← G.params, hp5, p1, List.map_cons, param_types, hC.tab]
  have htab : M3.tab = M.tab := (hC3.tab.trans H.low.tab).trans hC.tab
  have hE3 : EntryRelX64 M3 f L c (.addr (a0.gprs X64.Reg.rdi) :: us)
      (roomMem m0 (a0.gprs X64.Reg.rdi) (M.tab.types.lay t).size) a0 := by
    refine ⟨⟨hd', b5, Shape.entry (L := L) (by rw [hL]; exact G) ?_ fun k t v x a b d => ?_⟩, hE1.layout, mem_room hE1.layout hE1.mem hS2, hE1.pc, hE1.sp, hE1.retOut, hE1.fs⟩
    · rw [hpt, List.length_cons, List.length_cons, k2]
    · rw [htab]
      rw [argWord_plain hH] at d
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp d
      rw [hpt] at a
      cases k with
      | zero => cases a; cases b; cases hy; exact ptr_rep hT _
      | succ k => exact k4 k t v y a b hy
  have hroom := room_room hS2.away hE1.mem.ok
  have hret : C.ret = some t := H.ret.trans ht
  obtain ⟨n, hsim⟩ := low_init (A := a0.gprs X64.Reg.rdi) H (lv := [.addr (a0.gprs X64.Reg.rdi)]) (tv := [])
    (m := roomMem m0 (a0.gprs X64.Reg.rdi) (M.tab.types.lay t).size) hb1 hb2 (by rw [hC.tab]; exact k1) (by rw [hC.tab]; exact k2)
    hroom.fits (by rw [hout]; rfl) rfl (fun t' h _ => by rw [hret] at h; cases h; rw [hC.tab]; exact hroom)
    (fun O h => ⟨0, C.tools.kit.ptr, by rw [hout] at h; cases h; rw [p1]; rfl, rfl⟩)
  rw [List.append_nil, List.singleton_append] at hsim
  have hns : ¬ Strayed W M2 (initLeafIrState M2 f (.addr (a0.gprs X64.Reg.rdi) :: us)
      (roomMem m0 (a0.gprs X64.Reg.rdi) (M.tab.types.lay t).size)) := fun ⟨m, hm⟩ =>
    no_trap hns (Sim.closedAt_sound goals hck (hL.trans hfr.symm) hE3 (hC3.ends _ _ _ hm))
  have hh3 := H.head'
  rw [← hC3.head, hC.tab] at hh3
  refine ⟨h1, t, C, _, M3, _, hh, ht, hret, rfl, hout, hT, hh3, htab, hmi, fun x hx hw => ?_, fun hx => ?_⟩
  · obtain ⟨x1, e1, e2⟩ := grow_run (mild_fn hmi) h2 room_over hE1.mem.ok hx hw
    have hw1 : ∀ w, x1 ≠ .wrong w := by
      intro w he
      subst he
      cases x with
      | ret v m => obtain ⟨_, h, _⟩ := e2; cases h
      | trap k st m => obtain ⟨_, h, _⟩ := e2; cases h
      | wrong w => exact hw w rfl
    obtain ⟨x2, e3, e4⟩ := Leaf.Lower.sim_ends H.low hsim hns (hC.ends _ _ _ e1) hw1
    rw [hC.tab] at e4
    exact ⟨x1, x2, e2, e4, Sim.closedAt_sound goals hck (hL.trans hfr.symm) hE3 (hC3.ends _ _ _ e3)⟩
  · exact Sim.closedAt_forever goals hck (hL.trans hfr.symm) hE3
      (hC3.forever _ _ (Leaf.Lower.sim_forever H.low hsim hns (hC.forever _ _ (grow_run_forever (mild_fn hmi) h2 room_over hE1.mem.ok hx))))

theorem mem_out {A : BitVec 64} {k : Nat} (H0 : MemRel L c m0 a0.mem) (hS : Space L c m0 a0.mem A k) {n m m1 m' : Ir.Mem} {g : X64.MemFn}
    (K : Kept m0 n) (S : Side m0 (roomMem m0 A k) n m) (hl : m.Less m1) (hv : m1.live = m.live) (hv' : m'.live = m1.live)
    (ho : Leaf.Agg.Outside A k m1 m') (H : MemRel L c m' g) : MemRel L c n g :=
  mem_low H0 K (fun a b ha h => by
    rw [out_same hS.away ho ha]
    exact hl.1 a b ((S.same a ha).trans h)) (fun r hr hz => by rw [hv', hv, S.live']; exact S.over.live r hr hz) H

theorem lowOut_sound {x : Ir.End} (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hCheck : checkLow cfg M r c hint tenv f = .ok ())
    (hp : ∀ hd, M.head? f = some hd → hidden M.tab.types 17 hd = true) (hL : L.frame = frameOfHint hint) (hH : L.frame.holes = [])
    (hE : OutEntry M f L c args m0 a0) (hIr : IrEndsInit W M (initLeafIrState M f args m0) x) : OutReached M f L c tenv a0 x := by
  obtain ⟨hd, t, C, O, M3, h1, hh, ht, hret, hb, hC, hT, hh3, htab, hmi, hends, _⟩ := out_core (W := W) hr hCheck hp hL hH hE
  have hS := hE.space _ _ hh ht
  have hm0 := hE.entry.mem
  obtain ⟨_, b0, _, hb0, _⟩ := hE.entry.head
  have hk := Leaf.Lower.kept_run (mild_fn hmi) hb0 hm0.ok hIr
  cases x with
  | wrong w => trivial
  | trap k st n =>
    obtain ⟨x1, x2, ⟨m, rfl, S⟩, ⟨m', rfl, e1, e2⟩, a', t', r1, r2, r3⟩ := hends _ hIr nofun
    exact ⟨a', t', r1, r2, r3.place, mem_out hm0 hS hk S e1 e2 rfl (fun _ _ => rfl) r3.mem, r3.fs⟩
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
      obtain ⟨a', r1, r2⟩ := h3
      refine ⟨a', r1, r2.pc, r2.sp, r2.regs, mem_out hm0 hS hk S l1 l2 l3 l5 r2.mem, r2.fs,
        ⟨hd, t, v, hh, ht, rfl, ?_, fun j b hj => ?_⟩, fun h' t' hh' ht' i hi => ?_⟩
      · obtain ⟨h, q1, q2⟩ := r2.value
        rw [hh3] at q1
        cases q1
        have hrt : (headOf M.tab.types C hd h1).ret = some C.tools.kit.ptr := by
          unfold headOf
          dsimp only
          rw [hC]
          dsimp only
          rw [hb]; rfl
        rw [hrt, htab] at q2
        have hT := hT
        unfold Leaf.Lower.Tools.ok at hT
        simp only [Leaf.Agg.Kit.ok, Bool.and_eq_true] at hT
        exact (Leaf.Agg.rep_ptr hT.1.1.1.2).mp q2
      · have hj1 : j < (M.tab.types.lay t).size := by
          have := (List.getElem?_eq_some_iff.mp hj).1
          rwa [Ir.store_length] at this
        exact (r2.mem.agree ⟨a0.gprs X64.Reg.rdi, (M.tab.types.lay t).size, .slot⟩ (by
          rw [l3, l2, S.live']; exact List.mem_cons_self) j hj1).2 b (l6 j b hj)
      · cases hh'.symm.trans hh
        cases ht'.symm.trans ht
        exact (r2.mem.agree ⟨a0.gprs X64.Reg.rdi, (M.tab.types.lay t).size, .slot⟩ (by
          rw [l3, l2, S.live']; exact List.mem_cons_self) i hi).1

theorem lowOut_forever (hr : Leaf.Lower.ranksOf M.tab.types = some r) (hCheck : checkLow cfg M r c hint tenv f = .ok ())
    (hp : ∀ hd, M.head? f = some hd → hidden M.tab.types 17 hd = true) (hL : L.frame = frameOfHint hint) (hH : L.frame.holes = [])
    (hE : OutEntry M f L c args m0 a0) (hIr : IrForeverInit W M (initLeafIrState M f args m0)) :
    ForeverStop (leafStop c tenv (retAddr L a0)) a0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩ := out_core (W := W) hr hCheck hp hL hH hE
  exact h hIr

end Out

theorem checkMore_ok {cfg : CheckConfig} {M : Ir.Module} {rs : Option (Array Nat)} {c : Code} {hint : A64Leaf.FnHint} {tenv : TrapEnv}
    {f : Ir.FnId} (h : checkMore cfg M rs c hint tenv f = .ok ()) :
    X64Leaf.Agg.checkAll cfg M c hint tenv f = .ok () ∨ ∃ r, rs = some r ∧ checkLow cfg M r c hint tenv f = .ok () := by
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

end X64Leaf.Low

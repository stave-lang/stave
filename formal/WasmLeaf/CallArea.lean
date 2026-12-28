import WasmLeaf.CallSound

set_option autoImplicit false

namespace WasmLeaf

open Ir (World Mem Val FnId Ty Types Region)

theorem Keeps.outside {P : Prog} {M : Ir.Module} {f : FnId} {args : List Val} {own : List Region} {m0 m : Mem} {a0 a b : Wasm.State}
    (E : Enter P M f args m0 a0) (K : Keeps P M f own m0 a0 m a) (hg : b.globals = a.globals) (hz : b.mem.size = a.mem.size)
    (hm : ∀ x, ¬ OutArea M f a0 x → b.mem.fn x = a.mem.fn x) : Keeps P M f own m0 a0 m b := by
  have hs : sp b = sp a := sp_congr hg
  have key : ∀ r ∈ m.live, ∀ i : Nat, i < r.size → b.mem.fn (r.base + BitVec.ofNat 64 i) = a.mem.fn (r.base + BitVec.ofNat 64 i) := by
    intro r hr i hi
    refine hm _ fun ho => ?_
    have h1 := K.clear_out E ho r hr
    have hf := K.mem.ok.fits r hr
    have h2 : r.has (r.base + BitVec.ofNat 64 i) 1 = true := by
      unfold Ir.Region.has
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [h2] at h1
    cases h1
  refine ⟨hg ▸ K.globals, hs ▸ K.align, hs ▸ K.low, hs ▸ K.down, ?_, by rw [hs]; exact K.mine, K.live, K.slots, by rw [hz]; exact K.size, ?_⟩
  · refine ⟨K.mem.ok, fun r hr i hi => ?_, by rw [hz]; exact K.mem.size, by rw [hs, hz]; exact K.mem.off⟩
    rw [key r hr i hi]
    exact K.mem.agree r hr i hi
  · intro x c h1 h2 h3 h4
    rw [hm x h4]
    exact K.kept x c h1 h2 h3 h4

namespace Path

open Wasm (LoadOp StoreOp Memory Value ValTy Instr)
open Leaf (Turn Goes FnSim)

variable {C : Ctx} {W : World} {own : List Region} {m0 : Mem} {a0 : Wasm.State} {rest : List Wasm.Frame} {θ : Env} {k : Know} {p : Pt} {w : Spot}
variable {s : Ir.State} {a : Wasm.State}

def at1 (k : Know) (θ : Env) (g : Memory) : Env := ⟨θ.atom, fun v => if v = k.ver + 1 then g else θ.mem v⟩

theorem at1_same (k : Know) (θ : Env) (g : Memory) : Same k.atoms k.ver θ (at1 k θ g) := ⟨fun _ _ => rfl, fun v hv => by
  show (if v = k.ver + 1 then g else θ.mem v) = _
  rw [ite_eq_right (by omega)]⟩

theorem at1_two (k : Know) (θ : Env) (g h : Memory) : Same k.atoms k.ver (at1 k θ g) (at1 k θ h) := ⟨fun _ _ => rfl, fun v hv => by
  show (if v = k.ver + 1 then h else θ.mem v) = (if v = k.ver + 1 then g else θ.mem v)
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩

theorem bare_ok {g h : Memory} (K : Knows θ g k) (c : inK k = true) (hz : h.size = g.size) : Knows (at1 k θ h) h (bare k) := by
  unfold inK at c
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  have hv : (at1 k θ h).mem (bare k).ver = h := ite_eq_left rfl
  refine ⟨(at1_same k θ h).facts c.1.1.2 K.facts, ⟨by rw [hv], fun x _ => by rw [hv]⟩, fun _ h => (nomatch h), by rw [hz]; exact K.size, ?_, fun _ h => (nomatch h)⟩
  show k.need ≤ (θ.atom 0).toNat ∧ (θ.atom 0).toNat ≤ h.size ∧ _
  rw [hz]
  exact K.base

theorem store_at {x : Wasm.MemArg} {sb sa : SV} {st : List SV} {n : BitVec 64} (hb : C.P.mod.body? C.wf = some C.body)
    (hf : a.frames = frameOf θ C.wf C.ar w :: rest) (hi : C.body.code[w.pc]? = some (.store .i64 x)) (hst : w.stack = sb :: sa :: st)
    (ha : sa.ty = .i32) (hs : val θ sb = .i64 n) (hin : (lo (eval θ sa.tm)).toNat + x.offset + 8 ≤ a.mem.size) :
    Wasm.step C.P.mod a = .next { a with frames := frameOf θ C.wf C.ar (w.go st) :: rest, mem := a.mem.put ((lo (eval θ sa.tm)).toNat + x.offset) (Ir.bytes 8 n.toNat) } := by
  rw [Wasm.step_eq hf hb hi]
  have e1 : frameOf θ C.wf C.ar w = { frameOf θ C.wf C.ar w with stack := .i64 n :: .i32 (lo (eval θ sa.tm)) :: st.map (val θ) } := by
    unfold frameOf; rw [hst, List.map_cons, List.map_cons, val32 ha, hs]
  rw [e1]
  show settled a _ rest (Wasm.plain _ _ _ _) = _
  unfold Wasm.plain
  dsimp only [Wasm.StoreOp.number]
  unfold Memory.store
  rw [ite_eq_left (by show _ + 8 ≤ _; exact hin)]
  rfl

theorem goes_step {l : Nat} {b : Wasm.State} (hq : (C.P.asks C.wf w.pc).isNone = true) (hf : a.frames = frameOf θ C.wf C.ar w :: rest) (h : Wasm.step C.P.mod a = .next b) :
    Goes (sized C.P C.M l) a [] b := by
  refine .more (C := sized C.P C.M l) (move_of ?_ h) (.here _)
  unfold askAt Wasm.State.at?
  rw [hf]
  exact Option.isNone_iff_eq_none.mp hq

theorem quit_ok {n : Nat} {calls : FnId → List FnId} {args : List Val} {Q : Ir.State → Wasm.State → Prop} {v : Option Val} {i : Instr} {hd : Ir.Head}
    (E : Enter C.P C.M C.f args m0 a0) (h0 : ∃ fr, a0.frames = fr :: rest) (H : Above C.P C.M C.f) (hb : C.P.mod.body? C.wf = some C.body)
    (hq : (C.P.asks C.wf w.pc).isNone = true) (low : ∀ r ∈ own, r.base.toNat < sp a0) {b c : Wasm.State} (K : Keeps C.P C.M C.f own m0 a0 s.mem c)
    (hf : b.frames = frameOf θ C.wf C.ar w :: rest) (hg : b.globals = a0.globals) (hl' : b.left = a0.left) (hm : b.mem = c.mem)
    (hab : Goes (sized C.P C.M n) a [] b) (he : Ir.Ends W C.M s [] (.ret v (s.mem.close own))) (hi : C.body.code[w.pc]? = some i)
    (h1 : leaves i w = true) (h2 : C.ar = 0) (hh : C.M.head? C.f = some hd) (hr : Result C.M.tab.types a0 c.mem hd.ret v []) :
    Turn (sized C.P C.M n) W C.M calls C.f args m0 a0 Q s a := by
  have hA : At C.P b (frameOf θ C.wf C.ar w) rest i := ⟨hf, ⟨C.body, hb, hi⟩, Option.isNone_iff_eq_none.mp hq⟩
  obtain ⟨_, _, _, _, caller, tl, _, _, _, _, _, _, _, h5, _⟩ := E.head
  obtain ⟨fr0, h6⟩ := h0
  have h7 : rest = caller :: tl := by rw [h6] at h5; exact (List.cons.inj h5).2
  subst h7
  obtain ⟨s1, s2, s3⟩ := K.shut E H low
  have hst : Wasm.step C.P.mod b = .next { b with frames := { caller with stack := [] ++ caller.stack } :: tl, left := b.left + 1 } := by
    refine hA.step fun b' hb' => ?_
    rw [leaves_ok h1]
    unfold Wasm.leave
    rw [show (frameOf θ C.wf C.ar w).arity = C.ar from rfl, h2, ite_eq_right (Nat.not_lt.mpr (Nat.zero_le _))]
    rfl
  have hgo := hab.trans (.more (C := sized C.P C.M n) (hA.move hst) (.here _))
  refine .ret (C := sized C.P C.M n) v (s.mem.close own) _ he hgo ?_
  refine ⟨⟨hd, fr0, caller, tl, [], hh, h6, rfl, by show Result _ _ b.mem _ _ _; rw [hm]; exact hr⟩, hg, by show b.left + 1 = _; rw [hl'],
    by show MemOk _ _ _ b.mem; rw [hm]; exact s1, s2, s3, by show _ ≤ b.mem.size; rw [hm]; exact K.size, ?_⟩
  intro y c' c1 c2 c3 c4
  show b.mem.fn y = _
  rw [hm]
  exact K.kept y c' c1 c2 c3 c4

theorem quits_ok {n : Nat} {calls : FnId → List FnId} {args : List Val} {Q : Ir.State → Wasm.State → Prop} {v : Option Val} {hd : Ir.Head}
    (E : Enter C.P C.M C.f args m0 a0) (h0 : ∃ fr, a0.frames = fr :: rest) (H : Above C.P C.M C.f) (hb : C.P.mod.body? C.wf = some C.body)
    (low : ∀ r ∈ own, r.base.toNat < sp a0) {b c : Wasm.State} (K : Keeps C.P C.M C.f own m0 a0 s.mem c) {k' : Know} (hk : k' = bare k)
    (B : Knows θ b.mem k') (ht : (θ.atom 0).toNat = sp a0)
    (hf : b.frames = frameOf θ C.wf C.ar w :: rest) (hg : ∃ v gs, a0.globals = .i32 v :: gs ∧ b.globals = .i32 (lo (eval θ (frT k.need 0))) :: gs)
    (hl' : b.left = a0.left) (hm : b.mem = c.mem)
    (hab : Goes (sized C.P C.M n) a [] b) (he : Ir.Ends W C.M s [] (.ret v (s.mem.close own))) (h : quits C k w = true)
    (hh : C.M.head? C.f = some hd) (hr : Result C.M.tab.types a0 c.mem hd.ret v []) :
    Turn (sized C.P C.M n) W C.M calls C.f args m0 a0 Q s a := by
  subst hk
  obtain ⟨v0, gs, hg0, hg⟩ := hg
  unfold quits at h
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h2, hq⟩, h⟩ := h
  split at h
  · rename_i t st hi hst
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨h3, h4⟩, h5⟩ := h
    split at h5
    · rename_i i hi2
      have h6 := resets_ok (a := b) B h3 ht hg0
      let b' : Wasm.State := { b with frames := frameOf θ C.wf C.ar (w.go st) :: rest, globals := .i32 v0 :: gs }
      have hst' : Wasm.step C.P.mod b = .next b' := by
        rw [Wasm.step_eq hf hb hi]
        have e1 : frameOf θ C.wf C.ar w = { frameOf θ C.wf C.ar w with stack := .i32 v0 :: st.map (val θ) } := by
          unfold frameOf; rw [hst, List.map_cons, h6]
        rw [e1]
        unfold Wasm.exec
        dsimp only
        rw [hg]
        rfl
      exact quit_ok (w := w.go st) (b := b') E h0 H hb h4 low K rfl hg0.symm hl' hm (hab.trans (goes_step hq hf hst')) he hi2 h5 h2 hh hr
    · cases h5
  · rename_i i _ hi _
    rw [Bool.and_eq_true, beq_iff_eq] at h
    refine quit_ok E h0 H hb hq low K hf ?_ hl' hm hab he hi h.2 h2 hh hr
    rw [hg, hg0, h.1]
    congr 2
    refine BitVec.eq_of_toNat_eq ?_
    have hbs := B.base
    have hn : k.need = 0 := h.1
    have h7 := frT_ok (θ := θ) (need := 0) (j := 0) (Nat.zero_le _) hbs.2.2 (Nat.le_refl _)
    rw [lo_toNat, h7, ht, sp_of hg0]
    have := v0.isLt
    omega
  · cases h

theorem low_atom {t : Tm} (h : mkLow t = .low (.atom 1)) : lo (eval θ t) = lo (θ.atom 1) := by
  have h1 := congrArg (eval θ) h
  rw [mkLow_eval] at h1
  exact up_inj h1

theorem area_ok {n : Nat} {calls : FnId → List FnId} {args : List Val} {Q : Ir.State → Wasm.State → Prop} {e : Eff} {fi : Ir.Frame}
    (E : Enter C.P C.M C.f args m0 a0) (h0 : ∃ fr, a0.frames = fr :: rest) (H : Above C.P C.M C.f)
    (hb : C.P.mod.body? C.wf = some C.body) (hq : (C.P.asks C.wf w.pc).isNone = true) (R : Rel C own m0 a0 rest θ k p w s a) (hs : s.frames = [fi])
    (he : EffAt W C.M own θ fi s.mem e) (h : finA C k w e = true) : Turn (sized C.P C.M n) W C.M calls C.f args m0 a0 Q s a := by
  have hs : s = ⟨[fi], s.mem⟩ := by cases s; cases hs; rfl
  unfold finA at h
  split at h
  · rename_i sh s1 s2
    split at h
    · rename_i hd x sb sa st hh hi hst
      dsimp only at h
      split at h
      · rename_i t y sd sc st1 hrt hi2 hst2
        rw [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18⟩, hquit⟩ := h
        obtain ⟨z, h3, h4⟩ := he
        rw [← hs] at h3
        cases z with
        | none => exact h4.elim
        | some z =>
        have hbox : C.box = true := by unfold Ctx.box; rw [hh]; dsimp only; rw [hrt]; exact g3
        obtain ⟨hA1, hA2⟩ := R.area hbox
        obtain ⟨fr0, hf0⟩ := h0
        have hl0 := hA2 fr0 hf0
        have harea : ∀ i, i < 16 → OutArea C.M C.f a0 (θ.atom 1 + BitVec.ofNat 64 i) := fun i hi =>
          ⟨hd, fr0, rest, θ.atom 1, hh, by rw [hrt]; exact g3, hf0, hl0, i, by rw [hrt]; show i < (C.M.tab.types.lay t).size; omega, rfl⟩
        have hin0 : ∀ i, i < 16 → (θ.atom 1 + BitVec.ofNat 64 i).toNat < a.mem.size := fun i hi => by
          obtain ⟨⟨c, hc⟩, _⟩ := E.out _ (harea i hi)
          exact Nat.lt_of_lt_of_le (Wasm.Memory.fn_some hc) R.keeps.size
        have hsz := R.knows.size
        have ho0 : (θ.atom 1).toNat < 2 ^ 32 := by
          have := hin0 0 (by decide)
          rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
          omega
        have hadd : ∀ i, i < 16 → (θ.atom 1 + BitVec.ofNat 64 i).toNat = (θ.atom 1).toNat + i := fun i hi => by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have hin : (θ.atom 1).toNat + 16 ≤ a.mem.size := by
          have := hin0 15 (by decide)
          rw [hadd 15 (by decide)] at this
          omega
        have g14' := g14
        unfold closed at g14'
        simp only [Bool.and_eq_true] at g14'
        obtain ⟨⟨⟨c1, _⟩, c4⟩, c5⟩ := g14'
        have tail : ∀ {l r : List SV} {q1 q2 : SV}, l = q1 :: q2 :: r → inS k.atoms k.ver l = true → inS k.atoms k.ver r = true := by
          intro l r q1 q2 e1 e2
          rw [e1] at e2
          have e2 := List.all_eq_true.mp e2
          exact List.all_eq_true.mpr fun z hz => e2 z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
        let g₁ := a.mem.put (θ.atom 1).toNat (Ir.bytes 8 (eval θ s1.tm).toNat)
        let g₂ := a.mem.put (θ.atom 1).toNat (Ir.bytes 8 (eval θ s1.tm).toNat ++ Ir.bytes 8 (eval θ s2.tm).toNat)
        have hg2 : g₂ = g₁.put ((θ.atom 1).toNat + 8) (Ir.bytes 8 (eval θ s2.tm).toNat) := by
          show a.mem.put _ (_ ++ _) = _
          rw [put_append, bytes_len]
        have hz1 : g₁.size = a.mem.size := Wasm.Memory.put_size _ _ _
        have hz2 : g₂.size = a.mem.size := Wasm.Memory.put_size _ _ _
        let θ₁ := at1 k θ g₁
        let θ₂ := at1 k θ g₂
        have S₁ : Same k.atoms k.ver θ θ₁ := at1_same k θ g₁
        have S₂ : Same k.atoms k.ver θ₁ θ₂ := at1_two k θ g₁ g₂
        have K₁ : Knows θ₁ g₁ (bare k) := bare_ok R.knows c1 hz1
        have K₂ : Knows θ₂ g₂ (bare k) := bare_ok R.knows c1 hz2
        obtain ⟨v0, gs, hgl0, hgl⟩ := R.globals
        have e5 : lo (eval θ sa.tm) = lo (θ.atom 1) := low_atom g5
        have hsp1 := store_at (a := a) (n := eval θ s1.tm) hb R.frames hi hst g4 (by rw [sameS_ok R.knows.based g7, val64 g8]) (by
          rw [e5, lo_toNat, Nat.mod_eq_of_lt ho0, g6]; omega)
        rw [e5, lo_toNat, Nat.mod_eq_of_lt ho0, g6, Nat.add_zero] at hsp1
        let a₁ : Wasm.State := { a with frames := frameOf θ₁ C.wf C.ar (w.go st) :: rest, mem := g₁ }
        have hsp1 : Wasm.step C.P.mod a = .next a₁ := by
          rw [hsp1]
          show Wasm.Out.next { a with frames := frameOf θ C.wf C.ar (w.go st) :: rest, mem := g₁ } = .next { a with frames := frameOf θ₁ C.wf C.ar (w.go st) :: rest, mem := g₁ }
          unfold frameOf Spot.go
          dsimp only
          rw [S₁.vals c4, S₁.vals (tail hst c5)]
        obtain ⟨b₁, q1, _, q2⟩ := wsteps_ok (C := C) (n := 12) (l := n) (rest := rest) hb K₁ (w := w.go st) (a := a₁) rfl
          ⟨gs, by show a.globals = _; rw [hgl, show eval θ₁ (frT (bare k).need 0) = eval θ (frT k.need 0) from frT_same (θ := θ) (θ' := θ₁) rfl _ _]⟩
        have hf1 : b₁.frames = frameOf θ₁ C.wf C.ar (wsteps C (bare k) 12 (w.go st)) :: rest := by rw [q1]
        have hm1 : b₁.mem = g₁ := by rw [q1]
        have e11 : lo (eval θ₁ sc.tm) = lo (θ.atom 1) := low_atom (θ := θ₁) g11
        have e13 : val θ₁ sd = .i64 (eval θ s2.tm) := by
          rw [sameS_ok K₁.based g13, val64 g9, S₁.eval (List.all_eq_true.mp g15 s2 (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl)))]
        have hsp2 := store_at (a := b₁) (n := eval θ s2.tm) hb hf1 hi2 hst2 g10 e13 (by
          rw [e11, lo_toNat, Nat.mod_eq_of_lt ho0, g12, hm1, hz1]; omega)
        rw [e11, lo_toNat, Nat.mod_eq_of_lt ho0, g12, hm1, ← hg2] at hsp2
        let a₂ : Wasm.State := { a with frames := frameOf θ₂ C.wf C.ar ((wsteps C (bare k) 12 (w.go st)).go st1) :: rest, mem := g₂ }
        have hsp2 : Wasm.step C.P.mod b₁ = .next a₂ := by
          rw [hsp2, q1]
          show Wasm.Out.next { a with frames := frameOf θ₁ C.wf C.ar ((wsteps C (bare k) 12 (w.go st)).go st1) :: rest, mem := g₂ } =
            .next { a with frames := frameOf θ₂ C.wf C.ar ((wsteps C (bare k) 12 (w.go st)).go st1) :: rest, mem := g₂ }
          have u1 : inS k.atoms k.ver ((wsteps C (bare k) 12 (w.go st)).go st1).locals = true := g16
          have u2 : inS k.atoms k.ver ((wsteps C (bare k) 12 (w.go st)).go st1).stack = true := tail hst2 g17
          unfold frameOf
          rw [S₂.vals u1, S₂.vals u2]
        obtain ⟨b₂, q3, _, q4⟩ := wsteps_ok (C := C) (n := 12) (l := n) (rest := rest) hb K₂ (w := (wsteps C (bare k) 12 (w.go st)).go st1) (a := a₂) rfl
          ⟨gs, by show a.globals = _; rw [hgl, show eval θ₂ (frT (bare k).need 0) = eval θ (frT k.need 0) from frT_same (θ := θ) (θ' := θ₂) rfl _ _]⟩
        have hfn : ∀ x : BitVec 64, ¬ OutArea C.M C.f a0 x → g₂.fn x = a.mem.fn x := by
          intro x hx
          unfold Wasm.Memory.fn
          rw [hz2]
          split
          · show some (BitVec.ofNat 8 ((a.mem.put _ _).get x.toNat).toNat) = _
            rw [Wasm.Memory.get_put]
            split
            · by_cases h10 : x.toNat - (θ.atom 1).toNat < 16
              · refine absurd ?_ hx
                have := harea _ h10
                rwa [show θ.atom 1 + BitVec.ofNat 64 (x.toNat - (θ.atom 1).toNat) = x from BitVec.eq_of_toNat_eq (by rw [hadd _ h10]; omega)] at this
              · rw [List.getElem?_eq_none (by rw [List.length_append, bytes_len, bytes_len]; omega)]; rfl
            · rfl
          · rfl
        have hK : Keeps C.P C.M C.f own m0 a0 s.mem a₂ := R.keeps.outside E rfl hz2 hfn
        have hgo : Goes (sized C.P C.M n) a [] b₂ :=
          (goes_step hq R.frames hsp1).trans (q2.trans ((goes_step g18 hf1 hsp2).trans q4))
        have hty : C.M.tab.types.ok t z := by
          have := kind_rep g1 h4 a.mem
          exact this.1
        refine quits_ok (θ := θ₂) (v := some z) (c := a₂) E ⟨fr0, hf0⟩ H hb R.low hK rfl (by rw [q3]; exact K₂) R.top (by rw [q3]) ⟨v0, gs, hgl0, by rw [q3]; show a.globals = _; rw [hgl, show eval θ₂ (frT k.need 0) = eval θ (frT k.need 0) from frT_same (θ := θ) (θ' := θ₂) rfl _ _]⟩
          (by rw [q3]; exact R.left) (by rw [q3]) hgo h3 hquit hh ?_
        rw [hrt]
        show if _ then _ else _
        rw [ite_eq_left g3]
        refine ⟨rfl, hty, fr0, rest, θ.atom 1, hf0, hl0, ?_⟩
        rw [pair_bytes g1 g2 h4]
        intro j c hj
        have hj1 : (Ir.bytes 8 (eval θ s1.tm).toNat ++ Ir.bytes 8 (eval θ s2.tm).toNat)[j]? = some c := by
          unfold Ir.cells at hj
          rw [List.getElem?_map] at hj
          obtain ⟨c', e1, e2⟩ := Option.map_eq_some_iff.mp hj
          rw [e1, Option.some.inj e2]
        have hj2 : j < 16 := by
          have := (List.getElem?_eq_some_iff.mp hj1).1
          rwa [List.length_append, bytes_len, bytes_len] at this
        show g₂.fn _ = _
        unfold Wasm.Memory.fn
        rw [hadd j hj2, ite_eq_left (by rw [hz2]; omega)]
        show some (BitVec.ofNat 8 ((a.mem.put _ _).get _).toNat) = _
        rw [Wasm.Memory.get_put, ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hj1]
        rfl
      · cases h
    · cases h
  · cases h

end Path

end WasmLeaf

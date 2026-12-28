import WasmLeaf.Sym

set_option autoImplicit false

namespace WasmLeaf

open Wasm (IntTy IntRel IntUn IntBin LoadOp StoreOp Memory Value ValTy Instr Label)
open Ir (IT Types Ty Val Key Op Act Tables Fixed Mem Region World)

variable {C : Ctx} {cs : Array Ir.Block} {θ : Env} {S : Sym} {s : Ir.State} {a : Wasm.State}

theorem block_eq (hb : C.M.body? C.f = some cs) {fr : Ir.Frame} (h : fr.fn = C.f) (b : Nat) : C.M.block? fr.fn b = cs[b]? := by
  unfold Ir.Module.block?; rw [h, hb]; rfl

theorem step_inst (hb : C.M.body? C.f = some cs) {fr : Ir.Frame} (h0 : s.frames = [fr]) (h1 : fr.fn = C.f) {b : Ir.Block}
    (h2 : cs[fr.blk]? = some b) {i : Ir.Inst} (h3 : b.insts[fr.pos]? = some i) (c : Ir.Choice) :
    C.step c s = Ir.stepInst C.W.toFixed C.M c fr [] s.mem i := by
  unfold Ctx.step Ir.step
  rw [h0]; dsimp only
  rw [block_eq hb h1, h2]; dsimp only
  rw [h3]

theorem step_term (hb : C.M.body? C.f = some cs) {fr : Ir.Frame} (h0 : s.frames = [fr]) (h1 : fr.fn = C.f) {b : Ir.Block}
    (h2 : cs[fr.blk]? = some b) (h3 : b.insts[fr.pos]? = none) (c : Ir.Choice) :
    C.step c s = Ir.stepTerm C.W.toFixed C.M fr [] s.mem b.term := by
  unfold Ctx.step Ir.step
  rw [h0]; dsimp only
  rw [block_eq hb h1, h2]; dsimp only
  rw [h3]

theorem rel_after (h : Rel C θ S s a) {b p : Nat} (hat : S.at_ = .run b p) {fr : Ir.Frame} (h0 : s.frames = [fr]) {res : Option Ir.Vid}
    {osh : Option Sh} {ss : List SV} {v : Option Val} (hv : IsO θ osh v ss) {fs : List Fact} (hf : Holds θ fs) {S' : Sym}
    (hn : next? S S.env res osh ss fs = some S') :
    Rel C θ S' ⟨[fr.after res v], s.mem⟩ a ∧ S'.im = true ∧ S'.wm = S.wm := by
  have hA := h.at_
  rw [hat] at hA
  cases hA with
  | run e0 e1 e2 e3 e4 e5 =>
    rw [h0] at e0
    cases e0
    unfold next? at hn
    rw [hat] at hn
    cases hn
    have hk : HeldOk C (doS θ S.pend a.mem) ⟨[fr], s.mem⟩ S.held := fun q hq => by
      obtain ⟨fr1, v1, k1, k2⟩ := h.held q hq
      exact ⟨fr1, v1, h0 ▸ k1, k2⟩
    refine ⟨⟨?_, h.frames, h.globals, h.left, h.ver, h.slots, h.mem, hf, h.mapd, h.base, hk.after⟩, rfl, rfl⟩
    refine .run rfl e1 e2 e3 (by rw [← e4]; rfl) ?_
    unfold Ir.Frame.after Ir.Env.set
    dsimp only
    cases res with
    | none => cases v <;> exact e5
    | some r =>
      cases osh with
      | none => cases hv; exact e5
      | some sh =>
        obtain ⟨x, rfl, hx⟩ := hv
        exact e5.insert (a := (sh, ss)) hx

theorem goto_ok (hC : C.Ok) (hb : C.M.body? C.f = some cs) (h : Rel C θ S s a) {fr : Ir.Frame} (h0 : s.frames = [fr]) (h1 : fr.fn = C.f)
    (h2 : fr.slots = C.sl) (h3 : EnvOk θ S.env fr.env) {t : Ir.Target} {fs : List Fact} (hf : Holds θ fs) {l : List Sym}
    (hg : goto cs C.M.tab.types C.P.places C.M.tab.strs S t fs = some l) {c : Ir.Choice}
    (hs : C.step c s = Ir.jump C.W.toFixed C.M fr [] s.mem t) : Adv C S s a l := by
  unfold goto at hg
  unfold Ir.jump at hs
  rw [block_eq hb h1] at hs
  split at hg
  · rename_i hn
    rw [hn] at hs
    exact .inl (.wrong c _ hs)
  · rename_i blk hn
    rw [hn] at hs
    dsimp only at hs
    obtain ⟨as, h4, h5⟩ := Option.map_eq_some_iff.mp hg
    subst h5
    refine .inr ⟨_, List.mem_singleton.mpr rfl, θ, _, a, ?_, .inr ⟨⟨c, .inl hs⟩, rfl⟩, .inl ⟨rfl, rfl⟩⟩
    have hk : HeldOk C (doS θ S.pend a.mem) ⟨[fr], s.mem⟩ S.held := fun q hq => by
      obtain ⟨fr1, v1, k1, k2⟩ := h.held q hq
      exact ⟨fr1, v1, h0 ▸ k1, k2⟩
    refine ⟨?_, h.frames, h.globals, h.left, h.ver, h.slots, h.mem, hf, h.mapd, h.base, hk.jump rfl⟩
    exact .run rfl h1 h2 rfl rfl (bindP_ok (opndsP_ok hC.placed.fits h3 h4) h3)

theorem cases_ok (hC : C.Ok) (hb : C.M.body? C.f = some cs) (h : Rel C θ S s a) {fr : Ir.Frame} (h0 : s.frames = [fr]) (h1 : fr.fn = C.f)
    (h2 : fr.slots = C.sl) (h3 : EnvOk θ S.env fr.env) {it : IT} {q : Tm} {z : Int} (hi : IsInt it θ q z) (ha : Any it) {d : Ir.Target} {c : Ir.Choice} :
    ∀ {ts : List (Int × Ir.Target)} {fs : List Fact} {l : List Sym}, Holds θ fs →
    cases cs C.M.tab.types C.P.places C.M.tab.strs S it q d ts fs = some l →
    C.step c s = Ir.jump C.W.toFixed C.M fr [] s.mem (((ts.find? (·.1 == z)).map (·.2)).getD d) → Adv C S s a l := by
  intro ts
  induction ts with
  | nil => intro fs l hf hg hs; exact goto_ok hC hb h h0 h1 h2 h3 hf hg hs
  | cons t ts ih =>
    intro fs l hf hg hs
    obtain ⟨k, t⟩ := t
    unfold cases at hg
    split at hg
    · rename_i hk
      obtain ⟨b, fs', l', h4, h5, h6, h7⟩ := branchOn_ok hg hf
      rw [rel_eq ha hi (lit_ok hk), b2_ne, beq_iff_eq] at h7
      cases b with
      | true =>
        have e := h7.mpr rfl
        subst e
        refine Adv.mono (goto_ok hC hb h h0 h1 h2 h3 h6 h4 (c := c) ?_) h5
        rw [hs]; simp
      | false =>
        have e : ¬ z = k := fun e => nomatch h7.mp e
        refine Adv.mono (ih h6 h4 ?_) h5
        rw [hs, List.find?_cons]
        have : (k == z) = false := by rw [beq_eq_false_iff_ne]; exact fun e' => e e'.symm
        dsimp only
        rw [this]
    · rename_i hk
      refine ih hf hg ?_
      have e : ¬ z = k := fun e => hk (e ▸ hi.fits)
      rw [hs, List.find?_cons]
      have : (k == z) = false := by rw [beq_eq_false_iff_ne]; exact fun e' => e e'.symm
      dsimp only
      rw [this]

theorem termI_ok (hC : C.Ok) (hb : C.M.body? C.f = some cs) (h : Rel C θ S s a) {fr : Ir.Frame} (h0 : s.frames = [fr]) (h1 : fr.fn = C.f)
    (h2 : fr.slots = C.sl) (h3 : EnvOk θ S.env fr.env) {t : Ir.Term} {l : List Sym} (hg : termI C.M.tab cs C.P.places S t = some l)
    (hs : ∀ c, C.step c s = Ir.stepTerm C.W.toFixed C.M fr [] s.mem t) : Adv C S s a l := by
  have c : Ir.Choice := ⟨true, [], fun _ => 0⟩
  have hs := hs c
  unfold Ir.stepTerm at hs
  unfold termI at hg
  split at hg
  · exact goto_ok hC hb h h0 h1 h2 h3 h.facts hg hs
  · obtain ⟨x, h4, h5⟩ := Option.bind_eq_some_iff.mp hg
    obtain ⟨q, h6, h7⟩ := Option.bind_eq_some_iff.mp h5
    have hx := opndP_ok (F := C.W.toFixed) hC.placed.fits h3 h4
    obtain ⟨b, fs', l', h8, h9, h10, h11⟩ := branchOn_ok h7 h.facts
    rw [cond_ok hx h6] at h11
    refine Adv.mono (goto_ok hC hb h h0 h1 h2 h3 h10 h8 (c := c) ?_) h9
    rw [hs]
    dsimp only
    cases b with
    | true => rw [ite_eq_left (h11.mpr rfl)]; rfl
    | false => rw [ite_eq_right (fun e => nomatch h11.mp e)]; rfl
  · obtain ⟨x, h4, h5⟩ := Option.bind_eq_some_iff.mp hg
    obtain ⟨p, h6, h7⟩ := Option.bind_eq_some_iff.mp h5
    have hx := scal_ok (opndP_ok (F := C.W.toFixed) hC.placed.fits h3 h4) h6
    exact cases_ok hC hb h h0 h1 h2 h3 hx.1 hx.2 h.facts h7 hs
  · cases hg
    refine .inr ⟨_, List.mem_singleton.mpr rfl, θ, s, a, ?_, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
    refine ⟨?_, h.frames, h.globals, h.left, h.ver, h.slots, h.mem, h.facts, h.mapd, h.base, h.held⟩
    refine .void c ?_
    rw [hs, ← h2]
    rfl
  · obtain ⟨x, h4, h5⟩ := Option.map_eq_some_iff.mp hg
    subst h5
    refine .inr ⟨_, List.mem_singleton.mpr rfl, θ, s, a, ?_, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
    refine ⟨?_, h.frames, h.globals, h.left, h.ver, h.slots, h.mem, h.facts, h.mapd, h.base, h.held⟩
    refine .ret c ?_ (opndP_ok (F := C.W.toFixed) hC.placed.fits h3 h4)
    rw [hs, ← h2]
    rfl
  · exact .inl (.wrong c _ hs)

theorem spans_ok {θ : Env} {A : Tm} {x : W64} {size cap : Nat} {sh : Sh} (hA : eval θ A = x) (h1 : x.toNat + sh.size ≤ size)
    (h2 : cap ≤ x.toNat) (h3 : size ≤ 2 ^ 32) (h4 : sh.size ≠ 0) : Mapped θ size cap (spans A sh) := by
  have hl : (eval θ (adr A)).toNat = x.toNat := by rw [low_addr hA (by omega)]
  have one : Mapped θ size cap [(adr A, sh.size)] := by
    intro p hp
    cases List.mem_singleton.mp hp
    dsimp only
    rw [hl]
    exact ⟨h1, h2⟩
  have two : sh.size = 16 → Mapped θ size cap [(adr A, 8), (adr (plus8 A), 8)] := by
    intro e p hp
    have h8 := plus8_addr hA (by omega)
    rcases List.mem_cons.mp hp with rfl | hp
    · dsimp only; rw [hl]; omega
    · cases List.mem_singleton.mp hp
      dsimp only; rw [h8]; omega
  cases sh with
  | int it => exact one
  | bool => exact one
  | ptr => exact one
  | fat => exact two rfl
  | code => exact two rfl

theorem Mapped.append {θ : Env} {size cap : Nat} {l r : List (Tm × Nat)} (h : Mapped θ size cap l) (k : Mapped θ size cap r) :
    Mapped θ size cap (l ++ r) := fun p hp => (List.mem_append.mp hp).elim (h p) (k p)

theorem reached (hC : C.Ok) (h : Rel C θ S s a) {x : W64} {n : Nat} {w : Bool} (hr : s.mem.reach x n w = none) (hn : n ≠ 0) :
    x.toNat + n ≤ C.a0.mem.size ∧ C.cap ≤ x.toNat := by
  obtain ⟨h1, r, h2, h3⟩ := reach_at h.mem.agree h.mem.ok hr hn
  rw [h.mem.size] at h1
  refine ⟨h1, hC.low r (h.mem.live ▸ h2) x ?_⟩
  rw [has_iff] at h3 ⊢
  omega

theorem storeI_ok (hC : C.Ok) (h : Rel C θ S s a) {b p : Nat} (hat : S.at_ = .run b p) {fr : Ir.Frame} (h0 : s.frames = [fr])
    {i : Ir.Inst} {t : Ty} {sh : Sh} (hk : kind C.M.tab.types t = some sh) (hz1 : (C.M.tab.types.lay t).size = sh.size) (hz2 : sh.size ≠ 0)
    {q : Tm} {y v : Val} {ss : List SV} (hq : eval θ q = y.word) (hv : Is θ sh v ss) {S' : Sym}
    (h7 : next? { S with mapd := spans q sh ++ S.mapd, pend := S.pend ++ storeP q sh ss } S.env i.res none [] S.facts = some S')
    {c : Ir.Choice} (hs : C.step c s = Ir.stepAct C.M c fr [] s.mem i (Ir.storeAt C.M.tab.types s.mem y.word t v)) : Adv C S s a [S'] := by
  unfold Ir.storeAt at hs
  cases hr : s.mem.reach y.word (C.M.tab.types.lay t).size true with
  | some w => rw [hr] at hs; exact .inl (.wrong c w hs)
  | none =>
    rw [hr] at hs
    rw [hz1] at hr
    have h9 := reached hC h hr hz2
    have hsz := hC.size
    obtain ⟨bs, h10, h11, h12⟩ := store_ok hk hz1 hv hq (by omega) (doS θ S.pend a.mem)
    rw [h10] at hs
    have hm := h.mem.write hC.mine (a := y.word) (bs := bs) (by rw [h11]; exact hr) (by omega)
    have h1 : Rel C θ { S with mapd := spans q sh ++ S.mapd, pend := S.pend ++ storeP q sh ss } ⟨s.frames, s.mem.write y.word (Ir.cells bs)⟩ a := by
      refine ⟨?_, h.frames, h.globals, h.left, h.ver, h.slots, ?_, h.facts, (spans_ok hq h9.1 h9.2 hC.size hz2).append h.mapd, h.base, ?_⟩
      · have hA := h.at_
        rw [hat] at hA
        show AtOk C θ _ S.env _ S.at_
        rw [hat]
        cases hA with
        | run e0 e1 e2 e3 e4 e5 => exact .run e0 e1 e2 e3 e4 e5
      · show MemO _ _ _ _ _ _ _ (doS θ (S.pend ++ storeP q sh ss) a.mem)
        rw [doS_append, h12]
        exact hm
      · show HeldOk C (doS θ (S.pend ++ storeP q sh ss) a.mem) _ S.held
        rw [doS_append, h12]
        obtain ⟨_, r, k1, k2⟩ := reach_at h.mem.agree h.mem.ok hr hz2
        exact h.held.put ⟨r, h.mem.live ▸ k1, by rw [h11]; exact k2⟩ (by omega) rfl
    obtain ⟨h10, h11, h12⟩ := rel_after h1 hat (show (Ir.State.mk s.frames _).frames = [fr] from h0) (v := none) (osh := none) rfl h.facts h7
    exact .inr ⟨S', List.mem_singleton.mpr rfl, θ, _, a, h10, .inr ⟨⟨c, .inl hs⟩, h11⟩, .inl ⟨rfl, h12⟩⟩

theorem instI_ok (hC : C.Ok) (h : Rel C θ S s a) {b p : Nat} (hat : S.at_ = .run b p) {fr : Ir.Frame} (h0 : s.frames = [fr])
    (h2 : fr.slots = C.sl) (h3 : EnvOk θ S.env fr.env) (h4 : fr.pos = p) {i : Ir.Inst} {l : List Sym}
    (hg : instI C.M.tab C.P.places S p i = some l)
    (hs : ∀ c, C.step c s = Ir.stepInst C.W.toFixed C.M c fr [] s.mem i) : Adv C S s a l := by
  have c0 : Ir.Choice := ⟨true, [], fun _ => 0⟩
  unfold instI at hg
  dsimp only at hg
  split at hg
  · rename_i hop
    have hs := hs c0
    unfold Ir.stepInst at hs
    rw [ite_eq_left hop, h2, h4] at hs
    have hsl := h.slots
    split at hg
    · rename_i t ht
      obtain ⟨S', h5, h6⟩ := Option.map_eq_some_iff.mp hg
      subst h6
      have h7 : (C.sl.map (·.base))[p]? = some (eval θ t) := by rw [← hsl, List.getElem?_map, ht]; rfl
      rw [List.getElem?_map] at h7
      obtain ⟨r, h8, h9⟩ := Option.map_eq_some_iff.mp h7
      rw [h8] at hs
      obtain ⟨h10, h11, h12⟩ := rel_after h hat h0 (v := some (.addr r.base)) (osh := some .ptr) ⟨_, rfl, _, _, rfl, rfl, h9.symm⟩ h.facts h5
      exact .inr ⟨S', List.mem_singleton.mpr rfl, θ, _, a, h10, .inr ⟨⟨c0, .inl hs⟩, h11⟩, .inl ⟨rfl, h12⟩⟩
    · rename_i ht
      have h7 : (C.sl.map (·.base))[p]? = none := by rw [← hsl, List.getElem?_map, ht]; rfl
      rw [List.getElem?_map, Option.map_eq_none_iff] at h7
      rw [h7] at hs
      exact .inl (.wrong c0 _ hs)
  rename_i hop
  split at hg
  · cases hg
  rename_i hpar
  have hpar : C.M.tab.types.param i.op (i.ty.getD 0) (keysOf C.M.tab.types i.tys) = false := by simpa using hpar
  obtain ⟨as, h5, h6⟩ := Option.bind_eq_some_iff.mp hg
  have hx := opndsP_ok (F := C.W.toFixed) hC.placed.fits h3 h5
  generalize hxs : i.args.map (Ir.opnd C.W.toFixed C.M.tab fr.env) = xs at hx
  have hs : ∀ c, C.step c s = Ir.stepAct C.M c fr [] s.mem i (Ir.act C.W.toFixed C.M.tab s.mem c.fill i.op i.ty i.tys xs) := by
    intro c
    rw [hs c]
    unfold Ir.stepInst
    rw [ite_eq_right hop, hxs]
  have hpar' : ∀ {op : Op}, i.op = op → ∀ {A : Act} {X Y : Act}, A = (if C.M.tab.types.param op (i.ty.getD 0) (i.tys.map fun u => match u with | some u => C.M.tab.types.key u | none => .int true .w64) = true then X else Y) → A = Y := by
    intro op hop A X Y hA
    rw [hA, ite_eq_right]
    rw [← hop]
    exact fun k => nomatch k.symm.trans hpar
  split at h6
  · rename_i hop'
    split at h6 <;> first | (cases h6; done) | skip
    rename_i t x hty
    split at h6 <;> first | (cases h6; done) | skip
    rename_i sh q hk hw
    split at h6 <;> first | (cases h6; done) | skip
    rename_i hsz
    obtain ⟨hz1, hz2, hz3⟩ := hsz
    obtain ⟨S', h7, h8⟩ := Option.map_eq_some_iff.mp h6
    subst h8
    match xs, hx with
    | [y], ⟨hy, _⟩ =>
    have hq := word_ok hy hw
    let c : Ir.Choice := ⟨true, [], fun i => a.mem.get (y.word.toNat + i)⟩
    have hs := hs c
    rw [hty, hop'] at hs
    have hA := hpar' hop' (show Ir.act C.W.toFixed C.M.tab s.mem c.fill .load (some t) i.tys [y] = _ by rw [hty]; rfl)
    have hA : Ir.act C.W.toFixed C.M.tab s.mem c.fill .load (some t) i.tys [y] = Ir.loadAt C.M.tab.types s.mem c.fill y.word t := hA
    rw [hA] at hs
    unfold Ir.loadAt at hs
    cases hr : s.mem.reach y.word (C.M.tab.types.lay t).size false with
    | some w => rw [hr] at hs; exact .inl (.wrong c w hs)
    | none =>
      rw [hr] at hs
      rw [hz1] at hr
      have h9 := reached hC h hr hz2
      have hg : Agree s.mem a.mem := by have := h.mem.agree; rw [hz3] at this; exact this
      have hv : Is θ sh (C.M.tab.types.load t (s.mem.raw y.word c.fill)) (loadSV S.ver q sh) := by
        refine load_ok hk hq (by have := hC.size; omega) fun i hi => ?_
        rw [h.ver]
        exact raw_get hg h.mem.ok hr hi
      have h1 : Rel C θ { S with mapd := spans q sh ++ S.mapd } s a :=
        ⟨h.at_, h.frames, h.globals, h.left, h.ver, h.slots, h.mem, h.facts, (spans_ok hq h9.1 h9.2 hC.size hz2).append h.mapd, h.base, h.held⟩
      obtain ⟨h10, h11, h12⟩ := rel_after h1 hat h0 (v := some _) (osh := some sh) ⟨_, rfl, hv⟩ h.facts h7
      exact .inr ⟨S', List.mem_singleton.mpr rfl, θ, _, a, h10, .inr ⟨⟨c, .inl hs⟩, h11⟩, .inl ⟨rfl, h12⟩⟩
  · rename_i hop'
    split at h6 <;> first | (cases h6; done) | skip
    rename_i x v
    split at h6 <;> first | (cases h6; done) | skip
    rename_i sh q hk hw
    split at h6 <;> first | (cases h6; done) | skip
    rename_i hsz
    obtain ⟨hz1, hz2, hz3⟩ := hsz
    obtain ⟨S', h7, h8⟩ := Option.map_eq_some_iff.mp h6
    subst h8
    match xs, hx with
    | [y, v'], ⟨hy, hv, _⟩ =>
    have hs := hs c0
    rw [hop'] at hs
    rw [show Ir.act C.W.toFixed C.M.tab s.mem c0.fill .store i.ty i.tys [y, v'] =
      Ir.storeAt C.M.tab.types s.mem y.word (C.M.tab.types.pointee ((i.tys.getD 0 none).getD 0)) v' from hpar' hop' rfl] at hs
    rw [hz3] at hv
    exact storeI_ok hC h hat h0 hk hz1 hz2 (word_ok hy hw) hv h7 hs
  · rename_i hop'
    split at h6 <;> first | (cases h6; done) | skip
    rename_i x v
    split at h6 <;> first | (cases h6; done) | skip
    rename_i sh q hk hw
    split at h6 <;> first | (cases h6; done) | skip
    rename_i hsz
    obtain ⟨hz1, hz2, hz3⟩ := hsz
    obtain ⟨S', h7, h8⟩ := Option.map_eq_some_iff.mp h6
    subst h8
    match xs, hx with
    | [y, v'], ⟨hy, hv, _⟩ =>
    have hs := hs c0
    rw [hop'] at hs
    rw [show Ir.act C.W.toFixed C.M.tab s.mem c0.fill .storeStream i.ty i.tys [y, v'] =
      Ir.storeAt C.M.tab.types s.mem y.word (C.M.tab.types.pointee ((i.tys.getD 0 none).getD 0)) v' from hpar' hop' rfl] at hs
    rw [hz3] at hv
    exact storeI_ok hC h hat h0 hk hz1 hz2 (word_ok hy hw) hv h7 hs
  · rename_i hop'
    cases h6
    have hA := hpar' hop' (show Ir.act C.W.toFixed C.M.tab s.mem c0.fill (.sys .wasmUnreachable) i.ty i.tys xs = _ from rfl)
    have hs := hs c0
    rw [hop', hA] at hs
    refine .inr ⟨_, List.mem_singleton.mpr rfl, θ, s, a, ?_, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
    exact ⟨.halt c0 hs, h.frames, h.globals, h.left, h.ver, h.slots, h.mem, h.facts, h.mapd, h.base, h.held⟩
  · rename_i op hn1 hn2 hn3
    obtain ⟨r, h7, h8⟩ := Option.bind_eq_some_iff.mp h6
    have hs := hs c0
    have hsem := opP_ok (F := C.W.toFixed) (m := s.mem) (fill := c0.fill) hC.placed.fits h7 hx hpar
    obtain ⟨fs', l', h9, h10, h11⟩ := runPlan_ok hsem h8 h.facts
    rcases h11 with ⟨ss, h12, v, h13, h14⟩ | ⟨k, h12, h13⟩
    · rw [h13] at hs
      obtain ⟨S', h15, h16⟩ := Option.map_eq_some_iff.mp h12
      subst h16
      obtain ⟨h17, h18, h19⟩ := rel_after h hat h0 h14 h10 h15
      exact .inr ⟨S', h9 _ (List.mem_singleton.mpr rfl), θ, _, a, h17, .inr ⟨⟨c0, .inl hs⟩, h18⟩, .inl ⟨rfl, h19⟩⟩
    · rw [h13] at hs
      cases h12
      refine .inr ⟨_, h9 _ (List.mem_singleton.mpr rfl), θ, s, a, ?_, .inl ⟨rfl, rfl⟩, .inl ⟨rfl, rfl⟩⟩
      exact ⟨.trap c0 hs, h.frames, h.globals, h.left, h.ver, h.slots, h.mem, h10, h.mapd, h.base, h.held⟩

theorem stepI_ok (hC : C.Ok) (hb : C.M.body? C.f = some cs) (h : Rel C θ S s a) {l : List Sym}
    (hg : stepI C.M.tab cs C.P.places S = some l) : Adv C S s a l := by
  unfold stepI at hg
  split at hg
  · rename_i b p hat
    have hA := h.at_
    rw [hat] at hA
    cases hA with
    | run e0 e1 e2 e3 e4 e5 =>
      rename_i fr
      split at hg
      · rename_i hn
        refine .inl (.wrong ⟨true, [], fun _ => 0⟩ .stuck ?_)
        unfold Ctx.step Ir.step
        rw [e0]; dsimp only
        rw [block_eq hb e1, e3, hn]
      · rename_i blk hn
        rw [← e3] at hn
        split at hg
        · rename_i i hi
          rw [← e4] at hi
          exact instI_ok hC h hat e0 e2 e5 e4 hg (step_inst hb e0 e1 hn hi)
        · rename_i hi
          rw [← e4] at hi
          exact termI_ok hC hb h e0 e1 e2 e5 hg (step_term hb e0 e1 hn hi)
  · cases hg

end WasmLeaf

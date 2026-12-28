import WasmLeaf.CallGo

set_option autoImplicit false

namespace WasmLeaf.Path

open Wasm (LoadOp StoreOp Memory Value ValTy Instr)
open Ir (World Mem Val FnId Ty Types Region Vid Dest IT)
open Leaf (Turn Goes Reach Moves)

section Sound

variable {C : Ctx} {W : World} {m0 : Mem} {a0 : Wasm.State} {rest : List Wasm.Frame} {θ : Env} {k : Know} {p : Pt} {w w' : Spot}
  {s : Ir.State} {a : Wasm.State} {own : List Region}

theorem Rel.at (R : Rel C own m0 a0 rest θ k p w s a) (hb : C.P.mod.body? C.wf = some C.body) (hq : (C.P.asks C.wf w.pc).isNone = true)
    {i : Instr} (hi : C.body.code[w.pc]? = some i) : At C.P a (frameOf θ C.wf C.ar w) rest i :=
  ⟨R.frames, ⟨C.body, hb, hi⟩, Option.isNone_iff_eq_none.mp hq⟩

theorem Rel.step (R : Rel C own m0 a0 rest θ k p w s a) (hb : C.P.mod.body? C.wf = some C.body)
    (hq : (C.P.asks C.wf w.pc).isNone = true) (h : wnext C.body k w = .to w') :
    ∃ a', move C.P a = some a' ∧ Rel C own m0 a0 rest θ k p w' s a' := by
  obtain ⟨v, gs, hg0, hg⟩ := R.globals
  have h1 := wnext_ok R.knows hb R.frames ⟨gs, hg⟩ h
  have ha : askAt C.P a = none := by
    unfold askAt Wasm.State.at?
    rw [R.frames]
    exact Option.isNone_iff_eq_none.mp hq
  exact ⟨_, move_of ha h1, R.ir, rfl, R.left, R.top, R.area, ⟨v, gs, hg0, hg⟩, R.mine, R.offs, R.cap, R.keeps.same rfl rfl, R.knows⟩

theorem Rel.put {args : List Val} {i : Nat} {op : StoreOp} {x : SV} (E : Enter C.P C.M C.f args m0 a0) (R : Rel C own m0 a0 rest θ k p w s a)
    (hb : C.P.mod.body? C.wf = some C.body) (hq : (C.P.asks C.wf w.pc).isNone = true) (h : wnext C.body k w = .put w' i op x) :
    ∃ a', move C.P a = some a' ∧ Rel C own m0 a0 rest θ (k.put i op x) p w' s a' := by
  obtain ⟨n, h1, h2, h3, h4⟩ := wput_ok R.knows hb R.frames h
  have ha : askAt C.P a = none := by
    unfold askAt Wasm.State.at?
    rw [R.frames]
    exact Option.isNone_iff_eq_none.mp hq
  have hs := R.at_sp
  have ht := R.top
  have hbs := R.knows.base
  have hl : (Ir.bytes op.bytes n).length = op.bytes := held_len _ _
  refine ⟨_, move_of ha h3, R.ir, rfl, R.left, R.top, R.area, R.globals, R.mine, R.offs, R.cap, ?_, h4⟩
  refine R.keeps.scratch E (x := (θ.atom 0).toNat - k.need + i) (bs := Ir.bytes op.bytes n) (by rw [hl]; omega) (fun r hr y h5 h6 => ?_) rfl rfl
  rw [hl] at h6
  exact R.outside (j := y.toNat - ((θ.atom 0).toNat - k.need + i)) h1 h2 (by omega) (by omega) r hr

theorem frT_same {θ θ' : Env} (h : θ'.atom 0 = θ.atom 0) (n j : Nat) : eval θ' (frT n j) = eval θ (frT n j) := by
  unfold frT
  rw [mkAdd_eval, mkAdd_eval]
  show binV .i32 .add (up (lo (θ'.atom 0))) _ = binV .i32 .add (up (lo (θ.atom 0))) _
  rw [h]
  rfl

theorem globals_same {θ θ' : Env} (h : θ'.atom 0 = θ.atom 0) {n : Nat} {g g' : List Value}
    (x : ∃ v gs, g = .i32 v :: gs ∧ g' = .i32 (lo (eval θ (frT n 0))) :: gs) :
    ∃ v gs, g = .i32 v :: gs ∧ g' = .i32 (lo (eval θ' (frT n 0))) :: gs := by rw [frT_same h]; exact x

theorem byArea_none (T : Types) : byArea T none = false := rfl

theorem finR_ok {n : Nat} {calls : FnId → List FnId} {args : List Val} {Q : Ir.State → Wasm.State → Prop} {v : Option Arg} {fi : Ir.Frame}
    (E : Enter C.P C.M C.f args m0 a0) (h0 : ∃ fr, a0.frames = fr :: rest) (H : Above C.P C.M C.f) (hb : C.P.mod.body? C.wf = some C.body)
    {n0 : Nat} (B : Based θ n0) (hq : (C.P.asks C.wf w.pc).isNone = true) (K : Keeps C.P C.M C.f own m0 a0 s.mem a) (low : ∀ r ∈ own, r.base.toNat < sp a0)
    {b : Wasm.State} (hf : b.frames = frameOf θ C.wf C.ar w :: rest) (hg : b.globals = a0.globals) (hl' : b.left = a0.left)
    (hm : b.mem = a.mem) (hab : Goes (sized C.P C.M n) a [] b) (hs : s.frames = [fi])
    (he : EffAt W C.M own θ fi s.mem (.ret v)) (h : finR C n0 w v = true) : Turn (sized C.P C.M n) W C.M calls C.f args m0 a0 Q s a := by
  have hs : s = ⟨[fi], s.mem⟩ := by cases s; cases hs; rfl
  unfold finR at h
  split at h
  · rename_i i hd hi hh
    rw [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨x, h3, h4⟩ := he
    rw [← hs] at h3
    have hA : At C.P b (frameOf θ C.wf C.ar w) rest i := ⟨hf, ⟨C.body, hb, hi⟩, Option.isNone_iff_eq_none.mp hq⟩
    obtain ⟨_, _, _, _, caller, tl, _, _, _, _, _, _, _, h5, _⟩ := E.head
    obtain ⟨fr0, h6⟩ := h0
    have h7 : rest = caller :: tl := by rw [h6] at h5; exact (List.cons.inj h5).2
    subst h7
    obtain ⟨s1, s2, s3⟩ := K.shut E H low
    have key : ∀ vs : List Value, (frameOf θ C.wf C.ar w).stack.take C.ar = vs → C.ar ≤ (frameOf θ C.wf C.ar w).stack.length →
        Result C.M.tab.types a0 a.mem hd.ret x vs → Turn (sized C.P C.M n) W C.M calls C.f args m0 a0 Q s a := by
      intro vs hv hl hr
      have hst : Wasm.step C.P.mod b = .next { b with frames := { caller with stack := vs ++ caller.stack } :: tl, left := b.left + 1 } := by
        refine hA.step fun b' hb' => ?_
        rw [leaves_ok h1]
        unfold Wasm.leave
        rw [show (frameOf θ C.wf C.ar w).arity = C.ar from rfl, ite_eq_right (Nat.not_lt.mpr hl)]
        dsimp only
        rw [hv]
      have hgo := hab.trans (.more (C := sized C.P C.M n) (hA.move hst) (.here _))
      refine .ret (C := sized C.P C.M n) x (s.mem.close own) _ h3 hgo ?_
      refine ⟨⟨hd, fr0, caller, tl, vs, hh, h6, rfl, by show Result _ _ b.mem _ _ _; rw [hm]; exact hr⟩, hg, by show b.left + 1 = _; rw [hl'],
        by show MemOk _ _ _ b.mem; rw [hm]; exact s1, s2, s3, by show _ ≤ b.mem.size; rw [hm]; exact K.size, ?_⟩
      intro y c c1 c2 c3 c4
      show b.mem.fn y = _
      rw [hm]
      exact K.kept y c c1 c2 c3 c4
    split at h2
    · rename_i hr0
      have h2 := beq_iff_eq.mp h2
      refine key [] (by rw [h2]; rfl) (by rw [h2]; exact Nat.zero_le _) ?_
      cases x with
      | none => rw [hr0]; rfl
      | some x => exact h4.elim
    · rename_i t y hr0
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h2
      obtain ⟨⟨⟨h8, h9⟩, h10⟩, h11⟩ := h2
      obtain ⟨r, h12⟩ := Option.isSome_iff_exists.mp h11
      have h13 := popS_ok B h12
      have h14 : (frameOf θ C.wf C.ar w).stack = y.2.map (val θ) ++ r.map (val θ) := h13
      refine key (y.2.map (val θ)) ?_ ?_ ?_
      · rw [h14, h10, ← List.length_map (f := val θ), List.take_left]
      · rw [h14, h10, List.length_append, List.length_map]; exact Nat.le_add_right _ _
      · cases x with
        | none => exact h4.elim
        | some x =>
          rw [hr0]
          show if _ then _ else _
          rw [ite_eq_right (by rw [h8]; decide)]
          exact kind_rep h9 h4 a.mem
    · cases h2
  · cases h

theorem resets_ok {t : SV} (K : Knows θ a.mem k) (h : resets k t = true) (hz : (θ.atom 0).toNat = sp a0) {v : BitVec 32} {gs : List Value}
    (hg : a0.globals = .i32 v :: gs) : val θ t = .i32 v := by
  unfold resets at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hb := K.base
  have h1 := (fo_ok hb.1 hb.2.2 h.2).1
  rw [val32 h.1]
  congr 1
  refine BitVec.eq_of_toNat_eq ?_
  rw [lo_toNat, h1, ← sp_of hg]
  omega

theorem fin_ok {n : Nat} {calls : FnId → List FnId} {args : List Val} {Q : Ir.State → Wasm.State → Prop} {e : Eff} {fi : Ir.Frame}
    (E : Enter C.P C.M C.f args m0 a0) (h0 : ∃ fr, a0.frames = fr :: rest) (H : Above C.P C.M C.f) (L : Quiet C.P) (U : Mute W)
    (hb : C.P.mod.body? C.wf = some C.body)
    (hq : (C.P.asks C.wf w.pc).isNone = true) (R : Rel C own m0 a0 rest θ k p w s a) (hs : s.frames = [fi])
    (he : EffAt W C.M own θ fi s.mem e) (h : fin C k w e = true) : Turn (sized C.P C.M n) W C.M calls C.f args m0 a0 Q s a := by
  have hs' := hs
  have hs : s = ⟨[fi], s.mem⟩ := by cases s; cases hs; rfl
  obtain ⟨v0, gs, hg0, hg⟩ := R.globals
  unfold fin at h
  split at h
  · rename_i v
    split at h
    · rename_i hn
      refine finR_ok E h0 H hb R.knows.based hq R.keeps R.low R.frames ?_ R.left rfl (.here (C := sized C.P C.M n) _) hs' he h
      rw [hg, hg0]
      congr 2
      refine BitVec.eq_of_toNat_eq ?_
      have hbs := R.knows.base
      rw [lo_toNat, frT_ok hbs.1 hbs.2.2 (Nat.zero_le _), ← sp_of hg0, ← R.top]
      omega
    · split at h
      · rename_i t st hi hst
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        have h4 := resets_ok R.knows h1 R.top hg0
        let b : Wasm.State := { a with frames := frameOf θ C.wf C.ar (w.go st) :: rest, globals := .i32 v0 :: gs }
        have hst' : Wasm.step C.P.mod a = .next b := by
          refine (R.at hb hq hi).step fun b' _ => ?_
          have e1 : frameOf θ C.wf C.ar w = { frameOf θ C.wf C.ar w with stack := .i32 v0 :: st.map (val θ) } := by
            unfold frameOf; rw [hst, List.map_cons, h4]
          rw [e1]
          unfold Wasm.exec
          dsimp only
          rw [hg]
          rfl
        exact finR_ok (b := b) E h0 H hb R.knows.based h2 R.keeps R.low rfl hg0.symm R.left rfl
          (.more (C := sized C.P C.M n) ((R.at hb hq hi).move hst') (.here _)) hs' he h3
      · cases h
  · rename_i q st
    split at h
    · rename_i hw sv cv tl hi hst
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
      have hA := R.at hb hq hi
      have he : Ir.Ends W C.M s [] (.trap q st s.mem) := by rw [hs]; exact he
      have hkind : (kindCode q) < 2 ^ 32 := by cases q <;> decide
      have hc : val θ cv = .i32 (BitVec.ofNat 32 (kindCode q)) := by
        rw [val32 h3, lo_const h4 θ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hkind (by decide))]
      have hstk : (frameOf θ C.wf C.ar w).stack = val θ sv :: .i32 (BitVec.ofNat 32 (kindCode q)) :: tl.map (val θ) := by
        show w.stack.map (val θ) = _
        rw [hst, List.map_cons, List.map_cons, hc]
      refine .trap (C := sized C.P C.M n) q st s.mem a he (.here _) ⟨R.keeps.mem.agree, ?_⟩ (fun e => absurd e h5)
      unfold sayS at h6
      split at h6
      · rename_i v hv
        have hsv : val θ sv = .i32 (BitVec.ofNat 32 v.toNat) := by rw [val32 h2, lo_const hv θ]
        rw [hsv] at hstk
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h6
        obtain ⟨b, hb1, hb2⟩ := hA.code
        rcases h6 with ⟨h7, h8⟩ | ⟨h7, h8⟩
        · rw [h7] at hstk
          exact L q st a ⟨hw, b, _, rest, _, C.wf, w.pc, h1, hA.frames, hb1, hb2, hstk, by unfold Wasm.State.at?; rw [hA.frames]; rfl, h8⟩
        · exact .inr ⟨hw, b, _, rest, v.toNat, _, h1, hA.frames, hb1, hb2, hstk, .inl ⟨h8, h7⟩⟩
      · cases h6
    · cases h
  · have hi := beq_iff_eq.mp h
    obtain ⟨as, he⟩ := he
    rw [← hs] at he
    exact .halt (C := sized C.P C.M n) (.sys .wasmUnreachable) as s.mem a ⟨he, U as s.mem⟩ (.here _) ⟨rfl, R.keeps.mem.agree, (R.at hb hq hi).step fun _ _ => rfl⟩
  · cases h

theorem fit_full (cs : Ir.Cells) : Ir.fit cs.length cs = cs := by
  unfold Ir.fit
  rw [Nat.sub_self]
  show (cs ++ []).take cs.length = cs
  rw [List.append_nil, List.take_length]

theorem cells_len (n z : Nat) : (Ir.cells (Ir.bytes n z)).length = n := by unfold Ir.cells; rw [List.length_map, bytes_len]

theorem storeOk_ok {T : Types} {ty : Ty} {sh : Sh} {op : StoreOp} (hk : kind T ty = some sh) (hz : (T.lay ty).size = op.bytes)
    (ho : storeOk op sh = true) {x : Val} {t : SV} (hx : Is θ sh x [t]) :
    ∃ n, op.number (val θ t) = some n ∧ T.store ty x = Ir.cells (Ir.bytes op.bytes n) := by
  have fits : ∀ n : Nat, Ir.fit op.bytes (Ir.cells (Ir.bytes op.bytes n)) = Ir.cells (Ir.bytes op.bytes n) := by
    intro n
    have := fit_full (Ir.cells (Ir.bytes op.bytes n))
    rwa [cells_len] at this
  unfold Ir.Types.store Ir.Types.depth Ir.Types.encode
  dsimp only
  rw [hz]
  cases sh with
  | int it =>
    obtain ⟨hit, hn, hv⟩ := kind_int hk
    obtain ⟨z, b, rfl, e, hi, _⟩ := hx
    cases e
    have hd : (Ir.Key.isInt (T.key ty)) = true := by rcases kind_key hk with ⟨s, w, e⟩ | e <;> rw [e] <;> rfl
    have key : ∀ n : Nat, n % 256 ^ op.bytes = (it.rep z) % 256 ^ op.bytes → Ir.fit op.bytes (match T.key ty, Val.int z with
        | .ref _ u, v | .ptr _ u, v => if T.wide u then
            match v with
            | .fat a k => Ir.cells (Ir.bytes 8 a.toNat ++ Ir.bytes 8 k.toNat)
            | _ => []
          else Ir.cells (Ir.bytes 8 v.word.toNat)
        | .fn _ _ _, .code f e => Ir.cells (Ir.bytes 8 f.toNat ++ Ir.bytes 8 e.toNat)
        | .float _, .bits bs | .vec _ _, .bits bs | .mask _ _, .bits bs => Ir.cells bs
        | .array u _, .agg vs => vs.flatMap (T.encode T.keys.size u)
        | .tuple us, .agg vs => Ir.fields (T.encode T.keys.size) 0 ((us.zip ((T.lay ty).offs.headD [])).zip vs)
        | .adt _ _, .agg vs => match T.shape ty with
          | .struct us => Ir.fields (T.encode T.keys.size) 0 ((us.zip ((T.lay ty).offs.headD [])).zip vs)
          | .enum _ => []
        | .adt _ _, .enm k vs => match T.shape ty with
          | .struct _ => []
          | .enum ts => Ir.cells (Ir.bytes 4 k) ++
              (Ir.fields (T.encode T.keys.size) 4 (((ts.getD k []).zip ((T.lay ty).offs.getD k [])).zip vs))
        | k, v => if k.isInt then Ir.cells (Ir.bytes op.bytes (k.it.rep v.toInt)) else []) = Ir.cells (Ir.bytes op.bytes n) := by
      intro n h
      rw [bytes_same h, ← hit]
      rcases kind_key hk with ⟨s, w, e⟩ | e <;> rw [e] <;> exact fits _
    have he := hi.ev
    obtain ⟨s, n⟩ := it
    unfold storeOk at ho
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ho
    dsimp only at hn he ho
    rcases ho with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · refine ⟨(eval θ b).toNat, rfl, key _ ?_⟩
      rw [he]; unfold canon IT.rep; rw [ite_eq_left rfl, BitVec.toNat_ofInt]
    · refine ⟨(lo (eval θ b)).toNat, rfl, key _ ?_⟩
      rw [he, canon_lo]; unfold IT.rep; rw [BitVec.toNat_ofInt]
    · refine ⟨(lo (eval θ b)).toNat, rfl, key _ ?_⟩
      rw [he, canon_lo]; unfold IT.rep; rw [BitVec.toNat_ofInt]
      show _ % 65536 = _ % 65536
      dsimp only
      omega
    · refine ⟨(lo (eval θ b)).toNat, rfl, key _ ?_⟩
      rw [he, canon_lo]; unfold IT.rep; rw [BitVec.toNat_ofInt]
      show _ % 256 = _ % 256
      dsimp only
      omega
  | bool =>
    have ho := beq_iff_eq.mp ho
    subst ho
    obtain ⟨z, b, rfl, e, hi⟩ := hx
    cases e
    refine ⟨(lo (eval θ b)).toNat, rfl, ?_⟩
    rw [kind_bool hk, hi]
    cases z <;> exact fits _
  | ptr =>
    have ho := beq_iff_eq.mp ho
    subst ho
    obtain ⟨z, b, rfl, e, hi⟩ := hx
    cases e
    refine ⟨(eval θ b).toNat, rfl, ?_⟩
    obtain ⟨w, u, h3, h4⟩ := kind_ptr hk
    rw [hi]
    rcases h3 with h3 | h3 <;> rw [h3] <;> dsimp only <;> rw [h4] <;> exact fits _
  | fat => cases ho
  | code => cases ho

theorem bytes_pos (op : StoreOp) : 0 < op.bytes := by cases op <;> decide

theorem wsteps_ok {C : Ctx} {k : Know} {θ : Env} {n l : Nat} {rest : List Wasm.Frame} (hb : C.P.mod.body? C.wf = some C.body) :
    ∀ {w : Spot} {a : Wasm.State}, Knows θ a.mem k → a.frames = frameOf θ C.wf C.ar w :: rest →
      (∃ gs, a.globals = .i32 (lo (eval θ (frT k.need 0))) :: gs) →
      ∃ b, b = { a with frames := frameOf θ C.wf C.ar (wsteps C k n w) :: rest } ∧ Wasm.Steps C.P.mod a b ∧ Goes (sized C.P C.M l) a [] b := by
  induction n with
  | zero => intro w a _ hf _; exact ⟨a, by cases a; cases hf; rfl, .here _, .here (C := sized C.P C.M l) _⟩
  | succ n ih =>
    intro w a K hf hg
    unfold wsteps
    split
    · rename_i hq
      split
      · rename_i w' h
        have h1 := wnext_ok K hb hf hg h
        have ha : askAt C.P a = none := by
          unfold askAt Wasm.State.at?
          rw [hf]
          exact Option.isNone_iff_eq_none.mp hq
        obtain ⟨b, e, h2, h3⟩ := ih (w := w') (a := { a with frames := frameOf θ C.wf C.ar w' :: rest }) K rfl hg
        exact ⟨b, e, .more h1 h2, .more (C := sized C.P C.M l) (move_of ha h1) h3⟩
      · exact ⟨a, by cases a; cases hf; rfl, .here _, .here (C := sized C.P C.M l) _⟩
    · exact ⟨a, by cases a; cases hf; rfl, .here _, .here (C := sized C.P C.M l) _⟩

theorem put_append (bs cs : List UInt8) : ∀ (m : Memory) (a : Nat), m.put a (bs ++ cs) = (m.put a bs).put (a + bs.length) cs := by
  induction bs with
  | nil => intro m a; rfl
  | cons b bs ih =>
    intro m a
    show Memory.put _ (a + 1) (bs ++ cs) = _
    rw [ih, List.length_cons, show a + (bs.length + 1) = a + 1 + bs.length by omega]
    rfl

theorem pair_bytes {T : Types} {ty : Ty} {sh : Sh} (hk : kind T ty = some sh) (hz : (T.lay ty).size = 16) {x : Val} {s1 s2 : SV}
    (hx : Is θ sh x [s1, s2]) : T.store ty x = Ir.cells (Ir.bytes 8 (eval θ s1.tm).toNat ++ Ir.bytes 8 (eval θ s2.tm).toNat) := by
  have hl : (Ir.cells (Ir.bytes 8 (eval θ s1.tm).toNat ++ Ir.bytes 8 (eval θ s2.tm).toNat)).length = 16 := by
    unfold Ir.cells; rw [List.length_map, List.length_append, bytes_len, bytes_len]
  have hf := fit_full (Ir.cells (Ir.bytes 8 (eval θ s1.tm).toNat ++ Ir.bytes 8 (eval θ s2.tm).toNat))
  rw [hl] at hf
  unfold Ir.Types.store Ir.Types.depth Ir.Types.encode
  dsimp only
  rw [hz]
  cases sh with
  | int it => obtain ⟨_, _, _, e, _⟩ := hx; cases e
  | bool => obtain ⟨_, _, _, e, _⟩ := hx; cases e
  | ptr => obtain ⟨_, _, _, e, _⟩ := hx; cases e
  | fat =>
    obtain ⟨p, n, a, b, rfl, e, h1, h2⟩ := hx
    cases e
    obtain ⟨w, u, h3, h4⟩ := kind_fat hk
    rw [← h1, ← h2]
    rcases h3 with h3 | h3 <;> rw [h3] <;> dsimp only <;> rw [ite_eq_left h4] <;> exact hf
  | code =>
    obtain ⟨p, n, a, b, rfl, e, h1, h2⟩ := hx
    cases e
    obtain ⟨ps, rt, m, h3⟩ := kind_code hk
    rw [← h1, ← h2, h3]
    exact hf

theorem pair_ok {args : List Val} {fi : Ir.Frame} {t : Tm} {ty : Ty} {v : Arg} (E : Enter C.P C.M C.f args m0 a0)
    (F : Above C.P C.M C.f) (hb : C.P.mod.body? C.wf = some C.body) (hq : (C.P.asks C.wf w.pc).isNone = true)
    (R : Rel C own m0 a0 rest θ k p w s a) (hs : s.frames = [fi]) (H : Here C.f own θ p fi) (he : EffAt W C.M own θ fi s.mem (.store t ty v))
    {x y : Wasm.MemArg} {sb sa sd sc s1 s2 : SV} {st st1 : List SV} {w1 : Spot} (hw1 : w1 = wsteps C (bare k) 12 (w.go st))
    (hi : C.body.code[w.pc]? = some (.store .i64 x)) (hst : w.stack = sb :: sa :: st) (hv : v.2 = [s1, s2])
    (hi2 : C.body.code[w1.pc]? = some (.store .i64 y)) (hst2 : w1.stack = sd :: sc :: st1)
    (h : sa.ty = .i32 ∧ sc.ty = .i32 ∧ kind C.M.tab.types ty = some v.1 ∧ (C.M.tab.types.lay ty).size = 16 ∧ sameS k.need sb s1 = true ∧
          sameS k.need sd s2 = true ∧ covers { k with spans := (next8 t, 8) :: (t, 16) :: k.spans } sa.tm x.offset 8 (t, 16) = true ∧
          covers { k with spans := (next8 t, 8) :: (t, 16) :: k.spans } sc.tm y.offset 8 (next8 t, 8) = true ∧ closed k p w = true ∧ inT k.atoms k.ver t = true ∧
          inT k.atoms k.ver (next8 t) = true ∧ inS k.atoms k.ver w1.locals = true ∧ inS k.atoms k.ver w1.stack = true ∧
          (C.P.asks C.wf w1.pc).isNone = true ∧ s1.ty = .i64 ∧ s2.ty = .i64) :
    (∃ q, Ir.Ends W C.M s [] (.wrong q)) ∨ ∃ θ' s' a', Ir.Runs W C.M s [] s' ∧ Goes (sized C.P C.M 1) a [] a' ∧
      Rel C own m0 a0 rest θ' { k with spans := (next8 t, 8) :: (t, 16) :: k.spans, ver := k.ver + 1 } (p.next none none) (w1.go st1) s' a' := by
  have hs : s = ⟨[fi], s.mem⟩ := by cases s; cases hs; rfl
  obtain ⟨b, i, xv, yv, h1, h2, h3, h4, h5, h6⟩ := he
  obtain ⟨g1, g1', g2, g3, g5, g5', g6, g6', g7, g8, g8', g9, g9', g10, ty1, ty2⟩ := h
  rw [← h5] at h4
  cases hc : s.mem.reach (eval θ t) (C.M.tab.types.lay ty).size true with
  | some r =>
    refine .inl ⟨r, ?_⟩
    rw [hs]
    refine wrong_inst (r := fun _ => 0) h1 h2 h3 ?_
    rw [h4]
    unfold Ir.storeAt
    rw [hc]
  | none =>
    rw [g3] at hc
    have L := landed R.keeps.mem.agree R.keeps.mem.ok hc (by decide)
    rw [hv] at h6
    have hbyt := pair_bytes g2 g3 h6
    obtain ⟨z1, z2⟩ := (R.clear E F).range R.keeps.mem.ok hc (by decide)
    have hin := L.inside
    have hsz := R.knows.size
    have hn8 : (eval θ (next8 t)).toNat = (eval θ t).toNat + 8 := by
      unfold next8
      rw [mkAdd_eval]
      show (eval θ t + 8#64).toNat = _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hK : Knows θ a.mem { k with spans := (next8 t, 8) :: (t, 16) :: k.spans } := by
      refine ⟨R.knows.facts, ⟨R.knows.view.size, R.knows.view.get⟩, fun p hp => ?_, R.knows.size, R.knows.base, R.knows.cells⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · refine ⟨by show 0 < 8; decide, by show (eval θ (next8 t)).toNat + 8 ≤ _; omega, by show k.cap ≤ (eval θ (next8 t)).toNat; omega, fun j hj => ?_⟩
        show ¬ Scr θ k.need k.offs ((eval θ (next8 t)).toNat + j)
        rw [hn8, Nat.add_assoc]
        exact z2 (8 + j) (by have : j < 8 := hj; omega)
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨by show 0 < 16; decide, L.inside, z1, z2⟩
        · exact R.knows.spans p hp
    have h9 := (covers_ok hK (List.mem_cons_of_mem _ (List.mem_cons_self ..)) g6).1
    have h10 := (covers_ok hK (List.mem_cons_self ..) g6').1
    have h9 : (lo (eval θ sa.tm)).toNat + x.offset = (eval θ t).toNat := h9
    have h10 : (lo (eval θ sc.tm)).toNat + y.offset = (eval θ t).toNat + 8 := h10.trans hn8
    let n1 := (eval θ s1.tm).toNat
    let n2 := (eval θ s2.tm).toNat
    let g₁ := a.mem.put (eval θ t).toNat (Ir.bytes 8 n1)
    let bs := Ir.bytes 8 n1 ++ Ir.bytes 8 n2
    have hbl : bs.length = 16 := by show List.length (Ir.bytes 8 n1 ++ Ir.bytes 8 n2) = _; rw [List.length_append, bytes_len, bytes_len]
    let g₂ := a.mem.put (eval θ t).toNat bs
    have hg2 : g₂ = g₁.put ((eval θ t).toNat + 8) (Ir.bytes 8 n2) := by
      show a.mem.put _ (_ ++ _) = _
      rw [put_append, bytes_len]
    have hz1 : g₁.size = a.mem.size := Wasm.Memory.put_size _ _ _
    have hz2 : g₂.size = a.mem.size := Wasm.Memory.put_size _ _ _
    unfold closed at g7
    simp only [Bool.and_eq_true] at g7
    obtain ⟨⟨⟨c1, c3⟩, c4⟩, c5⟩ := g7
    have hk0 : 0 < k.atoms := by
      unfold inK at c1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at c1
      exact c1.1.1.1
    have c1' : inK { k with spans := (next8 t, 8) :: (t, 16) :: k.spans } = true := by
      unfold inK at c1 ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons] at c1 ⊢
      exact ⟨⟨⟨c1.1.1.1, c1.1.1.2⟩, g8', g8, c1.1.2⟩, c1.2⟩
    have c5' : inS k.atoms k.ver st = true := by
      rw [hst] at c5
      have c5 := List.all_eq_true.mp c5
      exact List.all_eq_true.mpr fun z hz => c5 z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
    have c6' : inS k.atoms k.ver st1 = true := by
      rw [hst2] at g9'
      have c5 := List.all_eq_true.mp g9'
      exact List.all_eq_true.mpr fun z hz => c5 z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
    have same : ∀ g : Memory, Same k.atoms k.ver θ ⟨θ.atom, fun v => if v = k.ver + 1 then g else θ.mem v⟩ := fun g => ⟨fun _ _ => rfl, fun v hv => by
      show (if v = k.ver + 1 then g else θ.mem v) = _
      rw [ite_eq_right (by omega)]⟩
    let θ₁ : Env := ⟨θ.atom, fun v => if v = k.ver + 1 then g₁ else θ.mem v⟩
    let θ₂ : Env := ⟨θ.atom, fun v => if v = k.ver + 1 then g₂ else θ.mem v⟩
    have S₁ : Same k.atoms k.ver θ θ₁ := same g₁
    have S₂ : Same k.atoms k.ver θ θ₂ := same g₂
    let a₁ : Wasm.State := { a with frames := frameOf θ C.wf C.ar (w.go st) :: rest, mem := g₁ }
    have hst1 : Wasm.step C.P.mod a = .next a₁ := by
      refine (R.at hb hq hi).step fun b' _ => ?_
      have e1 : frameOf θ C.wf C.ar w = { frameOf θ C.wf C.ar w with stack := .i64 (eval θ s1.tm) :: .i32 (lo (eval θ sa.tm)) :: st.map (val θ) } := by
        unfold frameOf; rw [hst, List.map_cons, List.map_cons, val32 g1, sameS_ok R.knows.based g5, val64 ty1]
      rw [e1]
      show settled a _ rest (Wasm.plain _ _ _ _) = _
      unfold Wasm.plain
      dsimp only [Wasm.StoreOp.number]
      unfold Memory.store
      rw [h9, ite_eq_left (by show _ + 8 ≤ _; omega)]
      rfl
    have hv0 : (if k.ver + 1 = k.ver + 1 then g₁ else θ.mem (k.ver + 1)) = g₁ := ite_eq_left rfl
    have hv2 : (if k.ver + 1 = k.ver + 1 then g₂ else θ.mem (k.ver + 1)) = g₂ := ite_eq_left rfl
    have K₁ : Knows θ₁ a₁.mem (bare k) := by
      have c1a := c1
      unfold inK at c1a
      simp only [Bool.and_eq_true, decide_eq_true_eq] at c1a
      have hv1 : θ₁.mem (bare k).ver = g₁ := hv0
      refine ⟨S₁.facts c1a.1.1.2 R.knows.facts, ⟨by rw [hv1], fun x _ => by rw [hv1]⟩, fun _ h => (nomatch h), by show g₁.size ≤ _; rw [hz1]; exact hsz, ?_, fun _ h => (nomatch h)⟩
      show k.need ≤ (θ.atom 0).toNat ∧ (θ.atom 0).toNat ≤ g₁.size ∧ _
      rw [hz1]
      exact R.knows.base
    obtain ⟨v0, gs, hgl0, hgl⟩ := R.globals
    obtain ⟨b₁, e₁, _, hgo⟩ := wsteps_ok (C := C) (n := 12) (l := 1) (rest := rest) hb K₁ (w := w.go st) (a := a₁)
      (by show frameOf θ C.wf C.ar (w.go st) :: rest = _
          unfold frameOf Spot.go
          dsimp only
          rw [S₁.vals c4, S₁.vals c5'])
      ⟨gs, by show a.globals = _; rw [hgl, show eval θ₁ (frT (bare k).need 0) = eval θ (frT k.need 0) from frT_same (θ := θ) (θ' := θ₁) (S₁.atom 0 hk0) _ _]⟩
    rw [← hw1] at e₁
    have hfr : b₁.frames = frameOf θ C.wf C.ar w1 :: rest := by
      rw [e₁]
      unfold frameOf
      dsimp only
      rw [S₁.vals g9, S₁.vals g9']
    let a₂ : Wasm.State := { a with frames := frameOf θ₂ C.wf C.ar (w1.go st1) :: rest, mem := g₂ }
    have hst2' : Wasm.step C.P.mod b₁ = .next a₂ := by
      rw [Wasm.step_eq hfr hb hi2]
      have e1 : frameOf θ C.wf C.ar w1 = { frameOf θ C.wf C.ar w1 with stack := .i64 (eval θ s2.tm) :: .i32 (lo (eval θ sc.tm)) :: st1.map (val θ) } := by
        unfold frameOf; rw [hst2, List.map_cons, List.map_cons, val32 g1', sameS_ok R.knows.based g5', val64 ty2]
      rw [e1]
      show settled b₁ _ rest (Wasm.plain _ _ _ _) = _
      unfold Wasm.plain
      dsimp only [Wasm.StoreOp.number]
      unfold Memory.store
      have hm₁ : b₁.mem = g₁ := by rw [e₁]
      rw [h10, hm₁, ite_eq_left (by show _ + 8 ≤ _; rw [hz1]; omega)]
      show Wasm.Out.next { b₁ with frames := _ :: rest, mem := g₁.put _ (Ir.bytes 8 n2) } = _
      rw [← hg2, e₁]
      show Wasm.Out.next { a with frames := (frameOf θ C.wf C.ar w1).go (st1.map (val θ)) :: rest, mem := g₂ } = _
      congr 3
      unfold frameOf Spot.go Wasm.Frame.go
      dsimp only
      rw [S₂.vals g9, S₂.vals c6']
    have ask0 : ∀ (c : Wasm.State) (u : Spot) (θ' : Env), c.frames = frameOf θ' C.wf C.ar u :: rest → (C.P.asks C.wf u.pc).isNone = true → askAt C.P c = none := by
      intro c u θ' hc hq
      unfold askAt Wasm.State.at?
      rw [hc]
      exact Option.isNone_iff_eq_none.mp hq
    have hgoes : Goes (sized C.P C.M 1) a [] a₂ :=
      .more (C := sized C.P C.M 1) (move_of (ask0 _ _ _ R.frames hq) hst1) (hgo.trans (.more (C := sized C.P C.M 1) (move_of (ask0 _ _ _ hfr g10) hst2') (.here _)))
    have hm : s.mem.reach (eval θ t) bs.length true = none := by rw [hbl]; exact hc
    refine .inr ⟨θ₂, ⟨[fi.after i.res none], s.mem.write (eval θ t) (Ir.cells bs)⟩, a₂, ?_, hgoes, ?_⟩
    · rw [hs]
      refine runs_inst (r := fun _ => 0) h1 h2 h3 ?_
      rw [h4]
      unfold Ir.storeAt
      rw [g3, hc, hbyt]
    · refine ⟨⟨_, rfl, ?_⟩, rfl, R.left, R.top, R.area, globals_same (θ := θ) (θ' := θ₂) rfl (n := k.need) R.globals, R.mine, R.offs, R.cap, Keeps.write R.keeps hm (by rw [hbl]; decide) rfl rfl, ?_⟩
      · have H' : Here C.f own θ₂ { p with big := [] } fi := ⟨H.fn, H.blk, H.pos, H.slots, S₂.env c3 H.env, bigNone⟩
        have : Here C.f own θ₂ (p.next i.res none) (fi.after i.res none) := H'.next (d := i.res) (a := none) (v := none) trivial
        have e2 : p.next i.res none = p.next none none := by unfold Pt.next; cases i.res <;> rfl
        rw [e2] at this
        exact this
      · refine hK.bump S₂ c1' (Nat.le_of_eq hz2.symm) (by rw [hz2]; exact hsz) hv2 (fun y hy => ?_) k.atoms
        show (a.mem.put (eval θ t).toNat bs).get y = _
        rw [Wasm.Memory.get_put]
        split
        · by_cases h10 : y - (eval θ t).toNat < 16
          · refine absurd hy ?_
            have := z2 _ h10
            rwa [show (eval θ t).toNat + (y - (eval θ t).toNat) = y by omega] at this
          · rw [List.getElem?_eq_none (by omega)]; rfl
        · rfl

theorem store_ok {args : List Val} {e : Know × Pt × Spot} {fi : Ir.Frame} {t : Tm} {ty : Ty} {v : Arg} (E : Enter C.P C.M C.f args m0 a0)
    (F : Above C.P C.M C.f)
    (hb : C.P.mod.body? C.wf = some C.body) (hq : (C.P.asks C.wf w.pc).isNone = true) (R : Rel C own m0 a0 rest θ k p w s a)
    (hs : s.frames = [fi]) (H : Here C.f own θ p fi) (he : EffAt W C.M own θ fi s.mem (.store t ty v))
    (h : over C k p w (.store t ty v) = some e) :
    (∃ q, Ir.Ends W C.M s [] (.wrong q)) ∨ ∃ θ' s' a', Ir.Runs W C.M s [] s' ∧ Goes (sized C.P C.M 1) a [] a' ∧
      Rel C own m0 a0 rest θ' e.1 e.2.1 e.2.2 s' a' := by
  have hs' := hs
  have he' := he
  have hs : s = ⟨[fi], s.mem⟩ := by cases s; cases hs; rfl
  obtain ⟨b, i, x, y, h1, h2, h3, h4, h5, h6⟩ := he
  unfold over at h
  dsimp only at h
  split at h
  · rename_i hi hst hv
    split at h
    · rename_i hi2 hst2
      obtain ⟨h7, rfl⟩ := of_guard h
      exact pair_ok E F hb hq R hs' H he' rfl hi hst hv hi2 hst2 h7
    · cases h
  · rename_i op q sb sa st s1 hi hst hv
    obtain ⟨⟨g1, g2, g3, g4, g5, g6, g7, g8⟩, rfl⟩ := of_guard h
    rw [← h5] at h4
    cases hc : s.mem.reach (eval θ t) (C.M.tab.types.lay ty).size true with
    | some r =>
      refine .inl ⟨r, ?_⟩
      rw [hs]
      refine wrong_inst (r := fun _ => 0) h1 h2 h3 ?_
      rw [h4]
      unfold Ir.storeAt
      rw [hc]
    | none =>
      rw [g3] at hc
      have L := landed R.keeps.mem.agree R.keeps.mem.ok hc (bytes_pos op)
      rw [hv] at h6
      obtain ⟨n, h7, h8⟩ := storeOk_ok g2 g3 g4 h6
      obtain ⟨z1, z2⟩ := (R.clear E F).range R.keeps.mem.ok hc (bytes_pos op)
      have hK : Knows θ a.mem { k with spans := (t, op.bytes) :: k.spans } := by
        refine ⟨R.knows.facts, ⟨R.knows.view.size, R.knows.view.get⟩, fun p hp => ?_, R.knows.size, R.knows.base, R.knows.cells⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨bytes_pos op, L.inside, z1, z2⟩
        · exact R.knows.spans p hp
      have h9 := (covers_ok hK (List.mem_cons_self ..) g6).1
      let g' := a.mem.put (eval θ t).toNat (Ir.bytes op.bytes n)
      let a' : Wasm.State := { a with frames := frameOf θ C.wf C.ar (w.go st) :: rest, mem := g' }
      have hst' : Wasm.step C.P.mod a = .next a' := by
        refine (R.at hb hq hi).step fun b' _ => ?_
        have e1 : frameOf θ C.wf C.ar w = { frameOf θ C.wf C.ar w with stack := val θ sb :: .i32 (lo (eval θ sa.tm)) :: st.map (val θ) } := by
          unfold frameOf; rw [hst, List.map_cons, List.map_cons, val32 g1]
        rw [e1]
        show settled a _ rest (Wasm.plain _ _ _ _) = _
        unfold Wasm.plain
        dsimp only
        rw [sameS_ok R.knows.based g5, h7]
        dsimp only
        unfold Memory.store
        rw [h9, ite_eq_left L.inside]
        rfl
      have hm : s.mem.reach (eval θ t) (Ir.bytes op.bytes n).length true = none := by rw [bytes_len]; exact hc
      have hne : (Ir.bytes op.bytes n).length ≠ 0 := by rw [bytes_len]; exact Nat.ne_of_gt (bytes_pos op)
      let θ' : Env := ⟨θ.atom, fun v => if v = k.ver + 1 then g' else θ.mem v⟩
      have S : Same k.atoms k.ver θ θ' := ⟨fun _ _ => rfl, fun v hv => by
        show (if v = k.ver + 1 then g' else θ.mem v) = _
        rw [ite_eq_right (by omega)]⟩
      unfold closed at g7
      simp only [Bool.and_eq_true] at g7
      obtain ⟨⟨⟨c1, c3⟩, c4⟩, c5⟩ := g7
      have hk0 : 0 < k.atoms := by
        unfold inK at c1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at c1
        exact c1.1.1.1
      have c1' : inK { k with spans := (t, op.bytes) :: k.spans } = true := by
        unfold inK at c1 ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons] at c1 ⊢
        exact ⟨⟨⟨c1.1.1.1, c1.1.1.2⟩, g8, c1.1.2⟩, c1.2⟩
      have hzg : g'.size = a.mem.size := Wasm.Memory.put_size _ _ _
      have hl : (Ir.bytes op.bytes n).length = op.bytes := held_len _ _
      have c5' : inS k.atoms k.ver st = true := by
        rw [hst] at c5
        have c5 := List.all_eq_true.mp c5
        exact List.all_eq_true.mpr fun z hz => c5 z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
      refine .inr ⟨θ', ⟨[fi.after i.res none], s.mem.write (eval θ t) (Ir.cells (Ir.bytes op.bytes n))⟩, a', ?_, ?_, ?_⟩
      · rw [hs]
        refine runs_inst (r := fun _ => 0) h1 h2 h3 ?_
        rw [h4]
        unfold Ir.storeAt
        rw [g3, hc, h8]
      · refine .more (C := sized C.P C.M 1) (move_of ?_ hst') (.here _)
        unfold askAt Wasm.State.at?
        rw [R.frames]
        exact Option.isNone_iff_eq_none.mp hq
      · refine ⟨⟨_, rfl, ?_⟩, ?_, R.left, R.top, R.area, globals_same (θ := θ) (θ' := θ') (S.atom 0 hk0) (n := k.need) R.globals, R.mine, R.offs, R.cap, Keeps.write R.keeps hm hne rfl rfl, ?_⟩
        · have H' : Here C.f own θ' { p with big := [] } fi := ⟨H.fn, H.blk, H.pos, H.slots, S.env c3 H.env, bigNone⟩
          have : Here C.f own θ' (p.next i.res none) (fi.after i.res none) := H'.next (d := i.res) (a := none) (v := none) trivial
          have e2 : p.next i.res none = p.next none none := by unfold Pt.next; cases i.res <;> rfl
          rw [e2] at this
          exact this
        · show frameOf θ C.wf C.ar (w.go st) :: rest = _
          unfold frameOf Spot.go
          dsimp only
          rw [S.vals c4, S.vals c5']
        · refine hK.bump S c1' (Nat.le_of_eq hzg.symm) (by rw [hzg]; exact R.knows.size) ?_ (fun y hy => ?_) k.atoms
          · show (if k.ver + 1 = k.ver + 1 then g' else _) = g'
            rw [ite_eq_left rfl]
          · show (a.mem.put (eval θ t).toNat (Ir.bytes op.bytes n)).get y = _
            rw [Wasm.Memory.get_put]
            split
            · by_cases h10 : y - (eval θ t).toNat < op.bytes
              · refine absurd hy ?_
                have := z2 _ h10
                rwa [show (eval θ t).toNat + (y - (eval θ t).toNat) = y by omega] at this
              · rw [List.getElem?_eq_none (by omega)]; rfl
            · rfl
  · cases h

theorem atoms_ok {θ : Env} : ∀ {ws : List Value} {n : Nat}, (∀ i v, ws[i]? = some v → θ.atom (n + i) = bitsV v) → Atoms θ n ws
  | [], _, _ => trivial
  | v :: ws, n, h => ⟨h 0 v rfl, atoms_ok fun i x hx => by rw [Nat.add_right_comm]; exact h (i + 1) x hx⟩

def callsOf (M : Ir.Module) (f : FnId) : List FnId := (calleesOf M f).toList

theorem popS_in {n na nv : Nat} : ∀ {vs ss r : List SV}, popS n vs ss = some r → inS na nv ss = true → inS na nv r = true
  | [], _, _, e1, e2 => by cases e1; exact e2
  | _ :: _, [], _, e1, _ => by cases e1
  | v :: vs, s :: ss, r, e1, e2 => by
    unfold popS at e1
    split at e1
    · unfold inS at e2
      rw [List.all_cons, Bool.and_eq_true] at e2
      exact popS_in e1 e2.2
    · cases e1

theorem back_core {Q : Ir.State → Wasm.State → Prop} {e : Know × Pt × Spot} {fi : Ir.Frame} {args : List Val}
    {g : FnId} {res : Option Vid} (E : Enter C.P C.M C.f args m0 a0) (F : Above C.P C.M C.f)
    (R : Rel C own m0 a0 rest θ k p w s a) (H : Here C.f own θ p fi) {i : Ir.Inst} {hd' : Ir.Head} {vw : List Value} {st : List SV}
    (h4 : i.res = res) (hh : C.M.head? g = some hd') (g4 : byArea C.M.tab.types hd'.ret = false) (g5 : closed k p w = true)
    (g6 : res.isSome = true → hd'.ret.isSome = true) (c5' : inS k.atoms k.ver st = true) (h8 : afterCall C k p w hd'.ret res st = some e)
    (hQ : ∀ θ' s' a', Rel C own m0 a0 rest θ' e.1 e.2.1 e.2.2 s' a' → Q s' a') {v : Option Val} {m' : Mem} {b' : Wasm.State}
    (B : Back C.P C.M C.f g own m0 a0 s.mem a (frameOf θ C.wf C.ar w) rest vw (st.map (val θ)) v m' b') :
    Q ⟨[{ fi.after none none with env := Ir.give (fi.after none none).env (Ir.dest i.res false) v }], m'⟩ b' := by
  have B1 := B.result hh
  have hbz : b'.mem.size ≤ 2 ^ 32 := B.keeps.mem.size.2
  unfold closed at g5
  simp only [Bool.and_eq_true] at g5
  obtain ⟨⟨⟨c1, c3⟩, c4⟩, c5⟩ := g5
  have hk0 : 0 < k.atoms := by
    unfold inK at c1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c1
    exact c1.1.1.1
  have hhome : ∀ y, Scr θ k.need k.offs y → b'.mem.get y = a.mem.get y := by
    intro y hy
    have hbs := R.knows.base
    have hsp := R.at_sp
    have htp := R.top
    have e1 : (BitVec.ofNat 64 y).toNat = y := by rw [BitVec.toNat_ofNat]; have := hy.2.1; omega
    have e2 : b'.mem.fn (BitVec.ofNat 64 y) = a.mem.fn (BitVec.ofNat 64 y) := by
      refine B.home _ ⟨by rw [e1]; have := hy.1; omega, by rw [e1]; have := hy.2.1; omega⟩ (fun r hr => ?_) ?_
      · cases h11 : r.has (BitVec.ofNat 64 y) 1 with
        | false => rfl
        | true => have := (R.clear E F r hr _ h11).1; rw [e1] at this; exact absurd hy this
      · rintro ⟨hd2, _, k1, k2, _⟩
        rw [hh] at k1
        cases k1
        rw [g4] at k2
        cases k2
    have hz := B.size
    unfold Wasm.Memory.fn at e2
    rw [e1, ite_eq_left (by have := hy.2.1; omega), ite_eq_left (by have := hy.2.1; omega)] at e2
    have e3 := congrArg BitVec.toNat (Option.some.inj e2)
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt8.toNat_lt _), Nat.mod_eq_of_lt (UInt8.toNat_lt _)] at e3
    exact UInt8.toNat_inj.mp e3
  have hfi : ∀ x : Option Val, (res = none ∨ ∃ y, x = some y) →
      ({ fi.after none none with env := Ir.give (fi.after none none).env (Ir.dest i.res false) x } : Ir.Frame) = fi.after res x := by
    intro x hx
    rw [h4]
    cases res with
    | none => rfl
    | some r => rcases hx with hx | ⟨y, rfl⟩
                · cases hx
                · rfl
  have B2 := B.left.trans R.left
  have B3 : ∃ v gs, a0.globals = .i32 v :: gs ∧ b'.globals = .i32 (lo (eval θ (frT k.need 0))) :: gs := by
    obtain ⟨v, gs, x1, x2⟩ := R.globals
    exact ⟨v, gs, x1, B.globals.trans x2⟩
  unfold afterCall at h8
  split at h8
  · rename_i hr
    cases h8
    rw [hr] at B1
    cases v with
    | some x => exact B1.elim
    | none =>
      have hrn : res = none := by
        cases res with
        | none => rfl
        | some r => have := g6 rfl; rw [hr] at this; cases this
      let θ' : Env := ⟨θ.atom, fun v => if v = k.ver + 1 then b'.mem else θ.mem v⟩
      have S : Same k.atoms k.ver θ θ' := ⟨fun _ _ => rfl, fun v hv => by
        show (if v = k.ver + 1 then b'.mem else θ.mem v) = _
        rw [ite_eq_right (by omega)]⟩
      refine hQ θ' _ b' ⟨⟨_, rfl, ?_⟩, ?_, B2, R.top, R.area, globals_same (θ := θ) (θ' := θ') (S.atom 0 hk0) (n := k.need) B3, R.mine, R.offs, R.cap, B.keeps, ?_⟩
      · rw [hfi none (.inl hrn)]
        have H' : Here C.f own θ' { p with big := [] } fi := ⟨H.fn, H.blk, H.pos, H.slots, S.env c3 H.env, bigNone⟩
        have := H'.next (d := res) (a := none) (v := none) trivial
        rw [hrn] at this ⊢
        exact this
      · refine B1.trans ?_
        unfold frameOf Spot.go
        dsimp only
        rw [S.vals c4, S.vals c5']
      · refine R.knows.bump S c1 B.size hbz ?_ hhome k.atoms
        show (if k.ver + 1 = k.ver + 1 then b'.mem else _) = _
        rw [ite_eq_left rfl]
  · rename_i t hr
    obtain ⟨sh, h9, h10⟩ := Option.map_eq_some_iff.mp h8
    cases h10
    rw [hr] at B1 g4
    cases v with
    | none => exact B1.elim
    | some x =>
      have B1 : if _ then _ else _ := B1
      rw [ite_eq_right (by rw [g4]; decide)] at B1
      obtain ⟨ws, B4, B5⟩ := B1
      let θ' : Env := ⟨fun n => if n < k.atoms then θ.atom n else bitsV (ws.getD (n - k.atoms) (.i32 0)),
        fun v => if v = k.ver + 1 then b'.mem else θ.mem v⟩
      have S : Same k.atoms k.ver θ θ' := ⟨fun n hn => by
        show (if n < k.atoms then θ.atom n else _) = _
        rw [ite_eq_left hn], fun v hv => by
        show (if v = k.ver + 1 then b'.mem else θ.mem v) = _
        rw [ite_eq_right (by omega)]⟩
      have hat : Atoms θ' k.atoms ws := atoms_ok fun j y hy => by
        show (if k.atoms + j < k.atoms then _ else bitsV (ws.getD (k.atoms + j - k.atoms) (.i32 0))) = _
        rw [ite_eq_right (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, hy]
        rfl
      obtain ⟨B6, B7⟩ := rep_is h9 B5 hat
      obtain ⟨B6, B8⟩ := canonS_ok B6
      rw [← B8] at B7
      have h00 : θ'.atom 0 = θ.atom 0 := S.atom 0 hk0
      refine hQ θ' _ b' ⟨⟨_, rfl, ?_⟩, ?_, B2, by rw [h00]; exact R.top, fun hb => ⟨Nat.lt_of_lt_of_le (R.area hb).1 (Nat.le_add_right _ _), fun fr hf => by rw [S.atom 1 (R.area hb).1]; exact (R.area hb).2 fr hf⟩, globals_same h00 B3, by rw [R.mine]; unfold slotsAt; dsimp only; rw [h00], R.offs, R.cap, B.keeps, ?_⟩
      · rw [hfi (some x) (.inr ⟨x, rfl⟩)]
        have H' : Here C.f own θ' { p with big := [] } fi := ⟨H.fn, H.blk, H.pos, H.slots, S.env c3 H.env, bigNone⟩
        exact H'.next (d := res) (a := some (sh, _)) (v := some x) B6
      · refine B4.trans ?_
        unfold frameOf Spot.go
        dsimp only
        rw [S.vals c4, List.map_append, S.vals c5', B7]
      · refine R.knows.bump S c1 B.size hbz ?_ hhome _
        show (if k.ver + 1 = k.ver + 1 then b'.mem else _) = _
        rw [ite_eq_left rfl]

theorem call_core {n : Nat} (hn : 1 ≤ n) {args : List Val} {Q : Ir.State → Wasm.State → Prop} {e : Know × Pt × Spot} {fi : Ir.Frame}
    {g : FnId} {res : Option Vid} (E : Enter C.P C.M C.f args m0 a0)
    (F : Above C.P C.M C.f) (hb : C.P.mod.body? C.wf = some C.body)
    (hq : (C.P.asks C.wf w.pc).isNone = true) (R : Rel C own m0 a0 rest θ k p w s a) (hs : s = ⟨[fi], s.mem⟩) (H : Here C.f own θ p fi)
    {b : Ir.Block} {i : Ir.Inst} {wg : Nat} {hd : Ir.Head} {vs st : List SV}
    (h1 : C.M.block? fi.fn fi.blk = some b) (h2 : b.insts[fi.pos]? = some i) (h3 : i.op = .call g) (h4 : i.res = res)
    (hi : C.body.code[w.pc]? = some (.call wg)) (hh : C.M.head? g = some hd) (g1 : callee C.P C.M g wg = true) (hlen : i.args.length = hd.params.length)
    (g4 : byArea C.M.tab.types hd.ret = false) (g5 : closed k p w = true) (g6 : res.isSome = true → hd.ret.isSome = true)
    (hstk : w.stack.map (val θ) = (vs.map (val θ)).reverse ++ st.map (val θ))
    (hargs : Ir.ArgsOk C.M g (i.args.map (Ir.opnd W.toFixed C.M.tab fi.env)) →
      Args C.P C.M.tab.types a.mem (sp a) hd.params (i.args.map (Ir.opnd W.toFixed C.M.tab fi.env)) (vs.map (val θ)))
    (c5' : inS k.atoms k.ver st = true) (h8 : afterCall C k p w hd.ret res st = some e)
    (hQ : ∀ θ' s' a', Rel C own m0 a0 rest θ' e.1 e.2.1 e.2.2 s' a' → Q s' a') :
    Turn (sized C.P C.M n) W C.M (callsOf C.M) C.f args m0 a0 Q s a := by
  obtain ⟨hd', b0, t0, c0, Cal⟩ := callee_sound g1
  have e0 : hd' = hd := by have := Cal.head; rw [hh] at this; exact (Option.some.inj this).symm
  subst e0
  rcases ir_call (W := W) (rest := []) (m := s.mem) h1 h2 h3 hh Cal.block hlen with ⟨q, hw⟩ | ⟨hA, hO⟩
  · rw [← hs] at hw
    exact .wrong (C := sized C.P C.M n) q a hw (.here _)
  · have hargs := hargs hO
    have hsent : Sent C.P C.M.tab.types a.mem (sp a) hd' (i.args.map (Ir.opnd W.toFixed C.M.tab fi.env)) (vs.map (val θ)) := by
      unfold Sent
      rw [ite_eq_right (by rw [g4]; decide)]
      exact hargs
    obtain ⟨new, T⟩ := Cal.target hsent
    have S := Cal.sends (f := C.f) (m := s.mem) (a0 := a0) hsent hO (out_none hh g4)
    have hst : (frameOf θ C.wf C.ar w).stack = (vs.map (val θ)).reverse ++ st.map (val θ) := by
      exact hstk
    rw [← hs] at hA
    refine turn_call hn E (.here _) hA H.fn ?_ (.here _) R.keeps R.left S Cal.fn (R.at hb hq hi) T hst ?_
    · refine Array.mem_toList_iff.mpr ?_
      have := calleesOf_mem h1 h2 h3
      rwa [H.fn] at this
    · exact fun v m' b' B => back_core E F R H h4 hh g4 g5 g6 c5' h8 hQ B

theorem call_ok {n : Nat} (hn : 1 ≤ n) {args : List Val} {Q : Ir.State → Wasm.State → Prop} {e : Know × Pt × Spot} {fi : Ir.Frame}
    {g : FnId} {res : Option Vid} {as : List Arg} (E : Enter C.P C.M C.f args m0 a0)
    (F : Above C.P C.M C.f) (hb : C.P.mod.body? C.wf = some C.body)
    (hq : (C.P.asks C.wf w.pc).isNone = true) (R : Rel C own m0 a0 rest θ k p w s a) (hs : s.frames = [fi]) (H : Here C.f own θ p fi)
    (he : EffAt W C.M own θ fi s.mem (.call g res as)) (h : over C k p w (.call g res as) = some e)
    (hQ : ∀ θ' s' a', Rel C own m0 a0 rest θ' e.1 e.2.1 e.2.2 s' a' → Q s' a') :
    Turn (sized C.P C.M n) W C.M (callsOf C.M) C.f args m0 a0 Q s a := by
  have hs : s = ⟨[fi], s.mem⟩ := by cases s; cases hs; rfl
  obtain ⟨b, i, h1, h2, h3, h4, h5, h6⟩ := he
  unfold over at h
  dsimp only at h
  split at h
  · rename_i wg hd hi hh
    split at h
    · rename_i hc
      obtain ⟨g1, g2, g3, g4, g5, g6⟩ := hc
      obtain ⟨st, h7, h8⟩ := Option.bind_eq_some_iff.mp h
      exact call_core hn E F hb hq R hs H h1 h2 h3 h4 hi hh g1 (by rw [← h5, g2]) g4 g5 g6 (vs := flat as) (by rw [← List.map_reverse]; exact popS_ok R.knows.based h7)
        (fun _ => takeK_ok g3 h6) (popS_in h7 (by unfold closed at g5; simp only [Bool.and_eq_true] at g5; exact g5.2)) h8 hQ
    · cases h
  · cases h

end Sound

end WasmLeaf.Path

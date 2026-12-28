import WasmLeaf.CallSound

set_option autoImplicit false

namespace WasmLeaf.Path

open Wasm (LoadOp StoreOp Memory Value ValTy Instr)
open Ir (World Mem Val FnId Ty Types Region Vid Dest IT)
open Leaf (Turn Goes FnSim)

theorem bytes_nat : ∀ bs : List UInt8, Ir.bytes bs.length (Ir.nat bs) = bs
  | [] => rfl
  | b :: bs => by
    have hb := UInt8.toNat_lt b
    show UInt8.ofNat (b.toNat + 256 * Ir.nat bs) :: Ir.bytes bs.length ((b.toNat + 256 * Ir.nat bs) / 256) = _
    rw [show (b.toNat + 256 * Ir.nat bs) / 256 = Ir.nat bs by omega, bytes_nat bs]
    congr 1
    refine UInt8.toNat_inj.mp ?_
    rw [UInt8.toNat_ofNat']
    omega

theorem slice_add (g : Memory) (a m n : Nat) : g.slice a (m + n) = g.slice a m ++ g.slice (a + m) n := by
  unfold Memory.slice
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  show g.get (a + (m + i)) = g.get (a + m + i)
  rw [Nat.add_assoc]

theorem cell_bytes {sh : Sh} {op : StoreOp × LoadOp} (h : wideOp sh = some op) {g : Memory} {A n : Nat} {v : Value}
    (hv : op.2.value (Ir.nat (g.slice A op.2.bytes)) = v) (hn : op.1.number v = some n) :
    g.slice A op.1.bytes = Ir.bytes op.1.bytes n := by
  have h8 : ∀ (b : Nat) (m : Nat), m = Ir.nat (g.slice A b) → g.slice A b = Ir.bytes b m := by
    intro b m e
    have := bytes_nat (g.slice A b)
    rw [slice_len] at this
    rw [e, this]
  have lt : ∀ b : Nat, Ir.nat (g.slice A b) < 256 ^ b := by
    intro b
    have := nat_lt (g.slice A b)
    rwa [slice_len] at this
  have hc : op = (.i64, .i64) ∨ op = (.i32, .i32) := by
    unfold wideOp at h
    split at h
    · split at h
      · cases h; exact .inl rfl
      · split at h
        · cases h; exact .inr rfl
        · cases h
    · cases h; exact .inl rfl
    · cases h
  rcases hc with rfl | rfl
  · subst hv
    refine h8 8 n ?_
    have h2 := lt 8
    have h1 : some (BitVec.ofNat 64 (Ir.nat (g.slice A 8))).toNat = some n := hn
    rw [← Option.some.inj h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
  · subst hv
    refine h8 4 n ?_
    have h2 := lt 4
    have h1 : some (BitVec.ofNat 32 (Ir.nat (g.slice A 4))).toNat = some n := hn
    rw [← Option.some.inj h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]

theorem encode_any {T : Types} {u : Ty} {sh : Sh} (hk : kind T u = some sh) (x : Val) (m n : Nat) : T.encode (m + 1) u x = T.encode (n + 1) u x := by
  unfold Ir.Types.encode
  dsimp only
  unfold kind at hk
  split at hk <;> rename_i hq <;> first | (cases hk; done) | (rw [hq]; done) | (rw [hq]; cases x <;> rfl)

variable {θ : Env}

theorem parts_ok {T : Types} {g : Memory} {cs : List (Nat × LoadOp × SV)} {n j A m : Nat} (B : Based θ n)
    (hc : ∀ c ∈ cs, c.2.1.value (Ir.nat (g.slice (A + c.1) c.2.1.bytes)) = val θ c.2.2) :
    ∀ {us : List Ty} {os : List Nat} {as : List Arg} {xs : List Val} {cur e : Nat}, partsOk T cs n j cur us os as = some e → Ars θ as xs →
      ∃ bs, e = cur + bs.length ∧ Ir.fields (T.encode (m + 1)) cur ((us.zip os).zip xs) = Ir.cells bs ∧
        (us.zip xs).flatMap (fun p => T.encode (m + 1) p.1 p.2) = Ir.cells bs ∧ g.slice (A + (j + cur)) bs.length = bs := by
  intro us
  induction us with
  | nil =>
    intro os as xs cur e h hx
    cases os with
    | cons _ _ => cases h
    | nil => cases as with
      | cons _ _ => cases h
      | nil =>
        cases h
        exact ⟨[], rfl, rfl, rfl, rfl⟩
  | cons u us ih =>
    intro os as xs cur e h hx
    cases os with
    | nil => cases h
    | cons o os' => rcases as with _ | ⟨⟨sh, _ | ⟨v, _ | ⟨v2, vs⟩⟩⟩, as'⟩
                    · cases h
                    · cases h
                    · unfold partsOk at h
                      split at h
                      · rename_i op hop
                        split at h
                        · rename_i hg
                          obtain ⟨rfl, g1, g2, g3, g4⟩ := hg
                          cases xs with
                          | nil => exact hx.elim
                          | cons x xs =>
                            obtain ⟨hx1, hx2⟩ := hx
                            obtain ⟨z, h2, h3⟩ := storeOk_ok g1 g2 g3 hx1
                            obtain ⟨bs, e1, e2, e3, e4⟩ := ih h hx2
                            obtain ⟨c, hc1, hc2⟩ := List.any_eq_true.mp g4
                            simp only [Bool.and_eq_true, beq_iff_eq] at hc2
                            obtain ⟨⟨c2, c3⟩, c4⟩ := hc2
                            have h4 := hc c hc1
                            rw [c2, c3, sameS_ok B c4] at h4
                            have h5 := cell_bytes hop h4 h2
                            have henc : T.encode (m + 1) u x = Ir.cells (Ir.bytes op.1.bytes z) := by
                              rw [encode_any g1 x m T.keys.size]
                              exact h3
                            have hcat : ∀ p q : List UInt8, Ir.cells p ++ Ir.cells q = Ir.cells (p ++ q) := fun p q => by
                              unfold Ir.cells; rw [List.map_append]
                            refine ⟨Ir.bytes op.1.bytes z ++ bs, by rw [List.length_append, bytes_len, e1]; omega, ?_, ?_, ?_⟩
                            · show List.replicate (o - o) none ++ T.encode (m + 1) u x ++ Ir.fields (T.encode (m + 1)) (o + (T.encode (m + 1) u x).length) ((us.zip os').zip xs) = _
                              rw [henc, cells_len, e2, Nat.sub_self, ← hcat]
                              rfl
                            · show T.encode (m + 1) u x ++ (us.zip xs).flatMap (fun p => T.encode (m + 1) p.1 p.2) = _
                              rw [henc, e3, hcat]
                            · rw [List.length_append, bytes_len, slice_add, h5]
                              rw [show A + (j + o) + op.1.bytes = A + (j + (o + op.1.bytes)) by omega, e4]
                        · cases h
                      · cases h
                    · cases h

theorem zip_same {β : Type} (f : Ty → Val → List β) (u : Ty) : ∀ xs : List Val,
    ((List.replicate xs.length u).zip xs).flatMap (fun p => f p.1 p.2) = xs.flatMap (f u)
  | [] => rfl
  | x :: xs => by
    show f u x ++ ((List.replicate xs.length u).zip xs).flatMap (fun p => f p.1 p.2) = _
    rw [zip_same f u xs]
    rfl

theorem ars_len : ∀ {as : List Arg} {xs : List Val}, Ars θ as xs → as.length = xs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => congrArg (· + 1) (ars_len h.2)
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem struct_bytes {T : Types} {g : Memory} {cs : List (Nat × LoadOp × SV)} {n j A : Nat} (B : Based θ n)
    (hc : ∀ c ∈ cs, c.2.1.value (Ir.nat (g.slice (A + c.1) c.2.1.bytes)) = val θ c.2.2) {t : Ty} {as : List Arg} {xs : List Val} {fs : List Ty × List Nat}
    (hk : 0 < T.keys.size) (hf : fieldsOf T t as.length = some fs) (hp : partsOk T cs n j 0 fs.1 fs.2 as = some (T.lay t).size) (hx : Ars θ as xs) :
    ∃ bs, bs.length = (T.lay t).size ∧ T.store t (.agg xs) = Ir.cells bs ∧ g.slice (A + j) bs.length = bs := by
  obtain ⟨m, hm⟩ : ∃ m, T.keys.size = m + 1 := ⟨T.keys.size - 1, by omega⟩
  obtain ⟨bs, e1, e2, e3, e4⟩ := parts_ok (m := m) B hc hp hx
  rw [Nat.zero_add] at e1
  refine ⟨bs, e1.symm, ?_, e4⟩
  have hfit : Ir.fit (T.lay t).size (Ir.cells bs) = Ir.cells bs := by
    have := fit_full (Ir.cells bs)
    unfold Ir.cells at this
    rw [List.length_map, ← e1] at this
    exact this
  unfold Ir.Types.store Ir.Types.depth
  rw [hm]
  unfold Ir.Types.encode
  dsimp only
  unfold fieldsOf at hf
  split at hf
  · rename_i us hq
    cases hf
    rw [hq]
    dsimp only
    rw [e2, hfit]
  · rename_i hq
    split at hf
    · rename_i us hs
      cases hf
      rw [hq]
      dsimp only
      rw [hs]
      dsimp only
      rw [e2, hfit]
    · cases hf
  · rename_i u _ hq
    cases hf
    rw [hq]
    dsimp only
    dsimp only at e3
    rw [ars_len hx, zip_same] at e3
    rw [e3, hfit]
  · cases hf

theorem lookup_filter {r : Vid} : ∀ {e : VEnv} {v : Vid} {a : Arg}, (e.filter fun x => x.1 != r).lookup v = some a → v ≠ r ∧ e.lookup v = some a
  | [], _, _, h => by cases h
  | (u, b) :: e, v, a, h => by
    rw [List.filter_cons] at h
    by_cases hu : u = r
    · rw [ite_eq_right (by simp [hu])] at h
      obtain ⟨h1, h2⟩ := lookup_filter h
      refine ⟨h1, ?_⟩
      rw [List.lookup_cons, show (v == u) = false by simpa [hu] using h1]
      exact h2
    · rw [ite_eq_left (by simp [hu]), List.lookup_cons] at h
      rw [List.lookup_cons]
      split at h
      · rename_i e1
        exact ⟨by rw [beq_iff_eq.mp e1]; exact hu, h⟩
      · exact lookup_filter h

theorem envOk_drop {e : VEnv} {r : Ir.Env} (h : EnvOk θ e r) (d : Vid) (x : Val) : EnvOk θ (e.filter fun y => y.1 != d) (r.insert d x) := by
  intro v a hv
  obtain ⟨h1, h2⟩ := lookup_filter hv
  obtain ⟨y, h3, h4⟩ := h v a h2
  refine ⟨y, ?_, h4⟩
  rw [Std.TreeMap.getElem?_insert]
  rw [ite_eq_right (by simpa using fun e => h1 e.symm)]
  exact h3

variable {C : Ctx} {W : World} {own : List Region} {m0 : Mem} {a0 : Wasm.State} {rest : List Wasm.Frame} {k : Know} {p : Pt} {w : Spot}
variable {s : Ir.State} {a : Wasm.State}

theorem build_ok (hL : Placed C.P W) {fi : Ir.Frame} {m : Mem} (H : Here C.f own θ p fi) {x : Tm × Ty × List Arg × Pt} (h : build C p = some x) :
    ∃ fi1 xs, Ir.Runs W C.M ⟨[fi], m⟩ [] ⟨[fi1], m⟩ ∧ Ars θ x.2.2.1 xs ∧ (∃ b i2, C.M.block? fi1.fn fi1.blk = some b ∧ b.insts[fi1.pos]? = some i2 ∧
      i2.op ≠ .slot ∧ i2.res = none ∧ ∀ r, Ir.act W.toFixed C.M.tab m r i2.op i2.ty i2.tys (i2.args.map (Ir.opnd W.toFixed C.M.tab fi1.env)) =
        Ir.storeAt C.M.tab.types m (eval θ x.1) x.2.1 (.agg xs)) ∧ Here C.f own θ x.2.2.2 (fi1.after none none) ∧ x.2.2.2.big = [] := by
  unfold build at h
  split at h
  · cases h
  · rename_i b hb
    split at h
    · rename_i i i2 hi hi2
      split at h
      · rename_i r o r' as h1 h2 h3 h4 h5 h6
        split at h
        · rename_i hr
          subst hr
          dsimp only at h
          obtain ⟨y, h7, h8⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨t, h9, rfl⟩ := Option.map_eq_some_iff.mp h8
          rw [← H.fn, ← H.blk] at hb
          rw [← H.pos] at hi hi2
          have ha := opndsP_ok (F := W.toFixed) hL.fits H.env h6
          let xs := i.args.map (Ir.opnd W.toFixed C.M.tab fi.env)
          have hne : i.op ≠ .slot := by rw [h1]; exact fun e => (nomatch e)
          have hrun := runs_inst (W := W) (rest := []) (m := m) (r := fun _ => 0) (v := some (.agg xs)) (m' := m) hb hi hne (by rw [h1]; rfl)
          rw [h3] at hrun
          have henv : EnvOk θ (p.env.filter fun e => e.1 != r') (fi.after (some r') (some (.agg xs))).env := envOk_drop H.env r' _
          have h10 := opndP_ok (F := W.toFixed) hL.fits henv h7
          refine ⟨_, xs, hrun, ha, ⟨b, i2, hb, hi2, by rw [h2]; exact fun e => (nomatch e), h4, fun q => ?_⟩, ⟨H.fn, H.blk, ?_, H.slots, henv, bigNone⟩, rfl⟩
          · rw [h2, h5]
            have e1 : eval θ t = (Ir.opnd W.toFixed C.M.tab (fi.after (some r') (some (.agg xs))).env o).word := word_ok h10 h9
            have e2 : Ir.opnd W.toFixed C.M.tab (fi.after (some r') (some (.agg xs))).env (.val r') = .agg xs := by
              show Ir.Env.val (fi.env.insert r' (.agg xs)) r' = _
              unfold Ir.Env.val
              simp
            show Ir.storeAt C.M.tab.types m (Ir.opnd W.toFixed C.M.tab _ o).word _ (Ir.opnd W.toFixed C.M.tab _ (.val r')) = _
            rw [← e1, e2]
          · show fi.pos + 1 + 1 = p.pos + 1 + 1
            rw [H.pos]
        · cases h
      · cases h
    · cases h

theorem make_ok (hL : Placed C.P W) {args : List Val} {fi : Ir.Frame} {x : Tm × Ty × List Arg × Pt} {y : Know × Spot} (E : Enter C.P C.M C.f args m0 a0)
    (F : Above C.P C.M C.f) (hb : C.P.mod.body? C.wf = some C.body) (hq : (C.P.asks C.wf w.pc).isNone = true)
    (R : Rel C own m0 a0 rest θ k p w s a) (hs : s.frames = [fi]) (H : Here C.f own θ p fi) (hx : build C p = some x) (h : overC C k w x = some y) :
    (∃ q, Ir.Ends W C.M s [] (.wrong q)) ∨ ∃ θ' s' a', Ir.Runs W C.M s [] s' ∧ Goes (sized C.P C.M 1) a [] a' ∧
      Rel C own m0 a0 rest θ' y.1 x.2.2.2 y.2 s' a' := by
  have hs : s = ⟨[fi], s.mem⟩ := by cases s; cases hs; rfl
  obtain ⟨fi1, xs, hrun, hars, ⟨b, i2, h1, h2, h3, hres, h4⟩, H1, hbig⟩ := build_ok (m := s.mem) hL H hx
  rw [← hs] at hrun
  obtain ⟨t, ty, as, p'⟩ := x
  dsimp only at hars h4 H1 hbig ⊢
  unfold overC at h
  dsimp only at h
  split at h
  · rename_i cv sv dv st hi hst
    split at h
    · rename_i j fs hfo hfs
      obtain ⟨⟨t1, t2, t3, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩, rfl⟩ := of_guard h
      have hbs := R.knows.base
      cases hc : s.mem.reach (eval θ t) (C.M.tab.types.lay ty).size true with
      | some r =>
        refine .inl ⟨r, .pre hrun (wrong_inst (r := fun _ => 0) h1 h2 h3 ?_)⟩
        rw [h4]
        unfold Ir.storeAt
        rw [hc]
      | none =>
        obtain ⟨bs, hlen, hstore, hslice⟩ := struct_bytes (g := a.mem) (A := (θ.atom 0).toNat - k.need) R.knows.based
          (fun c hc => (R.knows.cells c hc).2.2) g5 hfs g6 hars
        have L := landed R.keeps.mem.agree R.keeps.mem.ok hc g2
        obtain ⟨z1, z2⟩ := (R.clear E F).range R.keeps.mem.ok hc g2
        have hK : Knows θ a.mem { k with spans := (t, (C.M.tab.types.lay ty).size) :: k.spans } := by
          refine ⟨R.knows.facts, ⟨R.knows.view.size, R.knows.view.get⟩, fun p hp => ?_, R.knows.size, R.knows.base, R.knows.cells⟩
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨g2, L.inside, z1, z2⟩
          · exact R.knows.spans p hp
        have h9 := (covers_ok hK (List.mem_cons_self ..) g7).1
        rw [Nat.add_zero] at h9
        have hsrc : (lo (eval θ sv.tm)).toNat = (θ.atom 0).toNat - k.need + j := by
          have := (fo_ok hbs.1 hbs.2.2 hfo).1
          rw [lo_toNat, this]
          omega
        let g' := a.mem.put (eval θ t).toNat bs
        let a' : Wasm.State := { a with frames := frameOf θ C.wf C.ar (w.go st) :: rest, mem := g' }
        have hn : lo (eval θ cv.tm) = BitVec.ofNat 32 (C.M.tab.types.lay ty).size := by
          rw [lo_const g1 θ, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans g3 (by decide))]
        have hst' : Wasm.step C.P.mod a = .next a' := by
          refine (R.at hb hq hi).step fun b' _ => ?_
          have e1 : frameOf θ C.wf C.ar w = { frameOf θ C.wf C.ar w with stack := Value.i32 (BitVec.ofNat 32 (C.M.tab.types.lay ty).size) :: Value.i32 (lo (eval θ sv.tm)) :: Value.i32 (lo (eval θ dv.tm)) :: st.map (val θ) } := by
            unfold frameOf; rw [hst, List.map_cons, List.map_cons, List.map_cons, val32 t1, val32 t2, val32 t3, hn]
          rw [e1]
          show settled a _ rest (Wasm.plain _ _ _ _) = _
          unfold Wasm.plain
          dsimp only
          rw [h9, hsrc, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (C.M.tab.types.lay ty).size < 2 ^ 32 from g3), ite_eq_left ⟨by omega, L.inside⟩, ← hlen, hslice]
          rfl
        have hm : s.mem.reach (eval θ t) bs.length true = none := by rw [hlen]; exact hc
        have hne : bs.length ≠ 0 := by rw [hlen]; exact Nat.ne_of_gt g2
        let θ' : Env := ⟨θ.atom, fun v => if v = k.ver + 1 then g' else θ.mem v⟩
        have S : Same k.atoms k.ver θ θ' := ⟨fun _ _ => rfl, fun v hv => by
          show (if v = k.ver + 1 then g' else θ.mem v) = _
          rw [ite_eq_right (by omega)]⟩
        unfold closed at g8
        simp only [Bool.and_eq_true] at g8
        obtain ⟨⟨⟨c1, c3⟩, c4⟩, c5⟩ := g8
        have hk0 : 0 < k.atoms := by
          unfold inK at c1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at c1
          exact c1.1.1.1
        have c1' : inK { k with spans := (t, (C.M.tab.types.lay ty).size) :: k.spans } = true := by
          unfold inK at c1 ⊢
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_cons] at c1 ⊢
          exact ⟨⟨⟨c1.1.1.1, c1.1.1.2⟩, g9, c1.1.2⟩, c1.2⟩
        have hzg : g'.size = a.mem.size := Wasm.Memory.put_size _ _ _
        have c5' : inS k.atoms k.ver st = true := by
          rw [hst] at c5
          have c5 := List.all_eq_true.mp c5
          exact List.all_eq_true.mpr fun z hz => c5 z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz)))
        refine .inr ⟨θ', ⟨[fi1.after none none], s.mem.write (eval θ t) (Ir.cells bs)⟩, a', ?_, ?_, ?_⟩
        · have := runs_inst (W := W) (rest := []) (r := fun _ => 0) h1 h2 h3 (v := none) (m' := s.mem.write (eval θ t) (Ir.cells bs)) (by
            rw [h4]
            unfold Ir.storeAt
            rw [hc, hstore])
          rw [hres] at this
          exact hrun.silent this
        · refine .more (C := sized C.P C.M 1) (move_of ?_ hst') (.here _)
          unfold askAt Wasm.State.at?
          rw [R.frames]
          exact Option.isNone_iff_eq_none.mp hq
        · refine ⟨⟨_, rfl, H1.fn, H1.blk, H1.pos, H1.slots, S.env c3 H1.env, by rw [hbig]; exact bigNone⟩, ?_, R.left, R.top, R.area, globals_same (θ := θ) (θ' := θ') (S.atom 0 hk0) (n := k.need) R.globals, R.mine, R.offs, R.cap, Keeps.write R.keeps hm hne rfl rfl, ?_⟩
          · show frameOf θ C.wf C.ar (w.go st) :: rest = _
            unfold frameOf Spot.go
            dsimp only
            rw [S.vals c4, S.vals c5']
          · refine hK.bump S c1' (Nat.le_of_eq hzg.symm) (by rw [hzg]; exact R.knows.size) ?_ (fun y hy => ?_) k.atoms
            · show (if k.ver + 1 = k.ver + 1 then g' else _) = g'
              rw [ite_eq_left rfl]
            · show (a.mem.put (eval θ t).toNat bs).get y = _
              rw [Wasm.Memory.get_put]
              split
              · by_cases h10 : y - (eval θ t).toNat < bs.length
                · refine absurd hy ?_
                  have := z2 _ (by rw [← hlen]; exact h10)
                  rwa [show (eval θ t).toNat + (y - (eval θ t).toNat) = y by omega] at this
                · rw [List.getElem?_eq_none (by omega)]; rfl
              · rfl
    · cases h
  · cases h

end WasmLeaf.Path

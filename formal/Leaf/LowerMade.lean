import Leaf.LowerKeep
import Leaf.LowerWay
import Leaf.AggHeld

set_option autoImplicit false

namespace Leaf.Lower

open A64Leaf (isScalarTy scalarByteWidth ValRep IrEndsInit IrForeverInit initLeafIrState)
open Leaf (Image Held ArgsHeld Loc Words)
open Leaf.Agg (Room Fits lenOf argLocs regRead read_regs fn_new block_new flatOf flat_cases rep_len rep_ptr)
open Ir.Wf (Sane solid)

theorem ranks_sane {T : Ir.Types} {r : Array Nat} (h : ranksOf T = some r) : Sane T r := by
  unfold ranksOf at h
  dsimp only at h
  split at h
  · rename_i hb
    cases h
    exact Ir.Wf.sane_of (Option.isNone_iff_eq_none.mp hb)
  · cases h

abbrev Params := List (Ir.Vid × Ir.Ty)

structure MadeLow (C : Cfg) (M M' : Ir.Module) (f : Ir.FnId) (r : Array Nat) (w : Nat) (o : Bool × Bool) (h : Ir.Head)
    (bs' : List Ir.Block) (lead trail : Params) : Prop where
  low : Low C M M' f
  rank : C.rank = r
  word : C.word = w
  head : M.head? f = some h
  head' : M'.head? f = some (headOf M.tab.types C h (addFirst lead trail bs'))
  ret : C.ret = h.ret
  out : C.out = if o.1 then some ⟨C.base * 4096, o.2⟩ else none
  start : ∀ b, M.block? f 0 = some b → ∃ b' b2, lowerBlock M.tab.types C b = some b' ∧ M'.block? f 0 = some b2 ∧ b2.insts = b'.insts ∧
    b2.term = b'.term ∧ b2.params = lead ++ b'.params ++ trail ∧ (b2.params.map Prod.fst).Nodup
  fitP : ∀ k b, M.block? f k = some b → ∀ p ∈ b.params, fits M.tab.types r p.2 = true
  fitR : ∀ t, h.ret = some t → fits M.tab.types r t = true

theorem cfg_parts {T : Ir.Types} {r : Array Nat} {h : Ir.Head} {w : Nat} {bs : List Ir.Block} {o : Bool × Bool} {C : Cfg}
    (hC : cfgOf T r h w bs o = some C) : C.rank = r ∧ C.word = w ∧ C.ret = h.ret ∧ 0 < C.base ∧ C.refs = false ∧
      C.params = bs.map (fun b => b.params.map Prod.snd) ∧ (C.out = if o.1 then some ⟨C.base * 4096, o.2⟩ else none) ∧
      (∀ b ∈ bs, ∀ p ∈ b.params, fits T r p.2 = true) ∧ ∀ t, h.ret = some t → fits T r t = true := by
  unfold cfgOf at hC
  split at hC
  · cases hC
  · dsimp only at hC
    split at hC
    · rename_i hf
      cases hC
      rw [Bool.and_eq_true] at hf
      exact ⟨rfl, rfl, rfl, Nat.succ_pos _, rfl, rfl, rfl, fun b hb p hp => List.all_eq_true.mp (List.all_eq_true.mp hf.1 b hb) p hp,
        fun t ht => List.all_eq_true.mp hf.2 t (by rw [ht]; exact List.mem_singleton_self t)⟩
    · cases hC

theorem made_low {M M' : Ir.Module} {r : Array Nat} {f : Ir.FnId} {w : Nat} {o : Bool × Bool} {ends : Cfg → Params × Params} {C : Cfg}
    (S : Sane M.tab.types r) (he : ∀ C : Cfg, C.out = none → ends C = ([], [])) (h : lowerFn M r f w o ends = some (C, M')) :
    ∃ hd bs', MadeLow C M M' f r w o hd bs' (ends C).1 (ends C).2 := by
  unfold lowerFn at h
  split at h
  · cases h
  · rename_i g hg
    split at h
    · cases h
    · rename_i bs hbs
      split at h
      · cases h
      · rename_i C' hC
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := cfg_parts hC
        split at h
        · rename_i hk
          split at h
          · cases h
          · rename_i bs' hbs'
            dsimp only at h
            split at h
            · rename_i hd
              cases h
              have hnew := fn_new hg { g with head := headOf M.tab.types C g.head (addFirst (ends C).1 (ends C).2 bs') }
                (addFirst (ends C).1 (ends C).2 bs').toArray
              have hold : ∀ i, M.block? f i = bs.toList[i]? := block_new hg hbs
              have hmem : ∀ k b, M.block? f k = some b → b ∈ bs.toList := fun k b h => List.mem_of_getElem? ((hold k).symm.trans h)
              refine ⟨g.head, bs', ⟨rfl, hk, c1 ▸ S, c4, fun k b hb hfx => ?_⟩, c1, c2, ?_, ?_, c3, c7, fun b hb => ?_,
                fun k b hb => c8 b (hmem k b hb), c9⟩
              · have hb1 := hb
                rw [hold] at hb1
                obtain ⟨b', h1, h2⟩ := Leaf.Agg.all_at hbs' k b hb1
                refine ⟨b', ?_⟩
                rw [block_new hnew rfl]
                cases bs' with
                | nil => cases h1
                | cons b0 rest =>
                  have hp : C.params[k]? = some (b.params.map Prod.snd) := by rw [c6, List.getElem?_map, hb1]; rfl
                  cases k with
                  | zero =>
                    cases h1
                    refine ⟨_, hp, h2, rfl, rfl, rfl, ?_⟩
                    have ho : C.out = none := by
                      have := hfx.resolve_right fun h => h rfl
                      unfold Cfg.fixed at this
                      rw [Bool.or_eq_false_iff] at this
                      exact Option.isNone_iff_eq_none.mp (by rw [← Option.not_isSome, this.1]; rfl)
                    dsimp only
                    rw [he _ ho]
                    simp
                  | succ k => exact ⟨b', hp, h2, h1, rfl, rfl, rfl⟩
              · unfold Ir.Module.head?
                rw [hg]; rfl
              · unfold Ir.Module.head?
                rw [hnew]; rfl
              · rw [hold] at hb
                obtain ⟨b', h1, h2⟩ := Leaf.Agg.all_at hbs' 0 b hb
                rw [block_new hnew rfl]
                cases bs' with
                | nil => cases h1
                | cons b0 rest =>
                  cases h1
                  exact ⟨_, _, h2, rfl, rfl, rfl, rfl, of_decide_eq_true hd⟩
            · cases h
        · cases h

theorem fits_cases {T : Ir.Types} {r : Array Nat} {t : Ir.Ty} (h : fits T r t = true) :
    (isScalarTy T t = true ∧ scalarByteWidth T t = some (T.lay t).size) ∨
      (isScalarTy T t = false ∧ solid r t = true ∧ 0 < (T.lay t).size ∧ (T.lay t).size ≤ 512) := by
  unfold fits at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with h | h
  · exact .inl h
  · exact .inr ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem fits_size {T : Ir.Types} {r : Array Nat} {t : Ir.Ty} (h : fits T r t = true) : (T.lay t).size < 2 ^ 64 := by
  rcases fits_cases h with ⟨_, h⟩ | ⟨_, _, _, h⟩
  · unfold scalarByteWidth at h
    split at h
    · rename_i s w _
      have : w.bits / 8 = (T.lay t).size := Option.some.inj h
      rw [← this]
      cases w <;> decide
    all_goals first
      | (cases h; done)
      | (have := Option.some.inj h; omega)
      | (split at h <;> first | (cases h; done) | (have := Option.some.inj h; omega))
  · omega

theorem len_is {T : Ir.Types} {t : Ir.Ty} : lenOf T t = if isScalarTy T t then 1 else wordsOf T t := by
  unfold lenOf wordsOf
  cases hf : flatOf T t with
  | some n =>
    rcases flat_cases (T := T) (t := t) (by rw [hf]; rfl) with ⟨h1, _, h2⟩ | ⟨h1, h2⟩
    · rw [hf] at h1
      cases h1
      rw [ite_eq_left h2]; rfl
    · rw [hf] at h1
      cases h1
      obtain ⟨s, u, hk, hw, hz⟩ := Leaf.Agg.shape_fat h2
      have hs : isScalarTy T t = false := by
        unfold isScalarTy
        rcases hk with h | h <;> simp [h, hw]
      rw [ite_eq_right (by rw [hs]; decide), hz]; rfl
  | none =>
    have hs : isScalarTy T t = false := by
      cases hs : isScalarTy T t with
      | false => rfl
      | true =>
        unfold flatOf at hf
        have : Leaf.Agg.shapeOf T 6 t = some (.one t) := by unfold Leaf.Agg.shapeOf; rw [ite_eq_left hs]
        rw [this] at hf
        cases hf
    rw [ite_eq_right (by rw [hs]; decide)]; rfl

theorem rep_has {T : Ir.Types} {t : Ir.Ty} {v : Ir.Val} {w : BitVec 64} (h : ValRep T t v w) : T.ok t v := by
  unfold ValRep at h
  unfold Ir.Types.ok Ir.Types.depth Ir.Types.has
  split at h
  · rename_i hk; rw [hk]; exact h.1
  · rename_i hk; rw [hk]
  · rename_i hk; rw [hk]; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h.1, h.2.1⟩
  · rename_i hk; rw [hk]; simp only [h.1, Bool.not_false]
  · rename_i hk; rw [hk]; simp only [h.1, Bool.not_false]
  · cases h

theorem num_rep {T : Ir.Types} {K : Tools} (hK : K.ok T = true) (w : BitVec 64) : ValRep T K.kit.len (.int (w.toNat : Int)) w := by
  unfold Tools.ok at hK
  simp only [Leaf.Agg.Kit.ok, Bool.and_eq_true] at hK
  exact (rep_len hK.1.1.1.1.2).mpr rfl

theorem ptr_rep {T : Ir.Types} {K : Tools} (hK : K.ok T = true) (a : BitVec 64) : ValRep T K.kit.ptr (.addr a) a := by
  unfold Tools.ok at hK
  simp only [Leaf.Agg.Kit.ok, Bool.and_eq_true] at hK
  exact (rep_ptr hK.1.1.1.2).mpr rfl

theorem held_one {Reg : Type} {T : Ir.Types} {K : Tools} (hK : K.ok T = true) {g : Reg → BitVec 64} {t : Ir.Ty} {v : Ir.Val} {rs : List Reg}
    (h : Held (regRead g) T t v ((rs.take (lenOf T t)).map .reg)) : ∃ us, One T t v us ∧ us.length = lenOf T t ∧ lenOf T t ≤ rs.length ∧
      ∀ (k : Nat) (t' : Ir.Ty) (x : Ir.Val) (r : Reg), (tyOne T K t)[k]? = some t' → us[k]? = some x → rs[k]? = some r → ValRep T t' x (g r) := by
  obtain ⟨ws, h1, h2⟩ := h
  rw [read_regs] at h1
  cases h1
  rw [len_is] at h2 ⊢
  unfold Words at h2
  unfold tyOne
  cases hs : isScalarTy T t with
  | true =>
    rw [hs, ite_eq_left rfl] at h2
    obtain ⟨w, h3, h4⟩ := h2
    refine ⟨[v], ⟨rep_has h4, fun _ => rfl, fun h => by rw [hs] at h; cases h⟩, rfl, ?_, fun k t' x r a b c => ?_⟩
    · have := congrArg List.length h3
      simp only [ite_true, List.length_map, List.length_take, List.length_cons, List.length_nil] at this
      rw [ite_eq_left rfl]
      omega
    · cases k with
      | succ k => cases b
      | zero =>
        cases a; cases b
        cases rs with
        | nil => cases c
        | cons r0 rs => cases c; cases h3; exact h4
  | false =>
    rw [hs, ite_eq_right (by decide)] at h2
    obtain ⟨h3, h4⟩ := h2
    have hl := h4.1
    rw [Ir.store_length, List.length_map, List.length_take] at hl
    change min _ _ = wordsOf T t at hl
    simp only [Bool.false_eq_true, ite_false] at hl h4 ⊢
    refine ⟨_, ⟨h3, fun h => (by rw [hs] at h; cases h), fun _ => ⟨_, rfl, h4⟩⟩, ?_, by omega, fun k t' x r a b c => ?_⟩
    · rw [List.length_map, List.length_map, List.length_take]; exact hl
    · have hk : k < wordsOf T t := by
        have := (List.getElem?_eq_some_iff.mp a).1
        rwa [List.length_replicate] at this
      rw [List.getElem?_replicate_of_lt hk] at a
      cases a
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_take_of_lt hk, c] at b
      cases b
      exact num_rep hK _

theorem ty_one {T : Ir.Types} {K : Tools} (t : Ir.Ty) : (tyOne T K t).length = lenOf T t := by
  rw [len_is]
  unfold tyOne
  split
  · rfl
  · rw [List.length_replicate]

theorem args_spill {Reg : Type} {T : Ir.Types} {K : Tools} (hK : K.ok T = true) {g : Reg → BitVec 64} : ∀ {ts : List Ir.Ty} {vs : List Ir.Val}
    {rs : List Reg}, ArgsHeld (regRead g) T ts vs (argLocs T rs ts) → ∃ us, Spill T ts vs us ∧ us.length = (ts.flatMap (tyOne T K)).length ∧
      us.length ≤ rs.length ∧ ∀ (k : Nat) (t : Ir.Ty) (x : Ir.Val) (r : Reg), (ts.flatMap (tyOne T K))[k]? = some t → us[k]? = some x →
        rs[k]? = some r → ValRep T t x (g r)
  | [], [], _, _ => ⟨[], .nil, rfl, Nat.zero_le _, fun k t x r h => by cases h⟩
  | [], _ :: _, _, h => by cases h.1
  | _ :: _, [], _, h => by cases h.1
  | t :: ts, v :: vs, rs, H => by
    have h0 : Held (regRead g) T t v ((rs.take (lenOf T t)).map .reg) := H.2.2 0 t v _ rfl rfl rfl
    have Hr : ArgsHeld (regRead g) T ts vs (argLocs T (rs.drop (lenOf T t)) ts) :=
      ⟨Nat.succ.inj H.1, Nat.succ.inj H.2.1, fun k t v p a b c => H.2.2 (k + 1) t v p a b c⟩
    obtain ⟨xs, a1, a2, a3, a4⟩ := held_one hK h0
    obtain ⟨us, b1, b2, b3, b4⟩ := args_spill hK Hr
    rw [List.length_drop] at b3
    refine ⟨xs ++ us, .cons a1 b1, ?_, ?_, fun k t' x r a b c => ?_⟩
    · rw [List.flatMap_cons, List.length_append, List.length_append, b2, a2, ty_one]
    · rw [List.length_append]; omega
    · rw [List.flatMap_cons] at a
      have hl := ty_one (T := T) (K := K) t
      by_cases hk : k < lenOf T t
      · rw [List.getElem?_append_left (by omega)] at a b
        exact a4 k t' x r a b c
      · rw [List.getElem?_append_right (by omega)] at a b
        rw [hl] at a
        rw [a2] at b
        refine b4 _ t' x r a b ?_
        rw [List.getElem?_drop, show lenOf T t + (k - lenOf T t) = k by omega]
        exact c

theorem param_types {T : Ir.Types} {C : Cfg} : ∀ (ps : Params), (ps.flatMap (paramOf T C)).map Prod.snd = (ps.map Prod.snd).flatMap (tyOne T C.tools)
  | [] => rfl
  | p :: ps => by
    rw [List.flatMap_cons, List.map_append, param_types ps, List.map_cons, List.flatMap_cons]
    congr 1
    unfold paramOf
    rw [List.map_snd_zip]
    rw [ty_len]
    exact Nat.le_refl _

theorem ret_held {Reg : Type} {T : Ir.Types} {g : Reg → BitVec 64} {t : Ir.Ty} {v : Ir.Val} {rs : List Reg} (hl : lenOf T t ≤ rs.length)
    (hv : ∃ us, One T t v us) (each : ∀ (w : Nat) (x : Reg), (rs.take (max 1 (lenOf T t)))[w]? = some x → ∃ us z K t', One T t v us ∧
      us[w]? = some z ∧ Tools.ok T K = true ∧ (tyOne T K t)[w]? = some t' ∧ ValRep T t' z (g x)) :
    Held (regRead g) T t v ((rs.take (lenOf T t)).map .reg) := by
  refine ⟨_, read_regs _ _, ?_⟩
  unfold Words
  rw [len_is] at each hl ⊢
  unfold tyOne at each
  cases hsc : isScalarTy T t with
  | true =>
    rw [hsc] at each hl
    simp only [ite_true] at each hl ⊢
    cases rs with
    | nil => cases hl
    | cons r0 rs =>
      obtain ⟨us, z, K, t', w1, w2, _, w4, w5⟩ := each 0 r0 rfl
      rw [w1.2.1 hsc] at w2
      cases w2; cases w4
      exact ⟨_, rfl, w5⟩
  | false =>
    rw [hsc] at each hl
    simp only [Bool.false_eq_true, ite_false] at each hl ⊢
    obtain ⟨us0, h0⟩ := hv
    refine ⟨h0.1, ?_, fun j b w hj hw => ?_⟩
    · rw [Ir.store_length, List.length_map, List.length_take]
      change _ = wordsOf T t
      omega
    · rw [List.getElem?_map] at hw
      cases hrg : (rs.take (wordsOf T t))[j / 8]? with
      | none => rw [hrg] at hw; cases hw
      | some x =>
        rw [hrg] at hw
        cases hw
        have hlt : j / 8 < wordsOf T t := by
          have := (List.getElem?_eq_some_iff.mp hrg).1
          rw [List.length_take] at this
          omega
        obtain ⟨us, z, K, t', w1, w2, w3, w4, w5⟩ := each (j / 8) x (by
          rw [show max 1 (wordsOf T t) = wordsOf T t by omega]; exact hrg)
        rw [List.getElem?_replicate_of_lt hlt] at w4
        cases w4
        obtain ⟨ws, w6, w7⟩ := w1.2.2 hsc
        rw [w6, List.getElem?_map] at w2
        cases hws : ws[j / 8]? with
        | none => rw [hws] at w2; cases w2
        | some u =>
          rw [hws] at w2
          cases w2
          have hreg : g x = u := by
            unfold Tools.ok at w3
            simp only [Leaf.Agg.Kit.ok, Bool.and_eq_true] at w3
            exact (rep_len w3.1.1.1.1.2).mp w5
          rw [hreg]
          exact w7.2 j b u hj hws

theorem len_two {T : Ir.Types} {t : Ir.Ty} {n : Nat} (hn : ((flatOf T t).isNone && decide (n ≤ (T.lay t).size)) = false) (h17 : n ≤ 17 := by decide) :
    lenOf T t ≤ 2 := by
  unfold lenOf
  rw [Bool.and_eq_false_iff] at hn
  cases hf : flatOf T t with
  | none =>
    rw [hf] at hn
    have hn := of_decide_eq_false (hn.resolve_left nofun)
    change ((T.lay t).size + 7) / 8 ≤ 2
    omega
  | some n =>
    rcases flat_cases (T := T) (t := t) (by rw [hf]; rfl) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [hf] at h1 <;> cases h1
    · exact Nat.le_succ 1
    · exact Nat.le_refl 2

section Whole

variable {W : Ir.World} {M M' : Ir.Module} {f : Ir.FnId} {C : Cfg} {r : Array Nat} {w : Nat} {o : Bool × Bool} {h : Ir.Head}
  {bs' : List Ir.Block} {lead trail : Params} {b b2 : Ir.Block} {args us : List Ir.Val} {m : Ir.Mem} {A : BitVec 64}

theorem MadeLow.first (H : MadeLow C M M' f r w o h bs' lead trail) (hb : M.block? f 0 = some b) (hb2 : M'.block? f 0 = some b2) :
    b2.params = lead ++ b.params.flatMap (paramOf M.tab.types C) ++ trail ∧ (b2.params.map Prod.fst).Nodup ∧
      ∃ b', lowerBlock M.tab.types C b = some b' ∧ b2.insts = b'.insts ∧ b2.term = b'.term := by
  obtain ⟨b', b3, h1, h2, h3, h4, h5, h6⟩ := H.start b hb
  cases h2.symm.trans hb2
  exact ⟨by rw [h5, (block_parts h1).2.2.2.1], h6, b', h1, h3, h4⟩

theorem low_init (H : MadeLow C M M' f r w o h bs' lead trail) (hb : M.block? f 0 = some b) (hb2 : M'.block? f 0 = some b2)
    (hsp : Spill M.tab.types (b.params.map Prod.snd) args us) (hul : us.length = ((b.params.map Prod.snd).flatMap (tyOne M.tab.types C.tools)).length)
    (hf : Fits m) {lv tv : List Ir.Val} (h1 : lv.length = lead.length) (h2 : tv.length = trail.length)
    (hP : ∀ t, C.ret = some t → C.out.isSome = true → Room A (M.tab.types.lay t).size m)
    (hv : ∀ O, C.out = some O → ∃ (i : Nat) (t : Ir.Ty), b2.params[i]? = some (O.ptr, t) ∧ (lv ++ us ++ tv)[i]? = some (Ir.Val.addr A)) :
    ∃ n, Sim C A M M' f n (initLeafIrState M f args m) (initLeafIrState M' f (lv ++ us ++ tv) m) := by
  obtain ⟨p1, p2, b', p3, p4, p5⟩ := H.first hb hb2
  have hul' : us.length = (b.params.flatMap (paramOf M.tab.types C)).length := by
    rw [hul, ← param_types, List.length_map]
  have hlen : (lv ++ us ++ tv).length = b2.params.length := by
    rw [p1]; simp only [List.length_append]; omega
  have hall := Leaf.Agg.bind_vals (ps := b2.params) (vs := lv ++ us ++ tv) ∅ p2 hlen
  refine sim_init hb hb2 p3 p4 p5 hsp ?_ ⟨fun _ _ h => h, fun _ h => h, rfl⟩ rfl hf (fun O t ho ht => ⟨?_, ?_⟩) fun O ho => ?_
  · generalize Ir.bind b2.params (lv ++ us ++ tv) ∅ = env at hall ⊢
    rw [p1, List.map_append, List.map_append] at hall
    have h3 := (List.append_inj (List.append_inj hall (by simp only [List.length_append, List.length_map]; omega)).1
      (by rw [List.length_map]; omega)).2
    rw [← h3, ← param_fst, List.map_map]; rfl
  · exact hP t ht (by rw [ho]; rfl)
  · exact fits_size (H.fitR t (H.ret ▸ ht))
  · obtain ⟨i, t, h3, h4⟩ := hv O ho
    have := congrArg (fun l => l[i]?) hall
    simp only [List.getElem?_map, h3, h4, Option.map_some, Option.some.injEq] at this
    exact this

end Whole

end Leaf.Lower

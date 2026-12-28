import Leaf.LowerMade
import Leaf.LowerInst
import Leaf.AggLeaf

set_option autoImplicit false

namespace Leaf.Lower

open A64Leaf (isScalarTy IrRunsInitN initLeafIrState ValRep)
open Leaf (Image Held ImageAt)
open Leaf.Agg (ev ev_opnd Does written one Fits does_runs init_one block_new fn_new allOf regRead lenOf)
open Ir.Wf (Sane solid)

abbrev Params' := List (Ir.Vid × Ir.Ty)

structure Lies (T : Ir.Types) (m : Ir.Mem) (t : Ir.Ty) (v : Ir.Val) (P : BitVec 64) : Prop where
  ok : T.ok t v
  many : isScalarTy T t = false
  reach : m.reach P (T.lay t).size false = none
  full : ∀ j, j < (T.lay t).size → (m.byte (P + BitVec.ofNat 64 j)).isSome = true
  image : ∀ (j : Nat) (b : UInt8), (T.store t v)[j]? = some (some b) → m.byte (P + BitVec.ofNat 64 j) = some b

inductive RefSpill (T : Ir.Types) (m : Ir.Mem) : List Ir.Ty → List Ir.Val → List Ir.Val → Prop where
  | nil : RefSpill T m [] [] []
  | plain {t : Ir.Ty} {ts : List Ir.Ty} {v : Ir.Val} {vs us rest : List Ir.Val} : byRef T t = false → One T t v us → RefSpill T m ts vs rest →
      RefSpill T m (t :: ts) (v :: vs) (us ++ rest)
  | ref {t : Ir.Ty} {ts : List Ir.Ty} {v : Ir.Val} {vs rest : List Ir.Val} {P : BitVec 64} : byRef T t = true → Lies T m t v P →
      RefSpill T m ts vs rest → RefSpill T m (t :: ts) (v :: vs) (.addr P :: rest)

def refVids (T : Ir.Types) (C : Cfg) (p : Ir.Vid × Ir.Ty) : List Ir.Vid := if byRef T p.2 then [p.1] else vidsOf T C p

def refTys (T : Ir.Types) (K : Tools) (t : Ir.Ty) : List Ir.Ty := if byRef T t then [K.kit.ptr] else tyOne T K t

theorem ref_len {T : Ir.Types} {C : Cfg} (p : Ir.Vid × Ir.Ty) : (refVids T C p).length = (refTys T C.tools p.2).length := by
  unfold refVids refTys
  split
  · rfl
  · exact ty_len p

theorem ref_zip {T : Ir.Types} {C : Cfg} (p : Ir.Vid × Ir.Ty) : refParam T C p = (refVids T C p).zip (refTys T C.tools p.2) := by
  unfold refParam refVids refTys
  split
  · rfl
  · rfl

theorem ref_fst {T : Ir.Types} {C : Cfg} : ∀ (ps : List (Ir.Vid × Ir.Ty)), (ps.flatMap (refParam T C)).map Prod.fst = ps.flatMap (refVids T C)
  | [] => rfl
  | p :: ps => by
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ref_fst ps, ref_zip, List.map_fst_zip (by rw [ref_len]; exact Nat.le_refl _)]

theorem ref_snd {T : Ir.Types} {C : Cfg} : ∀ (ps : List (Ir.Vid × Ir.Ty)),
    (ps.flatMap (refParam T C)).map Prod.snd = (ps.map Prod.snd).flatMap (refTys T C.tools)
  | [] => rfl
  | p :: ps => by
    rw [List.flatMap_cons, List.map_cons, List.flatMap_cons, List.map_append, ref_snd ps, ref_zip,
      List.map_snd_zip (by rw [ref_len]; exact Nat.le_refl _)]

def Fetched (T : Ir.Types) (C : Cfg) (m : Ir.Mem) (e e' : Ir.Env) (p : Ir.Vid × Ir.Ty) : Prop :=
  (byRef T p.2 = true → ∃ P, e'.val p.1 = .addr P ∧ Lies T m p.2 (e.val p.1) P) ∧
    (byRef T p.2 = false → Has T e' (p.2, (vidsOf T C p).map .val) (e.val p.1))

theorem spill_each {T : Ir.Types} {C : Cfg} {m : Ir.Mem} {e e' : Ir.Env} : ∀ {ps : List (Ir.Vid × Ir.Ty)} {xs us : List Ir.Val},
    RefSpill T m (ps.map Prod.snd) xs us → (ps.flatMap (refVids T C)).map e'.val = us → ps.map (fun p => e.val p.1) = xs →
    ∀ p ∈ ps, Fetched T C m e e' p
  | [], _, _, _, _, _ => nofun
  | p :: ps, _, _, h, hu, hx => by
    generalize hts : (p :: ps).map Prod.snd = ts at h
    cases h with
    | nil => cases hts
    | plain hb h1 h2 =>
      cases hts
      rw [List.flatMap_cons, List.map_append] at hu
      have hvs : refVids T C p = vidsOf T C p := by unfold refVids; rw [ite_eq_right (by rw [hb]; decide)]
      rw [hvs] at hu
      obtain ⟨h3, h4⟩ := List.append_inj hu (by rw [List.length_map]; exact vids_len h1)
      rw [List.map_cons] at hx
      obtain ⟨h5, h6⟩ := List.cons.inj hx
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · refine ⟨(fun h => by rw [hb] at h; cases h), fun _ => ?_⟩
        have := spill_vals (T := T) (C := C) (e := e') (ps := [q]) (.cons h1 .nil) (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]; exact h3)
        cases this with
        | cons h7 _ => rw [h5]; exact h7
      · exact spill_each h2 h4 h6 q hq
    | ref hb h1 h2 =>
      cases hts
      have hvs : refVids T C p = [p.1] := by unfold refVids; rw [ite_eq_left hb]
      rw [List.flatMap_cons, hvs, List.singleton_append, List.map_cons] at hu
      obtain ⟨h3, h4⟩ := List.cons.inj hu
      rw [List.map_cons] at hx
      obtain ⟨h5, h6⟩ := List.cons.inj hx
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨fun _ => ⟨_, h3, by rw [h5]; exact h1⟩, fun h => by rw [hb] at h; cases h⟩
      · exact spill_each h2 h4 h6 q hq

theorem dict_rel {T : Ir.Types} {C : Cfg} {ps : List (Ir.Vid × Ir.Ty)} {e e' : Ir.Env}
    (h : ∀ p ∈ ps, Has T e' (p.2, (vidsOf T C p).map .val) (e.val p.1)) : Rel T (dictOf T C ps) e e' := by
  intro v a ha
  unfold look dictOf at ha
  rw [List.find?_map] at ha
  cases hf : ps.find? ((fun p => p.1 == v) ∘ fun p => (p.1, p.2, (vidsOf T C p).map Ir.Opnd.val)) with
  | none => rw [hf] at ha; cases ha
  | some p =>
    rw [hf] at ha
    cases ha
    have hv := List.find?_some hf
    simp only [Function.comp, beq_iff_eq] at hv
    rw [← hv]
    exact h p (List.mem_of_find?_eq_some hf)

theorem lies_words {F : Ir.Fixed} {B : Ir.Tables} {K : Tools} (hK : K.Ok B.types) {nm : Nat → Ir.Vid} (hi : ∀ i j, nm i = nm j → i = j)
    {N : Nat} {e' : Ir.Env} {a : Ir.Opnd} {t : Ir.Ty} {v : Ir.Val} {P : BitVec 64} {m : Ir.Mem} (hf : Fits m) (ha : ev B.types e' a = some (.addr P))
    (hfa : Far nm N a) (H : Lies B.types m t v P) {js : List Ir.Inst} {os : List Ir.Opnd} {n : Nat}
    (h : loadAll K nm a (B.types.lay t).size 0 (wordsOf B.types t) 0 = some (js, os, n)) (hn : n ≤ N) :
    ∃ e1, Does F B js e' m e1 m ∧ Has B.types e1 (t, os) v := by
  obtain ⟨e1, ws, d, _, h1, h2, h3⟩ := loads_ok (F := F) hK hi (m := m) hf ha hfa H.reach H.full h hn ha
  refine ⟨e1, d, has_words H.many H.ok h1 (Leaf.Agg.image_iff.mpr ⟨by rw [h2, Ir.store_length]; rfl, fun j b hj w hw => ?_⟩)⟩
  have hl := (List.getElem?_eq_some_iff.mp hj).1
  rw [Ir.store_length] at hl
  have h4 := h3 (j / 8) w hw (j % 8) (by omega) (by omega)
  rw [show 0 + 8 * (j / 8) + j % 8 = j by omega] at h4
  have h5 := (H.image j b hj).symm.trans h4
  rw [Option.some.inj h5]
  exact (bv_back (byteAt w (j % 8))).symm

theorem fetch_ok {F : Ir.Fixed} {B : Ir.Tables} {C : Cfg} (hK : C.tools.Ok B.types) (hbase : 0 < C.base) {m : Ir.Mem} (hf : Fits m) {e : Ir.Env} :
    ∀ {ps : List (Ir.Vid × Ir.Ty)} {D D' : Dict} {e' : Ir.Env} {pre : List Ir.Inst}, fetch B.types C ps D = some (pre, D') → Rel B.types D e e' →
      (∀ p ∈ ps, ∃ P, e'.val p.1 = .addr P ∧ Lies B.types m p.2 (e.val p.1) P) →
      ∃ e1, Does F B pre e' m e1 m ∧ Rel B.types D' e e1 ∧ C.free (written pre) = true
  | [], _, _, e', _, h, R, _ => by
    cases h
    exact ⟨e', .nil, R, by unfold Cfg.free; split <;> rfl⟩
  | p :: ps, D, D', e', pre, h, R, H => by
    unfold fetch at h
    split at h
    · cases h
    · rename_i js os n hl
      split at h
      · rename_i hc
        obtain ⟨c1, c2, c3, c4⟩ := hc
        obtain ⟨⟨js2, D2⟩, h2, h3⟩ := Option.map_eq_some_iff.mp h
        cases h3
        obtain ⟨P, h4, h5⟩ := H p List.mem_cons_self
        obtain ⟨e1, d1, h6⟩ := lies_words (F := F) hK (name_inj hbase p.1) hf (a := .val p.1) (congrArg some h4)
          (avoid_far (fun k hk => names_mem hk) c3 _ (List.mem_singleton_self _)) h5 hl (Nat.le_refl n)
        have R1 : Rel B.types ((p.1, (p.2, os)) :: D) e e1 := by
          intro w a hw
          unfold look at hw
          rw [List.find?_cons] at hw
          dsimp only at hw
          by_cases hwr : p.1 = w
          · subst hwr
            rw [beq_self_eq_true] at hw
            cases hw
            exact h6
          · rw [beq_false_of_ne hwr] at hw
            exact rel_kept R c1 d1 w a hw
        obtain ⟨e2, d2, R2, c5⟩ := fetch_ok hK hbase hf h2 R1 fun q hq => by
          obtain ⟨P, g1, g2⟩ := H q (List.mem_cons_of_mem _ hq)
          refine ⟨P, (d1.kept q.1 ?_).trans g1, g2⟩
          have := List.all_eq_true.mp c2 q hq
          simpa using this
        refine ⟨e2, Does.append d1 d2, R2, ?_⟩
        unfold written at c4 c5 ⊢
        rw [List.filterMap_append]
        unfold Cfg.free at c4 c5 ⊢
        split
        · rfl
        · rename_i O hO
          rw [hO] at c4 c5
          simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, not_or] at c4 c5 ⊢
          exact ⟨c4, c5⟩
      · cases h

theorem enter_parts {T : Ir.Types} {C : Cfg} {b b' : Ir.Block} (h : enterRef T C b = some b') :
    (b.params.map Prod.fst).Nodup ∧ b'.params = b.params.flatMap (refParam T C) ∧
      ∃ pre D is E ex, fetch T C (b.params.filter fun p => byRef T p.2) (dictOf T C (b.params.filter fun p => !byRef T p.2)) = some (pre, D) ∧
        lowerInsts T C D b.insts.toList = some (is, E) ∧ lowerEnd T C E b.term = some (ex, b'.term) ∧ b'.insts.toList = pre ++ (is ++ ex) := by
  unfold enterRef at h
  dsimp only at h
  split at h
  · rename_i hc
    split at h
    · cases h
    · rename_i pre D h1
      split at h
      · cases h
      · rename_i is E h2
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨t, h3, rfl⟩ := h
        exact ⟨hc.2.1, rfl, pre, D, is, E, t.1, h1, h2, h3, List.append_assoc _ _ _⟩
  · cases h

structure MadeRef (C : Cfg) (M M' : Ir.Module) (f : Ir.FnId) (r : Array Nat) (w : Nat) (o : Bool × Bool) (h h1 : Ir.Head)
    (lead trail : List (Ir.Vid × Ir.Ty)) : Prop where
  low : Low C M M' f
  word : C.word = w
  head : M.head? f = some h
  head' : M'.head? f = some h1
  ret' : h1.ret = (headOf M.tab.types C h []).ret
  ret : C.ret = h.ret
  out : C.out = if o.1 then some ⟨C.base * 4096, o.2⟩ else none
  start : ∀ b, M.block? f 0 = some b → ∃ b' b2, enterRef M.tab.types C b = some b' ∧ M'.block? f 0 = some b2 ∧ b2.insts = b'.insts ∧
    b2.term = b'.term ∧ b2.params = lead ++ b'.params ++ trail ∧ (b2.params.map Prod.fst).Nodup
  fitP : ∀ b, M.block? f 0 = some b → ∀ p ∈ b.params, fits M.tab.types r p.2 = true
  fitR : ∀ t, h.ret = some t → fits M.tab.types r t = true

theorem made_ref {M M' : Ir.Module} {r : Array Nat} {f : Ir.FnId} {w : Nat} {o : Bool × Bool}
    {ends : Cfg → List (Ir.Vid × Ir.Ty) × List (Ir.Vid × Ir.Ty)} {C : Cfg} (S : Sane M.tab.types r) (h : lowerRef M r f w o ends = some (C, M')) :
    ∃ hd h1, MadeRef C M M' f r w o hd h1 (ends C).1 (ends C).2 := by
  unfold lowerRef at h
  split at h
  · cases h
  · rename_i g hg
    split at h
    · cases h
    · rename_i bs hbs
      split at h
      · rename_i C0 b0 rest hC hl
        obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := cfg_parts hC
        dsimp only at h
        split at h
        · rename_i hk
          split at h
          · rename_i b0' rest' hb0 hrest
            split at h
            · rename_i hd
              cases h
              generalize hbs2 : addFirst (ends { C0 with refs := true }).1 (ends { C0 with refs := true }).2 (b0' :: rest') = bs2 at hd ⊢
              have hnew := fn_new hg { g with head := headOf M.tab.types { C0 with refs := true } g.head bs2 } bs2.toArray
              have hold : ∀ i, M.block? f i = (b0 :: rest)[i]? := fun i => by rw [← hl]; exact block_new hg hbs i
              refine ⟨g.head, headOf M.tab.types { C0 with refs := true } g.head bs2, ⟨rfl, hk, c1 ▸ S, c4, fun k b hb hfx => ?_⟩, c2, ?_, ?_, rfl, c3, c7, fun b hb => ?_, fun b hb => ?_, c9⟩
              · have hk0 : k ≠ 0 := hfx.resolve_left fun h => by
                  unfold Cfg.fixed at h
                  rw [Bool.or_eq_false_iff] at h
                  cases h.2
                rw [hold] at hb
                cases k with
                | zero => exact absurd rfl hk0
                | succ k =>
                  have hb : rest[k]? = some b := hb
                  obtain ⟨b', h1, h2⟩ := Leaf.Agg.all_at hrest k b hb
                  refine ⟨b', b', ?_, h2, ?_, rfl, rfl, rfl⟩
                  · show C0.params[k + 1]? = _
                    rw [c6, hl, List.map_cons, List.getElem?_cons_succ, List.getElem?_map, hb]; rfl
                  · rw [block_new hnew rfl, ← hbs2]; exact h1
              · unfold Ir.Module.head?
                rw [hg]; rfl
              · unfold Ir.Module.head?
                rw [hnew]; rfl
              · rw [hold] at hb
                cases hb
                subst hbs2
                exact ⟨b0', { b0' with params := (ends { C0 with refs := true }).1 ++ b0'.params ++ (ends { C0 with refs := true }).2 }, hb0, by rw [block_new hnew rfl]; rfl, rfl, rfl, rfl, of_decide_eq_true hd⟩
              · rw [hold] at hb
                cases hb
                exact c8 b0 (by rw [hl]; exact List.mem_cons_self)
            · cases h
          · cases h
        · cases h
      · cases h

section Start

variable {W : Ir.World} {C : Cfg} {M M' : Ir.Module} {f : Ir.FnId} {r : Array Nat} {w : Nat} {o : Bool × Bool} {h h1 : Ir.Head}
  {lead trail : List (Ir.Vid × Ir.Ty)} {b b2 : Ir.Block} {args us : List Ir.Val} {m : Ir.Mem} {A : BitVec 64}

theorem MadeRef.first (H : MadeRef C M M' f r w o h h1 lead trail) (hb : M.block? f 0 = some b) (hb2 : M'.block? f 0 = some b2) :
    b2.params = lead ++ b.params.flatMap (refParam M.tab.types C) ++ trail := by
  obtain ⟨b', b3, h1, h2, _, _, h5, _⟩ := H.start b hb
  cases h2.symm.trans hb2
  rw [h5, (enter_parts h1).2.1]

theorem ref_init (H : MadeRef C M M' f r w o h h1 lead trail) (hb : M.block? f 0 = some b) (hb2 : M'.block? f 0 = some b2)
    (hsp : RefSpill M.tab.types m (b.params.map Prod.snd) args us) (hal : args.length = b.params.length)
    (hul : us.length = ((b.params.map Prod.snd).flatMap (refTys M.tab.types C.tools)).length)
    (hf : Fits m) {lv tv : List Ir.Val} (h1 : lv.length = lead.length) (h2 : tv.length = trail.length)
    (hP : ∀ t, C.ret = some t → C.out.isSome = true → Leaf.Agg.Room A (M.tab.types.lay t).size m)
    (hv : ∀ O, C.out = some O → ∃ (i : Nat) (t : Ir.Ty), b2.params[i]? = some (O.ptr, t) ∧ (lv ++ us ++ tv)[i]? = some (Ir.Val.addr A)) :
    ∃ k n s', IrRunsInitN W M' k (initLeafIrState M' f (lv ++ us ++ tv) m) s' ∧ Sim C A M M' f n (initLeafIrState M f args m) s' := by
  obtain ⟨b', b3, q1, q2, q3, q4, q5, q6⟩ := H.start b hb
  cases q2.symm.trans hb2
  obtain ⟨p1, p2, pre, D, is, E, ex, p3, p4, p5, p6⟩ := enter_parts q1
  have p0 := H.first hb hb2
  have hul' : us.length = (b.params.flatMap (refParam M.tab.types C)).length := by
    rw [hul, ← ref_snd, List.length_map]
  have hlen : (lv ++ us ++ tv).length = b2.params.length := by
    rw [p0]; simp only [List.length_append]; omega
  have hall := Leaf.Agg.bind_vals (ps := b2.params) (vs := lv ++ us ++ tv) ∅ q6 hlen
  have hold := Leaf.Agg.bind_vals (ps := b.params) (vs := args) ∅ p1 hal
  rw [init_one hb, init_one hb2]
  have hkeep : Keep C A (Ir.bind b2.params (lv ++ us ++ tv) ∅) := fun O ho => by
    obtain ⟨i, t, h3, h4⟩ := hv O ho
    have := congrArg (fun l => l[i]?) hall
    simp only [List.getElem?_map, h3, h4, Option.map_some, Option.some.injEq] at this
    exact this
  have hplace : Place M.tab.types C A m := fun O t ho ht => ⟨hP t ht (by rw [ho]; rfl), fits_size (H.fitR t (H.ret ▸ ht))⟩
  generalize Ir.bind b2.params (lv ++ us ++ tv) ∅ = env at hall hkeep ⊢
  generalize Ir.bind b.params args ∅ = env0 at hold ⊢
  rw [p0, List.map_append, List.map_append] at hall
  have h3 := (List.append_inj (List.append_inj hall (by simp only [List.length_append, List.length_map]; omega)).1
    (by rw [List.length_map]; omega)).2
  have h4 : (b.params.flatMap (refVids M.tab.types C)).map env.val = us := by rw [← h3, ← ref_fst, List.map_map]; rfl
  have each := spill_each hsp h4 hold
  have R0 : Rel M.tab.types (dictOf M.tab.types C (b.params.filter fun p => !byRef M.tab.types p.2)) env0 env := dict_rel fun p hp => by
    obtain ⟨g1, g2⟩ := List.mem_filter.mp hp
    exact (each p g1).2 (by simpa using g2)
  obtain ⟨e1, d, R1, c1⟩ := fetch_ok (F := W.toFixed) (B := M.tab) (tools_ok H.low.tools) H.low.base hf p3 R0 fun p hp => by
    obtain ⟨g1, g2⟩ := List.mem_filter.mp hp
    exact (each p g1).1 g2
  rw [← H.low.tab] at d
  obtain ⟨r1, r2⟩ := does_runs hb2 (pos := 0) (rest := is ++ ex) d (by rw [q3]; exact p6)
  exact ⟨_, _, _, r1, .mk hb hb2 rfl p4 r2 (by rw [q4]; exact p5) R1 ⟨fun _ _ h => h, fun _ h => h, rfl⟩ rfl hf (hkeep.does d c1) hplace⟩

end Start

inductive RefArgs {Reg : Type} (T : Ir.Types) (g : Reg → BitVec 64) (mem : BitVec 64 → Option (BitVec 8)) :
    List Ir.Ty → List Ir.Val → List Reg → List (BitVec 64 × Nat) → Prop where
  | nil {rs : List Reg} : RefArgs T g mem [] [] rs []
  | plain {t : Ir.Ty} {ts : List Ir.Ty} {v : Ir.Val} {vs : List Ir.Val} {rs : List Reg} {as : List (BitVec 64 × Nat)} : byRef T t = false →
      Held (regRead g) T t v ((rs.take (lenOf T t)).map .reg) → RefArgs T g mem ts vs (rs.drop (lenOf T t)) as →
      RefArgs T g mem (t :: ts) (v :: vs) rs as
  | ref {t : Ir.Ty} {ts : List Ir.Ty} {v : Ir.Val} {vs : List Ir.Val} {r : Reg} {rs : List Reg} {as : List (BitVec 64 × Nat)} :
      byRef T t = true → T.ok t v → ImageAt mem (T.store t v) (g r) → RefArgs T g mem ts vs rs as →
      RefArgs T g mem (t :: ts) (v :: vs) (r :: rs) ((g r, (T.lay t).size) :: as)

structure Shown (m : Ir.Mem) (mem : BitVec 64 → Option (BitVec 8)) (a : BitVec 64 × Nat) : Prop where
  reach : m.reach a.1 a.2 false = none
  same : ∀ j, j < a.2 → ∃ b : UInt8, m.byte (a.1 + BitVec.ofNat 64 j) = some b ∧ mem (a.1 + BitVec.ofNat 64 j) = some (BitVec.ofNat 8 b.toNat)

theorem by_ref {T : Ir.Types} {t : Ir.Ty} (h : byRef T t = true) : isScalarTy T t = false := by
  unfold byRef at h
  cases hs : isScalarTy T t with
  | false => rfl
  | true => rw [Leaf.Agg.flat_scalar hs] at h; cases h

theorem ref_spill {Reg : Type} {T : Ir.Types} {K : Tools} (hK : K.ok T = true) {g : Reg → BitVec 64} {mem : BitVec 64 → Option (BitVec 8)}
    {m : Ir.Mem} {ts : List Ir.Ty} {vs : List Ir.Val} {rs : List Reg} {as : List (BitVec 64 × Nat)} (H : RefArgs T g mem ts vs rs as)
    (hm : ∀ a ∈ as, Shown m mem a) : vs.length = ts.length ∧ ∃ us, RefSpill T m ts vs us ∧ us.length = (ts.flatMap (refTys T K)).length ∧
      us.length ≤ rs.length ∧ ∀ (k : Nat) (t : Ir.Ty) (x : Ir.Val) (r : Reg), (ts.flatMap (refTys T K))[k]? = some t → us[k]? = some x →
        rs[k]? = some r → ValRep T t x (g r) := by
  induction H with
  | nil => exact ⟨rfl, [], .nil, rfl, Nat.zero_le _, fun k t x r h => by cases h⟩
  | @plain t ts v vs rs as hb h0 _ ih =>
    obtain ⟨b0, us, b1, b2, b3, b4⟩ := ih hm
    obtain ⟨xs, a1, a2, a3, a4⟩ := held_one hK h0
    rw [List.length_drop] at b3
    have ht : refTys T K t = tyOne T K t := by unfold refTys; rw [ite_eq_right (by rw [hb]; decide)]
    refine ⟨by rw [List.length_cons, List.length_cons, b0], xs ++ us, .plain hb a1 b1, ?_, ?_, fun k t' x r a b c => ?_⟩
    · rw [List.flatMap_cons, List.length_append, List.length_append, b2, a2, ht, ty_one]
    · rw [List.length_append]; omega
    · rw [List.flatMap_cons, ht] at a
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
  | @ref t ts v vs r rs as hb hok h0 _ ih =>
    obtain ⟨b0, us, b1, b2, b3, b4⟩ := ih fun a ha => hm a (List.mem_cons_of_mem _ ha)
    have ht : refTys T K t = [K.kit.ptr] := by unfold refTys; rw [ite_eq_left hb]
    obtain ⟨s1, s2⟩ := hm _ List.mem_cons_self
    refine ⟨by rw [List.length_cons, List.length_cons, b0], _, .ref hb ⟨hok, by_ref hb, s1, fun j hj => ?_, fun j b hj => ?_⟩ b1, ?_, ?_, fun k t' x r' a b c => ?_⟩
    · obtain ⟨b, h1, _⟩ := s2 j hj
      rw [h1]; rfl
    · obtain ⟨c, h1, h2⟩ := s2 j (by have := (List.getElem?_eq_some_iff.mp hj).1; rwa [Ir.store_length] at this)
      have := Option.some.inj ((h0 j b hj).symm.trans h2)
      rw [h1, ← u8_back b, ← u8_back c, this]
    · rw [List.flatMap_cons, ht, List.singleton_append, List.length_cons, List.length_cons, b2]
    · rw [List.length_cons, List.length_cons]; omega
    · rw [List.flatMap_cons, ht, List.singleton_append] at a
      cases k with
      | zero => cases a; cases b; cases c; exact ptr_rep hK _
      | succ k => exact b4 k t' x r' a b c

end Leaf.Lower

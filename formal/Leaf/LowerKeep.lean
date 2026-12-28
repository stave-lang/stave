import Leaf.LowerRun
import Leaf.AggWays

set_option autoImplicit false

namespace Leaf.Lower

open A64Leaf (isScalarTy scalarByteWidth IrEndsInit IrRunsInit IrStepInit IrForeverInit AllLoadedBytesInit initLeafIrState)
open Leaf.Agg (calm Steady allTame loadsWell load_same one step_at step_end loaded_at has_iff init_one raw_at reach_in term_grow)

def mildLoad (T : Ir.Types) (t : Ir.Ty) : Bool := loadsWell T t || exactTy T T.depth t

def mild (T : Ir.Types) (i : Ir.Inst) : Bool :=
  calm i.op && match i.op with
    | .load | .threadBlock => mildLoad T (i.ty.getD 0)
    | _ => true

def mildFn (M : Ir.Module) (f : Ir.FnId) : Bool :=
  ((M.body? f).getD #[]).toList.all fun b => b.insts.toList.all (mild M.tab.types)

theorem fields_same {T : Ir.Types} {z : Nat} {dec dec' : Ir.Ty → Nat → Ir.Val} : ∀ {us : List Ir.Ty} {qs : List Nat} {cur : Nat},
    laidOk T z cur us qs = true → (∀ u ∈ us, ∀ q, q + (T.lay u).size ≤ z → dec u q = dec' u q) →
    (us.zip qs).map (fun p => dec p.1 p.2) = (us.zip qs).map (fun p => dec' p.1 p.2)
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | u :: us, q :: qs, cur, h, hd => by
    simp only [laidOk, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [List.zip_cons_cons, List.map_cons, List.map_cons, hd u List.mem_cons_self q h.1.1.2,
      fields_same h.2 fun u hu => hd u (List.mem_cons_of_mem _ hu)]

theorem at_same {r r' : Ir.Raw} {o k : Nat} (h : ∀ i, i < k → r (o + i) = r' (o + i)) : r.at o k = r'.at o k :=
  List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem decode_same {T : Ir.Types} {r r' : Ir.Raw} : ∀ (n : Nat) (t : Ir.Ty) (o : Nat), exactTy T n t = true →
    (∀ j, j < (T.lay t).size → r (o + j) = r' (o + j)) → T.decode n t r o = T.decode n t r' o := by
  intro n
  induction n with
  | zero => intro t o h; cases h
  | succ n ih =>
    intro t o h hr
    unfold exactTy at h
    unfold Ir.Types.decode
    dsimp only at h ⊢
    have nat : ∀ q k, q + k ≤ (T.lay t).size → r.nat (o + q) k = r'.nat (o + q) k := by
      intro q k hk
      exact congrArg Ir.nat (at_same fun i hi => by rw [Nat.add_assoc]; exact hr _ (by omega))
    have nat0 : ∀ k, k ≤ (T.lay t).size → r.nat o k = r'.nat o k := fun k hk => nat 0 k (by omega)
    have fields : ∀ {us : List Ir.Ty} {qs : List Nat} {cur : Nat}, laidOk T (T.lay t).size cur us qs = true → us.all (exactTy T n) = true →
        (us.zip qs).map (fun p => T.decode n p.1 r (o + p.2)) = (us.zip qs).map (fun p => T.decode n p.1 r' (o + p.2)) := by
      intro us qs cur h1 h2
      refine fields_same (dec := fun u q => T.decode n u r (o + q)) (dec' := fun u q => T.decode n u r' (o + q)) h1 fun u hu q hq => ?_
      refine ih u (o + q) (List.all_eq_true.mp h2 u hu) fun j hj => ?_
      rw [Nat.add_assoc]
      exact hr _ (by omega)
    have ptr : ∀ u : Ir.Ty, (T.lay t).size = (if T.wide u then 16 else 8) →
        (if T.wide u = true then Ir.Val.fat (r.word o) (r.word (o + 8)) else Ir.Val.addr (r.word o)) =
          if T.wide u = true then Ir.Val.fat (r'.word o) (r'.word (o + 8)) else Ir.Val.addr (r'.word o) := by
      intro u hz
      have h0 := nat0 8
      have h8 := nat 8 8
      unfold Ir.Raw.word
      cases hw : T.wide u with
      | true =>
        rw [hw] at hz
        rw [h0 (by rw [hz]; decide), h8 (by rw [hz]; decide)]
      | false =>
        rw [hw] at hz
        rw [ite_eq_right (by decide), ite_eq_right (by decide), h0 (by rw [hz]; decide)]
    cases hk : T.key t <;> simp only [hk] at h ⊢ <;> try cases h
    · rename_i s bw
      have := nat0 (bw.bits / 8)
      rw [this (by have : (T.lay t).size = bw.bits / 8 := by simpa using h
                   omega)]
    · have := nat0 4
      rw [this (by have : (T.lay t).size = 4 := by simpa using h
                   omega)]
    · exact ptr _ (by simpa using h)
    · exact ptr _ (by simpa using h)
    · rename_i us
      rw [Bool.and_eq_true] at h
      rw [fields h.1 h.2]
    · cases hs : T.shape t <;> simp only [hs] at h ⊢
      · rw [Bool.and_eq_true] at h
        rw [fields h.1 h.2]
      · rename_i vs
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
        have h4 := nat0 4 h.1
        rw [h4]
        by_cases hlt : r'.nat o 4 < vs.length
        · have := h.2 _ hlt
          rw [fields this.1 (List.all_eq_true.mpr this.2)]
        · rw [show vs.getD (r'.nat o 4) [] = [] by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl]
          rfl

theorem mild_steady {T : Ir.Types} {t : Ir.Ty} (h : mildLoad T t = true) : Steady T t := by
  unfold mildLoad at h
  rw [Bool.or_eq_true] at h
  intro r r' hr
  rcases h with h | h
  · exact load_same h hr
  · exact decode_same _ t 0 h fun j hj => by rw [Nat.zero_add]; exact hr j hj

theorem mild_fn {M : Ir.Module} {f : Ir.FnId} (h : mildFn M f = true) : allTame M f := by
  intro k b hb i hi
  unfold mildFn at h
  unfold Ir.Module.block? at hb
  cases hd : M.body? f with
  | none => rw [hd] at hb; cases hb
  | some bs =>
    rw [hd] at h hb
    have hb : bs[k]? = some b := hb
    rw [← Array.getElem?_toList] at hb
    have := List.all_eq_true.mp (List.all_eq_true.mp h b (List.mem_of_getElem? hb)) i hi
    unfold mild at this
    rw [Bool.and_eq_true] at this
    refine ⟨this.1, fun h1 => mild_steady ?_⟩
    have h2 := this.2
    rcases h1 with h1 | h1 <;> rw [h1] at h2 <;> exact h2

structure Kept (n0 n : Ir.Mem) : Prop where
  ok : n.Ok
  live : n.live = n0.live
  thread : n.thread = n0.thread
  text : ∀ r ∈ n0.live, r.kind = .text → ∀ a : Ir.Word, r.has a 1 = true → n.byte a = n0.byte a

theorem Kept.refl {n0 : Ir.Mem} (h : n0.Ok) : Kept n0 n0 := ⟨h, rfl, rfl, fun _ _ _ _ _ => rfl⟩

theorem apart_has {l : List Ir.Region} (h : l.Pairwise fun a b => a.apart b = true) {r q : Ir.Region} (hr : r ∈ l) (hq : q ∈ l)
    {a : Ir.Word} (h1 : r.has a 1 = true) (h2 : q.has a 1 = true) : r = q := by
  have h1 := has_iff.mp h1
  have h2 := has_iff.mp h2
  have no : ∀ {x y : Ir.Region}, x.apart y = true → ¬ ((x.base.toNat ≤ a.toNat ∧ a.toNat < x.base.toNat + x.size) ∧
      (y.base.toNat ≤ a.toNat ∧ a.toNat < y.base.toNat + y.size)) := by
    intro x y h
    unfold Ir.Region.apart at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    omega
  induction l with
  | nil => cases hr
  | cons x xs ih =>
    obtain ⟨p1, p2⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hr with e1 | e1 <;> rcases List.mem_cons.mp hq with e2 | e2
    · exact e1.trans e2.symm
    · exact absurd ⟨e1 ▸ h1, h2⟩ (no (p1 _ e2))
    · exact absurd ⟨e2 ▸ h2, h1⟩ (no (p1 _ e1))
    · exact ih p2 e1 e2

theorem reach_soft {n : Ir.Mem} {a : Ir.Word} {k : Nat} (hr : n.reach a k true = none) (hf : ∀ r ∈ n.live, r.base.toNat + r.size ≤ 2 ^ 64)
    {j : Nat} (hj : j < k) : ∃ r ∈ n.live, r.kind ≠ .text ∧ r.has (a + BitVec.ofNat 64 j) 1 = true := by
  unfold Ir.Mem.reach at hr
  rw [ite_eq_right (by omega)] at hr
  split at hr
  · rename_i h
    obtain ⟨r, hm, hh⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at hh
    have h1 := hh.1
    have h2 := hf r hm
    have h3 := hh.2
    unfold Ir.Region.has at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    refine ⟨r, hm, fun hk => (by rw [hk] at h3; cases h3), ?_⟩
    unfold Ir.Region.has
    simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  · split at hr <;> cases hr

theorem Kept.write {n0 n : Ir.Mem} (h : Kept n0 n) {a : Ir.Word} {cs : Ir.Cells} (hr : n.reach a cs.length true = none) : Kept n0 (n.write a cs) := by
  refine ⟨A64Leaf.mem_ok_write h.ok hr, (A64Leaf.mem_live_write ..).trans h.live, (Leaf.Agg.write_thread ..).trans h.thread, fun r hm hk x hx => ?_⟩
  rw [A64Leaf.mem_byte_write_other]
  · exact h.text r hm hk x hx
  · intro j hj he
    obtain ⟨q, h1, h2, h3⟩ := reach_soft hr h.ok.fits hj
    rw [← he] at h3
    exact h2 (apart_has h.ok.apart (h.live ▸ hm) h1 hx h3 ▸ hk)

theorem act_kept {n0 n : Ir.Mem} (h : Kept n0 n) {F : Ir.Fixed} {B : Ir.Tables} {fill : Ir.Raw} {op : Ir.Op} {ty : Option Ir.Ty}
    {tys : List (Option Ir.Ty)} {as : List Ir.Val} (hl : calm op = true) {v : Option Ir.Val} {n' : Ir.Mem}
    (he : Ir.act F B n fill op ty tys as = .val v n') : Kept n0 n' := by
  unfold Ir.act at he
  dsimp only at he
  split at he
  · unfold Ir.Fixed.lanes at he
    dsimp only at he
    split at he <;> cases he
    exact h
  · cases op <;> try (cases hl; done)
    case store =>
      dsimp only at he
      unfold Ir.storeAt at he
      split at he
      · cases he
      · rename_i hr
        cases he
        exact h.write (by rw [Ir.store_length]; exact hr)
    case load =>
      dsimp only at he
      unfold Ir.loadAt at he
      split at he <;> cases he
      exact h
    case threadBlock =>
      dsimp only at he
      unfold Ir.loadAt at he
      repeat' split at he
      all_goals first
        | (cases he; done)
        | (cases he; exact h)
    all_goals
      dsimp only at he
      first
        | (cases he; exact h)
        | (repeat' split at he
           all_goals first
            | (cases he; done)
            | (cases he; exact h))

section Runs

variable {W : Ir.World} {M : Ir.Module} {f : Ir.FnId} {n0 : Ir.Mem}

def EndKept (n0 : Ir.Mem) : Ir.End → Prop
  | .ret _ n => Kept n0 n
  | .trap _ _ n => Kept n0 n
  | .wrong _ => True

theorem kept_ends (T : allTame M f) {s : Ir.State} {x : Ir.End} (h : IrEndsInit W M s x) :
    ∀ {k pos : Nat} {e : Ir.Env} {n : Ir.Mem}, s = one f k pos e n → Kept n0 n → EndKept n0 x := by
  obtain ⟨t, c, hr, _, hst⟩ := h
  have look : ∀ {c : Ir.Choice} {k pos : Nat} {e : Ir.Env} {n : Ir.Mem}, Kept n0 n →
      (∀ x, Ir.step W.toFixed M c (one f k pos e n) = .fin x → EndKept n0 x) ∧
        ∀ t, Ir.step W.toFixed M c (one f k pos e n) = .next t → ∃ k' pos' e' n', t = one f k' pos' e' n' ∧ Kept n0 n' := by
    intro c k pos e n H
    cases hb : M.block? f k with
    | none =>
      unfold Ir.step
      dsimp only
      rw [hb]
      exact ⟨fun x h => (by cases h; trivial), fun t h => by cases h⟩
    | some b =>
      cases hi : b.insts[pos]? with
      | none =>
        rw [step_end hb hi]
        rcases term_grow (F := W.toFixed) (M := M) (f := f) (k := k) (pos := pos) (e := e) (n := n) (m := n) b.term with
          ⟨w, h⟩ | ⟨k', e', h, _⟩ | ⟨v, h, _⟩ <;> rw [h]
        · exact ⟨fun x h => (by cases h; trivial), fun t h => by cases h⟩
        · exact ⟨fun x h => (by cases h), fun t h => by cases h; exact ⟨_, _, _, _, rfl, H⟩⟩
        · exact ⟨fun x h => (by cases h; exact H), fun t h => by cases h⟩
      | some i =>
        have ht := T k b hb i (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hi))
        have G := Leaf.Agg.calm_acts (F := W.toFixed) (B := M.tab) (m := n) (fill := c.fill) (ty := i.ty) (tys := i.tys)
          (as := i.args.map (Ir.opnd W.toFixed M.tab e)) ht.1
        rw [step_at hb hi G.2.2]
        cases h : Ir.act W.toFixed M.tab n c.fill i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed M.tab e)) with
        | val v m1 => exact ⟨fun x h => (by cases h), fun t e => by cases e; exact ⟨_, _, _, _, rfl, act_kept H ht.1 h⟩⟩
        | trap q => exact ⟨fun x h => (by cases h; exact H), fun t h => by cases h⟩
        | wrong w => exact ⟨fun x h => (by cases h; trivial), fun t h => by cases h⟩
        | call g as st => exact absurd h (G.1 g as st)
        | ask o as => exact absurd h (G.2.1 o as)
  induction hr with
  | here s =>
    intro k pos e n hs H
    subst hs
    exact (look H).1 _ hst
  | more hs _ ih =>
    intro k pos e n h H
    subst h
    obtain ⟨_, c1, h1⟩ := hs
    obtain ⟨k', pos', e', n', rfl, H'⟩ := (look H).2 _ h1
    exact ih ‹_› hst rfl H'

theorem kept_run (T : allTame M f) {b : Ir.Block} (hb : M.block? f 0 = some b) (hk : n0.Ok) {args : List Ir.Val} {x : Ir.End}
    (h : IrEndsInit W M (initLeafIrState M f args n0) x) : EndKept n0 x := kept_ends T h (init_one hb args n0) (.refl hk)

end Runs

end Leaf.Lower

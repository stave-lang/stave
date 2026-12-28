import Leaf.CallLeaf
import Leaf.AggWays
import IrWf.Sound

set_option autoImplicit false

namespace Leaf.Whole

open Ir (World Module Mem Val FnId Region Ty)
open Leaf (Keeps Tidy GoesWrong)
open Leaf.Agg (one tame tameFn allTame tame_fn tame_ops calm_acts step_at step_end loaded_at loaded_end LoadOk init_one term_grow)
open A64Leaf (isScalarTy scalarByteWidth IrEndsInit IrRunsInit IrStepInit IrForeverInit AllLoadedBytesInit initLeafIrState u8ToBv)

def wholeTy (T : Ir.Types) (t : Ty) : Bool := isScalarTy T t && scalarByteWidth T t == some (T.lay t).size

def wholeInst (T : Ir.Types) (i : Ir.Inst) : Bool :=
  match i.op with
  | .load => match i.args with
    | .val _ :: _ => true
    | _ => false
  | .store => wholeTy T (T.pointee ((i.tys.getD 0 none).getD 0))
  | _ => true

def wholeFn (M : Module) (f : FnId) : Bool :=
  ((M.body? f).getD #[]).toList.all fun b => b.insts.toList.all (wholeInst M.tab.types)

theorem whole_fn {M : Module} {f : FnId} (h : wholeFn M f = true) {k : Nat} {b : Ir.Block} (hb : M.block? f k = some b) {i : Ir.Inst}
    (hi : i ∈ b.insts.toList) : wholeInst M.tab.types i = true := by
  unfold wholeFn at h
  unfold Ir.Module.block? at hb
  cases hd : M.body? f with
  | none => rw [hd] at hb; cases hb
  | some bs =>
    rw [hd] at h hb
    have hb : bs[k]? = some b := hb
    exact List.all_eq_true.mp (List.all_eq_true.mp h b (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hb))) i hi

def Full (m : Mem) : Prop := ∀ r ∈ m.live, ∀ x : BitVec 64, r.has x 1 = true → (m.byte x).isSome = true

theorem has_mem {r : Region} {x : BitVec 64} : r.has x 1 = true ↔ r.base.toNat ≤ x.toNat ∧ x.toNat + 1 ≤ r.base.toNat + r.size := by
  unfold Region.has
  simp only [Bool.and_eq_true, decide_eq_true_eq]

def mend (g : BitVec 64 → Option (BitVec 8)) (n : Mem) (r : Region) : Mem :=
  n.write r.base ((List.range r.size).map fun i =>
    some ((n.byte (r.base + BitVec.ofNat 64 i)).getD (UInt8.ofNat ((g (r.base + BitVec.ofNat 64 i)).getD 0#8).toNat)))

def whole (g : BitVec 64 → Option (BitVec 8)) (m : Mem) : Mem := m.live.foldl (mend g) m

section Fill

variable {g : BitVec 64 → Option (BitVec 8)}

theorem mend_in {n : Mem} {r : Region} (hs : r.size < 2 ^ 64) {x : BitVec 64} (hx : r.has x 1 = true) :
    (mend g n r).byte x = some ((n.byte x).getD (UInt8.ofNat ((g x).getD 0#8).toNat)) := by
  obtain ⟨h1, h2⟩ := has_mem.mp hx
  have e : r.base + BitVec.ofNat 64 (x.toNat - r.base.toNat) = x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have := x.isLt
    omega
  have h3 := A64Leaf.mem_byte_write_at n r.base ((List.range r.size).map fun i =>
    some ((n.byte (r.base + BitVec.ofNat 64 i)).getD (UInt8.ofNat ((g (r.base + BitVec.ofNat 64 i)).getD 0#8).toNat)))
    (x.toNat - r.base.toNat) (by rw [List.length_map, List.length_range]; omega) (by rw [List.length_map, List.length_range]; exact hs)
  rw [e] at h3
  refine h3.trans ?_
  rw [List.getElem_map, List.getElem_range, e]

theorem mend_out {n : Mem} {r : Region} {x : BitVec 64} (hf : r.base.toNat + r.size ≤ 2 ^ 64) (hx : r.has x 1 = false) :
    (mend g n r).byte x = n.byte x := by
  refine A64Leaf.mem_byte_write_other _ _ _ _ fun j hj e => ?_
  rw [List.length_map, List.length_range] at hj
  refine Bool.eq_false_iff.mp hx (has_mem.mpr ?_)
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem mend_live {n : Mem} {r : Region} : (mend g n r).live = n.live := Ir.Mem.write_live _ _ _

theorem mend_thread {n : Mem} {r : Region} : (mend g n r).thread = n.thread := Leaf.Agg.write_thread _ _ _

theorem fold_live : ∀ (l : List Region) (n : Mem), (l.foldl (mend g) n).live = n.live
  | [], _ => rfl
  | _ :: l, n => (fold_live l _).trans mend_live

theorem fold_thread : ∀ (l : List Region) (n : Mem), (l.foldl (mend g) n).thread = n.thread
  | [], _ => rfl
  | _ :: l, n => (fold_thread l _).trans mend_thread

theorem fold_out {x : BitVec 64} : ∀ (l : List Region) (n : Mem), (∀ r ∈ l, r.base.toNat + r.size ≤ 2 ^ 64) → (∀ r ∈ l, r.has x 1 = false) →
    (l.foldl (mend g) n).byte x = n.byte x
  | [], _, _, _ => rfl
  | r :: l, n, hf, h => (fold_out l _ (fun q hq => hf q (List.mem_cons_of_mem _ hq)) (fun q hq => h q (List.mem_cons_of_mem _ hq))).trans
      (mend_out (hf r List.mem_cons_self) (h r List.mem_cons_self))

theorem fold_some {x : BitVec 64} {b : UInt8} : ∀ (l : List Region) (n : Mem), (∀ r ∈ l, r.base.toNat + r.size ≤ 2 ^ 64 ∧ r.size < 2 ^ 64) →
    n.byte x = some b → (l.foldl (mend g) n).byte x = some b
  | [], _, _, h => h
  | r :: l, n, hf, h => by
    refine fold_some l _ (fun q hq => hf q (List.mem_cons_of_mem _ hq)) ?_
    cases hx : r.has x 1 with
    | true => rw [mend_in (hf r List.mem_cons_self).2 hx, h]; rfl
    | false => rw [mend_out (hf r List.mem_cons_self).1 hx, h]

theorem fold_in {x : BitVec 64} : ∀ (l : List Region) (n : Mem), (∀ r ∈ l, r.base.toNat + r.size ≤ 2 ^ 64 ∧ r.size < 2 ^ 64) →
    (∃ r ∈ l, r.has x 1 = true) → (l.foldl (mend g) n).byte x = some ((n.byte x).getD (UInt8.ofNat ((g x).getD 0#8).toNat))
  | [], _, _, h => by obtain ⟨_, h, _⟩ := h; cases h
  | r :: l, n, hf, h => by
    have hf' := fun q hq => hf q (List.mem_cons_of_mem r hq)
    cases hx : r.has x 1 with
    | true => exact fold_some l _ hf' (mend_in (hf r List.mem_cons_self).2 hx)
    | false =>
      obtain ⟨q, hq, h1⟩ := h
      rcases List.mem_cons.mp hq with rfl | hq
      · rw [hx] at h1; cases h1
      · refine (fold_in l _ hf' ⟨q, hq, h1⟩).trans ?_
        rw [mend_out (hf r List.mem_cons_self).1 hx]

variable {m : Mem}

theorem whole_live : (whole g m).live = m.live := fold_live _ _

theorem whole_thread : (whole g m).thread = m.thread := fold_thread _ _

theorem whole_byte (hm : m.Ok) (hz : ∀ r ∈ m.live, r.size < 2 ^ 64) {x : BitVec 64} (h : ∃ r ∈ m.live, r.has x 1 = true) :
    (whole g m).byte x = some ((m.byte x).getD (UInt8.ofNat ((g x).getD 0#8).toNat)) :=
  fold_in _ _ (fun r hr => ⟨hm.fits r hr, hz r hr⟩) h

theorem whole_less (hm : m.Ok) (hz : ∀ r ∈ m.live, r.size < 2 ^ 64) : m.Less (whole g m) :=
  ⟨fun _ _ h => fold_some _ _ (fun r hr => ⟨hm.fits r hr, hz r hr⟩) h, fun r hr => by rw [whole_live]; exact hr, whole_thread.symm⟩

theorem whole_full (hm : m.Ok) (hz : ∀ r ∈ m.live, r.size < 2 ^ 64) : Full (whole g m) := by
  intro r hr x hx
  rw [whole_live] at hr
  rw [whole_byte hm hz ⟨r, hr, hx⟩]
  rfl

theorem whole_ok (hm : m.Ok) (hz : ∀ r ∈ m.live, r.size < 2 ^ 64) : (whole g m).Ok := by
  refine ⟨by rw [whole_live]; exact hm.apart, by rw [whole_live]; exact hm.fits, fun x b h => ?_⟩
  rw [whole_live]
  refine Classical.byContradiction fun hn => ?_
  have h1 : ∀ r ∈ m.live, r.has x 1 = false := fun r hr => Bool.eq_false_iff.mpr fun h2 => hn ⟨r, hr, h2⟩
  have h2 : (whole g m).byte x = m.byte x := fold_out _ _ hm.fits h1
  rw [h2] at h
  exact hn (hm.tidy x b h)

end Fill

section Step

variable {W : World} {M : Module} {f : FnId}

theorem tame_mem {F : Ir.Fixed} {B : Ir.Tables} {n n' : Mem} {fill : Ir.Raw} {op : Ir.Op} {ty : Option Ty} {tys : List (Option Ty)}
    {as : List Val} {v : Option Val} (hc : Leaf.Agg.calm op = true) (ha : Ir.act F B n fill op ty tys as = .val v n') :
    n' = n ∨ (op = .store ∧ n.reach (as.getD 0 (.int 0)).word (B.types.lay (B.types.pointee ((tys.getD 0 none).getD 0))).size true = none ∧
      n' = n.write (as.getD 0 (.int 0)).word (B.types.store (B.types.pointee ((tys.getD 0 none).getD 0)) (as.getD 1 (.int 0)))) := by
  by_cases hs : op = .store
  · subst hs
    unfold Ir.act at ha
    dsimp only at ha
    split at ha
    · unfold Ir.Fixed.lanes at ha
      dsimp only at ha
      split at ha <;> cases ha
      exact .inl rfl
    · unfold Ir.storeAt at ha
      split at ha
      · cases ha
      · rename_i hr
        cases ha
        exact .inr ⟨rfl, hr, rfl⟩
  · refine .inl ?_
    unfold Ir.act at ha
    dsimp only at ha
    split at ha
    · unfold Ir.Fixed.lanes at ha
      dsimp only at ha
      split at ha <;> cases ha
      rfl
    · cases op <;> try (cases hc; done)
      case store => exact absurd rfl hs
      case load => exact Ir.loadAt_val ha
      case threadBlock =>
        dsimp only at ha
        split at ha
        · exact Ir.loadAt_val ha
        · cases ha; rfl
      all_goals
        dsimp only at ha
        repeat' split at ha
        all_goals first | cases ha; rfl | cases ha

theorem store_whole {T : Ir.Types} {t : Ty} {v : Val} (h : wholeTy T t = true) (hv : T.ok t v) :
    ∀ j, j < (T.lay t).size → ∃ b, (T.store t v)[j]? = some (some b) := by
  unfold wholeTy at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h
  have key : ∀ (n x : Nat), n = (T.lay t).size → ∀ j, j < n →
      ∃ b, (Ir.fit (T.lay t).size (Ir.cells (Ir.bytes n x)))[j]? = some (some b) := by
    intro n x hn j hj
    subst hn
    refine ⟨UInt8.ofNat (x / 256 ^ j), ?_⟩
    unfold Ir.fit Ir.cells
    rw [List.length_map, Leaf.bytes_length, Nat.sub_self, List.replicate_zero, List.append_nil, List.getElem?_take_of_lt hj,
      List.getElem?_map, Leaf.bytes_get _ _ _ hj]
    rfl
  unfold Ir.Types.ok Ir.Types.depth Ir.Types.has at hv
  unfold Ir.Types.store Ir.Types.depth Ir.Types.encode
  unfold isScalarTy at h1
  unfold scalarByteWidth at h2
  dsimp only
  intro j hj
  split at h1
  · rename_i s w hk
    simp only [hk] at hv ⊢
    cases v <;> first | (simp only [Ir.Key.isInt, ite_true]; exact key _ _ rfl j hj) | cases hv
  · rename_i hk
    simp only [hk] at hv ⊢
    cases v <;> first | (simp only [Ir.Key.isInt, ite_true]; exact key _ _ rfl j hj) | cases hv
  · rename_i hk
    simp only [hk] at hv ⊢
    cases v <;> first | (simp only [Ir.Key.isInt, ite_true]; exact key _ _ rfl j hj) | cases hv
  · rename_i s u hk
    simp only [hk] at hv h2 ⊢
    rw [ite_eq_left h1] at h2
    have h1 : T.wide u = false := by simpa using h1
    simp only [h1, Bool.false_eq_true, ite_false]
    exact key 8 _ (Option.some.inj h2) j (by rw [Option.some.inj h2]; exact hj)
  · rename_i s u hk
    simp only [hk] at hv h2 ⊢
    rw [ite_eq_left h1] at h2
    have h1 : T.wide u = false := by simpa using h1
    simp only [h1, Bool.false_eq_true, ite_false]
    exact key 8 _ (Option.some.inj h2) j (by rw [Option.some.inj h2]; exact hj)
  · cases h1

theorem full_write {n : Mem} (h : Full n) {a : Ir.Word} {cs : Ir.Cells} (hs : ∀ j, j < cs.length → ∃ b, cs[j]? = some (some b))
    (hl : cs.length < 2 ^ 64) : Full (n.write a cs) := by
  intro r hr x hx
  rw [Ir.Mem.write_live] at hr
  by_cases h1 : ∃ j, j < cs.length ∧ x = a + BitVec.ofNat 64 j
  · obtain ⟨j, hj, rfl⟩ := h1
    rw [A64Leaf.mem_byte_write_at _ _ _ _ hj hl]
    obtain ⟨b, hb⟩ := hs j hj
    rw [List.getElem?_eq_getElem hj] at hb
    rw [Option.some.inj hb]
    rfl
  · rw [A64Leaf.mem_byte_write_other _ _ _ _ fun j hj e => h1 ⟨j, hj, e⟩]
    exact h r hr x hx

theorem reach_full {n : Mem} (h : Full n) (hf : ∀ r ∈ n.live, r.base.toNat + r.size ≤ 2 ^ 64) {a : Ir.Word} {k : Nat} {w : Bool}
    (hr : n.reach a k w = none) : ∀ j, j < k → (n.byte (a + BitVec.ofNat 64 j)).isSome = true := by
  intro j hj
  unfold Ir.Mem.reach at hr
  rw [ite_eq_right (by omega)] at hr
  have h1 : ∃ r ∈ n.live, r.has a k = true := by
    split at hr
    · rename_i h1
      obtain ⟨r, h2, h3⟩ := List.any_eq_true.mp h1
      exact ⟨r, h2, (Bool.and_eq_true_iff.mp h3).1⟩
    · split at hr <;> cases hr
  obtain ⟨r, h2, h3⟩ := h1
  have h4 := hf r h2
  refine h r h2 _ (has_mem.mpr ?_)
  unfold Region.has at h3
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem checked_ret {W : World} {M : Module} {f : FnId} (hwf : Ir.Wf.check M = .ok ()) {args : List Val} {m : Mem} {c : Ir.Choice}
    {t : Ir.State} (ha : Ir.ArgsOk M f args) (hm : m.Ok) (hs : Ir.start M c f args m = some t) {s : Ir.State} (hr : Ir.Runs W M t [] s)
    {k pos : Nat} {e : Ir.Env} {n n' : Mem} (h1 : s = one f k pos e n) {c' : Ir.Choice} {v : Option Val}
    (h : Ir.step W.toFixed M c' s = .fin (.ret v n')) {h' : Ir.Head} (hh : M.head? f = some h') {ty : Ty} (ht : h'.ret = some ty) :
    ∃ x, v = some x ∧ M.tab.types.ok ty x := by
  obtain ⟨r, C⟩ := Ir.Wf.checked_of hwf
  obtain ⟨_, fr, tl, h2, ⟨I⟩, _⟩ := Ir.Wf.runs_inv C (Ir.Wf.start_inv C ha hm hs) hr
  subst h1
  cases h2
  unfold Ir.step at h
  dsimp only at h
  rw [I.H.block, I.hk] at h
  dsimp only at h
  split at h
  · exfalso
    rename_i i hi
    unfold Ir.stepInst at h
    split at h
    · split at h <;> cases h
    · unfold Ir.stepAct at h
      split at h
      · cases h
      · cases h
      · cases h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · split at h <;> cases h
              · cases h
  · rename_i hi
    have hp : pos = I.k.insts.size := by have := Array.getElem?_eq_none_iff.mp hi; have := I.le; dsimp only at *; omega
    obtain ⟨_, p1, p2⟩ := I.parts
    have hu := I.has (by show I.k.params.length + I.k.insts.size = I.k.params.length + pos; omega) p1
    have hhd : I.H.h = h' := Option.some.inj (I.H.head.symm.trans hh)
    have hj : ∀ g, Ir.jump W.toFixed M ⟨f, k, pos, e, [], .none⟩ [] n g ≠ .fin (.ret v n') := by
      intro g h3
      unfold Ir.jump at h3
      split at h3 <;> cases h3
    cases hk : I.k.term with
    | unreachable => rw [hk] at h; cases h
    | br g => rw [hk] at h; exact absurd h (hj g)
    | cbr c g q => rw [hk] at h; exact absurd h (hj _)
    | switch c cs d => rw [hk] at h; exact absurd h (hj _)
    | ret o =>
      rw [hk] at h p2 hu
      cases h
      have p2 := Ir.Wf.need_ok.mp p2
      rw [hhd, ht] at p2
      cases o with
      | none => cases p2
      | some o => exact ⟨_, rfl, Ir.Wf.opnd_ok I p2 fun v hv => hu v (by simpa [Ir.Term.uses] using hv)⟩

theorem store_typed {r : Array Nat} {fr : Ir.Frame} {F : Ir.Fixed} (I : Ir.Wf.In M r fr .none none) {i : Ir.Inst}
    (hi : I.k.insts[fr.pos]? = some i) (hop : i.op = .store) :
    M.tab.types.ok (M.tab.types.pointee ((i.tys.getD 0 none).getD 0)) ((i.args.map (Ir.opnd F M.tab fr.env)).getD 1 (.int 0)) := by
  obtain ⟨h1, h2, _⟩ := I.inst hi
  have G := I.given (F := F) h2 (I.has rfl h1)
  unfold Ir.Wf.inst at h2
  simp only [Ir.Wf.say_bind, Ir.Wf.need_ok] at h2
  have h3 := h2.2.2.2.1
  unfold Ir.Wf.result at h3
  rw [hop] at h3
  cases ht : i.ty with
  | some t =>
    exfalso
    rw [ht] at h3
    dsimp only at h3
    split at h3
    · split at h3
      · rename_i h4
        cases h4
      · exact Bool.false_ne_true (Ir.Wf.need_ok.mp h3)
    · exact Bool.false_ne_true (Ir.Wf.need_ok.mp h3)
  | none =>
    rw [ht] at h3
    dsimp only at h3
    split at h3
    · have h3 : Ir.Wf.need (Ir.Wf.head i.tys fun ta => Ir.Wf.thin M.tab.types ta && i.tys.getD 1 none == some (M.tab.types.pointee ta))
        "a store through an address of the type" = .ok () := h3
      have h3 := Ir.Wf.need_ok.mp h3
      unfold Ir.Wf.head at h3
      cases h4 : i.tys.getD 0 none with
      | none => rw [h4] at h3; cases h3
      | some ta =>
        rw [h4] at h3
        have h3 := (Bool.and_eq_true_iff.mp h3).2
        exact G.ok 1 _ (by simpa using h3)
    · exact absurd (Ir.Wf.need_ok.mp h3) Bool.false_ne_true

inductive Low (f : FnId) (n0 l0 : Mem) : Ir.State → Ir.State → Prop where
  | mk {k pos : Nat} {e : Ir.Env} {n m : Mem} : n.Less m → m.live = n.live → Keeps n0 n → Keeps l0 m →
      Low f n0 l0 (one f k pos e n) (one f k pos e m)

inductive EndLow (n0 l0 : Mem) : Ir.End → Ir.End → Prop where
  | ret (v : Option Val) {n m : Mem} : n.Less m → m.live = n.live → Keeps n0 n → Keeps l0 m → EndLow n0 l0 (.ret v n) (.ret v m)
  | trap (k : Ir.TrapKind) (st : Option Nat) {n m : Mem} : n.Less m → m.live = n.live → Keeps n0 n → Keeps l0 m →
      EndLow n0 l0 (.trap k st n) (.trap k st m)

theorem low_step (T : allTame M f) {n0 l0 : Mem} (hT : Tidy n0) {sn sm : Ir.State} (L : Low f n0 l0 sn sm) (c : Ir.Choice) :
    ∃ c', (∃ w, Ir.step W.toFixed M c' sn = .fin (.wrong w)) ∨
      (∃ tn tm, Ir.step W.toFixed M c' sn = .next tn ∧ Ir.step W.toFixed M c sm = .next tm ∧ Low f n0 l0 tn tm) ∨
      ∃ xn xm, Ir.step W.toFixed M c' sn = .fin xn ∧ Ir.step W.toFixed M c sm = .fin xm ∧ EndLow n0 l0 xn xm := by
  obtain ⟨hl, hv, hk, hj⟩ := L
  rename_i k pos e n m
  cases hb : M.block? f k with
  | none =>
    refine ⟨c, .inl ⟨.stuck, ?_⟩⟩
    unfold Ir.step
    dsimp only
    rw [hb]
  | some b =>
    cases hi : b.insts[pos]? with
    | none =>
      refine ⟨c, ?_⟩
      rw [step_end hb hi, step_end hb hi]
      rcases term_grow (F := W.toFixed) (M := M) (f := f) (k := k) (pos := pos) (e := e) (n := n) (m := m) b.term with
        ⟨w, h⟩ | ⟨k', e', h, h'⟩ | ⟨v, h, h'⟩
      · exact .inl ⟨w, h⟩
      · exact .inr (.inl ⟨_, _, h, h', .mk hl hv hk hj⟩)
      · exact .inr (.inr ⟨_, _, h, h', .ret v hl hv hk hj⟩)
    | some i =>
      have ht := T k b hb i (List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact hi))
      obtain ⟨fill', hL⟩ := Ir.act_less W.toFixed M.tab hl c.fill i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed M.tab e))
      have hn := calm_acts (F := W.toFixed) (B := M.tab) (m := n) (fill := fill') (ty := i.ty) (tys := i.tys)
        (as := i.args.map (Ir.opnd W.toFixed M.tab e)) ht.1
      refine ⟨{ c with fill := fill' }, ?_⟩
      rw [step_at hb hi hn.2.2, step_at hb hi hn.2.2]
      dsimp only
      revert hL hn
      generalize ha : Ir.act W.toFixed M.tab n fill' i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed M.tab e)) = an
      generalize ha' : Ir.act W.toFixed M.tab m c.fill i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed M.tab e)) = am
      intro hL hn
      have hkeep : ∀ {q q' : Mem} {fl : Ir.Raw} {v : Option Val}, Tidy q →
          Ir.act W.toFixed M.tab q fl i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed M.tab e)) = .val v q' → Keeps q q' := by
        intro q q' fl v hq h
        rcases tame_mem ht.1 h with rfl | ⟨_, h1, rfl⟩
        · exact .refl _
        · exact Keeps.write hq (by rw [Ir.store_length]; exact h1)
      cases hL with
      | @val v n1 m1 h1 =>
        have k1 := hkeep (hk.tidy hT) ha
        have k2 := hkeep (q := m) ⟨by rw [hv]; exact (hk.tidy hT).apart, by rw [hv]; exact (hk.tidy hT).fits⟩ ha'
        exact .inr (.inl ⟨_, _, rfl, rfl, .mk h1 (by rw [k2.live, k1.live, hv]) (hk.trans k1) (hj.trans k2)⟩)
      | wrong w a => exact .inl ⟨w, rfl⟩
      | same _ h1 =>
        cases an with
        | val v q => exact absurd rfl (h1 v q)
        | trap q => exact .inr (.inr ⟨_, _, rfl, rfl, .trap q _ hl hv hk hj⟩)
        | wrong w => exact .inl ⟨w, rfl⟩
        | call g xs st => exact absurd rfl (hn.1 g xs st)
        | ask o xs => exact absurd rfl (hn.2.1 o xs)

theorem low_ends (T : allTame M f) {n0 l0 : Mem} (hT : Tidy n0) {sm : Ir.State} {x : Ir.End} (h : IrEndsInit W M sm x) :
    ∀ {sn : Ir.State}, Low f n0 l0 sn sm → GoesWrong W M sn ∨ ∃ x', Ir.Ends W M sn [] x' ∧ EndLow n0 l0 x' x := by
  obtain ⟨s', c, hr, hl, hf⟩ := h
  induction hr with
  | here s =>
    intro sn L
    obtain ⟨c', ⟨w, h1⟩ | ⟨tn, tm, h1, h2, _⟩ | ⟨xn, xm, h1, h2, h3⟩⟩ := low_step (W := W) T hT L c
    · exact .inl ⟨w, _, _, .here _, h1⟩
    · rw [hf] at h2; cases h2
    · rw [hf] at h2; cases h2; exact .inr ⟨xn, ⟨_, _, .here _, h1⟩, h3⟩
  | more hs _ ih =>
    intro sn L
    obtain ⟨_, d, hs⟩ := hs
    obtain ⟨c', ⟨w, h1⟩ | ⟨tn, tm, h1, h2, h3⟩ | ⟨xn, xm, h1, h2, h3⟩⟩ := low_step (W := W) T hT L d
    · exact .inl ⟨w, _, _, .here _, h1⟩
    · rw [hs] at h2
      cases h2
      rcases ih hl hf h3 with h4 | ⟨x', ⟨u, c1, h4, h5⟩, h6⟩
      · exact .inl (Leaf.wrong_pre (.silent h1) h4)
      · exact .inr ⟨x', ⟨u, c1, .more (tr := []) (.silent h1) h4, h5⟩, h6⟩
    · rw [hs] at h2; cases h2

theorem low_wrong (T : allTame M f) {n0 l0 : Mem} (hT : Tidy n0) {sm t : Ir.State} (h : IrRunsInit W M sm t) {d : Ir.Choice} {w : Ir.Wrong}
    (hc : Ir.step W.toFixed M d t = .fin (.wrong w)) : ∀ {sn : Ir.State}, Low f n0 l0 sn sm → GoesWrong W M sn := by
  induction h with
  | here s =>
    intro sn L
    obtain ⟨c', ⟨w, h1⟩ | ⟨tn, tm, h1, h2, _⟩ | ⟨xn, xm, h1, h2, h3⟩⟩ := low_step (W := W) T hT L d
    · exact ⟨w, _, _, .here _, h1⟩
    · rw [hc] at h2; cases h2
    · rw [hc] at h2; cases h2; cases h3
  | more h _ ih =>
    intro sn L
    obtain ⟨_, d', h⟩ := h
    obtain ⟨c', ⟨w, h1⟩ | ⟨tn, tm, h1, h2, h3⟩ | ⟨xn, xm, h1, h2, h3⟩⟩ := low_step (W := W) T hT L d'
    · exact ⟨w, _, _, .here _, h1⟩
    · rw [h] at h2
      cases h2
      exact Leaf.wrong_pre (.silent h1) (ih hc h3)
    · rw [h] at h2; cases h2

theorem forever_of {P : Ir.State → Prop} (h : ∀ s, P s → ∃ t, Ir.Step W M s [] t ∧ P t) {s : Ir.State} (hs : P s) : Ir.Forever W M s := by
  let nx : { s // P s } → { s // P s } := fun u => ⟨Classical.choose (h u.1 u.2), (Classical.choose_spec (h u.1 u.2)).2⟩
  let g : Nat → { s // P s } := fun n => Nat.rec ⟨s, hs⟩ (fun _ u => nx u) n
  exact ⟨fun n => (g n).1, rfl, fun i => (Classical.choose_spec (h (g i).1 (g i).2)).1⟩

theorem low_forever (T : allTame M f) {n0 l0 : Mem} (hT : Tidy n0) {sn sm : Ir.State} (L : Low f n0 l0 sn sm) (h : IrForeverInit W M sm) :
    GoesWrong W M sn ∨ Ir.Forever W M sn := by
  by_cases hw : GoesWrong W M sn
  · exact .inl hw
  refine .inr (forever_of (P := fun s => ¬ GoesWrong W M s ∧ ∃ sm, Low f n0 l0 s sm ∧ IrForeverInit W M sm) ?_ ⟨hw, sm, L, h⟩)
  rintro s ⟨h1, sm, L, h⟩
  obtain ⟨t, ⟨_, d, h2⟩, h3⟩ := A64Leaf.irForeverInit_tail h
  obtain ⟨c', ⟨w, h4⟩ | ⟨tn, tm, h4, h5, h6⟩ | ⟨xn, xm, h4, h5, h6⟩⟩ := low_step (W := W) T hT L d
  · exact absurd ⟨w, _, _, .here _, h4⟩ h1
  · rw [h2] at h5
    cases h5
    exact ⟨tn, .silent h4, fun h => h1 (Leaf.wrong_pre (.silent h4) h), _, h6, h3⟩
  · rw [h2] at h5; cases h5

def High (f : FnId) (l : List Region) (s : Ir.State) : Prop := ∃ k pos e m, s = one f k pos e m ∧ Full m ∧ m.live = l

theorem high_step (T : allTame M f) (hw : wholeFn M f = true) {r : Array Nat} {l : List Region} (hf : ∀ q ∈ l, q.size < 2 ^ 64)
    {s t : Ir.State} (I : Ir.Wf.Inv M r s) (H : High f l s) {c : Ir.Choice} (h : Ir.step W.toFixed M c s = .next t) : High f l t := by
  obtain ⟨k, pos, e, m, rfl, h1, h2⟩ := H
  obtain ⟨_, fr, tl, h3, ⟨I⟩, _⟩ := I
  cases h3
  cases hb : M.block? f k with
  | none =>
    unfold Ir.step at h
    dsimp only at h
    rw [hb] at h
    cases h
  | some b =>
    cases hi : b.insts[pos]? with
    | none =>
      rw [step_end hb hi] at h
      rcases term_grow (F := W.toFixed) (M := M) (f := f) (k := k) (pos := pos) (e := e) (n := m) (m := m) b.term with
        ⟨w, h4⟩ | ⟨k', e', h4, _⟩ | ⟨v, h4, _⟩
      · rw [h4] at h; cases h
      · rw [h4] at h; cases h; exact ⟨_, _, _, _, rfl, h1, h2⟩
      · rw [h4] at h; cases h
    | some i =>
      have hm := List.mem_of_getElem? (l := b.insts.toList) (by rw [Array.getElem?_toList]; exact hi)
      have ht := T k b hb i hm
      have hn := calm_acts (F := W.toFixed) (B := M.tab) (m := m) (fill := c.fill) (ty := i.ty) (tys := i.tys)
        (as := i.args.map (Ir.opnd W.toFixed M.tab e)) ht.1
      rw [step_at hb hi hn.2.2] at h
      cases ha : Ir.act W.toFixed M.tab m c.fill i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed M.tab e)) with
      | trap q => rw [ha] at h; cases h
      | wrong w => rw [ha] at h; cases h
      | call g xs st => exact absurd ha (hn.1 g xs st)
      | ask o xs => exact absurd ha (hn.2.1 o xs)
      | val v m' =>
        rw [ha] at h
        cases h
        rcases tame_mem ht.1 ha with rfl | ⟨h3, h4, rfl⟩
        · exact ⟨_, _, _, _, rfl, h1, h2⟩
        · have hk : I.k = b := by
            have h5 := I.H.block k
            rw [hb] at h5
            exact Option.some.inj (I.hk.symm.trans h5.symm)
          have h5 := store_typed (F := W.toFixed) I (i := i) (by rw [hk]; exact hi) h3
          have h6 := whole_fn hw hb hm
          unfold wholeInst at h6
          rw [h3] at h6
          dsimp only at h6
          have h7 : (M.tab.types.lay (M.tab.types.pointee ((i.tys.getD 0 none).getD 0))).size < 2 ^ 64 := by
            by_cases hz : 0 < (M.tab.types.lay (M.tab.types.pointee ((i.tys.getD 0 none).getD 0))).size
            · obtain ⟨q, h8, h9, _⟩ := A64Leaf.mem_reach_write_some hz h4
              have h10 := hf q (h2 ▸ h8)
              unfold Region.has at h9
              simp only [Bool.and_eq_true, decide_eq_true_eq] at h9
              omega
            · omega
          exact ⟨_, _, _, _, rfl, full_write h1 (fun j hj => store_whole h6 h5 j (by rw [Ir.store_length] at hj; exact hj))
            (by rw [Ir.store_length]; exact h7), (Ir.Mem.write_live _ _ _).trans h2⟩

theorem high_loaded (hw : wholeFn M f = true) {l : List Region} (hf : ∀ q ∈ l, q.base.toNat + q.size ≤ 2 ^ 64)
    {s : Ir.State} (H : High f l s) (hc : ∀ c w, Ir.step W.toFixed M c s ≠ .fin (.wrong w)) : AllLoadedBytesInit M s := by
  obtain ⟨k, pos, e, m, rfl, h1, h2⟩ := H
  cases hb : M.block? f k with
  | none =>
    refine absurd ?_ (hc ⟨false, [], fun _ => 0⟩ .stuck)
    unfold Ir.step
    dsimp only
    rw [hb]
  | some b =>
    cases hi : b.insts[pos]? with
    | none => exact loaded_end hb hi
    | some i =>
      have hm := List.mem_of_getElem? (l := b.insts.toList) (by rw [Array.getElem?_toList]; exact hi)
      have h6 := whole_fn hw hb hm
      rw [loaded_at hb hi]
      have hl : ∀ (a : Ir.Word) (t : Ty), (∀ w, m.reach a (M.tab.types.lay t).size false = some w →
          Ir.act W.toFixed M.tab m (fun _ => 0) i.op i.ty i.tys (i.args.map (Ir.opnd W.toFixed M.tab e)) = .wrong w) → i.op ≠ .slot →
          ∀ j, j < (M.tab.types.lay t).size → (m.byte (a + BitVec.ofNat 64 j)).isSome = true := by
        intro a t h3 h4
        cases hr : m.reach a (M.tab.types.lay t).size false with
        | none => exact reach_full h1 (by rw [h2]; exact hf) hr
        | some w =>
          refine absurd ?_ (hc ⟨false, [], fun _ => 0⟩ w)
          rw [step_at hb hi h4]
          dsimp only
          rw [h3 w hr]
          rfl
      refine ⟨fun h3 => ?_, fun h3 h4 => ?_⟩
      · unfold wholeInst at h6
        rw [h3] at h6
        dsimp only at h6
        split at h6
        · rename_i v as h5
          have h7 : (Ir.opnd Leaf.Agg.zeroF M.tab e (i.args.getD 0 (.int 0 none))).word =
              ((i.args.map (Ir.opnd W.toFixed M.tab e)).getD 0 (.int 0)).word := by rw [h5]; rfl
          rw [h7]
          refine hl _ _ (fun w h8 => ?_) (by rw [h3]; decide)
          rw [h3]
          unfold Ir.act
          dsimp only
          split
          · rename_i h9; cases h9
          · unfold Ir.loadAt
            rw [h8]
        · cases h6
      · refine hl _ _ (fun w h8 => ?_) (by rw [h3]; decide)
        rw [h3]
        unfold Ir.act
        dsimp only
        split
        · rename_i h9; cases h9
        · first
            | (rw [ite_eq_left h4]; unfold Ir.loadAt; rw [h8])
            | (unfold Ir.loadAt; rw [h8])

inductive Ways (W : World) (M : Module) (f : FnId) (args : List Val) (m0 m1 : Mem) : Prop where
  | wrong : GoesWrong W M (initLeafIrState M f args m0) → Ways W M f args m0 m1
  | ends (x' x : Ir.End) : Ir.Ends W M (initLeafIrState M f args m0) [] x' → IrEndsInit W M (initLeafIrState M f args m1) x → EndLow m0 m1 x' x →
      Ways W M f args m0 m1
  | forever : Ir.Forever W M (initLeafIrState M f args m0) → IrForeverInit W M (initLeafIrState M f args m1) → Ways W M f args m0 m1

theorem whole_ways (hwf : Ir.Wf.check M = .ok ()) (hT : tameFn M f = true) (hw : wholeFn M f = true) {b0 : Ir.Block}
    (hb : M.block? f 0 = some b0) {args : List Val} {m0 : Mem} (ha : Ir.ArgsOk M f args) (hm : m0.Ok) (hz : ∀ r ∈ m0.live, r.size < 2 ^ 64)
    {c : Ir.Choice} (hst : ∀ m, Ir.start M c f args m = some (initLeafIrState M f args m)) (g : BitVec 64 → Option (BitVec 8)) :
    Ways W M f args m0 (whole g m0) := by
  have T := tame_fn hT
  have hi : Tidy m0 := ⟨hm.apart, hm.fits⟩
  have L : Low f m0 (whole g m0) (initLeafIrState M f args m0) (initLeafIrState M f args (whole g m0)) := by
    rw [init_one hb, init_one hb]
    exact .mk (whole_less hm hz) whole_live (.refl _) (.refl _)
  have done : ∀ {x}, IrEndsInit W M (initLeafIrState M f args (whole g m0)) x → Ways W M f args m0 (whole g m0) := by
    intro x h
    rcases low_ends T hi h L with h1 | ⟨x', h1, h2⟩
    · exact .wrong h1
    · exact .ends x' x h1 h h2
  have back : ∀ {t : Ir.State}, IrRunsInit W M (initLeafIrState M f args (whole g m0)) t → ∀ {c : Ir.Choice} {w : Ir.Wrong},
      Ir.step W.toFixed M c t = .fin (.wrong w) → AllLoadedBytesInit M t → Ways W M f args m0 (whole g m0) :=
    fun h1 c w h2 h3 => done ⟨_, c, h1, h3, h2⟩
  rcases Leaf.Agg.tame_ways (W := W) hT hb args (whole g m0) with ⟨x, h⟩ | h | ⟨t, h1, h2⟩
  · exact done h
  · rcases low_forever T hi L h with h1 | h1
    · exact .wrong h1
    · exact .forever h1 h
  · obtain ⟨r, C⟩ := Ir.Wf.checked_of hwf
    have I0 := Ir.Wf.start_inv C ha (whole_ok (g := g) hm hz) (hst _)
    have H0 : High f m0.live (initLeafIrState M f args (whole g m0)) := by
      rw [init_one hb]
      exact ⟨_, _, _, _, rfl, whole_full hm hz, whole_live⟩
    have key : ∀ {s t : Ir.State}, IrRunsInit W M s t → Ir.Wf.Inv M r s → High f m0.live s → High f m0.live t := by
      intro s t h
      induction h with
      | here s => exact fun _ h => h
      | more h _ ih =>
        intro I H
        obtain ⟨_, d, h⟩ := h
        have h3 := Ir.Wf.step_next (F := W.toFixed) (c := d) C I
        rw [h] at h3
        exact ih h3 (high_step T hw hz I H h)
    have H := key h1 I0 H0
    by_cases hc : ∀ c w, Ir.step W.toFixed M c t ≠ .fin (.wrong w)
    · exact absurd (high_loaded hw hm.fits H hc) h2
    · refine .wrong ?_
      obtain ⟨d, hc⟩ := Classical.not_forall.mp hc
      obtain ⟨w, hc⟩ := Classical.not_forall.mp hc
      have hc := Classical.not_not.mp hc
      exact low_wrong T hi h1 hc L

end Step

end Leaf.Whole

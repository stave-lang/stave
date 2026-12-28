import Leaf.LowerCalc
import Leaf.AggWords
import Leaf.AggHeld
import IrWf.Act

set_option autoImplicit false

namespace Leaf.Lower

open A64Leaf (isScalarTy scalarByteWidth ValRep)
open Leaf (Image Words bytes_length bytes_get)
open Leaf.Agg (Kit ev ev_opnd Does LoadOk castTo inst splitInst Slotted Spread Inside Filled ByteIn slotted image_iff fit_get)
open Ir.Wf (Sane solid rankAt inner)

variable {T : Ir.Types} {r : Array Nat}

theorem fields_congr {f g : Ir.Ty → Ir.Val → Ir.Cells} : ∀ {l : List ((Ir.Ty × Nat) × Ir.Val)} {cur : Nat},
    (∀ p ∈ l, f p.1.1 p.2 = g p.1.1 p.2) → Ir.fields f cur l = Ir.fields g cur l
  | [], _, _ => rfl
  | ((t, o), v) :: l, cur, h => by
    simp only [Ir.fields]
    rw [h _ List.mem_cons_self, fields_congr fun p hp => h p (List.mem_cons_of_mem _ hp)]

theorem zip_first {us : List Ir.Ty} {os : List Nat} {vs : List Ir.Val} {p : (Ir.Ty × Nat) × Ir.Val} (h : p ∈ (us.zip os).zip vs) :
    p.1.1 ∈ us := by
  obtain ⟨⟨a, b⟩, c⟩ := p
  exact (List.of_mem_zip (List.of_mem_zip h).1).1

theorem encode_same (S : Sane T r) : ∀ (n m : Nat) (t : Ir.Ty) (v : Ir.Val), solid r t = true → rankAt r t ≤ n → rankAt r t ≤ m →
    T.encode n t v = T.encode m t v := by
  intro n
  induction n with
  | zero => intro m t v hs h1; have := Ir.Wf.solid_pos hs; omega
  | succ n ih =>
    intro m t v hs h1 h2
    cases m with
    | zero => have := Ir.Wf.solid_pos hs; omega
    | succ m =>
      have hi := S.inner t hs
      have go : ∀ u ∈ inner T t, ∀ w, T.encode n u w = T.encode m u w := by
        intro u hu w
        obtain ⟨a, b⟩ := hi u hu
        exact ih m u w a (by omega) (by omega)
      unfold Ir.Types.encode
      unfold inner at go
      cases hk : T.key t <;> simp only [hk] at go ⊢ <;> cases v <;> try rfl
      · rename_i u k vs
        dsimp only
        rw [show T.encode n u = T.encode m u from funext fun w => go u (by simp) w]
      · rename_i us vs
        dsimp only
        rw [fields_congr fun p hp => go _ (zip_first hp) _]
      · cases hsh : T.shape t <;> simp only [hsh] at go ⊢
        rw [fields_congr fun p hp => go _ (zip_first hp) _]
      · cases hsh : T.shape t <;> simp only [hsh] at go ⊢
        rw [fields_congr fun p hp => go _ (Ir.Wf.getD_mem (zip_first hp)) _]

theorem encode_in (S : Sane T r) {t u : Ir.Ty} (hs : solid r t = true) (hu : u ∈ inner T t) (v : Ir.Val) :
    T.encode T.keys.size u v = T.store u v := by
  obtain ⟨a, b⟩ := S.inner t hs u hu
  have := S.small t
  exact encode_same S _ _ u v a (by omega) (by unfold Ir.Types.depth; omega)

theorem fieldTys_eq (t : Ir.Ty) : Leaf.Agg.fieldTys T t = fieldTys T t := rfl

theorem fieldTys_inner {t : Ir.Ty} {us : List Ir.Ty} (h : fieldTys T t = some us) : ∀ u ∈ us, u ∈ inner T t := by
  unfold fieldTys at h
  unfold inner
  split at h
  · rename_i hk; cases h; rw [hk]; exact fun _ h => h
  · rename_i hk
    split at h
    · rename_i hs; cases h; rw [hk]; dsimp only; rw [hs]; exact fun _ h => h
    · cases h
  · cases h

theorem variantTys_enum {t : Ir.Ty} {v : Nat} {us : List Ir.Ty} (h : variantTys T t v = some us) :
    ∃ d as vs, T.key t = .adt d as ∧ T.shape t = .enum vs ∧ vs[v]? = some us := by
  unfold variantTys at h
  split at h
  · rename_i hk
    split at h
    · cases h
    · rename_i vs hs; exact ⟨_, _, vs, hk, hs, h⟩
  · cases h

theorem store_struct (S : Sane T r) {t : Ir.Ty} (hs : solid r t = true) {us : List Ir.Ty} (h : fieldTys T t = some us) (vs : List Ir.Val) :
    T.store t (.agg vs) = Ir.fit (T.lay t).size (Ir.fields T.store 0 (slotted us ((T.lay t).offs.headD []) vs)) := by
  rw [Leaf.Agg.store_struct h, fields_congr (g := T.store) (l := slotted us ((T.lay t).offs.headD []) vs)
    fun p hp => encode_in S hs (fieldTys_inner h _ (zip_first hp)) _]

theorem flat_fields {enc : Ir.Ty → Ir.Val → Ir.Cells} {u : Ir.Ty} {s : Nat} (h : ∀ v, (enc u v).length = s) : ∀ (vs : List Ir.Val) (i : Nat),
    vs.flatMap (enc u) = Ir.fields enc (i * s) (slotted (List.replicate vs.length u) ((List.range' i vs.length).map (· * s)) vs)
  | [], _ => rfl
  | v :: vs, i => by
    show enc u v ++ vs.flatMap (enc u) = List.replicate (i * s - i * s) none ++ enc u v ++
      Ir.fields enc (i * s + (enc u v).length) (slotted (List.replicate vs.length u) ((List.range' (i + 1) vs.length).map (· * s)) vs)
    rw [Nat.sub_self, List.replicate_zero, List.nil_append, h v, flat_fields h vs (i + 1), Nat.add_mul, Nat.one_mul]

theorem array_key {t : Ir.Ty} {p : List Ir.Ty × List Nat} (h : arrayTys T t = some p) :
    ∃ u k, T.key t = .array u k ∧ p = (List.replicate k u, (List.range' 0 k).map (· * (T.lay u).size)) := by
  unfold arrayTys at h
  split at h
  · rename_i u k hk
    split at h
    · cases h; exact ⟨u, k, hk, rfl⟩
    · cases h
  · cases h

theorem array_not {t : Ir.Ty} {p : List Ir.Ty × List Nat} (h : arrayTys T t = some p) : isScalarTy T t = false := by
  obtain ⟨u, k, hk, _⟩ := array_key h
  unfold isScalarTy
  rw [hk]

theorem store_array (S : Sane T r) {t : Ir.Ty} (hs : solid r t = true) {p : List Ir.Ty × List Nat} (h : arrayTys T t = some p) {vs : List Ir.Val}
    (hl : vs.length = p.1.length) : T.store t (.agg vs) = Ir.fit (T.lay t).size (Ir.fields T.store 0 (slotted p.1 p.2 vs)) := by
  obtain ⟨u, k, hk, rfl⟩ := array_key h
  have hl : vs.length = k := hl.trans List.length_replicate
  have he : ∀ v, T.encode T.keys.size u v = T.store u v := fun v => encode_in S hs (by simp [inner, hk]) v
  have : T.store t (.agg vs) = Ir.fit (T.lay t).size (vs.flatMap (T.encode T.keys.size u)) := by
    unfold Ir.Types.store Ir.Types.depth Ir.Types.encode
    dsimp only
    rw [hk]
  rw [this, show T.encode T.keys.size u = T.store u from funext he, flat_fields (fun v => Ir.store_length T u v) vs 0, Nat.zero_mul, hl]

theorem store_enum (S : Sane T r) {t d : Ir.Ty} {as : List Ir.GArg} {ts : List (List Ir.Ty)} (hs : solid r t = true)
    (hk : T.key t = .adt d as) (hsh : T.shape t = .enum ts) (k : Nat) (vs : List Ir.Val) :
    T.store t (.enm k vs) = Ir.fit (T.lay t).size (Ir.cells (Ir.bytes 4 k) ++
      Ir.fields T.store 4 (slotted (ts.getD k []) ((T.lay t).offs.getD k []) vs)) := by
  rw [Leaf.Agg.store_enum hk hsh, fields_congr (g := T.store) (l := slotted (ts.getD k []) ((T.lay t).offs.getD k []) vs)
    fun p hp => encode_in S hs (by
    unfold inner; rw [hk]; dsimp only; rw [hsh]; exact Ir.Wf.getD_mem (zip_first hp)) _]

theorem laid_len {n : Nat} : ∀ {us : List Ir.Ty} {qs : List Nat} {cur : Nat}, laidOk T n cur us qs = true → us.length = qs.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | u :: us, q :: qs, cur, h => by
    unfold laidOk at h
    simp only [Bool.and_eq_true] at h
    rw [List.length_cons, List.length_cons, laid_len h.2]

theorem laid_spread {n : Nat} {enc : Ir.Ty → Ir.Val → Ir.Cells} (he : ∀ u v, (enc u v).length = (T.lay u).size) :
    ∀ {us : List Ir.Ty} {qs : List Nat} {vs : List Ir.Val} {cur : Nat}, laidOk T n cur us qs = true → Spread enc cur (slotted us qs vs)
  | [], _, _, _, _ => trivial
  | _ :: _, [], _, _, h => by cases h
  | u :: us, q :: qs, [], cur, h => trivial
  | u :: us, q :: qs, v :: vs, cur, h => by
    unfold laidOk at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1.1.1, ?_⟩
    rw [he]
    exact laid_spread he h.2

theorem laid_at {n : Nat} : ∀ {us : List Ir.Ty} {qs : List Nat} {cur : Nat}, laidOk T n cur us qs = true →
    ∀ {i : Nat} {u : Ir.Ty} {q : Nat}, us[i]? = some u → qs[i]? = some q → cur ≤ q ∧ q + (T.lay u).size ≤ n ∧ widthOk T u = true
  | [], _, _, _, _, _, _, h, _ => by cases h
  | _ :: _, [], _, h, _, _, _, _, _ => by cases h
  | u :: us, q :: qs, cur, h, i, u', q', h1, h2 => by
    unfold laidOk at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    cases i with
    | zero => cases h1; cases h2; exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩
    | succ i =>
      obtain ⟨a, b⟩ := laid_at h.2 h1 h2
      exact ⟨by omega, b⟩

theorem slot_at {us : List Ir.Ty} {qs : List Nat} {vs : List Ir.Val} {i : Nat} {t : Ir.Ty} {o : Nat} {v : Ir.Val} :
    (slotted us qs vs)[i]? = some ((t, o), v) ↔ (us[i]? = some t ∧ qs[i]? = some o) ∧ vs[i]? = some v := by
  unfold slotted
  rw [List.getElem?_zip_eq_some, List.getElem?_zip_eq_some]

theorem laid_inside {n : Nat} {enc : Ir.Ty → Ir.Val → Ir.Cells} (he : ∀ u v, (enc u v).length = (T.lay u).size)
    {us : List Ir.Ty} {qs : List Nat} {vs : List Ir.Val} {cur : Nat} (h : laidOk T n cur us qs = true) : Inside enc n (slotted us qs vs) := by
  intro i t o v hi
  obtain ⟨⟨h1, h2⟩, _⟩ := slot_at.mp hi
  rw [he]
  exact (laid_at h h1 h2).2.1

abbrev ints (ws : List (BitVec 64)) : List (Option Ir.Val) := ws.map fun w => some (.int (w.toNat : Int))

structure Has (T : Ir.Types) (e : Ir.Env) (a : Arg) (v : Ir.Val) : Prop where
  ok : T.ok a.1 v
  one : isScalarTy T a.1 = true → ∃ o, a.2 = [o] ∧ ev T e o = some v
  many : isScalarTy T a.1 = false → ∃ ws, a.2.map (ev T e) = ints ws ∧ Image (T.store a.1 v) ws

theorem ints_at {e : Ir.Env} {os : List Ir.Opnd} {ws : List (BitVec 64)} (h : os.map (ev T e) = ints ws) {i : Nat} {o : Ir.Opnd}
    (ho : os[i]? = some o) : ∃ w, ws[i]? = some w ∧ ev T e o = some (.int (w.toNat : Int)) ∧ wordOf T e o = w := by
  have h1 := congrArg (fun l => l[i]?) h
  simp only [ints, List.getElem?_map, ho, Option.map_some] at h1
  cases hw : ws[i]? with
  | none => rw [hw] at h1; cases h1
  | some w =>
    rw [hw] at h1
    have h2 := Option.some.inj h1
    refine ⟨w, rfl, h2, ?_⟩
    unfold wordOf
    rw [h2]
    exact int_word _ _ rfl

theorem ints_len {e : Ir.Env} {os : List Ir.Opnd} {ws : List (BitVec 64)} (h : os.map (ev T e) = ints ws) : os.length = ws.length := by
  have := congrArg List.length h
  simpa [ints] using this

theorem rep_word {t : Ir.Ty} {v : Ir.Val} (h : isScalarTy T t = true) (hv : T.ok t v) : ValRep T t v v.word := by
  unfold isScalarTy at h
  unfold Ir.Types.ok Ir.Types.depth Ir.Types.has at hv
  unfold ValRep
  cases hk : T.key t <;> simp only [hk] at h hv ⊢ <;> try cases h
  · cases v <;> simp only at hv ⊢ <;> first | exact ⟨hv, rfl⟩ | cases hv
  · cases v <;> simp only at hv ⊢ <;> first | (rename_i b; cases b <;> rfl) | cases hv
  · cases v <;> simp only at hv ⊢ <;> try cases hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    exact ⟨hv.1, hv.2, rfl⟩
  · cases v <;> simp only at hv ⊢ <;> first | exact ⟨by simpa using hv, rfl⟩ | (rw [hv] at h; cases h) | cases hv
  · cases v <;> simp only at hv ⊢ <;> first | exact ⟨by simpa using hv, rfl⟩ | (rw [hv] at h; cases h) | cases hv

theorem image_word {t : Ir.Ty} {v : Ir.Val} (h : isScalarTy T t = true) (hw : scalarByteWidth T t = some (T.lay t).size)
    (hv : T.ok t v) : Image (T.store t v) [v.word] := Leaf.Agg.image_scalar T.keys.size hw (rep_word h hv)

theorem width_cases {t : Ir.Ty} {s : Nat} (h : scalarByteWidth T t = some s) : 0 < s ∧ s ≤ 8 := by
  unfold scalarByteWidth at h
  split at h <;> try cases h
  · rename_i w _; cases w <;> exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · split at h <;> cases h; exact ⟨by decide, by decide⟩
  · split at h <;> cases h; exact ⟨by decide, by decide⟩

theorem byte_in {ws : List (BitVec 64)} {x : Nat} {b : UInt8} :
    ByteIn ws x b ↔ ∀ w, ws[x / 8]? = some w → byteAt w (x % 8) = BitVec.ofNat 8 b.toNat := Iff.rfl

theorem piece_fill {e : Ir.Env} {t : Ir.Ty} {os : List Ir.Opnd} {v : Ir.Val} {q : Nat} (h : Has T e (t, os) v) (hw : widthOk T t = true)
    {j : Nat} {b : UInt8} (hj : (T.store t v)[j]? = some (some b)) :
    ∃ p ∈ piecesOf T t q os, ∃ d, d < p.2.1 ∧ q + j = p.1 + d ∧ byteAt (wordOf T e p.2.2) d = BitVec.ofNat 8 b.toNat := by
  have hl := (List.getElem?_eq_some_iff.mp hj).1
  rw [Ir.store_length] at hl
  unfold piecesOf
  by_cases hs : isScalarTy T t = true
  · obtain ⟨o, ho, hv⟩ := h.one hs
    dsimp only at ho
    subst ho
    rw [ite_eq_left hs]
    refine ⟨(q, (T.lay t).size, o), by simp, j, hl, rfl, ?_⟩
    unfold widthOk at hw
    rw [hs] at hw
    have hw : scalarByteWidth T t = some (T.lay t).size := by simpa using hw
    have h1 := (image_iff.mp (image_word hs hw h.ok)).2 j b hj v.word
    have h8 := width_cases hw
    rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
    unfold wordOf
    rw [hv]
    exact h1 rfl
  · have hs : isScalarTy T t = false := by simpa using hs
    obtain ⟨ws, h1, h2⟩ := h.many hs
    dsimp only at h1 h2
    have h3 := image_iff.mp h2
    rw [Ir.store_length] at h3
    have h4 := ints_len h1
    have hi : j / 8 < os.length := by omega
    obtain ⟨w, w1, w2, w3⟩ := ints_at h1 (List.getElem?_eq_getElem hi)
    rw [ite_eq_right (by rw [hs]; decide)]
    refine ⟨(q + 8 * (j / 8), min 8 ((T.lay t).size - 8 * (j / 8)), os[j / 8]), ?_, j % 8, ?_, ?_, ?_⟩
    · refine List.mem_map.mpr ⟨(os[j / 8], j / 8), ?_, rfl⟩
      rw [List.mk_mem_zipIdx_iff_getElem?]
      exact List.getElem?_eq_getElem hi
    · dsimp only; omega
    · dsimp only; omega
    · dsimp only
      rw [w3]
      exact h3.2 j b hj w w1

theorem field_mem : ∀ {as : List Arg} {qs : List Nat} {i : Nat} {t : Ir.Ty} {os : List Ir.Opnd} {q : Nat}, as[i]? = some (t, os) →
    qs[i]? = some q → ∀ p ∈ piecesOf T t q os, p ∈ fieldPieces T as qs
  | [], _, _, _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, _, _, _, h => by cases h
  | (u, xs) :: as, y :: qs, i, t, os, q, h1, h2 => by
    intro p hp
    unfold fieldPieces
    cases i with
    | zero => cases h1; cases h2; exact List.mem_append_left _ hp
    | succ i => exact List.mem_append_right _ (field_mem (i := i) (as := as) (qs := qs) h1 h2 p hp)

theorem pieces_opnd : ∀ {as : List Arg} {qs : List Nat}, ∀ p ∈ fieldPieces T as qs, ∃ a ∈ as, p.2.2 ∈ a.2
  | [], _, p, h => by unfold fieldPieces at h; cases h
  | _ :: _, [], p, h => by unfold fieldPieces at h; cases h
  | (u, xs) :: as, y :: qs, p, h => by
    unfold fieldPieces at h
    rcases List.mem_append.mp h with h | h
    · refine ⟨_, List.mem_cons_self, ?_⟩
      unfold piecesOf at h
      split at h
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h; exact hx
      · obtain ⟨⟨x, i⟩, hx, rfl⟩ := List.mem_map.mp h
        exact List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp hx)
    · obtain ⟨a, ha, h1⟩ := pieces_opnd p h
      exact ⟨a, List.mem_cons_of_mem _ ha, h1⟩

theorem part_opnds {ps : List Piece} : ∀ {h o : Nat} {c : Calc}, part ps h o = some c → ∀ x ∈ c.opnds, ∃ p ∈ ps, p.2.2 = x := by
  intro h
  induction h with
  | zero =>
    intro o c hc x hx
    unfold part at hc
    split at hc
    · rename_i p' hf
      cases hc
      simp only [Nat.reduceEqDiff, ite_false, Calc.opnds, List.mem_singleton] at hx
      exact ⟨p', List.mem_of_find?_eq_some hf, hx.symm⟩
    · split at hc
      · cases hc; cases hx
      · split at hc
        · rename_i q hf
          cases hc
          simp only [Calc.opnds, List.mem_singleton] at hx
          exact ⟨q, List.mem_of_find?_eq_some hf, hx.symm⟩
        · split at hc
          · rename_i q hf
            cases hc
            simp only [Calc.opnds, List.mem_singleton] at hx
            exact ⟨q, List.mem_of_find?_eq_some hf, hx.symm⟩
          · cases hc
  | succ h ih =>
    intro o c hc x hx
    unfold part at hc
    split at hc
    · rename_i p' hf
      cases hc
      refine ⟨p', List.mem_of_find?_eq_some hf, ?_⟩
      split at hx <;> (simp only [Calc.opnds, List.mem_singleton] at hx; exact hx.symm)
    · split at hc
      · cases hc; cases hx
      · split at hc
        · rename_i q hf
          cases hc
          simp only [Calc.opnds, List.mem_singleton] at hx
          exact ⟨q, List.mem_of_find?_eq_some hf, hx.symm⟩
        split at hc
        · rename_i q hf
          cases hc
          simp only [Calc.opnds, List.mem_singleton] at hx
          exact ⟨q, List.mem_of_find?_eq_some hf, hx.symm⟩
        dsimp only at hc
        split at hc
        · rename_i a h1 h2
          cases hc
          exact ih h1 x hx
        · rename_i a b _ h1 h2
          cases hc
          simp only [Calc.opnds, List.mem_append] at hx
          rcases hx with hx | hx
          · exact ih h1 x hx
          · exact ih h2 x hx
        · cases hc

theorem allOf_len {α β : Type} {f : α → Option β} : ∀ {as : List α} {bs : List β}, Leaf.Agg.allOf f as = some bs → bs.length = as.length
  | [], _, h => by cases h; rfl
  | a :: as, bs, h => by
    simp only [Leaf.Agg.allOf] at h
    split at h
    · rename_i h1; cases h; rw [List.length_cons, List.length_cons, allOf_len h1]
    · cases h

theorem build_fill {ps : List Piece} (ha : apart ps = true) (g : Ir.Opnd → BitVec 64) {n : Nat} {cs : List Calc}
    (h : Leaf.Agg.allOf (fun k => part ps 3 (8 * k)) (List.range n) = some cs) {p : Piece} (hp : p ∈ ps) {d : Nat} (hd : d < p.2.1)
    {b : UInt8} (hb : byteAt (g p.2.2) d = BitVec.ofNat 8 b.toNat) : ByteIn (cs.map (Calc.val g)) (p.1 + d) b := by
  intro w hw
  rw [List.getElem?_map] at hw
  cases hc : cs[(p.1 + d) / 8]? with
  | none => rw [hc] at hw; cases hw
  | some c =>
    rw [hc] at hw
    cases hw
    have hl : cs.length = n := by
      have := allOf_len h
      simpa using this
    have hi := (List.getElem?_eq_some_iff.mp hc).1
    obtain ⟨c', h1, h2⟩ := Leaf.Agg.all_at h ((p.1 + d) / 8) ((p.1 + d) / 8) (by rw [List.getElem?_range (by omega)])
    cases hc.symm.trans h1
    have := (part_bytes ha g 3 _ c (by omega) h2).2 p hp d hd (by omega) (by omega)
    rw [show p.1 + d - 8 * ((p.1 + d) / 8) = (p.1 + d) % 8 by omega, hb] at this
    exact this

theorem nat_get : ∀ (bs : List UInt8) (j : Nat) (h : j < bs.length), UInt8.ofNat (Ir.nat bs / 256 ^ j) = bs[j]
  | [], j, h => by cases h
  | b :: bs, 0, _ => by
    simp only [Ir.nat, List.foldr_cons, Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat']
    have := b.toNat_lt
    omega
  | b :: bs, j + 1, h => by
    have h1 := nat_get bs j (by simpa using h)
    rw [List.getElem_cons_succ, ← h1]
    congr 1
    change (b.toNat + 256 * Ir.nat bs) / 256 ^ (j + 1) = _
    have := b.toNat_lt
    rw [show 256 ^ (j + 1) = 256 * 256 ^ j by rw [Nat.pow_succ, Nat.mul_comm], ← Nat.div_div_eq_div_mul]
    congr 1
    omega

theorem raw_get (w : Ir.Raw) (o k : Nat) {j : Nat} (h : j < k) : UInt8.ofNat (w.nat o k / 256 ^ j) = w (o + j) := by
  unfold Ir.Raw.nat
  rw [nat_get _ j (by simpa [Ir.Raw.at] using h)]
  simp [Ir.Raw.at]

theorem cells_get {bs : List UInt8} {j : Nat} {b : UInt8} (h : (Ir.cells bs)[j]? = some (some b)) : bs[j]? = some b := by
  unfold Ir.cells at h
  rw [List.getElem?_map] at h
  cases hb : bs[j]? with
  | none => rw [hb] at h; cases h
  | some x => rw [hb] at h; cases h; rfl

theorem word_get {w : Ir.Raw} {o j : Nat} {b : UInt8} (h : (Ir.bytes 8 (w.word o).toNat)[j]? = some b) : b = w (o + j) := by
  have hj := (List.getElem?_eq_some_iff.mp h).1
  rw [bytes_length] at hj
  rw [bytes_get _ _ _ hj] at h
  cases h
  unfold Ir.Raw.word
  have := Ir.Wf.raw_nat_lt w o 8
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact raw_get w o 8 hj

theorem fields_back {enc : Ir.Ty → Ir.Val → Ir.Cells} {dec : Ir.Ty → Nat → Ir.Val} {w : Ir.Raw} {o cur : Nat} {us : List Ir.Ty}
    {qs : List Nat} (hs : Spread enc cur (slotted us qs ((us.zip qs).map fun p => dec p.1 p.2)))
    (h : ∀ u ∈ us, ∀ q j b, (enc u (dec u q))[j]? = some (some b) → b = w (o + q + j)) {x : Nat} {b : UInt8}
    (hx : (Ir.fields enc cur (slotted us qs ((us.zip qs).map fun p => dec p.1 p.2)))[x]? = some (some b)) : b = w (o + (cur + x)) := by
  obtain ⟨i, t, q, v, j, h1, h2, h3⟩ := Leaf.Agg.fields_only hs hx
  obtain ⟨⟨a1, a2⟩, a3⟩ := slot_at.mp h1
  rw [List.getElem?_map, show (us.zip qs)[i]? = some (t, q) from List.getElem?_zip_eq_some.mpr ⟨a1, a2⟩] at a3
  cases a3
  rw [h2, ← Nat.add_assoc]
  exact h t (List.mem_of_getElem? a1) q j b h3

theorem exact_len {n : Nat} {u : Ir.Ty} (h : exactTy T n u = true) (v : Ir.Val) : (T.encode n u v).length = (T.lay u).size := by
  cases n with
  | zero => cases h
  | succ n => exact Leaf.Agg.enc_length T n u v

theorem laid_spread_on {n : Nat} {enc : Ir.Ty → Ir.Val → Ir.Cells} :
    ∀ {us : List Ir.Ty} {qs : List Nat} {vs : List Ir.Val} {cur : Nat}, (∀ u ∈ us, ∀ v, (enc u v).length = (T.lay u).size) →
      laidOk T n cur us qs = true → Spread enc cur (slotted us qs vs)
  | [], _, _, _, _, _ => trivial
  | _ :: _, [], _, _, _, h => by cases h
  | u :: us, q :: qs, [], cur, _, h => trivial
  | u :: us, q :: qs, v :: vs, cur, he, h => by
    unfold laidOk at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1.1.1, ?_⟩
    rw [he u List.mem_cons_self]
    exact laid_spread_on (fun u hu => he u (List.mem_cons_of_mem _ hu)) h.2

theorem restore : ∀ (n : Nat) (t : Ir.Ty) (w : Ir.Raw) (o : Nat), exactTy T n t = true → ∀ (j : Nat) (b : UInt8),
    (T.encode n t (T.decode n t w o))[j]? = some (some b) → b = w (o + j) := by
  intro n
  induction n with
  | zero => intro t w o h; cases h
  | succ n ih =>
    intro t w o h j b hj
    unfold Ir.Types.encode at hj
    obtain ⟨hlt, hj⟩ := fit_get.mp hj
    unfold exactTy at h
    unfold Ir.Types.decode at hj
    dsimp only at h hj
    have ptr : ∀ u : Ir.Ty, (T.lay t).size = (if T.wide u then 16 else 8) →
        (if T.wide u = true then (match (if T.wide u = true then Ir.Val.fat (w.word o) (w.word (o + 8)) else Ir.Val.addr (w.word o)) with
          | .fat a k => Ir.cells (Ir.bytes 8 a.toNat ++ Ir.bytes 8 k.toNat)
          | _ => []) else Ir.cells (Ir.bytes 8 (if T.wide u = true then Ir.Val.fat (w.word o) (w.word (o + 8)) else Ir.Val.addr (w.word o)).word.toNat))[j]? =
          some (some b) → b = w (o + j) := by
      intro u hz hj
      cases hw : T.wide u with
      | true =>
        rw [hw] at hj
        have hj := cells_get hj
        by_cases h8 : j < 8
        · rw [List.getElem?_append_left (by rw [bytes_length]; exact h8)] at hj
          exact word_get hj
        · rw [List.getElem?_append_right (by rw [bytes_length]; omega), bytes_length] at hj
          have := word_get hj
          rwa [show o + 8 + (j - 8) = o + j by omega] at this
      | false =>
        rw [hw] at hj
        exact word_get (cells_get hj)
    cases hk : T.key t <;> simp only [hk] at h hj <;> try cases h
    · rename_i s bw
      rw [ite_eq_left (by rfl)] at hj
      have hz : (T.lay t).size = bw.bits / 8 := by simpa using h
      have hj := cells_get hj
      rw [bytes_get _ _ _ hlt] at hj
      cases hj
      change UInt8.ofNat ((Ir.IT.mk s bw.bits).rep ((Ir.IT.mk s bw.bits).wrap (w.nat o (bw.bits / 8) : Int)) / 256 ^ j) = _
      rw [A64Leaf.it_rep_wrap]
      have hn := Ir.Wf.raw_nat_lt w o (bw.bits / 8)
      have hp : 256 ^ (bw.bits / 8) = 2 ^ bw.bits := by cases bw <;> decide
      have he : (Ir.IT.mk s bw.bits).rep (w.nat o (bw.bits / 8) : Int) = w.nat o (bw.bits / 8) := by
        unfold Ir.IT.rep
        dsimp only
        rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt (by rw [← hp]; exact hn)]
      rw [he]
      exact raw_get w o _ (by omega)
    · rw [ite_eq_left (by rfl)] at hj
      have hz : (T.lay t).size = 4 := by simpa using h
      have hj := cells_get hj
      rw [bytes_get _ _ _ hlt] at hj
      cases hj
      change UInt8.ofNat ((Ir.IT.mk false 32).rep (w.nat o 4 : Int) / 256 ^ j) = _
      have hn := Ir.Wf.raw_nat_lt w o 4
      have he : (Ir.IT.mk false 32).rep (w.nat o 4 : Int) = w.nat o 4 := by
        unfold Ir.IT.rep
        dsimp only
        rw [← Int.natCast_emod, Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [he]
      exact raw_get w o _ (by omega)
    · exact ptr _ (by simpa using h) hj
    · exact ptr _ (by simpa using h) hj
    · rename_i us
      simp only [Bool.and_eq_true, List.all_eq_true] at h
      have := fields_back (w := w) (o := o) (dec := fun u q => T.decode n u w (o + q))
        (laid_spread_on (fun u hu v => exact_len (h.2 u hu) v) h.1) (fun u hu q j b => ih u w (o + q) (h.2 u hu) j b) hj
      rwa [Nat.zero_add] at this
    · cases hs : T.shape t <;> simp only [hs] at h hj
      · simp only [Bool.and_eq_true, List.all_eq_true] at h
        have := fields_back (w := w) (o := o) (dec := fun u q => T.decode n u w (o + q))
          (laid_spread_on (fun u hu v => exact_len (h.2 u hu) v) h.1) (fun u hu q j b => ih u w (o + q) (h.2 u hu) j b) hj
        rwa [Nat.zero_add] at this
      · rename_i vs
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_range] at h
        have hl : (Ir.cells (Ir.bytes 4 (w.nat o 4))).length = 4 := by simp [Ir.cells, bytes_length]
        by_cases h4 : j < 4
        · rw [List.getElem?_append_left (by omega)] at hj
          have hj := cells_get hj
          rw [bytes_get _ _ _ h4] at hj
          cases hj
          exact raw_get w o 4 h4
        · rw [List.getElem?_append_right (by omega), hl] at hj
          by_cases hv : w.nat o 4 < vs.length
          · have hb := h.2 _ hv
            have := fields_back (w := w) (o := o) (dec := fun u q => T.decode n u w (o + q))
              (laid_spread_on (fun u hu v => exact_len (hb.2 u hu) v) hb.1) (fun u hu q j b => ih u w (o + q) (hb.2 u hu) j b) hj
            rwa [show 4 + (j - 4) = j by omega] at this
          · have he : vs.getD (w.nat o 4) [] = [] := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hv)]; rfl
            rw [he] at hj
            cases hj

end Leaf.Lower

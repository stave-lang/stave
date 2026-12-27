import IrRun.Hello
set_option autoImplicit false

namespace Ir.Hello

def weigh (l : Nat × Nat) : Nat := l.1 + l.2 + 18

def weights (ls : List (Nat × Nat)) : Nat := (ls.map weigh).sum

def places : Nat → List (Nat × Nat) → List Word
  | _, [] => []
  | c, l :: ls => BitVec.ofNat 64 (aligned c (max 16 l.2)) :: places (aligned c (max 16 l.2) + max 1 l.1 + 1) ls

def ends : Nat → List (Nat × Nat) → Nat
  | c, [] => c
  | c, l :: ls => ends (aligned c (max 16 l.2) + max 1 l.1 + 1) ls

theorem aligned_ge (n a : Nat) (h : 0 < a) : n ≤ aligned n a := by
  unfold aligned
  have := Nat.div_add_mod (n + a - 1) a
  have := Nat.mod_lt (n + a - 1) h
  rw [Nat.mul_comm]
  omega

theorem aligned_le (n a : Nat) (h : 0 < a) : aligned n a < n + a := by
  unfold aligned
  have := Nat.div_mul_le_self (n + a - 1) a
  omega

theorem places_length : ∀ (ls : List (Nat × Nat)) (c : Nat), (places c ls).length = ls.length
  | [], _ => rfl
  | _ :: ls, _ => congrArg (· + 1) (places_length ls _)

theorem spread_from (ls : List (Nat × Nat)) : ∀ (A : Array Word) (c : Nat),
    ls.foldl (fun p l => let a := aligned p.2 (max 16 l.2); (p.1.push (BitVec.ofNat 64 a), a + max 1 l.1 + 1)) (A, c) =
      (A ++ (places c ls).toArray, ends c ls) := by
  induction ls with
  | nil => intro A c; simp [places, ends]
  | cons l ls ih =>
    intro A c
    rw [List.foldl_cons, ih]
    simp [places, ends]

theorem spread_eq (c : Nat) (ls : List (Nat × Nat)) : spread c ls = ((places c ls).toArray, ends c ls) := by
  unfold spread
  rw [spread_from]
  simp

theorem ends_ge : ∀ (ls : List (Nat × Nat)) (c : Nat), c ≤ ends c ls
  | [], _ => Nat.le_refl _
  | l :: ls, c => by
    have := aligned_ge c (max 16 l.2) (by omega)
    have := ends_ge ls (aligned c (max 16 l.2) + max 1 l.1 + 1)
    simp only [ends]
    omega

theorem ends_le : ∀ (ls : List (Nat × Nat)) (c : Nat), ends c ls ≤ c + weights ls
  | [], _ => Nat.le_refl _
  | l :: ls, c => by
    have := aligned_le c (max 16 l.2) (by omega)
    have := ends_le ls (aligned c (max 16 l.2) + max 1 l.1 + 1)
    simp only [ends, weights, List.map_cons, List.sum_cons, weigh] at this ⊢
    omega

theorem rising_places {α : Type} (f : α → Nat × Nat) (n : α → Nat) (hn : ∀ x, n x ≤ max 1 (f x).1) (rest : List (Nat × Nat)) :
    ∀ (xs : List α) (lo c : Nat), lo ≤ c → ends c (xs.map f) ≤ 2 ^ 64 →
      (∀ lo, lo ≤ ends c (xs.map f) → rising lo rest = true) →
      rising lo (((places c (xs.map f)).zip xs).map (fun p => (p.1.toNat, n p.2)) ++ rest) = true
  | [], lo, c, h, _, hr => hr lo h
  | x :: xs, lo, c, h, he, hr => by
    have h1 := aligned_ge c (max 16 (f x).2) (by omega)
    have h2 := ends_ge (xs.map f) (aligned c (max 16 (f x).2) + max 1 (f x).1 + 1)
    have h3 := hn x
    simp only [List.map_cons, ends] at he hr
    have ih := fun lo h => rising_places f n hn rest xs lo _ h he hr
    simp only [List.map_cons, places, List.zip_cons_cons, List.cons_append, rising]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    split
    · exact ih lo (by omega)
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, by omega⟩, ih _ (by omega)⟩

theorem zipIdx_places {α : Type} (n : α → Nat) (ps : List Word) (xs : List α) (h : ps.length = xs.length) :
    xs.zipIdx.map (fun s => ((ps.toArray.getD s.2 0).toNat, n s.1)) = (ps.zip xs).map fun p => (p.1.toNat, n p.2) := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  simp only [List.length_map, List.length_zipIdx] at h1
  simp [Array.getD, h, h1]

structure Kept (n : Names) : Prop where
  back : ∀ (k : List Nat) (i : Nat), n.ix[k]? = some i → ∃ s, n.all[i]? = some s ∧ s.map UInt8.toNat = k

def sizes (n : Names) : List (Nat × Nat) := n.all.toList.map fun s => (s.length, 1)

theorem Kept.add {n : Names} (h : Kept n) (s : List UInt8) : Kept (n.add s).1 ∧ (n.add s).1.all[(n.add s).2]? = some s ∧
    (∀ (i : Nat) x, n.all[i]? = some x → (n.add s).1.all[i]? = some x) ∧
    weights (sizes (n.add s).1) ≤ weights (sizes n) + (s.length + 19) := by
  unfold Names.add
  simp only
  split
  · rename_i i hi
    obtain ⟨x, hx, he⟩ := h.back _ _ hi
    have he : x = s := (List.map_inj_right (fun _ _ => UInt8.toNat_inj.mp)).mp he
    exact ⟨h, he ▸ hx, fun _ _ h => h, Nat.le_add_right _ _⟩
  · have grow : ∀ (i : Nat) x, n.all[i]? = some x → (n.all.push s)[i]? = some x := by
      intro i x hx
      rw [Array.getElem?_push, ite_eq_right, hx]
      have := (Array.getElem?_eq_some_iff.mp hx).1
      omega
    refine ⟨⟨fun k i hk => ?_⟩, by simp, grow, ?_⟩
    · rw [Std.TreeMap.getElem?_insert] at hk
      split at hk
      · rename_i hc
        cases hk
        exact ⟨s, by simp, Std.LawfulEqCmp.compare_eq_iff_eq.mp hc⟩
      · obtain ⟨x, hx, he⟩ := h.back k i hk
        exact ⟨x, grow i x hx, he⟩
    · simp [weights, sizes, weigh]

theorem bytes_toList_loop (b : ByteArray) (i : Nat) (r : List UInt8) (h : i ≤ b.size) :
    (ByteArray.toList.loop b i r).length = b.size - i + r.length := by
  unfold ByteArray.toList.loop
  split
  · rw [bytes_toList_loop b (i + 1) _ (by omega), List.length_cons]; omega
  · rw [List.length_reverse]; omega
termination_by b.size - i

theorem fn_length (s : Site) : s.fn.length = s.path.toUTF8.size := by
  unfold Site.fn ByteArray.toList
  rw [bytes_toList_loop _ 0 _ (Nat.zero_le _)]
  rfl

def record (r : Names × Array Nat × Array Nat) (s : Site) : Names × Array Nat × Array Nat :=
  (((r.1.add s.file).1.add s.fn).1, r.2.1.push (r.1.add s.file).2, r.2.2.push ((r.1.add s.file).1.add s.fn).2)

def siteRoom (l : List Site) : Nat := (l.map fun s => s.file.length + s.path.toUTF8.size + 38).sum

structure Filed (l : List Site) (r : Names × Array Nat × Array Nat) : Prop where
  kept : Kept r.1
  file : r.2.1.size = l.length
  fn : r.2.2.size = l.length
  names : ∀ (j : Nat) s, l[j]? = some s → r.1.all[r.2.1.getD j 0]? = some s.file ∧ r.1.all[r.2.2.getD j 0]? = some s.fn
  room : weights (sizes r.1) ≤ siteRoom l

theorem Filed.site {l : List Site} {r : Names × Array Nat × Array Nat} (h : Filed l r) (s : Site) :
    Filed (l ++ [s]) (record r s) := by
  obtain ⟨k1, g1, m1, w1⟩ := h.kept.add s.file
  obtain ⟨k2, g2, m2, w2⟩ := k1.add s.fn
  refine ⟨k2, by simp [record, h.file], by simp [record, h.fn], fun j x hj => ?_, ?_⟩
  · simp only [record, Array.getD_eq_getD_getElem?, Array.getElem?_push, h.file, h.fn]
    rcases Nat.lt_trichotomy j l.length with hl | rfl | hl
    · rw [List.getElem?_append_left hl] at hj
      have := h.names j x hj
      simp only [Array.getD_eq_getD_getElem?] at this
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact ⟨m2 _ _ (m1 _ _ this.1), m2 _ _ (m1 _ _ this.2)⟩
    · simp only [List.getElem?_concat_length, Option.some.injEq] at hj
      subst hj
      simp only [ite_true, Option.getD_some]
      exact ⟨m2 _ _ g1, g2⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at hj
      cases hj
  · have := h.room
    have := fn_length s
    simp only [siteRoom, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at *
    simp only [record]
    omega

theorem Filed.fold : ∀ (t l : List Site) (r : Names × Array Nat × Array Nat), Filed l r → Filed (l ++ t) (t.foldl record r)
  | [], l, r, h => by simpa using h
  | s :: t, l, r, h => by
    have := Filed.fold t _ _ (h.site s)
    rwa [List.append_assoc] at this

theorem Filed.nil : Filed [] ((⟨∅, #[]⟩ : Names), #[], #[]) :=
  ⟨⟨fun k i h => by simp at h⟩, rfl, rfl, fun j s h => by simp at h, Nat.le_refl _⟩

def stackRoom (args env : List (List UInt8)) : Nat :=
  8 * (args.length + env.length + 10) + ((args ++ env).map fun s => s.length + 1).sum + 16

theorem words_length (ws : List Nat) : (words ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    unfold words at ih ⊢
    rw [List.flatMap_cons, List.length_append, bytes_len, ih, List.length_cons]
    omega

theorem initialStack_length (sp : Nat) (args env : List (List UInt8)) : (initialStack sp args env).length ≤ stackRoom args env := by
  unfold initialStack stackRoom
  simp only [List.length_append, words_length, List.length_take, List.length_cons, List.length_nil, List.length_flatten,
    List.map_append, List.sum_append, List.map_map, List.map_cons, List.map_nil, List.length_replicate, List.sum_cons, List.sum_nil,
    Function.comp_def, Nat.zero_add]
  omega

def room (B : Tables) (args env : List (List UInt8)) : Nat :=
  dataBase + weights (B.statics.toList.map fun s => ((B.types.lay s.ty).size, (B.types.lay s.ty).align)) + siteRoom B.sites.toList +
    weights [(8 + 32 * B.sites.size, 8), (24, 8)] + weights (B.strs.toList.map fun s => (s.length, 1)) + weights [(8, 8), (0, 16)] +
    stackRoom args env

theorem make_light (B : Tables) (fns : Nat) (P : Params) (args env : List (List UInt8)) (h : room B args env ≤ 2 ^ 64) :
    (Setting.make B fns P args env).1.light B = true := by
  unfold Setting.make
  have hf := Filed.fold B.sites.toList [] _ Filed.nil
  rw [Array.foldl_toList] at hf
  unfold record at hf
  generalize hr : B.sites.foldl _ _ = r at hf ⊢
  obtain ⟨names, file, fn⟩ := r
  simp only [spread_eq]
  unfold Setting.light
  rw [Bool.and_eq_true]
  constructor
  · unfold Setting.spans
    simp only
    have hn := hf.room
    simp only [sizes, List.nil_append] at hn
    unfold room at h
    generalize h1 : (B.statics.toList.map fun s => ((B.types.lay s.ty).size, (B.types.lay s.ty).align)) = l1 at h ⊢
    generalize h2 : (names.all.toList.map fun s => (s.length, 1)) = l2 at hn ⊢
    generalize h4 : (B.strs.toList.map fun s => (s.length, 1)) = l4 at h ⊢
    have b1 := ends_le l1 dataBase
    have b2 := ends_le l2 (ends dataBase l1)
    have b3 := ends_le [(8 + 32 * B.sites.size, 8), (24, 8)] (ends (ends dataBase l1) l2)
    have b4 := ends_le l4 (ends (ends (ends dataBase l1) l2) [(8 + 32 * B.sites.size, 8), (24, 8)])
    generalize hc1 : ends dataBase l1 = c1 at *
    generalize hc2 : ends c1 l2 = c2 at *
    generalize hc3 : ends c2 [(8 + 32 * B.sites.size, 8), (24, 8)] = c3 at *
    generalize hc4 : ends c3 l4 = c4 at *
    subst h1 h2 h4
    rw [zipIdx_places (fun s : Static => max 1 (B.types.lay s.ty).size) _ _ (by simp [places_length]),
      zipIdx_places (fun s : List UInt8 => s.length) _ _ (by simp [places_length]), Array.toList_zip]
    refine rising_places _ (fun s : Static => max 1 (B.types.lay s.ty).size) (fun _ => Nat.le_refl _) _ _ 1 dataBase
      (by decide) (by omega) fun lo k1 => ?_
    refine rising_places _ (fun s : List UInt8 => s.length) (fun _ => Nat.le_max_right _ _) _ _ lo c1 (by omega) (by omega)
      fun lo k2 => ?_
    refine rising_places id Prod.fst (fun _ => Nat.le_max_right _ _) _ [(8 + 32 * B.sites.size, 8), (24, 8)] lo c2 (by omega)
      (by simp only [List.map_id]; omega) fun lo k3 => ?_
    refine rising_places _ (fun s : List UInt8 => s.length) (fun _ => Nat.le_max_right _ _) _ _ lo c3
      (by simp only [List.map_id] at k3; omega) (by omega) fun lo k4 => ?_
    have a1 := aligned_ge c4 16 (by omega)
    have a2 := aligned_le c4 16 (by omega)
    have a3 := aligned_ge (aligned c4 16 + 8 + 1) 16 (by omega)
    have a4 := aligned_le (aligned c4 16 + 8 + 1) 16 (by omega)
    have a5 := fun sp => initialStack_length sp args env
    have w : weights [(8, 8), (0, 16)] = 68 := rfl
    have e1 : aligned c4 16 % 2 ^ 64 = aligned c4 16 := Nat.mod_eq_of_lt (by omega)
    have e2 : aligned (aligned c4 16 + 8 + 1) 16 % 2 ^ 64 = aligned (aligned c4 16 + 8 + 1) 16 := Nat.mod_eq_of_lt (by omega)
    simp [places, Piece.span, rising, e1, e2]
    have a6 := a5 (aligned (aligned c4 16 + 8 + 1) 16)
    exact ⟨⟨by omega, by omega⟩, .inr ⟨by omega, by omega⟩⟩
  · unfold Setting.names?
    refine List.all_eq_true.mpr fun ⟨s, j⟩ hj => ?_
    have hj := List.mem_zipIdx_iff_getElem?.mp hj
    have hn := hf.names j s hj
    have hz : ∀ (i : Nat) x, names.all[i]? = some x →
        ((places (ends dataBase (B.statics.toList.map fun s => ((B.types.lay s.ty).size, (B.types.lay s.ty).align)))
          (names.all.toList.map fun s => (s.length, 1))).toArray.zip names.all)[i]?.map (·.2) = some x := by
      intro i x hx
      have hi := (Array.getElem?_eq_some_iff.mp hx).1
      rw [Array.getElem?_zip_eq_some (z := (_, x)) |>.mpr ⟨Array.getElem?_eq_getElem (by simpa [places_length] using hi), hx⟩]
      rfl
    simp only [hz _ _ hn.1, hz _ _ hn.2, BEq.rfl, Bool.and_self]

def params : Params := ⟨fun _ _ _ _ _ => 0, fun _ _ _ _ => none, fun _ _ _ _ => 0⟩

def home : Setting := (Setting.make tables 89 params [t "program"] []).1

def homeOf (B : Tables) (fns : Nat) (P : Params) (args env : List (List UInt8)) : Setting :=
  (fun _ : Tables => (Setting.make B fns P args env).1) tables

theorem homeOf_light (B : Tables) (fns : Nat) (P : Params) (args env : List (List UInt8)) (h : room B args env ≤ 2 ^ 64) :
    (homeOf B fns P args env).light B = true := make_light B fns P args env h

set_option maxRecDepth 100000 in
theorem tables_room : room tables [t "program"] [] ≤ 2 ^ 64 := by decide +kernel

theorem home_light : home.light tables = true := homeOf_light tables 89 params [t "program"] [] tables_room

theorem hello_init : tables.Init home.fixed (home.mem tables) := Setting.init ((Setting.light_eq _ _).symm.trans home_light)

end Ir.Hello

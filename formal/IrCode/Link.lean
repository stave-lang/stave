import IrCode.Wp
set_option autoImplicit false

namespace Ir.Code

structure EmbedMap where
  fn : Array FnId
  ty : Array Ty
  str : Array Nat := #[]
  static : Array Nat := #[]

def EmbedMap.fnAt (em : EmbedMap) (f : FnId) : FnId := em.fn.getD f f
def EmbedMap.tyAt (em : EmbedMap) (t : Ty) : Ty := em.ty.getD t t
def EmbedMap.strAt (em : EmbedMap) (i : Nat) : Nat := em.str.getD i i
def EmbedMap.staticAt (em : EmbedMap) (i : Nat) : Nat := em.static.getD i i

def EmbedMap.pullWorld (em : EmbedMap) (W : World) : World :=
  { W with
    fnAddr := fun f => W.fnAddr (em.fnAt f)
    strAddr := fun i => W.strAddr (em.strAt i)
    staticAddr := fun i => W.staticAddr (em.staticAt i) }

def elemSizeOf (T : Types) (u : Ty) : Nat :=
  match T.key u with
  | .array e _ | .slice e _ => (T.lay e).size
  | .str => 1
  | _ => (T.lay u).size

def keyMatch (S T : Types) (em : EmbedMap) (recTy : Ty → Bool) : Key → Key → Bool
  | .int s1 w1, .int s2 w2 => s1 == s2 && w1 == w2
  | .float w1, .float w2 => w1 == w2
  | .bool, .bool => true
  | .char, .char => true
  | .str, .str => true
  | .ref w1 u1, .ref w2 u2 =>
    w1 == w2 && u2 == em.tyAt u1 && S.wide u1 == T.wide u2 && S.lay u1 == T.lay u2 &&
      elemSizeOf S u1 == elemSizeOf T u2
  | .ptr w1 u1, .ptr w2 u2 =>
    w1 == w2 && u2 == em.tyAt u1 && S.wide u1 == T.wide u2 && S.lay u1 == T.lay u2 &&
      elemSizeOf S u1 == elemSizeOf T u2
  | .array u1 k1, .array u2 k2 =>
    k1 == k2 && u2 == em.tyAt u1 && S.lay u1 == T.lay u2 && recTy u1
  | .slice u1 a1, .slice u2 a2 =>
    a1 == a2 && u2 == em.tyAt u1 && S.lay u1 == T.lay u2
  | .tuple us1, .tuple us2 =>
    us2 == us1.map em.tyAt && us1.all recTy
  | .adt _ _, .adt _ _ => true
  | .fn _ _ _, .fn _ _ _ => true
  | .vec u1 k1, .vec u2 k2 => k1 == k2 && u2 == em.tyAt u1
  | .mask w1 k1, .mask w2 k2 => w1 == w2 && k1 == k2
  | _, _ => false

def typeMatchAt (S T : Types) (em : EmbedMap) : Nat → Ty → Ty → Bool
  | 0, _, _ => false
  | n + 1, t, t' =>
    let k1 := S.key t
    let k2 := T.key t'
    let recTy := fun u => typeMatchAt S T em n u (em.tyAt u)
    S.lay t == T.lay t' &&
    keyMatch S T em recTy k1 k2 &&
    match k1, k2 with
    | .adt _ _, .adt _ _ =>
      match S.shape t, T.shape t' with
      | .struct us1, .struct us2 =>
        us2 == us1.map em.tyAt && us1.all recTy
      | .enum vs1, .enum vs2 =>
        vs2 == vs1.map (List.map em.tyAt) &&
          vs1.all (fun fs => fs.all recTy) &&
          ((vs1.find? (fun fs => fs.length == 1)).isSome ||
            ((S.key 0).it == (T.key 0).it &&
             (S.key 0 == .char) == (T.key 0 == .char) &&
             (S.key 0).opaque == (T.key 0).opaque))
      | _, _ => false
    | _, _ =>
      match S.shape t, T.shape t' with
      | .struct _, .struct _ => true
      | _, _ => false

def typeMatch (S T : Types) (em : EmbedMap) (fuel : Nat) (t : Ty) : Bool :=
  typeMatchAt S T em fuel t (em.tyAt t)

private theorem all2_length {α β : Type} {p : α → β → Bool} :
    ∀ {xs : List α} {ys : List β}, all2 p xs ys = true → xs.length = ys.length
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
    simp only [all2, Bool.and_eq_true] at h
    exact congrArg Nat.succ (all2_length h.2)
  | [], _ :: _, h => by simp [all2] at h
  | _ :: _, [], h => by simp [all2] at h

private theorem all2_getElem?_some {α β : Type} {p : α → β → Bool} :
    ∀ {xs : List α} {ys : List β}, all2 p xs ys = true →
      ∀ (i : Nat) x, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ p x y = true
  | [], _, _, _, _, hx => by simp at hx
  | _ :: _, [], h, _, _, _ => by simp [all2] at h
  | x :: xs, y :: ys, h, 0, x', hx => by
    simp only [all2, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_zero] at hx ⊢
    cases hx
    exact ⟨y, rfl, h.1⟩
  | _ :: xs, _ :: ys, h, i + 1, x', hx => by
    simp only [all2, Bool.and_eq_true] at h
    simp only [List.getElem?_cons_succ] at hx ⊢
    exact all2_getElem?_some h.2 i x' hx

private theorem all2_getElem?_none {α β : Type} {p : α → β → Bool} {xs : List α} {ys : List β}
    (h : all2 p xs ys = true) {i : Nat} (hx : xs[i]? = none) : ys[i]? = none := by
  have hl : xs.length = ys.length := all2_length h
  exact List.getElem?_eq_none (hl ▸ List.getElem?_eq_none_iff.mp hx)

private theorem all2_congr {p1 p2 : Ty → Val → Bool} {f : Ty → Ty} :
    ∀ (ts : List Ty) (vs : List Val), (∀ t ∈ ts, ∀ v, p1 t v = p2 (f t) v) →
      all2 p1 ts vs = all2 p2 (ts.map f) vs
  | [], [], _ => rfl
  | [], _ :: _, _ => rfl
  | _ :: _, [], _ => rfl
  | t :: ts, v :: vs, h => by
    simp only [List.map_cons, all2]
    rw [h t (List.mem_cons_self) v,
        all2_congr ts vs (fun u hu => h u (List.mem_cons_of_mem _ hu))]

private theorem fields_congr {enc1 enc2 : Ty → Val → Cells} {f : Ty → Ty} :
    ∀ (cur : Nat) (ps : List (Ty × Nat)) (vs : List Val), (∀ p ∈ ps, ∀ v, enc1 p.1 v = enc2 (f p.1) v) →
      fields enc1 cur (ps.zip vs) = fields enc2 cur ((ps.map fun p => (f p.1, p.2)).zip vs)
  | _, [], _, _ => rfl
  | _, _ :: _, [], _ => rfl
  | cur, p :: ps, v :: vs, h => by
    simp only [List.map_cons, List.zip_cons_cons, fields]
    have hp := h p (List.mem_cons_self) v
    rw [hp, fields_congr (p.2 + (enc2 (f p.1) v).length) ps vs
      (fun q hq => h q (List.mem_cons_of_mem _ hq))]

private theorem zip_map_fst {α β γ : Type} (f : α → β) :
    ∀ (xs : List α) (ys : List γ), (xs.map f).zip ys = (xs.zip ys).map fun p => (f p.1, p.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: xs, _ :: ys => by
    simp only [List.map_cons, List.zip_cons_cons, zip_map_fst f xs ys]

private theorem mem_of_mem_zip_fst {α β : Type} :
    ∀ {xs : List α} {ys : List β} {p : α × β}, p ∈ xs.zip ys → p.1 ∈ xs
  | [], _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, p, h => by
    simp only [List.zip_cons_cons, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · exact .inl rfl
    · exact .inr (mem_of_mem_zip_fst h)

private theorem getD_map_list {α β : Type} (f : α → β) :
    ∀ (xs : List (List α)) (k : Nat), (xs.map (List.map f)).getD k [] = (xs.getD k []).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, k + 1 => getD_map_list f xs k

private theorem mem_of_mem_getD_nil {α : Type} :
    ∀ (xs : List (List α)) (k : Nat) {x : α}, x ∈ xs.getD k [] → ∃ fs ∈ xs, x ∈ fs
  | [], _, _, h => by simp at h
  | fs :: _, 0, _, h => ⟨fs, List.mem_cons_self, h⟩
  | _ :: xs, k + 1, _, h => by
    obtain ⟨fs, hm, hx⟩ := mem_of_mem_getD_nil xs k h
    exact ⟨fs, List.mem_cons_of_mem _ hm, hx⟩

private theorem getD_map_of_lt {α β : Type} (f : α → β) (da : α) (db : β) :
    ∀ (xs : List α) (i : Nat), i < xs.length → (xs.map f).getD i db = f (xs.getD i da)
  | [], _, h => by cases h
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, h => by
    simp only [List.map_cons, List.getD_cons_succ]
    exact getD_map_of_lt f da db xs i (Nat.lt_of_succ_lt_succ h)

private theorem find?_map_len1 (f : Ty → Ty) :
    ∀ (vs : List (List Ty)),
      (vs.map (List.map f)).find? (fun fs => fs.length == 1) =
        (vs.find? (fun fs => fs.length == 1)).map (List.map f)
  | [] => rfl
  | fs :: vs => by
    simp only [List.map_cons, List.find?_cons, List.length_map]
    split
    · rfl
    · exact find?_map_len1 f vs

private theorem find?_some_mem_pred {α : Type} (p : α → Bool) :
    ∀ {xs : List α} {x : α}, xs.find? p = some x → x ∈ xs ∧ p x = true
  | [], _, h => by simp at h
  | a :: xs, x, h => by
    rw [List.find?_cons] at h
    cases hp : p a with
    | true =>
      simp only [hp] at h
      cases h
      exact ⟨List.mem_cons_self, hp⟩
    | false =>
      simp only [hp] at h
      obtain ⟨hm, hpx⟩ := find?_some_mem_pred p h
      exact ⟨List.mem_cons_of_mem _ hm, hpx⟩

private theorem findIdx?_map_eq {α β : Type} (f : α → β) (p : β → Bool) (q : α → Bool)
    (hq : ∀ x, p (f x) = q x) :
    ∀ (xs : List α), (xs.map f).findIdx? p = xs.findIdx? q
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.findIdx?_cons, hq x]
    split
    · rfl
    · rw [findIdx?_map_eq f p q hq xs]

private theorem findIdx?_some_spec {α : Type} (p : α → Bool) (d : α) :
    ∀ {xs : List α} {i : Nat}, xs.findIdx? p = some i →
      i < xs.length ∧ xs.getD i d ∈ xs ∧ p (xs.getD i d) = true
  | [], _, h => by simp at h
  | a :: xs, i, h => by
    rw [List.findIdx?_cons] at h
    cases hp : p a with
    | true =>
      simp only [hp] at h
      cases h
      exact ⟨Nat.zero_lt_succ _, List.mem_cons_self, hp⟩
    | false =>
      simp only [hp] at h
      cases hf : xs.findIdx? p with
      | none => rw [hf] at h; cases h
      | some j =>
        rw [hf] at h
        cases h
        obtain ⟨hlt, hm, hpj⟩ := findIdx?_some_spec p d hf
        exact ⟨Nat.succ_lt_succ hlt, by simp only [List.getD_cons_succ, List.mem_cons]; exact .inr hm, hpj⟩

private theorem findIdx?_eq_none_of_find?_eq_none {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, xs.find? p = none → xs.findIdx? p = none
  | [], _ => rfl
  | a :: xs, h => by
    rw [List.find?_cons] at h
    rw [List.findIdx?_cons]
    cases hp : p a with
    | true => simp only [hp] at h; cases h
    | false =>
      simp only [hp] at h
      simp only [findIdx?_eq_none_of_find?_eq_none p h]
      rfl

private theorem find?_eq_none_of_findIdx?_eq_none {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, xs.findIdx? p = none → xs.find? p = none
  | [], _ => rfl
  | a :: xs, h => by
    rw [List.findIdx?_cons] at h
    rw [List.find?_cons]
    cases hp : p a with
    | true => simp only [hp] at h; cases h
    | false =>
      simp only [hp] at h
      cases hf : xs.findIdx? p with
      | none => simp only [find?_eq_none_of_findIdx?_eq_none p hf]
      | some j => rw [hf] at h; cases h

private theorem keyMatch_it {S T : Types} {em : EmbedMap} {recTy : Ty → Bool} {k1 k2 : Key}
    (hk : keyMatch S T em recTy k1 k2 = true) : k1.it = k2.it := by
  cases k1 <;> cases k2 <;> simp only [keyMatch, Bool.and_eq_true, beq_iff_eq] at hk <;> try contradiction
  all_goals first | rfl | (rcases hk with ⟨rfl, rfl⟩; rfl)

private theorem keyMatch_isInt {S T : Types} {em : EmbedMap} {recTy : Ty → Bool} {k1 k2 : Key}
    (hk : keyMatch S T em recTy k1 k2 = true) : k1.isInt = k2.isInt := by
  cases k1 <;> cases k2 <;> simp only [keyMatch] at hk <;> try contradiction
  all_goals rfl

private theorem keyMatch_opaque {S T : Types} {em : EmbedMap} {recTy : Ty → Bool} {k1 k2 : Key}
    (hk : keyMatch S T em recTy k1 k2 = true) : k1.opaque = k2.opaque := by
  cases k1 <;> cases k2 <;> simp only [keyMatch] at hk <;> try contradiction
  all_goals rfl

private theorem keyMatch_val {S T : Types} {em : EmbedMap} {recTy : Ty → Bool} {k1 k2 : Key}
    (hk : keyMatch S T em recTy k1 k2 = true) (z : Int) : k1.val z = k2.val z := by
  cases k1 <;> cases k2 <;> simp only [keyMatch] at hk <;> try contradiction
  all_goals rfl

private theorem keyMatch_isChar {S T : Types} {em : EmbedMap} {recTy : Ty → Bool} {k1 k2 : Key}
    (hk : keyMatch S T em recTy k1 k2 = true) : (k1 == .char) = (k2 == .char) := by
  cases k1 <;> cases k2 <;> simp only [keyMatch] at hk <;> try contradiction
  all_goals rfl

private theorem typeMatchAt_lay {S T : Types} {em : EmbedMap} {fuel : Nat} {t t' : Ty}
    (h : typeMatchAt S T em fuel t t' = true) : S.lay t = T.lay t' := by
  cases fuel with
  | zero => simp [typeMatchAt] at h
  | succ n =>
    simp only [typeMatchAt, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1

private theorem typeMatchAt_key {S T : Types} {em : EmbedMap} {n : Nat} {t t' : Ty}
    (h : typeMatchAt S T em (n + 1) t t' = true) :
    keyMatch S T em (fun u => typeMatchAt S T em n u (em.tyAt u)) (S.key t) (T.key t') = true := by
  simp only [typeMatchAt, Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

private theorem typeMatchAt_elem {S T : Types} {em : EmbedMap} {fuel : Nat} {t t' : Ty}
    (h : typeMatchAt S T em fuel t t' = true) : S.elem t = T.elem t' := by
  cases fuel with
  | zero => simp [typeMatchAt] at h
  | succ n =>
    have hlay := typeMatchAt_lay h
    have hk := typeMatchAt_key h
    unfold Types.elem Types.pointee
    cases hk1 : S.key t <;> cases hk2 : T.key t' <;>
      simp only [hk1, hk2, keyMatch, Bool.and_eq_true, beq_iff_eq] at hk ⊢ <;> try contradiction
    all_goals first
      | rfl
      | exact hk.2
      | exact congrArg Lay.size hlay
      | exact congrArg Lay.size hk.1.2
      | exact congrArg Lay.size hk.2

private theorem typeMatchAt_offset {S T : Types} {em : EmbedMap} {fuel : Nat} {t t' : Ty}
    (h : typeMatchAt S T em fuel t t' = true) (v f : Nat) : S.offset t v f = T.offset t' v f := by
  cases fuel with
  | zero => simp [typeMatchAt] at h
  | succ n =>
    have hlay := typeMatchAt_lay h
    have hk := typeMatchAt_key h
    have hpl : S.lay (S.pointee t) = T.lay (T.pointee t') := by
      unfold Types.pointee
      cases hk1 : S.key t <;> cases hk2 : T.key t' <;>
        simp only [hk1, hk2, keyMatch, Bool.and_eq_true, beq_iff_eq] at hk ⊢ <;> try contradiction
      all_goals first | exact hlay | exact hk.1.2
    unfold Types.offset
    rw [hpl]

private theorem typeMatchAt_adt {S T : Types} {em : EmbedMap} {n : Nat} {t t' : Ty}
    (h : typeMatchAt S T em (n + 1) t t' = true)
    {d1 d2 : Nat} {a1 a2 : List GArg} (hk1 : S.key t = .adt d1 a1) (hk2 : T.key t' = .adt d2 a2) :
    match S.shape t, T.shape t' with
    | .struct us1, .struct us2 =>
      us2 = us1.map em.tyAt ∧ us1.all (fun u => typeMatchAt S T em n u (em.tyAt u)) = true
    | .enum vs1, .enum vs2 =>
      vs2 = vs1.map (List.map em.tyAt) ∧
      vs1.all (fun fs => fs.all (fun u => typeMatchAt S T em n u (em.tyAt u))) = true ∧
      ((vs1.find? (fun fs => fs.length == 1)).isSome = true ∨
        ((S.key 0).it = (T.key 0).it ∧
         (S.key 0 == .char) = (T.key 0 == .char) ∧
         (S.key 0).opaque = (T.key 0).opaque))
    | _, _ => False := by
  simp only [typeMatchAt, Bool.and_eq_true, beq_iff_eq] at h
  have hs := h.2
  rw [hk1, hk2] at hs
  dsimp only at hs
  cases hs1 : S.shape t <;> cases hs2 : T.shape t' <;>
    simp only [hs1, hs2, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hs ⊢
  · exact hs
  · cases hs
  · cases hs
  · exact ⟨hs.1.1, hs.1.2, hs.2.elim Or.inl fun r => Or.inr ⟨r.1.1, r.1.2, r.2⟩⟩

private theorem typeMatchAt_shape {S T : Types} {em : EmbedMap} {n : Nat} {t t' : Ty}
    (h : typeMatchAt S T em (n + 1) t t' = true) :
    match S.shape t, T.shape t' with
    | .struct _, .struct _ => True
    | .enum vs1, .enum vs2 =>
      vs2 = vs1.map (List.map em.tyAt) ∧
      vs1.all (fun fs => fs.all (fun u => typeMatchAt S T em n u (em.tyAt u))) = true ∧
      ((vs1.find? (fun fs => fs.length == 1)).isSome = true ∨
        ((S.key 0).it = (T.key 0).it ∧
         (S.key 0 == .char) = (T.key 0 == .char) ∧
         (S.key 0).opaque = (T.key 0).opaque))
    | _, _ => False := by
  have hk := typeMatchAt_key h
  simp only [typeMatchAt, Bool.and_eq_true, beq_iff_eq] at h
  have hs := h.2
  cases hk1 : S.key t <;> cases hk2 : T.key t' <;>
    simp only [hk1, hk2, keyMatch] at hk hs <;> try contradiction
  all_goals (
    try dsimp only at hs
    cases hs1 : S.shape t <;> cases hs2 : T.shape t' <;>
      simp only [hs1, hs2, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hs ⊢
    all_goals first
      | contradiction
      | trivial
      | exact ⟨hs.1.1, hs.1.2, hs.2.elim Or.inl fun r => Or.inr ⟨r.1.1, r.1.2, r.2⟩⟩)

private theorem typeMatchAt_option {S T : Types} {em : EmbedMap} {fuel : Nat} {t t' : Ty}
    (h : typeMatchAt S T em fuel t t' = true) (z : Option Int) : S.option t z = T.option t' z := by
  cases fuel with
  | zero => simp [typeMatchAt] at h
  | succ n =>
    have hadt := typeMatchAt_shape h
    unfold Types.option
    cases hs1 : S.shape t with
    | struct us1 =>
      cases hs2 : T.shape t' with
      | struct us2 => rfl
      | enum vs2 => simp only [hs1, hs2] at hadt
    | enum vs1 =>
      cases hs2 : T.shape t' with
      | struct us2 => simp only [hs1, hs2] at hadt
      | enum vs2 =>
        simp only [hs1, hs2] at hadt
        obtain ⟨rfl, hall, _⟩ := hadt
        dsimp only
        cases z with
        | none =>
          have hf := findIdx?_map_eq (List.map em.tyAt) (·.isEmpty) (·.isEmpty)
            (fun fs => by cases fs <;> rfl) vs1
          rw [hf]
        | some z =>
          have hf := findIdx?_map_eq (List.map em.tyAt) (fun fs => fs.length == 1) (fun fs => fs.length == 1)
            (fun fs => by simp [List.length_map]) vs1
          rw [hf]
          cases hfi : vs1.findIdx? (fun fs => fs.length == 1) with
          | none => rfl
          | some i =>
            obtain ⟨_, hmem, hlen⟩ := findIdx?_some_spec (fun fs => fs.length == 1) [] hfi
            have hfs : vs1.getD i [] = [(vs1.getD i []).headD 0] := by
              cases hget : vs1.getD i [] with
              | nil => rw [hget] at hlen; simp at hlen
              | cons u rest =>
                cases rest with
                | nil => rfl
                | cons _ _ => rw [hget] at hlen; simp at hlen
            have hgd : (vs1.map (List.map em.tyAt)).getD i [] = [em.tyAt ((vs1.getD i []).headD 0)] := by
              rw [getD_map_list em.tyAt vs1 i, hfs]; rfl
            dsimp only
            rw [hgd]
            have hfs_all := List.all_eq_true.mp hall _ hmem
            have hu_mem : (vs1.getD i []).headD 0 ∈ vs1.getD i [] := by
              rw [hfs]; simp only [List.mem_cons]; exact .inl rfl
            have htu := List.all_eq_true.mp hfs_all _ hu_mem
            cases n with
            | zero => simp [typeMatchAt] at htu
            | succ m =>
              rw [keyMatch_val (typeMatchAt_key htu) z]
              rfl

private theorem typeMatchAt_part_props {S T : Types} {em : EmbedMap} {fuel : Nat} {t t' : Ty}
    (h : typeMatchAt S T em fuel t t' = true) :
    (S.part t).it = (T.part t').it ∧ (S.part t == .char) = (T.part t' == .char) ∧
      (S.part t).opaque = (T.part t').opaque := by
  cases fuel with
  | zero => simp [typeMatchAt] at h
  | succ n =>
    have hadt := typeMatchAt_shape h
    unfold Types.part
    cases hs1 : S.shape t with
    | struct us1 =>
      cases hs2 : T.shape t' with
      | struct us2 => exact ⟨rfl, rfl, rfl⟩
      | enum vs2 => simp only [hs1, hs2] at hadt
    | enum vs1 =>
      cases hs2 : T.shape t' with
      | struct us2 => simp only [hs1, hs2] at hadt
      | enum vs2 =>
        simp only [hs1, hs2] at hadt
        obtain ⟨rfl, hall, hfb⟩ := hadt
        dsimp only
        rw [find?_map_len1 em.tyAt vs1]
        cases hfp : vs1.find? (fun fs => fs.length == 1) with
        | none =>
          rcases hfb with hsome | h0
          · rw [hfp] at hsome; cases hsome
          · exact h0
        | some fs =>
          obtain ⟨hmem, hlen⟩ := find?_some_mem_pred (fun (fs : List Ty) => fs.length == 1) hfp
          have hfs : fs = [fs.headD 0] := by
            cases fs with
            | nil => simp at hlen
            | cons u rest =>
              cases rest with
              | nil => rfl
              | cons _ _ => simp at hlen
          have hhead_mem : fs.headD 0 ∈ fs := by
            rw [hfs]; simp only [List.mem_cons]; exact .inl rfl
          have hfs_all := List.all_eq_true.mp hall _ hmem
          have htu := List.all_eq_true.mp hfs_all _ hhead_mem
          dsimp only [Option.map, Option.getD]
          rw [hfs]
          dsimp only [List.map_cons, List.map_nil, List.headD]
          cases n with
          | zero => simp [typeMatchAt] at htu
          | succ m =>
            have hku := typeMatchAt_key htu
            exact ⟨keyMatch_it hku, keyMatch_isChar hku, keyMatch_opaque hku⟩

private theorem typeMatchAt_payload {S T : Types} {em : EmbedMap} {fuel : Nat} {t t' : Ty}
    (h : typeMatchAt S T em fuel t t' = true) : S.payload t = T.payload t' :=
  (typeMatchAt_part_props h).1

private theorem typeMatchAt_decode :
    ∀ (fuel : Nat) {S T : Types} {em : EmbedMap} {t t' : Ty} {k1 k2 : Nat} (r : Raw) (o : Nat),
      typeMatchAt S T em fuel t t' = true → fuel ≤ k1 → fuel ≤ k2 →
      S.decode k1 t r o = T.decode k2 t' r o
  | 0, _, _, _, _, _, _, _, _, _, h, _, _ => by simp [typeMatchAt] at h
  | n + 1, S, T, em, t, t', k1, k2, r, o, h, hk1, hk2 => by
    cases k1 with
    | zero => omega
    | succ n1 =>
      cases k2 with
      | zero => omega
      | succ n2 =>
        have hn1 : n ≤ n1 := Nat.le_of_succ_le_succ hk1
        have hn2 : n ≤ n2 := Nat.le_of_succ_le_succ hk2
        have hlay := typeMatchAt_lay h
        have hk := typeMatchAt_key h
        unfold Types.decode
        cases hks1 : S.key t <;> cases hks2 : T.key t' <;>
          simp only [hks1, hks2, keyMatch, Bool.and_eq_true, beq_iff_eq] at hk <;> try contradiction
        · rcases hk with ⟨rfl, rfl⟩; simp
        · subst hk; simp
        · simp
        · simp
        · simp
        · simp [hk.1.1.2]
        · simp [hk.1.1.2]
        · rcases hk with ⟨⟨⟨rfl, rfl⟩, hlu⟩, htu⟩
          simp only
          congr 1
          apply List.map_congr_left
          intro i _
          rw [hlu]
          exact typeMatchAt_decode n r _ htu hn1 hn2
        · simp
        · rcases hk with ⟨rfl, hall⟩
          simp only [hlay]
          congr 1
          rw [zip_map_fst em.tyAt, List.map_map]
          apply List.map_congr_left
          intro p hp
          have htu := List.all_eq_true.mp hall p.1 (mem_of_mem_zip_fst hp)
          exact typeMatchAt_decode n r _ htu hn1 hn2
        · have hadt := typeMatchAt_adt h hks1 hks2
          simp only [hlay]
          cases hs1 : S.shape t <;> cases hs2 : T.shape t' <;>
            simp only [hs1, hs2] at hadt ⊢
          · obtain ⟨rfl, hall⟩ := hadt
            congr 1
            rw [zip_map_fst em.tyAt, List.map_map]
            apply List.map_congr_left
            intro p hp
            have htu := List.all_eq_true.mp hall p.1 (mem_of_mem_zip_fst hp)
            exact typeMatchAt_decode n r _ htu hn1 hn2
          · obtain ⟨rfl, hall, _⟩ := hadt
            congr 1
            rw [getD_map_list em.tyAt, zip_map_fst em.tyAt, List.map_map]
            apply List.map_congr_left
            intro p hp
            obtain ⟨fs, hfs, hpf⟩ := mem_of_mem_getD_nil _ _ (mem_of_mem_zip_fst hp)
            have htu := List.all_eq_true.mp (List.all_eq_true.mp hall fs hfs) p.1 hpf
            exact typeMatchAt_decode n r _ htu hn1 hn2
        · simp
        · simp [hlay]
        · rcases hk with ⟨rfl, rfl⟩; simp [hlay]

private theorem typeMatchAt_encode :
    ∀ (fuel : Nat) {S T : Types} {em : EmbedMap} {t t' : Ty} {k1 k2 : Nat} (v : Val),
      typeMatchAt S T em fuel t t' = true → fuel ≤ k1 → fuel ≤ k2 →
      S.encode k1 t v = T.encode k2 t' v
  | 0, _, _, _, _, _, _, _, _, h, _, _ => by simp [typeMatchAt] at h
  | n + 1, S, T, em, t, t', k1, k2, v, h, hk1, hk2 => by
    cases k1 with
    | zero => omega
    | succ n1 =>
      cases k2 with
      | zero => omega
      | succ n2 =>
        have hn1 : n ≤ n1 := Nat.le_of_succ_le_succ hk1
        have hn2 : n ≤ n2 := Nat.le_of_succ_le_succ hk2
        have hlay := typeMatchAt_lay h
        have hk := typeMatchAt_key h
        unfold Types.encode
        dsimp only
        rw [hlay]
        apply congrArg (fit (T.lay t').size)
        cases hks1 : S.key t <;> cases hks2 : T.key t' <;>
          simp only [hks1, hks2, keyMatch, Bool.and_eq_true, beq_iff_eq] at hk <;> try contradiction
        · rcases hk with ⟨rfl, rfl⟩; cases v <;> rfl
        · subst hk; cases v <;> rfl
        · cases v <;> rfl
        · cases v <;> rfl
        · cases v <;> rfl
        · simp only [hk.1.1.2]
        · simp only [hk.1.1.2]
        · rcases hk with ⟨⟨⟨rfl, rfl⟩, _⟩, htu⟩
          cases v with
          | agg vs =>
            dsimp only
            congr 1
            funext x
            exact typeMatchAt_encode n x htu hn1 hn2
          | _ => rfl
        · cases v <;> rfl
        · rcases hk with ⟨rfl, hall⟩
          cases v with
          | agg vs =>
            dsimp only
            rw [zip_map_fst em.tyAt]
            exact fields_congr 0 _ vs fun p hp w =>
              typeMatchAt_encode n w (List.all_eq_true.mp hall p.1 (mem_of_mem_zip_fst hp)) hn1 hn2
          | _ => rfl
        · have hadt := typeMatchAt_adt h hks1 hks2
          cases v with
          | agg vs =>
            cases hs1 : S.shape t <;> cases hs2 : T.shape t' <;>
              simp only [hs1, hs2] at hadt ⊢
            · obtain ⟨rfl, hall⟩ := hadt
              rw [zip_map_fst em.tyAt]
              exact fields_congr 0 _ vs fun p hp w =>
                typeMatchAt_encode n w (List.all_eq_true.mp hall p.1 (mem_of_mem_zip_fst hp)) hn1 hn2
          | enm k vs =>
            cases hs1 : S.shape t <;> cases hs2 : T.shape t' <;>
              simp only [hs1, hs2] at hadt ⊢
            · obtain ⟨rfl, hall, _⟩ := hadt
              congr 1
              rw [getD_map_list em.tyAt, zip_map_fst em.tyAt]
              refine fields_congr 4 _ vs fun p hp w => ?_
              obtain ⟨fs, hfs, hpf⟩ := mem_of_mem_getD_nil _ _ (mem_of_mem_zip_fst hp)
              exact typeMatchAt_encode n w (List.all_eq_true.mp (List.all_eq_true.mp hall fs hfs) p.1 hpf) hn1 hn2
          | _ => rfl
        · cases v <;> rfl
        · cases v <;> rfl
        · cases v <;> rfl

private theorem typeMatchAt_has :
    ∀ (fuel : Nat) {S T : Types} {em : EmbedMap} {t t' : Ty} {k1 k2 : Nat} (v : Val),
      typeMatchAt S T em fuel t t' = true → fuel ≤ k1 → fuel ≤ k2 →
      S.has k1 t v = T.has k2 t' v
  | 0, _, _, _, _, _, _, _, _, h, _, _ => by simp [typeMatchAt] at h
  | n + 1, S, T, em, t, t', k1, k2, v, h, hk1, hk2 => by
    cases k1 with
    | zero => omega
    | succ n1 =>
      cases k2 with
      | zero => omega
      | succ n2 =>
        have hn1 : n ≤ n1 := Nat.le_of_succ_le_succ hk1
        have hn2 : n ≤ n2 := Nat.le_of_succ_le_succ hk2
        have hlay := typeMatchAt_lay h
        have hk := typeMatchAt_key h
        unfold Types.has
        cases hks1 : S.key t <;> cases hks2 : T.key t' <;>
          simp only [hks1, hks2, keyMatch, Bool.and_eq_true, beq_iff_eq] at hk <;> try contradiction
        · rcases hk with ⟨rfl, rfl⟩; cases v <;> rfl
        · subst hk; cases v <;> rfl
        · cases v <;> rfl
        · cases v <;> rfl
        · cases v <;> rfl
        · cases v <;> simp only [hk.1.1.2]
        · cases v <;> simp only [hk.1.1.2]
        · rename_i u1 k1 u2 k2
          rcases hk with ⟨⟨⟨rfl, rfl⟩, _⟩, htu⟩
          cases v with
          | agg vs =>
            dsimp only
            rw [show S.has n1 u1 = T.has n2 (em.tyAt u1) from funext fun x => typeMatchAt_has n x htu hn1 hn2]
          | _ => rfl
        · cases v <;> rfl
        · rcases hk with ⟨rfl, hall⟩
          cases v with
          | agg vs =>
            exact all2_congr _ vs fun u hu w =>
              typeMatchAt_has n w (List.all_eq_true.mp hall u hu) hn1 hn2
          | _ => rfl
        · have hadt := typeMatchAt_adt h hks1 hks2
          cases v with
          | agg vs =>
            cases hs1 : S.shape t <;> cases hs2 : T.shape t' <;>
              simp only [hs1, hs2] at hadt ⊢
            · obtain ⟨rfl, hall⟩ := hadt
              exact all2_congr _ vs fun u hu w =>
                typeMatchAt_has n w (List.all_eq_true.mp hall u hu) hn1 hn2
          | enm k vs =>
            cases hs1 : S.shape t <;> cases hs2 : T.shape t' <;>
              simp only [hs1, hs2] at hadt ⊢
            · obtain ⟨rfl, hall, _⟩ := hadt
              rw [getD_map_list em.tyAt]
              congr 1
              refine all2_congr _ vs fun u hu w => ?_
              obtain ⟨fs, hfs, huf⟩ := mem_of_mem_getD_nil _ _ hu
              exact typeMatchAt_has n w (List.all_eq_true.mp (List.all_eq_true.mp hall fs hfs) u huf) hn1 hn2
          | _ => rfl
        · cases v <;> rfl
        · cases v <;> simp only [hlay]
        · rcases hk with ⟨rfl, rfl⟩; cases v <;> simp only [hlay]

private theorem typeMatchAt_load {S T : Types} {em : EmbedMap} {fuel : Nat} {t t' : Ty}
    (h : typeMatchAt S T em fuel t t' = true) (hs : fuel ≤ S.depth) (ht : fuel ≤ T.depth) :
    S.load t = T.load t' :=
  funext fun r => typeMatchAt_decode fuel r 0 h hs ht

private theorem typeMatchAt_store {S T : Types} {em : EmbedMap} {fuel : Nat} {t t' : Ty}
    (h : typeMatchAt S T em fuel t t' = true) (hs : fuel ≤ S.depth) (ht : fuel ≤ T.depth) :
    S.store t = T.store t' :=
  funext fun v => typeMatchAt_encode fuel v h hs ht

private theorem takes_congr {S T : Types} {em : EmbedMap} {fuel : Nat}
    (hs : fuel ≤ S.depth) (ht : fuel ≤ T.depth) :
    ∀ (ps : List Ty) (as : List Val), ps.all (typeMatch S T em fuel) = true →
      takes S ps as = takes T (ps.map em.tyAt) as
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, v :: vs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [List.map_cons, takes]
    rw [typeMatchAt_has fuel v h.1 hs ht, takes_congr hs ht ps vs h.2]

def opndMap (em : EmbedMap) : Opnd → Opnd
  | .val v => .val v
  | .int z t => .int z (t.map em.tyAt)
  | .float w n => .float w n
  | .str s => .str (em.strAt s)
  | .fn f => .fn (em.fnAt f)
  | .ty t => .ty (em.tyAt t)

def opndMatch (S T : Module) (em : EmbedMap) (fuel : Nat) (o1 o2 : Opnd) : Bool :=
  o2 == opndMap em o1 &&
  match o1 with
  | .int _ (some t) => typeMatch S.tab.types T.tab.types em fuel t
  | .str s => (S.tab.strs.getD s []).length == (T.tab.strs.getD (em.strAt s) []).length
  | _ => true

def opMatch (S T : Module) (em : EmbedMap) : Op → Op → Bool
  | .arith o1, .arith o2 => o1 == o2
  | .total o1, .total o2 => o1 == o2
  | .cast c1, .cast c2 => c1 == c2
  | .select, .select => true
  | .make, .make => true
  | .get, .get => true
  | .set, .set => true
  | .enumMake v1, .enumMake v2 => v1 == v2
  | .enumTag, .enumTag => true
  | .enumGet v1 f1, .enumGet v2 f2 => v1 == v2 && f1 == f2
  | .slot, .slot => true
  | .load, .load => true
  | .store, .store => true
  | .storeStream, .storeStream => true
  | .fenceStream, .fenceStream => true
  | .prefetch n1, .prefetch n2 => n1 == n2
  | .addrField i1, .addrField i2 => i1 == i2
  | .addrEnumField v1 f1, .addrEnumField v2 f2 => v1 == v2 && f1 == f2
  | .addrElem, .addrElem => true
  | .sliceMake, .sliceMake => true
  | .sliceLen, .sliceLen => true
  | .slicePtr, .slicePtr => true
  | .checkBounds, .checkBounds => true
  | .panic k1, .panic k2 => k1 == k2
  | .fnMake f1, .fnMake f2 => f2 == em.fnAt f1
  | .call f1, .call f2 => f2 == em.fnAt f1
  | .staticAddr i1, .staticAddr i2 => i2 == em.staticAt i1
  | .table t1, .table t2 => t1 == t2
  | .axis a1, .axis a2 => a1 == a2
  | .threadBlock, .threadBlock => S.tab.selfThread == T.tab.selfThread
  | .setThreadBlock, .setThreadBlock => true
  | .copyBytes, .copyBytes => true
  | .fillBytes, .fillBytes => true
  | _, _ => false

def optTyMatch (S T : Types) (em : EmbedMap) (fuel : Nat) : Option Ty → Option Ty → Bool
  | none, none => true
  | some t, some t' => t' == em.tyAt t && typeMatch S T em fuel t
  | _, _ => false

def opNeedsTy : Op → Bool
  | .arith _ | .total _ | .cast _ | .enumGet _ _ | .load | .table _ | .axis _ | .threadBlock => true
  | _ => false

def opNeedsArgTy : Op → Bool
  | .total .mulWide | .store | .storeStream | .addrField _ | .addrEnumField _ _ | .addrElem => true
  | _ => false

def opNeedsPointee : Op → Bool
  | .store | .storeStream => true
  | _ => false

def instMatch (S T : Module) (em : EmbedMap) (fuel : Nat) (i1 i2 : Inst) : Bool :=
  let ST := S.tab.types
  let TT := T.tab.types
  let ks1 := i1.tys.map fun u => match u with | some u => ST.key u | none => .int true .w64
  let ks2 := i2.tys.map fun u => match u with | some u => TT.key u | none => .int true .w64
  let t1 := i1.ty.getD 0
  let t2 := i2.ty.getD 0
  let ta1 := (i1.tys.getD 0 none).getD 0
  let ta2 := (i2.tys.getD 0 none).getD 0
  i1.res == i2.res &&
  opMatch S T em i1.op i2.op &&
  optTyMatch ST TT em fuel i1.ty i2.ty &&
  all2 (optTyMatch ST TT em fuel) i1.tys i2.tys &&
  all2 (opndMatch S T em fuel) i1.args i2.args &&
  (!opNeedsTy i1.op || typeMatchAt ST TT em fuel t1 t2) &&
  (!opNeedsArgTy i1.op || typeMatchAt ST TT em fuel ta1 ta2) &&
  (!opNeedsPointee i1.op || typeMatchAt ST TT em fuel (ST.pointee ta1) (TT.pointee ta2)) &&
  (i1.op != .slot || ST.lay (ST.pointee t1) == TT.lay (TT.pointee t2)) &&
  !ST.param i1.op t1 ks1 &&
  !TT.param i2.op t2 ks2 &&
  (i1.site.isSome || i2.site.isNone)

def targetMatch (S T : Module) (em : EmbedMap) (fuel : Nat) (t1 t2 : Target) : Bool :=
  t1.blk == t2.blk && all2 (opndMatch S T em fuel) t1.args t2.args

def termMatch (S T : Module) (em : EmbedMap) (fuel : Nat) : Term → Term → Bool
  | .br t1, .br t2 => targetMatch S T em fuel t1 t2
  | .cbr c1 t1 f1, .cbr c2 t2 f2 =>
    opndMatch S T em fuel c1 c2 && targetMatch S T em fuel t1 t2 && targetMatch S T em fuel f1 f2
  | .switch c1 cs1 d1, .switch c2 cs2 d2 =>
    opndMatch S T em fuel c1 c2 &&
      all2 (fun p1 p2 => p1.1 == p2.1 && targetMatch S T em fuel p1.2 p2.2) cs1 cs2 &&
      targetMatch S T em fuel d1 d2
  | .ret o1, .ret o2 =>
    match o1, o2 with
    | none, none => true
    | some a, some b => opndMatch S T em fuel a b
    | _, _ => false
  | .unreachable, .unreachable => true
  | _, _ => false

def blockMatch (S T : Module) (em : EmbedMap) (fuel : Nat) (b1 b2 : Block) : Bool :=
  b2.params == b1.params.map (fun p => (p.1, em.tyAt p.2)) &&
  b1.insts.size == b2.insts.size &&
  all2 (instMatch S T em fuel) b1.insts.toList b2.insts.toList &&
  termMatch S T em fuel b1.term b2.term

def fnCheck (S T : Module) (em : EmbedMap) (fuel : Nat) (f : FnId) : Bool :=
  match S.fn? f with
  | none => true
  | some g =>
    match T.fn? (em.fnAt f) with
    | none => false
    | some g' =>
      g'.head.params == g.head.params.map em.tyAt &&
      g'.head.ret == g.head.ret.map em.tyAt &&
      g.head.params.all (typeMatch S.tab.types T.tab.types em fuel) &&
      match g.body, g'.body with
      | some bs, some bs' =>
        bs.size == bs'.size &&
        all2 (blockMatch S T em fuel) bs.toList bs'.toList
      | _, _ => false

def Fn.callees (x : Fn) : List FnId :=
  (x.body.getD #[]).toList.flatMap fun b => b.insts.toList.filterMap fun i =>
    match i.op with
    | .call g => some g
    | _ => none

def calleesOf (S : Module) (f : FnId) : List FnId := ((S.fn? f).map Fn.callees).getD []

def Embed.grow (S : Module) : Nat → List FnId → List FnId → List FnId
  | 0, _, seen => seen
  | n + 1, new, seen =>
    match ((new.flatMap (calleesOf S)).filter fun g => !seen.contains g).eraseDups with
    | [] => seen
    | next => Embed.grow S n next (seen ++ next)

def Embed.reach (S : Module) (roots : List FnId) : List FnId := Embed.grow S S.fns.size roots roots

def Embed.check (S T : Module) (em : EmbedMap) (fs : List FnId)
    (fuel : Nat := min S.tab.types.depth T.tab.types.depth) : Bool :=
  decide (fuel ≤ S.tab.types.depth) &&
  decide (fuel ≤ T.tab.types.depth) &&
  fs.all (fun f => fnCheck S T em fuel f && (calleesOf S f).all fs.contains)

private theorem Embed.check_spec {S T : Module} {em : EmbedMap} {fs : List FnId} {fuel : Nat}
    (hok : Embed.check S T em fs fuel = true) :
    fuel ≤ S.tab.types.depth ∧ fuel ≤ T.tab.types.depth ∧
    ∀ f ∈ fs, fnCheck S T em fuel f = true ∧ ∀ g ∈ calleesOf S f, g ∈ fs := by
  unfold Embed.check at hok
  simp only [Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, List.contains_iff_mem] at hok
  exact ⟨hok.1.1, hok.1.2, hok.2⟩

private theorem block?_fn? {M : Module} {f : FnId} {b : Bid} {x : Block} (h : M.block? f b = some x) :
    ∃ g bs, M.fn? f = some g ∧ g.body = some bs ∧ bs[b]? = some x := by
  unfold Module.block? Module.body? at h
  cases hf : M.fn? f with
  | none => rw [hf] at h; cases h
  | some g =>
    rw [hf] at h
    cases hbd : g.body with
    | none => simp [hbd] at h
    | some bs =>
      simp [hbd] at h
      exact ⟨g, bs, rfl, hbd, h⟩

private theorem mem_calleesOf {M : Module} {f g : FnId} {b : Bid} {x : Block} {p : Nat} {i : Inst}
    (hb : M.block? f b = some x) (hi : x.insts[p]? = some i) (ho : i.op = .call g) : g ∈ calleesOf M f := by
  obtain ⟨y, bs, hf, hbd, hget⟩ := block?_fn? hb
  simp only [calleesOf, hf, Option.map_some, Option.getD_some, Fn.callees, hbd, List.mem_flatMap, List.mem_filterMap]
  refine ⟨x, ?_, i, ?_, by rw [ho]⟩
  · rw [← Array.getElem?_toList] at hget
    exact List.mem_of_getElem? hget
  · rw [← Array.getElem?_toList] at hi
    exact List.mem_of_getElem? hi

private theorem fnCheck_spec {S T : Module} {em : EmbedMap} {fuel : Nat} {f : FnId} {g : Fn}
    (hc : fnCheck S T em fuel f = true) (hf : S.fn? f = some g) :
    ∃ g' bs bs', T.fn? (em.fnAt f) = some g' ∧
      g'.head.params = g.head.params.map em.tyAt ∧
      g'.head.ret = g.head.ret.map em.tyAt ∧
      g.head.params.all (typeMatch S.tab.types T.tab.types em fuel) = true ∧
      g.body = some bs ∧ g'.body = some bs' ∧
      bs.size = bs'.size ∧
      all2 (blockMatch S T em fuel) bs.toList bs'.toList = true := by
  unfold fnCheck at hc
  rw [hf] at hc
  cases hg' : T.fn? (em.fnAt f) with
  | none => rw [hg'] at hc; cases hc
  | some g' =>
    rw [hg'] at hc
    dsimp only at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨hp, hr⟩, hall⟩, hb⟩ := hc
    cases hb1 : g.body with
    | none => rw [hb1] at hb; cases hb
    | some bs =>
      cases hb2 : g'.body with
      | none => rw [hb1, hb2] at hb; cases hb
      | some bs' =>
        rw [hb1, hb2] at hb
        simp only [Bool.and_eq_true, beq_iff_eq] at hb
        exact ⟨g', bs, bs', rfl, hp, hr, hall, rfl, hb2, hb.1, hb.2⟩

private theorem opnd_eq {S T : Module} {em : EmbedMap} {fuel : Nat} (W : World) (e : Env)
    {o1 o2 : Opnd} (h : opndMatch S T em fuel o1 o2 = true) :
    opnd (em.pullWorld W).toFixed S.tab e o1 = opnd W.toFixed T.tab e o2 := by
  unfold opndMatch at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, hrest⟩ := h
  cases o1 with
  | val v => rfl
  | int z t =>
    cases t with
    | none => rfl
    | some u =>
      cases fuel with
      | zero => simp [typeMatch, typeMatchAt] at hrest
      | succ n =>
        simp only [opndMap, Option.map_some, opnd]
        exact keyMatch_val (typeMatchAt_key hrest) z
  | float w n => rfl
  | str s =>
    dsimp only at hrest
    simp only [opndMap, opnd, EmbedMap.pullWorld]
    rw [beq_iff_eq.mp hrest]
  | fn f => rfl
  | ty t => rfl

private theorem opnds_eq {S T : Module} {em : EmbedMap} {fuel : Nat} (W : World) (e : Env) :
    ∀ {os1 os2 : List Opnd}, all2 (opndMatch S T em fuel) os1 os2 = true →
      os1.map (opnd (em.pullWorld W).toFixed S.tab e) = os2.map (opnd W.toFixed T.tab e)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [all2] at h
  | _ :: _, [], h => by simp [all2] at h
  | o1 :: os1, o2 :: os2, h => by
    simp only [all2, Bool.and_eq_true] at h
    simp only [List.map_cons, opnd_eq W e h.1, opnds_eq W e h.2]

private theorem total_run_eq {ST TT : Types} {em : EmbedMap} {fuel : Nat} {t1 t2 ta1 ta2 : Ty}
    (ht : typeMatchAt ST TT em fuel t1 t2 = true) (o : Total) (a b : Val)
    (ha : o = .mulWide → typeMatchAt ST TT em fuel ta1 ta2 = true) :
    Total.run ST t1 ta1 o a b = Total.run TT t2 ta2 o a b := by
  cases fuel with
  | zero => simp [typeMatchAt] at ht
  | succ n =>
    have hkt := typeMatchAt_key ht
    have hpay := typeMatchAt_payload ht
    have hopt := fun z => typeMatchAt_option ht z
    unfold Total.run Total.run.opt
    cases o with
    | mulWide =>
      have hka := typeMatchAt_key (ha rfl)
      rw [keyMatch_it hka]
      cases hk1 : ST.key t1 <;> cases hk2 : TT.key t2 <;>
        simp only [hk1, hk2, keyMatch, Bool.and_eq_true, beq_iff_eq] at hkt <;> try contradiction
      all_goals try rfl
      rename_i us1 us2
      obtain ⟨rfl, hall⟩ := hkt
      cases us1 with
      | nil => rfl
      | cons h r1 =>
        cases r1 with
        | nil => rfl
        | cons l r2 =>
          cases r2 with
          | nil =>
            have hh := List.all_eq_true.mp hall h List.mem_cons_self
            have hl := List.all_eq_true.mp hall l (List.mem_cons_of_mem _ List.mem_cons_self)
            cases n with
            | zero => simp [typeMatchAt] at hh
            | succ m =>
              simp only [List.map_cons, List.map_nil]
              rw [keyMatch_it (typeMatchAt_key hh), keyMatch_it (typeMatchAt_key hl)]
          | cons _ _ => rfl
    | checkedAdd => dsimp only; rw [hpay, hopt]
    | checkedSub => dsimp only; rw [hpay, hopt]
    | checkedMul => dsimp only; rw [hpay, hopt]
    | eq | ne => rfl
    | _ => dsimp only; simp only [keyMatch_val hkt, keyMatch_it hkt]

private theorem cast_run_eq {ST TT : Types} {em : EmbedMap} {fuel : Nat} {t1 t2 : Ty}
    (ht : typeMatchAt ST TT em fuel t1 t2 = true) (c : Cast) (v : Val) :
    Cast.run ST t1 c v = Cast.run TT t2 c v := by
  cases fuel with
  | zero => simp [typeMatchAt] at ht
  | succ n =>
    have hkt := typeMatchAt_key ht
    unfold Cast.run
    cases c with
    | exact =>
      dsimp only
      cases hk1 : ST.key t1 <;> cases hk2 : TT.key t2 <;>
        simp only [hk1, hk2, keyMatch, Bool.and_eq_true, beq_iff_eq] at hkt ⊢ <;> try contradiction
      all_goals try (rcases hkt with ⟨rfl, rfl⟩)
      all_goals (cases v <;> first | rfl | simp only [hkt.1.1.2])
    | wrap => dsimp only; rw [keyMatch_val hkt, keyMatch_it hkt]
    | sat => dsimp only; rw [keyMatch_val hkt, keyMatch_it hkt]
    | round => rfl
    | «try» =>
      obtain ⟨hit, hchar, _⟩ := typeMatchAt_part_props ht
      have hne : (ST.part t1 != .char) = (TT.part t2 != .char) := by
        simp only [bne, hchar]
      dsimp only
      rw [typeMatchAt_payload ht, hne, typeMatchAt_option ht]

private def mapAct (em : EmbedMap) : Act → Act
  | .val v m => .val v m
  | .trap k => .trap k
  | .wrong w => .wrong w
  | .call f as st => .call (em.fnAt f) as st
  | .ask o as => .ask o as

private structure InstOk (S T : Module) (em : EmbedMap) (fuel : Nat) (i1 i2 : Inst) : Prop where
  res : i1.res = i2.res
  op : opMatch S T em i1.op i2.op = true
  ty : optTyMatch S.tab.types T.tab.types em fuel i1.ty i2.ty = true
  tys : all2 (optTyMatch S.tab.types T.tab.types em fuel) i1.tys i2.tys = true
  args : all2 (opndMatch S T em fuel) i1.args i2.args = true
  tyOk : opNeedsTy i1.op = true → typeMatchAt S.tab.types T.tab.types em fuel (i1.ty.getD 0) (i2.ty.getD 0) = true
  argTyOk : opNeedsArgTy i1.op = true →
    typeMatchAt S.tab.types T.tab.types em fuel ((i1.tys.getD 0 none).getD 0) ((i2.tys.getD 0 none).getD 0) = true
  ptOk : opNeedsPointee i1.op = true →
    typeMatchAt S.tab.types T.tab.types em fuel
      (S.tab.types.pointee ((i1.tys.getD 0 none).getD 0))
      (T.tab.types.pointee ((i2.tys.getD 0 none).getD 0)) = true
  slotLay : i1.op = .slot →
    S.tab.types.lay (S.tab.types.pointee (i1.ty.getD 0)) =
      T.tab.types.lay (T.tab.types.pointee (i2.ty.getD 0))
  paramS : S.tab.types.param i1.op (i1.ty.getD 0)
    (i1.tys.map fun u => match u with | some u => S.tab.types.key u | none => .int true .w64) = false
  paramT : T.tab.types.param i2.op (i2.ty.getD 0)
    (i2.tys.map fun u => match u with | some u => T.tab.types.key u | none => .int true .w64) = false
  siteNone : i1.site = none → i2.site = none

private theorem instMatch_ok {S T : Module} {em : EmbedMap} {fuel : Nat} {i1 i2 : Inst}
    (h : instMatch S T em fuel i1 i2 = true) : InstOk S T em fuel i1 i2 := by
  unfold instMatch at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hres, hop⟩, hty⟩, htys⟩, hargs⟩, htyOk⟩, hargTyOk⟩, hptOk⟩, hslot⟩, hpS⟩, hpT⟩, hsite⟩ := h
  refine ⟨hres, hop, hty, htys, hargs, ?_, ?_, ?_, ?_, hpS, hpT, ?_⟩
  · intro ho; rcases htyOk with h1 | h2
    · rw [ho] at h1; cases h1
    · exact h2
  · intro ho; rcases hargTyOk with h1 | h2
    · rw [ho] at h1; cases h1
    · exact h2
  · intro ho; rcases hptOk with h1 | h2
    · rw [ho] at h1; cases h1
    · exact h2
  · intro ho; rcases hslot with h1 | h2
    · exact absurd ho h1
    · exact h2
  · intro hs1
    rcases hsite with h1 | h2
    · rw [hs1] at h1; cases h1
    · cases hs2 : i2.site with
      | none => rfl
      | some _ => rw [hs2] at h2; cases h2

private theorem opMatch_spec {S T : Module} {em : EmbedMap} {o1 o2 : Op}
    (h : opMatch S T em o1 o2 = true) :
    match o1 with
    | .arith o => o2 = .arith o
    | .total o => o2 = .total o
    | .cast c => o2 = .cast c
    | .select => o2 = .select
    | .make => o2 = .make
    | .get => o2 = .get
    | .set => o2 = .set
    | .enumMake v => o2 = .enumMake v
    | .enumTag => o2 = .enumTag
    | .enumGet v f => o2 = .enumGet v f
    | .slot => o2 = .slot
    | .load => o2 = .load
    | .store => o2 = .store
    | .storeStream => o2 = .storeStream
    | .fenceStream => o2 = .fenceStream
    | .prefetch n => o2 = .prefetch n
    | .addrField i => o2 = .addrField i
    | .addrEnumField v f => o2 = .addrEnumField v f
    | .addrElem => o2 = .addrElem
    | .sliceMake => o2 = .sliceMake
    | .sliceLen => o2 = .sliceLen
    | .slicePtr => o2 = .slicePtr
    | .checkBounds => o2 = .checkBounds
    | .panic k => o2 = .panic k
    | .fnMake f => o2 = .fnMake (em.fnAt f)
    | .call f => o2 = .call (em.fnAt f)
    | .staticAddr i => o2 = .staticAddr (em.staticAt i)
    | .table t => o2 = .table t
    | .axis a => o2 = .axis a
    | .threadBlock => o2 = .threadBlock ∧ S.tab.selfThread = T.tab.selfThread
    | .setThreadBlock => o2 = .setThreadBlock
    | .copyBytes => o2 = .copyBytes
    | .fillBytes => o2 = .fillBytes
    | _ => False := by
  cases o1 <;> cases o2 <;> simp only [opMatch, Bool.and_eq_true, beq_iff_eq] at h <;> try contradiction
  all_goals first
    | rfl
    | exact congrArg _ h
    | exact congrArg _ h.symm
    | exact ⟨rfl, h⟩
    | (rcases h with ⟨h1, h2⟩; subst h1 h2; rfl)

private theorem act_eq {S T : Module} {em : EmbedMap} {fuel : Nat} (W : World) (e : Env)
    (m : Mem) (fill : Raw) {i1 i2 : Inst}
    (hs : fuel ≤ S.tab.types.depth) (ht : fuel ≤ T.tab.types.depth)
    (hi : InstOk S T em fuel i1 i2) (hns : i1.op ≠ .slot) :
    act W.toFixed T.tab m fill i2.op i2.ty i2.tys (i2.args.map (opnd W.toFixed T.tab e)) =
      mapAct em (act (em.pullWorld W).toFixed S.tab m fill i1.op i1.ty i1.tys
        (i1.args.map (opnd (em.pullWorld W).toFixed S.tab e))) := by
  have hargs := opnds_eq W e hi.args
  have hfalse : ∀ (P : Bool), P = false → ∀ {α : Type} (a b : α), (if P = true then a else b) = b := by
    intro P hP _ a b; subst hP; rfl
  simp only [act]
  erw [hfalse _ hi.paramT, hfalse _ hi.paramS]
  rw [← hargs]
  cases ho1 : i1.op <;> (have hop := opMatch_spec (by simpa [ho1] using hi.op); dsimp only at hop)
  · rw [hop]; dsimp only
    have htm := hi.tyOk (by simp [ho1, opNeedsTy])
    cases fuel with
    | zero => simp [typeMatchAt] at htm
    | succ n =>
      have hk := typeMatchAt_key htm
      rw [keyMatch_it hk]
      cases Arith.run _ _ _ _ <;> simp [mapAct, keyMatch_val hk]
  · rw [hop]; dsimp only
    have htm := hi.tyOk (by simp [ho1, opNeedsTy])
    rw [total_run_eq htm _ _ _ (fun h => hi.argTyOk (by simp [ho1, h, opNeedsArgTy]))]
    rfl
  · rw [hop]; dsimp only
    rw [cast_run_eq (hi.tyOk (by simp [ho1, opNeedsTy]))]
    rfl
  · rw [hop]; rfl
  · rw [hop]; rfl
  · rw [hop]; dsimp only
    cases ha : List.getD _ 0 (Val.int 0) <;> try rfl
    dsimp only
    split <;> rfl
  · rw [hop]; dsimp only
    cases ha : List.getD _ 0 (Val.int 0) <;> try rfl
    dsimp only
    split <;> simp [mapAct]
  · rw [hop]; rfl
  · rw [hop]; rfl
  · rw [hop]; dsimp only
    have htm := hi.tyOk (by simp [ho1, opNeedsTy])
    cases ha : List.getD _ 0 (Val.int 0) <;> try rfl
    dsimp only
    split
    · split <;> simp [mapAct]
    · simp only [mapAct, typeMatchAt_load htm hs ht, EmbedMap.pullWorld]
  · exact absurd ho1 hns
  · rw [hop]; dsimp only
    have htm := hi.tyOk (by simp [ho1, opNeedsTy])
    unfold loadAt
    rw [typeMatchAt_lay htm, typeMatchAt_load htm hs ht]
    cases m.reach _ _ false <;> rfl
  · rw [hop]; dsimp only
    have hpt := hi.ptOk (by simp [ho1, opNeedsPointee])
    unfold storeAt
    rw [typeMatchAt_lay hpt, typeMatchAt_store hpt hs ht]
    cases m.reach _ _ true <;> rfl
  · rw [hop]; dsimp only
    rw [typeMatchAt_offset (hi.argTyOk (by simp [ho1, opNeedsArgTy]))]; rfl
  · rw [hop]; dsimp only
    rw [typeMatchAt_offset (hi.argTyOk (by simp [ho1, opNeedsArgTy]))]; rfl
  · rw [hop]; dsimp only
    rw [typeMatchAt_elem (hi.argTyOk (by simp [ho1, opNeedsArgTy]))]; rfl
  · rw [hop]; rfl
  · rw [hop]; dsimp only
    cases List.getD _ 0 (Val.int 0) <;> rfl
  · rw [hop]; rfl
  · rw [hop]; dsimp only
    split <;> rfl
  · rw [hop]; rfl
  · rw [hop]; rfl
  · rw [hop]; rfl
  · rw [hop]; rfl
  · rw [hop]; dsimp only
    have htm := hi.tyOk (by simp [ho1, opNeedsTy])
    cases fuel with
    | zero => simp [typeMatchAt] at htm
    | succ n => rw [keyMatch_val (typeMatchAt_key htm)]; rfl
  · rw [hop]; dsimp only
    have htm := hi.tyOk (by simp [ho1, opNeedsTy])
    cases fuel with
    | zero => simp [typeMatchAt] at htm
    | succ n => rw [keyMatch_val (typeMatchAt_key htm)]; rfl
  · obtain ⟨hop2, hself⟩ := hop
    rw [hop2, hself]; dsimp only
    have htm := hi.tyOk (by simp [ho1, opNeedsTy])
    cases T.tab.selfThread with
    | true =>
      unfold loadAt
      rw [typeMatchAt_lay htm, typeMatchAt_load htm hs ht]
      cases m.reach _ _ false <;> rfl
    | false =>
      cases fuel with
      | zero => simp [typeMatchAt] at htm
      | succ n => rw [keyMatch_val (typeMatchAt_key htm)]; rfl
  · rw [hop]; rfl
  · rw [hop]; dsimp only
    cases hr1 : m.reach _ _ false <;> cases hr2 : m.reach _ _ true <;> try rfl
    dsimp only
    split <;> simp [mapAct]
  · rw [hop]; dsimp only
    cases m.reach _ _ true <;> rfl
  · rw [hop]; dsimp only
    have hpt := hi.ptOk (by simp [ho1, opNeedsPointee])
    unfold storeAt
    rw [typeMatchAt_lay hpt, typeMatchAt_store hpt hs ht]
    cases m.reach _ _ true <;> rfl
  · rw [hop]; rfl
  · rw [hop]; rfl
  all_goals cases hop

private theorem loadAt_call {T : Types} {m : Mem} {fill : Raw} {a : Word} {t : Ty} {f : FnId} {as : List Val} {st : Bool}
    (h : loadAt T m fill a t = .call f as st) : False := by
  unfold loadAt at h
  repeat' split at h
  all_goals cases h

private theorem storeAt_call {T : Types} {m : Mem} {a : Word} {t : Ty} {v : Val} {f : FnId} {as : List Val} {st : Bool}
    (h : storeAt T m a t v = .call f as st) : False := by
  unfold storeAt at h
  repeat' split at h
  all_goals cases h

private theorem call_op {S T : Module} {em : EmbedMap} {fuel : Nat} {i1 i2 : Inst} (hi : InstOk S T em fuel i1 i2)
    {F : Fixed} {m : Mem} {fill : Raw} {as bs : List Val} {g : FnId} {st : Bool}
    (h : act F S.tab m fill i1.op i1.ty i1.tys as = .call g bs st) : i1.op = .call g := by
  have hfalse : ∀ (P : Bool), P = false → ∀ {α : Type} (a b : α), (if P = true then a else b) = b := by
    intro P hP _ a b; subst hP; rfl
  simp only [act] at h
  erw [hfalse _ hi.paramS] at h
  cases ho1 : i1.op <;> (have hop := opMatch_spec (by simpa [ho1] using hi.op); dsimp only at hop) <;>
    rw [ho1] at h <;> dsimp only at h <;>
    first
    | exact hop.elim
    | exact (loadAt_call h).elim
    | exact (storeAt_call h).elim
    | (injection h with h1 h2 h3; rw [h1]; done)
    | (exfalso; cases h; done)
    | (exfalso; repeat' split at h
       all_goals first | cases h | exact loadAt_call h)

private theorem opMatch_slot {S T : Module} {em : EmbedMap} {o1 o2 : Op}
    (h : opMatch S T em o1 o2 = true) : (o1 == .slot) = (o2 == .slot) := by
  cases o1 <;> cases o2 <;> simp only [opMatch] at h <;> try contradiction
  all_goals rfl

private theorem slotLays_list_eq {S T : Module} {em : EmbedMap} {fuel : Nat} :
    ∀ {is1 is2 : List Inst}, all2 (instMatch S T em fuel) is1 is2 = true →
      (is1.takeWhile (fun i => i.op == .slot)).map (fun i => S.tab.types.lay (S.tab.types.pointee (i.ty.getD 0))) =
      (is2.takeWhile (fun i => i.op == .slot)).map (fun i => T.tab.types.lay (T.tab.types.pointee (i.ty.getD 0)))
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [all2] at h
  | _ :: _, [], h => by simp [all2] at h
  | i1 :: is1, i2 :: is2, h => by
    simp only [all2, Bool.and_eq_true] at h
    have hi := instMatch_ok h.1
    have hslot_eq : (i1.op == .slot) = (i2.op == .slot) := opMatch_slot hi.op
    cases hs1 : (i1.op == .slot) with
    | false =>
      have hs2 : (i2.op == .slot) = false := hslot_eq.symm.trans hs1
      simp only [List.takeWhile_cons, hs1, hs2, Bool.false_eq_true, ↓reduceIte, List.map_nil]
    | true =>
      have hs2 : (i2.op == .slot) = true := hslot_eq.symm.trans hs1
      simp only [List.takeWhile_cons, hs1, hs2, ↓reduceIte, List.map_cons]
      rw [hi.slotLay (beq_iff_eq.mp hs1), slotLays_list_eq h.2]

private theorem bind_map_snd (f : Ty → Ty) :
    ∀ (ps : List (Vid × Ty)) (vs : List Val) (e : Env),
      Ir.bind (ps.map fun p => (p.1, f p.2)) vs e = Ir.bind ps vs e
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, v :: vs, e => by
    simp only [List.map_cons, Ir.bind, List.zip_cons_cons, List.foldl_cons]
    exact bind_map_snd f ps vs (e.insert p.1 v)

private theorem blockMatch_ok {S T : Module} {em : EmbedMap} {fuel : Nat} {b1 b2 : Block}
    (h : blockMatch S T em fuel b1 b2 = true) :
    b2.params = b1.params.map (fun p => (p.1, em.tyAt p.2)) ∧
    b1.insts.size = b2.insts.size ∧
    all2 (instMatch S T em fuel) b1.insts.toList b2.insts.toList = true ∧
    termMatch S T em fuel b1.term b2.term = true := by
  unfold blockMatch at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem find?_switch_congr {S T : Module} {em : EmbedMap} {fuel : Nat} {z : Int} :
    ∀ {cs1 cs2 : List (Int × Target)},
      all2 (fun p1 p2 => p1.1 == p2.1 && targetMatch S T em fuel p1.2 p2.2) cs1 cs2 = true →
      match cs1.find? (·.1 == z), cs2.find? (·.1 == z) with
      | none, none => True
      | some p1, some p2 => targetMatch S T em fuel p1.2 p2.2 = true
      | _, _ => False
  | [], [], _ => trivial
  | [], _ :: _, h => by simp [all2] at h
  | _ :: _, [], h => by simp [all2] at h
  | p1 :: cs1, p2 :: cs2, h => by
    simp only [all2, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hk, ht⟩, hrest⟩ := h
    rw [List.find?_cons, List.find?_cons, hk]
    cases (p2.1 == z) with
    | true => exact ht
    | false => exact find?_switch_congr hrest

private def mapFrame (em : EmbedMap) (fr : Frame) : Frame :=
  { fr with fn := em.fnAt fr.fn }

private def mapWith (em : EmbedMap) (rest : List Frame) (s : State) : State :=
  ⟨s.frames.map (mapFrame em) ++ rest, s.mem⟩

private def StateOk (fs : List FnId) (s : State) : Prop :=
  ∀ fr ∈ s.frames, fr.fn ∈ fs

private theorem enter_block_match {S T : Module} {em : EmbedMap} {fs : List FnId} {fuel : Nat} {f : FnId} {g : Fn}
    (hok : Embed.check S T em fs fuel = true) (hf : f ∈ fs) (hg : S.fn? f = some g) :
    match S.block? f 0, T.block? (em.fnAt f) 0 with
    | none, none => True
    | some b1, some b2 => blockMatch S T em fuel b1 b2 = true
    | _, _ => False := by
  have ⟨_, _, hfns⟩ := Embed.check_spec hok
  obtain ⟨g', bs, bs', hg', _, _, _, hb1, hb2, _, hblks⟩ := fnCheck_spec (hfns f hf).1 hg
  simp only [Module.block?, Module.body?, hg, hg', Option.bind_some, hb1, hb2]
  cases h0 : bs[0]? with
  | none =>
    have h0t : bs.toList[0]? = none := by rw [Array.getElem?_toList]; exact h0
    have h0' : bs'[0]? = none := by rw [← Array.getElem?_toList]; exact all2_getElem?_none hblks h0t
    rw [h0']; trivial
  | some b1 =>
    have h0t : bs.toList[0]? = some b1 := by rw [Array.getElem?_toList]; exact h0
    obtain ⟨b2, h0', hm⟩ := all2_getElem?_some hblks 0 b1 h0t
    rw [Array.getElem?_toList] at h0'
    rw [h0']
    exact hm

private theorem enter_sim {S T : Module} {em : EmbedMap} {fs : List FnId} {fuel : Nat} {f : FnId} {g : Fn}
    (hok : Embed.check S T em fs fuel = true) (hf : f ∈ fs) (hg : S.fn? f = some g)
    (c : Choice) (as : List Val) (d : Dest) (m : Mem) :
    match enter S c f as d m, enter T c (em.fnAt f) as d m with
    | .go fr1 m1, .go fr2 m2 => fr2 = mapFrame em fr1 ∧ m2 = m1
    | .noRoom, .noRoom => True
    | .bad, .bad => True
    | _, _ => False := by
  have hbm := enter_block_match hok hf hg
  unfold enter
  cases hb1 : S.block? f 0 with
  | none =>
    cases hb2 : T.block? (em.fnAt f) 0 with
    | none => trivial
    | some _ => rw [hb1, hb2] at hbm; cases hbm
  | some b1 =>
    cases hb2 : T.block? (em.fnAt f) 0 with
    | none => rw [hb1, hb2] at hbm; cases hbm
    | some b2 =>
      rw [hb1, hb2] at hbm
      obtain ⟨hp, _, his, _⟩ := blockMatch_ok hbm
      have hlen : b2.params.length = b1.params.length := by rw [hp, List.length_map]
      have hsl : slotLays T.tab.types b2 = slotLays S.tab.types b1 := by
        unfold slotLays
        exact (slotLays_list_eq his).symm
      dsimp only
      rw [hlen, hsl]
      by_cases ha : as.length < b1.params.length
      · rw [ite_eq_left ha, ite_eq_left ha]; trivial
      · rw [ite_eq_right ha, ite_eq_right ha]
        cases place (slotLays S.tab.types b1) c.slots m.live with
        | none => trivial
        | some rs =>
          refine ⟨?_, rfl⟩
          unfold mapFrame
          rw [hp, bind_map_snd]

private theorem fn_block_match {S T : Module} {em : EmbedMap} {fs : List FnId} {fuel : Nat} {f : FnId} {b : Bid} {b1 : Block}
    (hok : Embed.check S T em fs fuel = true) (hf : f ∈ fs) (hb : S.block? f b = some b1) :
    ∃ b2, T.block? (em.fnAt f) b = some b2 ∧ blockMatch S T em fuel b1 b2 = true := by
  have ⟨_, _, hfns⟩ := Embed.check_spec hok
  obtain ⟨g, bs, hg, hgb, hget⟩ := block?_fn? hb
  obtain ⟨g', bs', bs2, hg', _, _, _, hgb', hgb2, _, hblks⟩ := fnCheck_spec (hfns f hf).1 hg
  rw [hgb] at hgb'
  cases hgb'
  have hgt : bs.toList[b]? = some b1 := by rw [Array.getElem?_toList]; exact hget
  obtain ⟨b2, hget2, hbm⟩ := all2_getElem?_some hblks b b1 hgt
  rw [Array.getElem?_toList] at hget2
  refine ⟨b2, ?_, hbm⟩
  simp only [Module.block?, Module.body?, hg', Option.bind_some, hgb2]
  exact hget2

private theorem jump_sim {S T : Module} {em : EmbedMap} {fs : List FnId} {fuel : Nat} (W : World)
    (hok : Embed.check S T em fs fuel = true) {fr : Frame} {tl rest : List Frame} {m : Mem}
    {t1 t2 : Target} {s' : State}
    (hso : StateOk fs ⟨fr :: tl, m⟩)
    (ht : targetMatch S T em fuel t1 t2 = true)
    (hj : jump (em.pullWorld W).toFixed S fr tl m t1 = .next s') :
    StateOk fs s' ∧
      jump W.toFixed T (mapFrame em fr) (tl.map (mapFrame em) ++ rest) m t2 = .next (mapWith em rest s') := by
  unfold targetMatch at ht
  simp only [Bool.and_eq_true, beq_iff_eq] at ht
  obtain ⟨hblk, hargs⟩ := ht
  unfold jump at hj ⊢
  cases hb1 : S.block? fr.fn t1.blk with
  | none => rw [hb1] at hj; cases hj
  | some b1 =>
    rw [hb1] at hj
    cases hj
    have hfr : fr.fn ∈ fs := hso fr (by simp only [List.mem_cons]; exact .inl trivial)
    obtain ⟨b2, hb2, hbm⟩ := fn_block_match hok hfr hb1
    obtain ⟨hp, _, _, _⟩ := blockMatch_ok hbm
    have hb2' : T.block? (mapFrame em fr).fn t2.blk = some b2 := by
      simpa [mapFrame, hblk] using hb2
    rw [hb2']
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hfr
      · exact hso x (by simp only [List.mem_cons]; exact .inr hx)
    · simp only [mapWith, mapFrame, List.map_cons, List.cons_append]
      rw [hp, bind_map_snd, opnds_eq W fr.env hargs, hblk]

private theorem step_sim {S T : Module} {em : EmbedMap} {fs : List FnId} {fuel : Nat} (W : World)
    (hok : Embed.check S T em fs fuel = true) {c : Choice} {s : State} {rest : List Frame}
    (hso : StateOk fs s) (hcalm : (step (em.pullWorld W).toFixed S c s).Calm) :
    match step (em.pullWorld W).toFixed S c s with
    | .next s' => StateOk fs s' ∧ step W.toFixed T c (mapWith em rest s) = .next (mapWith em rest s')
    | .noChoice => step W.toFixed T c (mapWith em rest s) = .noChoice
    | .fin (.trap .stackOverflow none m) =>
      step W.toFixed T c (mapWith em rest s) = .fin (.trap .stackOverflow none m)
    | _ => False := by
  have ⟨hsDepth, htDepth, hfns⟩ := Embed.check_spec hok
  cases hframes : s.frames with
  | nil =>
    have : step (em.pullWorld W).toFixed S c s = .fin (.wrong .stuck) := by
      unfold step; rw [hframes]
    rw [this] at hcalm
    rcases hcalm with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
  | cons fr tl =>
    have hfr : fr.fn ∈ fs := hso fr (by rw [hframes]; simp only [List.mem_cons]; exact .inl trivial)
    have hso' : StateOk fs ⟨fr :: tl, s.mem⟩ := fun x hx => hso x (by rw [hframes]; exact hx)
    have hstepS : step (em.pullWorld W).toFixed S c s =
        match S.block? fr.fn fr.blk with
        | none => .fin (.wrong .stuck)
        | some b => match b.insts[fr.pos]? with
          | some i => stepInst (em.pullWorld W).toFixed S c fr tl s.mem i
          | none => stepTerm (em.pullWorld W).toFixed S fr tl s.mem b.term := by
      unfold step; rw [hframes]; rfl
    rw [hstepS] at hcalm ⊢
    cases hb1 : S.block? fr.fn fr.blk with
    | none =>
      rw [hb1] at hcalm
      rcases hcalm with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
    | some b1 =>
      rw [hb1] at hcalm
      dsimp only at hcalm ⊢
      obtain ⟨b2, hb2, hbm⟩ := fn_block_match hok hfr hb1
      obtain ⟨_, hisize, hinsts, hterm⟩ := blockMatch_ok hbm
      have hstepT : step W.toFixed T c (mapWith em rest s) =
          match b2.insts[fr.pos]? with
          | some i => stepInst W.toFixed T c (mapFrame em fr) (tl.map (mapFrame em) ++ rest) s.mem i
          | none => stepTerm W.toFixed T (mapFrame em fr) (tl.map (mapFrame em) ++ rest) s.mem b2.term := by
        unfold step mapWith
        rw [hframes]
        simp only [List.map_cons, List.cons_append]
        rw [show (mapFrame em fr).fn = em.fnAt fr.fn from rfl,
            show (mapFrame em fr).blk = fr.blk from rfl,
            show (mapFrame em fr).pos = fr.pos from rfl, hb2]
        rfl
      rw [hstepT]
      cases hi1 : b1.insts[fr.pos]? with
      | some i1 =>
        have hi1t : b1.insts.toList[fr.pos]? = some i1 := by rw [Array.getElem?_toList]; exact hi1
        obtain ⟨i2, hi2t, him⟩ := all2_getElem?_some hinsts fr.pos i1 hi1t
        rw [Array.getElem?_toList] at hi2t
        have hi := instMatch_ok him
        rw [hi1] at hcalm
        rw [hi2t]
        dsimp only at hcalm ⊢
        unfold stepInst at hcalm ⊢
        by_cases hslot : i1.op = .slot
        · have hslot2 : i2.op = .slot := by
            have hop := opMatch_spec (by simpa [hslot] using hi.op)
            dsimp only at hop
            exact hop
          rw [ite_eq_left hslot] at hcalm ⊢
          rw [ite_eq_left hslot2]
          cases hsl : fr.slots[fr.pos]? with
          | none =>
            rw [hsl] at hcalm
            rcases hcalm with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          | some r =>
            refine ⟨?_, ?_⟩
            · intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact hfr
              · exact hso' x (by simp only [List.mem_cons]; exact .inr hx)
            · dsimp only [mapFrame]
              try rw [hsl]
              simp only [mapWith, mapFrame, Frame.after, List.map_cons, List.cons_append, hi.res]
        · have hslot2 : i2.op ≠ .slot := by
            intro hs2
            have h := opMatch_slot hi.op
            rw [hs2] at h
            exact hslot (beq_iff_eq.mp (by simpa using h))
          rw [ite_eq_right hslot] at hcalm ⊢
          rw [ite_eq_right hslot2]
          dsimp only [mapFrame]
          rw [act_eq W fr.env s.mem c.fill hsDepth htDepth hi hslot]
          cases ha : act (em.pullWorld W).toFixed S.tab s.mem c.fill i1.op i1.ty i1.tys
              (i1.args.map (opnd (em.pullWorld W).toFixed S.tab fr.env)) with
          | val v m' =>
            simp only [mapAct, stepAct]
            refine ⟨?_, ?_⟩
            · intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact hfr
              · exact hso' x (by simp only [List.mem_cons]; exact .inr hx)
            · simp only [mapWith, mapFrame, Frame.after, List.map_cons, List.cons_append, hi.res]
          | trap k =>
            rw [ha] at hcalm
            simp only [stepAct] at hcalm
            rcases hcalm with h | ⟨_, h⟩ | ⟨_, h⟩
            · cases h
            · have hk : k = .stackOverflow := by injection h with h'; injection h'
              have hst : i1.site = none := by injection h with h'; injection h'
              subst hk
              simp only [mapAct, stepAct, hst, hi.siteNone hst]
            · cases h
          | wrong w =>
            rw [ha] at hcalm
            simp only [stepAct] at hcalm
            rcases hcalm with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          | ask o as =>
            rw [ha] at hcalm
            simp only [stepAct] at hcalm
            rcases hcalm with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          | call g as st =>
            rw [ha] at hcalm
            simp only [mapAct, stepAct] at hcalm ⊢
            by_cases hov : c.overflow = true
            · simp only [hov, ↓reduceIte]
            · simp only [hov, Bool.false_eq_true, ↓reduceIte] at hcalm ⊢
              cases hgf : S.fn? g with
              | none =>
                rw [hgf] at hcalm
                rcases hcalm with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
              | some gf =>
                rw [hgf] at hcalm
                dsimp only at hcalm ⊢
                have hglt : g ∈ fs := (hfns fr.fn hfr).2 g (mem_calleesOf hb1 hi1 (call_op hi ha))
                obtain ⟨gf', bs, bs', hgf', hgp, hgr, hgall, hgb, hgb', _, _⟩ :=
                  fnCheck_spec (hfns g hglt).1 hgf
                rw [hgb] at hcalm ⊢
                rw [hgf']
                dsimp only at hcalm ⊢
                rw [hgb']
                dsimp only
                by_cases hfit : gf.head.fits S.tab.types as (wants i1 st) = true
                · rw [ite_eq_left hfit] at hcalm ⊢
                  have hfit' : gf'.head.fits T.tab.types as (wants i2 st) = true := by
                    unfold Head.fits at hfit ⊢
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hfit ⊢
                    rw [hgp, ← takes_congr hsDepth htDepth gf.head.params as hgall, hfit.1]
                    refine ⟨rfl, ?_⟩
                    cases st with
                    | true => exact .inl rfl
                    | false =>
                      unfold wants at hfit ⊢
                      cases hty1 : i1.ty with
                      | none =>
                        have hty2 : i2.ty = none := by
                          have hh := hi.ty; rw [hty1] at hh
                          cases h2 : i2.ty <;> simp only [h2, optTyMatch] at hh ⊢ <;> contradiction
                        rw [hty2]; exact .inl rfl
                      | some u =>
                        have hty2 : i2.ty = some (em.tyAt u) := by
                          have hh := hi.ty; rw [hty1] at hh
                          cases h2 : i2.ty with
                          | none => simp only [h2, optTyMatch] at hh; cases hh
                          | some u' =>
                            simp only [h2, optTyMatch, Bool.and_eq_true, beq_iff_eq] at hh
                            exact congrArg some hh.1
                        rw [hty2, hgr]
                        rcases hfit.2 with hn | heq
                        · rw [hty1] at hn; cases hn
                        · rw [hty1] at heq
                          exact .inr (by rw [heq]; rfl)
                  rw [ite_eq_left hfit']
                  have hdest : dest i2.res st = dest i1.res st := by rw [hi.res]
                  rw [hdest]
                  have hes := enter_sim hok hglt hgf c as (dest i1.res st) s.mem
                  cases hent : enter S c g as (dest i1.res st) s.mem with
                  | bad =>
                    rw [hent] at hcalm
                    rcases hcalm with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
                  | noRoom =>
                    rw [hent] at hes
                    cases hent2 : enter T c (em.fnAt g) as (dest i1.res st) s.mem with
                    | noRoom => rfl
                    | bad => rw [hent2] at hes; cases hes
                    | go _ _ => rw [hent2] at hes; cases hes
                  | go fr1 m1 =>
                    rw [hent] at hes
                    cases hent2 : enter T c (em.fnAt g) as (dest i1.res st) s.mem with
                    | bad => rw [hent2] at hes; cases hes
                    | noRoom => rw [hent2] at hes; cases hes
                    | go fr2 m2 =>
                      rw [hent2] at hes
                      obtain ⟨rfl, rfl⟩ := hes
                      refine ⟨?_, ?_⟩
                      · intro x hx
                        simp only [List.mem_cons] at hx
                        rcases hx with rfl | rfl | hx
                        · have h' := hent
                          unfold enter at h'
                          cases hb0 : S.block? g 0 with
                          | none => rw [hb0] at h'; cases h'
                          | some b0 =>
                            rw [hb0] at h'
                            dsimp only at h'
                            split at h'
                            · cases h'
                            · cases hp0 : place (slotLays S.tab.types b0) c.slots s.mem.live with
                              | none => rw [hp0] at h'; cases h'
                              | some _ => rw [hp0] at h'; cases h'; exact hglt
                        · exact hfr
                        · exact hso' x (by simp only [List.mem_cons]; exact .inr hx)
                      · simp only [mapWith, mapFrame, Frame.after, List.map_cons, List.cons_append]
                · rw [ite_eq_right hfit] at hcalm
                  rcases hcalm with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      | none =>
        have hi2n : b2.insts[fr.pos]? = none := by
          rw [← Array.getElem?_toList]
          apply all2_getElem?_none hinsts
          rw [Array.getElem?_toList]
          exact hi1
        rw [hi1] at hcalm
        rw [hi2n]
        dsimp only at hcalm ⊢
        unfold stepTerm at hcalm ⊢
        cases ht1 : b1.term <;> cases ht2 : b2.term <;>
          simp only [ht1, ht2, termMatch, Bool.and_eq_true] at hterm <;> try contradiction
        · rw [ht1] at hcalm
          dsimp only [mapFrame] at hcalm ⊢
          cases hj : jump (em.pullWorld W).toFixed S fr tl s.mem _ with
          | next s' => exact jump_sim W hok hso' hterm hj
          | fin e =>
            rw [hj] at hcalm
            unfold jump at hj
            cases hb : S.block? fr.fn _ with
            | none =>
              rw [hb] at hj; cases hj
              rcases hcalm with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
            | some _ => rw [hb] at hj; cases hj
          | ask _ _ _ =>
            unfold jump at hj; split at hj <;> cases hj
          | noChoice =>
            unfold jump at hj; split at hj <;> cases hj
        · rename_i c1 t1 f1 c2 t2 f2
          obtain ⟨⟨hc, hbt⟩, hbf⟩ := hterm
          rw [ht1] at hcalm
          have hc' := opnd_eq W fr.env hc
          simp only [mapFrame, ← hc'] at hcalm ⊢
          have hjt : targetMatch S T em fuel
              (if (opnd (em.pullWorld W).toFixed S.tab fr.env c1).isTrue then t1 else f1)
              (if (opnd (em.pullWorld W).toFixed S.tab fr.env c1).isTrue then t2 else f2) = true := by
            split <;> assumption
          cases hj : jump (em.pullWorld W).toFixed S fr tl s.mem _ with
          | next s' => exact jump_sim W hok hso' hjt hj
          | fin e =>
            rw [hj] at hcalm
            unfold jump at hj
            cases hb : S.block? fr.fn _ with
            | none =>
              rw [hb] at hj; cases hj
              rcases hcalm with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
            | some _ => rw [hb] at hj; cases hj
          | ask _ _ _ => unfold jump at hj; split at hj <;> cases hj
          | noChoice => unfold jump at hj; split at hj <;> cases hj
        · rename_i c1 cs1 d1 c2 cs2 d2
          obtain ⟨⟨hc, hcs⟩, hd⟩ := hterm
          rw [ht1] at hcalm
          dsimp only [mapFrame] at hcalm ⊢
          rw [← opnd_eq W fr.env hc]
          have hfind := find?_switch_congr (z := (opnd (em.pullWorld W).toFixed S.tab fr.env c1).toInt) hcs
          have hjt : targetMatch S T em fuel
              (((cs1.find? (·.1 == (opnd (em.pullWorld W).toFixed S.tab fr.env c1).toInt)).map (·.2)).getD d1)
              (((cs2.find? (·.1 == (opnd (em.pullWorld W).toFixed S.tab fr.env c1).toInt)).map (·.2)).getD d2) = true := by
            cases h1 : cs1.find? (·.1 == (opnd (em.pullWorld W).toFixed S.tab fr.env c1).toInt) <;>
              cases h2 : cs2.find? (·.1 == (opnd (em.pullWorld W).toFixed S.tab fr.env c1).toInt) <;>
              simp only [h1, h2] at hfind ⊢ <;> try contradiction
            · exact hd
            · exact hfind
          cases hj : jump (em.pullWorld W).toFixed S fr tl s.mem _ with
          | next s' => exact jump_sim W hok hso' hjt hj
          | fin e =>
            rw [hj] at hcalm
            unfold jump at hj
            cases hb : S.block? fr.fn _ with
            | none =>
              rw [hb] at hj; cases hj
              rcases hcalm with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
            | some _ => rw [hb] at hj; cases hj
          | ask _ _ _ => unfold jump at hj; split at hj <;> cases hj
          | noChoice => unfold jump at hj; split at hj <;> cases hj
        · rename_i o1 o2
          rw [ht1] at hcalm
          dsimp only [mapFrame] at hcalm ⊢
          cases tl with
          | nil =>
            rcases hcalm with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
          | cons g tl' =>
            have hv : o2.map (opnd W.toFixed T.tab fr.env) =
                o1.map (opnd (em.pullWorld W).toFixed S.tab fr.env) := by
              cases o1 <;> cases o2 <;> dsimp only at hterm <;> simp only [Option.map] <;>
                first | rfl | contradiction | exact congrArg some (opnd_eq W fr.env hterm).symm
            refine ⟨?_, ?_⟩
            · intro x hx
              simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact hso' g (List.mem_cons_of_mem _ List.mem_cons_self)
              · exact hso' x (by simp only [List.mem_cons]; exact .inr (.inr hx))
            · simp only [mapWith, mapFrame, List.map_cons, List.cons_append]
              rw [hv]
        · rw [ht1] at hcalm
          rcases hcalm with h | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

private theorem back_sim {S T : Module} {em : EmbedMap} {fs : List FnId} {fuel : Nat} (W : World)
    (hok : Embed.check S T em fs fuel = true) {d : Dest} {post : Post} {rest : List Frame} {s : State}
    (hso : StateOk fs s) (hb : Back (em.pullWorld W) S [] d post s) :
    Back W T rest d post (mapWith em rest s) := by
  obtain ⟨fr, b1, o1, hframes, hdest, hblk, hi1, ht1, hp⟩ := hb
  have hfr : fr.fn ∈ fs := hso fr (by rw [hframes]; simp only [List.mem_cons]; exact .inl trivial)
  obtain ⟨b2, hblk2, hbm⟩ := fn_block_match hok hfr hblk
  obtain ⟨_, _, hinsts, hterm⟩ := blockMatch_ok hbm
  have hi2 : b2.insts[fr.pos]? = none := by
    rw [← Array.getElem?_toList]
    apply all2_getElem?_none hinsts
    rw [Array.getElem?_toList]
    exact hi1
  rw [ht1] at hterm
  cases ht2 : b2.term <;> simp only [ht2, termMatch] at hterm <;> try contradiction
  rename_i o2
  have hv : o2.map (opnd W.toFixed T.tab fr.env) =
      o1.map (opnd (em.pullWorld W).toFixed S.tab fr.env) := by
    cases o1 <;> cases o2 <;> dsimp only at hterm <;> simp only [Option.map] <;>
      first | rfl | contradiction | exact congrArg some (opnd_eq W fr.env hterm).symm
  refine ⟨mapFrame em fr, b2, o2, ?_, hdest, hblk2, hi2, ht2, ?_⟩
  · unfold mapWith; rw [hframes]; rfl
  · simp only [mapWith, mapFrame]
    rw [hv]
    exact hp

private theorem must_sim {S T : Module} {em : EmbedMap} {fs : List FnId} {fuel : Nat} (W : World)
    (hok : Embed.check S T em fs fuel = true) {d : Dest} {post : Post} {rest : List Frame} {s : State}
    (hso : StateOk fs s) (hm : Must (em.pullWorld W) S (Back (em.pullWorld W) S [] d post) s) :
    Must W T (Back W T rest d post) (mapWith em rest s) := by
  induction hm with
  | here hb => exact .here (back_sim W hok hso hb)
  | @more s hex hcalm _ ih =>
    have hstep : ∀ c, match step (em.pullWorld W).toFixed S c s with
        | .next s' => StateOk fs s' ∧ step W.toFixed T c (mapWith em rest s) = .next (mapWith em rest s')
        | .noChoice => step W.toFixed T c (mapWith em rest s) = .noChoice
        | .fin (.trap .stackOverflow none m) =>
          step W.toFixed T c (mapWith em rest s) = .fin (.trap .stackOverflow none m)
        | _ => False := fun c => step_sim W hok hso (hcalm c)
    refine .more ?_ ?_ ?_
    · obtain ⟨c, s', e⟩ := hex
      have hs := hstep c
      rw [e] at hs
      exact ⟨c, mapWith em rest s', hs.2⟩
    · intro c
      have hs := hstep c
      cases e : step (em.pullWorld W).toFixed S c s with
      | next s' => rw [e] at hs; exact .inr (.inr ⟨mapWith em rest s', hs.2⟩)
      | noChoice => rw [e] at hs; exact .inl hs
      | fin fe =>
        cases fe with
        | trap k st m =>
          cases k <;> cases st <;> rw [e] at hs <;> try cases hs
          exact .inr (.inl ⟨m, hs⟩)
        | ret _ _ => rw [e] at hs; cases hs
        | wrong _ => rw [e] at hs; cases hs
      | ask _ _ _ => rw [e] at hs; cases hs
    · intro c t' ht'
      have hs := hstep c
      cases e : step (em.pullWorld W).toFixed S c s with
      | next s' =>
        rw [e] at hs
        rw [hs.2] at ht'
        cases ht'
        exact ih c s' e hs.1
      | noChoice => rw [e] at hs; rw [hs] at ht'; cases ht'
      | fin fe =>
        cases fe with
        | trap k st m =>
          cases k <;> cases st <;> rw [e] at hs <;> try cases hs
          rw [hs] at ht'; cases ht'
        | ret _ _ => rw [e] at hs; cases hs
        | wrong _ => rw [e] at hs; cases hs
      | ask _ _ _ => rw [e] at hs; cases hs

private theorem spec_has_fn {W : World} {S : Module} {f : FnId} {as : List Val} {m : Mem} {post : Post}
    (h : Spec W S f as m post) : ∃ g, S.fn? f = some g := by
  obtain ⟨c, hc⟩ := h.enters
  obtain ⟨fr, n, he⟩ := hc .none
  unfold enter at he
  cases hb : S.block? f 0 with
  | none => rw [hb] at he; cases he
  | some _ =>
    obtain ⟨g, _, hg, _, _⟩ := block?_fn? hb
    exact ⟨g, hg⟩

theorem Embed.spec {S T : Module} {em : EmbedMap} {fs : List FnId} {fuel : Nat}
    (hok : Embed.check S T em fs fuel = true) {f : FnId} (hf : f ∈ fs)
    {as : List Val} {m : Mem} {post : Post}
    (h : ∀ W : World, Spec W S f as m post) (W : World) :
    Spec W T (em.fnAt f) as m post := by
  have hS := h (em.pullWorld W)
  obtain ⟨g, hg⟩ := spec_has_fn hS
  constructor
  · obtain ⟨c, hc⟩ := hS.enters
    refine ⟨c, fun d => ?_⟩
    obtain ⟨fr, n, he⟩ := hc d
    have hes := enter_sim hok hf hg c as d m
    rw [he] at hes
    cases ht : enter T c (em.fnAt f) as d m with
    | bad => rw [ht] at hes; cases hes
    | noRoom => rw [ht] at hes; cases hes
    | go fr' n' => exact ⟨fr', n', rfl⟩
  · intro c d hb
    have hes := enter_sim hok hf hg c as d m
    rw [hb] at hes
    cases he : enter S c f as d m with
    | bad => exact hS.good c d he
    | noRoom => rw [he] at hes; cases hes
    | go _ _ => rw [he] at hes; cases hes
  · intro c d fr' n rest ht
    have hes := enter_sim hok hf hg c as d m
    rw [ht] at hes
    cases he : enter S c f as d m with
    | bad => rw [he] at hes; cases hes
    | noRoom => rw [he] at hes; cases hes
    | go fr n' =>
      rw [he] at hes
      obtain ⟨rfl, rfl⟩ := hes
      have hfn : fr.fn = f := by
        have h' := he
        unfold enter at h'
        cases hb0 : S.block? f 0 with
        | none => rw [hb0] at h'; cases h'
        | some b0 =>
          rw [hb0] at h'
          dsimp only at h'
          split at h'
          · cases h'
          · cases hp0 : place (slotLays S.tab.types b0) c.slots m.live with
            | none => rw [hp0] at h'; cases h'
            | some _ => rw [hp0] at h'; cases h'; rfl
      have hso : StateOk fs ⟨[fr], n⟩ := fun x hx => by
        simp only [List.mem_singleton] at hx
        rw [hx, hfn]
        exact hf
      have hm := must_sim W hok (rest := rest) hso (hS.runs c d fr n [] he)
      simpa only [mapWith, List.map_cons, List.map_nil, List.singleton_append] using hm

theorem Embed.gives {S T : Module} {em : EmbedMap} {fs : List FnId} {fuel : Nat}
    (hok : Embed.check S T em fs fuel = true) {f : FnId} (hf : f ∈ fs)
    {as : List Val} {m : Mem} {post : Post}
    (h : ∀ W : World, Spec W S f as m post) (W : World) :
    Gives W T (em.fnAt f) as m post :=
  (Embed.spec hok hf h W).gives

theorem Embed.callee {S T : Module} {em : EmbedMap} {fs : List FnId} {fuel : Nat}
    (hok : Embed.check S T em fs fuel = true) {f : FnId} (hf : f ∈ fs)
    {as : List Val} {m : Mem} {v : Option Val} {n : Mem} {K : Post}
    {x : Fn} {bs : Array Block} {ty : Option Ty}
    (h : ∀ W : World, Spec W S f as m fun v' n' => v' = v ∧ n' = n)
    (hx : T.fn? (em.fnAt f) = some x) (hb : x.body = some bs)
    (ha : takes T.tab.types x.head.params as = true) (hr : Fn.gives x ty = true) (W : World) :
    Callee W T ty (em.fnAt f) as m K ↔ K v n :=
  Callee.iff (Embed.spec hok hf h W) hx hb ha hr

end Ir.Code

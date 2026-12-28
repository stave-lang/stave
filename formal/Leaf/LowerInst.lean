import Leaf.LowerPlain
import Leaf.LowerMem
import Leaf.LowerField

set_option autoImplicit false

namespace Leaf.Lower

open A64Leaf (isScalarTy scalarByteWidth ValRep)
open Leaf (Image bytes_length bytes_get)
open Leaf.Agg (Kit ev ev_opnd Does LoadOk castTo inst splitInst Filled ByteIn image_iff fit_get gives quiet slotted)
open Ir.Wf (Sane solid rankAt inner)

variable {F : Ir.Fixed} {B : Ir.Tables} {K : Tools} {r : Array Nat}

def Stray (F : Ir.Fixed) (B : Ir.Tables) (js : List Ir.Inst) (e : Ir.Env) (m : Ir.Mem) : Prop :=
  ∃ e1 ks j rest, js = ks ++ j :: rest ∧ Does F B ks e m e1 m ∧ j.op ≠ .slot ∧ LoadOk B j e1 m ∧ j.site = none ∧
    ∀ fill, Ir.act F B m fill j.op j.ty j.tys (j.args.map (Ir.opnd F B e1)) = .trap .divByZero

def Follows (F : Ir.Fixed) (B : Ir.Tables) (js : List Ir.Inst) (site : Option Nat) (e : Ir.Env) (m : Ir.Mem) (Q : Option Ir.Val → Ir.Env → Prop) :
    Ir.Act → Prop
  | .val v m1 => (∃ e1 m2, Does F B js e m e1 m2 ∧ m1.Less m2 ∧ m2.live = m1.live ∧ Q v e1) ∨ Stray F B js e m
  | .trap k => ∃ j fill, js = [j] ∧ j.op ≠ .slot ∧ j.site = site ∧ LoadOk B j e m ∧
      Ir.act F B m fill j.op j.ty j.tys (j.args.map (Ir.opnd F B e)) = .trap k
  | .wrong _ => True
  | _ => False

theorem plain_follows {D : Dict} {e e' : Ir.Env} {m m' : Ir.Mem} {i : Ir.Inst} {as : List Arg} (R : Rel B.types D e e')
    (h : argsOf B.types D i.args i.tys = some as)
    (hp : as.all (fun a => isScalarTy B.types a.1 && a.2.length == 1) = true) (hg : gives i.op = true ∨ quiet i.op = true)
    (hw : i.op = .load ∨ i.op = .threadBlock → isScalarTy B.types (i.ty.getD 0) = true ∧ widthOk B.types (i.ty.getD 0) = true)
    (hm : m.Less m') (hlive : m'.live = m.live) (hl : LoadOk B i e m) (fill : Ir.Raw) {Q : Option Ir.Val → Ir.Env → Prop}
    (hQ : ∀ v m1, Ir.act F B m fill i.op i.ty i.tys (i.args.map (Ir.opnd F B e)) = .val v m1 → Q v (e'.set i.res v)) :
    Follows F B [{ i with args := as.flatMap (·.2) }] i.site e' m' Q
      (Ir.act F B m fill i.op i.ty i.tys (i.args.map (Ir.opnd F B e))) := by
  obtain ⟨h1, h2⟩ := plain_ok (F := F) R h hp hg hw hm hl fill
  have hs := Leaf.Agg.gives_slot hg
  have hc := Leaf.Agg.act_calm (F := F) (B := B) (m := m) (fill := fill) (ty := i.ty) (tys := i.tys) (as := i.args.map (Ir.opnd F B e)) hg
  have hlv := fun v m1 h => Ir.act_live F B m fill i.op i.ty i.tys (i.args.map (Ir.opnd F B e)) (v := v) (m' := m1) h
  revert h2 hQ hc hlv
  generalize Ir.act F B m fill i.op i.ty i.tys (i.args.map (Ir.opnd F B e)) = A
  generalize ha' : Ir.act F B m' fill i.op i.ty i.tys ((as.flatMap (·.2)).map (Ir.opnd F B e')) = A'
  intro hQ h2 hc hlv
  cases h2 with
  | @val v n1 m1 hx =>
    have hlv' := Ir.act_live F B m' fill i.op i.ty i.tys _ ha'
    exact .inl ⟨_, m1, .cons (fill := fill) hs ha' h1 .nil, hx, by rw [hlv', hlive, hlv _ _ rfl], hQ v n1 rfl⟩
  | wrong => trivial
  | same _ hn =>
    cases A with
    | val v n1 => exact absurd rfl (hn v n1)
    | trap k => exact ⟨_, fill, rfl, hs, rfl, h1, ha'⟩
    | wrong => trivial
    | call g xs st => exact absurd rfl (hc.1 g xs st)
    | ask o xs => exact absurd rfl (hc.2 o xs)

theorem bv_back (x : BitVec 8) : BitVec.ofNat 8 (UInt8.ofNat x.toNat).toNat = x := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem has_some {e : Ir.Env} {a : Arg} {v : Ir.Val} (h : Has B.types e a v) : ∀ o ∈ a.2, (ev B.types e o).isSome = true := by
  intro o ho
  cases hs : isScalarTy B.types a.1 with
  | true =>
    obtain ⟨o', h1, h2⟩ := h.one hs
    rw [h1] at ho
    rw [List.mem_singleton.mp ho, h2]; rfl
  | false =>
    obtain ⟨ws, h1, _⟩ := h.many hs
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ho
    obtain ⟨w, _, h2, _⟩ := ints_at h1 (List.getElem?_eq_getElem hk)
    rw [h2]; rfl

theorem image_same {cs : Ir.Cells} {ws vs : List (BitVec 64)} (h : Image cs ws) (k : Image cs vs) (hd : ∀ j, j < cs.length → ∃ b, cs[j]? = some (some b))
    (h8 : cs.length % 8 = 0) : ws = vs := by
  have h1 := image_iff.mp h
  have h2 := image_iff.mp k
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < ws.length
  · have hj : i < vs.length := by omega
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
    refine congrArg some (word_ext fun j hj8 => ?_)
    obtain ⟨b, hb⟩ := hd (8 * i + j) (by omega)
    have a1 := h1.2 _ b hb ws[i] (by rw [show (8 * i + j) / 8 = i by omega]; exact List.getElem?_eq_getElem hi)
    have a2 := h2.2 _ b hb vs[i] (by rw [show (8 * i + j) / 8 = i by omega]; exact List.getElem?_eq_getElem hj)
    rw [show (8 * i + j) % 8 = j by omega] at a1 a2
    exact a1.trans a2.symm
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

theorem fat_key {T : Ir.Types} {t : Ir.Ty} (h : Ir.Wf.fat T t = true) : ∃ s u, (T.key t = .ref s u ∨ T.key t = .ptr s u) ∧ T.wide u = true := by
  unfold Ir.Wf.fat at h
  split at h
  · rename_i s u hk; exact ⟨s, u, .inl hk, h⟩
  · rename_i s u hk; exact ⟨s, u, .inr hk, h⟩
  · cases h

theorem fat_image {T : Ir.Types} {t : Ir.Ty} (h : Ir.Wf.fat T t = true) (hz : (T.lay t).size = 16) (a n : BitVec 64) :
    isScalarTy T t = false ∧ Image (T.store t (.fat a n)) [a, n] := by
  obtain ⟨s, u, hk, hw⟩ := fat_key h
  have hs : isScalarTy T t = false := by
    unfold isScalarTy
    rcases hk with h | h <;> simp [h, hw]
  have := Leaf.words_slice hk hw hz a n
  unfold Leaf.Words at this
  rw [ite_eq_right (by rw [hs]; decide)] at this
  exact ⟨hs, this.2⟩

theorem fat_cells {T : Ir.Types} {t : Ir.Ty} (h : Ir.Wf.fat T t = true) (hz : (T.lay t).size = 16) (a n : BitVec 64) {j : Nat} (hj : j < 16) :
    ∃ b, (T.store t (.fat a n))[j]? = some (some b) := by
  obtain ⟨s, u, hk, hw⟩ := fat_key h
  unfold Ir.Types.store Ir.Types.depth Ir.Types.encode
  dsimp only
  rw [hz]
  refine fit_cell ?_ hj
  have hl : (Ir.cells (Ir.bytes 8 a.toNat ++ Ir.bytes 8 n.toNat)).length = 16 := by simp [Ir.cells, bytes_length]
  have : ∃ b, (Ir.cells (Ir.bytes 8 a.toNat ++ Ir.bytes 8 n.toNat))[j]? = some (some b) := by
    unfold Ir.cells
    rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa [bytes_length] using hj)]
    exact ⟨_, rfl⟩
  rcases hk with hk | hk <;> rw [hk] <;> dsimp only <;> rw [ite_eq_left hw] <;> exact this

theorem fat_words {e : Ir.Env} {t : Ir.Ty} {p q : Ir.Opnd} {x : Ir.Val} (h : Ir.Wf.fat B.types t = true) (hz : (B.types.lay t).size = 16)
    (hx : Has B.types e (t, [p, q]) x) : ∃ a n, x = .fat a n ∧ ev B.types e p = some (.int (a.toNat : Int)) ∧ ev B.types e q = some (.int (n.toNat : Int)) := by
  obtain ⟨a, n, rfl⟩ := Ir.Wf.ok_fat h hx.ok
  obtain ⟨hs, hi⟩ := fat_image h hz a n
  obtain ⟨ws, h1, h2⟩ := hx.many hs
  have hl : (B.types.store t (.fat a n)).length = 16 := by rw [Ir.store_length, hz]
  have := image_same h2 hi (fun j hj => fat_cells h hz a n (by rw [← hl]; exact hj)) (by rw [hl])
  subst this
  simp only [List.map_cons, List.map_nil, ints, List.cons.injEq, and_true] at h1
  exact ⟨a, n, rfl, h1.1, h1.2⟩

theorem members_eq {T : Ir.Types} {t : Ir.Ty} {us : List Ir.Ty} (h : fieldTys T t = some us) : T.members t = us ∧ Ir.Wf.record T t = true ∧
    ∀ u n, T.key t ≠ .array u n := by
  unfold fieldTys at h
  unfold Ir.Types.members Ir.Wf.record
  split at h
  · rename_i hk; cases h; rw [hk]; exact ⟨rfl, rfl, nofun⟩
  · rename_i hk
    split at h
    · rename_i hs; cases h; rw [hk]; dsimp only; rw [hs]; exact ⟨rfl, rfl, nofun⟩
    · cases h
  · cases h

theorem struct_not {T : Ir.Types} {t : Ir.Ty} {us : List Ir.Ty} (h : fieldTys T t = some us) : isScalarTy T t = false :=
  Leaf.Agg.struct_scalar h

theorem some_inj {as : List Arg} {us : List Ir.Ty} (h : us.map some = as.map fun a => some a.1) : us = as.map (·.1) := by
  have : us.map some = (as.map (·.1)).map some := by rw [h, List.map_map]; rfl
  exact List.map_inj_right (fun _ _ h => Option.some.inj h) |>.mp this

section Res

variable {nm : Nat → Ir.Vid} (hi : ∀ i j, nm i = nm j → i = j) {m m' : Ir.Mem} {N : Nat} {e' : Ir.Env} {as : List Arg} {xs : List Ir.Val}
  {i : Ir.Inst} {t : Ir.Ty} {rr : Ir.Vid} {js : List Ir.Inst} {os : List Ir.Opnd} {n : Nat}

abbrev Gives (B : Ir.Tables) (t : Ir.Ty) (os : List Ir.Opnd) (v : Option Ir.Val) (e1 : Ir.Env) : Prop := ∃ x, v = some x ∧ Has B.types e1 (t, os) x

theorem fields_fill {us : List Ir.Ty} {qs : List Nat} {ws : List (BitVec 64)} {cur n : Nat} (hV : Vals B.types e' as xs) (hus : us = as.map (·.1))
    (hlaid : laidOk B.types n cur us qs = true)
    (hb : ∀ p ∈ fieldPieces B.types as qs, ∀ d, d < p.2.1 → ∀ b : UInt8, byteAt (wordOf B.types e' p.2.2) d = BitVec.ofNat 8 b.toNat →
      ByteIn ws (p.1 + d) b) : Filled B.types.store (slotted us qs xs) ws := by
  intro k u q x hk j b hj
  obtain ⟨⟨h1, h2⟩, h3⟩ := slot_at.mp hk
  rw [hus, List.getElem?_map] at h1
  cases ha : as[k]? with
  | none => rw [ha] at h1; cases h1
  | some a =>
    rw [ha] at h1
    obtain ⟨u', os⟩ := a
    cases h1
    have hx := hV.at ha h3
    obtain ⟨p, hp, d, hd, he, hby⟩ := piece_fill (q := q) hx (laid_at hlaid (by rw [hus, List.getElem?_map, ha]; rfl) h2).2.2 hj
    rw [he]
    exact hb p (field_mem ha h2 p hp) d hd b hby

include hi in
theorem make_ok (S : Sane B.types r) (hK : K.Ok B.types) (hV : Vals B.types e' as xs) (hfar : ∀ a ∈ as, ∀ o ∈ a.2, Far nm N o)
    (ht : solid r t = true) {us : List Ir.Ty} (hus : fieldTys B.types t = some us) (hue : us = as.map (·.1))
    (hlaid : laidOk B.types (B.types.lay t).size 0 us ((B.types.lay t).offs.headD []) = true) (hok : B.types.ok t (.agg xs))
    (h : build K nm (wordsOf B.types t) (fieldPieces B.types as ((B.types.lay t).offs.headD [])) = some (js, os, n)) (hn : n ≤ N) :
    ∃ e1, Does F B js e' m' e1 m' ∧ Has B.types e1 (t, os) (.agg xs) := by
  obtain ⟨e1, ws, d, h1, h2, h3⟩ := build_ok (F := F) (m := m') hK hi (e := e') (N := N) (fun p hp => by
    obtain ⟨a, ha, hm⟩ := pieces_opnd p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    have hkx : k < xs.length := by rw [← hV.length]; exact hk
    exact ⟨hfar _ ha _ hm, has_some (hV.at (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hkx)) _ hm⟩) h hn
  refine ⟨e1, d, has_words (struct_not hus) hok h1 ?_⟩
  rw [store_struct S ht hus]
  have hsl := fun u v => Ir.store_length B.types u v
  exact (Leaf.Agg.image_fields (laid_spread hsl hlaid) (laid_inside hsl hlaid)).mpr ⟨h2, fields_fill hV hue hlaid h3⟩

include hi in
theorem array_ok (S : Sane B.types r) (hK : K.Ok B.types) (hV : Vals B.types e' as xs) (hfar : ∀ a ∈ as, ∀ o ∈ a.2, Far nm N o)
    (ht : solid r t = true) {p : List Ir.Ty × List Nat} (hus : arrayTys B.types t = some p) (hue : p.1 = as.map (·.1))
    (hlaid : laidOk B.types (B.types.lay t).size 0 p.1 p.2 = true) (hok : B.types.ok t (.agg xs))
    (h : build K nm (wordsOf B.types t) (fieldPieces B.types as p.2) = some (js, os, n)) (hn : n ≤ N) :
    ∃ e1, Does F B js e' m' e1 m' ∧ Has B.types e1 (t, os) (.agg xs) := by
  obtain ⟨e1, ws, d, h1, h2, h3⟩ := build_ok (F := F) (m := m') hK hi (e := e') (N := N) (fun p hp => by
    obtain ⟨a, ha, hm⟩ := pieces_opnd p hp
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    have hkx : k < xs.length := by rw [← hV.length]; exact hk
    exact ⟨hfar _ ha _ hm, has_some (hV.at (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hkx)) _ hm⟩) h hn
  refine ⟨e1, d, has_words (array_not hus) hok h1 ?_⟩
  rw [store_array S ht hus (by rw [hue, List.length_map]; exact hV.length.symm)]
  have hsl := fun u v => Ir.store_length B.types u v
  exact (Leaf.Agg.image_fields (laid_spread hsl hlaid) (laid_inside hsl hlaid)).mpr ⟨h2, fields_fill hV hue hlaid h3⟩

include hi in
theorem enum_ok (S : Sane B.types r) (hK : K.Ok B.types) (hV : Vals B.types e' as xs) (hfar : ∀ a ∈ as, ∀ o ∈ a.2, Far nm N o)
    (ht : solid r t = true) {v : Nat} {us : List Ir.Ty} (hus : variantTys B.types t v = some us) (hue : us = as.map (·.1))
    (hlaid : laidOk B.types (B.types.lay t).size 4 us ((B.types.lay t).offs.getD v []) = true) (h4 : 4 ≤ (B.types.lay t).size)
    (hok : B.types.ok t (.enm v xs)) (hv : v < 2 ^ 32)
    (h : build K nm (wordsOf B.types t) ((0, 4, .int v none) :: fieldPieces B.types as ((B.types.lay t).offs.getD v [])) = some (js, os, n))
    (hn : n ≤ N) : ∃ e1, Does F B js e' m' e1 m' ∧ Has B.types e1 (t, os) (.enm v xs) := by
  obtain ⟨d, as', vs, hk, hsh, hvs⟩ := variantTys_enum hus
  obtain ⟨e1, ws, d, h1, h2, h3⟩ := build_ok (F := F) (m := m') hK hi (e := e') (N := N) (fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨nofun, rfl⟩
    · obtain ⟨a, ha, hm⟩ := pieces_opnd p hp
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
      have hkx : k < xs.length := by rw [← hV.length]; exact hk
      exact ⟨hfar _ ha _ hm, has_some (hV.at (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem hkx)) _ hm⟩) h hn
  have hs : isScalarTy B.types t = false := by unfold isScalarTy; rw [hk]
  refine ⟨e1, d, has_words hs hok h1 ?_⟩
  have hg : vs.getD v [] = us := by rw [List.getD_eq_getElem?_getD, hvs]; rfl
  rw [store_enum S ht hk hsh, hg]
  have hsl := fun u v => Ir.store_length B.types u v
  refine (Leaf.Agg.image_tagged (laid_spread hsl hlaid) (laid_inside hsl hlaid) h4).mpr ⟨h2, fun j hj => ?_,
    fields_fill hV hue hlaid fun p hp => h3 p (List.mem_cons_of_mem _ hp)⟩
  have := h3 _ List.mem_cons_self j hj (UInt8.ofNat (v / 256 ^ j)) (by
    have h5 := Leaf.byte_of_word (BitVec.ofNat 64 v) j
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h5
    unfold byteAt
    rw [show wordOf B.types e' (.int (v : Int) none) = BitVec.ofNat 64 v from
      int_word _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])]
    exact h5)
  rwa [Nat.zero_add] at this

theorem load_ok_all (S : Sane B.types r) (hK : K.Ok B.types) (hi : ∀ i j, nm i = nm j → i = j) {a : Ir.Opnd} {x : Ir.Val} (ha : ev B.types e' a = some x) (hfa : Far nm N a)
    (ht : solid r t = true) (hs : isScalarTy B.types t = false) (hex : exactTy B.types B.types.depth t = true) (hm : m.Less m') (hlive : m'.live = m.live)
    (hf : Leaf.Agg.Fits m) (hd : ∀ j, j < (B.types.lay t).size → (m.byte (x.word + BitVec.ofNat 64 j)).isSome = true)
    (h : loadAll K nm a (B.types.lay t).size 0 (wordsOf B.types t) 0 = some (js, os, n)) (hn : n ≤ N) (fill : Ir.Raw)
    (hr : m.reach x.word (B.types.lay t).size false = none) :
    ∃ e1, Does F B js e' m' e1 m' ∧ Has B.types e1 (t, os) (B.types.load t (m.raw x.word fill)) := by
  obtain ⟨e1, ws, d, _, h1, h2, h3⟩ := loads_ok (F := F) hK hi (m := m') (by unfold Leaf.Agg.Fits; rw [hlive]; exact hf) ha hfa (Ir.Mem.reach_less hm hr)
    (fun j hj => by obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hd j hj); rw [hm.1 _ _ hb]; rfl) h hn ha
  refine ⟨e1, d, has_words hs (Ir.Wf.load_ok S ht _) h1 (image_iff.mpr ⟨by rw [h2, Ir.store_length]; rfl, fun j b hj w hw => ?_⟩)⟩
  have hl := (List.getElem?_eq_some_iff.mp hj).1
  rw [Ir.store_length] at hl
  have hb := restore _ t _ 0 hex j b hj
  rw [Nat.zero_add] at hb
  have h4 := h3 (j / 8) w hw (j % 8) (by omega) (by omega)
  rw [show 0 + 8 * (j / 8) + j % 8 = j by omega] at h4
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (hd j hl)
  have h5 := (hm.1 _ _ hc).symm.trans h4
  have h6 : b = c := by rw [hb]; unfold Ir.Mem.raw; rw [hc]; rfl
  rw [h6, Option.some.inj h5]
  exact (bv_back (byteAt w (j % 8))).symm

end Res

theorem tag_image (S : Sane B.types r) {t : Ir.Ty} (hs : solid r t = true) (hsum : Ir.Wf.sums B.types t = true) (h4 : 4 ≤ (B.types.lay t).size) {k : Nat}
    {vs : List Ir.Val} {W : BitVec 64} {ws : List (BitVec 64)} (h : Image (B.types.store t (.enm k vs)) (W :: ws)) :
    W.setWidth 32 = BitVec.ofNat 32 k := by
  refine (Leaf.Agg.tag_word (ws := W :: ws)).mp (fun j hj => ?_) W rfl
  refine (image_iff.mp h).2 j _ ?_
  unfold Ir.Wf.sums at hsum
  split at hsum
  · rename_i hk
    split at hsum
    · rename_i hsh
      rw [store_enum S hs hk hsh]
      refine fit_get.mpr ⟨by omega, ?_⟩
      rw [List.getElem?_append_left (by simp [Ir.cells, bytes_length]; omega)]
      unfold Ir.cells
      rw [List.getElem?_map, bytes_get _ _ _ hj]
      rfl
    · cases hsum
  · cases hsum

theorem sums_scalar {t : Ir.Ty} (h : Ir.Wf.sums B.types t = true) : isScalarTy B.types t = false := by
  unfold Ir.Wf.sums at h
  unfold isScalarTy
  split at h
  · rename_i hk; rw [hk]
  · cases h

theorem getD_arg {f : Ir.Opnd → Ir.Val} {os : List Ir.Opnd} {k : Nat} {o : Ir.Opnd} (h : os[k]? = some o) (d : Ir.Val) :
    (os.map f).getD k d = f o := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, h]; rfl

theorem done {js : List Ir.Inst} {site : Option Nat} {e e1 : Ir.Env} {m m' : Ir.Mem} {t : Ir.Ty} {os : List Ir.Opnd} {x : Ir.Val}
    (hm : m.Less m') (hlive : m'.live = m.live) (d : Does F B js e m' e1 m') (h : Has B.types e1 (t, os) x) :
    Follows F B js site e m' (Gives B t os) (.val (some x) m) := .inl ⟨e1, m', d, hm, hlive, x, rfl, h⟩

theorem res_ok (S : Sane B.types r) (hK : K.Ok B.types) {D : Dict} {e e' : Ir.Env} {m m' : Ir.Mem} (R : Rel B.types D e e') {i : Ir.Inst}
    {as : List Arg} (ha : argsOf B.types D i.args i.tys = some as) {t : Ir.Ty} {rr : Ir.Vid} (hrr : i.res = some rr) (hty : i.ty = some t)
    (hfine : fine B.types r i t = true) {nm : Nat → Ir.Vid} (hi : ∀ i j, nm i = nm j → i = j) {N : Nat}
    (hfar : ∀ a ∈ as, ∀ o ∈ a.2, Far nm N o) (hm : m.Less m') (hlive : m'.live = m.live) (hf : Leaf.Agg.Fits m) (hl : LoadOk B i e m)
    {js : List Ir.Inst} {os : List Ir.Opnd} {n : Nat} (h : lowerRes B.types K nm i rr t as = some (js, os, n)) (hn : n ≤ N) (fill : Ir.Raw) :
    i.op ≠ .slot ∧ Follows F B js i.site e' m' (Gives B t os) (Ir.act F B m fill i.op i.ty i.tys (i.args.map (Ir.opnd F B e))) := by
  obtain ⟨hts, hpar, _, hsol, hval⟩ := fine_parts hfine
  obtain ⟨hV, hvt⟩ := args_vals (F := F) R ha
  have hok := fun hs v m1 h => fine_ok (F := F) S R hfine ha hs (m := m) (fill := fill) (v := v) (m1 := m1) h
  have hplain : ∀ {js os n}, plain B.types i as = some (js, os, n) → gives i.op = true → isScalarTy B.types t = true → widthOk B.types t = true →
      i.op ≠ .slot ∧ Follows F B js i.site e' m' (Gives B t os) (Ir.act F B m fill i.op i.ty i.tys (i.args.map (Ir.opnd F B e))) := by
    intro js os n hp hg hs hw
    obtain ⟨p1, rfl, rfl, _⟩ := plain_parts hp
    have hns := Leaf.Agg.gives_slot (.inl hg)
    refine ⟨hns, plain_follows R ha p1 (.inl hg) (fun _ => by rw [hty]; exact ⟨hs, hw⟩) hm hlive hl fill fun v m1 hv => ?_⟩
    rw [hty] at hv
    obtain ⟨x, rfl, hx⟩ := hok hns v m1 hv
    rw [hrr]
    exact ⟨x, rfl, has_scalar hs hx Leaf.Agg.ev_set⟩
  have hso : ∀ a ∈ as, solid r a.1 = true := fun a ha => by
    have : some a.1 ∈ i.tys := by rw [← hvt]; exact List.mem_map_of_mem ha
    exact hsol _ this
  rw [hty]
  rw [hty] at hplain
  generalize hxs : i.args.map (Ir.opnd F B e) = xs at hV hok hplain ⊢
  have hlo : i.op = .load → ∀ x0 rest, xs = x0 :: rest → ∀ j, j < (B.types.lay t).size → (m.byte (x0.word + BitVec.ofNat 64 j)).isSome = true := by
    intro h1 x0 rest h2 j hj
    have := hl.1 h1 j (by rw [hty]; exact hj)
    rw [zero_opnd (F := F) R ha, ← map_first (f := Ir.opnd F B e) rfl, hxs, h2] at this
    exact this
  unfold lowerRes at h
  split at h
  · rename_i p a hop
    rw [hop] at hok hval ⊢
    refine ⟨nofun, ?_⟩
    cases hV with
    | @cons _ _ x0 _ h0 hr =>
    cases hr
    have hld := hlo hop x0 [] rfl
    split at h
    · rename_i hs
      split at h
      · rename_i hk
        split at h
        · rename_i hc
          cases h
          obtain ⟨o, h1, h2⟩ := h0.one hc.2
          cases h1
          change Follows F B _ _ _ _ _ (Ir.loadAt B.types m fill x0.word t)
          unfold Ir.loadAt
          split
          · trivial
          · rename_i hr
            have kb := kit_byte hK
            have hbz := (Leaf.Agg.byte_key kb).2
            rw [hc.1] at hr hld
            have h3 := Ir.Mem.reach_less hm hr
            obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hld 0 (by omega))
            have d1 := Leaf.Agg.do_load (F := F) (B := B) (t := K.kit.byte) (r := nm 0) (tys := i.tys) (e' := e') (m := m') fill h2 (by rw [hbz]; exact h3)
              (by rw [hbz]; intro j hj; obtain rfl : j = 0 := by omega
                  rw [hm.1 _ _ hb]; rfl) .nil
            rw [Leaf.Agg.load_byte kb] at d1
            have hb1 : (m'.raw x0.word fill) 0 = b := by unfold Ir.Mem.raw; rw [hm.1 _ _ hb]; rfl
            have hb2 : (m.raw x0.word fill) 0 = b := by unfold Ir.Mem.raw; rw [hb]; rfl
            rw [hb1] at d1
            have d2 := Leaf.Agg.do_ne (F := F) (t := t) (r := rr) (b := .int 0 none) (y := .int 0) (m := m') hk (Leaf.Agg.byte_key kb).1
              (Leaf.Agg.ev_set (T := B.types) (e := e') (r := nm 0) (x := .int (b.toNat : Int))) rfl .nil
            refine done hm hlive (Does.append (is := [_]) (js := [_]) d1 d2) (has_scalar hs (Ir.Wf.load_ok S hts _) ?_)
            rw [Leaf.Agg.ev_set, Leaf.Agg.load_bool hk, hb2, Leaf.Agg.same_zero]
            rfl
        · cases h
      · split at h
        · rename_i hw
          rw [hop] at hplain
          exact (hplain h rfl hs hw).2
        · cases h
    · rename_i hs
      split at h
      · rename_i hc
        obtain ⟨o, h1, h2⟩ := h0.one hc.2
        cases h1
        change Follows F B _ _ _ _ _ (Ir.loadAt B.types m fill x0.word t)
        unfold Ir.loadAt
        split
        · trivial
        · rename_i hr
          obtain ⟨e1, d, hx⟩ := load_ok_all (F := F) S hK hi h2 (hfar (p, [a]) List.mem_cons_self a List.mem_cons_self) hts (by simpa using hs) hc.1 hm hlive hf hld h hn fill hr
          exact done hm hlive d hx
      · cases h
  · rename_i hop
    rw [hop] at hok hval ⊢
    refine ⟨nofun, ?_⟩
    split at h
    · split at h
      · cases h
      · rename_i p hus
        split at h
        · rename_i hlaid
          obtain ⟨u, k, hk, hp⟩ := array_key hus
          unfold Ir.Wf.value at hval
          rw [hk] at hval
          simp only [Ir.Wf.need_ok, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hval
          rw [← hvt] at hval
          obtain ⟨x, hx, hxo⟩ := hok nofun (some (.agg xs)) m rfl
          cases hx
          obtain ⟨e1, d, hx⟩ := array_ok (F := F) (m' := m') hi S hK hV hfar hts hus
            (some_inj (by rw [hp, List.map_replicate]; exact (List.eq_replicate_iff.mpr ⟨hval.1, hval.2⟩).symm)) hlaid hxo h hn
          exact done hm hlive d hx
        · cases h
    · rename_i us hus
      dsimp only at h
      split at h
      · rename_i hlaid
        obtain ⟨g1, g2, g3⟩ := members_eq hus
        unfold Ir.Wf.value at hval
        split at hval
        · rename_i u n' hk; exact absurd hk (g3 u n')
        · simp only [Ir.Wf.need_ok, Bool.and_eq_true, beq_iff_eq] at hval
          rw [g1, ← hvt] at hval
          obtain ⟨x, hx, hxo⟩ := hok nofun (some (.agg xs)) m rfl
          cases hx
          obtain ⟨e1, d, hx⟩ := make_ok (F := F) (m' := m') hi S hK hV hfar hts hus (some_inj hval.2) hlaid hxo h hn
          exact done hm hlive d hx
      · cases h
  · rename_i v hop
    rw [hop] at hok hval ⊢
    refine ⟨nofun, ?_⟩
    split at h
    · cases h
    · rename_i us hus
      dsimp only at h
      split at h
      · rename_i hc
        obtain ⟨d, as', vs, hk, hsh, hvs⟩ := variantTys_enum hus
        unfold Ir.Wf.value Ir.Types.variant at hval
        rw [hk] at hval
        dsimp only at hval
        rw [hsh] at hval
        dsimp only at hval
        rw [hvs] at hval
        simp only [Ir.Wf.need_ok, beq_iff_eq] at hval
        rw [← hvt] at hval
        obtain ⟨x, hx, hxo⟩ := hok nofun (some (.enm v xs)) m rfl
        cases hx
        obtain ⟨k, vs', he, hk32, _⟩ := (Ir.Wf.ok_sum S hts (by unfold Ir.Wf.sums; rw [hk]; dsimp only; rw [hsh])).mp hxo
        cases he
        obtain ⟨e1, d, hx⟩ := enum_ok (F := F) (m' := m') hi S hK hV hfar hts hus (some_inj hval) hc.1 hc.2 hxo hk32 h hn
        exact done hm hlive d hx
      · cases h
  · rename_i ta os0 rest hop
    rw [hop] at hok hval ⊢
    refine ⟨nofun, ?_⟩
    cases hV with
    | @cons _ _ x0 xt h0 hr =>
    split at h
    · rename_i us k hus hk
      dsimp only at h
      split at h
      · rename_i u q hu hq
        split at h
        · rename_i hc
          obtain ⟨rfl, hlaid⟩ := hc
          have hsa := hso (ta, os0) List.mem_cons_self
          obtain ⟨g1, g2, _⟩ := members_eq hus
          obtain ⟨vs, hx0, hfit⟩ := (Ir.Wf.ok_record S hsa g2).mp h0.ok
          rw [g1] at hfit
          subst hx0
          obtain ⟨ws, hw1, hw2⟩ := h0.many (struct_not hus)
          dsimp only at hw1 hw2
          have hsl := fun u v => Ir.store_length B.types u v
          rw [store_struct S hsa hus] at hw2
          obtain ⟨hw3, hw4⟩ := (Leaf.Agg.image_fields (laid_spread hsl hlaid) (laid_inside hsl hlaid)).mp hw2
          have hkl : k < vs.length := by rw [← hfit.1]; exact (List.getElem?_eq_some_iff.mp hu).1
          have hvk := List.getElem?_eq_getElem hkl
          have hvo := hfit.2 k u _ hu hvk
          obtain ⟨e1, d, hx⟩ := field_ok (F := F) (m := m') hK hi (hfar (ta, os0) List.mem_cons_self) hw1 hvo
            (fun j b hj => hw4 k u q _ (slot_at.mpr ⟨⟨hu, hq⟩, hvk⟩) j b hj) h hn
          simp only [Option.bind_eq_some_iff] at hk
          obtain ⟨o1, ho1, hidx⟩ := hk
          have hb : ((Ir.Val.agg vs :: xt).getD 1 (.int 0)).toInt.toNat = k := by
            rw [← hxs, getD_arg ho1]
            exact Leaf.Agg.idx_val hidx F e
          change Follows F B _ _ _ _ _ (match vs[((Ir.Val.agg vs :: xt).getD 1 (.int 0)).toInt.toNat]? with
            | some v => Ir.Act.val (some v) m
            | none => .trap .bounds)
          rw [hb, hvk]
          exact done hm hlive d hx
        · cases h
      · cases h
    · cases h
  · rename_i ta w ws0 hop
    rw [hop] at hok hval ⊢
    refine ⟨nofun, ?_⟩
    cases hV with
    | @cons _ _ x0 _ h0 hr =>
    cases hr
    split at h
    · rename_i h4
      cases h
      unfold Ir.Wf.value at hval
      simp only [Ir.Wf.need_ok, Bool.and_eq_true, beq_iff_eq] at hval
      rw [← hvt] at hval
      have hsum : Ir.Wf.sums B.types ta = true := hval.2
      have hsa := hso (ta, w :: ws0) List.mem_cons_self
      obtain ⟨k, vs, hx0, hk32, _⟩ := (Ir.Wf.ok_sum S hsa hsum).mp h0.ok
      subst hx0
      obtain ⟨ws, hw1, hw2⟩ := h0.many (sums_scalar hsum)
      cases ws with
      | nil => cases hw1
      | cons W ws =>
        have ht := tag_image S hsa hsum h4 hw2
        have hwv : ev B.types e' w = some (.int (W.toNat : Int)) := (List.cons.inj hw1).1
        obtain ⟨x, hx, hxo⟩ := hok nofun (some (.int (k : Int))) m rfl
        cases hx
        refine done (x := .int (k : Int)) hm hlive (step_wrap (by rw [hval.1]; rfl) hwv) (has_scalar (by unfold isScalarTy; rw [hval.1]) hxo ?_)
        rw [Leaf.Agg.ev_set]
        unfold Ir.Cast.run
        dsimp only
        rw [hval.1]
        change some (Ir.Val.int ((Ir.IT.mk false 32).wrap (W.toNat : Int))) = _
        rw [wrap_back (z := (k : Int)) (by decide) (by decide) (by rw [Ir.Wf.IT.fits_iff]; simp [Ir.IT.lo, Ir.IT.hi]; omega) (by
          rw [ht, BitVec.ofInt_natCast]
          apply BitVec.eq_of_toNat_eq
          simp)]
    · cases h
  · rename_i v f ta w ws0 hop
    rw [hop] at hok hval ⊢
    refine ⟨nofun, ?_⟩
    cases hV with
    | @cons _ _ x0 _ h0 hr =>
    cases hr
    split at h
    · cases h
    · rename_i us hus
      dsimp only at h
      split at h
      · rename_i u q g hu hq hg
        split at h
        · rename_i hc
          obtain ⟨rfl, hlaid, h4⟩ := hc
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨⟨is2, os2, n2⟩, hfd, he⟩ := h
          cases he
          dsimp only at hn
          have hsa := hso (ta, w :: ws0) List.mem_cons_self
          obtain ⟨d, as', vl, hk, hsh, hvs⟩ := variantTys_enum hus
          have hsum : Ir.Wf.sums B.types ta = true := by unfold Ir.Wf.sums; rw [hk]; dsimp only; rw [hsh]
          obtain ⟨k, vs, hx0, hk32, hfit⟩ := (Ir.Wf.ok_sum S hsa hsum).mp h0.ok
          subst hx0
          obtain ⟨ws, hw1, hw2⟩ := h0.many (sums_scalar hsum)
          dsimp only at hw1 hw2
          cases ws with
          | nil => cases hw1
          | cons W ws =>
            have ht := tag_image S hsa hsum h4 hw2
            have hwv : ev B.types e' w = some (.int (W.toNat : Int)) := (List.cons.inj hw1).1
            have hgk := guard_ok (F := F) (m := m') hK hg hwv hk32 ht
            change Follows F B _ _ _ _ _ (if k = v then match vs[f]? with
              | some x => Ir.Act.val (some x) m
              | none => .wrong .stuck else .val (some _) m)
            by_cases hkv : k = v
            · rw [ite_eq_left hkv]
              subst hkv
              obtain ⟨e1, d1, k1⟩ := hgk.1 rfl
              have hgd : vl.getD k [] = us := by rw [List.getD_eq_getElem?_getD, hvs]; rfl
              have hvar : (Ir.Wf.variants B.types ta).getD k [] = us := by unfold Ir.Wf.variants; rw [hsh]; exact hgd
              rw [hvar] at hfit
              have hkl : f < vs.length := by rw [← hfit.1]; exact (List.getElem?_eq_some_iff.mp hu).1
              have hvk := List.getElem?_eq_getElem hkl
              have hsl := fun u v => Ir.store_length B.types u v
              rw [store_enum S hsa hk hsh, hgd] at hw2
              obtain ⟨hw3, _, hw4⟩ := (Leaf.Agg.image_tagged (laid_spread hsl hlaid) (laid_inside hsl hlaid) h4).mp hw2
              have hfo := hfar (ta, w :: ws0) List.mem_cons_self
              have hev1 : (w :: ws0).map (ev B.types e1) = ints (W :: ws) := by
                rw [← hw1]
                refine List.map_congr_left fun o ho => k1.ev fun v hv j _ hj => hfo o ho v hv j (by omega)
              obtain ⟨e2, d2, hx⟩ := field_ok (F := F) (m := m') (N := N - 4) hK (nm := fun n => nm (n + 4))
                (fun i j h => by have := hi _ _ h; omega) (fun o ho v hv j hj => hfo o ho v hv (j + 4) (by omega)) hev1 (hfit.2 f u _ hu hvk)
                (fun j b hj => hw4 f u q _ (slot_at.mpr ⟨⟨hu, hq⟩, hvk⟩) j b hj) hfd (by omega)
              rw [hvk]
              exact done hm hlive (Does.append d1 d2) hx
            · rw [ite_eq_right hkv]
              obtain ⟨e1, g3, j, rfl, d1, a1, a2, a3, a4⟩ := hgk.2 hkv
              refine .inr ⟨e1, g3, j, is2, ?_, d1, a1, a2, a3, a4⟩
              rw [List.append_assoc]; rfl
        · cases h
      · cases h
  · rename_i p a q b hop
    rw [hop] at hok hval ⊢
    refine ⟨nofun, ?_⟩
    cases hV with
    | @cons _ _ x0 _ h0 hr =>
    cases hr with
    | @cons _ _ x1 _ h1 hr =>
    cases hr
    split at h
    · rename_i hc
      obtain ⟨o, g1, g2⟩ := h0.one hc.1
      cases g1
      obtain ⟨o, g3, g4⟩ := h1.one hc.2.1
      cases g3
      have hfa : Ir.Wf.fat B.types t = true := by
        unfold Ir.Wf.value at hval
        simpa only [Ir.Wf.need_ok] using hval
      obtain ⟨e1, d, _, hv⟩ := emits_ok (F := F) (m := m') hK hi h hn (e0 := e') (e := e') (fun c hc o ho => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> simp only [Calc.opnds, List.mem_singleton] at ho <;> subst ho
        · exact ⟨hfar (p, [o]) (by simp) o (by simp), by rw [g2]; rfl⟩
        · exact ⟨hfar (q, [o]) (by simp) o (by simp), by rw [g4]; rfl⟩) (fun _ _ => rfl)
      obtain ⟨hs, him⟩ := fat_image hfa hc.2.2 x0.word x1.word
      refine done (x := .fat x0.word x1.word) hm hlive d (has_words hs (Ir.Wf.fat_ok hfa _ _) (ws := [x0.word, x1.word]) ?_ him)
      rw [hv]
      simp only [Calc.val, wordOf, g2, g4, Option.getD_some, List.map_cons, List.map_nil]
    · cases h
  · rename_i ta p q hop
    rw [hop] at hok hval ⊢
    refine ⟨nofun, ?_⟩
    cases hV with
    | @cons _ _ x0 _ h0 hr =>
    cases hr
    split at h
    · rename_i hc
      cases h
      obtain ⟨a, n', hx0, g1, g2⟩ := fat_words hc.2.2 hc.2.1 h0
      subst hx0
      obtain ⟨s, u, hk, hw⟩ := Leaf.Agg.thin_key hc.1
      have hth : Ir.Wf.thin B.types t = true := by unfold Ir.Wf.thin; rcases hk with hk | hk <;> rw [hk] <;> simp [hw]
      refine done (x := .addr a) hm hlive (Leaf.Agg.do_cast (Leaf.Agg.thin_opaque hk) g1 .nil) (has_scalar ?_ (Ir.Wf.addr_ok hth a) ?_)
      · unfold isScalarTy; rcases hk with hk | hk <;> rw [hk] <;> simp [hw]
      · rw [Leaf.Agg.ev_set, Leaf.Agg.cast_thin hk hw, int_word _ a rfl]
    · cases h
  · rename_i ta p q hop
    rw [hop] at hok hval ⊢
    refine ⟨nofun, ?_⟩
    cases hV with
    | @cons _ _ x0 _ h0 hr =>
    cases hr
    split at h
    · rename_i hc
      cases h
      unfold Ir.Wf.value at hval
      simp only [Ir.Wf.need_ok, Bool.and_eq_true] at hval
      rw [← hvt] at hval
      obtain ⟨a, n', hx0, g1, g2⟩ := fat_words (show Ir.Wf.fat B.types ta = true from hval.2) hc.2 h0
      subst hx0
      have hlk := (Leaf.Agg.len_key hc.1).1
      refine done (x := .int (n'.toNat : Int)) hm hlive (Leaf.Agg.do_cast (by rw [hlk]; rfl) g2 .nil) (has_scalar ?_ (Ir.Wf.word_nat hval.1 n') ?_)
      · unfold isScalarTy; rw [hlk]
      · rw [Leaf.Agg.ev_set, Leaf.Agg.cast_len hc.1, int_word _ n' rfl]
    · cases h
  · rename_i ta os0 hop
    split at h
    · split at h
      · rename_i hc
        rw [Bool.and_eq_true] at hc
        rw [hop] at hplain ⊢
        exact hplain h rfl hc.1 hc.2
      · cases h
    · rename_i hns
      rw [hop] at hok hval hpar ⊢
      refine ⟨nofun, ?_⟩
      split at h
      · rename_i p q
        cases hV with
        | @cons _ _ x0 _ h0 hr =>
        cases hr
        split at h
        · rename_i hc
          obtain ⟨a, n', hx0, g1, g2⟩ := fat_words hc.2 hc.1 h0
          subst hx0
          rw [Leaf.Agg.cast_act hpar] at hok ⊢
          split at h
          · rename_i hth
            cases h
            obtain ⟨s, u, hk, hw⟩ := Leaf.Agg.thin_key hth
            obtain ⟨x, hx, hxo⟩ := hok nofun _ _ rfl
            cases hx
            refine done hm hlive (Leaf.Agg.do_cast (Leaf.Agg.thin_opaque hk) g1 .nil) (has_scalar ?_ hxo ?_)
            · unfold isScalarTy; rcases hk with hk | hk <;> rw [hk] <;> simp [hw]
            · rw [Leaf.Agg.ev_set, Leaf.Agg.cast_thin hk hw, Leaf.Agg.cast_thin hk hw, int_word _ a rfl]; rfl
          · split at h
            · rename_i hwd
              cases h
              obtain ⟨s, u, hk, hw⟩ := Leaf.Agg.wide_key hwd.1
              obtain ⟨x, hx, hxo⟩ := hok nofun _ _ rfl
              cases hx
              have hrun : Ir.Cast.run B.types t .exact (.fat a n') = .fat a n' := by
                unfold Ir.Cast.run
                rcases hk with hk | hk <;> rw [hk] <;> dsimp only <;> rw [ite_eq_left hw]
              rw [hrun] at hxo ⊢
              have hfa : Ir.Wf.fat B.types t = true := by unfold Ir.Wf.fat; rcases hk with hk | hk <;> rw [hk] <;> exact hw
              obtain ⟨hs, him⟩ := fat_image hfa hwd.2 a n'
              exact done hm hlive .nil (has_words hs hxo (ws := [a, n']) (by rw [List.map_cons, List.map_cons, g1, g2]; rfl) him)
            · cases h
        · cases h
      · cases h
  · rename_i tc c ta as' tb bs hop
    split at h
    · rename_i hs
      split at h
      · rename_i hw
        rw [hop] at hplain ⊢
        exact hplain h rfl hs hw
      · cases h
    · rename_i hns
      rw [hop] at hok hval hpar ⊢
      refine ⟨nofun, ?_⟩
      split at h
      · rename_i hc
        obtain ⟨hc1, hc2, hc3⟩ := hc
        subst hc2
        subst hc3
        cases hV with
        | @cons _ _ x0 _ h0 hr =>
        cases hr with
        | @cons _ _ x1 _ h1 hr =>
        cases hr with
        | @cons _ _ x2 _ h2 hr =>
        cases hr
        obtain ⟨o, g1, g2⟩ := h0.one hc1
        cases g1
        rw [Leaf.Agg.select_act hpar]
        have hs : isScalarTy B.types tb = false := by simpa using hns
        obtain ⟨wa, a1, a2⟩ := h1.many hs
        obtain ⟨wb, b1, b2⟩ := h2.many hs
        obtain ⟨e1, d, _, _, hv⟩ := selects_ok (F := F) (B := B) (K := K) (m := m') hi g2 (hfar (tc, [c]) (by simp) c (by simp)) h hn
          (hfar (tb, as') (by simp)) (hfar (tb, bs) (by simp)) (fun _ _ => rfl) a1 b1
        refine done hm hlive d (has_words hs ?_ hv ?_)
        · cases x0.isTrue
          · exact h2.ok
          · exact h1.ok
        · cases x0.isTrue
          · exact b2
          · exact a2
      · cases h
  · split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      exact hplain h hc.1.1 hc.1.2 hc.2
    · cases h

end Leaf.Lower

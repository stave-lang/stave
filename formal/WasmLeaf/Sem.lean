import WasmLeaf.Ops

set_option autoImplicit false

namespace WasmLeaf

open Wasm (IntTy IntRel IntUn IntBin LoadOp Memory Value ValTy)
open Ir (IT Types Ty Val Key Op Act Tables Fixed)

def castT (T : Types) (t : Ty) (c : Ir.Cast) (a : Arg) : Option (Sh × List SV) :=
  match c, kind T t with
  | .exact, some (.int it) | .wrap, some (.int it) => (scal a.1 a.2).map fun p => (.int it, [⟨vt it.bits, castP p.1 it p.2⟩])
  | .exact, some .bool => match a with | (.bool, ss) => some (.bool, ss) | _ => none
  | .exact, some .ptr => (word a.1 a.2).map fun p => (.ptr, [⟨.i64, p⟩])
  | .exact, some .fat => match a with | (.fat, ss) => some (.fat, ss) | _ => none
  | .exact, some .code => match a with | (.code, ss) => some (.code, ss) | _ => none
  | _, _ => none

theorem kind_ptr {T : Types} {t : Ty} (h : kind T t = some .ptr) : ∃ w u, (T.key t = .ref w u ∨ T.key t = .ptr w u) ∧ T.wide u = false := by
  unfold kind at h
  split at h <;> first | (cases h; done) | skip
  · rename_i w u hk; split at h <;> cases h; exact ⟨w, u, .inl hk, by simp_all⟩
  · rename_i w u hk; split at h <;> cases h; exact ⟨w, u, .inr hk, by simp_all⟩

theorem kind_fat {T : Types} {t : Ty} (h : kind T t = some .fat) : ∃ w u, (T.key t = .ref w u ∨ T.key t = .ptr w u) ∧ T.wide u = true := by
  unfold kind at h
  split at h <;> first | (cases h; done) | skip
  · rename_i w u hk; split at h <;> cases h; exact ⟨w, u, .inl hk, by simp_all⟩
  · rename_i w u hk; split at h <;> cases h; exact ⟨w, u, .inr hk, by simp_all⟩

theorem kind_code {T : Types} {t : Ty} (h : kind T t = some .code) : ∃ ps r n, T.key t = .fn ps r n := by
  unfold kind at h
  split at h <;> first | (cases h; done) | skip
  · split at h <;> cases h
  · split at h <;> cases h
  · rename_i ps r n hk; exact ⟨_, _, _, hk⟩

theorem kind_key {T : Types} {t : Ty} {it : IT} (h : kind T t = some (.int it)) :
    (∃ s w, T.key t = .int s w) ∨ T.key t = .char := by
  unfold kind at h
  split at h <;> first | (cases h; done) | skip
  · rename_i s w hk; exact .inl ⟨s, w, hk⟩
  · rename_i hk; exact .inr hk
  all_goals (split at h <;> cases h)

theorem exact_int {T : Types} {t : Ty} {it : IT} (h : kind T t = some (.int it)) (v : Val) :
    Ir.Cast.run T t .exact v = .int (it.wrap v.toInt) := by
  obtain ⟨hit, _, hv⟩ := kind_int h
  rw [← hv, ← hit]
  unfold Ir.Cast.run
  rcases kind_key h with ⟨s, w, hk⟩ | hk <;> rw [hk] <;> cases v <;> rfl

theorem castT_ok {T : Types} {t : Ty} {c : Ir.Cast} {a : Arg} {θ : Env} {x : Val} {sh : Sh} {ss : List SV}
    (h : castT T t c a = some (sh, ss)) (hx : Is θ a.1 x a.2) : Is θ sh (c.run T t x) ss := by
  unfold castT at h
  split at h
  · rename_i it hk
    obtain ⟨p, h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    have hs := scal_ok hx h1
    rw [exact_int hk]
    exact ⟨_, _, rfl, rfl, castP_ok hs.2 (kind_int hk).2.1 hs.1, (kind_int hk).2.1⟩
  · rename_i it hk
    obtain ⟨p, h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    have hs := scal_ok hx h1
    obtain ⟨hit, hn, hv⟩ := kind_int hk
    show Is θ _ ((T.key t).val ((T.key t).it.wrap x.toInt)) _
    rw [hv, hit]
    exact ⟨_, _, rfl, rfl, castP_ok hs.2 hn hs.1, hn⟩
  · rename_i hk
    split at h
    · cases h
      obtain ⟨b, a, rfl, rfl, e⟩ := hx
      unfold Ir.Cast.run
      dsimp only
      rw [kind_bool hk]
      refine ⟨b, a, ?_, rfl, e⟩
      cases b <;> rfl
    · cases h
  · rename_i hk
    obtain ⟨p, h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    obtain ⟨w, u, h3, h4⟩ := kind_ptr hk
    refine ⟨x.word, p, ?_, rfl, word_ok hx h1⟩
    unfold Ir.Cast.run
    rcases h3 with h3 | h3 <;> rw [h3] <;> cases x <;> simp [h4, Val.word]
  · rename_i hk
    obtain ⟨w, u, h3, h4⟩ := kind_fat hk
    split at h
    · cases h
      obtain ⟨p, n, a, b, rfl, rfl, e⟩ := hx
      refine ⟨p, n, a, b, ?_, rfl, e⟩
      unfold Ir.Cast.run
      rcases h3 with h3 | h3 <;> rw [h3] <;> simp [h4]
    · cases h
  · rename_i hk
    obtain ⟨ps, r, n', h3⟩ := kind_code hk
    split at h
    · cases h
      obtain ⟨p, n, a, b, rfl, rfl, e⟩ := hx
      refine ⟨p, n, a, b, ?_, rfl, e⟩
      unfold Ir.Cast.run
      rw [h3]
      rfl
    · cases h
  · cases h

def pick (c : Tm) : List SV → List SV → List SV
  | a :: as, b :: bs => ⟨a.ty, mkIte c a.tm b.tm⟩ :: pick c as bs
  | _, _ => []

theorem pick_ok {θ : Env} {c : Tm} {sh : Sh} {x y : Val} {a b : List SV} {p : Bool} (hc : eval θ c ≠ 0 ↔ p = true)
    (ha : Is θ sh x a) (hb : Is θ sh y b) : Is θ sh (if p then x else y) (pick c a b) := by
  have key : ∀ s t : Tm, eval θ (mkIte c s t) = if p then eval θ s else eval θ t := by
    intro s t
    rw [mkIte_eval]
    cases p
    · have : eval θ c = 0 := Decidable.byContradiction fun e => by simp at hc; exact e hc
      simp [this]
    · rw [ite_eq_right (hc.mpr rfl)]; rfl
  cases sh with
  | int it =>
    obtain ⟨z, a, rfl, rfl, hi, hn⟩ := ha
    obtain ⟨w, b, rfl, rfl, hj, _⟩ := hb
    refine ⟨if p then z else w, _, by cases p <;> rfl, rfl, ⟨?_, ?_⟩, hn⟩
    · cases p; exact hj.fits; exact hi.fits
    · rw [key]; cases p; exact hj.ev; exact hi.ev
  | bool =>
    obtain ⟨z, a, rfl, rfl, e1⟩ := ha
    obtain ⟨w, b, rfl, rfl, e2⟩ := hb
    exact ⟨if p then z else w, _, by cases p <;> rfl, rfl, by rw [key, e1, e2]; cases p <;> rfl⟩
  | ptr =>
    obtain ⟨z, a, rfl, rfl, e1⟩ := ha
    obtain ⟨w, b, rfl, rfl, e2⟩ := hb
    exact ⟨if p then z else w, _, by cases p <;> rfl, rfl, by rw [key, e1, e2]⟩
  | fat =>
    obtain ⟨z, n, a, a', rfl, rfl, e1, e3⟩ := ha
    obtain ⟨w, m, b, b', rfl, rfl, e2, e4⟩ := hb
    exact ⟨if p then z else w, if p then n else m, _, _, by cases p <;> rfl, rfl, by rw [key, e1, e2], by rw [key, e3, e4]⟩
  | code =>
    obtain ⟨z, n, a, a', rfl, rfl, e1, e3⟩ := ha
    obtain ⟨w, m, b, b', rfl, rfl, e2, e4⟩ := hb
    exact ⟨if p then z else w, if p then n else m, _, _, by cases p <;> rfl, rfl, by rw [key, e1, e2], by rw [key, e3, e4]⟩

def offP (a : Arg) (n : Nat) : Option Sem :=
  (word a.1 a.2).map fun p => (some .ptr, .val [⟨.i64, mkAdd .i64 p (.const (BitVec.ofNat 64 n))⟩])

def satE (src : IT) (a : Tm) : Tm := if src.bits = 64 then a else ext src.signed a

def satL (src dst : IT) (a : Tm) : Plan :=
  if src.signed = true ∧ src.lo < dst.lo then
    .ite (mkRel .i64 .ltS (satE src a) (.const (BitVec.ofInt 64 dst.lo))) (.val [⟨vt dst.bits, .const (canon dst.bits dst.lo)⟩])
      (.val [⟨vt dst.bits, castP src dst a⟩])
  else .val [⟨vt dst.bits, castP src dst a⟩]

def satP (src dst : IT) (a : Tm) : Plan :=
  if dst.hi < src.hi then
    .ite (mkRel .i64 (if src.signed then .gtS else .gtU) (satE src a) (.const (BitVec.ofInt 64 dst.hi)))
      (.val [⟨vt dst.bits, .const (canon dst.bits dst.hi)⟩]) (satL src dst a)
  else satL src dst a

def satT (T : Types) (t : Ty) (c : Ir.Cast) (a : Arg) : Option Sem :=
  match c, kind T t with
  | .sat, some (.int it) => (scal a.1 a.2).map fun p => (some (.int it), satP p.1 it p.2)
  | _, _ => none

theorem satE_ok {src : IT} {θ : Env} {a : Tm} {z : Int} (hs : Any src) (ha : IsInt src θ a z) : eval θ (satE src a) = BitVec.ofInt 64 z := by
  unfold satE
  split
  · rename_i h; rw [ha.ev, h]; rfl
  · rename_i h
    rcases hs with rfl | hs
    · exact ext_ok1 ha
    · exact ext_ok h hs ha

theorem src_range {src : IT} (hs : Any src) : (src.signed = true → -9223372036854775808 ≤ src.lo ∧ src.hi < 9223372036854775808) ∧
    (src.signed = false → src.lo = 0 ∧ src.hi < 18446744073709551616) := by
  obtain ⟨s, n⟩ := src
  rcases hs with h | h | h | h | h
  · cases h; exact ⟨nofun, fun _ => by decide⟩
  all_goals (dsimp only at h; subst h; cases s <;> decide)

theorem dst_range {dst : IT} (hd : Size dst.bits) : -9223372036854775808 ≤ dst.lo ∧ dst.lo ≤ 0 ∧ 0 ≤ dst.hi ∧ dst.hi < 18446744073709551616 := by
  obtain ⟨s, n⟩ := dst
  rcases hd with h | h | h | h <;> (dsimp only at h; subst h; cases s <;> decide)

theorem slt_int {x y : Int} (hx : -9223372036854775808 ≤ x ∧ x < 9223372036854775808) (hy : -9223372036854775808 ≤ y ∧ y < 9223372036854775808) :
    (BitVec.ofInt 64 x).slt (BitVec.ofInt 64 y) = true ↔ x < y := by
  unfold BitVec.slt
  rw [decide_eq_true_eq, toInt_ofInt64 hx, toInt_ofInt64 hy]

theorem satL_ok {src dst : IT} {θ : Env} {a : Tm} {z : Int} (hs : Any src) (hd : Size dst.bits) (ha : IsInt src θ a z) (hz : z ≤ dst.hi) :
    Fine dst θ (.ok (dst.clamp z)) (satL src dst a) := by
  have hf := (fits_iff _ _).mp ha.fits
  have h1 := src_range hs
  have h2 := dst_range hd
  have same : dst.lo ≤ z → Fine dst θ (.ok (dst.clamp z)) (.val [⟨vt dst.bits, castP src dst a⟩]) := by
    intro k
    have h3 : dst.fits z = true := (fits_iff _ _).mpr ⟨k, hz⟩
    have h4 : dst.clamp z = z := by unfold IT.clamp; omega
    have h5 := castP_ok hs hd ha
    rw [wrap_id hd h3] at h5
    exact .val ⟨_, _, rfl, rfl, by rw [h4]; exact h5⟩
  unfold satL
  split
  · rename_i h
    have h3 := h1.1 h.1
    have key : eval θ (mkRel .i64 .ltS (satE src a) (.const (BitVec.ofInt 64 dst.lo))) ≠ 0 ↔ z < dst.lo := by
      rw [mkRel_eval, relV_ne, satE_ok hs ha]
      exact slt_int (by omega) (by omega)
    refine .split (fun k => ?_) (fun k => same ?_)
    · have k := key.mp k
      have h4 : dst.clamp z = dst.lo := by unfold IT.clamp; omega
      exact .val ⟨_, _, rfl, rfl, by rw [h4]; exact ⟨(fits_iff _ _).mpr ⟨by omega, by omega⟩, rfl⟩⟩
    · exact Int.not_lt.mp fun k' => key.mpr k' k
  · rename_i h
    refine same ?_
    cases hb : src.signed with
    | true => exact Int.le_trans (Int.not_lt.mp fun k => h ⟨hb, k⟩) hf.1
    | false => have := h1.2 hb; omega

theorem satP_ok {src dst : IT} {θ : Env} {a : Tm} {z : Int} (hs : Any src) (hd : Size dst.bits) (ha : IsInt src θ a z) :
    Fine dst θ (.ok (dst.clamp z)) (satP src dst a) := by
  have hf := (fits_iff _ _).mp ha.fits
  have h1 := src_range hs
  have h2 := dst_range hd
  unfold satP
  split
  · rename_i h
    have key : eval θ (mkRel .i64 (if src.signed then .gtS else .gtU) (satE src a) (.const (BitVec.ofInt 64 dst.hi))) ≠ 0 ↔ dst.hi < z := by
      rw [mkRel_eval, relV_ne, satE_ok hs ha]
      cases hb : src.signed with
      | true =>
        have h3 := h1.1 hb
        exact slt_int (x := dst.hi) (y := z) (by omega) (by omega)
      | false =>
        have h3 := h1.2 hb
        simp only [Bool.false_eq_true, ite_false, IntRel.eval, eval, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofInt, Nat.reducePow]
        omega
    refine .split (fun k => ?_) (fun k => satL_ok hs hd ha (Int.not_lt.mp fun k' => key.mpr k' k))
    have k := key.mp k
    have h4 : dst.clamp z = dst.hi := by unfold IT.clamp; omega
    exact .val ⟨_, _, rfl, rfl, by rw [h4]; exact ⟨(fits_iff _ _).mpr ⟨by omega, by omega⟩, rfl⟩⟩
  · exact satL_ok hs hd ha (by omega)

def satOp : Ir.Total → Option IntBin
  | .addSat => some .add | .subSat => some .sub | .mulSat => some .mul | _ => none

def clampP (s up down : Bool) (dst : IT) (e : Tm) : Plan :=
  let r := Plan.val [⟨vt dst.bits, mkLow e⟩]
  let low := if down then .ite (mkRel .i64 .ltS e (.const (BitVec.ofInt 64 dst.lo))) (.val [⟨vt dst.bits, .const (canon dst.bits dst.lo)⟩]) r else r
  if up then .ite (mkRel .i64 (if s then .gtS else .gtU) e (.const (BitVec.ofInt 64 dst.hi))) (.val [⟨vt dst.bits, .const (canon dst.bits dst.hi)⟩]) low
  else low

def satU (op : IntBin) (a b : Tm) : Plan :=
  match op with
  | .add => .ite (mkRel .i64 .ltU (mkBin .i64 .add a b) a) (.val [⟨.i64, .const (BitVec.ofInt 64 18446744073709551615)⟩]) (.val [⟨.i64, mkBin .i64 .add a b⟩])
  | .sub => .ite (mkRel .i64 .ltU a b) (.val [⟨.i64, .const (BitVec.ofInt 64 0)⟩]) (.val [⟨.i64, mkBin .i64 .sub a b⟩])
  | _ => .none

def satO (T : Types) (t : Ty) (o : Ir.Total) (as : List Arg) : Option Sem :=
  (satOp o).bind fun op => (intBin T t as).bind fun p =>
    if p.1 = ⟨false, 64⟩ ∧ op ≠ .mul then some (some (.int p.1), satU op p.2.1 p.2.2) else if p.1.bits = 64 then none else
      some (some (.int p.1), clampP p.1.signed (p.1.signed || op != .sub) (p.1.signed || op == .sub) p.1 (mkBin .i64 op (ext p.1.signed p.2.1) (ext p.1.signed p.2.2)))

def opP (T : Types) (L : Where) (op : Op) (ty : Option Ty) (tys : List (Option Ty)) (as : List Arg) : Option Sem :=
  let t := ty.getD 0
  let ta := (tys.getD 0 none).getD 0
  match op with
  | .arith o => match kind T t with | some (.int it) => (arithP T t o as).map fun p => (some (.int it), p) | _ => none
  | .total o => ((totalP T t o as).map fun p => (some p.1, Plan.val [⟨p.1.vt, p.2⟩])).or (satO T t o as)
  | .cast c => match as with | [a] => ((castT T t c a).map fun p => (some p.1, Plan.val p.2)).or (satT T t c a) | _ => none
  | .select => match as with
    | [c, a, b] => if a.1 = b.1 then (cond c.1 c.2).map fun p => (some a.1, .val (pick p a.2 b.2)) else none
    | _ => none
  | .addrField i => match as with | [a] => offP a (T.offset ta 0 i) | _ => none
  | .addrEnumField v i => match as with | [a] => offP a (T.offset ta v i) | _ => none
  | .addrElem => match as with
    | [a, (.int it, b)] => (word a.1 a.2).bind fun p => (word (.int it) b).map fun q =>
      (some .ptr, .val [⟨.i64, mkAdd .i64 p (mkBin .i64 .mul q (.const (BitVec.ofNat 64 (T.elem ta))))⟩])
    | _ => none
  | .sliceMake => match as with
    | [a, b] => (word a.1 a.2).bind fun p => (word b.1 b.2).map fun q => (some .fat, .val [⟨.i64, p⟩, ⟨.i64, q⟩])
    | _ => none
  | .sliceLen => match as with
    | [(.fat, [_, n])] => some (some (.int ⟨false, 64⟩), .val [⟨.i64, n.tm⟩])
    | _ => none
  | .slicePtr => match as with
    | [a] => (word a.1 a.2).map fun p => (some .ptr, .val [⟨.i64, p⟩])
    | _ => none
  | .checkBounds => (pairOf as).bind fun p =>
    if p.1.1 = p.2.1 then some (none, .ite (mkRel (wd p.1.1.bits) (ltOp p.1.1) p.1.2 p.2.2) (.val []) (.trap .bounds)) else none
  | .panic k => some (none, .trap k)
  | .fnMake f => match as with
    | [a] => (L.slots f).bind fun n => (word a.1 a.2).map fun q => (some .code, .val [⟨.i64, .const (BitVec.ofNat 64 n)⟩, ⟨.i64, q⟩])
    | _ => none
  | .staticAddr i => (L.statics i).map fun n => (some .ptr, .val [⟨.i64, .const (BitVec.ofNat 64 n)⟩])
  | .fenceStream | .prefetch _ => some (none, .val [])
  | _ => none

structure Fits (L : Where) (F : Fixed) : Prop where
  strs : ∀ i a, L.strs i = some a → F.strAddr i = BitVec.ofNat 64 a
  statics : ∀ i a, L.statics i = some a → F.staticAddr i = BitVec.ofNat 64 a
  tables : ∀ t a, L.tables t = some a → F.table t = BitVec.ofNat 64 a
  slots : ∀ f n, L.slots f = some n → F.fnAddr f = BitVec.ofNat 64 n

theorem Placed.fits {P : Prog} {W : Ir.World} (h : Placed P W) : Fits P.places W.toFixed := ⟨h.strs, h.statics, h.tables, h.slots⟩

def Shown (θ : Env) (m : Ir.Mem) (A : Act) (r : Sem) : Prop :=
  Got (fun ss => ∃ v, A = .val v m ∧ IsO θ r.1 v ss) (fun k => A = .trap k) θ r.2

def keysOf (T : Types) (tys : List (Option Ty)) : List Key := tys.map fun u => match u with | some u => T.key u | none => .int true .w64

theorem satT_ok {T : Types} {t : Ty} {c : Ir.Cast} {a : Arg} {r : Sem} {θ : Env} {x : Val} {m : Ir.Mem} (h : satT T t c a = some r)
    (hx : Is θ a.1 x a.2) : Shown θ m (.val (some (c.run T t x)) m) r := by
  unfold satT at h
  split at h
  · rename_i it hk
    obtain ⟨p, h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    have h3 := scal_ok hx h1
    refine fine_res (r := .ok (it.clamp x.toInt)) hk ?_ (satP_ok h3.2 (kind_int hk).2.1 h3.1)
    show Act.val (some ((T.key t).val ((T.key t).it.clamp x.toInt))) m = _
    rw [(kind_int hk).1]
  · cases h

theorem clampP_ok {s up down : Bool} {dst : IT} {θ : Env} {e : Tm} {z : Int} (hd : Size dst.bits) (h64 : dst.bits ≠ 64) (he : eval θ e = BitVec.ofInt 64 z)
    (h1 : s = true ∨ down = true → -9223372036854775808 ≤ z ∧ z < 9223372036854775808) (h2 : s = false → up = true → 0 ≤ z ∧ z < 18446744073709551616)
    (h3 : up = false → z ≤ dst.hi) (h4 : down = false → dst.lo ≤ z) : Fine dst θ (.ok (dst.clamp z)) (clampP s up down dst e) := by
  have h5 : -9223372036854775808 ≤ dst.lo ∧ dst.lo ≤ 0 ∧ 0 ≤ dst.hi ∧ dst.hi < 9223372036854775808 := by
    clear h1 h2 h3 h4
    obtain ⟨g, n⟩ := dst
    rcases hd with h | h | h | h <;> (dsimp only at h; subst h; first | (exact absurd rfl h64) | (cases g <;> decide))
  have same : dst.lo ≤ z → z ≤ dst.hi → Fine dst θ (.ok (dst.clamp z)) (.val [⟨vt dst.bits, mkLow e⟩]) := by
    intro k k'
    have h6 : dst.clamp z = z := by unfold IT.clamp; omega
    exact .val ⟨_, _, rfl, rfl, by rw [h6]; exact ⟨(fits_iff _ _).mpr ⟨k, k'⟩, by rw [mkLow_eval, he, lo_ofInt, canon_ne h64]⟩⟩
  have low : z ≤ dst.hi → Fine dst θ (.ok (dst.clamp z)) (if down then
      .ite (mkRel .i64 .ltS e (.const (BitVec.ofInt 64 dst.lo))) (.val [⟨vt dst.bits, .const (canon dst.bits dst.lo)⟩]) (.val [⟨vt dst.bits, mkLow e⟩])
      else .val [⟨vt dst.bits, mkLow e⟩]) := by
    intro k'
    cases down with
    | false => exact same (h4 rfl) k'
    | true =>
      have h1 := h1 (.inr rfl)
      have key : eval θ (mkRel .i64 .ltS e (.const (BitVec.ofInt 64 dst.lo))) ≠ 0 ↔ z < dst.lo := by
        rw [mkRel_eval, relV_ne, he]
        exact slt_int (by omega) (by omega)
      refine .split (fun k => ?_) (fun k => same (Int.not_lt.mp fun k' => key.mpr k' k) k')
      have k := key.mp k
      have h6 : dst.clamp z = dst.lo := by unfold IT.clamp; omega
      exact .val ⟨_, _, rfl, rfl, by rw [h6]; exact ⟨(fits_iff _ _).mpr ⟨by omega, by omega⟩, rfl⟩⟩
  unfold clampP
  dsimp only
  cases up with
  | false => exact low (h3 rfl)
  | true =>
    have key : eval θ (mkRel .i64 (if s then .gtS else .gtU) e (.const (BitVec.ofInt 64 dst.hi))) ≠ 0 ↔ dst.hi < z := by
      rw [mkRel_eval, relV_ne, he]
      cases s with
      | true =>
        have h1 := h1 (.inl rfl)
        exact slt_int (x := dst.hi) (y := z) (by omega) (by omega)
      | false =>
        have h2 := h2 rfl rfl
        simp only [Bool.false_eq_true, ite_false, IntRel.eval, eval, BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofInt, Nat.reducePow]
        omega
    refine .split (fun k => ?_) (fun k => low (Int.not_lt.mp fun k' => key.mpr k' k))
    have k := key.mp k
    have h6 : dst.clamp z = dst.hi := by unfold IT.clamp; omega
    exact .val ⟨_, _, rfl, rfl, by rw [h6]; exact ⟨(fits_iff _ _).mpr ⟨by omega, by omega⟩, rfl⟩⟩

theorem lin_room {it : IT} {op : IntBin} {x y : Int} (hn : Size it.bits) (h64 : it.bits ≠ 64) (hop : Lin op) (hx : it.fits x = true) (hy : it.fits y = true) :
    (it.signed = true → -9223372036854775808 ≤ intOp op x y ∧ intOp op x y < 9223372036854775808) ∧
    (it.signed = false → (op ≠ .sub → 0 ≤ intOp op x y ∧ intOp op x y < 18446744073709551616) ∧
      (op = .sub → -9223372036854775808 ≤ intOp op x y ∧ intOp op x y < 9223372036854775808 ∧ intOp op x y ≤ it.hi)) := by
  have h1 := fits_range hn hx
  have h2 := fits_range hn hy
  have h5 := (fits_iff _ _).mp hx
  simp only [h64, ite_false] at h1 h2
  constructor
  · intro hs
    have h1 := h1.1 hs
    have h2 := h2.1 hs
    have := lin_small_s hop (x := x) (y := y) (B := 2147483648) (by omega) (by omega) (by omega)
    omega
  · intro hs
    have h1 := h1.2 hs
    have h2 := h2.2 hs
    have h3 := lin_small hop (x := x) (y := y) (by omega) (by omega)
    have h4 := Int.mul_nonneg h1.1 h2.1
    rcases hop with rfl | rfl | rfl <;> simp only [intOp] at h3 ⊢
    · exact ⟨fun _ => by omega, nofun⟩
    · exact ⟨fun h => absurd rfl h, fun _ => by omega⟩
    · exact ⟨fun _ => by omega, nofun⟩

theorem satU_ok {θ : Env} {op : IntBin} {a b : Tm} {x y : Int} (hop : Lin op) (hm : op ≠ .mul) (ha : IsInt ⟨false, 64⟩ θ a x) (hb : IsInt ⟨false, 64⟩ θ b y) :
    Fine ⟨false, 64⟩ θ (.ok (IT.clamp ⟨false, 64⟩ (intOp op x y))) (satU op a b) := by
  have hx := (fits_range (.inr (.inr (.inr rfl))) ha.fits).2 rfl
  have hy := (fits_range (.inr (.inr (.inr rfl))) hb.fits).2 rfl
  simp only [ite_true] at hx hy
  have ea : eval θ a = BitVec.ofInt 64 x := ha.ev
  have eb : eval θ b = BitVec.ofInt 64 y := hb.ev
  have el : IT.lo ⟨false, 64⟩ = 0 := by decide
  have eh : IT.hi ⟨false, 64⟩ = 18446744073709551615 := by decide
  have fine : ∀ {c : Tm} {z w : Int}, eval θ c = BitVec.ofInt 64 w → IT.clamp ⟨false, 64⟩ z = w → 0 ≤ w ∧ w ≤ 18446744073709551615 →
      Fine ⟨false, 64⟩ θ (.ok (IT.clamp ⟨false, 64⟩ z)) (.val [⟨.i64, c⟩]) := by
    intro c z w h1 h2 h3
    exact .val ⟨_, _, rfl, rfl, by rw [h2]; exact ⟨(fits_iff _ _).mpr (by rw [el, eh]; exact h3), h1⟩⟩
  rcases hop with rfl | rfl | rfl
  · have hr : eval θ (mkBin .i64 .add a b) = BitVec.ofInt 64 (x + y) := by rw [mkBin_eval, ea, eb]; exact lin_canon (.inl rfl) 64 x y
    have key : eval θ (mkRel .i64 .ltU (mkBin .i64 .add a b) a) ≠ 0 ↔ 18446744073709551616 ≤ x + y := by
      rw [mkRel_eval, hr, ea, relV_ne]
      simp only [ultN, BitVec.toNat_ofInt, Nat.reducePow]
      omega
    refine .split (fun k => ?_) (fun k => ?_)
    · have k := key.mp k
      exact fine rfl (by unfold IT.clamp; rw [el, eh]; simp only [intOp]; omega) (by omega)
    · have k : ¬ 18446744073709551616 ≤ x + y := fun k' => key.mpr k' k
      exact fine hr (by unfold IT.clamp; rw [el, eh]; simp only [intOp]; omega) (by omega)
  · have hr : eval θ (mkBin .i64 .sub a b) = BitVec.ofInt 64 (x - y) := by rw [mkBin_eval, ea, eb]; exact lin_canon (.inr (.inl rfl)) 64 x y
    have key : eval θ (mkRel .i64 .ltU a b) ≠ 0 ↔ x < y := by
      rw [mkRel_eval, eb, ea, relV_ne]
      simp only [ultN, BitVec.toNat_ofInt, Nat.reducePow]
      omega
    refine .split (fun k => ?_) (fun k => ?_)
    · have k := key.mp k
      exact fine rfl (by unfold IT.clamp; rw [el, eh]; simp only [intOp]; omega) (by omega)
    · have k : ¬ x < y := fun k' => key.mpr k' k
      exact fine hr (by unfold IT.clamp; rw [el, eh]; simp only [intOp]; omega) (by omega)
  · exact absurd rfl hm

theorem satO_ok {T : Types} {t ta : Ty} {o : Ir.Total} {as : List Arg} {r : Sem} {θ : Env} {xs : List Val} {m : Ir.Mem} (h : satO T t o as = some r)
    (hx : Ars θ as xs) : Shown θ m (.val (some (o.run T t ta (xs.getD 0 (.int 0)) (xs.getD 1 (.int 0)))) m) r := by
  unfold satO at h
  obtain ⟨op, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨it, a, b⟩, h3, h4⟩ := Option.bind_eq_some_iff.mp h2
  dsimp only at h4
  have hop : Lin op := by cases o <;> cases h1 <;> simp [Lin]
  have hrun : ∀ {x y : Val}, (o.run T t ta x y) = (T.key t).val ((T.key t).it.clamp (intOp op x.toInt y.toInt)) := by
    intro x y; cases o <;> cases h1 <;> rfl
  split at h4
  · rename_i hu
    obtain ⟨rfl, hm⟩ := hu
    cases h4
    obtain ⟨hk, x, y, rfl, ha, hb⟩ := intBin_ok h3 hx
    refine fine_res (r := .ok (IT.clamp ⟨false, 64⟩ (intOp op x.toInt y.toInt))) hk ?_ (satU_ok hop hm ha hb)
    show Act.val (some (o.run T t ta x y)) m = _
    rw [hrun, (kind_int hk).1]
  split at h4
  · cases h4
  · rename_i h64
    cases h4
    obtain ⟨hk, x, y, rfl, ha, hb⟩ := intBin_ok h3 hx
    have hn := (kind_int hk).2.1
    have hr := lin_room hn h64 hop ha.fits hb.fits
    have he : eval θ (mkBin .i64 op (ext it.signed a) (ext it.signed b)) = BitVec.ofInt 64 (intOp op x.toInt y.toInt) := by
      rw [mkBin_eval, ext_ok h64 hn ha, ext_ok h64 hn hb]; exact lin_canon hop 64 _ _
    refine fine_res (r := .ok (it.clamp (intOp op x.toInt y.toInt))) hk ?_ (clampP_ok hn h64 he ?_ ?_ ?_ ?_)
    · rw [← (kind_int hk).1]
      cases o <;> cases h1 <;> rfl
    · intro h
      cases hs : it.signed with
      | true => exact hr.1 hs
      | false =>
        rw [hs] at h
        have h : op = .sub := by simpa using h
        have := (hr.2 hs).2 h
        omega
    · intro hs hu
      rw [hs] at hu
      exact (hr.2 hs).1 (by simpa using hu)
    · intro hu
      rw [Bool.or_eq_false_iff] at hu
      exact ((hr.2 hu.1).2 (by simpa using hu.2)).2.2
    · intro hu
      rw [Bool.or_eq_false_iff] at hu
      have := ((hr.2 hu.1).1 (by simpa using hu.2)).1
      have h7 := (dst_range hn).2.1
      omega

theorem opP_ok {F : Fixed} {B : Tables} {L : Where} (hL : Fits L F) {m : Ir.Mem} {fill : Ir.Raw} {op : Op} {ty : Option Ty}
    {tys : List (Option Ty)} {as : List Arg} {xs : List Val} {θ : Env} {r : Sem} (h : opP B.types L op ty tys as = some r)
    (hx : Ars θ as xs) (hp : B.types.param op (ty.getD 0) (keysOf B.types tys) = false) :
    Shown θ m (Ir.act F B m fill op ty tys xs) r := by
  unfold Shown Ir.act
  dsimp only
  generalize hb : B.types.param op (ty.getD 0) _ = b
  have hb : b = false := hb.symm.trans hp
  subst hb
  simp only [Bool.false_eq_true, ite_false]
  unfold opP at h
  dsimp only at h
  split at h
  · rename_i o
    split at h
    · rename_i it hk
      obtain ⟨p, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      obtain ⟨it', hk', hf⟩ := arithP_ok h1 hx
      rw [hk] at hk'
      cases hk'
      refine fine_res hk ?_ hf
      rw [(kind_int hk).1]
      dsimp only
      cases Ir.Arith.run it o _ _ <;> rfl
    · cases h
  · rename_i o
    rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
    · obtain ⟨p, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      exact .val ⟨_, rfl, _, rfl, totalP_ok h1 hx⟩
    · exact satO_ok h hx
  · rename_i c
    split at h
    · rcases Option.or_eq_some_iff.mp h with h | ⟨_, h⟩
      · obtain ⟨p, h1, h2⟩ := Option.map_eq_some_iff.mp h
        cases h2
        match xs, hx with
        | [x], ⟨ha, _⟩ => exact .val ⟨_, rfl, _, rfl, castT_ok h1 ha⟩
      · match xs, hx with
        | [x], ⟨ha, _⟩ => exact satT_ok h ha
    · cases h
  · split at h
    · split at h
      · rename_i e
        obtain ⟨p, h1, h2⟩ := Option.map_eq_some_iff.mp h
        cases h2
        match xs, hx with
        | [x, y, z], ⟨hc, ha, hb, _⟩ =>
          rw [← e] at hb
          exact .val ⟨_, rfl, _, rfl, pick_ok (cond_ok hc h1) ha hb⟩
      · cases h
    · cases h
  · split at h
    · obtain ⟨p, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      match xs, hx with
      | [x], ⟨ha, _⟩ => exact .val ⟨_, rfl, _, rfl, _, _, rfl, rfl, by rw [mkAdd_eval, word_ok ha h1]; rfl⟩
    · cases h
  · split at h
    · obtain ⟨p, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      match xs, hx with
      | [x], ⟨ha, _⟩ => exact .val ⟨_, rfl, _, rfl, _, _, rfl, rfl, by rw [mkAdd_eval, word_ok ha h1]; rfl⟩
    · cases h
  · split at h
    · rename_i a it b
      obtain ⟨p, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨q, h3, h4⟩ := Option.map_eq_some_iff.mp h2
      cases h4
      match xs, hx with
      | [x, y], ⟨ha, hb, _⟩ =>
        refine .val ⟨_, rfl, _, rfl, _, _, rfl, rfl, ?_⟩
        rw [mkAdd_eval, mkBin_eval, word_ok ha h1, word_ok hb h3]
        obtain ⟨z, b', rfl, _⟩ := hb
        simp only [binV, tot, IntBin.eval, eval, Val.word, Val.toInt, List.getD_cons_zero, List.getD_cons_succ]
        rw [BitVec.ofInt_mul, BitVec.ofInt_natCast]
    · cases h
  · split at h
    · obtain ⟨p, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨q, h3, h4⟩ := Option.map_eq_some_iff.mp h2
      cases h4
      match xs, hx with
      | [x, y], ⟨ha, hb, _⟩ => exact .val ⟨_, rfl, _, rfl, _, _, _, _, rfl, rfl, word_ok ha h1, word_ok hb h3⟩
    · cases h
  · split at h
    · cases h
      match xs, hx with
      | [x], ⟨ha, _⟩ =>
        obtain ⟨p, n, a, b, rfl, e, _, e2⟩ := ha
        cases e
        refine .val ⟨_, rfl, _, rfl, _, _, rfl, rfl, ptr_int e2, by decide⟩
    · cases h
  · split at h
    · obtain ⟨p, h1, h2⟩ := Option.map_eq_some_iff.mp h
      cases h2
      match xs, hx with
      | [x], ⟨ha, _⟩ => exact .val ⟨_, rfl, _, rfl, _, _, rfl, rfl, word_ok ha h1⟩
    · cases h
  · obtain ⟨⟨p, q⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    split at h2
    · rename_i e
      cases h2
      obtain ⟨x, y, rfl, ha, hi, hb, _⟩ := pairOf_ok h1 hx
      dsimp only at e ha hb hi ⊢
      rw [← e] at hb
      have hr := rel_lt hi ha hb
      refine .split (fun k => ?_) (fun k => ?_)
      · rw [hr, b2_ne, decide_eq_true_eq] at k
        refine .val ⟨none, ?_, rfl⟩
        show (if x.toInt < y.toInt then _ else _) = _
        rw [ite_eq_left k]
      · rw [hr, b2_zero, decide_eq_false_iff_not] at k
        refine .trap ?_
        show (if x.toInt < y.toInt then _ else _) = _
        rw [ite_eq_right k]
    · cases h2
  · cases h
    exact .trap rfl
  · split at h
    · obtain ⟨n, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨q, h3, h4⟩ := Option.map_eq_some_iff.mp h2
      cases h4
      match xs, hx with
      | [x], ⟨ha, _⟩ => exact .val ⟨_, rfl, _, rfl, _, _, _, _, rfl, rfl, (hL.slots _ _ h1).symm, word_ok ha h3⟩
    · cases h
  · obtain ⟨n, h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    exact .val ⟨_, rfl, _, rfl, _, _, rfl, rfl, (hL.statics _ _ h1).symm⟩
  · cases h; exact .val ⟨_, rfl, rfl⟩
  · cases h; exact .val ⟨_, rfl, rfl⟩
  · cases h

abbrev VEnv := List (Ir.Vid × Arg)

def EnvOk (θ : Env) (e : VEnv) (r : Ir.Env) : Prop := ∀ v a, e.lookup v = some a → ∃ x, r[v]? = some x ∧ Is θ a.1 x a.2

def opndP (T : Types) (L : Where) (strs : Array (List UInt8)) (e : VEnv) : Ir.Opnd → Option Arg
  | .val v => e.lookup v
  | .int z none => if (IT.mk true 64).fits z then some (.int ⟨true, 64⟩, [⟨.i64, lit ⟨true, 64⟩ z⟩]) else none
  | .int z (some t) => match kind T t with
    | some (.int it) => if it.fits z then some (.int it, [⟨vt it.bits, lit it z⟩]) else none
    | some .bool => some (.bool, [⟨.i32, .const (b2 (z != 0))⟩])
    | some .ptr => some (.ptr, [⟨.i64, .const (BitVec.ofInt 64 z)⟩])
    | _ => none
  | .str s => (L.strs s).map fun a => (.fat, [⟨.i64, .const (BitVec.ofNat 64 a)⟩, ⟨.i64, .const (BitVec.ofNat 64 (strs.getD s []).length)⟩])
  | .fn f => (L.slots f).map fun n => (.code, [⟨.i64, .const (BitVec.ofNat 64 n)⟩, ⟨.i64, .const 0⟩])
  | _ => none

theorem opndP_ok {F : Fixed} {B : Tables} {L : Where} (hL : Fits L F) {e : VEnv} {r : Ir.Env} {θ : Env} (he : EnvOk θ e r) {o : Ir.Opnd}
    {a : Arg} (h : opndP B.types L B.strs e o = some a) : Is θ a.1 (Ir.opnd F B r o) a.2 := by
  unfold opndP at h
  split at h
  · rename_i v
    obtain ⟨x, h1, h2⟩ := he v a h
    show Is θ a.1 (Std.TreeMap.getD r v (.int 0)) a.2
    rw [Std.TreeMap.getD_eq_getD_getElem?, h1]
    exact h2
  · split at h
    · rename_i hf
      cases h
      exact ⟨_, _, rfl, rfl, lit_ok hf, by decide⟩
    · cases h
  · rename_i z t
    split at h
    · rename_i it hk
      split at h
      · rename_i hf
        cases h
        obtain ⟨_, hn, hv⟩ := kind_int hk
        show Is θ _ ((B.types.key t).val z) _
        rw [hv]
        exact ⟨_, _, rfl, rfl, lit_ok hf, hn⟩
      · cases h
    · rename_i hk
      cases h
      show Is θ _ ((B.types.key t).val z) _
      rw [kind_bool hk]
      exact ⟨_, _, rfl, rfl, rfl⟩
    · rename_i hk
      cases h
      show Is θ _ ((B.types.key t).val z) _
      obtain ⟨w, u, h3, _⟩ := kind_ptr hk
      rcases h3 with h3 | h3 <;> rw [h3] <;> exact ⟨_, _, rfl, rfl, rfl⟩
    · cases h
  · obtain ⟨n, h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    exact ⟨_, _, _, _, rfl, rfl, (hL.strs _ _ h1).symm, rfl⟩
  · obtain ⟨n, h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    exact ⟨_, _, _, _, rfl, rfl, (hL.slots _ _ h1).symm, rfl⟩
  · cases h

def opndsP (T : Types) (L : Where) (strs : Array (List UInt8)) (e : VEnv) : List Ir.Opnd → Option (List Arg)
  | [] => some []
  | o :: os => (opndP T L strs e o).bind fun a => (opndsP T L strs e os).map (a :: ·)

theorem opndsP_ok {F : Fixed} {B : Tables} {L : Where} (hL : Fits L F) {e : VEnv} {r : Ir.Env} {θ : Env} (he : EnvOk θ e r) :
    ∀ {os : List Ir.Opnd} {as : List Arg}, opndsP B.types L B.strs e os = some as → Ars θ as (os.map (Ir.opnd F B r)) := by
  intro os
  induction os with
  | nil => intro as h; cases h; exact trivial
  | cons o os ih =>
    intro as h
    obtain ⟨a, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨as', h3, h4⟩ := Option.map_eq_some_iff.mp h2
    cases h4
    exact ⟨opndP_ok hL he h1, ih h3⟩

def bindP : List (Ir.Vid × Ty) → List Arg → VEnv → VEnv
  | p :: ps, a :: as, e => bindP ps as ((p.1, a) :: e)
  | _, _, e => e

theorem EnvOk.insert {θ : Env} {e : VEnv} {r : Ir.Env} (h : EnvOk θ e r) {v : Ir.Vid} {a : Arg} {x : Val} (hx : Is θ a.1 x a.2) :
    EnvOk θ ((v, a) :: e) (r.insert v x) := by
  intro w b hb
  rw [Std.TreeMap.getElem?_insert]
  rw [List.lookup_cons] at hb
  by_cases hw : w = v
  · subst hw
    simp at hb
    subst hb
    exact ⟨x, by simp, hx⟩
  · have : (w == v) = false := by simpa using hw
    rw [this] at hb
    obtain ⟨y, h1, h2⟩ := h w b hb
    refine ⟨y, ?_, h2⟩
    rw [ite_eq_right (by simpa using fun e : v = w => hw e.symm)]
    exact h1

theorem bindP_ok {θ : Env} : ∀ {ps : List (Ir.Vid × Ty)} {as : List Arg} {xs : List Val} {e : VEnv} {r : Ir.Env},
    Ars θ as xs → EnvOk θ e r → EnvOk θ (bindP ps as e) (Ir.bind ps xs r) := by
  intro ps
  induction ps with
  | nil => intro as xs e r _ h; cases as <;> cases xs <;> exact h
  | cons p ps ih =>
    intro as xs e r ha h
    cases as with
    | nil => cases xs with
      | nil => exact h
      | cons x xs => exact ha.elim
    | cons a as => cases xs with
      | nil => exact ha.elim
      | cons x xs => exact ih ha.2 (h.insert ha.1)

end WasmLeaf

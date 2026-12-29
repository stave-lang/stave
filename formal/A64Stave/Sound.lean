import A64Stave.Aim

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave

open A64 (Width)
open A64Run (E Cnd Rhs Prog Env Blocks Calls argVals onTop envOf)
open Ir (Val IT Inst Term Opnd Tables Module Block Vid Bid FnId World Act)
open Ir.Code (Names Must Back Spec Callee wpInsts wpTerm wpAct At exactOp keyAt Agree)

def last (C : Calls) : Prog → Nat → Env → A64Run.Mem → Env
  | .bind w r k, n, ρ, m => last C k (n + 1) (ρ.set n (A64Run.Val.mk w (r.ev ρ w))) m
  | .ite c t f, n, ρ, m => if c.ev ρ then last C t n ρ m else last C f n ρ m
  | .callT w g as k, n, ρ, m => last C k (n + 1) (ρ.set n (A64Run.Val.mk w (onTop (C.t w g (argVals ρ as))))) m
  | .callP w g as k, n, ρ, m =>
    match onTop (C.p w g (argVals ρ as)) with
    | some v => last C k (n + 1) (ρ.set n (A64Run.Val.mk w v)) m
    | none => ρ
  | .load w off k, n, ρ, m =>
    match A64Run.ldW m (off.ev ρ .x) w with
    | some v => last C k (n + 1) (ρ.set n (A64Run.Val.mk w v)) m
    | none => ρ
  | .store w size off v k, n, ρ, m =>
    match A64Run.stW size m (off.ev ρ .x) w (v.ev ρ w) with
    | some m' => last C k n ρ m'
    | none => ρ
  | _, _, ρ, _ => ρ

theorem set_ne {ρ : Env} {n i : Nat} {v : A64Run.Val} (h : i ≠ n) : ρ.set n v i = ρ i := by
  unfold Env.set
  cases hb : Nat.beq i n with
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h
  | false => rfl

theorem set_eq {ρ : Env} {n : Nat} {v : A64Run.Val} : ρ.set n v n = v := by
  unfold Env.set
  rw [show Nat.beq n n = true from Nat.beq_refl n]
  rfl

theorem last_lt (C : Calls) (p : Prog) : ∀ (n : Nat) (ρ : Env) (m : A64Run.Mem) (i : Nat), i < n → last C p n ρ m i = ρ i := by
  induction p with
  | ret e => exact fun n ρ m i h => rfl
  | bind w r k ih => exact fun n ρ m i h => (ih _ _ _ i (by omega)).trans (set_ne (by omega))
  | ite c t f iht ihf =>
    intro n ρ m i h
    unfold last
    split
    · exact iht _ _ _ i h
    · exact ihf _ _ _ i h
  | jump h as => exact fun n ρ m i h => rfl
  | callT w g as k ih => exact fun n ρ m i h => (ih _ _ _ i (by omega)).trans (set_ne (by omega))
  | callP w g as k ih =>
    intro n ρ m i h
    unfold last
    cases onTop (C.p w g (argVals ρ as)) with
    | some v => exact (ih _ _ _ i (by omega)).trans (set_ne (by omega))
    | none => rfl
  | load w o k ih =>
    intro n ρ m i h
    unfold last
    cases A64Run.ldW m (o.ev ρ .x) w with
    | some v => exact (ih _ _ _ i (by omega)).trans (set_ne (by omega))
    | none => rfl
  | store w s o v k ih =>
    intro n ρ m i h
    unfold last
    cases A64Run.stW s m (o.ev ρ .x) w (v.ev ρ w) with
    | some m' => exact ih _ _ _ i h
    | none => rfl
  | loadN _ _ _ => exact fun n ρ m i h => rfl
  | storeN _ _ _ _ _ => exact fun n ρ m i h => rfl

def fate {rw : Width} (C : Calls) (N : Prop) (R : BitVec rw.bits → Prop) (J : Nat → List A64Run.Val → A64Run.Mem → Prop) :
    Prog → Nat → Env → A64Run.Mem → Prop
  | .ret e, _, ρ, _ => R (e.ev ρ rw)
  | .bind w r k, n, ρ, m => fate C N R J k (n + 1) (ρ.set n (A64Run.Val.mk w (r.ev ρ w))) m
  | .ite c t f, n, ρ, m => if c.ev ρ then fate C N R J t n ρ m else fate C N R J f n ρ m
  | .jump h as, _, ρ, m => J h (argVals ρ as) m
  | .callT w g as k, n, ρ, m => fate C N R J k (n + 1) (ρ.set n (A64Run.Val.mk w (C.t w g (argVals ρ as)))) m
  | .callP w g as k, n, ρ, m =>
    (∃ v, C.p w g (argVals ρ as) = some v ∧ fate C N R J k (n + 1) (ρ.set n (A64Run.Val.mk w v)) m) ∨ (C.p w g (argVals ρ as) = none ∧ N)
  | .load w off k, n, ρ, m => ∃ v, A64Run.ldW m (off.ev ρ .x) w = some v ∧ fate C N R J k (n + 1) (ρ.set n (A64Run.Val.mk w v)) m
  | .store w size off v k, n, ρ, m => ∃ m', A64Run.stW size m (off.ev ρ .x) w (v.ev ρ w) = some m' ∧ fate C N R J k n ρ m'
  | .loadN h off k, n, ρ, m => ∃ v, A64Run.ldN m (off.ev ρ .x) h = some v ∧ fate C N R J k (n + 1) (ρ.set n (A64Run.Val.mk .w v)) m
  | .storeN h size off v k, n, ρ, m => ∃ m', A64Run.stN size m (off.ev ρ .x) h (v.ev ρ .w) = some m' ∧ fate C N R J k n ρ m'

theorem fate_some {rw : Width} {C : Calls} {F : Blocks rw} {r : BitVec rw.bits} (p : Prog) : ∀ (n : Nat) (ρ : Env) (m : A64Run.Mem),
    p.run C F n ρ m = some r → fate C False (· = r) (fun h as m => F h as m = some r) p n ρ m := by
  induction p with
  | ret e => exact fun n ρ m h => Option.some.inj h
  | bind w q k ih => exact fun n ρ m h => ih _ _ _ h
  | ite c a b iha ihb =>
    intro n ρ m h
    simp only [Prog.run, fate] at h ⊢
    cases hq : c.ev ρ <;> simp only [hq, Bool.false_eq_true, ite_false, ite_true] at h ⊢
    · exact ihb _ _ _ h
    · exact iha _ _ _ h
  | jump h as => exact fun n ρ m hr => hr
  | callT w g as k ih => exact fun n ρ m h => ih _ _ _ h
  | callP w g as k ih =>
    intro n ρ m h
    simp only [Prog.run, A64Run.onTop_eq, Option.bind_eq_some_iff] at h
    obtain ⟨v, h1, h2⟩ := h
    exact .inl ⟨v, h1, ih _ _ _ h2⟩
  | load w o k ih =>
    intro n ρ m h
    simp only [Prog.run, Option.bind_eq_some_iff] at h
    obtain ⟨v, h1, h2⟩ := h
    exact ⟨v, h1, ih _ _ _ h2⟩
  | store w s o v k ih =>
    intro n ρ m h
    simp only [Prog.run, Option.bind_eq_some_iff] at h
    obtain ⟨m', h1, h2⟩ := h
    exact ⟨m', h1, ih _ _ _ h2⟩
  | loadN hf o k ih =>
    intro n ρ m h
    simp only [Prog.run, Option.bind_eq_some_iff] at h
    obtain ⟨v, h1, h2⟩ := h
    exact ⟨v, h1, ih _ _ _ h2⟩
  | storeN hf s o v k ih =>
    intro n ρ m h
    simp only [Prog.run, Option.bind_eq_some_iff] at h
    obtain ⟨m', h1, h2⟩ := h
    exact ⟨m', h1, ih _ _ _ h2⟩

theorem fate_none {rw : Width} {C : Calls} {F : Nat → Blocks rw} (p : Prog) : p.cellFree = true → ∀ (n : Nat) (ρ : Env) (m : A64Run.Mem),
    (∀ k, p.run C (F k) n ρ m = none) → fate C True (fun _ : BitVec rw.bits => False) (fun h as m => ∀ k, F k h as m = none) p n ρ m := by
  induction p with
  | ret e => exact fun _ n ρ m h => by cases h 0
  | bind w q k ih => exact fun hp n ρ m h => ih hp _ _ _ h
  | ite c a b iha ihb =>
    intro hp n ρ m h
    unfold Prog.cellFree at hp
    rw [Bool.and_eq_true] at hp
    simp only [Prog.run, fate] at h ⊢
    cases hq : c.ev ρ <;> simp only [hq, Bool.false_eq_true, ite_false, ite_true] at h ⊢
    · exact ihb hp.2 _ _ _ h
    · exact iha hp.1 _ _ _ h
  | jump h as => exact fun _ n ρ m hr => hr
  | callT w g as k ih => exact fun hp n ρ m h => ih hp _ _ _ h
  | callP w g as k ih =>
    intro hp n ρ m h
    simp only [Prog.run, A64Run.onTop_eq] at h
    cases hv : C.p w g (argVals ρ as) with
    | none => exact .inr ⟨hv, trivial⟩
    | some v =>
      simp only [hv, Option.bind_some] at h
      exact .inl ⟨v, hv, ih hp _ _ _ h⟩
  | load w o k ih => exact fun hp => by cases hp
  | store w s o v k ih => exact fun hp => by cases hp
  | loadN hf o k ih => exact fun hp => by cases hp
  | storeN hf s o v k ih => exact fun hp => by cases hp

theorem rd_mk {ρ : Env} {w : Width} {n : Nat} {v : BitVec w.bits} (h : ρ n = A64Run.Val.mk w v) : rd ρ w n = U v := by
  cases w <;> simp only [rd, h] <;> rfl

theorem rd_wd {ρ : Env} {n : Nat} {a : A64Run.Val} (h : ρ n = a) : rd ρ a.wd n = encV a := by
  subst h
  cases h : ρ n <;> simp only [A64Run.Val.wd, rd, h] <;> rfl

theorem rd_congr {ρ ρ' : Env} {w : Width} {n : Nat} (h : ρ n = ρ' n) : rd ρ w n = rd ρ' w n := by
  cases w <;> simp only [rd, h]

theorem at64_mk (w : Width) (v : BitVec w.bits) : (A64Run.Val.mk w v).at64.toNat = v.toNat := by
  cases w with
  | w =>
    show (v.setWidth 64).toNat = _
    have : v.toNat < 2 ^ 32 := v.isLt
    rw [BitVec.toNat_setWidth]
    omega
  | x => rfl

structure StOk (V : VE) (ρ : Env) (e : Names) (st : St) : Prop where
  S : MEnvOk V ρ st.S
  lt : ∀ i s, MEnv.get st.S i = some s → i < st.n
  D : DefsOk V st.D
  I : IOk V e st.I

structure MemIn (V : VE) (size : Nat) (mm : A64Run.Mem) (st : St) : Prop where
  mem : MemOk size mm
  len : size = 4 * st.Z.length
  cells : CellsOk V mm st.Z

section
variable {V : VE} {ρ : Env} {e : Names} {st : St} {q : Cls} {w : Width} {v : BitVec w.bits} {t : T} {z : Nat}

theorem S_ext (h : StOk V ρ e st) (ht : t.den V = U v) (hz : Low z v.toNat) :
    MEnvOk V (ρ.set st.n (A64Run.Val.mk w v)) (st.S.put ⟨st.n, w, t, z⟩) ∧
      ∀ i s, MEnv.get (st.S.put ⟨st.n, w, t, z⟩) i = some s → i < st.n + 1 := by
  have cases_on : ∀ i s, MEnv.get (st.S.put ⟨st.n, w, t, z⟩) i = some s → (i = st.n ∧ s = ⟨st.n, w, t, z⟩) ∨ (MEnv.get st.S i = some s) := by
    intro i s hs
    by_cases hi : st.n = i
    · subst hi
      rw [MEnv.get_self st.S ⟨st.n, w, t, z⟩] at hs
      exact .inl ⟨rfl, (Option.some.inj hs).symm⟩
    · rw [MEnv.get_ne st.S ⟨st.n, w, t, z⟩ hi] at hs
      exact .inr hs
  refine ⟨fun i s hs => ?_, fun i s hs => ?_⟩ <;> rcases cases_on i s hs with ⟨rfl, rfl⟩ | hs
  · refine ⟨ht.trans (rd_mk set_eq).symm, ?_⟩
    rw [set_eq, at64_mk]
    exact hz
  · have hne : i ≠ st.n := by have := h.lt i s hs; omega
    refine ⟨(h.S i s hs).1.trans (rd_congr (set_ne hne)).symm, ?_⟩
    rw [set_ne hne]
    exact (h.S i s hs).2
  · omega
  · have := h.lt i s hs
    omega

theorem mv_den {n : Nat} (hV : V (n + base) = A64Run.Val.mk w v) : (mv w n).den V = U v := rd_mk hV

theorem mvC_den {n : Nat} (hV : V (n + base) = A64Run.Val.mk w v) : (mvC q w n).den V = outC q w v := by
  cases q <;> cases w
  · exact mv_den hV
  · exact mv_den hV
  · exact mv_den hV
  · show F64 (V (n + base)).at64 = _
    rw [hV]
    rfl

theorem slC_den {n : Nat} (hV : V (n + base) = A64Run.Val.mk w v) : (slC q w n).den V = U v := by
  cases q <;> cases w
  · exact mv_den hV
  · exact mv_den hV
  · exact mv_den hV
  · show U (unF (F64 (V (n + base)).at64)) = _
    rw [unF_F64, hV]
    rfl

theorem raw_ok (h : StOk V ρ e st) (ht : t.den V = U v) (hz : Low z v.toNat) :
    StOk V (ρ.set st.n (A64Run.Val.mk w v)) e (st.raw w t z) :=
  ⟨(S_ext h ht hz).1, (S_ext h ht hz).2, h.D, h.I⟩

theorem def_ok (h : StOk V ρ e st) (hV : V (st.n + base) = A64Run.Val.mk w v) (ht : t.den V = outC q w v) (hz : Low z v.toNat) :
    StOk V (ρ.set st.n (A64Run.Val.mk w v)) e (st.def q w t z) :=
  ⟨(S_ext h (slC_den hV) hz).1, (S_ext h (slC_den hV) hz).2, h.D.put (ht.trans (mvC_den hV).symm), h.I⟩

theorem next_ok (h : StOk V ρ e st) (is : List Inst) (r : Option Vid) {x : Val} (ht : x = t.den V) :
    StOk V ρ (e.set r (some x)) (st.next is r t) := by
  cases r with
  | none => exact ⟨h.S, h.lt, h.D, h.I⟩
  | some r => exact ⟨h.S, h.lt, h.D, h.I.set ht⟩

theorem ans_ok (h : StOk V ρ e st) (hV : V (st.n + base) = A64Run.Val.mk w v) (is : List Inst) (r : Option Vid) :
    StOk V (ρ.set st.n (A64Run.Val.mk w v)) (e.give r (some (outC q w v))) (st.ans q w is r) := by
  have h4 := next_ok (raw_ok h (slC_den (q := q) hV) (low0 _)) is r (mvC_den (q := q) hV).symm
  cases r <;> exact h4

theorem xArgs_ok (h : StOk V ρ e st) : ∀ {as : List (Width × E)} {ts : List (Width × T)}, xArgs st.S st.D as = some ts →
    ts.map (fun a => a.2.den V) = (argVals ρ as).map encV ∧ ts.map (·.1) = (argVals ρ as).map A64Run.Val.wd
  | [], ts, hx => by cases hx; exact ⟨rfl, rfl⟩
  | (w, a) :: as, ts, hx => by
    simp only [xArgs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hx
    obtain ⟨t, h1, ts, h2, rfl⟩ := hx
    obtain ⟨h3, h4⟩ := xArgs_ok h h2
    unfold argVals at *
    simp only [List.map_cons, h3, h4, xE_ok h.D h.S a w t h1, encV_mk]
    refine ⟨trivial, ?_⟩
    cases w <;> rfl

end

theorem widthsAre_ok : ∀ {as : List (Width × T)} {ws : List Width}, widthsAre as ws = true → as.map (·.1) = ws
  | [], [], _ => rfl
  | a :: as, w :: ws, h => by
    unfold widthsAre at h
    rw [Bool.and_eq_true] at h
    rw [List.map_cons, wid_inj h.1, widthsAre_ok h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem sameArgs_ok : ∀ {as : List (Width × T)} {ts : List T}, sameArgs as ts = true → as.map (·.2) = ts
  | [], [], _ => rfl
  | a :: as, t :: ts, h => by
    unfold sameArgs at h
    rw [Bool.and_eq_true] at h
    rw [List.map_cons, T.beq_eq h.1, sameArgs_ok h.2]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

def LocOk (e : Names) (as : List A64Run.Val) (v : Vid) : Loc → Prop
  | .par j => ∃ a, as[j]? = some a ∧ e.val v = encV a
  | .dbl j => ∃ a, as[j]? = some a ∧ e.val v = F64 a.at64
  | .lit k z => e.val v = k.key.val z
  | .same u => e.val v = e.val u

def ZsOk (as : List A64Run.Val) (zs : List Nat) : Prop := ∀ i, i < as.length → Low (zs.getD i 0) (envOf as i).at64.toNat

def LocsOk (e : Names) (as : List A64Run.Val) (l : List (Vid × Loc)) : Prop := ∀ v x, (v, x) ∈ l → LocOk e as v x

theorem arrive_ok {V : VE} {e : Names} {I : IEnv} {fl : Bool} {D : Defs} {Y : Ir.Types} (hO : fl = true → FloatsOk Y V.F) (hD : DefsOk V D)
    (hI : IOk V e I) {ts : List (Width × T)} {as : List A64Run.Val}
    (ht : ts.map (fun a => a.2.den V) = as.map encV) : ∀ {l : List (Vid × Loc)}, arrive fl D ts I l = true → LocsOk e as l
  | [], _ => fun _ _ h => by cases h
  | (v, .par j) :: l, h => by
    unfold arrive at h
    rw [Bool.and_eq_true] at h
    intro v' x hx
    rcases List.mem_cons.1 hx with hx | hx
    · cases hx
      have h1 := h.1
      split at h1
      · rename_i t a h2 h3
        have h4 := congrArg (·[j]?) ht
        simp only [List.getElem?_map, h3, Option.map_some] at h4
        cases ha : as[j]? with
        | none => rw [ha] at h4; cases h4
        | some b =>
          rw [ha] at h4
          exact ⟨b, ha, (hI v t h2).trans ((eqF_ok hD h1).trans (Option.some.inj h4))⟩
      · cases h1
    · exact arrive_ok hO hD hI ht h.2 v' x hx
  | (v, .dbl j) :: l, h => by
    unfold arrive at h
    rw [Bool.and_eq_true] at h
    intro v' x hx
    rcases List.mem_cons.1 hx with hx | hx
    · cases hx
      have h1 := h.1
      split at h1
      · rename_i t a h2 h3
        have h4 := congrArg (·[j]?) ht
        simp only [List.getElem?_map, h3, Option.map_some] at h4
        cases ha : as[j]? with
        | none => rw [ha] at h4; cases h4
        | some b =>
          rw [ha] at h4
          refine ⟨b, ha, (hI v t h2).trans ((eqF_ok hD h1).trans ?_)⟩
          exact argF_ok hD (hO rfl) ((Option.some.inj h4).trans (encV_64 b))
      · cases h1
    · exact arrive_ok hO hD hI ht h.2 v' x hx
  | (v, .lit k z) :: l, h => by
    unfold arrive at h
    rw [Bool.and_eq_true] at h
    intro v' x hx
    rcases List.mem_cons.1 hx with hx | hx
    · cases hx
      have h1 := h.1
      split at h1
      · rename_i t h2
        exact (hI v t h2).trans ((eqF_ok hD h1).trans (lit_den _ _))
      · cases h1
    · exact arrive_ok hO hD hI ht h.2 v' x hx
  | (v, .same u) :: l, h => by
    unfold arrive at h
    rw [Bool.and_eq_true] at h
    intro v' x hx
    rcases List.mem_cons.1 hx with hx | hx
    · cases hx
      have h1 := h.1
      split at h1
      · rename_i t t' h2 h3
        exact (hI v t h2).trans ((eqF_ok hD h1).trans (hI u t' h3).symm)
      · cases h1
    · exact arrive_ok hO hD hI ht h.2 v' x hx

theorem zsOk_ok {ρ : Env} {f : Nat → Nat} (hf : ∀ i, Low (f i) (ρ i).at64.toNat) : ∀ {as : List (Width × E)} {zs : List Nat}, zsOk f as zs = true →
    ZsOk (argVals ρ as) zs
  | [], _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | _ :: _, [], _, _, _ => low0 _
  | (w, a) :: as, z :: zs, h, i, hi => by
    unfold zsOk at h
    rw [Bool.and_eq_true] at h
    cases i with
    | succ i => exact zsOk_ok hf (as := as) h.2 i (Nat.lt_of_succ_lt_succ hi)
    | zero =>
      show Low z (A64Run.Val.mk w (a.ev ρ w)).at64.toNat
      rw [at64_mk]
      exact (zG_ok hf a w).of_le (Nat.le_of_ble_eq_true h.1)

def CellAt (e : Names) (mm : A64Run.Mem) (k : Nat) : Cl → Prop
  | .at v => ∃ y : BitVec 32, e.val v = U y ∧ Holds mm k y
  | .lit n => ∃ y : BitVec 32, Val.int (n : Int) = U y ∧ Holds mm k y
  | .off => True
  | .lo v => ∃ y : BitVec 64, e.val v = F64 y ∧ Holds mm k (y.setWidth 32)
  | .hi v => ∃ y : BitVec 64, e.val v = F64 y ∧ Holds mm k ((y >>> 32).setWidth 32)

theorem isHalf_ok {V : VE} {e : Names} {I : IEnv} {D : Defs} (hD : DefsOk V D) (hI : IOk V e I) {v : Vid} {a b : Option T}
    (h : isHalf D I v a b = true) : ∃ (s t : T) (y : BitVec 64), a = some s ∧ b = some t ∧ e.val v = F64 y ∧
      s.den V = U (y.setWidth 32) ∧ t.den V = U ((y >>> 32).setWidth 32) := by
  unfold isHalf at h
  split at h
  · rename_i f u h1 h2
    obtain ⟨s, t, rfl, rfl, y, h4, h5, h6⟩ := halfO_ok (V := V) h1
    exact ⟨s, t, y, rfl, rfl, (hI v u h2).trans ((eqF_ok hD h).symm.trans h6), h4, h5⟩
  · cases h

def CellsAt (e : Names) (mm : A64Run.Mem) (cs : List Cl) : Prop := ∀ k c, cs[k]? = some c → CellAt e mm k c

theorem arriveC_ok {V : VE} {e : Names} {I : IEnv} {D : Defs} (hD : DefsOk V D) (hI : IOk V e I) {mm : A64Run.Mem} (j : Nat) :
    ∀ {p : Option T} {Z : Cells} {cs : List Cl}, (∀ k t, Cells.at Z k = some t → ∃ y : BitVec 32, t.den V = U y ∧ Holds mm (j + k) y) →
      arriveC D I p Z cs = true → ∀ k c, cs[k]? = some c → CellAt e mm (j + k) c
  | _, [], [], _, _, _, _, hk => by cases hk
  | _, [], _ :: _, _, h, _, _, _ => by cases h
  | _, _ :: _, [], _, h, _, _, _ => by cases h
  | p, z :: Z, c :: cs, hc, h, k, d, hk => by
    unfold arriveC at h
    rw [Bool.and_eq_true] at h
    cases k with
    | succ k =>
      have h1 := arriveC_ok hD hI (mm := mm) (j + 1) (Z := Z) (cs := cs) (fun k t ht => by
        have := hc (k + 1) t ht
        rwa [show j + (k + 1) = j + 1 + k by omega] at this) h.2 k d hk
      rwa [show j + (k + 1) = j + 1 + k by omega]
    | zero =>
      cases hk
      have h1 := h.1
      cases c with
      | off => trivial
      | lit n =>
        dsimp only at h1
        split at h1
        · rename_i t
          obtain ⟨y, h2, h3⟩ := hc 0 t rfl
          rw [eqF_ok hD h1, lit_den] at h2
          exact ⟨y, h2, h3⟩
        · cases h1
      | «at» v =>
        dsimp only at h1
        split at h1
        · rename_i t u hu
          obtain ⟨y, h2, h3⟩ := hc 0 t rfl
          rw [eqF_ok hD h1] at h2
          exact ⟨y, (hI v u hu).trans h2, h3⟩
        · cases h1
      | lo v =>
        obtain ⟨s, t, y, rfl, _, h4, h5, _⟩ := isHalf_ok hD hI h1
        obtain ⟨x, h2, h3⟩ := hc 0 s rfl
        exact ⟨y, h4, U_inj64 (h5.symm.trans h2) ▸ h3⟩
      | hi v =>
        obtain ⟨s, t, y, _, rfl, h4, _, h5⟩ := isHalf_ok hD hI h1
        obtain ⟨x, h2, h3⟩ := hc 0 t rfl
        exact ⟨y, h4, U_inj64 (h5.symm.trans h2) ▸ h3⟩

theorem has_un {B : Tables} {t : Ir.Ty} {w : Width} (h : B.types.key t = (un w).key) (v : BitVec w.bits) (n : Nat) :
    B.types.has (n + 1) t (U v) = true := by
  have hv := v.isLt
  unfold Ir.Types.has U
  rw [h]
  cases w <;> simp only [un, K.key, IT.fits, IT.lo, IT.hi, Ir.IntW.bits, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ite_false, Width.bits] at * <;> omega

theorem bytes_len : ∀ (n z : Nat), (Ir.bytes n z).length = n
  | 0, _ => rfl
  | n + 1, z => congrArg (· + 1) (bytes_len n (z / 256))

theorem has_f64 {B : Tables} {t : Ir.Ty} (h : B.types.key t = kF) (v : BitVec 64) (n : Nat) : B.types.has (n + 1) t (F64 v) = true := by
  unfold Ir.Types.has F64 Ir.bytesF
  rw [h]
  show ((Ir.bytes 8 v.toNat).length == 8) = true
  rw [bytes_len]
  rfl

theorem keyIs_un {q : Cls} {w : Width} {k : Ir.Key} (h : keyIs q w k = true) : k = clsKey q w ∧ (q = .dbl → w = .x) := by
  unfold keyIs at h
  split at h
  · exact ⟨isF64_eq h, fun _ => rfl⟩
  · cases h
  · split at h
    · rename_i k' hk
      cases K.id_inj h
      exact ⟨K.of_eq hk, nofun⟩
    · cases h

theorem keyIs_has {B : Tables} {t : Ir.Ty} {q : Cls} {a : A64Run.Val} (h : keyIs q a.wd (B.types.key t) = true) (n : Nat) :
    B.types.has (n + 1) t (encC q a) = true := by
  obtain ⟨h1, h2⟩ := keyIs_un h
  cases q <;> cases a
  · exact has_un (w := .w) h1 _ n
  · exact has_un (w := .x) h1 _ n
  · cases h2 rfl
  · exact has_f64 h1 _ n

theorem paramsC_ok {B : Tables} : ∀ {ps : List Ir.Ty} {qs : List Cls} {as : List A64Run.Val}, paramsC B ps qs (as.map A64Run.Val.wd) = true →
    Ir.takes B.types ps (encL qs as) = true
  | [], [], [], _ => rfl
  | p :: ps, q :: qs, a :: as, h => by
    rw [List.map_cons, paramsC, Bool.and_eq_true] at h
    show (B.types.has B.types.depth p (encC q a) && Ir.takes B.types ps (encL qs as)) = true
    rw [paramsC_ok h.2, Bool.and_true]
    exact keyIs_has h.1 _
  | [], [], _ :: _, h => by cases h
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | _ :: _, _ :: _, [], h => by cases h

theorem encL_bits {α : Type} : ∀ {xs : List α} {as : List A64Run.Val}, xs.length = as.length → encL (xs.map fun _ => .bits) as = as.map encV
  | [], [], _ => rfl
  | _ :: xs, a :: as, h => congrArg (encV a :: ·) (encL_bits (xs := xs) (as := as) (Nat.succ.inj h))
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h

theorem params_ok {B : Tables} {ps : List Ir.Ty} {ts : List (Width × T)} {as : List A64Run.Val} (h : paramsAre B ps ts = true)
    (hw : ts.map (·.1) = as.map A64Run.Val.wd) : Ir.takes B.types ps (as.map encV) = true := by
  unfold paramsAre at h
  rw [hw] at h
  have hl := congrArg List.length hw
  rw [List.length_map, List.length_map] at hl
  have := paramsC_ok h
  rwa [encL_bits hl] at this

theorem argK_len (fl : Bool) (g : A64Run.Sig) : (argK fl g).length = g.args.length := by
  cases fl
  · exact List.length_map _
  · show (sigCls g).length = _
    unfold sigCls
    rw [List.length_map, List.length_range]

theorem argK_bits (g : A64Run.Sig) : ∀ q ∈ argK false g, q = .bits := by
  intro q h
  obtain ⟨_, _, h⟩ := List.mem_map.1 h
  exact h.symm

theorem resK_x {fl : Bool} {g : A64Run.Sig} (h : resK fl g = .dbl) : g.ret = .x := by
  cases fl
  · cases h
  · have h : resCls g = .dbl := h
    unfold resCls at h
    split at h
    · rename_i h'; exact h'.2
    · cases h

theorem toCs_ok {V : VE} {D : Defs} (hD : DefsOk V D) {Y : Ir.Types} {fl : Bool} (hO : fl = true → FloatsOk Y V.F) :
    ∀ {qs : List Cls} {ts : List (Width × T)} {as : List A64Run.Val}, qs.length = as.length → (fl = false → ∀ q ∈ qs, q = .bits) →
      ts.map (fun a => a.2.den V) = as.map encV → ((toCs fl D qs ts).map (·.2)).map (T.den V) = encL qs as
  | [], [], [], _, _, _ => rfl
  | q :: qs, t :: ts, a :: as, hl, hq, ht => by
    simp only [List.map_cons, List.cons.injEq] at ht
    show (toC fl D q t.2).den V :: _ = encC q a :: encL qs as
    rw [toC_ok hD hO (fun h => hq h q List.mem_cons_self) ht.1]
    exact congrArg _ (toCs_ok hD hO (Nat.succ.inj hl) (fun h q hm => hq h q (List.mem_cons_of_mem _ hm)) ht.2)
  | [], _, _ :: _, h, _, _ => by cases h
  | _ :: _, _, [], h, _, _ => by cases h
  | [], _ :: _, [], _, _, h => by cases h
  | _ :: _, [], _ :: _, _, _, h => by cases h

def Ret (q : Cls) {w : Width} (r : BitVec w.bits) (m : Ir.Mem) : Ir.Code.Post := fun v n => v = some (outC q w r) ∧ n = m

def CalleesIr {W : World} {M : Module} {d : Ir.Dest} {rest : List Ir.Frame} (A : Aim W M d rest) (N : Prop) (fl : Bool) (cs : List (A64Run.Callee × FnId)) (C : Calls)
    (m : Ir.Mem) : Prop :=
  ∀ (g : Nat) (q : A64Run.Callee × FnId), cs[g]? = some q → ∀ as : List A64Run.Val, as.map A64Run.Val.wd = q.1.sig.args →
    (∀ v : BitVec q.1.sig.ret.bits, (if q.1.total then some (C.t q.1.sig.ret g as) else C.p q.1.sig.ret g as) = some v →
      Spec W M q.2 (encL (argK fl q.1.sig) as) m (Ret (resK fl q.1.sig) v m)) ∧
    (N → q.1.total = false → C.p q.1.sig.ret g as = none → A.Lost q.2 (encL (argK fl q.1.sig) as) m)

section
variable {W : World} {c : Ctx} {C : Calls} {m : Ir.Mem} {V : VE} {ρ : Env} {e : Names} {st : St} {d : Ir.Dest} {rest : List Ir.Frame}
  {A : Aim W c.M d rest} {N : Prop}

theorem callOk_ok (hO : c.fl = true → FloatsOk c.M.tab.types V.F) (hG : CalleesIr A N c.fl c.cs C m) (h : StOk V ρ e st) {tot : Bool} {w : Width} {g : Nat} {as : List (Width × E)} {i : Inst} {f : FnId}
    (hc : callOk c st tot w g as i f = true) :
    (∃ x bs, c.M.fn? f = some x ∧ x.body = some bs ∧ x.head.fits c.M.tab.types (i.args.map (e.opnd W.toFixed c.M.tab)) i.ty = true) ∧
    (∀ v : BitVec w.bits, (if tot then some (C.t w g (argVals ρ as)) else C.p w g (argVals ρ as)) = some v →
      Spec W c.M f (i.args.map (e.opnd W.toFixed c.M.tab)) m (Ret (ansC c g) v m)) ∧
    (N → tot = false → C.p w g (argVals ρ as) = none → A.Lost f (i.args.map (e.opnd W.toFixed c.M.tab)) m) := by
  unfold callOk at hc
  split at hc
  · rename_i q ts us x h1 h2 h3 h4
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨c1, c3, c4, c5, c6, c7, c8, c9, c10⟩ := hc
    cases wid_inj c4
    cases Nat.eq_of_beq_eq_true c1
    subst c3
    obtain ⟨h5, h6⟩ := xArgs_ok h h2
    have hw := h6.symm.trans (widthsAre_ok c5)
    have h7 : i.args.map (e.opnd W.toFixed c.M.tab) = encL (argK c.fl q.1.sig) (argVals ρ as) := by
      rw [opndsT_ok h.D h.I h3, ← sameArgs_ok c6]
      refine toCs_ok h.D hO ?_ (fun hf => by rw [hf]; exact argK_bits _) h5
      rw [argK_len, ← hw, List.length_map]
    rw [h7]
    have h8 := hG g q h1 _ hw
    have ha : ansC c g = resK c.fl q.1.sig := by unfold ansC; rw [h1]
    rw [ha]
    refine ⟨?_, h8.1, h8.2⟩
    obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.1 c8
    refine ⟨x, bs, h4, hbs, ?_⟩
    unfold Ir.Head.fits
    rw [paramsC_ok (by rw [hw]; exact c10), c9]
    simp
  · cases hc

theorem enter_ok (h : StOk V ρ e st) {t : Ir.Target} {st' : St} (he : st.enter c t = .ok st') :
    ∃ x, c.M.block? c.f t.blk = some x ∧ st'.is = x.insts.toList ∧ st'.t = x.term ∧ (st'.n = st.n ∧ st'.Z = st.Z) ∧
      StOk V ρ (Names.bind x.params (t.args.map (e.opnd W.toFixed c.M.tab)) e) st' := by
  unfold St.enter at he
  split at he
  · rename_i x h1
    cases he
    exact ⟨x, h1, rfl, rfl, ⟨rfl, rfl⟩, h.S, h.lt, h.D, IOk.bindO h.I h.I⟩
  · cases he

def Arrives (P : Ir.State → Prop) (c : Ctx) (d : Ir.Dest) (rest : List Ir.Frame) (m : Ir.Mem) (J : Nat → List A64Run.Val → A64Run.Mem → Prop) : Prop :=
  ∀ h as mm s ws x, J h as mm → c.sites[h]? = some s → c.params[h]? = some ws → as.map A64Run.Val.wd = ws →
    c.M.block? c.f s.blk = some x → MemOk c.size mm → ∀ e, LocsOk e as s.locs → CellsAt e mm s.cells → ZsOk as s.zs →
    ∀ fr, At c.f s.blk d 0 e fr → P ⟨fr :: rest, m⟩

theorem litB_ok {V : VE} {t : T} {z : Bool} (h : litB t = some z) : (t.den V).isTrue = z := by
  unfold litB at h
  split at h <;> cases h
  · rfl
  · rename_i n
    show ((n : Int) + 1 != 0) = true
    rw [bne_iff_ne]
    omega

section
variable {R : BitVec c.rw.bits → Prop} {J : Nat → List A64Run.Val → A64Run.Mem → Prop}

theorem MemIn.to {size : Nat} {mm : A64Run.Mem} {st st' : St} (h : MemIn V size mm st) (hz : st'.Z = st.Z) : MemIn V size mm st' :=
  ⟨h.mem, by rw [hz]; exact h.len, by rw [hz]; exact h.cells⟩

theorem lands_ok (hO : c.fl = true → FloatsOk c.M.tab.types V.F) (hF : Arrives A.next c d rest m J) (h : StOk V ρ e st) {j : Nat} {as : List (Width × E)} {b : Bid} {x : Block} {mm : A64Run.Mem}
    (hm : MemIn V c.size mm st) (hr : J j (argVals ρ as) mm) (hb : c.M.block? c.f b = some x)
    (hl : (isBlk c j b && st.lands c j as) = true) {fr : Ir.Frame} (hfr : At c.f b d 0 e fr) :
    A.next ⟨fr :: rest, m⟩ := by
  rw [Bool.and_eq_true] at hl
  obtain ⟨h1, h2⟩ := hl
  unfold isBlk at h1
  unfold St.lands at h2
  split at h2
  · rename_i s ws ts hs hw hx
    rw [hs] at h1
    cases Nat.eq_of_beq_eq_true h1
    simp only [Bool.and_eq_true] at h2
    obtain ⟨h3, h4⟩ := xArgs_ok h hx
    refine hF j _ mm s ws x hr hs hw (h4.symm.trans (widthsAre_ok h2.1)) hb hm.mem e (arrive_ok hO h.D h.I h3 h2.2.1) ?_ (zsOk_ok (zS_ok h.S) h2.2.2.2) fr hfr
    have h5 := arriveC_ok h.D h.I (mm := mm) 0 (fun k t ht => by rw [Nat.zero_add]; exact hm.cells k t ht) h2.2.2.1
    intro k c hk
    have := h5 k c hk
    rwa [Nat.zero_add] at this
  · cases h2

theorem pose_step {w : Width} {z : Nat} {k k' : Prog} {q : Cls} {t : T} {v : BitVec w.bits} {st' : St} (hst : StOk V ρ e st) (hq : q = .dbl → w = .x)
    (ht : t.den V = outC q w v) (hl : Low z v.toNat) (h : Need.pose st w z k (q, t) = .step k' st') :
    k' = k ∧ StOk V (ρ.set st.n (A64Run.Val.mk w v)) e st' ∧ st'.n = st.n + 1 ∧ st'.Z = st.Z ∧ st'.is = st.is ∧ st'.t = st.t := by
  cases q with
  | bits =>
    unfold Need.pose at h
    dsimp only at h
    cases ha : T.atom t <;> rw [ha] at h <;> cases h
    exact ⟨rfl, raw_ok hst ht hl, rfl, rfl, rfl, rfl⟩
  | dbl =>
    unfold Need.pose at h
    dsimp only at h
    cases ha : T.atom t <;> rw [ha] at h <;> cases h
    cases hq rfl
    refine ⟨rfl, raw_ok hst ?_ (low0 _), rfl, rfl, rfl, rfl⟩
    show U (unF (t.den V)) = _
    rw [ht]
    exact congrArg U (unF_F64 _)

theorem pose_want {w w' : Width} {z z' : Nat} {k k' : Prog} {q q' : Cls} {t t' : T} {v : BitVec w.bits}
    (hl : Low z v.toNat) (h : Need.pose st w z k (q, t) = .want q' w' t' z' k') :
    q' = q ∧ w' = w ∧ t' = t ∧ k' = k ∧ Low z' v.toNat := by
  cases q <;> unfold Need.pose at h <;> dsimp only at h <;> cases ha : T.atom t <;> rw [ha] at h <;> cases h
  · exact ⟨rfl, rfl, rfl, rfl, hl⟩
  · exact ⟨rfl, rfl, rfl, rfl, low0 _⟩

theorem isDbl_ok {fl : Bool} {D : Defs} {Y : Ir.Types} (hD : DefsOk V D) (hO : fl = true → FloatsOk Y V.F) {w : Width} {t f : T} {v : BitVec w.bits}
    (ht : t.den V = U v) (h : isDbl fl D w t = some f) : w = .x ∧ f.den V = outC .dbl w v := by
  unfold isDbl at h
  split at h
  · obtain ⟨x, h1, h2⟩ := asF_ok hD (hO rfl) t f h
    refine ⟨rfl, ?_⟩
    rw [h2, U_inj64 (h1.symm.trans ht)]
    rfl
  · cases h

theorem fopE_dbl {D : Defs} {w : Width} {g : Nat} {ts : List (Width × T)} {q : Cls} {t : T} (h : fopE D w g ts = some (q, t)) : q = .dbl → w = .x := by
  intro hq
  subst hq
  cases w with
  | x => rfl
  | w =>
    unfold fopE at h
    split at h <;> first | exact absurd ‹Width.w = Width.x› nofun | cases h

theorem float_ok (hF : V.F = W.toFixed) (hO : c.fl = true → FloatsOk c.M.tab.types V.F)
    (hC : c.fl = true → ∀ w g as, A64Run.fbase ≤ g → C.t w g as = irFop W.toFixed w g as) (hst : StOk V ρ e st) {w : Width} {g : Nat}
    {as : List (Width × E)} (hg : (c.fl && Nat.ble A64Run.fbase g) = true) {r : Cls × T}
    (h : (xArgs st.S st.D as).bind (fopE st.D w (g - A64Run.fbase)) = some r) :
    (r.1 = .dbl → w = .x) ∧ r.2.den V = outC r.1 w (C.t w g (argVals ρ as)) := by
  rw [Bool.and_eq_true] at hg
  obtain ⟨ts, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨h3, h4⟩ := xArgs_ok hst h1
  rw [hC hg.1 w g _ (Nat.le_of_ble_eq_true hg.2), ← hF]
  exact ⟨fopE_dbl (t := r.2) h2, fopE_ok hst.D (hO hg.1) h3 h4 h2⟩

theorem ldC_ok (hO : c.fl = true → FloatsOk c.M.tab.types V.F) (hz : c.size ≤ 2 ^ 32) {mm : A64Run.Mem} (hst : StOk V ρ e st) (hm : MemIn V c.size mm st)
    {w : Width} {off : E} {t : T} (h : ldC c st w off = some t) {v : BitVec w.bits} (hv : A64Run.ldW mm (off.ev ρ .x) w = some v) : t.den V = U v := by
  unfold ldC at h
  cases hw : (c.fl && c.wide) <;> rw [hw] at h
  · exact ldT_ok hst.D hst.S hz hm.mem hm.len hm.cells h hv
  · exact ldD_ok hst.D hst.S hz hm.mem hm.len hm.cells h hv

theorem stC_ok (hO : c.fl = true → FloatsOk c.M.tab.types V.F) (hz : c.size ≤ 2 ^ 32) {mm mm' : A64Run.Mem} (hst : StOk V ρ e st)
    (hm : MemIn V c.size mm st) {w : Width} {off v : E} {Z : Cells} (h : stC c st w off v = some Z)
    (hv : A64Run.stW c.size mm (off.ev ρ .x) w (v.ev ρ w) = some mm') : MemOk c.size mm' ∧ c.size = 4 * Z.length ∧ CellsOk V mm' Z := by
  unfold stC at h
  cases hw : (c.fl && c.wide) <;> rw [hw] at h
  · exact stT_ok hst.D hst.S hz hm.mem hm.len hm.cells h hv
  · rw [Bool.and_eq_true] at hw
    exact stD_ok hst.D (hO hw.1) hst.S hz hm.mem hm.len hm.cells h hv

theorem need_step (hF : V.F = W.toFixed) (hO : c.fl = true → FloatsOk c.M.tab.types V.F)
    (hC : c.fl = true → ∀ w g as, A64Run.fbase ≤ g → C.t w g as = irFop W.toFixed w g as) (hz : c.size ≤ 2 ^ 32) {p k : Prog} {st' : St} {mm : A64Run.Mem} (h : need c p st = .step k st')
    (hr : fate C N R J p st.n ρ mm) (hst : StOk V ρ e st) (hm : MemIn V c.size mm st) (hV : ∀ i, V (i + base) = last C p st.n ρ mm i) :
    ∃ ρ' mm', fate C N R J k st'.n ρ' mm' ∧ StOk V ρ' e st' ∧ MemIn V c.size mm' st' ∧ (∀ i, V (i + base) = last C k st'.n ρ' mm' i) ∧
      st'.is = st.is ∧ st'.t = st.t := by
  unfold need at h
  split at h
  · rename_i w q k'
    split at h
    · rename_i t ht
      have hx := xR_ok hst.D hst.S q w t ht
      split at h
      · rename_i f hf
        obtain ⟨h1, h2⟩ := isDbl_ok hst.D hO hx hf
        obtain ⟨rfl, h3, h4, h5, h6, h7⟩ := pose_step hst (fun _ => h1) h2 (low0 _) h
        exact ⟨_, mm, by rw [h4]; exact hr, h3, hm.to h5, by rw [h4]; exact hV, h6, h7⟩
      · obtain ⟨rfl, h3, h4, h5, h6, h7⟩ := pose_step (q := .bits) hst nofun hx (zR_ok hst.S q w) h
        exact ⟨_, mm, by rw [h4]; exact hr, h3, hm.to h5, by rw [h4]; exact hV, h6, h7⟩
    · cases h
  · rename_i w g as k'
    cases hg : (c.fl && Nat.ble A64Run.fbase g) <;> rw [hg] at h
    · cases h
    · dsimp only [Bool.cond_true] at h
      split at h
      · rename_i r hr'
        obtain ⟨h1, h2⟩ := float_ok hF hO hC hst hg hr'
        obtain ⟨rfl, h3, h4, h5, h6, h7⟩ := pose_step hst h1 h2 (low0 _) h
        refine ⟨_, mm, by rw [h4]; exact hr, h3, hm.to h5, fun i => ?_, h6, h7⟩
        rw [h4, hV i]
        simp only [last, A64Run.onTop_eq]
      · cases h
  · rename_i w off k'
    split at h
    · rename_i t ht
      obtain ⟨v, h1, h2⟩ := hr
      have hx := ldC_ok hO hz hst hm ht h1
      cases ha : (isCell w off || (c.wide && isLitE off) || T.atom t) <;> rw [ha] at h
      · dsimp only [Bool.cond_false] at h
        split at h
        · rename_i f hf
          obtain ⟨h3, h4⟩ := isDbl_ok (Y := c.M.tab.types) hst.D (fun hw => hO (Bool.and_eq_true_iff.1 hw).1) hx hf
          obtain ⟨rfl, h5, h6, h7, h8, h9⟩ := pose_step hst (fun _ => h3) h4 (low0 _) h
          refine ⟨_, mm, by rw [h6]; exact h2, h5, hm.to h7, fun i => ?_, h8, h9⟩
          rw [h6, hV i]
          simp only [last, h1]
        · cases h
      · cases h
        refine ⟨_, mm, h2, raw_ok hst hx (low0 _), hm.to rfl, fun i => ?_, rfl, rfl⟩
        rw [hV i]
        simp only [last, h1]
        rfl
    · cases h
  · rename_i w size off v k'
    split at h
    · rename_i Z hs
      cases hb : Nat.beq size c.size <;> rw [hb] at h <;> cases h
      cases Nat.eq_of_beq_eq_true hb
      obtain ⟨m', h1, h2⟩ := hr
      obtain ⟨h3, h4, h5⟩ := stC_ok hO hz hst hm hs h1
      refine ⟨ρ, m', h2, ⟨hst.S, hst.lt, hst.D, hst.I⟩, ⟨h3, h4, h5⟩, fun i => ?_, rfl, rfl⟩
      rw [hV i]
      simp only [last, h1]
    · cases h
  · cases h
  · cases h
  · rename_i q x y
    split at h
    · rename_i z hz'
      cases h
      obtain ⟨t, h1, h2⟩ := Option.bind_eq_some_iff.1 hz'
      have hq : q.ev ρ = z := by
        have h3 := litB_ok (V := V) h2
        rw [xC_ok hst.D hst.S q t h1] at h3
        exact h3
      simp only [fate] at hr
      simp only [last] at hV
      rw [hq] at hr hV
      cases z
      · exact ⟨ρ, mm, hr, hst, hm, hV, rfl, rfl⟩
      · exact ⟨ρ, mm, hr, hst, hm, hV, rfl, rfl⟩
    · cases h
  · cases h

theorem need_want (hF : V.F = W.toFixed) (hO : c.fl = true → FloatsOk c.M.tab.types V.F)
    (hC : c.fl = true → ∀ w g as, A64Run.fbase ≤ g → C.t w g as = irFop W.toFixed w g as)
    (hz : c.size ≤ 2 ^ 32) {p k : Prog} {q : Cls} {w : Width} {t : T} {z : Nat} {mm : A64Run.Mem} (h : need c p st = .want q w t z k)
    (hr : fate C N R J p st.n ρ mm) (hst : StOk V ρ e st) (hm : MemIn V c.size mm st) :
    ∃ v : BitVec w.bits, t.den V = outC q w v ∧ Low z v.toNat ∧ fate C N R J k (st.n + 1) (ρ.set st.n (A64Run.Val.mk w v)) mm ∧
      last C p st.n ρ mm = last C k (st.n + 1) (ρ.set st.n (A64Run.Val.mk w v)) mm := by
  unfold need at h
  split at h
  · rename_i w q k'
    split at h
    · rename_i t ht
      have hx := xR_ok hst.D hst.S q w t ht
      split at h
      · rename_i f hf
        obtain ⟨h1, h2⟩ := isDbl_ok hst.D hO hx hf
        obtain ⟨rfl, rfl, rfl, rfl, h3⟩ := pose_want (v := q.ev ρ w) (low0 _) h
        exact ⟨_, h2, h3, hr, rfl⟩
      · obtain ⟨rfl, rfl, rfl, rfl, h3⟩ := pose_want (v := q.ev ρ w) (zR_ok hst.S q w) h
        exact ⟨_, hx, h3, hr, rfl⟩
    · cases h
  · rename_i w g as k'
    cases hg : (c.fl && Nat.ble A64Run.fbase g) <;> rw [hg] at h
    · cases h
    · dsimp only [Bool.cond_true] at h
      split at h
      · rename_i r hr'
        obtain ⟨h1, h2⟩ := float_ok hF hO hC hst hg hr'
        obtain ⟨rfl, rfl, rfl, rfl, h3⟩ := pose_want (v := C.t w g (argVals ρ as)) (low0 _) h
        exact ⟨_, h2, h3, hr, by simp only [last, A64Run.onTop_eq]⟩
      · cases h
  · rename_i w off k'
    split at h
    · rename_i t ht
      obtain ⟨v, h1, h2⟩ := hr
      have hx := ldC_ok hO hz hst hm ht h1
      cases ha : (isCell w off || (c.wide && isLitE off) || T.atom t) <;> rw [ha] at h
      · dsimp only [Bool.cond_false] at h
        split at h
        · rename_i f hf
          obtain ⟨h3, h4⟩ := isDbl_ok (Y := c.M.tab.types) hst.D (fun hw => hO (Bool.and_eq_true_iff.1 hw).1) hx hf
          obtain ⟨rfl, rfl, rfl, rfl, h5⟩ := pose_want (v := v) (low0 _) h
          exact ⟨v, h4, h5, h2, by simp only [last, h1]⟩
        · cases h
          exact ⟨v, hx, low0 _, h2, by simp only [last, h1]⟩
      · cases h
    · cases h
  · rename_i w size off v k'
    split at h
    · rename_i Z hs
      cases hb : Nat.beq size c.size <;> rw [hb] at h <;> cases h
    · cases h
  · cases h
  · cases h
  · split at h <;> cases h
  · cases h

theorem pose_keep {st' : St} {w : Width} {z : Nat} {k : Prog} {r : Cls × T} (hq : ∀ k' s, Need.pose st w z k r ≠ .step k' s) :
    Need.pose st' w z k r = Need.pose st w z k r := by
  obtain ⟨q, t⟩ := r
  unfold Need.pose at hq ⊢
  cases q <;> dsimp only at hq ⊢ <;> cases ha : T.atom t <;> rw [ha] at hq <;> first | rfl | exact absurd rfl (hq _ _)

theorem need_keep {p : Prog} {st' : St} (hn : st'.n = st.n) (hS : st'.S = st.S) (hD : st'.D = st.D) (hZ : st'.Z = st.Z) {q : Need}
    (h : need c p st = q) (hq : ∀ k s, q ≠ .step k s) : need c p st' = q := by
  subst h
  unfold need ldC stC at hq ⊢
  rw [hn, hS, hD, hZ]
  split <;> (try simp only at hq ⊢) <;> (try split at hq) <;> (try simp only at hq ⊢)
  · rename_i w _ _ _ t _
    cases ha : isDbl c.fl st.D w t <;> rw [ha] at hq <;> exact pose_keep hq
  · rename_i g _ _ _ _ _
    cases ha : (c.fl && Nat.ble A64Run.fbase g) <;> rw [ha] at hq
    · rfl
    · exact pose_keep hq
  · rename_i w off _ _ t _
    cases ha : (isCell w off || (c.wide && isLitE off) || T.atom t) <;> rw [ha] at hq
    · dsimp only [Bool.cond_false] at hq ⊢
      cases hf : isDbl (c.fl && c.wide) st.D w t with
      | none => rfl
      | some f =>
        rw [hf] at hq
        exact pose_keep hq
    · exact absurd rfl (hq _ _)
  · rename_i size _ _ _ _ Z _
    cases ha : Nat.beq size c.size <;> rw [ha] at hq
    · rfl
    · exact absurd rfl (hq _ _)
  · exact absurd rfl (hq _ _)

theorem go_ok (hE : V.F = W.toFixed) (hO : c.fl = true → FloatsOk c.M.tab.types V.F)
    (hC : c.fl = true → ∀ w g as, A64Run.fbase ≤ g → C.t w g as = irFop W.toFixed w g as) (hc : c.rc = .dbl → c.rw = .x ∧ c.fl = true)
    (hz : c.size ≤ 2 ^ 32) (hF : Arrives A.next c d rest m J) (hG : CalleesIr A N c.fl c.cs C m) (hQ : ∀ r, R r → A.Q (some (outC c.rc c.rw r)) m) : ∀ (fuel : Nat) (p : Prog) (st : St) (ρ : Env) (e : Names)
    (mm : A64Run.Mem), start c fuel p st = .ok () → fate C N R J p st.n ρ mm → StOk V ρ e st → MemIn V c.size mm st →
    (∀ i, V (i + base) = last C p st.n ρ mm i) → A.Safe c.f st.is st.t e m := by
  intro fuel
  induction fuel with
  | zero => intro p st ρ e mm h; cases h
  | succ fuel ih =>
    intro p st ρ e mm h hr hst hm hV
    unfold start at h
    have pure : ∀ {i : Inst} {is : List Inst} {v : T}, valT c.fl c.M.tab st.D st.I i = .ok v →
        A.Safe c.f is st.t (e.set i.res (some (v.den V))) m →
        A.Safe c.f (i :: is) st.t e m := by
      intro i is v hv hs
      refine ⟨(valT_ok (F := W.toFixed) hE hst.I hst.D hO hv m fun _ => 0).1, fun fill => ?_⟩
      rw [(valT_ok (F := W.toFixed) hE hst.I hst.D hO hv m fill).2]
      exact hs
    have skip : ∀ {i : Inst} {is : List Inst} {v : T} {nd : Need}, need c p st = nd → (∀ k s, nd ≠ .step k s) →
        valT c.fl c.M.tab st.D st.I i = .ok v → go c fuel p (st.next is i.res v) nd = .ok () →
        A.Safe c.f (i :: is) st.t e m := by
      intro i is v nd hn hq hv h
      refine pure hv ?_
      have h0 : start c fuel p (st.next is i.res v) = .ok () := by
        unfold start
        rw [need_keep (st := st) ?_ ?_ ?_ ?_ hn hq]
        · exact h
        all_goals unfold St.next; cases i.res <;> rfl
      have hn : ((st.next is i.res v).n = st.n ∧ (st.next is i.res v).Z = st.Z) ∧ (st.next is i.res v).is = is ∧ (st.next is i.res v).t = st.t := by
        unfold St.next; cases i.res <;> exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      have h3 := ih p _ ρ _ mm h0 (by rw [hn.1.1]; exact hr) (next_ok hst is i.res rfl) (hm.to hn.1.2) (by rw [hn.1.1]; exact hV)
      rw [hn.2.1, hn.2.2] at h3
      exact h3
    have follow : ∀ {t : Ir.Target} {st' : St} {nd : Need}, need c p st = nd → (∀ k s, nd ≠ .step k s) → st.enter c t = .ok st' →
        go c fuel p st' nd = .ok () →
        A.Go c.f t.blk (t.args.map (e.opnd W.toFixed c.M.tab)) e m := by
      intro t st' nd hn hq he hg
      obtain ⟨x, h1, h2, h3, h4, h5⟩ := enter_ok (W := W) hst he
      refine A.go_of h1 ?_
      have h0 : start c fuel p st' = .ok () := by
        unfold start
        have he' := he
        unfold St.enter at he'
        rw [need_keep (st := st) h4.1 ?_ ?_ h4.2 hn hq]
        · exact hg
        all_goals split at he' <;> cases he' <;> rfl
      have := ih p st' ρ _ mm h0 (by rw [h4.1]; exact hr) h5 (hm.to h4.2) (by rw [h4.1]; exact hV)
      rw [h2, h3] at this
      exact this
    generalize hn : need c p st = nd at h
    unfold go at h
    split at h
    · cases h
    · rename_i k st'
      obtain ⟨ρ', mm', h1, h2, h3, h4, h5, h6⟩ := need_step hE hO hC hz hn hr hst hm hV
      have := ih k st' ρ' e mm' h h1 h2 h3 h4
      rw [h5, h6] at this
      exact this
    · rename_i qc w t z k
      have hs : ∀ k' s, Need.want qc w t z k ≠ .step k' s := nofun
      obtain ⟨v, hx, hl, hk, hq⟩ := need_want hE hO hC hz hn hr hst hm
      rw [hq] at hV
      have hv : V (st.n + base) = A64Run.Val.mk w v := by
        rw [hV]; exact (last_lt C k _ _ _ _ (Nat.lt_succ_self _)).trans set_eq
      have model : start c fuel k (st.skip qc w t z) = .ok () → A.Safe c.f st.is st.t e m := by
        intro hg
        have h2 := def_ok hst hv hx hl
        exact ih k (st.skip qc w t z) _ e mm hg hk ⟨h2.S, h2.lt, h2.D, h2.I⟩ (hm.to rfl) hV
      split at h
      · rename_i i is his
        rw [his]
        split at h
        · rw [← his]
          exact model h
        · split at h
          · rename_i u hu
            cases hb : T.beq t u <;> rw [hb] at h
            · exact skip hn hs hu h
            · cases T.beq_eq hb
              refine pure hu ?_
              have h2 := next_ok (t := mvC qc w st.n) (def_ok hst hv hx hl) is i.res (hx.trans (mvC_den hv).symm)
              have hn : ((st.hit qc w t z is i.res).n = st.n + 1 ∧ (st.hit qc w t z is i.res).Z = st.Z) ∧ (st.hit qc w t z is i.res).is = is ∧
                  (st.hit qc w t z is i.res).t = st.t := by
                unfold St.hit St.next St.def; cases i.res <;> exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
              have h3 := ih k _ _ _ mm h (by rw [hn.1.1]; exact hk) h2 (hm.to hn.1.2) (by rw [hn.1.1]; exact hV)
              rw [hn.2.1, hn.2.2] at h3
              exact h3
          · cases h
      · rename_i his
        rw [← hq] at hV
        split at h
        · rename_i t' ht
          rw [his, ht]
          split at h
          · rename_i st' he
            exact follow hn hs he h
          · cases h
        · rename_i v' a b ht
          split at h
          · rename_i q hq'
            obtain ⟨q', h1, h2⟩ := Option.bind_eq_some_iff.1 hq'
            have hv' := opndT_ok (F := W.toFixed) hst.D hst.I h1
            have hz' := litB_ok (V := V) h2
            rw [← hv'] at hz'
            rw [his, ht]
            split at h
            · rename_i st' he
              cases q
              · exact ⟨fun e => absurd (hz'.symm.trans e) nofun, fun _ => follow hn hs he h⟩
              · exact ⟨fun _ => follow hn hs he h, fun e => absurd (hz'.symm.trans e) nofun⟩
            · cases h
          · exact model h
        · exact model h
        · cases h
    · have hs : ∀ k s, Need.rest ≠ .step k s := nofun
      split at h
      · rename_i i is his
        rw [his]
        split at h
        · rename_i f hop
          have call : ∀ {tot : Bool} {w : Width} {g : Nat} {as : List (Width × E)} {k : Prog} {v : BitVec w.bits},
              callOk c st tot w g as i f = true → start c fuel k (st.ans (ansC c g) w is i.res) = .ok () →
              (if tot then some (C.t w g (argVals ρ as)) else C.p w g (argVals ρ as)) = some v →
              fate C N R J k (st.n + 1) (ρ.set st.n (A64Run.Val.mk w v)) mm →
              last C p st.n ρ mm = last C k (st.n + 1) (ρ.set st.n (A64Run.Val.mk w v)) mm →
              A.Safe c.f (i :: is) st.t e m := by
            intro tot w g as k v hc hg hv hk hl
            refine ⟨by rw [hop]; exact nofun, fun fill => ?_⟩
            rw [hop, Ir.Code.act_call]
            have h1 := callOk_ok (W := W) hO hG hst hc
            refine ⟨h1.1, .inl ((h1.2.1 v hv).mono ?_)⟩
            rintro _ _ ⟨rfl, rfl⟩
            rw [hl] at hV
            have hv' : V (st.n + base) = A64Run.Val.mk w v := by
              rw [hV]; exact (last_lt C k _ _ _ _ (Nat.lt_succ_self _)).trans set_eq
            have h2 := ans_ok (q := ansC c g) hst hv' is i.res
            have hn : ((st.ans (ansC c g) w is i.res).n = st.n + 1 ∧ (st.ans (ansC c g) w is i.res).Z = st.Z) ∧ (st.ans (ansC c g) w is i.res).is = is ∧ (st.ans (ansC c g) w is i.res).t = st.t := by
              unfold St.ans St.next St.raw; cases i.res <;> exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
            have h3 := ih k _ _ _ mm hg (by rw [hn.1.1]; exact hk) h2 (hm.to hn.1.2) (by rw [hn.1.1]; exact hV)
            rw [hn.2.1, hn.2.2] at h3
            exact h3
          split at h
          · rename_i w g as k
            cases hc : callOk c st true w g as i f <;> rw [hc] at h
            · cases h
            · exact call hc h rfl hr rfl
          · rename_i w g as k
            cases hc : callOk c st false w g as i f <;> rw [hc] at h
            · cases h
            · rcases hr with ⟨v, h1, h2⟩ | ⟨h1, h2⟩
              · refine call hc h h1 h2 ?_
                simp only [last, A64Run.onTop_eq, h1]
              · refine ⟨by rw [hop]; exact nofun, fun fill => ?_⟩
                rw [hop, Ir.Code.act_call]
                have h3 := callOk_ok (W := W) hO hG hst hc
                exact ⟨h3.1, .inr (h3.2.2 h2 rfl h1)⟩
          · cases h
        · split at h
          · rename_i v hv
            exact skip hn hs hv h
          · cases h
      · rename_i his
        rw [his]
        split at h
        · rename_i t ht
          rw [ht]
          split at h
          · rename_i st' he
            split at h
            · rename_i j as
              cases hb : isBlk c j t.blk <;> rw [hb] at h
              · exact follow hn hs he h
              · cases hl : st'.lands c j as <;> rw [hl] at h
                · cases h
                · obtain ⟨x, h1, h2, h3, h4, h5⟩ := enter_ok (W := W) hst he
                  exact ⟨x, h1, fun fr ha => lands_ok hO hF h5 (hm.to h4.2) hr h1 (by rw [hb, hl]; rfl) ha⟩
            · exact follow hn hs he h
          · cases h
        · rename_i v a b ht
          rw [ht]
          split at h
          · rename_i q hq
            have hv := opndT_ok (F := W.toFixed) hst.D hst.I hq
            split at h
            · rename_i z hz
              have hz' := litB_ok (V := V) hz
              rw [← hv] at hz'
              split at h
              · rename_i st' he
                cases z
                · exact ⟨fun e => absurd (hz'.symm.trans e) nofun, fun _ => follow hn hs he h⟩
                · exact ⟨fun _ => follow hn hs he h, fun e => absurd (hz'.symm.trans e) nofun⟩
              · cases h
            · split at h
              · rename_i q' x y
                split at h
                · rename_i t sa sb h1 h2 h3
                  cases hb : T.beq t q <;> rw [hb] at h
                  · cases h
                  · cases T.beq_eq hb
                    have hc := hv.trans (xC_ok hst.D hst.S q' q h1)
                    dsimp only [Bool.cond_true] at h
                    split at h
                    · rename_i u hu
                      cases u
                      simp only [fate] at hr
                      show (((e.opnd W.toFixed c.M.tab v).isTrue = true → _) ∧ ((e.opnd W.toFixed c.M.tab v).isTrue = false → _))
                      rw [hc]
                      refine ⟨fun hq => ?_, fun hq => ?_⟩ <;> replace hq : q'.ev ρ = _ := hq
                      · simp only [last, hq, ite_true] at hV hr
                        obtain ⟨x', h1, h2, h3, h4, h5⟩ := enter_ok (W := W) hst h2
                        refine A.go_of h1 ?_
                        have := ih x sa ρ _ mm hu (by rw [h4.1]; exact hr) h5 (hm.to h4.2) (by rw [h4.1]; exact hV)
                        rw [h2, h3] at this
                        exact this
                      · simp only [last, hq, Bool.false_eq_true, ite_false] at hV hr
                        obtain ⟨x', h1, h2, h3, h4, h5⟩ := enter_ok (W := W) hst h3
                        refine A.go_of h1 ?_
                        have := ih y sb ρ _ mm h (by rw [h4.1]; exact hr) h5 (hm.to h4.2) (by rw [h4.1]; exact hV)
                        rw [h2, h3] at this
                        exact this
                    · cases h
                · cases h
              · cases h
          · cases h
        · rename_i o ht
          rw [ht]
          split at h
          · rename_i q
            split at h
            · rename_i a b h1 h2
              cases hb : eqF st.D (toC c.fl st.D c.rc a) b <;> rw [hb] at h
              · cases h
              · show A.Q (some _) m
                have h3 := toC_ok hst.D hO (q := c.rc) (v := A64Run.Val.mk c.rw (q.ev ρ c.rw)) (fun hf => ?_)
                  ((xE_ok hst.D hst.S q c.rw a h1).trans (encV_mk _ _).symm)
                · rw [(opndT_ok (F := W.toFixed) hst.D hst.I h2).trans ((eqF_ok hst.D hb).symm.trans <| h3.trans (encC_mk fun e => (hc e).1))]
                  exact hQ _ hr
                · cases hrc : c.rc with
                  | bits => rfl
                  | dbl => rw [(hc hrc).2] at hf; cases hf
            · cases h
          · cases h
        · cases h

end

end

end A64Stave

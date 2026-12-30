import A64Safe.OutEnd

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

abbrev Consts := List (BitVec 64 × List (BitVec 8))

def ConstsHold (D : Consts) (M : Mem) : Prop :=
  ∀ p, p ∈ D → p.2.length < 2 ^ 64 ∧ ∀ x : BitVec 64, (x - p.1).toNat < p.2.length → M x = p.2[(x - p.1).toNat]?

def constBare (l : List (BitVec 8)) : Mem := fun x => l[x.toNat]?

def entries (bs : List (BitVec 8)) (l : Pull) (w : Width) : List Nat :=
  (List.range bs.length).filterMap fun i =>
    if i % l.mw.bytes = 0 then (l.raw { State.empty with mem := constBare bs } (BitVec.ofNat 64 i)).map fun v => (of64 w v).toNat else none

def constLeast : List Nat → Nat
  | [] => 0
  | [a] => a
  | a :: t => Nat.min a (constLeast t)

def constMost : List Nat → Nat
  | [] => 0
  | a :: t => Nat.max a (constMost t)

def ConstIn (l : Pull) (a : BitVec 64) {w : Width} (v : BitVec w.bits) : Consts → Prop
  | [] => True
  | p :: t => ((a - p.1).toNat + l.mw.bytes ≤ p.2.length → (a - p.1).toNat % l.mw.bytes = 0 →
      constLeast (entries p.2 l w) ≤ v.toNat ∧ v.toNat ≤ constMost (entries p.2 l w)) ∧ ConstIn l a v t

def OffConsts (n : Nat) (a : BitVec 64) : Consts → Prop
  | [] => True
  | p :: t => (p.2.length ≤ (a - p.1).toNat ∧ n ≤ (p.1 - a).toNat) ∧ OffConsts n a t

def MovesC (B : Bufs) (D : Consts) (K : Nat → Env → Prop) (l : List Move) (n : Nat) (ρ : Env) : Prop :=
  match l with
  | [] => K n ρ
  | .bind w r :: t => ∀ v : BitVec w.bits, RhsP ρ w v (MovesC B D K t (n + 1) (ρ.set n (Val.mk w v))) r
  | .load _ l a :: t => InBufs l.mw.bytes (a.ev ρ .x) B ∧
      ∀ v : BitVec l.wd.bits, FitsP l v.toNat (ConstIn l (a.ev ρ .x) v D → MovesC B D K t (n + 1) (ρ.set n (Val.mk l.wd v)))
  | .store _ mw a _ _ :: t => InBufs mw.bytes (a.ev ρ .x) B ∧ OffConsts mw.bytes (a.ev ρ .x) D ∧ MovesC B D K t n ρ
  | .live _ a :: t => ¬ a.ev ρ .x = 0#64 ∧ MovesC B D K t n ρ
  | .fop w _ _ :: t => ∀ v : BitVec w.bits, MovesC B D K t (n + 1) (ρ.set n (Val.mk w v))
  | .free :: t => ∀ v : BitVec 64, MovesC B D K t (n + 1) (ρ.set n (.x v))
  | .ask _ _ :: _ | .deal _ _ _ _ _ :: _ => False

def BodyC (B : Bufs) (D : Consts) (I : Nat → List Val → Prop) (p : Prog) (n : Nat) (ρ : Env) : Prop :=
  match p with
  | .ret _ => True
  | .bind w r k => ∀ v : BitVec w.bits, RhsP ρ w v (BodyC B D I k (n + 1) (ρ.set n (Val.mk w v))) r
  | .ite c t f => (CndP ρ c → BodyC B D I t n ρ) ∧ (¬ CndP ρ c → BodyC B D I f n ρ)
  | .jump h as => I h (argVals ρ as)
  | .callT w _ _ k => ∀ v : BitVec w.bits, BodyC B D I k (n + 1) (ρ.set n (Val.mk w v))
  | .callP w g as k =>
    match Nat.blt g outBase, as with
    | true, _ => ∀ v : BitVec w.bits, BodyC B D I k (n + 1) (ρ.set n (Val.mk w v))
    | false, (.x, a) :: _ => InBufs (pullOf w (g - outBase)).mw.bytes (a.ev ρ .x) B ∧
        ∀ v : BitVec w.bits, FitsP (pullOf w (g - outBase)) v.toNat
          (ConstIn (pullOf w (g - outBase)) (a.ev ρ .x) v D → BodyC B D I k (n + 1) (ρ.set n (Val.mk w v)))
    | false, _ => False
  | .load w _ k => ∀ v : BitVec w.bits, BodyC B D I k (n + 1) (ρ.set n (Val.mk w v))
  | .store _ _ _ _ k => BodyC B D I k n ρ
  | .loadN h _ k => ∀ v : BitVec 32, v.toNat < 2 ^ (8 * nBytes h) → BodyC B D I k (n + 1) (ρ.set n (Val.mk .w v))
  | .storeN _ _ _ _ k => BodyC B D I k n ρ

def BlkC (B : Bufs) (D : Consts) (I : Nat → List Val → Prop) (b : Blk) (as : List Val) : Prop :=
  MovesC B D (fun n ρ => BodyC B D I b.body n ρ) b.moves as.length (envOf as)

theorem constLeast_le : ∀ {l : List Nat} {a : Nat}, a ∈ l → constLeast l ≤ a
  | [b], a, h => Nat.le_of_eq (List.mem_singleton.1 h).symm
  | b :: c :: t, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (constLeast_le h)

theorem le_constMost : ∀ {l : List Nat} {a : Nat}, a ∈ l → a ≤ constMost l
  | b :: t, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_constMost h) (Nat.le_max_right _ _)

theorem raw_same {l : Pull} {M M' : Mem} {a a' : BitVec 64}
    (h : ∀ j, j < l.mw.bytes → M (a + BitVec.ofNat 64 j) = M' (a' + BitVec.ofNat 64 j)) :
    l.raw { State.empty with mem := M } a = l.raw { State.empty with mem := M' } a' := by
  have h0 : M a = M' a' := by
    have := h 0 (by cases l.mw <;> decide)
    rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero] at this
  obtain ⟨mw, sg, wd⟩ := l
  have e5 (a : BitVec 64) : a + 4#64 + 1#64 = a + 5#64 := by rw [BitVec.add_assoc]; rfl
  have e6 (a : BitVec 64) : a + 4#64 + 2#64 = a + 6#64 := by rw [BitVec.add_assoc]; rfl
  have e7 (a : BitVec 64) : a + 4#64 + 3#64 = a + 7#64 := by rw [BitVec.add_assoc]; rfl
  cases mw with
  | b => cases sg <;> simp only [Pull.raw, Bool.false_eq_true, ite_false, ite_true, readMem, readMemSigned, State.readU8, h0]
  | h =>
    have h1 : M (a + 1#64) = M' (a' + 1#64) := h 1 (Nat.le_of_ble_eq_true rfl)
    cases sg <;> simp only [Pull.raw, Bool.false_eq_true, ite_false, ite_true, readMem, readMemSigned, State.readU16, h0, h1]
  | w =>
    have h1 : M (a + 1#64) = M' (a' + 1#64) := h 1 (Nat.le_of_ble_eq_true rfl)
    have h2 : M (a + 2#64) = M' (a' + 2#64) := h 2 (Nat.le_of_ble_eq_true rfl)
    have h3 : M (a + 3#64) = M' (a' + 3#64) := h 3 (Nat.le_of_ble_eq_true rfl)
    cases sg <;> simp only [Pull.raw, Bool.false_eq_true, ite_false, ite_true, readMem, readMemSigned, State.readU32, h0, h1, h2, h3]
  | x =>
    have h1 : M (a + 1#64) = M' (a' + 1#64) := h 1 (Nat.le_of_ble_eq_true rfl)
    have h2 : M (a + 2#64) = M' (a' + 2#64) := h 2 (Nat.le_of_ble_eq_true rfl)
    have h3 : M (a + 3#64) = M' (a' + 3#64) := h 3 (Nat.le_of_ble_eq_true rfl)
    have h4 : M (a + 4#64) = M' (a' + 4#64) := h 4 (Nat.le_of_ble_eq_true rfl)
    have h5 : M (a + 5#64) = M' (a' + 5#64) := h 5 (Nat.le_of_ble_eq_true rfl)
    have h6 : M (a + 6#64) = M' (a' + 6#64) := h 6 (Nat.le_of_ble_eq_true rfl)
    have h7 : M (a + 7#64) = M' (a' + 7#64) := h 7 (Nat.le_of_ble_eq_true rfl)
    cases sg <;> simp only [Pull.raw, Bool.false_eq_true, ite_false, ite_true, readMem, readMemSigned, State.readU64, State.readU32, e5, e6, e7,
      h0, h1, h2, h3, h4, h5, h6, h7]

variable {D : Consts} {M : Mem}

theorem const_in {l : Pull} {a : BitVec 64} {w : Width} {v : BitVec w.bits} (hD : ConstsHold D M)
    (hv : (l.raw { State.empty with mem := M } a).map (of64 w) = some v) : ConstIn l a v D := by
  induction D with
  | nil => exact True.intro
  | cons p t ih =>
    refine ⟨fun h1 h2 => ?_, ih fun q hq => hD q (List.mem_cons_of_mem _ hq)⟩
    obtain ⟨hlen, hbytes⟩ := hD p List.mem_cons_self
    have hpos : 0 < l.mw.bytes := by cases l.mw <;> decide
    have hsame : l.raw { State.empty with mem := constBare p.2 } (BitVec.ofNat 64 (a - p.1).toNat) = l.raw { State.empty with mem := M } a := by
      refine (raw_same fun j hj => ?_).symm
      have h3 : (a + BitVec.ofNat 64 j - p.1).toNat = (a - p.1).toNat + j := by
        generalize p.2.length = n at h1 hlen
        generalize l.mw.bytes = m at h1 hj
        bv_omega
      rw [hbytes _ (by rw [h3]; omega), h3]
      unfold constBare
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := (a - p.1).toNat) (by omega),
        Nat.mod_eq_of_lt (a := j) (by omega), Nat.mod_eq_of_lt (by omega)]
    have hmem : v.toNat ∈ entries p.2 l w := by
      refine List.mem_filterMap.2 ⟨(a - p.1).toNat, List.mem_range.2 (by omega), ?_⟩
      rw [ite_eq_left h2, hsame]
      obtain ⟨r, h4, h5⟩ := Option.map_eq_some_iff.1 hv
      rw [h4, ← h5]
      rfl
    exact ⟨constLeast_le hmem, le_constMost hmem⟩

theorem const_store {n : Nat} {a v : BitVec 64} (hD : ConstsHold D M) (h : OffConsts n a D) : ConstsHold D (wr M a n v) := by
  have off : ∀ {D : Consts}, OffConsts n a D → ∀ p, p ∈ D → p.2.length ≤ (a - p.1).toNat ∧ n ≤ (p.1 - a).toNat := by
    intro D
    induction D with
    | nil => exact fun _ _ hp => by cases hp
    | cons q t ih =>
      intro h p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact h.1
      · exact ih h.2 p hp
  intro p hp
  refine ⟨(hD p hp).1, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := off h p hp
  rw [← (hD p hp).2 x hx]
  unfold wr
  rw [ite_eq_right]
  intro hh
  generalize p.2.length = k at h1 hx
  bv_omega

theorem moves_ok_const {B : Bufs} {K : Nat → Env → Prop} (l : List Move) :
    ∀ {n : Nat} {ρ : Env} {M : Mem} {ans : List Answer} {z : Mem} {hp : HeapB},
    Covers B M → ConstsHold D M → MovesC B D K l n ρ →
    (∃ q, runs l ⟨n, ρ, M, ans, z, hp⟩ = .ok q ∧ K q.n q.ρ ∧ Covers B q.M ∧ ConstsHold D q.M) ∨
      ∃ e, runs l ⟨n, ρ, M, ans, z, hp⟩ = .error e ∧ Halt.rests e = true := by
  induction l with
  | nil => exact fun hc hD h => .inl ⟨_, rfl, h, hc, hD⟩
  | cons s t ih =>
    intro n ρ M ans z hp hc hD h
    cases s with
    | bind w r => exact ih hc hD (rhs_use (h (r.ev ρ w)))
    | load pc l a =>
      obtain ⟨h1, h2⟩ := h
      obtain ⟨v, h3, h4⟩ := pull_some hc l l.wd h1
      have h3' : l.get M (a.ev ρ .x) = some v := h3
      simp only [runs, Move.run, h3']
      exact ih hc hD (fits_use (h2 v) h4 (const_in hD h3))
    | store pc mw a w v =>
      obtain ⟨h1, h2, h3⟩ := h
      obtain ⟨M', h4, h5⟩ := within_push hc h1 (zx w (v.ev ρ w))
      have hM' : M' = wr M (a.ev ρ .x) mw.bytes (zx w (v.ev ρ w)) := by
        unfold push at h4
        split at h4
        · exact (Option.some.inj h4).symm
        · cases h4
      rw [hM'] at h4 h5
      simp only [runs, Move.run, h4]
      exact ih h5 (const_store hD h2) h3
    | ask pc g => exact False.elim h
    | deal pc g D up as => exact False.elim h
    | live pc a =>
      rw [runs, show (Move.live pc a).run ⟨n, ρ, M, ans, z, hp⟩ = .ok ⟨n, ρ, M, ans, z, hp⟩ from ite_eq_right fun hh => h.1 (beq_iff_eq.1 hh)]
      exact ih hc hD h.2
    | fop w g as => exact ih hc hD (h _)
    | free =>
      cases ans with
      | nil => exact .inr ⟨.asked, rfl, rfl⟩
      | cons a u => exact ih hc hD (h a.r)

theorem body_ok_const {rw : Width} {B : Bufs} {I : Nat → List Val → Prop} {C : Calls} (hc : Covers B M) (hD : ConstsHold D M) (p : Prog) :
    ∀ {n : Nat} {ρ : Env} {m : Mem}, BodyC B D I p n ρ →
    (∃ r, p.go (rw := rw) (C.on M) n ρ m = .ok (.ret r)) ∨ (∃ h as m', p.go (rw := rw) (C.on M) n ρ m = .ok (.jump h as m') ∧ I h as) ∨
      p.go (rw := rw) (C.on M) n ρ m = .error .inner := by
  induction p with
  | ret e => exact fun _ => .inl ⟨_, rfl⟩
  | bind w r k ih => exact fun {n ρ m} h => ih (rhs_use (h (r.ev ρ w)))
  | ite c t f iht ihf =>
    intro n ρ m h
    unfold Prog.go
    cases hc : c.ev ρ with
    | true => exact iht (h.1 ((cnd_iff ρ c).2 hc))
    | false => exact ihf (h.2 (cnd_not ρ c hc))
  | jump h as => exact fun hi => .inr (.inl ⟨_, _, _, rfl, hi⟩)
  | callT w g as k ih => exact fun h => ih (h _)
  | callP w g as k ih =>
    intro n ρ m h
    unfold BodyC at h
    split at h
    · rename_i hg
      have hg : g < outBase := Nat.le_of_ble_eq_true hg
      unfold Prog.go
      split
      · rename_i v _
        exact ih (h v)
      · refine .inr (.inr ?_)
        rw [ite_eq_left hg]
    · rename_i a t hg
      have hg : ¬ g < outBase := fun hh => by
        have : Nat.blt g outBase = true := Nat.ble_eq_true_of_le hh
        rw [this] at hg
        exact Bool.noConfusion hg
      generalize hl : pullOf w (g - outBase) = l at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨v, h3, h4⟩ := pull_some hc l w h1
      have h5 : (C.on M).p w g (argVals ρ ((.x, a) :: t)) = some v := by
        show (if g < outBase then _ else _) = _
        rw [ite_eq_right hg]
        show ((pullOf w (g - outBase)).raw _ _).map _ = _
        rw [hl]
        exact h3
      unfold Prog.go
      rw [h5]
      exact ih (fits_use (h2 v) h4 (const_in hD h3))
    · cases h
  | load w off k ih =>
    intro n ρ m h
    unfold Prog.go
    cases ldW m (off.ev ρ .x) w with
    | none => exact .inr (.inr rfl)
    | some v => exact ih (h v)
  | store w size off v k ih =>
    intro n ρ m h
    unfold Prog.go
    cases stW size m (off.ev ρ .x) w (v.ev ρ w) with
    | none => exact .inr (.inr rfl)
    | some v => exact ih h
  | loadN hf off k ih =>
    intro n ρ m h
    unfold Prog.go
    cases hv : ldN m (off.ev ρ .x) hf with
    | none => exact .inr (.inr rfl)
    | some v => exact ih (h v (ldN_lt hv))
  | storeN hf size off v k ih =>
    intro n ρ m h
    unfold Prog.go
    cases stN size m (off.ev ρ .x) hf (v.ev ρ .w) with
    | none => exact .inr (.inr rfl)
    | some v => exact ih h

theorem stays_in_const {rw : Width} {B : Bufs} {I : Nat → List Val → Prop} {C : Calls} {bs : List Blk}
    (hb : ∀ h as, I h as → BlkC B D I (blockAt bs h) as) (k : Nat) : ∀ {h : Nat} {as : List Val} {m M : Mem} {ans : List Answer} {hp : HeapB},
    I h as → Covers B M → ConstsHold D M → ∀ pc, outer rw C bs k h as m M ans hp ≠ .error (.outside pc) := by
  induction k with
  | zero => exact fun _ _ _ _ h => by cases h
  | succ k ih =>
    intro h as m M ans hp hi hc hD pc he
    unfold outer at he
    rcases moves_ok_const (B := B) (D := D) (ans := ans) (z := m) (hp := hp) _ hc hD (hb h as hi) with ⟨q, h1, h2, h3, h4⟩ | ⟨e, h1, h8⟩
    · rw [h1] at he
      dsimp only at he
      rcases body_ok_const (rw := rw) (C := C) (m := q.z) h3 h4 _ h2 with ⟨r, h5⟩ | ⟨h', as', m', h5, h6⟩ | h5
      · rw [h5] at he; cases he
      · rw [h5] at he
        exact ih h6 h3 h4 pc he
      · rw [h5] at he; cases he
    · rw [h1] at he
      cases he
      cases h8

theorem fine_const_g {img : Mem} {base : BitVec 64} {callee : Nat → BitVec 64} {o : OFn} {bs : List Blk} {B : Bufs} {I : Nat → List Val → Prop}
    {s : State} {as : List Val} {gs : List (BitVec 64)} (hc : o.checkG bs = true) (hf : o.free = false) (hn : o.u.callees = [])
    (hpl : ∃ data, Placed img base o.u.code callee data ∧ A64Run.Holds img o.u.data data ∧ GMapOk o gs data) (hp : Pre img base o.u.sig.depth s)
    (hw : as.map Val.wd = o.u.sig.args) (ha : ArgsAt s as o.u.sig.locs) (hM : Lends img o.u.sig.depth s M)
    (hb : ∀ h as, I h as → BlkC B D I (blockAt bs h) as) (h0 : I 0 (as ++ gs.map Val.x)) (hB : Covers B M) (hD : ConstsHold D M) (k : Nat)
    (hq : dry bs = true := by kernel_rfl) : FineG o bs s as gs M k [] :=
  ⟨stays_in_const hb k h0 hB hD, by
    rw [loose_plain hf]
    exact calls_plain_g hc hf hq hpl (none_ok hn) noCalls_float hp hw ha hM k⟩

end A64Safe

#print axioms A64Safe.fine_const_g

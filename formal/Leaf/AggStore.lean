import Leaf.AggLeaves

set_option autoImplicit false

namespace Leaf.Agg

open A64Leaf (isScalarTy scalarByteWidth)

structure Room (A : BitVec 64) (n : Nat) (m : Ir.Mem) : Prop where
  fits : Fits m
  held : ∃ r ∈ m.live, r.base = A ∧ n ≤ r.size ∧ r.kind ≠ .text

theorem Room.same {A : BitVec 64} {n : Nat} {m m1 : Ir.Mem} (h : Room A n m) (hl : m1.live = m.live) : Room A n m1 :=
  ⟨by unfold Fits; rw [hl]; exact h.fits, by rw [hl]; exact h.held⟩

theorem Room.reach {A : BitVec 64} {n : Nat} {m : Ir.Mem} (h : Room A n m) {o k : Nat} (hk : o + k ≤ n) (hn : n < 2 ^ 64) :
    m.reach (A + BitVec.ofNat 64 o) k true = none := by
  obtain ⟨r, hr, rfl, hs, ht⟩ := h.held
  have hf := h.fits r hr
  unfold Ir.Mem.reach
  split
  · rfl
  · have hany : (m.live.any fun q => q.has (r.base + BitVec.ofNat 64 o) k && (!true || q.kind != .text)) = true := by
      rw [List.any_eq_true]
      refine ⟨r, hr, ?_⟩
      simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, bne_iff_ne]
      refine ⟨?_, ht⟩
      unfold Ir.Region.has
      simp only [Bool.and_eq_true, decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    rw [ite_eq_left hany]

theorem do_elem {F : Ir.Fixed} {B : Ir.Tables} {e' : Ir.Env} {m : Ir.Mem} {t : Ir.Ty} {r : Ir.Vid} {a : Ir.Opnd} {x : Ir.Val}
    {o : Nat} {is : List Ir.Inst} {e1 : Ir.Env} {m2 : Ir.Mem} (ht : B.types.elem t = 1) (ha : ev B.types e' a = some x)
    (h : Does F B is (e'.set (some r) (some (.addr (x.word + BitVec.ofNat 64 o)))) m e1 m2) :
    Does F B (inst (some r) .addrElem (some t) [a, .int (o : Int) none] [some t] :: is) e' m e1 m2 := by
  refine .cons (fill := fun _ => 0) (v := some (.addr (x.word + BitVec.ofNat 64 o))) nofun ?_ ⟨nofun, nofun⟩ h
  change Ir.act F B m _ .addrElem (some t) [some t] [Ir.opnd F B e' a, .int o] = _
  rw [ev_opnd ha F]
  change Ir.Act.val (some (.addr (x.word + BitVec.ofInt 64 ((o : Int) * (B.types.elem t : Int))))) m = _
  rw [ht, Int.natCast_one, Int.mul_one, BitVec.ofInt_natCast]

theorem do_store {F : Ir.Fixed} {B : Ir.Tables} {e' : Ir.Env} {m : Ir.Mem} {t q : Ir.Ty} {a b : Ir.Opnd} {x y : Ir.Val}
    {is : List Ir.Inst} {e1 : Ir.Env} {m2 : Ir.Mem} (hq : B.types.pointee q = t)
    (hp : B.types.param .store 0 [B.types.key q, B.types.key t] = false)
    (ha : ev B.types e' a = some x) (hb : ev B.types e' b = some y)
    (hr : m.reach x.word (B.types.lay t).size true = none)
    (h : Does F B is e' (m.write x.word (B.types.store t y)) e1 m2) :
    Does F B (inst none .store none [a, b] [some q, some t] :: is) e' m e1 m2 := by
  refine .cons (fill := fun _ => 0) (v := none) nofun ?_ ⟨nofun, nofun⟩ h
  change Ir.act F B m _ .store none [some q, some t] [Ir.opnd F B e' a, Ir.opnd F B e' b] = _
  rw [ev_opnd ha F, ev_opnd hb F]
  change (if B.types.param .store 0 [B.types.key q, B.types.key t] = true then _ else
    Ir.storeAt B.types m x.word (B.types.pointee q) y) = _
  rw [ite_eq_right (by rw [hp]; decide)]
  unfold Ir.storeAt
  rw [hq, hr]

def InMem (T : Ir.Types) (A : BitVec 64) (m : Ir.Mem) (t : Ir.Ty) (o : Nat) (v : Ir.Val) : Prop :=
  ∀ (k : Nat) (b : UInt8), (T.encode 1 t v)[k]? = some (some b) → m.byte (A + BitVec.ofNat 64 (o + k)) = some b

theorem store_one {T : Ir.Types} {t : Ir.Ty} (h : isScalarTy T t = true) (v : Ir.Val) : T.store t v = T.encode 1 t v :=
  encode_scalar h T.keys.size 0 v

theorem add_split (A : BitVec 64) (o k : Nat) : A + BitVec.ofNat 64 (o + k) = A + BitVec.ofNat 64 o + BitVec.ofNat 64 k := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem in_new {T : Ir.Types} {A : BitVec 64} {m : Ir.Mem} {t : Ir.Ty} {o : Nat} {v : Ir.Val} (h : isScalarTy T t = true)
    (hs : (T.lay t).size < 2 ^ 64) : InMem T A (m.write (A + BitVec.ofNat 64 o) (T.store t v)) t o v := by
  intro k b hb
  rw [store_one h, add_split]
  obtain ⟨hk, hv⟩ := List.getElem?_eq_some_iff.mp hb
  rw [A64Leaf.mem_byte_write_at _ _ _ _ hk (by rw [enc_length]; exact hs)]
  exact hv

theorem in_old {T : Ir.Types} {A : BitVec 64} {m : Ir.Mem} {t u : Ir.Ty} {o q n : Nat} {v w : Ir.Val} (h : isScalarTy T t = true)
    (hn : n < 2 ^ 64) (ho : o + (T.lay t).size ≤ n) (hq : q + (T.lay u).size ≤ n)
    (hd : o + (T.lay t).size ≤ q ∨ q + (T.lay u).size ≤ o) (hw : InMem T A m u q w) :
    InMem T A (m.write (A + BitVec.ofNat 64 o) (T.store t v)) u q w := by
  intro k b hb
  have hk := (List.getElem?_eq_some_iff.mp hb).1
  rw [enc_length] at hk
  rw [A64Leaf.mem_byte_write_other]
  · exact hw k b hb
  · intro j hj he
    rw [store_one h, enc_length] at hj
    rw [← add_split] at he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
    have := A.isLt
    omega

def Outside (A : BitVec 64) (n : Nat) (m m1 : Ir.Mem) : Prop :=
  ∀ x : BitVec 64, (∀ j : Nat, j < n → x ≠ A + BitVec.ofNat 64 j) → m1.byte x = m.byte x

theorem write_outside {T : Ir.Types} {A : BitVec 64} {m : Ir.Mem} {t : Ir.Ty} {o n : Nat} {v : Ir.Val} (h : isScalarTy T t = true)
    (ho : o + (T.lay t).size ≤ n) : Outside A n m (m.write (A + BitVec.ofNat 64 o) (T.store t v)) := by
  intro x hx
  refine A64Leaf.mem_byte_write_other _ _ _ _ fun j hj => ?_
  rw [store_one h, enc_length] at hj
  rw [← add_split]
  exact hx _ (by omega)

theorem cast_ptr {T : Ir.Types} {q : Ir.Ty} (h : splitInst.keyThin T q = true) (v : Ir.Val) :
    Ir.Cast.run T q .exact v = .addr v.word ∧ (T.key q).opaque = false := by
  unfold splitInst.keyThin at h
  split at h
  · rename_i s u hk
    rw [Bool.not_eq_true'] at h
    exact ⟨cast_thin (.inl hk) h v, by rw [hk]; rfl⟩
  · rename_i s u hk
    rw [Bool.not_eq_true'] at h
    exact ⟨cast_thin (.inr hk) h v, by rw [hk]; rfl⟩
  · cases h

theorem write_thread (cs : Ir.Cells) : ∀ (m : Ir.Mem) (a : Ir.Word), (m.write a cs).thread = m.thread := by
  induction cs with
  | nil => intro m a; rfl
  | cons c cs ih =>
    intro m a
    rw [Ir.Mem.write, ih]
    cases c <;> rfl

theorem stores_do {F : Ir.Fixed} {B : Ir.Tables} {K : Kit} (hK : K.ok B.types = true) {O : Out} {A : BitVec 64} {n : Nat}
    (hn : n < 2 ^ 64) (hl : ∀ (i : Nat) (l : Ir.Ty × Nat × Ir.Ty), O.leaves[i]? = some l → leafOk B.types n l = true)
    (hd : O.leaves.Pairwise fun a b => a.2.1 + (B.types.lay a.1).size ≤ b.2.1) {xs : List Ir.Opnd} {vs : List Ir.Val} :
    ∀ (is : List Nat) {r : Ir.Vid} {js : List Ir.Inst} {e : Ir.Env} {m : Ir.Mem} (S : Nat → Prop),
      storesOf K O xs r is = some js → Room A n m → e.val O.ptr = .addr A → O.ptr ∉ written js →
      (∀ (i : Nat) (x : Ir.Opnd), xs[i]? = some x → ∀ y, x = .val y → y ∉ written js) →
      (∀ (i : Nat) (x : Ir.Opnd), xs[i]? = some x → ∃ v, vs[i]? = some v ∧ ev B.types e x = some v) →
      (∀ i, S i → ∀ (l : Ir.Ty × Nat × Ir.Ty) (v : Ir.Val), O.leaves[i]? = some l → vs[i]? = some v → InMem B.types A m l.1 l.2.1 v) →
      ∃ e1 m1, Does F B js e m e1 m1 ∧ m1.live = m.live ∧ m1.thread = m.thread ∧ Outside A n m m1 ∧ e1.val O.ptr = .addr A ∧
        ∀ i, S i ∨ i ∈ is → ∀ (l : Ir.Ty × Nat × Ir.Ty) (v : Ir.Val), O.leaves[i]? = some l → vs[i]? = some v → InMem B.types A m1 l.1 l.2.1 v
  | [], r, js, e, m, S, h, _, ho, _, _, _, hS => by
    cases h
    exact ⟨e, m, .nil, rfl, rfl, fun _ _ => rfl, ho, fun i hi => hS i (hi.resolve_right (by simp))⟩
  | i :: is, r, js, e, m, S, h, hr, ho, hf, hx, hv, hS => by
    simp only [storesOf] at h
    split at h
    · rename_i x l js' h1 h2 h3
      cases h
      have hw : ∀ y, y ∉ written (storeAll r K O.ptr x l ++ js') → y ≠ r ∧ y ≠ r + 1 ∧ y ∉ written js' := by
        intro y hy
        unfold written storeAll at hy
        simp only [List.cons_append, List.nil_append, List.filterMap_cons, inst, castTo, List.mem_cons, not_or] at hy
        exact hy
      obtain ⟨o1, o2, o3⟩ := hw _ hf
      have hlk := hl i l h2
      unfold leafOk at hlk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true'] at hlk
      obtain ⟨⟨⟨⟨l1, l2⟩, l3⟩, l4⟩, l5⟩ := hlk
      obtain ⟨v, v1, v2⟩ := hv i x h1
      simp only [Kit.ok, Bool.and_eq_true] at hK
      obtain ⟨_, _, _, _, hel, _⟩ := ptr_key hK.1.2
      have hK' : K.ok B.types = true := by simp only [Kit.ok, Bool.and_eq_true]; exact hK
      let e1 := e.set (some r) (some (.addr (A + BitVec.ofNat 64 l.2.1)))
      let e2 := e1.set (some (r + 1)) (some (.addr (A + BitVec.ofNat 64 l.2.1)))
      have keep : ∀ y, y ≠ r → y ≠ r + 1 → e2.val y = e.val y := by
        intro y h1 h2
        change Ir.Env.val ((e.insert r _).insert (r + 1) _) y = _
        rw [Leaf.Live.val_insert, ite_eq_right fun h => h2 h.symm, Leaf.Live.val_insert, ite_eq_right fun h => h1 h.symm]
      have hev : ∀ (k : Nat) (z : Ir.Opnd), xs[k]? = some z → ev B.types e2 z = ev B.types e z := by
        intro k z hz
        cases z with
        | val y =>
          obtain ⟨a1, a2, _⟩ := hw y (hx k _ hz y rfl)
          exact congrArg some (keep y a1 a2)
        | _ => rfl
      have hreach := hr.reach l2 hn
      obtain ⟨e3, m3, d1, d2, d3, d4, d5, d6⟩ := stores_do hK' hn hl hd is (r := r + 2) (js := js') (e := e2)
        (m := m.write (A + BitVec.ofNat 64 l.2.1) (B.types.store l.1 v)) (fun k => S k ∨ k = i) h3
        (hr.same (A64Leaf.mem_live_write ..)) (by rw [keep _ o1 o2]; exact ho) o3
        (fun k z hz y hy => (hw y (hx k z hz y hy)).2.2) (fun k z hz => by rw [hev k z hz]; exact hv k z hz)
        (fun k hk l' v' hl' hv' => by
          by_cases hki : k = i
          · subst hki
            cases h2.symm.trans hl'
            cases v1.symm.trans hv'
            exact in_new l1 (by omega)
          · have hold := hS k (hk.resolve_right hki) l' v' hl' hv'
            have hlk' := hl k l' hl'
            unfold leafOk at hlk'
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hlk'
            refine in_old l1 hn l2 hlk'.1.1.1.2 ?_ hold
            obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.mp h2
            obtain ⟨b3, b4⟩ := List.getElem?_eq_some_iff.mp hl'
            have hp := List.pairwise_iff_getElem.mp hd
            rcases Nat.lt_or_gt_of_ne hki with hlt | hlt
            · have := hp k i b3 b1 hlt
              rw [b2, b4] at this
              exact .inr this
            · have := hp i k b1 b3 hlt
              rw [b2, b4] at this
              exact .inl this)
      refine ⟨e3, m3, ?_, d2.trans (A64Leaf.mem_live_write ..), d3.trans (write_thread _ _ _),
        fun y hy => (d4 y hy).trans (write_outside l1 l2 y hy), d5, fun k hk => d6 k ?_⟩
      · refine do_elem hel (x := .addr A) (congrArg some ho) ?_
        refine do_cast (x := .addr (A + BitVec.ofNat 64 l.2.1)) (cast_ptr l4 (.addr 0)).2 ev_set ?_
        rw [(cast_ptr l4 _).1]
        refine do_store (x := .addr (A + BitVec.ofNat 64 l.2.1)) (y := v) l3 l5 ev_set ?_ hreach d1
        exact (hev i x h1).trans v2
      · rcases hk with hk | hk
        · exact .inl (.inl hk)
        · rcases List.mem_cons.mp hk with hk | hk
          · exact .inl (.inr hk)
          · exact .inr hk
    · cases h

end Leaf.Agg

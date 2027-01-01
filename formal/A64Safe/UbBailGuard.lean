import A64Safe.UbBail

set_option autoImplicit false

namespace A64Safe.Ub

open A64 A64Run

structure GuardSpec where
  k : Nat
  n : Nat
  gLo : Nat
  gHi : Nat
  deriving DecidableEq, Repr, Inhabited

structure GbG where
  spec : GuardSpec
  gMay : Bool
  must : List (Nat × Nat)
  deriving DecidableEq, Repr, Inhabited

def GbG.init (specs : List GuardSpec) : List GbG :=
  specs.map fun s => ⟨s, false, []⟩

def GbG.safe (b : GbG) : Bool :=
  !b.gMay || coverL (b.must.length + 1) b.must 0 b.spec.n

def disjGuardAcc (D : Nat) (specs : List GuardSpec) (b : GbG) (y : Acc) : Bool :=
  inA D y ||
    specs.any (fun s =>
      decide (s.k ≠ b.spec.k ∧ y.a.root = symR s.k ∧ 0 ≤ y.a.lo ∧
        y.a.hi + (y.len : Int) ≤ (s.n : Int) ∧ y.a.hi + (y.len : Int) ≤ 18446744073709551616)) ||
    decide (y.a.root = symR b.spec.k ∧ 0 ≤ y.a.lo ∧
      y.a.hi + (y.len : Int) ≤ 18446744073709551616 ∧
      (y.a.hi + (y.len : Int) ≤ (b.spec.gLo : Int) ∨ (b.spec.gHi : Int) ≤ y.a.lo))

def stepGbG1 (D : Nat) (specs : List GuardSpec) (y : Acc) (b : GbG) : GbG :=
  if !y.st then b
  else
    let gMay' := b.gMay || !disjGuardAcc D specs b y
    let must' :=
      if y.a.root = symR b.spec.k ∧ y.a.lo = y.a.hi ∧ 0 ≤ y.a.lo ∧ y.a.lo + (y.len : Int) ≤ 18446744073709551616
      then addL b.must y.a.lo.toNat (y.a.lo.toNat + y.len)
      else b.must
    { b with gMay := gMay', must := must' }

def nextABG (c : Cfg) (specs : List GuardSpec) (i : Nat) (A : St) (_ : Nat × St) (gs : List GbG) : List GbG :=
  match c.code[i]? with
  | some sl => (accs c.al A sl).foldl (fun l y => l.map (stepGbG1 c.D specs y)) gs
  | none => gs

def bailGuardChk (bails : List Nat) (i : Nat) (_ : St) (gs : List GbG) : Bool :=
  !bails.contains i || gs.all GbG.safe

def RelBG (W : World) (specs : List GuardSpec) (gs : List GbG) (g : Bp) : Prop :=
  gs.map GbG.spec = specs ∧
    ∀ b, b ∈ gs →
      (b.gMay = false → ∀ j, b.spec.gLo ≤ j → j < b.spec.gHi → j < b.spec.n → j < 18446744073709551616 →
        g (W.data b.spec.k + BitVec.ofNat 64 j) = false) ∧
      (∀ j, j < b.spec.n → j < 18446744073709551616 → inL b.must j = true →
        g (W.data b.spec.k + BitVec.ofNat 64 j) = true)

private theorem stepGbG1_spec (D : Nat) (specs : List GuardSpec) (y : Acc) (b : GbG) :
    (stepGbG1 D specs y b).spec = b.spec := by
  unfold stepGbG1
  split <;> rfl

private theorem fold_map_spec (D : Nat) (specs : List GuardSpec) (l : List Acc) :
    ∀ gs : List GbG,
      (l.foldl (fun acc y => acc.map (stepGbG1 D specs y)) gs).map GbG.spec = gs.map GbG.spec := by
  induction l with
  | nil => intro gs; rfl
  | cons y l ih =>
    intro gs
    rw [List.foldl_cons, ih, List.map_map]
    congr 1
    funext b
    exact stepGbG1_spec D specs y b

private theorem offset_hitG {a x : BitVec 64} {len : Nat} (hlt : (a - x).toNat < len) :
    ∃ r, r < len ∧ a = x + BitVec.ofNat 64 r := by
  refine ⟨(a - x).toNat, hlt, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

private theorem disjGuardAcc_ne {W : World} {D : Nat} {specs : List GuardSpec}
    (hD : Disj W D (specs.map fun s => (s.k, s.n)))
    {b : GbG} (hb : b.spec ∈ specs) {y : Acc} {x : Touch} (hy : y.Of W.R x)
    (hd : disjGuardAcc D specs b y = true) {j : Nat}
    (hj_lo : b.spec.gLo ≤ j) (hj_hi : j < b.spec.gHi) (hj_n : j < b.spec.n) (hj64 : j < 18446744073709551616) :
    ¬ (W.data b.spec.k + BitVec.ofNat 64 j - x.a).toNat < x.len := by
  intro hlt
  obtain ⟨r, hr, heq⟩ := offset_hitG hlt
  have hbt : (b.spec.k, b.spec.n) ∈ specs.map fun s => (s.k, s.n) :=
    List.mem_map.mpr ⟨b.spec, hb, rfl⟩
  unfold disjGuardAcc at hd
  rw [Bool.or_eq_true, Bool.or_eq_true] at hd
  rcases hd with (hin | hs) | hself
  · have a := of_decide_eq_true hin
    obtain ⟨o, h1, h2, h3⟩ := own_at hy.1 a.1
    have hlen : y.len = x.len := hy.2.2.1
    have hd_lo : -(D : Int) ≤ o + r := by omega
    have hd_hi : o + r < 0 := by omega
    have haddr : x.a + BitVec.ofNat 64 r = spAt W.R (o + r) := by
      rw [h3]
      unfold spAt
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
      have := W.s0.sp.isLt
      omega
    exact hD.frame (b.spec.k, b.spec.n) hbt j hj_n hj64 (o + r) hd_lo hd_hi (heq.trans haddr)
  · obtain ⟨s, hs1, hs2⟩ := List.any_eq_true.mp hs
    obtain ⟨hne, hrt, hlo, hhi, h64⟩ := of_decide_eq_true hs2
    obtain ⟨o, ho1, ho2, _, ho4⟩ := hy.1
    rw [hrt] at ho4
    have hr0 : W.R (symR s.k) = (W.data s.k).toNat := root_sym _ _ _
    rw [hr0] at ho4
    have hlen : y.len = x.len := hy.2.2.1
    have hj2_lt : (o + r).toNat < s.n := by omega
    have hj2_64 : (o + r).toNat < 18446744073709551616 := by omega
    have hst : (s.k, s.n) ∈ specs.map fun s => (s.k, s.n) :=
      List.mem_map.mpr ⟨s, hs1, rfl⟩
    have haddr : x.a + BitVec.ofNat 64 r = W.data s.k + BitVec.ofNat 64 (o + r).toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have := x.a.isLt
      have := (W.data s.k).isLt
      omega
    exact hD.apart (b.spec.k, b.spec.n) hbt (s.k, s.n) hst (fun e => hne e.symm)
      j hj_n hj64 (o + r).toNat hj2_lt hj2_64 (heq.trans haddr)
  · obtain ⟨hrt, hlo, h64, hsep⟩ := of_decide_eq_true hself
    obtain ⟨o, ho1, ho2, _, ho4⟩ := hy.1
    rw [hrt] at ho4
    have hr0 : W.R (symR b.spec.k) = (W.data b.spec.k).toNat := root_sym _ _ _
    rw [hr0] at ho4
    have hlen : y.len = x.len := hy.2.2.1
    have hq_eq : x.a + BitVec.ofNat 64 r = W.data b.spec.k + BitVec.ofNat 64 (o + r).toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have := x.a.isLt
      have := (W.data b.spec.k).isLt
      omega
    have heq2 : W.data b.spec.k + BitVec.ofNat 64 j = W.data b.spec.k + BitVec.ofNat 64 (o + r).toNat :=
      heq.trans hq_eq
    have heq3 := congrArg BitVec.toNat heq2
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at heq3
    have := (W.data b.spec.k).isLt
    rcases hsep with hsep | hsep <;> omega

private theorem nextB_monoG (t u : State) (g : Bp) (a : BitVec 64) (h : g a = true) :
    nextB t u g a = true := by
  unfold nextB
  rw [h, Bool.true_or]

private theorem nextB_unchangedG {c : Cfg} {W : World} {D : Nat} {A : St} {i : Nat} {sl : Slot} {t u : State}
    (h : Starts c W) (hA : Good D W.R A t) (hp : t.pc = pcOf W.base i)
    (hsl : SlotAt W.img W.callee W.data (pcOf W.base i) sl)
    (him : ∀ a b, W.img a = some b → t.mem a = some b)
    (hno : ∀ y, y ∈ accs c.al A sl → y.st = false) (g : Bp) (a : BitVec 64) :
    nextB t u g a = g a := by
  unfold nextB
  have hfalse : ((touches t).any fun x => x.st && decide ((a - x.a).toNat < x.len)) = false := by
    apply List.any_eq_false.mpr
    intro x hx
    obtain ⟨y, hy1, hy2⟩ := accs_ok h.ok hA hp hsl him hx
    have hst : x.st = false := by rw [← hy2.2.2.2]; exact hno y hy1
    simp [hst]
  rw [hfalse, Bool.or_false]

private theorem map_init_spec : ∀ specs : List GuardSpec,
    (GbG.init specs).map GbG.spec = specs
  | [] => rfl
  | s :: ss => congrArg (List.cons s) (map_init_spec ss)

theorem bail_guard_sim {c : Cfg} {W : World} (h : Starts c W) (hlen : c.code.length < 4294967296)
    (specs : List GuardSpec) (hD : Disj W c.D (specs.map fun s => (s.k, s.n)))
    (chk : Nat → St → List GbG → Bool) :
    Sim c W Bp.empty nextB (GbG.init specs) (nextABG c specs) (fun a b => a == b) chk (RelBG W specs) where
  rel0 := by
    refine ⟨?_, ?_⟩
    · exact map_init_spec specs
    · intro b hb
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hb
      exact ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ hin => by cases hin⟩
  le a b g h1 h2 := by rw [← beq_iff_eq.mp h1]; exact h2
  step := by
    intro t u i A l p a g hg hp hA hn hpl _ hm hB hc hr
    have hgo := ghost_goes hg
    have hl := next_len hn
    have hs := List.getElem?_eq_getElem hl
    have him := goes_img h hgo
    have hsat := h.placed _ _ hs
    have hR := h.ok
    unfold nextABG
    rw [hs]
    simp only []
    refine ⟨?_, ?_⟩
    · rw [fold_map_spec]; exact hr.1
    · intro b' hb'
      cases hacc : accs c.al A (c.code[i]'hl) with
      | nil =>
        rw [hacc, List.foldl_nil] at hb'
        have hno : ∀ y, y ∈ accs c.al A (c.code[i]'hl) → y.st = false := by
          rw [hacc]; intro y hy; cases hy
        refine ⟨fun hm' j hj_lo hj_hi hj_n hj64 => ?_,
          fun j hj_n hj64 hin => nextB_monoG t u g _ ((hr.2 b' hb').2 j hj_n hj64 hin)⟩
        rw [nextB_unchangedG h hA hp hsat him hno g]
        exact (hr.2 b' hb').1 hm' j hj_lo hj_hi hj_n hj64
      | cons y ys =>
        have hlen1 := accs_length_le_one c.al A (c.code[i]'hl)
        rw [hacc] at hlen1
        have hys : ys = [] := by
          cases ys with
          | nil => rfl
          | cons _ _ => simp at hlen1
        subst hys
        rw [hacc] at hb'
        simp only [List.foldl_cons, List.foldl_nil] at hb'
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
        have hbt : b.spec ∈ specs := by
          rw [← hr.1]
          exact List.mem_map.mpr ⟨b, hb, rfl⟩
        unfold stepGbG1
        cases hst : y.st with
        | false =>
          simp only [Bool.not_false, ite_true]
          have hno : ∀ z, z ∈ accs c.al A (c.code[i]'hl) → z.st = false := by
            rw [hacc]; intro z hz; cases List.mem_singleton.mp hz; exact hst
          refine ⟨fun hm' j hj_lo hj_hi hj_n hj64 => ?_,
            fun j hj_n hj64 hin => nextB_monoG t u g _ ((hr.2 b hb).2 j hj_n hj64 hin)⟩
          rw [nextB_unchangedG h hA hp hsat him hno g]
          exact (hr.2 b hb).1 hm' j hj_lo hj_hi hj_n hj64
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          refine ⟨fun hm' j hj_lo hj_hi hj_n hj64 => ?_, fun j hj_n hj64 hin => ?_⟩
          · rw [Bool.or_eq_false_iff] at hm'
            have hm2 : disjGuardAcc c.D specs b y = true := by
              cases hdq : disjGuardAcc c.D specs b y with
              | false => rw [hdq] at hm'; cases hm'.2
              | true => rfl
            unfold nextB
            rw [Bool.or_eq_false_iff]
            refine ⟨(hr.2 b hb).1 hm'.1 j hj_lo hj_hi hj_n hj64, ?_⟩
            apply List.any_eq_false.mpr
            intro x hx
            obtain ⟨z, hz1, hz2⟩ := accs_ok hR hA hp hsat him hx
            rw [hacc] at hz1
            cases List.mem_singleton.mp hz1
            have hne := disjGuardAcc_ne hD hbt hz2 hm2 hj_lo hj_hi hj_n hj64
            intro h
            rw [Bool.and_eq_true] at h
            exact hne (of_decide_eq_true h.2)
          · split at hin
            · next hcond =>
              obtain ⟨hrt, heq, hlo, hhi⟩ := hcond
              rcases addL_in hin with hold | ⟨h1, h2⟩
              · exact nextB_monoG t u g _ ((hr.2 b hb).2 j hj_n hj64 hold)
              · have hnx : next1 t = some u := by
                  obtain ⟨i', sl, e1, e2, _, e3⟩ := hm
                  have hij := pcOf_inj (List.getElem?_eq_some_iff.mp e2).1 hl hlen (e1.symm.trans hp)
                  subst hij
                  rw [hs] at e2
                  cases e2
                  rcases e3 with e3 | e3
                  · exact e3.2.2
                  · exfalso
                    have := accs_call_nil (al := c.al) (A := A) e3.1
                    rw [hacc] at this
                    cases this
                obtain ⟨x, hx1, hx2⟩ :=
                  acc_touch hR hA h.align hp hsat him hnx (by rw [hacc]; exact List.mem_singleton.mpr rfl) hst
                have hstx : x.st = true := by rw [← hx2.2.2.2]; exact hst
                have hlenx : y.len = x.len := hx2.2.2.1
                obtain ⟨o, ho1, ho2, _, ho4⟩ := hx2.1
                have ho : o = y.a.lo := by omega
                subst ho
                rw [hrt] at ho4
                have hr0 : W.R (symR b.spec.k) = (W.data b.spec.k).toNat := root_sym _ _ _
                rw [hr0] at ho4
                unfold nextB
                rw [Bool.or_eq_true]
                refine Or.inr (List.any_eq_true.mpr ⟨x, hx1, ?_⟩)
                rw [Bool.and_eq_true]
                refine ⟨hstx, decide_eq_true ?_⟩
                have := x.a.isLt
                have := (W.data b.spec.k).isLt
                rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
                omega
            · exact nextB_monoG t u g _ ((hr.2 b hb).2 j hj_n hj64 hin)

def BailGuardAtomic (W : World) (specs : List GuardSpec) (bails : List Nat) (t : State) (g : Bp) : Prop :=
  ∀ i, i ∈ bails → t.pc = pcOf W.base i →
    ∀ s, s ∈ specs →
      (∀ j, s.gLo ≤ j → j < s.gHi → j < s.n → j < 18446744073709551616 →
        g (W.data s.k + BitVec.ofNat 64 j) = false) ∨
      (∀ j, j < s.n → j < 18446744073709551616 →
        g (W.data s.k + BitVec.ofNat 64 j) = true)

theorem bail_guard_atomic {c : Cfg} {W : World} (h : Starts c W) (specs : List GuardSpec)
    (hD : Disj W c.D (specs.map fun s => (s.k, s.n)))
    {bails : List Nat} (hbails : ∀ j, j ∈ bails → j < c.code.length)
    {inv : List (Nat × St × List GbG)} {chk : Nat → St → List GbG → Bool} {fuel : Nat}
    (hc : checkG c (GbG.init specs) inv chk (nextABG c specs) (fun a b => a == b) fuel = true)
    (hk : ∀ i A a, chk i A a = true → bailGuardChk bails i A a = true)
    {t : State} {g : Bp} (hg : GoesG c W Bp.empty nextB t g) :
    BailGuardAtomic W specs bails t g := by
  have hlen : c.code.length < 4294967296 := by
    unfold checkG at hc
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    exact (of_decide_eq_true hc.1.1).1
  obtain ⟨i, A, a, f, l, hpc, _, hrel, hchk, hn, _⟩ := track (bail_guard_sim h hlen specs hD chk) hc h hg
  intro j hj hpc' s hs
  have hij := pcOf_inj (hbails j hj) (next_len hn) hlen (hpc'.symm.trans hpc)
  subst hij
  have kb := hk j A a hchk
  unfold bailGuardChk at kb
  rw [List.contains_iff_mem.mpr hj] at kb
  simp only [Bool.not_true, Bool.false_or] at kb
  rw [← hrel.1] at hs
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
  have hat := List.all_eq_true.mp kb b hb
  unfold GbG.safe at hat
  rw [Bool.or_eq_true] at hat
  rcases hat with hmay | hcov
  · cases hbm : b.gMay with
    | false => exact Or.inl ((hrel.2 b hb).1 hbm)
    | true => rw [hbm] at hmay; cases hmay
  · exact Or.inr fun k hk1 hk2 => (hrel.2 b hb).2 k hk1 hk2 (coverL_ok hcov k (Nat.zero_le _) hk1)

end A64Safe.Ub

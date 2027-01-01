import A64Safe.UbHeap

set_option autoImplicit false

namespace A64Safe.Ub

open A64 A64Run

abbrev Bp := BitVec 64 → Bool

def Bp.empty : Bp := fun _ => false

def nextB (t _ : State) (g : Bp) : Bp :=
  fun a => g a || (touches t).any fun x => x.st && decide ((a - x.a).toNat < x.len)

structure Gb where
  k : Nat
  n : Nat
  may : Bool
  must : List (Nat × Nat)
  deriving DecidableEq, Repr, Inhabited

def Gb.init (targets : List (Nat × Nat)) : List Gb :=
  targets.map fun p => ⟨p.1, p.2, false, []⟩

def Gb.atomic (b : Gb) : Bool :=
  !b.may || coverL (b.must.length + 1) b.must 0 b.n

structure Disj (W : World) (D : Nat) (targets : List (Nat × Nat)) : Prop where
  frame : ∀ q, q ∈ targets → ∀ j, j < q.2 → j < 18446744073709551616 → ∀ d : Int, -(D : Int) ≤ d → d < 0 → W.data q.1 + BitVec.ofNat 64 j ≠ spAt W.R d
  apart : ∀ q1, q1 ∈ targets → ∀ q2, q2 ∈ targets → q1.1 ≠ q2.1 → ∀ j1, j1 < q1.2 → j1 < 18446744073709551616 → ∀ j2, j2 < q2.2 → j2 < 18446744073709551616 → W.data q1.1 + BitVec.ofNat 64 j1 ≠ W.data q2.1 + BitVec.ofNat 64 j2

def disjAcc (D : Nat) (targets : List (Nat × Nat)) (b : Gb) (y : Acc) : Bool :=
  inA D y || targets.any fun q => decide (q.1 ≠ b.k ∧ y.a.root = symR q.1 ∧ 0 ≤ y.a.lo ∧ y.a.hi + y.len ≤ q.2 ∧ y.a.hi + y.len ≤ 18446744073709551616)

def stepGb1 (D : Nat) (targets : List (Nat × Nat)) (y : Acc) (b : Gb) : Gb :=
  if !y.st then b
  else
    let may' := b.may || !disjAcc D targets b y
    let must' :=
      if y.a.root = symR b.k ∧ y.a.lo = y.a.hi ∧ 0 ≤ y.a.lo ∧ y.a.lo + y.len ≤ 18446744073709551616
      then addL b.must y.a.lo.toNat (y.a.lo.toNat + y.len)
      else b.must
    { b with may := may', must := must' }

def nextAB (c : Cfg) (targets : List (Nat × Nat)) (i : Nat) (A : St) (_ : Nat × St) (gs : List Gb) : List Gb :=
  match c.code[i]? with
  | some sl => (accs c.al A sl).foldl (fun l y => l.map (stepGb1 c.D targets y)) gs
  | none => gs

def bailChk (bails : List Nat) (i : Nat) (_ : St) (gs : List Gb) : Bool :=
  !bails.contains i || gs.all Gb.atomic

def RelB (W : World) (targets : List (Nat × Nat)) (gs : List Gb) (g : Bp) : Prop :=
  gs.map (fun b => (b.k, b.n)) = targets ∧
    ∀ b, b ∈ gs →
      (b.may = false → ∀ j, j < b.n → j < 18446744073709551616 → g (W.data b.k + BitVec.ofNat 64 j) = false) ∧
      (∀ j, j < b.n → j < 18446744073709551616 → inL b.must j = true → g (W.data b.k + BitVec.ofNat 64 j) = true)

theorem accs_length_le_one (al : Als) (A : St) (sl : Slot) : (accs al A sl).length ≤ 1 := by
  cases sl with
  | word w =>
    unfold accs
    cases h : sizeW w <;> simp [h]
  | loadD _ _ _ | loadQ _ _ _ | memLo _ _ _ _ | gotLo _ _ _ _ => simp [accs]
  | _ => simp [accs]

theorem accs_call_nil {al : Als} {A : St} {sl : Slot} (hc : isCall sl = true) : accs al A sl = [] := by
  cases sl with
  | word w =>
    unfold isCall at hc
    unfold accs sizeW
    simp only [] at hc ⊢
    cases hd : decode w with
    | none => rw [hd] at hc; cases hc
    | some j => rw [hd] at hc; cases j <;> first | rfl | cases hc
  | call _ => rfl
  | _ => cases hc

private theorem stepGb1_kn (D : Nat) (targets : List (Nat × Nat)) (y : Acc) (b : Gb) :
    (stepGb1 D targets y b).k = b.k ∧ (stepGb1 D targets y b).n = b.n := by
  unfold stepGb1
  split <;> exact ⟨rfl, rfl⟩

private theorem fold_map_kn (D : Nat) (targets : List (Nat × Nat)) (l : List Acc) :
    ∀ gs : List Gb, (l.foldl (fun acc y => acc.map (stepGb1 D targets y)) gs).map (fun b => (b.k, b.n)) = gs.map (fun b => (b.k, b.n)) := by
  induction l with
  | nil => intro gs; rfl
  | cons y l ih =>
    intro gs
    rw [List.foldl_cons, ih, List.map_map]
    congr 1
    funext b
    have h := stepGb1_kn D targets y b
    exact Prod.ext h.1 h.2

private theorem offset_hit {a x : BitVec 64} {len : Nat} (hlt : (a - x).toNat < len) :
    ∃ r, r < len ∧ a = x + BitVec.ofNat 64 r := by
  refine ⟨(a - x).toNat, hlt, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

private theorem disjAcc_ne {W : World} {D : Nat} {targets : List (Nat × Nat)} (hD : Disj W D targets)
    {b : Gb} (hb : (b.k, b.n) ∈ targets) {y : Acc} {x : Touch} (hy : y.Of W.R x)
    (hd : disjAcc D targets b y = true) {j : Nat} (hj : j < b.n) (hj64 : j < 18446744073709551616) :
    ¬ (W.data b.k + BitVec.ofNat 64 j - x.a).toNat < x.len := by
  intro hlt
  obtain ⟨r, hr, heq⟩ := offset_hit hlt
  unfold disjAcc at hd
  rw [Bool.or_eq_true] at hd
  rcases hd with hin | hq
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
    exact hD.frame (b.k, b.n) hb j hj hj64 (o + r) hd_lo hd_hi (heq.trans haddr)
  · obtain ⟨q, hq1, hq2⟩ := List.any_eq_true.mp hq
    obtain ⟨hne, hrt, hlo, hhi, h64⟩ := of_decide_eq_true hq2
    obtain ⟨o, ho1, ho2, _, ho4⟩ := hy.1
    rw [hrt] at ho4
    have hr0 : W.R (symR q.1) = (W.data q.1).toNat := root_sym _ _ _
    rw [hr0] at ho4
    have hlen : y.len = x.len := hy.2.2.1
    have hj2_lt : (o + r).toNat < q.2 := by omega
    have hj2_64 : (o + r).toNat < 18446744073709551616 := by omega
    have haddr : x.a + BitVec.ofNat 64 r = W.data q.1 + BitVec.ofNat 64 (o + r).toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have := x.a.isLt
      have := (W.data q.1).isLt
      omega
    exact hD.apart (b.k, b.n) hb q hq1 (fun e => hne e.symm) j hj hj64 (o + r).toNat hj2_lt hj2_64 (heq.trans haddr)

private theorem nextB_mono (t u : State) (g : Bp) (a : BitVec 64) (h : g a = true) :
    nextB t u g a = true := by
  unfold nextB
  rw [h, Bool.true_or]

private theorem nextB_unchanged {c : Cfg} {W : World} {D : Nat} {A : St} {i : Nat} {sl : Slot} {t u : State}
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

private theorem map_init_kn : ∀ targets : List (Nat × Nat),
    (Gb.init targets).map (fun b => (b.k, b.n)) = targets
  | [] => rfl
  | (k, n) :: ps => congrArg (List.cons (k, n)) (map_init_kn ps)

theorem bail_sim {c : Cfg} {W : World} (h : Starts c W) (hlen : c.code.length < 4294967296)
    (targets : List (Nat × Nat)) (hD : Disj W c.D targets) (chk : Nat → St → List Gb → Bool) :
    Sim c W Bp.empty nextB (Gb.init targets) (nextAB c targets) (fun a b => a == b) chk (RelB W targets) where
  rel0 := by
    refine ⟨?_, ?_⟩
    · exact map_init_kn targets
    · intro b hb
      obtain ⟨p, _, rfl⟩ := List.mem_map.mp hb
      exact ⟨fun _ _ _ _ => rfl, fun _ _ _ hin => by cases hin⟩
  le a b g h1 h2 := by rw [← beq_iff_eq.mp h1]; exact h2
  step := by
    intro t u i A l p a g hg hp hA hn hpl _ hm hB hc hr
    have hgo := ghost_goes hg
    have hl := next_len hn
    have hs := List.getElem?_eq_getElem hl
    have him := goes_img h hgo
    have hsat := h.placed _ _ hs
    have hR := h.ok
    unfold nextAB
    rw [hs]
    simp only []
    refine ⟨?_, ?_⟩
    · rw [fold_map_kn]; exact hr.1
    · intro b' hb'
      cases hacc : accs c.al A (c.code[i]'hl) with
      | nil =>
        rw [hacc, List.foldl_nil] at hb'
        have hno : ∀ y, y ∈ accs c.al A (c.code[i]'hl) → y.st = false := by
          rw [hacc]; intro y hy; cases hy
        refine ⟨fun hm' j hj hj64 => ?_, fun j hj hj64 hin => nextB_mono t u g _ ((hr.2 b' hb').2 j hj hj64 hin)⟩
        rw [nextB_unchanged h hA hp hsat him hno g]
        exact (hr.2 b' hb').1 hm' j hj hj64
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
        have hbt : (b.k, b.n) ∈ targets := by
          rw [← hr.1]
          exact List.mem_map.mpr ⟨b, hb, rfl⟩
        unfold stepGb1
        cases hst : y.st with
        | false =>
          simp only [Bool.not_false, ite_true]
          have hno : ∀ z, z ∈ accs c.al A (c.code[i]'hl) → z.st = false := by
            rw [hacc]; intro z hz; cases List.mem_singleton.mp hz; exact hst
          refine ⟨fun hm' j hj hj64 => ?_, fun j hj hj64 hin => nextB_mono t u g _ ((hr.2 b hb).2 j hj hj64 hin)⟩
          rw [nextB_unchanged h hA hp hsat him hno g]
          exact (hr.2 b hb).1 hm' j hj hj64
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          refine ⟨fun hm' j hj hj64 => ?_, fun j hj hj64 hin => ?_⟩
          · rw [Bool.or_eq_false_iff] at hm'
            have hm2 : disjAcc c.D targets b y = true := by
              cases hdq : disjAcc c.D targets b y with
              | false => rw [hdq] at hm'; cases hm'.2
              | true => rfl
            unfold nextB
            rw [Bool.or_eq_false_iff]
            refine ⟨(hr.2 b hb).1 hm'.1 j hj hj64, ?_⟩
            apply List.any_eq_false.mpr
            intro x hx
            obtain ⟨z, hz1, hz2⟩ := accs_ok hR hA hp hsat him hx
            rw [hacc] at hz1
            cases List.mem_singleton.mp hz1
            have hne := disjAcc_ne hD hbt hz2 hm2 hj hj64
            intro h
            rw [Bool.and_eq_true] at h
            exact hne (of_decide_eq_true h.2)
          · split at hin
            · next hcond =>
              obtain ⟨hrt, heq, hlo, hhi⟩ := hcond
              rcases addL_in hin with hold | ⟨h1, h2⟩
              · exact nextB_mono t u g _ ((hr.2 b hb).2 j hj hj64 hold)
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
                obtain ⟨x, hx1, hx2⟩ := acc_touch hR hA h.align hp hsat him hnx (by rw [hacc]; exact List.mem_singleton.mpr rfl) hst
                have hstx : x.st = true := by rw [← hx2.2.2.2]; exact hst
                have hlenx : y.len = x.len := hx2.2.2.1
                obtain ⟨o, ho1, ho2, _, ho4⟩ := hx2.1
                have ho : o = y.a.lo := by omega
                subst ho
                rw [hrt] at ho4
                have hr0 : W.R (symR b.k) = (W.data b.k).toNat := root_sym _ _ _
                rw [hr0] at ho4
                unfold nextB
                rw [Bool.or_eq_true]
                refine Or.inr (List.any_eq_true.mpr ⟨x, hx1, ?_⟩)
                rw [Bool.and_eq_true]
                refine ⟨hstx, decide_eq_true ?_⟩
                have := x.a.isLt
                have := (W.data b.k).isLt
                rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
                omega
            · exact nextB_mono t u g _ ((hr.2 b hb).2 j hj hj64 hin)

def BailAtomic (W : World) (targets : List (Nat × Nat)) (bails : List Nat) (t : State) (g : Bp) : Prop :=
  ∀ i, i ∈ bails → t.pc = pcOf W.base i →
    ∀ q, q ∈ targets →
      (∀ j, j < q.2 → j < 18446744073709551616 → g (W.data q.1 + BitVec.ofNat 64 j) = false) ∨
      (∀ j, j < q.2 → j < 18446744073709551616 → g (W.data q.1 + BitVec.ofNat 64 j) = true)

theorem bail_atomic {c : Cfg} {W : World} (h : Starts c W) (targets : List (Nat × Nat)) (hD : Disj W c.D targets)
    {bails : List Nat} (hbails : ∀ j, j ∈ bails → j < c.code.length)
    {inv : List (Nat × St × List Gb)} {chk : Nat → St → List Gb → Bool} {fuel : Nat}
    (hc : checkG c (Gb.init targets) inv chk (nextAB c targets) (fun a b => a == b) fuel = true)
    (hk : ∀ i A a, chk i A a = true → bailChk bails i A a = true)
    {t : State} {g : Bp} (hg : GoesG c W Bp.empty nextB t g) :
    BailAtomic W targets bails t g := by
  have hlen : c.code.length < 4294967296 := by
    unfold checkG at hc
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    exact (of_decide_eq_true hc.1.1).1
  obtain ⟨i, A, a, f, l, hpc, _, hrel, hchk, hn, _⟩ := track (bail_sim h hlen targets hD chk) hc h hg
  intro j hj hpc' q hq
  have hij := pcOf_inj (hbails j hj) (next_len hn) hlen (hpc'.symm.trans hpc)
  subst hij
  have kb := hk j A a hchk
  unfold bailChk at kb
  rw [List.contains_iff_mem.mpr hj] at kb
  simp only [Bool.not_true, Bool.false_or] at kb
  rw [← hrel.1] at hq
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
  have hat := List.all_eq_true.mp kb b hb
  unfold Gb.atomic at hat
  rw [Bool.or_eq_true] at hat
  rcases hat with hmay | hcov
  · cases hbm : b.may with
    | false => exact Or.inl ((hrel.2 b hb).1 hbm)
    | true => rw [hbm] at hmay; cases hmay
  · exact Or.inr fun k hk1 hk2 => (hrel.2 b hb).2 k hk1 hk2 (coverL_ok hcov k (Nat.zero_le _) hk1)

end A64Safe.Ub

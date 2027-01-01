import A64Safe.UbEscape
import A64Safe.UbGhost
import A64Safe.UbBail

set_option autoImplicit false

namespace A64Safe.Ub

open A64 A64Run

abbrev Ep := BitVec 64 → Bool

def Ep.empty : Ep := fun _ => false

abbrev SlotSpec := Nat × Nat

private def SafeStore (W : World) (banned : List Root) (os : List (Root × Int × Int)) (t : State) (x : Touch) : Prop :=
  x.len = 8 ∧ (keeps t).isEmpty = false ∧ ∀ r, r ∈ keeps t → NotBanned W banned os (gpr t r.toNat)

noncomputable def nextE (W : World) (banned : List Root) (os : List (Root × Int × Int)) (t _ : State) (e : Ep) : Ep :=
  fun a =>
    match (touches t).find? fun x => x.st && decide ((a - x.a).toNat < x.len) with
    | some x => @ite Bool (SafeStore W banned os t x) (Classical.propDecidable _) false true
    | none => e a

structure Eb where
  k : Nat
  off : Nat
  dirty : Bool
  deriving DecidableEq, Repr, Inhabited

def Eb.init (slots : List SlotSpec) : List Eb :=
  slots.map fun s => ⟨s.1, s.2, false⟩

structure DisjSlot (W : World) (D : Nat) (slots : List SlotSpec) : Prop where
  fit : ∀ q, q ∈ slots → q.2 + 8 ≤ 18446744073709551616
  frame : ∀ q, q ∈ slots → ∀ j, j < 8 → ∀ d : Int, -(D : Int) ≤ d → d < 0 →
    W.data q.1 + BitVec.ofNat 64 (q.2 + j) ≠ spAt W.R d
  apart : ∀ q1, q1 ∈ slots → ∀ q2, q2 ∈ slots → q1.1 ≠ q2.1 →
    ∀ j1, j1 < 8 → ∀ j2, j2 < 8 →
      W.data q1.1 + BitVec.ofNat 64 (q1.2 + j1) ≠ W.data q2.1 + BitVec.ofNat 64 (q2.2 + j2)

def strXReg : Slot → Option Reg
  | .word w => match decode w with
    | some (.str .x rt _) => some rt
    | _ => none
  | .memLo (.str .x _) rt _ _ => some rt
  | _ => none

def safeStoreA (banned : List Root) (os : List (Root × Int × Int)) (A : St) (sl : Slot) : Bool :=
  match strXReg sl with
  | some rt => safeA banned os (valA A rt.toNat)
  | none => false

def disjSlotAcc (D : Nat) (slots : List SlotSpec) (b : Eb) (y : Acc) : Bool :=
  inA D y ||
    slots.any (fun s =>
      decide (s.1 ≠ b.k ∧ y.a.root = symR s.1 ∧ (s.2 : Int) ≤ y.a.lo ∧
        y.a.hi + (y.len : Int) ≤ (s.2 : Int) + 8 ∧ s.2 + 8 ≤ 18446744073709551616)) ||
    decide (y.a.root = symR b.k ∧ 0 ≤ y.a.lo ∧
      y.a.hi + (y.len : Int) ≤ 18446744073709551616 ∧
      (y.a.hi + (y.len : Int) ≤ (b.off : Int) ∨ (b.off : Int) + 8 ≤ y.a.lo))

def stepEb1 (D : Nat) (banned : List Root) (os : List (Root × Int × Int)) (slots : List SlotSpec)
    (A : St) (sl : Slot) (y : Acc) (b : Eb) : Eb :=
  if !y.st then b
  else if y.len == 8 && safeStoreA banned os A sl then
    if y.a.root = symR b.k ∧ y.a.lo = (b.off : Int) ∧ y.a.hi = (b.off : Int) ∧
        0 ≤ y.a.lo ∧ y.a.lo + 8 ≤ 18446744073709551616
    then { b with dirty := false }
    else b
  else if disjSlotAcc D slots b y then b
  else { b with dirty := true }

def nextAE (c : Cfg) (banned : List Root) (os : List (Root × Int × Int)) (slots : List SlotSpec)
    (i : Nat) (A : St) (_ : Nat × St) (es : List Eb) : List Eb :=
  match c.code[i]? with
  | some sl => (accs c.al A sl).foldl (fun l y => l.map (stepEb1 c.D banned os slots A sl y)) es
  | none => es

def cleanChk (bails : List Nat) (c : Cfg) (i : Nat) (_ : St) (es : List Eb) : Bool :=
  !(bails.contains i || match c.code[i]? with | some sl => retS sl | none => false) ||
    es.all fun e => !e.dirty

def RelE (W : World) (slots : List SlotSpec) (es : List Eb) (e : Ep) : Prop :=
  es.map (fun b => (b.k, b.off)) = slots ∧
    ∀ b, b ∈ es → b.dirty = false →
      ∀ j, j < 8 → e (W.data b.k + BitVec.ofNat 64 (b.off + j)) = false

private theorem touches_eq_singleton {t : State} {x : Touch} (hx : x ∈ touches t) : touches t = [x] := by
  unfold touches at hx ⊢
  cases hr : t.readU32 t.pc with
  | none => rw [hr] at hx; cases hx
  | some w =>
    rw [hr] at hx
    simp only [] at hx ⊢
    cases hs : sizeW w with
    | none => rw [hs] at hx; cases hx
    | some q =>
      obtain ⟨n, len, st⟩ := q
      rw [hs] at hx
      cases ha : addrW t w with
      | none => rw [ha] at hx; cases hx
      | some a =>
        rw [ha] at hx
        simp only [List.mem_singleton] at hx
        rw [hx]

private theorem nextE_no_hit {W : World} {banned : List Root} {os : List (Root × Int × Int)}
    {t u : State} {e : Ep} {a : BitVec 64}
    (hno : ∀ x, x ∈ touches t → x.st = false ∨ ¬ (a - x.a).toNat < x.len) :
    nextE W banned os t u e a = e a := by
  unfold nextE
  have hf : ((touches t).find? fun x => x.st && decide ((a - x.a).toNat < x.len)) = none := by
    apply List.find?_eq_none.mpr
    intro x hx h
    rw [Bool.and_eq_true] at h
    rcases hno x hx with hst | hlt
    · rw [hst] at h; cases h.1
    · exact hlt (of_decide_eq_true h.2)
  rw [hf]

private theorem nextE_safe_hit {W : World} {banned : List Root} {os : List (Root × Int × Int)}
    {t u : State} {e : Ep} {a : BitVec 64} {x : Touch}
    (hx : x ∈ touches t) (hst : x.st = true) (hlt : (a - x.a).toNat < x.len)
    (hs : SafeStore W banned os t x) :
    nextE W banned os t u e a = false := by
  unfold nextE
  rw [touches_eq_singleton hx]
  have hpos : (x.st && decide ((a - x.a).toNat < x.len)) = true := by
    rw [Bool.and_eq_true]; exact ⟨hst, decide_eq_true hlt⟩
  simp only [List.find?_cons, hpos]
  exact if_pos hs

private theorem nextE_clean_preserve {W : World} {banned : List Root} {os : List (Root × Int × Int)}
    {t u : State} {e : Ep} {a : BitVec 64}
    (he : e a = false)
    (hs : ∀ x, x ∈ touches t → x.st = true → (a - x.a).toNat < x.len → SafeStore W banned os t x) :
    nextE W banned os t u e a = false := by
  unfold nextE
  cases hf : (touches t).find? fun x => x.st && decide ((a - x.a).toNat < x.len) with
  | none => exact he
  | some x =>
    have hmem := List.mem_of_find?_eq_some hf
    have hpred : (x.st && decide ((a - x.a).toNat < x.len)) = true :=
      List.find?_some (p := fun (x : Touch) => x.st && decide ((a - x.a).toNat < x.len)) hf
    rw [Bool.and_eq_true] at hpred
    exact if_pos (hs x hmem hpred.1 (of_decide_eq_true hpred.2))

private theorem strXReg_keeps {W : World} {i : Nat} {sl : Slot} {t : State} {rt : Reg}
    (hat : SlotAt W.img W.callee W.data (pcOf W.base i) sl)
    (hp : t.pc = pcOf W.base i)
    (him : ∀ a b, W.img a = some b → t.mem a = some b)
    (hr : strXReg sl = some rt) : keeps t = [rt] := by
  have rd {w : BitVec 32} (h : wordAt W.img (pcOf W.base i) = some w) : t.readU32 t.pc = some w := by
    rw [hp]; exact word_loaded h him
  cases sl with
  | word w =>
    unfold strXReg at hr
    simp only [] at hr
    cases hd : decode w with
    | none => rw [hd] at hr; cases hr
    | some j =>
      rw [hd] at hr
      cases j with
      | str mw r addr =>
        cases mw with
        | x =>
          simp only [Option.some.injEq] at hr
          subst hr
          unfold keeps
          rw [rd hat]
          simp only []
          unfold keepsW
          rw [hd]
        | b | h | w => cases hr
      | _ => cases hr
  | memLo op r rn k =>
    cases op with
    | str mw wd =>
      cases mw with
      | x =>
        unfold strXReg at hr
        simp only [Option.some.injEq] at hr
        subst hr
        obtain ⟨_, w, imm, h1, h2, _⟩ := hat
        unfold keeps
        rw [rd h1]
        simp only []
        unfold keepsW
        rw [h2]
      | b | h | w => cases hr
    | _ => cases hr
  | _ => cases hr

private theorem valA_has {D : Nat} {R : Roots} (hR : R .num = 0) {A : St} {t : State}
    (hA : Good D R A t) (r : Reg) : (valA A r.toNat).Has R (gpr t r.toNat) := by
  unfold valA
  split
  · next hr => exact hA.x _ hr
  · next hr =>
    have hg0 : gpr t r.toNat = 0#64 := by unfold gpr; rw [dite_eq_right hr]
    rw [hg0]
    exact has_lit hR 0 _ ⟨0, by simp⟩

private theorem stepEb1_key (D : Nat) (banned : List Root) (os : List (Root × Int × Int))
    (slots : List SlotSpec) (A : St) (sl : Slot) (y : Acc) (b : Eb) :
    (stepEb1 D banned os slots A sl y b).k = b.k ∧
      (stepEb1 D banned os slots A sl y b).off = b.off := by
  unfold stepEb1
  split
  · exact ⟨rfl, rfl⟩
  · split
    · split <;> exact ⟨rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl⟩

private theorem fold_map_key (D : Nat) (banned : List Root) (os : List (Root × Int × Int))
    (slots : List SlotSpec) (A : St) (sl : Slot) (l : List Acc) :
    ∀ es : List Eb,
      (l.foldl (fun acc y => acc.map (stepEb1 D banned os slots A sl y)) es).map (fun b => (b.k, b.off)) =
        es.map (fun b => (b.k, b.off)) := by
  induction l with
  | nil => intro es; rfl
  | cons y l ih =>
    intro es
    rw [List.foldl_cons, ih, List.map_map]
    congr 1
    funext b
    have h := stepEb1_key D banned os slots A sl y b
    exact Prod.ext h.1 h.2

private theorem offset_hitE {a x : BitVec 64} {len : Nat} (hlt : (a - x).toNat < len) :
    ∃ r, r < len ∧ a = x + BitVec.ofNat 64 r := by
  refine ⟨(a - x).toNat, hlt, ?_⟩
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

private theorem disjSlotAcc_ne {W : World} {D : Nat} {slots : List SlotSpec}
    (hD : DisjSlot W D slots) {b : Eb} (hb : (b.k, b.off) ∈ slots) {y : Acc} {x : Touch}
    (hy : y.Of W.R x) (hd : disjSlotAcc D slots b y = true) {j : Nat} (hj : j < 8) :
    ¬ (W.data b.k + BitVec.ofNat 64 (b.off + j) - x.a).toNat < x.len := by
  intro hlt
  obtain ⟨r, hr, heq⟩ := offset_hitE hlt
  unfold disjSlotAcc at hd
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
    exact hD.frame (b.k, b.off) hb j hj (o + r) hd_lo hd_hi (heq.trans haddr)
  · obtain ⟨s, hs1, hs2⟩ := List.any_eq_true.mp hs
    obtain ⟨hne, hrt, hlo, hhi, h64⟩ := of_decide_eq_true hs2
    obtain ⟨o, ho1, ho2, _, ho4⟩ := hy.1
    rw [hrt] at ho4
    have hr0 : W.R (symR s.1) = (W.data s.1).toNat := root_sym _ _ _
    rw [hr0] at ho4
    have hlen : y.len = x.len := hy.2.2.1
    have hj2_lt : (o + (r : Int)).toNat - s.2 < 8 := by omega
    have hsum : s.2 + ((o + (r : Int)).toNat - s.2) = (o + (r : Int)).toNat := by omega
    have haddr : x.a + BitVec.ofNat 64 r = W.data s.1 + BitVec.ofNat 64 (s.2 + ((o + (r : Int)).toNat - s.2)) := by
      rw [hsum]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have := x.a.isLt
      have := (W.data s.1).isLt
      omega
    exact hD.apart (b.k, b.off) hb s hs1 (fun e => hne e.symm)
      j hj ((o + (r : Int)).toNat - s.2) hj2_lt (heq.trans haddr)
  · obtain ⟨hrt, hlo, h64, hsep⟩ := of_decide_eq_true hself
    obtain ⟨o, ho1, ho2, _, ho4⟩ := hy.1
    rw [hrt] at ho4
    have hr0 : W.R (symR b.k) = (W.data b.k).toNat := root_sym _ _ _
    rw [hr0] at ho4
    have hlen : y.len = x.len := hy.2.2.1
    have hfit := hD.fit (b.k, b.off) hb
    have hq_eq : x.a + BitVec.ofNat 64 r = W.data b.k + BitVec.ofNat 64 (o + r).toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      have := x.a.isLt
      have := (W.data b.k).isLt
      omega
    have heq2 : W.data b.k + BitVec.ofNat 64 (b.off + j) = W.data b.k + BitVec.ofNat 64 (o + r).toNat :=
      heq.trans hq_eq
    have heq3 := congrArg BitVec.toNat heq2
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at heq3
    have := (W.data b.k).isLt
    rcases hsep with hsep | hsep <;> omega

private theorem map_init_key : ∀ slots : List SlotSpec,
    (Eb.init slots).map (fun b => (b.k, b.off)) = slots
  | [] => rfl
  | (k, off) :: ss => congrArg (List.cons (k, off)) (map_init_key ss)

theorem escape_ghost_sim {c : Cfg} {W : World} (h : Starts c W) (hlen : c.code.length < 4294967296)
    (banned : List Root) (os : List (Root × Int × Int)) (slots : List SlotSpec)
    (hD : DisjSlot W c.D slots) (chk : Nat → St → List Eb → Bool) :
    Sim c W Ep.empty (nextE W banned os) (Eb.init slots) (nextAE c banned os slots)
      (fun a b => a == b) chk (RelE W slots) where
  rel0 := by
    refine ⟨?_, ?_⟩
    · exact map_init_key slots
    · intro b _ _ _ _; rfl
  le a b g h1 h2 := by rw [← beq_iff_eq.mp h1]; exact h2
  step := by
    intro t u i A l p a g hg hp hA hn hpl _ hm hB hc hr
    have hgo := ghost_goes hg
    have hl := next_len hn
    have hs := List.getElem?_eq_getElem hl
    have him := goes_img h hgo
    have hsat := h.placed _ _ hs
    have hR := h.ok
    unfold nextAE
    rw [hs]
    simp only []
    refine ⟨?_, ?_⟩
    · rw [fold_map_key]; exact hr.1
    · intro b' hb'
      cases hacc : accs c.al A (c.code[i]'hl) with
      | nil =>
        rw [hacc, List.foldl_nil] at hb'
        refine fun hd j hj => ?_
        rw [nextE_no_hit]
        · exact hr.2 b' hb' hd j hj
        · intro x hx
          obtain ⟨z, hz1, _⟩ := accs_ok hR hA hp hsat him hx
          rw [hacc] at hz1
          cases hz1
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
        have hbt : (b.k, b.off) ∈ slots := by
          rw [← hr.1]
          exact List.mem_map.mpr ⟨b, hb, rfl⟩
        unfold stepEb1
        cases hst : y.st with
        | false =>
          simp only [Bool.not_false, ite_true]
          refine fun hd j hj => ?_
          rw [nextE_no_hit]
          · exact hr.2 b hb hd j hj
          · intro x hx
            obtain ⟨z, hz1, hz2⟩ := accs_ok hR hA hp hsat him hx
            rw [hacc] at hz1
            cases List.mem_singleton.mp hz1
            exact Or.inl (by rw [← hz2.2.2.2, hst])
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ite_false]
          by_cases hsaf : (y.len == 8 && safeStoreA banned os A (c.code[i]'hl)) = true
          · rw [if_pos hsaf]
            have hsf := hsaf
            rw [Bool.and_eq_true, beq_iff_eq] at hsf
            obtain ⟨hylen, hsafe⟩ := hsf
            unfold safeStoreA at hsafe
            cases hreg : strXReg (c.code[i]'hl) with
            | none => rw [hreg] at hsafe; cases hsafe
            | some rt =>
              rw [hreg] at hsafe
              have hkeeps : keeps t = [rt] := strXReg_keeps hsat hp him hreg
              have hnb : NotBanned W banned os (gpr t rt.toNat) :=
                safeA_ok hsafe (valA_has hR.num hA rt)
              have hs_all : ∀ x, x ∈ touches t → SafeStore W banned os t x := by
                intro x hx
                obtain ⟨z, hz1, hz2⟩ := accs_ok hR hA hp hsat him hx
                rw [hacc] at hz1
                cases List.mem_singleton.mp hz1
                refine ⟨by rw [← hz2.2.2.1]; exact hylen, by rw [hkeeps]; rfl, ?_⟩
                intro r hrk
                rw [hkeeps, List.mem_singleton] at hrk
                subst hrk
                exact hnb
              by_cases hexact : y.a.root = symR b.k ∧ y.a.lo = (b.off : Int) ∧ y.a.hi = (b.off : Int) ∧
                  0 ≤ y.a.lo ∧ y.a.lo + 8 ≤ 18446744073709551616
              · rw [if_pos hexact]
                simp only []
                obtain ⟨hrt, hlo, hhi, hlo0, h64⟩ := hexact
                have hnx : next1 t = some u := by
                  obtain ⟨i', sl', e1, e2, _, e3⟩ := hm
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
                have hlenx : x.len = 8 := by rw [← hx2.2.2.1]; exact hylen
                obtain ⟨o, ho1, ho2, _, ho4⟩ := hx2.1
                have ho : o = (b.off : Int) := by omega
                subst ho
                rw [hrt] at ho4
                have hr0 : W.R (symR b.k) = (W.data b.k).toNat := root_sym _ _ _
                rw [hr0] at ho4
                refine fun _ j hj => nextE_safe_hit hx1 hstx ?_ (hs_all x hx1)
                have := x.a.isLt
                have := (W.data b.k).isLt
                rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
                omega
              · rw [if_neg hexact]
                exact fun hd j hj =>
                  nextE_clean_preserve (hr.2 b hb hd j hj) (fun x hx _ _ => hs_all x hx)
          · rw [if_neg hsaf]
            by_cases hdj : disjSlotAcc c.D slots b y = true
            · rw [if_pos hdj]
              refine fun hd j hj => ?_
              rw [nextE_no_hit]
              · exact hr.2 b hb hd j hj
              · intro x hx
                obtain ⟨z, hz1, hz2⟩ := accs_ok hR hA hp hsat him hx
                rw [hacc] at hz1
                cases List.mem_singleton.mp hz1
                exact Or.inr (disjSlotAcc_ne hD hbt hz2 hdj hj)
            · rw [if_neg hdj]
              intro hd
              cases hd

def CleanAtExitOrBail (W : World) (slots : List SlotSpec) (bails : List Nat) (c : Cfg) (t : State) (e : Ep) : Prop :=
  ∀ i, (i ∈ bails ∨ ∃ sl, c.code[i]? = some sl ∧ retS sl = true) → t.pc = pcOf W.base i →
    ∀ q, q ∈ slots → ∀ j, j < 8 → e (W.data q.1 + BitVec.ofNat 64 (q.2 + j)) = false

theorem clean_at_exit_or_bail {c : Cfg} {W : World} (h : Starts c W)
    (banned : List Root) (os : List (Root × Int × Int)) (slots : List SlotSpec)
    (hD : DisjSlot W c.D slots)
    {bails : List Nat} (hbails : ∀ j, j ∈ bails → j < c.code.length)
    {inv : List (Nat × St × List Eb)} {chk : Nat → St → List Eb → Bool} {fuel : Nat}
    (hc : checkG c (Eb.init slots) inv chk (nextAE c banned os slots) (fun a b => a == b) fuel = true)
    (hk : ∀ i A a, chk i A a = true → cleanChk bails c i A a = true)
    {t : State} {e : Ep} (hg : GoesG c W Ep.empty (nextE W banned os) t e) :
    CleanAtExitOrBail W slots bails c t e := by
  have hlen : c.code.length < 4294967296 := by
    unfold checkG at hc
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    exact (of_decide_eq_true hc.1.1).1
  obtain ⟨i, A, a, f, l, hpc, _, hrel, hchk, hn, _⟩ :=
    track (escape_ghost_sim h hlen banned os slots hD chk) hc h hg
  intro j hj hpc' q hq k hklt
  have hjlt : j < c.code.length := by
    rcases hj with hjb | ⟨sl, hsl, _⟩
    · exact hbails j hjb
    · exact (List.getElem?_eq_some_iff.mp hsl).1
  have hij := pcOf_inj hjlt (next_len hn) hlen (hpc'.symm.trans hpc)
  subst hij
  have kb := hk j A a hchk
  unfold cleanChk at kb
  have htrig : (bails.contains j || match c.code[j]? with | some sl => retS sl | none => false) = true := by
    rw [Bool.or_eq_true]
    rcases hj with hjb | ⟨sl, hsl, hret⟩
    · exact Or.inl (List.contains_iff_mem.mpr hjb)
    · exact Or.inr (by rw [hsl]; exact hret)
  rw [htrig] at kb
  simp only [Bool.not_true, Bool.false_or] at kb
  rw [← hrel.1] at hq
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
  have hnd := List.all_eq_true.mp kb b hb
  cases hbd : b.dirty with
  | false => exact hrel.2 b hb hbd k hklt
  | true => rw [hbd] at hnd; cases hnd

end A64Safe.Ub

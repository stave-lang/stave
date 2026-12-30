import A64Safe.UbSets

set_option autoImplicit false

namespace A64Safe.Ub

open A64 A64Run

inductive Maker where
  | fresh | zero | grow | copy
  deriving DecidableEq, Repr, Inhabited

structure Hp where
  wr : BitVec 64 → Bool
  size : BitVec 64 → Nat

def Hp.all : Hp := ⟨fun _ => true, fun _ => 0⟩

def markW (g : Hp) (l : List Touch) : Hp :=
  { g with wr := fun a => g.wr a || l.any fun x => x.st && decide ((a - x.a).toNat < x.len) }

def makeW (m : Maker) (x0 x1 p : BitVec 64) (g : Hp) : Hp :=
  if p = 0#64 then g
  else match m with
    | .fresh => ⟨fun a => if (a - p).toNat < x0.toNat then false else g.wr a, fun q => if q = p then x0.toNat else g.size q⟩
    | .zero => ⟨fun a => if (a - p).toNat < (x0 * x1).toNat then true else g.wr a, fun q => if q = p then (x0 * x1).toNat else g.size q⟩
    | .grow => ⟨fun a => if (a - p).toNat < x1.toNat then decide ((a - p).toNat < g.size x0) && g.wr (x0 + (a - p)) else g.wr a, fun q => if q = p then x1.toNat else g.size q⟩
    | .copy => g

def copyW (x0 x2 : BitVec 64) (g : Hp) : Hp := { g with wr := fun a => g.wr a || decide ((a - x0).toNat < x2.toNat) }

def makerAt (base : BitVec 64) (l : List (Nat × Maker)) (pc : BitVec 64) : Option Maker := (l.find? fun q => pcOf base q.1 == pc).map (·.2)

def nextH (base : BitVec 64) (ms : List (Nat × Maker)) (t u : State) (g : Hp) : Hp :=
  match makerAt base ms t.pc with
  | some m => if m = .copy then copyW (gpr t 0) (gpr t 2) g else makeW m (gpr t 0) (gpr t 1) (gpr u 0) g
  | none => markW g (touches t)

structure Blk where
  k : Nat
  n : Nat
  l : List (Nat × Nat)
  deriving DecidableEq, Repr, Inhabited

def inL (l : List (Nat × Nat)) (j : Nat) : Bool := l.any fun p => decide (p.1 ≤ j ∧ j < p.2)

def coverL : Nat → List (Nat × Nat) → Nat → Nat → Bool
  | 0, _, lo, hi => decide (hi ≤ lo)
  | f + 1, l, lo, hi => decide (hi ≤ lo) || match l.find? fun p => decide (p.1 ≤ lo ∧ lo < p.2) with
    | some p => coverL f l p.2 hi
    | none => false

theorem coverL_ok {l : List (Nat × Nat)} : ∀ {f lo hi : Nat}, coverL f l lo hi = true → ∀ j, lo ≤ j → j < hi → inL l j = true := by
  intro f
  induction f with
  | zero => intro lo hi h j h1 h2; have := of_decide_eq_true h; omega
  | succ f ih =>
    intro lo hi h j h1 h2
    unfold coverL at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · have := of_decide_eq_true h; omega
    · split at h
      · next p hp =>
        have a1 := List.mem_of_find?_eq_some hp
        have a2 := of_decide_eq_true (p := _ ∧ _) (List.find?_some (p := fun p => decide (_ ∧ _)) hp)
        by_cases hj : j < p.2
        · exact List.any_eq_true.mpr ⟨p, a1, decide_eq_true ⟨by omega, hj⟩⟩
        · exact ih h j (by omega) h2
      · cases h

def Blk.full (b : Blk) : Bool := coverL (b.l.length + 1) b.l 0 b.n

def addL (l : List (Nat × Nat)) (lo hi : Nat) : List (Nat × Nat) :=
  match l.find? fun p => decide (p.1 ≤ lo ∧ lo ≤ p.2) with
  | some p => (p.1, max p.2 hi) :: l.filter (· != p)
  | none => (lo, hi) :: l

theorem addL_in {l : List (Nat × Nat)} {lo hi j : Nat} (h : inL (addL l lo hi) j = true) : inL l j = true ∨ (lo ≤ j ∧ j < hi) := by
  unfold addL at h
  split at h
  · next p hp =>
    have a1 := List.mem_of_find?_eq_some hp
    have a2 := of_decide_eq_true (p := _ ∧ _) (List.find?_some (p := fun p => decide (_ ∧ _)) hp)
    obtain ⟨q, h1, h2⟩ := List.any_eq_true.mp h
    have h2 := of_decide_eq_true h2
    rcases List.mem_cons.mp h1 with rfl | h1
    · simp only [] at h2
      by_cases hj : j < p.2
      · exact Or.inl (List.any_eq_true.mpr ⟨p, a1, decide_eq_true ⟨h2.1, hj⟩⟩)
      · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl (List.any_eq_true.mpr ⟨q, (List.mem_filter.mp h1).1, decide_eq_true h2⟩)
  · obtain ⟨q, h1, h2⟩ := List.any_eq_true.mp h
    have h2 := of_decide_eq_true h2
    rcases List.mem_cons.mp h1 with rfl | h1
    · exact Or.inr h2
    · exact Or.inl (List.any_eq_true.mpr ⟨q, h1, decide_eq_true h2⟩)

abbrev HA := List Blk × Option (Nat × Nat)

def RelH (W : World) (a : HA) (g : Hp) : Prop :=
  (∀ x, g.wr x = false → ∃ b, b ∈ a.1 ∧ ∃ j, j < b.n ∧ j < 18446744073709551616 ∧ x = W.data b.k + BitVec.ofNat 64 j ∧ inL b.l j = false) ∧
    ∀ k n, a.2 = some (k, n) → W.data k ≠ 0#64 ∧ g.size (W.data k) = n ∧ n < 18446744073709551616

def writeA (y : Acc) (b : Blk) : Blk :=
  if y.st ∧ y.a.root = symR b.k ∧ y.a.lo = y.a.hi ∧ 0 ≤ y.a.lo ∧ y.a.lo + y.len ≤ 18446744073709551616 then { b with l := addL b.l y.a.lo.toNat (y.a.lo.toNat + y.len) } else b

def litOf (a : AV) : Option Nat := if a.root = .num ∧ a.lo = a.hi ∧ 0 ≤ a.lo ∧ a.lo < 18446744073709551616 then some a.lo.toNat else none

def cutL (l : List (Nat × Nat)) (m : Nat) : List (Nat × Nat) := (l.map fun p => (p.1, min p.2 m)).filter fun p => decide (p.1 < p.2)

def copyA (A : St) (l : List Blk) : List Blk :=
  match litOf (at_ A.x 2) with
  | some n => [(⟨at_ A.x 0, 1, n, true⟩ : Acc)].foldl (fun l y => l.map (writeA y)) l
  | none => l

def nextAH (c : Cfg) (ms : List (Nat × Maker)) (i : Nat) (A : St) (p : Nat × St) (a : HA) : HA :=
  match (ms.find? (·.1 == i)).map (·.2) with
  | some m => if m = .copy then (copyA A a.1, a.2) else match madeOf c i with
    | some k =>
      if at_ p.2.x 0 = atR (symR k) then
        match m, litOf (at_ A.x 0), litOf (at_ A.x 1) with
        | .fresh, some n, _ => (⟨k, n, []⟩ :: a.1, some (k, n))
        | .grow, _, some n => match a.2 with
          | some (q, m') => match a.1.find? (·.k == q) with
            | some b => (⟨k, n, cutL b.l (min m' n)⟩ :: a.1, some (k, n))
            | none => a
          | none => a
        | _, _, _ => (a.1, none)
      else a
    | none => a
  | none => match c.code[i]? with
    | some sl => ((accs c.al A sl).foldl (fun l y => l.map (writeA y)) a.1, a.2)
    | none => a

def heapOk (c : Cfg) (ms : List (Nat × Maker)) (i : Nat) (A : St) (a : HA) : Bool :=
  match (ms.find? (·.1 == i)).map (·.2) with
  | some m => if m = .copy then true else match madeOf c i with
    | none => false
    | some k => ((c.next i A).getD []).all (fun p => at_ p.2.x 0 == lit 0 || at_ p.2.x 0 == atR (symR k)) && match m with
      | .fresh => (litOf (at_ A.x 0)).isSome
      | .zero => true
      | .copy => false
      | .grow => (litOf (at_ A.x 1)).isSome && match a.2 with
        | some (q, _) => at_ A.x 0 == atR (symR q) && a.1.any (·.k == q) && a.1.all fun b => b.full || a.1.find? (·.k == q) == some b
        | none => false
  | none => true

theorem store_seen {s u : State} {w : BitVec 32} {n len : Nat} (ha : s.pc.toNat % 4 = 0) (hw : s.readU32 s.pc = some w) (hn : next1 s = some u) (hz : sizeW w = some (n, len, true)) :
    ∃ a, addrW s w = some a := by
  unfold sizeW at hz
  unfold addrW
  cases hd : decode w with
  | some j =>
    rw [hd] at hz
    simp only [] at hz ⊢
    unfold addrSay
    cases j <;> first | (cases hz; done) | skip
    all_goals
      have ht := word_took ha hw hd hn (fun _ _ h => mem_unmod h) rfl
      unfold execInstr at ht
      simp only [] at ht ⊢
      split at ht
      · exact ht.elim
      · next e he => simp only [he]; exact ⟨_, rfl⟩
  | none =>
    rw [hd] at hz
    simp only [] at hz ⊢
    cases hm : decodeDM w with
    | some d =>
      rw [next1_none ha hw hd (by simp [hm])] at hn
      unfold execX at hn
      rw [hm] at hz hn
      simp only [] at hz hn ⊢
      unfold addrDM
      unfold execDM at hn
      cases d <;> first | (cases hz; done) | skip
      all_goals
        simp only [] at hn ⊢
        split at hn
        · next e he => simp only [he]; exact ⟨_, rfl⟩
        · cases hn
    | none =>
      rw [hm] at hz
      simp only [] at hz ⊢
      cases hv : decodeV w with
      | none => rw [hv] at hz; cases hz
      | some v =>
        rw [hv] at hz
        simp only [Option.bind_some] at hz ⊢
        cases v <;> first | (cases hz; done) | exact ⟨_, rfl⟩

theorem acc_touch {al : Als} {D : Nat} {W : World} (hR : ROk al W.R) {A : St} {s u : State} (h : Good D W.R A s) {i : Nat} {sl : Slot} (hb : W.base.toNat % 4 = 0) (hp : s.pc = pcOf W.base i)
    (hat : SlotAt W.img W.callee W.data (pcOf W.base i) sl) (him : ∀ a b, W.img a = some b → s.mem a = some b) (hn : next1 s = some u) {y : Acc} (hy : y ∈ accs al A sl) (hst : y.st = true) :
    ∃ x, x ∈ touches s ∧ y.Of W.R x := by
  have ha : s.pc.toNat % 4 = 0 := by rw [hp]; exact pc_aligned hb _
  have rd {w : BitVec 32} (h : wordAt W.img (pcOf W.base i) = some w) : s.readU32 s.pc = some w := by rw [hp]; exact word_loaded h him
  have fin {w : BitVec 32} {n len : Nat} (h1 : wordAt W.img (pcOf W.base i) = some w) (h2 : sizeW w = some (n, len, true)) (h3 : ∀ z, z ∈ accs al A sl → z = y) :
      ∃ x, x ∈ touches s ∧ y.Of W.R x := by
    obtain ⟨a, h4⟩ := store_seen ha (rd h1) hn h2
    have h5 : (⟨a, n, len, true⟩ : Touch) ∈ touches s := by
      unfold touches
      rw [rd h1]
      simp only [h2, h4]
      exact List.mem_singleton.mpr rfl
    obtain ⟨z, h6, h7⟩ := accs_ok hR h hp hat him h5
    rw [h3 z h6] at h7
    exact ⟨_, h5, h7⟩
  have sing {z : Acc} {l : List Acc} (h : l = [z]) (hy : y ∈ l) : ∀ q, q ∈ l → q = y := by
    subst h
    intro q hq
    rw [List.mem_singleton.mp hq, List.mem_singleton.mp hy]
  cases sl with
  | word w =>
    unfold accs at hy
    simp only [] at hy
    cases hz : sizeW w with
    | none => rw [hz] at hy; cases hy
    | some q =>
      obtain ⟨n, len, st⟩ := q
      have e : accs al A (.word w) = [⟨avW al A w, n, len, st⟩] := by unfold accs; simp only [hz]
      rw [hz] at hy
      have hy := List.mem_singleton.mp hy
      have hs : st = true := by rw [hy] at hst; exact hst
      subst hs
      exact fin hat hz (sing e (by rw [e, hy]; exact List.mem_singleton.mpr rfl))
  | gotLo rt rn g k => have := List.mem_singleton.mp hy; subst this; cases hst
  | loadD rt rn k => have := List.mem_singleton.mp hy; subst this; cases hst
  | loadQ rt rn k => have := List.mem_singleton.mp hy; subst this; cases hst
  | memLo op rt rn k =>
    have h0 := sing (l := accs al A (.memLo op rt rn k)) rfl hy
    have h1 := List.mem_singleton.mp hy
    cases op with
    | ldr mw sg wd => subst h1; cases hst
    | fldr => subst h1; cases hst
    | str mw wd =>
      obtain ⟨_, w, imm, k1, k2, _⟩ := hat
      exact fin k1 (by unfold sizeW; rw [k2]; rfl) h0
    | fstr =>
      obtain ⟨w, imm, k1, k2, k3, _⟩ := hat
      exact fin k1 (by unfold sizeW; simp only [k2, k3]; rfl) h0
  | _ => cases hy

theorem writeA_k (y : Acc) (b : Blk) : (writeA y b).k = b.k ∧ (writeA y b).n = b.n := by
  unfold writeA
  split <;> exact ⟨rfl, rfl⟩

theorem fold_writes {W : World} {x : BitVec 64} {j : Nat} (hj : j < 18446744073709551616) (l : List Acc) :
    ∀ {bs : List Blk} {b : Blk}, b ∈ bs → x = W.data b.k + BitVec.ofNat 64 j → inL b.l j = false →
      (∀ y, y ∈ l → y.st = true → ∃ t : Touch, y.Of W.R t ∧ ¬ (x - t.a).toNat < t.len) →
      ∃ b', b' ∈ l.foldl (fun l y => l.map (writeA y)) bs ∧ b'.k = b.k ∧ b'.n = b.n ∧ inL b'.l j = false := by
  induction l with
  | nil => intro bs b h1 _ h3 _; exact ⟨b, h1, rfl, rfl, h3⟩
  | cons y l ih =>
    intro bs b h1 h2 h3 h4
    have q := writeA_k y b
    have h5 : inL (writeA y b).l j = false := by
      unfold writeA
      split
      · next hc =>
        obtain ⟨c1, c2, c3, c4, c5⟩ := hc
        cases hq : inL (addL b.l y.a.lo.toNat (y.a.lo.toNat + y.len)) j with
        | false => rfl
        | true =>
          rcases addL_in hq with h | ⟨h6, h7⟩
          · rw [h3] at h; cases h
          · obtain ⟨t, ⟨⟨o, a1, a2, _, a4⟩, _, a5, _⟩, h8⟩ := h4 y (List.mem_cons_self ..) c1
            exfalso
            apply h8
            have e : o = y.a.lo := by omega
            subst e
            rw [c2] at a4
            have r0 : W.R (symR b.k) = (W.data b.k).toNat := root_sym _ _ _
            rw [r0] at a4
            rw [h2, ← a5, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
            have := t.a.isLt
            have := (W.data b.k).isLt
            omega
      · exact h3
    obtain ⟨b', k1, k2, k3, k4⟩ := ih (bs := bs.map (writeA y)) (b := writeA y b) (List.mem_map.mpr ⟨b, h1, rfl⟩) (by rw [q.1]; exact h2) h5
      (fun z hz => h4 z (List.mem_cons_of_mem _ hz))
    exact ⟨b', k1, k2.trans q.1, k3.trans q.2, k4⟩

theorem litOf_ok {R : Roots} (hR : R .num = 0) {a : AV} {n : Nat} {v : BitVec 64} (h : litOf a = some n) (ha : a.Has R v) : v.toNat = n ∧ n < 18446744073709551616 := by
  unfold litOf at h
  split at h
  · next c =>
    cases h
    obtain ⟨o, a1, a2, _, a4⟩ := ha
    rw [c.1, hR] at a4
    have := v.isLt
    omega
  · cases h

theorem atR_eq {R : Roots} {r : Root} {v p : BitVec 64} (h : (atR r).Has R v) (hr : R r = p.toNat) : v = p := by
  obtain ⟨o, a1, a2, _, a4⟩ := h
  have e : o = 0 := by
    have a1 : (0 : Int) ≤ o := a1
    have a2 : o ≤ (0 : Int) := a2
    omega
  subst e
  have a4 : (2 ^ 64 : Int) ∣ R r + 0 - v.toNat := a4
  rw [hr] at a4
  apply BitVec.eq_of_toNat_eq
  have := v.isLt
  have := p.isLt
  omega

theorem lit_eq {R : Roots} (hR : R .num = 0) {v : BitVec 64} (h : (lit 0).Has R v) : v = 0#64 := by
  have := (litOf_ok hR (n := 0) (by decide) h).1
  exact BitVec.eq_of_toNat_eq (by simpa using this)

theorem cutL_in {l : List (Nat × Nat)} {m j : Nat} (h : inL (cutL l m) j = true) : j < m ∧ inL l j = true := by
  obtain ⟨p, h1, h2⟩ := List.any_eq_true.mp h
  have h2 := of_decide_eq_true h2
  obtain ⟨q, h3, rfl⟩ := List.mem_map.mp (List.mem_filter.mp h1).1
  simp only [] at h2
  exact ⟨by omega, List.any_eq_true.mpr ⟨q, h3, decide_eq_true ⟨h2.1, by omega⟩⟩⟩

theorem maker_at {W : World} {ms : List (Nat × Maker)} (hlen : ∀ q, q ∈ ms → q.1 < 4294967296) {i : Nat} (hi : i < 4294967296) :
    makerAt W.base ms (pcOf W.base i) = (ms.find? (·.1 == i)).map (·.2) := by
  unfold makerAt
  congr 1
  induction ms with
  | nil => rfl
  | cons q ms ih =>
    have h1 := hlen q (List.mem_cons_self ..)
    have ih := ih fun q hq => hlen q (List.mem_cons_of_mem _ hq)
    rw [List.find?_cons, List.find?_cons, ih]
    have : (pcOf W.base q.1 == pcOf W.base i) = (q.1 == i) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      constructor
      · intro e
        unfold pcOf at e
        have e1 := congrArg BitVec.toNat e
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e1
        have := W.base.isLt
        omega
      · intro e; rw [e]
    rw [this]

theorem heap_sim {c : Cfg} {W : World} (h : Starts c W) (hlen : c.code.length < 4294967296) (ms : List (Nat × Maker)) (hms : ∀ q, q ∈ ms → q.1 < 4294967296) (chk : Nat → St → HA → Bool)
    (hk : ∀ i A a, chk i A a = true → heapOk c ms i A a = true) (hcall : ∀ q, q ∈ ms → isCall (c.code[q.1]?.getD (.tail 0)) = true) :
    Sim c W Hp.all (nextH W.base ms) (([], none) : HA) (nextAH c ms) (fun a b => a == b) chk (RelH W) where
  rel0 := ⟨fun x hx => (by cases hx), fun k n h => (by cases h)⟩
  le a b g h1 h2 := by rw [← beq_iff_eq.mp h1]; exact h2
  step := by
    intro t u i A l p a g hg hp hA hn hpl _ hm hB hc hr
    have hg := ghost_goes hg
    have hl := next_len hn
    have hok := hk i A a hc
    have hR := h.ok
    unfold nextH nextAH
    rw [hp, maker_at hms (by omega)]
    unfold heapOk at hok
    cases hf : (ms.find? (·.1 == i)).map (·.2) with
    | none =>
      rw [hf] at hok
      simp only []
      have hs := List.getElem?_eq_getElem hl
      rw [hs]
      simp only []
      refine ⟨fun x hx => ?_, hr.2⟩
      unfold markW at hx
      simp only [Bool.or_eq_false_iff] at hx
      obtain ⟨b, h1, j, h2, h2', h3, h4⟩ := hr.1 x hx.1
      have hw : ∀ y, y ∈ accs c.al A (c.code[i]'hl) → y.st = true → ∃ t : Touch, y.Of W.R t ∧ ¬ (x - t.a).toNat < t.len := by
        intro y hy hst
        have hnx : next1 t = some u := by
          obtain ⟨i', sl, e1, e2, _, e3⟩ := hm
          have hij := pcOf_inj (List.getElem?_eq_some_iff.mp e2).1 hl hlen (e1.symm.trans hp)
          subst hij
          rw [hs] at e2
          cases e2
          rcases e3 with e3 | e3
          · exact e3.2.2
          · exfalso
            have : accs c.al A (c.code[i']'hl) = [] := by
              have hcl := e3.1
              cases hsl : c.code[i']'hl with
              | word w =>
                rw [hsl] at hcl
                unfold isCall at hcl
                unfold accs sizeW
                simp only [] at hcl ⊢
                cases hd : decode w with
                | none => rw [hd] at hcl; cases hcl
                | some j => rw [hd] at hcl; cases j <;> first | rfl | cases hcl
              | call k => rfl
              | _ => rw [hsl] at hcl; cases hcl
            rw [this] at hy
            cases hy
        obtain ⟨x', q1, q2⟩ := acc_touch hR hA h.align hp (h.placed _ _ hs) (goes_img h hg) hnx hy hst
        refine ⟨x', q2, fun hlt => ?_⟩
        have := List.any_eq_false.mp hx.2 x' q1
        apply this
        rw [Bool.and_eq_true]
        exact ⟨by rw [← q2.2.2.2]; exact hst, decide_eq_true hlt⟩
      obtain ⟨b', k1, k2, k3, k4⟩ := fold_writes h2' (accs c.al A (c.code[i]'hl)) h1 h3 h4 hw
      exact ⟨b', k1, j, by omega, h2', by rw [k2]; exact h3, k4⟩
    | some m =>
      rw [hf] at hok
      by_cases hcp : m = .copy
      · subst hcp
        simp only [ite_true]
        refine ⟨fun x hx => ?_, hr.2⟩
        unfold copyW at hx
        simp only [Bool.or_eq_false_iff] at hx
        obtain ⟨b, h1, j, h2, h2', h3, h4⟩ := hr.1 x hx.1
        have hlt := of_decide_eq_false hx.2
        unfold copyA
        cases hl2 : litOf (at_ A.x 2) with
        | none => exact ⟨b, h1, j, h2, h2', h3, h4⟩
        | some n =>
          have e2 := litOf_ok hR.num hl2 (hA.x 2 (by decide))
          obtain ⟨b', k1, k2, k3, k4⟩ := fold_writes h2' [(⟨at_ A.x 0, 1, n, true⟩ : Acc)] h1 h3 h4 (by
            intro y hy _
            cases List.mem_singleton.mp hy
            exact ⟨⟨gpr t 0, 1, n, true⟩, ⟨hA.x 0 (by decide), rfl, rfl, rfl⟩, by rw [← e2.1]; exact hlt⟩)
          exact ⟨b', k1, j, by omega, h2', by rw [k2]; exact h3, k4⟩
      simp only [ite_eq_right hcp] at hok ⊢
      cases hmk : madeOf c i with
      | none => rw [hmk] at hok; cases hok
      | some k =>
        rw [hmk] at hok
        simp only [Bool.and_eq_true, hn, Option.getD_some] at hok ⊢
        obtain ⟨hok1, hok2⟩ := hok
        have hx := List.all_eq_true.mp hok1 p hpl
        rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hx
        have hB0 := hB.x 0 (by decide)
        have hA0 := hA.x 0 (by decide)
        have hA1 := hA.x 1 (by decide)
        by_cases hz : at_ p.2.x 0 = atR (symR k)
        · rw [ite_eq_left hz]
          rw [hz] at hB0
          have e0 : gpr u 0 = W.data k := atR_eq hB0 (root_sym _ _ _)
          have hk0 : W.data k ≠ 0#64 := by
            unfold madeOf at hmk
            obtain ⟨q, a1, a2⟩ := Option.map_eq_some_iff.mp hmk
            have := List.mem_of_find?_eq_some a1
            subst a2
            exact h.made q.1 _ this
          unfold makeW
          rw [e0, ite_eq_right hk0]
          have fits (x p : BitVec 64) : x = p + BitVec.ofNat 64 (x - p).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
          cases m with
          | copy => exact absurd rfl hcp
          | fresh =>
            simp only [] at hok2 ⊢
            cases hl0 : litOf (at_ A.x 0) with
            | none => rw [hl0] at hok2; cases hok2
            | some n =>
              have e1 := litOf_ok hR.num hl0 hA0
              simp only []
              refine ⟨fun x hx => ?_, fun k' n' he => ?_⟩
              · simp only [] at hx
                split at hx
                · next hlt => exact ⟨_, List.mem_cons_self .., (x - W.data k).toNat, by simp only []; omega, (x - W.data k).isLt, fits _ _, rfl⟩
                · obtain ⟨b, h1, h2⟩ := hr.1 x hx
                  exact ⟨b, List.mem_cons_of_mem _ h1, h2⟩
              · cases he
                refine ⟨hk0, ?_, e1.2⟩
                simp only [ite_true]
                exact e1.1
          | zero =>
            simp only []
            refine ⟨fun x hx => ?_, fun k' n' he => by cases he⟩
            simp only [] at hx
            split at hx
            · cases hx
            · exact hr.1 x hx
          | grow =>
            simp only [] at hok2 ⊢
            cases ha2 : a.2 with
            | none => rw [ha2] at hok2; simp at hok2
            | some q =>
              obtain ⟨q, m'⟩ := q
              cases hl1 : litOf (at_ A.x 1) with
              | none => rw [hl1] at hok2; simp at hok2
              | some n =>
                rw [ha2] at hok2
                simp only [Bool.and_eq_true, beq_iff_eq] at hok2
                obtain ⟨_, ⟨g1, g2⟩, g3⟩ := hok2
                have e1 := litOf_ok hR.num hl1 hA1
                rw [g1] at hA0
                have e2 : gpr t 0 = W.data q := atR_eq hA0 (root_sym _ _ _)
                obtain ⟨_, s2, _⟩ := hr.2 q m' ha2
                cases hfb : a.1.find? (·.k == q) with
                | none =>
                  obtain ⟨b, b1, b2⟩ := List.any_eq_true.mp g2
                  exact absurd b2 (List.find?_eq_none.mp hfb b b1)
                | some b =>
                  have hbq : b.k = q := by simpa using List.find?_some hfb
                  simp only [hl1, ha2, hfb]
                  refine ⟨fun x hx => ?_, fun k' n' he => ?_⟩
                  · simp only [] at hx
                    split at hx
                    · next hlt =>
                      refine ⟨_, List.mem_cons_self .., (x - W.data k).toNat, by simp only []; omega, (x - W.data k).isLt, fits _ _, ?_⟩
                      simp only []
                      cases hin : inL (cutL b.l (min m' n)) (x - W.data k).toNat with
                      | false => rfl
                      | true =>
                        exfalso
                        obtain ⟨c1, c2⟩ := cutL_in hin
                        rw [Bool.and_eq_false_iff] at hx
                        rcases hx with hx | hx
                        · have := of_decide_eq_false hx
                          rw [e2, s2] at this
                          omega
                        · rw [e2] at hx
                          obtain ⟨b', h1, j, h2, h2', h3, h4⟩ := hr.1 _ hx
                          have g3 := List.all_eq_true.mp g3 b' h1
                          rw [Bool.or_eq_true] at g3
                          rcases g3 with g3 | g3
                          · have := coverL_ok g3 j (Nat.zero_le _) h2
                            rw [h4] at this
                            cases this
                          · rw [hfb, beq_iff_eq] at g3
                            cases g3
                            rw [hbq] at h3
                            have h3 := congrArg BitVec.toNat h3
                            rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat] at h3
                            have q1 := (W.data q).isLt
                            have q2 := (x - W.data k).isLt
                            have : j = (x - W.data k).toNat := by omega
                            subst this
                            rw [h4] at c2
                            cases c2
                    · obtain ⟨b, h1, h2⟩ := hr.1 x hx
                      exact ⟨b, List.mem_cons_of_mem _ h1, h2⟩
                  · cases he
                    refine ⟨hk0, ?_, e1.2⟩
                    simp only [ite_true]
                    exact e1.1
        · rw [ite_eq_right hz]
          rcases hx with hx | hx
          · rw [hx] at hB0
            rw [lit_eq hR.num hB0]
            unfold makeW
            rw [ite_eq_left rfl]
            exact hr
          · exact absurd hx hz

def Apart (W : World) (c : Cfg) (os : List (Root × Int × Int)) (x : Touch) : Prop :=
  ∃ o, o ∈ os ∧ o.1 ≠ .num ∧ (∀ i k, (i, k) ∈ c.news → o.1 ≠ symR k) ∧ Within W.R o x

def readChk (c : Cfg) (os : List (Root × Int × Int)) (i : Nat) (A : St) (a : HA) : Bool :=
  a.1.all Blk.full || match c.code[i]? with
    | none => false
    | some sl => (accs c.al A sl).all fun y => y.st ||
        (decide (y.a.root ≠ .num) && fromA os y && c.news.all fun q => y.a.root != symR q.2) ||
        a.1.any fun b => decide (y.a.root = symR b.k ∧ 0 ≤ y.a.lo ∧ y.a.hi + y.len ≤ 18446744073709551616) && coverL (b.l.length + 1) b.l y.a.lo.toNat (y.a.hi.toNat + y.len) &&
          a.1.all fun b' => b'.full || b' == b

def allOf (f : Nat × Nat → Bool) (l : List (Nat × Nat)) : Bool := l.all f

theorem all_two {f : Nat × Nat → Bool} {a b : List (Nat × Nat)} (h1 : allOf f a = true) (h2 : allOf f b = true) : allOf f (a ++ b) = true := by
  unfold allOf at *
  rw [List.all_append, h1, h2]
  rfl

theorem moves_with {c c' : Cfg} {W : World} {t u : State} (h : Moves c W t u) (h1 : c'.code = c.code) (h2 : c'.D = c.D) (h3 : c'.far = c.far) (h4 : c'.loads = c.loads) (h5 : c'.news = c.news) (h6 : c'.gone = c.gone) (h7 : c'.keep = c.keep) : Moves c' W t u := by
  obtain ⟨i, sl, a, b, f, k⟩ := h
  refine ⟨i, sl, a, by rw [h1]; exact b, ⟨f.img, ?_, ?_, ?_⟩, ?_⟩
  · rw [h3, h2]; exact f.far
  · rw [h4]; exact f.loads
  · rw [h1, h5]; exact f.news
  · rcases k with k | ⟨k1, k2, k3⟩
    · exact Or.inl k
    · refine Or.inr ⟨k1, by rw [h6]; exact k2, ⟨k3.pc, k3.sp, k3.regs, ?_⟩⟩
      rw [h7, h2]
      exact k3.keep

theorem heap_read {c : Cfg} {ms : List (Nat × Maker)} {inv : List (Nat × St × HA)} {fuel : Nat} {os : List (Root × Int × Int)} {chk : Nat → St → HA → Bool}
    (hc : checkG c (([], none) : HA) inv chk (nextAH c ms) (fun a b => a == b) fuel = true)
    (hk : ∀ i A a, chk i A a = true → heapOk c ms i A a = true ∧ readChk c os i A a = true) (hms : ms.all (fun q => decide (q.1 < 4294967296) && isCall (c.code[q.1]?.getD (.tail 0))) = true)
    {W : World} (h : Starts c W) {t : State} {g : Hp} (hg : GoesG c W Hp.all (nextH W.base ms) t g) :
    ∀ x, x ∈ touches t → x.st = false → Apart W c os x ∨ ∀ j, j < x.len → g.wr (x.a + BitVec.ofNat 64 j) = true := by
  have hlen : c.code.length < 4294967296 := by
    unfold checkG at hc
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    exact (of_decide_eq_true hc.1.1).1
  have hms' := fun q hq => (Bool.and_eq_true _ _ ▸ List.all_eq_true.mp hms q hq : _ ∧ _)
  obtain ⟨i, A, a, f, l, h1, h2, h3, h4, h5, _⟩ := track (heap_sim h hlen ms (fun q hq => of_decide_eq_true (hms' q hq).1) chk (fun i A a h => (hk i A a h).1) (fun q hq => (hms' q hq).2)) hc h hg
  have hs := List.getElem?_eq_getElem (next_len h5)
  have k := (hk i A a h4).2
  unfold readChk at k
  rw [Bool.or_eq_true, hs] at k
  intro x hx hst
  rcases k with k | k
  · refine Or.inr fun j _ => ?_
    cases hq : g.wr (x.a + BitVec.ofNat 64 j) with
    | true => rfl
    | false =>
      obtain ⟨b, b1, n, b2, _, _, b3⟩ := h3.1 _ hq
      have := coverL_ok (List.all_eq_true.mp k b b1) n (Nat.zero_le _) b2
      rw [b3] at this
      cases this
  · obtain ⟨y, y1, y2⟩ := accs_ok h.ok h2 h1 (h.placed _ _ hs) (goes_img h (ghost_goes hg)) hx
    have k := List.all_eq_true.mp k y y1
    rw [Bool.or_eq_true, Bool.or_eq_true, y2.2.2.2, hst] at k
    have y3 := y2
    obtain ⟨⟨o, a1, a2, _, a4⟩, _, a5, _⟩ := y2
    have hxl := x.a.isLt
    rcases k with (k | k) | k
    · cases k
    · rw [Bool.and_eq_true, Bool.and_eq_true] at k
      obtain ⟨o', c1, c2, c3⟩ := within_ok y3 k.1.2
      refine Or.inl ⟨o', c1, by rw [c2]; exact of_decide_eq_true k.1.1, fun i' k' hk' e => ?_, c3⟩
      have := List.all_eq_true.mp k.2 _ hk'
      rw [c2] at e
      simp [e] at this
    · obtain ⟨b, b1, k⟩ := List.any_eq_true.mp k
      rw [Bool.and_eq_true, Bool.and_eq_true] at k
      obtain ⟨⟨k1, k2⟩, k3⟩ := k
      obtain ⟨c1, c2, c3⟩ := of_decide_eq_true k1
      refine Or.inr fun j hj => ?_
      cases hq : g.wr (x.a + BitVec.ofNat 64 j) with
      | true => rfl
      | false =>
        exfalso
        obtain ⟨b', d1, n, d2, d2', d3, d4⟩ := h3.1 _ hq
        have k3 := List.all_eq_true.mp k3 b' d1
        rw [Bool.or_eq_true] at k3
        rcases k3 with k3 | k3
        · have := coverL_ok k3 n (Nat.zero_le _) d2
          rw [d4] at this
          cases this
        · rw [beq_iff_eq] at k3
          subst k3
          rw [c1] at a4
          have r0 : W.R (symR b'.k) = (W.data b'.k).toNat := root_sym _ _ _
          rw [r0] at a4
          have d3 := congrArg BitVec.toNat d3
          rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at d3
          have q1 := (W.data b'.k).isLt
          have e : (n : Int) = o + j := by omega
          have := coverL_ok k2 n (by omega) (by omega)
          rw [d4] at this
          cases this

end A64Safe.Ub

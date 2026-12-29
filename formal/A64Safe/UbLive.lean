import A64Safe.UbKinds

set_option autoImplicit false

namespace A64Safe.Ub

open A64 A64Run

def pushW (w : BitVec 32) : Bool :=
  match decode w with
  | some (.str _ _ (.preIdx rn _)) => rn == 31#5
  | some (.stp _ _ _ (.preIdx rn _)) => rn == 31#5
  | some _ => false
  | none => match decodeDM w with
    | some (.str _ (.preIdx rn _)) => rn == 31#5
    | some (.stp _ _ (.preIdx rn _)) => rn == 31#5
    | _ => false

def keepsW (w : BitVec 32) : List Reg :=
  match decode w with
  | some (.str .x rt _) => [rt]
  | some (.stp .x a b _) => [a, b]
  | _ => []

def retW (w : BitVec 32) : Bool :=
  match decode w with
  | some (.ret _) => true
  | _ => false

def pushes (s : State) : Bool := match s.readU32 s.pc with | some w => pushW w | none => false
def keeps (s : State) : List Reg := match s.readU32 s.pc with | some w => keepsW w | none => []
def returns (s : State) : Bool := match s.readU32 s.pc with | some w => retW w | none => false

def pushS : Slot → Bool
  | .word w => pushW w
  | _ => false

def keepS : Slot → List Reg
  | .word w => keepsW w
  | .memLo (.str .x _) rt _ _ => [rt]
  | _ => []

def retS : Slot → Bool
  | .word w => retW w
  | _ => false

theorem slot_decode {W : World} {i : Nat} {sl : Slot} {s : State} (hat : SlotAt W.img W.callee W.data (pcOf W.base i) sl) (hp : s.pc = pcOf W.base i)
    (him : ∀ a b, W.img a = some b → s.mem a = some b) : (∀ r, r ∈ keeps s → r ∈ keepS sl) ∧ (returns s = true → retS sl = true) ∧ (pushS sl = true → pushes s = true) := by
  have rd {w : BitVec 32} (h : wordAt W.img (pcOf W.base i) = some w) : s.readU32 s.pc = some w := by rw [hp]; exact word_loaded h him
  have no {w : BitVec 32} (h1 : wordAt W.img (pcOf W.base i) = some w) (h2 : keepsW w = [] ∧ retW w = false) (h3 : pushS sl = false) :
      (∀ r, r ∈ keeps s → r ∈ keepS sl) ∧ (returns s = true → retS sl = true) ∧ (pushS sl = true → pushes s = true) := by
    unfold keeps returns
    rw [rd h1]
    simp only [h2.1, h2.2, h3]
    exact ⟨fun r hr => by simp at hr, fun h => (by cases h), fun h => (by cases h)⟩
  cases sl with
  | word w =>
    unfold keeps returns pushes
    rw [rd hat]
    exact ⟨fun r h => h, fun h => h, fun h => h⟩
  | call k => obtain ⟨w, imm, h1, h2, _⟩ := hat; exact no h1 (by unfold keepsW retW; rw [h2]; exact ⟨rfl, rfl⟩) rfl
  | tail k => obtain ⟨w, imm, h1, h2, _⟩ := hat; exact no h1 (by unfold keepsW retW; rw [h2]; exact ⟨rfl, rfl⟩) rfl
  | page r k => obtain ⟨w, imm, h1, h2, _⟩ := hat; exact no h1 (by unfold keepsW retW; rw [h2]; exact ⟨rfl, rfl⟩) rfl
  | adrAt r k => obtain ⟨w, imm, h1, h2, _⟩ := hat; exact no h1 (by unfold keepsW retW; rw [h2]; exact ⟨rfl, rfl⟩) rfl
  | tls hi r rn k => obtain ⟨w, imm, h1, h2⟩ := hat; exact no h1 (by unfold keepsW retW; rw [h2]; exact ⟨rfl, rfl⟩) rfl
  | addLo r rn k => obtain ⟨w, imm, h1, h2, _⟩ := hat; exact no h1 (by unfold keepsW retW; rw [h2]; exact ⟨rfl, rfl⟩) rfl
  | tabLo r rn k mw rel ents => obtain ⟨⟨w, imm, h1, h2, _⟩, _⟩ := hat; exact no h1 (by unfold keepsW retW; rw [h2]; exact ⟨rfl, rfl⟩) rfl
  | gotLo rt rn g k => obtain ⟨w, imm, h1, h2, _⟩ := hat; exact no h1 (by unfold keepsW retW; rw [h2]; exact ⟨rfl, rfl⟩) rfl
  | loadD rt rn k => obtain ⟨w, imm, h1, h2, h3, _⟩ := hat; exact no h1 (by unfold keepsW retW; rw [h2]; exact ⟨rfl, rfl⟩) rfl
  | loadQ rt rn k => obtain ⟨w, imm, h1, h2, h3, h4, _⟩ := hat; exact no h1 (by unfold keepsW retW; rw [h2]; exact ⟨rfl, rfl⟩) rfl
  | memLo op rt rn k =>
    cases op with
    | ldr mw sg wd =>
      cases sg with
      | false => obtain ⟨_, w, imm, h1, h2, _⟩ := hat; exact no h1 (by unfold keepsW retW; rw [h2]; exact ⟨rfl, rfl⟩) rfl
      | true => obtain ⟨w, imm, h1, h2, _⟩ := hat; exact no h1 (by unfold keepsW retW; rw [h2]; exact ⟨rfl, rfl⟩) rfl
    | str mw wd =>
      obtain ⟨_, w, imm, h1, h2, _⟩ := hat
      cases mw with
      | x =>
        unfold keeps returns
        rw [rd h1]
        have e : keepsW w = [rt] := by unfold keepsW; rw [h2]
        have e' : retW w = false := by unfold retW; rw [h2]
        simp only [e, e']
        exact ⟨fun r h => h, fun h => (by cases h), fun h => (by cases h)⟩
      | b => exact no h1 (by unfold keepsW retW; rw [h2]; exact ⟨rfl, rfl⟩) rfl
      | h => exact no h1 (by unfold keepsW retW; rw [h2]; exact ⟨rfl, rfl⟩) rfl
      | w => exact no h1 (by unfold keepsW retW; rw [h2]; exact ⟨rfl, rfl⟩) rfl
    | fldr => obtain ⟨w, imm, h1, h2, h3, _⟩ := hat; exact no h1 (by unfold keepsW retW; rw [h2]; exact ⟨rfl, rfl⟩) rfl
    | fstr => obtain ⟨w, imm, h1, h2, h3, _⟩ := hat; exact no h1 (by unfold keepsW retW; rw [h2]; exact ⟨rfl, rfl⟩) rfl
  | litAt op rt k =>
    match op, hat with
    | .ldr .w false .w, ⟨w, imm, h1, h2, _⟩ => exact no h1 (by unfold keepsW retW; rw [h2]; exact ⟨rfl, rfl⟩) rfl
    | .ldr .x false .x, ⟨w, imm, h1, h2, _⟩ => exact no h1 (by unfold keepsW retW; rw [h2]; exact ⟨rfl, rfl⟩) rfl
    | .ldr .w true .x, ⟨w, imm, h1, h2, _⟩ => exact no h1 (by unfold keepsW retW; rw [h2]; exact ⟨rfl, rfl⟩) rfl

def InOwn (W : World) (a : BitVec 64) : Prop := ∃ d : Int, -big ≤ d ∧ d ≤ big ∧ a = spAt W.R d

def Above (W : World) (t : State) (a : BitVec 64) : Prop := ∃ d e : Int, a = spAt W.R d ∧ t.sp = spAt W.R e ∧ -big ≤ e ∧ e ≤ d ∧ d ≤ big

def NotOwn (W : World) (L : List Nat) (t : State) (v : BitVec 64) : Prop :=
  (∃ i, i ∈ L ∧ t.pc = pcOf W.base i) ∨ (∃ (k : Nat) (d : Int), -big ≤ d ∧ d ≤ big ∧ v = BitVec.ofInt 64 (W.R (.dat k) + d)) ∨ v.toNat < 4294967296

structure Alive (W : World) (L : List Nat) (ptr : Bool) (t : State) : Prop where
  use : ∀ x, x ∈ touches t → pushes t = true ∨ Above W t x.a ∨ NotOwn W L t x.a
  put : ∀ r, r ∈ keeps t → (∀ x, x ∈ touches t → InOwn W x.a) ∨ NotOwn W L t (gpr t r.toNat)
  give : ptr = true → returns t = true → NotOwn W L t (gpr t 0)

def ownA (a : AV) : Bool := decide (a.root = .sp ∧ -big ≤ a.lo ∧ a.hi ≤ big)

def farA (L : List Nat) (i : Nat) (a : AV) : Bool :=
  L.contains i || match a.root with
    | .dat _ => decide (-big ≤ a.lo ∧ a.hi ≤ big)
    | .num => decide (0 ≤ a.lo ∧ a.hi < 4294967296)
    | .sp => false

def valA (A : St) (r : Nat) : AV := if r < 31 then at_ A.x r else lit 0

def aliveChk (c : Cfg) (L : List Nat) (ptr : Bool) (i : Nat) (A : St) : Bool :=
  match c.code[i]? with
  | none => false
  | some sl =>
    let l := accs c.al A sl
    (l.all fun y => pushS sl || (ownA y.a && ownA A.sp && decide (A.sp.hi ≤ y.a.lo)) || farA L i y.a) &&
      ((keepS sl).all fun r => (l.all fun y => ownA y.a) || farA L i (valA A r.toNat)) &&
      (!ptr || !retS sl || farA L i (at_ A.x 0))

theorem own_at {R : Roots} {a : AV} {v : BitVec 64} (h : a.Has R v) (hr : a.root = .sp) : ∃ d, a.lo ≤ d ∧ d ≤ a.hi ∧ v = spAt R d := by
  obtain ⟨o, h1, h2, _, h4⟩ := h
  refine ⟨o, h1, h2, ?_⟩
  rw [hr] at h4
  apply BitVec.eq_of_toNat_eq
  unfold spAt
  rw [BitVec.toNat_ofInt]
  have := v.isLt
  omega

theorem farA_ok {W : World} {L : List Nat} {i : Nat} {a : AV} {t : State} {v : BitVec 64} (hR : W.R .num = 0) (hp : t.pc = pcOf W.base i) (h : farA L i a = true) (ha : a.Has W.R v) : NotOwn W L t v := by
  unfold farA at h
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl ⟨i, List.contains_iff_mem.mp h, hp⟩
  · obtain ⟨o, h1, h2, _, h4⟩ := ha
    have := v.isLt
    cases hr : a.root with
    | sp => rw [hr] at h; cases h
    | dat k =>
      rw [hr] at h h4
      have h := of_decide_eq_true h
      refine Or.inr (Or.inl ⟨k, o, by omega, by omega, ?_⟩)
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt]
      omega
    | num =>
      rw [hr] at h h4
      rw [hR] at h4
      have h := of_decide_eq_true h
      refine Or.inr (Or.inr ?_)
      omega

theorem alive {c : Cfg} {inv : List (Nat × St)} {chk : Nat → St → Bool} {fuel : Nat} {L : List Nat} {ptr : Bool} (hc : check c inv chk fuel = true)
    (hk : ∀ i A, chk i A = true → aliveChk c L ptr i A = true) {W : World} (h : Starts c W) {t : State} (hg : Goes c W t) : Alive W L ptr t := by
  obtain ⟨i, A, f, l, h1, h2, h3, h4, _⟩ := walk_sound hc h hg
  have hs := List.getElem?_eq_getElem (next_len h4)
  have k := hk i A h3
  unfold aliveChk at k
  rw [hs] at k
  simp only [Bool.and_eq_true] at k
  obtain ⟨⟨k1, k2⟩, k3⟩ := k
  obtain ⟨d1, d2, d3⟩ := slot_decode (h.placed _ _ hs) h1 (goes_img h hg)
  refine ⟨fun x hx => ?_, fun r hr => ?_, fun hp hr => ?_⟩
  · obtain ⟨y, h5, h6⟩ := accs_ok h.ok h2 h1 (h.placed _ _ hs) (goes_img h hg) hx
    have k := List.all_eq_true.mp k1 y h5
    rw [Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at k
    rcases k with (k | ⟨⟨a1, a2⟩, a3⟩) | k
    · exact Or.inl (d3 k)
    · have a1 := of_decide_eq_true a1
      have a2 := of_decide_eq_true a2
      have a3 := of_decide_eq_true a3
      obtain ⟨d, b1, b2, b3⟩ := own_at h6.1 a1.1
      obtain ⟨e, c1, c2, c3⟩ := own_at h2.sp a2.1
      exact Or.inr (Or.inl ⟨d, e, b3, c3, by omega, by omega, by omega⟩)
    · exact Or.inr (Or.inr (farA_ok h.ok.num h1 k h6.1))
  · have k := List.all_eq_true.mp k2 r (d1 r hr)
    rw [Bool.or_eq_true] at k
    rcases k with k | k
    · refine Or.inl fun x hx => ?_
      obtain ⟨y, h5, h6⟩ := accs_ok h.ok h2 h1 (h.placed _ _ hs) (goes_img h hg) hx
      have a := of_decide_eq_true (List.all_eq_true.mp k y h5)
      obtain ⟨d, b1, b2, b3⟩ := own_at h6.1 a.1
      exact ⟨d, by omega, by omega, b3⟩
    · refine Or.inr (farA_ok h.ok.num h1 k ?_)
      unfold valA
      split
      · next hr => exact h2.x _ hr
      · next hr =>
        have : gpr t r.toNat = 0#64 := by unfold gpr; rw [dite_eq_right hr]
        rw [this]
        exact has_lit h.ok.num 0 _ ⟨0, by simp⟩
  · rw [Bool.or_eq_true, Bool.or_eq_true] at k3
    rcases k3 with (k | k) | k
    · rw [hp] at k; cases k
    · rw [d2 hr] at k; cases k
    · exact farA_ok h.ok.num h1 k (h2.x 0 (by decide))

end A64Safe.Ub

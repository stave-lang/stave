import A64Safe.UbWalk

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Ub

open A64 A64Run

structure Touch where
  a : BitVec 64
  n : Nat
  len : Nat
  st : Bool
  deriving DecidableEq, Repr

structure Acc where
  a : AV
  n : Nat
  len : Nat
  st : Bool
  deriving DecidableEq, Repr

def sizeI : Instr → Option (Nat × Nat × Bool)
  | .ldr mw _ _ | .ldrs mw _ _ _ => some (mw.bytes, mw.bytes, false)
  | .str mw _ _ => some (mw.bytes, mw.bytes, true)
  | .ldp w _ _ _ => some (bytesOf w, 2 * bytesOf w, false)
  | .stp w _ _ _ => some (bytesOf w, 2 * bytesOf w, true)
  | _ => none

def sizeDM : DM → Nat × Nat × Bool
  | .ldr _ _ => (8, 8, false)
  | .str _ _ => (8, 8, true)
  | .ldp _ _ _ => (8, 16, false)
  | .stp _ _ _ => (8, 16, true)

def sizeV : V → Option (Nat × Nat × Bool)
  | .st rs q _ _ => some (if q then 16 else 8, 8 * vLen rs q, true)
  | .ldq _ _ _ => some (16, 16, false)
  | _ => none

def sizeW (w : BitVec 32) : Option (Nat × Nat × Bool) :=
  match decode w with
  | some j => sizeI j
  | none =>
    match decodeDM w with
    | some d => some (sizeDM d)
    | none => (decodeV w).bind sizeV

def touches (s : State) : List Touch :=
  match s.readU32 s.pc with
  | none => []
  | some w =>
    match sizeW w, addrW s w with
    | some (n, len, st), some a => [⟨a, n, len, st⟩]
    | _, _ => []

def avI (al : Als) (A : St) : Instr → AV
  | .ldr mw _ addr | .ldrs mw _ _ addr | .str mw _ addr => (addrA al A mw addr).1
  | .ldp w _ _ addr | .stp w _ _ addr => (pairA al A w addr).1
  | _ => top

def avDM (al : Als) (A : St) : DM → AV
  | .ldr _ addr | .str _ addr => (addrA al A .x addr).1
  | .ldp _ _ addr | .stp _ _ addr => (pairA al A .x addr).1

def avV (al : Als) (A : St) : V → AV
  | .st _ _ rn off | .ldq _ rn off => (rdS A rn).add al (lit off.toNat)
  | _ => top

def avW (al : Als) (A : St) (w : BitVec 32) : AV :=
  match decode w with
  | some j => avI al A j
  | none =>
    match decodeDM w with
    | some d => avDM al A d
    | none => match decodeV w with
      | some v => avV al A v
      | none => top

def loSize : LoMem → Nat × Bool
  | .ldr mw _ _ => (mw.bytes, false)
  | .str mw _ => (mw.bytes, true)
  | .fldr => (8, false)
  | .fstr => (8, true)

def accs (al : Als) (A : St) : Slot → List Acc
  | .word w => match sizeW w with
    | some (n, len, st) => [⟨avW al A w, n, len, st⟩]
    | none => []
  | .loadD _ rn k => [⟨lowA al A rn k, 8, 8, false⟩]
  | .loadQ _ rn k => [⟨lowA al A rn k, 16, 16, false⟩]
  | .memLo op _ rn k => [⟨lowA al A rn k, (loSize op).1, (loSize op).1, (loSize op).2⟩]
  | .gotLo _ rn g _ => [⟨lowA al A rn g, 8, 8, false⟩]
  | _ => []

theorem avW_ok {al : Als} {D : Nat} {R : Roots} (hR : ROk al R) {A : St} {s : State} (h : Good D R A s) {w : BitVec 32} {a : BitVec 64} (ha : addrW s w = some a) : (avW al A w).Has R a := by
  unfold addrW at ha
  unfold avW
  have ad {mw : MemWidth} {m : AddrMode} (h1 : (match evalAddr s mw m with | .ok (e, _) => some e | .error _ => none) = some a) : (addrA al A mw m).1.Has R a := by
    cases he : evalAddr s mw m with
    | error k => rw [he] at h1; cases h1
    | ok p => rw [he] at h1; cases h1; exact (addrA_ok hR h (wb := p.2) he).1
  have pa {w : Width} {m : PairAddrMode} (h1 : (match evalPairAddr s w m with | .ok (e, _) => some e | .error _ => none) = some a) : (pairA al A w m).1.Has R a := by
    cases he : evalPairAddr s w m with
    | error k => rw [he] at h1; cases h1
    | ok p => rw [he] at h1; cases h1; exact (pairA_ok hR h (wb := p.2) he).1
  split at ha
  · next j hj =>
    simp only [hj]
    cases j <;> first | (cases ha; done) | exact ad ha | exact pa ha
  · next hj =>
    simp only [hj]
    split at ha
    · next d hd =>
      simp only [hd]
      cases d <;> first | exact ad ha | exact pa ha
    · next hd =>
      simp only [hd]
      cases hv : decodeV w with
      | none => rw [hv] at ha; cases ha
      | some v =>
        rw [hv] at ha
        simp only []
        cases v <;> first | (cases ha; done) | (cases ha; exact add_ok hR (rdS_ok h _) (has_nat hR.num _))

def Acc.Of (R : Roots) (y : Acc) (x : Touch) : Prop := y.a.Has R x.a ∧ y.n = x.n ∧ y.len = x.len ∧ y.st = x.st

theorem accs_ok {al : Als} {D : Nat} {W : World} (hR : ROk al W.R) {A : St} {s : State} (h : Good D W.R A s) {i : Nat} {sl : Slot} (hp : s.pc = pcOf W.base i)
    (hat : SlotAt W.img W.callee W.data (pcOf W.base i) sl) (him : ∀ a b, W.img a = some b → s.mem a = some b) {x : Touch} (hx : x ∈ touches s) :
    ∃ y, y ∈ accs al A sl ∧ y.Of W.R x := by
  have rd {w : BitVec 32} (h : wordAt W.img (pcOf W.base i) = some w) : s.readU32 s.pc = some w := by rw [hp]; exact word_loaded h him
  have say {w : BitVec 32} (h : wordAt W.img (pcOf W.base i) = some w) : ∃ a n len st, sizeW w = some (n, len, st) ∧ addrW s w = some a ∧ x = ⟨a, n, len, st⟩ := by
    unfold touches at hx
    rw [rd h] at hx
    simp only [] at hx
    split at hx
    · next n len st a h1 h2 => exact ⟨a, n, len, st, h1, h2, List.mem_singleton.mp hx⟩
    · cases hx
  have eff (mw : MemWidth) (rn : Reg) (imm : BitVec 12) (e : BitVec 64) (h : (match evalAddr s mw (.unsignedOff rn imm) with | .ok (e, _) => some e | .error _ => none) = some e) :
      e = s.readGprSp rn .x + (imm.setWidth 64 <<< mw.scale) := by
    unfold evalAddr at h
    simp only [] at h
    split at h
    · next e' hq =>
      split at hq
      · cases hq
      · next bv hb =>
        split at hb
        · cases hb
        · cases hb
          cases hq
          cases h
          rfl
    · cases h
  cases sl with
  | word w =>
    obtain ⟨a, n, len, st, h1, h2, rfl⟩ := say hat
    refine ⟨⟨avW al A w, n, len, st⟩, ?_, avW_ok hR h h2, rfl, rfl, rfl⟩
    unfold accs
    simp only [h1]
    exact List.mem_singleton.mpr rfl
  | call k =>
    obtain ⟨w, imm, h1, h2, _⟩ := hat
    obtain ⟨a, n, len, st, h3, _, _⟩ := say h1
    unfold sizeW at h3
    rw [h2] at h3
    cases h3
  | tail k =>
    obtain ⟨w, imm, h1, h2, _⟩ := hat
    obtain ⟨a, n, len, st, h3, _, _⟩ := say h1
    unfold sizeW at h3
    rw [h2] at h3
    cases h3
  | page r k =>
    obtain ⟨w, imm, h1, h2, _⟩ := hat
    obtain ⟨a, n, len, st, h3, _, _⟩ := say h1
    unfold sizeW at h3
    rw [h2] at h3
    cases h3
  | adrAt r k =>
    obtain ⟨w, imm, h1, h2, _⟩ := hat
    obtain ⟨a, n, len, st, h3, _, _⟩ := say h1
    unfold sizeW at h3
    rw [h2] at h3
    cases h3
  | tls hi r rn k =>
    obtain ⟨w, imm, h1, h2⟩ := hat
    obtain ⟨a, n, len, st, h3, _, _⟩ := say h1
    unfold sizeW at h3
    rw [h2] at h3
    cases h3
  | addLo r rn k =>
    obtain ⟨w, imm, h1, h2, _⟩ := hat
    obtain ⟨a, n, len, st, h3, _, _⟩ := say h1
    unfold sizeW at h3
    rw [h2] at h3
    cases h3
  | tabLo r rn k mw rel ents =>
    obtain ⟨⟨w, imm, h1, h2, _⟩, _⟩ := hat
    obtain ⟨a, n, len, st, h3, _, _⟩ := say h1
    unfold sizeW at h3
    rw [h2] at h3
    cases h3
  | litAt op rt k =>
    have no {wd : Width} {w : BitVec 32} {imm : BitVec 19} (h1 : wordAt W.img (pcOf W.base i) = some w) (h2 : decode w = some (.ldrLit wd rt imm)) : False := by
      obtain ⟨a, n, len, st, h3, _, _⟩ := say h1
      unfold sizeW at h3
      rw [h2] at h3
      cases h3
    match op, hat with
    | .ldr .w false .w, ⟨w, imm, h1, h2, _⟩ => exact (no h1 h2).elim
    | .ldr .x false .x, ⟨w, imm, h1, h2, _⟩ => exact (no h1 h2).elim
    | .ldr .w true .x, ⟨w, imm, h1, h2, _⟩ =>
      obtain ⟨a, n, len, st, h3, _, _⟩ := say h1
      unfold sizeW at h3
      rw [h2] at h3
      cases h3
  | gotLo rt rn g k =>
    obtain ⟨w, imm, h1, h2, h3, h4⟩ := hat
    obtain ⟨a, n, len, st, g1, g2, rfl⟩ := say h1
    unfold sizeW at g1
    unfold addrW at g2
    simp only [h2] at g1 g2
    cases g1
    refine ⟨_, List.mem_singleton.mpr rfl, ?_, rfl, rfl, rfl⟩
    rw [eff .x rn imm a g2]
    show AV.Has W.R _ (_ + (imm.setWidth 64 <<< 3))
    rw [h3]
    exact lowA_ok hR h rn g
  | loadD rt rn k =>
    obtain ⟨w, imm, h1, h2, h3, h4⟩ := hat
    obtain ⟨a, n, len, st, g1, g2, rfl⟩ := say h1
    unfold sizeW at g1
    unfold addrW at g2
    simp only [h2, h3] at g1 g2
    cases g1
    refine ⟨_, List.mem_singleton.mpr rfl, ?_, rfl, rfl, rfl⟩
    rw [eff .x rn imm a g2]
    show AV.Has W.R _ (_ + (imm.setWidth 64 <<< 3))
    rw [h4]
    exact lowA_ok hR h rn k
  | loadQ rt rn k =>
    obtain ⟨w, off, h1, h2, h3, h4, h5, h6⟩ := hat
    obtain ⟨a, n, len, st, g1, g2, rfl⟩ := say h1
    unfold sizeW at g1
    unfold addrW at g2
    simp only [h2, h3, h4, Option.bind_some] at g1 g2
    cases g1
    cases g2
    refine ⟨_, List.mem_singleton.mpr rfl, ?_, rfl, rfl, rfl⟩
    rw [h5]
    exact lowA_ok hR h rn k
  | memLo op rt rn k =>
    have go {mw : MemWidth} {imm : BitVec 12} {a : BitVec 64} (h3 : imm.setWidth 64 <<< mw.scale = W.data k &&& 0xfff#64)
        (g : (match evalAddr s mw (.unsignedOff rn imm) with | .ok (e, _) => some e | .error _ => none) = some a) : (lowA al A rn k).Has W.R a := by
      rw [eff mw rn imm a g, h3]
      exact lowA_ok hR h rn k
    cases op with
    | ldr mw sg wd =>
      cases sg with
      | false =>
        obtain ⟨_, w, imm, h1, h2, h3⟩ := hat
        obtain ⟨a, n, len, st, g1, g2, rfl⟩ := say h1
        unfold sizeW at g1
        unfold addrW at g2
        simp only [h2] at g1 g2
        cases g1
        exact ⟨_, List.mem_singleton.mpr rfl, go h3 g2, rfl, rfl, rfl⟩
      | true =>
        obtain ⟨w, imm, h1, h2, h3⟩ := hat
        obtain ⟨a, n, len, st, g1, g2, rfl⟩ := say h1
        unfold sizeW at g1
        unfold addrW at g2
        simp only [h2] at g1 g2
        cases g1
        exact ⟨_, List.mem_singleton.mpr rfl, go h3 g2, rfl, rfl, rfl⟩
    | str mw wd =>
      obtain ⟨_, w, imm, h1, h2, h3⟩ := hat
      obtain ⟨a, n, len, st, g1, g2, rfl⟩ := say h1
      unfold sizeW at g1
      unfold addrW at g2
      simp only [h2] at g1 g2
      cases g1
      exact ⟨_, List.mem_singleton.mpr rfl, go h3 g2, rfl, rfl, rfl⟩
    | fldr =>
      obtain ⟨w, imm, h1, h2, h3, h4⟩ := hat
      obtain ⟨a, n, len, st, g1, g2, rfl⟩ := say h1
      unfold sizeW at g1
      unfold addrW at g2
      simp only [h2, h3] at g1 g2
      cases g1
      exact ⟨_, List.mem_singleton.mpr rfl, go (mw := .x) h4 g2, rfl, rfl, rfl⟩
    | fstr =>
      obtain ⟨w, imm, h1, h2, h3, h4⟩ := hat
      obtain ⟨a, n, len, st, g1, g2, rfl⟩ := say h1
      unfold sizeW at g1
      unfold addrW at g2
      simp only [h2, h3] at g1 g2
      cases g1
      exact ⟨_, List.mem_singleton.mpr rfl, go (mw := .x) h4 g2, rfl, rfl, rfl⟩

theorem inv_acc {c : Cfg} {inv : List (Nat × St)} {chk : Nat → St → Bool} {W : World} (h : Starts c W) {t : State} (hg : Goes c W t) (hi : Inv c W inv chk t) {x : Touch} (hx : x ∈ touches t) :
    ∃ i sl A y, c.code[i]? = some sl ∧ t.pc = pcOf W.base i ∧ chk i A = true ∧ Good c.D W.R A t ∧ y ∈ accs c.al A sl ∧ y.Of W.R x := by
  obtain ⟨i, A, f, l, h1, h2, h3, h4, _⟩ := hi
  have hs := List.getElem?_eq_getElem (next_len h4)
  obtain ⟨y, h5, h6⟩ := accs_ok h.ok h2 h1 (h.placed _ _ hs) (goes_img h hg) hx
  exact ⟨i, _, A, y, hs, h1, h3, h2, h5, h6⟩

theorem no_fall {c : Cfg} {inv : List (Nat × St)} {chk : Nat → St → Bool} {fuel : Nat} (hc : check c inv chk fuel = true) {W : World} (h : Starts c W) {t : State} (hg : Goes c W t) :
    ∃ i, i < c.code.length ∧ t.pc = pcOf W.base i := by
  obtain ⟨i, A, f, l, h1, _, _, h4, _⟩ := walk_sound hc h hg
  exact ⟨i, next_len h4, h1⟩

def stackChk (L : Nat) (A : St) : Bool := decide (A.sp.root = .sp ∧ -(L : Int) ≤ A.sp.lo ∧ A.sp.hi ≤ 0)

theorem stack_low {c : Cfg} {inv : List (Nat × St)} {chk : Nat → St → Bool} {fuel L : Nat} (hc : check c inv chk fuel = true) (hk : ∀ i A, chk i A = true → stackChk L A = true)
    {W : World} (h : Starts c W) {t : State} (hg : Goes c W t) : ∃ n : Nat, n ≤ L ∧ t.sp = W.s0.sp - BitVec.ofNat 64 n := by
  obtain ⟨i, A, f, l, h1, h2, h3, h4, _⟩ := walk_sound hc h hg
  have k := of_decide_eq_true (hk i A h3)
  obtain ⟨o, a1, a2, _, d⟩ := h2.sp
  rw [k.1] at d
  refine ⟨(-o).toNat, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have h5 : W.R .sp = (W.s0.sp.toNat : Int) := rfl
  rw [h5] at d
  have := t.sp.isLt
  have := W.s0.sp.isLt
  omega

def dvdA (al : Als) (n : Nat) (a : AV) : Bool :=
  decide (18446744073709551616 % n = 0 ∧ a.m % n = 0 ∧ (alOf al a.root).1 % n = 0 ∧ (a.r + (alOf al a.root).2) % (n : Int) = 0)

theorem dvdA_ok {al : Als} {R : Roots} (hR : ROk al R) {n : Nat} {a : AV} {v : BitVec 64} (h : dvdA al n a = true) (ha : a.Has R v) : n ∣ v.toNat := by
  obtain ⟨h1, h2, h4, h5⟩ := of_decide_eq_true h
  obtain ⟨o, _, _, d1, d2⟩ := ha
  have d3 := hR.al a.root
  have k1 : (n : Int) ∣ 18446744073709551616 := Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero h1)
  have k2 : (n : Int) ∣ (a.m : Int) := Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero h2)
  have k4 : (n : Int) ∣ ((alOf al a.root).1 : Int) := Int.ofNat_dvd.mpr (Nat.dvd_of_mod_eq_zero h4)
  have k5 : (n : Int) ∣ a.r + (alOf al a.root).2 := Int.dvd_of_emod_eq_zero h5
  have e1 := Int.dvd_add (Int.dvd_add (Int.dvd_trans k2 d1) (Int.dvd_trans k4 d3)) k5
  have e2 : o - a.r + (R a.root - (alOf al a.root).2) + (a.r + (alOf al a.root).2) = R a.root + o := by omega
  rw [e2] at e1
  have e3 : (n : Int) ∣ R a.root + o - v.toNat := Int.dvd_trans k1 d2
  have e4 := Int.dvd_sub e1 e3
  have : R a.root + o - (R a.root + o - (v.toNat : Int)) = v.toNat := by omega
  rw [this] at e4
  exact Int.ofNat_dvd.mp e4

def need (q n : Nat) : Nat := if n = 16 then q else n

def alignChk (c : Cfg) (q i : Nat) (A : St) : Bool :=
  match c.code[i]? with
  | none => false
  | some sl => (accs c.al A sl).all fun y => dvdA c.al (need q y.n) y.a

theorem aligned {c : Cfg} {inv : List (Nat × St)} {chk : Nat → St → Bool} {fuel q : Nat} (hc : check c inv chk fuel = true) (hk : ∀ i A, chk i A = true → alignChk c q i A = true)
    {W : World} (h : Starts c W) {t : State} (hg : Goes c W t) : ∀ x, x ∈ touches t → need q x.n ∣ x.a.toNat := by
  intro x hx
  obtain ⟨i, sl, A, y, h1, _, h3, _, h5, h6, h7, _, _⟩ := inv_acc h hg (walk_sound hc h hg) hx
  have k := hk i A h3
  unfold alignChk at k
  rw [h1] at k
  have k := List.all_eq_true.mp k y h5
  rw [← h7]
  exact dvdA_ok h.ok k h6

def Origin := Root × Int × Int

def fromA (os : List (Root × Int × Int)) (y : Acc) : Bool :=
  os.any fun o => decide (o.1 = y.a.root ∧ o.2.1 ≤ y.a.lo ∧ y.a.hi + y.len ≤ o.2.2)

def storeChk (c : Cfg) (os : List (Root × Int × Int)) (i : Nat) (A : St) : Bool :=
  match c.code[i]? with
  | none => false
  | some sl => (accs c.al A sl).all fun y => !y.st || fromA os y

def Within (R : Roots) (o : Root × Int × Int) (x : Touch) : Prop :=
  ∃ k : Int, o.2.1 ≤ k ∧ k + x.len ≤ o.2.2 ∧ x.a = BitVec.ofInt 64 (R o.1 + k)

def From (R : Roots) (o : Root × Int × Int) (v : BitVec 64) : Prop :=
  ∃ k : Int, o.2.1 ≤ k ∧ k ≤ o.2.2 ∧ v = BitVec.ofInt 64 (R o.1 + k)

theorem from_ok {R : Roots} {o : Root × Int × Int} {a : AV} {v : BitVec 64} (ha : a.Has R v) (hr : o.1 = a.root) (h1 : o.2.1 ≤ a.lo) (h2 : a.hi ≤ o.2.2) : From R o v := by
  obtain ⟨k, b1, b2, _, b4⟩ := ha
  refine ⟨k, by omega, by omega, ?_⟩
  rw [hr]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  have := v.isLt
  omega

theorem within_ok {R : Roots} {os : List (Root × Int × Int)} {y : Acc} {x : Touch} (hy : y.Of R x) (h : fromA os y = true) : ∃ o, o ∈ os ∧ o.1 = y.a.root ∧ Within R o x := by
  obtain ⟨o, k1, k2⟩ := List.any_eq_true.mp h
  have k2 := of_decide_eq_true k2
  obtain ⟨⟨j, a1, a2, _, a4⟩, _, h8, _⟩ := hy
  refine ⟨o, k1, k2.1, j, by omega, by omega, ?_⟩
  rw [k2.1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  have := x.a.isLt
  omega

theorem stored {c : Cfg} {inv : List (Nat × St)} {chk : Nat → St → Bool} {fuel : Nat} {os : List (Root × Int × Int)} (hc : check c inv chk fuel = true)
    (hk : ∀ i A, chk i A = true → storeChk c os i A = true) {W : World} (h : Starts c W) {t : State} (hg : Goes c W t) :
    ∀ x, x ∈ touches t → x.st = true → ∃ o, o ∈ os ∧ Within W.R o x := by
  intro x hx hst
  obtain ⟨i, sl, A, y, h1, _, h3, _, h5, h6, h7, h8, h9⟩ := inv_acc h hg (walk_sound hc h hg) hx
  have k := hk i A h3
  unfold storeChk at k
  rw [h1] at k
  have k := List.all_eq_true.mp k y h5
  rw [h9, hst] at k
  simp only [Bool.not_true, Bool.false_or] at k
  obtain ⟨o, k1, k2⟩ := List.any_eq_true.mp k
  have k2 := of_decide_eq_true k2
  obtain ⟨j, a1, a2, _, a4⟩ := h6
  refine ⟨o, k1, j, by omega, by omega, ?_⟩
  rw [k2.1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  have := x.a.isLt
  omega

end A64Safe.Ub

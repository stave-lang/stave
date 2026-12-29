import A64Safe.UbNext
import A64Run.GotSound

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Ub

open A64 A64Run

structure Cfg where
  code : List Slot
  D : Nat := 0
  al : Als := []
  ptrs : List Nat := []
  far : List Nat := []
  loads : List (Nat × Nat × Nat) := []
  keep : List (Nat × Int) := []
  gone : List Nat := []
  news : List (Nat × Nat) := []
  ents : List (Nat × Nat × Nat × Nat × Nat) := []
  deriving Repr, Inhabited

def symR (k : Nat) : Root := .dat (4 * k)
def pageR (k : Nat) : Root := .dat (4 * k + 1)
def argR (r : Nat) : Root := .dat (4 * r + 2)
def highR (r : Nat) : Root := .dat (4 * r + 3)

def rootsOf (data : Nat → BitVec 64) (s0 : State) : Roots
  | .num => 0
  | .sp => s0.sp.toNat
  | .dat n => match n % 4 with
    | 0 => (data (n / 4)).toNat
    | 1 => (pageOf (data (n / 4))).toNat
    | 2 => (gpr s0 (n / 4)).toNat
    | _ => 4294967296 * ((gpr s0 (n / 4)).toNat / 4294967296)

structure World where
  base : BitVec 64
  callee : Nat → BitVec 64
  data : Nat → BitVec 64
  img : Mem
  s0 : State

abbrev World.R (W : World) : Roots := rootsOf W.data W.s0

def Low (s0 : State) (r a b m q : Nat) : Prop := a ≤ (gpr s0 r).toNat % 4294967296 ∧ (gpr s0 r).toNat % 4294967296 ≤ b ∧ (m : Int) ∣ (((gpr s0 r).toNat % 4294967296 : Nat) : Int) - q

structure Starts (c : Cfg) (W : World) : Prop where
  align : W.base.toNat % 4 = 0
  pc : W.s0.pc = W.base
  sp : 16 ∣ W.s0.sp.toNat
  placed : Placed W.img W.base c.code W.callee W.data
  loaded : ∀ a b, W.img a = some b → W.s0.mem a = some b
  known : ∀ k m r, (k, m, r) ∈ c.al → (m : Int) ∣ W.R (.dat k) - r
  made : ∀ i k, (i, k) ∈ c.news → W.data k ≠ 0#64
  small : ∀ r a b m q, (r, a, b, m, q) ∈ c.ents → Low W.s0 r a b m q

def isCall : Slot → Bool
  | .call _ => true
  | .word w => match decode w with
    | some (.bl _) | some (.blr _) => true
    | _ => false
  | _ => false

def isExit : Slot → Bool
  | .tail _ => true
  | .word w => match decode w with
    | some (.ret _) => true
    | _ => false
  | _ => false

structure Fair (c : Cfg) (W : World) (i : Nat) (t u : State) : Prop where
  img : ∀ a b, W.img a = some b → u.mem a = some b
  far : i ∈ c.far → ∀ a, InFr c.D W.R a → u.mem a = t.mem a
  loads : ∀ r m, (i, r, m) ∈ c.loads → m ∣ (gpr u r).toNat
  news : isCall (c.code[i]?.getD (.tail 0)) = true → ∀ k, (i, k) ∈ c.news → gpr u 0 = 0#64 ∨ gpr u 0 = W.data k

structure Back (c : Cfg) (W : World) (i : Nat) (t u : State) : Prop where
  pc : u.pc = t.pc + 4#64
  sp : u.sp = t.sp
  regs : ∀ r, 19 ≤ r → r < 30 → gpr u r = gpr t r
  keep : ∀ k, (i, k) ∈ c.keep → ∀ o : Int, -(c.D : Int) ≤ o → o < k → u.mem (spAt W.R o) = t.mem (spAt W.R o)

inductive Goes (c : Cfg) (W : World) : State → Prop
  | start : Goes c W W.s0
  | step {t u : State} {i : Nat} {sl : Slot} : Goes c W t → t.pc = pcOf W.base i → c.code[i]? = some sl → isCall sl = false → isExit sl = false →
      next1 t = some u → Fair c W i t u → Goes c W u
  | call {t u : State} {i : Nat} {sl : Slot} : Goes c W t → t.pc = pcOf W.base i → c.code[i]? = some sl → isCall sl = true → i ∉ c.gone →
      Back c W i t u → Fair c W i t u → Goes c W u

def atR (r : Root) : AV := ⟨r, 0, 0, 0, 0⟩

theorem atR_ok {R : Roots} {r : Root} {v : BitVec 64} (h : R r = v.toNat) : (atR r).Has R v :=
  ⟨0, Int.le_refl _, Int.le_refl _, ⟨0, rfl⟩, ⟨0, by show R r + 0 - _ = _; omega⟩⟩

def low12 : AV := ⟨.num, 0, 4095, 1, 0⟩

def lowA (al : Als) (A : St) (rn : Reg) (k : Nat) : AV :=
  let b := rdS A rn
  if b.root = pageR k ∧ b.lo = 0 ∧ b.hi = 0 then atR (symR k) else b.add al low12

theorem root_sym (data : Nat → BitVec 64) (s0 : State) (k : Nat) : rootsOf data s0 (symR k) = (data k).toNat := by
  unfold rootsOf symR
  simp only [show 4 * k % 4 = 0 by omega, show 4 * k / 4 = k by omega]

theorem root_page (data : Nat → BitVec 64) (s0 : State) (k : Nat) : rootsOf data s0 (pageR k) = (pageOf (data k)).toNat := by
  unfold rootsOf pageR
  simp only [show (4 * k + 1) % 4 = 1 by omega, show (4 * k + 1) / 4 = k by omega]

theorem root_arg (data : Nat → BitVec 64) (s0 : State) (k : Nat) : rootsOf data s0 (argR k) = (gpr s0 k).toNat := by
  unfold rootsOf argR
  simp only [show (4 * k + 2) % 4 = 2 by omega, show (4 * k + 2) / 4 = k by omega]

theorem root_high (data : Nat → BitVec 64) (s0 : State) (k : Nat) : rootsOf data s0 (highR k) = ((4294967296 * ((gpr s0 k).toNat / 4294967296) : Nat) : Int) := by
  unfold rootsOf highR
  simp only [show (4 * k + 3) % 4 = 3 by omega, show (4 * k + 3) / 4 = k by omega]
  omega

theorem lowA_ok {al : Als} {D : Nat} {data : Nat → BitVec 64} {s0 : State} (hR : ROk al (rootsOf data s0)) {A : St} {s : State} (h : Good D (rootsOf data s0) A s) (rn : Reg) (k : Nat) :
    (lowA al A rn k).Has (rootsOf data s0) (s.readGprSp rn .x + (data k &&& 0xfff#64)) := by
  have hb := rdS_ok h rn
  unfold lowA
  simp only []
  split
  · next e =>
    apply atR_ok
    rw [root_sym]
    obtain ⟨o, l, u, _, d⟩ := hb
    rw [e.1, root_page] at d
    have : o = 0 := by omega
    subst this
    have e1 : s.readGprSp rn .x = pageOf (data k) := by
      apply BitVec.eq_of_toNat_eq
      have h1 := (pageOf (data k)).isLt
      have h2 := (s.readGprSp rn .x).isLt
      omega
    rw [e1, page_low]
  · refine add_ok hR hb (has_range hR.num (by omega) ?_)
    rw [BitVec.toNat_and]
    have : (data k).toNat &&& (0xfff#64).toNat ≤ 4095 := Nat.and_le_right
    omega

def lift1 (i : Nat) (o : Option St) : Succ := o.map fun B => [(i + 1, B)]

def slotStep (al : Als) (D len i : Nat) (far : Bool) (A : St) : Slot → Succ
  | .word w => wordStep al D len i far none A w
  | .page rd k => some [(i + 1, (valOut rd (atR (pageR k))).put A)]
  | .addLo rd rn k => some [(i + 1, A.setR true rd (lowA al A rn k))]
  | .adrAt rd k => some [(i + 1, (valOut rd (atR (symR k))).put A)]
  | .loadD _ _ _ | .loadQ _ _ _ => some [(i + 1, A)]
  | .memLo (.ldr mw false _) rt rn k => lift1 i (memStep al D far (some (lowA al A rn k)) A (.ldr mw rt (.unsignedOff rn 0#12)))
  | .memLo (.ldr mw true w) rt rn k => lift1 i (memStep al D far (some (lowA al A rn k)) A (.ldrs mw w rt (.unsignedOff rn 0#12)))
  | .memLo (.str mw _) rt rn k => lift1 i (memStep al D far (some (lowA al A rn k)) A (.str mw rt (.unsignedOff rn 0#12)))
  | .memLo .fldr _ _ _ => some [(i + 1, A)]
  | .memLo .fstr rt rn k => lift1 i (dmStep al D far (some (lowA al A rn k)) A (.str rt (.unsignedOff rn 0#12)))
  | .litAt (.ldr .w false .w) rt _ => some [(i + 1, (valOut rt (wide .w)).put A)]
  | .litAt _ rt _ => some [(i + 1, (valOut rt top).put A)]
  | .gotLo rt rn g k => if rn ≠ 31#5 ∧ lowA al A rn g = atR (symR g) then some [(i + 1, (valOut rt (atR (symR k))).put A)] else none
  | .tabLo .. | .tls .. => none
  | .call _ | .tail _ => none

theorem slotStep_ok {al : Als} {D : Nat} (hD : (D : Int) ≤ big) {W : World} (hR : ROk al W.R) {len i : Nat} {far : Bool} {A : St} {s u : State}
    {sl : Slot} {l : List (Nat × St)} (h : Good D W.R A s) (hp : s.pc = pcOf W.base i) (ha : s.pc.toNat % 4 = 0) (hat : SlotAt W.img W.callee W.data (pcOf W.base i) sl)
    (him : ∀ a b, W.img a = some b → s.mem a = some b) (hs : slotStep al D len i far A sl = some l) (hn : next1 s = some u)
    (hf : far = true → ∀ a, InFr D W.R a → u.mem a = s.mem a) : Lands D W.R W.base l u := by
  have rd {w : BitVec 32} (h : wordAt W.img (pcOf W.base i) = some w) : s.readU32 s.pc = some w := by rw [hp]; exact word_loaded h him
  have one {r : Reg} {v : AV} {x : BitVec 64} (hv : v.Has W.R x) (hu : u = advance (s.writeGpr r .x x)) : u.pc = s.pc + 4#64 ∧ Good D W.R ((valOut r v).put A) u := by
    rw [hu]
    exact ⟨by show (s.writeGpr r .x x).pc + 4#64 = _; rw [write_pc], valOut_good hR.num h (w := .x) hv⟩
  have lifted {w : BitVec 32} {j : Instr} {ov : Option AV} (hw : wordAt W.img (pcOf W.base i) = some w) (hd : decode w = some j) (hb : branch al len i A j = none)
      (hs : lift1 i (memStep al D far ov A j) = some l) (ho : ∀ x e, ov = some x → addrSay s j = some e → x.Has W.R e) (hj : basic j = true := by rfl) : Lands D W.R W.base l u := by
    refine wordStep_ok hD hR (len := len) (ov := ov) (w := w) (far := far) h hp ha (rd hw) ?_ (fun x e h1 h2 => ho x e h1 (by unfold addrW at h2; rw [hd] at h2; exact h2)) hn hf
    unfold lift1 at hs
    rw [Option.map_eq_some_iff] at hs
    obtain ⟨B, h1, rfl⟩ := hs
    unfold wordStep
    simp only [hd, hb, h1, hj, Bool.true_eq_false, ite_false]
  have dlift {w : BitVec 32} {d : DM} {ov : Option AV} (hw : wordAt W.img (pcOf W.base i) = some w) (hd : decode w = none) (hdm : decodeDM w = some d)
      (hs : lift1 i (dmStep al D far ov A d) = some l) (ho : ∀ x e, ov = some x → addrDM s d = some e → x.Has W.R e) : Lands D W.R W.base l u := by
    refine wordStep_ok hD hR (len := len) (ov := ov) (w := w) (far := far) h hp ha (rd hw) ?_ (fun x e h1 h2 => ho x e h1 (by unfold addrW at h2; rw [hd] at h2; simp only [hdm] at h2; exact h2)) hn hf
    unfold wordStep
    simp only [hd, hdm]
    exact hs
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
  | word w => exact wordStep_ok hD hR h hp ha (rd hat) hs (fun _ _ e => by cases e) hn hf
  | call k => cases hs
  | tail k => cases hs
  | tls hi r rn k => cases hs
  | page r k =>
    obtain ⟨w, imm, h1, h2, h3⟩ := hat
    simp only [slotStep, Option.some.injEq] at hs
    rw [← hs]
    have ht := word_took ha (rd h1) h2 hn (fun _ _ => mem_unmod) rfl
    refine lands_one hp (one (x := pageOf (W.data k)) (atR_ok (root_page _ _ _)) ?_)
    rw [← h3, ← hp]
    exact ht
  | adrAt r k =>
    obtain ⟨w, imm, h1, h2, h3⟩ := hat
    simp only [slotStep, Option.some.injEq] at hs
    rw [← hs]
    have ht := word_took ha (rd h1) h2 hn (fun _ _ => mem_unmod) rfl
    refine lands_one hp (one (x := W.data k) (atR_ok (root_sym _ _ _)) ?_)
    rw [← h3, ← hp]
    exact ht
  | addLo r rn k =>
    obtain ⟨w, imm, h1, h2, h3⟩ := hat
    simp only [slotStep, Option.some.injEq] at hs
    rw [← hs]
    have ht : u = advance (s.writeGprSp r .x (s.readGprSp rn .x + imm.setWidth 64)) := by
      have ht := word_took ha (rd h1) h2 hn (fun _ _ => mem_unmod) rfl
      have e : (evalAddSub .add .x (s.readGprSp rn .x) (imm.setWidth 64)).1 = s.readGprSp rn .x + imm.setWidth 64 := (congrArg Prod.fst (addSub_val .add .x _ _)).trans rfl
      rw [← e]
      exact ht
    have g := wrR_good hR.num h (spf := true) (rd := r) (lowA_ok hR h rn k)
    rw [ht, h3]
    refine lands_one hp ⟨?_, good_pc ?_ _⟩
    · show (s.writeGprSp r .x _).pc + 4#64 = _
      unfold State.writeGprSp
      simp only []
      split <;> rfl
    · have : s.writeGprSp r .x (s.readGprSp rn .x + (W.data k &&& 0xfff#64)) = wrR s true r (s.readGprSp rn .x + (W.data k &&& 0xfff#64)) := by unfold wrR; rfl
      rw [this]
      exact g
  | tabLo r rn k mw rel ents => cases hs
  | gotLo rt rn g k =>
    obtain ⟨w, imm, h1, h2, h3, h4⟩ := hat
    simp only [slotStep] at hs
    split at hs
    · next e =>
      cases hs
      have ht := word_took ha (rd h1) h2 hn (fun _ _ => mem_unmod) rfl
      have hne : (rn == Reg.sp) = false := beq_eq_false_iff_ne.2 e.1
      have a0 := lowA_ok hR h rn g
      rw [e.2] at a0
      have a1 : s.readGprSp rn .x + (W.data g &&& 0xfff#64) = W.data g := by
        apply BitVec.eq_of_toNat_eq
        obtain ⟨o, b1, b2, _, b3⟩ := a0
        have b1 : 0 ≤ o := b1
        have b2 : o ≤ 0 := b2
        have r0 : rootsOf W.data W.s0 (symR g) = (W.data g).toNat := root_sym _ _ _
        have b3 : (2 ^ 64 : Int) ∣ rootsOf W.data W.s0 (symR g) + o - (s.readGprSp rn .x + (W.data g &&& 0xfff#64)).toNat := b3
        rw [r0] at b3
        have c1 := (W.data g).isLt
        have c2 := (s.readGprSp rn .x + (W.data g &&& 0xfff#64)).isLt
        omega
      have haddr : evalAddr s .x (.unsignedOff rn imm) = .ok (W.data g, none) := by
        simp only [evalAddr, hne, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
        rw [show imm.setWidth 64 <<< MemWidth.scale .x = W.data g &&& 0xfff#64 from h3, a1]
      rw [ldr_exec haddr rfl (dword_loaded h4 him) w] at ht
      exact lands_one hp (one (x := W.data k) (atR_ok (root_sym _ _ _)) ht)
    · cases hs
  | loadD rt rn k =>
    obtain ⟨w, imm, h1, h2, h3, h4⟩ := hat
    simp only [slotStep, Option.some.injEq] at hs
    exact dlift (ov := none) h1 h2 h3 (by rw [← hs]; rfl) (fun _ _ e => by cases e)
  | loadQ rt rn k =>
    obtain ⟨w, off, h1, h2, h3, h4, h5, h6⟩ := hat
    simp only [slotStep, Option.some.injEq] at hs
    rw [← hs]
    refine wordStep_ok hD hR (len := len) (ov := none) (w := w) (far := far) h hp ha (rd h1) ?_ (fun _ _ e => by cases e) hn hf
    unfold wordStep
    simp only [h2, h3, h4]
    rfl
  | memLo op rt rn k =>
    cases op with
    | ldr mw sg wd =>
      cases sg with
      | false =>
        obtain ⟨_, w, imm, h1, h2, h3⟩ := hat
        refine lifted (ov := some (lowA al A rn k)) h1 h2 rfl hs (fun x e k1 k2 => ?_)
        cases k1
        rw [eff mw rn imm e k2, h3]
        exact lowA_ok hR h rn k
      | true =>
        obtain ⟨w, imm, h1, h2, h3⟩ := hat
        refine lifted (ov := some (lowA al A rn k)) h1 h2 rfl hs (fun x e k1 k2 => ?_)
        cases k1
        rw [eff mw rn imm e k2, h3]
        exact lowA_ok hR h rn k
    | str mw wd =>
      obtain ⟨_, w, imm, h1, h2, h3⟩ := hat
      refine lifted (ov := some (lowA al A rn k)) h1 h2 rfl hs (fun x e k1 k2 => ?_)
      cases k1
      rw [eff mw rn imm e k2, h3]
      exact lowA_ok hR h rn k
    | fldr =>
      obtain ⟨w, imm, h1, h2, h3, h4⟩ := hat
      simp only [slotStep, Option.some.injEq] at hs
      exact dlift (ov := none) h1 h2 h3 (by rw [← hs]; rfl) (fun _ _ e => by cases e)
    | fstr =>
      obtain ⟨w, imm, h1, h2, h3, h4⟩ := hat
      refine dlift (ov := some (lowA al A rn k)) h1 h2 h3 hs (fun x e k1 k2 => ?_)
      cases k1
      rw [eff .x rn imm e k2]
      show AV.Has W.R _ (_ + (imm.setWidth 64 <<< 3))
      rw [h4]
      exact lowA_ok hR h rn k
  | litAt op rt k =>
    have wx {wd : Width} {w : BitVec 32} {imm : BitVec 19} (h1 : wordAt W.img (pcOf W.base i) = some w) (h2 : decode w = some (.ldrLit wd rt imm)) :
        Lands D W.R W.base [(i + 1, (valOut rt (wide (mwOf wd))).put A)] u := by
      refine wordStep_ok hD hR (len := len) (ov := none) (w := w) (far := far) h hp ha (rd h1) ?_ (fun _ _ e => by cases e) hn hf
      unfold wordStep
      simp only [h2]
      rfl
    match op, hat, hs with
    | .ldr .w false .w, ⟨w, imm, h1, h2, _⟩, hs => cases hs; exact wx h1 h2
    | .ldr .x false .x, ⟨w, imm, h1, h2, _⟩, hs => cases hs; exact wx h1 h2
    | .ldr .w true .x, ⟨w, imm, h1, h2, _⟩, hs =>
      cases hs
      refine wordStep_ok hD hR (len := len) (ov := none) (w := w) (far := far) h hp ha (rd h1) ?_ (fun _ _ e => by cases e) hn hf
      unfold wordStep
      simp only [h2]
      rfl

def St.fit (A : St) : List (Nat × Nat × Nat) → St
  | [] => A
  | (_, r, m) :: l => St.fit { A with x := upd A.x r (full m 0) } l

theorem fit_ok {D : Nat} {R : Roots} (hR : R .num = 0) {s : State} (l : List (Nat × Nat × Nat)) : ∀ {A : St}, Good D R A s →
    (∀ i r m, (i, r, m) ∈ l → m ∣ (gpr s r).toNat) → Good D R (A.fit l) s := by
  induction l with
  | nil => intro A h _; exact h
  | cons p l ih =>
    obtain ⟨i, r, m⟩ := p
    intro A h hl
    refine ih (good_reg h (fun _ => has_full hR ?_)) (fun i r m h => hl i r m (List.mem_cons_of_mem _ h))
    have := hl i r m (List.mem_cons_self ..)
    rw [Int.sub_zero]
    exact Int.ofNat_dvd.mpr this

def St.dead (A : St) : Bool := A.x.any fun v => decide (v.hi < v.lo)

theorem dead_ok {D : Nat} {R : Roots} {A : St} {s : State} (h : Good D R A s) (hl : A.x.length ≤ 31) : A.dead = false := by
  unfold St.dead
  rw [Bool.eq_false_iff]
  intro ha
  obtain ⟨v, h1, h2⟩ := List.any_eq_true.mp ha
  obtain ⟨r, h3, h4⟩ := List.mem_iff_getElem.mp h1
  have := h.x r (by omega)
  unfold at_ at this
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3, h4] at this
  obtain ⟨o, l, u, _⟩ := this
  have := of_decide_eq_true h2
  simp only [Option.getD_some] at l u
  omega

def keepAt (c : Cfg) (i : Nat) (l : List Cell) : List Cell :=
  match c.keep.find? (·.1 == i) with
  | some (_, k) => l.filter fun e => decide (e.off + e.mw.bytes ≤ k)
  | none => []

def kept (l : List AV) : List AV := (List.range 31).map fun r => if 19 ≤ r ∧ r < 30 then at_ l r else top

def afterCall (c : Cfg) (i : Nat) (A : St) : St :=
  { A with x := kept A.x, cells := keepAt c i A.cells, cp := A.cp.filter fun p => decide (19 ≤ p.1 ∧ p.1 < 30), fl := none, cc := none }

theorem kept_at (l : List AV) (r : Nat) (h : r < 31) : at_ (kept l) r = if 19 ≤ r ∧ r < 30 then at_ l r else top := by
  unfold at_ kept
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem keepAt_ok {c : Cfg} {W : World} {i : Nat} {A : St} {t u : State} (h : Good c.D W.R A t) (hb : Back c W i t u) (e : Cell) (he : e ∈ keepAt c i A.cells) :
    e ∈ A.cells ∧ cellVal W.R u e = cellVal W.R t e := by
  unfold keepAt at he
  split at he
  · next j k hk =>
    obtain ⟨h1, h2⟩ := List.mem_filter.mp he
    have h2 := of_decide_eq_true h2
    refine ⟨h1, ?_⟩
    have h3 := List.mem_of_find?_eq_some hk
    have h4 : j = i := by simpa using List.find?_some hk
    subst h4
    obtain ⟨b1, _, _⟩ := h.cell e h1
    unfold cellVal
    apply readMem_bytes
    intro n hn
    rw [spAt_add]
    exact hb.keep k h3 _ (by omega) (by omega)
  · cases he

theorem afterCall_ok {c : Cfg} {W : World} {i : Nat} {A : St} {t u : State} (hR : W.R .num = 0) (h : Good c.D W.R A t) (hb : Back c W i t u) :
    Good c.D W.R (afterCall c i A) u where
  x r hr := by
    show (at_ (kept A.x) r).Has W.R _
    rw [kept_at _ _ hr]
    split
    · next e => rw [hb.regs r e.1 e.2]; exact h.x r hr
    · exact has_top hR _
  sp := by rw [hb.sp]; exact h.sp
  cell e he := by
    obtain ⟨h1, h2⟩ := keepAt_ok h hb e he
    obtain ⟨b1, b2, v, b3, b4⟩ := h.cell e h1
    exact ⟨b1, b2, v, by rw [h2]; exact b3, b4⟩
  cp p hp := by
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
    have h2 := of_decide_eq_true h2
    obtain ⟨h3, h4⟩ := h.cp p h1
    refine ⟨h3, fun e he ho v hv => ?_⟩
    obtain ⟨g1, g2⟩ := keepAt_ok h hb e he
    rw [hb.regs p.1 h2.1 h2.2]
    exact h4 e g1 ho v (by rw [← g2]; exact hv)
  fl c e := by cases e

def tidy (l : List (Nat × St)) (f : List (Nat × Nat × Nat)) : List (Nat × St) :=
  (l.map fun p => (p.1, p.2.fit f)).filter fun p => !(decide (p.2.x.length ≤ 31) && p.2.dead)

def madeOf (c : Cfg) (i : Nat) : Option Nat := (c.news.find? (·.1 == i)).map (·.2)

def callNext (c : Cfg) (i : Nat) (A : St) : List (Nat × St) :=
  match madeOf c i with
  | none => [(i + 1, A)]
  | some k => [(i + 1, { A with x := upd A.x 0 (lit 0) }), (i + 1, { A with x := upd A.x 0 (atR (symR k)) })]

def Cfg.next (c : Cfg) (i : Nat) (A : St) : Succ :=
  match c.code[i]? with
  | none => none
  | some sl =>
    let f := c.loads.filter (·.1 == i)
    if isExit sl then some []
    else if isCall sl then (if c.gone.contains i then some [] else some (tidy (callNext c i (afterCall c i A)) f))
    else (slotStep c.al c.D c.code.length i (c.far.contains i) A sl).map fun l => tidy l f

theorem tidy_ok {D : Nat} {R : Roots} (hR : R .num = 0) {base : BitVec 64} {l : List (Nat × St)} {f : List (Nat × Nat × Nat)} {u : State} (h : Lands D R base l u)
    (hf : ∀ i r m, (i, r, m) ∈ f → m ∣ (gpr u r).toNat) : Lands D R base (tidy l f) u := by
  obtain ⟨p, h1, h2, h3⟩ := h
  have g := fit_ok hR f h3 hf
  refine ⟨(p.1, p.2.fit f), List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p, h1, rfl⟩, ?_⟩, h2, g⟩
  by_cases hl : (p.2.fit f).x.length ≤ 31
  · simp [dead_ok g hl]
  · simp [hl]

theorem pcOf_inj {base : BitVec 64} {i j n : Nat} (hi : i < n) (hj : j < n) (hn : n < 4294967296) (h : pcOf base i = pcOf base j) : i = j := by
  unfold pcOf at h
  have h1 := congrArg BitVec.toNat h
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
  have := base.isLt
  omega

def St.le (al : Als) (A B : St) : Bool :=
  (List.range 31).all (fun r => (at_ A.x r).tight.le al (at_ B.x r)) && A.sp.le al B.sp &&
    B.cells.all (fun e => A.cells.any fun d => decide (d.off = e.off ∧ d.mw = e.mw) && d.v.tight.le al e.v) && B.cp.all (fun p => A.cp.contains p) &&
    (B.cc == none) && (B.fl == none || (A.cc == none && B.fl == A.fl))

theorem leSt_ok {al : Als} {D : Nat} {R : Roots} (hR : ROk al R) {A B : St} {s : State} (hle : A.le al B = true) (h : Good D R A s) : Good D R B s := by
  unfold St.le at hle
  simp only [Bool.and_eq_true] at hle
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hle
  have hc : ∀ e, e ∈ B.cells → ∃ d, d ∈ A.cells ∧ d.off = e.off ∧ d.mw = e.mw ∧ d.v.tight.le al e.v = true := fun e he => by
    have := List.all_eq_true.mp h3 e he
    obtain ⟨d, k1, k2⟩ := List.any_eq_true.mp this
    rw [Bool.and_eq_true] at k2
    have k3 := of_decide_eq_true k2.1
    exact ⟨d, k1, k3.1, k3.2, k2.2⟩
  have same {d e : Cell} (k1 : d.off = e.off) (k2 : d.mw = e.mw) : cellVal R s d = cellVal R s e := by unfold cellVal; rw [k1, k2]
  refine ⟨fun r hr => ?_, le_ok hR h2 h.sp, fun e he => ?_, fun p hp => ?_, ?_⟩
  · exact le_ok hR (List.all_eq_true.mp h1 r (List.mem_range.mpr hr)) (tight_ok (h.x r hr))
  · obtain ⟨d, k1, k2, k3, k4⟩ := hc e he
    obtain ⟨b1, b2, v, b3, b4⟩ := h.cell d k1
    exact ⟨by omega, by rw [← k3]; omega, v, by rw [← same k2 k3]; exact b3, le_ok hR k4 (tight_ok b4)⟩
  · obtain ⟨k1, k2⟩ := h.cp p (List.contains_iff_mem.mp (List.all_eq_true.mp h4 p hp))
    refine ⟨k1, fun e he ho v hv => ?_⟩
    obtain ⟨d, a1, a2, a3, _⟩ := hc e he
    have := k2 d a1 (by omega) v (by rw [same a2 a3]; exact hv)
    rw [← a3]
    exact this
  · rw [beq_iff_eq] at h5
    rw [h5]
    rw [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h6
    rcases h6 with h6 | ⟨h6, h7⟩
    · rw [h6]
      exact fun c e => by cases e
    · have hf := h.fl
      rw [h6, ← h7] at hf
      intro c hcc
      obtain ⟨x, y, k⟩ := hf c hcc
      refine ⟨x, y, holds_cells (fun e he => ?_) k⟩
      obtain ⟨d, a1, a2, a3, _⟩ := hc e he
      exact ⟨d, a1, a2, a3⟩

def go (c : Cfg) (inv : List (Nat × St)) (chk : Nat → St → Bool) : Nat → Bool → Nat → St → Bool
  | 0, _, _, _ => false
  | f + 1, first, i, A =>
    match (if first then none else inv.find? (·.1 == i)) with
    | some (_, B) => A.le c.al B
    | none => chk i A && (match c.next i A with
      | none => false
      | some l => l.all fun p => go c inv chk f false p.1 p.2)

def entrySt (c : Cfg) : St :=
  { x := (List.range 31).map fun r => if c.ptrs.contains r then atR (argR r) else match c.ents.find? (·.1 == r) with
      | some (_, a, b, m, q) => ⟨highR r, a, b, m, q⟩
      | none => top
    sp := atR .sp }

def check (c : Cfg) (inv : List (Nat × St)) (chk : Nat → St → Bool) (fuel : Nat) : Bool :=
  decide (c.code.length < 4294967296 ∧ (c.D : Int) ≤ big) && go c inv chk fuel false 0 (entrySt c) && inv.all fun p => go c inv chk fuel true p.1 p.2

def Inv (c : Cfg) (W : World) (inv : List (Nat × St)) (chk : Nat → St → Bool) (t : State) : Prop :=
  ∃ i A f l, t.pc = pcOf W.base i ∧ Good c.D W.R A t ∧ chk i A = true ∧ c.next i A = some l ∧ ∀ p, p ∈ l → go c inv chk f false p.1 p.2 = true

theorem go_open {c : Cfg} {W : World} {inv : List (Nat × St)} {chk : Nat → St → Bool} {f i : Nat} {A : St} {t : State} (hp : t.pc = pcOf W.base i) (h : Good c.D W.R A t)
    (hg : (chk i A && (match c.next i A with
      | none => false
      | some l => l.all fun p => go c inv chk f false p.1 p.2)) = true) : Inv c W inv chk t := by
  rw [Bool.and_eq_true] at hg
  obtain ⟨h1, h2⟩ := hg
  cases hn : c.next i A with
  | none => rw [hn] at h2; cases h2
  | some l =>
    rw [hn] at h2
    exact ⟨i, A, f, l, hp, h, h1, hn, fun p hp => List.all_eq_true.mp h2 p hp⟩

theorem enter {c : Cfg} {W : World} (hR : ROk c.al W.R) {inv : List (Nat × St)} {chk : Nat → St → Bool} {fuel : Nat} (hinv : ∀ p, p ∈ inv → go c inv chk fuel true p.1 p.2 = true)
    {f i : Nat} {A : St} {t : State} (hp : t.pc = pcOf W.base i) (h : Good c.D W.R A t) (hg : go c inv chk f false i A = true) : Inv c W inv chk t := by
  cases f with
  | zero => cases hg
  | succ f =>
    unfold go at hg
    split at hg
    · next j B hB =>
      have h1 : (j, B) ∈ inv ∧ j = i := by
        simp only [Bool.false_eq_true, ite_false] at hB
        exact ⟨List.mem_of_find?_eq_some hB, by simpa using List.find?_some hB⟩
      obtain ⟨h1, rfl⟩ := h1
      have h2 := hinv _ h1
      cases fuel with
      | zero => cases h2
      | succ fuel =>
        unfold go at h2
        exact go_open hp (leSt_ok hR hg h) h2
    · exact go_open hp h hg

theorem entry_ok {c : Cfg} {W : World} (hR : ROk c.al W.R) (hs : ∀ r a b m q, (r, a, b, m, q) ∈ c.ents → Low W.s0 r a b m q) : Good c.D W.R (entrySt c) W.s0 where
  x r hr := by
    unfold entrySt at_
    simp only []
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr]
    show AV.Has W.R (if c.ptrs.contains r = true then atR (argR r) else match c.ents.find? (·.1 == r) with
      | some (_, a, b, m, q) => ⟨highR r, a, b, m, q⟩
      | none => top) _
    split
    · exact atR_ok (root_arg _ _ _)
    · split
      · next q a b m k hk =>
        have h1 := List.mem_of_find?_eq_some hk
        have h2 : q = r := by simpa using List.find?_some hk
        subst h2
        have := hs _ _ _ _ _ h1
        obtain ⟨l1, l2, l3⟩ := this
        refine ⟨((gpr W.s0 q).toNat % 4294967296 : Nat), by simp only []; omega, by simp only []; omega, l3, ⟨0, ?_⟩⟩
        show rootsOf W.data W.s0 (highR q) + _ - _ = _
        rw [root_high]
        omega
      · exact has_top hR.num _
  sp := atR_ok rfl
  cell e he := by cases he
  cp p hp := by cases hp
  fl c e := by cases e

theorem Starts.ok {c : Cfg} {W : World} (h : Starts c W) : ROk c.al W.R where
  num := rfl
  al t := by
    cases t with
    | num => exact ⟨0, rfl⟩
    | sp =>
      show ((16 : Nat) : Int) ∣ (W.s0.sp.toNat : Int) - 0
      rw [Int.sub_zero]
      exact Int.ofNat_dvd.mpr h.sp
    | dat k =>
      have e : alOf c.al (.dat k) = match c.al.find? (·.1 == k) with
        | some (_, m, r) => (m, r)
        | none => (1, 0) := rfl
      rw [e]
      cases hf : c.al.find? (·.1 == k) with
      | none => exact ⟨_, (Int.one_mul _).symm⟩
      | some q =>
        obtain ⟨j, m, r⟩ := q
        have h1 := List.mem_of_find?_eq_some hf
        have h2 : j = k := by simpa using List.find?_some hf
        subst h2
        exact h.known _ _ _ h1

theorem goes_img {c : Cfg} {W : World} (h : Starts c W) {t : State} (hg : Goes c W t) : ∀ a b, W.img a = some b → t.mem a = some b := by
  cases hg with
  | start => exact h.loaded
  | step _ _ _ _ _ _ hf => exact hf.img
  | call _ _ _ _ _ _ hf => exact hf.img

theorem next_len {c : Cfg} {i : Nat} {A : St} {l : List (Nat × St)} (h : c.next i A = some l) : i < c.code.length := by
  unfold Cfg.next at h
  split at h
  · cases h
  · next sl hs => exact (List.getElem?_eq_some_iff.mp hs).1

theorem callNext_ok {c : Cfg} {W : World} (hR : W.R .num = 0) {i : Nat} {A : St} {t u : State} (hp : t.pc = pcOf W.base i) (hu : u.pc = t.pc + 4#64) (h : Good c.D W.R A u)
    (hn : ∀ k, (i, k) ∈ c.news → gpr u 0 = 0#64 ∨ gpr u 0 = W.data k) : Lands c.D W.R W.base (callNext c i A) u := by
  have hp' : u.pc = pcOf W.base (i + 1) := by rw [hu, hp, pc_next]
  unfold callNext madeOf
  cases hf : c.news.find? (·.1 == i) with
  | none => exact ⟨_, List.mem_singleton.mpr rfl, hp', h⟩
  | some q =>
    obtain ⟨j, k⟩ := q
    have h1 := List.mem_of_find?_eq_some hf
    have h2 : j = i := by simpa using List.find?_some hf
    subst h2
    rcases hn k h1 with e | e
    · refine ⟨_, List.mem_cons_self .., hp', good_reg h fun _ => ?_⟩
      rw [e]
      exact has_lit hR 0 _ ⟨0, by simp⟩
    · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), hp', good_reg h fun _ => ?_⟩
      rw [e]
      exact atR_ok (root_sym _ _ _)

theorem walk_sound {c : Cfg} {inv : List (Nat × St)} {chk : Nat → St → Bool} {fuel : Nat} (hc : check c inv chk fuel = true) {W : World} (h : Starts c W) {t : State} (hg : Goes c W t) :
    Inv c W inv chk t := by
  unfold check at hc
  rw [Bool.and_eq_true, Bool.and_eq_true] at hc
  obtain ⟨⟨h0, h1⟩, h2⟩ := hc
  obtain ⟨hlen, hD⟩ := of_decide_eq_true h0
  have h2 := fun p hp => List.all_eq_true.mp h2 p hp
  have hR := h.ok
  induction hg with
  | start =>
    refine enter hR h2 (i := 0) ?_ (entry_ok hR h.small) h1
    rw [h.pc]
    unfold pcOf
    simp
  | @step t u i sl hgo hpc hsl hnc hne hn hf ih =>
    obtain ⟨j, A, f, l, k1, k2, _, k4, k5⟩ := ih
    have hij := pcOf_inj (List.getElem?_eq_some_iff.mp hsl).1 (next_len k4) hlen (hpc.symm.trans k1)
    subst hij
    unfold Cfg.next at k4
    simp only [hsl, hne, hnc, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at k4
    obtain ⟨l0, m1, rfl⟩ := k4
    have ha : t.pc.toNat % 4 = 0 := by rw [k1]; exact pc_aligned h.align _
    have g := slotStep_ok hD hR k2 k1 ha (h.placed _ _ hsl) (goes_img h hgo) m1 hn (fun e => hf.far (List.contains_iff_mem.mp e))
    obtain ⟨p, q1, q2, q3⟩ := tidy_ok hR.num (f := c.loads.filter (·.1 == i)) g (fun i' r m hm => by
      obtain ⟨a1, a2⟩ := List.mem_filter.mp hm
      have : i' = i := by simpa using a2
      subst this
      exact hf.loads r m a1)
    exact enter hR h2 q2 q3 (k5 p q1)
  | @call t u i sl hgo hpc hsl hc hng hb hf ih =>
    obtain ⟨j, A, f, l, k1, k2, _, k4, k5⟩ := ih
    have hij := pcOf_inj (List.getElem?_eq_some_iff.mp hsl).1 (next_len k4) hlen (hpc.symm.trans k1)
    subst hij
    have hne : isExit sl = false := by
      cases sl with
      | word w =>
        unfold isCall at hc
        unfold isExit
        simp only [] at hc ⊢
        cases hd : decode w with
        | none => rfl
        | some j => rw [hd] at hc; cases j <;> first | rfl | cases hc
      | tail k => cases hc
      | _ => rfl
    have hng' : c.gone.contains i = false := by
      cases hq : c.gone.contains i with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.mp hq) hng
    unfold Cfg.next at k4
    simp only [hsl, hne, hc, hng', Bool.false_eq_true, ite_false, ite_true, Option.some.injEq] at k4
    subst k4
    have g := callNext_ok hR.num (i := i) (A := afterCall c i A) (u := u) k1 hb.pc (afterCall_ok hR.num k2 hb) (hf.news (by rw [hsl]; exact hc))
    obtain ⟨p, q1, q2, q3⟩ := tidy_ok hR.num (f := c.loads.filter (·.1 == i)) g (fun i' r m hm => by
      obtain ⟨a1, a2⟩ := List.mem_filter.mp hm
      have : i' = i := by simpa using a2
      subst this
      exact hf.loads r m a1)
    exact enter hR h2 q2 q3 (k5 p q1)

end A64Safe.Ub

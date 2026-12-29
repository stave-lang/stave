import A64Safe.UbGhost

set_option autoImplicit false

namespace A64Safe.Ub

open A64 A64Run

def oneReg (r : Reg) : List Nat := if r = 31#5 then [] else [r.toNat]

def destI : Instr → List Nat
  | .movWide _ _ rd _ _ | .addSubReg _ _ rd _ _ _ _ | .logicReg _ _ rd _ _ _ _ | .bitfield _ _ rd _ _ _ _ | .extr _ rd _ _ _ _ | .shiftReg _ _ rd _ _ => oneReg rd
  | .addSubImm _ _ rd _ _ _ | .addSubExt _ _ rd _ _ _ _ | .logicImm _ _ rd _ _ _ _ => oneReg rd
  | .madd _ rd _ _ _ | .msub _ rd _ _ _ | .smaddl rd _ _ _ | .smsubl rd _ _ _ | .umaddl rd _ _ _ | .umsubl rd _ _ _ | .smulh rd _ _ | .umulh rd _ _ => oneReg rd
  | .udiv _ rd _ _ | .sdiv _ rd _ _ | .bitOp _ _ rd _ | .condSel _ _ rd _ _ _ | .adr rd _ | .adrp rd _ => oneReg rd
  | .ldrLit _ rt _ | .ldrswLit rt _ | .ldr _ rt _ | .ldrs _ _ rt _ => oneReg rt
  | .ldp _ a b _ => oneReg a ++ oneReg b
  | _ => []

def destF (w : BitVec 32) : List Nat :=
  match decodeFp w with
  | some (.fcmp ..) | some (.fccmp ..) => []
  | some (.fcvtzs ..) | some (.fcvtzu ..) | some (.umov ..) | some (.smov ..) | some (.fmovGpr ..) => []
  | some (.fcsel _ rd _ _ _) | some (.fabs _ rd _) | some (.fneg _ rd _) | some (.fmovReg _ rd _) | some (.fmovImm _ rd _) => [32 + rd.toNat]
  | some (.fadd _ rd _ _) | some (.fsub _ rd _ _) | some (.fmul _ rd _ _) | some (.fdiv _ rd _ _) | some (.fnmul _ rd _ _) | some (.fmadd _ rd _ _ _) => [32 + rd.toNat]
  | some (.scvtf _ _ rd _) | some (.ucvtf _ _ rd _) => [32 + rd.toNat]
  | _ => match effU w with
    | some (.vec rd) => [32 + rd.toNat]
    | _ => []

def destW (w : BitVec 32) : List Nat :=
  match decode w with
  | some j => destI j
  | none => match decodeDM w with
    | some (.ldr r _) => [32 + r.toNat]
    | some (.ldp a b _) => [32 + a.toNat, 32 + b.toNat]
    | some _ => []
    | none => match decodeV w with
      | some (.ldq r _ _) => [32 + r.toNat]
      | some (.imm rd _) | some (.fold _ rd _) | some (.fix rd _ _) | some (.dup4 rd _) | some (.pair _ rd _ _) | some (.mask _ rd _ _) => [32 + rd.toNat]
      | some _ => []
      | none => destF w

def bits (l : List Nat) : Nat := l.foldl (fun n r => n ||| 1 <<< r) 0

def destM (w : BitVec 32) : Nat := bits (destW w)

def readsI : Instr → List Reg
  | .addSubImm _ _ _ rn _ _ | .logicImm _ _ _ rn _ _ _ | .bitfield _ _ _ rn _ _ _ | .bitOp _ _ _ rn | .condCmpImm _ _ rn _ _ _ => [rn]
  | .addSubReg _ _ _ rn rm _ _ | .addSubExt _ _ _ rn rm _ _ | .logicReg _ _ _ rn rm _ _ | .extr _ _ rn rm _ _ | .shiftReg _ _ _ rn rm | .condSel _ _ _ rn rm _ | .condCmpReg _ _ rn rm _ _ => [rn, rm]
  | .madd _ _ rn rm ra | .msub _ _ rn rm ra | .smaddl _ rn rm ra | .smsubl _ rn rm ra | .umaddl _ rn rm ra | .umsubl _ rn rm ra => [rn, rm, ra]
  | .smulh _ rn rm | .umulh _ rn rm | .udiv _ _ rn rm | .sdiv _ _ rn rm => [rn, rm]
  | .cbz _ rt _ | .cbnz _ rt _ | .tbz rt _ _ | .tbnz rt _ _ => [rt]
  | _ => []

def usedM (w : BitVec 32) : Nat :=
  match decode w with
  | some j => bits ((readsI j).flatMap oneReg)
  | none => 0

def less (a b : Nat) : Nat := (a ||| b) ^^^ b

theorem less_bit (a b r : Nat) : (less a b).testBit r = (a.testBit r && !b.testBit r) := by
  unfold less
  rw [Nat.testBit_xor, Nat.testBit_or]
  cases a.testBit r <;> cases b.testBit r <;> rfl

def callM (w : BitVec 32) : Bool :=
  match decode w with
  | some (.bl _) | some (.blr _) => true
  | _ => false

def saved : Nat := 0x3ff80000

def given : Nat := 0x100000001

def nextM (t _u : State) (m : Nat) : Nat :=
  match t.readU32 t.pc with
  | some w => if callM w then (m &&& saved) ||| given else less m (usedM w) ||| destM w
  | none => m

def slotM : Slot → Nat
  | .word w => destM w
  | .page rd _ | .addLo rd _ _ | .adrAt rd _ | .tls _ rd _ _ => bits (oneReg rd)
  | .memLo (.ldr ..) rt _ _ => bits (oneReg rt)
  | .litAt _ rt _ => bits (oneReg rt)
  | .gotLo rt .. => bits (oneReg rt)
  | .tabLo rd .. => bits (oneReg rd)
  | .loadD rt _ _ | .memLo .fldr rt _ _ => bits [32 + rt.toNat]
  | .loadQ rt _ _ => bits [32 + rt.toNat]
  | _ => 0

def slotU : Slot → Nat
  | .word w => usedM w
  | .tabLo _ rn .. => bits ([rn].flatMap oneReg)
  | .addLo _ rn _ | .tls _ _ rn _ => bits ([rn].flatMap oneReg)
  | _ => 0

def nextS (code : List Slot) (i : Nat) (_ : St) (_ : Nat × St) (m : Nat) : Nat :=
  match code[i]? with
  | some sl => if isCall sl then (m &&& saved) ||| given else less m (slotU sl) ||| slotM sl
  | none => m

def leM (a b : Nat) : Bool := (a &&& b) == b

def Covers (a g : Nat) : Prop := ∀ r, a.testBit r = true → g.testBit r = true

theorem covers_le {a b g : Nat} (h : leM a b = true) (hg : Covers a g) : Covers b g := by
  intro r hr
  have h := beq_iff_eq.mp h
  rw [← h, Nat.testBit_and, Bool.and_eq_true] at hr
  exact hg r hr.1

theorem slot_word {W : World} {i : Nat} {sl : Slot} {s : State} (hat : SlotAt W.img W.callee W.data (pcOf W.base i) sl) (hp : s.pc = pcOf W.base i)
    (him : ∀ a b, W.img a = some b → s.mem a = some b) : ∃ w, s.readU32 s.pc = some w ∧ callM w = isCall sl ∧ (isCall sl = false → (slotM sl = destM w ∨ slotM sl = 0) ∧ slotU sl = usedM w) := by
  have rd {w : BitVec 32} (h : wordAt W.img (pcOf W.base i) = some w) : s.readU32 s.pc = some w := by rw [hp]; exact word_loaded h him
  cases sl with
  | word w =>
    refine ⟨w, rd hat, ?_, fun _ => ⟨Or.inl rfl, rfl⟩⟩
    unfold callM isCall
    rfl
  | call k => obtain ⟨w, imm, h1, h2, _⟩ := hat; exact ⟨w, rd h1, by unfold callM; rw [h2]; rfl, fun h => by cases h⟩
  | tail k => obtain ⟨w, imm, h1, h2, _⟩ := hat; exact ⟨w, rd h1, by unfold callM; rw [h2]; rfl, fun _ => ⟨Or.inr rfl, by unfold usedM; rw [h2]; rfl⟩⟩
  | page r k => obtain ⟨w, imm, h1, h2, _⟩ := hat; exact ⟨w, rd h1, by unfold callM; rw [h2]; rfl, fun _ => ⟨Or.inl (by unfold destM destW; rw [h2]; rfl), by unfold usedM; rw [h2]; rfl⟩⟩
  | adrAt r k => obtain ⟨w, imm, h1, h2, _⟩ := hat; exact ⟨w, rd h1, by unfold callM; rw [h2]; rfl, fun _ => ⟨Or.inl (by unfold destM destW; rw [h2]; rfl), by unfold usedM; rw [h2]; rfl⟩⟩
  | tls hi r rn k => obtain ⟨w, imm, h1, h2⟩ := hat; exact ⟨w, rd h1, by unfold callM; rw [h2]; rfl, fun _ => ⟨Or.inl (by unfold destM destW; rw [h2]; rfl), by unfold usedM; rw [h2]; rfl⟩⟩
  | addLo r rn k => obtain ⟨w, imm, h1, h2, _⟩ := hat; exact ⟨w, rd h1, by unfold callM; rw [h2]; rfl, fun _ => ⟨Or.inl (by unfold destM destW; rw [h2]; rfl), by unfold usedM; rw [h2]; rfl⟩⟩
  | tabLo r rn k mw rel ents => obtain ⟨⟨w, imm, h1, h2, _⟩, _⟩ := hat; exact ⟨w, rd h1, by unfold callM; rw [h2]; rfl, fun _ => ⟨Or.inl (by unfold destM destW; rw [h2]; rfl), by unfold usedM; rw [h2]; rfl⟩⟩
  | gotLo rt rn g k => obtain ⟨w, imm, h1, h2, _⟩ := hat; exact ⟨w, rd h1, by unfold callM; rw [h2]; rfl, fun _ => ⟨Or.inl (by unfold destM destW; rw [h2]; rfl), by unfold usedM; rw [h2]; rfl⟩⟩
  | loadD rt rn k => obtain ⟨w, imm, h1, h2, h3, _⟩ := hat; exact ⟨w, rd h1, by unfold callM; rw [h2]; rfl, fun _ => ⟨Or.inl (by unfold destM destW; simp only [h2, h3]; rfl), by unfold usedM; rw [h2]; rfl⟩⟩
  | loadQ rt rn k => obtain ⟨w, imm, h1, h2, h3, h4, _⟩ := hat; exact ⟨w, rd h1, by unfold callM; rw [h2]; rfl, fun _ => ⟨Or.inl (by unfold destM destW; simp only [h2, h3, h4]; rfl), by unfold usedM; rw [h2]; rfl⟩⟩
  | memLo op rt rn k =>
    cases op with
    | ldr mw sg wd =>
      cases sg with
      | false => obtain ⟨_, w, imm, h1, h2, _⟩ := hat; exact ⟨w, rd h1, by unfold callM; rw [h2]; rfl, fun _ => ⟨Or.inl (by unfold destM destW; rw [h2]; rfl), by unfold usedM; rw [h2]; rfl⟩⟩
      | true => obtain ⟨w, imm, h1, h2, _⟩ := hat; exact ⟨w, rd h1, by unfold callM; rw [h2]; rfl, fun _ => ⟨Or.inl (by unfold destM destW; rw [h2]; rfl), by unfold usedM; rw [h2]; rfl⟩⟩
    | str mw wd => obtain ⟨_, w, imm, h1, h2, _⟩ := hat; exact ⟨w, rd h1, by unfold callM; rw [h2]; rfl, fun _ => ⟨Or.inr rfl, by unfold usedM; rw [h2]; rfl⟩⟩
    | fldr => obtain ⟨w, imm, h1, h2, h3, _⟩ := hat; exact ⟨w, rd h1, by unfold callM; rw [h2]; rfl, fun _ => ⟨Or.inl (by unfold destM destW; simp only [h2, h3]; rfl), by unfold usedM; rw [h2]; rfl⟩⟩
    | fstr => obtain ⟨w, imm, h1, h2, h3, _⟩ := hat; exact ⟨w, rd h1, by unfold callM; rw [h2]; rfl, fun _ => ⟨Or.inr rfl, by unfold usedM; rw [h2]; rfl⟩⟩
  | litAt op rt k =>
    match op, hat with
    | .ldr .w false .w, ⟨w, imm, h1, h2, _⟩ => exact ⟨w, rd h1, by unfold callM; rw [h2]; rfl, fun _ => ⟨Or.inl (by unfold destM destW; rw [h2]; rfl), by unfold usedM; rw [h2]; rfl⟩⟩
    | .ldr .x false .x, ⟨w, imm, h1, h2, _⟩ => exact ⟨w, rd h1, by unfold callM; rw [h2]; rfl, fun _ => ⟨Or.inl (by unfold destM destW; rw [h2]; rfl), by unfold usedM; rw [h2]; rfl⟩⟩
    | .ldr .w true .x, ⟨w, imm, h1, h2, _⟩ => exact ⟨w, rd h1, by unfold callM; rw [h2]; rfl, fun _ => ⟨Or.inl (by unfold destM destW; rw [h2]; rfl), by unfold usedM; rw [h2]; rfl⟩⟩

theorem sets_sim {c : Cfg} {W : World} (h : Starts c W) (m0 : Nat) (chk : Nat → St → Nat → Bool) : Sim c W m0 nextM m0 (nextS c.code) leM chk Covers where
  rel0 := fun _ h => h
  le _ _ _ h1 h2 := covers_le h1 h2
  step := by
    intro t u i A l p a g hg hp _ hn _ _ _ _ _ hr
    have hg := ghost_goes hg
    have hs := List.getElem?_eq_getElem (next_len hn)
    obtain ⟨w, h1, h2, h3⟩ := slot_word (h.placed _ _ hs) hp (goes_img h hg)
    intro r
    unfold nextS nextM
    rw [hs, h1]
    simp only [h2]
    cases hc : isCall (c.code[i]'(next_len hn)) with
    | true =>
      simp only [ite_true]
      intro hb
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_and, Bool.and_eq_true] at hb ⊢
      exact hb.imp (fun k => ⟨hr r k.1, k.2⟩) id
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      intro hb
      obtain ⟨h3, h4⟩ := h3 hc
      rw [Nat.testBit_or, Bool.or_eq_true] at hb ⊢
      rcases hb with hb | hb
      · rw [h4, less_bit, Bool.and_eq_true] at hb
        rw [less_bit, Bool.and_eq_true]
        exact Or.inl ⟨hr r hb.1, hb.2⟩
      · rcases h3 with e | e
        · rw [e] at hb; exact Or.inr hb
        · rw [e, Nat.zero_testBit] at hb; cases hb

structure Print where
  i : Nat
  fx : Nat
  k : Nat
  o : Int
  need : Nat
  texts : List Nat
  deriving Repr, Inhabited, DecidableEq

def Pointer (R : Roots) (v : BitVec 64) : Prop := (∃ d : Int, -big ≤ d ∧ d ≤ big ∧ v = spAt R d) ∨ ∃ (k : Nat) (d : Int), -big ≤ d ∧ d ≤ big ∧ v = BitVec.ofInt 64 (R (.dat k) + d)

def Printed (W : World) (l : List Print) (t : State) (m : Nat) : Prop :=
  ∀ p, p ∈ l → t.pc = pcOf W.base p.i → gpr t p.fx = BitVec.ofInt 64 ((W.data p.k).toNat + p.o) ∧ (∀ r, p.need.testBit r = true → m.testBit r = true) ∧ ∀ r, r ∈ p.texts → Pointer W.R (gpr t r)

def pointA (a : AV) : Bool := (match a.root with | .num => false | .dat k => k % 4 != 1 | .sp => true) && decide (-big ≤ a.lo ∧ a.hi ≤ big)

def printChk (l : List Print) (i : Nat) (A : St) (m : Nat) : Bool :=
  l.all fun p => (p.i != i && decide (p.i < 4294967296)) || (at_ A.x p.fx == ⟨symR p.k, p.o, p.o, (at_ A.x p.fx).m, (at_ A.x p.fx).r⟩ && decide (p.fx < 31) && leM m p.need && p.texts.all fun r => decide (r < 31) && pointA (at_ A.x r))

theorem pointA_ok {R : Roots} {a : AV} {v : BitVec 64} (h : pointA a = true) (ha : a.Has R v) : Pointer R v := by
  unfold pointA at h
  rw [Bool.and_eq_true] at h
  have h2 := of_decide_eq_true h.2
  cases hr : a.root with
  | num => rw [hr] at h; cases h.1
  | sp =>
    obtain ⟨d, h3, h4, h5⟩ := own_at ha hr
    exact Or.inl ⟨d, by omega, by omega, h5⟩
  | dat k =>
    obtain ⟨o, h3, h4, _, h5⟩ := ha
    rw [hr] at h5
    refine Or.inr ⟨k, o, by omega, by omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt]
    have := v.isLt
    omega

theorem printed {c : Cfg} {m0 : Nat} {inv : List (Nat × St × Nat)} {fuel : Nat} {l : List Print} (hc : checkG c m0 inv (printChk l) (nextS c.code) leM fuel = true)
    {W : World} (h : Starts c W) {t : State} {m : Nat} (hg : GoesG c W m0 nextM t m) : Printed W l t m := by
  have hlen : c.code.length < 4294967296 := by
    unfold checkG at hc
    rw [Bool.and_eq_true, Bool.and_eq_true] at hc
    exact (of_decide_eq_true hc.1.1).1
  obtain ⟨i, A, a, f, l', h1, h2, h3, h4, h5, _⟩ := track (sets_sim h m0 _) hc h hg
  intro p hp hpc
  have hi : p.i = i ∨ p.i ≠ i := by omega
  have k := List.all_eq_true.mp h4 p hp
  rw [Bool.or_eq_true] at k
  have hl := next_len h5
  rcases k with k | k
  · rw [Bool.and_eq_true] at k
    have k0 : p.i ≠ i := by simpa using k.1
    have k3 := of_decide_eq_true k.2
    exfalso
    have e := hpc.symm.trans h1
    unfold pcOf at e
    have e1 := congrArg BitVec.toNat e
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e1
    have := W.base.isLt
    omega
  · simp only [Bool.and_eq_true] at k
    obtain ⟨⟨⟨k1, k2⟩, k3⟩, k4⟩ := k
    have k2 := of_decide_eq_true k2
    refine ⟨?_, fun r hr => covers_le k3 h3 r hr, fun r hr => ?_⟩
    · have := h2.x p.fx k2
      rw [beq_iff_eq.mp k1] at this
      obtain ⟨o, a1, a2, _, a3⟩ := this
      have e : o = p.o := by
        have a1 : p.o ≤ o := a1
        have a2 : o ≤ p.o := a2
        omega
      subst e
      have r0 : W.R (symR p.k) = (W.data p.k).toNat := root_sym _ _ _
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofInt]
      have := (gpr t p.fx).isLt
      have a3 : (2 ^ 64 : Int) ∣ W.R (symR p.k) + p.o - (gpr t p.fx).toNat := a3
      rw [r0] at a3
      omega
    · have q := List.all_eq_true.mp k4 r hr
      rw [Bool.and_eq_true] at q
      exact pointA_ok q.2 (h2.x r (of_decide_eq_true q.1))

inductive Want where
  | int (n : Nat) | text | real
  deriving DecidableEq, Repr, Inhabited

def wantC (c : Char) : Option (Option Nat × List Want) → Option (Option Nat × List Want)
  | none => none
  | some (none, l) => some (if c == '%' then some 4 else none, l)
  | some (some n, l) =>
    if c == '%' then some (none, l)
    else if c == '*' then some (some n, l ++ [.int 4])
    else if c == 'l' || c == 'z' || c == 'j' || c == 't' then some (some 8, l)
    else if "-+ #0123456789.h".toList.contains c then some (some n, l)
    else if "diuxXoc".toList.contains c then some (none, l ++ [.int n])
    else if "fFeEgGaA".toList.contains c then some (none, l ++ [.real])
    else if c == 's' && n == 4 then some (none, l ++ [.text])
    else if c == 'p' then some (none, l ++ [.int 8])
    else none

def wants (l : List Char) : Option (List Want) :=
  match l.foldl (fun s c => wantC c s) (some (none, [])) with
  | some (none, l) => some l
  | _ => none

def regsFor (g f : Nat) : List Want → Option (List (Nat × Want))
  | [] => some []
  | .real :: l => if f < 8 then (regsFor g (f + 1) l).map ((32 + f, .real) :: ·) else none
  | w :: l => if g < 8 then (regsFor (g + 1) f l).map ((g, w) :: ·) else none

def printOf (i fx k : Nat) (o : Int) (text : String) : Print :=
  match (wants text.toList).bind (regsFor (fx + 1) 0) with
  | some l => { i := i, fx := fx, k := k, o := o, need := bits (l.map (·.1)), texts := (l.filter (·.2 == .text)).map (·.1) }
  | none => { i := i, fx := fx, k := k, o := o, need := 1 <<< 64, texts := [] }

end A64Safe.Ub

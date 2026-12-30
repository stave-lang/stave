import A64Safe.VarStep

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Var

open A64 A64Run

def Lent (s0 : State) : Prop := ∀ a, Arg s0 a → (s0.mem a).isSome = true

structure Acc where
  st : Bool
  a : BitVec 64
  n : Nat
  src : Option Nat := none

def Acc.Has (q : Acc) (a : BitVec 64) : Prop := ∃ i : Nat, i < q.n ∧ a = q.a + BitVec.ofNat 64 i

def Fair (D : Nat) (s0 : State) (W : BitVec 64 → Prop) (l : List Acc) : Prop :=
  ∀ q, q ∈ l → ∀ a, q.Has a → if q.st then Fr D s0 a else Arg s0 a ∨ Fr D s0 a ∧ W a

def Put (W : BitVec 64 → Prop) (P : Nat → Prop) (e : BitVec 64) (n : Nat) (a : BitVec 64) : Prop :=
  (∃ i : Nat, i < n ∧ a = e + BitVec.ofNat 64 i ∧ P i) ∨ W a ∧ ¬ ∃ i : Nat, i < n ∧ a = e + BitVec.ofNat 64 i

def srcOf (R : Regs) : Option Nat → Nat → Prop
  | some r => R r
  | none => fun _ => False

def After (R : Regs) (W : BitVec 64 → Prop) : List Acc → BitVec 64 → Prop
  | [] => W
  | q :: l => After R (if q.st then Put W (srcOf R q.src) q.a q.n else W) l

structure Act where
  acc : List Acc
  asks : List (Nat × Nat)
  gets : List Nat

def effOk {α : Type} : Except FaultKind (BitVec 64 × α) → Option (BitVec 64)
  | .ok (e, _) => some e
  | .error _ => none

def mild : Instr → Bool
  | .movWide .. | .addSubImm .. | .addSubReg .. | .addSubExt .. | .logicImm .. | .logicReg .. | .bitfield .. | .extr .. | .madd .. | .msub ..
  | .smaddl .. | .smsubl .. | .umaddl .. | .umsubl .. | .smulh .. | .umulh .. | .condSel .. => true
  | .b _ | .bCond .. | .cbz .. | .cbnz .. | .tbz .. | .tbnz .. | .ret _ | .pac (.bti _) => true
  | _ => false

def touchI (s : State) : Instr → Option (List Acc)
  | .ldr mw _ m => (effOk (evalAddr s mw m)).map fun e => [⟨false, e, mw.bytes, none⟩]
  | .str mw r m => (effOk (evalAddr s mw m)).map fun e => [⟨true, e, mw.bytes, some r.toNat⟩]
  | .ldp w _ _ m => (effOk (evalPairAddr s w m)).map fun e => [⟨false, e, bytesOf w, none⟩, ⟨false, e + BitVec.ofNat 64 (bytesOf w), bytesOf w, none⟩]
  | .stp w r1 r2 m => (effOk (evalPairAddr s w m)).map fun e => [⟨true, e, bytesOf w, some r1.toNat⟩, ⟨true, e + BitVec.ofNat 64 (bytesOf w), bytesOf w, some r2.toNat⟩]
  | j => if mild j then some [] else none

def touchW (s : State) (w : BitVec 32) : Option (List Acc) :=
  match decode w with
  | some j => touchI s j
  | none => match decodeDM w, decodeV w with
    | none, some (.st rs q rn off) => some [⟨true, s.readGprSp rn .x + off, 8 * (rs.flatMap fun r => halves q (vreg s r)).length, none⟩]
    | _, _ => none

def asksW (w : BitVec 32) : List (Nat × Nat) :=
  match decode w with
  | some j => asks j
  | none => match decodeDM w, decodeV w with
    | none, some (.st _ _ rn _) => [(rn.toNat, 8)]
    | _, _ => []

def getsW (w : BitVec 32) : List Nat :=
  match decode w with
  | some j => gets j
  | none => []

def touch (s : State) : Option Act := (s.readU32 s.pc).bind fun w => (touchW s w).map fun l => ⟨l, asksW w, getsW w⟩

theorem u32_some {s : State} {a : BitVec 64} (h : ∀ i : Nat, i < 4 → (s.mem (a + BitVec.ofNat 64 i)).isSome = true) : ∃ v, s.readU32 a = some v := by
  have h0 := h 0 (by decide)
  rw [show a + BitVec.ofNat 64 0 = a by simp] at h0
  obtain ⟨b0, h0⟩ := Option.isSome_iff_exists.mp h0
  obtain ⟨b1, h1⟩ := Option.isSome_iff_exists.mp (h 1 (by decide))
  obtain ⟨b2, h2⟩ := Option.isSome_iff_exists.mp (h 2 (by decide))
  obtain ⟨b3, h3⟩ := Option.isSome_iff_exists.mp (h 3 (by decide))
  have h1 : s.mem (a + 1#64) = some b1 := h1
  have h2 : s.mem (a + 2#64) = some b2 := h2
  have h3 : s.mem (a + 3#64) = some b3 := h3
  exact ⟨_, by unfold State.readU32; rw [h0, h1, h2, h3]; rfl⟩

theorem read_some {s : State} {mw : MemWidth} {a : BitVec 64} (h : ∀ i : Nat, i < mw.bytes → (s.mem (a + BitVec.ofNat 64 i)).isSome = true) :
    ∃ v, readMem s mw a = some v := by
  have z : a + BitVec.ofNat 64 0 = a := by simp
  cases mw with
  | b =>
    have h0 := h 0 (by decide)
    rw [z] at h0
    obtain ⟨b0, h0⟩ := Option.isSome_iff_exists.mp h0
    exact ⟨_, by simp only [readMem, State.readU8, h0, Option.map_some]; rfl⟩
  | h =>
    have h0 := h 0 (by decide)
    rw [z] at h0
    obtain ⟨b0, h0⟩ := Option.isSome_iff_exists.mp h0
    obtain ⟨b1, h1⟩ := Option.isSome_iff_exists.mp (h 1 (by decide))
    have h1 : s.mem (a + 1#64) = some b1 := h1
    exact ⟨_, by simp only [readMem, State.readU16, h0, h1]; rfl⟩
  | w =>
    obtain ⟨v, hv⟩ := u32_some h
    exact ⟨_, by simp only [readMem, hv, Option.map_some]; rfl⟩
  | x =>
    obtain ⟨v, hv⟩ := u32_some (fun i hi => h i (Nat.lt_of_lt_of_le hi (by decide)))
    obtain ⟨u, hu⟩ := u32_some (s := s) (a := a + 4#64) (fun i hi => by
      rw [show (4#64) = BitVec.ofNat 64 4 from rfl, add_off]
      exact h (4 + i) (Nat.add_lt_add_left hi 4))
    exact ⟨_, by simp only [readMem, State.readU64, hv, hu]; rfl⟩

theorem byte_hi (u : BitVec 64) (i : Nat) : byteOf (u >>> 32) i = byteOf u (4 + i) := by
  unfold byteOf
  rw [← BitVec.shiftRight_add, show 32 + 8 * i = 8 * (4 + i) by omega]

def base (A : St) (b : Reg) : Option V :=
  if b = 31#5 then (if A.sp % 16 = 0 then some (.lin false 0 0 1 A.sp) else none) else some (rdV A b)

theorem base_ok {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A : St} {s : State} (h : Good D E W R A s) {b : Reg} {v : V} (hb : base A b = some v) :
    v.Has E (s.readGprSp b .x) ∧ (b == Reg.sp && !isAligned (s.readGprSp b .x) 16) = false := by
  unfold base at hb
  split at hb
  · next e =>
    subst e
    split at hb
    · next hs =>
      cases hb
      have k := h.sp
      refine ⟨k, ?_⟩
      have k : (18446744073709551616 : Int) ∣ E.val 0 0 1 A.sp - s.sp.toNat := k
      unfold Env.val at k
      have := h.env.al
      have e : isAligned (s.readGprSp 31#5 .x) 16 = true := by
        unfold isAligned
        rw [beq_iff_eq]
        show s.sp.toNat % 16 = 0
        omega
      rw [e]
      rfl
    · cases hb
  · next e =>
    cases hb
    refine ⟨?_, ?_⟩
    · have := rdS_ok h b
      unfold rdS at this
      rw [ite_eq_right e] at this
      unfold rdV
      rw [ite_eq_right e]
      exact this
    · have : (b == Reg.sp) = false := by
        rw [beq_eq_false_iff_ne]
        exact e
      rw [this]
      rfl

def addrV (A : St) (mw : MemWidth) : AddrMode → Option (V × Option (Reg × V))
  | .unsignedOff b imm => (base A b).map fun v => (v.add A.t .x (num (imm.setWidth 64 <<< mw.scale)), none)
  | .unscaledOff b imm => (base A b).map fun v => (v.add A.t .x (num (imm.signExtend 64)), none)
  | .preIdx b imm => (base A b).map fun v => (v.add A.t .x (num (imm.signExtend 64)), some (b, v.add A.t .x (num (imm.signExtend 64))))
  | .postIdx b imm => (base A b).map fun v => (v, some (b, v.add A.t .x (num (imm.signExtend 64))))
  | .regOff b x e sc => (base A b).map fun v => (v.add A.t .x (extV (rdV A x) e (if sc then mw.scale else 0)), none)

def pairV (A : St) (w : Width) : PairAddrMode → Option (V × Option (Reg × V))
  | .off b imm => (base A b).map fun v => (v.add A.t .x (num (imm.signExtend 64 <<< (match w with | .w => 2 | .x => 3))), none)
  | .preIdx b imm => (base A b).map fun v => (v.add A.t .x (num (imm.signExtend 64 <<< (match w with | .w => 2 | .x => 3))),
      some (b, v.add A.t .x (num (imm.signExtend 64 <<< (match w with | .w => 2 | .x => 3)))))
  | .postIdx b imm => (base A b).map fun v => (v, some (b, v.add A.t .x (num (imm.signExtend 64 <<< (match w with | .w => 2 | .x => 3)))))

def WbOk (E : Env) : Option (Reg × V) → Option (Reg × BitVec 64) → Prop
  | none, none => True
  | some (b, x), some (c, v) => b = c ∧ x.Has E v
  | _, _ => False

theorem addrV_ok {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A : St} {s : State} (h : Good D E W R A s) {mw : MemWidth} {m : AddrMode} {v : V} {wb : Option (Reg × V)}
    (ha : addrV A mw m = some (v, wb)) : ∃ e wb', evalAddr s mw m = .ok (e, wb') ∧ v.Has E e ∧ WbOk E wb wb' := by
  cases m <;> simp only [addrV, Option.map_eq_some_iff] at ha <;> obtain ⟨x, h1, h2⟩ := ha <;> cases h2 <;> obtain ⟨h3, h4⟩ := base_ok h h1 <;>
    unfold evalAddr <;> simp only [Bool.true_and, h4, Bool.false_eq_true, ite_false]
  · exact ⟨_, _, rfl, add_ok h.env h3 (num_has E _) .x, trivial⟩
  · exact ⟨_, _, rfl, add_ok h.env h3 (num_has E _) .x, trivial⟩
  · exact ⟨_, _, rfl, add_ok h.env h3 (num_has E _) .x, rfl, add_ok h.env h3 (num_has E _) .x⟩
  · exact ⟨_, _, rfl, h3, rfl, add_ok h.env h3 (num_has E _) .x⟩
  · refine ⟨_, _, rfl, add_ok h.env h3 ?_ .x, trivial⟩
    rw [Ub.readX_eq]
    exact extV_ok (rdV_ok h _) _ _

theorem pairV_ok {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A : St} {s : State} (h : Good D E W R A s) {w : Width} {m : PairAddrMode} {v : V} {wb : Option (Reg × V)}
    (ha : pairV A w m = some (v, wb)) : ∃ e wb', evalPairAddr s w m = .ok (e, wb') ∧ v.Has E e ∧ WbOk E wb wb' := by
  cases m <;> simp only [pairV, Option.map_eq_some_iff] at ha <;> obtain ⟨x, h1, h2⟩ := ha <;> cases h2 <;> obtain ⟨h3, h4⟩ := base_ok h h1 <;>
    unfold evalPairAddr <;> simp only [h4, Bool.false_eq_true, ite_false]
  · exact ⟨_, _, rfl, add_ok h.env h3 (num_has E _) .x, trivial⟩
  · exact ⟨_, _, rfl, add_ok h.env h3 (num_has E _) .x, rfl, add_ok h.env h3 (num_has E _) .x⟩
  · exact ⟨_, _, rfl, h3, rfl, add_ok h.env h3 (num_has E _) .x⟩

def St.wb (A : St) : Option (Reg × V) → Option St
  | none => some A
  | some (b, v) => A.setS b v

theorem wb_good {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A B : St} {s : State} (h : Good D E W R A s) {a : Option (Reg × V)} {b : Option (Reg × BitVec 64)}
    (hw : WbOk E a b) (hb : A.wb a = some B) (hr : ∀ p, a = some p → ∀ i, R p.1.toNat i) : Good D E W R B (applyWb s b) ∧ B.t = A.t ∧ B.cells = A.cells := by
  cases a with
  | none => cases b with
    | none => cases hb; exact ⟨h, rfl, rfl⟩
    | some _ => exact hw.elim
  | some a => cases b with
    | none => exact hw.elim
    | some b =>
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      obtain ⟨h1, h2⟩ := hw
      have h1 : a1 = b1 := h1
      subst h1
      refine ⟨setS_good h h2 hb (hr _ rfl), ?_⟩
      unfold St.wb St.setS at hb
      simp only [] at hb
      split at hb
      · rw [Option.map_eq_some_iff] at hb
        obtain ⟨_, _, rfl⟩ := hb
        exact ⟨rfl, rfl⟩
      · cases hb
        unfold St.setR
        split <;> exact ⟨rfl, rfl⟩

def aliasV (rt : Reg) : Option (Reg × V) → Bool
  | none => false
  | some (b, _) => b != Reg.sp && rt == b

theorem alias_ok {E : Env} {rt : Reg} {a : Option (Reg × V)} {b : Option (Reg × BitVec 64)} (hw : WbOk E a b) : wbHasAlias rt b = aliasV rt a := by
  cases a with
  | none => cases b with
    | none => rfl
    | some _ => exact hw.elim
  | some a => cases b with
    | none => exact hw.elim
    | some b =>
      obtain ⟨a1, a2⟩ := a
      obtain ⟨b1, b2⟩ := b
      have h1 : a1 = b1 := hw.1
      subst h1
      rfl

def half (t : Int) (c : Cell) : V := if c.h then (match c.v.known with | some u => (num (u >>> 32)).low t | none => .junk) else c.v.low t

def V.clean : V → Bool
  | .old _ | .lin false _ _ _ _ => true
  | _ => false

theorem clean_eq {E : Env} {x : V} (h : x.clean = true) {u v : BitVec 64} (hu : x.Has E u) (hv : x.Has E v) : u = v := by
  cases x with
  | junk => cases h
  | old r => exact Eq.trans hu (Eq.symm hv)
  | lin d a b c z =>
    cases d with
    | true => cases h
    | false =>
      have hu : (18446744073709551616 : Int) ∣ E.val a b c z - u.toNat := hu
      have hv : (18446744073709551616 : Int) ∣ E.val a b c z - v.toNat := hv
      apply BitVec.eq_of_toNat_eq
      have := u.isLt
      have := v.isLt
      omega

def cellAt (A : St) (o : Int) : Option Cell := A.cells.find? fun c => decide (c.off = o)

theorem cellAt_ok {A : St} {o : Int} {c : Cell} (h : cellAt A o = some c) : c ∈ A.cells ∧ c.off = o := by
  unfold cellAt at h
  have k := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true k⟩

def Cell.held (t : Int) (c : Cell) : Bool := decide (c.n ≤ 7 ∧ (c.n : Int) ≤ t)

theorem held_wr {D : Nat} {E : Env} {W : BitVec 64 → Prop} {t : Int} {s : State} {c : Cell} (hE : E.Ok D t) (q : Sits D E W s c) (h : c.held t = true) :
    ∀ i : Nat, i < 4 → W (E.pl (c.off + i)) := by
  obtain ⟨h1, h2⟩ := of_decide_eq_true h
  exact q.wr h1 (by have := count_le hE; omega)

def frameV (A : St) (o : Int) : MemWidth → Option V
  | .w => (cellAt A o).bind fun c => if c.held A.t then some (half A.t c) else none
  | .x => match cellAt A o, cellAt A (o + 4) with
    | some c, some c' => if (c.held A.t && c'.held A.t) = false then none else some (if c.h = false ∧ c'.h = true ∧ c.v = c'.v ∧ c.v.clean = true then c.v else .junk)
    | _, _ => none
  | _ => none

def loadV (A : St) (v : V) (mw : MemWidth) : Option V :=
  match v with
  | .lin false a b c z =>
    if a = 0 ∧ b = 0 ∧ c = 1 ∧ z < 0 then frameV A z mw
    else if (a = 0 ∨ a = 8) ∧ b = 0 ∧ c = 1 ∧ 0 ≤ z ∧ z % 8 = 0 ∧ z / 8 + 8 ≤ A.t ∧ mw = .w then some .junk
    else none
  | _ => none

theorem pl_fr {E : Env} {D : Nat} {o : Int} (h1 : -(D : Int) ≤ o) (h2 : o < 0) : Fr D E.s0 (E.pl o) := ⟨o, h1, h2, rfl⟩

theorem sits_read {D : Nat} {E : Env} {W : BitVec 64 → Prop} {t : Int} {s : State} {c : Cell} (hE : E.Ok D t) (q : Sits D E W s c) :
    ∃ y, readMem s .w (E.pl c.off) = some y ∧ (half t c).Has E y := by
  obtain ⟨u, h1, h2⟩ := q.val
  unfold half
  cases hc : c.h with
  | false =>
    rw [hc] at h2
    refine ⟨_, Ub.readMem_back s .w _ u (fun i hi => by rw [pl_add]; exact h2 i hi), ?_⟩
    simp only [Bool.false_eq_true, ite_false]
    exact low_ok hE h1
  | true =>
    rw [hc] at h2
    refine ⟨_, Ub.readMem_back s .w _ (u >>> 32) (fun i hi => by rw [pl_add, byte_hi]; exact h2 i hi), ?_⟩
    simp only [ite_true]
    split
    · next v hv =>
      rw [known_ok hv h1]
      exact low_ok hE (num_has E _)
    · trivial

theorem frameV_ok {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A : St} {s : State} (h : Good D E W R A s) {o : Int} {mw : MemWidth} {x : V} (hx : frameV A o mw = some x) :
    (∃ y, readMem s mw (E.pl o) = some y ∧ x.Has E y) ∧ ∀ i : Nat, i < mw.bytes → Fr D E.s0 (E.pl o + BitVec.ofNat 64 i) ∧ W (E.pl o + BitVec.ofNat 64 i) := by
  cases mw with
  | b => cases hx
  | h => cases hx
  | w =>
    simp only [frameV, Option.bind_eq_some_iff] at hx
    obtain ⟨c, h1, hx⟩ := hx
    split at hx
    case isFalse => cases hx
    next hh =>
    cases hx
    obtain ⟨h2, rfl⟩ := cellAt_ok h1
    have q := h.cell c h2
    refine ⟨sits_read h.env q, fun i hi => ?_⟩
    have hi : i < 4 := hi
    have := q.lo
    have := q.hi
    rw [pl_add]
    exact ⟨pl_fr (by omega) (by omega), held_wr h.env q hh i hi⟩
  | x =>
    simp only [frameV] at hx
    split at hx
    · next c c' h1 h2 =>
      split at hx
      · cases hx
      next hh =>
      rw [Bool.not_eq_false, Bool.and_eq_true] at hh
      cases hx
      obtain ⟨h3, h4⟩ := cellAt_ok h1
      obtain ⟨h5, h6⟩ := cellAt_ok h2
      have q := h.cell c h3
      have q' := h.cell c' h5
      have l1 := q.lo
      have l2 := q'.lo
      have u1 := q.hi
      have u2 := q'.hi
      have hall : ∀ i : Nat, i < 8 → Fr D E.s0 (E.pl o + BitVec.ofNat 64 i) ∧ W (E.pl o + BitVec.ofNat 64 i) := by
        intro i hi
        rw [pl_add]
        refine ⟨pl_fr (by omega) (by omega), ?_⟩
        by_cases hk : i < 4
        · have := held_wr h.env q hh.1 i hk
          rw [h4] at this
          exact this
        · have := held_wr h.env q' hh.2 (i - 4) (by omega)
          rw [h6, show o + 4 + ((i - 4 : Nat) : Int) = o + (i : Int) by omega] at this
          exact this
      refine ⟨?_, hall⟩
      split
      · next e =>
        obtain ⟨e1, e2, e3, e4⟩ := e
        obtain ⟨u, k1, k2⟩ := q.val
        obtain ⟨u', k3, k4⟩ := q'.val
        rw [← e3] at k3
        have := clean_eq e4 k1 k3
        subst this
        rw [e1, h4] at k2
        rw [e2, h6] at k4
        refine ⟨u, Ub.readMem_back s .x _ u (fun i hi => ?_), k1⟩
        have hi : i < 8 := hi
        rw [pl_add]
        by_cases hk : i < 4
        · exact k2 i hk
        · have := k4 (i - 4) (by omega)
          rw [show o + 4 + ((i - 4 : Nat) : Int) = o + (i : Int) by omega] at this
          rw [this]
          simp only [ite_true]
          rw [show 4 + (i - 4) = i by omega]
      · obtain ⟨y, hy⟩ := read_some (s := s) (mw := .x) (a := E.pl o) (fun i hi => h.map _ (hall i hi).1)
        exact ⟨y, hy, trivial⟩
    · cases hx

theorem arg_far {E : Env} {D : Nat} {t : Int} (hE : E.Ok D t) {a : BitVec 64} (h : Arg E.s0 a) : ¬ Fr D E.s0 a := by
  intro hf
  obtain ⟨j, i, h1, h2, rfl⟩ := h
  obtain ⟨o, h3, h4, h5⟩ := hf
  have h6 := hE.top
  have h7 := hE.room
  have h8 := s_lt E
  have e : E.n = (countOf E.s0 : Int) := rfl
  have e2 : E.S = (E.s0.sp.toNat : Int) := rfl
  have e3 : spOf E.s0 = (E.s0.sp.toNat : Int) := rfl
  have h9 := congrArg BitVec.toNat h5
  rw [BitVec.toNat_add, BitVec.toNat_ofInt, BitVec.toNat_ofNat] at h9
  omega

theorem loadV_ok {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A : St} {s : State} (hL : Lent E.s0) (h : Good D E W R A s) {v x : V} {mw : MemWidth} {e : BitVec 64}
    (hx : loadV A v mw = some x) (hv : v.Has E e) :
    (∃ y, readMem s mw e = some y ∧ x.Has E y) ∧ ∀ a, (Acc.mk false e mw.bytes none).Has a → Arg E.s0 a ∨ Fr D E.s0 a ∧ W a := by
  unfold loadV at hx
  split at hx
  · next a b c z =>
    split at hx
    · next k =>
      obtain ⟨rfl, rfl, rfl, _⟩ := k
      have := pl_has hv
      subst this
      obtain ⟨h1, h2⟩ := frameV_ok h hx
      refine ⟨h1, fun a ha => ?_⟩
      obtain ⟨i, hi, rfl⟩ := ha
      exact .inr (h2 i hi)
    · split at hx
      · next k =>
        obtain ⟨ha, rfl, rfl, h1, h2, h3, rfl⟩ := k
        cases hx
        have hall : ∀ i : Nat, i < 4 → Arg E.s0 (e + BitVec.ofNat 64 i) := by
          intro i hi
          have hj := h.env.j
          have hk := h.env.k
          have hn := h.env.n
          have e1 : E.n = (countOf E.s0 : Int) := rfl
          have e2 : E.S = (E.s0.sp.toNat : Int) := rfl
          have hv : (18446744073709551616 : Int) ∣ E.val a 0 1 z - e.toNat := hv
          unfold Env.val at hv
          have := e.isLt
          rcases ha with rfl | rfl
          · refine ⟨(z / 8).toNat, i, by omega, hi, ?_⟩
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
            omega
          · refine ⟨(E.J + z / 8).toNat, i, by omega, hi, ?_⟩
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
            omega
        obtain ⟨y, hy⟩ := read_some (s := s) (mw := .w) (a := e) (fun i hi => by
          rw [h.mem _ (arg_far h.env (hall i hi))]
          exact hL _ (hall i hi))
        refine ⟨⟨y, hy, trivial⟩, fun a ha => ?_⟩
        obtain ⟨i, hi, rfl⟩ := ha
        exact .inl (hall i hi)
      · cases hx
  · cases hx

def St.put (A : St) (o : Int) (mw : MemWidth) (x : V) (n : Nat) : St :=
  match mw with
  | .x => { A with cells := ⟨o, x, false, n⟩ :: ⟨o + 4, x, true, if n = 0 then 0 else 8⟩ :: A.cells.filter fun c => decide (c.off ≠ o ∧ c.off ≠ o + 4) }
  | _ => { A with cells := ⟨o, x, false, n⟩ :: A.cells.filter fun c => decide (c.off ≠ o) }

theorem write_v (s : State) (mw : MemWidth) (a v : BitVec 64) : (writeMem s mw a v).vregs = s.vregs := by
  have h1 (s : State) (a : BitVec 64) (v : BitVec 8) : (s.writeByte a v).vregs = s.vregs := rfl
  cases mw <;> simp only [writeMem, State.writeU8, State.writeU16, State.writeU32, State.writeU64, h1]

theorem put_good {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A : St} {s : State} (h : Good D E W R A s) {o : Int} {mw : MemWidth} {x : V} {u : BitVec 64} (hx : x.Has E u)
    {n : Nat} {P : Nat → Prop} (hn : Knows E.n n P) (hm : mw = .w ∨ mw = .x) (h1 : -(D : Int) ≤ o) (h2 : o + mw.bytes ≤ 0) (h3 : o % 4 = 0) :
    Good D E (Put W P (E.pl o) mw.bytes) R (A.put o mw x n) (writeMem s mw (E.pl o) u) ∧ (∀ i : Nat, i < mw.bytes → Fr D E.s0 (E.pl o + BitVec.ofNat 64 i)) ∧
      checkMapped s (E.pl o) mw.bytes = true := by
  have hb : 4 ≤ mw.bytes ∧ mw.bytes ≤ 8 := by rcases hm with rfl | rfl <;> decide
  have hfr : ∀ i : Nat, i < mw.bytes → Fr D E.s0 (E.pl o + BitVec.ofNat 64 i) := by
    intro i hi
    rw [pl_add]
    exact pl_fr (by omega) (by omega)
  have hmap : ∀ i : Nat, i < mw.bytes → (s.mem (E.pl o + BitVec.ofNat 64 i)).isSome = true := fun i hi => h.map _ (hfr i hi)
  have hr := writeMem_rest s mw (E.pl o) u
  have hmem := writeMem_all s mw (E.pl o) u
  have hroom := h.env.room
  have hs := s_lt E
  have near (i : Nat) (hi : i < mw.bytes) : (writeMem s mw (E.pl o) u).mem (E.pl (o + i)) = some (byteOf u i) := by
    have := pl_near h.env (o := o + i) (p := o) (by omega) (by omega) h1 (by omega)
    have e : (E.pl (o + i) - E.pl o).toNat = i := by omega
    rw [hmem, Ub.wr_near (by omega), e]
  have old (c : Cell) (hc : c ∈ A.cells) (hn : c.off + 4 ≤ o ∨ o + mw.bytes ≤ c.off) : Sits D E (Put W P (E.pl o) mw.bytes) (writeMem s mw (E.pl o) u) c := by
    have q := h.cell c hc
    have l1 := q.lo
    have l2 := q.hi
    refine ⟨q.lo, q.hi, q.al, ?_, fun k1 k2 i hi => .inr ⟨q.wr k1 k2 i hi, ?_⟩⟩
    · obtain ⟨y, k1, k2⟩ := q.val
      refine ⟨y, k1, fun i hi => ?_⟩
      have := pl_near h.env (o := c.off + i) (p := o) (by omega) (by omega) h1 (by omega)
      rw [hmem, Ub.wr_far (by omega)]
      exact k2 i hi
    · rintro ⟨j, hj, e⟩
      have a1 := pl_near h.env (o := c.off + i) (p := o) (by omega) (by omega) h1 (by omega)
      have a2 := pl_near h.env (o := o + j) (p := o) (by omega) (by omega) h1 (by omega)
      rw [pl_add] at e
      rw [e] at a1
      omega
  have fresh (i : Nat) (hi : i < mw.bytes) (hp : P i) : Put W P (E.pl o) mw.bytes (E.pl (o + i)) := .inl ⟨i, hi, (pl_add E o i).symm, hp⟩
  refine ⟨⟨?_, fun r hr' => ?_, ?_, fun c hc => ?_, ?_, fun a ha => ?_, fun a ha => ?_, ?_, ?_, h.zr⟩, hfr, mapped_ok s _ _ hmap⟩
  · unfold St.put
    split <;> exact h.env
  · rw [hr.2.2.2]
    unfold St.put
    split <;> exact h.x r hr'
  · rw [hr.2.1]
    unfold St.put
    split <;> exact h.sp
  · rcases hm with rfl | rfl
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨h1, h2, h3, ⟨u, hx, fun i hi => near i hi⟩, fun k1 k2 i hi => fresh i hi (hn.low k1 k2 i hi)⟩
      · obtain ⟨k1, k2⟩ := List.mem_filter.mp hc
        have k2 := of_decide_eq_true k2
        have := (h.cell c k1).al
        exact old c k1 (by show _ ∨ o + 4 ≤ _; omega)
    · have h2 : o + 8 ≤ 0 := h2
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ⟨h1, by show o + 4 ≤ 0; omega, h3, ⟨u, hx, fun i hi => near i (Nat.lt_of_lt_of_le hi (by decide))⟩,
          fun k1 k2 i hi => fresh i (Nat.lt_of_lt_of_le hi (by decide)) (hn.low k1 k2 i hi)⟩
      · rcases List.mem_cons.mp hc with rfl | hc
        · refine ⟨by show _ ≤ o + 4; omega, by show o + 4 + 4 ≤ 0; omega, by show (o + 4) % 4 = 0; omega, ⟨u, hx, fun i hi => ?_⟩, fun k1 _ i hi => ?_⟩
          · have := near (4 + i) (by show 4 + i < 8; omega)
            show _ = some (byteOf u (4 + i))
            rw [← this]
            show (writeMem s .x (E.pl o) u).mem (E.pl (o + 4 + i)) = _
            rw [show o + 4 + (i : Int) = o + ((4 + i : Nat) : Int) by omega]
          · have k1 : (if n = 0 then 0 else 8) ≤ 7 := k1
            have e : n = 0 := by
              split at k1
              · assumption
              · omega
            have := fresh (4 + i) (by show 4 + i < 8; omega) (hn.full e (4 + i) (by omega))
            show Put W P _ _ (E.pl (o + 4 + i))
            rw [show o + 4 + (i : Int) = o + ((4 + i : Nat) : Int) by omega]
            exact this
        · obtain ⟨k1, k2⟩ := List.mem_filter.mp hc
          have k2 := of_decide_eq_true k2
          have := (h.cell c k1).al
          exact old c k1 (by show _ ∨ o + 8 ≤ _; omega)
  · rw [hr.2.2.1]
    unfold St.put
    split <;> exact h.fl
  · rw [hmem, ← h.mem a ha]
    apply Ub.wr_far
    apply Classical.byContradiction
    intro hk
    refine ha ?_
    rw [show a = E.pl o + BitVec.ofNat 64 (a - E.pl o).toNat from add_of_sub a (E.pl o)]
    exact hfr _ (by omega)
  · rw [hmem, wr_isSome hmap]
    exact h.map a ha
  · rw [write_v]
    exact h.vr
  · unfold St.put
    split <;> exact h.kn

def storeV (D : Nat) (A : St) (v : V) (mw : MemWidth) (x : V) (n : Nat) : Option St :=
  match isSp v with
  | some z => if (mw = .w ∨ mw = .x) ∧ -(D : Int) ≤ z ∧ z + mw.bytes ≤ 0 ∧ z % 4 = 0 then some (A.put z mw x n) else none
  | none => none

theorem isSp_ok {v : V} {z : Int} (h : isSp v = some z) : v = .lin false 0 0 1 z := by
  unfold isSp at h
  split at h
  · split at h
    · next e =>
      obtain ⟨rfl, rfl, rfl⟩ := e
      cases h
      rfl
    · cases h
  · cases h

theorem storeV_ok {D : Nat} {E : Env} {W : BitVec 64 → Prop} {R : Regs} {A B : St} {s : State} (h : Good D E W R A s) {v x : V} {mw : MemWidth} {e u : BitVec 64}
    {n : Nat} {P : Nat → Prop} (hn : Knows E.n n P) (hb : storeV D A v mw x n = some B) (hv : v.Has E e) (hx : x.Has E u) :
    Good D E (Put W P e mw.bytes) R B (writeMem s mw e u) ∧ (∀ i : Nat, i < mw.bytes → Fr D E.s0 (e + BitVec.ofNat 64 i)) ∧ checkMapped s e mw.bytes = true ∧ B.t = A.t := by
  unfold storeV at hb
  split at hb
  · next z hz =>
    split at hb
    · next k =>
      cases hb
      have := isSp_ok hz
      subst this
      have := pl_has hv
      subst this
      obtain ⟨h1, h2, h3⟩ := put_good h hx hn k.1 k.2.1 k.2.2.1 k.2.2.2
      exact ⟨h1, h2, h3, by unfold St.put; split <;> rfl⟩
    · cases hb
  · cases hb

end A64Safe.Var

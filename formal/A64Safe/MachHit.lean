import A64Safe.MachGo

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe.Mach

open A64 A64Run

abbrev Touch := BitVec 64 × Nat × Bool

def oneAt (n : Nat) (st : Bool) : Except FaultKind (BitVec 64 × Option (Reg × BitVec 64)) → List Touch
  | .ok (a, _) => [(a, n, st)]
  | .error _ => []

def twoAt (n : Nat) (st : Bool) : Except FaultKind (BitVec 64 × Option (Reg × BitVec 64)) → List Touch
  | .ok (a, _) => [(a, n, st), (a + BitVec.ofNat 64 n, n, st)]
  | .error _ => []

def touchesI (s : State) : Instr → List Touch
  | .ldr mw _ a | .ldrs mw _ _ a => oneAt mw.bytes false (evalAddr s mw a)
  | .str mw _ a => oneAt mw.bytes true (evalAddr s mw a)
  | .ldp wd _ _ a => twoAt (pairMw wd).bytes false (evalPairAddr s wd a)
  | .stp wd _ _ a => twoAt (pairMw wd).bytes true (evalPairAddr s wd a)
  | .ldrLit wd _ k => [(s.pc + (k.signExtend 64 <<< 2), (pairMw wd).bytes, false)]
  | .ldrswLit _ k => [(s.pc + (k.signExtend 64 <<< 2), 4, false)]
  | .ldar mw _ rn | .ldaxr mw _ rn => [(s.readGprSp rn .x, mw.bytes, false)]
  | .stlr mw _ rn | .stlxr mw _ _ rn | .lse _ mw _ _ _ rn | .cas mw _ _ _ rn => [(s.readGprSp rn .x, mw.bytes, true)]
  | _ => []

def touchesD (s : State) : DM → List Touch
  | .ldr _ a => oneAt 8 false (evalAddr s .x a)
  | .str _ a => oneAt 8 true (evalAddr s .x a)
  | .ldp _ _ a => twoAt 8 false (evalPairAddr s .x a)
  | .stp _ _ a => twoAt 8 true (evalPairAddr s .x a)

def touchesV (s : State) : V → List Touch
  | .st rs q rn o => (quads (s.readGprSp rn .x + o) (rs.flatMap fun r => halves q (vreg s r))).map fun w => (w.1, 8, true)
  | .ldq _ rn o => [(s.readGprSp rn .x + o, 8, false), (s.readGprSp rn .x + o + 8#64, 8, false)]
  | _ => []

def touches (s : State) (w : BitVec 32) : List Touch :=
  match decode w with
  | some i => touchesI s i
  | none => match decodeDM w with
    | some d => touchesD s d
    | none => match decodeV w with
      | some v => touchesV s v
      | none => []

inductive Kind where
  | outside (areas : List (Nat × Nat))
  | div0
  | minus
  | shift
  | trap
  | jumps (code : List (Nat × Nat))
  | falls (stop : Nat)
  | asks (r : Nat) (allowed : List Nat)
  | enters
  deriving Repr

def within (l : List (Nat × Nat)) (a n : Nat) : Bool := l.any fun p => Nat.ble p.1 a && Nat.ble (a + n) (p.1 + p.2)

def leaves (s : State) : Instr → Option (BitVec 64)
  | .ret rn | .br rn | .blr rn => some (s.readGpr rn .x)
  | _ => none

def isJump : Instr → Bool
  | .ret _ | .br _ | .b _ | .brk _ | .udf _ => true
  | _ => false

def Kind.holds (s : State) (w : BitVec 32) : Kind → Bool
  | .outside l => (touches s w).any fun t => !within l t.1.toNat t.2.1
  | .div0 => match decode w with
    | some (.udiv wd _ _ rm) | some (.sdiv wd _ _ rm) => Nat.beq (s.readGpr rm wd).toNat 0
    | _ => false
  | .minus => match decode w with
    | some (.sdiv wd _ rn rm) => Nat.beq (s.readGpr rn wd).toNat (2 ^ (wd.bits - 1)) && Nat.beq (s.readGpr rm wd).toNat (2 ^ wd.bits - 1)
    | _ => false
  | .shift => match decode w with
    | some (.shiftReg _ wd _ _ rm) => Nat.ble wd.bits (s.readGpr rm wd).toNat
    | _ => false
  | .trap => match decode w with
    | some (.brk _) => true
    | some (.udf _) => true
    | _ => false
  | .jumps l => match (decode w).bind (leaves s) with
    | some a => !within l a.toNat 4
    | none => false
  | .falls e => Nat.beq (s.pc.toNat + 4) e && match decode w with
    | some i => !isJump i
    | none => true
  | .asks r l => !l.contains (gpr s r).toNat
  | .enters => true

def Reaches (s : State) (k : Kind) (pc : Nat) : Prop :=
  ∃ i t w, runN i s = some t ∧ t.pc.toNat = pc ∧ t.readU32 t.pc = some w ∧ k.holds t w = true

def isBad (K : Part) (q : Unsaid) (k : Kind) (pc : Nat) : Option C → Bool
  | none => false
  | some c => match fetch K c.pc with
    | none => false
    | some n => Nat.beq (c.pc % 2 ^ 64) pc && k.holds (abs K q c) (BitVec.ofNat 32 n)

theorem reaches_of {K : Part} {q : Unsaid} {c : C} {k : Kind} {pc : Nat} (i : Nat) (h : isBad K q k pc (go K q i c) = true) : Reaches (abs K q c) k pc := by
  unfold isBad at h
  split at h
  · cases h
  · rename_i t ht
    split at h
    · cases h
    · rename_i n hn
      rw [Bool.and_eq_true, Nat.beq_eq] at h
      refine ⟨i, abs K q t, BitVec.ofNat 32 n, go_ok i ht, ?_, (fetch_ok hn).2, h.2⟩
      show (BitVec.ofNat 64 t.pc).toNat = pc
      rw [BitVec.toNat_ofNat]
      exact h.1

def same (a b : C) : Bool :=
  Nat.beq a.pc b.pc && Nat.beq a.sp b.sp && Nat.beq a.r b.r && Nat.beq a.v b.v && Nat.beq a.f b.f && parts a.m b.m
where
  parts : List Part → List Part → Bool
    | [], [] => true
    | p :: l, q :: m => Nat.beq p.start q.start && Nat.beq p.size q.size && Nat.beq p.img q.img && parts l m
    | _, _ => false

theorem parts_eq : ∀ l m, same.parts l m = true → l = m
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | ⟨a, b, c⟩ :: l, ⟨a', b', c'⟩ :: m, h => by
    unfold same.parts at h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    dsimp only at h1 h2 h3
    rw [h1, h2, h3, parts_eq l m h4]

theorem same_eq {a b : C} (h : same a b = true) : a = b := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b
  unfold same at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, h4, h5, parts_eq _ _ h6]

def Never (s : State) : Prop := ∀ k, ∃ t u, runN k s = some t ∧ next1 t = some u

theorem runN_add (i j : Nat) : ∀ s : State, runN (i + j) s = (runN i s).bind (runN j) := by
  induction i with
  | zero => intro s; rw [Nat.zero_add]; rfl
  | succ i ih =>
    intro s
    rw [show i + 1 + j = (i + j) + 1 by omega]
    show (next1 s).bind (runN (i + j)) = ((next1 s).bind (runN i)).bind (runN j)
    cases next1 s with
    | none => rfl
    | some t => exact ih t

theorem never_of_all {s : State} (h : ∀ k, (runN k s).isSome = true) : Never s := by
  intro k
  have h1 := h k
  have h2 := h (k + 1)
  rw [runN_add k 1] at h2
  cases hk : runN k s with
  | none => rw [hk] at h1; cases h1
  | some t =>
    rw [hk] at h2
    cases hn : next1 t with
    | none =>
      have h3 : ((next1 t).bind (runN 0)).isSome = true := h2
      rw [hn] at h3
      cases h3
    | some u => exact ⟨t, u, rfl, hn⟩

def isRound (K : Part) (q : Unsaid) (p : Nat) : Option C → Bool
  | none => false
  | some c => match go K q (p + 1) c with
    | none => false
    | some d => same c d

theorem never_of {K : Part} {q : Unsaid} {c : C} (i p : Nat) (h : isRound K q p (go K q i c) = true) : Never (abs K q c) := by
  unfold isRound at h
  split at h
  · cases h
  · rename_i t ht
    split at h
    · cases h
    · rename_i d hd
      have hr := go_ok (p + 1) hd
      rw [← same_eq h] at hr
      have hi := go_ok i ht
      have rounds : ∀ n, runN (i + n * (p + 1)) (abs K q c) = some (abs K q t) := by
        intro n
        induction n with
        | zero => rw [Nat.zero_mul, Nat.add_zero]; exact hi
        | succ n ih => rw [show i + (n + 1) * (p + 1) = (i + n * (p + 1)) + (p + 1) by rw [Nat.succ_mul]; omega, runN_add, ih]; exact hr
      refine never_of_all fun k => ?_
      have h1 := rounds k
      have h2 : k ≤ i + k * (p + 1) := by rw [Nat.mul_succ]; omega
      obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h2
      rw [he, runN_add] at h1
      cases hk : runN k (abs K q c) with
      | none => rw [hk] at h1; cases h1
      | some _ => rfl

inductive Seen where
  | reg (bits : Nat)
  | vec (bits : Nat)
  | mem (a n : Nat)
  deriving Repr

def seen (t : State) : Seen → List Nat
  | .reg n => [(gpr t 0).toNat % 2 ^ n]
  | .vec n => [(t.vregs 0).toNat % 2 ^ n]
  | .mem a n => (List.range n).map fun i => match t.mem (BitVec.ofNat 64 (a + i)) with | some b => b.toNat | none => 256

def Unsure (mk : Nat → State) (stop : Nat) (o : Seen) : Prop :=
  ∃ g h i j t u, runN i (mk g) = some t ∧ runN j (mk h) = some u ∧ t.pc.toNat = stop ∧ u.pc.toNat = stop ∧ seen t o ≠ seen u o

def natsNe : List Nat → List Nat → Bool
  | a :: l, b :: m => !Nat.beq a b || natsNe l m
  | _, _ => false

theorem natsNe_ne : ∀ l m, natsNe l m = true → l ≠ m
  | [], _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: l, b :: m, h => by
    unfold natsNe at h
    intro e
    injection e with e1 e2
    rw [e1, Nat.beq_refl, Bool.not_true, Bool.false_or] at h
    exact natsNe_ne l m h e2

def parted (K : Part) (q : Unsaid) (stop : Nat) (o : Seen) : Option C → Option C → Bool
  | some a, some b => Nat.beq (a.pc % 2 ^ 64) stop && Nat.beq (b.pc % 2 ^ 64) stop && natsNe (seen (abs K q a) o) (seen (abs K q b) o)
  | _, _ => false

theorem unsure_of {K : Part} {q : Unsaid} {mk : Nat → C} {stop : Nat} {o : Seen} (g h i j : Nat) (e : parted K q stop o (go K q i (mk g)) (go K q j (mk h)) = true) :
    Unsure (fun g => abs K q (mk g)) stop o := by
  unfold parted at e
  split at e
  · rename_i a b ha hb
    rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at e
    refine ⟨g, h, i, j, abs K q a, abs K q b, go_ok i ha, go_ok j hb, ?_, ?_, natsNe_ne _ _ e.2⟩
    · show (BitVec.ofNat 64 a.pc).toNat = stop
      rw [BitVec.toNat_ofNat]
      exact e.1.1
    · show (BitVec.ofNat 64 b.pc).toNat = stop
      rw [BitVec.toNat_ofNat]
      exact e.1.2
  · cases e

def join (n : Nat) : List Nat → Nat
  | [] => 0
  | x :: l => x % 2 ^ n + (join n l) <<< n

def start (pc sp : Nat) (xs ds : List Nat) (m : List Part) : C := ⟨pc, sp, join 64 xs, join 128 ds, 0, m⟩

end A64Safe.Mach

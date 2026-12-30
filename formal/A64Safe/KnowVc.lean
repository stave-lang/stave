import A64Run.OutSound

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Safe

open A64 A64Run

abbrev Bufs := List (BitVec 64 × Nat)

def InBufs (k : Nat) (a : BitVec 64) : Bufs → Prop
  | [] => False
  | b :: t => (a - b.1).toNat + k ≤ b.2 ∨ InBufs k a t

def Covers (B : Bufs) (M : Mem) : Prop := ∀ b, b ∈ B → ∀ x : BitVec 64, (x - b.1).toNat < b.2 → (M x).isSome = true

abbrev Fields := List (BitVec 64 × BitVec 64)

def FieldsHold (F : Fields) (M : Mem) : Prop :=
  ∀ p, p ∈ F → dwordAt M p.1 = some p.2

def strOf (js : List (Nat × Nat)) (i : Nat) : Nat :=
  match js with
  | [] => 0
  | (k, j) :: t => match Nat.beq k i with
    | true => j
    | false => strOf t i

def sizeN (vs : List Got) (js : List (Nat × Nat)) : Size → Nat
  | .lit n => n
  | .arg i => (argAt vs i).num
  | .sarg i => (argAt vs i).pos
  | .str i => strOf js i
  | .ret => 0
  | .add a b => sizeN vs js a + sizeN vs js b
  | .mul a b => sizeN vs js a * sizeN vs js b
  | .sub a b => sizeN vs js a - sizeN vs js b
  | .min a b => Nat.min (sizeN vs js a) (sizeN vs js b)

def fitS (vs : List Got) : Size → Bool
  | .arg i | .sarg i => (argAt vs i).isVal
  | .add a b | .mul a b | .sub a b | .min a b => fitS vs a && fitS vs b
  | .str i => Nat.blt i soft
  | _ => true

def fitT (vs : List Got) : Test → Bool
  | .tt => true
  | .eq a b | .lt a b => fitS vs a && fitS vs b
  | .not t => fitT vs t
  | .and a b | .or a b => fitT vs a && fitT vs b

def zeroOff (p : Span) : Bool :=
  !(p.zero || p.till) || Nat.blt p.at_ soft && match p.off with
    | .lit 0 => true
    | _ => false

def lenN (vs : List Got) (js : List (Nat × Nat)) (p : Span) : Nat :=
  match p.till with
  | false => sizeN vs js p.size
  | true => Nat.min (sizeN vs js p.size) (strOf js (p.at_ + soft))

def fitP (vs : List Got) (p : Span) : Bool :=
  fitS vs p.off && fitS vs p.size && fitT vs p.when_ && zeroOff p && (match p.fill with | some f => fitS vs f | none => true)

def fitB (vs : List Got) : Back → Bool
  | .is _ s | .upTo _ s | .signed _ s | .inside _ s | .into _ s | .fresh s => fitS vs s
  | .between _ a b => fitS vs a && fitS vs b
  | _ => true

def fitD (D : Deal) (vs : List Got) : Bool :=
  fitB vs D.back && D.spans.all (fitP vs)

def TestP (vs : List Got) (js : List (Nat × Nat)) : Test → Prop
  | .tt => True
  | .eq a b => sizeN vs js a = sizeN vs js b
  | .lt a b => sizeN vs js a < sizeN vs js b
  | .not t => ¬ TestP vs js t
  | .and a b => TestP vs js a ∧ TestP vs js b
  | .or a b => TestP vs js a ∨ TestP vs js b

def WhenP (vs : List Got) (js : List (Nat × Nat)) (t : Test) (k : Prop) : Prop :=
  match t with
  | .tt => k
  | t => TestP vs js t → k

def NullP (b : Bool) (a : BitVec 64) (k : Prop) : Prop :=
  match b with
  | true => ¬ a = 0#64 → k
  | false => k

def offN (vs : List Got) (js : List (Nat × Nat)) (a : BitVec 64) : Size → BitVec 64
  | .lit 0 => a
  | s => a + BitVec.ofNat 64 (sizeN vs js s)

def AskP (vs : List Got) (js : List (Nat × Nat)) (p : Span) (k : BitVec 64 → Nat → Prop) : Prop :=
  match argAt vs p.at_ with
  | .val (.x a) => WhenP vs js p.when_ (NullP p.null a (0 < lenN vs js p → k (offN vs js a p.off) (lenN vs js p)))
  | .own _ _ => True
  | .val (.w _) => WhenP vs js p.when_ False

def ReadP (B : Bufs) (vs : List Got) (js : List (Nat × Nat)) : List Span → Prop
  | [] => True
  | p :: t => AskP vs js p (fun a n => InBufs n a B) ∧ ReadP B vs js t

def ClearP (vs : List Got) (js : List (Nat × Nat)) (ps : List Span) : List (Nat × Nat) → Prop
  | [] => True
  | (i, j) :: t => (match ps[i]?, ps[j]? with
    | some p, some q => match argAt vs p.at_, argAt vs q.at_ with
      | .val (.x _), .val (.x _) => AskP vs js p fun a n => AskP vs js q fun b m => m ≤ (a - b).toNat ∧ n ≤ (b - a).toNat
      | _, _ => True
    | _, _ => True) ∧ ClearP vs js ps t

abbrev Zeros := List (BitVec 64 × Nat)

def ZerosHold (Z : Zeros) (M : Mem) : Prop :=
  ∀ p, p ∈ Z → p.2 ≤ 2 ^ 64 ∧ (∀ x : BitVec 64, (x - p.1).toNat < p.2 → (M x).isSome = true) ∧
    (0 < p.2 → M (p.1 + BitVec.ofNat 64 (p.2 - 1)) = some 0#8)

def ZeroEq (a : BitVec 64) {w : Nat} (v : BitVec w) : Zeros → Prop
  | [] => True
  | p :: t => ((a - p.1).toNat + 1 = p.2 → v = 0#w) ∧ ZeroEq a v t

def LoadZeroP (Z : Zeros) (l : Pull) (a : BitVec 64) {w : Nat} (v : BitVec w) (k : Prop) : Prop :=
  match Z, l.mw with
  | [], _ => k
  | Z, .b => ZeroEq a v Z → k
  | _, _ => k

def OffZero (n : Nat) (a : BitVec 64) : Zeros → Prop
  | [] => True
  | z :: t => (0 < z.2 → n ≤ (z.1 + BitVec.ofNat 64 (z.2 - 1) - a).toNat) ∧ OffZero n a t

def StoreZeroP (Z : Zeros) (n : Nat) (a : BitVec 64) (k : Prop) : Prop :=
  match Z with
  | [] => k
  | Z => OffZero n a Z ∧ k

def InZeros (a : BitVec 64) : Zeros → Prop
  | [] => False
  | p :: t => (a - p.1).toNat < p.2 ∨ InZeros a t

def ToZero (a : BitVec 64) (j : Nat) : Zeros → Prop
  | [] => True
  | p :: t => ((a - p.1).toNat < p.2 → (a - p.1).toNat + j ≤ p.2) ∧ ToZero a j t

def StrsP (Z : Zeros) (vs : List Got) (is : List Nat) (js : List (Nat × Nat)) (k : List (Nat × Nat) → Prop) : Prop :=
  match is with
  | [] => k js
  | i :: t => match Nat.blt i soft with
    | true => match argAt vs i with
      | .val (.x a) => InZeros a Z ∧ ∀ j : Nat, 0 < j → ToZero a j Z → StrsP Z vs t ((i, j) :: js) k
      | .own _ _ => ∀ j : Nat, 0 < j → StrsP Z vs t ((i, j) :: js) k
      | .val (.w _) => False
    | false => match argAt vs (i - soft) with
      | .val (.x a) => ∀ j : Nat, 0 < j → ToZero a j Z → StrsP Z vs t ((i, j) :: js) k
      | _ => ∀ j : Nat, 0 < j → StrsP Z vs t ((i, j) :: js) k

def KeepP (vs : List Got) (js : List (Nat × Nat)) (F : Fields) (Z : Zeros) : List Span → Prop
  | [] => True
  | p :: t => (match p.wr with
    | true => AskP vs js p fun a n => KeepF a n F ∧ OffZero n a Z
    | false => True) ∧ KeepP vs js F Z t
where
  KeepF (a : BitVec 64) (n : Nat) : Fields → Prop
    | [] => True
    | f :: t => (8 ≤ (a - f.1).toNat ∧ n ≤ (f.1 - a).toNat) ∧ KeepF a n t

def TidyP (D : Deal) (vs : List Got) (js : List (Nat × Nat)) (F : Fields) (Z : Zeros) : Prop :=
  match F, Z with
  | [], [] => True
  | F, Z => match D.tidy with
    | true => KeepP vs js F Z D.spans
    | false => False

def SignedP (w : Width) (v n : Nat) (k : Prop) : Prop :=
  match w with
  | .w => (v = 4294967295 ∨ (v ≤ n ∧ v < 2147483648)) → k
  | .x => (v = 18446744073709551615 ∨ (v ≤ n ∧ v < 9223372036854775808)) → k

def BackP (vs : List Got) (js : List (Nat × Nat)) (v : BitVec 64) (k : Prop) : Back → Prop
  | .any => k
  | .same i => match argAt vs i with
    | .val (.x a) => v = a → k
    | .val (.w a) => v.setWidth 32 = a → k
    | .own _ _ => k
  | .is w s => (of64 w v).toNat = sizeN vs js s → k
  | .upTo w s => (of64 w v).toNat ≤ sizeN vs js s → k
  | .between w a b => ¬ (of64 w v).toNat < sizeN vs js a → (of64 w v).toNat ≤ sizeN vs js b → k
  | .signed w s => SignedP w (of64 w v).toNat (sizeN vs js s) k
  | .inside i s => match argAt vs i with
    | .val (.x a) => (v = 0#64 ∨ (v - a).toNat < sizeN vs js s) → k
    | _ => k
  | .into i s => match argAt vs i with
    | .val (.x a) => (v - a).toNat < sizeN vs js s → k
    | _ => k
  | .fresh _ => k

def FreeP (D : Deal) (vs : List Got) : Prop :=
  match D.frees with
  | none => True
  | some i => match argAt vs i with
    | .val (.x a) => a = 0#64
    | _ => False

def FieldEq (F : Fields) (a : BitVec 64) (v : BitVec 64) : Prop :=
  match F with
  | [] => True
  | p :: t => (a = p.1 → v = p.2) ∧ FieldEq t a v

theorem fieldEq_iff {a v : BitVec 64} : ∀ {F : Fields}, FieldEq F a v ↔ ∀ p, p ∈ F → a = p.1 → v = p.2
  | [] => ⟨fun _ p hp => (by cases hp), fun _ => True.intro⟩
  | q :: t => ⟨fun h p hp => (List.mem_cons.1 hp).elim (fun e => e ▸ h.1) (fieldEq_iff.1 h.2 p),
      fun h => ⟨h q List.mem_cons_self, fieldEq_iff.2 fun p hp => h p (List.mem_cons_of_mem _ hp)⟩⟩

def LoadFieldP (F : Fields) (l : Pull) (a : BitVec 64) {w : Width} (v : BitVec w.bits) (k : Prop) : Prop :=
  match F, l, w with
  | [], _, _ => k
  | _, ⟨.x, false, .x⟩, .x => FieldEq F a v → k
  | _, _, _ => k

def CellsP (B : Bufs) (F : Fields) (vs acc : List Got) (l : List (Nat × Nat × Width)) (k : List Got → Prop) : Prop :=
  match l with
  | [] => k acc
  | c :: t => match argAt vs c.1, c.2.2 with
    | .val (.x a), .w => InBufs 4 (a + BitVec.ofNat 64 c.2.1) B ∧ ∀ v : BitVec 32, CellsP B F vs (acc ++ [.val (.w v)]) t k
    | .val (.x a), .x => InBufs 8 (a + BitVec.ofNat 64 c.2.1) B ∧
        ∀ v : BitVec 64, LoadFieldP F ⟨.x, false, .x⟩ (a + BitVec.ofNat 64 c.2.1) (w := .x) v (CellsP B F vs (acc ++ [.val (.x v)]) t k)
    | _, _ => False

def DealP (B : Bufs) (F : Fields) (Z : Zeros) (D : Deal) (vs : List Got) (k : BitVec 64 → BitVec 64 → Prop) : Prop :=
  CellsP B F vs vs D.cells fun vs => match fitD D vs with
  | false => False
  | true => StrsP Z vs D.strs [] fun js =>
      ReadP B vs js D.spans ∧ ClearP vs js D.spans D.apart ∧ FreeP D vs ∧ TidyP D vs js F Z ∧
      match D.gone with
      | true => True
      | false => ∀ v d : BitVec 64, BackP vs js v (k v d) D.back

def strAt (M z : Mem) (vs : List Got) (i : Nat) : Option Nat :=
  match Nat.blt i soft with
  | true => (argAt vs i).str M z
  | false => some ((argAt vs (i - soft)).text M z 0#64)

theorem strAt_soft (M z : Mem) (vs : List Got) (i : Nat) : strAt M z vs (i + soft) = some ((argAt vs i).text M z 0#64) := by
  unfold strAt
  rw [show Nat.blt (i + soft) soft = false from Bool.eq_false_iff.2 fun h => absurd (Nat.le_of_ble_eq_true h) (by omega), Nat.add_sub_cancel]

theorem strAt_low {M z : Mem} {vs : List Got} {i : Nat} (h : Nat.blt i soft = true) : strAt M z vs i = (argAt vs i).str M z := by
  unfold strAt
  rw [h]

theorem sizeN_ok {M z : Mem} {vs : List Got} {js : List (Nat × Nat)} (hs : ∀ i, i ∈ (js.map Prod.fst) → strAt M z vs i = some (strOf js i))
    {s : Size} (hr : ∀ r, r ∈ s.strs → r ∈ js.map Prod.fst) (hf : fitS vs s = true) : s.ok M z vs = true ∧ s.ev M z vs 0 = sizeN vs js s := by
  induction s with
  | lit _ => exact ⟨rfl, rfl⟩
  | ret => exact ⟨rfl, rfl⟩
  | arg i => exact ⟨hf, rfl⟩
  | sarg i => exact ⟨hf, rfl⟩
  | str i =>
    have := hs i (hr i List.mem_cons_self)
    rw [strAt_low hf] at this
    simp only [Size.ok, Size.ev, sizeN, this]
    exact ⟨rfl, rfl⟩
  | add a b iha ihb | mul a b iha ihb | sub a b iha ihb | min a b iha ihb =>
    simp only [fitS, Bool.and_eq_true] at hf
    have h1 := iha (fun r h => hr r (List.mem_append_left _ h)) hf.1
    have h2 := ihb (fun r h => hr r (List.mem_append_right _ h)) hf.2
    simp only [Size.ok, Size.ev, sizeN, h1.1, h2.1, h1.2, h2.2, Bool.and_self, and_self]

theorem testP_ok {M z : Mem} {vs : List Got} {js : List (Nat × Nat)} (hs : ∀ i, i ∈ (js.map Prod.fst) → strAt M z vs i = some (strOf js i))
    {t : Test} (hr : ∀ r, r ∈ t.strs → r ∈ js.map Prod.fst) (hf : fitT vs t = true) : t.ok M z vs = true ∧ (TestP vs js t ↔ t.ev M z vs = true) := by
  induction t with
  | tt => exact ⟨rfl, by simp [TestP, Test.ev]⟩
  | eq a b =>
    simp only [fitT, Bool.and_eq_true] at hf
    have h1 := sizeN_ok hs (fun r h => hr r (List.mem_append_left _ h)) hf.1
    have h2 := sizeN_ok hs (fun r h => hr r (List.mem_append_right _ h)) hf.2
    refine ⟨by simp only [Test.ok, h1.1, h2.1]; rfl, ?_⟩
    show _ ↔ (Size.ev M z vs 0 a == Size.ev M z vs 0 b) = true
    rw [h1.2, h2.2, beq_iff_eq]
    exact Iff.rfl
  | lt a b =>
    simp only [fitT, Bool.and_eq_true] at hf
    have h1 := sizeN_ok hs (fun r h => hr r (List.mem_append_left _ h)) hf.1
    have h2 := sizeN_ok hs (fun r h => hr r (List.mem_append_right _ h)) hf.2
    refine ⟨by simp only [Test.ok, h1.1, h2.1]; rfl, ?_⟩
    show _ ↔ Nat.blt (Size.ev M z vs 0 a) (Size.ev M z vs 0 b) = true
    rw [h1.2, h2.2]
    exact ⟨Nat.ble_eq_true_of_le, Nat.le_of_ble_eq_true⟩
  | not t ih =>
    have h1 := ih hr hf
    refine ⟨h1.1, ?_⟩
    show ¬ _ ↔ (!t.ev M z vs) = true
    rw [h1.2]
    cases t.ev M z vs <;> simp
  | and a b iha ihb =>
    simp only [fitT, Bool.and_eq_true] at hf
    have h1 := iha (fun r h => hr r (List.mem_append_left _ h)) hf.1
    have h2 := ihb (fun r h => hr r (List.mem_append_right _ h)) hf.2
    refine ⟨by simp only [Test.ok, h1.1, h2.1]; rfl, ?_⟩
    show _ ∧ _ ↔ (a.ev M z vs && b.ev M z vs) = true
    rw [h1.2, h2.2, Bool.and_eq_true]
  | or a b iha ihb =>
    simp only [fitT, Bool.and_eq_true] at hf
    have h1 := iha (fun r h => hr r (List.mem_append_left _ h)) hf.1
    have h2 := ihb (fun r h => hr r (List.mem_append_right _ h)) hf.2
    refine ⟨by simp only [Test.ok, h1.1, h2.1]; rfl, ?_⟩
    show _ ∨ _ ↔ (a.ev M z vs || b.ev M z vs) = true
    rw [h1.2, h2.2, Bool.or_eq_true]

theorem offN_eq (vs : List Got) (js : List (Nat × Nat)) (a : BitVec 64) (s : Size) : offN vs js a s = a + BitVec.ofNat 64 (sizeN vs js s) := by
  unfold offN
  split
  · exact (BitVec.add_zero a).symm
  · rfl

theorem whenP_iff {vs : List Got} {js : List (Nat × Nat)} {t : Test} {k : Prop} : WhenP vs js t k ↔ (TestP vs js t → k) := by
  unfold WhenP
  split
  · exact ⟨fun h _ => h, fun h => h True.intro⟩
  · exact Iff.rfl

theorem nullP_iff {b : Bool} {a : BitVec 64} {k : Prop} : NullP b a k ↔ (¬ (b = true ∧ a = 0#64) → k) := by
  cases b with
  | true => exact ⟨fun h h1 => h fun h2 => h1 ⟨rfl, h2⟩, fun h h1 => h fun h2 => h1 h2.2⟩
  | false => exact ⟨fun h _ => h, fun h => h fun h1 => (by cases h1.1)⟩

structure Knows (M z : Mem) (vs : List Got) (js : List (Nat × Nat)) (D : Deal) : Prop where
  str : ∀ i, i ∈ (js.map Prod.fst) → strAt M z vs i = some (strOf js i)
  all : ∀ r, r ∈ D.strs → r ∈ js.map Prod.fst
  fit : fitD D vs = true

theorem mem_once : ∀ (l : List Nat) (a : Nat), a ∈ l → a ∈ once l := by
  intro l
  induction l with
  | nil => exact fun a h => h
  | cons b t ih =>
    intro a h
    unfold once
    split
    · rename_i hc
      rcases List.mem_cons.1 h with rfl | h
      · exact ih a (List.contains_iff_mem.1 hc)
      · exact ih a h
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih a h)

section

variable {M z : Mem} {vs : List Got} {js : List (Nat × Nat)} {D : Deal}

theorem Knows.span (h : Knows M z vs js D) {p : Span} (hp : p ∈ D.spans) :
    p.ok M z vs = true ∧ p.len M z vs = lenN vs js p ∧ p.from_ M z vs = BitVec.ofNat 64 (sizeN vs js p.off) ∧
      (TestP vs js p.when_ ↔ p.when_.ev M z vs = true) ∧ (p.zero = true → p.off = .lit 0 ∧ p.at_ ∈ js.map Prod.fst ∧ Nat.blt p.at_ soft = true) := by
  have h1 := h.fit
  simp only [fitD, Bool.and_eq_true, List.all_eq_true] at h1
  have h2 := h1.2 p hp
  simp only [fitP, Bool.and_eq_true] at h2
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h2
  have mem (r : Nat) (hr : r ∈ p.strs) : r ∈ js.map Prod.fst :=
    h.all r (mem_once _ _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hp, hr⟩)))
  unfold Span.strs at mem
  have b1 := sizeN_ok h.str (s := p.off) (fun r hr => mem r (by simp [hr])) a1
  have b2 := sizeN_ok h.str (s := p.size) (fun r hr => mem r (by simp [hr])) a2
  have b3 := testP_ok h.str (t := p.when_) (fun r hr => mem r (by simp [hr])) a3
  have low (hz : (p.zero || p.till) = true) : Nat.blt p.at_ soft = true ∧ p.off = .lit 0 := by
    unfold zeroOff at a4
    rw [hz, Bool.not_true, Bool.false_or, Bool.and_eq_true] at a4
    refine ⟨a4.1, ?_⟩
    have a4 := a4.2
    split at a4
    · assumption
    · cases a4
  refine ⟨?_, ?_, by unfold Span.from_; rw [b1.2], b3.2, fun hz => ⟨(low (by rw [hz]; rfl)).2, mem _ (by simp [hz]), (low (by rw [hz]; rfl)).1⟩⟩
  · unfold Span.ok
    rw [b1.1, b2.1, b3.1]
    cases hf : p.fill with
    | none => rfl
    | some f =>
      rw [hf] at a5 mem
      exact (sizeN_ok h.str (s := f) (fun r hr => mem r (by simp [hr])) a5).1
  · unfold Span.len lenN
    cases ht : p.till with
    | false => exact b2.2
    | true =>
      have h3 := h.str _ (mem (p.at_ + soft) (by simp [ht]))
      rw [strAt_soft] at h3
      dsimp only
      rw [b2.2, ← Option.some.inj h3, show p.from_ M z vs = 0#64 by unfold Span.from_; rw [(low (by rw [ht, Bool.or_true])).2]; rfl]

theorem asks_use (h : Knows M z vs js D) {p : Span} (hp : p ∈ D.spans) (hk : p.asks M z vs = true) {k : BitVec 64 → Nat → Prop}
    (hq : AskP vs js p k) : (∃ n o, argAt vs p.at_ = .own n o) ∨
      ∃ a, argAt vs p.at_ = .val (.x a) ∧ (0 < p.len M z vs → k (a + p.from_ M z vs) (p.len M z vs)) := by
  obtain ⟨_, h2, h3, h4, _⟩ := h.span hp
  unfold Span.asks at hk
  rw [Bool.and_eq_true] at hk
  unfold AskP at hq
  split at hq
  · rename_i a ha
    refine .inr ⟨a, ha, fun h0 => ?_⟩
    rw [ha] at hk
    have h5 := nullP_iff.1 (whenP_iff.1 hq (h4.2 hk.1)) (by
      rintro ⟨h6, h7⟩
      rw [h6, h7] at hk
      cases hk.2)
    rw [h2, h3, ← offN_eq]
    exact h5 (by rwa [h2] at h0)
  · rename_i n o ha
    exact .inl ⟨n, o, ha⟩
  · exact (whenP_iff.1 hq (h4.2 hk.1)).elim

end

end A64Safe

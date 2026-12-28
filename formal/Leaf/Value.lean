import A64Leaf.Rel

set_option autoImplicit false

namespace Leaf

open A64Leaf (isScalarTy ValRep)

def Image (cs : Ir.Cells) (ws : List (BitVec 64)) : Prop :=
  ws.length = (cs.length + 7) / 8 ∧
    ∀ (j : Nat) (b : UInt8) (w : BitVec 64), cs[j]? = some (some b) → ws[j / 8]? = some w →
      (w >>> (8 * (j % 8))).setWidth 8 = BitVec.ofNat 8 b.toNat

def Words (T : Ir.Types) (t : Ir.Ty) (v : Ir.Val) (ws : List (BitVec 64)) : Prop :=
  if isScalarTy T t = true then ∃ w, ws = [w] ∧ ValRep T t v w else T.ok t v ∧ Image (T.store t v) ws

inductive Loc (Reg : Type) where
  | reg (r : Reg)
  | mem (off : Nat)
  deriving DecidableEq, Repr

structure Abi (Reg : Type) where
  args : List (List (Loc Reg))
  ret : List Reg
  stack : Nat
  out : Option Reg
  deriving DecidableEq, Repr

def readAll {P : Type} (read : P → Option (BitVec 64)) (ps : List P) : Option (List (BitVec 64)) := ps.mapM read

def Held {P : Type} (read : P → Option (BitVec 64)) (T : Ir.Types) (t : Ir.Ty) (v : Ir.Val) (ps : List P) : Prop :=
  ∃ ws, readAll read ps = some ws ∧ Words T t v ws

def ArgsHeld {P : Type} (read : P → Option (BitVec 64)) (T : Ir.Types) (ts : List Ir.Ty) (vs : List Ir.Val)
    (ps : List (List P)) : Prop :=
  ts.length = vs.length ∧ ts.length = ps.length ∧
    ∀ (k : Nat) (t : Ir.Ty) (v : Ir.Val) (p : List P), ts[k]? = some t → vs[k]? = some v → ps[k]? = some p →
      Held read T t v p

def ImageAt (g : BitVec 64 → Option (BitVec 8)) (cs : Ir.Cells) (a : BitVec 64) : Prop :=
  ∀ (j : Nat) (b : UInt8), cs[j]? = some (some b) → g (a + BitVec.ofNat 64 j) = some (BitVec.ofNat 8 b.toNat)

theorem held_scalar {P : Type} {read : P → Option (BitVec 64)} {T : Ir.Types} {t : Ir.Ty} {v : Ir.Val} {p : P}
    (ht : isScalarTy T t = true) : Held read T t v [p] ↔ ∃ w, read p = some w ∧ ValRep T t v w := by
  simp only [Held, readAll, Words, ht, ite_true]
  constructor
  · rintro ⟨ws, h1, w, rfl, h2⟩
    simp only [List.mapM_cons, List.mapM_nil] at h1
    cases h : read p with
    | none => rw [h] at h1; cases h1
    | some x => rw [h] at h1; cases h1; exact ⟨_, rfl, h2⟩
  · rintro ⟨w, h1, h2⟩
    exact ⟨[w], by simp [h1], w, rfl, h2⟩

theorem Held.move {P Q : Type} {read : P → Option (BitVec 64)} {get : Q → Option (BitVec 64)} {T : Ir.Types} {t : Ir.Ty}
    {v : Ir.Val} {ps : List P} {qs : List Q} (h : Held read T t v ps) (e : readAll get qs = readAll read ps) :
    Held get T t v qs := by
  obtain ⟨ws, h1, h2⟩ := h
  exact ⟨ws, e.trans h1, h2⟩

theorem bytes_length (n : Nat) : ∀ z, (Ir.bytes n z).length = n := by
  induction n with
  | zero => intro z; rfl
  | succ n ih => intro z; simp [Ir.bytes, ih]

theorem bytes_get (n : Nat) : ∀ (z j : Nat), j < n → (Ir.bytes n z)[j]? = some (UInt8.ofNat (z / 256 ^ j)) := by
  induction n with
  | zero => intro z j h; omega
  | succ n ih =>
    intro z j h
    cases j with
    | zero => simp [Ir.bytes]
    | succ j =>
      simp only [Ir.bytes, List.getElem?_cons_succ]
      rw [ih _ _ (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

theorem byte_of_word (w : BitVec 64) (j : Nat) :
    (w >>> (8 * j)).setWidth 8 = BitVec.ofNat 8 (UInt8.ofNat (w.toNat / 256 ^ j)).toNat := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, UInt8.toNat_ofNat',
    Nat.shiftRight_eq_div_pow, Nat.pow_mul]
  simp

theorem image_words (ws : List (BitVec 64)) : Image (Ir.cells (ws.flatMap fun w => Ir.bytes 8 w.toNat)) ws := by
  induction ws with
  | nil => exact ⟨rfl, fun j b w h => by simp [Ir.cells] at h⟩
  | cons w ws ih =>
    obtain ⟨h1, h2⟩ := ih
    have hl : (Ir.cells (Ir.bytes 8 w.toNat)).length = 8 := by simp [Ir.cells, bytes_length]
    refine ⟨?_, fun j b x hj hx => ?_⟩
    · simp only [Ir.cells, List.length_map, List.flatMap_cons, List.length_append, bytes_length, List.length_cons] at h1 ⊢
      omega
    · simp only [List.flatMap_cons, Ir.cells, List.map_append] at hj
      by_cases h8 : j < 8
      · rw [List.getElem?_append_left (by simpa [Ir.cells] using (by omega : j < (Ir.cells (Ir.bytes 8 w.toNat)).length)),
          List.getElem?_map, bytes_get _ _ _ h8] at hj
        rw [Nat.div_eq_of_lt h8] at hx
        cases hx
        cases hj
        rw [Nat.mod_eq_of_lt h8]
        exact byte_of_word _ _
      · have hl' : (List.map some (Ir.bytes 8 w.toNat)).length = 8 := hl
        rw [List.getElem?_append_right (by omega), hl'] at hj
        have e1 : j / 8 = (j - 8) / 8 + 1 := by omega
        have e2 : j % 8 = (j - 8) % 8 := by omega
        rw [e1, List.getElem?_cons_succ] at hx
        rw [e2]
        exact h2 _ _ _ hj hx

theorem words_slice {T : Ir.Types} {t u : Ir.Ty} {s : Bool} (hk : T.key t = .ref s u ∨ T.key t = .ptr s u)
    (hw : T.wide u = true) (hz : (T.lay t).size = 16) (p n : BitVec 64) : Words T t (.fat p n) [p, n] := by
  have hs : isScalarTy T t = false := by
    unfold isScalarTy
    rcases hk with h | h <;> simp [h, hw]
  have hst : T.store t (.fat p n) = Ir.cells ([p, n].flatMap fun w => Ir.bytes 8 w.toNat) := by
    have hl : (Ir.cells (Ir.bytes 8 p.toNat ++ Ir.bytes 8 n.toNat)).length = 16 := by simp [Ir.cells, bytes_length]
    have e : [p, n].flatMap (fun w => Ir.bytes 8 w.toNat) = Ir.bytes 8 p.toNat ++ Ir.bytes 8 n.toNat := by simp
    rw [e]
    unfold Ir.Types.store Ir.Types.depth Ir.Types.encode
    dsimp only
    rcases hk with h | h <;> rw [h, hz] <;> dsimp only <;> rw [ite_eq_left hw] <;>
      simp [Ir.fit, hl, List.take_of_length_le]
  have hok : T.ok t (.fat p n) := by
    unfold Ir.Types.ok Ir.Types.depth Ir.Types.has
    rcases hk with h | h <;> rw [h] <;> exact hw
  unfold Words
  rw [ite_eq_right (by rw [hs]; decide), hst]
  exact ⟨hok, image_words _⟩

theorem readAll_congr {Q : Type} {r r' : Q → Option (BitVec 64)} : ∀ {ps : List Q}, (∀ p ∈ ps, r p = r' p) →
    readAll r ps = readAll r' ps
  | [], _ => rfl
  | p :: ps, h => by
    have h1 := readAll_congr (r := r) (r' := r') (ps := ps) fun q hq => h q (List.mem_cons_of_mem _ hq)
    unfold readAll at h1 ⊢
    rw [List.mapM_cons, List.mapM_cons, h p List.mem_cons_self, h1]

theorem args_congr {Q : Type} {r r' : Q → Option (BitVec 64)} {T : Ir.Types} {ts : List Ir.Ty} {vs : List Ir.Val}
    {ps : List (List Q)} (h : ArgsHeld r T ts vs ps) (e : ∀ q ∈ ps, ∀ p ∈ q, r p = r' p) : ArgsHeld r' T ts vs ps := by
  refine ⟨h.1, h.2.1, fun k t v p h1 h2 h3 => ?_⟩
  obtain ⟨ws, h4, h5⟩ := h.2.2 k t v p h1 h2 h3
  exact ⟨ws, by rw [← readAll_congr (e p (List.mem_of_getElem? h3))]; exact h4, h5⟩

end Leaf

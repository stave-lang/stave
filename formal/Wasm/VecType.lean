import Wasm.VecExec

set_option autoImplicit false

namespace Wasm

structure VecSig where
  pops : List ValTy
  push : Option ValTy
deriving DecidableEq, Repr

def Shape.val : Shape → ValTy | .b64 => .i64 | _ => .i32
def FltTy.valTy : FltTy → ValTy | .f32 => .f32 | .f64 => .f64

def VecOp.sig : VecOp → VecSig
  | .splat s => ⟨[s.val], some .v128⟩
  | .splatF t => ⟨[t.valTy], some .v128⟩
  | .shift _ _ => ⟨[.i32, .v128], some .v128⟩
  | .bitselect => ⟨[.v128, .v128, .v128], some .v128⟩
  | .anyTrue | .allTrue _ | .bitmask _ => ⟨[.v128], some .i32⟩
  | .not | .un _ _ | .pairs _ _ | .extend _ _ _ | .truncSat _ | .convert _ | .unF _ _ | .demote | .promote => ⟨[.v128], some .v128⟩
  | .swizzle | .rel _ _ | .relF _ _ | .and | .andnot | .or | .xor | .bin _ _ | .narrow _ _ | .extmul _ _ _ | .dot | .binF _ _ =>
    ⟨[.v128, .v128], some .v128⟩

def Vec.sig (v : Vec) : Option VecSig :=
  match v with
  | .const _ => some ⟨[], some .v128⟩
  | .shuffle ls => if lanesOk ls then some ⟨[.v128, .v128], some .v128⟩ else none
  | .plain n => (plainOp n).map VecOp.sig
  | .mem n x => (memOp n).bind fun op =>
    if 2 ^ x.align ≤ VecMemOp.bytes op then
      some (match op with | .store => ⟨[.v128, .i32], none⟩ | _ => ⟨[.i32], some .v128⟩)
    else none
  | .memLane n x l => (laneMem n).bind fun op =>
    if 2 ^ x.align ≤ (VecLaneMem.shape op).bytes ∧ l < (VecLaneMem.shape op).count then
      some (match op with | .load _ => ⟨[.v128, .i32], some .v128⟩ | .store _ => ⟨[.v128, .i32], none⟩)
    else none
  | .lane n l => (laneOp n).bind fun op =>
    if l < (VecLaneOp.shape op).count then some (match op with
      | .extract s _ => ⟨[.v128], some s.val⟩
      | .extractF t => ⟨[.v128], some t.valTy⟩
      | .replace s => ⟨[s.val, .v128], some .v128⟩
      | .replaceF t => ⟨[t.valTy, .v128], some .v128⟩)
    else none

def Pushed (r : Option ValTy) (st out : List Value) : Prop :=
  match r with
  | some t => ∃ v : Value, v.type = t ∧ out = v :: st
  | none => out = st

def Eff.Typed (r : Option ValTy) (st : List Value) (m : Memory) : Eff → Prop
  | .ok out m' => Pushed r st out ∧ m'.pages = m.pages
  | .trap k => k = .memory
  | .ask q k => q = .number ∧ (∀ v p, k v = some p → Pushed r st p.1 ∧ p.2 = m) ∧ ∃ v p, k v = some p
  | .stuck _ => False

namespace Lanes

theorem lt_width (t : FltTy) : t.fmt.mant + t.fmt.ebits + 1 = t.shape.bits := by cases t <;> rfl

def Pick.give (t : FltTy) : Pick → Nat
  | .exact r => r
  | _ => t.fmt.nan

theorem give_allows (t : FltTy) (p : Pick) : p.allows t.fmt (BitVec.ofNat t.shape.bits (Pick.give t p)).toNat = true := by
  cases p with
  | exact r => simp [Pick.allows, Pick.give, lt_width]
  | canon => cases t <;> decide
  | quiet => cases t <;> decide

theorem picked_typed (t : FltTy) (g : Nat → Pick) (st : List Value) (m : Memory) :
    (picked t.shape t.fmt g st m).Typed (some .v128) st m := by
  unfold picked
  split
  · exact ⟨⟨_, rfl, rfl⟩, rfl⟩
  · refine ⟨rfl, ?_, ?_⟩
    · intro v p h
      cases v <;> simp only at h
      all_goals first | contradiction | skip
      split at h
      · cases h; exact ⟨⟨_, rfl, rfl⟩, rfl⟩
      · contradiction
    · let r := of t.shape fun i => BitVec.ofNat _ (Pick.give t (g i))
      refine ⟨.v128 r, (.v128 r :: st, m), ?_⟩
      simp only
      apply ite_eq_left
      rw [List.all_eq_true]
      intro i hi
      rw [at_of _ _ (List.mem_range.mp hi)]
      exact give_allows t (g i)

end Lanes

theorem pop1 {vs : List Value} {t : ValTy} (h : vs.map Value.type = [t]) : ∃ a, a.type = t ∧ vs = [a] := by
  match vs, h with
  | [a], h => exact ⟨a, by simpa using h, rfl⟩

theorem pop2 {vs : List Value} {t u : ValTy} (h : vs.map Value.type = [t, u]) :
    ∃ a b, a.type = t ∧ b.type = u ∧ vs = [a, b] := by
  match vs, h with
  | [a, b], h => simp at h; exact ⟨a, b, h.1, h.2, rfl⟩

theorem pop3 {vs : List Value} {t u w : ValTy} (h : vs.map Value.type = [t, u, w]) :
    ∃ a b c, a.type = t ∧ b.type = u ∧ c.type = w ∧ vs = [a, b, c] := by
  match vs, h with
  | [a, b, c], h => simp at h; exact ⟨a, b, c, h.1, h.2.1, h.2.2, rfl⟩

theorem type_v128 {a : Value} (h : a.type = .v128) : ∃ v, a = .v128 v := by cases a <;> simp [Value.type] at h; exact ⟨_, rfl⟩
theorem type_i32 {a : Value} (h : a.type = .i32) : ∃ v, a = .i32 v := by cases a <;> simp [Value.type] at h; exact ⟨_, rfl⟩

theorem Shape.scalar_some (s : Shape) {a : Value} (h : a.type = s.val) : ∃ x, s.scalar a = some x := by
  cases s <;> cases a <;> simp [Value.type, Shape.val] at h <;> exact ⟨_, rfl⟩

theorem FltTy.scalar_some (t : FltTy) {a : Value} (h : a.type = t.valTy) : ∃ x, t.scalar a = some x := by
  cases t <;> cases a <;> simp [Value.type, FltTy.valTy] at h <;> exact ⟨_, rfl⟩

theorem VecOp.exec_typed (op : VecOp) (vs st : List Value) (m : Memory) (h : vs.map Value.type = op.sig.pops) :
    (op.exec (vs ++ st) m).Typed op.sig.push st m := by
  cases op with
  | splat s =>
    obtain ⟨a, ha, rfl⟩ := pop1 h
    obtain ⟨x, hx⟩ := s.scalar_some ha
    simp only [List.cons_append, List.nil_append, VecOp.exec, hx]
    exact ⟨⟨_, rfl, rfl⟩, rfl⟩
  | splatF t =>
    obtain ⟨a, ha, rfl⟩ := pop1 h
    obtain ⟨x, hx⟩ := t.scalar_some ha
    simp only [List.cons_append, List.nil_append, VecOp.exec, hx]
    exact ⟨⟨_, rfl, rfl⟩, rfl⟩
  | shift s o =>
    obtain ⟨a, b, ha, hb, rfl⟩ := pop2 h
    obtain ⟨x, rfl⟩ := type_i32 ha
    obtain ⟨y, rfl⟩ := type_v128 hb
    exact ⟨⟨_, rfl, rfl⟩, rfl⟩
  | bitselect =>
    obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := pop3 h
    obtain ⟨x, rfl⟩ := type_v128 ha
    obtain ⟨y, rfl⟩ := type_v128 hb
    obtain ⟨z, rfl⟩ := type_v128 hc
    exact ⟨⟨_, rfl, rfl⟩, rfl⟩
  | unF t o =>
    obtain ⟨a, ha, rfl⟩ := pop1 h
    obtain ⟨x, rfl⟩ := type_v128 ha
    exact Lanes.picked_typed t _ st m
  | demote =>
    obtain ⟨a, ha, rfl⟩ := pop1 h
    obtain ⟨x, rfl⟩ := type_v128 ha
    exact Lanes.picked_typed .f32 _ st m
  | promote =>
    obtain ⟨a, ha, rfl⟩ := pop1 h
    obtain ⟨x, rfl⟩ := type_v128 ha
    exact Lanes.picked_typed .f64 _ st m
  | binF t o =>
    obtain ⟨a, b, ha, hb, rfl⟩ := pop2 h
    obtain ⟨x, rfl⟩ := type_v128 ha
    obtain ⟨y, rfl⟩ := type_v128 hb
    exact Lanes.picked_typed t _ st m
  | anyTrue | allTrue _ | bitmask _ | not | un _ _ | pairs _ _ | extend _ _ _ | truncSat _ | convert _ =>
    obtain ⟨a, ha, rfl⟩ := pop1 h
    obtain ⟨x, rfl⟩ := type_v128 ha
    exact ⟨⟨_, rfl, rfl⟩, rfl⟩
  | swizzle | rel _ _ | relF _ _ | and | andnot | or | xor | bin _ _ | narrow _ _ | extmul _ _ _ | dot =>
    obtain ⟨a, b, ha, hb, rfl⟩ := pop2 h
    obtain ⟨x, rfl⟩ := type_v128 ha
    obtain ⟨y, rfl⟩ := type_v128 hb
    exact ⟨⟨_, rfl, rfl⟩, rfl⟩

theorem Memory.store_pages {m m' : Memory} {a n v : Nat} (h : m.store a n v = some m') : m'.pages = m.pages := by
  unfold Memory.store at h
  split at h
  · cases h; exact Memory.put_pages _ _ _
  · contradiction

theorem Vec.pack_type (s : Shape) (g : Bool) (x : BitVec s.bits) : (pack s g x).type = s.val := by cases s <;> rfl
theorem Vec.packF_type (t : FltTy) (x : BitVec t.shape.bits) : (packF t x).type = t.valTy := by cases t <;> rfl

theorem Vec.exec_typed {v : Vec} {s : VecSig} (hs : v.sig = some s) (vs st : List Value) (m : Memory)
    (h : vs.map Value.type = s.pops) : (v.exec (vs ++ st) m).Typed s.push st m := by
  cases v with
  | const c =>
    cases hs
    cases vs with
    | nil => exact ⟨⟨_, rfl, rfl⟩, rfl⟩
    | cons _ _ => simp at h
  | shuffle ls =>
    simp only [Vec.sig] at hs
    split at hs
    · rename_i hl
      cases hs
      obtain ⟨a, b, ha, hb, rfl⟩ := pop2 h
      obtain ⟨x, rfl⟩ := type_v128 ha
      obtain ⟨y, rfl⟩ := type_v128 hb
      simp only [List.cons_append, List.nil_append, Vec.exec, hl, ite_true]
      exact ⟨⟨_, rfl, rfl⟩, rfl⟩
    · contradiction
  | plain n =>
    simp only [Vec.sig, Option.map_eq_some_iff] at hs
    obtain ⟨op, ho, rfl⟩ := hs
    simp only [Vec.exec, ho]
    exact op.exec_typed vs st m h
  | mem n x =>
    simp only [Vec.sig, Option.bind_eq_some_iff] at hs
    obtain ⟨op, ho, hs⟩ := hs
    split at hs
    · simp only [Vec.exec, ho]
      cases op with
      | store =>
        cases hs
        obtain ⟨a, b, ha, hb, rfl⟩ := pop2 h
        obtain ⟨y, rfl⟩ := type_v128 ha
        obtain ⟨z, rfl⟩ := type_i32 hb
        simp only [List.cons_append, List.nil_append, execMem]
        split
        · rename_i hm
          exact ⟨rfl, Memory.store_pages hm⟩
        · rfl
      | load | loadExt _ _ | loadSplat _ | loadZero _ =>
        cases hs
        obtain ⟨a, ha, rfl⟩ := pop1 h
        obtain ⟨z, rfl⟩ := type_i32 ha
        simp only [List.cons_append, List.nil_append, execMem]
        split
        · exact ⟨⟨_, rfl, rfl⟩, rfl⟩
        · rfl
    · contradiction
  | memLane n x l =>
    simp only [Vec.sig, Option.bind_eq_some_iff] at hs
    obtain ⟨op, ho, hs⟩ := hs
    split at hs
    · rename_i hl
      simp only [Vec.exec, ho, execLaneMem, hl.2, ite_true]
      cases op with
      | load s =>
        cases hs
        obtain ⟨a, b, ha, hb, rfl⟩ := pop2 h
        obtain ⟨y, rfl⟩ := type_v128 ha
        obtain ⟨z, rfl⟩ := type_i32 hb
        simp only [List.cons_append, List.nil_append]
        split
        · exact ⟨⟨_, rfl, rfl⟩, rfl⟩
        · rfl
      | store s =>
        cases hs
        obtain ⟨a, b, ha, hb, rfl⟩ := pop2 h
        obtain ⟨y, rfl⟩ := type_v128 ha
        obtain ⟨z, rfl⟩ := type_i32 hb
        simp only [List.cons_append, List.nil_append]
        split
        · rename_i hm
          exact ⟨rfl, Memory.store_pages hm⟩
        · rfl
    · contradiction
  | lane n l =>
    simp only [Vec.sig, Option.bind_eq_some_iff] at hs
    obtain ⟨op, ho, hs⟩ := hs
    split at hs
    · rename_i hl
      simp only [Vec.exec, ho, execLane, hl, ite_true]
      cases op with
      | extract s g =>
        cases hs
        obtain ⟨a, ha, rfl⟩ := pop1 h
        obtain ⟨y, rfl⟩ := type_v128 ha
        exact ⟨⟨_, pack_type s g _, rfl⟩, rfl⟩
      | extractF t =>
        cases hs
        obtain ⟨a, ha, rfl⟩ := pop1 h
        obtain ⟨y, rfl⟩ := type_v128 ha
        exact ⟨⟨_, packF_type t _, rfl⟩, rfl⟩
      | replace s =>
        cases hs
        obtain ⟨a, b, ha, hb, rfl⟩ := pop2 h
        obtain ⟨y, rfl⟩ := type_v128 hb
        obtain ⟨z, hz⟩ := s.scalar_some ha
        simp only [List.cons_append, List.nil_append, hz]
        exact ⟨⟨_, rfl, rfl⟩, rfl⟩
      | replaceF t =>
        cases hs
        obtain ⟨a, b, ha, hb, rfl⟩ := pop2 h
        obtain ⟨y, rfl⟩ := type_v128 hb
        obtain ⟨z, hz⟩ := t.scalar_some ha
        simp only [List.cons_append, List.nil_append, hz]
        exact ⟨⟨_, rfl, rfl⟩, rfl⟩
    · contradiction

end Wasm

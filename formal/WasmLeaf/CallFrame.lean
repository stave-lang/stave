import WasmLeaf.Meets

set_option autoImplicit false

namespace WasmLeaf

open Ir (World Mem Val FnId Ty Types Region)
open Leaf (Contract Goes Reach Moves)

theorem fn_none {g : Wasm.Memory} {x : BitVec 64} : g.fn x = none ↔ g.size ≤ x.toNat := by
  unfold Wasm.Memory.fn
  split
  · rename_i h
    exact ⟨fun e => (nomatch e), fun e => absurd h (Nat.not_lt.mpr e)⟩
  · rename_i h
    exact ⟨fun _ => Nat.not_lt.mp h, fun _ => rfl⟩

theorem fn_mapped {g : Wasm.Memory} {x : BitVec 64} (h : x.toNat < g.size) : ∃ b : BitVec 8, g.fn x = some b := by
  cases e : g.fn x with
  | some b => exact ⟨b, rfl⟩
  | none => exact absurd (fn_none.mp e) (Nat.not_le.mpr h)

theorem fn_grows {g k : Wasm.Memory} (h : g.size ≤ k.size) {x : BitVec 64} {b : BitVec 8} (hb : g.fn x = some b) :
    ∃ c : BitVec 8, k.fn x = some c := fn_mapped (Nat.lt_of_lt_of_le (Wasm.Memory.fn_some hb) h)

theorem fn_shrinks {g k : Wasm.Memory} (h : g.size ≤ k.size) {x : BitVec 64} (hb : k.fn x = none) : g.fn x = none :=
  fn_none.mpr (Nat.le_trans h (fn_none.mp hb))

theorem sp_congr {a b : Wasm.State} (h : a.globals = b.globals) : sp a = sp b := by
  unfold sp Wasm.State.sp?
  rw [h]

theorem sp_of {a : Wasm.State} {v : BitVec 32} {gs : List Wasm.Value} (h : a.globals = .i32 v :: gs) : sp a = v.toNat := by
  unfold sp Wasm.State.sp?
  rw [h]
  rfl

theorem same_region {m : Mem} (h : m.Ok) {r q : Region} (hr : r ∈ m.live) (hq : q ∈ m.live) {x : BitVec 64}
    (h1 : r.has x 1 = true) (h2 : q.has x 1 = true) : r = q := by
  refine Classical.byContradiction fun hne => ?_
  have key : ∀ {l : List Region}, l.Pairwise (fun a b => a.apart b = true) → r ∈ l → q ∈ l → r.apart q = true ∨ q.apart r = true := by
    intro l hl
    induction hl with
    | nil => intro h; cases h
    | cons h _ ih =>
      intro h1 h2
      rcases List.mem_cons.mp h1 with rfl | h3
      · rcases List.mem_cons.mp h2 with rfl | h4
        · exact absurd rfl hne
        · exact .inl (h _ h4)
      · rcases List.mem_cons.mp h2 with rfl | h4
        · exact .inr (h _ h3)
        · exact ih h3 h4
  unfold Region.has at h1 h2
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
  rcases key h.apart hr hq with h3 | h3 <;>
    · unfold Region.apart at h3
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h3
      omega

def Home (s s0 : Nat) (x : BitVec 64) : Prop := s ≤ x.toNat ∧ x.toNat < s0

structure Keeps (P : Prog) (M : Ir.Module) (f : FnId) (own : List Region) (m0 : Mem) (a0 : Wasm.State) (m : Mem)
    (a : Wasm.State) : Prop where
  globals : ∃ v w gs, a0.globals = .i32 v :: gs ∧ a.globals = .i32 w :: gs
  align : sp a % 16 = 0
  low : P.lo ≤ sp a
  down : sp a ≤ sp a0
  mem : MemOk P (sp a) m a.mem
  mine : ∀ r ∈ own, r ∈ m.live ∧ r.kind = .slot ∧ ∀ x : BitVec 64, r.has x 1 = true → Home (sp a) (sp a0) x
  live : ∀ r ∈ m.live, r ∈ m0.live ∨ r ∈ own ∨ New P m0 a0.mem r
  slots : ∀ r ∈ m0.live, r.kind = .slot → r ∈ m.live
  size : a0.mem.size ≤ a.mem.size
  kept : ∀ (x : BitVec 64) (b : BitVec 8), a0.mem.fn x = some b → ¬ Below P (sp a0) x →
    (∀ r ∈ m0.live, r.has x 1 = false) → ¬ OutArea M f a0 x → a.mem.fn x = some b

def OutAt (M : Ir.Module) (g : FnId) (vs : List Wasm.Value) (x : BitVec 64) : Prop :=
  ∃ h a, M.head? g = some h ∧ byArea M.tab.types h.ret = true ∧ vs[0]? = some (.i64 a) ∧
    ∃ i, i < outSize M.tab.types h.ret ∧ x = a + BitVec.ofNat 64 i

structure Sends (P : Prog) (M : Ir.Module) (f g : FnId) (as : List Val) (m : Mem) (a0 a : Wasm.State)
    (vs : List Wasm.Value) : Prop where
  head : ∃ h b, M.head? g = some h ∧ M.block? g 0 = some b ∧ h.hasBody = true ∧ h.variadic = false ∧
    b.params.map Prod.snd = h.params ∧
    if byArea M.tab.types h.ret then ∃ out xs, vs = .i64 out :: xs ∧ Args P M.tab.types a.mem (sp a) h.params as xs
    else Args P M.tab.types a.mem (sp a) h.params as vs
  typed : Ir.ArgsOk M g as
  out : ∀ x, OutAt M g vs x → (Home (sp a) (sp a0) x ∨ OutArea M f a0 x) ∧ ∀ r ∈ m.live, r.has x 1 = false

structure Into (P : Prog) (w : Nat) (vs : List Wasm.Value) (rest : List Wasm.Frame) (a b : Wasm.State) : Prop where
  frames : ∃ fr caller tl, b.frames = fr :: caller :: tl ∧ rest = caller :: tl ∧ P.mod.activation w vs = some fr
  globals : b.globals = a.globals
  mem : b.mem = a.mem
  left : b.left ≤ a.left

theorem activation_locals {M : Wasm.Module} {w : Nat} {vs : List Wasm.Value} {fr : Wasm.Frame} (h : M.activation w vs = some fr) :
    fr.fn = w ∧ fr.pc = 0 ∧ fr.stack = [] ∧ fr.labels = [] ∧ ∃ zs, fr.locals = vs ++ zs := by
  unfold Wasm.Module.activation at h
  cases hb : M.body? w with
  | none => rw [hb] at h; cases h
  | some b =>
    cases hs : M.sig? w with
    | none => rw [hb, hs] at h; cases h
    | some t =>
      rw [hb, hs] at h
      cases h
      exact ⟨rfl, rfl, rfl, rfl, _, rfl⟩

theorem out_at {P : Prog} {M : Ir.Module} {g : FnId} {as : List Val} {m : Mem} {f : FnId} {a0 a b : Wasm.State}
    {vs : List Wasm.Value} {w : Nat} {rest : List Wasm.Frame} (S : Sends P M f g as m a0 a vs) (I : Into P w vs rest a b)
    {x : BitVec 64} : OutArea M g b x ↔ OutAt M g vs x := by
  obtain ⟨fr, caller, tl, hf, _, ha⟩ := I.frames
  obtain ⟨_, _, _, _, zs, hl⟩ := activation_locals ha
  obtain ⟨h, b0, h1, _, _, _, _, h2⟩ := S.head
  constructor
  · rintro ⟨h', fr', tl', o, k1, k2, k3, k4, k5⟩
    rw [h1] at k1
    cases k1
    rw [hf] at k3
    cases k3
    rw [k2] at h2
    obtain ⟨out, xs, rfl, _⟩ := h2
    rw [hl] at k4
    exact ⟨h, o, h1, k2, k4, k5⟩
  · rintro ⟨h', o, k1, k2, k3, k4⟩
    rw [h1] at k1
    cases k1
    refine ⟨h, fr, _, o, h1, k2, hf, ?_, k4⟩
    rw [hl, List.getElem?_append_left (List.getElem?_eq_some_iff.mp k3).1]
    exact k3

section Call

variable {P : Prog} {M : Ir.Module} {f g : FnId} {args as : List Val} {own : List Region} {m0 m m' : Mem}
  {a0 a b b' : Wasm.State} {v : Option Val} {vs : List Wasm.Value} {w : Nat} {rest : List Wasm.Frame}

theorem Keeps.globals_ne (K : Keeps P M f own m0 a0 m a) : ∃ v gs, a.globals = .i32 v :: gs := by
  obtain ⟨_, w, gs, _, h⟩ := K.globals
  exact ⟨w, gs, h⟩

theorem Keeps.enter (E : Enter P M f args m0 a0) (K : Keeps P M f own m0 a0 m a) (S : Sends P M f g as m a0 a vs)
    (hw : P.fn g = some w) (hl : a.left ≤ a0.left) (I : Into P w vs rest a b) : Enter P M g as m b := by
  have hs : sp b = sp a := sp_congr I.globals
  have hd := K.down
  have hh := E.high
  obtain ⟨fr, caller, tl, hf, _, ha⟩ := I.frames
  obtain ⟨h, b0, h1, h2, h3, h4, h5, h6⟩ := S.head
  refine ⟨⟨h, b0, w, fr, caller, tl, vs, h1, h2, h3, h4, h5, hw, hf, ha, ?_⟩, S.typed, ?_, by rw [hs]; exact K.align,
    by rw [hs]; exact K.low, by omega, by rw [hs, I.mem]; exact K.mem, ?_, fun x hx => ?_⟩
  · rw [I.mem, hs]; exact h6
  · rw [I.globals]; exact K.globals_ne
  · have := E.left
    have := I.left
    omega
  · obtain ⟨h7, h8⟩ := S.out x ((out_at S I).mp hx)
    rw [I.mem, hs]
    have hsz := E.mem.size.1
    have hsz' := K.size
    rcases h7 with h7 | h7
    · exact ⟨fn_mapped (by have := h7.2; omega), h7.1, h8⟩
    · obtain ⟨⟨c, hc⟩, h9, _⟩ := E.out x h7
      exact ⟨fn_grows hsz' hc, Nat.le_trans hd h9, h8⟩

theorem Keeps.call (K : Keeps P M f own m0 a0 m a) (S : Sends P M f g as m a0 a vs)
    (I : Into P w vs rest a b) (L : Leave P M g m b v m' b') : Keeps P M f own m0 a0 m' b' := by
  have hs : sp b = sp a := sp_congr I.globals
  have hs' : sp b' = sp a := (sp_congr L.globals).trans hs
  have hd := K.down
  have hlo := K.low
  have hnew : ∀ r ∈ m'.live, r ∈ m.live ∨ New P m a.mem r := by
    intro r hr
    have := L.live r hr
    rwa [I.mem] at this
  have hown : ∀ r ∈ own, r ∈ m'.live := fun r hr => L.slots r (K.mine r hr).1 (K.mine r hr).2.1
  refine ⟨?_, by rw [hs']; exact K.align, by rw [hs']; exact hlo, by rw [hs']; exact hd, by rw [hs', ← hs]; exact L.mem,
    fun r hr => ⟨hown r hr, (K.mine r hr).2.1, fun x hx => by rw [hs']; exact (K.mine r hr).2.2 x hx⟩, ?_,
    fun r hr hk => L.slots r (K.slots r hr hk) hk, ?_, ?_⟩
  · obtain ⟨p, q, gs, h1, h2⟩ := K.globals
    exact ⟨p, q, gs, h1, (L.globals.trans I.globals).trans h2⟩
  · intro r hr
    rcases hnew r hr with h1 | h1
    · exact K.live r h1
    · by_cases ho : r ∈ own
      · exact .inr (.inl ho)
      refine .inr (.inr ⟨h1.1, fun x hx => ?_⟩)
      rcases h1.2 x hx with h2 | ⟨q, hq, h2⟩
      · exact .inl (fn_shrinks K.size h2)
      · rcases K.live q hq with h3 | h3 | h3
        · exact .inr ⟨q, h3, h2⟩
        · exact absurd (same_region L.mem.ok hr (hown q h3) hx h2 ▸ h3) ho
        · exact h3.2 x h2
  · have h1 := L.size
    rw [I.mem] at h1
    exact Nat.le_trans K.size h1
  · intro x c hc h1 h2 h3
    have hx := K.kept x c hc h1 h2 h3
    refine L.kept x c (by rw [I.mem]; exact hx) (fun h4 => h1 ⟨h4.1, by have := h4.2; omega⟩) (fun r hr => ?_) fun h4 => ?_
    · cases hz : r.has x 1 with
      | false => rfl
      | true =>
        rcases K.live r hr with h5 | h5 | h5
        · rw [h2 r h5] at hz; cases hz
        · obtain ⟨h6, h7⟩ := (K.mine r h5).2.2 x hz
          exact absurd (⟨by omega, h7⟩ : Below P (sp a0) x) h1
        · rcases h5.2 x hz with h6 | ⟨q, hq, h6⟩
          · rw [hc] at h6; cases h6
          · rw [h2 q hq] at h6; cases h6
    · rcases (S.out x ((out_at S I).mp h4)).1 with h5 | h5
      · exact h1 ⟨by have := h5.1; omega, h5.2⟩
      · exact h3 h5

theorem Keeps.home (E : Enter P M f args m0 a0) (K : Keeps P M f own m0 a0 m a) (S : Sends P M f g as m a0 a vs)
    (I : Into P w vs rest a b) (L : Leave P M g m b v m' b') {x : BitVec 64} (hx : Home (sp a) (sp a0) x)
    (h1 : ∀ r ∈ m.live, r.has x 1 = false) (h2 : ¬ OutAt M g vs x) : b'.mem.fn x = a.mem.fn x := by
  have hs : sp b = sp a := sp_congr I.globals
  have hh := E.high
  have hsz := E.mem.size.1
  have hsz' := K.size
  obtain ⟨c, hc⟩ := fn_mapped (g := a.mem) (x := x) (by have := hx.2; omega)
  rw [hc]
  exact L.kept x c (by rw [I.mem]; exact hc) (fun h => by have := h.2; have := hx.1; omega) h1 fun h => h2 ((out_at S I).mp h)

end Call

def Returned (T : Types) (vs : List Wasm.Value) (g : Wasm.Memory) (t : Option Ty) (v : Option Val) (ws : List Wasm.Value) : Prop :=
  match t, v with
  | none, none => ws = []
  | some t, some v =>
    if byArea T (some t) then ws = [] ∧ T.ok t v ∧ ∃ a, vs[0]? = some (.i64 a) ∧ ImageAt g (T.store t v) a
    else Rep T g t v ws
  | _, _ => False

theorem Leave.got {P : Prog} {M : Ir.Module} {f g : FnId} {as : List Val} {m m' : Mem} {a0 a b b' : Wasm.State}
    {vs : List Wasm.Value} {w : Nat} {rest : List Wasm.Frame} {v : Option Val} (S : Sends P M f g as m a0 a vs)
    (I : Into P w vs rest a b) (L : Leave P M g m b v m' b') :
    ∃ h caller tl ws, M.head? g = some h ∧ rest = caller :: tl ∧
      b'.frames = { caller with stack := ws ++ caller.stack } :: tl ∧ Returned M.tab.types vs b'.mem h.ret v ws := by
  obtain ⟨fr, caller, tl, hf, hr, ha⟩ := I.frames
  obtain ⟨_, _, _, _, zs, hl⟩ := activation_locals ha
  obtain ⟨h, fr', caller', tl', ws, h1, h2, h3, h4⟩ := L.back
  rw [hf] at h2
  cases h2
  refine ⟨h, caller, tl, ws, h1, hr, h3, ?_⟩
  obtain ⟨h', b0, k1, _, _, _, _, k2⟩ := S.head
  rw [h1] at k1
  cases k1
  unfold Result at h4
  unfold Returned
  cases e : h.ret with
  | none =>
    rw [e] at h4
    cases v with
    | none => exact h4
    | some v => exact h4
  | some t =>
    rw [e] at h4 k2
    cases v with
    | none => exact h4
    | some v =>
      dsimp only at h4 ⊢
      by_cases hb : byArea M.tab.types (some t) = true
      · rw [ite_eq_left hb] at h4 k2 ⊢
        obtain ⟨out, xs, rfl, _⟩ := k2
        obtain ⟨h5, h6, fr'', tl'', o, h7, h8, h9⟩ := h4
        rw [hf] at h7
        cases h7
        rw [hl] at h8
        exact ⟨h5, h6, o, h8, h9⟩
      · rw [ite_eq_right hb] at h4 ⊢
        exact h4

end WasmLeaf

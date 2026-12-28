import WasmLeaf.Plan

set_option autoImplicit false

namespace WasmLeaf

open Wasm (IntTy IntRel IntUn IntBin LoadOp StoreOp Memory Value ValTy Instr Label Body)
open Ir (IT Types Ty Val Key Op Act Tables Fixed Mem Region World Lay)

structure Pro where
  F : BitVec 32
  G : BitVec 32
  k : Nat
deriving DecidableEq, Repr

def Pro.holds (p : Pro) (c : Array Instr) (n : Nat) : Prop :=
  c[0]? = some (.globalGet 0) ∧ c[1]? = some (.i32Const p.F) ∧ c[2]? = some (.intRel .i32 .ltU) ∧ c[3]? = some (.globalGet 0) ∧
  c[4]? = some (.i32Const p.F) ∧ c[5]? = some (.intBin .i32 .sub) ∧ c[6]? = some (.localTee p.k) ∧ c[7]? = some (.i32Const p.G) ∧
  c[8]? = some (.intRel .i32 .ltU) ∧ c[9]? = some (.intBin .i32 .or) ∧ c[10]? = some (.if_ .empty) ∧ p.k < n

instance (p : Pro) (c : Array Instr) (n : Nat) : Decidable (p.holds c n) := by unfold Pro.holds; infer_instance

def Pro.find (c : Array Instr) : Option Pro :=
  match (c[1]? : Option Instr), (c[6]? : Option Instr), (c[7]? : Option Instr) with
  | some (.i32Const F), some (.localTee k), some (.i32Const G) => some ⟨F, G, k⟩
  | _, _, _ => none

inductive Arm | bare | told (x s : BitVec 32) (h : Nat)

def Arm.holds (P : Prog) (c : Array Instr) : Arm → Prop
  | .bare => c[11]? = some .unreachable
  | .told x s h => c[11]? = some (.i32Const x) ∧ c[12]? = some (.globalSet 0) ∧ c[13]? = some (.i32Const 5) ∧ c[14]? = some (.i32Const s) ∧
      c[15]? = some (.call h) ∧ P.handler = some h

instance (P : Prog) (c : Array Instr) (m : Arm) : Decidable (m.holds P c) := by cases m <;> (unfold Arm.holds; infer_instance)

def Arm.find (c : Array Instr) : Arm :=
  match (c[11]? : Option Instr), (c[14]? : Option Instr), (c[15]? : Option Instr) with
  | some (.i32Const x), some (.i32Const s), some (.call h) => .told x s h
  | _, _, _ => .bare

def bit32 (b : Bool) : BitVec 32 := if b then 1 else 0

theorem or_ne {v F G : BitVec 32} (h : v.toNat < F.toNat + G.toNat) :
    (bit32 (IntRel.ltU.eval v F)) ||| (bit32 (IntRel.ltU.eval (v - F) G)) ≠ 0 := by
  by_cases h1 : v.toNat < F.toNat
  · have : IntRel.ltU.eval v F = true := (ultN v F).mpr h1
    rw [this]
    cases IntRel.ltU.eval (v - F) G <;> decide
  · have : IntRel.ltU.eval (v - F) G = true := by
      rw [ultN, BitVec.toNat_sub]
      have := v.isLt; have := F.isLt
      omega
    rw [this]
    cases IntRel.ltU.eval v F <;> decide

theorem tight_runs {P : Prog} {w : Nat} {body : Body} {p : Pro} {m : Arm} {a : Wasm.State} {ar : Nat} {L : List Value} {rest : List Wasm.Frame}
    {v : BitVec 32} {gs : List Value} (hb : P.mod.body? w = some body) (hp : p.holds body.code L.length) (hm : m.holds P body.code)
    (hs : (body.span 10).isSome = true) (hf : a.frames = ⟨w, 0, ar, L, [], []⟩ :: rest) (hg : a.globals = .i32 v :: gs)
    (hv : v.toNat < p.F.toNat + p.G.toNat) :
    ∃ b, Wasm.Steps P.mod a b ∧ ((∃ st, Tells P .stackOverflow st b) ∨ Wasm.step P.mod b = .trap .unreachable) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, hk⟩ := hp
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hs
  have go : ∀ {s t : Wasm.State} {fr : Wasm.Frame} {i : Instr} {u : Wasm.State}, s.frames = fr :: rest → fr.fn = w →
      body.code[fr.pc]? = some i → Wasm.exec P.mod body s fr rest i = .next t → Wasm.Steps P.mod t u → Wasm.Steps P.mod s u := by
    intro s t fr i u h1 h2 h3 h4 h5
    exact .more ((Wasm.step_eq h1 (h2 ▸ hb) h3).trans h4) h5
  have h0 : a.globals[0]? = some (.i32 v) := by rw [hg]; rfl
  let L' := L.set p.k (.i32 (v - p.F))
  let l : Label := ⟨e.stop + 1, 0, 0⟩
  have start : ∀ {u : Wasm.State}, Wasm.Steps P.mod { a with frames := ⟨w, 11, ar, L', [], [l]⟩ :: rest } u → Wasm.Steps P.mod a u := by
    intro u hu
    refine go (t := { a with frames := ⟨w, 1, ar, L, [.i32 v], []⟩ :: rest }) hf rfl c0 (by unfold Wasm.exec; dsimp only; rw [h0]; rfl) ?_
    refine go (t := { a with frames := ⟨w, 2, ar, L, [.i32 p.F, .i32 v], []⟩ :: rest }) rfl rfl c1 rfl ?_
    refine go (t := { a with frames := ⟨w, 3, ar, L, [.i32 (bit32 (IntRel.ltU.eval v p.F))], []⟩ :: rest }) rfl rfl c2 rfl ?_
    refine go (t := { a with frames := ⟨w, 4, ar, L, [.i32 v, .i32 (bit32 (IntRel.ltU.eval v p.F))], []⟩ :: rest }) rfl rfl c3
      (by unfold Wasm.exec; dsimp only; rw [h0]; rfl) ?_
    refine go (t := { a with frames := ⟨w, 5, ar, L, [.i32 p.F, .i32 v, .i32 (bit32 (IntRel.ltU.eval v p.F))], []⟩ :: rest }) rfl rfl c4 rfl ?_
    refine go (t := { a with frames := ⟨w, 6, ar, L, [.i32 (v - p.F), .i32 (bit32 (IntRel.ltU.eval v p.F))], []⟩ :: rest }) rfl rfl c5 rfl ?_
    refine go (t := { a with frames := ⟨w, 7, ar, L', [.i32 (v - p.F), .i32 (bit32 (IntRel.ltU.eval v p.F))], []⟩ :: rest }) rfl rfl c6
      (by unfold Wasm.exec; dsimp only; rw [ite_eq_left hk]; rfl) ?_
    refine go (t := { a with frames := ⟨w, 8, ar, L', [.i32 p.G, .i32 (v - p.F), .i32 (bit32 (IntRel.ltU.eval v p.F))], []⟩ :: rest }) rfl rfl c7 rfl ?_
    refine go (t := { a with frames := ⟨w, 9, ar, L', [.i32 (bit32 (IntRel.ltU.eval (v - p.F) p.G)), .i32 (bit32 (IntRel.ltU.eval v p.F))], []⟩ :: rest })
      rfl rfl c8 rfl ?_
    refine go (t := { a with frames := ⟨w, 10, ar, L', [.i32 (bit32 (IntRel.ltU.eval v p.F) ||| bit32 (IntRel.ltU.eval (v - p.F) p.G))], []⟩ :: rest })
      rfl rfl c9 rfl ?_
    refine go rfl rfl c10 ?_ hu
    unfold Wasm.exec
    dsimp only
    rw [he]
    dsimp only
    rw [ite_eq_left (or_ne hv)]
    rfl
  cases m with
  | bare =>
    refine ⟨_, start (.here _), .inr ?_⟩
    rw [Wasm.step_eq (s := { a with frames := ⟨w, 11, ar, L', [], [l]⟩ :: rest }) rfl hb hm]
    rfl
  | told x s h =>
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hm
    refine ⟨{ a with globals := .i32 x :: gs, frames := ⟨w, 15, ar, L', [.i32 s, .i32 5], [l]⟩ :: rest }, start ?_, .inl ?_⟩
    · refine go (t := { a with frames := ⟨w, 12, ar, L', [.i32 x], [l]⟩ :: rest }) rfl rfl d1 rfl ?_
      refine go (t := { a with globals := .i32 x :: gs, frames := ⟨w, 13, ar, L', [], [l]⟩ :: rest }) rfl rfl d2
        (by unfold Wasm.exec; dsimp only; rw [hg]; rfl) ?_
      refine go (t := { a with globals := .i32 x :: gs, frames := ⟨w, 14, ar, L', [.i32 5], [l]⟩ :: rest }) rfl rfl d3 rfl ?_
      exact go rfl rfl d4 rfl (.here _)
    · have hs : s = BitVec.ofNat 32 s.toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      by_cases hn : s.toNat < 2 ^ 32 - 1
      · exact ⟨some s.toNat, .inr ⟨h, body, _, rest, s.toNat, [], d6, rfl, hb, d5, by rw [← hs]; rfl, .inl ⟨rfl, hn⟩⟩⟩
      · exact ⟨none, .inr ⟨h, body, _, rest, s.toNat, [], d6, rfl, hb, d5, by rw [← hs]; rfl, .inr ⟨by have := s.isLt; omega, .inl rfl⟩⟩⟩

def regs (B : Nat) : List Lay → List Nat → List Region
  | l :: ls, o :: os => ⟨BitVec.ofNat 64 (B + o), l.size, .slot⟩ :: regs B ls os
  | _, _ => []

def clearOf (o n : Nat) : List Lay → List Nat → Bool
  | l :: ls, q :: os => decide (o ≠ q) && (decide (o + n ≤ q) || decide (q + l.size ≤ o)) && clearOf o n ls os
  | _, _ => true

def slotsFit (F : Nat) : List Lay → List Nat → Bool
  | [], [] => true
  | l :: ls, o :: os => decide (o < F ∧ o + l.size ≤ F ∧ 16 % l.align = 0 ∧ o % l.align = 0) && clearOf o l.size ls os && slotsFit F ls os
  | _, _ => false

theorem regs_in {B F : Nat} : ∀ {ls : List Lay} {os : List Nat}, slotsFit F ls os = true → ∀ r ∈ regs B ls os,
    ∃ o, r.base = BitVec.ofNat 64 (B + o) ∧ o < F ∧ o + r.size ≤ F ∧ r.kind = .slot := by
  intro ls
  induction ls with
  | nil => intro os h r hr; cases os <;> cases hr
  | cons l ls ih =>
    intro os h r hr
    cases os with
    | nil => cases hr
    | cons o os =>
      simp only [slotsFit, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨o, rfl, h.1.1.1, h.1.1.2.1, rfl⟩
      · exact ih h.2 r hr

theorem clear_apart {B F o n : Nat} (hB : B + F < 2 ^ 64) (ho : o < F) : ∀ {ls : List Lay} {os : List Nat}, clearOf o n ls os = true →
    slotsFit F ls os = true → ∀ r ∈ regs B ls os, r.apart ⟨BitVec.ofNat 64 (B + o), n, .slot⟩ = true := by
  intro ls
  induction ls with
  | nil => intro os _ _ r hr; cases os <;> cases hr
  | cons l ls ih =>
    intro os h k r hr
    cases os with
    | nil => cases hr
    | cons q os =>
      simp only [clearOf, slotsFit, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h k
      rcases List.mem_cons.mp hr with rfl | hr
      · obtain ⟨⟨h1, h2⟩, _⟩ := h
        have e1 : (BitVec.ofNat 64 (B + o)).toNat = B + o := by rw [BitVec.toNat_ofNat]; omega
        have e2 : (BitVec.ofNat 64 (B + q)).toNat = B + q := by rw [BitVec.toNat_ofNat]; omega
        unfold Region.apart
        rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, bne_iff_ne]
        dsimp only
        rw [e1, e2]
        refine ⟨fun e => ?_, by omega⟩
        have := congrArg BitVec.toNat e
        rw [e1, e2] at this
        omega
      · exact ih h.2 k.2 r hr

theorem place_ok {B F : Nat} (h0 : 0 < B) (h16 : B % 16 = 0) (hB : B + F < 2 ^ 64) : ∀ {ls : List Lay} {os : List Nat} {live : List Region},
    slotsFit F ls os = true → (∀ q ∈ live, ∀ r ∈ regs B ls os, r.apart q = true) →
    Ir.place ls (os.map fun o => BitVec.ofNat 64 (B + o)) live = some (regs B ls os) := by
  intro ls
  induction ls with
  | nil => intro os live h _; cases os with | nil => rfl | cons o os => cases h
  | cons l ls ih =>
    intro os live h hl
    cases os with
    | nil => cases h
    | cons o os =>
      simp only [slotsFit, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨h1, h2, h3, h4⟩, h5⟩, h6⟩ := h
      have e1 : (BitVec.ofNat 64 (B + o)).toNat = B + o := by rw [BitVec.toNat_ofNat]; omega
      unfold regs
      rw [List.map_cons]
      unfold Ir.place
      dsimp only
      rw [ite_eq_left, ih h6]
      · rfl
      · intro q hq r hr
        rcases List.mem_cons.mp hq with rfl | hq
        · exact clear_apart hB h1 h5 h6 r hr
        · exact hl q hq r (List.mem_cons_of_mem _ hr)
      · refine ⟨fun e => ?_, ?_, by rw [e1]; omega, List.all_eq_true.mpr fun q hq => hl q hq _ (List.mem_cons_self ..)⟩
        · have := congrArg BitVec.toNat e
          rw [e1] at this
          have h0' : (0 : BitVec 64).toNat = 0 := rfl
          omega
        · rw [e1]
          obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero h3
          obtain ⟨d, hd⟩ := Nat.dvd_of_mod_eq_zero h16
          obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero h4
          apply Nat.mod_eq_zero_of_dvd
          exact ⟨c * d + u, by rw [hd, hu, hc, Nat.mul_add, Nat.mul_assoc]⟩

theorem apart_comm {a b : Region} (h : a.apart b = true) : b.apart a = true := by
  unfold Region.apart at h ⊢
  rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, bne_iff_ne] at h ⊢
  exact ⟨fun e => h.1 e.symm, h.2.symm⟩

theorem regs_pair {B F : Nat} (hB : B + F < 2 ^ 64) : ∀ {ls : List Lay} {os : List Nat}, slotsFit F ls os = true →
    (regs B ls os).Pairwise fun a b => a.apart b = true := by
  intro ls
  induction ls with
  | nil => intro os _; cases os <;> exact .nil
  | cons l ls ih =>
    intro os h
    cases os with
    | nil => exact .nil
    | cons o os =>
      simp only [slotsFit, Bool.and_eq_true, decide_eq_true_eq] at h
      exact .cons (fun r hr => apart_comm (clear_apart hB h.1.1.1 h.1.2 h.2 r hr)) (ih h.2)

def High (a : Wasm.State) (m : Mem) : Prop := ∀ r ∈ m.live, sp a ≤ r.base.toNat ∧ r.base.toNat + r.size ≤ a.mem.size

theorem high_apart {P : Prog} {a : Wasm.State} {m : Mem} (h : High a m) (hm : MemOk P (sp a) m a.mem) {B F : Nat}
    (hB : B + F ≤ sp a ∨ B = 2 ^ 32 + 16) (hF : B + F < 2 ^ 64) {ls : List Lay} {os : List Nat} (hs : slotsFit F ls os = true) :
    ∀ q ∈ m.live, ∀ r ∈ regs B ls os, r.apart q = true := by
  intro q hq r hr
  obtain ⟨o, h1, h2, h3, _⟩ := regs_in hs r hr
  have e1 : r.base.toNat = B + o := by rw [h1, BitVec.toNat_ofNat]; omega
  obtain ⟨h4, h5⟩ := h q hq
  have h6 := hm.size.2
  unfold Region.apart
  rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, bne_iff_ne, e1]
  refine ⟨fun e => ?_, by omega⟩
  have := congrArg BitVec.toNat e
  rw [e1] at this
  omega

theorem mem_open {P : Prog} {a : Wasm.State} {m : Mem} (hm : MemOk P (sp a) m a.mem) {rs : List Region} (hp : rs.Pairwise fun a b => a.apart b = true)
    (hx : ∀ q ∈ m.live, ∀ r ∈ rs, r.apart q = true) (hr : ∀ r ∈ rs, r.base.toNat + r.size ≤ a.mem.size) :
    MemR P (sp a) rs m a.mem (m.open rs) a.mem := by
  refine ⟨⟨List.pairwise_append.mpr ⟨hp, hm.ok.apart, fun r h1 q h2 => hx q h2 r h1⟩, ?_, ?_⟩, ?_, rfl, rfl, fun x b h _ _ => h⟩
  · intro r h
    rcases List.mem_append.mp h with h | h
    · have := hr r h; have := hm.size.2; omega
    · exact hm.ok.fits r h
  · intro x b h
    obtain ⟨r, h1, h2⟩ := hm.ok.tidy x b h
    exact ⟨r, List.mem_append_right _ h1, h2⟩
  · intro r h i hi
    rcases List.mem_append.mp h with h | h
    · have h1 := hr r h
      have h2 := hm.size.2
      have e : (r.base + BitVec.ofNat 64 i).toNat = r.base.toNat + i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      refine ⟨⟨_, by unfold Memory.fn; rw [e, ite_eq_left (by omega)]⟩, fun b hb => ?_⟩
      · obtain ⟨q, h3, h4⟩ := hm.ok.tidy _ b hb
        have h5 := hx q h3 r h
        rw [has_iff, e] at h4
        unfold Region.apart at h5
        rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h5
        omega
    · exact hm.agree r h i hi

end WasmLeaf

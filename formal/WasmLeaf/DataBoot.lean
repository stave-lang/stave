import Wasm.Run
import WasmLeaf.CloseWhole
import WasmLeaf.Data
import WasmLeaf.DataClosed

set_option autoImplicit false

namespace WasmLeaf

open Ir (World FnId)

def boot0 (P : Prog) (u n left : Nat) : Option Wasm.State :=
  (P.mod.globals0).map fun gs => ⟨[outerFrame u n], gs, P.mod.memory0, left⟩

theorem boot_ok {P : Prog} {W : World} {M : Ir.Module} {u left : Nat} {t : Wasm.FuncTy} {a : Wasm.State} (hs : stackOk P = true)
    (hd : dataOk P M.tab = true) (hW : Placed P W) (ht : P.mod.sig? u = some t) (hl : left ≤ P.limit + 1)
    (ha : boot0 P u t.results.length left = some a) : Boot P M u (Ir.image (pieces P M.tab)) a := by
  unfold boot0 at ha
  obtain ⟨gs, hg, rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨⟨v, gs', e⟩, h1, h2, h3, h4, _⟩ := start_enter (a := ⟨[outerFrame u t.results.length], gs, P.mod.memory0, left⟩) hs hd hW rfl hg
  refine ⟨⟨t, ht, rfl⟩, ⟨v, gs', e, ?_, ?_, ?_⟩, h4, hl⟩ <;>
  · have : sp ⟨[outerFrame u t.results.length], gs, P.mod.memory0, left⟩ = v.toNat := by
      unfold sp Wasm.State.sp?
      rw [e]
      rfl
    omega

theorem place_put (l : List UInt8) : ∀ (b : Ir.Bytes) (a n : Nat),
    (l.foldl (fun (x : Ir.Bytes × Nat) v => (x.1.insert x.2 v, x.2 + 1)) (b, a)).1 = (Wasm.Memory.put ⟨b, n⟩ a l).bytes := by
  induction l with
  | nil => intro b a n; rfl
  | cons v l ih => intro b a n; exact ih (b.insert a v) (a + 1) n

theorem place_eq {m : Wasm.Memory} {d : Wasm.Data} (h : d.offset.toNat + d.bytes.size ≤ m.size) :
    m.place d = some (m.put d.offset.toNat d.bytes.data.toList) := by
  unfold Wasm.Memory.place
  rw [ite_eq_left h]
  have e := place_put d.bytes.data.toList m.bytes d.offset.toNat m.pages
  rw [← Array.foldl_toList]
  have hp := Wasm.Memory.put_pages d.bytes.data.toList m d.offset.toNat
  cases hq : m.put d.offset.toNat d.bytes.data.toList with
  | mk b n =>
    rw [hq] at hp e
    simp only at hp e
    rw [hp]
    exact congrArg (fun x => some (Wasm.Memory.mk x m.pages)) e

theorem places_eq (ds : List Wasm.Data) : ∀ (m : Wasm.Memory), (∀ d ∈ ds, d.offset.toNat + d.bytes.size ≤ m.size) →
    ds.foldlM Wasm.Memory.place m = some (ds.foldl (fun m d => m.put d.offset.toNat d.bytes.data.toList) m) := by
  induction ds with
  | nil => intro m _; rfl
  | cons d ds ih =>
    intro m h
    rw [List.foldlM_cons, place_eq (h d List.mem_cons_self)]
    exact ih _ fun x hx => by rw [Wasm.Memory.put_size]; exact h x (List.mem_cons_of_mem _ hx)

def elemsInside (M : Wasm.Module) : Bool := M.elems.all fun e => decide (e.offset.toNat + e.funcs.length ≤ M.tableSize)

theorem instance_eq {P : Prog} {T : Ir.Tables} {left : Nat} (hs : stackOk P = true) (hd : dataOk P T = true)
    (he : elemsInside P.mod = true) : ∃ gs, P.mod.globals0 = some gs ∧ P.mod.instance left = some ⟨[], gs, P.mod.memory0, left⟩ := by
  simp only [stackOk, Bool.and_eq_true, decide_eq_true_eq] at hs
  have hg := hs.1.2
  have hd : P.mod.dataInside = true := by
    simp only [dataOk, Bool.and_eq_true] at hd
    exact hd.1.1.1.1.1
  refine ⟨[.i32 (BitVec.ofNat 32 P.hi)], by unfold Wasm.Module.globals0; rw [hg]; rfl, ?_⟩
  unfold Wasm.Module.instance
  rw [hg]
  have h1 := places_eq P.mod.data (Wasm.Memory.fresh ((P.mod.memory.map (·.min)).getD 0)) (fun d h => by
    have := List.all_eq_true.mp hd d h
    exact of_decide_eq_true this)
  have h2 : (P.mod.elems.all fun e => decide (e.offset.toNat + e.funcs.length ≤ P.mod.tableSize)) = true := he
  simp only [List.mapM_cons, List.mapM_nil, Wasm.constant, h2, guard, h1, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def, ite_true]
  rfl

def programOk (P : Prog) (M : Ir.Module) (c : Closed) (g : FnId) (u : Nat) (e : Tail) : Bool :=
  stackOk P && dataOk P M.tab && elemsInside P.mod && c.shut.getD g false && outer P M g u e

theorem program_ok {n size u left : Nat} {P : Prog} {W : World} {M : Ir.Module} {H : Type} {host : Host H} {c : Answer} {g : FnId}
    {e : Tail} (sound : ∀ f gs, c f = .ok gs → GoalAt n P W M (fun _ => gs) f)
    (h : programOk P M (c.table size).closed g u e = true) (hW : Placed P W) (hl : left ≤ P.limit + 1) (h0 : H) :
    ∃ s a, P.mod.instance left = some s ∧ s.enter P.mod u [] = some a ∧
      Loaded P W M.tab (Ir.image (pieces P M.tab)) ∧
      (Fault P a ∨ ∃ ch s0, Ir.start M ch g [] (Ir.image (pieces P M.tab)) = some s0 ∧ Finish P M W host g e s0 (a, h0)) := by
  simp only [programOk, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h5⟩, h3⟩, h4⟩ := h
  have ht : ∃ t b, P.mod.sig? u = some t ∧ P.mod.body? u = some b ∧ b.locals = [] := by
    unfold outer at h4
    split at h4
    · rename_i e3 e4
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
      exact ⟨_, _, e3, e4, h4.1.1.2⟩
    · cases h4
  obtain ⟨t, b, ht, hb, hn⟩ := ht
  obtain ⟨gs, hg, hi⟩ := instance_eq (left := left) h1 h2 h5
  have ha : boot0 P u t.results.length left = some ⟨[outerFrame u t.results.length], gs, P.mod.memory0, left⟩ := by
    unfold boot0
    rw [hg]
    rfl
  refine ⟨_, _, hi, ?_, (dataOk_loads h2 hW (Nat.le_refl _)).2,
    outer_run (closed_all sound h3) h4 (boot_ok h1 h2 hW ht hl ha) h0⟩
  unfold Wasm.State.enter Wasm.Module.activation
  rw [hb, ht]
  show some _ = some _
  rw [hn]
  rfl

end WasmLeaf

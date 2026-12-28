import WasmLeaf.CallRead
import WasmLeaf.MemRel

set_option autoImplicit false

namespace WasmLeaf.Path

open Wasm (LoadOp StoreOp Memory Value ValTy Instr)
open Ir (World Mem Val FnId Ty Types Region Vid Dest IT)

def inT (na nv : Nat) : Tm → Bool
  | .atom n => decide (n < na)
  | .const _ => true
  | .bin _ _ a b => inT na nv a && inT na nv b
  | .rel _ _ a b => inT na nv a && inT na nv b
  | .un _ _ a => inT na nv a
  | .low a => inT na nv a
  | .sext _ a => inT na nv a
  | .load _ v a => decide (v ≤ nv) && inT na nv a
  | .ite c a b => inT na nv c && (inT na nv a && inT na nv b)

structure Same (na nv : Nat) (θ θ' : Env) : Prop where
  atom : ∀ n, n < na → θ'.atom n = θ.atom n
  mem : ∀ v, v ≤ nv → θ'.mem v = θ.mem v

theorem Same.eval {na nv : Nat} {θ θ' : Env} (h : Same na nv θ θ') : ∀ {t : Tm}, inT na nv t = true → eval θ' t = eval θ t := by
  intro t
  induction t with
  | atom n => intro k; exact h.atom n (of_decide_eq_true k)
  | const v => intro _; rfl
  | bin t op a b ha hb =>
    intro k
    have k := Bool.and_eq_true_iff.mp k
    simp only [WasmLeaf.eval, ha k.1, hb k.2]
  | rel t op a b ha hb =>
    intro k
    have k := Bool.and_eq_true_iff.mp k
    simp only [WasmLeaf.eval, ha k.1, hb k.2]
  | un t op a ha => intro k; simp only [WasmLeaf.eval, ha k]
  | low a ha => intro k; simp only [WasmLeaf.eval, ha k]
  | sext n a ha => intro k; simp only [WasmLeaf.eval, ha k]
  | load op v a ha =>
    intro k
    have k := Bool.and_eq_true_iff.mp k
    simp only [WasmLeaf.eval, ha k.2, h.mem v (of_decide_eq_true k.1)]
  | ite c a b hc ha hb =>
    intro k
    have k := Bool.and_eq_true_iff.mp k
    have k2 := Bool.and_eq_true_iff.mp k.2
    simp only [WasmLeaf.eval, hc k.1, ha k2.1, hb k2.2]

def inS (na nv : Nat) (ss : List SV) : Bool := ss.all fun s => inT na nv s.tm

def inK (k : Know) : Bool :=
  decide (0 < k.atoms) && k.facts.all (fun f => inT k.atoms k.ver f.1) && k.spans.all (fun s => inT k.atoms k.ver s.1) &&
    k.cells.all fun s => inT k.atoms k.ver s.2.2.tm

def inE (na nv : Nat) (e : VEnv) : Bool := e.all fun x => inS na nv x.2.2

def closed (k : Know) (p : Pt) (w : Spot) : Bool :=
  inK k && inE k.atoms k.ver p.env && inS k.atoms k.ver w.locals && inS k.atoms k.ver w.stack

theorem Same.vals {na nv : Nat} {θ θ' : Env} (h : Same na nv θ θ') {ss : List SV} (k : inS na nv ss = true) :
    ss.map (val θ') = ss.map (val θ) := by
  refine List.map_congr_left fun s hs => ?_
  have := h.eval (List.all_eq_true.mp k s hs)
  unfold val
  rw [this]

theorem Same.is {na nv : Nat} {θ θ' : Env} (h : Same na nv θ θ') {sh : Sh} {x : Val} {ss : List SV} (k : inS na nv ss = true)
    (hx : Is θ sh x ss) : Is θ' sh x ss := by
  have k := fun s hs => h.eval (List.all_eq_true.mp k s hs)
  cases sh with
  | int it =>
    obtain ⟨z, a, rfl, rfl, hi, hn⟩ := hx
    exact ⟨z, a, rfl, rfl, ⟨hi.fits, (k _ (List.mem_singleton.mpr rfl)).trans hi.ev⟩, hn⟩
  | bool =>
    obtain ⟨z, a, rfl, rfl, e⟩ := hx
    exact ⟨z, a, rfl, rfl, (k _ (List.mem_singleton.mpr rfl)).trans e⟩
  | ptr =>
    obtain ⟨z, a, rfl, rfl, e⟩ := hx
    exact ⟨z, a, rfl, rfl, (k _ (List.mem_singleton.mpr rfl)).trans e⟩
  | fat =>
    obtain ⟨z, n, a, b, rfl, rfl, e1, e2⟩ := hx
    exact ⟨z, n, a, b, rfl, rfl, (k _ (List.mem_cons_self ..)).trans e1, (k _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))).trans e2⟩
  | code =>
    obtain ⟨z, n, a, b, rfl, rfl, e1, e2⟩ := hx
    exact ⟨z, n, a, b, rfl, rfl, (k _ (List.mem_cons_self ..)).trans e1, (k _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl))).trans e2⟩

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {a : α} {b : β} (h : l.lookup a = some b) : ∃ x ∈ l, x.2 = b := by
  induction l with
  | nil => cases h
  | cons x l ih =>
    rw [List.lookup_cons] at h
    split at h
    · cases h; exact ⟨x, List.mem_cons_self .., rfl⟩
    · obtain ⟨y, h1, h2⟩ := ih h
      exact ⟨y, List.mem_cons_of_mem _ h1, h2⟩

theorem Same.env {na nv : Nat} {θ θ' : Env} (h : Same na nv θ θ') {e : VEnv} (k : inE na nv e = true) {r : Ir.Env}
    (he : EnvOk θ e r) : EnvOk θ' e r := by
  intro v a hv
  obtain ⟨x, h1, h2⟩ := he v a hv
  obtain ⟨y, h3, h4⟩ := lookup_mem hv
  exact ⟨x, h1, h.is (by have := List.all_eq_true.mp k y h3; rwa [h4] at this) h2⟩

theorem Same.facts {na nv : Nat} {θ θ' : Env} (h : Same na nv θ θ') {fs : List Fact} (k : fs.all (fun f => inT na nv f.1) = true)
    (hf : Holds θ fs) : Holds θ' fs := fun f hm => by
  rw [h.eval (List.all_eq_true.mp k f hm)]
  exact hf f hm

theorem Same.scr {na nv : Nat} {θ θ' : Env} (h : Same na nv θ θ') (hn : 0 < na) {need : Nat} {offs : List (Nat × Nat)} {x : Nat} :
    Scr θ' need offs x ↔ Scr θ need offs x := by
  unfold Scr
  rw [h.atom 0 hn]

theorem Same.spans {θ θ' : Env} {k : Know} (h : Same k.atoms k.ver θ θ') (hn : 0 < k.atoms) {v : Nat} {ss : List (Tm × Nat)}
    (i : ss.all (fun f => inT k.atoms k.ver f.1) = true) {g g' : Memory} (hz : g.size ≤ g'.size) (hf : ∀ p ∈ ss, SpanOk θ g k p)
    {fs : List Fact} {cs : List (Nat × LoadOp × SV)} {n : Nat} {ts : List (Tm × Nat)} :
    ∀ p ∈ ss, SpanOk θ' g' ⟨fs, ts, cs, n, v, k.need, k.offs, k.cap⟩ p := fun f hm => by
  obtain ⟨h1, h2, h3, h4⟩ := hf f hm
  unfold SpanOk
  rw [h.eval (List.all_eq_true.mp i f hm)]
  exact ⟨h1, Nat.le_trans h2 hz, h3, fun j hj => fun e => h4 j hj ((h.scr hn).mp e)⟩

theorem Keeps.write {P : Prog} {M : Ir.Module} {f : FnId} {own : List Region} {m0 m : Mem} {a0 a b : Wasm.State} {x : Ir.Word}
    {bs : List UInt8} (K : Keeps P M f own m0 a0 m a) (hr : m.reach x bs.length true = none) (hn : bs.length ≠ 0)
    (hg : b.globals = a.globals) (hm : b.mem = a.mem.put x.toNat bs) : Keeps P M f own m0 a0 (m.write x (Ir.cells bs)) b := by
  have hs : sp b = sp a := sp_congr hg
  have hl : (m.write x (Ir.cells bs)).live = m.live := Ir.Mem.write_live _ _ _
  have R : MemR P 0 [] m a.mem (m.write x (Ir.cells bs)) (a.mem.put x.toNat bs) :=
    MemR.write (sl := []) ⟨K.mem.ok, K.mem.agree, rfl, rfl, fun _ _ h _ _ => h⟩ (fun _ h => nomatch h) hr hn
  have hz : b.mem.size = a.mem.size := by rw [hm]; exact Wasm.Memory.put_size _ _ _
  refine ⟨by rw [hg]; exact K.globals, by rw [hs]; exact K.align, by rw [hs]; exact K.low, by rw [hs]; exact K.down, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨R.ok, by rw [hm]; exact R.agree, by rw [hz]; exact K.mem.size, ?_⟩
    rw [hl, hs, hz]
    exact K.mem.off
  · rw [hl, hs]; exact K.mine
  · rw [hl]; exact K.live
  · rw [hl]; exact K.slots
  · rw [hz]; exact K.size
  · intro y c h1 h2 h3 h4
    rw [hm]
    refine R.kept y c (K.kept y c h1 h2 h3 h4) (fun h => absurd h.2 (Nat.not_lt_zero _)) fun r h5 => ?_
    cases h6 : r.has y 1 with
    | false => rfl
    | true =>
      exfalso
      rcases K.live r h5 with h7 | h7 | h7
      · rw [h3 r h7] at h6; cases h6
      · have := (K.mine r h7).2.2 y h6
        exact h2 ⟨Nat.le_trans K.low this.1, this.2⟩
      · rcases h7.2 y h6 with h8 | ⟨q, h8, h9⟩
        · rw [h1] at h8; cases h8
        · rw [h3 q h8] at h9; cases h9

theorem close_nil (m : Mem) : m.close [] = m := by
  show Mem.mk m.bytes (m.live.filter fun x => decide (x ∉ [])) m.thread = m
  rw [List.filter_eq_self.mpr fun x _ => decide_eq_true List.not_mem_nil]

end WasmLeaf.Path

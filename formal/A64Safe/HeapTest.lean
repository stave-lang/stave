import A64Safe.HeapEnd
import A64Safe.HeapTac
import A64Safe.HeapRow

set_option autoImplicit false
set_option linter.unusedVariables false

namespace A64Safe.HeapTest

open A64 A64Run A64Safe A64Safe.Heap

def one : Shape := ⟨16, [(0, .link 0 true true none), (8, .val .w 0)], [], true, false⟩

variable (T : Nat → BitVec 64 → Prop) (g : Nat → BitVec 64 → BitVec 64) (rk : BitVec 64 → Nat) (top : Nat)

def env : Env1 := ⟨[], [one], T, g, rk, top, [], []⟩

def node : Heap.Note := .obj 0 (.at (.var .x 0)) none

theorem right_len (a : BitVec 64) (i n : BitVec 32) (h : i.toNat < n.toNat) (hb : a.toNat + 4 * n.toNat < 2 ^ 64) :
    (a + (i.setWidth 64 <<< 2) - a).toNat + 4 ≤ 4 * n.toNat := by heap_vc

theorem wrong_len : ¬ ∀ (a : BitVec 64) (i n : BitVec 32), i.toNat ≤ n.toNat → a.toNat + 4 * n.toNat < 2 ^ 64 →
    (a + (i.setWidth 64 <<< 2) - a).toNat + 4 ≤ 4 * n.toNat := by
  intro h
  exact absurd (h 0#64 0#32 0#32 (by decide) (by decide)) (by decide)

example (a : BitVec 64) (i n : BitVec 32) (h : i.toNat ≤ n.toNat) (hb : a.toNat + 4 * n.toNat < 2 ^ 64) : True := by
  fail_if_success
    have : (a + (i.setWidth 64 <<< 2) - a).toNat + 4 ≤ 4 * n.toNat := by heap_vc
  trivial

theorem right_null (a : BitVec 64) (h : ¬ a = 0#64 → T 0 a) (h0 : ¬ a = 0#64) : T 0 a := by heap_vc

example (a : BitVec 64) (h : ¬ a = 0#64 → T 0 a) : True := by
  fail_if_success
    have : T 0 a := by heap_vc
  trivial

theorem right_link (a v : BitVec 64) (k : Nat → Prop) (hv : rk v < rk a) (ht : ¬ v = 0#64 → T 0 v) (hk : k 5) :
    PutP (env T g rk top) 5 [] (envOf [.x a]) .x a v k (.obj 0 (.at (.var .x 0)) (some 0)) .put :=
  ⟨(BitVec.add_zero a).symm, hv, ht, hk⟩

theorem wrong_link (a v : BitVec 64) (k : Nat → Prop) : ¬ PutP (env T g rk top) 5 [] (envOf [.x a]) .x a v k node .safe := by
  intro h
  have h1 := h.1
  rw [show (a - refAt (env T g rk top) [] (envOf [Val.x a]) (.at (.var .x 0))) = 0#64 from BitVec.sub_self a] at h1
  exact absurd h1 (by decide)

theorem wrong_put (a v : BitVec 64) (k : Nat → Prop) (hv : rk v = rk a) :
    ¬ PutP (env T g rk top) 5 [] (envOf [.x a]) .x a v k (.obj 0 (.at (.var .x 0)) (some 0)) .put := by
  intro h
  exact absurd (show rk v < rk a from h.2.1) (by omega)

theorem wrong_late (a : BitVec 64) (N : Blocks1) : ¬ AtP (env T g rk top) (rk a) N [] (envOf [.x a]) 4 a node := by
  intro h
  exact absurd (show rk a < rk a from h.1.2) (Nat.lt_irrefl _)

def gives : Deal := { frees := some 0 }

theorem wrong_twice (a : BitVec 64) (h0 : ¬ a = 0#64) (L A : Nat) (N : Blocks1) (hN : ∀ n, ¬ N a n)
    (k : List (Heap.Note × Keep) → Nat → Nat → Blocks1 → Prop) :
    ¬ FreeH (env T g rk top) L A N gives [.val (.x a)] k [(.new (.at (.var .x 0)), .safe)] := by
  intro h
  obtain ⟨n, hn, _⟩ := (show ¬ a = 0#64 → ∃ n, N a n ∧ 0 < n from h.1) h0
  exact hN n hn

theorem wrong_gone (a : BitVec 64) (h0 : ¬ a = 0#64) (L : Nat) (N : Blocks1)
    (k : List (Heap.Note × Keep) → Nat → Nat → Blocks1 → Prop) :
    ¬ FreeH (env T g rk top) L (rk a) N gives [.val (.x a)] k [(node, .safe)] := by
  intro h
  exact absurd ((show ¬ a = 0#64 → T 0 a ∧ rk a < rk a from h.1.2) h0).2 (Nat.lt_irrefl _)

theorem wrong_new (a : BitVec 64) (N : Blocks1) (hN : ∀ n, N a n → n = 16) :
    ¬ AtP (env T g rk top) top N [] (envOf [.x a]) 4 (a + 16#64) (.new (.at (.var .x 0))) := by
  intro h
  obtain ⟨n, hn, hl⟩ := h
  have h2 := hN n hn
  have h3 : (a + 16#64 - refAt (env T g rk top) [] (envOf [Val.x a]) (.at (.var .x 0))) = 16#64 := A64Safe.off_back a 16#64
  rw [h3, h2] at hl
  exact absurd hl (by decide)

def lax : Heap.Plan := ⟨env T g rk top, fun _ _ _ _ _ _ => True, false, .x, 0, fun _ _ _ => [], false, 0⟩

theorem wrong_ask (a : BitVec 64) (L A : Nat) (N : Blocks1) (K : Nat → Env → Nat → Nat → Blocks1 → Prop) :
    ¬ MovesH (lax T g rk top) [] K [.ask 0 0, .load 0 ⟨.w, false, .w⟩ (.var .x 0)] 1 (envOf [.x a]) L A N [(.new (.at (.var .x 0)), .safe)] := by
  intro h
  obtain ⟨⟨n, hn, _⟩, _⟩ := h 0#64 0#64 (fun _ _ => False) A (Nat.le_refl _)
  exact hn

theorem wrong_open (a : BitVec 64) (L A : Nat) (N : Blocks1) (hN : ∀ n, N a n → n = 16) (K : Nat → Env → Nat → Nat → Blocks1 → Prop) :
    ¬ MovesH (lax T g rk top) [] K [.free (k := false), .load 0 ⟨.w, false, .w⟩ (.var .x 1)] 1 (envOf [.x a]) L A N [(.new (.at (.var .x 0)), .safe)] := by
  intro h
  obtain ⟨⟨n, hn, hl⟩, _⟩ := h (a + 16#64)
  have hl : (a + 16#64 - a).toNat + 4 ≤ n := hl
  rw [A64Safe.off_back a 16#64, hN n hn] at hl
  exact absurd hl (by decide)

theorem right_turn (n : BitVec 32) (h : ¬ n = 0#32) : Lx 1 [(n - 1#32).toNat] [n.toNat] := by
  show (n - 1#32).toNat < n.toNat ∨ (n - 1#32).toNat = n.toNat ∧ False
  heap_vc

theorem wrong_turn (n : BitVec 32) (ys : List Nat) : ¬ Lx 1 [n.toNat] [n.toNat] := by
  intro h
  exact h.elim (Nat.lt_irrefl _) And.right

theorem wrong_cap (n : Nat) : ¬ Small n 1 [n] := fun h => absurd h.1 (Nat.lt_irrefl _)

theorem wrong_div (a b : BitVec 32) (k : Prop) (h : b = 0#32) : ¬ trapB .udiv a b k := fun h' => h'.1 h

#guard HeapRow.isMine "fn f x 1 x 1 !malloc d65f03c0"
#guard !HeapRow.isMine "fn f x 1 t1 1 !malloc d65f03c0"
#guard HeapRow.isMine "fn f x 2 B:4:0:1:0 w 0 d65f03c0"

def parts (ks : List HeapRow.Kind) (shapes : List Shape := []) : Bool := HeapRow.apartOf { args := ks.map ((.x, ·)), shapes := shapes }

#guard parts [.obj 0 false, .buf { c := 8 } false] [⟨16, [], [⟨0, false, ⟨8, [], []⟩⟩], true, false⟩]
#guard parts [.buf { c := 8 } false, .buf { c := 8 } false]
#guard parts [.obj 0 false] [⟨16, [], [⟨0, false, ⟨8, [], []⟩⟩], true, false⟩]
#guard parts [.obj 0 false] [one]
#guard !parts [.buf { c := 8 } false, .word]
#guard !parts [.obj 0 false] [⟨16, [], [], true, false⟩]

#print axioms wrong_link
#print axioms wrong_twice
#print axioms wrong_new
#print axioms wrong_ask
#print axioms wrong_open

end A64Safe.HeapTest

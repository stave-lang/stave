import A64Safe.HeapEnd
import A64Safe.HeapTac
import A64Safe.HeapRow
import A64Safe.ChkWhole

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

def has (s a : String) : Bool := (s.splitOn a).length > 1

def frame_ (code : String) : String := s!"a9be7bfd 910003fd f9000bf3 2a0003f3 d2800200 @0 {code} f9400bf3 a8c27bfd d65f03c0 d42aa2c0"

def held_ : String := "fn held w 1 w 2 !malloc !free " ++ frame_ "b40000e0 f240041f 54000101 b9000013 b9400013 @1 2a1303e0"
def odd_ : String := "fn odd w 1 w 2 !malloc !free " ++ frame_ "b4000100 91000401 f240043f 54000101 b9000013 b9400013 @1 2a1303e0"
def late_ : String := "fn late w 1 w 2 !malloc !free " ++ frame_ "b4000100 f240041f 54000121 b9000013 aa0003f3 @1 b9400260 14000001"

def nears_ : String := "fn nears w 1 B:1:16::0 2 !malloc !free a9be7bfd 910003fd f9000bf3 aa0003f3 d2800200 @0 b40000d3 @1 2a1f03e0 f9400bf3 a8c27bfd d65f03c0 d42aa2c0"

def lent_ (g : Nat) : String := s!"pre r:0:4294967295 w:5:0:4503599627370496:{g}"

def told (p l : String) : String := match HeapRow.special l fun _ _ => (A64Safe.Chk.hushOf p l).toOption with
  | some (t, _) => t.lean
  | none => ""

#guard (A64Safe.Chk.hushOf (lent_ 4) held_).toOption.isSome
#guard has (told (lent_ 4) held_) "whole_ask_calm_h"

-- Unmodeled pointer field loaded from an object stays unknown (not a false .leaves witness), even with a .rodata global.
private def rowStr (l : String) : String := match HeapRow.special l with
  | some (t, _) => "\n".intercalate t.rows
  | none => ""

#guard let s := rowStr "fn unmodeled_ptr_load w 1 O:0:0 0 f9400408 b9400100 d65f03c0 ~16:-:- *01020304 &!0:.rodata"
  has s "\toutside\tunknown\t" && !has s ".leaves"

-- Modeled nullable link field dereference is still caught as input with a .leaves witness.
#guard let s := rowStr "fn modeled_null_link w 1 O:0:0 0 f9400008 b9400100 d65f03c0 ~16:0.L.0.1.0.-:-"
  has s "\tinput\t" && has s ".leaves"

-- Explicit null store followed by reload and dereference is still caught as input.
#guard let s := rowStr "fn written_null_deref w 1 O:0:0 0 f900041f f9400408 b9400100 d65f03c0 ~16:-:-"
  has s "\tinput\t" && has s ".leaves"
#guard has (told (lent_ 4) held_) "⟨5, 0, 4503599627370496, 4, false⟩"
#guard (A64Safe.Chk.hushOf (lent_ 0) held_).toOption.isNone
#guard (A64Safe.Chk.hushOf (lent_ 4) odd_).toOption.isNone
#guard has (told "" nears_) "→ False"
#guard !has (told "" nears_) "(0#64) - 0#64"
#guard !has (told "" held_) "theorem"
#guard !has (told (lent_ 4) late_) "theorem"

#guard A64Safe.Chk.patienceOf none == 24
#guard A64Safe.Chk.patienceOf (some "300") == 120
#guard A64Safe.Chk.patienceOf (some "1000") == 140

def at_ (i : Nat) : Ref := .at (.var .x i)

#guard parted (.new (at_ 0)) (.buf 1)
#guard parted (.obj 0 (at_ 0) none) (.obj 1 (at_ 1) none)
#guard !parted (.new (at_ 0)) (.new (at_ 1))
#guard !parted (.buf 0) (.buf 1)
#guard !parted (.obj 0 (at_ 0) none) (.obj 0 (at_ 1) none)

def moves_ : List Span := [{ at_ := 0, size := .arg 2, wr := true }, { at_ := 1, size := .arg 2 }]

theorem wrong_near (a : BitVec 64) (r : Ref) : ¬ ApartH [.val (.x a), .val (.x (a + 1#64)), .val (.x 8#64)] moves_ [(.new r, .safe), (.new r, .safe)] [(0, 1)] := by
  intro h
  have h1 : 8 ≤ (a - (a + 1#64)).toNat ∧ 8 ≤ (a + 1#64 - a).toNat := h.1 (show 0 < (8#64).toNat from by decide) (show 0 < (8#64).toNat from by decide)
  rw [A64Safe.off_back a 1#64] at h1
  exact absurd h1.2 (by decide)

theorem right_new (a v : BitVec 64) (N : Blocks1) (h : ¬ a = 0#64 → N a 32) (hf : ∀ (b : BitVec 64) (n : Nat), N b n → 0 < n → 0 < (64#64).toNat → ¬ b = v) :
    ¬ (0 < v.toNat ∧ v.toNat ≤ a.toNat ∧ a.toNat ≤ v.toNat) := by heap_vc

example (a v : BitVec 64) (N : Blocks1) (h : ¬ a = 0#64 → N a 32) : True := by
  fail_if_success
    have : ¬ (0 < v.toNat ∧ v.toNat ≤ a.toNat ∧ a.toNat ≤ v.toNat) := by heap_vc
  trivial

theorem right_same (x : BitVec 64) (N : Blocks1) (h : N x 64) (h1 : ¬ x = 0#64) (h2 : ¬ (0 < x.toNat ∧ x.toNat ≤ x.toNat ∧ x.toNat ≤ x.toNat)) : False := by heap_vc

theorem right_none (v : BitVec 64) (h : ¬ ¬ v = 0#64) : ¬ (0 < (0#64).toNat ∧ (0#64).toNat ≤ v.toNat ∧ v.toNat ≤ (0#64).toNat) := by heap_vc

theorem right_gone (x y : BitVec 64) (N M : Blocks1) (h1 : N x 64) (h2 : 0 < x.toNat) (h3 : N y 32) (h4 : ¬ (0 < x.toNat ∧ x.toNat ≤ y.toNat ∧ y.toNat ≤ x.toNat))
    (hf : ∀ (b : BitVec 64) (n : Nat), ¬ b = x → N b n → M b n) : M y 32 := by heap_vc

theorem right_under (x : BitVec 64) (y : BitVec 32) (h1 : 1 ≤ y.toNat) (h2 : (x + 1#64).toNat = y.toNat) : (x - 1#64 + 1#64).toNat = (y - 1#32).toNat := by heap_vc

theorem right_keep (a v : BitVec 64) (N M : Blocks1) (h : ¬ a = 0#64 → N a 32) (hd : ¬ (0 < v.toNat ∧ v.toNat ≤ a.toNat ∧ a.toNat ≤ v.toNat))
    (hf : ∀ (b : BitVec 64) (n : Nat), ¬ b = v → N b n → M b n) : ¬ a = 0#64 → ∃ n, M a n := by heap_vc

example (a v : BitVec 64) (N M : Blocks1) (h : ¬ a = 0#64 → N a 32) (hf : ∀ (b : BitVec 64) (n : Nat), ¬ b = v → N b n → M b n) : True := by
  fail_if_success
    have : ¬ a = 0#64 → ∃ n, M a n := by heap_vc
  trivial

#print axioms wrong_near
#print axioms wrong_link
#print axioms wrong_twice
#print axioms wrong_new
#print axioms wrong_ask
#print axioms wrong_open

end A64Safe.HeapTest

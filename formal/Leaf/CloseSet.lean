import Leaf.CallLeaf
import Leaf.CallSetA
import Leaf.CallSetAgg
import Std.Data.HashSet

set_option autoImplicit false

namespace Leaf.CloseSet

open Ir (Module FnId)
open A64Leaf (Code TrapEnv CheckConfig FnHint isScalarTy)

structure Traps where
  handler : Option (BitVec 64) := none
  entries : List (BitVec 64 × Ir.TrapKind × Option Nat) := []

def Traps.env (t : Traps) : TrapEnv :=
  { handlerPc := t.handler, siteAt := fun pc => (t.entries.find? fun e => e.1 == pc).map (·.2) }

def Traps.named (t : Traps) : Bool := t.entries.all fun e => decide (e.2 ≠ (.stackOverflow, none))

theorem Traps.named_ok {t : Traps} (h : t.named = true) (pc : BitVec 64) :
    t.env.siteAt pc ≠ some (Ir.TrapKind.stackOverflow, none) := by
  show (t.entries.find? _).map _ ≠ _
  intro e
  obtain ⟨x, h1, h2⟩ := Option.map_eq_some_iff.mp e
  exact of_decide_eq_true (List.all_eq_true.mp h x (List.mem_of_find?_eq_some h1)) h2

def runtime : List String :=
  ["runtime.alloc.alloc", "runtime.alloc.free", "runtime.alloc.try_alloc", "runtime.alloc.try_realloc", "runtime.cpu.features",
    "runtime.os.chdir", "runtime.os.dup3", "runtime.os.execve", "runtime.os.exit_group", "runtime.os.openat", "runtime.os.read",
    "runtime.os.write", "runtime.panic.trap", "runtime.panic.trap_err", "runtime.panic.trap_msg", "runtime.thread.cpu_count"]

def libSystemPath : String := "/usr/lib/libSystem.B.dylib"

def libSystem : List String :=
  ["__error", "_exit", "chdir", "dup2", "execve", "fcntl", "fstatat", "mmap", "munmap", "openat", "os_sync_wait_on_address",
    "os_sync_wait_on_address_with_timeout", "os_sync_wake_by_address_all", "os_sync_wake_by_address_any", "os_unfair_lock_lock",
    "os_unfair_lock_unlock", "poll", "pthread_sigmask", "read", "sched_yield", "sysconf", "write"]

def sliceOk (c : Code) (h : FnHint) : Bool :=
  decide (h.textLo < h.textHi ∧ h.textHi ≤ c.size ∧ h.size = h.textHi - h.textLo ∧ h.vaddr = c.base + BitVec.ofNat 64 h.textLo)

def slice (c : Code) (h : FnHint) : Code :=
  if sliceOk c h then { base := c.base + BitVec.ofNat 64 h.textLo, bytes := c.bytes.extract h.textLo h.textHi }
  else { base := c.base, bytes := ByteArray.empty }

theorem empty_inside {c : Code} : X.Inside { base := c.base, bytes := ByteArray.empty } c := by
  refine ⟨Nat.le_refl _, Nat.le_add_right _ _, fun x h => ?_⟩
  unfold Code.inBounds at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, ByteArray.size_empty] at h
  omega

theorem slice_inside {c : Code} (hf : c.base.toNat + c.size ≤ 2 ^ 64) (h : FnHint) : X.Inside (slice c h) c := by
  unfold slice
  split
  case isFalse => exact empty_inside
  rename_i hs
  obtain ⟨h1, h2, _, _⟩ := of_decide_eq_true hs
  have h2' : h.textHi ≤ c.bytes.size := h2
  have hf' : c.base.toNat + c.bytes.size ≤ 2 ^ 64 := hf
  have hb : (c.base + BitVec.ofNat 64 h.textLo).toNat = c.base.toNat + h.textLo := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hz : (c.bytes.extract h.textLo h.textHi).size = h.textHi - h.textLo := by
    rw [ByteArray.size_extract]
    omega
  refine ⟨by show _ ≤ (c.base + BitVec.ofNat 64 h.textLo).toNat; omega, ?_, fun x hx => ?_⟩
  · show (c.base + BitVec.ofNat 64 h.textLo).toNat + (c.bytes.extract h.textLo h.textHi).size ≤ c.base.toNat + c.bytes.size
    omega
  · have hx1 := hx
    unfold Code.inBounds at hx1
    simp only [Bool.and_eq_true, decide_eq_true_eq, hb, hz] at hx1
    have hx2 : c.inBounds x 1 = true := by
      unfold Code.inBounds
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    have h3 : x.toNat - (c.base.toNat + h.textLo) < (c.bytes.extract h.textLo h.textHi).size := by omega
    have h4 : x.toNat - c.base.toNat < c.bytes.size := by omega
    have e : h.textLo + (x.toNat - (c.base.toNat + h.textLo)) = x.toNat - c.base.toNat := by omega
    unfold Code.readU8
    rw [dite_eq_left (show _ ∧ _ from ⟨by rw [hb]; omega, by rw [hb]; exact h3⟩), dite_eq_left ⟨by omega, h4⟩]
    simp only [hb, ByteArray.getElem_extract, e]

structure Linked where
  M : Module
  code : Code
  hints : FnId → Option FnHint
  cfg : CheckConfig
  traps : Traps
  whole : Bool
  wholeOk : whole = true → Ir.Wf.check M = .ok ()
  fits : code.base.toNat + code.size ≤ 2 ^ 64
  named : traps.named = true

def Linked.make (M : Module) (code : Code) (hints : FnId → Option FnHint) (cfg : CheckConfig) (traps : Traps) : Except String Linked :=
  if hf : code.base.toNat + code.size ≤ 2 ^ 64 then
    if hn : traps.named = true then
      match hw : Ir.Wf.check M with
      | .ok () => .ok (Linked.mk M code hints cfg traps true (fun _ => hw) hf hn)
      | .error _ => .ok (Linked.mk M code hints cfg traps false (fun h => nomatch h) hf hn)
    else .error "the trap table has a stack overflow without a site"
  else .error "the code does not fit into the address space"

def Linked.body (I : Linked) (f : FnId) : Code :=
  match I.hints f with
  | some h => slice I.code h
  | none => { base := I.code.base, bytes := ByteArray.empty }

theorem Linked.inside (I : Linked) (f : FnId) : X.Inside (I.body f) I.code := by
  unfold Linked.body
  split
  · exact slice_inside I.fits _
  · exact empty_inside

structure Stack (I : Linked) (lo hi guard : Nat) : Prop where
  room : 8256 ≤ guard
  low : guard ≤ lo
  align : lo % 16 = 0
  high : hi < 2 ^ 64
  apart : I.code.base.toNat + I.code.size + guard ≤ lo ∨ hi ≤ I.code.base.toNat

inductive Kind where
  | leaf
  | calls
  deriving DecidableEq, Repr

structure Item where
  kind : Kind
  calls : List FnId
  size : Nat
  own : Nat
  out : Nat := 0
  deriving DecidableEq, Repr

def scalarHead (M : Module) (f : FnId) : Bool :=
  match M.head? f with
  | some h => h.params.all (isScalarTy M.tab.types) && h.ret.toList.all (isScalarTy M.tab.types)
  | none => false

theorem scalar_head {M : Module} {f : FnId} {h : Ir.Head} (hh : M.head? f = some h) (hs : scalarHead M f = true) :
    (∀ t ∈ h.params, isScalarTy M.tab.types t = true) ∧ ∀ t, h.ret = some t → isScalarTy M.tab.types t = true := by
  unfold scalarHead at hs
  rw [hh] at hs
  simp only [Bool.and_eq_true, List.all_eq_true] at hs
  exact ⟨hs.1, fun t ht => hs.2 t (by rw [ht]; exact List.mem_singleton_self t)⟩

def passes {ε : Type} (r : Except ε Unit) : Bool := match r with | .ok () => true | .error _ => false

theorem passes_ok {ε : Type} {r : Except ε Unit} (h : passes r = true) : r = .ok () := by
  cases r with
  | ok u => rfl
  | error e => cases h

theorem unless_ok {ε α : Type} {c : Bool} {e : ε} {x : Except ε α} {y : α} (h : (if !c then .error e else x) = .ok y) :
    c = true ∧ x = .ok y := by
  cases c with
  | true => exact ⟨rfl, h⟩
  | false => cases h

abbrev Row := FnId × Item

def keep (gs : List FnId) (rows : List Row) : List Row :=
  let s := Std.HashSet.ofList (gs ++ rows.map Prod.fst)
  rows.filter fun r => r.2.calls.all s.contains

theorem keep_mem {gs : List FnId} {rows : List Row} {r : Row} :
    r ∈ keep gs rows ↔ r ∈ rows ∧ ∀ g ∈ r.2.calls, g ∈ gs ∨ ∃ q ∈ rows, q.1 = g := by
  unfold keep
  simp only [List.mem_filter, List.all_eq_true, Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_append, List.mem_map]

def shrink (gs : List FnId) : Nat → List Row → List Row
  | 0, _ => []
  | n + 1, rows =>
    let next := keep gs rows
    if next.length = rows.length then rows else shrink gs n next

theorem shrink_sub {gs : List FnId} : ∀ {n : Nat} {rows : List Row} {r : Row}, r ∈ shrink gs n rows → r ∈ rows
  | 0, _, _, h => nomatch h
  | n + 1, rows, r, h => by
    unfold shrink at h
    dsimp only at h
    split at h
    · exact h
    · exact (keep_mem.mp (shrink_sub h)).1

theorem shrink_closed {gs : List FnId} : ∀ {n : Nat} {rows : List Row} {r : Row}, r ∈ shrink gs n rows →
    ∀ g ∈ r.2.calls, g ∈ gs ∨ ∃ q ∈ shrink gs n rows, q.1 = g
  | 0, _, _, h => nomatch h
  | n + 1, rows, r, h => by
    unfold shrink at h ⊢
    dsimp only at h ⊢
    split at h
    · rename_i he
      rw [ite_eq_left he]
      have e : keep gs rows = rows := List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp he)
      rw [← e] at h
      exact (keep_mem.mp h).2
    · rename_i he
      rw [ite_eq_right he]
      exact shrink_closed h

theorem shrink_largest {gs : List FnId} {T : Row → Prop} (closed : ∀ r, T r → ∀ g ∈ r.2.calls, g ∈ gs ∨ ∃ q, T q ∧ q.1 = g) :
    ∀ {n : Nat} {rows : List Row}, rows.length < n → (∀ r, T r → r ∈ rows) → ∀ r, T r → r ∈ shrink gs n rows
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, rows, h, hs => by
    intro r hr
    unfold shrink
    dsimp only
    split
    · exact hs r hr
    · rename_i he
      have h1 : (keep gs rows).length ≤ rows.length := List.length_filter_le _ _
      refine shrink_largest closed (by omega) (fun q hq => keep_mem.mpr ⟨hs q hq, fun g hg => ?_⟩) r hr
      exact (closed q hq g hg).imp_right fun ⟨p, h2, h3⟩ => ⟨p, hs p h2, h3⟩

structure Closed where
  rows : List Row
  asked : List FnId

def closeOf (gs : List FnId) (rows : List Row) : Closed :=
  let out := shrink gs (rows.length + 1) rows
  let s := Std.HashSet.ofList (out.map Prod.fst)
  ⟨out, ((out.flatMap (·.2.calls)).filter fun g => !s.contains g).eraseDups⟩

theorem close_rows {gs : List FnId} {rows : List Row} {r : Row} (h : r ∈ (closeOf gs rows).rows) : r ∈ rows := shrink_sub h

theorem close_asked {gs : List FnId} {rows : List Row} {g : FnId} :
    g ∈ (closeOf gs rows).asked ↔ (∃ r ∈ (closeOf gs rows).rows, g ∈ r.2.calls) ∧ ∀ q ∈ (closeOf gs rows).rows, q.1 ≠ g := by
  unfold closeOf
  simp only [List.mem_eraseDups, List.mem_filter, List.mem_flatMap, Bool.not_eq_true', Std.HashSet.contains_ofList,
    ← Bool.not_eq_true, List.contains_iff_mem, List.mem_map, not_exists, not_and]

theorem asked_given {gs : List FnId} {rows : List Row} {g : FnId} (h : g ∈ (closeOf gs rows).asked) : g ∈ gs := by
  obtain ⟨⟨r, h1, h2⟩, h3⟩ := close_asked.mp h
  exact (shrink_closed h1 g h2).resolve_right fun ⟨q, h4, h5⟩ => h3 q h4 h5

theorem close_closed {gs : List FnId} {rows : List Row} {r : Row} (h : r ∈ (closeOf gs rows).rows) {g : FnId}
    (hg : g ∈ r.2.calls) : (∃ q ∈ (closeOf gs rows).rows, q.1 = g) ∨ g ∈ (closeOf gs rows).asked := by
  classical
  by_cases h1 : ∃ q ∈ (closeOf gs rows).rows, q.1 = g
  · exact .inl h1
  · exact .inr (close_asked.mpr ⟨⟨r, h, hg⟩, fun q h2 h3 => h1 ⟨q, h2, h3⟩⟩)

theorem close_largest {gs : List FnId} {rows : List Row} {T : Row → Prop} (hs : ∀ r, T r → r ∈ rows)
    (closed : ∀ r, T r → ∀ g ∈ r.2.calls, g ∈ gs ∨ ∃ q, T q ∧ q.1 = g) : ∀ r, T r → r ∈ (closeOf gs rows).rows :=
  shrink_largest closed (Nat.lt_succ_self _) hs

def acceptAll {ε : Type} (accept : FnId → Except ε Item) (names : List FnId) : List (FnId × Except ε Item) :=
  (names.map fun f => (f, Task.spawn fun _ => accept f)).map fun p => (p.1, p.2.get)

theorem accept_all {ε : Type} {accept : FnId → Except ε Item} {names : List FnId} {p : FnId × Except ε Item}
    (h : p ∈ acceptAll accept names) : p.2 = accept p.1 := by
  unfold acceptAll at h
  rw [List.map_map] at h
  obtain ⟨f, _, rfl⟩ := List.mem_map.mp h
  rfl

def rowsOf {ε : Type} (tried : List (FnId × Except ε Item)) : List Row :=
  tried.filterMap fun p => match p.2 with
    | .ok i => some (p.1, i)
    | .error _ => none

theorem rows_ok {ε : Type} {accept : FnId → Except ε Item} {names : List FnId} {r : Row} (h : r ∈ rowsOf (acceptAll accept names)) :
    accept r.1 = .ok r.2 := by
  unfold rowsOf at h
  obtain ⟨p, h1, h2⟩ := List.mem_filterMap.mp h
  have h3 := accept_all h1
  split at h2
  · rename_i i hi
    cases h2
    exact h3.symm.trans hi
  · cases h2

end Leaf.CloseSet

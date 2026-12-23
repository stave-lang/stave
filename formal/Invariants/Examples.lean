import Invariants.Traces
import Invariants.Host
import Invariants.Reorder

open Model
open Checked (upd)

namespace Invariants

def heldMem : Mem :=
  ⟨[⟨true, [⟨some 5, [([1, 0], .reserved), ([0], .active)]⟩, ⟨some 3, [([1, 0], .reserved), ([0], .active)]⟩]⟩], 2⟩

def busy : List Deed :=
  [.access (.write ⟨0, 1, [1, 0]⟩ 9), .borrow ⟨0, 0, [1, 0]⟩ 1 .frozen, .access (.read ⟨0, 0, [2, 1, 0]⟩), .alloc 1,
    .outside ⟨0, 1, [0]⟩ 4]

theorem reload_same_has_instance : ∃ m₁ m₂ m₃, heldMem.read ⟨0, 0, [1, 0]⟩ = some (5, m₁) ∧
    deeds m₁ busy = some m₂ ∧ m₂.read ⟨0, 0, [1, 0]⟩ = some (5, m₃) ∧
    heldMem.permAt 0 0 [1, 0] = some .reserved ∧ busy.all (sparing [1, 0] 0 0) = true :=
  ⟨_, _, _, rfl, rfl, rfl, by decide, by decide⟩

theorem own_write_is_not_sparing : sparing [1, 0] 0 0 (.access (.write ⟨0, 0, [1, 0]⟩ 9)) = false := by decide

theorem child_write_is_not_sparing : sparing [1, 0] 0 0 (.outside ⟨0, 0, [2, 1, 0]⟩ 9) = false := by decide

theorem reload_shared_has_instance : ∃ m₀ m₁ m₂ m₃ : Mem, m₀.permAt 0 0 [1, 0] = some .frozen ∧
    m₀.read ⟨0, 0, [1, 0]⟩ = some (5, m₁) ∧ events m₁ [.deed (.alloc 1), .take ⟨0, 1, [1, 0]⟩] = some m₂ ∧
    m₂.read ⟨0, 0, [1, 0]⟩ = some (5, m₃) :=
  ⟨⟨[⟨true, [⟨some 5, [([1, 0], .frozen), ([0], .active)]⟩, ⟨some 3, [([1, 0], .frozen), ([0], .active)]⟩]⟩], 2⟩,
    _, _, _, by decide, rfl, rfl, rfl⟩

namespace Flow

def regs : List Cls := [{ at? := some 0 }, { at? := some 1 }, { safe := true }, { safe := true },
  { at? := some 0, safe := true }, { at? := some 0 }]

def fill : Prog := [
  ⟨[.shift 1 0 1, .load 0 1 none], [1]⟩,
  ⟨[.load 1 1 (some 0), .fetch 3, .store 3 [some 0], .store 2 [some 0], .share 4 0 3 false, .call [4, 2] [] none], [1, 2]⟩,
  ⟨[.lend 5 0 3, .call [5] [(5, 3)] none, .load 2 1 none, .call [2] [] none, .load 3 1 (some 2)], []⟩]

theorem fill_accepted :
    accept fill ⟨regs, [{}, { same := some 0 }, { same := some 0 }]⟩ 1 0 [0, 2] false {} = true := by decide

def exclusive : Prog := [
  ⟨[.share 4 0 3 false, .shift 1 0 1, .load 0 1 none], [1]⟩,
  ⟨[], [2, 3]⟩,
  ⟨[.call [2] [] none, .fetch 3, .load 1 1 (some 0), .load 2 2 none, .store 3 [some 2]], [1]⟩,
  ⟨[], []⟩]

theorem exclusive_accepted : accept exclusive
    ⟨regs, [{}, { same := some 0 }, { same := some 0 }, { same := some 0 }]⟩ 1 0 [0, 2] false {} = true := by decide

def growing : Prog := [
  ⟨[.shift 1 0 1, .load 0 1 none], [1]⟩,
  ⟨[.load 1 1 (some 0), .lend 5 0 3, .call [5] [(5, 3)] none], [1]⟩]

theorem growing_refused : accept growing ⟨regs, [{}, { same := some 0 }]⟩ 1 0 [0, 2] false {} = false := by decide

theorem growing_refused_without_fact : accept growing ⟨regs, [{}, {}]⟩ 1 0 [0, 2] false {} = false := by decide

def mayKeep : List (Nat × Nat) → Prog := fun lent =>
  [⟨[.shift 1 0 1, .call [0] lent none, .load 0 1 none, .call [2] [] none, .load 1 1 (some 0)], []⟩]

theorem lent_borrow_accepted : accept (mayKeep [(0, 3)]) ⟨regs, [{}]⟩ 1 0 [0, 2] false {} = true := by decide

theorem kept_borrow_refused : accept (mayKeep []) ⟨regs, [{}]⟩ 1 0 [0, 2] false {} = false := by decide

theorem result_accepted_when_lent : accept (usesResult [(0, 3)]) ⟨regs, [{}]⟩ 1 0 [0] false {} = true := by decide

def stashed : Prog :=
  [⟨[.shift 1 0 1, .stash 1, .load 0 1 none, .fetch 3, .store 3 [some 0], .load 1 1 (some 0)], []⟩]

theorem stashed_refused : accept stashed ⟨regs, [{}]⟩ 1 0 [0, 2] false {} = false := by decide

def sharedRegs : List Cls := [{ at? := some 0, safe := true }, { at? := some 1, safe := true }, { safe := true },
  { safe := true }, { at? := some 0, safe := true }, { at? := some 0, safe := true }]

theorem shared_param_survives_any_call :
    accept (mayKeep []) ⟨sharedRegs, [{}]⟩ 1 0 [0, 2] true {} = true := by decide

theorem exclusive_param_is_not_safe :
    accept (mayKeep []) ⟨sharedRegs, [{}]⟩ 1 0 [0, 2] false {} = false := by decide

theorem plain_share_accepted : accept (sharesCell false) ⟨regs, [{}]⟩ 1 0 [0] false {} = true := by decide

def twoRegs : List Cls := [{ at? := some 0 }, { at? := some 1 }, { safe := true }, { at? := some 3 },
  { at? := some 3, safe := true }, {}, { safe := true }]

def both : List (Nat × Nat) → Prog := fun lent => [
  ⟨[.shift 1 0 1, .load 0 1 none], [1, 2]⟩,
  ⟨[.shift 3 0 3, .call [3] lent none, .fetch 6, .load 1 1 (some 0), .store 6 [none]], [2]⟩,
  ⟨[], []⟩]

def bothCert : Cert := ⟨twoRegs, [{}, { same := some 0 }, {}]⟩

theorem sibling_push_accepted : accept (both [(3, 3)]) bothCert 1 0 [0] false {} = true := by decide

theorem sibling_push_needs_promise : accept (both []) bothCert 1 0 [0] false {} = false := by decide

def pushesOwn : Prog := [⟨[.shift 1 0 1, .load 0 1 none, .call [0] [(0, 3)] none, .load 1 1 (some 0)], []⟩]

theorem own_push_refused : accept pushesOwn ⟨regs, [{}]⟩ 1 0 [0] false {} = false := by decide

def readsSibling : Prog :=
  [⟨[.shift 1 0 1, .shift 3 0 3, .load 0 1 none, .share 4 3 3 false, .call [4] [] none, .call [2] [] none,
    .load 1 1 (some 0)], []⟩]

theorem shared_sibling_accepted : accept readsSibling ⟨twoRegs, [{}]⟩ 1 0 [0, 2] false {} = true := by decide

def storesUnknown : Prog := [⟨[.shift 1 0 1, .load 0 1 none, .store 5 [none], .load 1 1 (some 0)], []⟩]

theorem unknown_store_refused : accept storesUnknown ⟨twoRegs, [{}]⟩ 1 0 [0, 5] false {} = false := by decide

def copiesOver : Prog := [⟨[.shift 1 0 1, .load 0 1 none, .fill 0, .load 1 1 (some 0)], []⟩]

theorem copy_over_refused : accept copiesOver ⟨regs, [{}]⟩ 1 0 [0] false {} = false := by decide

def setsLen : Prog := [⟨[.shift 1 0 1, .load 0 1 none, .store 1 [some 7], .load 1 1 (some 7)], []⟩]

theorem stored_value_is_known : accept setsLen ⟨regs, [{}]⟩ 1 0 [0, 2] false {} = true := by decide

def setsWhole : Prog := [⟨[.shift 1 0 1, .load 0 1 none, .store 0 [none, some 7, none], .load 1 1 (some 7)], []⟩]

theorem stored_part_is_known : accept setsWhole ⟨regs, [{}]⟩ 1 0 [0, 2] false {} = true := by decide

def pushes : Prog := [
  ⟨[.shift 1 0 1, .load 0 1 none, .shift 2 0 2, .load 1 2 none], [1, 2]⟩,
  ⟨[.call [0] [(0, 3)] none], [2]⟩,
  ⟨[.shift 3 0 0, .fetch 4, .shift 5 0 1, .load 2 5 none, .call [4] [] none, .fetch 6, .store 6 [none], .load 3 5 none,
    .store 5 [none]], []⟩]

theorem push_stays_in_the_vec :
    hands pushes [.part 0 0, .part 0 1, .part 0 2, .part 0 0, .free, .part 0 1, .free] [(0, 3)] 1 = true := by decide

def regrows : Prog := [
  ⟨[.shift 1 0 2, .load 0 1 none], [1, 2]⟩,
  ⟨[.call [] [] none, .fetch 3, .shift 5 3 0], [3]⟩,
  ⟨[.shift 2 0 0, .fetch 4, .shift 1 0 2, .load 1 1 none, .call [4] [] none, .fetch 3, .shift 5 3 0], [3]⟩,
  ⟨[.number 2 5], [4, 5]⟩,
  ⟨[], []⟩,
  ⟨[.shift 6 0 0, .store 6 [none], .stash 5, .shift 7 0 2, .store 7 [none]], []⟩]

theorem regrow_stays_in_the_vec : hands regrows [.part 0 0, .part 0 2, .part 0 0, .free, .free, .free, .part 0 0,
    .part 0 2] [(0, 3)] 1 = true := by decide

def element : Prog := [
  ⟨[.shift 1 0 1, .load 0 1 (some 9)], [1, 2]⟩,
  ⟨[], []⟩,
  ⟨[.shift 2 0 0, .fetch 3, .call [3] [] none, .fetch 4, .stash 4, .load 1 1 (some 9)], []⟩]

theorem element_stays_in_the_vec :
    hands element [.part 0 0, .part 0 1, .part 0 0, .free, .free] [(0, 3)] 1 = true := by decide

theorem element_keeps_len : accept element ⟨[{ at? := some 0 }, { at? := some 1 }, { at? := some 0 }, { safe := true },
    { safe := true }], [{ same := some 9 }, {}, { same := some 9 }]⟩ 1 0 [0] false { same := some 9 } = true := by decide

def spread : Prog := [
  ⟨[], [1]⟩,
  ⟨[.shift 1 0 1, .load 0 1 none], [2, 3]⟩,
  ⟨[.call [0] [(0, 3)] (some (0, 1)), .fetch 3, .store 3 [none], .call [0] [(0, 3)] (some (0, 1)), .fetch 3,
    .store 3 [none], .load 1 1 (some 0)], [1]⟩,
  ⟨[], []⟩]

theorem spread_accepted : accept spread ⟨regs, [{}, {}, { same := some 0 }, {}]⟩ 1 0 [0] false {} = true := by decide

def swapsElements : Prog := [
  ⟨[.shift 1 0 1, .load 0 1 (some 9), .fetch 3, .load 1 3 none, .fetch 3, .load 2 3 none, .store 3 [some 1],
    .store 3 [some 2], .load 4 1 (some 9)], []⟩]

theorem swap_promises_len :
    accept swapsElements ⟨regs, [{ same := some 9 }]⟩ 1 0 [0, 2] false { same := some 9 } = true := by decide

def truncates : Prog := [⟨[.shift 1 0 1, .store 1 [some 2], .load 4 1 (some 9)], []⟩]

theorem truncate_can_not_promise :
    accept truncates ⟨regs, [{ same := some 9 }]⟩ 1 0 [0, 2] false { same := some 9 } = false := by decide

def callsSwap : Option (Nat × Nat) → Prog := fun keeps =>
  [⟨[.shift 1 0 1, .load 0 1 none, .call [0] [(0, 3)] keeps, .load 1 1 (some 0)], []⟩]

theorem promise_carries_len : accept (callsSwap (some (0, 1))) ⟨regs, [{}]⟩ 1 0 [0, 2] false {} = true := by decide

theorem no_promise_no_len : accept (callsSwap none) ⟨regs, [{}]⟩ 1 0 [0, 2] false {} = false := by decide

theorem promise_of_other_field : accept (callsSwap (some (0, 2))) ⟨regs, [{}]⟩ 1 0 [0, 2] false {} = false := by decide

def pairMem : Mem := ⟨[⟨true, [⟨some 7, [([0], .active)]⟩, ⟨some 5, [([0], .active)]⟩, ⟨some 8, [([0], .active)]⟩]⟩,
  ⟨true, [⟨some 4, [([1], .active)]⟩]⟩], 2⟩

def pairArgs : List Arg := [.ref ⟨0, 0, [0]⟩ 3 .reserved, .ref ⟨1, 0, [1]⟩ 1 .reserved]

def pairIn : Nat → Perm → Mem := fun a p =>
  ⟨[⟨true, [⟨some a, [([2, 0], p), ([0], .active)]⟩, ⟨some 5, [([2, 0], .reserved), ([0], .active)]⟩,
      ⟨some 8, [([2, 0], .reserved), ([0], .active)]⟩]⟩,
    ⟨true, [⟨some 4, [([3, 1], .reserved), ([1], .active)]⟩]⟩], 4⟩

def copiesFirst : Prog := [⟨[.shift 2 0 1, .load 0 1 none, .store 0 [some 0], .load 1 2 (some 9)], []⟩]

def copyRegs : List Cls := [{ at? := some 0 }, { safe := true }, { at? := some 1 }]

theorem pairMem_fresh : pairMem.Fresh := by
  intro b o s hs e he n hn
  match b, o with
  | 0, 0 | 0, 1 | 0, 2 | 1, 0 =>
    cases hs
    simp only [List.mem_singleton] at he
    subst he
    simp only [List.mem_singleton] at hn
    subst hn
    decide
  | 0, o + 3 => cases hs
  | 1, o + 1 => cases hs
  | b + 2, o => cases hs

theorem two_borrowed_params_compose : ∃ (ptrs : Nat → Option Ptr) (vals : Nat → Option Nat) (m' : Mem) (K' : Tag → Prop),
    Step [] ⟨[.call [4, 5] [(4, 3), (5, 1)] (some (4, 1))], [], pairMem, ptrs, vals, fun _ => False, fun _ => False⟩
      ⟨[], [], m', ptrs, vals, K', fun _ => False⟩ ∧ m'.valAt 0 0 = some 4 ∧ m'.valAt 0 1 = some 5 := by
  have hs := Steps.tail (P := copiesFirst) (.tail (.tail (.refl (c := ⟨copiesFirst[0].ops, [], pairIn 7 .reserved,
      arrived [⟨0, 0, [2, 0]⟩, ⟨1, 0, [3, 1]⟩], fun i => if i = 9 then some 5 else none, fun _ => False, fun _ => False⟩))
      (.shift (q := ⟨0, 0, [2, 0]⟩) rfl)) (.load (q := ⟨1, 0, [3, 1]⟩) (v := 4) (m' := pairIn 7 .reserved) rfl rfl))
    (.store (q := ⟨0, 0, [2, 0]⟩) (vs := [4]) (m' := pairIn 4 .active) rfl
      ⟨rfl, fun i x h => by match i, h with | 0, h => cases h; exact ⟨4, rfl, rfl⟩ | i + 1, h => simp at h⟩
      (.next (.inl rfl) (by intro _ _ e; cases e) rfl .done))
  refine ⟨fun i => if i = 4 then some ⟨0, 0, [0]⟩ else if i = 5 then some ⟨1, 0, [1]⟩ else none, fun _ => none,
    pairIn 4 .active, _, checked_callee_is_a_call (l := ⟨⟨0, 0, [2, 0]⟩, 1⟩) (c := ⟨copyRegs, [{ same := some 9 }]⟩)
      (H := [.part 0 0, .part 1 0, .part 0 1]) (S := [(0, 3), (1, 1)]) (as := pairArgs) (args := [4, 5]) (h := 0) (n := 3)
      (shared := false) (q := ⟨0, 1, [2, 0]⟩) (g := 9) (v := 5) (w := 5)
      (by decide) (by decide) rfl pairMem_fresh ?_ (fun _ h => h.elim) (show _ = some (_, pairIn 7 .reserved) by decide)
      rfl rfl (by decide) ?_ (by decide) (fun _ h => h) rfl rfl hs (by decide) rfl rfl rfl, rfl, rfl⟩
  · intro x hx
    simp only [pairArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;>
      exact ⟨fun k hk => (by simp only [Arg.ptr, List.mem_singleton] at hk; subst hk; decide), by decide⟩
  · intro i x hx
    match i, hx with
    | 0, hx => cases hx; exact ⟨4, rfl, rfl⟩
    | 1, hx => cases hx; exact ⟨5, rfl, rfl⟩
    | i + 2, hx => simp [pairArgs] at hx

end Flow

namespace Rows

def lenCap : Shape := ⟨2, [⟨0, [1]⟩, ⟨0, [-1, 1]⟩]⟩

def withCapacity : Coded := {
  code := .ask ⟨0, [0, 0, 1]⟩ (.set 1 ⟨0, [0, 0, 1]⟩ .ret) .trap
  why := .ask (.set (.ret [[], [1]])) .trap }

def push : Coded := {
  code := .ask ⟨-1, [-1, 1]⟩ (.set 0 ⟨1, [1]⟩ .ret)
    (.ask ⟨-1, [-1, 0, 1]⟩ (.set 1 ⟨0, [0, 0, 1]⟩ (.set 0 ⟨1, [1]⟩ .ret)) .trap)
  why := .ask (.set (.ret [[0, 1], [1]])) (.ask (.set (.set (.ret [[0, 0, 1], [1]]))) .trap) }

def pop : Coded := {
  code := .ask ⟨-1, [1]⟩ (.set 0 ⟨-1, [1]⟩ .ret) .ret
  why := .ask (.set (.ret [[1], [0, 0, 1]])) (.ret [[0, 1], [0, 0, 1]]) }

def truncate : Coded := {
  code := .ask ⟨0, [0, 0, 1]⟩ (.ask ⟨-1, [1, 0, -1]⟩ (.set 0 ⟨0, [0, 0, 1]⟩ .ret) .ret) .trap
  why := .ask (.ask (.set (.ret [[0, 1], [1, 0, 0, 1]])) (.ret [[0, 0, 1], [0, 0, 0, 1]])) .trap }

def dropLast : Coded := {
  code := .ask ⟨-1, [1]⟩ (.set 0 ⟨-1, [1]⟩ (.out true .ret)) .ret
  why := .ask (.set (.out [[1], [0, 0, 1]] (.ret [[1], [0, 1]]))) (.ret [[0, 1], [0, 0, 1]]) }

def testedSetLen : Coded := {
  code := .ask ⟨0, [0, 0, 1]⟩ (.ask ⟨0, [0, 1, -1]⟩ (.set 0 ⟨0, [0, 0, 1]⟩ .ret) .trap) .trap
  why := .ask (.ask (.set (.ret [[0, 1], [1]])) .trap) .trap }

def pushFrom : Coded := {
  code := .out true (.ask ⟨-1, [-1, 1]⟩ (.set 0 ⟨1, [1]⟩ .ret) .trap)
  why := .out [[1], [0, 1]] (.ask (.set (.ret [[0, 1], [1]])) .trap) }

def vec : Decl := {
  shape := lenCap
  make := withCapacity
  methods := [push, pop, truncate, dropLast, testedSetLen, pushFrom] }

theorem vec_ok : vec.ok = true := by decide

theorem vec_kept : Kept vec.type lenCap.Holds := rows_kept vec_ok

theorem len_below_cap {s : Store} {o : Nat} {l c : Int}
    (h : Client vec.type (fun _ => False) (fun _ => none) (.go s)) (hx : s o = some [l, c]) : 0 ≤ l ∧ l ≤ c := by
  have h1 := rows_reach_clients vec_ok h hx
  have h2 : (0 : Int) ≤ (⟨0, [1]⟩ : Lin).at [l, c] := h1.2 ⟨0, [1]⟩ (by simp [vec, lenCap])
  have h3 : (0 : Int) ≤ (⟨0, [-1, 1]⟩ : Lin).at [l, c] := h1.2 ⟨0, [-1, 1]⟩ (by simp [vec, lenCap])
  simp only [Lin.at, dot] at h2 h3
  omega

theorem vec_client_runs : ∃ s, Client vec.type (fun _ => False) (fun _ => none) (.go s) ∧ s 0 = some [2, 4] :=
  ⟨_, .make (o := 0) (x := [0, 1]) (a := [1]) (fun g => g) (by decide) rfl
      (.call (o := 0) (x := [0, 1]) (m := { run := push.code.run }) (a := [4]) (fun g => g) rfl
        (by simp [vec, Decl.type, push]) .ret
        (.over (.call (o := 0) (x := [1, 1]) (m := { run := push.code.run }) (a := [4]) (fun g => g) rfl
          (by simp [vec, Decl.type, push]) .ret (.over .done)))),
    rfl⟩

def setLen : Code := .set 0 ⟨0, [0, 0, 1]⟩ .ret

theorem set_len_breaks : ¬ Restores lenCap.Holds (setLen.run [0, 1] [2]) := by
  intro h
  cases h with
  | ret h => exact absurd (h.2 ⟨0, [-1, 1]⟩ (by simp [lenCap])) (by decide)

theorem unit_holds : lenCap.Holds [0, 1] := by
  refine ⟨rfl, fun r hr => ?_⟩
  simp only [lenCap, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> decide

theorem refused_if_broken {s : Shape} (hn : s.narrow = true) {k : Code} {x : Obj} {a : List Int} (hx : s.Holds x)
    (hb : ¬ Restores s.Holds (k.run x a)) (why : Why) : verify s (start s.width) s.rows k why = false := by
  cases h : verify s (start s.width) s.rows k why with
  | false => rfl
  | true =>
    exact absurd (verify_right hn h hx.1 (by simp [start]) (by rw [← hx.1, start_at])
      (fun e he => by rw [narrow_at hn hx.1 e he]; exact hx.2 e he)) hb

theorem set_len_refused (why : Why) : verify lenCap (start 2) lenCap.rows setLen why = false :=
  refused_if_broken (s := lenCap) (by decide) unit_holds set_len_breaks why

def lenFirst : Code := .set 0 ⟨1, [1]⟩ (.out true (.ask ⟨0, [-1, 1]⟩ .ret (.set 0 ⟨0, []⟩ .ret)))

theorem len_first_refused (why : Why) : verify lenCap (start 2) lenCap.rows lenFirst why = false := by
  refine refused_if_broken (s := lenCap) (x := [1, 1]) (a := []) (by decide) ?_ ?_ why
  · refine ⟨rfl, fun r hr => ?_⟩
    simp only [lenCap, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> decide
  · intro h
    cases h with
    | shared h _ => exact absurd (h.2 ⟨0, [-1, 1]⟩ (by simp [lenCap])) (by decide)

def staleTest : Code := .ask ⟨-1, [-1, 1]⟩ (.out true (.set 0 ⟨1, [1]⟩ .ret)) .ret

theorem stale_test_refused (why : Why) : verify lenCap (start 2) lenCap.rows staleTest why = false := by
  refine refused_if_broken (s := lenCap) (a := []) (by decide) unit_holds ?_ why
  intro h
  have h' : Restores lenCap.Holds (.out [0, 1] true (fun y => (Code.set 0 ⟨1, [1]⟩ .ret).run y [])) := h
  cases h' with
  | shared _ h =>
    have h1 := h [1, 1] (by
      refine ⟨rfl, fun r hr => ?_⟩
      simp only [lenCap, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> decide)
    cases h1 with
    | ret h => exact absurd (h.2 ⟨0, [-1, 1]⟩ (by simp [lenCap])) (by decide)

theorem wrong_certificate_refused :
    verify lenCap (start 2) lenCap.rows push.code (.ask (.set (.ret [[0, 1], [0, 0, 1]])) .trap) = false := by decide

theorem lent_len_refused : untouched lenCap 0 = false := by decide

end Rows

end Invariants

import PtxThreads.Prog
import PtxThreads.Staged
import PtxThreads.Coop

namespace PtxThreads.Reduce

variable {V : Type}

def off (k : Nat) : Nat := 16 / 2 ^ k

def net (add : V → V → V) (f : Nat → V) : Nat → Nat → V
  | 0, l => f l
  | k + 1, l => add (net add f k l) (net add f k (l ^^^ off k))

def half (add : V → V → V) (d : Nat) (f : Nat → V) : Nat → V := fun l => add (f l) (f (l + d))

def tree (add : V → V → V) (f : Nat → V) : V :=
  half add 1 (half add 2 (half add 4 (half add 8 (half add 16 f)))) 0

theorem net_tree (add : V → V → V) (f : Nat → V) : net add f 5 0 = tree add f := rfl

theorem tree_order (add : V → V → V) (f : Nat → V) : tree add f =
    let p := fun l => add (add (f l) (f (l + 16))) (add (f (l + 8)) (f (l + 24)))
    let q := fun l => add (p l) (p (l + 4))
    add (add (q 0) (q 2)) (add (q 1) (q 3)) := rfl

def plain (add : V → V → V) (zero : V) (f : Nat → V) : Nat → V
  | 0 => zero
  | k + 1 => add (plain add zero f k) (f k)

theorem tree_plain {add : V → V → V} {zero : V} (comm : ∀ a b, add a b = add b a)
    (assoc : ∀ a b c, add (add a b) c = add a (add b c)) (id : ∀ a, add zero a = a) (f : Nat → V) :
    tree add f = plain add zero f 32 := by
  have : Std.Commutative add := ⟨comm⟩
  have : Std.Associative add := ⟨assoc⟩
  simp only [tree, half, plain, id, Nat.zero_add, Nat.reduceAdd]
  ac_rfl

theorem plain_add {add : V → V → V} {zero : V} (assoc : ∀ a b c, add (add a b) c = add a (add b c))
    (id : ∀ a, add a zero = a) (f : Nat → V) (a : Nat) : ∀ b,
    plain add zero f (a + b) = add (plain add zero f a) (plain add zero (fun l => f (a + l)) b) := by
  intro b
  induction b with
  | zero => exact (id _).symm
  | succ b ih => show add (plain add zero f (a + b)) _ = add _ (add _ _); rw [ih, assoc]; rfl

theorem net_all {add : V → V → V} (comm : ∀ a b, add a b = add b a) (f : Nat → V) :
    ∀ k ≤ 5, ∀ l < 32, net add f k l = net add f k (l % (32 / 2 ^ k)) := by
  have low : ∀ k < 5, ∀ l < 32,
      (l % (32 / 2 ^ k) = l % (32 / 2 ^ (k + 1)) ∧ (l ^^^ off k) % (32 / 2 ^ k) = (l % (32 / 2 ^ (k + 1))) ^^^ off k ∨
        l % (32 / 2 ^ k) = (l % (32 / 2 ^ (k + 1))) ^^^ off k ∧ (l ^^^ off k) % (32 / 2 ^ k) = l % (32 / 2 ^ (k + 1))) ∧
        l ^^^ off k < 32 := by decide +kernel
  intro k
  induction k with
  | zero => intro _ l hl; rw [show 32 / 2 ^ 0 = 32 from rfl, Nat.mod_eq_of_lt hl]
  | succ k ih =>
    intro hk l hl
    obtain ⟨h, hx⟩ := low k (by omega) l hl
    show add (net add f k l) (net add f k (l ^^^ off k)) = add (net add f k _) (net add f k (_ ^^^ off k))
    rw [ih (by omega) l hl, ih (by omega) _ hx]
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, comm]

theorem warp_same {add : V → V → V} (comm : ∀ a b, add a b = add b a) (f : Nat → V) {l : Nat} (hl : l < 32) :
    net add f 5 l = tree add f := by
  rw [net_all comm f 5 (Nat.le_refl _) l hl, show 32 / 2 ^ 5 = 1 from rfl, Nat.mod_one, net_tree]

inductive Place where
  | slot (w : Nat)
  | out (i : Nat)
deriving DecidableEq

inductive Key where
  | bar (site : Nat)
  | bfly (mask : BitVec 32)
deriving DecidableEq

structure Setup (V : Type) where
  warps : Nat
  most : warps ≤ 32
  add : V → V → V
  zero : V
  x : Nat → V
  init : Place → Option V
  slots : ∀ w < warps, init (.slot w) ≠ none
  outs : ∀ i < 32 * warps, init (.out i) ≠ none

namespace Setup

variable (S : Setup V)

abbrev n : Nat := 32 * S.warps

def row (w : Nat) : Nat → V := fun l => S.x (32 * w + l)

def warp (w : Nat) : V := tree S.add (S.row w)

def top : Nat → V := fun l => if l < S.warps then S.warp l else S.zero

def total : V := tree S.add S.top

abbrev P : Type := Prog S.n Place V PEmpty Key (Option V × Nat) (Option V)

def everyone : Fin S.n → Bool := fun _ => true

def mates (i : Fin S.n) : Fin S.n → Bool := fun j => decide (j.val / 32 = i.val / 32)

def bar (i : Fin S.n) (site : Nat) (k : S.P) : S.P :=
  .ask ⟨S.everyone, true, .bar site, (none, i.val % 32)⟩ fun _ => k

def bfly (i : Fin S.n) (d : Nat) (k : V → S.P) (v : V) : S.P :=
  .ask ⟨S.mates i, false, .bfly 0xffffffff#32, (some v, d)⟩ fun r => match r with
    | some u => k (S.add v u)
    | none => .ret

def lift (i : Fin S.n) (d : Nat) (k : V → S.P) (v : V) : S.P := if i.val < 32 then S.bfly i d k v else .skip (k v)

def give (i : Fin S.n) (v : V) : S.P := .store (.out i) v .ret

def fetch (i : Fin S.n) : S.P := .load (.slot 0) (S.give i)

def cast (i : Fin S.n) : S.P := S.bar i 14 (S.fetch i)

def post (i : Fin S.n) (v : V) : S.P := if i.val = 0 then .store (.slot 0) v (S.cast i) else .skip (S.cast i)

def second (i : Fin S.n) : V → S.P :=
  S.lift i 16 (S.lift i 8 (S.lift i 4 (S.lift i 2 (S.lift i 1 (S.post i)))))

def pick (i : Fin S.n) : S.P :=
  if i.val < S.warps then .load (.slot i) (S.second i) else .skip (S.second i S.zero)

def sync (i : Fin S.n) : S.P := S.bar i 6 (S.pick i)

def leave (i : Fin S.n) (v : V) : S.P :=
  if i.val % 32 = 0 then .store (.slot (i / 32)) v (S.sync i) else .skip (S.sync i)

def kernel (i : Fin S.n) : S.P :=
  S.bfly i 16 (S.bfly i 8 (S.bfly i 4 (S.bfly i 2 (S.bfly i 1 (S.leave i))))) (S.x i)

def answer : Key → (Fin S.n → Option (Option V × Nat)) → Fin S.n → Option (Option V)
  | .bar _, _, _ => some none
  | .bfly _, said, i => (said i).bind fun w =>
      let j := 32 * (i.val / 32) + (source .bfly (i.val % 32) w.2 31).1
      if h : j < S.n then (said ⟨j, h⟩).bind fun u => u.1.map some else none

def reds : Reds V := ⟨PEmpty, fun o => o.elim, fun o => o.elim⟩

def core : Core S.n Place V Key (Option V × Nat) (Option V) := Prog.core Setup.reds S.answer (fun _ => .free)

def low (i : Fin S.n) (k : Nat) : V := net S.add (S.row (i.val / 32)) k (i.val % 32)

def high (i : Fin S.n) (k : Nat) : V := if i.val < 32 then net S.add S.top k i.val else S.top i.val

def code (i : Fin S.n) : Nat → S.P
  | 0 => S.bfly i 16 (S.bfly i 8 (S.bfly i 4 (S.bfly i 2 (S.bfly i 1 (S.leave i))))) (S.low i 0)
  | 1 => S.bfly i 8 (S.bfly i 4 (S.bfly i 2 (S.bfly i 1 (S.leave i)))) (S.low i 1)
  | 2 => S.bfly i 4 (S.bfly i 2 (S.bfly i 1 (S.leave i))) (S.low i 2)
  | 3 => S.bfly i 2 (S.bfly i 1 (S.leave i)) (S.low i 3)
  | 4 => S.bfly i 1 (S.leave i) (S.low i 4)
  | 5 => S.leave i (S.low i 5)
  | 6 => S.sync i
  | 7 => S.pick i
  | 8 => S.lift i 16 (S.lift i 8 (S.lift i 4 (S.lift i 2 (S.lift i 1 (S.post i))))) (S.high i 0)
  | 9 => S.lift i 8 (S.lift i 4 (S.lift i 2 (S.lift i 1 (S.post i)))) (S.high i 1)
  | 10 => S.lift i 4 (S.lift i 2 (S.lift i 1 (S.post i))) (S.high i 2)
  | 11 => S.lift i 2 (S.lift i 1 (S.post i)) (S.high i 3)
  | 12 => S.lift i 1 (S.post i) (S.high i 4)
  | 13 => S.post i (S.high i 5)
  | 14 => S.cast i
  | 15 => S.fetch i
  | 16 => S.give i S.total
  | _ => .ret

def seen (s : Fin S.n → Nat) (x : Nat) : Nat := if h : x < S.n then s ⟨x, h⟩ else 0

def mem (s : Fin S.n → Nat) : Place → Option V
  | .slot w => if w = 0 ∧ 13 < S.seen s 0 then some S.total
      else if 5 < S.seen s (32 * w) then some (S.warp w) else S.init (.slot w)
  | .out i => if 16 < S.seen s i then some S.total else S.init (.out i)

def team (k : Nat) (i : Fin S.n) : Option (Fin S.n → Bool) :=
  if k < 5 ∨ (7 < k ∧ k < 13 ∧ i.val < 32) then some (S.mates i)
  else if k = 6 ∨ k = 14 then some S.everyone else none

theorem seen_val (s : Fin S.n → Nat) (i : Fin S.n) : S.seen s i = s i := by
  simp [seen]

theorem seen_one (s : Fin S.n → Nat) (i : Fin S.n) (x : Nat) :
    S.seen (Core.bump s (one i)) x = if x = i.val then s i + 1 else S.seen s x := by
  unfold seen Core.bump
  by_cases h : x < S.n
  · by_cases e : x = i.val
    · subst e; simp [one_self]
    · have : one i ⟨x, h⟩ = false := one_not (fun h' => e (congrArg Fin.val h'))
      simp [h, e, this]
  · have : x ≠ i.val := fun e => h (e ▸ i.isLt)
    simp [h, this]

theorem mem_congr {s s' : Fin S.n → Nat} (h1 : 13 < S.seen s' 0 ↔ 13 < S.seen s 0)
    (h2 : ∀ w, 5 < S.seen s' (32 * w) ↔ 5 < S.seen s (32 * w)) (h3 : ∀ x, 16 < S.seen s' x ↔ 16 < S.seen s x) :
    S.mem s' = S.mem s := by
  funext p
  cases p with
  | slot w => simp only [mem, h1, h2]
  | out i => simp only [mem, h3]

theorem mem_skip (s : Fin S.n → Nat) (i : Fin S.n) (h1 : i.val = 0 → s i ≠ 13) (h2 : i.val % 32 = 0 → s i ≠ 5)
    (h3 : s i ≠ 16) : S.mem (Core.bump s (one i)) = S.mem s := by
  apply S.mem_congr
  · rw [seen_one]
    split
    · rename_i e
      have := S.seen_val s i
      rw [← e] at this
      rw [this]
      have := h1 e.symm
      omega
    · exact Iff.rfl
  · intro w
    rw [seen_one]
    split
    · rename_i e
      have := S.seen_val s i
      rw [← e] at this
      rw [this]
      have := h2 (by omega)
      omega
    · exact Iff.rfl
  · intro x
    rw [seen_one]
    split
    · rename_i e
      have := S.seen_val s i
      rw [← e] at this
      rw [this]
      omega
    · exact Iff.rfl

theorem mem_meet (s : Fin S.n → Nat) {k : Nat} (G : Fin S.n → Bool) (h : ∀ j, G j = true → s j = k)
    (hk : k ≠ 5 ∧ k ≠ 13 ∧ k ≠ 16) : S.mem (Core.bump s G) = S.mem s := by
  have key : ∀ x, S.seen (Core.bump s G) x = S.seen s x ∨ (S.seen s x = k ∧ S.seen (Core.bump s G) x = k + 1) := by
    intro x
    unfold seen Core.bump
    by_cases hx : x < S.n
    · cases hG : G ⟨x, hx⟩
      · simp [hx, hG]
      · simp [hx, hG, h _ hG]
    · simp [hx]
  apply S.mem_congr
  · rcases key 0 with e | ⟨e1, e2⟩
    · rw [e]
    · rw [e1, e2]; omega
  · intro w
    rcases key (32 * w) with e | ⟨e1, e2⟩
    · rw [e]
    · rw [e1, e2]; omega
  · intro x
    rcases key x with e | ⟨e1, e2⟩
    · rw [e]
    · rw [e1, e2]; omega

theorem team_self {k : Nat} {i : Fin S.n} {G : Fin S.n → Bool} (h : S.team k i = some G) : G i = true := by
  unfold team at h
  split at h
  · cases h; simp [mates]
  · split at h
    · cases h; rfl
    · cases h

theorem team_part {k : Nat} {i j : Fin S.n} {G : Fin S.n → Bool} (h : S.team k i = some G) (hj : G j = true) :
    S.team k j = some G := by
  unfold team at h ⊢
  split at h
  · rename_i hk
    cases h
    have e : j.val / 32 = i.val / 32 := by simpa [mates] using hj
    have e2 : j.val < 32 ↔ i.val < 32 := by omega
    rw [ite_eq_left (by rw [e2]; exact hk)]
    unfold mates
    rw [e]
  · rename_i hk
    split at h
    · rename_i hb
      cases h
      rw [ite_eq_right (by omega), ite_eq_left hb]
    · cases h

theorem lift_lt {i : Fin S.n} (h : i.val < 32) (d : Nat) (k : V → S.P) (v : V) : S.lift i d k v = S.bfly i d k v :=
  ite_eq_left h

theorem lift_ge {i : Fin S.n} (h : ¬ i.val < 32) (d : Nat) (k : V → S.P) (v : V) : S.lift i d k v = .skip (k v) :=
  ite_eq_right h

theorem team_none {k : Nat} {i : Fin S.n} (hk : k < 17) (h : S.team k i = none) :
    k = 5 ∨ k = 7 ∨ (7 < k ∧ k < 13 ∧ ¬ i.val < 32) ∨ k = 13 ∨ k = 15 ∨ k = 16 := by
  unfold team at h
  split at h
  · cases h
  · split at h
    · cases h
    · omega

theorem team_some {k : Nat} {i : Fin S.n} {G : Fin S.n → Bool} (h : S.team k i = some G) :
    (k < 5 ∧ G = S.mates i) ∨ (7 < k ∧ k < 13 ∧ i.val < 32 ∧ G = S.mates i) ∨ ((k = 6 ∨ k = 14) ∧ G = S.everyone) := by
  unfold team at h
  split at h
  · rename_i hk
    cases h
    rcases hk with hk | ⟨h1, h2, h3⟩
    · exact .inl ⟨hk, rfl⟩
    · exact .inr (.inl ⟨h1, h2, h3, rfl⟩)
  · split at h
    · rename_i hk; cases h; exact .inr (.inr ⟨hk, rfl⟩)
    · cases h

theorem code_low {k : Nat} (h : k < 5) : ∃ K : Fin S.n → V → S.P,
    ∀ i, S.code i k = S.bfly i (off k) (K i) (S.low i k) ∧ S.code i (k + 1) = K i (S.low i (k + 1)) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_, fun i => ⟨rfl, rfl⟩⟩

theorem code_high {k : Nat} (h : k < 5) : ∃ K : Fin S.n → V → S.P,
    ∀ i, S.code i (k + 8) = S.lift i (off k) (K i) (S.high i k) ∧ S.code i (k + 9) = K i (S.high i (k + 1)) := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
  all_goals exact ⟨_, fun i => ⟨rfl, rfl⟩⟩

theorem go {k : Nat} {i : Fin S.n} (hk : k < 17) (h : S.team k i = none) : S.core.view (S.code i k) = .go := by
  rcases S.team_none hk h with rfl | rfl | ⟨h1, h2, h3⟩ | rfl | rfl | rfl
  · simp only [code, leave]; split <;> rfl
  · simp only [code, pick]; split <;> rfl
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 8 := ⟨k - 8, by omega⟩
    obtain ⟨K, hK⟩ := S.code_high (k := k) (by omega)
    rw [(hK i).1, S.lift_ge h3]; rfl
  · simp only [code, post]; split <;> rfl
  · rfl
  · rfl

theorem asks {k : Nat} {i : Fin S.n} {G : Fin S.n → Bool} (h : S.team k i = some G) :
    ∃ r, S.core.view (S.code i k) = .ask r ∧ r.who = G ∧ r.clear = decide (k = 6 ∨ k = 14) ∧
      r.key = if k = 6 ∨ k = 14 then .bar k else .bfly 0xffffffff#32 := by
  rcases S.team_some h with ⟨h1, rfl⟩ | ⟨h1, h2, h3, rfl⟩ | ⟨rfl | rfl, rfl⟩
  · obtain ⟨K, hK⟩ := S.code_low h1
    have e : ¬ (k = 6 ∨ k = 14) := by omega
    rw [(hK i).1]
    exact ⟨_, rfl, rfl, by simp [e], by simp [e]⟩
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 8 := ⟨k - 8, by omega⟩
    obtain ⟨K, hK⟩ := S.code_high (k := k) (by omega)
    have e : ¬ (k + 8 = 6 ∨ k + 8 = 14) := by omega
    rw [(hK i).1, S.lift_lt h3]
    exact ⟨_, rfl, rfl, by simp only [e, decide_false], by simp only [e, ite_false]⟩
  · exact ⟨_, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem mapped_slot (s : Fin S.n → Nat) {w : Nat} (h : w < S.warps) : ∃ u, S.mem s (.slot w) = some u := by
  simp only [mem]
  split
  · exact ⟨_, rfl⟩
  · split
    · exact ⟨_, rfl⟩
    · exact Option.ne_none_iff_exists'.1 (S.slots w h)

theorem mapped_out (s : Fin S.n → Nat) {i : Nat} (h : i < S.n) : ∃ u, S.mem s (.out i) = some u := by
  simp only [mem]
  split
  · exact ⟨_, rfl⟩
  · exact Option.ne_none_iff_exists'.1 (S.outs i h)

theorem mem_slot (s : Fin S.n → Nat) (i : Fin S.n) (h : i.val % 32 = 0) (hs : s i = 5) :
    Prog.set (S.mem s) (.slot (i.val / 32)) (S.warp (i.val / 32)) = S.mem (Core.bump s (one i)) := by
  have hv := S.seen_val s i
  funext p
  cases p with
  | slot w =>
    by_cases e : w = i.val / 32
    · subst e
      have e2 : 32 * (i.val / 32) = i.val := by omega
      rw [Prog.set_same]
      simp only [mem, seen_one, e2]
      rw [ite_eq_right (by
        rintro ⟨h1, h2⟩
        rw [ite_eq_left (by omega)] at h2; omega)]
      simp [hs]
    · rw [Prog.set_other _ _ (fun h' => e (by injection h'))]
      have e2 : ¬ 32 * w = i.val := by omega
      have c1 : (w = 0 ∧ 13 < S.seen (Core.bump s (one i)) 0) ↔ (w = 0 ∧ 13 < S.seen s 0) := by
        rw [seen_one]
        constructor
        · rintro ⟨rfl, h2⟩; rw [ite_eq_right (by omega)] at h2; exact ⟨rfl, h2⟩
        · rintro ⟨rfl, h2⟩; rw [ite_eq_right (by omega)]; exact ⟨rfl, h2⟩
      simp only [mem, c1]
      rw [seen_one, ite_eq_right e2]
  | out x =>
    rw [Prog.set_other _ _ (fun h' => by cases h')]
    simp only [mem]
    rw [seen_one]
    by_cases e : x = i.val
    · subst e; rw [ite_eq_left rfl, hv, hs]; rfl
    · rw [ite_eq_right e]

theorem mem_total (s : Fin S.n → Nat) (i : Fin S.n) (h : i.val = 0) (hs : s i = 13) :
    Prog.set (S.mem s) (.slot 0) S.total = S.mem (Core.bump s (one i)) := by
  have hv := S.seen_val s i
  rw [h, hs] at hv
  funext p
  cases p with
  | slot w =>
    by_cases e : w = 0
    · subst e
      rw [Prog.set_same]
      simp [mem, seen_one, h, hs]
    · rw [Prog.set_other _ _ (fun h' => e (by injection h'))]
      have e2 : ¬ 32 * w = i.val := by omega
      simp only [mem, e, false_and, ite_false]
      rw [seen_one, ite_eq_right e2]
  | out x =>
    rw [Prog.set_other _ _ (fun h' => by cases h')]
    simp only [mem]
    rw [seen_one]
    by_cases e : x = i.val
    · rw [ite_eq_left e, e, h, hv, hs]; rfl
    · rw [ite_eq_right e]

theorem mem_out (s : Fin S.n → Nat) (i : Fin S.n) (hs : s i = 16) :
    Prog.set (S.mem s) (.out i) S.total = S.mem (Core.bump s (one i)) := by
  have hv := S.seen_val s i
  funext p
  cases p with
  | slot w =>
    rw [Prog.set_other _ _ (fun h' => by cases h')]
    have c1 : (13 < S.seen (Core.bump s (one i)) 0) ↔ (13 < S.seen s 0) := by
      rw [seen_one]; split
      · rename_i e; rw [e, hv, hs]; decide
      · exact Iff.rfl
    have c2 : (5 < S.seen (Core.bump s (one i)) (32 * w)) ↔ (5 < S.seen s (32 * w)) := by
      rw [seen_one]; split
      · rename_i e; rw [e, hv, hs]; decide
      · exact Iff.rfl
    simp only [mem, c1, c2]
  | out x =>
    by_cases e : x = i.val
    · subst e
      rw [Prog.set_same]
      simp [mem, seen_one, hs]
    · rw [Prog.set_other _ _ (fun h' => e (by injection h'))]
      simp only [mem]
      rw [seen_one, ite_eq_right e]

theorem run_store {k : S.P} {p : Place} {v : V} {m m' : Place → Option V} (h : ∃ u, m p = some u)
    (e : Prog.set m p v = m') : S.core.step (.store p v k) m = some (k, m') := by
  obtain ⟨u, hu⟩ := h
  show (m p).map _ = _
  rw [hu, ← e]; rfl

theorem run_load {k : V → S.P} {p : Place} {v : V} {m : Place → Option V} (h : m p = some v) :
    S.core.step (.load p k) m = some (k v, m) := by
  show (m p).map _ = _
  rw [h]; rfl

theorem run_skip {k : S.P} {m : Place → Option V} : S.core.step (.skip k) m = some (k, m) := rfl

theorem own {k : Nat} (s : Fin S.n → Nat) (i : Fin S.n)
    (hall : ∀ k' i G, k' < 17 → S.team k' i = some G → ∀ j, G j = true → k' < s i → k' < s j) (hk : k < 17)
    (h : S.team k i = none) (hs : s i = k) :
    S.core.step (S.code i k) (S.mem s) = some (S.code i (k + 1), S.mem (Core.bump s (one i))) := by
  have hw := S.most
  have hi : i.val < 32 * S.warps := i.isLt
  rcases S.team_none hk h with rfl | rfl | ⟨h1, h2, h3⟩ | rfl | rfl | rfl
  · simp only [code, leave]
    split
    · rename_i e
      refine S.run_store (S.mapped_slot s (by omega)) ?_
      rw [← S.mem_slot s i e hs]
      simp only [low, e, net_tree, warp]
    · rename_i e
      rw [S.mem_skip s i (by omega) (by omega) (by omega)]
      exact S.run_skip
  · rw [S.mem_skip s i (by omega) (by omega) (by omega)]
    simp only [code, pick]
    split
    · rename_i e
      have he : (32 * i.val) < S.n := Nat.mul_lt_mul_of_pos_left e (by decide)
      have h6 := hall 6 i S.everyone (by decide) rfl ⟨32 * i.val, he⟩ rfl (by omega)
      have : S.mem s (.slot i) = some (S.high i 0) := by
        simp only [mem]
        rw [ite_eq_right (by
          rintro ⟨h1, h2⟩
          have hv := S.seen_val s i
          rw [h1] at hv
          omega)]
        rw [ite_eq_left (by simp only [seen, he, dite_true]; omega)]
        simp only [high, ite_eq_left (show i.val < 32 by omega), net, top, ite_eq_left e]
      exact S.run_load this
    · rename_i e
      have : S.high i 0 = S.zero := by
        simp only [high, net, top, ite_eq_right e, ite_self]
      rw [this]
      exact S.run_skip
  · rw [S.mem_skip s i (by omega) (by omega) (by omega)]
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 8 := ⟨k - 8, by omega⟩
    obtain ⟨K, hK⟩ := S.code_high (k := k) (by omega)
    rw [(hK i).1, S.lift_ge h3, (hK i).2]
    simp only [high, ite_eq_right h3]
    exact S.run_skip
  · simp only [code, post]
    split
    · rename_i e
      refine S.run_store (S.mapped_slot s (by omega)) ?_
      rw [← S.mem_total s i e hs]
      simp only [high, e, net_tree, total]
      rfl
    · rename_i e
      rw [S.mem_skip s i (by omega) (by omega) (by omega)]
      exact S.run_skip
  · rw [S.mem_skip s i (by omega) (by omega) (by omega)]
    have h0 : 0 < 32 * S.warps := by omega
    have h14 := hall 14 i S.everyone (by decide) rfl ⟨0, h0⟩ rfl (by omega)
    have : S.mem s (.slot 0) = some S.total := by
      simp only [mem]
      rw [ite_eq_left ⟨trivial, by simp only [seen, n, h0, dite_true]; omega⟩]
    exact S.run_load this
  · exact S.run_store (S.mapped_out s hi) (S.mem_out s i hs)

theorem gives_bar {f : Fin S.n → Option S.P} {i : Fin S.n} {site : Nat} {k : S.P} (h : f i = some (S.bar i site k)) :
    S.core.gives f i = some k := by
  show (f i).bind _ = _
  rw [h]; rfl

theorem gives_bfly {f : Fin S.n → Option S.P} {i p : Fin S.n} {d : Nat} {k k' : V → S.P} {v u : V} (hd : d < 32)
    (hi : f i = some (S.bfly i d k v)) (hp : f p = some (S.bfly p d k' u))
    (e : p.val = 32 * (i.val / 32) + ((i.val % 32) ^^^ d)) : S.core.gives f i = some (k (S.add v u)) := by
  have wi : S.core.words f i = some (some v, d) := by
    show (f i).bind _ = _
    rw [hi]; rfl
  have wp : S.core.words f p = some (some u, d) := by
    show (f p).bind _ = _
    rw [hp]; rfl
  have src : (source .bfly (i.val % 32) d 31).1 = (i.val % 32) ^^^ d := by
    rw [source_bfly _ (Nat.mod_lt _ (by decide)) _ hd]
  have ha : S.answer (.bfly 0xffffffff#32) (S.core.words f) i = some (some u) := by
    simp only [answer, wi, Option.bind_some, src]
    have hlt : 32 * (i.val / 32) + ((i.val % 32) ^^^ d) < S.n := e ▸ p.isLt
    rw [dite_eq_left hlt]
    have : (⟨32 * (i.val / 32) + ((i.val % 32) ^^^ d), hlt⟩ : Fin S.n) = p := Fin.ext e.symm
    rw [this, wp]; rfl
  show (f i).bind _ = _
  rw [hi]
  show (S.answer (.bfly 0xffffffff#32) (S.core.words f) i).bind _ = _
  rw [ha]; rfl

theorem partner (i : Fin S.n) {d : Nat} (hd : d < 32) :
    ∃ p : Fin S.n, p.val = 32 * (i.val / 32) + ((i.val % 32) ^^^ d) ∧ p.val / 32 = i.val / 32 ∧
      p.val % 32 = (i.val % 32) ^^^ d := by
  have hx : (i.val % 32) ^^^ d < 32 := Nat.xor_lt_two_pow (n := 5) (Nat.mod_lt _ (by decide)) hd
  have hi := i.isLt
  exact ⟨⟨32 * (i.val / 32) + ((i.val % 32) ^^^ d), by simp only [n] at hi ⊢; omega⟩, rfl, by show (_ + _) / 32 = _; omega,
    by show (_ + _) % 32 = _; omega⟩

theorem off_lt {k : Nat} (h : k < 5) : off k < 32 := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl <;> decide

theorem gives {k : Nat} {G : Fin S.n → Bool} (s : Fin S.n → Nat) (i : Fin S.n) (hG : S.team k i = some G)
    (hs : ∀ j, G j = true → s j = k) (f : Fin S.n → Option S.P) (hf : ∀ j, G j = true → f j = some (S.code j k)) :
    (∀ j, G j = true → S.core.gives f j = some (S.code j (k + 1))) ∧ S.mem (Core.bump s G) = S.mem s := by
  have hk := S.team_some hG
  refine ⟨fun j hj => ?_, S.mem_meet s G hs (by omega)⟩
  have mate : ∀ p : Fin S.n, p.val / 32 = j.val / 32 → S.mates j p = true := by
    intro p hp; simp [mates, hp]
  rcases S.team_some (S.team_part hG hj) with ⟨h1, rfl⟩ | ⟨h1, h2, h3, rfl⟩ | ⟨rfl | rfl, rfl⟩
  · obtain ⟨K, hK⟩ := S.code_low h1
    obtain ⟨p, e1, e2, e3⟩ := S.partner j (off_lt h1)
    have := S.gives_bfly (off_lt h1) ((hf j hj).trans (by rw [(hK j).1])) ((hf p (mate p e2)).trans (by rw [(hK p).1])) e1
    rw [this, (hK j).2]
    simp only [low, net, e2, e3]
    rfl
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 8 := ⟨k - 8, by omega⟩
    have h1' : k < 5 := by omega
    obtain ⟨K, hK⟩ := S.code_high h1'
    obtain ⟨p, e1, e2, e3⟩ := S.partner j (off_lt h1')
    have hp : p.val < 32 := by omega
    have ej : j.val / 32 = 0 := by omega
    have em : j.val % 32 = j.val := by omega
    have := S.gives_bfly (off_lt h1') ((hf j hj).trans (by rw [(hK j).1, S.lift_lt h3]))
      ((hf p (mate p e2)).trans (by rw [(hK p).1, S.lift_lt hp])) e1
    rw [this, (hK j).2]
    have ep : p.val = j.val ^^^ off k := by rw [e1, ej, em]; simp
    simp only [high, h3, ite_true, net, ep, ep ▸ hp]
    rfl
  · exact S.gives_bar (hf j hj)
  · exact S.gives_bar (hf j hj)

def staged : S.core.Staged where
  last := 17
  code := S.code
  mem := S.mem
  team := S.team
  self := S.team_self
  part := S.team_part
  go := S.go
  asks := fun _ h => (S.asks h).imp fun _ h => ⟨h.1, h.2.1⟩
  alike := by
    intro k G i j r r' _ hG hj v v'
    obtain ⟨a, va, _, ca, ka⟩ := S.asks hG
    obtain ⟨b, vb, _, cb, kb⟩ := S.asks (S.team_part hG hj)
    cases v.symm.trans va
    cases v'.symm.trans vb
    exact ⟨cb.trans ca.symm, kb.trans ka.symm⟩
  ends := fun _ => rfl
  own := S.own
  gives := fun s i _ hG hs f hf _ => S.gives s i hG hs f hf
  fins := fun s i h => S.mem_skip s i (by omega) (by omega) (by omega)

def start : Block S.core.machine := ⟨fun i => some (S.kernel i), S.init⟩

theorem start_eq : S.start = S.staged.block (fun _ => 0) := by
  refine ext ?_ ?_
  · funext i
    have e : S.low i 0 = S.x i := by
      show S.x (32 * (i.val / 32) + i.val % 32) = _
      rw [Nat.div_add_mod]
    show some (S.kernel i) = some (S.code i 0)
    simp only [kernel, code, e]
  · funext p
    cases p with
    | slot w => simp [start, Core.Staged.block, staged, mem, seen]
    | out i => simp [start, Core.Staged.block, staged, mem, seen]

theorem block_reduce {ks : List (Lab S.n)} {c : Block S.core.machine} (h : Run S.core.machine S.start ks c)
    (hf : Final c) (i : Fin S.n) : c.mem (.out i) = some S.total := by
  rw [S.start_eq] at h
  rw [S.staged.result h hf]
  show (if 16 < S.seen _ i.val then _ else _) = _
  rw [seen_val]
  rfl

theorem total_plain (comm : ∀ a b, S.add a b = S.add b a) (assoc : ∀ a b c, S.add (S.add a b) c = S.add a (S.add b c))
    (id : ∀ a, S.add S.zero a = a) : S.total = plain S.add S.zero S.x (32 * S.warps) := by
  have id' : ∀ a, S.add a S.zero = a := fun a => (comm _ _).trans (id a)
  have rows : ∀ m ≤ S.warps, plain S.add S.zero S.top m = plain S.add S.zero S.x (32 * m) := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro h
      rw [Nat.mul_succ, plain_add assoc id' _ (32 * m) 32, ← ih (by omega)]
      show S.add _ (S.top m) = _
      rw [show S.top m = S.warp m from ite_eq_left (by omega), warp, tree_plain comm assoc id]
      rfl
  have rest : ∀ d, plain S.add S.zero S.top (S.warps + d) = plain S.add S.zero S.top S.warps := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      show S.add (plain S.add S.zero S.top (S.warps + d)) (S.top (S.warps + d)) = _
      rw [ih, show S.top (S.warps + d) = S.zero from ite_eq_right (by omega), id']
  have hw := S.most
  rw [total, tree_plain comm assoc id, show 32 = S.warps + (32 - S.warps) by omega, rest, rows _ (Nat.le_refl _)]
  rw [show S.warps + (32 - S.warps) = 32 by omega]

theorem block_reduce_ends {ks : List (Lab S.n)} {c : Block S.core.machine} (h : Run S.core.machine S.start ks c) :
    Final c ∨ ∃ a c', Step S.core.machine c a c' := by
  rw [S.start_eq] at h
  exact S.staged.runs_on h

end Setup

end PtxThreads.Reduce

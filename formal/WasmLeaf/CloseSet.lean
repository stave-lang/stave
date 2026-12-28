import WasmLeaf.CallStep

set_option autoImplicit false

namespace WasmLeaf

open Ir (World Mem Val FnId)
open Leaf (Contract Goes Reach Moves Turn Called AtCall FnSim Done Deep)

def GoalAt (n : Nat) (P : Prog) (W : World) (M : Ir.Module) (calls : FnId → List FnId) (f : FnId) : Prop :=
  ∀ args m0 a0, Enter P M f args m0 a0 → ∃ R, FnSim (sized P M n) W M calls f args m0 a0 R

theorem goal_one (P : Prog) (W : World) (M : Ir.Module) (calls : FnId → List FnId) (f : FnId) :
    GoalAt 1 P W M calls f ↔ Goal P W M calls f := Iff.rfl

section Sizes

variable {P : Prog} {W : World} {M : Ir.Module} {n k : Nat}

theorem goes_resized {a b : (sized P M n).State} {tr : List Ir.Event} (h : Goes (sized P M n) a tr b) :
    Goes (sized P M k) a tr b := by
  induction h with
  | here a => exact .here (C := sized P M k) a
  | more h1 _ ih => exact .more (C := sized P M k) h1 ih
  | talk h1 _ _ => exact h1.elim

theorem moves_resized {a b : (sized P M n).State} {tr : List Ir.Event} (h : Moves (sized P M n) a tr b) :
    Moves (sized P M k) a tr b := by
  rcases h with ⟨z, h1, h2⟩ | ⟨z, e, u, h1, _, _⟩
  · exact .inl ⟨z, h1, goes_resized h2⟩
  · exact h1.elim

theorem turn_resized (h : n ≤ k) {calls : FnId → List FnId} {f : FnId} {args : List Val} {m0 : Mem} {a0 : (sized P M n).State}
    {R : Ir.State → (sized P M n).State → Prop} {s : Ir.State} {a : (sized P M n).State}
    (T : Turn (sized P M n) W M calls f args m0 a0 R s a) : Turn (sized P M k) W M calls f args m0 a0 R s a := by
  cases T with
  | wrong w b h1 h2 => exact .wrong (C := sized P M k) w b h1 (goes_resized h2)
  | go s' b h1 h2 h3 => exact .go (C := sized P M k) s' b h1 (moves_resized h2) h3
  | ret v m b h1 h2 h3 => exact .ret (C := sized P M k) v m b h1 (goes_resized h2) h3
  | trap q st m b h1 h2 h3 h4 => exact .trap (C := sized P M k) q st m b h1 (goes_resized h2) h3 h4
  | tight b h1 h2 h3 => exact .tight (C := sized P M k) b h1 (goes_resized h2) h3
  | halt o as m b h1 h2 h3 => exact .halt (C := sized P M k) o as m b h1 (goes_resized h2) h3
  | full t g as d fr b h1 h2 hf h3 h4 h5 =>
    exact .full (C := sized P M k) t g as d fr b h1 h2 hf (Nat.lt_of_lt_of_le h3 (Nat.add_le_add_right h _)) (goes_resized h4) h5
  | call t g as d fr b h1 h2 hf hg h3 c =>
    exact .call (C := sized P M k) t g as d fr b h1 h2 hf hg (moves_resized h3)
      ⟨c.enter, c.less, Nat.le_trans c.size (Nat.add_le_add_left h _), c.back⟩

theorem GoalAt.mono (h : n ≤ k) {calls : FnId → List FnId} {f : FnId} (G : GoalAt n P W M calls f) : GoalAt k P W M calls f := by
  intro args m0 a0 E
  obtain ⟨R, S⟩ := G args m0 a0 E
  exact ⟨R, S.start, fun s a h1 => turn_resized h (S.turn s a h1)⟩

theorem GoalAt.more {calls more : FnId → List FnId} {f : FnId} (h : ∀ g ∈ calls f, g ∈ more f) (G : GoalAt n P W M calls f) :
    GoalAt n P W M more f := by
  intro args m0 a0 E
  obtain ⟨R, S⟩ := G args m0 a0 E
  refine ⟨R, S.start, fun s a h1 => ?_⟩
  cases S.turn s a h1 with
  | wrong w b h1 h2 => exact .wrong w b h1 h2
  | go s' b h1 h2 h3 => exact .go s' b h1 h2 h3
  | ret v m b h1 h2 h3 => exact .ret v m b h1 h2 h3
  | trap q st m b h1 h2 h3 h4 => exact .trap q st m b h1 h2 h3 h4
  | tight b h1 h2 h3 => exact .tight b h1 h2 h3
  | halt o as m b h1 h2 h3 => exact .halt o as m b h1 h2 h3
  | full t g as d fr b h1 h2 hf h3 h4 h5 => exact .full t g as d fr b h1 h2 hf h3 h4 h5
  | call t g as d fr b h1 h2 hf hg h3 c => exact .call t g as d fr b h1 h2 hf (h g hg) h3 c

end Sizes

def wide (P : Prog) (M : Ir.Module) (n : Nat) {H : Type} (host : Host H) : Contract :=
  (sized P M n).heard H (fun _ _ _ => False) (answer P host)

section Whole

variable {P : Prog} {W : World} {M : Ir.Module} {n k : Nat} {H : Type} {host : Host H}

theorem goes_wide {a b : (wide P M n host).State} {tr : List Ir.Event} (h : Goes (wide P M n host) a tr b) :
    Goes (wide P M k host) a tr b := by
  induction h with
  | here a => exact .here (C := wide P M k host) a
  | more h1 _ ih => exact .more (C := wide P M k host) h1 ih
  | talk h1 _ ih => exact .talk (C := wide P M k host) h1 ih

theorem moves_wide {a b : (wide P M n host).State} {tr : List Ir.Event} (h : Moves (wide P M n host) a tr b) :
    Moves (wide P M k host) a tr b := by
  rcases h with ⟨z, h1, h2⟩ | ⟨z, e, u, h1, h2, h3⟩
  · exact .inl ⟨z, h1, goes_wide h2⟩
  · exact .inr ⟨z, e, u, h1, goes_wide h2, h3⟩

theorem meets_wide {f : FnId} (h : Leaf.Meets (wide P M n host) W M f) : Leaf.Meets (wide P M k host) W M f := by
  intro r args m0 a0 hE hr
  obtain ⟨c, s0, h1, D⟩ := h r args m0 a0 hE hr
  refine ⟨c, s0, h1, ?_⟩
  have hroom : a0.1.left < P.limit + 1 := Nat.lt_succ_of_le (Enter.left hE)
  cases D with
  | wrong w b h1 h2 => exact .wrong (C := wide P M k host) w b h1 (goes_wide (n := n) (k := k) h2)
  | ret v m b h1 h2 h3 => exact .ret (C := wide P M k host) v m b h1 (goes_wide (n := n) (k := k) h2) h3
  | trap q st m b h1 h2 h3 h4 => exact .trap (C := wide P M k host) q st m b h1 (goes_wide (n := n) (k := k) h2) h3 h4
  | deep b h1 h2 h3 =>
    obtain ⟨x, g, as, d, below, k1, k2, _⟩ := h1
    exact .deep (C := wide P M k host) b ⟨x, g, as, d, below, k1, k2, Nat.lt_of_lt_of_le hroom (Nat.le_add_left _ _)⟩ (goes_wide (n := n) (k := k) h2) h3
  | tight b h1 h2 h3 => exact .tight (C := wide P M k host) b h1 (goes_wide (n := n) (k := k) h2) h3
  | halt o as m b h1 h2 h3 => exact .halt (C := wide P M k host) o as m b h1 (goes_wide (n := n) (k := k) h2) h3
  | forever h1 =>
    obtain ⟨x, y, t, h2, h3, h4⟩ := h1
    exact .forever ⟨x, y, t, h2, h3, fun i => ⟨(h4 i).1, moves_wide (n := n) (k := k) (h4 i).2⟩⟩

theorem close_set {calls : FnId → List FnId} {fs given : List FnId} (runtime : ∀ f ∈ given, Meets P host W M f)
    (each : ∀ f ∈ fs, GoalAt n P W M calls f) (closed : ∀ f ∈ fs, ∀ g ∈ calls f, g ∈ fs ∨ g ∈ given) :
    ∀ f ∈ fs, Meets P host W M f := by
  have h : ∀ f ∈ fs, Leaf.Meets (wide P M n host) W M f :=
    Leaf.close_heard (C := sized P M n) (quiet P M) (fun f hf => meets_wide (n := 1) (runtime f hf)) (fun f hf => .inr (each f hf)) closed
  exact fun f hf => meets_wide (k := 1) (h f hf)

end Whole

def closedIn (calls : Array (Array FnId)) (acc base : Array Bool) : Bool :=
  (Array.range acc.size).all fun f => !acc.getD f false ||
    (calls[f]?).any fun gs => gs.all fun g => acc.getD g false || base.getD g false

def keep (calls : Array (Array FnId)) (base : Array Bool) : Nat → Array Bool → Array Bool
  | 0, acc => acc
  | n + 1, acc =>
    let next := acc.mapIdx fun f b => b && ((calls[f]?).any fun gs => gs.all fun g => acc.getD g false || base.getD g false)
    if next == acc then acc else keep calls base n next

def listed (calls : Array (Array FnId)) (f : FnId) : List FnId := (calls.getD f #[]).toList

theorem closedIn_sound {calls : Array (Array FnId)} {acc base : Array Bool} (h : closedIn calls acc base = true) {f : FnId}
    (hf : acc.getD f false = true) {g : FnId} (hg : g ∈ listed calls f) : acc.getD g false = true ∨ base.getD g false = true := by
  unfold closedIn at h
  rw [Array.all_eq_true_iff_forall_mem] at h
  have hz : f < acc.size := by
    refine Nat.lt_of_not_le fun hz => ?_
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hz] at hf
    cases hf
  have h1 := h f (Array.mem_range.mpr hz)
  rw [hf] at h1
  unfold listed at hg
  rw [Array.getD_eq_getD_getElem?] at hg
  cases hc : calls[f]? with
  | none => rw [hc] at hg; cases hg
  | some gs =>
    rw [hc] at h1 hg
    have h2 : gs.all (fun g => acc.getD g false || base.getD g false) = true := by simpa using h1
    rw [Array.all_eq_true_iff_forall_mem] at h2
    have h3 := h2 g (Array.mem_toList_iff.mp hg)
    rwa [Bool.or_eq_true] at h3

theorem closed_meets {n : Nat} {P : Prog} {W : World} {M : Ir.Module} {H : Type} {host : Host H} {calls : Array (Array FnId)}
    {acc base : Array Bool} (h : closedIn calls acc base = true) (runtime : ∀ f, base.getD f false = true → Meets P host W M f)
    (each : ∀ f, acc.getD f false = true → GoalAt n P W M (listed calls) f) :
    ∀ f, acc.getD f false = true → Meets P host W M f := by
  have hz : ∀ {a : Array Bool} {f : FnId}, a.getD f false = true ↔ f ∈ (List.range a.size).filter fun f => a.getD f false := by
    intro a f
    rw [List.mem_filter, List.mem_range]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    refine Nat.lt_of_not_le fun hz => ?_
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hz] at h
    cases h
  intro f hf
  exact close_set (fun f hf => runtime f (hz.mpr hf)) (fun f hf => each f (hz.mpr hf))
    (fun f hf g hg => (closedIn_sound h (hz.mpr hf) hg).imp hz.mp hz.mp) f (hz.mp hf)

end WasmLeaf

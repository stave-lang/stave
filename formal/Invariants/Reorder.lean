import Invariants.Elements

open Model

namespace Invariants

theorem access_keeps_below {m m' : Mem} {a : Access} {b lo len n : Nat} (h : AllBelow m b lo len n)
    (ha : m.access a = some m') (hw : ∀ p v, a = .write p v → v < n) : AllBelow m' b lo len n :=
  deed_keeps_below_anywhere (d := .access a) h ha (fun p v hd _ _ _ => by
    rcases hd with hd | hd
    · cases hd; exact hw p v rfl
    · cases hd)

def swapped (m : Mem) (p q : Ptr) : Option Mem :=
  (m.read p).bind (fun a => (a.2.read q).bind (fun b => (b.2.write p b.1).bind (fun m' => m'.write q a.1)))

theorem swap_keeps_below {m m' : Mem} {p q : Ptr} {b lo len n : Nat} (h : AllBelow m b lo len n)
    (hs : swapped m p q = some m') (hp : p.block = b ∧ lo ≤ p.off ∧ p.off < lo + len)
    (hq : q.block = b ∧ lo ≤ q.off ∧ q.off < lo + len) : AllBelow m' b lo len n := by
  obtain ⟨⟨v, m₁⟩, h1, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨⟨w, m₂⟩, h2, hs⟩ := Option.bind_eq_some_iff.mp hs
  obtain ⟨m₃, h3, h4⟩ := Option.bind_eq_some_iff.mp hs
  have hv := load_below h h1 hp.1 hp.2.1 hp.2.2
  have k1 : AllBelow m₁ b lo len n := access_keeps_below (a := .read p) h (by simp [Mem.access, h1]) (by simp)
  have hw := load_below k1 h2 hq.1 hq.2.1 hq.2.2
  have k2 : AllBelow m₂ b lo len n := access_keeps_below (a := .read q) k1 (by simp [Mem.access, h2]) (by simp)
  have k3 : AllBelow m₃ b lo len n :=
    access_keeps_below (a := .write p w) k2 h3 (fun _ _ e => by cases e; exact hw)
  exact access_keeps_below (a := .write q v) k3 h4 (fun _ _ e => by cases e; exact hv)

def contents (m : Mem) (b lo len : Nat) : List (Option Nat) := (List.range len).map (fun i => m.valAt b (lo + i))

theorem below_contents {m : Mem} {b lo len n : Nat} :
    AllBelow m b lo len n ↔ ∀ v, some v ∈ contents m b lo len → v < n := by
  constructor
  · intro h v hv
    obtain ⟨i, hi, he⟩ := List.mem_map.mp hv
    exact h i (List.mem_range.mp hi) v he
  · intro h i hi v hv
    exact h v (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, hv⟩)

theorem from_table_keeps_below {m m' : Mem} {b b' lo lo' len len' n : Nat} (h : AllBelow m b lo len n)
    (hs : ∀ v, some v ∈ contents m' b' lo' len' → some v ∈ contents m b lo len) : AllBelow m' b' lo' len' n :=
  below_contents.mpr (fun v hv => below_contents.mp h v (hs v hv))

theorem permuted_keeps_below {m m' : Mem} {b b' lo lo' len len' n : Nat} (h : AllBelow m b lo len n)
    (hs : (contents m' b' lo' len').Perm (contents m b lo len)) : AllBelow m' b' lo' len' n :=
  from_table_keeps_below h (fun _ hv => hs.mem_iff.mp hv)

theorem index_table_load {m m' m'' : Mem} {p : Ptr} {b lo len n v : Nat} {ds : List Deed} (h : AllBelow m b lo len n)
    (hd : deeds m ds = some m')
    (hw : ∀ d ∈ ds, ∀ p v, (d = .access (.write p v) ∨ d = .outside p v) → p.block = b → lo ≤ p.off →
      p.off < lo + len → v < n)
    (hr : m'.read p = some (v, m'')) (hb : p.block = b) (hl : lo ≤ p.off) (hu : p.off < lo + len) : v < n :=
  load_below (deeds_keep_below h hd hw) hr hb hl hu

def tableSwapped : Mem :=
  ⟨[⟨true, [⟨some 1, [([0], .active)]⟩, ⟨some 0, [([0], .active)]⟩, ⟨none, [([0], .active)]⟩]⟩], 1⟩

theorem table_swap_runs : swapped tableMem ⟨0, 0, [0]⟩ ⟨0, 1, [0]⟩ = some tableSwapped := by decide

theorem table_swapped_below : AllBelow tableSwapped 0 0 3 2 :=
  swap_keeps_below tableMem_below table_swap_runs (by decide) (by decide)

def largeWrite : Mem :=
  ⟨[⟨true, [⟨some 5, [([0], .active)]⟩, ⟨some 1, [([0], .active)]⟩, ⟨none, [([0], .active)]⟩]⟩], 1⟩

theorem large_write_breaks : deed tableMem (.access (.write ⟨0, 0, [0]⟩ 5)) = some largeWrite ∧
    ¬ AllBelow largeWrite 0 0 3 2 := ⟨by decide, fun h => absurd (h 0 (by decide) 5 rfl) (by decide)⟩

theorem foreign_write_breaks : deed tableMem (.outside ⟨0, 0, [0]⟩ 5) = some largeWrite ∧
    ¬ AllBelow largeWrite 0 0 3 2 := ⟨by decide, large_write_breaks.2⟩

end Invariants

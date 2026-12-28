import Ir.Less
import WasmLeaf.CallFind

set_option autoImplicit false

namespace WasmLeaf

open Ir (World Mem Val FnId Ty Types Region)

structure Held (P : Prog) (T : Types) (top : Nat) (g : Wasm.Memory) (t : Ty) (v : Val) (vs : List Wasm.Value) : Prop where
  rep : Rep T g t v vs
  apart : Apart P T top t vs

def Boxed (T : Types) (g : Wasm.Memory) (t : Ty) (v : Val) (x : BitVec 64) : Prop := T.ok t v ∧ ImageAt g (T.store t v) x

section Lists

variable {P : Prog} {T : Types} {g : Wasm.Memory} {top : Nat}

theorem args_nil : Args P T g top [] [] [] := rfl

theorem args_cons {t : Ty} {ts : List Ty} {v : Val} {as : List Val} {p q : List Wasm.Value} (h : Held P T top g t v p)
    (k : Args P T g top ts as q) : Args P T g top (t :: ts) (v :: as) (p ++ q) := ⟨p, q, rfl, h.rep, h.apart, k⟩

theorem args_uncons {t : Ty} {ts : List Ty} {v : Val} {as : List Val} {vs : List Wasm.Value}
    (k : Args P T g top (t :: ts) (v :: as) vs) : ∃ p q, vs = p ++ q ∧ Held P T top g t v p ∧ Args P T g top ts as q := by
  obtain ⟨p, q, h1, h2, h3, h4⟩ := k
  exact ⟨p, q, h1, ⟨h2, h3⟩, h4⟩

theorem Held.lower {t : Ty} {v : Val} {vs : List Wasm.Value} (h : Held P T top g t v vs) {top' : Nat} (ht : top' ≤ top) :
    Held P T top' g t v vs := ⟨h.rep, fun a h1 h2 i hi hb => h.apart a h1 h2 i hi ⟨hb.1, Nat.lt_of_lt_of_le hb.2 ht⟩⟩

theorem Rep.other {t : Ty} {v : Val} {vs : List Wasm.Value} {k : Wasm.Memory} (h : Rep T g t v vs) (hs : shape T t ≠ .area) :
    Rep T k t v vs := by
  refine ⟨h.1, ?_⟩
  have h := h.2
  cases e : shape T t <;> rw [e] at h
  case area => exact absurd e hs
  all_goals exact h

theorem Held.other {t : Ty} {v : Val} {vs : List Wasm.Value} {k : Wasm.Memory} {top' : Nat} (h : Held P T top g t v vs)
    (hs : shape T t ≠ .area) : Held P T top' k t v vs := ⟨h.rep.other hs, fun _ e => absurd e hs⟩

theorem ImageAt.same {k : Wasm.Memory} {cs : Ir.Cells} {a : BitVec 64} (h : ImageAt g cs a)
    (hk : ∀ i : Nat, i < cs.length → k.fn (a + BitVec.ofNat 64 i) = g.fn (a + BitVec.ofNat 64 i)) : ImageAt k cs a := by
  intro j b hj
  rw [hk j (List.getElem?_eq_some_iff.mp hj).1]
  exact h j b hj

theorem Boxed.same {k : Wasm.Memory} {t : Ty} {v : Val} {a : BitVec 64} (h : Boxed T g t v a)
    (hk : ∀ i : Nat, i < (T.lay t).size → k.fn (a + BitVec.ofNat 64 i) = g.fn (a + BitVec.ofNat 64 i)) : Boxed T k t v a :=
  ⟨h.1, h.2.same fun i hi => hk i (by rwa [Ir.store_length] at hi)⟩

theorem Boxed.held {t : Ty} {v : Val} {a : BitVec 64} (h : Boxed T g t v a) (hs : shape T t = .area)
    (hi : a.toNat + (T.lay t).size ≤ g.size) (ha : ∀ i, i < (T.lay t).size → ¬ Below P top (a + BitVec.ofNat 64 i)) :
    Held P T top g t v [.i64 a] :=
  ⟨⟨h.1, by rw [hs]; exact ⟨a, rfl, hi, h.2⟩⟩, fun x _ e i hx => by cases e; exact ha i hx⟩

end Lists

section After

variable {P : Prog} {M : Ir.Module} {f g : FnId} {args : List Val} {own : List Region} {m0 m m' : Mem} {a0 a b : Wasm.State}
  {fr : Wasm.Frame} {rest : List Wasm.Frame} {vs st : List Wasm.Value} {v : Option Val}

theorem Back.sp (B : Back P M f g own m0 a0 m a fr rest vs st v m' b) : WasmLeaf.sp b = WasmLeaf.sp a := sp_congr B.globals

theorem Back.home_byte (E : Enter P M f args m0 a0) (K : Keeps P M f own m0 a0 m a)
    (B : Back P M f g own m0 a0 m a fr rest vs st v m' b) {x : BitVec 64} (hx : Home (WasmLeaf.sp a) (WasmLeaf.sp a0) x)
    (h1 : ∀ r ∈ own, r.has x 1 = false) (h2 : ¬ OutAt M g vs x) : b.mem.fn x = a.mem.fn x :=
  B.home x hx (K.clear E hx h1) h2

structure Safe (M : Ir.Module) (g : FnId) (own : List Region) (vs : List Wasm.Value) (s s0 : Nat) (x : BitVec 64) (n : Nat) : Prop where
  home : ∀ i : Nat, i < n → Home s s0 (x + BitVec.ofNat 64 i)
  slots : ∀ i : Nat, i < n → ∀ r ∈ own, r.has (x + BitVec.ofNat 64 i) 1 = false
  out : ∀ i : Nat, i < n → ¬ OutAt M g vs (x + BitVec.ofNat 64 i)

theorem Back.boxed (E : Enter P M f args m0 a0) (K : Keeps P M f own m0 a0 m a)
    (B : Back P M f g own m0 a0 m a fr rest vs st v m' b) {t : Ty} {w : Val} {x : BitVec 64} (h : Boxed M.tab.types a.mem t w x)
    (hs : Safe M g own vs (WasmLeaf.sp a) (WasmLeaf.sp a0) x (M.tab.types.lay t).size) : Boxed M.tab.types b.mem t w x :=
  h.same fun i hi => B.home_byte E K (hs.home i hi) (hs.slots i hi) (hs.out i hi)

theorem Back.held (E : Enter P M f args m0 a0) (K : Keeps P M f own m0 a0 m a)
    (B : Back P M f g own m0 a0 m a fr rest vs st v m' b) {t : Ty} {w : Val} {ws : List Wasm.Value}
    (h : Held P M.tab.types (WasmLeaf.sp a) a.mem t w ws)
    (hs : shape M.tab.types t = .area → ∀ x, ws = [.i64 x] → Safe M g own vs (WasmLeaf.sp a) (WasmLeaf.sp a0) x (M.tab.types.lay t).size) :
    Held P M.tab.types (WasmLeaf.sp b) b.mem t w ws := by
  by_cases ha : shape M.tab.types t = .area
  · have h1 := h.rep.2
    rw [ha] at h1
    obtain ⟨x, rfl, h2, h3⟩ := h1
    have k := B.boxed E K (⟨h.rep.1, h3⟩ : Boxed M.tab.types a.mem t w x) (hs ha x rfl)
    have hz := B.size
    refine ⟨⟨h.rep.1, by rw [ha]; exact ⟨x, rfl, by omega, k.2⟩⟩, ?_⟩
    rw [B.sp]
    exact h.apart
  · exact h.other ha

theorem Back.result (B : Back P M f g own m0 a0 m a fr rest vs st v m' b) {h : Ir.Head} (hh : M.head? g = some h) :
    match h.ret, v with
    | none, none => b.frames = { fr with pc := fr.pc + 1, stack := st } :: rest
    | some t, some w => if byArea M.tab.types (some t) then
        b.frames = { fr with pc := fr.pc + 1, stack := st } :: rest ∧ ∃ x, vs[0]? = some (.i64 x) ∧ Boxed M.tab.types b.mem t w x
      else ∃ ws, b.frames = { fr with pc := fr.pc + 1, stack := ws ++ st } :: rest ∧ Rep M.tab.types b.mem t w ws
    | _, _ => False := by
  obtain ⟨h', ws, h1, h2, h3⟩ := B.value
  rw [hh] at h1
  cases h1
  unfold Returned at h2
  cases e : h.ret with
  | none =>
    rw [e] at h2
    cases v with
    | none =>
      have h2 : ws = [] := h2
      rw [h2] at h3
      exact h3
    | some w => exact h2
  | some t =>
    rw [e] at h2
    cases v with
    | none => exact h2
    | some w =>
      dsimp only at h2 ⊢
      by_cases hb : byArea M.tab.types (some t) = true
      · rw [ite_eq_left hb] at h2 ⊢
        obtain ⟨h4, h5, x, h6, h7⟩ := h2
        rw [h4] at h3
        exact ⟨h3, x, h6, h5, h7⟩
      · rw [ite_eq_right hb] at h2 ⊢
        exact ⟨ws, h3, h2⟩

end After

theorem held_len : ∀ (n z : Nat), (Ir.bytes n z).length = n
  | 0, _ => rfl
  | n + 1, z => by rw [Ir.bytes, List.length_cons, held_len n]

theorem num_bytes : ∀ (n z : Nat), Ir.nat (Ir.bytes n z) = z % 256 ^ n
  | 0, z => by rw [Nat.pow_zero, Nat.mod_one]; rfl
  | n + 1, z => by
    show (UInt8.ofNat z).toNat + 256 * Ir.nat (Ir.bytes n (z / 256)) = _
    rw [num_bytes n, Nat.pow_succ, Nat.mul_comm (256 ^ n), Nat.mod_mul]
    rfl

theorem slice_image {g : Wasm.Memory} {cs : Ir.Cells} {x : BitVec 64} (h : ImageAt g cs x) {off : Nat} {bs : List UInt8}
    (hb : ∀ j b, bs[j]? = some b → cs[off + j]? = some (some b)) (hx : x.toNat + off + bs.length ≤ g.size) (hg : g.size ≤ 2 ^ 32) :
    g.slice (x.toNat + off) bs.length = bs := by
  unfold Wasm.Memory.slice
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map]
  by_cases hj : j < bs.length
  · rw [List.getElem?_range hj]
    have h1 := h (off + j) _ (hb j _ (List.getElem?_eq_getElem hj))
    have e : (x + BitVec.ofNat 64 (off + j)).toNat = x.toNat + off + j := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    unfold Wasm.Memory.fn at h1
    rw [e] at h1
    split at h1
    · have h2 := congrArg BitVec.toNat (Option.some.inj h1)
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt8.toNat_lt _), Nat.mod_eq_of_lt (UInt8.toNat_lt _)] at h2
      rw [List.getElem?_eq_getElem hj]
      exact congrArg some (UInt8.toNat_inj.mp h2)
    · cases h1
  · rw [List.getElem?_eq_none (by simpa using hj), List.getElem?_eq_none (by omega)]
    rfl

theorem load_image {g : Wasm.Memory} {cs : Ir.Cells} {x : BitVec 64} (h : ImageAt g cs x) {off n z : Nat}
    (hb : ∀ j b, (Ir.bytes n z)[j]? = some b → cs[off + j]? = some (some b)) (hx : x.toNat + off + n ≤ g.size) (hg : g.size ≤ 2 ^ 32) :
    g.load (x.toNat + off) n = some (z % 256 ^ n) := by
  have h1 := slice_image h hb (by rw [held_len]; exact hx) hg
  rw [held_len] at h1
  unfold Wasm.Memory.load
  rw [ite_eq_left hx, h1, num_bytes]

theorem pair_cells {T : Types} {t : Ty} {v : Val} (hs : shape T t = .pair) (hz : (T.lay t).size = 16) (hv : T.ok t v) :
    ∃ p q : BitVec 64, T.store t v = (Ir.bytes 8 p.toNat ++ Ir.bytes 8 q.toNat).map some ∧
      ∀ g, Rep T g t v [.i64 p, .i64 q] := by
  have hfit : ∀ p q : Nat, Ir.fit 16 (Ir.cells (Ir.bytes 8 p ++ Ir.bytes 8 q)) = (Ir.bytes 8 p ++ Ir.bytes 8 q).map some := by
    intro p q
    unfold Ir.fit Ir.cells
    have hl : ((Ir.bytes 8 p ++ Ir.bytes 8 q).map some).length = 16 := by
      rw [List.length_map, List.length_append, held_len, held_len]
    rw [hl]
    show ((Ir.bytes 8 p ++ Ir.bytes 8 q).map some ++ []).take 16 = _
    rw [List.append_nil, ← hl, List.take_length]
  have hw := hv
  unfold Ir.Types.ok Ir.Types.depth Ir.Types.has at hw
  have key : (∃ a k, v = .fat a k ∧ (∃ m u, (T.key t = .ref m u ∨ T.key t = .ptr m u) ∧ T.wide u = true)) ∨
      ∃ a k, v = .code a k ∧ ∃ ps r ns, T.key t = .fn ps r ns := by
    unfold shape at hs
    cases hk : T.key t with
    | ref m u =>
      rw [hk] at hs hw
      dsimp only at hs
      split at hs
      · rename_i hu
        cases v <;> first | (cases hw; done) | skip
        · simp [hu] at hw
        · exact .inl ⟨_, _, rfl, m, u, .inl rfl, hu⟩
      · cases hs
    | ptr m u =>
      rw [hk] at hs hw
      dsimp only at hs
      split at hs
      · rename_i hu
        cases v <;> first | (cases hw; done) | skip
        · simp [hu] at hw
        · exact .inl ⟨_, _, rfl, m, u, .inr rfl, hu⟩
      · cases hs
    | fn ps r ns =>
      rw [hk] at hw
      cases v <;> first | (cases hw; done) | skip
      exact .inr ⟨_, _, rfl, ps, r, ns, rfl⟩
    | int _ _ => rw [hk] at hs; dsimp only at hs; split at hs <;> cases hs
    | float w => rw [hk] at hs; cases w <;> cases hs
    | bool => rw [hk] at hs; cases hs
    | char => rw [hk] at hs; cases hs
    | str => rw [hk] at hs; dsimp only at hs; split at hs <;> cases hs
    | slice _ _ => rw [hk] at hs; dsimp only at hs; split at hs <;> cases hs
    | array _ _ => rw [hk] at hs; dsimp only at hs; split at hs <;> cases hs
    | tuple _ => rw [hk] at hs; dsimp only at hs; split at hs <;> cases hs
    | adt _ _ => rw [hk] at hs; dsimp only at hs; split at hs <;> cases hs
    | vec _ _ => rw [hk] at hs; dsimp only at hs; split at hs <;> cases hs
    | mask _ _ => rw [hk] at hs; dsimp only at hs; split at hs <;> cases hs
  rcases key with ⟨a, k, rfl, m, u, h1, h2⟩ | ⟨a, k, rfl, ps, r, ns, h1⟩
  · refine ⟨a, k, ?_, fun g => ⟨hv, by rw [hs]; exact .inl ⟨a, k, rfl, rfl⟩⟩⟩
    unfold Ir.Types.store Ir.Types.depth Ir.Types.encode
    rcases h1 with h1 | h1 <;>
      · rw [h1, hz]
        dsimp only
        rw [ite_eq_left h2]
        exact hfit _ _
  · refine ⟨a, k, ?_, fun g => ⟨hv, by rw [hs]; exact .inr ⟨a, k, rfl, rfl⟩⟩⟩
    unfold Ir.Types.store Ir.Types.depth Ir.Types.encode
    rw [h1, hz]
    exact hfit _ _

theorem Boxed.pair {T : Types} {g : Wasm.Memory} {t : Ty} {v : Val} {x : BitVec 64} (h : Boxed T g t v x) (hs : shape T t = .pair)
    (hz : (T.lay t).size = 16) (hx : x.toNat + 16 ≤ g.size) (hg : g.size ≤ 2 ^ 32) :
    ∃ p q : BitVec 64, g.load x.toNat 8 = some p.toNat ∧ g.load (x.toNat + 8) 8 = some q.toNat ∧ Rep T g t v [.i64 p, .i64 q] := by
  obtain ⟨p, q, h1, h2⟩ := pair_cells hs hz h.1
  have h3 := h.2
  rw [h1] at h3
  have hp : p.toNat % 256 ^ 8 = p.toNat := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le p.isLt (by decide))
  have hq : q.toNat % 256 ^ 8 = q.toNat := Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le q.isLt (by decide))
  have k1 := load_image (off := 0) (n := 8) (z := p.toNat) h3 (fun j b hj => by
    rw [Nat.zero_add, List.getElem?_map, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1, hj]; rfl) (by omega) hg
  have k2 := load_image (off := 8) (n := 8) (z := q.toNat) h3 (fun j b hj => by
    rw [List.getElem?_map, List.getElem?_append_right (by rw [held_len]; omega), held_len, Nat.add_sub_cancel_left, hj]; rfl) (by omega) hg
  rw [hp] at k1
  rw [hq] at k2
  exact ⟨p, q, k1, k2, h2 g⟩

end WasmLeaf

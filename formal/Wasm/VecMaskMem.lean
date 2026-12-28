import Wasm.VecScatter

set_option autoImplicit false

namespace Ir

def writes (w : Nat) (ad : Nat → Option Word) (v : Nat → List UInt8) (m : Mem) : Nat → Mem
  | 0 => m
  | k + 1 => match ad k with
    | some a => (writes w ad v m k).write a (fit w (cells (v k)))
    | none => writes w ad v m k

theorem storeLanes_append (w : Nat) (ys : List (Option Word × List UInt8)) : ∀ (xs : List (Option Word × List UInt8)) (m : Mem),
    storeLanes m w (xs ++ ys) = match storeLanes m w xs with | .ok m1 => storeLanes m1 w ys | .error e => .error e
  | [], m => rfl
  | (none, bs) :: xs, m => by rw [List.cons_append, storeLanes, storeLanes]; exact storeLanes_append w ys xs m
  | (some a, bs) :: xs, m => by
    rw [List.cons_append, storeLanes, storeLanes]
    cases m.reach a w true with
    | some e => rfl
    | none => exact storeLanes_append w ys xs _

theorem storeLanes_writes (w : Nat) (ad : Nat → Option Word) (v : Nat → List UInt8) (m : Mem) : ∀ (n : Nat) (m' : Mem),
    storeLanes m w ((List.range n).map fun k => (ad k, v k)) = .ok m' → m' = writes w ad v m n
  | 0, m', h => by cases h; rfl
  | n + 1, m', h => by
    rw [List.range_succ, List.map_append, storeLanes_append] at h
    cases hx : storeLanes m w ((List.range n).map fun k => (ad k, v k)) with
    | error e => rw [hx] at h; cases h
    | ok m1 =>
      rw [hx] at h
      have := storeLanes_writes w ad v m n m1 hx
      subst this
      rw [writes]
      change storeLanes (writes w ad v m n) w [(ad n, v n)] = .ok m' at h
      cases ha : ad n with
      | none => rw [ha, storeLanes] at h; cases h; rfl
      | some a =>
        rw [ha, storeLanes] at h
        cases hr : (writes w ad v m n).reach a w true with
        | some e => rw [hr] at h; cases h
        | none => rw [hr] at h; cases h; rfl

theorem tests_store {T : Types} {m : Mem} {fill : Raw} {o : VecMem} (ho : o = .storeMasked ∨ o = .scatter) {ty : Option Ty} {tys : List (Option Ty)} {a len : Word} {as : List Val}
    {n w : Nat} (hl : T.lanes ((tys.getD 2 none).getD 0) = ⟨n, w⟩) {r : Option Val} {m' : Mem} (h : vecMem T m fill o ty tys (.fat a len :: as) = .val r m') :
    r = none ∧ (∀ k i, k < n → pickRow T o tys (.fat a len :: as) k = some i → i < len.toNat) ∧
      m' = writes w (fun k => (pickRow T o tys (.fat a len :: as) k).map fun i => offset a i w) (fun k => ((as.getD 1 (.int 0)).lane w k)) m n := by
  have hlo : o.loads = false := by rcases ho with rfl | rfl <;> rfl
  have hte : o.tests = true := by rcases ho with rfl | rfl <;> rfl
  have hp := plan_tests (T := T) (o := o) hte (ty := ty) (tys := tys) (a := a) (len := len) (as := as) (n := n) (w := w) (by rw [hlo]; exact hl)
  unfold vecMem at h
  rcases hp with ⟨_, e⟩ | ⟨hall, e⟩
  · rw [e] at h; cases h
  · rw [e] at h
    dsimp only at h
    rw [hlo, ite_eq_right Bool.false_ne_true] at h
    unfold runStore at h
    dsimp only at h
    rw [List.zipIdx_map, Wasm.VecIr.zipIdx_range, List.map_map, List.map_map] at h
    split at h
    · rename_i m1 hm
      cases h
      refine ⟨rfl, hall, ?_⟩
      refine storeLanes_writes w _ _ m n _ (Eq.trans ?_ hm)
      congr 1
    · cases h

end Ir

namespace Wasm.VecIr

open Ir (TrapKind)

section

variable {most n : Nat} {ls st : List Value} {m : Memory} {long : Bool} {p : Nat → Bool}

def addrTree (base idx b out : Nat) : Tree := .flat_ [.do_ (addrCode [.localGet base, .cvt .wrap] [.localGet idx, .cvt .wrap] b out)]

theorem addr_walk {base idx b out : Nat} {ptr i : BitVec 64} (hs : out < ls.length) (hb : ls[base]? = some (.i64 ptr)) (hi : ls[idx]? = some (.i64 i)) (ts : List Tree) :
    goTrees most (addrTree base idx b out :: ts) ⟨ls, st, m⟩ = goTrees most ts ⟨ls.set out (.i32 (BitVec.ofNat 32 (ptr.toNat + i.toNat * b))), st, m⟩ :=
  walk_flat (by rw [run_one]; exact addr_line hs (fun _ _ => wrapped hb) (fun _ _ => wrapped hi)) ts

theorem slot {ptr b i l k size : Nat} (hs : size < 2 ^ 32) (ht : ptr + l * b ≤ size) (h : i + k < l) :
    (BitVec.ofNat 32 (ptr + i * b)).toNat + k * b = ptr + (i + k) * b ∧ ptr + (i + k) * b + b ≤ ptr + l * b := by
  have h1 : (i + k + 1) * b ≤ l * b := Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at h1
  have h2 : (i + k) * b = i * b + k * b := Nat.add_mul _ _ _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

def storeMaskedCode (bits idx len base fp off a out : Nat) (long : Bool) (t : Nat → Nat) (lo : LoadOp) (so : StoreOp) (al ar b n : Nat) (trap : List Instr) : List Tree :=
  reachTree bits idx len long trap ++ addrTree base idx b out :: .flat_ [.do_ (frameCode fp off a)] :: someTree bits long a out t lo so al ar b n

theorem storeMasked_plain {lo : LoadOp} {so : StoreOp} {b : Nat} (hc : Copies lo so b) {T : Nat → Prop} {bits idx len base fp off a out : Nat} {t : Nat → Nat} {al ar : Nat}
    {F pa : BitVec 32} {ptr i l : BitVec 64} {trap : List Instr} (ht : trap.all Instr.open_ = true) (hT : ∀ j, j < n → T (t j) ∧ t j ≠ out ∧ t j ≠ a ∧ t j < ls.length) (ho : T out) (hol : out < ls.length)
    (h1 : ¬ T bits) (h2 : ¬ T fp) (hTa : T a) (hal : a < ls.length) (hoa : out ≠ a) (hn : n ≤ if long then 64 else 32) (hb : ls[bits]? = some (packed long p n)) (hf : ls[fp]? = some (.i32 F)) (hpa : pa = F + BitVec.ofNat 32 off)
    (hi : ls[idx]? = some (.i64 i)) (hl : ls[len]? = some (.i64 l)) (hp : ls[base]? = some (.i64 ptr)) (hms : m.size < 2 ^ 32)
    (hta : ptr.toNat + l.toNat * b ≤ m.size) (hv : pa.toNat + n * b ≤ m.size) (hap : Apart pa.toNat (n * b) ptr.toNat (l.toNat * b)) :
    ((∀ k, k < n → p k = true → i.toNat + k < l.toNat) ∧ ∃ ls', Keeps T ls ls' ∧ goTrees most (storeMaskedCode bits idx len base fp off a out long t lo so al ar b n trap) ⟨ls, st, m⟩ =
      some ⟨ls', st, scattered b (fun k => if p k then some (ptr.toNat + (i.toNat + k) * b) else none) (cell b (m.slice pa.toNat (n * b))) m n⟩) ∨
    ((∃ k, k < n ∧ p k = true ∧ l.toNat ≤ i.toNat + k) ∧ Halts most (storeMaskedCode bits idx len base fp off a out long t lo so al ar b n trap) ⟨ls, st, m⟩ trap) := by
  have ne : ∀ x, ¬ T x → x ≠ out := fun x h e => h (e ▸ ho)
  rcases reach_walk (most := most) (st := st) (m := m) ht hb hn hi hl with ⟨hall, e⟩ | ⟨hbad, e⟩
  · refine .inl ⟨hall, ?_⟩
    let y := BitVec.ofNat 32 (ptr.toNat + i.toNat * b)
    have sl : ∀ k, k < n → p k = true → y.toNat + k * b = ptr.toNat + (i.toNat + k) * b ∧ ptr.toNat + (i.toNat + k) * b + b ≤ ptr.toNat + l.toNat * b :=
      fun k hk hpk => slot hms hta (hall k hk hpk)
    have row_ : ∀ j, j < n → j * b + b ≤ n * b := fun j hj => by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    have kept : Keeps T ls ((ls.set out (.i32 y)).set a (.i32 pa)) := ((Keeps.refl T ls).set ho _).set hTa _
    have placed : ∀ m, line most (frameCode fp off a) ⟨ls.set out (.i32 y), st, m⟩ = some ⟨(ls.set out (.i32 y)).set a (.i32 pa), st, m⟩ := fun m => by
      rw [hpa]; exact frame_line (((Keeps.refl T ls).set ho _).get h2 hf) (by rw [List.length_set]; exact hal)
    have atA : ((ls.set out (.i32 y)).set a (.i32 pa))[a]? = some (.i32 pa) := List.getElem?_set_self (by rw [List.length_set]; exact hal)
    have atO : ((ls.set out (.i32 y)).set a (.i32 pa))[out]? = some (.i32 y) := by rw [List.getElem?_set_ne hoa.symm]; exact List.getElem?_set_self hol
    have g0 : ∀ x, ¬ T x → ∀ {v}, ls[x]? = some v → ((ls.set out (.i32 y)).set a (.i32 pa))[x]? = some v := fun x hx _ h => kept.get hx h
    obtain ⟨ls', k1, k2⟩ := some_walk (most := most) (st := st) (m := m) (ls := (ls.set out (.i32 y)).set a (.i32 pa)) (long := long) (p := p) (n := n) hc (T := fun x => T x ∧ x ≠ out ∧ x ≠ a) (bits := bits) (r := a) (d := out) (t := t)
      (al := al) (ar := ar) (x := pa) (y := y) (fun j hj => ⟨⟨(hT j hj).1, (hT j hj).2.1, (hT j hj).2.2.1⟩, by rw [List.length_set, List.length_set]; exact (hT j hj).2.2.2⟩) (fun h => h1 h.1) (fun h => h.2.2 rfl) (fun h => h.2.1 rfl) hn (g0 _ h1 hb) atA
      atO (fun j hj _ => by have := row_ j hj; omega) (fun j hj hpj => by have := sl j hj hpj; omega)
      (fun j k hj hk _ hpk => by
        have r1 := row_ j hj
        have r2 := sl k hk hpk
        have r3 : ptr.toNat ≤ ptr.toNat + (i.toNat + k) * b := Nat.le_add_right _ _
        rcases hap with q | q
        · left; omega
        · right; omega)
    refine ⟨ls', kept.trans ⟨k1.size, fun x hx => k1.same x fun h => hx h.1⟩, ?_⟩
    unfold storeMaskedCode
    rw [walk_append, e, Option.bind_some, addr_walk hol hp hi, walk_flat (by rw [run_one]; exact placed m), k2]
    congr 2
    refine scattered_congr n fun k hk => ?_
    cases hpk : p k with
    | false => exact ⟨rfl, fun h => by cases h⟩
    | true => exact ⟨congrArg some (sl k hk hpk).1, fun _ => number_cell m pa.toNat hk⟩
  · exact .inr ⟨hbad, e.more _⟩

def loadMaskedCode (bits idx len base fp off d out : Nat) (long : Bool) (t : Nat → Nat) (lo : LoadOp) (so : StoreOp) (al ar b n : Nat) (trap : List Instr) : List Tree :=
  reachTree bits idx len long trap ++ addrTree base idx b out :: .flat_ [.do_ (frameCode fp off d ++ fillCode d 0 (n * b))] :: someTree bits long out d t lo so al ar b n

theorem zero_cells (b n : Nat) : List.replicate (n * b) (UInt8.ofNat 0) = row n b fun _ => 0 := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    have h : Ir.bytes b 0 = List.replicate b 0 := by
      clear ih
      induction b with
      | zero => rfl
      | succ b ih => rw [Ir.bytes, List.replicate_succ, Nat.zero_div, ih]; rfl
    unfold row at ih ⊢
    rw [List.range_succ, List.flatMap_append, ← ih, Nat.succ_mul, ← List.replicate_append_replicate]
    simp [h]

theorem loadMasked_plain {lo : LoadOp} {so : StoreOp} {b : Nat} (hc : Copies lo so b) (hb0 : 0 < b) {T : Nat → Prop} {bits idx len base fp off d out : Nat} {t : Nat → Nat} {al ar : Nat}
    {F pd : BitVec 32} {ptr i l : BitVec 64} {trap : List Instr} (ht : trap.all Instr.open_ = true) (hT : ∀ j, j < n → T (t j) ∧ t j ≠ out ∧ t j ≠ d ∧ t j < ls.length) (ho : T out) (hol : out < ls.length)
    (h1 : ¬ T bits) (h2 : ¬ T fp) (hTa : T d) (hal : d < ls.length) (hoa : out ≠ d) (hn : n ≤ if long then 64 else 32) (hb : ls[bits]? = some (packed long p n)) (hf : ls[fp]? = some (.i32 F)) (hpa : pd = F + BitVec.ofNat 32 off)
    (hi : ls[idx]? = some (.i64 i)) (hl : ls[len]? = some (.i64 l)) (hp : ls[base]? = some (.i64 ptr)) (hms : m.size < 2 ^ 32)
    (hta : ptr.toNat + l.toNat * b ≤ m.size) (hv : pd.toNat + n * b ≤ m.size) (hap : Apart ptr.toNat (l.toNat * b) pd.toNat (n * b)) :
    ((∀ k, k < n → p k = true → i.toNat + k < l.toNat) ∧ ∃ ls' m', Keeps T ls ls' ∧ goTrees most (loadMaskedCode bits idx len base fp off d out long t lo so al ar b n trap) ⟨ls, st, m⟩ = some ⟨ls', st, m'⟩ ∧
      m.Wrote m' pd.toNat (row n b fun k => if p k then cell b (m.slice ptr.toNat (l.toNat * b)) (i.toNat + k) else 0)) ∨
    ((∃ k, k < n ∧ p k = true ∧ l.toNat ≤ i.toNat + k) ∧ Halts most (loadMaskedCode bits idx len base fp off d out long t lo so al ar b n trap) ⟨ls, st, m⟩ trap) := by
  rcases reach_walk (most := most) (st := st) (m := m) ht hb hn hi hl with ⟨hall, e⟩ | ⟨hbad, e⟩
  · refine .inl ⟨hall, ?_⟩
    let y := BitVec.ofNat 32 (ptr.toNat + i.toNat * b)
    let m1 := m.put pd.toNat (row n b fun _ => 0)
    have hw : m.Wrote m1 pd.toNat (row n b fun _ => 0) := m.put_wrote _ _
    have hsz : m1.size = m.size := hw.2.1
    have sl : ∀ k, k < n → p k = true → y.toNat + k * b = ptr.toNat + (i.toNat + k) * b ∧ ptr.toNat + (i.toNat + k) * b + b ≤ ptr.toNat + l.toNat * b :=
      fun k hk hpk => slot hms hta (hall k hk hpk)
    have row_ : ∀ j, j < n → j * b + b ≤ n * b := fun j hj => by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
    have kept : Keeps T ls ((ls.set out (.i32 y)).set d (.i32 pd)) := ((Keeps.refl T ls).set ho _).set hTa _
    have placed : ∀ m, line most (frameCode fp off d) ⟨ls.set out (.i32 y), st, m⟩ = some ⟨(ls.set out (.i32 y)).set d (.i32 pd), st, m⟩ := fun m => by
      rw [hpa]; exact frame_line (((Keeps.refl T ls).set ho _).get h2 hf) (by rw [List.length_set]; exact hal)
    have atA : ((ls.set out (.i32 y)).set d (.i32 pd))[d]? = some (.i32 pd) := List.getElem?_set_self (by rw [List.length_set]; exact hal)
    have atO : ((ls.set out (.i32 y)).set d (.i32 pd))[out]? = some (.i32 y) := by rw [List.getElem?_set_ne hoa.symm]; exact List.getElem?_set_self hol
    have g0 : ∀ x, ¬ T x → ∀ {v}, ls[x]? = some v → ((ls.set out (.i32 y)).set d (.i32 pd))[x]? = some v := fun x hx _ h => kept.get hx h
    obtain ⟨ls', k1, k2⟩ := some_walk (most := most) (st := st) (m := m1) (ls := (ls.set out (.i32 y)).set d (.i32 pd)) (long := long) (p := p) (n := n) hc (T := fun x => T x ∧ x ≠ out ∧ x ≠ d) (bits := bits) (r := out) (d := d) (t := t)
      (al := al) (ar := ar) (x := y) (y := pd) (fun j hj => ⟨⟨(hT j hj).1, (hT j hj).2.1, (hT j hj).2.2.1⟩, by rw [List.length_set, List.length_set]; exact (hT j hj).2.2.2⟩) (fun h => h1 h.1) (fun h => h.2.1 rfl) (fun h => h.2.2 rfl) hn (g0 _ h1 hb)
      atO atA (fun j hj hpj => by have := sl j hj hpj; omega) (fun j hj _ => by have := row_ j hj; omega)
      (fun j k hj hk hpj _ => by
        have r1 := row_ k hk
        have r2 := sl j hj hpj
        have r3 : ptr.toNat ≤ ptr.toNat + (i.toNat + j) * b := Nat.le_add_right _ _
        rcases hap with q | q
        · left; omega
        · right; omega)
    have w2 := scattered_row (p := p) (f := fun j => number m1 (y.toNat + j * b) b) hb0 hw n (Nat.le_refl n)
    refine ⟨ls', scattered b (fun j => if p j then some (pd.toNat + j * b) else none) (fun j => number m1 (y.toNat + j * b) b) m1 n,
      kept.trans ⟨k1.size, fun x hx => k1.same x fun h => hx h.1⟩, ?_, ?_⟩
    · unfold loadMaskedCode
      rw [walk_append, e, Option.bind_some, addr_walk hol hp hi,
        walk_flat (by rw [run_one]; rw [line_append, placed m, Option.bind_some]; exact fill_line (most := most) (st := st) (m := m) (v := 0) atA (by omega) (by decide) hv), zero_cells]
      exact k2
    · have : (row n b fun k => if p k then cell b (m.slice ptr.toNat (l.toNat * b)) (i.toNat + k) else 0) =
          row n b fun k => if k < n ∧ p k = true then number m1 (y.toNat + k * b) b else 0 := by
        refine row_congr fun k hk => ?_
        cases hpk : p k with
        | false => rw [ite_eq_right Bool.false_ne_true, ite_eq_right (fun h => by cases h.2)]
        | true =>
          rw [ite_eq_left rfl, ite_eq_left ⟨hk, rfl⟩]
          obtain ⟨q1, q2⟩ := sl k hk hpk
          have r3 : ptr.toNat ≤ ptr.toNat + (i.toNat + k) * b := Nat.le_add_right _ _
          rw [← number_cell m ptr.toNat (hall k hk hpk), q1]
          show Ir.nat _ = Ir.nat _
          rw [hw.apart]
          rw [row_len]
          rcases hap with q | q
          · left; omega
          · right; omega
      rw [this]; exact w2
  · exact .inr ⟨hbad, e.more _⟩

end

end Wasm.VecIr

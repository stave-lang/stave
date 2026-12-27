import A64Leaf.SymIrSound

set_option autoImplicit false

namespace A64Leaf

mutual
def exprLoadsLe (bound : Nat) : SymExpr → Prop
  | .const _ => True
  | .var _ => True
  | .un _ _ a => exprLoadsLe bound a
  | .bin _ _ a b => exprLoadsLe bound a ∧ exprLoadsLe bound b
  | .extr _ a b _ => exprLoadsLe bound a ∧ exprLoadsLe bound b
  | .ite c t f => condLoadsLe bound c ∧ exprLoadsLe bound t ∧ exprLoadsLe bound f
  | .load mid _ _ _ addr => mid ≤ bound ∧ exprLoadsLe bound addr

def condLoadsLe (bound : Nat) : SymCond → Prop
  | .tt => True
  | .ff => True
  | .not c => condLoadsLe bound c
  | .and a b => condLoadsLe bound a ∧ condLoadsLe bound b
  | .or a b => condLoadsLe bound a ∧ condLoadsLe bound b
  | .cmp _ _ a b => exprLoadsLe bound a ∧ exprLoadsLe bound b
  | .addOv _ a b => exprLoadsLe bound a ∧ exprLoadsLe bound b
  | .subOv _ a b => exprLoadsLe bound a ∧ exprLoadsLe bound b
  | .addCarry _ a b => exprLoadsLe bound a ∧ exprLoadsLe bound b
  | .subNoBorrow _ a b => exprLoadsLe bound a ∧ exprLoadsLe bound b
  | .mulOv _ _ a b => exprLoadsLe bound a ∧ exprLoadsLe bound b
  | .bit _ e _ => exprLoadsLe bound e
end

mutual
theorem exprLoadsLe_mono {b1 b2 : Nat} (hle : b1 ≤ b2) :
    ∀ e, exprLoadsLe b1 e → exprLoadsLe b2 e
  | .const _, _ => trivial
  | .var _, _ => trivial
  | .un _ _ a, h => exprLoadsLe_mono hle a h
  | .bin _ _ a b, h => ⟨exprLoadsLe_mono hle a h.1, exprLoadsLe_mono hle b h.2⟩
  | .extr _ a b _, h => ⟨exprLoadsLe_mono hle a h.1, exprLoadsLe_mono hle b h.2⟩
  | .ite c t f, h => ⟨condLoadsLe_mono hle c h.1, exprLoadsLe_mono hle t h.2.1, exprLoadsLe_mono hle f h.2.2⟩
  | .load _ _ _ _ a, h => ⟨Nat.le_trans h.1 hle, exprLoadsLe_mono hle a h.2⟩

theorem condLoadsLe_mono {b1 b2 : Nat} (hle : b1 ≤ b2) :
    ∀ c, condLoadsLe b1 c → condLoadsLe b2 c
  | .tt, _ => trivial
  | .ff, _ => trivial
  | .not c, h => condLoadsLe_mono hle c h
  | .and a b, h => ⟨condLoadsLe_mono hle a h.1, condLoadsLe_mono hle b h.2⟩
  | .or a b, h => ⟨condLoadsLe_mono hle a h.1, condLoadsLe_mono hle b h.2⟩
  | .cmp _ _ a b, h => ⟨exprLoadsLe_mono hle a h.1, exprLoadsLe_mono hle b h.2⟩
  | .addOv _ a b, h => ⟨exprLoadsLe_mono hle a h.1, exprLoadsLe_mono hle b h.2⟩
  | .subOv _ a b, h => ⟨exprLoadsLe_mono hle a h.1, exprLoadsLe_mono hle b h.2⟩
  | .addCarry _ a b, h => ⟨exprLoadsLe_mono hle a h.1, exprLoadsLe_mono hle b h.2⟩
  | .subNoBorrow _ a b, h => ⟨exprLoadsLe_mono hle a h.1, exprLoadsLe_mono hle b h.2⟩
  | .mulOv _ _ a b, h => ⟨exprLoadsLe_mono hle a h.1, exprLoadsLe_mono hle b h.2⟩
  | .bit _ e _, h => exprLoadsLe_mono hle e h
end

mutual
theorem evalSymExpr_congr_mem {bound : Nat} {ρ1 ρ2 : SymEnv}
    (hv : ρ1.vars = ρ2.vars)
    (hm : ∀ k, k ≤ bound → ρ1.memAt k = ρ2.memAt k) :
    ∀ e, exprLoadsLe bound e → evalSymExpr ρ1 e = evalSymExpr ρ2 e
  | .const _, _ => rfl
  | .var id, _ => by simp only [evalSymExpr, hv]
  | .un op wd a, h => by simp only [evalSymExpr, evalSymExpr_congr_mem hv hm a h]
  | .bin op wd a b, h => by
    simp only [evalSymExpr, evalSymExpr_congr_mem hv hm a h.1, evalSymExpr_congr_mem hv hm b h.2]
  | .extr wd a b lsb, h => by
    simp only [evalSymExpr, evalSymExpr_congr_mem hv hm a h.1, evalSymExpr_congr_mem hv hm b h.2]
  | .ite c t f, h => by
    simp only [evalSymExpr, evalSymCond_congr_mem hv hm c h.1,
      evalSymExpr_congr_mem hv hm t h.2.1, evalSymExpr_congr_mem hv hm f h.2.2]
  | .load mid mw s lwd a, h => by
    simp only [evalSymExpr, hm mid h.1, evalSymExpr_congr_mem hv hm a h.2]

theorem evalSymCond_congr_mem {bound : Nat} {ρ1 ρ2 : SymEnv}
    (hv : ρ1.vars = ρ2.vars)
    (hm : ∀ k, k ≤ bound → ρ1.memAt k = ρ2.memAt k) :
    ∀ c, condLoadsLe bound c → evalSymCond ρ1 c = evalSymCond ρ2 c
  | .tt, _ => rfl
  | .ff, _ => rfl
  | .not c, h => by simp only [evalSymCond, evalSymCond_congr_mem hv hm c h]
  | .and a b, h => by
    simp only [evalSymCond, evalSymCond_congr_mem hv hm a h.1, evalSymCond_congr_mem hv hm b h.2]
  | .or a b, h => by
    simp only [evalSymCond, evalSymCond_congr_mem hv hm a h.1, evalSymCond_congr_mem hv hm b h.2]
  | .cmp op wd a b, h => by
    simp only [evalSymCond, evalSymExpr_congr_mem hv hm a h.1, evalSymExpr_congr_mem hv hm b h.2]
  | .addOv wd a b, h => by
    simp only [evalSymCond, evalSymExpr_congr_mem hv hm a h.1, evalSymExpr_congr_mem hv hm b h.2]
  | .subOv wd a b, h => by
    simp only [evalSymCond, evalSymExpr_congr_mem hv hm a h.1, evalSymExpr_congr_mem hv hm b h.2]
  | .addCarry wd a b, h => by
    simp only [evalSymCond, evalSymExpr_congr_mem hv hm a h.1, evalSymExpr_congr_mem hv hm b h.2]
  | .subNoBorrow wd a b, h => by
    simp only [evalSymCond, evalSymExpr_congr_mem hv hm a h.1, evalSymExpr_congr_mem hv hm b h.2]
  | .mulOv s bits a b, h => by
    simp only [evalSymCond, evalSymExpr_congr_mem hv hm a h.1, evalSymExpr_congr_mem hv hm b h.2]
  | .bit wd e idx, h => by
    simp only [evalSymCond, evalSymExpr_congr_mem hv hm e h]
end

theorem simpNot_memLe {bound : Nat} {c : SymCond}
    (h : ∃ c0, condLoadsLe bound c0 ∧ ∀ ρ, evalSymCond ρ c = evalSymCond ρ c0) :
    ∃ c0, condLoadsLe bound c0 ∧ ∀ ρ, evalSymCond ρ (simpNot c) = evalSymCond ρ c0 := by
  obtain ⟨c0, h0, he⟩ := h
  exact ⟨.not c0, h0, fun ρ => by rw [eval_simpNot]; simp [evalSymCond, he ρ]⟩

theorem simpAnd_memLe {bound : Nat} {a b : SymCond}
    (ha : ∃ a0, condLoadsLe bound a0 ∧ ∀ ρ, evalSymCond ρ a = evalSymCond ρ a0)
    (hb : ∃ b0, condLoadsLe bound b0 ∧ ∀ ρ, evalSymCond ρ b = evalSymCond ρ b0) :
    ∃ c0, condLoadsLe bound c0 ∧ ∀ ρ, evalSymCond ρ (simpAnd a b) = evalSymCond ρ c0 := by
  obtain ⟨a0, ha0, hea⟩ := ha
  obtain ⟨b0, hb0, heb⟩ := hb
  exact ⟨.and a0 b0, ⟨ha0, hb0⟩, fun ρ => by rw [eval_simpAnd]; simp [evalSymCond, hea ρ, heb ρ]⟩

theorem normCond_memLe {bound : Nat} {c : SymCond}
    (h : ∃ c0, condLoadsLe bound c0 ∧ ∀ ρ, evalSymCond ρ c = evalSymCond ρ c0) :
    ∃ c0, condLoadsLe bound c0 ∧ ∀ ρ, evalSymCond ρ (normCond c) = evalSymCond ρ c0 := by
  obtain ⟨c0, h0, he⟩ := h
  exact ⟨c0, h0, fun ρ => (eval_normCond ρ c).trans (he ρ)⟩

def exprMemLe (bound : Nat) (e : SymExpr) : Prop :=
  ∃ e0 : SymExpr, exprLoadsLe bound e0 ∧ ∀ ρ, evalSymExpr ρ e = evalSymExpr ρ e0

def condMemLe (bound : Nat) (c : SymCond) : Prop :=
  ∃ c0 : SymCond, condLoadsLe bound c0 ∧ ∀ ρ, evalSymCond ρ c = evalSymCond ρ c0

theorem exprMemLe_of_loadsLe {bound : Nat} {e : SymExpr} (h : exprLoadsLe bound e) : exprMemLe bound e :=
  ⟨e, h, fun _ => rfl⟩

theorem exprMemLe_mono {b1 b2 : Nat} (hle : b1 ≤ b2) {e : SymExpr} (h : exprMemLe b1 e) : exprMemLe b2 e := by
  obtain ⟨e0, h0, he⟩ := h
  exact ⟨e0, exprLoadsLe_mono hle e0 h0, he⟩

theorem condMemLe_mono {b1 b2 : Nat} (hle : b1 ≤ b2) {c : SymCond} (h : condMemLe b1 c) : condMemLe b2 c := by
  obtain ⟨c0, h0, he⟩ := h
  exact ⟨c0, condLoadsLe_mono hle c0 h0, he⟩

theorem exprMemLe_simpConst {bound : Nat} {e : SymExpr} (h : exprMemLe bound e) : exprMemLe bound (simpConst e) := by
  obtain ⟨e0, h0, he⟩ := h
  exact ⟨e0, h0, fun ρ => (eval_simpConst ρ e).trans (he ρ)⟩

theorem evalSymExpr_congr_memLe {bound : Nat} {ρ1 ρ2 : SymEnv}
    (hv : ρ1.vars = ρ2.vars)
    (hm : ∀ k, k ≤ bound → ρ1.memAt k = ρ2.memAt k)
    {e : SymExpr} (h : exprMemLe bound e) :
    evalSymExpr ρ1 e = evalSymExpr ρ2 e := by
  obtain ⟨e0, h0, he⟩ := h
  rw [he ρ1, he ρ2, evalSymExpr_congr_mem hv hm e0 h0]

theorem evalSymCond_congr_memLe {bound : Nat} {ρ1 ρ2 : SymEnv}
    (hv : ρ1.vars = ρ2.vars)
    (hm : ∀ k, k ≤ bound → ρ1.memAt k = ρ2.memAt k)
    {c : SymCond} (h : condMemLe bound c) :
    evalSymCond ρ1 c = evalSymCond ρ2 c := by
  obtain ⟨c0, h0, he⟩ := h
  rw [he ρ1, he ρ2, evalSymCond_congr_mem hv hm c0 h0]

theorem exprMemLe_const {bound : Nat} (v : BitVec 64) : exprMemLe bound (.const v) :=
  ⟨.const v, trivial, fun _ => rfl⟩

theorem exprMemLe_var {bound : Nat} (id : Nat) : exprMemLe bound (.var id) :=
  ⟨.var id, trivial, fun _ => rfl⟩

theorem exprMemLe_un {bound : Nat} (op : SymUn) (wd : A64.Width) {a : SymExpr}
    (ha : exprMemLe bound a) : exprMemLe bound (.un op wd a) := by
  obtain ⟨a0, h0, he⟩ := ha
  exact ⟨.un op wd a0, h0, fun ρ => by simp only [evalSymExpr, he ρ]⟩

theorem exprMemLe_bin {bound : Nat} (op : SymBin) (wd : A64.Width) {a b : SymExpr}
    (ha : exprMemLe bound a) (hb : exprMemLe bound b) : exprMemLe bound (.bin op wd a b) := by
  obtain ⟨a0, ha0, hea⟩ := ha; obtain ⟨b0, hb0, heb⟩ := hb
  exact ⟨.bin op wd a0 b0, ⟨ha0, hb0⟩, fun ρ => by simp only [evalSymExpr, hea ρ, heb ρ]⟩

theorem exprMemLe_ite {bound : Nat} {c : SymCond} {t f : SymExpr}
    (hc : condMemLe bound c) (ht : exprMemLe bound t) (hf : exprMemLe bound f) :
    exprMemLe bound (.ite c t f) := by
  obtain ⟨c0, hc0, hec⟩ := hc; obtain ⟨t0, ht0, het⟩ := ht; obtain ⟨f0, hf0, hef⟩ := hf
  exact ⟨.ite c0 t0 f0, ⟨hc0, ht0, hf0⟩, fun ρ => by simp only [evalSymExpr, hec ρ, het ρ, hef ρ]⟩

theorem exprMemLe_load {bound mid : Nat} (hmid : mid ≤ bound) (mw : A64.MemWidth)
    (s : Bool) (lwd : A64.Width) {a : SymExpr} (ha : exprMemLe bound a) :
    exprMemLe bound (.load mid mw s lwd a) := by
  obtain ⟨a0, ha0, hea⟩ := ha
  exact ⟨.load mid mw s lwd a0, ⟨hmid, ha0⟩, fun ρ => by simp only [evalSymExpr, hea ρ]⟩

theorem condMemLe_cmp {bound : Nat} (op : SymCmp) (wd : A64.Width) {a b : SymExpr}
    (ha : exprMemLe bound a) (hb : exprMemLe bound b) : condMemLe bound (.cmp op wd a b) := by
  obtain ⟨a0, ha0, hea⟩ := ha; obtain ⟨b0, hb0, heb⟩ := hb
  exact ⟨.cmp op wd a0 b0, ⟨ha0, hb0⟩, fun ρ => by simp only [evalSymCond, hea ρ, heb ρ]⟩

theorem condMemLe_addOv {bound : Nat} (wd : A64.Width) {a b : SymExpr}
    (ha : exprMemLe bound a) (hb : exprMemLe bound b) : condMemLe bound (.addOv wd a b) := by
  obtain ⟨a0, ha0, hea⟩ := ha; obtain ⟨b0, hb0, heb⟩ := hb
  exact ⟨.addOv wd a0 b0, ⟨ha0, hb0⟩, fun ρ => by simp only [evalSymCond, hea ρ, heb ρ]⟩

theorem condMemLe_subOv {bound : Nat} (wd : A64.Width) {a b : SymExpr}
    (ha : exprMemLe bound a) (hb : exprMemLe bound b) : condMemLe bound (.subOv wd a b) := by
  obtain ⟨a0, ha0, hea⟩ := ha; obtain ⟨b0, hb0, heb⟩ := hb
  exact ⟨.subOv wd a0 b0, ⟨ha0, hb0⟩, fun ρ => by simp only [evalSymCond, hea ρ, heb ρ]⟩

theorem condMemLe_addCarry {bound : Nat} (wd : A64.Width) {a b : SymExpr}
    (ha : exprMemLe bound a) (hb : exprMemLe bound b) : condMemLe bound (.addCarry wd a b) := by
  obtain ⟨a0, ha0, hea⟩ := ha; obtain ⟨b0, hb0, heb⟩ := hb
  exact ⟨.addCarry wd a0 b0, ⟨ha0, hb0⟩, fun ρ => by simp only [evalSymCond, hea ρ, heb ρ]⟩

theorem condMemLe_subNoBorrow {bound : Nat} (wd : A64.Width) {a b : SymExpr}
    (ha : exprMemLe bound a) (hb : exprMemLe bound b) : condMemLe bound (.subNoBorrow wd a b) := by
  obtain ⟨a0, ha0, hea⟩ := ha; obtain ⟨b0, hb0, heb⟩ := hb
  exact ⟨.subNoBorrow wd a0 b0, ⟨ha0, hb0⟩, fun ρ => by simp only [evalSymCond, hea ρ, heb ρ]⟩

theorem condMemLe_not {bound : Nat} {c : SymCond} (hc : condMemLe bound c) : condMemLe bound (.not c) := by
  obtain ⟨c0, hc0, hec⟩ := hc
  exact ⟨.not c0, hc0, fun ρ => by simp only [evalSymCond, hec ρ]⟩

theorem condMemLe_and {bound : Nat} {a b : SymCond}
    (ha : condMemLe bound a) (hb : condMemLe bound b) : condMemLe bound (.and a b) := by
  obtain ⟨a0, ha0, hea⟩ := ha; obtain ⟨b0, hb0, heb⟩ := hb
  exact ⟨.and a0 b0, ⟨ha0, hb0⟩, fun ρ => by simp only [evalSymCond, hea ρ, heb ρ]⟩

theorem condMemLe_tt {bound : Nat} : condMemLe bound .tt := ⟨.tt, trivial, fun _ => rfl⟩

theorem bytes_length (n x : Nat) : (Ir.bytes n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => simp [Ir.bytes, ih]

theorem mem_live_write (m : Ir.Mem) (a : Ir.Word) (cs : Ir.Cells) :
    (m.write a cs).live = m.live := by
  induction cs generalizing m a with
  | nil => rfl
  | cons c cs ih =>
    rw [Ir.Mem.write, ih]
    cases c <;> rfl

theorem mem_thread_write (m : Ir.Mem) (a : Ir.Word) (cs : Ir.Cells) :
    (m.write a cs).thread = m.thread := by
  induction cs generalizing m a with
  | nil => rfl
  | cons c cs ih =>
    rw [Ir.Mem.write, ih]
    cases c <;> rfl

theorem mem_byte_poke_eq (m : Ir.Mem) (a : Ir.Word) (c : Option UInt8) :
    (m.poke a c).byte a = c := by
  cases c with
  | none =>
    simp only [Ir.Mem.poke, Ir.Mem.byte, Ir.Bytes.getElem?_erase, ite_true]
  | some b =>
    simp only [Ir.Mem.poke, Ir.Mem.byte, Ir.Bytes.getElem?_insert, ite_true]

theorem mem_byte_poke_ne (m : Ir.Mem) (a p : Ir.Word) (c : Option UInt8) (hne : p ≠ a) :
    (m.poke a c).byte p = m.byte p := by
  have hnat : a.toNat ≠ p.toNat := fun h => hne (BitVec.eq_of_toNat_eq h.symm)
  cases c with
  | none =>
    simp only [Ir.Mem.poke, Ir.Mem.byte, Ir.Bytes.getElem?_erase, hnat, ite_false]
  | some b =>
    simp only [Ir.Mem.poke, Ir.Mem.byte, Ir.Bytes.getElem?_insert, hnat, ite_false]

theorem mem_byte_write_other (m : Ir.Mem) (a : Ir.Word) (cs : Ir.Cells) (p : Ir.Word)
    (hne : ∀ j : Nat, j < cs.length → p ≠ a + BitVec.ofNat 64 j) :
    (m.write a cs).byte p = m.byte p := by
  induction cs generalizing m a with
  | nil => rfl
  | cons c cs ih =>
    rw [Ir.Mem.write, ih]
    · exact mem_byte_poke_ne m a p c (by simpa using hne 0 (by simp))
    · intro j hj
      have h := hne (j + 1) (by simp; omega)
      have heq : a + 1 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (j + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [heq]; exact h

theorem mem_byte_write_at (m : Ir.Mem) (a : Ir.Word) (cs : Ir.Cells) (j : Nat)
    (hj : j < cs.length) (hfit : cs.length < 2 ^ 64) :
    (m.write a cs).byte (a + BitVec.ofNat 64 j) = cs[j] := by
  induction cs generalizing m a j with
  | nil => cases hj
  | cons c cs ih =>
    rw [Ir.Mem.write]
    cases j with
    | zero =>
      simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, List.getElem_cons_zero]
      rw [mem_byte_write_other]
      · exact mem_byte_poke_eq m a c
      · intro k hk heq
        have h1 : (a + 1#64 + BitVec.ofNat 64 k).toNat = (a.toNat + (k + 1)) % 2 ^ 64 := by
          rw [BitVec.add_assoc]; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
        have h2 := congrArg BitVec.toNat heq
        rw [h1] at h2
        simp only [List.length_cons] at hfit hk
        omega
    | succ k =>
      have heq : a + BitVec.ofNat 64 (k + 1) = a + 1 + BitVec.ofNat 64 k := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [heq, List.getElem_cons_succ]
      exact ih (m.poke a c) (a + 1) k (by simpa using hj) (by simp at hfit; omega)

theorem mem_reach_write_some {m : Ir.Mem} {a : Ir.Word} {n : Nat}
    (hpos : 0 < n) (hr : m.reach a n true = none) :
    ∃ r ∈ m.live, r.has a n = true ∧ r.kind ≠ .text := by
  unfold Ir.Mem.reach at hr
  rw [ite_eq_right (by omega)] at hr
  by_cases hany : (m.live.any fun r => r.has a n && (!true || r.kind != .text)) = true
  · rw [List.any_eq_true] at hany
    obtain ⟨r, hrm, hc⟩ := hany
    simp only [Bool.and_eq_true, Bool.not_true, Bool.false_or, bne_iff_ne] at hc
    exact ⟨r, hrm, hc.1, hc.2⟩
  · rw [ite_eq_right hany] at hr
    split at hr <;> cases hr

theorem mem_ok_write {m : Ir.Mem} {a : Ir.Word} {cs : Ir.Cells}
    (hok : m.Ok) (hr : m.reach a cs.length true = none) :
    (m.write a cs).Ok := by
  refine ⟨by rw [mem_live_write]; exact hok.apart,
          by rw [mem_live_write]; exact hok.fits, ?_⟩
  intro p b hb
  by_cases hlen : cs.length = 0
  · cases cs with
    | nil => exact hok.tidy p b hb
    | cons _ _ => simp at hlen
  · obtain ⟨r, hrm, hhas, _⟩ := mem_reach_write_some (Nat.pos_of_ne_zero hlen) hr
    by_cases hhit : ∃ j : Nat, j < cs.length ∧ p = a + BitVec.ofNat 64 j
    · obtain ⟨j, hj, rfl⟩ := hhit
      refine ⟨r, by rw [mem_live_write]; exact hrm, ?_⟩
      unfold Ir.Region.has at hhas ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hhas ⊢
      have hfit := hok.fits r hrm
      have hto : (a + BitVec.ofNat 64 j).toNat = a.toNat + j := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hto]; omega
    · rw [mem_byte_write_other m a cs p (fun j hj he => hhit ⟨j, hj, he⟩)] at hb
      obtain ⟨r', hr', hh'⟩ := hok.tidy p b hb
      exact ⟨r', by rw [mem_live_write]; exact hr', hh'⟩

theorem disjointMem_write {L : Layout} {m : Ir.Mem} {a : Ir.Word} {cs : Ir.Cells}
    (h : DisjointMem L m) : DisjointMem L (m.write a cs) := by
  intro r hr; rw [mem_live_write] at hr; exact h r hr

theorem codeMatchesText_write {c : Code} {m : Ir.Mem} {a : Ir.Word} {cs : Ir.Cells}
    (hok : m.Ok) (hcm : CodeMatchesText c m) (hr : m.reach a cs.length true = none) :
    CodeMatchesText c (m.write a cs) := by
  intro r hrm hkind i hi addr hcb
  rw [mem_live_write] at hrm
  by_cases hlen : cs.length = 0
  · cases cs with
    | nil => exact hcm r hrm hkind i hi hcb
    | cons _ _ => simp at hlen
  · obtain ⟨rw_, hrw, hhas, hne_text⟩ := mem_reach_write_some (Nat.pos_of_ne_zero hlen) hr
    have hapart : r.apart rw_ = true := by
      have hne_r : r ≠ rw_ := fun he => by subst he; exact hne_text hkind
      have hp := List.pairwise_iff_getElem.mp hok.apart
      have ⟨ir, hir, hgetr⟩ := List.getElem_of_mem hrm
      have ⟨iw, hiw, hgetw⟩ := List.getElem_of_mem hrw
      by_cases hlt : ir < iw
      · have h1 := hp ir iw hir hiw hlt; rw [hgetr, hgetw] at h1; exact h1
      · have hgt : iw < ir := by
          by_cases heq : ir = iw
          · subst heq; rw [hgetr] at hgetw; exact absurd hgetw hne_r
          · omega
        have h1 := hp iw ir hiw hir hgt; rw [hgetr, hgetw] at h1
        unfold Ir.Region.apart at h1 ⊢
        simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at h1 ⊢
        exact ⟨Ne.symm h1.1, h1.2.symm⟩
    have hnot_hit : ∀ j : Nat, j < cs.length → r.base + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
      intro j hj heq
      have h1 := hok.fits r hrm
      have h2 := hok.fits rw_ hrw
      unfold Ir.Region.has at hhas
      unfold Ir.Region.apart at hapart
      simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hhas hapart
      have htn := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat] at htn
      omega
    rw [mem_byte_write_other m a cs _ hnot_hit]
    exact hcm r hrm hkind i hi hcb

theorem applyMemWrite_byte_other (mem : BitVec 64 → Option (BitVec 8))
    (mw : A64.MemWidth) (addr val p : BitVec 64)
    (hne : ∀ j : Nat, j < mw.bytes → p ≠ addr + BitVec.ofNat 64 j) :
    applyMemWrite mem mw addr val p = mem p :=
  writeMem_mem_other mem mw addr val p hne

theorem applyMemWrite_byte_at (mem : BitVec 64 → Option (BitVec 8))
    (mw : A64.MemWidth) (addr val : BitVec 64) (j : Nat) (hj : j < mw.bytes) :
    applyMemWrite mem mw addr val (addr + BitVec.ofNat 64 j) =
      some (((val >>> (8 * j)).setWidth 8)) := by
  have hne : ∀ a b : Nat, a < 8 → b < 8 → a ≠ b →
      addr + BitVec.ofNat 64 a ≠ addr + BitVec.ofNat 64 b := by
    intro a b ha hb hab heq
    have htn := congrArg BitVec.toNat heq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn
    omega
  have hbv_shift : ∀ (v : BitVec 64) (k : Nat), k < 8 →
      ((v >>> (8 * k)).setWidth 8) =
      (if k < 4 then ((v.setWidth 32) >>> (8 * k)).setWidth 8
       else (((v >>> 32).setWidth 32) >>> (8 * (k - 4))).setWidth 8) := by
    intro v k hk
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    by_cases h4 : k < 4
    · simp only [h4, ite_true, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
        BitVec.getLsbD_ushiftRight, show 8 * k + i < 32 by omega]
    · simp only [h4, ite_false, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
        BitVec.getLsbD_ushiftRight, show 8 * (k - 4) + i < 32 by omega]
      congr 1; omega
  cases mw with
  | b =>
    cases j with
    | zero => simp [applyMemWrite, applyByteAt]
    | succ _ => simp [A64.MemWidth.bytes] at hj
  | h =>
    match j, hj with
    | 0, _ =>
      have h01 : addr ≠ addr + 1#64 := by simpa using hne 0 1 (by omega) (by omega) (by omega)
      simp only [applyMemWrite, applyByteAt, BitVec.add_zero, h01, ite_false, ite_true]
      congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [hi]
    | 1, _ =>
      simp only [applyMemWrite, applyByteAt, ite_true]
      congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, show 8 + i < 16 by omega]
  | w =>
    match j, hj with
    | 0, _ =>
      have h01 : addr ≠ addr + 1#64 := by simpa using hne 0 1 (by omega) (by omega) (by omega)
      have h02 : addr ≠ addr + 2#64 := by simpa using hne 0 2 (by omega) (by omega) (by omega)
      have h03 : addr ≠ addr + 3#64 := by simpa using hne 0 3 (by omega) (by omega) (by omega)
      simp only [applyMemWrite, applyByteAt, BitVec.add_zero, h03, h02, h01, ite_false, ite_true]
      congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    | 1, _ =>
      have h12 := hne 1 2 (by omega) (by omega) (by omega)
      have h13 := hne 1 3 (by omega) (by omega) (by omega)
      simp only [applyMemWrite, applyByteAt, BitVec.ofNat_eq_ofNat, h13, h12, ite_false, ite_true]
      congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, show 8 + i < 32 by omega]
    | 2, _ =>
      have h23 := hne 2 3 (by omega) (by omega) (by omega)
      simp only [applyMemWrite, applyByteAt, BitVec.ofNat_eq_ofNat, h23, ite_false, ite_true]
      congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, show 16 + i < 32 by omega]
    | 3, _ =>
      simp only [applyMemWrite, applyByteAt, BitVec.ofNat_eq_ofNat, ite_true]
      congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hi, show 24 + i < 32 by omega]
  | x =>
    have hj8 : j < 8 := hj
    rw [hbv_shift val j hj8]
    match j, hj8 with
    | 0, _ =>
      simp only [applyMemWrite, applyByteAt, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
      repeat rw [ite_eq_right (by simpa using hne 0 _ (by omega) (by omega) (by omega))]
      simp only [ite_true, show 0 < 4 by omega, Nat.mul_zero, BitVec.ushiftRight_zero]
    | 1, _ =>
      simp only [applyMemWrite, applyByteAt, BitVec.ofNat_eq_ofNat]
      repeat rw [ite_eq_right (by exact hne 1 _ (by omega) (by omega) (by omega))]
      simp only [ite_true, show 1 < 4 by omega]
    | 2, _ =>
      simp only [applyMemWrite, applyByteAt, BitVec.ofNat_eq_ofNat]
      repeat rw [ite_eq_right (by exact hne 2 _ (by omega) (by omega) (by omega))]
      simp only [ite_true, show 2 < 4 by omega]
    | 3, _ =>
      simp only [applyMemWrite, applyByteAt, BitVec.ofNat_eq_ofNat]
      repeat rw [ite_eq_right (by exact hne 3 _ (by omega) (by omega) (by omega))]
      simp only [ite_true, show 3 < 4 by omega]
    | 4, _ =>
      simp only [applyMemWrite, applyByteAt, BitVec.ofNat_eq_ofNat]
      repeat rw [ite_eq_right (by exact hne 4 _ (by omega) (by omega) (by omega))]
      simp only [ite_true, show ¬(4 < 4) by omega, ite_false, show 4 - 4 = 0 by omega, Nat.mul_zero, BitVec.ushiftRight_zero]
    | 5, _ =>
      simp only [applyMemWrite, applyByteAt, BitVec.ofNat_eq_ofNat]
      repeat rw [ite_eq_right (by exact hne 5 _ (by omega) (by omega) (by omega))]
      simp only [ite_true, show ¬(5 < 4) by omega, ite_false, show 5 - 4 = 1 by omega]
    | 6, _ =>
      simp only [applyMemWrite, applyByteAt, BitVec.ofNat_eq_ofNat]
      repeat rw [ite_eq_right (by exact hne 6 _ (by omega) (by omega) (by omega))]
      simp only [ite_true, show ¬(6 < 4) by omega, ite_false, show 6 - 4 = 2 by omega]
    | 7, _ =>
      simp only [applyMemWrite, applyByteAt, BitVec.ofNat_eq_ofNat]
      simp only [ite_true, show ¬(7 < 4) by omega, ite_false, show 7 - 4 = 3 by omega]

theorem bytes_getElem (n x j : Nat) (hj : j < n) :
    (Ir.bytes n x)[j]'(by rw [bytes_length]; exact hj) = UInt8.ofNat ((x / 256 ^ j) % 256) := by
  induction n generalizing x j with
  | zero => cases hj
  | succ k ih =>
    cases j with
    | zero =>
      simp only [Ir.bytes, List.getElem_cons_zero, Nat.pow_zero, Nat.div_one]
      exact UInt8.ofNat_mod_size.symm
    | succ m =>
      simp only [Ir.bytes, List.getElem_cons_succ]
      rw [ih (x / 256) m (by omega)]
      congr 2
      rw [Nat.div_div_eq_div_mul, show 256 * 256 ^ m = 256 ^ (m + 1) by rw [Nat.pow_succ']]

theorem u8ToBv_bytes_eq (w : BitVec 64) (n j : Nat) (hj : j < n) :
    u8ToBv ((Ir.bytes n w.toNat)[j]'(by rw [bytes_length]; exact hj)) =
      ((w >>> (8 * j)).setWidth 8) := by
  rw [bytes_getElem n w.toNat j hj]
  unfold u8ToBv
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
  have h1 : (UInt8.ofNat (w.toNat / 256 ^ j % 256)).toNat = (w.toNat / 256 ^ j) % 256 := by
    rw [UInt8.toNat_ofNat', Nat.mod_mod]
  rw [h1, Nat.shiftRight_eq_div_pow, show 2 ^ (8 * j) = 256 ^ j by rw [Nat.pow_mul], Nat.mod_mod]

theorem store_scalar_cells_eq {T : Ir.Types} {vty : Ir.Ty} {v : Ir.Val} {w : BitVec 64}
    {sz : Nat} {mw : A64.MemWidth}
    (hv : ValRep T vty v w)
    (hsz : (T.lay vty).size = sz)
    (hsw : scalarByteWidth T vty = some sz)
    (hmw : mwOfSize sz = some mw) :
    mw.bytes = sz ∧
    T.store vty v = (Ir.bytes sz w.toNat).map some := by
  have hmw_bytes : mw.bytes = sz := by
    unfold mwOfSize at hmw
    match sz, hmw with
    | 1, h => cases h; rfl
    | 2, h => cases h; rfl
    | 4, h => cases h; rfl
    | 8, h => cases h; rfl
  refine ⟨hmw_bytes, ?_⟩
  have hdepth : ∃ d, T.depth = d + 1 := ⟨T.keys.size, rfl⟩
  obtain ⟨d, hd⟩ := hdepth
  unfold Ir.Types.store
  rw [hd]
  unfold Ir.Types.encode
  rw [hsz]
  unfold scalarByteWidth at hsw
  unfold ValRep at hv
  have hfit_id : ∀ (bs : List UInt8), bs.length = sz → Ir.fit sz (Ir.cells bs) = bs.map some := by
    intro bs hlen
    unfold Ir.fit Ir.cells
    simp only [List.length_map, hlen, Nat.sub_self, List.replicate_zero, List.append_nil]
    exact List.take_of_length_le (by simp [hlen])
  have hrep_mod : ∀ (s : Bool) (bw : Ir.IntW) (z : Int),
      (Ir.IT.mk s bw.bits).rep z % 256 ^ (bw.bits / 8) = (BitVec.ofInt 64 z).toNat % 256 ^ (bw.bits / 8) := by
    intro s bw z
    unfold Ir.IT.rep
    rw [BitVec.toNat_ofInt]
    have hdvd : (2 ^ bw.bits : Int) ∣ (2 ^ 64 : Int) := by
      exact_mod_cast Nat.pow_dvd_pow 2 (by cases bw <;> decide)
    have hpb : (0 : Int) < 2 ^ bw.bits := by exact_mod_cast Nat.two_pow_pos bw.bits
    have hpow : 256 ^ (bw.bits / 8) = 2 ^ bw.bits := by cases bw <;> decide
    rw [hpow]
    change (z % (2 ^ bw.bits : Int)).toNat % 2 ^ bw.bits = ((z % (2 ^ 64 : Int)).toNat % 2 ^ bw.bits)
    have heq : (z % (2 ^ 64 : Int)) % (2 ^ bw.bits : Int) = z % (2 ^ bw.bits : Int) :=
      Int.emod_emod_of_dvd z hdvd
    have hnn64 : 0 ≤ z % (2 ^ 64 : Int) := Int.emod_nonneg z (by decide)
    have hnn_b : 0 ≤ z % (2 ^ bw.bits : Int) := Int.emod_nonneg z (Int.ne_of_gt hpb)
    have hc : ((z % (2 ^ bw.bits : Int)).toNat : Int) = (((z % (2 ^ 64 : Int)).toNat % 2 ^ bw.bits : Nat) : Int) := by
      rw [Int.natCast_emod, Int.toNat_of_nonneg hnn64, Int.toNat_of_nonneg hnn_b]; exact heq.symm
    have hlt : (z % (2 ^ bw.bits : Int)).toNat < 2 ^ bw.bits := by
      have : ((z % (2 ^ bw.bits : Int)).toNat : Int) < (2 ^ bw.bits : Nat) := by
        rw [Int.toNat_of_nonneg hnn_b]; exact Int.emod_lt_of_pos z hpb
      exact_mod_cast this
    rw [Nat.mod_eq_of_lt hlt]
    exact_mod_cast hc
  have hbytes_mod : ∀ (n x y : Nat), x % 256 ^ n = y % 256 ^ n → Ir.bytes n x = Ir.bytes n y := by
    intro n
    induction n with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro x y hm
      simp only [Ir.bytes]
      have h0 : x % 256 = y % 256 := by
        have := congrArg (· % 256) hm
        rw [Nat.mod_mod_of_dvd _ (by rw [Nat.pow_succ']; exact Nat.dvd_mul_right _ _),
            Nat.mod_mod_of_dvd _ (by rw [Nat.pow_succ']; exact Nat.dvd_mul_right _ _)] at this
        exact this
      have hdiv : (x / 256) % 256 ^ k = (y / 256) % 256 ^ k := by
        rw [Nat.pow_succ'] at hm
        have := congrArg (· / 256) hm
        rwa [Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self] at this
      have hu : UInt8.ofNat x = UInt8.ofNat y := by
        calc UInt8.ofNat x = UInt8.ofNat (x % 256) := UInt8.ofNat_mod_size.symm
          _ = UInt8.ofNat (y % 256) := by rw [h0]
          _ = UInt8.ofNat y := UInt8.ofNat_mod_size
      rw [hu, ih _ _ hdiv]
  cases hk : T.key vty <;> simp only [hk] at hsw hv ⊢
  all_goals try cases hsw
  · rename_i s bw
    cases v with
    | int z =>
      obtain ⟨_, rfl⟩ := hv
      simp only [Ir.Key.isInt, ite_true, Ir.Key.it, Ir.Val.toInt]
      rw [hfit_id _ (bytes_length _ _)]
      rw [hbytes_mod _ _ _ (hrep_mod s bw z)]
    | _ => exact hv.elim
  · cases v with
    | bool b =>
      subst hv
      simp only [Ir.Key.isInt, ite_true, Ir.Key.it, Ir.Val.toInt]
      cases b <;> decide
    | _ => exact hv.elim
  · cases v with
    | int z =>
      obtain ⟨h0, h32, rfl⟩ := hv
      simp only [Ir.Key.isInt, ite_true, Ir.Key.it, Ir.Val.toInt]
      rw [hfit_id _ (bytes_length _ _)]
      have hm1 : (Ir.IT.mk false 32).rep z = z.toNat := by
        unfold Ir.IT.rep; simp only [show ((2 ^ 32 : Nat) : Int) = 4294967296 from by decide]
        rw [Int.emod_eq_of_lt h0 (by omega)]
      have hm2 : (BitVec.ofInt 64 z).toNat = z.toNat := by
        rw [BitVec.toNat_ofInt, show ((2 ^ 64 : Nat) : Int) = 18446744073709551616 from by decide,
            Int.emod_eq_of_lt h0 (by omega)]
      rw [hm1, hm2]
    | _ => exact hv.elim
  · rename_i isMut u
    cases v with
    | addr a =>
      obtain ⟨hnw, rfl⟩ := hv
      simp only [hnw, Bool.not_false, ite_true, Option.some.injEq] at hsw
      subst hsw
      simp only [hnw, Bool.false_eq_true, ite_false, Ir.Val.word]
      rw [hfit_id _ (bytes_length _ _)]
    | _ => exact hv.elim
  · rename_i isMut u
    cases v with
    | addr a =>
      obtain ⟨hnw, rfl⟩ := hv
      simp only [hnw, Bool.not_false, ite_true, Option.some.injEq] at hsw
      subst hsw
      simp only [hnw, Bool.false_eq_true, ite_false, Ir.Val.word]
      rw [hfit_id _ (bytes_length _ _)]
    | _ => exact hv.elim

theorem memAgree_write_scalar {T : Ir.Types} {vty : Ir.Ty} {v : Ir.Val} {w addr : BitVec 64}
    {sz : Nat} {mw : A64.MemWidth} {m : Ir.Mem} {a : A64.State}
    (hOk : m.Ok) (hMA : MemAgree m a) (hr : m.reach addr sz true = none)
    (hv : ValRep T vty v w) (hsz : (T.lay vty).size = sz)
    (hsw : scalarByteWidth T vty = some sz) (hmw : mwOfSize sz = some mw) :
    MemAgree (m.write addr (T.store vty v)) (A64.writeMem a mw addr w) := by
  have ⟨hmw_b, hcells⟩ := store_scalar_cells_eq hv hsz hsw hmw
  rw [hcells]
  have hclen : ((Ir.bytes sz w.toNat).map some).length = sz := by simp [bytes_length]
  have hsz_lt : sz < 2 ^ 64 := by rw [← hmw_b]; cases mw <;> decide
  intro r hrm i hi
  rw [mem_live_write] at hrm
  let p := r.base + BitVec.ofNat 64 i
  have hMA_p := hMA r hrm i hi
  rw [writeMem_mem_eq]
  by_cases hhit : ∃ j : Nat, j < sz ∧ p = addr + BitVec.ofNat 64 j
  · obtain ⟨j, hj, hp_eq⟩ := hhit
    change (∃ b, applyMemWrite a.mem mw addr w p = some b) ∧ _
    rw [hp_eq, applyMemWrite_byte_at a.mem mw addr w j (by omega)]
    refine ⟨⟨_, rfl⟩, fun b hb => ?_⟩
    change (m.write addr ((Ir.bytes sz w.toNat).map some)).byte p = some b at hb
    rw [hp_eq] at hb
    rw [mem_byte_write_at m addr ((Ir.bytes sz w.toNat).map some) j (by rw [hclen]; exact hj) (by rw [hclen]; exact hsz_lt)] at hb
    simp only [List.getElem_map, Option.some.injEq] at hb
    subst hb
    change applyMemWrite a.mem mw addr w p = _
    rw [hp_eq, applyMemWrite_byte_at a.mem mw addr w j (by omega)]
    exact congrArg some (u8ToBv_bytes_eq w sz j hj).symm
  · change (∃ b, applyMemWrite a.mem mw addr w p = some b) ∧ _
    rw [applyMemWrite_byte_other a.mem mw addr w p (fun j hj he => hhit ⟨j, by omega, he⟩)]
    refine ⟨hMA_p.1, fun b hb => ?_⟩
    rw [mem_byte_write_other m addr _ p (fun j hj he => hhit ⟨j, by omega, he⟩)] at hb
    exact hMA_p.2 b hb

private theorem bv_or_toNat_eq_add {n : Nat} (x y : BitVec n)
    (hdisj : x &&& y = 0#n) (hnolt : x.toNat + y.toNat < 2 ^ n) :
    (x ||| y).toNat = x.toNat + y.toNat := by
  have heq : x + y = x ||| y := BitVec.add_eq_or_of_and_eq_zero x y hdisj
  rw [← heq, BitVec.toNat_add, Nat.mod_eq_of_lt hnolt]

private theorem bv16_combine_toNat (b0 b1 : BitVec 8) :
    ((b1.setWidth 16 <<< 8) ||| b0.setWidth 16).toNat = b0.toNat + 256 * b1.toNat := by
  have hb0 := b0.isLt; have hb1 := b1.isLt
  have h0 : (b0.setWidth 16).toNat = b0.toNat := by simp [BitVec.toNat_setWidth]; omega
  have h1 : (b1.setWidth 16 <<< 8).toNat = b1.toNat * 256 := by simp [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]; omega
  have hd : (b1.setWidth 16 <<< 8) &&& b0.setWidth 16 = 0#16 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · simp [h8]
    · simp [h8, show b0.getLsbD i = false from BitVec.getLsbD_of_ge _ _ (by omega)]
  rw [bv_or_toNat_eq_add _ _ hd (by omega), h0, h1]; omega

private theorem bv32_combine_toNat (b0 b1 b2 b3 : BitVec 8) :
    ((b3.setWidth 32 <<< 24) ||| (b2.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8) ||| b0.setWidth 32).toNat =
      b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)) := by
  have hb0 := b0.isLt; have hb1 := b1.isLt; have hb2 := b2.isLt; have hb3 := b3.isLt
  have h0 : (b0.setWidth 32).toNat = b0.toNat := by simp [BitVec.toNat_setWidth]; omega
  have h1 : (b1.setWidth 32 <<< 8).toNat = b1.toNat * 256 := by simp [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]; omega
  have h2 : (b2.setWidth 32 <<< 16).toNat = b2.toNat * 65536 := by simp [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]; omega
  have h3 : (b3.setWidth 32 <<< 24).toNat = b3.toNat * 16777216 := by simp [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]; omega
  have hd32 : (b3.setWidth 32 <<< 24) &&& (b2.setWidth 32 <<< 16) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h24 : i < 24
    · simp [h24]
    · simp [h24, show b2.getLsbD (i - 16) = false from BitVec.getLsbD_of_ge _ _ (by omega)]
  have h32 : ((b3.setWidth 32 <<< 24) ||| (b2.setWidth 32 <<< 16)).toNat = b3.toNat * 16777216 + b2.toNat * 65536 := by
    rw [bv_or_toNat_eq_add _ _ hd32 (by omega), h3, h2]
  have hd321 : ((b3.setWidth 32 <<< 24) ||| (b2.setWidth 32 <<< 16)) &&& (b1.setWidth 32 <<< 8) = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h16 : i < 16
    · simp [h16, show i < 24 by omega]
    · simp [h16, show b1.getLsbD (i - 8) = false from BitVec.getLsbD_of_ge _ _ (by omega)]
  have h321 : ((b3.setWidth 32 <<< 24) ||| (b2.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)).toNat =
      b3.toNat * 16777216 + b2.toNat * 65536 + b1.toNat * 256 := by
    rw [bv_or_toNat_eq_add _ _ hd321 (by omega), h32, h1]
  have hd3210 : ((b3.setWidth 32 <<< 24) ||| (b2.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8)) &&& b0.setWidth 32 = 0#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · simp [h8, show i < 16 by omega, show i < 24 by omega]
    · simp [h8, show b0.getLsbD i = false from BitVec.getLsbD_of_ge _ _ (by omega)]
  rw [bv_or_toNat_eq_add _ _ hd3210 (by omega), h321, h0]
  omega

private theorem bv64_combine_toNat (lo hi : BitVec 32) :
    ((hi.setWidth 64 <<< 32) ||| lo.setWidth 64).toNat = lo.toNat + 4294967296 * hi.toNat := by
  have hlo := lo.isLt; have hhi := hi.isLt
  have h0 : (lo.setWidth 64).toNat = lo.toNat := by simp [BitVec.toNat_setWidth]; omega
  have h1 : (hi.setWidth 64 <<< 32).toNat = hi.toNat * 4294967296 := by simp [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]; omega
  have hd : (hi.setWidth 64 <<< 32) &&& lo.setWidth 64 = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi'
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, BitVec.getLsbD_setWidth, hi', decide_true, Bool.true_and]
    by_cases h32 : i < 32
    · simp [h32]
    · simp [h32, show lo.getLsbD i = false from BitVec.getLsbD_of_ge _ _ (by omega)]
  rw [bv_or_toNat_eq_add _ _ hd (by omega), h0, h1]
  omega

private theorem raw_nat_1 {r : Ir.Raw} : r.nat 0 1 = (r 0).toNat := by
  simp [Ir.Raw.nat, Ir.Raw.at, Ir.nat, List.range_succ]

private theorem raw_nat_2 {r : Ir.Raw} : r.nat 0 2 = (r 0).toNat + 256 * (r 1).toNat := by
  simp [Ir.Raw.nat, Ir.Raw.at, Ir.nat, List.range_succ]

private theorem raw_nat_4 {r : Ir.Raw} :
    r.nat 0 4 = (r 0).toNat + 256 * ((r 1).toNat + 256 * ((r 2).toNat + 256 * (r 3).toNat)) := by
  simp [Ir.Raw.nat, Ir.Raw.at, Ir.nat, List.range_succ]

private theorem raw_nat_8 {r : Ir.Raw} :
    r.nat 0 8 = (r 0).toNat + 256 * ((r 1).toNat + 256 * ((r 2).toNat + 256 * ((r 3).toNat +
      256 * ((r 4).toNat + 256 * ((r 5).toNat + 256 * ((r 6).toNat + 256 * (r 7).toNat)))))) := by
  simp [Ir.Raw.nat, Ir.Raw.at, Ir.nat, List.range_succ]

private theorem add_off_eq (addr : BitVec 64) (a b : Nat) (h : a + b < 2 ^ 64) :
    addr + BitVec.ofNat 64 a + BitVec.ofNat 64 b = addr + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

private theorem raw_nat_eq_bv16 {mem : BitVec 64 → Option (BitVec 8)} {addr : BitVec 64} {r : Ir.Raw}
    (hr : ∀ j : Nat, j < 2 → mem (addr + BitVec.ofNat 64 j) = some (u8ToBv (r j))) :
    ∃ (b0 b1 : BitVec 8),
      mem addr = some b0 ∧ mem (addr + 1#64) = some b1 ∧
      r.nat 0 2 = ((b1.setWidth 16 <<< 8) ||| b0.setWidth 16).toNat := by
  have ha0 := hr 0 (by omega)
  have ha1 := hr 1 (by omega)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at ha0
  refine ⟨_, _, ha0, ha1, ?_⟩
  rw [bv16_combine_toNat, raw_nat_2]
  simp only [u8ToBv, BitVec.toNat_ofNat]
  have := (r 0).toNat_lt; have := (r 1).toNat_lt; omega

private theorem raw_nat_eq_bv32 {mem : BitVec 64 → Option (BitVec 8)} {addr : BitVec 64} {r : Ir.Raw}
    (hr : ∀ j : Nat, j < 4 → mem (addr + BitVec.ofNat 64 j) = some (u8ToBv (r j))) :
    ∃ (b0 b1 b2 b3 : BitVec 8),
      mem addr = some b0 ∧ mem (addr + 1#64) = some b1 ∧
      mem (addr + 2#64) = some b2 ∧ mem (addr + 3#64) = some b3 ∧
      r.nat 0 4 =
        ((b3.setWidth 32 <<< 24) ||| (b2.setWidth 32 <<< 16) |||
         (b1.setWidth 32 <<< 8) ||| b0.setWidth 32).toNat := by
  have ha0 := hr 0 (by omega)
  have ha1 := hr 1 (by omega)
  have ha2 := hr 2 (by omega)
  have ha3 := hr 3 (by omega)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at ha0
  refine ⟨_, _, _, _, ha0, ha1, ha2, ha3, ?_⟩
  rw [bv32_combine_toNat, raw_nat_4]
  simp only [u8ToBv, BitVec.toNat_ofNat]
  have := (r 0).toNat_lt; have := (r 1).toNat_lt; have := (r 2).toNat_lt; have := (r 3).toNat_lt; omega

private theorem readMem_scalar_eq {mem : BitVec 64 → Option (BitVec 8)}
    {addr : BitVec 64} {r : Ir.Raw} {mw : A64.MemWidth} {signed : Bool} {lwd : A64.Width}
    (hinit : ∀ j : Nat, j < mw.bytes → mem (addr + BitVec.ofNat 64 j) = some (u8ToBv (r j)))
    (hx_wd : mw = .x → lwd = .x) :
    let n := r.nat 0 mw.bytes
    let w := BitVec.ofNat (mw.bytes * 8) n
    readMemFromFn mem mw signed lwd addr =
      some (if signed then A64.State.maskWidth lwd (w.signExtend 64) else w.setWidth 64) := by
  intro n w
  cases mw with
  | b =>
    have ha0 := hinit 0 (by decide)
    simp only [BitVec.add_zero] at ha0
    have hw : w = u8ToBv (r 0) := by
      apply BitVec.eq_of_toNat_eq
      change r.nat 0 1 % 256 = (u8ToBv (r 0)).toNat
      rw [raw_nat_1]; simp only [u8ToBv, BitVec.toNat_ofNat]
    rw [hw]
    simp only [readMemFromFn, ha0, Option.map_some]
    rfl
  | h =>
    obtain ⟨b0, b1, ha0, ha1, hn⟩ := raw_nat_eq_bv16 (r := r) hinit
    have hw : w = (b1.setWidth 16 <<< 8) ||| b0.setWidth 16 := by
      apply BitVec.eq_of_toNat_eq
      change r.nat 0 2 % 65536 = _
      rw [hn]; exact Nat.mod_eq_of_lt (BitVec.isLt _)
    rw [hw]
    simp only [readMemFromFn, ha0, ha1, Option.pure_def, Option.bind_some, Option.map_some]
    cases signed <;> rfl
  | w =>
    obtain ⟨b0, b1, b2, b3, ha0, ha1, ha2, ha3, hn⟩ := raw_nat_eq_bv32 (r := r) hinit
    have hw : w = (b3.setWidth 32 <<< 24) ||| (b2.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8) ||| b0.setWidth 32 := by
      apply BitVec.eq_of_toNat_eq
      change r.nat 0 4 % 4294967296 = _
      rw [hn]; exact Nat.mod_eq_of_lt (BitVec.isLt _)
    rw [hw]
    simp only [readMemFromFn, ha0, ha1, ha2, ha3, Option.pure_def, Option.bind_some, Option.map_some]
    cases signed <;> rfl
  | x =>
    have hlwd_x : lwd = .x := hx_wd rfl
    subst hlwd_x
    have hhi_init : ∀ j : Nat, j < 4 →
        mem ((addr + 4#64) + BitVec.ofNat 64 j) = some (u8ToBv (r (4 + j))) := by
      intro j hj
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, add_off_eq addr 4 j (by omega)]
      exact hinit (4 + j) (by simp [A64.MemWidth.bytes]; omega)
    obtain ⟨b0, b1, b2, b3, ha0, ha1, ha2, ha3, hlo_n⟩ :=
      raw_nat_eq_bv32 (r := r) fun j hj => hinit j (by simp [A64.MemWidth.bytes]; omega)
    obtain ⟨b4, b5, b6, b7, ha4, ha5, ha6, ha7, hhi_n⟩ :=
      raw_nat_eq_bv32 (r := fun i => r (4 + i)) hhi_init
    let lo : BitVec 32 := (b3.setWidth 32 <<< 24) ||| (b2.setWidth 32 <<< 16) ||| (b1.setWidth 32 <<< 8) ||| b0.setWidth 32
    let hi : BitVec 32 := (b7.setWidth 32 <<< 24) ||| (b6.setWidth 32 <<< 16) ||| (b5.setWidth 32 <<< 8) ||| b4.setWidth 32
    have hraw_split : r.nat 0 8 = r.nat 0 4 + 4294967296 * Ir.Raw.nat (fun i => r (4 + i)) 0 4 := by
      rw [raw_nat_8, raw_nat_4, raw_nat_4]
      simp only [Nat.add_zero, show (4 + 1 : Nat) = 5 by omega,
        show (4 + 2 : Nat) = 6 by omega, show (4 + 3 : Nat) = 7 by omega]
      omega
    have hw : w = (hi.setWidth 64 <<< 32) ||| lo.setWidth 64 := by
      apply BitVec.eq_of_toNat_eq
      change r.nat 0 8 % 2 ^ 64 = ((hi.setWidth 64 <<< 32) ||| lo.setWidth 64).toNat
      rw [bv64_combine_toNat lo hi, hraw_split, hlo_n, hhi_n]
      exact Nat.mod_eq_of_lt (by have := lo.isLt; have := hi.isLt; omega)
    rw [hw]
    simp only [readMemFromFn, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, bind, Option.bind, pure, Option.pure_def]
    cases signed
    · simp only [Bool.false_eq_true, ite_false, Option.some.injEq]
      exact (BitVec.setWidth_eq _).symm
    · simp only [ite_true, A64.State.maskWidth, Option.some.injEq]
      apply BitVec.eq_of_toNat_eq
      change (hi.setWidth 64 <<< 32 ||| lo.setWidth 64).toNat = ((hi.setWidth 64 <<< 32 ||| lo.setWidth 64).signExtend 64).toNat
      rw [BitVec.signExtend_eq_setWidth_of_le _ (Nat.le_refl 64), BitVec.setWidth_eq]

theorem load_scalar_eq_sym {T : Ir.Types} {ρ : SymEnv} {a : A64.State}
    {ty : Ir.Ty} {addr : BitVec 64} {r : Ir.Raw} {sz : Nat} {mw : A64.MemWidth}
    {signed : Bool} {lwd : A64.Width} {mid : Nat}
    (hmid : ∀ j : Nat, j < sz → ρ.memAt mid (addr + BitVec.ofNat 64 j) = a.mem (addr + BitVec.ofNat 64 j))
    (hinit : ∀ j : Nat, j < sz → a.mem (addr + BitVec.ofNat 64 j) = some (u8ToBv (r j)))
    (hsz : (T.lay ty).size = sz) (hsw : scalarByteWidth T ty = some sz)
    (hmw : mwOfSize sz = some mw)
    (hnot_bool : T.key ty ≠ .bool)
    (hlwd : match T.key ty with
      | .int s bw => signed = s ∧ lwd = (if s || bw.bits == 64 then .x else .w)
      | .char => signed = false ∧ lwd = .w
      | .ref _ _ | .ptr _ _ => signed = false ∧ lwd = .x
      | _ => False) :
    ∃ w : BitVec 64,
      readMemFromFn (ρ.memAt mid) mw signed lwd addr = some w ∧
      ValRep T ty (T.load ty r) w := by
  have hmw_b : mw.bytes = sz := by
    unfold mwOfSize at hmw
    match sz, hmw with
    | 1, h => cases h; rfl
    | 2, h => cases h; rfl
    | 4, h => cases h; rfl
    | 8, h => cases h; rfl
  have hinit' : ∀ j : Nat, j < mw.bytes →
      ρ.memAt mid (addr + BitVec.ofNat 64 j) = some (u8ToBv (r j)) :=
    fun j hj => (hmid j (by omega)).trans (hinit j (by omega))
  have hx_wd : mw = .x → lwd = .x := by
    intro hmx; subst hmx
    have hsz8 : sz = 8 := by rw [← hmw_b]; rfl
    unfold scalarByteWidth at hsw
    cases hk : T.key ty <;> simp only [hk] at hsw hlwd hnot_bool
    all_goals try exact hlwd.elim
    · rename_i s bw
      cases bw <;> simp_all [Ir.IntW.bits]
    · simp_all
    · exact hlwd.2
    · exact hlwd.2
  have hrm := readMem_scalar_eq (signed := signed) (lwd := lwd) (r := r) hinit' hx_wd
  refine ⟨_, hrm, ?_⟩
  have hdepth : ∃ d, T.depth = d + 1 := ⟨T.keys.size, rfl⟩
  obtain ⟨d, hd⟩ := hdepth
  unfold Ir.Types.load
  rw [hd]
  unfold Ir.Types.decode
  unfold ValRep
  unfold scalarByteWidth at hsw
  have hraw_lt : ∀ k : Nat, r.nat 0 k < 2 ^ (k * 8) := by
    have hsub : ∀ (j o : Nat), r.nat o j < 2 ^ (j * 8) := by
      intro j
      induction j with
      | zero => intro o; simp [Ir.Raw.nat, Ir.Raw.at, Ir.nat]
      | succ m' ihm =>
        intro o
        have hrec : r.nat o (m' + 1) = (r o).toNat + 256 * r.nat (o + 1) m' := by
          unfold Ir.Raw.nat Ir.Raw.at Ir.nat
          rw [show List.range (m' + 1) = 0 :: (List.range m').map (· + 1) from by rw [List.range_succ_eq_map]]
          have hm_map : List.map ((fun i => r (o + i)) ∘ fun x => x + 1) (List.range m') =
              List.map (fun i => r (o + 1 + i)) (List.range m') := by
            apply List.map_congr_left; intro i _
            simp only [Function.comp_apply]; congr 1; omega
          simp only [List.map_cons, List.foldr_cons, List.map_map, Nat.add_zero]
          simp only [hm_map]
        rw [hrec]
        have h0 := (r o).toNat_lt
        have h1 := ihm (o + 1)
        have hp : 2 ^ ((m' + 1) * 8) = 256 * 2 ^ (m' * 8) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
        omega
    intro k; exact hsub k 0
  cases hk : T.key ty <;> simp only [hk] at hsw hlwd hnot_bool ⊢
  all_goals try exact hlwd.elim
  · rename_i s bw
    obtain ⟨hs_eq, hlwd_eq⟩ := hlwd
    subst hs_eq; subst hlwd_eq
    have hsz_eq : sz = bw.bits / 8 := (Option.some.inj hsw).symm
    have hbits_eq : mw.bytes * 8 = bw.bits := by rw [hmw_b, hsz_eq]; cases bw <;> decide
    have hlt_bw : r.nat 0 (bw.bits / 8) < 2 ^ bw.bits := by
      have := hraw_lt (bw.bits / 8)
      have he : bw.bits / 8 * 8 = bw.bits := by cases bw <;> decide
      rwa [he] at this
    rw [show mw.bytes = bw.bits / 8 by rw [hmw_b, hsz_eq]]
    have hfit : (Ir.IT.mk signed bw.bits).fits ((Ir.IT.mk signed bw.bits).wrap ↑(r.nat 0 (bw.bits / 8))) = true := by
      unfold Ir.IT.fits Ir.IT.lo Ir.IT.hi Ir.IT.wrap Ir.IT.rep
      cases signed
      · simp only [Bool.false_eq_true, false_and, ite_false, Bool.and_eq_true, decide_eq_true_eq]
        have hcast : ((r.nat 0 (bw.bits / 8) : Int) % ((2 ^ bw.bits : Nat) : Int)).toNat =
            r.nat 0 (bw.bits / 8) := by
          rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt_bw), Int.toNat_natCast]
        rw [hcast]
        have hlt_i : (r.nat 0 (bw.bits / 8) : Int) < (2 : Int) ^ bw.bits := by exact_mod_cast hlt_bw
        exact ⟨by omega, by omega⟩
      · simp only [ite_true, true_and, Bool.and_eq_true, decide_eq_true_eq]
        cases bw <;> simp [Ir.IntW.bits] <;> omega
    refine ⟨hfit, ?_⟩
    cases signed
    · simp only [Bool.false_eq_true, false_and, ite_false]
      have hz_eq : (Ir.IT.mk false bw.bits).wrap ↑(r.nat 0 (bw.bits / 8)) = (r.nat 0 (bw.bits / 8) : Int) := by
        unfold Ir.IT.wrap Ir.IT.rep
        simp only [Bool.false_eq_true, false_and, ite_false]
        rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt_bw), Int.toNat_natCast]
      rw [hz_eq, BitVec.ofInt_natCast]
      apply BitVec.eq_of_toNat_eq
      have hbits_eq' : (bw.bits / 8) * 8 = bw.bits := by cases bw <;> decide
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hbits_eq']
      have hle64 : 2 ^ bw.bits ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by cases bw <;> decide)
      rw [Nat.mod_eq_of_lt hlt_bw, Nat.mod_eq_of_lt (by omega)]
    · simp only [ite_true, Bool.true_or, A64.State.maskWidth]
      apply BitVec.eq_of_toNat_eq
      have hbw_pos : 0 < bw.bits := by cases bw <;> decide
      have hbw_le64 : bw.bits ≤ 64 := by cases bw <;> decide
      have hbits_eq' : (bw.bits / 8) * 8 = bw.bits := by cases bw <;> decide
      have hsext : (BitVec.ofNat ((bw.bits / 8) * 8) (r.nat 0 (bw.bits / 8))).signExtend 64 =
          BitVec.ofInt 64 ((Ir.IT.mk true bw.bits).wrap ↑(r.nat 0 (bw.bits / 8))) := by
        rw [show (bw.bits / 8) * 8 = bw.bits from hbits_eq']
        have hti : (BitVec.ofNat bw.bits (r.nat 0 (bw.bits / 8))).toInt =
            (Ir.IT.mk true bw.bits).wrap ↑(r.nat 0 (bw.bits / 8)) := by
          rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_bw]
          unfold Ir.IT.wrap Ir.IT.rep
          simp only [ite_true, true_and]
          rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hlt_bw), Int.toNat_natCast]
          have hpow : (2 : Nat) ^ bw.bits = 2 * 2 ^ (bw.bits - 1) := by
            cases bw <;> decide
          by_cases hlt_half : r.nat 0 (bw.bits / 8) < 2 ^ (bw.bits - 1)
          · have hlt2 : 2 * r.nat 0 (bw.bits / 8) < 2 ^ bw.bits := by omega
            have hge2 : ¬ (2 ^ (bw.bits - 1) ≤ r.nat 0 (bw.bits / 8)) := by omega
            rw [ite_eq_left hlt2, ite_eq_right hge2]
          · have hlt2 : ¬ (2 * r.nat 0 (bw.bits / 8) < 2 ^ bw.bits) := by omega
            have hge2 : 2 ^ (bw.bits - 1) ≤ r.nat 0 (bw.bits / 8) := by omega
            rw [ite_eq_right hlt2, ite_eq_left hge2]
        rw [← hti]
        apply BitVec.eq_of_toInt_eq
        rw [BitVec.toInt_signExtend_of_le hbw_le64, BitVec.toInt_ofInt]
        have hmin := (BitVec.ofNat bw.bits (r.nat 0 (bw.bits / 8))).le_toInt
        have hmax := (BitVec.ofNat bw.bits (r.nat 0 (bw.bits / 8))).toInt_lt
        have hp : (2 ^ (bw.bits - 1) : Int) ≤ 2 ^ 63 := by exact_mod_cast Nat.pow_le_pow_right (by omega) (by omega)
        unfold Int.bmod
        simp only [show (2 ^ 64 : Nat) = 18446744073709551616 from by decide]
        omega
      exact congrArg BitVec.toNat hsext
  · obtain ⟨hs_eq, hlwd_eq⟩ := hlwd
    subst hs_eq; subst hlwd_eq
    have hsz_eq : sz = 4 := (Option.some.inj hsw).symm
    have hmb4 : mw.bytes = 4 := by rw [hmw_b, hsz_eq]
    have hlt32 : r.nat 0 4 < 2 ^ 32 := hraw_lt 4
    refine ⟨by omega, by omega, ?_⟩
    rw [hmb4]
    simp only [Bool.false_eq_true, ite_false]
    rw [BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · obtain ⟨hs_eq, hlwd_eq⟩ := hlwd
    subst hs_eq; subst hlwd_eq
    rename_i isMut u
    by_cases hw : T.wide u = true
    · simp [hw] at hsw
    · have hnw : T.wide u = false := by cases h : T.wide u <;> simp_all
      simp only [hnw, Bool.not_false, ite_true, Option.some.injEq] at hsw
      have hmb8 : mw.bytes = 8 := by rw [hmw_b, ← hsw]
      have hlt64 : r.nat 0 8 < 2 ^ 64 := hraw_lt 8
      simp only [hnw, Bool.false_eq_true, ite_false, true_and]
      rw [hmb8]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Ir.Raw.word]
      omega
  · obtain ⟨hs_eq, hlwd_eq⟩ := hlwd
    subst hs_eq; subst hlwd_eq
    rename_i isMut u
    by_cases hw : T.wide u = true
    · simp [hw] at hsw
    · have hnw : T.wide u = false := by cases h : T.wide u <;> simp_all
      simp only [hnw, Bool.not_false, ite_true, Option.some.injEq] at hsw
      have hmb8 : mw.bytes = 8 := by rw [hmw_b, ← hsw]
      have hlt64 : r.nat 0 8 < 2 ^ 64 := hraw_lt 8
      simp only [hnw, Bool.false_eq_true, ite_false, true_and]
      rw [hmb8]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Ir.Raw.word]
      omega

def buildMemStep (vars : Nat → BitVec 64) (initSp : BitVec 64)
    (prev : List (BitVec 64 → Option (BitVec 8))) (w : SymWrite) :
    List (BitVec 64 → Option (BitVec 8)) :=
  let ρ : SymEnv := ⟨vars, fun j => prev.getD j (fun _ => none), initSp⟩
  let cur := prev.getD (prev.length - 1) (fun _ => none)
  prev ++ [applyMemWrite cur w.mw (evalSymExpr ρ w.addr) (evalSymExpr ρ w.val)]

def buildMemList (vars : Nat → BitVec 64) (initSp : BitVec 64) (base : BitVec 64 → Option (BitVec 8))
    (irChrono : List SymWrite) : List (BitVec 64 → Option (BitVec 8)) :=
  irChrono.foldl (buildMemStep vars initSp) [base]

theorem buildMemStep_length (vars : Nat → BitVec 64) (initSp : BitVec 64)
    (prev : List (BitVec 64 → Option (BitVec 8))) (w : SymWrite) :
    (buildMemStep vars initSp prev w).length = prev.length + 1 := by
  simp [buildMemStep]

theorem buildMemList_length (vars : Nat → BitVec 64) (initSp : BitVec 64)
    (base : BitVec 64 → Option (BitVec 8)) (irChrono : List SymWrite) :
    (buildMemList vars initSp base irChrono).length = irChrono.length + 1 := by
  unfold buildMemList
  have haux : ∀ (ws : List SymWrite) (acc : List (BitVec 64 → Option (BitVec 8))),
      (ws.foldl (buildMemStep vars initSp) acc).length = acc.length + ws.length := by
    intro ws
    induction ws with
    | nil => intro acc; simp
    | cons w wr ih => intro acc; rw [List.foldl_cons, ih, buildMemStep_length]; simp; omega
  rw [haux]; simp; omega

theorem buildMemList_getD_append_lt (vars : Nat → BitVec 64) (initSp : BitVec 64)
    (base : BitVec 64 → Option (BitVec 8)) (xs ys : List SymWrite) (j : Nat)
    (hj : j < xs.length + 1) :
    (buildMemList vars initSp base (xs ++ ys)).getD j (fun _ => none) =
      (buildMemList vars initSp base xs).getD j (fun _ => none) := by
  have hstep : ∀ (ws : List SymWrite) (acc : List (BitVec 64 → Option (BitVec 8))) (k : Nat),
      k < acc.length →
      (ws.foldl (buildMemStep vars initSp) acc).getD k (fun _ => none) = acc.getD k (fun _ => none) := by
    intro ws
    induction ws with
    | nil => intro _ _ _; rfl
    | cons w wr ih =>
      intro acc k hk
      rw [List.foldl_cons, ih _ _ (by rw [buildMemStep_length]; omega)]
      simp only [buildMemStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
  unfold buildMemList
  rw [List.foldl_append]
  exact hstep ys _ j (by rw [show (xs.foldl (buildMemStep vars initSp) [base]).length = xs.length + 1 from buildMemList_length vars initSp base xs]; exact hj)

theorem buildMemList_zero (vars : Nat → BitVec 64) (initSp : BitVec 64)
    (base : BitVec 64 → Option (BitVec 8)) (irChrono : List SymWrite) :
    (buildMemList vars initSp base irChrono).getD 0 (fun _ => none) = base := by
  have := buildMemList_getD_append_lt vars initSp base [] irChrono 0 (by simp)
  simpa [buildMemList] using this

theorem buildMemList_succ (vars : Nat → BitVec 64) (initSp : BitVec 64)
    (base : BitVec 64 → Option (BitVec 8)) (irChrono : List SymWrite) (k : Nat) (hk : k < irChrono.length)
    (haddr : exprMemLe k irChrono[k].addr)
    (hval : exprMemLe k irChrono[k].val) :
    let ms := buildMemList vars initSp base irChrono
    let ρ : SymEnv := ⟨vars, fun j => ms.getD j (fun _ => none), initSp⟩
    ρ.memAt (k + 1) = applyMemWrite (ρ.memAt k) irChrono[k].mw (evalSymExpr ρ irChrono[k].addr) (evalSymExpr ρ irChrono[k].val) := by
  intro ms ρ
  have htake_len : (irChrono.take k).length = k := by
    rw [List.length_take]; omega
  have hsplit : irChrono = irChrono.take k ++ [irChrono[k]] ++ irChrono.drop (k + 1) := by
    have h1 : irChrono.take k ++ [irChrono[k]] = irChrono.take (k + 1) :=
      (List.take_succ_eq_append_getElem hk).symm
    rw [h1]
    exact (List.take_append_drop (k + 1) irChrono).symm
  have hpre := buildMemList_getD_append_lt vars initSp base (irChrono.take k ++ [irChrono[k]]) (irChrono.drop (k + 1)) (k + 1)
    (by rw [List.length_append, htake_len, List.length_singleton]; exact Nat.lt_succ_self _)
  rw [← hsplit] at hpre
  change ms.getD (k + 1) (fun _ => none) = _
  rw [hpre]
  unfold buildMemList
  rw [List.foldl_append]
  have hfold_one : ∀ acc x, List.foldl (buildMemStep vars initSp) acc [x] = buildMemStep vars initSp acc x := fun _ _ => rfl
  rw [hfold_one]
  let acc := (irChrono.take k).foldl (buildMemStep vars initSp) [base]
  have hacclen : acc.length = k + 1 := by
    have := buildMemList_length vars initSp base (irChrono.take k)
    simpa [buildMemList, htake_len] using this
  have hlast : (buildMemStep vars initSp acc irChrono[k]).getD (k + 1) (fun _ => none) =
      applyMemWrite (acc.getD k (fun _ => none)) irChrono[k].mw
        (evalSymExpr ⟨vars, fun j => acc.getD j (fun _ => none), initSp⟩ irChrono[k].addr)
        (evalSymExpr ⟨vars, fun j => acc.getD j (fun _ => none), initSp⟩ irChrono[k].val) := by
    simp only [buildMemStep, hacclen, Nat.add_sub_cancel, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega : acc.length ≤ k + 1)]
    simp [hacclen]
  change (buildMemStep vars initSp acc irChrono[k]).getD (k + 1) (fun _ => none) = _
  rw [hlast]
  let ρ_acc : SymEnv := ⟨vars, fun j => acc.getD j (fun _ => none), initSp⟩
  have hmem_eq : ∀ j, j ≤ k → ρ_acc.memAt j = ρ.memAt j := by
    intro j hj
    have := buildMemList_getD_append_lt vars initSp base (irChrono.take k) (irChrono.drop k) j (by omega)
    rw [List.take_append_drop] at this
    exact this.symm
  rw [show acc.getD k (fun _ => none) = ρ.memAt k from hmem_eq k (Nat.le_refl k)]
  have ha_eq : evalSymExpr ρ_acc irChrono[k].addr = evalSymExpr ρ irChrono[k].addr :=
    evalSymExpr_congr_memLe (ρ1 := ρ_acc) (ρ2 := ρ) (bound := k) rfl hmem_eq haddr
  have hv_eq : evalSymExpr ρ_acc irChrono[k].val = evalSymExpr ρ irChrono[k].val :=
    evalSymExpr_congr_memLe (ρ1 := ρ_acc) (ρ2 := ρ) (bound := k) rfl hmem_eq hval
  change applyMemWrite (ρ.memAt k) irChrono[k].mw (evalSymExpr ρ_acc irChrono[k].addr) (evalSymExpr ρ_acc irChrono[k].val) = _
  rw [ha_eq, hv_eq]

end A64Leaf

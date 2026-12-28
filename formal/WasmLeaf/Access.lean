import WasmLeaf.MemRel
import WasmLeaf.Subst

set_option autoImplicit false

namespace WasmLeaf

open Wasm (IntTy IntRel IntUn IntBin LoadOp StoreOp Memory Value ValTy)
open Ir (IT Types Ty Val Key Op Act Tables Fixed Mem Region Raw)

def Sh.size : Sh → Nat
  | .int it => it.bits / 8
  | .bool => 1
  | .ptr => 8
  | .fat | .code => 16

def ldOp (it : IT) : LoadOp :=
  if it.bits = 64 then .i64 else if it.bits = 32 then .i32 else if it.bits = 16 then (if it.signed then .s16 else .u16)
  else (if it.signed then .s8 else .u8)

def stOp (it : IT) : StoreOp := if it.bits = 64 then .i64 else if it.bits = 32 then .i32 else if it.bits = 16 then .b16 else .b8

def plus8 (a : Tm) : Tm := mkAdd .i64 a (.const 8)

def loadSV (ver : Nat) (a : Tm) : Sh → List SV
  | .int it => [⟨vt it.bits, .load (ldOp it) ver (adr a)⟩]
  | .bool => [⟨.i32, mkNot (mkNot (.load .u8 ver (adr a)))⟩]
  | .ptr => [⟨.i64, .load .i64 ver (adr a)⟩]
  | .fat | .code => [⟨.i64, .load .i64 ver (adr a)⟩, ⟨.i64, .load .i64 ver (adr (plus8 a))⟩]

def spans (a : Tm) : Sh → List (Tm × Nat)
  | .fat | .code => [(adr a, 8), (adr (plus8 a), 8)]
  | sh => [(adr a, sh.size)]

inductive Pend
  | st (op : StoreOp) (to : Tm) (v : SV)
  | cp (to src : Tm) (n : Nat)
  | fill (to : Tm) (n : Nat)
deriving Repr, DecidableEq

def storeP (a : Tm) : Sh → List SV → List Pend
  | .int it, [s] => [.st (stOp it) (adr a) s]
  | .bool, [s] => [.st .b8 (adr a) s]
  | .ptr, [s] => [.st .i64 (adr a) s]
  | .fat, [s, n] => [.st .i64 (adr a) s, .st .i64 (adr (plus8 a)) n]
  | .code, [s, n] => [.st .i64 (adr a) s, .st .i64 (adr (plus8 a)) n]
  | _, _ => []

def do1 (θ : Env) (g : Memory) : Pend → Memory
  | .st op a v => g.put (eval θ a).toNat (Ir.bytes op.bytes ((op.number (val θ v)).getD 0))
  | .cp a b n => g.put (eval θ a).toNat (g.slice (eval θ b).toNat n)
  | .fill a n => g.put (eval θ a).toNat (List.replicate n 0)

def doS (θ : Env) (ps : List Pend) (g : Memory) : Memory := ps.foldl (do1 θ) g

theorem doS_append (θ : Env) (ps qs : List Pend) (g : Memory) : doS θ (ps ++ qs) g = doS θ qs (doS θ ps g) := List.foldl_append ..

theorem doS_size (θ : Env) : ∀ (ps : List Pend) (g : Memory), (doS θ ps g).size = g.size := by
  intro ps
  induction ps with
  | nil => intro g; rfl
  | cons p ps ih =>
    intro g
    refine (ih _).trans ?_
    cases p <;> exact Memory.put_size _ _ _

theorem low_addr {θ : Env} {a : Tm} {x : W64} (h : eval θ a = x) (hx : x.toNat < 2 ^ 32) : eval θ (adr a) = x := by
  rw [adr_eval, h, up_lo_small hx]

theorem plus8_addr {θ : Env} {a : Tm} {x : W64} (h : eval θ a = x) (hx : x.toNat + 8 < 2 ^ 32) :
    (eval θ (adr (plus8 a))).toNat = x.toNat + 8 := by
  have h1 : eval θ (plus8 a) = x + 8 := by unfold plus8; rw [mkAdd_eval, h]; rfl
  have h2 : (x + 8).toNat = x.toNat + 8 := by
    rw [BitVec.toNat_add]; have : (8 : W64).toNat = 8 := rfl; rw [this]; omega
  rw [low_addr h1 (by omega), h2]

theorem raw_nat {r : Raw} {g : Memory} {o b n : Nat} (h : ∀ i < n, r (o + i) = g.get (b + i)) : r.nat o n = Ir.nat (g.slice b n) := by
  unfold Raw.nat Raw.at Memory.slice
  congr 1
  exact List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

theorem slice_lt (g : Memory) (b n : Nat) : Ir.nat (g.slice b n) < 256 ^ n := by
  have := nat_lt (g.slice b n)
  rwa [show (g.slice b n).length = n by simp [Memory.slice]] at this

theorem load_int {it : IT} (h : Size it.bits) {θ : Env} {ver : Nat} {a : Tm} {b : Nat} (ha : (eval θ a).toNat = b) :
    IsInt it θ (.load (ldOp it) ver a) (it.wrap (Ir.nat ((θ.mem ver).slice b (it.bits / 8)))) := by
  have hf := wrap_fits h (Ir.nat ((θ.mem ver).slice b (it.bits / 8)))
  refine ⟨hf, ?_⟩
  obtain ⟨s, n⟩ := it
  dsimp only at h ⊢
  rw [canon_lift h hf, show BitVec.ofInt n _ = _ from ofInt_wrap ⟨s, n⟩ _, BitVec.ofInt_natCast]
  simp only [eval, ha]
  unfold loadV ldOp lift
  rcases h with rfl | rfl | rfl | rfl <;> cases s <;> simp [LoadOp.value, bitsV, LoadOp.bytes, up]

theorem word_get {θ : Env} {ver : Nat} {a : Tm} {b : Nat} (ha : (eval θ a).toNat = b) :
    eval θ (.load .i64 ver a) = BitVec.ofNat 64 (Ir.nat ((θ.mem ver).slice b 8)) := by
  simp only [eval, ha, loadV, LoadOp.value, bitsV, LoadOp.bytes]

theorem load_ok {T : Types} {t : Ty} {sh : Sh} (hk : kind T t = some sh) {θ : Env} {ver : Nat} {a : Tm} {x : W64} {r : Raw}
    (ha : eval θ a = x) (hs : x.toNat + sh.size ≤ 2 ^ 32) (hr : ∀ i < sh.size, r i = (θ.mem ver).get (x.toNat + i)) :
    Is θ sh (T.load t r) (loadSV ver a sh) := by
  unfold Types.load Types.depth
  have hz : ∀ {n : Nat}, n ≤ sh.size → r.nat 0 n = Ir.nat ((θ.mem ver).slice x.toNat n) := by
    intro n hn
    exact raw_nat fun i hi => by rw [Nat.zero_add]; exact hr i (by omega)
  cases sh with
  | int it =>
    have hl : (eval θ (adr a)).toNat = x.toNat := by
      rw [low_addr ha]
      obtain ⟨_, hn, _⟩ := kind_int hk
      have : 1 ≤ it.bits / 8 := by rcases hn with e | e | e | e <;> rw [e] <;> decide
      simp only [Sh.size] at hs
      omega
    obtain ⟨hit, hn, _⟩ := kind_int hk
    refine ⟨it.wrap (Ir.nat ((θ.mem ver).slice x.toNat (it.bits / 8))), _, ?_, rfl, load_int hn hl, hn⟩
    have := hz (n := it.bits / 8) (Nat.le_refl _)
    unfold Types.decode
    rcases kind_key hk with ⟨s, w, hq⟩ | hq
    · rw [hq] at hit ⊢
      cases hit
      dsimp only at this ⊢
      rw [show r.nat 0 (w.bits / 8) = _ from this]
      rfl
    · rw [hq] at hit ⊢
      cases hit
      dsimp only at this ⊢
      rw [show r.nat 0 4 = _ from this]
      congr 1
      symm
      apply wrap_id (by decide)
      rw [fits_iff]
      have := slice_lt (θ.mem ver) x.toNat (32 / 8)
      have e : (Key.char.it.bits / 8) = 4 := rfl
      rw [e]
      show (0 : Int) ≤ _ ∧ _ ≤ (4294967296 - 1 : Int)
      simp only [Nat.reduceDiv, Nat.reducePow] at this
      omega
  | bool =>
    simp only [Sh.size] at hs
    have hl : (eval θ (adr a)).toNat = x.toNat := by rw [low_addr ha]; omega
    unfold Types.decode
    rw [kind_bool hk]
    refine ⟨_, _, rfl, rfl, ?_⟩
    have h1 : eval θ (.load .u8 ver (adr a)) = BitVec.ofNat 64 (r 0).toNat := by
      have h2 := slice_lt (θ.mem ver) x.toNat 1
      simp only [eval, hl, loadV, LoadOp.value, bitsV, LoadOp.bytes]
      rw [← hz (n := 1) (Nat.le_refl _)] at h2 ⊢
      have h3 : r.nat 0 1 = (r 0).toNat := by simp [Raw.nat, Raw.at, Ir.nat]
      rw [h3] at h2 ⊢
      apply BitVec.eq_of_toNat_eq
      simp only [up_toNat, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    have h4 := (r 0).toNat_lt
    rw [mkNot_eval, mkNot_eval, h1]
    have h5 : ∀ n : Nat, n < 2 ^ 8 → relV .i32 .eq (relV .i32 .eq (BitVec.ofNat 64 n) 0) 0 = b2 (n != 0) := by
      intro n hn
      rw [relV_b2 .i32 .eq (BitVec.ofNat 64 n), not_v]
      congr 1
      dsimp only
      simp only [IntRel.eval]
      rw [Bool.eq_iff_iff]
      simp only [Bool.not_eq_true', beq_eq_false_iff_ne, bne_iff_ne, ne_eq]
      refine not_congr ⟨fun e => ?_, fun e => by rw [e]; rfl⟩
      have := congrArg BitVec.toNat e
      rw [lo_toNat, lo_toNat, BitVec.toNat_ofNat] at this
      simp at this
      omega
    exact h5 _ h4
  | ptr =>
    simp only [Sh.size] at hs
    have hl : (eval θ (adr a)).toNat = x.toNat := by rw [low_addr ha]; omega
    refine ⟨_, _, ?_, rfl, word_get hl⟩
    obtain ⟨w, u, hq, hw⟩ := kind_ptr hk
    unfold Types.decode
    rcases hq with hq | hq <;> rw [hq] <;> simp only [hw, Bool.false_eq_true, ite_false] <;>
      (unfold Raw.word; rw [hz (n := 8) (Nat.le_refl _)])
  | fat =>
    simp only [Sh.size] at hs
    have hl : (eval θ (adr a)).toNat = x.toNat := by rw [low_addr ha]; omega
    have h8 := plus8_addr ha (by omega)
    refine ⟨_, _, _, _, ?_, rfl, word_get hl, word_get h8⟩
    obtain ⟨w, u, hq, hw⟩ := kind_fat hk
    have h9 : r.nat 8 8 = Ir.nat ((θ.mem ver).slice (x.toNat + 8) 8) :=
      raw_nat fun i hi => by rw [Nat.add_assoc]; exact hr _ (by simp only [Sh.size]; omega)
    unfold Types.decode
    rcases hq with hq | hq <;> rw [hq] <;> simp only [hw, ite_true] <;>
      (unfold Raw.word; rw [hz (n := 8) (by decide), Nat.zero_add, h9])
  | code =>
    simp only [Sh.size] at hs
    have hl : (eval θ (adr a)).toNat = x.toNat := by rw [low_addr ha]; omega
    have h8 := plus8_addr ha (by omega)
    refine ⟨_, _, _, _, ?_, rfl, word_get hl, word_get h8⟩
    obtain ⟨ps, w, u, hq⟩ := kind_code hk
    have h9 : r.nat 8 8 = Ir.nat ((θ.mem ver).slice (x.toNat + 8) 8) :=
      raw_nat fun i hi => by rw [Nat.add_assoc]; exact hr _ (by simp only [Sh.size]; omega)
    unfold Types.decode
    rw [hq]
    dsimp only
    unfold Raw.word
    rw [hz (n := 8) (by decide), Nat.zero_add, h9]

theorem fit_id {n : Nat} {c : Ir.Cells} (h : c.length = n) : Ir.fit n c = c := by
  unfold Ir.fit; rw [h, Nat.sub_self]; simp [← h]

theorem canon_rep {it : IT} (h : Size it.bits) (z : Int) : (canon it.bits z).toNat % 256 ^ (it.bits / 8) = it.rep z % 256 ^ (it.bits / 8) := by
  unfold canon IT.rep
  rcases h with e | e | e | e <;> rw [e] <;> simp only [Nat.reduceEqDiff, ite_true, ite_false, up_toNat, BitVec.toNat_ofInt, Nat.reduceDiv, Nat.reducePow] <;> omega

theorem num_int {it : IT} (h : Size it.bits) {θ : Env} {a : Tm} {z : Int} (ha : eval θ a = canon it.bits z) :
    Ir.bytes (stOp it).bytes (((stOp it).number (val θ ⟨vt it.bits, a⟩)).getD 0) = Ir.bytes (it.bits / 8) (it.rep z) := by
  have hb : (stOp it).bytes = it.bits / 8 := by unfold stOp; rcases h with e | e | e | e <;> rw [e] <;> rfl
  rw [hb]
  apply bytes_same
  rw [← canon_rep h, ← ha]
  unfold stOp vt val
  rcases h with e | e | e | e <;> rw [e] <;>
    simp only [Nat.reduceEqDiff, ite_true, ite_false, StoreOp.number, Option.getD_some, lo_toNat, Nat.reduceDiv, Nat.reducePow] <;> omega

theorem num_word {θ : Env} {a : Tm} {p : W64} (ha : eval θ a = p) :
    Ir.bytes StoreOp.i64.bytes ((StoreOp.i64.number (val θ ⟨.i64, a⟩)).getD 0) = Ir.bytes 8 p.toNat := by
  simp only [val, StoreOp.number, Option.getD_some, ha, StoreOp.bytes]

theorem cells_len (n z : Nat) : (Ir.cells (Ir.bytes n z)).length = n := by simp [Ir.cells, bytes_len]

theorem store_ok {T : Types} {t : Ty} {sh : Sh} (hk : kind T t = some sh) (hz : (T.lay t).size = sh.size) {θ : Env} {a : Tm} {x : W64}
    {v : Val} {ss : List SV} (hv : Is θ sh v ss) (ha : eval θ a = x) (hs : x.toNat + sh.size ≤ 2 ^ 32) (g : Memory) :
    ∃ bs, T.store t v = Ir.cells bs ∧ bs.length = sh.size ∧ doS θ (storeP a sh ss) g = g.put x.toNat bs := by
  unfold Types.store Types.depth Types.encode
  dsimp only
  rw [hz]
  cases sh with
  | int it =>
    obtain ⟨hit, hn, _⟩ := kind_int hk
    have hl : (eval θ (adr a)).toNat = x.toNat := by
      rw [low_addr ha]
      have : 1 ≤ it.bits / 8 := by rcases hn with e | e | e | e <;> rw [e] <;> decide
      simp only [Sh.size] at hs
      omega
    obtain ⟨z, b, rfl, rfl, hi, _⟩ := hv
    refine ⟨Ir.bytes (it.bits / 8) (it.rep z), ?_, bytes_len _ _, ?_⟩
    · rcases kind_key hk with ⟨s, w, hq⟩ | hq <;> rw [hq] at hit ⊢ <;> cases hit <;> exact fit_id (cells_len _ _)
    · show g.put (eval θ (adr a)).toNat _ = _
      rw [hl, num_int hn hi.ev]
  | bool =>
    simp only [Sh.size] at hs
    have hl : (eval θ (adr a)).toNat = x.toNat := by rw [low_addr ha]; omega
    obtain ⟨p, b, rfl, rfl, e⟩ := hv
    refine ⟨Ir.bytes 1 (if p then 1 else 0), ?_, bytes_len _ _, ?_⟩
    · rw [kind_bool hk]
      cases p <;> exact fit_id (cells_len _ _)
    · show g.put (eval θ (adr a)).toNat _ = _
      rw [hl]
      simp only [val, e, StoreOp.number, Option.getD_some, StoreOp.bytes]
      cases p <;> rfl
  | ptr =>
    simp only [Sh.size] at hs
    have hl : (eval θ (adr a)).toNat = x.toNat := by rw [low_addr ha]; omega
    obtain ⟨p, b, rfl, rfl, e⟩ := hv
    refine ⟨Ir.bytes 8 p.toNat, ?_, bytes_len _ _, ?_⟩
    · obtain ⟨w, u, hq, hw⟩ := kind_ptr hk
      rcases hq with hq | hq <;> rw [hq] <;> simp only [hw, Bool.false_eq_true, ite_false, Val.word] <;> exact fit_id (cells_len _ _)
    · show g.put (eval θ (adr a)).toNat _ = _
      rw [hl, num_word e]
  | fat =>
    simp only [Sh.size] at hs
    have hl : (eval θ (adr a)).toNat = x.toNat := by rw [low_addr ha]; omega
    have h8 := plus8_addr ha (by omega)
    obtain ⟨p, n, b, c, rfl, rfl, e1, e2⟩ := hv
    refine ⟨Ir.bytes 8 p.toNat ++ Ir.bytes 8 n.toNat, ?_, by simp [bytes_len, Sh.size], ?_⟩
    · obtain ⟨w, u, hq, hw⟩ := kind_fat hk
      rcases hq with hq | hq <;> rw [hq] <;> simp only [hw, ite_true] <;> exact fit_id (by simp [Ir.cells, bytes_len, Sh.size])
    · show (g.put (eval θ (adr a)).toNat _).put (eval θ (adr (plus8 a))).toNat _ = _
      rw [hl, h8, num_word e1, num_word e2, ← put_append, bytes_len]
  | code =>
    simp only [Sh.size] at hs
    have hl : (eval θ (adr a)).toNat = x.toNat := by rw [low_addr ha]; omega
    have h8 := plus8_addr ha (by omega)
    obtain ⟨p, n, b, c, rfl, rfl, e1, e2⟩ := hv
    refine ⟨Ir.bytes 8 p.toNat ++ Ir.bytes 8 n.toNat, ?_, by simp [bytes_len, Sh.size], ?_⟩
    · obtain ⟨w, u, q, hq⟩ := kind_code hk
      rw [hq]
      exact fit_id (by simp [Ir.cells, bytes_len, Sh.size])
    · show (g.put (eval θ (adr a)).toNat _).put (eval θ (adr (plus8 a))).toNat _ = _
      rw [hl, h8, num_word e1, num_word e2, ← put_append, bytes_len]

end WasmLeaf

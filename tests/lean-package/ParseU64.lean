import Lean.Elab.Command
import IrCode.Rules
import StdNum
set_option autoImplicit false

namespace ParseU64

open Ir Ir.Code StdNumPkg

def isDigit (b : UInt8) : Bool := 48 ≤ b.toNat && b.toNat ≤ 57

def parseDigitsAux (acc : Nat) : List UInt8 → Option UInt64
  | [] => some (UInt64.ofNat acc)
  | b :: bs =>
    if !isDigit b then none
    else
      let next := acc * 10 + (b.toNat - 48)
      if next < 2 ^ 64 then parseDigitsAux next bs else none

def parseU64Spec (bs : List UInt8) : Option UInt64 :=
  match bs with
  | [] => none
  | _ :: _ => parseDigitsAux 0 bs

def optTy : Ty := ((stdNum.head? stdNum.at.std.num.parse_u64).bind (·.ret)).getD 0

def optVal (o : Option UInt64) : Val :=
  match o with
  | none => stdNum.tab.types.option optTy none
  | some v => stdNum.tab.types.option optTy (some v.toNat)

def HasRoom16 (m : Mem) : Prop :=
  ∃ a : Word, a ≠ 0 ∧ a.toNat % 8 = 0 ∧ a.toNat + 16 < 2 ^ 64 ∧
    m.live.all (fun s => (⟨a, 16, .slot⟩ : Region).apart s) = true

private theorem nat_bytes : ∀ (k n : Nat), n < 256 ^ k → nat (bytes k n) = n
  | 0, n, h => by
    simp only [Nat.pow_zero] at h
    simp only [bytes, nat, List.foldr_nil]
    omega
  | k + 1, n, h => by
    simp only [bytes, nat, List.foldr_cons]
    have hdiv : n / 256 < 256 ^ k := by
      rw [Nat.pow_succ] at h
      omega
    have ih := nat_bytes k (n / 256) hdiv
    simp only [nat] at ih
    rw [ih, UInt8.toNat_ofNat']
    have hmod : n % 256 = n % UInt8.size := rfl
    omega

private theorem bytes_length (k n : Nat) : (bytes k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [bytes, ih]

private theorem word_of_bytes (w : Word) :
    BitVec.ofNat 64 (nat (bytes 8 w.toNat)) = w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, nat_bytes 8 w.toNat (by have := w.isLt; omega)]
  exact Nat.mod_eq_of_lt w.isLt

private theorem Holds.of_eqv {m n : Mem} {a : Word} {bs : List UInt8}
    (heq : Mem.Eqv m n) (h : n.Holds a bs) : m.Holds a bs :=
  ⟨by unfold Mem.reach; rw [heq.live]; exact h.1, fun k b hk => by rw [heq.byte]; exact h.2 k b hk⟩

private theorem env_val_insert (e : Env) (k j : Vid) (v : Val) :
    Env.val (e.insert k v) j = if k = j then v else Env.val e j := by
  unfold Env.val
  rw [Std.TreeMap.getD_insert]
  by_cases h : k = j
  · subst h; simp
  · have hc : compare k j ≠ .eq := fun he => h (Nat.compare_eq_eq.mp he)
    have hbf : (compare k j == Ordering.eq) = false := by
      cases hcmp : compare k j with
      | eq => exact absurd hcmp hc
      | lt => rfl
      | gt => rfl
    simp [h]

private theorem env_val_insert_self (e : Env) (k : Vid) (v : Val) : Env.val (e.insert k v) k = v := by
  simp [env_val_insert]

private theorem env_val_insert_ne (e : Env) {k j : Vid} (hne : k ≠ j) (v : Val) :
    Env.val (e.insert k v) j = Env.val e j := by
  simp [env_val_insert, hne]

private theorem wrap_u64_nat (n : Nat) (h : n < 2 ^ 64) :
    (IT.mk false 64).wrap (n : Int) = (n : Int) := by
  simp only [IT.wrap, IT.rep, Bool.false_eq_true, false_and, ite_false]
  have hm : (n : Int) % ((2 ^ 64 : Nat) : Int) = (n : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg n) (Int.ofNat_lt.mpr h)
  rw [hm]
  exact congrArg (Nat.cast (R := Int)) (Int.toNat_natCast n)

private theorem key_val_u64_nat (n : Nat) (_h : n < 2 ^ 64) :
    Key.val (.int false .w64) (n : Int) = .int (n : Int) := by
  simp [Key.val]

private theorem key_val_usize_nat (n : Nat) (_h : n < 2 ^ 64) :
    Key.val (.int false .size) (n : Int) = .int (n : Int) := by
  simp [Key.val]

private theorem close_nil (m : Mem) : m.close [] = m := by
  cases m
  simp [Mem.close]

private theorem of_str_store_cells (ptr len : Word) :
    stdNum.tab.types.store (stdNum.tab.types.pointee 10) (.fat ptr len) =
      cells (bytes 8 ptr.toNat ++ bytes 8 len.toNat) := by
  have hpt : stdNum.tab.types.pointee 10 = 1 := rfl
  rw [hpt]
  unfold Types.store Types.depth Types.encode
  have hsz : (stdNum.tab.types.lay 1).size = 16 := rfl
  have hkey : stdNum.tab.types.key 1 = .ref false 0 := rfl
  have hwide : stdNum.tab.types.wide 0 = true := rfl
  simp only [hsz, hkey, hwide, ite_true, fit, cells]
  have hlen : (bytes 8 ptr.toNat ++ bytes 8 len.toNat).length = 16 := by
    simp [bytes_length]
  rw [List.length_map, hlen, Nat.sub_self, List.replicate_zero, List.append_nil,
    List.take_of_length_le (by simp [bytes_length])]

private theorem of_str_load_val (m : Mem) (r : Region) (ptr len : Word) (fill : Raw) :
    let cs := cells (bytes 8 ptr.toNat ++ bytes 8 len.toNat)
    stdNum.tab.types.load 6 (((m.open [r]).write r.base cs).raw r.base fill) = .fat ptr len := by
  intro cs
  have hcs_len : cs.length = 16 := by simp [cs, cells, bytes_length]
  have hbyte : ∀ j < 16,
      (((m.open [r]).write r.base cs).byte (r.base + BitVec.ofNat 64 j)) =
        some ((bytes 8 ptr.toNat ++ bytes 8 len.toNat).getD j 0) := by
    intro j hj
    rw [Mem.write_byte_at (by rw [hcs_len]; exact hj) (by rw [hcs_len]; omega)]
    have hget : cs[j]? = some (some ((bytes 8 ptr.toNat ++ bytes 8 len.toNat).getD j 0)) := by
      simp only [cs, cells, List.getElem?_map,
        List.getElem?_eq_getElem (by simp [bytes_length]; exact hj : j < (bytes 8 ptr.toNat ++ bytes 8 len.toNat).length)]
      simp [List.getD_eq_getElem?_getD, bytes_length, hj]
    rw [hget]
    rfl
  unfold Types.load Types.depth
  change stdNum.tab.types.decode 15 6 (((m.open [r]).write r.base cs).raw r.base fill) 0 = .fat ptr len
  have hkey6 : stdNum.tab.types.key 6 = .ref false 5 := rfl
  have hwide5 : stdNum.tab.types.wide 5 = true := rfl
  simp only [Types.decode, hkey6, hwide5, ite_true]
  have hraw : ∀ j < 16, (((m.open [r]).write r.base cs).raw r.base fill) j =
      (bytes 8 ptr.toNat ++ bytes 8 len.toNat).getD j 0 := by
    intro j hj
    simp only [Mem.raw, hbyte j hj, Option.getD_some]
  have hlo : (((m.open [r]).write r.base cs).raw r.base fill).at 0 8 = bytes 8 ptr.toNat := by
    apply List.ext_getElem
    · simp [Raw.at, bytes_length]
    · intro j hj1 hj2
      have hj : j < 8 := by simp [bytes_length] at hj2; exact hj2
      simp only [Raw.at, List.getElem_map, List.getElem_range, Nat.zero_add]
      rw [hraw j (by omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [bytes_length]; exact hj)]
      rw [List.getElem?_eq_getElem (by rw [bytes_length]; exact hj)]
      rfl
  have hhi : (((m.open [r]).write r.base cs).raw r.base fill).at 8 8 = bytes 8 len.toNat := by
    apply List.ext_getElem
    · simp [Raw.at, bytes_length]
    · intro j hj1 hj2
      have hj : j < 8 := by simp [bytes_length] at hj2; exact hj2
      simp only [Raw.at, List.getElem_map, List.getElem_range]
      rw [hraw (8 + j) (by omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [bytes_length]; omega)]
      have hidx : 8 + j - (bytes 8 ptr.toNat).length = j := by rw [bytes_length]; omega
      rw [hidx, List.getElem?_eq_getElem (by rw [bytes_length]; exact hj)]
      rfl
  simp only [Raw.word, Raw.nat, hlo, hhi, word_of_bytes]

private abbrev bAt (f : Fn) (k : Nat) : Block := (f.body.getD #[]).getD k ⟨[], #[], .unreachable⟩

private theorem of_str_blk0 : stdNum.block? 3 0 = some (bAt stdNum.std.bytes.of_str 0) := rfl
private theorem str_bytes_blk0 : stdNum.block? 1 0 = some (bAt stdNum.std.mem.str_bytes 0) := rfl
private theorem parse_u64_blk0 : stdNum.block? 0 0 = some (bAt stdNum.std.num.parse_u64 0) := rfl

private theorem digits_blk (k : Nat) (hk : k < 14) :
    stdNum.block? 2 k = some (bAt stdNum.std.num.digits_u64 k) := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _
  | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ => rfl

private theorem fn_fits_fat (f : FnId) (g : Fn) (h : stdNum.fn? f = some g)
    (ptr len : Word) (want : Option Ty) :
    (f = 1 ∧ want = some 6) ∨ (f = 3 ∧ want = some 6) →
    g.head.fits stdNum.tab.types [.fat ptr len] want = true := by
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · cases h; rfl
  · cases h; rfl

theorem of_str_spec (W : World) (m : Mem) (ptr len : Word)
    (hm : m.Ok) (hroom : HasRoom16 m) :
    Spec W stdNum stdNum.at.std.bytes.of_str [.fat ptr len] m
      fun r m' => r = some (.fat ptr len) ∧ Mem.Eqv m' m := by
  have hhr : HasSlotRoom stdNum 3 m := by
    obtain ⟨a, hne, halign, hfit, hall⟩ := hroom
    refine ⟨bAt stdNum.std.bytes.of_str 0, [a], of_str_blk0, ?_⟩
    have hsl : slotLays stdNum.tab.types (bAt stdNum.std.bytes.of_str 0) = [⟨16, 8, []⟩] := rfl
    rw [hsl]
    simp [place, show a ≠ 0#64 from hne, halign, hfit, hall]
  refine Spec.of_must_slots of_str_blk0 (Nat.le_refl 1) hhr fun ws d rs hp rest => ?_
  have hsl : slotLays stdNum.tab.types (bAt stdNum.std.bytes.of_str 0) = [⟨16, 8, []⟩] := rfl
  rw [hsl] at hp
  cases ws with
  | nil => simp [place] at hp
  | cons a ws' =>
    cases ws' with
    | cons _ _ => simp [place] at hp
    | nil =>
      simp only [place] at hp
      split at hp
      · rename_i hcond
        simp only [Option.map_some, Option.some.injEq] at hp
        subst hp
        have hcond' : a ≠ 0 ∧ a.toNat % 8 = 0 ∧ a.toNat + 16 < 2 ^ 64 ∧
            ∀ s ∈ m.live, (⟨a, 16, .slot⟩ : Region).apart s = true := by
          simpa [Bool.and_eq_true, bne_iff_ne, List.all_eq_true] using hcond
        let r : Region := ⟨a, 16, .slot⟩
        have hhas16 : r.has a 16 = true := by simp [r, Region.has]
        have hreach_open : (m.open [r]).reach a (stdNum.tab.types.lay (stdNum.tab.types.pointee 10)).size true = none :=
          Mem.open_reach_slot List.mem_cons_self rfl hhas16
        have hreach_load : ((m.open [r]).write a (cells (bytes 8 ptr.toNat ++ bytes 8 len.toNat))).reach a
            (stdNum.tab.types.lay 6).size false = none := by
          unfold Mem.reach; rw [Mem.write_live_eq]
          exact Mem.open_reach_slot List.mem_cons_self rfl hhas16
        let e0 : Env := (∅ : Env).insert 0 (.fat ptr len)
        let e1 : Env := e0.insert 1 (.addr a)
        let e2 : Env := e1.insert 2 (.addr a)
        let e3 : Env := e2.insert 3 (.addr a)
        let e4 : Env := e3.insert 4 (.addr a)
        change Must W stdNum (Back W stdNum rest d _) ⟨[⟨3, 0, 0, e0, [r], d⟩] ++ rest, m.open [r]⟩
        simp only [List.singleton_append]
        have s0 := Step.slot_ok (W := W) (fr := ⟨3, 0, 0, e0, [r], d⟩) (rest := rest) (m := m.open [r])
          (i := ⟨some 1, .slot, some 10, [], [], none⟩) (r := r) of_str_blk0 rfl rfl rfl
        refine .one s0 ?_
        change Must W stdNum _ ⟨⟨3, 0, 1, e1, [r], d⟩ :: rest, m.open [r]⟩
        have s1 := Step.store_ok (W := W) (fr := ⟨3, 0, 1, e1, [r], d⟩) (rest := rest) (m := m.open [r])
          (i := ⟨none, .store, none, [.val 1, .val 0], [some 10, some 1], none⟩)
          (ta := 10) (pa := .val 1) (va := .val 0) (restTys := [some 1]) (ptr := a)
          of_str_blk0 rfl (Or.inl rfl) rfl rfl
          (by show (Env.val e1 1).word = a; simp [e1, env_val_insert]; rfl) hreach_open
        refine .one s1 ?_
        have hstore_eq : stdNum.tab.types.store (stdNum.tab.types.pointee 10) (opnd W.toFixed stdNum.tab e1 (.val 0)) =
            cells (bytes 8 ptr.toNat ++ bytes 8 len.toNat) := by
          show stdNum.tab.types.store (stdNum.tab.types.pointee 10) (Env.val e1 0) = _
          simp [e1, e0, env_val_insert]
          exact of_str_store_cells ptr len
        rw [hstore_eq]
        let m1 := (m.open [r]).write a (cells (bytes 8 ptr.toNat ++ bytes 8 len.toNat))
        change Must W stdNum _ ⟨⟨3, 0, 2, e1, [r], d⟩ :: rest, m1⟩
        have s2 := Step.cast_ok (W := W) (fr := ⟨3, 0, 2, e1, [r], d⟩) (rest := rest) (m := m1)
          (i := ⟨some 2, .cast .exact, some 11, [.val 1], [some 10], none⟩)
          (ca := .exact) (t := 11) (a := .val 1) of_str_blk0 rfl rfl rfl rfl rfl
        refine .one s2 ?_
        have hcast2 : Cast.exact.run stdNum.tab.types 11 (opnd W.toFixed stdNum.tab e1 (.val 1)) = .addr a := by
          show Cast.exact.run stdNum.tab.types 11 (Env.val e1 1) = .addr a
          simp [e1, env_val_insert]; rfl
        rw [hcast2]
        change Must W stdNum _ ⟨⟨3, 0, 3, e2, [r], d⟩ :: rest, m1⟩
        have s3 := Step.cast_ok (W := W) (fr := ⟨3, 0, 3, e2, [r], d⟩) (rest := rest) (m := m1)
          (i := ⟨some 3, .cast .exact, some 12, [.val 2], [some 11], none⟩)
          (ca := .exact) (t := 12) (a := .val 2) of_str_blk0 rfl rfl rfl rfl rfl
        refine .one s3 ?_
        have hcast3 : Cast.exact.run stdNum.tab.types 12 (opnd W.toFixed stdNum.tab e2 (.val 2)) = .addr a := by
          show Cast.exact.run stdNum.tab.types 12 (Env.val e2 2) = .addr a
          simp [e2, env_val_insert]; rfl
        rw [hcast3]
        change Must W stdNum _ ⟨⟨3, 0, 4, e3, [r], d⟩ :: rest, m1⟩
        have s4 := Step.cast_ok (W := W) (fr := ⟨3, 0, 4, e3, [r], d⟩) (rest := rest) (m := m1)
          (i := ⟨some 4, .cast .exact, some 13, [.val 3], [some 12], none⟩)
          (ca := .exact) (t := 13) (a := .val 3) of_str_blk0 rfl rfl rfl rfl rfl
        refine .one s4 ?_
        have hcast4 : Cast.exact.run stdNum.tab.types 13 (opnd W.toFixed stdNum.tab e3 (.val 3)) = .addr a := by
          show Cast.exact.run stdNum.tab.types 13 (Env.val e3 3) = .addr a
          simp [e3, env_val_insert]; rfl
        rw [hcast4]
        change Must W stdNum _ ⟨⟨3, 0, 5, e4, [r], d⟩ :: rest, m1⟩
        have s5 : ∀ c, step W.toFixed stdNum c ⟨⟨3, 0, 5, e4, [r], d⟩ :: rest, m1⟩ =
            .next ⟨⟨3, 0, 6, e4.insert 5 (.fat ptr len), [r], d⟩ :: rest, m1⟩ := by
          intro c
          rw [Step.load_ok (t := 6) (a := .val 4) (ptr := a)
            (i := ⟨some 5, .load, some 6, [.val 4], [some 13], none⟩)
            of_str_blk0 rfl rfl rfl rfl
            (by show (Env.val e4 4).word = a; simp [e4, env_val_insert]; rfl) hreach_load]
          have hdec := of_str_load_val m r ptr len c.fill
          change _ = Out.next ⟨⟨3, 0, 6, e4.insert 5 (.fat ptr len), [r], d⟩ :: rest, m1⟩
          rw [show stdNum.tab.types.load 6 (m1.raw a c.fill) = .fat ptr len from hdec]
          rfl
        refine .one s5 ?_
        refine Must.back_ret of_str_blk0 rfl rfl rfl ?_
        refine ⟨by show some (Env.val (e4.insert 5 (.fat ptr len)) 5) = some (.fat ptr len); simp [env_val_insert], ?_⟩
        refine Mem.close_write_inside_eqv hm (fun r' hr' s hs => by
          simp only [List.mem_singleton] at hr'; subst hr'; exact hcond'.2.2.2 s hs) ?_
        intro i hi
        have hi' : i < 16 := by simp [cells, bytes_length] at hi; exact hi
        refine ⟨r, List.mem_cons_self, ?_⟩
        have hadd : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          have := hcond'.2.2.1
          omega
        simp only [r, hadd]
        omega
      · cases hp

theorem str_bytes_spec (W : World) (m : Mem) (ptr len : Word)
    (hm : m.Ok) (hroom : HasRoom16 m) :
    Spec W stdNum stdNum.at.std.mem.str_bytes [.fat ptr len] m
      fun r m' => r = some (.fat ptr len) ∧ Mem.Eqv m' m := by
  have hroom0 : HasSlotRoom stdNum 1 m := ⟨bAt stdNum.std.mem.str_bytes 0, [], str_bytes_blk0, rfl⟩
  refine Spec.of_must_slots str_bytes_blk0 (Nat.le_refl 1) hroom0 fun ws d rs hp rest => ?_
  have hsl : slotLays stdNum.tab.types (bAt stdNum.std.mem.str_bytes 0) = [] := rfl
  rw [hsl] at hp
  cases ws with
  | cons _ _ => simp [place] at hp
  | nil =>
    simp only [place, Option.some.injEq] at hp
    subst hp
    let e0 : Env := (∅ : Env).insert 0 (.fat ptr len)
    change Must W stdNum _ ⟨⟨1, 0, 0, e0, [], d⟩ :: rest, m⟩
    have hargs : [opnd W.toFixed stdNum.tab e0 (.val 0)] = [.fat ptr len] := by
      show [Env.val e0 0] = _; simp [e0, env_val_insert]
    refine Must.call_spec (i := ⟨some 1, .call 3, some 6, [.val 0], [some 1], some 4⟩)
      str_bytes_blk0 rfl rfl rfl rfl
      (by simp only [List.map_cons, List.map_nil, hargs]; rfl)
      (by simp only [List.map_cons, List.map_nil, hargs]; exact of_str_spec W m ptr len hm hroom) ?_
    rintro v m' ⟨rfl, heq⟩
    refine Must.back_ret str_bytes_blk0 rfl rfl rfl ?_
    refine ⟨by
      show some (Env.val (e0.insert 1 (.fat ptr len)) 1) = some (.fat ptr len)
      simp [env_val_insert], ?_⟩
    simpa [Frame.after, close_nil] using heq

private theorem sub_wrap_u8_to_u64 (c : UInt8) :
    let d := (IT.mk false 64).wrap ((IT.mk false 8).wrap ((c.toNat : Int) - 48))
    (d > 9 ↔ !isDigit c) ∧ (isDigit c = true → d = (c.toNat - 48 : Nat)) := by
  have hc : c.toNat < 256 := c.toNat_lt
  have h1 : (IT.mk false 8).wrap ((c.toNat : Int) - 48) = (if 48 ≤ c.toNat then c.toNat - 48 else c.toNat + 208 : Nat) := by
    simp only [IT.wrap, IT.rep, Bool.false_eq_true, false_and, ite_false]
    split <;> omega
  have h2 : (IT.mk false 64).wrap ((if 48 ≤ c.toNat then c.toNat - 48 else c.toNat + 208 : Nat) : Int) =
      ((if 48 ≤ c.toNat then c.toNat - 48 else c.toNat + 208 : Nat) : Int) := by
    simp only [IT.wrap, IT.rep, Bool.false_eq_true, false_and, ite_false]
    split <;> omega
  dsimp only
  rw [h1, h2]
  constructor
  · simp only [isDigit, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
    split <;> omega
  · intro hd
    simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hd
    rw [ite_eq_left hd.1]

private theorem u64_add_mul_spec (v d : Nat) (hv : v < 2 ^ 64) (hd : d ≤ 9) :
    (v > 1844674407370955161 ∨ (v = 1844674407370955161 ∧ d > 5)) ↔ ¬(v * 10 + d < 2 ^ 64) := by
  omega

private theorem digits_loop (W : World) (m : Mem) (ptr : Word) (bs : List UInt8)
    (d : Dest) (rest : List Frame)
    (hholds : m.Holds ptr bs) (hfit : ptr.toNat + bs.length ≤ 2 ^ 64) (hlen : bs.length < 2 ^ 64)
    (env0 : Env) (h0 : env0.val 0 = .fat ptr (BitVec.ofNat 64 bs.length))
    (h5 : env0.val 5 = .int (bs.length : Int)) :
    ∀ (i v : Nat),
      i ≤ bs.length → v < 2 ^ 64 →
      Must W stdNum (Back W stdNum rest d fun r m' => r = some (optVal (parseDigitsAux v (bs.drop i))) ∧ m' = m)
        ⟨⟨2, 3, 0, (env0.insert 6 (.int (i : Int))).insert 7 (.int (v : Int)), [], d⟩ :: rest, m⟩ := by
  have hb3 := digits_blk 3 (by omega)
  have hb4 := digits_blk 4 (by omega)
  have hb5 := digits_blk 5 (by omega)
  have hb6 := digits_blk 6 (by omega)
  have hb7 := digits_blk 7 (by omega)
  have hb8 := digits_blk 8 (by omega)
  have hb9 := digits_blk 9 (by omega)
  have hb10 := digits_blk 10 (by omega)
  have hb11 := digits_blk 11 (by omega)
  have hb12 := digits_blk 12 (by omega)
  have hb13 := digits_blk 13 (by omega)
  intro i v hi hv
  induction hrem : bs.length - i using Nat.strongRecOn generalizing env0 i v with
  | ind rem ih =>
    let e3 : Env := (env0.insert 6 (.int (i : Int))).insert 7 (.int (v : Int))
    have hv0 : e3.val 0 = .fat ptr (BitVec.ofNat 64 bs.length) := by
      simp [e3, env_val_insert, h0]
    have hv5 : e3.val 5 = .int (bs.length : Int) := by
      simp [e3, env_val_insert, h5]
    have hv6 : e3.val 6 = .int (i : Int) := by
      simp [e3, env_val_insert]
    have hv7 : e3.val 7 = .int (v : Int) := env_val_insert_self _ _ _
    refine .one (Step.total_ok (o := .lt) (t := 8) (a1 := .val 6) (a2 := .val 5)
      (i := ⟨some 8, .total .lt, some 8, [.val 6, .val 5], [some 7, some 7], none⟩)
      hb3 rfl rfl rfl rfl rfl) ?_
    let e3a : Env := e3.insert 8 (.bool (decide (i < bs.length)))
    have hlt_eval : Total.lt.run stdNum.tab.types 8 7 (e3.val 6) (e3.val 5) = .bool (decide (i < bs.length)) := by
      rw [hv6, hv5]
      show Key.val .bool (if (i : Int) < (bs.length : Int) then 1 else 0) = .bool (decide (i < bs.length))
      by_cases h : i < bs.length <;> simp [h, Key.val]
    simp only [Frame.after, Env.set, opnd, List.getD_cons_zero, Option.getD_some]
    rw [show Total.lt.run stdNum.tab.types 8 7 (Env.val e3 6) (Env.val e3 5) = .bool (decide (i < bs.length)) from hlt_eval]
    change Must W stdNum _ ⟨⟨2, 3, 1, e3a, [], d⟩ :: rest, m⟩
    by_cases hlt : i < bs.length
    · have hc_lt : (opnd W.toFixed stdNum.tab e3a (.val 8)).isTrue = true := by
        show (Env.val e3a 8).isTrue = true; simp [e3a, env_val_insert, hlt, Val.isTrue]
      refine .one (Step.cbr_ok (bt := bAt stdNum.std.num.digits_u64 4) hb3 rfl rfl (by rw [hc_lt]; exact hb4)) ?_
      rw [hc_lt]
      simp only [ite_true]
      let e4 : Env := e3a
      have he4_0 : e4.val 0 = .fat ptr (BitVec.ofNat 64 bs.length) := by
        simp [e4, e3a, env_val_insert, hv0]
      have he4_6 : e4.val 6 = .int (i : Int) := by
        simp [e4, e3a, env_val_insert, hv6]
      have he4_7 : e4.val 7 = .int (v : Int) := by
        simp [e4, e3a, env_val_insert, hv7]
      have hlen_nat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
        rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlen
      have haddr_nat : (ptr + BitVec.ofInt 64 ((i : Int) * 1)).toNat = ptr.toNat + i := by
        simp only [Int.mul_one]
        rw [BitVec.toNat_add, BitVec.toNat_ofInt]
        have hi64 : i < 2 ^ 64 := Nat.lt_trans hlt hlen
        omega
      have haddr_eq : ptr + BitVec.ofInt 64 ((i : Int) * 1) = ptr + BitVec.ofNat 64 i := by
        apply BitVec.eq_of_toNat_eq
        rw [haddr_nat, BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have hreach1 : m.reach (ptr + BitVec.ofInt 64 ((i : Int) * 1)) 1 false = none := by
        obtain ⟨r, hr, hhas⟩ := Mem.reach_region hholds.1 (by omega)
        unfold Mem.reach
        simp only [Nat.one_ne_zero, ite_false]
        rw [ite_eq_left (List.any_eq_true.mpr ⟨r, hr, by
          simp only [Region.has, Bool.not_false, Bool.true_or, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hhas ⊢
          rw [haddr_nat]
          exact ⟨by omega, by omega⟩⟩)]
      have hbyte : m.byte (ptr + BitVec.ofInt 64 ((i : Int) * 1)) = some bs[i] := by
        rw [haddr_eq]
        exact hholds.2 i bs[i] (List.getElem?_eq_getElem hlt)
      change Must W stdNum _ ⟨⟨2, 4, 0, e4, [], d⟩ :: rest, m⟩
      refine .one (Step.sliceLen_ok (i := ⟨some 9, .sliceLen, some 7, [.val 0], [some 6], none⟩)
        hb4 rfl rfl rfl he4_0) ?_
      let e4_1 : Env := e4.insert 9 (.int (bs.length : Int))
      rw [hlen_nat]
      change Must W stdNum _ ⟨⟨2, 4, 1, e4_1, [], d⟩ :: rest, m⟩
      refine .one (Step.addrElem_ok (i := ⟨some 10, .addrElem, some 9, [.val 0, .val 6], [some 6, some 7], none⟩)
        (pa := .val 0) (ia := .val 6) (ta := 6) (restTys := [some 7]) hb4 rfl rfl rfl rfl) ?_
      let ptr_i := ptr + BitVec.ofInt 64 ((i : Int) * 1)
      have he4_1_0 : e4_1.val 0 = .fat ptr (BitVec.ofNat 64 bs.length) := by
        simp [e4_1, env_val_insert, he4_0]
      have he4_1_6 : e4_1.val 6 = .int (i : Int) := by
        simp [e4_1, env_val_insert, he4_6]
      have helem : stdNum.tab.types.elem 6 = 1 := rfl
      let e4_2 : Env := e4_1.insert 10 (.addr ptr_i)
      rw [show (opnd W.toFixed stdNum.tab e4_1 (.val 0)).word = ptr by show (e4_1.val 0).word = ptr; rw [he4_1_0]; rfl,
          show (opnd W.toFixed stdNum.tab e4_1 (.val 6)).toInt = (i : Int) by show (e4_1.val 6).toInt = (i : Int); rw [he4_1_6]; rfl,
          helem]
      change Must W stdNum _ ⟨⟨2, 4, 2, e4_2, [], d⟩ :: rest, m⟩
      refine .one (Step.load_u8 (i := ⟨some 11, .load, some 4, [.val 10], [some 9], none⟩)
        (t := 4) (a := .val 10) (ptr := ptr_i) (byte := bs[i])
        hb4 rfl rfl rfl rfl rfl rfl
        (by show (Env.val e4_2 10).word = ptr_i; simp [e4_2, env_val_insert]; rfl) hreach1 hbyte) ?_
      let e4_3 : Env := e4_2.insert 11 (.int (bs[i].toNat : Int))
      change Must W stdNum _ ⟨⟨2, 4, 3, e4_3, [], d⟩ :: rest, m⟩
      refine .one (Step.total_ok (o := .subWrap) (t := 4) (a1 := .val 11) (a2 := .int 48 (some 4))
        (i := ⟨some 12, .total .subWrap, some 4, [.val 11, .int 48 (some 4)], [some 4, some 4], none⟩)
        hb4 rfl rfl rfl rfl rfl) ?_
      let raw_d := (IT.mk false 8).wrap ((bs[i].toNat : Int) - 48)
      let e4_4 : Env := e4_3.insert 12 (.int raw_d)
      have hsub_eval : Total.subWrap.run stdNum.tab.types 4 4 (opnd W.toFixed stdNum.tab e4_3 (.val 11))
          (opnd W.toFixed stdNum.tab e4_3 (.int 48 (some 4))) = .int raw_d := by
        show (Key.val (.int false .w8)) ((IT.mk false 8).wrap ((Env.val e4_3 11).toInt - (IT.mk false 8).wrap 48)) = _
        simp [e4_3, env_val_insert]; rfl
      simp only [Frame.after, Env.set, opnd, List.getD_cons_zero, Option.getD_some]
      rw [show Total.subWrap.run stdNum.tab.types 4 4 (Env.val e4_3 11) ((stdNum.tab.types.key 4).val 48) = .int raw_d from hsub_eval]
      change Must W stdNum _ ⟨⟨2, 4, 4, e4_4, [], d⟩ :: rest, m⟩
      refine .one (Step.cast_ok (ca := .exact) (t := 2) (a := .val 12)
        (i := ⟨some 13, .cast .exact, some 2, [.val 12], [some 4], none⟩)
        hb4 rfl rfl rfl rfl rfl) ?_
      let dv := (IT.mk false 64).wrap raw_d
      let e4_5 : Env := e4_4.insert 13 (.int dv)
      have hcast_eval : Cast.exact.run stdNum.tab.types 2 (opnd W.toFixed stdNum.tab e4_4 (.val 12)) = .int dv := by
        show (Key.val (.int false .w64)) ((IT.mk false 64).wrap (Env.val e4_4 12).toInt) = _
        simp [e4_4, env_val_insert]; rfl
      simp only [Frame.after, Env.set, opnd]
      rw [show Cast.exact.run stdNum.tab.types 2 (Env.val e4_4 12) = .int dv from hcast_eval]
      change Must W stdNum _ ⟨⟨2, 4, 5, e4_5, [], d⟩ :: rest, m⟩
      refine .one (Step.total_ok (o := .gt) (t := 8) (a1 := .val 13) (a2 := .int 9 (some 2))
        (i := ⟨some 14, .total .gt, some 8, [.val 13, .int 9 (some 2)], [some 2, some 2], none⟩)
        hb4 rfl rfl rfl rfl rfl) ?_
      let e4_6 : Env := e4_5.insert 14 (.bool (decide (dv > 9)))
      have hgt9_eval : Total.gt.run stdNum.tab.types 8 2 (opnd W.toFixed stdNum.tab e4_5 (.val 13))
          (opnd W.toFixed stdNum.tab e4_5 (.int 9 (some 2))) = .bool (decide (dv > 9)) := by
        show Key.val .bool (if 9 < (Env.val e4_5 13).toInt then 1 else 0) = .bool (decide (dv > 9))
        simp [e4_5, env_val_insert]
        by_cases h : dv > 9 <;> simp [h, Key.val, Val.toInt]
      simp only [Frame.after, Env.set, opnd, List.getD_cons_zero, Option.getD_some]
      rw [show Total.gt.run stdNum.tab.types 8 2 (Env.val e4_5 13) ((stdNum.tab.types.key 2).val 9) = .bool (decide (dv > 9)) from hgt9_eval]
      change Must W stdNum _ ⟨⟨2, 4, 6, e4_6, [], d⟩ :: rest, m⟩
      have hd_prop := sub_wrap_u8_to_u64 bs[i]
      have hdrop : bs.drop i = bs[i] :: bs.drop (i + 1) := List.drop_eq_getElem_cons hlt
      rw [hdrop]
      have he4_6_7 : e4_6.val 7 = .int (v : Int) := by
        simp [e4_6, e4_5, e4_4, e4_3, e4_2, e4_1, env_val_insert, he4_7]
      have he4_6_13 : e4_6.val 13 = .int dv := by
        simp [e4_6, e4_5, env_val_insert]
      have he4_6_6 : e4_6.val 6 = .int (i : Int) := by
        simp [e4_6, e4_5, e4_4, e4_3, e4_2, e4_1, env_val_insert, he4_6]
      have he4_6_0 : e4_6.val 0 = .fat ptr (BitVec.ofNat 64 bs.length) := by
        simp [e4_6, e4_5, e4_4, e4_3, e4_2, e4_1, env_val_insert, he4_0]
      have he4_6_5 : e4_6.val 5 = .int (bs.length : Int) := by
        simp [e4_6, e4_5, e4_4, e4_3, e4_2, e4_1, e4, e3a, env_val_insert, hv5]
      by_cases hdig : isDigit bs[i] = true
      · have hdeq : dv = ((bs[i].toNat - 48 : Nat) : Int) := hd_prop.2 hdig
        have hd9 : bs[i].toNat - 48 ≤ 9 := by
          simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at hdig; omega
        have hnotgt9 : ¬(dv > 9) := by omega
        have hc7 : (opnd W.toFixed stdNum.tab e4_6 (.val 14)).isTrue = false := by
          show (Env.val e4_6 14).isTrue = false; simp [e4_6, env_val_insert, hnotgt9, Val.isTrue]
        refine .one (Step.cbr_ok (bt := bAt stdNum.std.num.digits_u64 7) hb4 rfl rfl (by rw [hc7]; exact hb7)) ?_
        rw [hc7]
        simp only [ite_false, parseDigitsAux, hdig, Bool.not_true, Bool.false_eq_true]
        change Must W stdNum _ ⟨⟨2, 7, 0, e4_6, [], d⟩ :: rest, m⟩
        refine .one (Step.total_ok (o := .gt) (t := 8) (a1 := .val 7) (a2 := .int 1844674407370955161 (some 2))
          (i := ⟨some 18, .total .gt, some 8, [.val 7, .int 1844674407370955161 (some 2)], [some 2, some 2], none⟩)
          hb7 rfl rfl rfl rfl rfl) ?_
        let e7 : Env := e4_6.insert 18 (.bool (decide (v > 1844674407370955161)))
        have hgt_eval : Total.gt.run stdNum.tab.types 8 2 (opnd W.toFixed stdNum.tab e4_6 (.val 7))
            (opnd W.toFixed stdNum.tab e4_6 (.int 1844674407370955161 (some 2))) =
            .bool (decide (v > 1844674407370955161)) := by
          show Key.val .bool (if 1844674407370955161 < (e4_6.val 7).toInt then 1 else 0) = _
          rw [he4_6_7]
          by_cases h : v > 1844674407370955161 <;> simp [h, Key.val, Val.toInt] <;> omega
        simp only [Frame.after, Env.set, opnd, List.getD_cons_zero, Option.getD_some]
        rw [show Total.gt.run stdNum.tab.types 8 2 (Env.val e4_6 7) ((stdNum.tab.types.key 2).val 1844674407370955161) = .bool (decide (v > 1844674407370955161)) from hgt_eval]
        change Must W stdNum _ ⟨⟨2, 7, 1, e7, [], d⟩ :: rest, m⟩
        by_cases hgt : v > 1844674407370955161
        · have hnov : ¬(v * 10 + (bs[i].toNat - 48) < 2 ^ 64) :=
            (u64_add_mul_spec v (bs[i].toNat - 48) hv hd9).mp (.inl hgt)
          rw [ite_eq_right hnov]
          have hc11 : (opnd W.toFixed stdNum.tab e7 (.val 18)).isTrue = true := by
            show (Env.val e7 18).isTrue = true; simp [e7, env_val_insert, hgt, Val.isTrue]
          refine .one (Step.cbr_ok (bt := bAt stdNum.std.num.digits_u64 11) hb7 rfl rfl (by rw [hc11]; exact hb11)) ?_
          rw [hc11]
          simp only [ite_true]
          let e11 : Env := e7.insert 24 (.bool true)
          change Must W stdNum _ ⟨⟨2, 11, 0, e11, [], d⟩ :: rest, m⟩
          have hc8 : (opnd W.toFixed stdNum.tab e11 (.val 24)).isTrue = true := by
            show (Env.val e11 24).isTrue = true; simp [e11, env_val_insert, Val.isTrue]
          refine .one (Step.cbr_ok (bt := bAt stdNum.std.num.digits_u64 8) hb11 rfl rfl (by rw [hc8]; exact hb8)) ?_
          rw [hc8]
          simp only [ite_true]
          change Must W stdNum _ ⟨⟨2, 8, 0, e11, [], d⟩ :: rest, m⟩
          refine .one (Step.enumMake_ok (i := ⟨some 19, .enumMake 0, some 3, [], [], none⟩) hb8 rfl rfl) ?_
          refine Must.back_ret hb8 rfl rfl rfl ?_
          exact ⟨by show some (Env.val (e11.insert 19 (.enm 0 [])) 19) = _; simp [env_val_insert]; rfl, close_nil m⟩
        · have hc10 : (opnd W.toFixed stdNum.tab e7 (.val 18)).isTrue = false := by
            show (Env.val e7 18).isTrue = false; simp [e7, env_val_insert, hgt, Val.isTrue]
          refine .one (Step.cbr_ok (bt := bAt stdNum.std.num.digits_u64 10) hb7 rfl rfl (by rw [hc10]; exact hb10)) ?_
          rw [hc10]
          change Must W stdNum _ ⟨⟨2, 10, 0, e7, [], d⟩ :: rest, m⟩
          refine .one (Step.total_ok (o := .eq) (t := 8) (a1 := .val 7) (a2 := .int 1844674407370955161 (some 2))
            (i := ⟨some 23, .total .eq, some 8, [.val 7, .int 1844674407370955161 (some 2)], [some 2, some 2], none⟩)
            hb10 rfl rfl rfl rfl rfl) ?_
          let e10 : Env := e7.insert 23 (.bool (decide (v = 1844674407370955161)))
          have heq_eval : Total.eq.run stdNum.tab.types 8 2 (opnd W.toFixed stdNum.tab e7 (.val 7))
              (opnd W.toFixed stdNum.tab e7 (.int 1844674407370955161 (some 2))) =
              .bool (decide (v = 1844674407370955161)) := by
            show Val.bool ((e7.val 7).same (.int 1844674407370955161)) = _
            simp [e7, env_val_insert, he4_6_7]
            by_cases h : v = 1844674407370955161 <;> simp [h, Val.same, Val.toInt] <;> omega
          simp only [Frame.after, Env.set, opnd, List.getD_cons_zero, Option.getD_some]
          rw [show Total.eq.run stdNum.tab.types 8 2 (Env.val e7 7) ((stdNum.tab.types.key 2).val 1844674407370955161) = .bool (decide (v = 1844674407370955161)) from heq_eval]
          change Must W stdNum _ ⟨⟨2, 10, 1, e10, [], d⟩ :: rest, m⟩
          have hstep9 : ∀ (e9 : Env),
              e9.val 0 = .fat ptr (BitVec.ofNat 64 bs.length) →
              e9.val 5 = .int (bs.length : Int) →
              e9.val 6 = .int (i : Int) →
              e9.val 7 = .int (v : Int) →
              e9.val 13 = .int ((bs[i].toNat - 48 : Nat) : Int) →
              v * 10 + (bs[i].toNat - 48) < 2 ^ 64 →
              Must W stdNum (Back W stdNum rest d fun r m' =>
                r = some (optVal (parseDigitsAux (v * 10 + (bs[i].toNat - 48)) (bs.drop (i + 1)))) ∧ m' = m)
                ⟨⟨2, 9, 0, e9, [], d⟩ :: rest, m⟩ := by
            intro e9 g0 g5 g6 g7 g13 hov
            let nxt := v * 10 + (bs[i].toNat - 48)
            refine .one (Step.total_ok (o := .mulWrap) (t := 2) (a1 := .val 7) (a2 := .int 10 (some 2))
              (i := ⟨some 20, .total .mulWrap, some 2, [.val 7, .int 10 (some 2)], [some 2, some 2], none⟩)
              hb9 rfl rfl rfl rfl rfl) ?_
            have hmul_eval : Total.mulWrap.run stdNum.tab.types 2 2 (opnd W.toFixed stdNum.tab e9 (.val 7))
                (opnd W.toFixed stdNum.tab e9 (.int 10 (some 2))) = .int ((v * 10 : Nat) : Int) := by
              show Key.val (.int false .w64) ((IT.mk false 64).wrap ((Env.val e9 7).toInt * (IT.mk false 64).wrap 10)) = _
              rw [g7, show (IT.mk false 64).wrap (10 : Int) = 10 from wrap_u64_nat 10 (by decide)]
              have hv10 : v * 10 < 2 ^ 64 := by dsimp [nxt] at hov; omega
              rw [show (Val.int (v : Int)).toInt * 10 = ((v * 10 : Nat) : Int) by
                simp [Val.toInt, Int.natCast_mul]]
              rw [wrap_u64_nat (v * 10) hv10, key_val_u64_nat (v * 10) hv10]
            simp only [Frame.after, Env.set, opnd, List.getD_cons_zero, Option.getD_some]
            rw [show Total.mulWrap.run stdNum.tab.types 2 2 (Env.val e9 7) ((stdNum.tab.types.key 2).val 10) = .int ((v * 10 : Nat) : Int) from hmul_eval]
            let e9_1 : Env := e9.insert 20 (.int ((v * 10 : Nat) : Int))
            change Must W stdNum _ ⟨⟨2, 9, 1, e9_1, [], d⟩ :: rest, m⟩
            refine .one (Step.total_ok (o := .addWrap) (t := 2) (a1 := .val 20) (a2 := .val 13)
              (i := ⟨some 21, .total .addWrap, some 2, [.val 20, .val 13], [some 2, some 2], none⟩)
              hb9 rfl rfl rfl rfl rfl) ?_
            have hadd_eval : Total.addWrap.run stdNum.tab.types 2 2 (opnd W.toFixed stdNum.tab e9_1 (.val 20))
                (opnd W.toFixed stdNum.tab e9_1 (.val 13)) = .int (nxt : Int) := by
              show Key.val (.int false .w64) ((IT.mk false 64).wrap ((Env.val e9_1 20).toInt + (Env.val e9_1 13).toInt)) = _
              have h20 : Env.val e9_1 20 = .int ((v * 10 : Nat) : Int) := env_val_insert_self _ _ _
              have h13 : Env.val e9_1 13 = .int ((bs[i].toNat - 48 : Nat) : Int) := by
                rw [env_val_insert_ne _ (by decide), g13]
              rw [h20, h13, show (Val.int ((v * 10 : Nat) : Int)).toInt + (Val.int ((bs[i].toNat - 48 : Nat) : Int)).toInt = (nxt : Int) by
                simp [Val.toInt, nxt, Int.natCast_add]]
              rw [wrap_u64_nat nxt hov, key_val_u64_nat nxt hov]
            simp only [Frame.after, Env.set, opnd, List.getD_cons_zero, Option.getD_some]
            rw [show Total.addWrap.run stdNum.tab.types 2 2 (Env.val e9_1 20) (Env.val e9_1 13) = .int (nxt : Int) from hadd_eval]
            let e9_2 : Env := e9_1.insert 21 (.int (nxt : Int))
            change Must W stdNum _ ⟨⟨2, 9, 2, e9_2, [], d⟩ :: rest, m⟩
            refine .one (Step.total_ok (o := .addWrap) (t := 7) (a1 := .val 6) (a2 := .int 1 (some 7))
              (i := ⟨some 22, .total .addWrap, some 7, [.val 6, .int 1 (some 7)], [some 7, some 7], none⟩)
              hb9 rfl rfl rfl rfl rfl) ?_
            have hinc_eval : Total.addWrap.run stdNum.tab.types 7 7 (opnd W.toFixed stdNum.tab e9_2 (.val 6))
                (opnd W.toFixed stdNum.tab e9_2 (.int 1 (some 7))) = .int ((i + 1 : Nat) : Int) := by
              show Key.val (.int false .size) ((IT.mk false 64).wrap ((Env.val e9_2 6).toInt + (IT.mk false 64).wrap 1)) = _
              have h6 : Env.val e9_2 6 = .int (i : Int) := by
                simp [e9_2, e9_1, env_val_insert, g6]
              rw [h6, show (IT.mk false 64).wrap (1 : Int) = 1 from wrap_u64_nat 1 (by decide)]
              have hi1 : i + 1 < 2 ^ 64 := by omega
              rw [show (Val.int (i : Int)).toInt + 1 = ((i + 1 : Nat) : Int) by
                simp [Val.toInt, Int.natCast_add]]
              rw [wrap_u64_nat (i + 1) hi1, key_val_usize_nat (i + 1) hi1]
            simp only [Frame.after, Env.set, opnd, List.getD_cons_zero, Option.getD_some]
            rw [show Total.addWrap.run stdNum.tab.types 7 7 (Env.val e9_2 6) ((stdNum.tab.types.key 7).val 1) = .int ((i + 1 : Nat) : Int) from hinc_eval]
            let e9_3 : Env := e9_2.insert 22 (.int ((i + 1 : Nat) : Int))
            change Must W stdNum _ ⟨⟨2, 9, 3, e9_3, [], d⟩ :: rest, m⟩
            refine .one (Step.br_ok (bt := bAt stdNum.std.num.digits_u64 3) hb9 rfl rfl hb3) ?_
            have h21 : e9_3.val 21 = .int (nxt : Int) := by
              simp [e9_3, e9_2, env_val_insert]
            have h22 : e9_3.val 22 = .int ((i + 1 : Nat) : Int) := env_val_insert_self _ _ _
            have h0' : e9_3.val 0 = .fat ptr (BitVec.ofNat 64 bs.length) := by
              simp [e9_3, e9_2, e9_1, env_val_insert, g0]
            have h5' : e9_3.val 5 = .int (bs.length : Int) := by
              simp [e9_3, e9_2, e9_1, env_val_insert, g5]
            have heq_bind : Ir.bind (bAt stdNum.std.num.digits_u64 3).params
                [opnd W.toFixed stdNum.tab e9_3 (.val 22), opnd W.toFixed stdNum.tab e9_3 (.val 21)] e9_3 =
                (e9_3.insert 6 (.int ((i + 1 : Nat) : Int))).insert 7 (.int (nxt : Int)) := by
              show (e9_3.insert 6 (e9_3.val 22)).insert 7 (e9_3.val 21) = _
              rw [h22, h21]
            change Must W stdNum _ ⟨⟨2, 3, 0, Ir.bind (bAt stdNum.std.num.digits_u64 3).params
              [opnd W.toFixed stdNum.tab e9_3 (.val 22), opnd W.toFixed stdNum.tab e9_3 (.val 21)] e9_3, [], d⟩ :: rest, m⟩
            rw [heq_bind]
            exact ih (bs.length - (i + 1)) (by omega) e9_3 h0' h5' (i + 1) nxt (by omega) hov rfl
          by_cases heq : v = 1844674407370955161
          · have hc12 : (opnd W.toFixed stdNum.tab e10 (.val 23)).isTrue = true := by
              show (Env.val e10 23).isTrue = true; simp [e10, env_val_insert, heq, Val.isTrue]
            refine .one (Step.cbr_ok (bt := bAt stdNum.std.num.digits_u64 12) hb10 rfl rfl (by rw [hc12]; exact hb12)) ?_
            rw [hc12]
            simp only [ite_true]
            change Must W stdNum _ ⟨⟨2, 12, 0, e10, [], d⟩ :: rest, m⟩
            refine .one (Step.total_ok (o := .gt) (t := 8) (a1 := .val 13) (a2 := .int 5 (some 2))
              (i := ⟨some 25, .total .gt, some 8, [.val 13, .int 5 (some 2)], [some 2, some 2], none⟩)
              hb12 rfl rfl rfl rfl rfl) ?_
            have hd5_eval : Total.gt.run stdNum.tab.types 8 2 (opnd W.toFixed stdNum.tab e10 (.val 13))
                (opnd W.toFixed stdNum.tab e10 (.int 5 (some 2))) =
                .bool (decide (bs[i].toNat - 48 > 5)) := by
              show Key.val .bool (if 5 < (e10.val 13).toInt then 1 else 0) = _
              simp [e10, e7, env_val_insert, he4_6_13, hdeq]
              by_cases h : bs[i].toNat - 48 > 5 <;> simp [h, Key.val, Val.toInt] <;> omega
            simp only [Frame.after, Env.set, opnd, List.getD_cons_zero, Option.getD_some]
            rw [show Total.gt.run stdNum.tab.types 8 2 (Env.val e10 13) ((stdNum.tab.types.key 2).val 5) = .bool (decide (bs[i].toNat - 48 > 5)) from hd5_eval]
            let e12 : Env := e10.insert 25 (.bool (decide (bs[i].toNat - 48 > 5)))
            change Must W stdNum _ ⟨⟨2, 12, 1, e12, [], d⟩ :: rest, m⟩
            refine .one (Step.br_ok (bt := bAt stdNum.std.num.digits_u64 13) hb12 rfl rfl hb13) ?_
            have hbind13_all : ∀ e : Env, Ir.bind (bAt stdNum.std.num.digits_u64 13).params
                [opnd W.toFixed stdNum.tab e (.val 25)] e = e.insert 26 (Env.val e 25) := fun _ => rfl
            have hbind11_all : ∀ e : Env, Ir.bind (bAt stdNum.std.num.digits_u64 11).params
                [opnd W.toFixed stdNum.tab e (.val 26)] e = e.insert 24 (Env.val e 26) := fun _ => rfl
            simp only [List.map_cons, List.map_nil]
            rw [hbind13_all e12, show Env.val e12 25 = .bool (decide (bs[i].toNat - 48 > 5)) from env_val_insert_self _ _ _]
            let e13 : Env := e12.insert 26 (.bool (decide (bs[i].toNat - 48 > 5)))
            change Must W stdNum _ ⟨⟨2, 13, 0, e13, [], d⟩ :: rest, m⟩
            refine .one (Step.br_ok (bt := bAt stdNum.std.num.digits_u64 11) hb13 rfl rfl hb11) ?_
            simp only [List.map_cons, List.map_nil]
            rw [hbind11_all e13, show Env.val e13 26 = .bool (decide (bs[i].toNat - 48 > 5)) from env_val_insert_self _ _ _]
            let e11 : Env := e13.insert 24 (.bool (decide (bs[i].toNat - 48 > 5)))
            change Must W stdNum _ ⟨⟨2, 11, 0, e11, [], d⟩ :: rest, m⟩
            by_cases hd5 : bs[i].toNat - 48 > 5
            · have hnov : ¬(v * 10 + (bs[i].toNat - 48) < 2 ^ 64) :=
                (u64_add_mul_spec v (bs[i].toNat - 48) hv hd9).mp (.inr ⟨heq, hd5⟩)
              rw [ite_eq_right hnov]
              have hc8 : (opnd W.toFixed stdNum.tab e11 (.val 24)).isTrue = true := by
                show (Env.val e11 24).isTrue = true; simp [e11, env_val_insert, hd5, Val.isTrue]
              refine .one (Step.cbr_ok (bt := bAt stdNum.std.num.digits_u64 8) hb11 rfl rfl (by rw [hc8]; exact hb8)) ?_
              rw [hc8]
              simp only [ite_true]
              change Must W stdNum _ ⟨⟨2, 8, 0, e11, [], d⟩ :: rest, m⟩
              refine .one (Step.enumMake_ok (i := ⟨some 19, .enumMake 0, some 3, [], [], none⟩) hb8 rfl rfl) ?_
              refine Must.back_ret hb8 rfl rfl rfl ?_
              exact ⟨by show some (Env.val (e11.insert 19 (.enm 0 [])) 19) = _; simp [env_val_insert]; rfl, close_nil m⟩
            · have hov : v * 10 + (bs[i].toNat - 48) < 2 ^ 64 := by omega
              rw [ite_eq_left hov]
              have hc9 : (opnd W.toFixed stdNum.tab e11 (.val 24)).isTrue = false := by
                show (Env.val e11 24).isTrue = false; simp [e11, env_val_insert, hd5, Val.isTrue]
              refine .one (Step.cbr_ok (bt := bAt stdNum.std.num.digits_u64 9) hb11 rfl rfl (by rw [hc9]; exact hb9)) ?_
              rw [hc9]
              exact hstep9 e11
                (by simp [e11, e13, e12, e10, e7, env_val_insert, he4_6_0])
                (by simp [e11, e13, e12, e10, e7, env_val_insert, he4_6_5])
                (by simp [e11, e13, e12, e10, e7, env_val_insert, he4_6_6])
                (by simp [e11, e13, e12, e10, e7, env_val_insert, he4_6_7])
                (by simp [e11, e13, e12, e10, e7, env_val_insert, he4_6_13, hdeq])
                hov
          · have hov : v * 10 + (bs[i].toNat - 48) < 2 ^ 64 := by omega
            rw [ite_eq_left hov]
            have hc13 : (opnd W.toFixed stdNum.tab e10 (.val 23)).isTrue = false := by
              show (Env.val e10 23).isTrue = false; simp [e10, env_val_insert, heq, Val.isTrue]
            refine .one (Step.cbr_ok (bt := bAt stdNum.std.num.digits_u64 13) hb10 rfl rfl (by rw [hc13]; exact hb13)) ?_
            rw [hc13]
            let e13 : Env := e10.insert 26 (.bool false)
            change Must W stdNum _ ⟨⟨2, 13, 0, e13, [], d⟩ :: rest, m⟩
            refine .one (Step.br_ok (bt := bAt stdNum.std.num.digits_u64 11) hb13 rfl rfl hb11) ?_
            have hbind11_all : ∀ e : Env, Ir.bind (bAt stdNum.std.num.digits_u64 11).params
                [opnd W.toFixed stdNum.tab e (.val 26)] e = e.insert 24 (Env.val e 26) := fun _ => rfl
            simp only [List.map_cons, List.map_nil]
            rw [hbind11_all e13, show Env.val e13 26 = .bool false from env_val_insert_self _ _ _]
            let e11 : Env := e13.insert 24 (.bool false)
            change Must W stdNum _ ⟨⟨2, 11, 0, e11, [], d⟩ :: rest, m⟩
            have hc9 : (opnd W.toFixed stdNum.tab e11 (.val 24)).isTrue = false := by
              show (Env.val e11 24).isTrue = false; simp [e11, env_val_insert, Val.isTrue]
            refine .one (Step.cbr_ok (bt := bAt stdNum.std.num.digits_u64 9) hb11 rfl rfl (by rw [hc9]; exact hb9)) ?_
            rw [hc9]
            exact hstep9 e11
              (by simp [e11, e13, e10, e7, env_val_insert, he4_6_0])
              (by simp [e11, e13, e10, e7, env_val_insert, he4_6_5])
              (by simp [e11, e13, e10, e7, env_val_insert, he4_6_6])
              (by simp [e11, e13, e10, e7, env_val_insert, he4_6_7])
              (by simp [e11, e13, e10, e7, env_val_insert, he4_6_13, hdeq])
              hov
      · have hgt9 : dv > 9 := hd_prop.1.mpr (by simp [hdig])
        have hc6 : (opnd W.toFixed stdNum.tab e4_6 (.val 14)).isTrue = true := by
          show (Env.val e4_6 14).isTrue = true; simp [e4_6, env_val_insert, hgt9, Val.isTrue]
        refine .one (Step.cbr_ok (bt := bAt stdNum.std.num.digits_u64 6) hb4 rfl rfl (by rw [hc6]; exact hb6)) ?_
        rw [hc6]
        simp only [ite_true, parseDigitsAux, hdig, Bool.not_false]
        change Must W stdNum _ ⟨⟨2, 6, 0, e4_6, [], d⟩ :: rest, m⟩
        refine .one (Step.enumMake_ok (i := ⟨some 17, .enumMake 0, some 3, [], [], none⟩) hb6 rfl rfl) ?_
        refine Must.back_ret hb6 rfl rfl rfl ?_
        exact ⟨by show some (Env.val (e4_6.insert 17 (.enm 0 [])) 17) = _; simp [env_val_insert]; rfl, close_nil m⟩
    · have hieq : i = bs.length := by omega
      subst hieq
      have hc_done : (opnd W.toFixed stdNum.tab e3a (.val 8)).isTrue = false := by
        show (Env.val e3a 8).isTrue = false; simp [e3a, env_val_insert, Val.isTrue]
      refine .one (Step.cbr_ok (bt := bAt stdNum.std.num.digits_u64 5) hb3 rfl rfl (by rw [hc_done]; exact hb5)) ?_
      rw [hc_done]
      simp only [List.drop_length, parseDigitsAux]
      let e5 : Env := e3a.insert 15 (.int (v : Int))
      have hbind5 : Ir.bind (bAt stdNum.std.num.digits_u64 5).params [opnd W.toFixed stdNum.tab e3a (.val 7)] e3a = e5 := by
        show e3a.insert 15 (Env.val e3a 7) = e3a.insert 15 (.int (v : Int))
        have : Env.val e3a 7 = .int (v : Int) := by simp [e3a, env_val_insert, hv7]
        rw [this]
      simp only [show (if false = true then _ else _) = ({ blk := 5, args := [Opnd.val 7] } : Target) from rfl,
        List.map_cons, List.map_nil, hbind5]
      change Must W stdNum _ ⟨⟨2, 5, 0, e5, [], d⟩ :: rest, m⟩
      refine .one (Step.enumMake_ok (i := ⟨some 16, .enumMake 1, some 3, [.val 15], [some 2], none⟩) hb5 rfl rfl) ?_
      refine Must.back_ret hb5 rfl rfl rfl ?_
      have htof : (UInt64.ofNat v).toNat = v := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hv
      refine ⟨?_, close_nil m⟩
      show some (Env.val (e5.insert 16 (.enm 1 [Env.val e5 15])) 16) = some (optVal (some (UInt64.ofNat v)))
      simp [e5, env_val_insert]
      change Val.enm 1 [Val.int (v : Int)] = Val.enm 1 [Val.int ((UInt64.ofNat v).toNat : Int)]
      rw [htof]

theorem digits_u64_spec (W : World) (m : Mem) (ptr : Word) (bs : List UInt8)
    (hholds : m.Holds ptr bs) (hfit : ptr.toNat + bs.length ≤ 2 ^ 64) (hlen : bs.length < 2 ^ 64) :
    Spec W stdNum stdNum.at.std.num.digits_u64 [.fat ptr (BitVec.ofNat 64 bs.length), .int 0] m
      fun r m' => r = some (optVal (parseU64Spec bs)) ∧ m' = m := by
  have hb0 := digits_blk 0 (by omega)
  have hb1 := digits_blk 1 (by omega)
  have hb2 := digits_blk 2 (by omega)
  have hb3 := digits_blk 3 (by omega)
  have hroom0 : HasSlotRoom stdNum 2 m := ⟨bAt stdNum.std.num.digits_u64 0, [], hb0, rfl⟩
  refine Spec.of_must_slots hb0 (Nat.le_refl 2) hroom0 fun ws d rs hp rest => ?_
  have hsl : slotLays stdNum.tab.types (bAt stdNum.std.num.digits_u64 0) = [] := rfl
  rw [hsl] at hp
  cases ws with
  | cons _ _ => simp [place] at hp
  | nil =>
    simp only [place, Option.some.injEq] at hp
    subst hp
    let e0 : Env := ((∅ : Env).insert 0 (.fat ptr (BitVec.ofNat 64 bs.length))).insert 1 (.int 0)
    change Must W stdNum _ ⟨⟨2, 0, 0, e0, [], d⟩ :: rest, m⟩
    have he0_0 : e0.val 0 = .fat ptr (BitVec.ofNat 64 bs.length) := by
      simp [e0, env_val_insert]
    have he0_1 : e0.val 1 = .int 0 := env_val_insert_self _ _ _
    have hlen_nat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlen
    refine .one (Step.sliceLen_ok (i := ⟨some 2, .sliceLen, some 7, [.val 0], [some 6], none⟩)
      hb0 rfl rfl rfl he0_0) ?_
    let e0_1 : Env := e0.insert 2 (.int (bs.length : Int))
    rw [hlen_nat]
    change Must W stdNum _ ⟨⟨2, 0, 1, e0_1, [], d⟩ :: rest, m⟩
    refine .one (Step.total_ok (o := .ge) (t := 8) (a1 := .val 1) (a2 := .val 2)
      (i := ⟨some 3, .total .ge, some 8, [.val 1, .val 2], [some 7, some 7], none⟩)
      hb0 rfl rfl rfl rfl rfl) ?_
    have hge_eval : Total.ge.run stdNum.tab.types 8 7 (opnd W.toFixed stdNum.tab e0_1 (.val 1))
        (opnd W.toFixed stdNum.tab e0_1 (.val 2)) = .bool (decide (0 ≥ bs.length)) := by
      have h1 : Env.val e0_1 1 = .int 0 := by simp [e0_1, env_val_insert, he0_1]
      have h2 : Env.val e0_1 2 = .int (bs.length : Int) := by simp [e0_1, env_val_insert]
      change Key.val .bool (if (Env.val e0_1 2).toInt ≤ (Env.val e0_1 1).toInt then 1 else 0) = _
      rw [h1, h2]
      by_cases h : bs.length = 0 <;> simp [h, Key.val, Val.toInt]
    simp only [Frame.after, Env.set, opnd, List.getD_cons_zero, Option.getD_some]
    rw [show Total.ge.run stdNum.tab.types 8 7 (Env.val e0_1 1) (Env.val e0_1 2) = .bool (decide (0 ≥ bs.length)) from hge_eval]
    let e0_2 : Env := e0_1.insert 3 (.bool (decide (0 ≥ bs.length)))
    change Must W stdNum _ ⟨⟨2, 0, 2, e0_2, [], d⟩ :: rest, m⟩
    cases bs with
    | nil =>
      have hc : (opnd W.toFixed stdNum.tab e0_2 (.val 3)).isTrue = true := by
        show (Env.val e0_2 3).isTrue = true; simp [e0_2, env_val_insert, Val.isTrue]
      refine .one (Step.cbr_ok (bt := bAt stdNum.std.num.digits_u64 1) hb0 rfl rfl (by rw [hc]; exact hb1)) ?_
      rw [hc]
      simp only [ite_true]
      change Must W stdNum _ ⟨⟨2, 1, 0, e0_2, [], d⟩ :: rest, m⟩
      refine .one (Step.enumMake_ok (i := ⟨some 4, .enumMake 0, some 3, [], [], none⟩) hb1 rfl rfl) ?_
      refine Must.back_ret hb1 rfl rfl rfl ?_
      exact ⟨by show some (Env.val (e0_2.insert 4 (.enm 0 [])) 4) = _; simp [env_val_insert]; rfl, close_nil m⟩
    | cons b bs' =>
      have hc : (opnd W.toFixed stdNum.tab e0_2 (.val 3)).isTrue = false := by
        show (Env.val e0_2 3).isTrue = false; simp [e0_2, env_val_insert, Val.isTrue]
      refine .one (Step.cbr_ok (bt := bAt stdNum.std.num.digits_u64 2) hb0 rfl rfl (by rw [hc]; exact hb2)) ?_
      rw [hc]
      change Must W stdNum _ ⟨⟨2, 2, 0, e0_2, [], d⟩ :: rest, m⟩
      have he0_2_0 : e0_2.val 0 = .fat ptr (BitVec.ofNat 64 (b :: bs').length) := by
        simp [e0_2, e0_1, env_val_insert, he0_0]
      have he0_2_1 : e0_2.val 1 = .int 0 := by
        simp [e0_2, e0_1, env_val_insert, he0_1]
      refine .one (Step.sliceLen_ok (i := ⟨some 5, .sliceLen, some 7, [.val 0], [some 6], none⟩)
        hb2 rfl rfl rfl he0_2_0) ?_
      let e2 : Env := e0_2.insert 5 (.int ((b :: bs').length : Int))
      simp only [Frame.after, Env.set]
      rw [hlen_nat]
      change Must W stdNum _ ⟨⟨2, 2, 1, e2, [], d⟩ :: rest, m⟩
      refine .one (Step.br_ok (bt := bAt stdNum.std.num.digits_u64 3) hb2 rfl rfl hb3) ?_
      have h2_0 : e2.val 0 = .fat ptr (BitVec.ofNat 64 (b :: bs').length) := by
        simp [e2, env_val_insert, he0_2_0]
      have h2_1 : e2.val 1 = .int 0 := by
        simp [e2, env_val_insert, he0_2_1]
      have h2_5 : e2.val 5 = .int ((b :: bs').length : Int) := env_val_insert_self _ _ _
      have heq_bind : Ir.bind (bAt stdNum.std.num.digits_u64 3).params
          [opnd W.toFixed stdNum.tab e2 (.val 1), opnd W.toFixed stdNum.tab e2 (.int 0 (some 2))] e2 =
          (e2.insert 6 (.int 0)).insert 7 (.int 0) := by
        show (e2.insert 6 (e2.val 1)).insert 7 (Key.val (.int false .w64) ((IT.mk false 64).wrap 0)) = _
        rw [h2_1]; rfl
      change Must W stdNum _ ⟨⟨2, 3, 0, Ir.bind (bAt stdNum.std.num.digits_u64 3).params
        [opnd W.toFixed stdNum.tab e2 (.val 1), opnd W.toFixed stdNum.tab e2 (.int 0 (some 2))] e2, [], d⟩ :: rest, m⟩
      rw [heq_bind]
      simpa [parseU64Spec] using digits_loop W m ptr (b :: bs') d rest hholds hfit hlen e2 h2_0 h2_5 0 0 (by omega) (by omega)

theorem parse_u64_spec (W : World) (m : Mem) (ptr : Word) (bs : List UInt8)
    (hm : m.Ok)
    (hholds : m.Holds ptr bs)
    (hfit : ptr.toNat + bs.length ≤ 2 ^ 64)
    (hlen : bs.length < 2 ^ 64)
    (hroom : HasRoom16 m) :
    Gives W stdNum stdNum.at.std.num.parse_u64
      [.fat ptr (BitVec.ofNat 64 bs.length)] m
      fun r m' => r = some (optVal (parseU64Spec bs)) ∧ Mem.Eqv m' m := by
  refine Spec.gives ?_
  have hroom0 : HasSlotRoom stdNum 0 m := ⟨bAt stdNum.std.num.parse_u64 0, [], parse_u64_blk0, rfl⟩
  refine Spec.of_must_slots parse_u64_blk0 (Nat.le_refl 1) hroom0 fun ws d rs hp rest => ?_
  have hsl : slotLays stdNum.tab.types (bAt stdNum.std.num.parse_u64 0) = [] := rfl
  rw [hsl] at hp
  cases ws with
  | cons _ _ => simp [place] at hp
  | nil =>
    simp only [place, Option.some.injEq] at hp
    subst hp
    let e0 : Env := (∅ : Env).insert 0 (.fat ptr (BitVec.ofNat 64 bs.length))
    change Must W stdNum _ ⟨⟨0, 0, 0, e0, [], d⟩ :: rest, m⟩
    have hargs1 : [opnd W.toFixed stdNum.tab e0 (.val 0)] = [.fat ptr (BitVec.ofNat 64 bs.length)] := by
      show [Env.val e0 0] = _; simp [e0, env_val_insert]
    refine Must.call_spec (i := ⟨some 1, .call 1, some 6, [.val 0], [some 1], some 1⟩)
      parse_u64_blk0 rfl rfl rfl rfl
      (by simp only [List.map_cons, List.map_nil, hargs1]; rfl)
      (by simp only [List.map_cons, List.map_nil, hargs1]; exact str_bytes_spec W m ptr (BitVec.ofNat 64 bs.length) hm hroom) ?_
    rintro v1 m1 ⟨rfl, heq1⟩
    let e1 : Env := e0.insert 1 (.fat ptr (BitVec.ofNat 64 bs.length))
    change Must W stdNum _ ⟨⟨0, 0, 1, e1, [], d⟩ :: rest, m1⟩
    have hholds1 : m1.Holds ptr bs := Holds.of_eqv heq1 hholds
    have hargs2 : [opnd W.toFixed stdNum.tab e1 (.val 1), opnd W.toFixed stdNum.tab e1 (.int 0 (some 7))] =
        [.fat ptr (BitVec.ofNat 64 bs.length), .int 0] := by
      show [Env.val e1 1, Key.val (.int false .size) ((IT.mk false 64).wrap 0)] = _
      simp [e1, env_val_insert]; rfl
    refine Must.call_spec (i := ⟨some 2, .call 2, some 3, [.val 1, .int 0 (some 7)], [some 6, some 7], some 2⟩)
      parse_u64_blk0 rfl rfl rfl rfl
      (by simp only [List.map_cons, List.map_nil, hargs2]; rfl)
      (by simp only [List.map_cons, List.map_nil, hargs2]; exact digits_u64_spec W m1 ptr bs hholds1 hfit hlen) ?_
    rintro v2 m2 ⟨rfl, rfl⟩
    refine Must.back_ret parse_u64_blk0 rfl rfl rfl ?_
    refine ⟨by
      show some (Env.val (e1.insert 2 (optVal (parseU64Spec bs))) 2) = _
      simp [env_val_insert], ?_⟩
    simpa [Frame.after, close_nil] using heq1

theorem parse_u64_spec_witness_42 :
    let ptr := BitVec.ofNat 64 4096
    let bs : List UInt8 := [52, 50]
    let m := (⟨∅, [⟨ptr, 2, .heap⟩], BitVec.ofNat 64 0⟩ : Mem).write ptr (cells bs)
    m.Ok ∧ m.Holds ptr bs ∧ ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64 ∧
      HasRoom16 m ∧ parseU64Spec bs = some (UInt64.ofNat 42) := by
  intro ptr bs m
  have hbase_ok : (⟨∅, [⟨ptr, 2, .heap⟩], BitVec.ofNat 64 0⟩ : Mem).Ok :=
    ⟨by simp, by intro r hr; simp at hr; subst hr; decide, by intro a b hb; simp [Mem.byte] at hb⟩
  have hreach_base : (⟨∅, [⟨ptr, 2, .heap⟩], BitVec.ofNat 64 0⟩ : Mem).reach ptr 2 true = none := by
    simp [Mem.reach, Region.has, ptr]
  refine ⟨Mem.reach_write hbase_ok hreach_base (by simp [bs, cells]), ?_, by decide, by decide, ?_, by decide⟩
  · refine ⟨by unfold Mem.reach; rw [Mem.write_live_eq]; simp [Region.has, ptr, bs], ?_⟩
    intro k b hk
    have hlt : k < 2 := (List.getElem?_eq_some_iff.mp hk).1
    rw [Mem.write_byte_at (by simp [bs, cells]; exact hlt) (by simp [bs, cells])]
    simp only [cells, List.getElem?_map, hk, Option.map_some, Option.join_some]
  · refine ⟨BitVec.ofNat 64 8192, by decide, by decide, by decide, ?_⟩
    simp [m, Mem.write_live_eq, Region.apart, ptr]

theorem parse_u64_spec_witness_empty :
    let ptr := BitVec.ofNat 64 0
    let bs : List UInt8 := []
    let m : Mem := Mem.empty
    m.Ok ∧ m.Holds ptr bs ∧ ptr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64 ∧
      HasRoom16 m ∧ parseU64Spec bs = none := by
  intro ptr bs m
  refine ⟨⟨.nil, by simp [m, Mem.empty], fun a b hb => by simp [m, Mem.empty, Mem.byte] at hb⟩,
    ⟨by simp [Mem.reach, bs], fun k b hk => by simp [bs] at hk⟩,
    by decide, by decide,
    ⟨BitVec.ofNat 64 8192, by decide, by decide, by decide, by simp [m, Mem.empty]⟩,
    rfl⟩

theorem parse_u64_eval_42 (W : World) :
    ∃ c t choose resp fuel m',
      let ptr := BitVec.ofNat 64 4096
      let bs : List UInt8 := [52, 50]
      let m := (⟨∅, [⟨ptr, 2, .heap⟩], BitVec.ofNat 64 0⟩ : Mem).write ptr (cells bs)
      start stdNum c stdNum.at.std.num.parse_u64 [.fat ptr (BitVec.ofNat 64 2)] m = some t ∧
      RespOk W resp ∧
      eval W.toFixed stdNum choose resp fuel t =
        .fin [] (.ret (some (optVal (some (UInt64.ofNat 42)))) m') ∧
      Mem.Eqv m' m := by
  obtain ⟨hm, hholds, hfit, hlen, hroom, hspec⟩ := parse_u64_spec_witness_42
  have hg := parse_u64_spec W _ _ _ hm hholds hfit hlen hroom
  obtain ⟨c, t, v, n, choose, resp, fuel, hst, hok, hev, ⟨rfl, heqv⟩⟩ := Gives.eval_exists hg
  rw [hspec] at hev
  exact ⟨c, t, choose, resp, fuel, n, hst, hok, hev, heqv⟩

open Lean

private def allowedAxioms : List Name := [``propext, ``Quot.sound, ``Classical.choice]

private def checkedRoots : List Name :=
  [`ParseU64.parse_u64_spec, `ParseU64.parse_u64_eval_42,
   `ParseU64.parse_u64_spec_witness_42, `ParseU64.parse_u64_spec_witness_empty,
   `ParseU64.of_str_spec, `ParseU64.str_bytes_spec, `ParseU64.digits_u64_spec]

private structure AuditSeen where
  names : NameSet := {}
  axioms : List Name := []
  hidden : List Name := []

private def isLocalOrPkg (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | none => true
  | some i =>
    match env.header.moduleNames[i.toNat]? with
    | none => false
    | some m =>
      let r := m.getRoot
      r == `Ir || r == `IrCode || r == `StdNum || r == `ParseU64

private def auditFollow (env : Environment) : Nat → List Name → AuditSeen → AuditSeen
  | 0, _, s => { s with hidden := `fuel :: s.hidden }
  | _, [], s => s
  | n + 1, c :: cs, s =>
    if s.names.contains c then auditFollow env n cs s
    else
      let s := { s with names := s.names.insert c }
      match env.find? c with
      | none => auditFollow env n cs { s with hidden := c :: s.hidden }
      | some info =>
        let more := info.getUsedConstantsAsSet.toList
        let s := match info with
          | .axiomInfo _ => { s with axioms := c :: s.axioms }
          | .opaqueInfo _ => if isLocalOrPkg env c then { s with hidden := c :: s.hidden } else s
          | _ => s
        auditFollow env n (more ++ cs) s

run_cmd
  let env ← getEnv
  for nm in checkedRoots do
    match env.find? nm with
    | none => throwError "missing theorem: {nm}"
    | some (.thmInfo _) => pure ()
    | some _ => throwError "not a theorem: {nm}"
  let s := auditFollow env 10000000 checkedRoots {}
  let bad := s.axioms.filter (· ∉ allowedAxioms)
  unless bad.isEmpty do throwError "axioms outside allowed three: {bad}"
  unless s.hidden.isEmpty do throwError "opaque or missing deps: {s.hidden}"
  logInfo m!"ParseU64 audit ok: {checkedRoots.length} theorems, axioms {s.axioms}, 0 opaques"

end ParseU64

import A64Stave.FloatSpec
import IrCode.Trace

set_option autoImplicit false
set_option linter.constructorNameAsVariable false

namespace A64Stave.FloatWorld

open A64Run
open Ir (Key Op Types World)

def rd8 : Ir.Val → BitVec 64
  | .bits bs => BitVec.ofNat 64 (Ir.nat bs)
  | v => BitVec.ofInt 64 v.toInt

def listed (bs : List UInt8) : Ir.Raw := fun i => bs.getD i 0

def out8 (v : BitVec 64) : Ir.Raw := listed (Ir.bytes 8 v.toNat)
def out4 (v : BitVec 32) : Ir.Raw := listed (Ir.bytes 4 v.toNat)
def flag (b : Bool) : Ir.Raw := fun _ => if b then 1 else 0

def ofInt (z : Int) : BitVec 64 := (Arm64.fpFromSigned .f64 z 0#2 false).1

def code (a b : Ir.Val) : BitVec 32 := fcmp64 (rd8 a) (rd8 b)

def two (v : Ir.Val) : Ir.Raw := listed (Ir.bytes 8 (rd8 v).toNat ++ Ir.bytes 8 (rd8 v).toNat)

def pure : Op → List Key → List Ir.Val → Ir.Raw
  | .arith .add, _, [a, b] => out8 (fadd64 (rd8 a) (rd8 b))
  | .arith .sub, _, [a, b] => out8 (fsub64 (rd8 a) (rd8 b))
  | .arith .mul, _, [a, b] => out8 (fmul64 (rd8 a) (rd8 b))
  | .arith .div, _, [a, b] => out8 (fdiv64 (rd8 a) (rd8 b))
  | .arith .neg, _, [a] => out8 (rd8 a ^^^ 0x8000000000000000#64)
  | .flt .abs, _, [a] => out8 (rd8 a &&& 0x7fffffffffffffff#64)
  | .flt .fma, _, [a, b, c] => out8 (fmadd64 (rd8 c) (rd8 a) (rd8 b))
  | .total .lt, _, [a, b] => flag (code a b == 0#32)
  | .total .eq, _, [a, b] => flag (code a b == 1#32)
  | .total .gt, _, [a, b] => flag (code a b == 2#32)
  | .total .le, _, [a, b] => flag (code a b == 0#32 || code a b == 1#32)
  | .total .ge, _, [a, b] => flag (code a b == 2#32 || code a b == 1#32)
  | .total .ne, _, [a, b] => flag (code a b != 1#32)
  | .cast .exact, _, [a] => out8 (ofInt a.toInt)
  | .cast .round, _, [a] => out8 (ofInt a.toInt)
  | .cast .sat, .int true .w32 :: _, [a] => out4 (f64_to_i32 (rd8 a))
  | .cast .sat, .int false .w32 :: _, [a] => out4 (f64_to_u32 (rd8 a))
  | .cast .sat, .int true .w64 :: _, [a] => out8 (f64_to_i64 (rd8 a))
  | .cast .sat, .int false .w64 :: _, [a] => out8 (f64_to_u64 (rd8 a))
  | .lane .vecSplat, _, [a] => two a
  | .lane .vecBitcast, _, [.bits bs] => listed bs
  | .lane .vecExtract, _, [.bits bs, _] => listed bs
  | _, _, _ => fun _ => 0

def world : World where
  fnAddr _ := 0
  fnAt _ := none
  strAddr _ := 0
  staticAddr _ := 0
  table _ := 0
  pure := pure
  trap _ _ _ := none
  other _ _ _ := fun _ => 0
  outside _ _ _ _ _ _ := False
  less h _ := h.elim
  slots h := h.elim
  ok h := h.elim

theorem bytes_length : ∀ (n z : Nat), (Ir.bytes n z).length = n
  | 0, _ => rfl
  | n + 1, z => congrArg (· + 1) (bytes_length n (z / 256))

theorem at_listed (bs rest : List UInt8) : (listed (bs ++ rest)).at 0 bs.length = bs := by
  refine List.ext_getElem (by simp [Ir.Raw.at]) fun i h1 h2 => ?_
  simp only [Ir.Raw.at, listed, List.getElem_map, List.getElem_range, Nat.zero_add]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h2, List.getElem?_eq_getElem h2]
  rfl

theorem at_bytes (n z : Nat) (rest : List UInt8) : (listed (Ir.bytes n z ++ rest)).at 0 n = Ir.bytes n z := by
  have := at_listed (Ir.bytes n z) rest
  rwa [bytes_length] at this

theorem at_two (v : BitVec 64) : (listed (Ir.bytes 8 v.toNat ++ Ir.bytes 8 v.toNat)).at 0 16 = Ir.bytes 8 v.toNat ++ Ir.bytes 8 v.toNat := by
  have := at_listed (Ir.bytes 8 v.toNat ++ Ir.bytes 8 v.toNat) []
  rw [List.append_nil, List.length_append, bytes_length] at this
  exact this

theorem nat8 (v : BitVec 64) : BitVec.ofNat 64 (Ir.nat (Ir.bytes 8 v.toNat)) = v := by
  rw [Ir.Code.nat_bytes]
  refine BitVec.eq_of_toNat_eq ?_
  have := v.isLt
  rw [BitVec.toNat_ofNat]
  omega

theorem nat4 (v : BitVec 32) : BitVec.ofNat 32 (Ir.nat (Ir.bytes 4 v.toNat)) = v := by
  rw [Ir.Code.nat_bytes]
  refine BitVec.eq_of_toNat_eq ?_
  have := v.isLt
  rw [BitVec.toNat_ofNat]
  omega

theorem rd8_F64 (v : BitVec 64) : rd8 (F64 v) = v := nat8 v

theorem dOut_listed (v : BitVec 64) (rest : List UInt8) : dOut (listed (Ir.bytes 8 v.toNat ++ rest)) = v := by
  unfold dOut Ir.Raw.nat
  rw [at_bytes]
  exact nat8 v

theorem dOut_out8 (v : BitVec 64) : dOut (out8 v) = v := by
  have := dOut_listed v []
  rwa [List.append_nil] at this

theorem wOut_out4 (v : BitVec 32) : wOut (out4 v) = v := by
  unfold wOut Ir.Raw.nat
  have := at_bytes 4 v.toNat []
  rw [List.append_nil] at this
  show BitVec.ofNat 32 (Ir.nat ((listed (Ir.bytes 4 v.toNat)).at 0 4)) = v
  rw [this]
  exact nat4 v

theorem bOut_flag (b : Bool) : bOut (flag b) = b := by cases b <;> rfl

theorem ofInt_nat (n : Nat) : ofInt (n : Int) = (Arm64.fpFromUnsigned .f64 n 0#2 false).1 := by
  unfold ofInt Arm64.fpFromSigned Arm64.fpFromUnsigned
  cases n with
  | zero => rfl
  | succ n =>
    have h1 : (((n + 1 : Nat) : Int) == 0) = false := by
      rw [beq_eq_false_iff_ne]; omega
    have h2 : ((n + 1 : Nat) == 0) = false := rfl
    have h3 : ((n + 1 : Nat) : Int) > 0 := by omega
    rw [h1, h2]
    simp only [Bool.false_eq_true, ite_false, h3, ite_true, Int.toNat_natCast]

theorem floats_possible (T : Types) : FloatsOk T world.toFixed where
  add a b := .inl (by show _ = dOut (out8 (fadd64 (rd8 (F64 a)) (rd8 (F64 b)))); rw [dOut_out8, rd8_F64, rd8_F64])
  sub a b := .inl (by show _ = dOut (out8 (fsub64 (rd8 (F64 a)) (rd8 (F64 b)))); rw [dOut_out8, rd8_F64, rd8_F64])
  mul a b := .inl (by show _ = dOut (out8 (fmul64 (rd8 (F64 a)) (rd8 (F64 b)))); rw [dOut_out8, rd8_F64, rd8_F64])
  div a b := .inl (by show _ = dOut (out8 (fdiv64 (rd8 (F64 a)) (rd8 (F64 b)))); rw [dOut_out8, rd8_F64, rd8_F64])
  fma a b c := .inl (by
    show _ = dOut (out8 (fmadd64 (rd8 (F64 c)) (rd8 (F64 a)) (rd8 (F64 b))))
    rw [dOut_out8, rd8_F64, rd8_F64, rd8_F64])
  neg a := by show dOut (out8 (rd8 (F64 a) ^^^ _)) = _; rw [dOut_out8, rd8_F64]
  abs a := by show dOut (out8 (rd8 (F64 a) &&& _)) = _; rw [dOut_out8, rd8_F64]
  lt a b := by show bOut (flag (fcmp64 (rd8 (F64 a)) (rd8 (F64 b)) == 0#32)) = _; rw [bOut_flag, rd8_F64, rd8_F64]
  eq a b := by show bOut (flag (fcmp64 (rd8 (F64 a)) (rd8 (F64 b)) == 1#32)) = _; rw [bOut_flag, rd8_F64, rd8_F64]
  gt a b := by show bOut (flag (fcmp64 (rd8 (F64 a)) (rd8 (F64 b)) == 2#32)) = _; rw [bOut_flag, rd8_F64, rd8_F64]
  le a b := by
    show bOut (flag (fcmp64 (rd8 (F64 a)) (rd8 (F64 b)) == 0#32 || fcmp64 (rd8 (F64 a)) (rd8 (F64 b)) == 1#32)) = _
    rw [bOut_flag, rd8_F64, rd8_F64]
  ge a b := by
    show bOut (flag (fcmp64 (rd8 (F64 a)) (rd8 (F64 b)) == 2#32 || fcmp64 (rd8 (F64 a)) (rd8 (F64 b)) == 1#32)) = _
    rw [bOut_flag, rd8_F64, rd8_F64]
  ne a b := by show bOut (flag (fcmp64 (rd8 (F64 a)) (rd8 (F64 b)) != 1#32)) = _; rw [bOut_flag, rd8_F64, rd8_F64]
  ofI32 a := dOut_out8 _
  ofU32 a := (dOut_out8 _).trans (ofInt_nat _)
  ofI64 a := dOut_out8 _
  ofU64 a := (dOut_out8 _).trans (ofInt_nat _)
  toI32 a := by show wOut (out4 (f64_to_i32 (rd8 (F64 a)))) = _; rw [wOut_out4, rd8_F64]
  toU32 a := by show wOut (out4 (f64_to_u32 (rd8 (F64 a)))) = _; rw [wOut_out4, rd8_F64]
  toI64 a := by show dOut (out8 (f64_to_i64 (rd8 (F64 a)))) = _; rw [dOut_out8, rd8_F64]
  toU64 a := by show dOut (out8 (f64_to_u64 (rd8 (F64 a)))) = _; rw [dOut_out8, rd8_F64]
  bitsTo tf tu _ _ a := by
    show dOut (listed ((listed ((two (F64 a)).at 0 16)).at 0 16)) = a
    unfold two
    rw [rd8_F64, at_two, at_two, dOut_listed]
  bitsOf tf tu _ _ a := by
    have e : rd8 (U a) = a := by
      show BitVec.ofInt 64 (a.toNat : Int) = a
      rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    show dOut (listed ((listed ((two (U a)).at 0 16)).at 0 16)) = a
    unfold two
    rw [e, at_two, at_two, dOut_listed]

end A64Stave.FloatWorld

#print axioms A64Stave.FloatWorld.floats_possible

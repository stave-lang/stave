import A64Stave.FloatSpec
import IrRun.Soft

set_option autoImplicit false

namespace A64Stave.FloatMain

open A64Run

def types : Ir.Types := ⟨#[.float .f64, .int false .w64], #[none, none], #[⟨8, 8, []⟩, ⟨8, 8, []⟩]⟩

def soft (seed : Nat) : Ir.Fixed where
  fnAddr _ := 0
  fnAt _ := none
  strAddr _ := 0
  staticAddr _ := 0
  table _ := 0
  pure := Ir.Soft.pure seed types
  trap := Ir.Soft.trap types
  other _ _ _ := fun _ => 0

def near (x y : BitVec 64) : Nat := if x == y then 0 else if quiet64 x && quiet64 y then 1 else 2
def same {n : Nat} (x y : BitVec n) : Nat := if x == y then 0 else 2
def sameB (x y : Bool) : Nat := if x == y then 0 else 2

abbrev Test := BitVec 64 → BitVec 64 → BitVec 64 → Nat

def ops (F : Ir.Fixed) : List (String × Test) := [
  ("add", fun a b _ => near (fadd64 a b) (iD2 F .add a b)),
  ("sub", fun a b _ => near (fsub64 a b) (iD2 F .sub a b)),
  ("mul", fun a b _ => near (fmul64 a b) (iD2 F .mul a b)),
  ("div", fun a b _ => near (fdiv64 a b) (iD2 F .div a b)),
  ("nmul", fun a b _ => near (fnmul64 a b) (irX F 4 [.x a, .x b])),
  ("fma", fun a b c => near (fmadd64 c a b) (iFma F a b c)),
  ("neg", fun a _ _ => same (iD1 F .neg a) (a ^^^ 0x8000000000000000#64)),
  ("abs", fun a _ _ => same (iD1 F .abs a) (a &&& 0x7fffffffffffffff#64)),
  ("lt", fun a b _ => sameB (iB F .lt a b) (fcmp64 a b == 0#32)),
  ("eq", fun a b _ => sameB (iB F .eq a b) (fcmp64 a b == 1#32)),
  ("gt", fun a b _ => sameB (iB F .gt a b) (fcmp64 a b == 2#32)),
  ("le", fun a b _ => sameB (iB F .le a b) (fcmp64 a b == 0#32 || fcmp64 a b == 1#32)),
  ("ge", fun a b _ => sameB (iB F .ge a b) (fcmp64 a b == 2#32 || fcmp64 a b == 1#32)),
  ("ne", fun a b _ => sameB (iB F .ne a b) (fcmp64 a b != 1#32)),
  ("cmp", fun a b _ => same (irCmp F a b) (fcmp64 a b)),
  ("of_i32", fun a _ _ => same (iOf F .exact (a.setWidth 32).toInt) (f64_of_i32 (a.setWidth 32))),
  ("of_u32", fun a _ _ => same (iOf F .exact ((a.setWidth 32).toNat : Int)) (f64_of_u32 (a.setWidth 32))),
  ("of_i64", fun a _ _ => same (iOf F .round a.toInt) (f64_of_i64 a)),
  ("of_u64", fun a _ _ => same (iOf F .round (a.toNat : Int)) (f64_of_u64 a)),
  ("to_i32", fun a _ _ => same (irW F 0 [.x a]) (f64_to_i32 a)),
  ("to_u32", fun a _ _ => same (irW F 1 [.x a]) (f64_to_u32 a)),
  ("to_i64", fun a _ _ => same (irX F 10 [.x a]) (f64_to_i64 a)),
  ("to_u64", fun a _ _ => same (irX F 11 [.x a]) (f64_to_u64 a)),
  ("to_bits", fun a _ _ => same (toBits F 0 1 a) a),
  ("of_bits", fun a _ _ => same (ofBits F 0 1 a) a)]

def planted (F : Ir.Fixed) : List (String × Test) := [
  ("sub swapped", fun a b _ => near (fsub64 b a) (iD2 F .sub a b)),
  ("fma in two", fun a b c => near (fmadd64 c a b) (iD2 F .add (iD2 F .mul a b) c)),
  ("fma operands", fun a b c => near (fmadd64 a b c) (iFma F a b c)),
  ("not lt for ge", fun a b _ => sameB (!iB F .lt a b) (fcmp64 a b == 2#32 || fcmp64 a b == 1#32)),
  ("nan bits", fun a b _ => same (iD2 F .add a b) (fadd64 a b)),
  ("signed", fun a _ _ => same (irW F 0 [.x a]) (f64_to_u32 a))]

def special : Array (BitVec 64) := #[
  0x0#64, 0x8000000000000000#64, 0x3ff0000000000000#64, 0xbff0000000000000#64, 0x3fe0000000000000#64, 0xbfe0000000000000#64,
  0x3ff8000000000000#64, 0x4000000000000000#64, 0x7ff0000000000000#64, 0xfff0000000000000#64, 0x7ff8000000000000#64,
  0xfff8000000000000#64, 0x7ff8000000000abc#64, 0xfffc000000000123#64, 0x7ff0000000000001#64, 0xfff4000000000007#64,
  0x1#64, 0x8000000000000001#64, 0xfffffffffffff#64, 0x800fffffffffffff#64, 0x10000000000000#64, 0x7fefffffffffffff#64,
  0xffefffffffffffff#64, 0x41e0000000000000#64, 0xc1e0000000000000#64, 0x41dfffffffc00000#64, 0x41dfffffffe00000#64,
  0xc1e0000000100000#64, 0xc1e0000000200000#64, 0x41efffffffe00000#64, 0x41effffffff00000#64, 0x41f0000000000000#64,
  0x43e0000000000000#64, 0xc3e0000000000000#64, 0x43dfffffffffffff#64, 0x43f0000000000000#64, 0x43efffffffffffff#64,
  0xc3e0000000000001#64, 0x4340000000000000#64, 0x4330000000000001#64, 0x3ca0000000000000#64, 0x3cb0000000000000#64,
  0x7fffffffffffffff#64, 0xffffffffffffffff#64, 0x20000000000001#64, 0x20000000000003#64, 0xffffffff#64, 0x80000000#64]

def next (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

def shape (s : UInt64) : BitVec 64 :=
  let r := (next (s * 6364136223846793005 + 1442695040888963407)).toBitVec
  let f := r &&& 0x800fffffffffffff#64
  match s.toNat / 65536 % 8 with
  | 0 => r
  | 1 => special.getD (r.toNat % special.size) 0#64
  | 2 => f ||| (BitVec.ofNat 64 (1016 + r.toNat / 2 ^ 53 % 16) <<< 52)
  | 3 => f ||| (BitVec.ofNat 64 (1023 + r.toNat / 2 ^ 53 % 70) <<< 52)
  | 4 => f ||| (BitVec.ofNat 64 (r.toNat / 2 ^ 53 % 60) <<< 52)
  | 5 => r &&& 0xfff0000000000007#64
  | 6 => f64_of_i64 (r.sshiftRight (r.toNat % 60))
  | _ => fadd64 (f64_of_i32 (r.setWidth 32)) 0x3fe0000000000000#64

structure Tally where
  name : String
  run : Test
  eq : Nat := 0
  nan : Nat := 0
  bad : Nat := 0
  first : String := ""

def Tally.add (t : Tally) (a b c : BitVec 64) : Tally :=
  match t.run a b c with
  | 0 => { t with eq := t.eq + 1 }
  | 1 => { t with nan := t.nan + 1 }
  | _ => { t with bad := t.bad + 1, first := if t.bad == 0 then s!"{a.toHex} {b.toHex} {c.toHex}" else t.first }

end A64Stave.FloatMain

open A64Stave.FloatMain in
def main (argv : List String) : IO UInt32 := do
  let n := ((argv.head?.bind String.toNat?)).getD 100000
  let seed := ((argv.tail.head?.bind String.toNat?)).getD 1
  let mut ts : Array Tally := #[]
  for (w, l) in [("", ops (soft 0)), ("dyed ", ops (soft 0x9e3779b97f4a7c15)), ("planted ", planted (soft 0))] do
    for (name, run) in l do ts := ts.push { name := w ++ name, run }
  let mut s : UInt64 := UInt64.ofNat (seed * 2 + 1) * 0x9e3779b97f4a7c15
  for a in special do
    for b in special do
      s := next s
      let c := shape s
      ts := ts.map (·.add a b c)
  for _ in [0:n] do
    s := next s
    let a := shape s
    s := next s
    let b := shape s
    s := next s
    let c := if s.toNat % 4 == 0 then A64Run.fnmul64 a b else shape s
    ts := ts.map (·.add a b c)
  let mut wrong := false
  for t in ts do
    IO.println s!"{t.name}: equal {t.eq}, both a quiet NaN {t.nan}, different {t.bad} {t.first}"
    if t.name.startsWith "planted" then wrong := wrong || t.bad == 0
    else wrong := wrong || t.bad != 0
  return if wrong then 1 else 0

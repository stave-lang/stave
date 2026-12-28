import A64Run.Lift

set_option autoImplicit false

namespace A64Run

def hexDigits? (s : String) : Option Nat :=
  if s.isEmpty then none
  else s.foldl (fun n c => n.bind fun n =>
    if c.isDigit then some (n * 16 + (c.toNat - 48))
    else if 'a' ≤ c && c ≤ 'f' then some (n * 16 + (c.toNat - 87)) else none) (some 0)

def regIn? (s : String) : Option (BitVec 5) := (s.toNat?.filter (· < 32)).map (BitVec.ofNat 5)

def dataSlot? (s : String) : Option Slot :=
  match s.splitOn ":" with
  | ["%page", rd, k] => (regIn? rd).bind fun rd => k.toNat?.map fun k => .page rd k
  | ["%ldrd", rt, rn, k] => (regIn? rt).bind fun rt => (regIn? rn).bind fun rn => k.toNat?.map fun k => .loadD rt rn k
  | _ => none

def isDatum (s : String) : Bool := s.startsWith "="

def dataOf (raw : List String) : List (BitVec 64) :=
  (raw.filter isDatum).map fun s => BitVec.ofNat 64 ((hexDigits? (s.drop 1).toString).getD 0)

end A64Run

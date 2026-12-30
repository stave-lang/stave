import A64Run.Lift

set_option autoImplicit false

namespace A64Run

open A64

def hexDigits? (s : String) : Option Nat :=
  if s.isEmpty then none
  else s.foldl (fun n c => n.bind fun n =>
    if c.isDigit then some (n * 16 + (c.toNat - 48))
    else if 'a' ≤ c && c ≤ 'f' then some (n * 16 + (c.toNat - 87))
    else if 'A' ≤ c && c ≤ 'F' then some (n * 16 + (c.toNat - 55)) else none) (some 0)

def hexNib? (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

def hexBytesList? : List Char → Option (List (BitVec 8))
  | [] => some []
  | c1 :: c2 :: t =>
    (hexNib? c1).bind fun hi => (hexNib? c2).bind fun lo =>
      (hexBytesList? t).map fun rest => BitVec.ofNat 8 (hi * 16 + lo) :: rest
  | [_] => none

def hexBytes? (s : String) : Option (List (BitVec 8)) :=
  hexBytesList? s.toList

def regIn? (s : String) : Option (BitVec 5) := (s.toNat?.filter (· < 32)).map (BitVec.ofNat 5)

def loMem? : String → Option LoMem
  | "b" => some (.ldr .b false .w)
  | "h" => some (.ldr .h false .w)
  | "w" => some (.ldr .w false .w)
  | "x" => some (.ldr .x false .x)
  | "sbw" => some (.ldr .b true .w)
  | "sbx" => some (.ldr .b true .x)
  | "shw" => some (.ldr .h true .w)
  | "shx" => some (.ldr .h true .x)
  | "swx" => some (.ldr .w true .x)
  | "d" => some .fldr
  | "sb" => some (.str .b .w)
  | "sh" => some (.str .h .w)
  | "sw" => some (.str .w .w)
  | "sd" => some (.str .x .x)
  | "sf" => some .fstr
  | _ => none

def runs? (s : String) : Option (List Nat) :=
  (s.splitOn ",").foldlM (fun out p => match p.splitOn "x" with
    | [e] => e.toNat?.map fun e => out ++ [e]
    | [e, n] => e.toNat?.bind fun e => (n.toNat?.filter (· < 65536)).map fun n => out ++ List.replicate n e
    | _ => none) []

def tabWidth? : String → Option (MemWidth × Bool)
  | "b" => some (.b, false)
  | "h" => some (.h, false)
  | "w" => some (.w, false)
  | "x" => some (.x, false)
  | "r" => some (.w, true)
  | _ => none

def dataSlot? (s : String) : Option Slot :=
  match s.splitOn ":" with
  | ["%page", rd, k] => (regIn? rd).bind fun rd => k.toNat?.map fun k => .page rd k
  | ["%ldrd", rt, rn, k] => (regIn? rt).bind fun rt => (regIn? rn).bind fun rn => k.toNat?.map fun k => .loadD rt rn k
  | ["%ldrq", rt, rn, k] => (regIn? rt).bind fun rt => (regIn? rn).bind fun rn => k.toNat?.map fun k => .loadQ rt rn k
  | ["%tail", k] => k.toNat?.map .tail
  | ["%addlo", rd, rn, k] => (regIn? rd).bind fun rd => (regIn? rn).bind fun rn => k.toNat?.map fun k => .addLo rd rn k
  | ["%tablo", rd, rn, k, w, es] => (regIn? rd).bind fun rd => (regIn? rn).bind fun rn => k.toNat?.bind fun k =>
      (tabWidth? w).bind fun (mw, rel) => (runs? es).map fun es => .tabLo rd rn k mw rel es
  | ["%tls", hi, rd, rn, k] => (regIn? rd).bind fun rd => (regIn? rn).bind fun rn => k.toNat?.map fun k => .tls (hi == "1") rd rn k
  | ["%gotlo", rt, rn, g, k] => (regIn? rt).bind fun rt => (regIn? rn).bind fun rn => g.toNat?.bind fun g => k.toNat?.map fun k => .gotLo rt rn g k
  | ["%adr", rd, k] => (regIn? rd).bind fun rd => k.toNat?.map fun k => .adrAt rd k
  | ["%memlo", kind, rt, rn, k] => (loMem? kind).bind fun op => (regIn? rt).bind fun rt => (regIn? rn).bind fun rn => k.toNat?.map fun k => .memLo op rt rn k
  | ["%lit", kind, rt, k] => (loMem? kind).bind fun op => (regIn? rt).bind fun rt => k.toNat?.map fun k => .litAt op rt k
  | _ => none

def isDatum (s : String) : Bool := s.startsWith "=" && !s.contains ':'

def isBlob (s : String) : Bool := s.startsWith "*"

def isRMap (s : String) : Bool := s.startsWith "@" && s.contains ':'

def isEdge (s : String) : Bool := s.startsWith "&"

def isMeta (s : String) : Bool := isDatum s || isBlob s || isRMap s || isEdge s

def dataOf (raw : List String) : List (BitVec 64) :=
  (raw.filter fun s => isDatum s && !s.contains ':').map fun s => BitVec.ofNat 64 ((hexDigits? (s.drop 1).toString).getD 0)

def blobsOf (raw : List String) : List (List (BitVec 8)) :=
  (raw.filter isBlob).map fun s => (hexBytes? (s.drop 1).toString).getD []

def rmapOf (raw : List String) : List (Nat × Nat × Nat) :=
  (raw.filter isRMap).filterMap fun s =>
    match ((s.drop 1).toString).splitOn ":" with
    | [k, b, off] => k.toNat?.bind fun k => b.toNat?.bind fun b => off.toNat?.map fun off => (k, b, off)
    | _ => none

end A64Run

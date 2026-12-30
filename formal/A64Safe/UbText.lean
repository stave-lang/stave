import A64Safe.UbReq

set_option autoImplicit false

namespace A64Safe.Ub.Text

open A64 A64Run A64Safe.Ub A64Safe.Ub.Find A64Safe.Ub.Task

def int (k : Int) : String := if k < 0 then s!"({k})" else s!"{k}"

def root : Root → String
  | .num => ".num"
  | .sp => ".sp"
  | .dat k => s!"(.dat {k})"

def av (a : AV) : String :=
  if a = top then "T" else if a = atR a.root then s!"atR {root a.root}" else if a = lit a.lo ∧ a.root = .num then s!"lit {int a.lo}"
  else s!"⟨{root a.root}, {int a.lo}, {int a.hi}, {a.m}, {int a.r}⟩"

def wd : Width → String | .w => ".w" | .x => ".x"
def mw : MemWidth → String | .b => ".b" | .h => ".h" | .w => ".w" | .x => ".x"
def opt {α : Type} (f : α → String) : Option α → String | none => "none" | some a => s!"(some {f a})"
def list {α : Type} (f : α → String) (l : List α) : String := "[" ++ ", ".intercalate (l.map f) ++ "]"

def cmp (c : Cmp) : String :=
  s!"⟨{wd c.w}, {c.log}, {av c.a}, {av c.b}, {opt toString c.ra}, {opt toString c.rb}, {opt int c.ca}, {opt int c.cb}, {opt toString c.rz}⟩"

def cellT (c : Ub.Cell) : String := s!"⟨{int c.off}, {mw c.mw}, {av c.v}⟩"

def stT (A : St) : String :=
  let l := (List.range 31).map fun r => at_ A.x r
  s!"\{ x := {list av l}, sp := {av A.sp}, cells := {list cellT A.cells}, cp := {list (fun (r, o) => s!"({r}, {int o})") A.cp}, fl := {opt cmp A.fl} }"

def bv (n : Nat) (v : BitVec n) : String := s!"{v.toNat}#{n}"

def loT : LoMem → String
  | .ldr m s w => s!"(.ldr {mw m} {s} {wd w})"
  | .str m w => s!"(.str {mw m} {wd w})"
  | .fldr => ".fldr"
  | .fstr => ".fstr"

def slot : Slot → String
  | .word w => s!".word 0x{String.ofList (Nat.toDigits 16 w.toNat)}"
  | .call k => s!".call {k}"
  | .page rd k => s!".page {rd.toNat} {k}"
  | .loadD a b k => s!".loadD {a.toNat} {b.toNat} {k}"
  | .loadQ a b k => s!".loadQ {a.toNat} {b.toNat} {k}"
  | .tail k => s!".tail {k}"
  | .addLo a b k => s!".addLo {a.toNat} {b.toNat} {k}"
  | .adrAt a k => s!".adrAt {a.toNat} {k}"
  | .tls hi a b k => s!".tls {hi} {a.toNat} {b.toNat} {k}"
  | .memLo op a b k => s!".memLo {loT op} {a.toNat} {b.toNat} {k}"
  | .litAt op a k => s!".litAt {loT op} {a.toNat} {k}"
  | .gotLo a b g k => s!".gotLo {a.toNat} {b.toNat} {g} {k}"
  | .tabLo .. => ".tabLo"

def cfg (c : Cfg) : String :=
  s!"\{ code := {list slot c.code}\n    D := {c.D}, al := {list (fun (a, b, d) => s!"({a}, {b}, {d})") c.al}, ptrs := {c.ptrs}, far := {c.far}, loads := {list (fun (a, b, d) => s!"({a}, {b}, {d})") c.loads}\n    keep := {list (fun (a, k) => s!"({a}, {int k})") c.keep}, gone := {c.gone}, news := {c.news}, ents := {c.ents} }"

def clean (s : String) : String := s.map fun ch => if ch.isAlphanum || ch == '_' then ch else '_'

def head : String :=
  "import A64Safe.UbDrop\n\nset_option autoImplicit false\nset_option linter.unusedVariables false\nset_option maxRecDepth 100000\n\nopen A64 A64Run A64Safe A64Safe.Ub\n\n"

end A64Safe.Ub.Text

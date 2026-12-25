import IrRun.Setup
set_option autoImplicit false

namespace Ir

def dumpArray {α : Type} [Repr α] (name type : String) (l : List α) : String :=
  s!"def {name} : Array {type} := #[\n" ++ ",\n".intercalate (l.map fun x => "  " ++ (reprStr x).replace "\n" " ") ++ "]\n\n"

def dumpBytes (bs : List UInt8) : String :=
  match String.fromUTF8? ⟨bs.toArray⟩ with
  | some s => if s.toList.all (fun c => decide (32 ≤ c.toNat) && decide (c.toNat < 127)) then s!"t {s.quote}" else nums
  | none => nums
where nums := s!"bytes {bs.length} 0x{String.ofList (Nat.toDigits 16 (nat bs))}"

def dumpRef (r : Ref) : String :=
  let to := match r.target with | .inl s => s!".inl {s}" | .inr s => s!".inr {s}"
  s!"⟨{r.off}, {to}, {r.add}⟩"

def Tables.dump (B : Tables) (name : String) : String :=
  let files := (B.sites.toList.map (·.file)).eraseDups
  let paths := (B.sites.toList.map (·.path)).eraseDups
  let site := fun (s : Site) => s!"  ⟨f {(files.idxOf s.file)}, {s.line}, {s.col}, p {(paths.idxOf s.path)}⟩"
  let stat := fun (s : Static) => s!"  ⟨{s.ty}, {s.path.quote}, [" ++ ", ".intercalate (s.data.map fun d => s!"({d.1}, {dumpBytes d.2})") ++
    s!"], [{", ".intercalate (s.refs.map dumpRef)}]⟩"
  "import IrRun.Light\nset_option autoImplicit false\n\nnamespace Ir." ++ name ++ "\n\n" ++
  "def t (s : String) : List UInt8 := s.toList.map fun c => UInt8.ofNat c.toNat\n\n" ++
  dumpArray "keys" "Key" B.types.keys.toList ++ dumpArray "shapes" "(Option Shape)" B.types.shapes.toList ++
  dumpArray "lays" "Lay" B.types.lays.toList ++
  "def files : List (List UInt8) := [" ++ ", ".intercalate (files.map dumpBytes) ++ "]\n\n" ++
  "def paths : List String := [" ++ ", ".intercalate (paths.map String.quote) ++ "]\n\n" ++
  "def f (i : Nat) : List UInt8 := files.getD i []\ndef p (i : Nat) : String := paths.getD i \"\"\n\n" ++
  "def sites : Array Site := #[\n" ++ ",\n".intercalate (B.sites.toList.map site) ++ "]\n\n" ++
  "def strs : Array (List UInt8) := #[\n" ++ ",\n".intercalate (B.strs.toList.map fun s => "  " ++ dumpBytes s) ++ "]\n\n" ++
  "def statics : Array Static := #[\n" ++ ",\n".intercalate (B.statics.toList.map stat) ++ "]\n\n" ++
  s!"def tables : Tables := ⟨{B.target.quote}, {B.release}, ⟨keys, shapes, lays⟩, " ++
  s!"{(reprStr B.decls).replace "\n" " "}, strs, sites, statics, {reprStr B.main}, {reprStr B.init}, {reprStr B.cell}⟩\n\nend Ir.{name}\n"

end Ir

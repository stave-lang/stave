import Ir.Report
set_option autoImplicit false

namespace Ir

def ascii (s : String) : List UInt8 := s.toList.map fun c => UInt8.ofNat c.toNat

namespace Code

def fn (n : FnId) (path : String) (params : List Ty) (ret : Option Ty) (known : Bool) (site : Nat)
    (body : Array Block) : Fn :=
  ⟨⟨⟨[n], false⟩, path, [], params, ret, [], none, none, false, known, false, false, some site, true⟩, [], some body⟩

def made (n : FnId) (path : String) (gargs : List GArg) (params : List Ty) (ret : Option Ty) (known : Bool) (site : Nat)
    (body : Array Block) : Fn :=
  ⟨⟨⟨[n], false⟩, path, gargs, params, ret, [], none, none, false, known, false, false, some site, true⟩, [], some body⟩

def site (file : String) (line col : Nat) (path : String) : Site := ⟨ascii file, line, col, path⟩

end Code
end Ir

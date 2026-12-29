import CveLogic.Base

set_option autoImplicit false

namespace CveLogic.Lane5

def pipeBufFlagCanMerge : UInt32 := 0x10

def pipeBufClearCanMergeMask : UInt32 := 0xffffffef

def cve_2022_0847_vuln_model (x : UInt32 × Bool × Bool) : UInt32 :=
  x.1

def cve_2022_0847_fixed_model (x : UInt32 × Bool × Bool) : UInt32 :=
  if x.2.1 || x.2.2 then x.1 &&& pipeBufClearCanMergeMask else x.1

def cve_2022_0847_pre (_ : UInt32 × Bool × Bool) : Prop :=
  True

def cve_2022_0847_spec (x : UInt32 × Bool × Bool) (res : UInt32) : Prop :=
  (if x.2.1 || x.2.2 then (res &&& pipeBufFlagCanMerge) == 0 else res == x.1) = true

def cve_2018_8611_vuln_model (x : UInt32 × Bool × UInt32 × UInt32) : Bool :=
  x.1 != 0

def cve_2018_8611_fixed_model (x : UInt32 × Bool × UInt32 × UInt32) : Bool :=
  !x.2.1 && x.1 == 1 && x.2.2.1 == x.2.2.2

def cve_2018_8611_pre (_ : UInt32 × Bool × UInt32 × UInt32) : Prop :=
  True

def cve_2018_8611_spec (x : UInt32 × Bool × UInt32 × UInt32) (res : Bool) : Prop :=
  res = true → x.2.1 = false ∧ x.1 = 1 ∧ x.2.2.1 = x.2.2.2

def cve_2018_8405_vuln_model (x : UInt32 × Bool × Bool) : Bool :=
  x.1 == 0 || !x.2.2

def cve_2018_8405_fixed_model (x : UInt32 × Bool × Bool) : Bool :=
  !x.2.2 && x.2.1 && x.1 == 1

def cve_2018_8405_pre (_ : UInt32 × Bool × Bool) : Prop :=
  True

def cve_2018_8405_spec (x : UInt32 × Bool × Bool) (res : Bool) : Prop :=
  res = true → x.2.2 = false ∧ x.2.1 = true ∧ x.1 = 1

def cve_2020_27950_vuln_model (x : UInt64 × UInt64 × Bool) : UInt64 :=
  x.2.1

def cve_2020_27950_fixed_model (x : UInt64 × UInt64 × Bool) : UInt64 :=
  if x.2.2 || x.2.1 ≤ x.1 then x.2.1 else x.1

def cve_2020_27950_pre (_ : UInt64 × UInt64 × Bool) : Prop :=
  True

def cve_2020_27950_spec (x : UInt64 × UInt64 × Bool) (res : UInt64) : Prop :=
  res.toNat ≤ x.2.1.toNat ∧ (x.2.2 = false → res.toNat ≤ x.1.toNat)

end CveLogic.Lane5

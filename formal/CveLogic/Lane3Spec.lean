import CveLogic.Base

set_option autoImplicit false

namespace CveLogic.Lane3

structure Cve94029Input where
  file_size : UInt64
  block_size : UInt64
  digest_bytes : UInt64
  max_reply_bytes : UInt64
  deriving DecidableEq, Repr

def cve_2026_94029_vuln_model (x : Cve94029Input) : Bool :=
  if x.block_size == 0 || x.digest_bytes == 0 then false
  else
    let blocks := x.file_size / x.block_size
    let reply_bytes := blocks * x.digest_bytes
    decide (reply_bytes ≤ x.max_reply_bytes)

def cve_2026_94029_fixed_model (x : Cve94029Input) : Bool :=
  if x.block_size == 0 || x.digest_bytes == 0 then false
  else
    let full_blocks := x.file_size / x.block_size
    let rem := x.file_size % x.block_size
    let extra : UInt64 := if rem != 0 then 1 else 0
    let max_blocks := x.max_reply_bytes / x.digest_bytes
    CveLogic.QuotaAddOk full_blocks extra max_blocks

def cve_2026_94029_pre (x : Cve94029Input) : Prop :=
  x.block_size > 0 ∧ x.digest_bytes > 0

def cve_2026_94029_spec (x : Cve94029Input) (allow : Bool) : Prop :=
  allow = true →
    ((x.file_size.toNat / x.block_size.toNat) +
      (if x.file_size.toNat % x.block_size.toNat ≠ 0 then 1 else 0)) *
      x.digest_bytes.toNat ≤ x.max_reply_bytes.toNat

structure Cve137904Input where
  client_resets : UInt64
  server_local_resets : UInt64
  limit : UInt64
  deriving DecidableEq, Repr

def cve_2026_137904_vuln_model (x : Cve137904Input) : Bool :=
  decide (x.client_resets ≤ x.limit)

def cve_2026_137904_fixed_model (x : Cve137904Input) : Bool :=
  CveLogic.QuotaAddOk x.client_resets x.server_local_resets x.limit

def cve_2026_137904_pre (_x : Cve137904Input) : Prop :=
  True

def cve_2026_137904_spec (x : Cve137904Input) (allow : Bool) : Prop :=
  allow = true →
    x.client_resets.toNat + x.server_local_resets.toNat ≤ x.limit.toNat

structure Cve53217Input where
  dma_addr : UInt64
  headroom : UInt64
  rx_bytes : UInt64
  mh_size : UInt64
  deriving DecidableEq, Repr

def cve_2026_53217_vuln_model (x : Cve53217Input) : UInt64 :=
  x.dma_addr + (x.rx_bytes + x.mh_size)

def cve_2026_53217_fixed_model (x : Cve53217Input) : UInt64 :=
  x.dma_addr + (x.headroom + (x.rx_bytes + x.mh_size))

def cve_2026_53217_pre (x : Cve53217Input) : Prop :=
  x.dma_addr.toNat + x.headroom.toNat + x.rx_bytes.toNat + x.mh_size.toNat < 2 ^ 64

def cve_2026_53217_spec (x : Cve53217Input) (sync_end : UInt64) : Prop :=
  sync_end.toNat = x.dma_addr.toNat + x.headroom.toNat + x.rx_bytes.toNat + x.mh_size.toNat

structure Cve45569Input where
  has_exact_dotdot : Bool
  contains_dotdot : Bool
  deriving DecidableEq, Repr

def cve_2026_45569_vuln_model (x : Cve45569Input) : Bool :=
  x.has_exact_dotdot

def cve_2026_45569_fixed_model (x : Cve45569Input) : Bool :=
  x.has_exact_dotdot || x.contains_dotdot

def cve_2026_45569_pre (x : Cve45569Input) : Prop :=
  x.has_exact_dotdot = true → x.contains_dotdot = true

def cve_2026_45569_spec (x : Cve45569Input) (rejected : Bool) : Prop :=
  x.contains_dotdot = true → rejected = true

end CveLogic.Lane3

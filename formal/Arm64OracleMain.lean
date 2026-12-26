import Arm64

open Arm64

def hexDigitVal (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def parseHexChars (acc : Nat) : List Char → Option Nat
  | [] => some acc
  | c :: cs =>
    match hexDigitVal c with
    | some d => parseHexChars (acc * 16 + d) cs
    | none => none

def stripHexPrefix : List Char → List Char
  | '0' :: 'x' :: rest => rest
  | '0' :: 'X' :: rest => rest
  | cs => cs

def parseHex32 (s : String) : Option (BitVec 32) :=
  let digits := stripHexPrefix s.toList
  if digits.isEmpty || digits.length > 8 then none
  else
    match parseHexChars 0 digits with
    | some n => some (BitVec.ofNat 32 n)
    | none => none

def nibbleHex (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat ('0'.toNat + d)
  else Char.ofNat ('a'.toNat + (d - 10))

def formatHex32 (w : BitVec 32) : String :=
  let v := w.toNat
  String.ofList [
    '0', 'x',
    nibbleHex (v >>> 28),
    nibbleHex (v >>> 24),
    nibbleHex (v >>> 20),
    nibbleHex (v >>> 16),
    nibbleHex (v >>> 12),
    nibbleHex (v >>> 8),
    nibbleHex (v >>> 4),
    nibbleHex v
  ]

def runDecodeList : List String → IO UInt32
  | [] => pure 0
  | s :: ss => do
    match parseHex32 s with
    | none =>
      IO.println s!"{s} => INVALID"
      pure 1
    | some w =>
      match decodeInst w with
      | some inst => IO.println s!"{s} => OK {instName inst}"
      | none => IO.println s!"{s} => NONE"
      runDecodeList ss

def runRoundtripList (hadErr : Bool) : List String → IO UInt32
  | [] => pure (if hadErr then 1 else 0)
  | s :: ss => do
    match parseHex32 s with
    | none =>
      IO.println s!"{s} => INVALID"
      runRoundtripList true ss
    | some w =>
      match decodeInst w with
      | none =>
        IO.println s!"{s} => MISMATCH (decode none)"
        runRoundtripList true ss
      | some inst =>
        match encodeInst inst with
        | some w' =>
          if w' == w then
            IO.println s!"{s} => MATCH {instName inst}"
            runRoundtripList hadErr ss
          else
            IO.println s!"{s} => MISMATCH ({formatHex32 w'} != {formatHex32 w})"
            runRoundtripList true ss
        | none =>
          IO.println s!"{s} => MISMATCH (encode none)"
          runRoundtripList true ss

def selftestWords : List (String × BitVec 32) :=
  [
    ("add_x0_x1_16", 0x91004020#32),
    ("add_x0_sp_16", 0x910043e0#32),
    ("add_sp_sp_16", 0x910043ff#32),
    ("adds_x0_x1_1", 0xb1000420#32),
    ("sub_x0_sp_8", 0xd10023e0#32),
    ("subs_x0_x1_1", 0xf1000420#32),
    ("cmp_sp_16", 0xf10043ff#32),
    ("cmn_sp_16", 0xb10043ff#32),
    ("add_w0_w1_42", 0x1100a820#32),
    ("adr_fwd", 0x100022a0#32),
    ("adr_back", 0x10fff9e0#32),
    ("adrp_fwd", 0x90000020#32),
    ("adrp_back", 0xb0ffffe0#32),
    ("and_imm_alt64", 0x9200f020#32),
    ("orr_imm_hi_lo", 0xb2410420#32),
    ("eor_imm_byte_pat", 0xd2009c20#32),
    ("ands_imm_w_lo", 0x72003c20#32),
    ("movz_x0_42", 0xd2800540#32),
    ("movz_x0_lsl16", 0xd2a24680#32),
    ("movn_x0_0", 0x92800000#32),
    ("movk_x0_lsl32", 0xf2d579a0#32),
    ("sbfm_x0_x1_8_31", 0x93487c20#32),
    ("ubfm_w0_w1_4_15", 0x53043c20#32),
    ("extr_x0_x1_x2_16", 0x93c24020#32),
    ("add_x0_x1_x2", 0x8b020020#32),
    ("add_w0_w1_w2", 0x0b020020#32),
    ("add_x0_xzr_x2", 0x8b0203e0#32),
    ("adds_x0_x1_x2_lsl3", 0xab020c20#32),
    ("sub_x0_x1_x2_lsr2", 0xcb420820#32),
    ("subs_x0_x1_x2", 0xeb020020#32),
    ("add_x0_sp_w2_uxtw3", 0x8b224fe0#32),
    ("add_sp_sp_w2_sxtw2", 0x8b22cbff#32),
    ("and_x0_x1_x2", 0x8a020020#32),
    ("orr_x0_x1_x2", 0xaa020020#32),
    ("eor_x0_x1_x2", 0xca020020#32),
    ("ands_x0_x1_x2", 0xea020020#32),
    ("adc_x0_x1_x2", 0x9a020020#32),
    ("sbc_x0_x1_x2", 0xda020020#32),
    ("ccmp_x0_x1_0_eq", 0xfa410000#32),
    ("csel_x0_x1_x2_ne", 0x9a821020#32),
    ("csinc_x0_x1_x2_lt", 0x9a82b420#32),
    ("madd_x0_x1_x2_x3", 0x9b020c20#32),
    ("msub_x0_x1_x2_x3", 0x9b028c20#32),
    ("udiv_x0_x1_x2", 0x9ac20820#32),
    ("sdiv_x0_x1_x2", 0x9ac20c20#32),
    ("lslv_x0_x1_x2", 0x9ac22020#32),
    ("rbit_x0_x1", 0xdac00020#32),
    ("clz_x0_x1", 0xdac01020#32),
    ("crc32b_w0_w1_w2", 0x1ac24020#32),
    ("crc32x_w0_w1_x2", 0x9ac24c20#32),
    ("b_fwd", 0x14000010#32),
    ("b_back", 0x17fffff0#32),
    ("bl_fwd", 0x94000020#32),
    ("b_eq_fwd", 0x54000100#32),
    ("cbz_x0_fwd", 0xb4000120#32),
    ("cbnz_w0_back", 0x35fffee0#32),
    ("tbz_x0_32_back", 0xb607fe00#32),
    ("tbz_x0_63_fwd", 0xb6f80200#32),
    ("tbnz_x0_32_fwd", 0xb7000200#32),
    ("tbnz_x0_63_back", 0xb7fffe00#32),
    ("br_x0", 0xd61f0000#32),
    ("blr_x1", 0xd63f0020#32),
    ("ret_x30", 0xd65f03c0#32),
    ("retaa", 0xd65f0bff#32),
    ("retab", 0xd65f0fff#32),
    ("eret", 0xd69f03e0#32),
    ("eretaa", 0xd69f0bff#32),
    ("eretab", 0xd69f0fff#32),
    ("svc_0", 0xd4000001#32),
    ("hvc_0", 0xd4000002#32),
    ("smc_0", 0xd4000003#32),
    ("brk_0", 0xd4200000#32),
    ("nop", 0xd503201f#32),
    ("dmb_ish", 0xd5033bbf#32),
    ("dmb_ishst", 0xd5033abf#32),
    ("dsb_sy", 0xd5033f9f#32),
    ("isb", 0xd5033fdf#32),
    ("sb", 0xd50330ff#32),
    ("csdb", 0xd503229f#32),
    ("paciasp", 0xd503233f#32),
    ("pacibsp", 0xd503237f#32),
    ("autiasp", 0xd50323bf#32),
    ("autibsp", 0xd50323ff#32),
    ("pacia_x0_x1", 0xdac10020#32),
    ("pacib_x0_x1", 0xdac10420#32),
    ("pacda_x0_x1", 0xdac10820#32),
    ("pacdb_x0_x1", 0xdac10c20#32),
    ("autia_x0_x1", 0xdac11020#32),
    ("autib_x0_x1", 0xdac11420#32),
    ("autda_x0_x1", 0xdac11820#32),
    ("autdb_x0_x1", 0xdac11c20#32),
    ("paciza_x0", 0xdac123e0#32),
    ("pacizb_x0", 0xdac127e0#32),
    ("autiza_x0", 0xdac133e0#32),
    ("autizb_x0", 0xdac137e0#32),
    ("xpaci_x0", 0xdac143e0#32),
    ("xpacd_x0", 0xdac147e0#32),
    ("bti", 0xd503241f#32),
    ("bti_c", 0xd503245f#32),
    ("bti_j", 0xd503249f#32),
    ("bti_jc", 0xd50324df#32),
    ("mrs_sctlr_el1", 0xd5381000#32),
    ("mrs_sp_el2", 0xd53e4100#32),
    ("mrs_tpidr_el1", 0xd538d080#32),
    ("mrs_currentel", 0xd5384240#32),
    ("msr_tpidr_el1", 0xd518d080#32),
    ("tlbi_vmalle1is", 0xd508831f#32),
    ("tlbi_vae1is", 0xd5088320#32),
    ("tlbi_aside1is", 0xd5088340#32),
    ("dc_cvau", 0xd50b7b20#32),
    ("dc_cvac", 0xd50b7a20#32),
    ("dc_civac", 0xd50b7e20#32),
    ("ic_ialluis", 0xd508711f#32),
    ("ic_ivau", 0xd50b7520#32),
    ("ldr_x0_x1", 0xf9400020#32),
    ("str_x0_x1", 0xf9000020#32),
    ("ldr_w0_x1_4", 0xb9400420#32),
    ("ldrb_w0_x1", 0x39400020#32),
    ("ldrh_w0_x1", 0x79400020#32),
    ("ldrsb_x0_x1", 0x39800020#32),
    ("ldr_x0_x1_x2_lsl3", 0xf8627820#32),
    ("ldr_lit_x0_fwd", 0x58000200#32),
    ("ldrsw_lit_x0_fwd", 0x98000200#32),
    ("ldp_x0_x1_x2_16", 0xa9410440#32),
    ("ldp_x0_x1_x2_neg16", 0xa97f0440#32),
    ("stp_x29_x30_sp_pre", 0xa9bf7bfd#32),
    ("stp_xzr_xzr_sp_pre", 0xa9bf7fff#32),
    ("ldp_x29_x30_sp_post", 0xa8c17bfd#32),
    ("ldar_x0_x1", 0xc8dffc20#32),
    ("stlr_x0_x1", 0xc89ffc20#32),
    ("ldapr_x0_x1", 0xf8bfc020#32),
    ("ldaxr_x0_x1", 0xc85ffc20#32),
    ("stlxr_w0_x1_x2", 0xc800fc41#32),
    ("clrex", 0xd5033f5f#32),
    ("ldaddal_x0_x1_x2", 0xf8e00041#32),
    ("swpal_x0_x1_x2", 0xf8e08041#32),
    ("casal_x0_x1_x2", 0xc8e0fc41#32),
    ("caspal_x0_x2_x4", 0x4860fc82#32),
    ("ldr_q0_x1", 0x3dc00020#32),
    ("str_q0_x1", 0x3d800020#32),
    ("ldp_q0_q1_x0_post", 0xacc10400#32),
    ("fadd_s0_s1_s2", 0x1e222820#32),
    ("fadd_d0_d1_d2", 0x1e622820#32),
    ("fsub_d0_d1_d2", 0x1e623820#32),
    ("fmul_d0_d1_d2", 0x1e620820#32),
    ("fdiv_d0_d1_d2", 0x1e621820#32),
    ("fmadd_d0_d1_d2_d3", 0x1f420c20#32),
    ("fcmp_d0_d1", 0x1e612000#32),
    ("fcmp_d0_zero", 0x1e602008#32),
    ("fcsel_d0_d1_d2_eq", 0x1e620c20#32),
    ("scvtf_d0_x1", 0x9e620020#32),
    ("fcvtzs_x0_d1", 0x9e780020#32),
    ("dup_8h_v0_w1", 0x4e020c20#32),
    ("umov_x0_v1_d0", 0x4e083c20#32),
    ("smov_x0_v1_b0", 0x4e012c20#32),
    ("tbl_16b_v0_v1_v0", 0x4e000020#32),
    ("tbl_16b_v0_v1_v16", 0x4e100020#32),
    ("tbx_16b_v0_v1_v0", 0x4e001020#32),
    ("zip1_16b_v0_v1_v0", 0x4e003820#32),
    ("uzp1_16b_v0_v1_v0", 0x4e001820#32),
    ("trn1_16b_v0_v1_v0", 0x4e002820#32),
    ("addv_16b_b0_v1", 0x4e31b820#32),
    ("aese_v0_v1", 0x4e284820#32),
    ("aesmc_v0_v1", 0x4e286820#32),
    ("pmull_1q_v0_v1_v2", 0x0ee2e020#32),
    ("ptrue_p0_b", 0x2518e3e0#32),
    ("whilelt_p0_s_x1_x2", 0x25a21420#32),
    ("mov_z1_p0_m_z2", 0x0521c041#32)
  ]

def runSelftest : List (String × BitVec 32) → Nat → Nat → IO UInt32
  | [], passed, failed => do
    IO.println s!"selftest: passed={passed} failed={failed}"
    pure (if failed == 0 then 0 else 1)
  | (label, w) :: rest, passed, failed => do
    match decodeInst w with
    | none =>
      IO.println s!"FAIL {label} ({formatHex32 w}): decode none"
      runSelftest rest passed (failed + 1)
    | some inst =>
      match encodeInst inst with
      | some w' =>
        if w' == w then
          IO.println s!"PASS {label} ({formatHex32 w}) => {instName inst}"
          runSelftest rest (passed + 1) failed
        else
          IO.println s!"FAIL {label} ({formatHex32 w}): re-encode {formatHex32 w'}"
          runSelftest rest passed (failed + 1)
      | none =>
        IO.println s!"FAIL {label} ({formatHex32 w}): encode none"
        runSelftest rest passed (failed + 1)

def main (args : List String) : IO UInt32 :=
  match args with
  | "decode" :: words => runDecodeList words
  | "roundtrip" :: words => runRoundtripList false words
  | ["selftest"] => runSelftest selftestWords 0 0
  | _ => do
    IO.println "usage: arm64oracle (decode <hex32>... | roundtrip <hex32>... | selftest)"
    pure 1

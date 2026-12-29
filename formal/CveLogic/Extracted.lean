import IrCode.Text
set_option autoImplicit false

namespace Ir.Code

def cveLogicIr.types : Types where
  keys := #[
    .int false .w32,
    .bool,
    .int false .w64]
  shapes := #[
    none,
    none,
    none]
  lays := #[
    ⟨4, 4, []⟩,
    ⟨1, 1, []⟩,
    ⟨8, 8, []⟩]

def cveLogicIr.tables : Tables where
  target := "aarch64-linux"
  release := true
  types := cveLogicIr.types
  decls := [
    ]
  strs := #[]
  sites := #[
    site "src/lane1.stv" 0 8 "lane1.cve_2022_0492_vuln",
    site "src/lane1.stv" 0 8 "lane1.cve_2022_0492_fixed",
    site "src/lane2.stv" 0 8 "lane2.cve_2021_3156_vuln",
    site "src/lane2.stv" 0 8 "lane2.cve_2021_3156_fixed",
    site "src/lane3.stv" 0 8 "lane3.cve_2026_53217_vuln",
    site "src/lane3.stv" 0 8 "lane3.cve_2026_53217_fixed",
    site "src/lane4.stv" 0 8 "lane4.cve_2021_44228_vuln",
    site "src/lane4.stv" 0 8 "lane4.cve_2021_44228_fixed",
    site "src/lane5.stv" 0 8 "lane5.cve_2018_8611_vuln",
    site "src/lane5.stv" 0 8 "lane5.cve_2018_8611_fixed",
    site "src/lane6.stv" 0 8 "lane6.cve_2025_38352_vuln",
    site "src/lane6.stv" 0 8 "lane6.cve_2025_38352_fixed"]
  statics := #[]
  main := none
  init := none
  cell := none

def cveLogicIr.lane1.cve_2022_0492_vuln : Fn :=
  fn 0 "lane1.cve_2022_0492_vuln" [0, 0, 1] (some 1) false 0 #[
    ⟨[(0, 0), (1, 0), (2, 1)], #[
      ⟨some 3, .total .and, some 0, [.val 0, .val 1], [some 0, some 0], none⟩,
      ⟨some 4, .total .ne, some 1, [.val 3, .int 0 (some 0)], [some 0, some 0], none⟩], .ret (some (.val 4))⟩]

def cveLogicIr.lane1.cve_2022_0492_fixed : Fn :=
  fn 1 "lane1.cve_2022_0492_fixed" [0, 0, 1] (some 1) false 1 #[
    ⟨[(0, 0), (1, 0), (2, 1)], #[
      ⟨some 3, .total .and, some 0, [.val 0, .val 1], [some 0, some 0], none⟩,
      ⟨some 4, .total .eq, some 1, [.val 3, .val 1], [some 0, some 0], none⟩], .cbr (.val 4) ⟨1, []⟩ ⟨2, [.int 0 (some 1)]⟩⟩,
    ⟨[], #[], .br ⟨2, [.val 2]⟩⟩,
    ⟨[(5, 1)], #[], .ret (some (.val 5))⟩]

def cveLogicIr.lane2.cve_2021_3156_vuln : Fn :=
  fn 2 "lane2.cve_2021_3156_vuln" [2, 2, 1] (some 1) false 2 #[
    ⟨[(0, 2), (1, 2), (2, 1)], #[], .cbr (.val 2) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[
      ⟨some 3, .total .le, some 1, [.val 0, .val 1], [some 2, some 2], none⟩], .ret (some (.val 3))⟩,
    ⟨[], #[
      ⟨some 4, .total .lt, some 1, [.val 0, .val 1], [some 2, some 2], none⟩], .ret (some (.val 4))⟩]

def cveLogicIr.lane2.cve_2021_3156_fixed : Fn :=
  fn 3 "lane2.cve_2021_3156_fixed" [2, 2, 1] (some 1) false 3 #[
    ⟨[(0, 2), (1, 2), (2, 1)], #[
      ⟨some 3, .total .lt, some 1, [.val 0, .val 1], [some 2, some 2], none⟩], .cbr (.val 3) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .cbr (.val 2) ⟨3, []⟩ ⟨4, []⟩⟩,
    ⟨[], #[], .ret (some (.int 0 (some 1)))⟩,
    ⟨[], #[], .ret (some (.int 1 (some 1)))⟩,
    ⟨[], #[], .ret (some (.int 1 (some 1)))⟩]

def cveLogicIr.lane3.cve_2026_53217_vuln : Fn :=
  fn 4 "lane3.cve_2026_53217_vuln" [2, 2, 2, 2] (some 2) false 4 #[
    ⟨[(0, 2), (1, 2), (2, 2), (3, 2)], #[
      ⟨some 4, .total .addWrap, some 2, [.val 2, .val 3], [some 2, some 2], none⟩,
      ⟨some 5, .total .addWrap, some 2, [.val 0, .val 4], [some 2, some 2], none⟩], .ret (some (.val 5))⟩]

def cveLogicIr.lane3.cve_2026_53217_fixed : Fn :=
  fn 5 "lane3.cve_2026_53217_fixed" [2, 2, 2, 2] (some 2) false 5 #[
    ⟨[(0, 2), (1, 2), (2, 2), (3, 2)], #[
      ⟨some 4, .total .addWrap, some 2, [.val 2, .val 3], [some 2, some 2], none⟩,
      ⟨some 5, .total .addWrap, some 2, [.val 1, .val 4], [some 2, some 2], none⟩,
      ⟨some 6, .total .addWrap, some 2, [.val 0, .val 5], [some 2, some 2], none⟩], .ret (some (.val 6))⟩]

def cveLogicIr.lane4.cve_2021_44228_vuln : Fn :=
  fn 6 "lane4.cve_2021_44228_vuln" [1, 1, 1] (some 1) false 6 #[
    ⟨[(0, 1), (1, 1), (2, 1)], #[], .ret (some (.val 0))⟩]

def cveLogicIr.lane4.cve_2021_44228_fixed : Fn :=
  fn 7 "lane4.cve_2021_44228_fixed" [1, 1, 1] (some 1) false 7 #[
    ⟨[(0, 1), (1, 1), (2, 1)], #[], .cbr (.val 0) ⟨3, []⟩ ⟨4, [.int 0 (some 1)]⟩⟩,
    ⟨[], #[], .br ⟨2, [.val 2]⟩⟩,
    ⟨[(3, 1)], #[], .ret (some (.val 3))⟩,
    ⟨[], #[], .br ⟨4, [.val 1]⟩⟩,
    ⟨[(4, 1)], #[], .cbr (.val 4) ⟨1, []⟩ ⟨2, [.int 0 (some 1)]⟩⟩]

def cveLogicIr.lane5.cve_2018_8611_vuln : Fn :=
  fn 8 "lane5.cve_2018_8611_vuln" [0, 1, 0, 0] (some 1) false 8 #[
    ⟨[(0, 0), (1, 1), (2, 0), (3, 0)], #[
      ⟨some 4, .total .ne, some 1, [.val 0, .int 0 (some 0)], [some 0, some 0], none⟩], .ret (some (.val 4))⟩]

def cveLogicIr.lane5.cve_2018_8611_fixed : Fn :=
  fn 9 "lane5.cve_2018_8611_fixed" [0, 1, 0, 0] (some 1) false 9 #[
    ⟨[(0, 0), (1, 1), (2, 0), (3, 0)], #[
      ⟨some 4, .total .not, some 1, [.val 1], [some 1], none⟩], .cbr (.val 4) ⟨3, []⟩ ⟨4, [.int 0 (some 1)]⟩⟩,
    ⟨[], #[
      ⟨some 5, .total .eq, some 1, [.val 2, .val 3], [some 0, some 0], none⟩], .br ⟨2, [.val 5]⟩⟩,
    ⟨[(6, 1)], #[], .ret (some (.val 6))⟩,
    ⟨[], #[
      ⟨some 7, .total .eq, some 1, [.val 0, .int 1 (some 0)], [some 0, some 0], none⟩], .br ⟨4, [.val 7]⟩⟩,
    ⟨[(8, 1)], #[], .cbr (.val 8) ⟨1, []⟩ ⟨2, [.int 0 (some 1)]⟩⟩]

def cveLogicIr.lane6.cve_2025_38352_vuln : Fn :=
  fn 10 "lane6.cve_2025_38352_vuln" [2, 2, 1, 1] (some 1) false 10 #[
    ⟨[(0, 2), (1, 2), (2, 1), (3, 1)], #[], .ret (some (.val 2))⟩]

def cveLogicIr.lane6.cve_2025_38352_fixed : Fn :=
  fn 11 "lane6.cve_2025_38352_fixed" [2, 2, 1, 1] (some 1) false 11 #[
    ⟨[(0, 2), (1, 2), (2, 1), (3, 1)], #[
      ⟨some 4, .total .not, some 1, [.val 2], [some 1], none⟩], .cbr (.val 4) ⟨1, []⟩ ⟨2, []⟩⟩,
    ⟨[], #[], .ret (some (.int 0 (some 1)))⟩,
    ⟨[], #[], .cbr (.val 3) ⟨3, []⟩ ⟨4, []⟩⟩,
    ⟨[], #[], .ret (some (.int 0 (some 1)))⟩,
    ⟨[], #[
      ⟨some 5, .total .ne, some 1, [.val 0, .val 1], [some 2, some 2], none⟩], .cbr (.val 5) ⟨5, []⟩ ⟨6, []⟩⟩,
    ⟨[], #[], .ret (some (.int 0 (some 1)))⟩,
    ⟨[], #[], .ret (some (.int 1 (some 1)))⟩]

def cveLogicIr : Module := ⟨cveLogicIr.tables, .checked, #[
    some cveLogicIr.lane1.cve_2022_0492_vuln,
    some cveLogicIr.lane1.cve_2022_0492_fixed,
    some cveLogicIr.lane2.cve_2021_3156_vuln,
    some cveLogicIr.lane2.cve_2021_3156_fixed,
    some cveLogicIr.lane3.cve_2026_53217_vuln,
    some cveLogicIr.lane3.cve_2026_53217_fixed,
    some cveLogicIr.lane4.cve_2021_44228_vuln,
    some cveLogicIr.lane4.cve_2021_44228_fixed,
    some cveLogicIr.lane5.cve_2018_8611_vuln,
    some cveLogicIr.lane5.cve_2018_8611_fixed,
    some cveLogicIr.lane6.cve_2025_38352_vuln,
    some cveLogicIr.lane6.cve_2025_38352_fixed]⟩

abbrev cveLogicIr.at.lane1.cve_2022_0492_vuln : FnId := 0
abbrev cveLogicIr.at.lane1.cve_2022_0492_fixed : FnId := 1
abbrev cveLogicIr.at.lane2.cve_2021_3156_vuln : FnId := 2
abbrev cveLogicIr.at.lane2.cve_2021_3156_fixed : FnId := 3
abbrev cveLogicIr.at.lane3.cve_2026_53217_vuln : FnId := 4
abbrev cveLogicIr.at.lane3.cve_2026_53217_fixed : FnId := 5
abbrev cveLogicIr.at.lane4.cve_2021_44228_vuln : FnId := 6
abbrev cveLogicIr.at.lane4.cve_2021_44228_fixed : FnId := 7
abbrev cveLogicIr.at.lane5.cve_2018_8611_vuln : FnId := 8
abbrev cveLogicIr.at.lane5.cve_2018_8611_fixed : FnId := 9
abbrev cveLogicIr.at.lane6.cve_2025_38352_vuln : FnId := 10
abbrev cveLogicIr.at.lane6.cve_2025_38352_fixed : FnId := 11

end Ir.Code

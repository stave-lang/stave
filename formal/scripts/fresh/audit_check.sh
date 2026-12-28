#!/bin/sh
set -eu

if [ "$#" -ne 2 ]; then
    echo "usage: $0 FORMAL_DIR IRAUDIT_BIN" >&2
    exit 2
fi

FORMAL=$(cd "$1" && pwd)
case "$2" in
    /*) IRAUDIT="$2" ;;
    *) IRAUDIT="$(pwd)/$2" ;;
esac
TAB=$(printf '\t')
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT

cp "$FORMAL/lean-toolchain" "$WORK/lean-toolchain"
cat > "$WORK/lakefile.toml" <<EOF
name = "fresh_audit"
defaultTargets = ["Extracted", "Specs", "Proofs", "Axioms"]

[[require]]
name = "stavecore"
path = "$FORMAL"

[[lean_lib]]
name = "Extracted"

[[lean_lib]]
name = "Specs"

[[lean_lib]]
name = "Proofs"

[[lean_lib]]
name = "Axioms"
EOF

mkdir "$WORK/Extracted" "$WORK/Specs" "$WORK/Proofs"
echo 'import Extracted.PkgIr' > "$WORK/Extracted.lean"
echo 'import Specs.PkgSpecs' > "$WORK/Specs.lean"
echo 'import Proofs.PkgProofs' > "$WORK/Proofs.lean"

cat > "$WORK/Extracted/PkgIr.lean" <<'EOF'
import IrCode.Text
set_option autoImplicit false

open Ir Ir.Code

def pkgIr.types : Types where
  keys := #[.int false .w32]
  shapes := #[none]
  lays := #[⟨4, 4, []⟩]

def pkgIr.tables : Tables where
  target := "x86_64-linux-v2"
  release := true
  types := pkgIr.types
  decls := []
  strs := #[]
  sites := #[]
  statics := #[]
  main := none
  init := none
  cell := none

def pkgIr.idU32 : Fn :=
  fn 0 "pkg.id_u32" [0] (some 0) false 0 #[
    ⟨[(0, 0)], #[], .ret (some (.val 0))⟩]

def pkgIr : Module := ⟨pkgIr.tables, .checked, #[some pkgIr.idU32]⟩

def pkgIr.at.idU32 : FnId := 0
EOF

cat > "$WORK/Specs/PkgSpecs.lean" <<'EOF'
set_option autoImplicit false

def PkgSpecs.idU32 (x : UInt32) : UInt32 := x
EOF

cat > "$WORK/Proofs/PkgProofs.lean" <<'EOF'
import IrCode.Scalar
import Extracted.PkgIr
import Specs.PkgSpecs
set_option autoImplicit false

open Ir Ir.Code

theorem idU32_spec {W : World} {m : Mem} (x : UInt32) :
    Spec W pkgIr pkgIr.at.idU32 [u32 x] m
      fun v n => v = some (u32 (PkgSpecs.idU32 x)) ∧ n = m := by
  ir_open pkgIr.idU32 1
  ir_eval
  rfl

theorem idU32_gives {W : World} {m : Mem} (x : UInt32) :
    Gives W pkgIr pkgIr.at.idU32 [u32 x] m
      fun v n => v = some (u32 (PkgSpecs.idU32 x)) ∧ n = m :=
  (idU32_spec x).gives
EOF

cat > "$WORK/Axioms.lean" <<'EOF'
import Extracted
import Specs
import Proofs
import IrAudit.Axioms
set_option autoImplicit false

#stave_check_axioms [Extracted, Specs, Proofs] 2
EOF

(cd "$WORK" && lake build)

CLAIMS_OUT=$(cd "$WORK" && lake env "$IRAUDIT" claims Proofs.PkgProofs)
printf '%s\n' "$CLAIMS_OUT" | grep -q "${TAB}ok${TAB}" || {
    printf 'audit_check: expected ok verdict in claims output:\n%s\n' "$CLAIMS_OUT" >&2
    exit 1
}

LINKS_OUT=$(cd "$WORK" && lake env "$IRAUDIT" links Proofs.PkgProofs)
printf '%s\n' "$LINKS_OUT" | grep -q 'se-link.*PkgSpecs.idU32' || {
    printf 'audit_check: expected se-link for PkgSpecs.idU32 in links output:\n%s\n' "$LINKS_OUT" >&2
    exit 1
}

(cd "$WORK" && lake env "$IRAUDIT" axioms --min 2 Extracted Specs Proofs)

cat >> "$WORK/lakefile.toml" <<'EOF'

[[lean_lib]]
name = "BadProofs"
EOF

cat > "$WORK/BadProofs.lean" <<'EOF'
import IrCode.Scalar
import Extracted.PkgIr
import Specs.PkgSpecs
set_option autoImplicit false

open Ir Ir.Code

theorem bad_vacuous_gives {W : World} {m : Mem} (x : UInt32) :
    Gives W pkgIr pkgIr.at.idU32 [u32 x] m fun _ _ => True := by
  have h : Spec W pkgIr pkgIr.at.idU32 [u32 x] m fun _ _ => True := by
    ir_open pkgIr.idU32 1
    ir_eval
  exact h.gives

theorem bad_fixed_gives {W : World} {m : Mem} :
    Gives W pkgIr pkgIr.at.idU32 [u32 0] m
      fun v n => v = some (u32 (PkgSpecs.idU32 0)) ∧ n = m := by
  have h : Spec W pkgIr pkgIr.at.idU32 [u32 0] m
      fun v n => v = some (u32 (PkgSpecs.idU32 0)) ∧ n = m := by
    ir_open pkgIr.idU32 1
    ir_eval
    rfl
  exact h.gives

theorem bad_contradiction_gives {W : World} {m : Mem} (x : UInt32) (h : x.toNat < x.toNat) :
    Gives W pkgIr pkgIr.at.idU32 [u32 x] m
      fun v n => v = some (u32 (PkgSpecs.idU32 x)) ∧ n = m :=
  False.elim (Nat.lt_irrefl x.toNat h)

theorem bad_run_hyp_gives {W : World} {m : Mem} (x : UInt32)
    (h : Gives W pkgIr pkgIr.at.idU32 [u32 x] m fun v n => v = some (u32 x) ∧ n = m) :
    Gives W pkgIr pkgIr.at.idU32 [u32 x] m fun v n => v = some (u32 x) ∧ n = m :=
  h

axiom fakeAx : False

theorem bad_axiom_gives {W : World} {m : Mem} (x : UInt32) :
    Gives W pkgIr pkgIr.at.idU32 [u32 x] m
      fun v n => v = some (u32 (PkgSpecs.idU32 x)) ∧ n = m :=
  False.elim fakeAx
EOF

(cd "$WORK" && lake build BadProofs)

BAD_CLAIMS=$(cd "$WORK" && lake env "$IRAUDIT" claims BadProofs || true)
printf '%s\n' "$BAD_CLAIMS" | grep -q 'says nothing about the result' || {
    printf 'audit_check: missing vacuous-post fault:\n%s\n' "$BAD_CLAIMS" >&2
    exit 1
}
printf '%s\n' "$BAD_CLAIMS" | grep -q 'holds only for fixed arguments' || {
    printf 'audit_check: missing fixed-arg fault:\n%s\n' "$BAD_CLAIMS" >&2
    exit 1
}
printf '%s\n' "$BAD_CLAIMS" | grep -q 'its hypotheses contradict each other' || {
    printf 'audit_check: missing contradiction fault:\n%s\n' "$BAD_CLAIMS" >&2
    exit 1
}
printf '%s\n' "$BAD_CLAIMS" | grep -q 'rests on an unproved claim about a run' || {
    printf 'audit_check: missing unproved-run-hyp fault:\n%s\n' "$BAD_CLAIMS" >&2
    exit 1
}
printf '%s\n' "$BAD_CLAIMS" | grep -q 'pdd-axiom' || {
    printf 'audit_check: missing pdd-axiom report:\n%s\n' "$BAD_CLAIMS" >&2
    exit 1
}

if (cd "$WORK" && lake env "$IRAUDIT" axioms --min 1 BadProofs) >/dev/null 2>&1; then
    echo "audit_check: expected iraudit axioms to fail on BadProofs" >&2
    exit 1
fi

echo "audit_check: ok: valid package and 5 planted faults verified"

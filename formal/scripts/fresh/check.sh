#!/bin/sh
set -eu

if [ "$#" -ne 1 ]; then
    echo "usage: $0 FORMAL_DIR" >&2
    exit 2
fi

FORMAL=$(cd "$1" && pwd)
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT

cp "$FORMAL/lean-toolchain" "$WORK/lean-toolchain"
cat > "$WORK/lakefile.toml" <<EOF
name = "fresh"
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
printf 'import IrCode.Words\n\ndef Pkg.one : Nat := 1\n' > "$WORK/Extracted/PkgIr.lean"
printf 'import Extracted.PkgIr\n\ndef Pkg.OneSpec : Prop := Pkg.one = 1\n' > "$WORK/Specs/PkgSpecs.lean"
printf 'import Specs.PkgSpecs\n\ntheorem Pkg.one_spec : Pkg.OneSpec := rfl\n' > "$WORK/Proofs/PkgProofs.lean"
printf 'import Proofs\n\n#print axioms Pkg.one_spec\n' > "$WORK/Axioms.lean"

cd "$WORK"
lake build
echo "fresh: ok: a package with its own Extracted, Specs, Proofs and Axioms builds"
sh "$FORMAL/scripts/fresh/audit_check.sh" "$FORMAL" "$FORMAL/.lake/build/bin/iraudit"

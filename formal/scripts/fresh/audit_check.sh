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

fail() {
    printf 'audit_check: %s\n' "$1" >&2
    [ "$#" -lt 2 ] || printf '%s\n' "$2" >&2
    exit 1
}

verdict() {
    [ "$1" = pdd-claim ] && col=7 || col=5
    got=$(printf '%s\n' "$CLAIMS" | awk -F "$TAB" -v kind="$1" -v name="$2" -v col="$col" '$1 == kind && $3 == name { print $col }')
    [ "$got" = "$3" ] || fail "$2: wanted '$3', got '$got'" "$CLAIMS"
}

CLAIMS=$(cd "$WORK" && lake env "$IRAUDIT" claims Proofs.PkgProofs)
verdict pdd-claim idU32_spec ok
verdict pdd-claim idU32_gives ok

LINKS=$(cd "$WORK" && lake env "$IRAUDIT" links Proofs.PkgProofs)
printf '%s\n' "$LINKS" | grep -q 'se-link.*PkgSpecs.idU32' || fail 'no se-link for PkgSpecs.idU32' "$LINKS"

(cd "$WORK" && lake env "$IRAUDIT" axioms --min 2 Extracted Specs Proofs)

cat >> "$WORK/lakefile.toml" <<'EOF'

[[lean_lib]]
name = "Planted"
EOF

cat > "$WORK/Planted.lean" <<'EOF'
import A64Stave.Refine
import Proofs.PkgProofs
set_option autoImplicit false

open Ir Ir.Code

abbrev Right (W : World) (m : Mem) (x : UInt32) : Prop :=
  Gives W pkgIr pkgIr.at.idU32 [u32 x] m fun v n => v = some (u32 (PkgSpecs.idU32 x)) ∧ n = m

abbrev Wrong (W : World) (m : Mem) (x : UInt32) : Prop :=
  Gives W pkgIr pkgIr.at.idU32 [u32 x] m fun v n => v = some (u32 (x + 1)) ∧ n = m

def Assumed (W : World) (m : Mem) (x : UInt32) : Prop := Wrong W m x

structure Bundle (W : World) (m : Mem) (x : UInt32) : Prop where
  small : x.toNat < 9
  claim : Wrong W m x

def Never (x : UInt32) : Prop := x.toNat < x.toNat

structure Clash (x : UInt32) : Prop where
  low : x.toNat < 3
  high : 5 < x.toNat

def Whole : Prop := ∀ (W : World) (m : Mem) (x : UInt32), Right W m x

theorem good_bounded {W : World} {m : Mem} (x : UInt32) (_h : x.toNat < 100) : Right W m x := idU32_gives x

theorem good_named : Whole := fun _ _ x => idU32_gives x

theorem unread_or {W : World} {m : Mem} (x : UInt32) : Right W m x ∨ x = 0 := .inl (idU32_gives x)

theorem bad_vacuous {W : World} {m : Mem} (x : UInt32) : Gives W pkgIr pkgIr.at.idU32 [u32 x] m fun _ _ => True := by
  have h : Spec W pkgIr pkgIr.at.idU32 [u32 x] m fun _ _ => True := by
    ir_open pkgIr.idU32 1
    ir_eval
  exact h.gives

theorem bad_fixed {W : World} {m : Mem} : Right W m 0 := idU32_gives 0

theorem bad_pinned {W : World} {m : Mem} (x : UInt32) (_h : x = 7) : Right W m x := idU32_gives x

theorem bad_pinned_nat {W : World} {m : Mem} (x : UInt32) (_h : 7 = x.toNat) : Right W m x := idU32_gives x

theorem bad_some {W : World} {m : Mem} : ∃ x : UInt32, Right W m x := ⟨0, idU32_gives 0⟩

theorem bad_clash {W : World} {m : Mem} (x : UInt32) (h : x.toNat < x.toNat) : Wrong W m x := (Nat.lt_irrefl _ h).elim

theorem bad_clash_def {W : World} {m : Mem} (x : UInt32) (h : Never x) : Wrong W m x := (Nat.lt_irrefl _ h).elim

theorem bad_clash_fields {W : World} {m : Mem} (x : UInt32) (h : Clash x) : Wrong W m x :=
  absurd (Nat.lt_trans h.high h.low) (by decide)

theorem bad_run {W : World} {m : Mem} (x : UInt32) (h : Wrong W m x) : Wrong W m x := h

theorem bad_run_def {W : World} {m : Mem} (x : UInt32) (h : Assumed W m x) : Wrong W m x := h

theorem bad_run_field {W : World} {m : Mem} (x : UInt32) (h : Bundle W m x) : Wrong W m x := h.claim

theorem bad_run_callee {W : World} {m : Mem} (x : UInt32)
    (_h : Callee W pkgIr (some 0) pkgIr.at.idU32 [u32 x] m fun v _ => v = some (u32 (x + 1))) : Right W m x := idU32_gives x

theorem bad_run_forever {W : World} {m : Mem} (x : UInt32) (_h : Forever W pkgIr ⟨[], m⟩) : Right W m x := idU32_gives x

axiom fake : False

theorem bad_axiom {W : World} {m : Mem} (x : UInt32) : Wrong W m x := fake.elim

section
variable {W : World} {M : Module} {f : FnId} {u : A64Run.Fn} {ps : List A64Run.Prog} {C : A64Run.Calls} {img : A64Run.Mem}
  {entry : BitVec 64} {vs : List A64Stave.View} {rv : A64Stave.View} {g : A64Run.Sig} {s : A64.State} {r : BitVec 32} {x : UInt32}

theorem lift_same {den : List A64Run.Val → Option (BitVec u.sig.ret.bits)} (h : False) : A64Stave.Same W M f u ps C img entry den := h.elim

theorem lift_refined {den : List A64Run.Val → Option (BitVec g.ret.bits)} (h : Never x) : A64Stave.Refined W M f vs rv g den :=
  (Nat.lt_irrefl _ h).elim

theorem lift_returns (h : A64Run.Returns 0 [] .w s r) : A64Run.Returns 0 [] .w s r := h

theorem lift_endless {as : List Val} {m : Mem} (h : A64Stave.Endless W M f as m) : A64Stave.Endless W M f as m := h

theorem lift_axiom {as : List Val} {m : Mem} : A64Stave.Endless W M f as m := fake.elim
end
EOF

(cd "$WORK" && lake build Planted)

CLAIMS=$(cd "$WORK" && lake env "$IRAUDIT" claims Planted)
CLASH='its hypotheses contradict each other'
RUN='rests on an unproved claim about a run'
FIXED='holds only for fixed arguments'
AXIOM='rests on an axiom outside the allowed three'
verdict pdd-claim good_bounded ok
verdict pdd-claim good_named ok
verdict pdd-claim bad_vacuous 'says nothing about the result'
verdict pdd-claim bad_fixed "$FIXED"
verdict pdd-claim bad_pinned "$FIXED"
verdict pdd-claim bad_pinned_nat "$FIXED"
verdict pdd-claim bad_some 'holds only for some arguments'
verdict pdd-claim bad_clash "$CLASH"
verdict pdd-claim bad_clash_def "$CLASH"
verdict pdd-claim bad_clash_fields "$CLASH"
verdict pdd-claim bad_run "$RUN"
verdict pdd-claim bad_run_def "$RUN"
verdict pdd-claim bad_run_field "$RUN"
verdict pdd-claim bad_run_callee "$RUN"
verdict pdd-claim bad_run_forever "$RUN"
verdict pdd-claim bad_axiom "$AXIOM"
verdict pdd-lift lift_same "$CLASH"
verdict pdd-lift lift_refined "$CLASH"
verdict pdd-lift lift_returns "$RUN"
verdict pdd-lift lift_endless "$RUN"
verdict pdd-lift lift_axiom "$AXIOM"
printf '%s\n' "$CLAIMS" | grep -q "^pdd-unread${TAB}Planted${TAB}unread_or${TAB}" || fail 'unread_or is not reported' "$CLAIMS"
printf '%s\n' "$CLAIMS" | grep -q "^pdd-axiom${TAB}bad_axiom${TAB}fake" || fail 'the axiom of bad_axiom is not reported' "$CLAIMS"

if (cd "$WORK" && lake env "$IRAUDIT" axioms --min 1 Planted) >/dev/null 2>&1; then
    fail 'iraudit axioms accepts an axiom of the package'
fi

echo "audit_check: ok: 4 sound theorems accepted, 1 unread, 19 planted faults named"

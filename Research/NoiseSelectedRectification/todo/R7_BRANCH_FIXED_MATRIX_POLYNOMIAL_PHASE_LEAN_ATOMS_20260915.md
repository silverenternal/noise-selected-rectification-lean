# R7 branch-fixed-matrix polynomial-phase Lean atoms (2026-09-15)

Status: **passed, narrowly scoped finite algebra only.** This record
kernel-checks the normalization and fairness algebra for two positive branch
weights. It does not formalize matrix determinants, Gaussian integration,
cutoff asymptotics, normalizer limits, total-variation convergence, novelty,
priority, journal fit, or submission readiness.

## Checked source

- Source:
  `Research/NoiseSelectedRectification/R7BranchFixedMatrixPolynomialPhaseLeanAtoms.lean`
- SHA-256:
  `b650baaa00aede1c0e9618b6615f051bb4f988850f589f62301a1c1831ffd76a`
- Lake root:
  `Research.NoiseSelectedRectification.R7BranchFixedMatrixPolynomialPhaseLeanAtoms`
- Trusted-boundary registration:
  `scripts/NSRTrustedBoundary.lean`.

The two abstract inputs `aPlus` and `aMinus` represent the positive values
`|det A_+|^(-1)` and `|det A_-|^(-1)`, after their positivity has been
established by ordinary invertible-matrix algebra. The checked definitions are

```text
positiveSignMass aPlus aMinus = aPlus / (aPlus + aMinus)
negativeSignMass aPlus aMinus = aMinus / (aPlus + aMinus).
```

## Kernel-checked atoms

For `0 < aPlus` and `0 < aMinus`, Lean verifies:

```text
branch_weight_sum_one:
  positiveSignMass aPlus aMinus + negativeSignMass aPlus aMinus = 1

positive_sign_mass_pos, negative_sign_mass_pos:
  each normalized branch mass is positive

fair_sign_iff_equal_weights:
  positiveSignMass aPlus aMinus = 1/2 <-> aPlus = aMinus.
```

For the scalar matrix example, the module defines

```text
doubledIdentityWeight d = ((2 : R)^d)^(-1).
```

For every natural `d > 0`, it proves this weight is positive, differs from
one, and therefore

```text
positiveSignMass (doubledIdentityWeight d) 1 != 1/2.
```

This is exactly the finite sign-bias conclusion used after the conventional
matrix calculation `det(2 I_d) = 2^d`, with the branch assignment
`A_+ = 2 I_d`, `A_- = I_d`. The determinant identity itself is deliberately
outside this Lean module.

## Reproduction

From repository root:

```sh
lake build Research.NoiseSelectedRectification.R7BranchFixedMatrixPolynomialPhaseLeanAtoms
lake env lean scripts/NSRTrustedBoundary.lean
git diff --check
```

On 2026-09-15, the isolated target completed successfully (`8655` jobs) and
the trusted-boundary replay reported:

```text
NSR transitive trusted boundary checked 11253 VPSP declarations
```

The printed declarations depend only on Lean's standard logical axioms
`propext`, `Classical.choice`, and `Quot.sound`, with no project axiom or
`sorry` declaration.

## Remaining proof boundary

The module does not justify that a Gaussian branch has asymptotic weight
`|det A_s|^(-1)`. That requires the finite-dimensional Gaussian determinant
calculation and the branchwise cutoff analysis recorded in the conventional
R7 evidence. It also does not prove that `det(2 I_d)=2^d`; it accepts the
resulting scalar inverse-determinant weight as the explicit finite algebra
input. Thus this check supports only the normalized sign-law algebra and the
non-fairness implication, not the analytic branch-fixed-matrix theorem.

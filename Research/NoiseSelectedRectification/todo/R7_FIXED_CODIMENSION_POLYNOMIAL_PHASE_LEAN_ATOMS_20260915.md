# R7 fixed-codimension polynomial-phase Lean atoms (2026-09-15)

Status: **passed, narrowly scoped algebra only.** This record verifies the
parameter algebra in the fixed-codimension polynomial-phase blueprint. It
does not verify the proposed Gaussian integral reduction, cutoff-root
asymptotics, normalizer limits, total-variation limits, novelty, or priority.

## Checked source

- Source: `Research/NoiseSelectedRectification/R7FixedCodimensionPolynomialPhaseLeanAtoms.lean`
- SHA-256:
  `7130df07e91fdb2dc3870aa21ab279fdbc957871a01dd61cd19185ab87a435ee`
- Lake root: `Research.NoiseSelectedRectification.R7FixedCodimensionPolynomialPhaseLeanAtoms`
- Trusted-boundary import and required declarations: `scripts/NSRTrustedBoundary.lean`.

The definitions are

```text
phaseExponent d beta = d * beta
kappa d beta = 1/2 - phaseExponent d beta.
```

Here `d : Nat` and every theorem translating a threshold assumes `0 < d`.

## Kernel-checked atoms

The following declarations compiled without project axioms:

```text
twice_kappa:
  2 * kappa d beta = 1 - 2 * phaseExponent d beta

density_exponent_from_kappa:
  2 * kappa d beta - 1 = -2 * phaseExponent d beta

phaseExponent_lt_half_iff:
  phaseExponent d beta < 1/2 <-> beta < 1/(2*d)

phaseExponent_eq_half_iff:
  phaseExponent d beta = 1/2 <-> beta = 1/(2*d)

half_lt_phaseExponent_iff:
  1/2 < phaseExponent d beta <-> 1/(2*d) < beta

phaseExponent_one, kappa_one, phaseExponent_zero, kappa_zero.
```

Thus the blueprint's correct boundary `q=d beta=1/2` is exactly
`beta=1/(2d)` for each positive fixed codimension. The `d=1` formula reduces
to the scalar exponent `q=beta`, and the bounded-coefficient specialization
`beta=0` has `kappa=1/2`.

## Reproduction

From repository root:

```sh
lake build Research.NoiseSelectedRectification.R7FixedCodimensionPolynomialPhaseLeanAtoms
lake env lean scripts/NSRTrustedBoundary.lean
git diff --check
```

The isolated Lake target passed on 2026-09-15 (`8655` jobs). The trusted
boundary replay passed and reported:

```text
NSR transitive trusted boundary checked 11223 VPSP declarations
```

Each printed theorem has only Lean's standard logical axioms
`propext`, `Classical.choice`, and `Quot.sound`; it depends on no project
axiom or `sorry` declaration.

## Remaining blockers

The exact identity

```text
Z_(d,beta)(epsilon) = epsilon^d / sqrt(2*pi) * integral_0^infinity
  t^(-1/2) (1+t)^(-d*beta) (1+exp(S_L(t)))^(-d/2) dt
```

is not formalized here. Establishing it needs a checked finite-dimensional
Gaussian integration/determinant calculation, a measurable change of
variables from `x` to `x^2`, and integrability justification. The root and
asymptotic/TV portions then additionally need monotonicity and estimates for
`S_L`, dominated or cutoff convergence, and density normalization. Those are
open proof obligations in the blueprint, not consequences of these atoms.

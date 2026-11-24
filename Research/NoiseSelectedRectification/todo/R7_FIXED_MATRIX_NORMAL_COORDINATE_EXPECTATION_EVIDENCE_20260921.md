# R7 fixed-matrix normal-coordinate expectation evidence (2026-09-21)

Status: **kernel-checked scoped conditional-density atom; node 5 joint law remains blocked on missing API.**

`R7FixedMatrixNormalCoordinateExpectation20260921.lean` proves the exact
finite-dimensional test-function form of the normal-coordinate law.  If a
fixed real square matrix `A` is invertible, `s > 0`, and the affine
Jacobian-compensated Gaussian density is normalized by its literal Euclidean
mass, then every continuous real observable `h` satisfies

```text
integral h(A(x-c)) normalizedDensity(A,s,c,x) dx
 = integral h(u) exp(-s*|u|^2/2) du / commonPrecisionNormalizer(q,s).
```

Thus the fixed affine normal coordinate has exactly the standard precision-`s`
Gaussian expectation, with all matrix Jacobians cancelled in Lean.  The proof
combines the existing exact affine matrix change of variables with the checked
normalization theorem.  It is stronger than a pointwise rescaling calculation,
but only in the conditional fixed-coordinate setting.

Focused verification:

```text
lake env lean Research/NoiseSelectedRectification/R7FixedMatrixNormalCoordinateExpectation20260921.lean
# print axioms: propext, Classical.choice, Quot.sound
```

No `sorryAx` or project-defined axiom occurs in either printed theorem.

## Node 5 boundary and exact blocker

This does **not** establish formula (5)'s joint `(X,W)` density.  The current
project has no definition of the scalar reference Gaussian law for `X`, no
product reference measure with the normal fibre, no definition of the
polynomial phase map `F_(d,beta,A)`, no tilted product density, and no
pushforward measure defining `W=F/epsilon`.  A joint formula cannot therefore
be stated or derived honestly from the present APIs.

The smallest trusted prerequisite is a separately audited product-law layer:
(1) define the scalar and Euclidean Gaussian reference measures and their
product; (2) define the nonnegative tilted density and prove its finite,
positive normalizer; (3) define its normalized measure; and (4) prove the
relevant Tonelli/pushforward density identity for the specified map.  Only
then can this conditional normal-coordinate theorem be used in a joint law.

Scope remains fixed finite-dimensional `A`, fixed centre, fixed positive
precision, Euclidean volume, and continuous real test observables.  It makes
no three-phase, total-variation, moving-matrix, polynomial-scale, NSR-S,
novelty, priority, publication, or Q2-readiness claim.

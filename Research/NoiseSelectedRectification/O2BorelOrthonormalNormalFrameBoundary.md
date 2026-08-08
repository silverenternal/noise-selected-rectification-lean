# O2-1 codimension-two Borel orthonormal normal frame

## Formalized construction

`P1BorelOrthonormalNormalFrame.lean` closes the missing frame-selection step
for the fixed Euclidean target `R²`.  For a `C¹` map

```text
f : R^d → R²,
```

write `A(x) = Df(x)` and take the two *fixed* target-basis vectors through
the adjoint:

```text
q_j(x) = A(x)* e_j,  j : Fin 2.
```

The module proves that `A(x) A(x)*` has a strictly positive quadratic form
at every genuine submersion point.  This is derived from the previously
formalized injectivity of `A(x)*`, not supplied as an invertible-Gram or
nonzero-pivot hypothesis.

It then defines a total deterministic frame by Mathlib's finite
`gramSchmidtNormed` on `(q_0(x), q_1(x))`.  The normalizing inverse uses its
total field convention at singular points, so the map is defined everywhere.
The two explicit finite formulas establish Borel measurability from the
continuous raw coordinates, norms, inner products, scalar operations, and
division.  At every point where `range A(x) = top`, Lean proves that the
frame is orthonormal and that its span is exactly `(ker A(x))ᶜ`.

Thus the theorem supplies a Borel map on all of `R^d` whose restriction to
the actual submersion locus is a bona fide orthonormal normal frame.  No
minor selection, measurable QR oracle, normal-frame structure field, or
assumed orthonormality is involved.

## Deliberate scope

This file records the original two-coordinate derivation.  Its general fixed
finite-codimension successor,
`P1GeneralBorelOrthonormalNormalFrame.lean`, now carries out the required
finite Gram--Schmidt induction for every `Fin m`, deriving each recursive
coordinate's Borel property rather than assuming a QR selector.  Neither
file, however, proves a theorem for arbitrary measurable normal bundles or
uses a positive-definite matrix inverse-square-root abstraction.

The resulting frame also does **not** establish a globally continuous frame
on a regular locus, a continuously varying local chart, or an oriented normal
bundle trivialization.  Borel measurability and pointwise normal geometry are
all that are claimed.

## Remaining coarea and tube blockers

This frame layer alone cannot yield nonlinear posterior coarea or a tube
formula.  The still-independent work is:

1. a finite-dimensional nonlinear area/coarea theorem for the chosen
   regular locus, with its measurable Jacobian and Hausdorff fibre measures;
2. a countable local-product cover with overlap accounting and measurable
   chart domains;
3. a locally injective normal/tube parametrization with a proven radius and
   quantitative Jacobian control (a pointwise frame provides neither);
4. fibrewise integrability of `pi / J_m f`, measurable disintegration, and
   the domination needed for the small-noise limit.

No statement in the Lean file implies any of those four items.

## Verification

From `docs/formal_architecture_lean4`:

```bash
lake env lean Research/NoiseSelectedRectification/P1BorelOrthonormalNormalFrame.lean
rg -n '\\b(sorry|axiom|opaque)\\b' Research/NoiseSelectedRectification/P1BorelOrthonormalNormalFrame.lean
```

The file prints axiom dependencies for its key theorems.  They contain only
Mathlib's ordinary logical/classical foundations (`propext`, choice, quotient
soundness), not `sorryAx`.

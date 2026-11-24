# G2-2 affine canonical-certificate source transport semantic audit

## Literal-object audit

| Role | Literal object |
|---|---|
| centre | `q : affineSheetPlaneStratum ()` |
| radius and lower bound | the same `1 / ((n : ℝ) + 1)` |
| source ball | `localCOVCellSource (q : Plane) ...` |
| selected source | `(rankSelectedOrthogonalProductChart ... q).source` |
| square chart | `localCOVCellChart ... q (canonicalTargetToAmbient ... q)` |
| derivative | `localCOVCellDerivative` of that same chart |
| certificate | the complete `IsReciprocalGridCanonicalOwnedCOVCell` |

The translated conclusion retains the same `n` and uses the translated
subtype centre literally.  No independently selected radius, chart, cell or
centre is identified.

## Field audit

The formula-controlled fields are derived as follows:

- radius/lower-bound positivity: reciprocal-grid arithmetic;
- measurability: the literal metric ball and actual global C1 chart;
- injectivity: actual selected-source containment;
- derivative: the actual `localCOVCellDerivative`;
- determinant lower bound and oscillation: the affine canonical derivative is
  identity at every evaluation point;
- zero slice: full output rank makes the projected fibre faithful, followed by
  the literal affine `forward = target` characterization;
- target ownership: the same literal characterization.

The one unproved field is selected-source transport.  This is not an affine
formula field: Mathlib's strict inverse theorem defines the source using
`Classical.choose` from an existential open neighbourhood.  Its public API
states base membership and openness, but no translation naturality theorem.

## Remaining boundary

`HasAffineSelectedSourceBallTransport` is strictly narrower than the former
interface at the level of mentioned data: it mentions only containment of the
actual reciprocal ball in the actual selected `.source`.  The Lean theorem
`hasAffineReciprocalGridCertificateTransport_iff_sourceBallTransport` proves
that it is logically equivalent to the former full transport predicate in this
affine model.  Proving it would close unconditional affine canonical nonescape
through the existing middleware.  Until then, pointwise source openness still
has quantifier order `forall q, exists r`; it cannot supply one uniform
reciprocal radius.

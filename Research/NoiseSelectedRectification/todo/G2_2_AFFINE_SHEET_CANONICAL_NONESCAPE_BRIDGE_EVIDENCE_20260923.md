# G2-2 affine-sheet canonical-nonescape bridge evidence (2026-09-23)

## Scope proved

`G2_2AffineSheetCanonicalNonescapeBridge20260923.lean` proves the exact
canonical-region composition that was previously only described as a possible
route:

1. a fixed reciprocal-grid owned-COV certificate at every affine-sheet point
   forces the corresponding common metric strip into the **actual selected**
   `canonicalPhysicalRegion`, using
   `reciprocalGridCanonicalOwnedCOVCellIndex_le_of_certificate`;
2. the literal affine residual has a concrete nearest horizontal-sheet point,
   and residual norm below `r / sqrt 2` puts that point within distance `r`;
3. therefore a uniform reciprocal-grid certificate implies the named
   `HasCanonicalNearLevelNonescape` predicate at positive level
   `1 / ((n+1) * sqrt 2)`.

The third theorem is conditional:

```lean
VPSP.G2_2AffineSheetCanonicalNonescapeBridge20260923.
  affineSheet_hasCanonicalNearLevelNonescape_of_uniform_grid
```

It does not assert or manufacture the uniform grid hypothesis.

## Exact remaining blocker

The remaining hypothesis is still exactly

```lean
∃ n : ℕ, ∀ q : affineSheetPlaneStratum (),
  IsReciprocalGridCanonicalOwnedCOVCell affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility () q n
```

The existing APIs provide only `∀ q, ∃ n, ...`, after the local inverse-chart
source and derivative bounds have been selected independently.  The source of
`rankSelectedOrthogonalProductChart` is produced by the generic local inverse
function construction; no current theorem identifies those selected sources
under translation of the affine base point, nor gives a fixed ball contained
in all of them.  Thus the conditional result discharges the residual/metric
part of canonical nonescape but cannot turn the pointwise selected charts into
a uniform certificate.

## Focused verification

```text
lake env lean Research/NoiseSelectedRectification/G2_2AffineSheetCanonicalNonescapeBridge20260923.lean
```

passed.  Its four exported declarations report only Lean's standard
`propext`, `Classical.choice`, and `Quot.sound`; its source contains no
`sorry` or `sorryAx`.

## Claim boundary

This is not an unconditional affine canonical-nonescape theorem and provides
no global allocation, Gaussian tail, COV mass, NSR-S theorem, or asymptotic
claim.

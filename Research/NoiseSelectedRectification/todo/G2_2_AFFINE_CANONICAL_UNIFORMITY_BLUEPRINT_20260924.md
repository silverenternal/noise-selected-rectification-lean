# G2-2 affine canonical uniformity — blueprint (2026-09-24)

**Node:** the earliest still-open affine `G1-2/G2-2` interface: canonical
near-level nonescape for the particular least reciprocal-grid strict-IFT
sources.  This is a blueprint and a boundary record, not a proof of the
certificate.

## Lean-facing target

The needed predecessor for the already checked bridge is

```lean
∃ n : ℕ, ∀ q : affineSheetPlaneStratum (),
  IsReciprocalGridCanonicalOwnedCOVCell affineSheetNSRSSkeleton
    affineSheetNSRSSkeleton_hasCleanStratumCompatibility () q n
```

`G2_2AffineSheetCanonicalNonescapeBridge20260923.
affineSheet_hasCanonicalNearLevelNonescape_of_uniform_grid` then returns the
actual `HasCanonicalNearLevelNonescape` object for the canonical physical
region at level `1 / ((n + 1) * sqrt 2)`.

## Verified predecessors

1. The literal affine residual, sheet, clean compatibility, and local
   ownership are kernel checked in `G2_2AffineSheetSkeleton20260923`.
2. The generic canonical construction supplies
   `∀ q, ∃ n, IsReciprocalGridCanonicalOwnedCOVCell ... q n`.  The exact
   affine specialization is now exported as
   `affineSheet_pointwise_reciprocalGridCertificate` in
   `G2_2AffineSheetCanonicalUniformityQuantifierObstruction20260924.lean`.
3. The residual-to-sheet projection and uniform-grid-to-canonical-nonescape
   composition are kernel checked in
   `G2_2AffineSheetCanonicalNonescapeBridge20260923.lean`.
4. Horizontal translations preserve the literal residual, fibre, derivative,
   projection, and balls in `G2_2AffineSheetTranslationAtom20260923.lean`.

## Required new atom

Either route must prove the following for the *selected* rank chart, not an
unrelated affine product chart:

```text
translation a '' rankSelectedOrthogonalProductChart F q .source
  = rankSelectedOrthogonalProductChart F (translation a q) .source
```

with enough transport of chart injectivity, derivative/Jacobian and owner
fields to move one fixed `IsReciprocalGridCanonicalOwnedCOVCell` witness to
all sheet points; or it must directly construct that certificate with one
fixed grid index.  Combining this with the already checked ball-translation
lemma yields the stated uniform grid and closes nonescape.

## Falsification gate

The `∀ q, ∃ n` to `∃ n, ∀ q` step is invalid without the extra atom.  The
new Lean file proves a minimal no-axiom countermodel using
`PointwiseGridWitness point grid := point < grid`: every natural point has a
witness, while no one index works for every point.  This does not say that
the affine strict-IFT selector actually degenerates; it rules out promoting
the existing pointwise API by logic alone.

## Status

`blocked` for the unconditional selected-chart certificate; `passed` for the
pointwise certificate, explicit conditional nonescape composition, and the
quantifier failure gate.  No anchored-canonical bridge, slice charge, tube,
posterior, or NSR-S conclusion is enabled by this node.

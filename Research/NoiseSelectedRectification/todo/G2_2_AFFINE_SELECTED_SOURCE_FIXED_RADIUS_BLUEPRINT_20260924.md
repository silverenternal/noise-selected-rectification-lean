# G2-2 affine selected-source fixed-radius blueprint (2026-09-24)

Status: **in progress — earliest source-side atom passed; uniform radius remains unproved.**

## Lean-facing target

For the literal `affineSheetPlaneForward`, the direct re-entry route needs a
fixed `r > 0` satisfying

```lean
∃ r : ℝ, 0 < r ∧ ∀ q : affineSheetPlaneStratum (),
  Metric.ball (q : Plane) r ⊆
    (rankSelectedOrthogonalProductChart affineSheetPlaneForward
      affineSheet_contDiff (q : Plane)).source
```

Together with uniform affine determinant/ownership estimates, this would be
the source-containment component of a fixed reciprocal-grid
`IsCanonicalOwnedCOVCell` certificate.  The existing bridge
`affineSheet_hasCanonicalNearLevelNonescape_of_uniform_grid` would then be
applicable.

## Predecessors

1. `G2_2AffineSheetTranslationAtom20260923`: literal residual, derivative,
   and ball geometry under horizontal translations.
2. `G2_2AffineSheetRankChartCoordinateEquivariance20260923`: displayed
   range-coordinate equivariance.
3. `P1CleanStratumLocalGeometry.mem_rankSelectedOrthogonalProductChart_source`
   and `OpenPartialHomeomorph.open_source`: actual selected source membership
   and openness.

## Atomic proof completed

`G2_2AffineSelectedSourceLocalBall20260924` proves for every literal sheet
point `q`:

```lean
∃ r : ℝ, 0 < r ∧ Metric.ball (q : Plane) r ⊆ chart(q).source
```

The proof uses `Metric.mem_nhds_iff` on the **actual** selected
`OpenPartialHomeomorph.source`, after its public openness theorem and its
public centre-membership theorem.  It also proves the same pointwise result
at each translated centre without asserting an equality of the two selected
sources.

## Remaining proof hole

The local theorem has quantifier order `∀ q, ∃ r_q > 0`; it does not provide
`∃ r > 0, ∀ q`.  The noncompact affine sheet supplies no compactness argument,
and the actual strict-IFT API exposes no selected-source transport or lower
radius bound.  A proof may re-enter through either:

1. selected source transport under horizontal translations, proved for the
   actual `OpenPartialHomeomorph.source`; or
2. a direct theorem establishing the displayed fixed-radius containment for
   the actual selected source.

## Falsification gate

Do not use the local-source countermodel to claim the Mathlib source is
non-natural or that this affine fixed-radius statement is false.  It only
rules out deriving transport from openness and centre membership alone.  Do
not promote the pointwise local ball to a uniform grid certificate or
canonical nonescape.

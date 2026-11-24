# G2-2 affine strict-IFT source-selection naturality audit (2026-09-24)

## Question

Can the literal horizontal translation symmetry of the affine residual promote
its pointwise reciprocal-grid canonical COV certificates to one grid index
valid across the noncompact affine sheet?

## Dependency trace

The selected source in `IsCanonicalOwnedCOVCell` is

```lean
(rankSelectedOrthogonalProductChart data.forward ... x).source
```

The definition chain is:

```text
rankSelectedOrthogonalProductChart
  → orthogonalSubmersionLocalProductChart
  → ImplicitFunctionData.toOpenPartialHomeomorph
  → HasStrictFDerivAt.toOpenPartialHomeomorph
  → Classical.choose hf.approximates_deriv_on_open_nhds
```

The final Mathlib definition in
`Mathlib/Analysis/Calculus/InverseFunctionTheorem/FDeriv.lean` chooses an
open approximating neighbourhood.  The exposed API proves that the base lies
in the resulting open source.  It supplies no theorem that the chosen open
neighbourhood commutes with affine translations.

Existing project evidence establishes the available geometric pieces:

- `G2_2AffineSheetTranslationAtom20260923.lean`: residual, literal sheet,
  derivative, metric balls, and horizontal projection are translation
  equivariant.
- `G2_2AffineSheetRankChartCoordinateEquivariance20260923.lean`: the
  displayed first rank-chart coordinate is translation invariant after the
  required subtype coercion.

Neither declaration concerns `OpenPartialHomeomorph.source`.

## Kernel-checked logical boundary

`G2_2StrictIFTSourceSelectionNaturalityObstruction20260924.lean` defines

```lean
nonNaturalLocalSource x = Metric.ball x (x ^ 2 + 1)
```

and proves it has the minimal local-inverse source contract: every source is
open and contains its centre.  It then proves that its translates are not the
sources selected at translated centres.  At centre `0`, translating by `1`
produces `ball 1 1`, whereas the source selected at `1` is `ball 1 2`; the
point `5/2` distinguishes them.

Thus openness and point membership alone cannot prove source-selector
translation naturality.  This countermodel does **not** claim the actual
Mathlib choice fails naturality, does **not** refute an affine uniform
certificate, and does **not** establish canonical nonescape.

## Exact remaining routes

A valid completion must provide one of the following:

1. a theorem identifying or transporting the actual selected strict-IFT
   source under horizontal translation; or
2. a direct, fixed-radius proof that `Metric.ball q r` lies in each actual
   selected source, together with the remaining uniform determinant and COV
   fields; or
3. a redesign of the canonical COV interface to use an explicitly constructed
   affine global product chart, followed by a proved bridge to the current
   canonical consumer.

Until one route is formalized, only the pointwise theorem
`exists_reciprocalGridCanonicalOwnedCOVCell` is available.  It cannot be
silently upgraded to a uniform grid or canonical near-level nonescape.

## Focused replay

```sh
lake env lean Research/NoiseSelectedRectification/G2_2StrictIFTSourceSelectionNaturalityObstruction20260924.lean
```

Passed locally on 2026-09-24.  Its `#print axioms` output contains no
`sorryAx`.

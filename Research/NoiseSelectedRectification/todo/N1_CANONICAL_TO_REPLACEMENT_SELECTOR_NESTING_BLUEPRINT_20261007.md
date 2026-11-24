# N1 canonical-to-replacement selector nesting — blueprint (2026-10-07)

## Objective

Propagate the already-selected reciprocal-grid canonical source into the least reciprocal-grid quantitative-replacement certificate on each fixed stratum/pivot piece. The result is a source-containment bridge for existing allocated cells; it is not a theorem identifying two independently selected atlas/source graphs.

## Existing interfaces checked

- `P2NSRSCanonicalCellCover.IsCanonicalOwnedCOVCell` carries positivity, inclusion in the selected rank-product IFT source, measurability, injectivity, chart measurability, within-derivative, determinant lower bound, determinant oscillation about the base determinant, projected-slice recognition, and literal target ownership.
- `P2NSRSCanonicalGridCOV.reciprocalGridCanonicalOwnedCOVCellIndex` is `Nat.find` over reciprocal-grid certificates; its spec supplies the full canonical certificate at that exact index and radius.
- `N1MovingCentreQuantitativeReplacementChart20260925.IsQuantitativeReplacementOwnedCOVCell` drops only the selected-IFT-source inclusion and changes determinant oscillation from `|det - det(base)| < 1` to `|det - 1| < 1`. All chart/source/radius clauses otherwise use the same local COV chart and source ball.
- `P2NSRSOwnedLocalCOVCell.fderiv_canonical_localCOVCellChart_base` proves the local chart derivative at its centre is the identity, so its determinant is exactly one.
- `N1FixedPivotReplacementSelectorBorel20260925.fixedPivotReplacementCertificateIndex` is the least replacement certificate index on `StratumPivotPiece`; `Nat.find_min'` gives the comparison once a replacement certificate is provided at the canonical index.
- Existing N2 allocation cells are subsets of the reciprocal-grid canonical source for the same selected allocation base. The replacement chart is pointwise equal to the existing local COV chart by `quantitativeReplacementChart_eq_localCOVCellChart`.

## Proposed declarations and proof route

In a new module `N1CanonicalReplacementSelectorNesting20261007.lean`, importing the canonical-grid COV module and fixed-pivot replacement-chart continuity module:

1. `quantitativeReplacementOwnedCOVCell_of_canonicalOwnedCOVCell`
   - Input: `IsCanonicalOwnedCOVCell data hclean alpha x r c`.
   - Output: `IsQuantitativeReplacementOwnedCOVCell data hclean alpha x r c`.
   - Proof: destruct the canonical conjunction, discard only source inclusion, reuse all shared fields, and rewrite the base determinant using `fderiv_canonical_localCOVCellChart_base` and `LinearMap.det_id` to convert determinant oscillation to oscillation about one.

2. `fixedPivotReplacementCertificateIndex_le_of_canonicalGridCertificate`
   - Input: `x : StratumPivotPiece data alpha I`, an arbitrary `n`, and `IsReciprocalGridCanonicalOwnedCOVCell data hclean alpha x.toStratum n`.
   - Output: `fixedPivotReplacementCertificateIndex data hclean howner alpha I x ≤ n`.
   - Proof: convert the canonical grid certificate at the same `n` by (1), then apply `Nat.find_min'` to the replacement existence predicate already used in the selector definition.

3. `canonicalSource_subset_fixedPivotReplacementSource`
   - Input: `x : StratumPivotPiece data alpha I`.
   - Output: the canonical source ball at `reciprocalGridCanonicalOwnedCOVCellIndex ... x.toStratum` is a subset of the local COV source ball at `fixedPivotReplacementCertificateIndex ... x`.
   - Proof: specialize (2) to the canonical least index, compare reciprocal radii (the replacement index is no larger, hence its reciprocal radius is no smaller), then use `Metric.ball_subset_ball`.

4. `cell_subset_fixedPivotReplacementSource_of_canonicalSource`
   - Optional thin corollary: any cell already contained in the canonical source is contained in the replacement-selected source, by transitivity. This captures the exact inclusion needed by existing allocation consumers without changing their cell definition.

## Dependency and registration

- The new module depends on `P2NSRSCanonicalGridCOV` and `N1FixedPivotReplacementChartContinuity20260925` only.
- Register the module in `lakefile.lean` and the project's active module/import list only after focused compilation succeeds.
- Evidence should identify the three theorem names and their actual Lean axiom reports.

## Claim boundary / falsification gates

- Does **not** identify the least replacement index with the canonical index; only proves `replacementIndex ≤ canonicalIndex` on a fixed pivot piece.
- Does **not** identify replacement sources with arbitrary `Classical.choose` IFT source neighborhoods; the canonical certificate's old IFT inclusion is discarded.
- Does **not** change or reconstruct the existing physical allocation, establish periodic equivariance/nonescape, prove phase-band coverage, or close N2/N3 posterior assembly.
- Does **not** make the replacement selector measurable across a pivot partition beyond the existing fixed-pivot measurability result.
- If conversion fails because any replacement clause is not literally shared or derivable from the base identity, do not weaken the hypotheses silently; revise this blueprint and report the obstruction.

# N1 affine countable measure-COV global caller blueprint (2026-09-24)

## Intended caller

The intended live caller has index `ℕ × ℕ`.  At each pair it must carry one
literal refined C1 physical cell, its corrected explicit measure, its live
selected target measure, and an exact measure-level COV.  The countable
assembly then requires one common measurable map, literal disjoint source and
target supports, one positive component, and a finite component-mass `tsum`.

The current repository has no theorem importing
`N1AffineCountableMeasureCOVAssembly20260924`; hence there is no actual Lean
caller whose arguments are already instantiated.

## Producer audit

| Assembly input | Existing closest producer | Status for the live all-pair caller |
|---|---|---|
| index `ℕ × ℕ` | child-boundary and joint-image reassembly chain | available |
| measurable pairwise-disjoint parent owners | `N1AffineFibrewiseDisjointifiedAmbientReassembly20260924` and `N1AffineTangentGaussianPhysicalIntrinsicClosure20260924` | available for explicit fibrewise owners |
| pair-indexed refined C1/live cells | `AffineC1AlignedFirstNormalTubeCell.exists_halfRadius_liveProbabilityCOV` | missing: the structure is fixed at allocation/canonical indices `(0,0)` |
| exact refined cover | `CountableRefinedCellCoverCertificate` | missing and not derivable by independent half-radius shrinking |
| common measurable map | `N1AffineCountablePiecewiseMapCOVAssembly20260924` | generic gluing middleware now available once pair-indexed cells, globally measurable maps into one codomain, and source support are supplied; the current `AffineAlignedSelectedProductSpace P` is dependent on `P`, so a common-target embedding is still a typed live-caller input |
| component source/target measures | `affineCorrectedExplicitCellMeasure P` and `affineLiveSelectedCellMeasure P` | available only after a pair-indexed `P p` producer |
| termwise exact COV | single-cell live probability-COV composition | available only for the fixed single witness; no all-pair producer |
| source disjoint supports | explicit owner disjointness | conditional on refined cells being the actual measure carriers |
| target disjoint supports | no current all-pair selected-product ownership theorem | missing |
| one positive component | single-cell positive-mass composition | no pair-indexed witness connected to the global family |
| finite mass `tsum` | explicit full-cylinder finiteness | unavailable for the live corrected family; local finiteness alone does not imply summability |

## Atomic dependency graph

```text
pair-indexed local C1 certificate (missing)
  -> literal refined cells P p
  -> component corrected/live measures
  -> termwise measure COV

cover-aware ownership (missing)
  -> exact refined physical cover
  -> source support/disjointness

piecewise-map gluing (generic middleware complete; live pair-indexed inputs missing)
  + termwise measure COV
  -> common-map termwise COV expected by countable assembly

target ownership/disjointness (missing)
  -> target support/disjointness

pair positivity + live summable-tail theorem (missing)
  -> exists positive component + finite mass tsum

all preceding nodes
  -> countable_normalized_probability_COV_package
```

## Exact failure gate

Independent half-radius refinement is retired as a producer of the exact
cover.  For a positive affine square, the existing theorem produces a point
in the parent but outside the half-radius child.  Pairwise parent
disjointness prevents another parent-contained child from recovering that
point.  The theorem
`no_countableRefinedCellCoverCertificate_of_missing` now packages this as the
negation of the exact cover certificate required by the caller.

No finite-tail statement may be inferred from per-cell finiteness.  Promotion
of the live caller requires a theorem about the literal `tsum` of the same
corrected measures used by termwise COV.

## Minimal nonduplicating next interfaces

1. Define a pair-indexed local certificate whose fields generalize the
   existing fixed `(0,0)` window, same-cross-image area certificate, inverse-C1
   ball, corrected measure, live target measure, and termwise COV.
2. Construct the refined carriers by a cover-aware ownership operation and
   return `CountableRefinedCellCoverCertificate`; do not ask the caller again
   for measurability, disjointness, containment, or cover equality already in
   that certificate.
3. Instantiate `countable_piecewise_normalized_probability_COV_package` with
   the pair-indexed cells, selected maps, source support, and one measurable
   fallback.  If the local codomains differ, first embed them measurably into
   one common target type; the existing countable target-measure sum already
   requires that common type.
4. Prove positivity and `tsum ≠ ∞` for the literal corrected component family.
   An explicit translated-raw cylinder bound is not a live-family tail
   theorem unless a same-family comparison is supplied.

The explicit fixed-centre chart family is a separate feasible caller of the
generic assembly, but instantiating it would prove an explicit Gaussian
coordinate law rather than the requested live all-pair C1 result.

# Canonical allocated slice charge evidence

## Verified result

`P2NSRSCanonicalSliceCharge.lean` constructs
`intrinsicMeasure = Measure.sum closedGridIntrinsicGqStratumMeasure` and
`sliceCharge n = intrinsicMeasure (nearLevelCanonicalAllocatedStratumSlice … n)`.
The cells are the existing canonical physical allocation's actual zero
slices, not a newly chosen atlas or a caller-supplied budget family.

Six checked theorems establish:

- The measure's total mass is exactly the original sum of Hausdorff `G_q`
  stratum integrals.
- Each charge is explicitly the sum of density integrals over its actual
  intersections with the strata.
- Pairwise stratum disjointness identifies that charge with the intrinsic
  measure of the canonical owner label on that exact slice. Contributions
  from other strata vanish.
- Countable additivity over the measurable disjoint slices bounds the sum
  of all child charges by the original global intrinsic mass.
- `HasClosedGridIntrinsicGqBudget` consequently gives a finite ENNReal charge
  sum and summable NNReal charges. No finite owner multiplicity is required.

Focused command (repository root):

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSCanonicalSliceCharge.lean \
  -o /tmp/P2NSRSCanonicalSliceCharge.olean
```

Log: `todo/G2_2_CANONICAL_SLICE_CHARGE_CHECK_20260913.log`. All six theorem
axiom outputs contain only `propext`, `Classical.choice`, and `Quot.sound`.

## Necessary dependency repair and source validation

A fresh build of `P2NSRSNearLevelFrozenGramInterface.lean` failed at its
ownership theorem. The source had changed to
`reciprocalGridCanonicalOwnedCOVCellSource`, but the proof still tried a
definitional `change` to `canonicalOwnedCellSource`. Its dependent declarations
reported `sorryAx` after this failed elaboration. The failed pre-repair source
was replayed in a temporary file, with the actual compiler output saved in
`todo/G2_2_CANONICAL_SLICE_DEPENDENCY_FAILURE_20260913.log` (exit 1).

The repair uses `reciprocalGridCanonicalOwnedCOVCellSource_recognizes_stratum`
for the actual grid source, preserving the theorem statement. The current
source was rebuilt into its actual project OLean, exit 0, before checking the
new charge module. Log:
`todo/G2_2_CANONICAL_SLICE_DEPENDENCY_CHECK_20260913.log`. Its printed
declarations now use only the standard three axioms. Direct-import search
currently finds only `P2NSRSCanonicalSliceCharge.lean` as a downstream source;
that source has been rebuilt against the repaired dependency. This report
does not claim that a global project build was run.

## Exact remaining obligation

The finite sum is a genuine base measure construction. It is not a normal
transport theorem: a physical allocation cell can have an empty zero slice,
so its positive-noise mass is not bounded by this charge merely because
ambient cells are disjoint. The missing geometric theorem must control the
actual Gaussian-weighted rescaled physical contribution by a uniform
constant times these exact charges, or construct a justified redistribution
to other base pieces while retaining the same finite intrinsic budget.
`P2UniformCellIntegralBudget.Spec.budget_finite` can use the newly derived
finiteness; its `mass_le_budget` still cannot be instantiated from present
measure facts alone. G2-2 therefore remains `in_progress`.

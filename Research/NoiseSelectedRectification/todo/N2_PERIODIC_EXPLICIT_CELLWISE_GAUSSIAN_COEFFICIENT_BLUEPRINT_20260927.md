# Explicit periodic same-allocation Gaussian coefficients (2026-09-27)

Status: `in_progress`; leading sheet scale `q=1` is the target of this atom. The isolated-root `q=2` coefficient remains a separate unproved DCT obligation.

## Existing results and genuine gap

`P1PeriodicMixedCodimensionRescaledSheet.lean` already proves the whole physical sheet's unnormalised density divided by `epsilon` tends to `Z = ∫ periodicSheetRescaledLimitDensity`, and that the **union** of isolated boxes is `o(epsilon)`. `P1PeriodicMixedCodimensionGaussianTail.lean` gives the exact disjoint isolated-cell sum and an `O(epsilon²)` bound, but does not prove a per-root `epsilon⁻²` limit or identify its true Gaussian coefficient. `P2NSRSPeriodicP1Calibration.lean` transports the full evidence and numerator, while `N2PeriodicExplicitPlaneAtlasBridge20260927.lean` constructs the same physical allocation on Euclidean Plane. No theorem currently presents the actual Gaussian-prior likelihood integrated over each of those **same Plane cells**, its `q=1` limit, and the `HasSum` of their coefficients in one package.

## Atomic proof plan

1. Prove restricted measure transport for every explicit Plane cell: its actual Euclidean Gaussian-weight times likelihood integral equals the P1 physical posterior-density integral over the matching product cell. Use `measurePreserving_pairToPlane` plus the exact kernel identity; do not replace the cell by a canonical COV cell.
2. Multiply by the standard Gaussian normalizing constant to obtain the true Gaussian-prior likelihood cell integral. At the sheet cell `i=0`, use the existing DCT and exact sheet rescaling to get coefficient `C·Z` at scale `epsilon`. At every isolated cell `i+1`, use its subset of the entire isolated union and the proven `o(epsilon)` mass to get coefficient zero at that same scale.
3. Define the coefficient sequence `i ↦ if i=0 then C·Z else 0` and prove `HasSum` to `C·Z`. Reassemble only the explicit atlas's own allocation; no identification with the canonical selector is asserted.

## Failure and promotion gate

The nonzero isolated-root coefficients at scale `epsilon²` require fixed-root rescaling and DCT under the actual Gaussian density. The existing `O(epsilon²)` union estimate gives boundedness and summability, not the exact per-root limit. A `q=1` zero coefficient on each isolated cell must not be reported as a `q=2` coefficient. The explicit coefficients also do not establish live `G_q` equality or generic canonical cellwise NSR-S results.

## Checked first-order result

`N2PeriodicExplicitCellwiseGaussianCoefficient20260927.lean` now proves the restricted Euclidean/product kernel transport for every **same explicit Plane cell**, including the true standard-Gaussian prior normalizing constant. Its per-cell first-order coefficient is

```text
A(0) = C · Z,
A(i+1) = 0,
C = standardGaussianNormalizingConstant 2,
Z = ∫ periodicSheetRescaledLimitDensity.
```

The whole sheet's limit uses the P1 noncompact DCT; each isolated cell's zero coefficient follows by domination by the already proved `o(epsilon)` mass of their **entire disjoint union**. The file proves `HasSum A (C·Z)` and separately proves that the actual full Gaussian-prior evidence divided by `epsilon` tends to `C·Z`. The combined theorem packages all per-cell limits, their `HasSum`, and the matching global evidence limit. Thus the leading-order coefficient is conserved for this explicit allocation, with no canonical-source hypothesis.

This is a genuine but degenerate first-order sequence: it has one nonzero sheet coefficient. The isolated owners' codimension-two coefficients at `epsilon²` remain open; an `O(epsilon²)` summable budget does not identify their exact values. This result does not yield any equality with live canonical `G_q` values or give the general NSR-S canonical allocation theorem.

Focused replay: `lake env lean Research/NoiseSelectedRectification/N2PeriodicExplicitCellwiseGaussianCoefficient20260927.lean` exits 0. All eight printed declarations have only `propext`, `Classical.choice`, and `Quot.sound`.

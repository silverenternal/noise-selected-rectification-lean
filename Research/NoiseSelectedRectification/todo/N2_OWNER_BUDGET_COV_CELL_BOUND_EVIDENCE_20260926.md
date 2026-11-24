# N2 owner-budget/COV cell-bound consumer (2026-09-26)

`N2OwnerBudgetCOVCellBound20260926.lean` proves the next typed composition
needed by the physical route.  Given cells `E n`, image sets `I n`, source
integrands `T n` and intrinsic majorants `G n`, it consumes exactly:

1. a repeated-label owner-fibre budget for `G`;
2. an image-side `lintegral` COV equality identifying `∫_{I n} g` with
   `∫_{E n} T n`; and
3. an a.e. source-side domination `T n ≤ G n`.

It returns, for every cell,

```text
∫⁻ y, g y ∂μY.restrict (I n) ≤ ownerMass (label n).
```

The proof is a direct `lintegral_mono_ae` followed by `ENNReal.le_tsum` and the
owner-fibre budget.  It is therefore a genuine consumer of the existing
repeated-label budget and a precise interface for the missing physical
Hausdorff/chart transport.  It does not infer image equality, COV, or the
pointwise domination for the current promoted allocation.

Focused Lean compilation succeeds; the declaration has no `sorryAx` and only
uses the accepted logical boundary (`propext`, `Classical.choice`, `Quot.sound`).

The same module now adds `image_lintegral_le_scaled_owner_of_normalized_cov_and_owner_budget`:
when the COV identity is for `g / c` and `0 < c < ∞` (expressed as
`c ≠ 0`, `c ≠ ∞`), the scalar ENNReal identity reconstructs the unnormalised
image integral and gives `∫ g ≤ c * ownerMass`. This is the exact shape needed
by a `Spec.cellBound` caller; it still leaves the normalized COV identity and
source-side domination explicit.

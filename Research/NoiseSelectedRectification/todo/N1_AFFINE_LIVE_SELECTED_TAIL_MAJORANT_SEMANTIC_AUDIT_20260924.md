# Semantic audit: affine live-selected tail majorant

- `affineAlignedTranslatedRawCellMass` is exactly the raw set-lintegral in
  `exists_liveSelected_totalMass_sandwich`.
- `affineLiveSelectedTotalMass` is exactly the live selected cell measure of
  `univ` in that theorem.
- `LiveSelectedCellUpperMajorant` only packages its existing positive finite
  `NNReal` upper witness.
- `affineGaussianPriorCellBudget` uses the same ambient cell and the literal
  compatible Gaussian density, with no correction or raw-density surrogate.
- `affineLiveSelectedTotalMass_le_gaussianPriorCellBudget` uses the exact
  total live COV and the registered pointwise likelihood bound by one.
- Pairwise disjointness reassembles the budgets once; global finiteness comes
  from `integrable_gaussianWeight`, so no probability typeclass is required.
- `exists_finset_affineLiveSelectedTotalMass_gaussian_tail_lt` is uniform in
  `0 < epsilon < 1` because its Gaussian cell budget is epsilon-independent.
- The countable index is the literal `Nat × Nat` index used by
  `affineTranslatedRawPairMass` and `affineTranslatedRawPairBudget`.
- The final budget is exactly the existing pair budget multiplied by the
  supplied uniform finite correction constant.
- The intrinsic `G_q` theorem is used only through
  `tsum_affineTranslatedRawPairBudget_ne_top`.
- No disjoint aligned-cell family is inferred from the one-cell producer.  It
  remains an explicit premise of the direct theorem.  The secondary intrinsic
  route keeps its separate `hraw` and `hcorrection` premises visible.

Status: **static implementation only; Lean/lake execution intentionally not
run under the task constraint**.

The direct Gaussian route is strictly stronger than the correction-`M_i`
route at this interface: it supplies an epsilon-independent summable majorant
without bounding any correction constants or comparing aligned cells to the
intrinsic pair owners.  Its uniform finite-head conclusion holds throughout
the explicit window `0 < epsilon < 1`.

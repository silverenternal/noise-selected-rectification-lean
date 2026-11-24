# Weighted rectangle DCT under a positive cap

`P2ActualWeightedRectangleDCT.exists_actualRectangle_fullNormal_tangent_weighted_limit_le hclean howner prior alpha hx hcap` now returns `exists r > 0, r <= cap` together with the original exact chart-target/agreement/C1 geometry and the full normal/tangent weighted DCT for every continuous ambient test function.

The single analytic proof chooses `r = min (r0/2) cap`, proves `0 < r`, and uses `r <= r0/2` separately for both coordinate distance bounds. All F-derived residual and multiplier certificates restrict to this same rectangle. The radius is fixed before introducing psi, so it remains shared across every continuous test. Arbitrarily small positive caps are supported.

The original `exists_actualRectangle_fullNormal_tangent_weighted_limit` retains its complete original signature and delegates to the new endpoint with cap=1, dropping only the returned upper-bound certificate. Its proof contains no duplicate DCT derivation. The coefficient definition and physical region definitions are unchanged.

Focused compilation succeeds for both endpoints with only `propext`, `Classical.choice`, and `Quot.sound`. Normal build-path `.olean` and `.ilean` are emitted. Check log: `G2_CAPPED_WEIGHTED_RECTANGLE_DCT_CHECK_20260913.log`. `git diff --check` passes. No physical or integration file was edited.

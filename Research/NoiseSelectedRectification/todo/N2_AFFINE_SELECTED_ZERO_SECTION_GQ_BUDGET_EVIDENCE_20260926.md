# Affine selected zero-section weighted budget

`N2AffineSelectedZeroSectionGqBudget20260926.lean` instantiates the whole-section weighted area and repeated-owner `G_q` budget on the **literal affine promoted allocation**. The affine live normal Gram is exactly one, every selected base has tangent dimension one, and the registered affine closed-grid intrinsic `G_q` sum is finite. Lean proves the actual selected cells' Gaussian-weighted derivative area `tsum` is bounded by that intrinsic owner sum and has an arbitrarily small finite-head tail.

The only allocation hypotheses in these statements are the existing affine `HasCanonicalNearLevelNonescape` witness and nonempty zero fibre. This result is about the zero-normal section; it does not estimate the epsilon-dependent off-fibre Gaussian physical likelihood, identify a full posterior, or prove one-time cross-chart cemetery transport. The general clean NSR-S class still lacks a uniform normal-Gram bound, whereas the affine witness supplies it concretely.

Focused verification: `lake env lean Research/NoiseSelectedRectification/N2AffineSelectedZeroSectionGqBudget20260926.lean` exited 0. Both printed theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx`.

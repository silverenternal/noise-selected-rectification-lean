# N3 affine finite-head to BL audit (2026-09-26)

The affine calibration already proves two finite-head ingredients:

* `affineExplicitNormalizedPhysicalMeasure_finitePairHead_le` bounds every
  finite pair-head ENNReal physical measure by the intrinsic zero-fibre budget;
* `exists_finset_affineLiveSelectedTotalMass_gaussian_tail_lt` supplies a
  uniform ENNReal omitted-tail bound.

The generic bounded-Lipschitz assembly theorem
`P2N3CommonCellObservableBLAssembly20260926.boundedLipschitzConverges_of_common_cell_observable_tail`
requires real-valued test observables, cellwise real limits, and distance
bounds for the posterior integrals.  The affine finite-head statements only
control ENNReal measure masses; no current theorem converts those masses into
test-wise observable bounds or supplies the corresponding cell limits.

Consequently no sound direct affine-to-BL composition can be registered from
current imports.  The missing bridge is an observable inequality (typically
`|∫ test dμ| ≤ ‖test‖∞ μ(set)` together with cellwise ratio limits), not a
finite-head budget theorem.

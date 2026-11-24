# R7 full critical normal marginal — evidence

**Artifact:** `R7FullPosteriorCriticalNormalMarginal20260924.lean`  
**Status:** passed as a source-expansion and coefficient-alignment atom.

The first theorem expands the actual full `D` normal marginal into the exact
one-dimensional `lintegral` of
`r7PhysicalNormalizerInv • r7TargetJointSquareDensity`; it does not insert the
selected candidate `Q`. The second theorem proves the critical project
coefficient equals the manuscript square coefficient
`exp(-t/2) * sqrt(1+t)`.

The direct Gaussian integral available in
`R7LogTailScalarGaussianNormalizer` concerns the original normal variable
and the raw Gaussian-times-likelihood product. It is not yet an equality for
this normalized, rescaled `ENNReal` target marginal. The missing bridge must
handle its rescaling Jacobian, finite `toReal` conversion, and physical
normalizer before it can be compared with the manuscript soft cutoff or
`q_L`.

## Registration and replay

The module is registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`. The following passed from repository root:

```sh
lake env lean Research/NoiseSelectedRectification/R7FullPosteriorCriticalNormalMarginal20260924.lean
lake build Research.NoiseSelectedRectification.R7FullPosteriorCriticalNormalMarginal20260924
scripts/check_nsr_trusted_boundary.sh
python3 scripts/NSRAuditCoverage.py --output Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_r7_full_critical_normal_marginal.json
sha256sum Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_r7_full_critical_normal_marginal.json
git diff --check
```

Registered-tree build: **8,850** jobs. Trusted boundary: **14,527** `VPSP`
declarations, with only `propext`, `Classical.choice`, and `Quot.sound`.
Coverage: **544** citations / **543** unique cited sources / **1,162** import
closure / **0** missing / **0** uncovered. Snapshot SHA-256:
`0825c344963b374d84a71aac8d2ee3fcab8c2167c62c939c6cd8cfe93f4dac12`.

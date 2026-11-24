# R7 rescaled normal Gaussian integral — evidence

**Artifact:** `R7RescaledNormalGaussianIntegral20260924.lean`  
**Status:** passed for the real fixed raw fibre.

The theorem proves, for `a > 0` and `eps > 0`,

\[
\frac{\epsilon}{a}\int w_{a,\epsilon}\!\left(
  \frac{\epsilon}{a}u\right)du
=\left(1+(a/\epsilon)^2\right)^{-1/2}.
\]

It composes `integral_comp_normalRescale_mul` with the existing literal
Gaussian--likelihood integral. This is the exact positive-Jacobian rescaled
normal calculation underlying `r7TargetSquareDensity`, but remains prior to
the `ENNReal` target density and full physical normalizer.

## Registration and replay

The module is registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`. The full replay passed:

```sh
lake env lean Research/NoiseSelectedRectification/R7RescaledNormalGaussianIntegral20260924.lean
lake build Research.NoiseSelectedRectification.R7RescaledNormalGaussianIntegral20260924
scripts/check_nsr_trusted_boundary.sh
python3 scripts/NSRAuditCoverage.py --output Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_r7_rescaled_normal_gaussian_integral.json
sha256sum Research/NoiseSelectedRectification/todo/NSR_AUDIT_COVERAGE_SNAPSHOT_20260924_r7_rescaled_normal_gaussian_integral.json
git diff --check
```

Build: **8,851** jobs. Trusted boundary: **14,530** `VPSP` declarations,
only `propext`, `Classical.choice`, and `Quot.sound`. Coverage: **545**
citations / **544** unique cited sources / **1,164** closure / **0** missing /
**0** uncovered. SHA-256:
`396f41adeb903070b315c791345ac9f924fa3947460561c263de7de76b900fee`.

# Actual inverse normal-slice integral limit

Blueprint: `todo/G2_ACTUAL_INVERSE_NORMAL_DCT_BLUEPRINT_20260913.md`.
Source: `P2ActualInverseNormalDCT.lean`.
Check: `todo/G2_ACTUAL_INVERSE_NORMAL_DCT_CHECK_20260913.log`.

## Actual geometric and integral statements

Set q0=Phi(x), e=D Phi(x), Xi=the actual local inverse, phi=Xi∘e,
w0=e⁻¹(q0), N=normal space of DF(x), and g(z)=c_d gaussianWeight(z).
For any fixed M≥0, the main theorem proves

```text
integral_(u∈N, norm(u)≤M)
  abs(det Dphi(e^-1(q0+epsilon*e(u)))))
    * g(Xi(q0+epsilon*e(u))) * L_epsilon(Xi(q0+epsilon*e(u))) du
  →
integral_(u∈N, norm(u)≤M)
  abs(det Dphi(w0)) * g(x) * exp(-norm(DF(x)u)^2/2) du.
```

`normal_rescaledCoordinate_snd_eq_base` additionally proves that the
rescaled coordinate keeps its tangent component equal to q0.snd. Thus the
integral is an actual fixed-tangent inverse-chart normal slice, not a
straight-normal substitute or an integral over arbitrary ambient directions.

The primary theorem is
`tendsto_integral_actualInverse_normalSlice_liveGaussianCOV`.
Its only hypotheses are clean compatibility, local stratum ownership,
Gaussian-prior compatibility, literal stratum membership and M≥0. There is
no pointwise-limit, DCT-majorant, evidence floor or cell-limit hypothesis.

## Why this advances the previous DCT boundary

The existing CompactNormalDCT and MovingAmbientWeight results evaluate
x+epsilon*u. This theorem instead keeps the actual nonlinear Xi throughout.
It uses the already proved residual-along-Xi derivative limit, exact
positive-noise equivalence between the scaled-norm exponential and actual
`residualGaussianLikelihood`, and the live determinant limit.

Uniform small-noise chart validity follows from the derived owned compact
C1 cell and `norm(e(u))≤norm(e)*M`. The full determinant/prior multiplier is
continuous on that actual compact coordinate cell. Compactness supplies a
finite bound B; since the true likelihood lies in [0,1], B is an integrable
majorant on the finite normal ball. These proofs justify the passage from
actual pointwise COV integrands to their integral limit.

The raw target-to-ambient equivalence needed for owned-cell extraction is
constructed internally as the inverse of the existing product derivative
equivalence. No new atlas or chart is input.

## Scope

The base determinant remains explicit, ready for a separately checked
`Dphi(w0)=id` calibration. This proof neither assumes nor needs its value.
The normal truncation M is fixed before epsilon→0. No tangent-cell DCT,
expanding-normal-domain limit, intrinsic G_q summability, global
numerator/denominator asymptotic, or normalized posterior theorem is claimed.

## Validation

From repository root:

```text
lake env lean Research/NoiseSelectedRectification/P2ActualInverseNormalDCT.lean
```

Focused check succeeds without warnings. Both theorem boundaries are
exactly `propext`, `Classical.choice`, `Quot.sound`; no sorry or user axiom
occurs. A normal-path olean was emitted for downstream compilation.

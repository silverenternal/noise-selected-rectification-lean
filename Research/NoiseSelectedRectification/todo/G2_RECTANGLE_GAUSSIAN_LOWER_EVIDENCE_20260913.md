# Derived rectangle Gaussian lower integral

Source: `P2RectangleGaussianLower.lean`.
Blueprint: `todo/G2_RECTANGLE_GAUSSIAN_LOWER_BLUEPRINT_20260913.md`.
Check log: `todo/G2_RECTANGLE_GAUSSIAN_LOWER_CHECK_20260913.log`.

`exists_rectangleGaussian_integral_ge_noise_pow` proves, for fixed
`e:E≃L[ℝ] A×T`, centers a0,t0, r>0 and L≥0, that there exists c>0 with

```text
c epsilon^finrank(A) ≤
  integral_(e^-1(closedBall(a0,r)×closedBall(t0,r)))
    exp(-(L norm((e w).fst-a0))^2/(2 epsilon^2)) dw
```

for all 0<epsilon≤r. It has no integral, measure or budget lower-bound
hypotheses and retains the cases L=0 and finrank(A)=0.

The proof constructs

```text
c = HaarScalar(e) * exp(-L^2/2)
      * volume_A(ball(0,1)) * volume_T(closedBall(t0,r)).
```

HaarScalar(e) is obtained from the actual linear pushforward of volume and
proved strictly positive. The two ball volumes are strictly positive and
finite, including zero-dimensional spaces. On the smaller normal ball of
radius epsilon the Gaussian is at least exp(-L²/2). Exact additive-Haar
closed-ball scaling supplies epsilon^finrank(A), normal integral monotonicity
places this ball inside the radius-r rectangle, and Fubini supplies the
fixed tangent factor.

Two supporting theorems expose the pointwise estimate and normal-ball
integral lower bound. The main theorem performs the full coordinate
transport and rectangle integral calculation.

This is the analytic lower-integral component for the actual inverse-cell
evidence assembler. It does not itself assert a bound on the nonlinear
residual or the live Jacobian/prior multiplier; those must be proved from
the actual Xi chart before applying this result.

Focused Lean verification exits 0 without warnings. All three printed
axiom boundaries are exactly `propext`, `Classical.choice`, `Quot.sound`.
No `sorryAx` or user axioms occur. The normal Lake-path olean is available
for the actual evidence assembler.

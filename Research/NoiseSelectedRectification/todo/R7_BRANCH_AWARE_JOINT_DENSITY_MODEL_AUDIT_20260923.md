# R7 branch-aware joint-density model audit — 2026-09-23

Status: **finite fixed-normal component proved; full physical joint posterior
transport remains unproved.**

## Certified artifact

`R7BranchAwareFixedNormalModel20260923.lean` introduces
`TwoSignFixedNormalModel`.  It retains, separately for each sign,

- an invertible normal matrix `A_s`;
- an affine normal centre `c_s`; and
- a common positive precision.

Its checked theorem
`integral_branchNormalKernel_normalCoordinate_eq` proves, for every continuous
observable `h`, the literal per-sign COV identity

\[
\int h(A_s(y-c_s))e^{-\lambda\lVert A_s(y-c_s)\rVert^2/2}\,dy
=|\det A_s|^{-1}\int h(w)e^{-\lambda\lVert w\rVert^2/2}\,dw.
\]

Thus the reciprocal determinant in equation (58) of
`manuscript/r2_beta_phase/log_tail_branch_fixed_matrix_polynomial_phase_extension.tex`
is a kernel-checked normal-coordinate density weight for this fixed model.
`positive_branch_mass_eq_weight_ratio` also gives the resulting finite,
normal-kernel sign ratio.

Focused verification:

```sh
lake env lean Research/NoiseSelectedRectification/R7BranchAwareFixedNormalModel20260923.lean
```

passed on 2026-09-23.  The printed axioms contain only Lean's standard trusted
axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorryAx`.

## What this does not establish

This artifact does **not** prove the manuscript's complete equation (58), or
any R7 physical posterior law.  The missing assertions are precise:

1. Define the actual physical prior on `(X,Y)` and prove that its likelihood
   tilt is a finite, positive measure with the claimed normalizer.
2. Give a measurable allocation of the two half-lines (`X >= 0` and `X < 0`),
   including the null/zero boundary convention.
3. Prove a parameter-dependent Fubini and COV theorem for
   `W = F(X,Y)/epsilon`; this must combine the `X` density, the two matrices,
   and the physical likelihood.  The present theorem only transports the
   normal `Y` coordinate with fixed sign and fixed `x` data.
4. Identify the resulting pushforward with the explicit `(sign, |X|, W)` or
   `(sign, u, W)` density, including its `x`-dependent factor and its actual
   normalizer.
5. Establish a.e. convergence and unit mass of that explicit density before
   invoking Scheffe/TV.  The scalar-tail modules alone do not supply this
   joint-density identification.

Accordingly this is evidence for a finite-dimensional **atom**, not a proof
of the R7 manuscript theorem, an NSR-S theorem, or a publication claim.

## Registration boundary

The new Lean module is deliberately unregistered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean` pending parent review and ledger placement.

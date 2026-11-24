# R4 fused-boundary quantitative atom: independent audit

Status: **passed as a scoped scalar analytic audit.**

Audited target:
`R4_COALESCING_CONTACT_FUSED_BOUNDARY_EVIDENCE_20260914.md`.
This audit checks the four claimed analytic links: the derivative envelope,
the uniform normalizer floor, the normalization-to-TV calculation, and the
subcritical deduction for the actual rescaled law.  It does not audit
literature priority, novelty, manuscript readiness, multidimensional
extensions, or a general normal-form assertion.

## Derivative and envelope

For

```text
h_t(y) = exp(-y^(2m) (y-t)^(2n) / 2),
```

direct differentiation gives

```text
partial_t h_t(y)
 = n y^(2m) (y-t)^(2n-1) h_t(y).
```

The sign is positive because differentiating `(y-t)^(2n)` contributes
`-2n(y-t)^(2n-1)`, which cancels the minus sign in the exponential.  No
factor of two is omitted.

When `abs(t) <= 1` and `abs(y) > 2`,

```text
abs(y-t) >= abs(y)/2,
y^(2m) (y-t)^(2n) / 2 >= 2^(-2n-1) abs(y)^(2(m+n)).
```

Together with `abs(y-t) <= abs(y)+1`, this is exactly the tail part of
`q_(m,n)`.  On `abs(y) <= 2`, the stated constant
`n 2^(2m) 3^(2n-1)` is the direct product bound.  The tail is a polynomial
times `exp(-c abs(y)^(2p))`, `c>0`, so `J_(m,n)` is finite.  The ordinary
mean-value theorem along the segment from `0` to `lambda` therefore yields

```text
||h_lambda-h_0||_1 <= J_(m,n) abs(lambda).
```

This verifies (F1), since `H(0)=C_p` pointwise.

## Denominator and TV constants

For `abs(lambda) <= 1` and `abs(y) <= 1`,

```text
y^(2m)(y-lambda)^(2n)/2 <= 2^(2n-1),
```

so integration on an interval of length two gives exactly

```text
H(lambda) >= 2 exp(-2^(2n-1)) = b_(m,n).
```

For positive integrals `A=int f`, `B=int g`, the checked inequality is

```text
||f/A-g/B||_1 <= 2 ||f-g||_1/A.
```

Indeed, split at `g/A`; the second term is
`|A-B|/A <= ||f-g||_1/A`.  With the record's convention
`d_TV=||.||_1/2`, its application to `f=h_lambda`, `g=h_0` is

```text
d_TV(Pi_lambda,Pi_0)
 <= ||h_lambda-h_0||_1/H(lambda)
 <= J_(m,n) abs(lambda)/b_(m,n).
```

Thus (F2) has the correct factor.  In particular, the apparent factor two
in the displayed normalization inequality cancels when passing to total
variation.

## Actual-law deduction

Set `delta=epsilon^(1/p)` and `lambda=tau/delta`.  Once `lambda -> 0`, the
condition `abs(lambda)<=1` holds eventually, so the compact window `K=[-1,1]`
in R4 T1/T2 applies.  Its envelope is

```text
g_1(y)=1_{abs(y)<2}+exp(-2^(-2n-1) abs(y)^(2p)),
```

and global `L_rho`-Lipschitzness gives

```text
||rho(delta .)h_lambda-rho(0)h_lambda||_1
 <= L_rho delta int |y| g_1(y) dy = L_rho M_1 delta.
```

The target normalizer here is at least `rho(0)b_(m,n)`.  For sufficiently
small `delta`, the actual normalizer is at least half that value.  Hence the
first triangle-leg in TV is bounded by

```text
2 L_rho M_1 delta/(rho(0)b_(m,n)).
```

Adding (F2) produces exactly (F4); applying the same triangle inequality
without rates proves (F3).  The evidence statement correctly requires
`rho(0)>0` and only claims the quantitative form for globally Lipschitz
priors.

## Reproducibility checks

The following numerical quadrature checks passed for
`(m,n)=(1,1),(1,2),(2,4),(3,1)` and
`lambda in {-1,-0.4,0.25,1}`: the evidence bound, the denominator floor,
and the TV bound all held.  These checks are sanity evidence only; the
argument above is the proof audit.

```sh
python3 - <<'PY'
# scipy quadrature of H, J, and the L1 distance for the stated cases
PY
lake build Research.NoiseSelectedRectification.R4CoalescingContactLeanAtoms
```

The Lean module replayed successfully.  It formalizes scale algebra only,
not the integral estimates audited here, and reported only the standard
trusted axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Decision

No mathematical correction to (F1)--(F4) is required.  The fused-boundary
record is valid only at the explicit scalar scope it states.  It should not
be used to upgrade a literature-priority or submission-readiness status.

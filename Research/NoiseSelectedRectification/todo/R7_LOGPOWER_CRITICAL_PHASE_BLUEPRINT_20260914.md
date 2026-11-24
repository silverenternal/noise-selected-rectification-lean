# R7 log-power critical phase blueprint

Status: **conventional proof atom in progress.**  This is a fixed-family
extension blueprint, not a priority or submission-readiness claim.

## Exact target

Use the R7 critical tangential amplitude

```text
a(x) = exp(-x^2/2) sqrt(1+x^2)
```

and replace its normal coefficient by

```text
c_eta(x) = [log(e+x^2)]^eta,  eta in R.
```

For `F_eta(x,y)=a(x)c_eta(x)y`, the proposed cutoff is the large root

```text
T - log(1+T) - 2 eta log(log(e+T)) = 2 log(1/epsilon).
```

The three candidate normalizer scales are respectively

```text
eta < 1: epsilon (log T)^(1-eta) / ((1-eta) sqrt(2 pi))
eta = 1: epsilon log log T / sqrt(2 pi)
eta > 1: epsilon H_eta(infinity) / sqrt(2 pi),
```

where

```text
H_eta(t) = integral_0^t [v(1+v)]^(-1/2)[log(e+v)]^(-eta) dv.
```

Thus the `eta=1` scale is `epsilon log log log(1/epsilon)`.

## Atomic proof route

| atom | required check | disposition |
|---|---|---|
| A1 | Exact Gaussian normal integration, producing `K_L=integral w_eta D_L`. | direct identity |
| A2 | Locate the large cutoff and establish `T_L=2L+log(2L)+2 eta log log(2L)+o(1)`. | elementary scalar asymptotic |
| A3 | Prove `K_L/H_eta(T_L)->1` for `eta<=1`; use dominated convergence for `eta>1`. | transition-window estimate |
| A4 | Derive the divergent integral phases of `H_eta`. | one-variable comparison |
| A5 | For `eta<=1`, use exact cumulative-mass coordinate `H_eta(X^2)/H_eta(T_L)` and prove joint TV with `F/epsilon`. | density plus Scheffe |
| A6 | For `eta>1`, prove the tight joint `(X,F/epsilon)` TV limit. | bounded convergence plus Scheffe |

The self-contained proof source is
`manuscript/r2_beta_phase/log_tail_logpower_critical_phase_standalone.tex`.

## Boundaries to audit

The coordinate in A5 is intentionally the exact cumulative-mass coordinate;
replacing it by a rough iterated-log coordinate requires a separate TV
pushforward argument.  The factor `log(e+x^2)` avoids a zero-side singularity
and differs from `log(1+x^2)` only by a lower-order tail correction.  This
atom must not be represented as a general slowly-varying theorem, a Lean
formalization, an NSR-S bridge, or a novelty result without a source audit.

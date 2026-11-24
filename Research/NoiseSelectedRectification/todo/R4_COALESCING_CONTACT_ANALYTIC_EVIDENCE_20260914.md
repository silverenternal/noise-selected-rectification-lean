# R4 coalescing-contact analytic evidence

Status: **T1 verified; T2 verified; M1 verified; priority unverified.**

Current-scope note (2026-09-14): this file remains the proof audit for
T1/T2/M1 only. Its former open T3 discussion is historical to this proof
component; the separate moving-domain proof in
`R4_COALESCING_CONTACT_T3_EVIDENCE_20260914.md` now passes T3. The fused-end
quantitative atom is separately recorded in
`R4_COALESCING_CONTACT_FUSED_BOUNDARY_EVIDENCE_20260914.md`.

This is a conventional real-variable proof audit for the exact scalar model
in `R4_COALESCING_CONTACT_TRANSITION_CANDIDATE_20260914.md`.  It establishes
only the three statements labelled T1, T2, and M1 there.  It makes no
priority, novelty, publication, multidimensional, or NSR-S claim.  In
particular, the separated original-variable expansion T3 is not recorded as
proved here: it needs an additional two-parameter error estimate.

## Statement with hypotheses

Let `m,n` be positive integers, `p=m+n`, and let `rho : R -> [0,infty)` be
bounded and continuous with `rho(0)>0`.  For `eps>0`, set

```text
delta = eps^(1/p),
h_lambda(y) = exp(-y^(2m) (y-lambda)^(2n)/2),
H(lambda) = integral_R h_lambda(y) dy,
A_delta(lambda) = integral_R rho(delta y) h_lambda(y) dy.
```

The original evidence at `tau=delta lambda` is exactly

```text
E_{eps,delta lambda}(R) = delta A_delta(lambda).          (E)
```

Indeed `x=delta y` gives `dx=delta dy` and

```text
(delta y)^(2m)(delta y-delta lambda)^(2n)/(2 eps^2)
 = y^(2m)(y-lambda)^(2n)/2,
```

because `delta^(2p)=eps^2`.  There is no asymptotic approximation in (E).

For every compact `K` in `R`, as `delta -> 0`,

```text
sup_{lambda in K}|A_delta(lambda)-rho(0)H(lambda)| -> 0, (T1a)
sup_{lambda in K} d_TV(P_delta,lambda, Pi_lambda) -> 0, (T2a)
```

where `P_delta,lambda` has density
`rho(delta y)h_lambda(y)/A_delta(lambda)` and `Pi_lambda` has density
`h_lambda(y)/H(lambda)`.  Thus (T1a), together with (E), is T1; (T2a) is T2
for the law of `X/(eps^(1/p))`.

Finally, with

```text
C_k = integral_R exp(-abs(u)^(2k)/2) du,
```

one has, as `lambda -> +infinity`,

```text
H(lambda) = C_m lambda^(-n/m) + C_n lambda^(-m/n)
            + o(lambda^(-n/m)+lambda^(-m/n)).            (M1)
```

All constants here use the exponent `/2` in the model; no omitted factor of
two is present.

## Uniform envelope and compact evidence convergence

Write `K subset [-L,L]`, enlarging `L` so that `L>=1`.  If `|y|>=2L` and
`lambda in K`, then `|y-lambda|>=|y|/2`; hence

```text
h_lambda(y) <= exp(-2^(-2*n-1) |y|^(2p)).                (1)
```

The function

```text
g_L(y) = 1_{|y|<2L} + exp(-2^(-2*n-1)|y|^(2p))
```

is an integrable simultaneous envelope for `h_lambda`, and every polynomial
moment needed below is also integrable against it.  This proves, in
particular, that `0 < H(lambda) < infinity`.

For completeness, `H` has a compact-uniform positive lower bound without
appealing to continuity of the parameter integral.  On `|y|<=1`,

```text
y^(2m)(y-lambda)^(2n)/2 <= (1+L)^(2n)/2,
```

so

```text
inf_{lambda in K} H(lambda)
 >= 2 exp(-(1+L)^(2n)/2) =: h_K > 0.                     (2)
```

Let `M=||rho||_infinity`.  Given `eta>0`, choose `R>=2L` so that
`2M integral_{|y|>R}g_L(y)dy < eta/2`.  Uniform continuity of `rho` on a
neighborhood of zero supplies `delta_0>0` such that
`|rho(delta y)-rho(0)| < eta/(2 integral_{|y|<=R}g_L)` for
`0<delta<delta_0` and `|y|<=R`.  Splitting at `R` gives

```text
sup_{lambda in K} integral_R |rho(delta y)-rho(0)|h_lambda(y)dy < eta.
                                                                    (3)
```

This is uniform `L1` convergence of the unnormalised scaled densities and
immediately proves (T1a).  The proof needs boundedness of `rho` for the tail;
mere continuity and positivity at zero would not be enough for this stated
global evidence theorem.

If `rho` is globally Lipschitz with constant `L_rho` (as for the standard
Gaussian), (3) has the explicit rate

```text
sup_{lambda in K} ||rho(delta .)h_lambda-rho(0)h_lambda||_1
 <= L_rho delta integral_R |y|g_L(y)dy = O_K(delta).     (4)
```

For a general bounded continuous density, (3), rather than an `O(delta)`
claim, is the justified conclusion.

## Normalized-law total variation

Put `f_delta,lambda=rho(delta .)h_lambda`,
`g_lambda=rho(0)h_lambda`, `A=int f`, and `B=int g`.  From (2),
`B>=rho(0)h_K`.  Equation (3) implies `A>=rho(0)h_K/2` for all sufficiently
small `delta`, uniformly over `K`.  The elementary normalization inequality

```text
||f/A-g/B||_1 <= 2 ||f-g||_1/A                           (5)
```

follows by adding and subtracting `g/A` and using `|A-B|<=||f-g||_1`.
Together with (3), it yields (T2a); with the convention
`d_TV(mu,nu)=||dmu/dy-dnu/dy||_1/2`, the right hand side is at most
`||f-g||_1/A`.  Formula (4) consequently gives compact-uniform TV rate
`O_K(delta)` for a globally Lipschitz prior.

This also checks the claimed bounded-test-function formulation: uniformly in
`lambda in K`, the absolute expectation difference is bounded by
`2||test||_infinity d_TV(P_delta,lambda,Pi_lambda)` for every bounded
measurable test function `test`.

## Separated-end matching proof

Assume `lambda>0` and split the real line into

```text
D_0=(-infinity,lambda/3],
D_1=[2lambda/3,infinity),
D_mid=(lambda/3,2lambda/3).
```

For `D_0`, use `u=lambda^(n/m)y`.  Its contribution divided by
`lambda^(-n/m)` is

```text
I_0(lambda) = integral_{u<=lambda^(1+n/m)/3}
 exp(-u^(2m)(1-lambda^(-1-n/m)u)^(2n)/2) du.             (6)
```

For each fixed `u`, its integrand tends to `exp(-u^(2m)/2)`.  On the domain
in (6), for `u>=0` the parenthesis is at least `2/3`, and for `u<0` it is at
least one.  Thus it is dominated by the integrable function
`exp(-(2/3)^(2n)u^(2m)/2)`.  Dominated convergence, including the expanding
indicator of the domain, gives

```text
I_0(lambda) -> C_m.                                      (7)
```

For `D_1`, put `v=lambda^(m/n)(y-lambda)`.  Its contribution divided by
`lambda^(-m/n)` is

```text
I_1(lambda) = integral_{v>=-lambda^(1+m/n)/3}
 exp(-v^(2n)(1+lambda^(-1-m/n)v)^(2m)/2) dv.             (8)
```

On this domain the parenthesis is at least `2/3`; the same dominated
convergence argument gives

```text
I_1(lambda) -> C_n.                                      (9)
```

On the middle interval, both `|y|` and `|y-lambda|` are at least
`lambda/3`, so

```text
0 <= integral_Dmid h_lambda(y)dy
 <= lambda exp(-lambda^(2p)/(2*3^(2p))).                 (10)
```

The right side is `o(lambda^(-n/m)+lambda^(-m/n))`.
Combining (7)--(10) proves M1 with exactly the two stated constants.

The substitution powers are therefore checked as follows:

| Root | local change | Jacobian | limiting kernel | contribution |
| --- | --- | --- | --- | --- |
| `0` | `u=lambda^(n/m)y` | `lambda^(-n/m)` | `exp(-u^(2m)/2)` | `C_m lambda^(-n/m)` |
| `lambda` | `v=lambda^(m/n)(y-lambda)` | `lambda^(-m/n)` | `exp(-v^(2n)/2)` | `C_n lambda^(-m/n)` |

For the project pair `(m,n)=(2,4)`, M1 is
`C_2 lambda^(-2)+C_4 lambda^(-1/2)+o(lambda^(-1/2))`; the quartic contact
term dominates, as expected.

## What this does and does not prove about T3

The verified results concern (i) compact `lambda` at the critical scale and
(ii) the canonical profile as `lambda` becomes large.  They do **not** by
themselves prove the displayed T3 in the candidate note.  To obtain T3 for
an arbitrary path `tau -> 0`, `tau/delta -> infinity`, one must prove that
the replacement of `rho(delta y)` by the appropriate separate local values
`rho(0)` and `rho(tau)` is little-o of the corresponding two contributions,
while controlling the exterior simultaneously in `(eps,tau)`.

That statement is not proved by the T1/T2/M1 argument in this file. It has
now been supplied by the separate two-parameter proof in
`R4_COALESCING_CONTACT_T3_EVIDENCE_20260914.md`; this historical analytic-core
record remains limited to T1/T2/M1.

## Audit decision

The analytic core T1, T2, and M1 is complete under the listed scalar
hypotheses; T3 and the fused-boundary refinement now have their separately
audited evidence named above. The result remains a classical-looking explicit
asymptotic family. `R4_COALESCING_CONTACT_PRIMARY_TEXT_RECOVERY_20260914.md`
still records relevant primary precedents and does not establish absence of a
subsuming theorem. The only defensible priority status is `priority
unverified`.

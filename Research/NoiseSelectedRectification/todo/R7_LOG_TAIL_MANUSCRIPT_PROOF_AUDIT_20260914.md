# R7 log-tail self-contained manuscript proof audit

Status: **mathematical theorem passes this manuscript-to-repair audit;
publication-source traceability remains blocked.**

Scope: this is an adversarial read of
`manuscript/r2_beta_phase/log_tail_main.tex` and
`manuscript/r2_beta_phase/log_tail_section.tex` against the completed
exact-family proof record
`R2_BETA_LOG_TAIL_PROOF_REPAIR_20260914.md`.  It assesses the displayed
fixed Gaussian family only.  It does not establish priority, novelty,
generality beyond that family, a joint posterior limit, or submission
readiness.

## Mathematical statement and normalization: passed

The manuscript defines the same fixed family as the repair record:

```text
a_alpha(x) = exp(-x^2/2) (1+x^2)^alpha,
F_alpha(x,y) = a_alpha(x)y.
```

Its equations (1)--(2) reproduce the exact reduction
`Z_alpha(epsilon)=epsilon K_L/sqrt(2 pi)`, with
`f_alpha(t)=t^(-1/2)(1+t)^(-alpha)` and the same soft cutoff.  The
two-to-one transformation from (X) to (X^2) has the correct factor:
there is no missing factor of two.  Evenness also proves the asserted fair,
independent sign conditional on (X^2).

## Regime audit: passed

| regime | checked manuscript argument | disposition |
| --- | --- | --- |
| `alpha > 1/2` | integrability of (f_alpha), dominated convergence, correctly normalized limiting (X) density | passed |
| `alpha < 1/2` | positive derivative lower bound, unique cutoff, relative-strip control, exponentially suppressed outer tail, scaled (X^2/T_L) density | passed |
| `alpha = 1/2` | exact (u=log(1+t)) pushforward, (h-1) integrability, (K_L=A+O(1)), exact (R_L) density | passed |

For `alpha<1/2`, equations (5)--(8) have the correct order of limits:
fix `delta`, let (L) tend to infinity, then send `delta) to zero.
The transition bound is genuinely relative and has normalized size
(O_alpha(delta)).  This resolves the old fixed-width-strip gap.
Equation (11) has the correct sign and gives the a.e. cutoff limit used in
equation (12).

For `alpha=1/2`, equations (13) and (17) agree with the repair record.
The manuscript uses (O(M/T)), rather than the previously over-specific
`2M/T` bound, for a fixed (t)-window.  This is correct.  The displayed
(R_L) density is normalized, converges a.e. to
(mathbf 1_{(0,1)}), and its accompanying tail/relative-window statements
are consistent with the (O(1/A)) tail bound.

## Total variation: passed

Each Scheffe application has its required premises:

1. In the integrable branch, the finite-(L) and limiting (X) laws are
   probability densities with a.e. convergence.
2. In the `alpha<1/2` branch, (p_L) and
   (kappa v^{kappa-1}mathbf1_{(0,1)}(v)) are probability densities; the
   fair-sign square-root pushforward has the correct density
   (lvert yvert p_L(y^2)).
3. In the critical branch, the exact logarithmic-coordinate density
   (q_L) and (mathbf1_{(0,1)}) are probability densities.  Exact
   sign independence transfers TV convergence to the product law.

No asserted TV statement is silently upgraded to a joint ((X,Y)) result.

## Source and release gate: blocked

The mathematical scope language in both manuscript files is accurate: it
expressly excludes a general noncompact-fibre theorem, perturbation
stability, NSR-S, priority, and firstness.  The primary-source comparison is
also suitably conditional in substance.

The manuscript now has reader-facing bibliography entries for
Maslov--Fedoryuk, Chebotarev, and Watanabe, and its citations compile on the
final audit run.  The TODO path is therefore supplementary internal evidence,
rather than the sole source locator. It remains the case that this is not a
decisive theorem-level priority comparison. The May 2000 Watanabe author
manuscript and the recovered published 2001 Theorems 1--2 are non-including
at their displayed scopes; the direct published-text record is
`R7_WATANABE_2001_JOURNAL_COMPARATOR_20260914.md`. Further direct comparators
remain unresolved. This blocks the literature and publication gates while
leaving the exact-family proof disposition unchanged.

## Disposition

The self-contained theorem proof is acceptable for the stated exact family.
Before any external release, complete the pending primary-text comparison and
add theorem/page-specific comparison detail where required; retain the status
`priority_unverified` until that comparison is decisive.

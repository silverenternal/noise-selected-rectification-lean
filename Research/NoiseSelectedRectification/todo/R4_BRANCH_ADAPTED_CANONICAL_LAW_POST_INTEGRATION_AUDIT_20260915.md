# Post-integration audit: R4 branch-adapted canonical law

Date: 2026-09-15

Status: **passed after traceability repair; `priority_unverified`.**

This is an independent post-integration audit of
`manuscript/r4_coalescing_contact/main.tex`, Theorem
`thm:branch-adapted-canonical-law`, against
`R4_BRANCH_ADAPTED_CANONICAL_LAW_EVIDENCE_20260915.md` and
`R4_BRANCH_ADAPTED_CANONICAL_LAW_INDEPENDENT_AUDIT_20260915.md`. It makes no
normal-form, multidimensional, priority, novelty, journal, or submission
claim.

## Statement and normalization

The integrated theorem has the audited literal scope: positive integers
`m,n`, bounded nonnegative globally `alpha`-Holder `rho` with `rho(0)>0`,
`0<alpha<=1`, `delta=delta_epsilon`, and `tau=delta lambda`. Its definition
of `q_(tau,lambda)` selects `rho(0)` on the root-0 Voronoi half and
`rho(tau)` on the other half. It defines `Q_(epsilon,tau)` as the probability
law proportional to `q h_lambda`, and (12) displays the same target
normalizer explicitly. Thus its target is the audited normalized
branch-adapted law, rather than the earlier single-weight `Pi_lambda` law.

The condition `|tau|<=r_star`, the `A_alpha=0` convention, and

```text
eta_epsilon = 2 A_alpha D_(m,n,alpha) delta_epsilon^alpha / rho(0)
```

all agree exactly with the evidence and independent audit. The proof obtains
`rho(tau)>=rho(0)/2`, hence `int q h_lambda >= rho(0)H(lambda)/2`; therefore
the factor two in `eta_epsilon` is necessary and correct. With
`F=rho(delta .)h_lambda` and `G=q h_lambda`, it proves
`int F >= (1-eta_epsilon) int G` before using
`d_TV(F/int F,G/int G)<=||F-G||_1/int F`. This gives precisely the integrated
TV bound `eta_epsilon/(1-eta_epsilon)` when `eta_epsilon<1`.

The final remark correctly limits the result: fixed sufficiently small
nonzero `tau` is admitted only because the target retains `rho(tau)` at the
second contact. It does not extend the former `Pi_lambda` conclusion beyond
the coalescing regime recorded in the preceding necessary-condition remark.

## Moment proof check

For `L>=2`, the manuscript's midpoint split and the two rescalings yield the
audited half-line powers `L^(-n(alpha+1)/m)` and
`L^(-m(alpha+1)/n)`. The lower root intervals have radii `L^(-n/m)` and
`L^(-m/n)`. They are disjoint because both radii are strictly below one, so
their sum is strictly below two and the root separation is `L>=2`. On each
interval the other factor is at most `3L/2`, yielding the two stated lower
terms for `H(L)`. Dividing gives bounded relative contributions and proves
the uniform contact-relative moment bound (11).

The original standalone independent-audit text had one nonessential
inaccurate sentence saying that both radii are at most `1/2` for `L>=2`.
This is false for arbitrary positive `m,n` (for example, `L^(-n/m)` can
exceed `1/2`). The text has since been corrected to the valid strict-below-one
argument. The corrected disjointness argument above is sufficient, and all
subsequent constants and conclusions remain valid.

## Fresh reproducibility check

From `manuscript/r4_coalescing_contact`, this audit ran

```text
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

Both runs passed. `main.pdf` has 8 pages; `main.log` has no LaTeX warning,
overfull/underfull, undefined-reference, or error diagnostic. `pdffonts`
reports all fonts embedded. Pages 6--7 were rendered at 150 dpi and visually
checked: Theorem 10, equations (11)--(13), its proof, and the limiting remark
are legible with no clipping or overlap.

Fresh build hashes:

```text
main.tex  f013b31dee3695082f9ce35a4989d0a72e225590050e03297cc9e188dbd5a21c
main.pdf  10557a84bcb16fcea9ffcd0fd43d909fbf03f1cb0f2323beeeab48be11e14ee7
```

## Traceability repair and final recheck

The initial audit found that the manuscript's `Scope and priority boundary`
did not name this newly integrated theorem or its supporting records. This
was repaired after the initial audit. The final source now says that the
branch-adapted theorem is supported by its September 15 analytic evidence,
independent audit, and post-integration audit, and identifies its distinct
nearest-contact target and fixed-small-separation boundary.

This recheck also confirms the correction in the standalone independent
audit: the root radii are stated as strictly below one, so their sum is
strictly below the centre separation for `L>=2`; the `3L/2` bounds are now
shown explicitly. These statements are valid for all positive `m,n`.

A fresh independent `pdflatex -interaction=nonstopmode -halt-on-error
main.tex` run passed after both repairs. The rendered seventh page was checked
again: the added traceability paragraph is fully visible, has no overlap or
clipping, and preserves the manuscript's priority limitation. This closes the
post-integration workflow audit, while leaving the theorem's external
priority status `priority_unverified`.

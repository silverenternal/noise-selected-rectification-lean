# R7 branch-joint posterior common-measure model audit — 2026-09-23

## Scope

`R7BranchJointPosteriorCommonMeasure20260923.lean` introduces the minimal
physical density model required to make the earlier square/sign transport
interface meaningful.  The physical state is `Bool × X`: the Boolean retains
the two inverse-square branches, and both finite-noise and candidate densities
are real functions against the *same supplied measure* `μ` on that space.

## Kernel-checked results

1. A shared positive normalizer cancels pointwise:
   \[
   \left\|\frac{r}{Z}-\frac{c}{Z}\right\|
   = Z^{-1}\lVert r-c\rVert,\qquad Z>0.
   \]
2. Consequently the density-form TV expression is exactly
   \[
   \operatorname{TV}_\mu(r/Z,c/Z)
   =\frac{1}{2Z}\int\lVert r-c\rVert\,d\mu.
   \]
3. If a separately established raw common-measure `L¹` identity is
   `∫ ‖r_n-c_n‖ = 2 tail_n`, then TV is exactly
   `tail_n / normalizer_n`.

Focused verification:

```sh
lake env lean R7BranchJointPosteriorCommonMeasure20260923.lean
```

The three printed declarations use only Lean's standard trusted axioms
(`propext`, `Classical.choice`, `Quot.sound`); there is no `sorryAx`.

## Boundary retained

This does **not** construct the R7 physical reference measure from `(x,y)`,
prove that either displayed density integrates to one, identify the raw
posterior, prove the square/sign weighted pushforward, or derive the raw L1
tail identity.  In particular, it does not convert `x ↦ x²` by an unweighted
COV.  To feed this model into
`R7SquareSignJointLawTransport20260923.lean`, an instantiation must still
prove the relevant weighted joint-law equality and physical pushforward.

Status: **proved normalization algebra; R7 physical posterior identification
remains priority_unverified.**

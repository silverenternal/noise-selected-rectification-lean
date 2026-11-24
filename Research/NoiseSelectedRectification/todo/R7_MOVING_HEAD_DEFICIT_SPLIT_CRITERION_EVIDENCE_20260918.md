# R7 moving-head deficit: literal split criterion (2026-09-18)

`R7MovingHeadDeficitSplitCriterion20260918.lean` is a kernel-checked atom
using the actual equation-(49) weight and soft cutoff.  It defines
`movingHeadDeficit L T` as the finite integral of
`criticalWeightedDeficit L` on `Ioc 0 T`, and proves the exact identity

```text
D(L,T) = ∫_{0}^{T/2} loss(L,t) dt + ∫_{T/2}^{T} loss(L,t) dt
```

for every nonnegative root pair.  It then proves the concrete Cauchy/tail
criterion: along any root sequence, if the two displayed half-integrals each
tend to zero, then the full literal moving-head deficit tends to zero.  The
proof uses only `setIntegral_union`, the already established finite-head
integrability, and `Tendsto.add`; there is no abstract replacement sequence and
no hidden convergence assumption.

This does not close R7.  The unresolved analytic obligations are now isolated
as the two actual half-integral limits (or a stronger parameter-stable
majorant implying them).  Existing first-half domination is only by a fixed
integrable kernel and hence gives boundedness, not vanishing; the second-half
estimate is likewise only uniformly bounded.  The parent R7 gate therefore
remains `priority_unverified`.

Validation:

```text
lake env lean Research/NoiseSelectedRectification/R7MovingHeadDeficitSplitCriterion20260918.lean
```

The file elaborates with no `sorryAx` in its two exported declarations.

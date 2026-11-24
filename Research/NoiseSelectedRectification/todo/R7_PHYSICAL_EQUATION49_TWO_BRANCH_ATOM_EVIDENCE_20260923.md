# R7 physical prefactor / equation-(49) two-branch atom — 2026-09-23

`R7PhysicalEquation49TwoBranchAtom20260923.lean` kernel-checks the analytic
coordinate identity that was previously missing from the R7 head discussion:

\[
2(2\sqrt t)^{-1}=t^{-1/2}\qquad(t>0).
\]

`twoBranch_prefactored_equation49Kernel` retains the literal external factor
`exp(-L) / sqrt(2*pi)`, writes both `x>0` and `x<0` square branches separately,
and proves that their sum is exactly that prefactor times
`scalarEquation49K L beta`.  The branch integrals use
`scalarLogTailPhase L beta (sqrt (x^2))`, so the formula is genuinely a
function of the square coordinate on both signs.

The proof composes the checked sign-labelled square integral COV from
`R7FullSignSquarePushforward20260923` with the pointwise Jacobian identity;
there is no unweighted square-map step and no `sorry`/custom axiom.

## Exact boundary

This is a scalar **iterated-kernel** identity.  It does **not** identify the
ambient raw physical measure restricted to
`r7SelectedRootPhysicalHead T n`, nor its omitted complement, with either
side.  In particular it does not yet supply the required restriction/Fubini
and common-normalizer argument that would turn the equation-(49) critical
tail into a physical omitted-head mass.  It therefore does not establish
physical `L1`/TV convergence or a posterior/candidate comparison.

## Replay

```sh
cd /home/hugo/codes/noise-selected-rectification-lean
lake env lean R7PhysicalEquation49TwoBranchAtom20260923.lean
lake build Research.NoiseSelectedRectification.R7PhysicalEquation49TwoBranchAtom20260923
rg -n '\\bsorry\\b|sorryAx' R7PhysicalEquation49TwoBranchAtom20260923.lean
```

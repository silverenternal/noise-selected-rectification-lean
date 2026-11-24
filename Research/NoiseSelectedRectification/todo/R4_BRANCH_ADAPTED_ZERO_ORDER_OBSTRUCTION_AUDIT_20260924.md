# R4 branch-adapted algebraic-kernel zero-order obstruction: semantic audit

The audited object is exactly

```text
h m n l y = exp (-(y^(2m) * (y-l)^(2n)) / 2)
```

from `R4BranchAdaptedAlgebraicKernelPrelude20260924`, with the same Lebesgue
measure `volume` used by the pending display-(13) producer. At `m=n=0`,
Lean's natural powers give `y^0 = 1` and `(y-l)^0 = 1`, hence the exact
constant `exp (-1/2)`, independently of `l` and `y`.

The proof does not infer divergence from a numerical integral approximation.
It uses Mathlib's equivalence `integrable_const_iff`, which says a constant is
integrable only when it is zero or the ambient measure is finite. Positivity
of `exp` eliminates the first case; `Real.volume_univ` eliminates the second.

This falsifies only an over-broad statement quantified over all natural
orders. The registered pending target already requests `0 < m` and `0 < n`;
the obstruction supports that restriction and is not evidence against it. No
assertion about `(0,n)` or `(m,0)` with exactly one positive order is made.

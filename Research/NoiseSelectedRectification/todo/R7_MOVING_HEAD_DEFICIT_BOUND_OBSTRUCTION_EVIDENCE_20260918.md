# R7 moving-head deficit: bound-only obstruction (2026-09-18)

`R7MovingHeadDeficitBoundObstruction20260918.lean` is a kernel-checked
logical audit of the current scalar R7 estimates.  It defines
`alternatingBound n = 0` on even `n` and `1` on odd `n`, and proves:

* `0 ≤ alternatingBound n` for every `n`;
* `alternatingBound n ≤ 1` for every `n`;
* `alternatingBound` does not tend to `0` along `atTop`.

The last item is proved directly from the metric characterization of
`Tendsto`, by evaluating at the odd index `2*N+1` after an alleged
`1/2`-eventual bound.  The file has no `sorryAx`; its only reported kernel
axioms are the standard `propext`, choice, and quotient soundness.

This is a minimal obstruction, not a statement about the actual deficit
sequence.  The existing R7 head atoms provide nonnegativity and a uniform
finite bound (the full-head bridge gives a bound by the fixed literal mass
plus one), but no monotonicity, Cauchy modulus, parameter-stable integrable
majorant, or other hypothesis that rules out this oscillatory behavior.
Consequently those bounds cannot establish the deficit convergence required by
`R7MovingHeadDeficitConditionalLimit`; R7 remains `priority_unverified`.

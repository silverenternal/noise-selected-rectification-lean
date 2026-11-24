# R7 critical soft-cutoff outer limits — stage 02 semantic audit

**Artifact:** `R7CriticalDsoftPhaseLimits20260924.lean`  
**Disposition:** passed as an outer-map atom.

Both theorems apply to the literal `criticalEscapeDsoft`; there is no
surrogate logistic function and no alteration of the exponent `-1/2`.
`tendsto_criticalEscapeDsoft_one_of_tendsto_atBot` consumes a phase tending to
`atBot` and returns convergence to `1`.  Its `atTop` companion consumes a
phase tending to `atTop` and returns convergence to `0`.

The carrier and filter are generic, with the standard `NeBot` condition.
There is no map, measure, root indexing, or density assertion in this module.
In particular, it does not establish the sign of
`criticalEscapeG (A i * r) - criticalEscapeG (A i)` and does not assert a
posterior, `L¹`, or total-variation limit.

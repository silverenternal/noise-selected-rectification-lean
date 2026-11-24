# R7 normalizer parameter alignment audit (2026-09-24)

The checked Lean normalizer has literal parameters `(L,beta)` and uses
`exp(-L)` in its inner likelihood.  The named manuscript normalizer is
`scalarEquation49K L beta`, related by the exact prefactor in the registered
theorem.  `r7PhysicalNormalizerInv` is the positive ENNReal reciprocal of the
left side, as proved in `R7NormalizedFiniteWindowTransport20260923`.

This closes finite scalar normalization algebra only.  No reviewed source in
the current alignment records supplies a definition identifying manuscript
`epsilon` with `exp(-L)`, nor does it specify a discrete `L`/root convention
that would justify a critical sequence conversion.  Hence epsilon, cutoff,
and critical-root alignment remain source/type-open.

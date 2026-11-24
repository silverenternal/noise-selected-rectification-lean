# N1 energy-safe Gaussian comparison evidence (2026-09-25)

Scope is active second-stage N1/G2 only; preceding-stage QTDS/JMAA/R4/R7
artifacts count zero.

`N1EnergySafeGaussianComparison20260925.lean` proves that if two points lie in
the same radius-`eta` ball about `x`, with `eta ≤ 1` and
`eta * (‖x‖ + 1) ≤ 1`, then their squared energies differ by at most `4`.
Consequently their Gaussian weights differ by at most the global factor
`exp 2`.

This identifies a stronger route than accepting the unbounded centre-energy
factor: shrink each local rectangle by
`min(strengthenedRadius, 1, (‖x‖+1)⁻¹)` and rerun the relative multiplier.
The module proves the Gaussian comparison itself; the allocation and caller
composition remain separate tasks.

Focused verification passes. Both printed theorems depend only on `propext`,
`Classical.choice`, and `Quot.sound`; there is no `sorryAx`.

# N1 integrated finite-noise energy-factor obstruction evidence (2026-09-25)

Scope is active second-stage N1/G2 only. QTDS, the former JMAA submission, R4
and R7 count zero.

`N1IntegratedFiniteNoiseEnergyFactorObstruction20260925.lean` proves that the
explicit sequence

```text
ENNReal.ofReal (exp (((2*n)^2) / 2))
```

has no finite uniform upper bound. This kernel-checks the growth obstruction
inside the centre-factor formula. It does not assert that an existing NSR-S
allocation realizes this sequence, and it does not rule out cancellation
after multiplication by the Gaussian-weighted principal density.

Focused verification passes. Both printed theorems depend only on `propext`,
`Classical.choice`, and `Quot.sound`; there is no `sorryAx`.

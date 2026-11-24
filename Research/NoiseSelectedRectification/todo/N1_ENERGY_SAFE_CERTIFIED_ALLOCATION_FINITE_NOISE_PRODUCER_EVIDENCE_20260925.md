# N1 energy-safe certified-allocation finite-noise producer (2026-09-25)

Scope is active second-stage N1/G2 only; preceding-stage work counts zero.

`N1EnergySafeCertifiedAllocationFiniteNoiseProducer20260925.lean` composes the
joint allocation's literal physical energy-safe geometry, exact owned cells,
and energy-safe tangent integration. Under a finite uniform bound for the
reduced energy-safe factor, it produces the existing literal
`HasSameAllocationFiniteNoiseCellBound` required by the global consumer.

This closes the typed composition without changing cells, charts or owner
labels. It remains conditional on the reduced factor bound; the abstract
relative-Gram theorem is being composed to discharge its spurious `M` powers.

Focused verification passes. The printed theorem depends only on `propext`,
`Classical.choice`, and `Quot.sound`; there is no `sorryAx`.

# N1 canonical-normal lower-transfer evidence (2026-09-25)

Scope is active second-stage N1/G2 only; preceding-stage work counts zero.

`N1CanonicalNormalLowerTransfer20260925.lean` proves that a coercive lower
bound on an equal-dimensional transverse subspace transfers to the canonical
normal restriction. This supplies the linear-algebra middleware needed to
compare the moving canonical normal Gram with the fixed projected restriction
without an absolute operator-norm bound.

The literal caller must still provide equality of the relevant ranks. In the
global route this comes from exact same-owner cells together with
`HasZeroFibreStratumDimensions`; clean-stratum membership alone does not encode
rank constancy.

Focused verification passes. The printed theorem depends only on `propext`,
`Classical.choice`, and `Quot.sound`; there is no `sorryAx`.

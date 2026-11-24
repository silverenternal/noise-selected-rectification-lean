# G2-2 actual tail from local Gaussian envelope (2026-09-19)

`G2_2ActualTailFromLocalGaussianEnvelope20260919.lean` composes three
kernel-checked interfaces: the same-cell local Gaussian-envelope estimate
(`P2LocalGaussianEnvelopeCellBound`), countable intrinsic-cell tail transport,
and the one-way actual-tail subset bridge.  Under explicit localization,
pointwise envelope, measurability, integrability, nonnegativity, and posterior
normalization hypotheses, it proves that the literal near-level residual-tail
posterior mass tends to zero.

The theorem does not assert an allocated-cell/image equality, reverse tail
inclusion, or an unconditional NSR-S Gaussian envelope.  Those remain parent
obligations for G2-2.

Validation:

```text
lake build Research.NoiseSelectedRectification.G2_2ActualTailFromLocalGaussianEnvelope20260919
lake env lean Research/NoiseSelectedRectification/G2_2ActualTailFromLocalGaussianEnvelope20260919.lean
```

The module is registered in `lakefile.lean` and
`scripts/NSRTrustedBoundary.lean`.

Final integrated replay: FlowA 9500 jobs; trusted boundary 12641 declarations;
coverage 366 cited / 850 closure; missing and uncovered both zero. The theorem
remains conditional and does not provide global allocated-image realization.

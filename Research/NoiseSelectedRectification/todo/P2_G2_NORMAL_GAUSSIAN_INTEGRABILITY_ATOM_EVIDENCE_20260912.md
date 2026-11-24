# Evidence: normal Gaussian integrability atom (2026-09-12)

Command (from repository root):

```text
lake env lean Research/NoiseSelectedRectification/P2NSRSNormalGaussianIntegrability.lean \
  -o /tmp/P2NSRSNormalGaussianIntegrability.olean
```

Exit code: `0`.  Lean printed axioms for all four declarations; each uses
only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`:

- `integrable_realGaussian_norm`;
- `integrableOn_realGaussian_norm_mul_continuous`;
- `integrable_normalScaleEnvelope_volume_of_mem_stratum`;
- `integrable_normalScaleEnvelope_euclideanHausdorff_of_mem_stratum`.

Scope remains local normal-space integrability and is recorded as supporting
evidence for G2.  It does not close the general nonlinear area/coarea bridge
or the uniform physical-cell tail obligation.

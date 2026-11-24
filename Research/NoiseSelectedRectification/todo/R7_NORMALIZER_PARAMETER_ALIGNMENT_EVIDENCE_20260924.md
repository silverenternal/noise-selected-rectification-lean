# R7 normalizer parameter alignment evidence (2026-09-24)

Focused replay:

```sh
lake build Research.NoiseSelectedRectification.R7PhysicalNormalizerPhaseBridge20260918
lake build Research.NoiseSelectedRectification.R7NormalizedFiniteWindowTransport20260923
```

The first checks the exact iterated-integral equality; the second checks the
normalizer inverse definition and normalized-measure scaling.  No new Lean
module or registration is needed.

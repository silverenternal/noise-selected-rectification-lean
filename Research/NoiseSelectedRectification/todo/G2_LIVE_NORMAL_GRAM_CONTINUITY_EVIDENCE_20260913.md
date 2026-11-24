# Evidence: live normal-Gram continuity (conditional)

`Research/NoiseSelectedRectification/P2LiveNormalGramContinuity.lean` was
checked with:

```text
lake env lean Research/NoiseSelectedRectification/P2LiveNormalGramContinuity.lean
```

The theorem `continuousOn_liveNormalGramFactor_of_kernel_eq` passed kernel
elaboration and its trusted boundary is exactly `propext`, `Classical.choice`,
and `Quot.sound`.

It derives continuity on a set from the existing fixed-domain continuity and
the pointwise kernel-equality interface. The theorem intentionally leaves the
kernel-equality hypothesis explicit; therefore it does not close the general
NSR-S continuity obligation.

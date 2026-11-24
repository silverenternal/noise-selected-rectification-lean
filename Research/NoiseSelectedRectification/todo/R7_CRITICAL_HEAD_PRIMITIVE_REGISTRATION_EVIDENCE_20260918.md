# R7 critical-head primitive registration (2026-09-18)

Six independently checked R7 modules are now in the trusted closure, with no
`sorryAx`:

* `R7CriticalHeadPrimitiveDerivativeAtom.lean` proves the critical-head
  derivative identity;
* `R7CriticalHeadPrimitiveEndpointAtom.lean` proves the zero-endpoint limit
  and initial-segment bound;
* `R7CriticalHeadPrimitiveFullHeadAtom.lean` supplies the full-head interval
  integral and weighted-deficit bounds;
* `R7CriticalMellinDivergenceAtom.lean` proves logarithmic Mellin divergence
  and non-integrability of the critical weight;
* `R7CriticalNormalizerHeadBridgeAtom.lean` records the head/actual/deficit
  decomposition and the available inequalities;
* `R7CriticalRootAsymptoticBridge.lean` proves the logarithmic correction at
  critical roots.

These atoms sharpen the R7 scalar analysis but do not prove vanishing of the
moving head deficit or a two-sided normalizer constant. R7 remains
`priority_unverified`.
